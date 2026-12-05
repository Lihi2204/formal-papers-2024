module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ivanov, D. Kamburova, N. Zlateva, "On
   Long Orbit Empty Value (LOEV) principle", arXiv:2407.07189, https://arxiv.org/abs/2407.07189,
   DOI: https://doi.org/10.1080/02331934.2026.2661838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Irrational
public import Papers.arxiv_2407_07189.Defs
public import Papers.arxiv_2407_07189.GDeltaMetric

import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2407_07189.SemicompleteLoev

/-!
# Perturbed Minimization on a $G_\delta$ Subset of a Complete Metric Space (Section 5)

This module formalizes, under standard Lean axioms, the $\Sigma_g$-complete premetric space
structure and Ekeland-type perturbed minimization theorem on a $G_\delta$ subset of a complete
metric space from Section 5 (`\label{sec:gd}`) of M. Ivanov, D. Kamburova, and N. Zlateva,
*On Long Orbit Empty Value (LOEV) principle* (`arXiv:2407.07189`):

- **Subtype $G_\delta$ premetrics**: `gDeltaSubtypePremetric` (using the bounded equivalent metric
  `boundedMetricDist`, strictly bounded by `2`) and `gDeltaSubtypePremetricRaw` (using `dist`
  directly) on `↥(⋂ n, U n)` for any countable family of open sets `U : ℕ → Set X`.
- **$\Sigma_g$-completeness (`\label{pro:gd}`)**: `isPremetricFn_gDeltaSubtypePremetric`,
  `isSigmaComplete_gDeltaSubtypePremetric`, `isSigmaSemicomplete_gDeltaSubtypePremetric` (and
  their raw-distance counterparts).
- **Perturbed minimization on a $G_\delta$ set (`\label{cor:gd}`)**:
  `ekeland_gDeltaSubtypePremetric`, `ekeland_gDeltaSubtypePremetricRaw`, and the intrinsic
  `IsGδ` formulation `exists_sigmaComplete_premetric_and_ekeland_of_isGδ` constructing a bounded,
  symmetric, jointly continuous $\Sigma_g$-complete premetric on `↥Y` depending solely on the
  $G_\delta$ set `Y`.
- **Non-closed $G_\delta$ intended-domain witness**: perturbed minimization of `y ↦ |y.1|` over
  the irrational numbers `{x : ℝ | Irrational x}` (a dense, non-closed $G_\delta$ subset of `ℝ`
  on which `y ↦ |y.1|` has infimum `0` attained at no irrational point).

## Main declarations

- `Papers.«arxiv-2407.07189».gDeltaSubtypePremetric`,
  `Papers.«arxiv-2407.07189».gDeltaSubtypePremetricRaw`
- `Papers.«arxiv-2407.07189».isPremetricFn_gDeltaSubtypePremetric`,
  `Papers.«arxiv-2407.07189».isPremetricFn_gDeltaSubtypePremetricRaw`
- `Papers.«arxiv-2407.07189».isSigmaComplete_gDeltaSubtypePremetric`,
  `Papers.«arxiv-2407.07189».isSigmaComplete_gDeltaSubtypePremetricRaw`,
  `Papers.«arxiv-2407.07189».isSigmaSemicomplete_gDeltaSubtypePremetric`,
  `Papers.«arxiv-2407.07189».isSigmaSemicomplete_gDeltaSubtypePremetricRaw`
- `Papers.«arxiv-2407.07189».ekeland_gDeltaSubtypePremetric`,
  `Papers.«arxiv-2407.07189».ekeland_gDeltaSubtypePremetricRaw`,
  `Papers.«arxiv-2407.07189».exists_sigmaComplete_premetric_and_ekeland_of_isGδ`
- `Papers.«arxiv-2407.07189».not_isClosed_irrational`,
  `Papers.«arxiv-2407.07189».irrational_gDelta_minimization_witness`

## Source correspondence

- `LOEV-arxive.tex`, Section 5, `\eqref{eq:gd-g-def}` (lines 752–757):
  `gDeltaSubtypePremetric`, `gDeltaSubtypePremetricRaw`,
  `isPremetricFn_gDeltaSubtypePremetric`, `isPremetricFn_gDeltaSubtypePremetricRaw`.
- `LOEV-arxive.tex`, Section 5, Proposition 5.3 (`\label{pro:gd}`, lines 789–815):
  `isSigmaComplete_gDeltaSubtypePremetric`, `isSigmaComplete_gDeltaSubtypePremetricRaw`.
- `LOEV-arxive.tex`, Section 5, Corollary 5.4 (`\label{cor:gd}`, lines 817–823):
  `ekeland_gDeltaSubtypePremetric`, `ekeland_gDeltaSubtypePremetricRaw`,
  `exists_sigmaComplete_premetric_and_ekeland_of_isGδ`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2407_07189

/-! ### Subtype $G_\delta$ Premetrics and $\Sigma_g$-Completeness -/

section SubtypePremetric

variable {X : Type*}

/-- Restriction of the bounded $G_\delta$ premetric `gDeltaPremetric U` to the subtype
`↥(⋂ n, U n)`. -/
noncomputable def gDeltaSubtypePremetric [PseudoMetricSpace X] (U : ℕ → Set X)
    (x y : ↥(⋂ n, U n)) : ℝ :=
  gDeltaPremetric U x.1 y.1

theorem gDeltaSubtypePremetric_def [PseudoMetricSpace X] (U : ℕ → Set X) :
    gDeltaSubtypePremetric U = fun x y : ↥(⋂ n, U n) ↦ gDeltaPremetric U x.1 y.1 := rfl

@[simp, grind =]
theorem gDeltaSubtypePremetric_apply [PseudoMetricSpace X] (U : ℕ → Set X)
    (x y : ↥(⋂ n, U n)) :
    gDeltaSubtypePremetric U x y = gDeltaPremetric U x.1 y.1 := rfl

/-- Restriction of the raw-distance $G_\delta$ premetric `gDeltaPremetricRaw U` to the subtype
`↥(⋂ n, U n)`. -/
noncomputable def gDeltaSubtypePremetricRaw [PseudoMetricSpace X] (U : ℕ → Set X)
    (x y : ↥(⋂ n, U n)) : ℝ :=
  gDeltaPremetricRaw U x.1 y.1

theorem gDeltaSubtypePremetricRaw_def [PseudoMetricSpace X] (U : ℕ → Set X) :
    gDeltaSubtypePremetricRaw U = fun x y : ↥(⋂ n, U n) ↦ gDeltaPremetricRaw U x.1 y.1 := rfl

@[simp, grind =]
theorem gDeltaSubtypePremetricRaw_apply [PseudoMetricSpace X] (U : ℕ → Set X)
    (x y : ↥(⋂ n, U n)) :
    gDeltaSubtypePremetricRaw U x y = gDeltaPremetricRaw U x.1 y.1 := rfl

/-- `gDeltaSubtypePremetric U` is strictly bounded above by `2`. -/
theorem gDeltaSubtypePremetric_lt_two [PseudoMetricSpace X] (U : ℕ → Set X)
    (x y : ↥(⋂ n, U n)) : gDeltaSubtypePremetric U x y < 2 :=
  gDeltaPremetric_lt_two U x.1 y.1

/-- `gDeltaSubtypePremetric U` is symmetric. -/
theorem gDeltaSubtypePremetric_symm [PseudoMetricSpace X] (U : ℕ → Set X)
    (x y : ↥(⋂ n, U n)) :
    gDeltaSubtypePremetric U x y = gDeltaSubtypePremetric U y x :=
  gDeltaPremetric_symm U x.1 y.1

/-- `gDeltaSubtypePremetricRaw U` is symmetric. -/
theorem gDeltaSubtypePremetricRaw_symm [PseudoMetricSpace X] (U : ℕ → Set X)
    (x y : ↥(⋂ n, U n)) :
    gDeltaSubtypePremetricRaw U x y = gDeltaSubtypePremetricRaw U y x :=
  gDeltaPremetricRaw_symm U x.1 y.1

/-- When every `U n` is open in a metric space `X`, `gDeltaSubtypePremetric U` is a premetric
function on `↥(⋂ n, U n)`. -/
theorem isPremetricFn_gDeltaSubtypePremetric [MetricSpace X] {U : ℕ → Set X}
    (hU : ∀ n, IsOpen (U n)) :
    IsPremetricFn (gDeltaSubtypePremetric U) := by
  rw [isPremetricFn_iff]
  refine ⟨fun x y ↦ gDeltaPremetric_nonneg, fun x y ↦ ?_,
    fun x ↦ continuous_gDeltaPremetric_subtype_right hU x⟩
  rw [gDeltaSubtypePremetric_apply, gDeltaPremetric_eq_zero_iff, Subtype.ext_iff]

/-- When every `U n` is open in a metric space `X`, `gDeltaSubtypePremetricRaw U` is a premetric
function on `↥(⋂ n, U n)`. -/
theorem isPremetricFn_gDeltaSubtypePremetricRaw [MetricSpace X] {U : ℕ → Set X}
    (hU : ∀ n, IsOpen (U n)) :
    IsPremetricFn (gDeltaSubtypePremetricRaw U) := by
  rw [isPremetricFn_iff]
  refine ⟨fun x y ↦ gDeltaPremetricRaw_nonneg, fun x y ↦ ?_,
    fun x ↦ continuous_gDeltaPremetricRaw_subtype_right hU x⟩
  rw [gDeltaSubtypePremetricRaw_apply, gDeltaPremetricRaw_eq_zero_iff, Subtype.ext_iff]

/-- In a complete pseudometric space `X` (in particular, any complete metric space), when every
`U n` is open, `↥(⋂ n, U n)` equipped with `gDeltaSubtypePremetric U` is
$\Sigma_g$-complete. -/
theorem isSigmaComplete_gDeltaSubtypePremetric [PseudoMetricSpace X] [CompleteSpace X]
    {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) :
    IsSigmaComplete (gDeltaSubtypePremetric U) := by
  rw [isSigmaComplete_iff]
  intro u hu
  have hsum : Summable (fun i ↦ gDeltaPremetric U (u (i + 1)).1 (u i).1) :=
    hu.hasFiniteGLength.summable
  obtain ⟨x, hx_mem, hx_lim⟩ :=
    tendsto_mem_iInter_of_summable_gDeltaPremetric hU (fun i ↦ (u i).2) hsum
  exact ⟨⟨x, hx_mem⟩, tendsto_subtype_rng.2 hx_lim⟩

/-- In a complete pseudometric space `X` (in particular, any complete metric space), when every
`U n` is open, `↥(⋂ n, U n)` equipped with `gDeltaSubtypePremetricRaw U` is
$\Sigma_g$-complete. -/
theorem isSigmaComplete_gDeltaSubtypePremetricRaw [PseudoMetricSpace X] [CompleteSpace X]
    {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) :
    IsSigmaComplete (gDeltaSubtypePremetricRaw U) := by
  rw [isSigmaComplete_iff]
  intro u hu
  have hsum : Summable (fun i ↦ gDeltaPremetricRaw U (u (i + 1)).1 (u i).1) :=
    hu.hasFiniteGLength.summable
  obtain ⟨x, hx_mem, hx_lim⟩ :=
    tendsto_mem_iInter_of_summable_gDeltaPremetricRaw hU (fun i ↦ (u i).2) hsum
  exact ⟨⟨x, hx_mem⟩, tendsto_subtype_rng.2 hx_lim⟩

/-- In a complete pseudometric space `X`, when every `U n` is open, `↥(⋂ n, U n)` equipped with
`gDeltaSubtypePremetric U` is $\Sigma_g$-semicomplete. -/
theorem isSigmaSemicomplete_gDeltaSubtypePremetric [PseudoMetricSpace X] [CompleteSpace X]
    {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) :
    IsSigmaSemicomplete (gDeltaSubtypePremetric U) :=
  (isSigmaComplete_gDeltaSubtypePremetric hU).isSigmaSemicomplete

/-- In a complete pseudometric space `X`, when every `U n` is open, `↥(⋂ n, U n)` equipped with
`gDeltaSubtypePremetricRaw U` is $\Sigma_g$-semicomplete. -/
theorem isSigmaSemicomplete_gDeltaSubtypePremetricRaw [PseudoMetricSpace X] [CompleteSpace X]
    {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) :
    IsSigmaSemicomplete (gDeltaSubtypePremetricRaw U) :=
  (isSigmaComplete_gDeltaSubtypePremetricRaw hU).isSigmaSemicomplete

end SubtypePremetric

/-! ### Perturbed Minimization on a $G_\delta$ Set -/

section PerturbedMinimization

/-- Perturbed minimization on `Y = ⋂ n, U n` in a complete metric space using the bounded
$G_\delta$ premetric `gDeltaSubtypePremetric U`: for any proper, lower semicontinuous,
bounded-below `f : ↥(⋂ n, U n) → WithTop ℝ` and any `ε > 0`, there exists `x_ε : ↥(⋂ n, U n)`
such that `f x_ε ≤ f x + ε * gDeltaSubtypePremetric U x_ε x` for all `x : ↥(⋂ n, U n)`. -/
theorem ekeland_gDeltaSubtypePremetric {X : Type*} [MetricSpace X] [CompleteSpace X]
    {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n))
    {f : ↥(⋂ n, U n) → WithTop ℝ} (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : IsBddBelowTop f) {ε : ℝ} (hε : 0 < ε) :
    ∃ x_ε : ↥(⋂ n, U n),
      ∀ x : ↥(⋂ n, U n),
        f x_ε ≤ f x + ((ε * gDeltaSubtypePremetric U x_ε x : ℝ) : WithTop ℝ) := by
  obtain ⟨x_ε, hx_ε⟩ := ekeland_semicomplete
    (isPremetricFn_gDeltaSubtypePremetric hU)
    (isSigmaSemicomplete_gDeltaSubtypePremetric hU)
    hf_prop hf_lsc hf_bdd hε
  refine ⟨x_ε, fun x ↦ ?_⟩
  rw [gDeltaSubtypePremetric_symm U x_ε x]
  exact hx_ε x

/-- Perturbed minimization on `Y = ⋂ n, U n` in a complete metric space using the raw-distance
$G_\delta$ premetric `gDeltaSubtypePremetricRaw U`. -/
theorem ekeland_gDeltaSubtypePremetricRaw {X : Type*} [MetricSpace X] [CompleteSpace X]
    {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n))
    {f : ↥(⋂ n, U n) → WithTop ℝ} (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : IsBddBelowTop f) {ε : ℝ} (hε : 0 < ε) :
    ∃ x_ε : ↥(⋂ n, U n),
      ∀ x : ↥(⋂ n, U n),
        f x_ε ≤ f x + ((ε * gDeltaSubtypePremetricRaw U x_ε x : ℝ) : WithTop ℝ) := by
  obtain ⟨x_ε, hx_ε⟩ := ekeland_semicomplete
    (isPremetricFn_gDeltaSubtypePremetricRaw hU)
    (isSigmaSemicomplete_gDeltaSubtypePremetricRaw hU)
    hf_prop hf_lsc hf_bdd hε
  refine ⟨x_ε, fun x ↦ ?_⟩
  rw [gDeltaSubtypePremetricRaw_symm U x_ε x]
  exact hx_ε x

/-- Intrinsic $G_\delta$ perturbed minimization theorem: for any $G_\delta$ subset `Y` of a
complete metric space `X`, there exists a symmetric, jointly continuous premetric function
`g : ↥Y → ↥Y → ℝ` strictly bounded by `2` (depending only on `Y`) making `↥Y` $\Sigma_g$-complete
such that every proper, lower semicontinuous, bounded-below `f : ↥Y → WithTop ℝ` and every
`ε > 0` admits `x_ε : ↥Y` with `f x_ε ≤ f x + ε * g x_ε x` for all `x : ↥Y`. -/
theorem exists_sigmaComplete_premetric_and_ekeland_of_isGδ {X : Type*} [MetricSpace X]
    [CompleteSpace X] {Y : Set X} (hY : IsGδ Y) :
    ∃ g : ↥Y → ↥Y → ℝ,
      IsPremetricFn g ∧
      Continuous (fun p : ↥Y × ↥Y ↦ g p.1 p.2) ∧
      (∀ x y : ↥Y, g x y < 2) ∧
      (∀ x y : ↥Y, g x y = g y x) ∧
      IsSigmaComplete g ∧
      ∀ (f : ↥Y → WithTop ℝ), IsProper f → LowerSemicontinuous f → IsBddBelowTop f →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ x_ε : ↥Y, ∀ x : ↥Y, f x_ε ≤ f x + ((ε * g x_ε x : ℝ) : WithTop ℝ) := by
  obtain ⟨U, hU, rfl⟩ := isGδ_iff_eq_iInter_nat.1 hY
  refine ⟨gDeltaSubtypePremetric U, isPremetricFn_gDeltaSubtypePremetric hU,
    continuous_gDeltaPremetric_subtype hU, gDeltaSubtypePremetric_lt_two U,
    gDeltaSubtypePremetric_symm U, isSigmaComplete_gDeltaSubtypePremetric hU,
    fun f hf_prop hf_lsc hf_bdd _ hε ↦
      ekeland_gDeltaSubtypePremetric hU hf_prop hf_lsc hf_bdd hε⟩

end PerturbedMinimization

/-! ### Non-Closed $G_\delta$ Intended-Domain Witness: Irrational Numbers -/

section IrrationalWitness

/-- The set `{x : ℝ | Irrational x}` of irrational real numbers is not closed in `ℝ`. -/
theorem not_isClosed_irrational : ¬ IsClosed {x : ℝ | Irrational x} := by
  intro hcl
  have huniv : closure {x : ℝ | Irrational x} = Set.univ := dense_irrational.closure_eq
  rw [hcl.closure_eq] at huniv
  have h0 : (0 : ℝ) ∈ {x : ℝ | Irrational x} := huniv.symm ▸ Set.mem_univ 0
  exact h0 ⟨0, Rat.cast_zero⟩

/-- Joint intended-domain witness for perturbed minimization on the non-closed $G_\delta$ set
`Y = {x : ℝ | Irrational x}` with objective `f y = |y.1|`: `Y` is a non-closed $G_\delta$ subset
of the complete metric space `ℝ`, `f` is proper, lower semicontinuous, bounded below, has
`realInf f = 0`, and attains its infimum at no irrational number, yet admits a bounded symmetric
jointly continuous $\Sigma_g$-complete premetric `g` and an `ε`-perturbed minimizer for every
`ε > 0`. -/
theorem irrational_gDelta_minimization_witness :
    let Y : Set ℝ := {x : ℝ | Irrational x}
    let f : ↥Y → WithTop ℝ := fun y ↦ ((|y.1| : ℝ) : WithTop ℝ)
    IsGδ Y ∧ ¬ IsClosed Y ∧ IsProper f ∧ LowerSemicontinuous f ∧ IsBddBelowTop f ∧
      realInf f = 0 ∧ (∀ y : ↥Y, (0 : WithTop ℝ) < f y) ∧
      ∃ g : ↥Y → ↥Y → ℝ,
        IsPremetricFn g ∧
        Continuous (fun p : ↥Y × ↥Y ↦ g p.1 p.2) ∧
        (∀ x y : ↥Y, g x y < 2) ∧
        IsSigmaComplete g ∧
        ∀ {ε : ℝ}, 0 < ε →
          ∃ x_ε : ↥Y, ∀ x : ↥Y, f x_ε ≤ f x + ((ε * g x_ε x : ℝ) : WithTop ℝ) := by
  intro Y f
  have hY : IsGδ Y := IsGδ.setOfPred_irrational
  have hsqrt : Real.sqrt 2 ∈ Y := irrational_sqrt_two
  have hf_prop : IsProper f := ⟨⟨Real.sqrt 2, hsqrt⟩, WithTop.coe_ne_top⟩
  have hf_lsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_withTop_iff_isClosed_sublevel]
    intro r
    have heq : {y : ↥Y | f y ≤ (r : WithTop ℝ)} = {y : ↥Y | |y.1| ≤ r} := by
      ext y; exact WithTop.coe_le_coe
    rw [heq]
    exact isClosed_le continuous_subtype_val.abs continuous_const
  have hf_bdd : IsBddBelowTop f := ⟨0, fun y ↦ WithTop.coe_le_coe.2 (abs_nonneg y.1)⟩
  have hf_pos : ∀ y : ↥Y, (0 : WithTop ℝ) < f y := fun y ↦ by
    have hne : y.1 ≠ 0 := fun h0 ↦ y.2 ⟨0, by simpa using h0.symm⟩
    exact WithTop.coe_lt_coe.2 (abs_pos.2 hne)
  have hf_inf : realInf f = 0 := by
    refine le_antisymm ?_ (le_realInf hf_prop fun y ↦ (hf_pos y).le)
    by_contra! hpos
    obtain ⟨z, hz_irr, hz0, hzr⟩ := exists_irrational_btwn hpos
    have hle : realInf f ≤ |z| :=
      realInf_le_of_eq hf_bdd (x := ⟨z, hz_irr⟩) rfl
    rw [abs_of_pos hz0] at hle
    linarith
  obtain ⟨g, hg_pre, hg_cont, hg_lt, _, hg_comp, hg_ek⟩ :=
    exists_sigmaComplete_premetric_and_ekeland_of_isGδ hY
  exact ⟨hY, not_isClosed_irrational, hf_prop, hf_lsc, hf_bdd, hf_inf, hf_pos,
    g, hg_pre, hg_cont, hg_lt, hg_comp, fun hε ↦ hg_ek f hf_prop hf_lsc hf_bdd hε⟩

end IrrationalWitness

end Papers.arxiv_2407_07189
