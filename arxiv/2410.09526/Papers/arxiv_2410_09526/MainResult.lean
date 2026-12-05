module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hristina Topalova and Nadia Zlateva, "Generic continuity of the perturbed minima of certain
parametric optimization problems", arXiv:2410.09526 (v1), https://arxiv.org/abs/2410.09526v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2410_09526.EpiContinuity
public import Papers.arxiv_2410_09526.VariationalPrinciple

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Generic Continuity of Perturbed Parametric Minima (`arXiv:2410.09526`)

Generic attainment and parametric continuity of strong minima under Baire-category perturbations,
countable and sequential parameter-space specializations, the parameter-independent `BUC(X)`
perturbation space, and generic continuous selections of `ε`-argmin maps following Sections 1 and 4
of Hristina Topalova and Nadia Zlateva, *Generic continuity of the perturbed minima of certain
parametric optimization problems* (`arXiv:2410.09526v1`):

- **Main parametric generic continuity theorem**: for a uniformly epi-continuous family
  `f : P → X → EReal` of proper, bounded-below, lower semicontinuous objectives on a complete
  metric state space `X`, a complete perturbation space `G`, and a countable dense subset
  `W ⊆ P`, there exists a dense `G_δ` subset `G_set ⊆ G` such that for each `g ∈ G_set`, the set
  `Pg ⊆ P` of parameters where `f p + eval g p` attains a strong minimum `x p` is a dense `G_δ`
  superset of `W` along which `x`, `(f · (x ·)).toReal`, `f · (x ·)`, and `eval g · (x ·)` are
  continuous (`Papers.arxiv_2410_09526.exists_dense_isGδ_parametric_strongMin` and its
  additive-group weak-cone counterpart
  `Papers.arxiv_2410_09526.exists_dense_isGδ_parametric_strongMin_of_weak`).
- **Countable and sequential parameter spaces**: specialization to countable parameter spaces `P`
  yielding attainment and continuity on all of `P`
  (`Papers.arxiv_2410_09526.exists_dense_isGδ_forall_isStrongMin_of_countable`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_forall_isStrongMin_of_countable_of_weak`),
  construction of the one-point reciprocal metric space `ℕ ∪ {∞}`
  (`Papers.arxiv_2410_09526.ReciprocalNatTop`), and simultaneous sequential perturbed
  minimization with convergence `x (some n) → x none`
  (`Papers.arxiv_2410_09526.exists_dense_isGδ_seq_strongMin_tendsto`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_seq_strongMin_tendsto_of_weak`).
- **Radial bumps, `BUC(X)` perturbations, and generic `ε`-argmin selections**: radial bump
  functions `u_{a,β,γ}` (`Papers.arxiv_2410_09526.radialBump`,
  `Papers.arxiv_2410_09526.radialBumpBUC`), verification that
  `BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ` forms a perturbation space via
  parameter-independent evaluation (`Papers.arxiv_2410_09526.bucPerturbationEval`,
  `Papers.arxiv_2410_09526.isPerturbationSpace_buc`), and existence of a dense `G_δ`
  superset `V ⊇ W` admitting a continuous selection into `Ω_{f_p}(ε)`
  (`Papers.arxiv_2410_09526.exists_dense_isGδ_continuousOn_epsArgmin_selection`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_continuous_epsArgmin_selection`,
  `Papers.arxiv_2410_09526.exists_continuous_epsArgmin_selection_of_countable`).

## Main declarations

- `Papers.arxiv_2410_09526.exists_dense_isGδ_parametric_strongMin`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_parametric_strongMin_of_weak`
- `Papers.arxiv_2410_09526.exists_dense_isGδ_forall_isStrongMin_of_countable`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_forall_isStrongMin_of_countable_of_weak`
- `Papers.arxiv_2410_09526.ReciprocalNatTop`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.some`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.none`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.invVal`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.invVal_def`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.invVal_some`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.invVal_none`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.invVal_injective`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.instMetricSpace`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.dist_def`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.dist_some_some`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.dist_some_none`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.dist_none_some`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.isometry_invVal`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.instCountable`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.instCompleteSpace`,
  `Papers.arxiv_2410_09526.ReciprocalNatTop.tendsto_some_none`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_seq_strongMin_tendsto`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_seq_strongMin_tendsto_of_weak`
- `Papers.arxiv_2410_09526.radialBump`,
  `Papers.arxiv_2410_09526.radialBump_def`,
  `Papers.arxiv_2410_09526.radialBump_of_le`,
  `Papers.arxiv_2410_09526.radialBump_of_gt`,
  `Papers.arxiv_2410_09526.radialBump_eq_min`,
  `Papers.arxiv_2410_09526.radialBump_self`,
  `Papers.arxiv_2410_09526.radialBump_nonneg`,
  `Papers.arxiv_2410_09526.radialBump_le`,
  `Papers.arxiv_2410_09526.uniformContinuous_radialBump`,
  `Papers.arxiv_2410_09526.radialBumpBUC`,
  `Papers.arxiv_2410_09526.radialBumpBUC_def`,
  `Papers.arxiv_2410_09526.radialBumpBUC_coe_apply`,
  `Papers.arxiv_2410_09526.norm_radialBumpBUC_le`
- `Papers.arxiv_2410_09526.bucPerturbationEval`,
  `Papers.arxiv_2410_09526.bucPerturbationEval_def`,
  `Papers.arxiv_2410_09526.bucPerturbationEval_apply`,
  `Papers.arxiv_2410_09526.isPerturbationSpace_buc`
- `Papers.arxiv_2410_09526.exists_dense_isGδ_continuousOn_epsArgmin_selection`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_continuous_epsArgmin_selection`,
  `Papers.arxiv_2410_09526.exists_continuous_epsArgmin_selection_of_countable`

## Source correspondence

- `intro-a.tex`: Section 1, main generic
  continuity theorem (`\label{thm:main}`, lines 82–104), continuous
  `ε`-argmin selection corollary (`\label{cor:select}`, lines 113–129), and countable and
  one-point sequential parameter spaces (lines 135–136).
- `mpr.tex`: Section 4 (`\label{sec:mpr}`, lines 68–125), proof of
  the main theorem (lines 70–90) and radial-bump verification that `BUC(X)` is a perturbation space
  yielding generic continuous `ε`-argmin selections (lines 92–123).

## Formalization Notes

- In `arXiv:2410.09526v1`, `intro-a.tex` states condition (iii) on a convex
  cone `G` only at the origin (`‖g_p‖_∞ ≤ c(p) ρ(g, 0)`), whereas the openness step in `var.tex`
  (lines 64–70) applies this bound to differences `g'_p - g_p` for `g, g' ∈ G`. On additive groups
  the two conditions coincide (`exists_dense_isGδ_parametric_strongMin_of_weak` via
  `IsWeakPerturbationSpace.toPerturbationSpace_of_addCommGroup`), while for general convex cones
  `IsPerturbationSpace` records the two-point Lipschitz bound
  `|eval g₁ p x - eval g₂ p x| ≤ c * dist g₁ g₂` needed for the variational principle; see
  `Papers/arxiv_2410_09526/Counterexample.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_09526

/-! ### Helper Lemmas on `EReal` Coercion Arithmetic -/

private lemma eq_coe_sub_of_add_coe_eq_coe {z : EReal} {r v : ℝ}
    (hz : z + (r : EReal) = (v : EReal)) :
    z = ((v - r : ℝ) : EReal) ∧ z.toReal = v - r := by
  cases z with
  | bot => simp at hz
  | top =>
    rw [EReal.top_add_coe] at hz
    exact absurd hz (EReal.top_ne_coe v)
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at hz
    have hs : s = v - r := by linarith
    subst hs
    exact ⟨rfl, EReal.toReal_coe (v - r)⟩

private lemma ereal_add_coe_add_coe_local (a : EReal) (r s : ℝ) :
    a + (r : EReal) + (s : EReal) = a + ((r + s : ℝ) : EReal) := by
  cases a <;> simp [← EReal.coe_add, add_assoc]

/-! ### 1. Main Parametric Generic Continuity Theorem -/

section MainTheorem

/-- Generic continuity of perturbed parametric minima: if `f : P → X → EReal` is a uniformly
epi-continuous family of proper, bounded-below, lower semicontinuous functions on a complete metric
space `X`, `G` is a complete perturbation space for `f`, and `W ⊆ P` is a countable dense subset,
then there exists a dense `G_δ` subset `G_set ⊆ G` such that for each `g ∈ G_set`, there exist a
dense `G_δ` subset `Pg ⊆ P` containing `W` and a map `x : P → X` assigning to each `p ∈ Pg` the
strong minimum of `y ↦ f p y + (eval g p y : EReal)`, satisfying local closed-ball `δ`-argmin
localization and continuity of `x`, `(f · (x ·)).toReal`, `f · (x ·)`, and `eval g · (x ·)` on
`Pg`. -/
theorem exists_dense_isGδ_parametric_strongMin {P X G : Type*} [MetricSpace P]
    [MetricSpace X] [CompleteSpace X] [MetricSpace G] [CompleteSpace G]
    [AddCommMonoid G] [Module ℝ≥0 G] {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hf_proper : ∀ p, IsProperBddBelow (f p))
    (hf_lsc : ∀ p, LowerSemicontinuous (f p))
    (hf_epi : IsUniformlyEpiContinuous f)
    (hG : IsPerturbationSpace f eval)
    {W : Set P} (hW_count : W.Countable) (hW_dense : Dense W) :
    ∃ G_set : Set G, IsGδ G_set ∧ Dense G_set ∧
      ∀ g ∈ G_set, ∃ Pg : Set P, IsGδ Pg ∧ Dense Pg ∧ W ⊆ Pg ∧
        ∃ x : P → X,
          (∀ p ∈ Pg, IsStrongMin (fun y ↦ f p y + (eval g p y : EReal)) (x p)) ∧
          (∀ p ∈ Pg,
            f p (x p) + (eval g p (x p) : EReal) =
              ⨅ y, (f p y + (eval g p y : EReal))) ∧
          (∀ p ∈ Pg, ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
            epsArgmin (fun y ↦ f q y + (eval g q y : EReal)) δ ⊆
              Metric.closedBall (x p) ε) ∧
          ContinuousOn x Pg ∧
          ContinuousOn (fun p ↦ (f p (x p)).toReal) Pg ∧
          ContinuousOn (fun p ↦ f p (x p)) Pg ∧
          ContinuousOn (fun p ↦ eval g p (x p)) Pg := by
  classical
  have : Countable W := hW_count.to_subtype
  choose U hU_gδ hU_dense hU_min using
    fun p : W ↦ exists_dense_isGδ_isStrongMin hf_proper hf_lsc hG p.1
  let G_set : Set G := ⋂ p : W, U p
  refine ⟨G_set, IsGδ.iInter hU_gδ, dense_iInter_of_Gδ hU_gδ hU_dense, fun g hg ↦ ?_⟩
  let h : P → X → EReal := fun p y ↦ f p y + (eval g p y : EReal)
  have hh_proper : ∀ p, IsProperBddBelow (h p) :=
    fun p ↦ (hf_proper p).add_bounded (hG.bounded g p)
  have hh_lsc : ∀ p, LowerSemicontinuous (h p) :=
    fun p ↦ lowerSemicontinuous_add_coe (hf_lsc p) (hG.uniformContinuous g p).continuous
  have hh_epi : IsUniformlyEpiContinuous h :=
    hf_epi.add_of_buc (hG.uniformContinuous g) (hG.continuous_buc g)
  let Pg : Set P := strongMinParamSet h
  have hPg_gδ : IsGδ Pg := isGδ_strongMinParamSet hh_proper hh_epi
  have hW_sub : W ⊆ Pg := by
    intro p hp
    obtain ⟨x₀, hx₀, _⟩ := hU_min ⟨p, hp⟩ g (mem_iInter.mp hg ⟨p, hp⟩)
    exact mem_strongMinParamSet_iff.mpr ⟨x₀, hx₀⟩
  have hPg_dense : Dense Pg := hW_dense.mono hW_sub
  let x : P → X := fun p ↦
    if hp : p ∈ Pg then (mem_strongMinParamSet_iff.mp hp).choose
    else Classical.choice (hf_proper p).nonempty
  have hx_min : ∀ p ∈ Pg, IsStrongMin (h p) (x p) := by
    intro p hp
    dsimp only [x]
    simp only [hp, ↓reduceDIte]
    exact (mem_strongMinParamSet_iff.mp hp).choose_spec
  have hx_iInf : ∀ p ∈ Pg, h p (x p) = ⨅ y, h p y :=
    fun p hp ↦ (hx_min p hp).eq_iInf (hh_lsc p)
  have hx_loc : ∀ p ∈ Pg, ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
      epsArgmin (h q) δ ⊆ Metric.closedBall (x p) ε :=
    fun p hp _ hε ↦
      (hx_min p hp).exists_epsArgmin_subset_closedBall hh_proper hh_epi (hh_lsc p) hε
  have hcont_x : ContinuousOn x Pg :=
    continuousOn_of_forall_isStrongMin hh_proper hh_lsc hh_epi hx_min
  have hcont_g : ContinuousOn (fun p ↦ eval g p (x p)) Pg :=
    continuousOn_apply_of_buc (hG.uniformContinuous g) (hG.continuous_buc g) hcont_x
  have hcont_val : Continuous (valueFun h) :=
    hh_epi.continuous_valueFun hh_proper
  have hcont_diff : ContinuousOn (fun p ↦ valueFun h p - eval g p (x p)) Pg :=
    hcont_val.continuousOn.sub hcont_g
  have hfx_eq : ∀ p ∈ Pg,
      f p (x p) = ((valueFun h p - eval g p (x p) : ℝ) : EReal) ∧
      (f p (x p)).toReal = valueFun h p - eval g p (x p) := by
    intro p hp
    apply eq_coe_sub_of_add_coe_eq_coe
    exact (hx_iInf p hp).trans (coe_valueFun (hh_proper p)).symm
  have hcont_f_real : ContinuousOn (fun p ↦ (f p (x p)).toReal) Pg :=
    hcont_diff.congr fun p hp ↦ (hfx_eq p hp).2
  have hcont_f : ContinuousOn (fun p ↦ f p (x p)) Pg :=
    (continuous_coe_real_ereal.comp_continuousOn hcont_diff).congr fun p hp ↦ (hfx_eq p hp).1
  exact ⟨Pg, hPg_gδ, hPg_dense, hW_sub, x, hx_min, hx_iInf, hx_loc,
    hcont_x, hcont_f_real, hcont_f, hcont_g⟩

/-- Additive-group counterpart of `exists_dense_isGδ_parametric_strongMin` for a complete
perturbation group `G` satisfying `IsWeakPerturbationSpace`. -/
theorem exists_dense_isGδ_parametric_strongMin_of_weak {P X G : Type*} [MetricSpace P]
    [MetricSpace X] [CompleteSpace X] [MetricSpace G] [CompleteSpace G]
    [AddCommGroup G] [Module ℝ≥0 G] {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hf_proper : ∀ p, IsProperBddBelow (f p))
    (hf_lsc : ∀ p, LowerSemicontinuous (f p))
    (hf_epi : IsUniformlyEpiContinuous f)
    (hG : IsWeakPerturbationSpace f eval)
    {W : Set P} (hW_count : W.Countable) (hW_dense : Dense W) :
    ∃ G_set : Set G, IsGδ G_set ∧ Dense G_set ∧
      ∀ g ∈ G_set, ∃ Pg : Set P, IsGδ Pg ∧ Dense Pg ∧ W ⊆ Pg ∧
        ∃ x : P → X,
          (∀ p ∈ Pg, IsStrongMin (fun y ↦ f p y + (eval g p y : EReal)) (x p)) ∧
          (∀ p ∈ Pg,
            f p (x p) + (eval g p (x p) : EReal) =
              ⨅ y, (f p y + (eval g p y : EReal))) ∧
          (∀ p ∈ Pg, ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
            epsArgmin (fun y ↦ f q y + (eval g q y : EReal)) δ ⊆
              Metric.closedBall (x p) ε) ∧
          ContinuousOn x Pg ∧
          ContinuousOn (fun p ↦ (f p (x p)).toReal) Pg ∧
          ContinuousOn (fun p ↦ f p (x p)) Pg ∧
          ContinuousOn (fun p ↦ eval g p (x p)) Pg :=
  exists_dense_isGδ_parametric_strongMin hf_proper hf_lsc hf_epi
    hG.toPerturbationSpace_of_addCommGroup hW_count hW_dense

end MainTheorem

/-! ### 2. Countable Parameter Spaces and Sequential Perturbed Minimization -/

section CountableParameterSpace

/-- On a countable metric parameter space `P`, a residual set of perturbations `G_set ⊆ G` yields
strong-minimum attainment and global continuity of the minimizer, objective value, and perturbation
evaluation across all of `P`. -/
theorem exists_dense_isGδ_forall_isStrongMin_of_countable {P X G : Type*}
    [MetricSpace P] [Countable P] [MetricSpace X] [CompleteSpace X]
    [MetricSpace G] [CompleteSpace G] [AddCommMonoid G] [Module ℝ≥0 G]
    {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hf_proper : ∀ p, IsProperBddBelow (f p))
    (hf_lsc : ∀ p, LowerSemicontinuous (f p))
    (hf_epi : IsUniformlyEpiContinuous f)
    (hG : IsPerturbationSpace f eval) :
    ∃ G_set : Set G, IsGδ G_set ∧ Dense G_set ∧
      ∀ g ∈ G_set, ∃ x : P → X,
        (∀ p : P, IsStrongMin (fun y ↦ f p y + (eval g p y : EReal)) (x p)) ∧
        (∀ p : P,
          f p (x p) + (eval g p (x p) : EReal) =
            ⨅ y, (f p y + (eval g p y : EReal))) ∧
        (∀ p : P, ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
          epsArgmin (fun y ↦ f q y + (eval g q y : EReal)) δ ⊆
            Metric.closedBall (x p) ε) ∧
        Continuous x ∧
        Continuous (fun p ↦ (f p (x p)).toReal) ∧
        Continuous (fun p ↦ f p (x p)) ∧
        Continuous (fun p ↦ eval g p (x p)) := by
  obtain ⟨G_set, hG_gδ, hG_dense, hmain⟩ :=
    exists_dense_isGδ_parametric_strongMin hf_proper hf_lsc hf_epi hG
      Set.countable_univ dense_univ
  refine ⟨G_set, hG_gδ, hG_dense, fun g hg ↦ ?_⟩
  obtain ⟨Pg, _, _, hPg_univ, x, hx_min, hx_iInf, hx_loc, hcx, hcfr, hcf, hcg⟩ := hmain g hg
  have hPg : Pg = Set.univ := eq_univ_of_univ_subset hPg_univ
  subst hPg
  exact ⟨x, fun p ↦ hx_min p trivial, fun p ↦ hx_iInf p trivial, fun p ↦ hx_loc p trivial,
    continuousOn_univ.mp hcx, continuousOn_univ.mp hcfr,
    continuousOn_univ.mp hcf, continuousOn_univ.mp hcg⟩

/-- Additive-group counterpart of `exists_dense_isGδ_forall_isStrongMin_of_countable` for a
complete perturbation group satisfying `IsWeakPerturbationSpace`. -/
theorem exists_dense_isGδ_forall_isStrongMin_of_countable_of_weak {P X G : Type*}
    [MetricSpace P] [Countable P] [MetricSpace X] [CompleteSpace X]
    [MetricSpace G] [CompleteSpace G] [AddCommGroup G] [Module ℝ≥0 G]
    {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hf_proper : ∀ p, IsProperBddBelow (f p))
    (hf_lsc : ∀ p, LowerSemicontinuous (f p))
    (hf_epi : IsUniformlyEpiContinuous f)
    (hG : IsWeakPerturbationSpace f eval) :
    ∃ G_set : Set G, IsGδ G_set ∧ Dense G_set ∧
      ∀ g ∈ G_set, ∃ x : P → X,
        (∀ p : P, IsStrongMin (fun y ↦ f p y + (eval g p y : EReal)) (x p)) ∧
        (∀ p : P,
          f p (x p) + (eval g p (x p) : EReal) =
            ⨅ y, (f p y + (eval g p y : EReal))) ∧
        (∀ p : P, ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
          epsArgmin (fun y ↦ f q y + (eval g q y : EReal)) δ ⊆
            Metric.closedBall (x p) ε) ∧
        Continuous x ∧
        Continuous (fun p ↦ (f p (x p)).toReal) ∧
        Continuous (fun p ↦ f p (x p)) ∧
        Continuous (fun p ↦ eval g p (x p)) :=
  exists_dense_isGδ_forall_isStrongMin_of_countable hf_proper hf_lsc hf_epi
    hG.toPerturbationSpace_of_addCommGroup

end CountableParameterSpace

section ReciprocalNatTop

/-- The one-point sequential parameter space `ℕ ∪ {∞}`, realized as `Option ℕ` equipped with the
1-based reciprocal metric sending `some n` to `1 / ((n : ℝ) + 1)` and `none` to `0`. -/
@[expose] def ReciprocalNatTop : Type := Option ℕ

namespace ReciprocalNatTop

/-- Embed a natural number `n : ℕ` as a finite index in `ReciprocalNatTop`. -/
@[coe, match_pattern, expose] def some : ℕ → ReciprocalNatTop := Option.some

/-- The limit point `∞` in `ReciprocalNatTop`. -/
@[match_pattern, expose] def none : ReciprocalNatTop := Option.none

/-- Coercion from `ℕ` into `ReciprocalNatTop` via `ReciprocalNatTop.some`. -/
instance instCoeNat : Coe ℕ ReciprocalNatTop := ⟨some⟩

/-- Inhabitation of `ReciprocalNatTop` by the limit point `ReciprocalNatTop.none`. -/
instance instInhabited : Inhabited ReciprocalNatTop := ⟨none⟩

/-- Real reciprocal coordinate on `ReciprocalNatTop`, mapping `some n` to `1 / ((n : ℝ) + 1)` and
`none` to `0`. -/
noncomputable def invVal : ReciprocalNatTop → ℝ
  | Option.some n => 1 / ((n : ℝ) + 1)
  | Option.none => 0

/-- Unfolding characterization of `ReciprocalNatTop.invVal`. -/
theorem invVal_def (a : ReciprocalNatTop) :
    invVal a = match a with | Option.some n => 1 / ((n : ℝ) + 1) | Option.none => 0 := by
  rfl

@[simp, grind =]
theorem invVal_some (n : ℕ) : invVal (some n) = 1 / ((n : ℝ) + 1) := by
  rfl

@[simp, grind =]
theorem invVal_none : invVal none = 0 := by
  rfl

/-- Injectivity of the reciprocal coordinate `ReciprocalNatTop.invVal`. -/
theorem invVal_injective : Function.Injective invVal := by
  rintro (⟨⟩ | m) (⟨⟩ | n) h
  · rfl
  · change (0 : ℝ) = 1 / ((n : ℝ) + 1) at h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · change 1 / ((m : ℝ) + 1) = (0 : ℝ) at h
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  · change 1 / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) at h
    simp only [one_div, inv_inj, add_left_inj, Nat.cast_inj] at h
    exact congrArg Option.some h

/-- Metric space structure on `ReciprocalNatTop` induced from `ℝ` along `invVal`, with
`dist a b = |invVal a - invVal b|`. -/
noncomputable instance instMetricSpace : MetricSpace ReciprocalNatTop :=
  MetricSpace.induced invVal invVal_injective inferInstance

/-- Distance formula on `ReciprocalNatTop` in terms of `invVal`. -/
theorem dist_def (a b : ReciprocalNatTop) : dist a b = |invVal a - invVal b| :=
  Real.dist_eq (invVal a) (invVal b)

@[simp, grind =]
theorem dist_some_some (m n : ℕ) :
    dist (some m) (some n) = |1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)| := by
  rw [dist_def, invVal_some, invVal_some]

@[simp, grind =]
theorem dist_some_none (n : ℕ) :
    dist (some n) none = 1 / ((n : ℝ) + 1) := by
  rw [dist_def, invVal_some, invVal_none, sub_zero, abs_of_pos (by positivity)]

@[simp, grind =]
theorem dist_none_some (n : ℕ) :
    dist none (some n) = 1 / ((n : ℝ) + 1) := by
  rw [dist_comm, dist_some_none]

/-- The reciprocal coordinate `invVal : ReciprocalNatTop → ℝ` is an isometry. -/
theorem isometry_invVal : Isometry invVal :=
  MetricSpace.isometry_induced invVal invVal_injective

/-- Countability of `ReciprocalNatTop`. -/
instance instCountable : Countable ReciprocalNatTop :=
  inferInstanceAs (Countable (Option ℕ))

/-- Completeness of `ReciprocalNatTop` under the reciprocal metric. -/
instance instCompleteSpace : CompleteSpace ReciprocalNatTop := by
  have hrange : Set.range invVal = insert (0 : ℝ) (Set.range fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    ext r
    constructor
    · rintro ⟨a, rfl⟩
      cases a with
      | none => exact Set.mem_insert _ _
      | some n => exact Set.mem_insert_of_mem _ ⟨n, rfl⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some n, rfl⟩
  have hcomp : IsCompact (Set.range invVal) :=
    hrange ▸ tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range
  exact isometry_invVal.isUniformInducing.completeSpace hcomp.isComplete

/-- In `ReciprocalNatTop`, the sequence `some n` converges to `none` as `n → ∞`. -/
theorem tendsto_some_none :
    Tendsto (fun n : ℕ ↦ some n) atTop (𝓝 none) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_some_none] using tendsto_one_div_add_atTop_nhds_zero_nat

end ReciprocalNatTop

/-- Simultaneous sequential generic minimization on `ReciprocalNatTop`: for a uniformly
epi-continuous family `f : ReciprocalNatTop → X → EReal` of proper, bounded-below, lower
semicontinuous objectives on a complete metric space `X` and a complete perturbation space `G`, a
dense `G_δ` set of perturbations `g ∈ G_set` yields strong minimizers `x (some n)` and `x none`
such that `x (some n) → x none`, `(f (some n) (x (some n))).toReal → (f none (x none)).toReal`,
`f (some n) (x (some n)) → f none (x none)`, and
`eval g (some n) (x (some n)) → eval g none (x none)` as `n → ∞`. -/
theorem exists_dense_isGδ_seq_strongMin_tendsto {X G : Type*}
    [MetricSpace X] [CompleteSpace X] [MetricSpace G] [CompleteSpace G]
    [AddCommMonoid G] [Module ℝ≥0 G]
    {f : ReciprocalNatTop → X → EReal} {eval : G → ReciprocalNatTop → X → ℝ}
    (hf_proper : ∀ p, IsProperBddBelow (f p))
    (hf_lsc : ∀ p, LowerSemicontinuous (f p))
    (hf_epi : IsUniformlyEpiContinuous f)
    (hG : IsPerturbationSpace f eval) :
    ∃ G_set : Set G, IsGδ G_set ∧ Dense G_set ∧
      ∀ g ∈ G_set, ∃ x : ReciprocalNatTop → X,
        (∀ p : ReciprocalNatTop, IsStrongMin (fun y ↦ f p y + (eval g p y : EReal)) (x p)) ∧
        (∀ p : ReciprocalNatTop,
          f p (x p) + (eval g p (x p) : EReal) =
            ⨅ y, (f p y + (eval g p y : EReal))) ∧
        Tendsto (fun n : ℕ ↦ x (some n)) atTop (𝓝 (x none)) ∧
        Tendsto (fun n : ℕ ↦ (f (some n) (x (some n))).toReal)
          atTop (𝓝 (f none (x none)).toReal) ∧
        Tendsto (fun n : ℕ ↦ f (some n) (x (some n)))
          atTop (𝓝 (f none (x none))) ∧
        Tendsto (fun n : ℕ ↦ eval g (some n) (x (some n)))
          atTop (𝓝 (eval g none (x none))) := by
  obtain ⟨G_set, hG_gδ, hG_dense, hmain⟩ :=
    exists_dense_isGδ_forall_isStrongMin_of_countable hf_proper hf_lsc hf_epi hG
  refine ⟨G_set, hG_gδ, hG_dense, fun g hg ↦ ?_⟩
  obtain ⟨x, hx_min, hx_iInf, _, hcx, hcfr, hcf, hcg⟩ := hmain g hg
  exact ⟨x, hx_min, hx_iInf,
    (hcx.tendsto ReciprocalNatTop.none).comp ReciprocalNatTop.tendsto_some_none,
    (hcfr.tendsto ReciprocalNatTop.none).comp ReciprocalNatTop.tendsto_some_none,
    (hcf.tendsto ReciprocalNatTop.none).comp ReciprocalNatTop.tendsto_some_none,
    (hcg.tendsto ReciprocalNatTop.none).comp ReciprocalNatTop.tendsto_some_none⟩

/-- Additive-group counterpart of `exists_dense_isGδ_seq_strongMin_tendsto` for a complete
perturbation group satisfying `IsWeakPerturbationSpace`. -/
theorem exists_dense_isGδ_seq_strongMin_tendsto_of_weak {X G : Type*}
    [MetricSpace X] [CompleteSpace X] [MetricSpace G] [CompleteSpace G]
    [AddCommGroup G] [Module ℝ≥0 G]
    {f : ReciprocalNatTop → X → EReal} {eval : G → ReciprocalNatTop → X → ℝ}
    (hf_proper : ∀ p, IsProperBddBelow (f p))
    (hf_lsc : ∀ p, LowerSemicontinuous (f p))
    (hf_epi : IsUniformlyEpiContinuous f)
    (hG : IsWeakPerturbationSpace f eval) :
    ∃ G_set : Set G, IsGδ G_set ∧ Dense G_set ∧
      ∀ g ∈ G_set, ∃ x : ReciprocalNatTop → X,
        (∀ p : ReciprocalNatTop, IsStrongMin (fun y ↦ f p y + (eval g p y : EReal)) (x p)) ∧
        (∀ p : ReciprocalNatTop,
          f p (x p) + (eval g p (x p) : EReal) =
            ⨅ y, (f p y + (eval g p y : EReal))) ∧
        Tendsto (fun n : ℕ ↦ x (some n)) atTop (𝓝 (x none)) ∧
        Tendsto (fun n : ℕ ↦ (f (some n) (x (some n))).toReal)
          atTop (𝓝 (f none (x none)).toReal) ∧
        Tendsto (fun n : ℕ ↦ f (some n) (x (some n)))
          atTop (𝓝 (f none (x none))) ∧
        Tendsto (fun n : ℕ ↦ eval g (some n) (x (some n)))
          atTop (𝓝 (eval g none (x none))) :=
  exists_dense_isGδ_seq_strongMin_tendsto hf_proper hf_lsc hf_epi
    hG.toPerturbationSpace_of_addCommGroup

end ReciprocalNatTop

/-! ### 3. Radial Bumps, the `BUC(X)` Perturbation Space, and Continuous `ε`-Argmin Selections -/

section RadialBump

/-- Radial bump function `u_{a,β,γ}(x)` centered at `a : X`, equal to `(β / γ) * dist x a` on the
closed ball `Metric.closedBall a γ` and saturated at `β` outside it. -/
noncomputable def radialBump {X : Type*} [PseudoMetricSpace X]
    (a : X) (β γ : ℝ) (x : X) : ℝ :=
  if dist x a ≤ γ then (β / γ) * dist x a else β

/-- Unfolding characterization of `radialBump`. -/
theorem radialBump_def {X : Type*} [PseudoMetricSpace X] (a : X) (β γ : ℝ) (x : X) :
    radialBump a β γ x = if dist x a ≤ γ then (β / γ) * dist x a else β := by
  rfl

/-- Inside `Metric.closedBall a γ`, `radialBump a β γ x` equals `(β / γ) * dist x a`. -/
theorem radialBump_of_le {X : Type*} [PseudoMetricSpace X] {a x : X} {β γ : ℝ}
    (hx : dist x a ≤ γ) :
    radialBump a β γ x = (β / γ) * dist x a := by
  rw [radialBump_def]
  simp only [hx, ↓reduceIte]

/-- Strictly outside `Metric.closedBall a γ`, `radialBump a β γ x` equals `β`. -/
theorem radialBump_of_gt {X : Type*} [PseudoMetricSpace X] {a x : X} {β γ : ℝ}
    (hx : γ < dist x a) :
    radialBump a β γ x = β := by
  rw [radialBump_def]
  simp only [hx.not_ge, ↓reduceIte]

/-- For `0 ≤ β` and `0 < γ`, `radialBump a β γ x` coincides with `min ((β / γ) * dist x a) β`. -/
theorem radialBump_eq_min {X : Type*} [PseudoMetricSpace X] {a : X} {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (x : X) :
    radialBump a β γ x = min ((β / γ) * dist x a) β := by
  have hdiv : 0 ≤ β / γ := div_nonneg hβ hγ.le
  rw [radialBump_def]
  split_ifs with hx
  · symm
    refine min_eq_left ?_
    calc
      (β / γ) * dist x a ≤ (β / γ) * γ := mul_le_mul_of_nonneg_left hx hdiv
      _ = β := div_mul_cancel₀ β hγ.ne'
  · symm
    refine min_eq_right ?_
    have hlt : γ ≤ dist x a := le_of_not_ge hx
    calc
      β = (β / γ) * γ := (div_mul_cancel₀ β hγ.ne').symm
      _ ≤ (β / γ) * dist x a := mul_le_mul_of_nonneg_left hlt hdiv

/-- At the center `a` and for `0 ≤ γ`, `radialBump a β γ a = 0`. -/
theorem radialBump_self {X : Type*} [PseudoMetricSpace X] (a : X) (β : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    radialBump a β γ a = 0 := by
  have hle : dist a a ≤ γ := by simpa using hγ
  rw [radialBump_of_le hle, dist_self, mul_zero]

/-- Nonnegativity of `radialBump a β γ` when `0 ≤ β` and `0 ≤ γ`. -/
theorem radialBump_nonneg {X : Type*} [PseudoMetricSpace X] {a : X} {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : X) :
    0 ≤ radialBump a β γ x := by
  rw [radialBump_def]
  split_ifs with _
  · exact mul_nonneg (div_nonneg hβ hγ) dist_nonneg
  · exact hβ

/-- Upper bound `radialBump a β γ x ≤ β` when `0 ≤ β` and `0 < γ`. -/
theorem radialBump_le {X : Type*} [PseudoMetricSpace X] {a : X} {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (x : X) :
    radialBump a β γ x ≤ β :=
  (radialBump_eq_min hβ hγ x).trans_le (min_le_right _ _)

/-- Uniform continuity of `radialBump a β γ` on any pseudometric space for `0 ≤ β` and `0 < γ`. -/
theorem uniformContinuous_radialBump {X : Type*} [PseudoMetricSpace X] {a : X} {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) :
    UniformContinuous (radialBump a β γ) := by
  have hfun : radialBump a β γ = fun x ↦ min ((β / γ) * dist x a) β :=
    funext (radialBump_eq_min hβ hγ)
  rw [hfun]
  have hlip_scaled : LipschitzWith (Real.toNNReal (β / γ)) (fun x : X ↦ (β / γ) * dist x a) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (div_nonneg hβ hγ.le), Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg hβ hγ.le)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y a) (div_nonneg hβ hγ.le)
  exact (hlip_scaled.min_const β).uniformContinuous

/-- Bundled element of `BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ` representing the
radial bump `radialBump a β γ` for `0 < β` and `0 < γ`. -/
noncomputable def radialBumpBUC {X : Type*} [PseudoMetricSpace X] (a : X) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) :
    BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ :=
  bucOf (radialBump a β γ) (uniformContinuous_radialBump hβ.le hγ)
    ⟨β, fun x ↦ by
      rw [abs_of_nonneg (radialBump_nonneg hβ.le hγ.le x)]
      exact radialBump_le hβ.le hγ x⟩

/-- Unfolding characterization of `radialBumpBUC`. -/
theorem radialBumpBUC_def {X : Type*} [PseudoMetricSpace X] (a : X) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) :
    radialBumpBUC a hβ hγ =
      bucOf (radialBump a β γ) (uniformContinuous_radialBump hβ.le hγ)
        ⟨β, fun x ↦ by
          rw [abs_of_nonneg (radialBump_nonneg hβ.le hγ.le x)]
          exact radialBump_le hβ.le hγ x⟩ := by
  rfl

@[simp, grind =]
theorem radialBumpBUC_coe_apply {X : Type*} [PseudoMetricSpace X] (a : X) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (x : X) :
    ((radialBumpBUC a hβ hγ : X →ᵇ ℝ) x) = radialBump a β γ x := by
  rw [radialBumpBUC_def, bucOf_coe_apply]

/-- Supremum norm bound `‖radialBumpBUC a hβ hγ‖ ≤ β`. -/
theorem norm_radialBumpBUC_le {X : Type*} [PseudoMetricSpace X] (a : X) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) :
    ‖radialBumpBUC a hβ hγ‖ ≤ β := by
  rw [← ClosedSubmodule.norm_coe]
  refine (BoundedContinuousFunction.norm_le hβ.le).mpr fun x ↦ ?_
  rw [radialBumpBUC_coe_apply, Real.norm_eq_abs, abs_of_nonneg (radialBump_nonneg hβ.le hγ.le x)]
  exact radialBump_le hβ.le hγ x

end RadialBump

section BUCPerturbationSpace

/-- Parameter-independent evaluation of `g ∈ BUC(X)` on `P × X`, ignoring `p : P`. -/
def bucPerturbationEval (P : Type*) {X : Type*} [UniformSpace X]
    (g : BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ) (_ : P) (x : X) : ℝ :=
  (g : X →ᵇ ℝ) x

/-- Unfolding characterization of `bucPerturbationEval`. -/
theorem bucPerturbationEval_def (P : Type*) {X : Type*} [UniformSpace X]
    (g : BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ) (p : P) (x : X) :
    bucPerturbationEval P g p x = (g : X →ᵇ ℝ) x := by
  rfl

@[simp, grind =]
theorem bucPerturbationEval_apply (P : Type*) {X : Type*} [UniformSpace X]
    (g : BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ) (p : P) (x : X) :
    bucPerturbationEval P g p x = (g : X →ᵇ ℝ) x := by
  rfl

/-- For any family `f : P → X → EReal` of proper bounded-below functions on metric spaces `P` and
`X`, the Banach space `BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ` with
parameter-independent evaluation `bucPerturbationEval P` is a perturbation space for `f`. -/
theorem isPerturbationSpace_buc {P X : Type*} [MetricSpace P] [MetricSpace X]
    {f : P → X → EReal} (hf_proper : ∀ p, IsProperBddBelow (f p)) :
    IsPerturbationSpace f (bucPerturbationEval P (X := X)) where
  dist_add_right g₁ g₂ h := dist_add_right g₁ g₂ h
  eval_zero _ _ := rfl
  eval_add _ _ _ _ := rfl
  eval_smul c g _ x := by
    simp [NNReal.smul_def]
  uniformContinuous g _ :=
    (BoundedContinuousFunction.mem_uniformContinuousSubmodule (g : X →ᵇ ℝ)).mp g.2
  bounded g _ :=
    ⟨‖(g : X →ᵇ ℝ)‖, fun x ↦ (Real.norm_eq_abs _).symm.trans_le ((g : X →ᵇ ℝ).norm_coe_le_norm x)⟩
  continuous_buc g _ ε hε :=
    ⟨1, one_pos, fun _ _ _ ↦ by simpa using hε⟩
  lipschitz_eval _ :=
    ⟨1, one_pos, fun g₁ g₂ x ↦ by
      rw [one_mul]
      exact (Real.dist_eq _ _).symm.trans_le
        (BoundedContinuousFunction.dist_coe_le_dist (f := (g₁ : X →ᵇ ℝ)) (g := (g₂ : X →ᵇ ℝ)) x)⟩
  perturbs p ε hε g := by
    let fg : X → EReal := fun x ↦ f p x + ((g : X →ᵇ ℝ) x : EReal)
    have hfg_proper : IsProperBddBelow fg :=
      (hf_proper p).add_bounded
        ⟨‖(g : X →ᵇ ℝ)‖,
          fun x ↦ (Real.norm_eq_abs _).symm.trans_le ((g : X →ᵇ ℝ).norm_coe_le_norm x)⟩
    have hε8 : 0 < ε / 8 := by positivity
    obtain ⟨a, ha⟩ := epsArgmin_nonempty hfg_proper hε8
    have hβ : 0 < ε / 2 := half_pos hε
    have hγ : 0 < ε / 4 := by positivity
    let u := radialBumpBUC a hβ hγ
    let g' := g + u
    refine ⟨ε / 4, hγ, g', ?_, ?_⟩
    · have hdist_eq : dist g g' = ‖u‖ := by
        dsimp [g']
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
        rfl
      exact (hdist_eq.trans_le (norm_radialBumpBUC_le a hβ hγ)).trans_lt (half_lt_self hε)
    · let fg' : X → EReal := fun x ↦ f p x + (bucPerturbationEval P g' p x : EReal)
      have hfg'_eq : ∀ x : X, fg' x = fg x + (radialBump a (ε / 2) (ε / 4) x : EReal) := by
        intro x
        dsimp [fg', fg, g', u]
        rw [bucPerturbationEval_apply, AddMemClass.coe_add,
          add_apply, radialBumpBUC_coe_apply]
        exact (ereal_add_coe_add_coe_local (f p x) ((g : X →ᵇ ℝ) x)
          (radialBump a (ε / 2) (ε / 4) x)).symm
      have hsub : epsArgmin fg' (ε / 4) ⊆ Metric.closedBall a (ε / 4) := by
        intro x hx
        rw [Metric.mem_closedBall]
        by_contra! hgt
        let v : ℝ := (⨅ y, fg y).toReal
        have hv : ((v : ℝ) : EReal) = ⨅ y, fg y := hfg_proper.coe_toReal_iInf
        have hfg'_a : fg' a ≤ ((v + ε / 8 : ℝ) : EReal) := by
          rw [hfg'_eq a, radialBump_self a (ε / 2) hγ.le, EReal.coe_zero, add_zero,
            EReal.coe_add, hv]
          exact mem_epsArgmin_iff.mp ha
        have hinf_fg' : (⨅ y, fg' y) ≤ ((v + ε / 8 : ℝ) : EReal) :=
          (iInf_le fg' a).trans hfg'_a
        have hfg'_x_upper : fg' x ≤ ((v + 3 * ε / 8 : ℝ) : EReal) := by
          calc
            fg' x ≤ (⨅ y, fg' y) + ((ε / 4 : ℝ) : EReal) := mem_epsArgmin_iff.mp hx
            _ ≤ ((v + ε / 8 : ℝ) : EReal) + ((ε / 4 : ℝ) : EReal) := add_le_add hinf_fg' le_rfl
            _ = ((v + 3 * ε / 8 : ℝ) : EReal) := by
              rw [← EReal.coe_add]
              congr 1
              ring
        have hfg'_x_lower : ((v + ε / 2 : ℝ) : EReal) ≤ fg' x := by
          rw [hfg'_eq x, radialBump_of_gt hgt, EReal.coe_add, hv]
          exact add_le_add (iInf_le fg x) le_rfl
        have hcontra : v + ε / 2 ≤ v + 3 * ε / 8 :=
          EReal.coe_le_coe_iff.mp (hfg'_x_lower.trans hfg'_x_upper)
        linarith
      have hed : Metric.ediam (epsArgmin fg' (ε / 4)) ≤ ENNReal.ofReal (2 * (ε / 4)) :=
        ediam_le_of_subset_closedBall hsub hγ.le
      refine hed.trans_lt ?_
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

end BUCPerturbationSpace

section ContinuousSelection

/-- Generic `ContinuousOn` selection of `ε`-argmin maps: for any uniformly epi-continuous family
`f : P → X → EReal` of proper, bounded-below, lower semicontinuous objectives on a complete metric
space `X`, any countable dense subset `W ⊆ P`, and any `ε > 0`, there exist a dense `G_δ` subset
`V ⊆ P` containing `W` and a map `ψ : P → X` continuous on `V` such that `ψ p ∈ epsArgmin (f p) ε`
for every `p ∈ V`. -/
theorem exists_dense_isGδ_continuousOn_epsArgmin_selection {P X : Type*}
    [MetricSpace P] [MetricSpace X] [CompleteSpace X] {f : P → X → EReal}
    (hf_proper : ∀ p, IsProperBddBelow (f p))
    (hf_lsc : ∀ p, LowerSemicontinuous (f p))
    (hf_epi : IsUniformlyEpiContinuous f)
    {W : Set P} (hW_count : W.Countable) (hW_dense : Dense W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set P, IsGδ V ∧ Dense V ∧ W ⊆ V ∧
      ∃ ψ : P → X, ContinuousOn ψ V ∧ ∀ p ∈ V, ψ p ∈ epsArgmin (f p) ε := by
  obtain ⟨G_set, _, hG_dense, hmain⟩ :=
    exists_dense_isGδ_parametric_strongMin hf_proper hf_lsc hf_epi
      (isPerturbationSpace_buc (P := P) hf_proper) hW_count hW_dense
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨g, hg_ball, hg_mem⟩ := Metric.dense_iff.mp hG_dense 0 (ε / 3) hε3
  have hnorm : ‖(g : X →ᵇ ℝ)‖ < ε / 3 := by
    rw [ClosedSubmodule.norm_coe, ← dist_zero_right]
    exact Metric.mem_ball.mp hg_ball
  obtain ⟨V, hV_gδ, hV_dense, hW_sub, ψ, hψ_min, _, _, hψ_cont, _, _, _⟩ := hmain g hg_mem
  refine ⟨V, hV_gδ, hV_dense, hW_sub, ψ, hψ_cont, fun p hp ↦ ?_⟩
  have hfg_lsc : LowerSemicontinuous (fun y ↦ f p y + ((g : X →ᵇ ℝ) y : EReal)) :=
    lowerSemicontinuous_add_coe (hf_lsc p) (g : X →ᵇ ℝ).continuous
  have hmem_fg : ψ p ∈ epsArgmin (fun y ↦ f p y + ((g : X →ᵇ ℝ) y : EReal)) (ε / 3) :=
    (hψ_min p hp).mem_epsArgmin hfg_lsc hε3.le
  exact epsArgmin_add_bcf_subset (hf_proper p) (g : X →ᵇ ℝ) hnorm hmem_fg

/-- Generic continuous selection of `ε`-argmin maps: for any uniformly epi-continuous family
`f : P → X → EReal` of proper, bounded-below, lower semicontinuous objectives on a complete metric
space `X`, any countable dense subset `W ⊆ P`, and any `ε > 0`, there exist a dense `G_δ` subset
`V ⊆ P` containing `W` and a continuous map `φ : V → X` such that `φ p ∈ epsArgmin (f p.1) ε` for
every `p : V`. -/
theorem exists_dense_isGδ_continuous_epsArgmin_selection {P X : Type*}
    [MetricSpace P] [MetricSpace X] [CompleteSpace X] {f : P → X → EReal}
    (hf_proper : ∀ p, IsProperBddBelow (f p))
    (hf_lsc : ∀ p, LowerSemicontinuous (f p))
    (hf_epi : IsUniformlyEpiContinuous f)
    {W : Set P} (hW_count : W.Countable) (hW_dense : Dense W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set P, IsGδ V ∧ Dense V ∧ W ⊆ V ∧
      ∃ φ : V → X, Continuous φ ∧ ∀ p : V, φ p ∈ epsArgmin (f p.1) ε := by
  obtain ⟨V, hV_gδ, hV_dense, hW_sub, ψ, hψ_cont, hψ_mem⟩ :=
    exists_dense_isGδ_continuousOn_epsArgmin_selection
      hf_proper hf_lsc hf_epi hW_count hW_dense hε
  exact ⟨V, hV_gδ, hV_dense, hW_sub, V.domRestrict ψ,
    continuousOn_iff_continuous_domRestrict.mp hψ_cont, fun p ↦ hψ_mem p.1 p.2⟩

/-- On a countable metric parameter space `P`, every uniformly epi-continuous family of proper,
bounded-below, lower semicontinuous objectives on a complete metric space `X` admits a globally
continuous `ε`-argmin selection `φ : P → X` for every `ε > 0`. -/
theorem exists_continuous_epsArgmin_selection_of_countable {P X : Type*}
    [MetricSpace P] [Countable P] [MetricSpace X] [CompleteSpace X] {f : P → X → EReal}
    (hf_proper : ∀ p, IsProperBddBelow (f p))
    (hf_lsc : ∀ p, LowerSemicontinuous (f p))
    (hf_epi : IsUniformlyEpiContinuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : P → X, Continuous φ ∧ ∀ p : P, φ p ∈ epsArgmin (f p) ε := by
  obtain ⟨V, _, _, hV_univ, ψ, hψ_cont, hψ_mem⟩ :=
    exists_dense_isGδ_continuousOn_epsArgmin_selection
      hf_proper hf_lsc hf_epi Set.countable_univ dense_univ hε
  have hV : V = Set.univ := eq_univ_of_univ_subset hV_univ
  subst hV
  exact ⟨ψ, continuousOn_univ.mp hψ_cont, fun p ↦ hψ_mem p trivial⟩

end ContinuousSelection

end Papers.arxiv_2410_09526
