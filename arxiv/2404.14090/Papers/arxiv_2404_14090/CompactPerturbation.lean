module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, Florian G. Martin,
   "Well-posedness and long-term behaviour of buffered flows in infinite networks",
   arXiv:2404.14090, https://arxiv.org/abs/2404.14090. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Semigroups.Defs
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Data.EReal.Operations

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Graph-Norm Resolvent Perturbations of Semigroup Generators

This module formalizes the Banach-space Desch--Schappacher resolvent and dissipative compact
perturbation theory under standard Lean axioms:

1. **Graph-norm Banach space and resolvent embeddings**: `GraphDomain A` equips `A.domain` with
   `‖x‖ = ‖A x.val‖ + ‖(x.val : X)‖`, forming a Banach space whenever `A.IsClosed` and supporting
   `graphInclusion`, `graphAction`, `resolventToGraph`, `resolventOnGraph`, and `perturbByGraphCLM`.
2. **High-frequency graph-norm resolvent estimates and Neumann series**: uniform boundedness of
   `μ • R(μ, A)` on `[μ₀, ∞)` yields uniform boundedness of `resolventToGraph`, `O(1 / μ)` decay of
   `resolventOnGraph`, strong decay on dense domains, and `‖R(μ, A) B‖ → 0` for compact `B`,
   producing convergent Neumann series for `R(μ, A + B)` at all sufficiently large `μ`.
3. **Dissipative compact perturbation theorem**: contractive generation for dissipative
   `perturbByGraphCLM A B`.

(Ordered-Banach, dispersive, stochastic, and `C(K, ℝ)` compact perturbation results live in
`Papers.«arxiv-2404.14090».PositiveCompactPerturbation`.)

## Main declarations

* `Papers.«arxiv-2404.14090».GraphDomain`, `Papers.«arxiv-2404.14090».GraphDomain.completeSpace`,
  `Papers.«arxiv-2404.14090».isClosed_of_resolventSet_nonempty`,
  `Papers.«arxiv-2404.14090».graphInclusion`, `Papers.«arxiv-2404.14090».graphAction`,
  `Papers.«arxiv-2404.14090».resolventToGraph`, `Papers.«arxiv-2404.14090».resolventOnGraph`,
  `Papers.«arxiv-2404.14090».perturbByGraphCLM`
* `Papers.«arxiv-2404.14090».exists_norm_resolventToGraph_le`,
  `Papers.«arxiv-2404.14090».limsup_norm_resolventToGraph_lt_top`,
  `Papers.«arxiv-2404.14090».norm_resolventOnGraph_le`,
  `Papers.«arxiv-2404.14090».tendsto_norm_resolventOnGraph_atTop`,
  `Papers.«arxiv-2404.14090».resolvent_estimates_graphDomain`,
  `Papers.«arxiv-2404.14090».tendsto_norm_resolventToGraph_comp_atTop`,
  `Papers.«arxiv-2404.14090».exists_resolventSet_perturbByGraphCLM`
* `Papers.«arxiv-2404.14090».exists_contractionSemigroup_perturbByGraphCLM`

## Source correspondence

* Section 3 (`\label{section:relatively-compact-perturbations-of-semigroup-generators}`):
  - Proposition 3.1 (`\label{prop:resolvent-set-perturbation}`):
    `tendsto_norm_resolventToGraph_comp_atTop`, `exists_resolventSet_perturbByGraphCLM`.
  - Lemma 3.2 (`\label{lemma:resolvent-estimates}`):
    `exists_norm_resolventToGraph_le`, `limsup_norm_resolventToGraph_lt_top`,
    `norm_resolventOnGraph_le`, `tendsto_norm_resolventOnGraph_atTop`,
    `resolvent_estimates_graphDomain`.
  - Theorem 3.3 (`\label{theorem:compact-perturbation-dissipative}`):
    `exists_contractionSemigroup_perturbByGraphCLM`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2404_14090

open TauCeti.Semigroups

/-! ### Section 1: Graph-norm Banach space and domain-preserving perturbations -/

section GraphDomain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The domain `A.domain` of a partial linear operator `A : X →ₗ.[ℝ] X` equipped with the graph
norm `‖x‖ = ‖A x.val‖ + ‖(x.val : X)‖`. -/
structure GraphDomain (A : X →ₗ.[ℝ] X) where
  /-- Underlying element of `A.domain`. -/
  val : A.domain

namespace GraphDomain

variable {A : X →ₗ.[ℝ] X}

instance instCoeOut : CoeOut (GraphDomain A) X := ⟨fun x ↦ (x.val : X)⟩

@[ext]
theorem ext {x y : GraphDomain A} (h : (x : X) = (y : X)) : x = y := by
  cases x; cases y; congr 1; exact Subtype.ext h

@[simp, grind =] theorem coe_mk (u : A.domain) : ((⟨u⟩ : GraphDomain A) : X) = (u : X) := rfl
theorem coe_mem_domain (x : GraphDomain A) : (x : X) ∈ A.domain := x.val.2

/-- Equivalence between `GraphDomain A` and `A.domain`. -/
def equiv (A : X →ₗ.[ℝ] X) : GraphDomain A ≃ A.domain :=
  ⟨val, fun u ↦ ⟨u⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instAddCommGroup : AddCommGroup (GraphDomain A) := (equiv A).addCommGroup

/-- Additive equivalence between `GraphDomain A` and `A.domain`. -/
def addEquiv (A : X →ₗ.[ℝ] X) : GraphDomain A ≃+ A.domain :=
  { equiv A with map_add' := fun _ _ ↦ rfl }

instance instModule : Module ℝ (GraphDomain A) := (addEquiv A).module ℝ

@[simp, grind =] theorem val_zero : (0 : GraphDomain A).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : GraphDomain A) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_sub (x y : GraphDomain A) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_neg (x : GraphDomain A) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_smul (c : ℝ) (x : GraphDomain A) : (c • x).val = c • x.val := rfl
@[simp, grind =] theorem coe_zero : ((0 : GraphDomain A) : X) = 0 := rfl
@[simp, grind =]
theorem coe_add (x y : GraphDomain A) : ((x + y : GraphDomain A) : X) = (x : X) + (y : X) := rfl
@[simp, grind =]
theorem coe_sub (x y : GraphDomain A) : ((x - y : GraphDomain A) : X) = (x : X) - (y : X) := rfl
@[simp, grind =] theorem coe_neg (x : GraphDomain A) : ((-x : GraphDomain A) : X) = -(x : X) := rfl
@[simp, grind =]
theorem coe_smul (c : ℝ) (x : GraphDomain A) : ((c • x : GraphDomain A) : X) = c • (x : X) := rfl

instance instNorm : Norm (GraphDomain A) := ⟨fun x ↦ ‖A x.val‖ + ‖(x : X)‖⟩

theorem norm_def (x : GraphDomain A) : ‖x‖ = ‖A x.val‖ + ‖(x : X)‖ := rfl

/-- Core normed-space axioms for `GraphDomain A`. -/
theorem normedSpaceCore (A : X →ₗ.[ℝ] X) : NormedSpace.Core ℝ (GraphDomain A) where
  norm_nonneg x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  norm_smul c x := by
    change ‖A (c • x.val)‖ + ‖c • (x : X)‖ = ‖c‖ * (‖A x.val‖ + ‖(x : X)‖)
    rw [LinearPMap.map_smul, norm_smul, norm_smul, mul_add]
  norm_triangle x y := by
    change ‖A (x.val + y.val)‖ + ‖(x : X) + (y : X)‖ ≤
      (‖A x.val‖ + ‖(x : X)‖) + (‖A y.val‖ + ‖(y : X)‖)
    rw [A.map_add]
    linarith [norm_add_le (A x.val) (A y.val), norm_add_le (x : X) (y : X)]
  norm_eq_zero_iff x := by
    rw [norm_def]
    refine ⟨fun h ↦ ext ?_, fun h ↦ by subst h; simp⟩
    exact norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (A x.val)]) (norm_nonneg _))

instance instNormedAddCommGroup : NormedAddCommGroup (GraphDomain A) :=
  NormedAddCommGroup.ofCore (normedSpaceCore A)

instance instNormedSpace : NormedSpace ℝ (GraphDomain A) :=
  NormedSpace.ofCore (normedSpaceCore A)

theorem norm_coe_le (x : GraphDomain A) : ‖(x : X)‖ ≤ ‖x‖ := by
  rw [norm_def]; linarith [norm_nonneg (A x.val)]

theorem norm_apply_le (x : GraphDomain A) : ‖A x.val‖ ≤ ‖x‖ := by
  rw [norm_def]; linarith [norm_nonneg (x : X)]

/-- If `X` is complete and `A` has closed graph, then `GraphDomain A` is a Banach space. -/
theorem completeSpace [CompleteSpace X] (hA : A.IsClosed) : CompleteSpace (GraphDomain A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hux : CauchySeq (fun n ↦ (u n : X)) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd : ‖u m - u n‖ < ε := by simpa only [dist_eq_norm] using hN m hm n hn
      rw [dist_eq_norm, ← coe_sub]; exact (norm_coe_le (u m - u n)).trans_lt hd
  have huA : CauchySeq (fun n ↦ A (u n).val) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd : ‖u m - u n‖ < ε := by simpa only [dist_eq_norm] using hN m hm n hn
      rw [dist_eq_norm, ← A.map_sub, ← val_sub]; exact (norm_apply_le (u m - u n)).trans_lt hd
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hux
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete huA
  obtain ⟨hmem, hAx⟩ := hA.mem_domain_of_tendsto (fun n ↦ (u n).coe_mem_domain) hx hy
  refine ⟨⟨⟨x, hmem⟩⟩, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hlim : Tendsto (fun n ↦ ‖A (u n).val - y‖ + ‖(u n : X) - x‖) atTop (𝓝 0) := by
    rw [← add_zero (0 : ℝ)]
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hy).add (tendsto_iff_norm_sub_tendsto_zero.mp hx)
  refine hlim.congr fun n ↦ ?_
  rw [norm_def, val_sub, A.map_sub, Submodule.coe_sub, hAx]

private instance instCompleteSpaceOfFact [CompleteSpace X] [Fact A.IsClosed] :
    CompleteSpace (GraphDomain A) := completeSpace Fact.out

end GraphDomain

/-- Any partial linear operator on a normed space with nonempty resolvent set is closed. -/
theorem isClosed_of_resolventSet_nonempty {A : X →ₗ.[ℝ] X} (hne : A.resolventSet.Nonempty) :
    A.IsClosed := by
  obtain ⟨μ, hμ⟩ := hne
  have hR := LinearPMap.isResolventAt_iff_forall_mem_graph.mp (A.isResolventAt_resolvent hμ)
  have hgraph : (A.graph : Set (X × X)) = {p : X × X | A.resolvent μ (μ • p.1 - p.2) = p.1} := by
    ext ⟨x, y⟩
    refine ⟨fun hp ↦ hR.2 (x, y) hp, fun heq ↦ ?_⟩
    change A.resolvent μ (μ • x - y) = x at heq
    have hmem := hR.1 (μ • x - y)
    have hpair : (A.resolvent μ (μ • x - y), μ • A.resolvent μ (μ • x - y) - (μ • x - y)) =
        (x, y) := Prod.ext heq (by rw [heq, sub_sub_cancel])
    rwa [hpair] at hmem
  rw [LinearPMap.IsClosed, hgraph]
  exact isClosed_eq
    ((A.resolvent μ).continuous.comp ((continuous_fst.const_smul μ).sub continuous_snd))
    continuous_fst

/-- Continuous linear inclusion `GraphDomain A →L[ℝ] X` sending `x ↦ (x : X)`. -/
def graphInclusion (A : X →ₗ.[ℝ] X) : GraphDomain A →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x : GraphDomain A ↦ (x : X), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by rw [one_mul]; exact x.norm_coe_le

@[simp, grind =]
theorem graphInclusion_apply (A : X →ₗ.[ℝ] X) (x : GraphDomain A) :
    graphInclusion A x = (x : X) := rfl

theorem norm_graphInclusion_le (A : X →ₗ.[ℝ] X) : ‖graphInclusion A‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous linear operator `GraphDomain A →L[ℝ] X` evaluating `x ↦ A x.val`. -/
def graphAction (A : X →ₗ.[ℝ] X) : GraphDomain A →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x : GraphDomain A ↦ A x.val
      map_add' := fun x y ↦ A.map_add x.val y.val
      map_smul' := fun c x ↦ A.map_smul c x.val }
    1 fun x ↦ by rw [one_mul]; exact x.norm_apply_le

@[simp, grind =]
theorem graphAction_apply (A : X →ₗ.[ℝ] X) (x : GraphDomain A) :
    graphAction A x = A x.val := rfl

theorem norm_graphAction_le (A : X →ₗ.[ℝ] X) : ‖graphAction A‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise graph-norm bound on `⟨A.resolvent μ x, ...⟩`. -/
theorem norm_resolventToGraph_raw_le (A : X →ₗ.[ℝ] X) (μ : ℝ) (hμ : μ ∈ A.resolventSet)
    (x : X) :
    ‖(⟨⟨A.resolvent μ x, A.resolvent_mem_domain hμ x⟩⟩ : GraphDomain A)‖ ≤
      ((|μ| + 1) * ‖A.resolvent μ‖ + 1) * ‖x‖ := by
  rw [GraphDomain.norm_def, GraphDomain.coe_mk, A.apply_resolvent hμ x]
  have h1 : ‖μ • A.resolvent μ x - x‖ ≤ |μ| * ‖A.resolvent μ x‖ + ‖x‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  have h2 : (|μ| + 1) * ‖A.resolvent μ x‖ ≤ (|μ| + 1) * (‖A.resolvent μ‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left ((A.resolvent μ).le_opNorm x) (by positivity)
  linarith

/-- The resolvent `R(μ, A)` viewed as a continuous linear map `X →L[ℝ] GraphDomain A`. -/
def resolventToGraph (A : X →ₗ.[ℝ] X) (μ : ℝ) (hμ : μ ∈ A.resolventSet) :
    X →L[ℝ] GraphDomain A :=
  LinearMap.mkContinuous
    { toFun := fun x : X ↦ (⟨⟨A.resolvent μ x, A.resolvent_mem_domain hμ x⟩⟩ : GraphDomain A)
      map_add' := fun x y ↦ GraphDomain.ext (map_add (A.resolvent μ) x y)
      map_smul' := fun c x ↦ GraphDomain.ext (map_smul (A.resolvent μ) c x) }
    ((|μ| + 1) * ‖A.resolvent μ‖ + 1) (norm_resolventToGraph_raw_le A μ hμ)

@[simp, grind =]
theorem val_resolventToGraph_apply (A : X →ₗ.[ℝ] X) (μ : ℝ) (hμ : μ ∈ A.resolventSet) (x : X) :
    (resolventToGraph A μ hμ x).val = ⟨A.resolvent μ x, A.resolvent_mem_domain hμ x⟩ := rfl

@[simp, grind =]
theorem coe_resolventToGraph_apply (A : X →ₗ.[ℝ] X) (μ : ℝ) (hμ : μ ∈ A.resolventSet) (x : X) :
    ((resolventToGraph A μ hμ x : GraphDomain A) : X) = A.resolvent μ x := rfl

@[simp]
theorem graphInclusion_comp_resolventToGraph (A : X →ₗ.[ℝ] X) (μ : ℝ) (hμ : μ ∈ A.resolventSet) :
    graphInclusion A ∘L resolventToGraph A μ hμ = A.resolvent μ := by ext x; rfl

theorem graphAction_resolventToGraph_apply (A : X →ₗ.[ℝ] X) (μ : ℝ) (hμ : μ ∈ A.resolventSet)
    (x : X) :
    graphAction A (resolventToGraph A μ hμ x) = μ • A.resolvent μ x - x := by
  rw [graphAction_apply, val_resolventToGraph_apply, A.apply_resolvent hμ x]

/-- The resolvent `R(μ, A)` restricted to `GraphDomain A →L[ℝ] GraphDomain A`. -/
def resolventOnGraph (A : X →ₗ.[ℝ] X) (μ : ℝ) (hμ : μ ∈ A.resolventSet) :
    GraphDomain A →L[ℝ] GraphDomain A :=
  resolventToGraph A μ hμ ∘L graphInclusion A

theorem resolventOnGraph_def (A : X →ₗ.[ℝ] X) (μ : ℝ) (hμ : μ ∈ A.resolventSet) :
    resolventOnGraph A μ hμ = resolventToGraph A μ hμ ∘L graphInclusion A := rfl

@[simp, grind =]
theorem coe_resolventOnGraph_apply (A : X →ₗ.[ℝ] X) (μ : ℝ) (hμ : μ ∈ A.resolventSet)
    (x : GraphDomain A) :
    ((resolventOnGraph A μ hμ x : GraphDomain A) : X) = A.resolvent μ (x : X) := rfl

/-- A continuous linear map `B : GraphDomain A →L[ℝ] X` viewed as a partial linear map on `X` with
domain `A.domain`. -/
def graphCLMToPMap (A : X →ₗ.[ℝ] X) (B : GraphDomain A →L[ℝ] X) : X →ₗ.[ℝ] X where
  domain := A.domain
  toFun :=
    { toFun x := B ⟨x⟩
      map_add' x y := B.map_add ⟨x⟩ ⟨y⟩
      map_smul' c x := B.map_smul c ⟨x⟩ }

@[simp]
theorem graphCLMToPMap_domain (A : X →ₗ.[ℝ] X) (B : GraphDomain A →L[ℝ] X) :
    (graphCLMToPMap A B).domain = A.domain := rfl

@[simp, grind =]
theorem graphCLMToPMap_apply (A : X →ₗ.[ℝ] X) (B : GraphDomain A →L[ℝ] X) (x : A.domain) :
    graphCLMToPMap A B x = B ⟨x⟩ := rfl

/-- The perturbed partial linear operator `A + B : X →ₗ.[ℝ] X` with domain `A.domain` and action
`x ↦ A x + B ⟨x⟩`, for `B : GraphDomain A →L[ℝ] X`. -/
def perturbByGraphCLM (A : X →ₗ.[ℝ] X) (B : GraphDomain A →L[ℝ] X) : X →ₗ.[ℝ] X where
  domain := A.domain
  toFun :=
    { toFun x := A x + B ⟨x⟩
      map_add' x y := by
        change A (x + y) + B ⟨x + y⟩ = (A x + B ⟨x⟩) + (A y + B ⟨y⟩)
        rw [A.map_add, show (⟨x + y⟩ : GraphDomain A) = ⟨x⟩ + ⟨y⟩ from rfl, B.map_add]; abel
      map_smul' c x := by
        change A (c • x) + B ⟨c • x⟩ = c • (A x + B ⟨x⟩)
        rw [LinearPMap.map_smul, show (⟨c • x⟩ : GraphDomain A) = c • ⟨x⟩ from rfl, B.map_smul,
          smul_add] }

@[simp]
theorem perturbByGraphCLM_domain (A : X →ₗ.[ℝ] X) (B : GraphDomain A →L[ℝ] X) :
    (perturbByGraphCLM A B).domain = A.domain := rfl

@[simp, grind =]
theorem perturbByGraphCLM_apply (A : X →ₗ.[ℝ] X) (B : GraphDomain A →L[ℝ] X) (x : A.domain) :
    perturbByGraphCLM A B x = A x + B ⟨x⟩ := rfl

theorem perturbByGraphCLM_eq_add (A : X →ₗ.[ℝ] X) (B : GraphDomain A →L[ℝ] X) :
    perturbByGraphCLM A B = A + graphCLMToPMap A B := by
  refine LinearPMap.ext (by simp [LinearPMap.add_domain]) fun x hx hy ↦ ?_
  rw [LinearPMap.add_apply]; rfl

@[simp]
theorem perturbByGraphCLM_zero (A : X →ₗ.[ℝ] X) : perturbByGraphCLM A 0 = A := by
  refine LinearPMap.ext rfl fun x hx _ ↦ ?_
  change A ⟨x, hx⟩ + 0 = A ⟨x, hx⟩; exact add_zero _

end GraphDomain

/-! ### Section 2: High-frequency graph-norm resolvent estimates -/

section ResolventEstimates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every strongly continuous semigroup generator admits a positive half-line `[μ₀, ∞)` inside its
resolvent set on which `‖μ • R(μ, A)‖` is uniformly bounded above. -/
theorem exists_resolvent_ray_bddAbove [CompleteSpace X] (S : StronglyContinuousSemigroup X) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ Set.Ici μ₀ ⊆ S.generator.resolventSet ∧
      BddAbove ((fun μ : ℝ ↦ ‖μ • S.generator.resolvent μ‖) '' Set.Ici μ₀) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let μ₀ : ℝ := max ω 0 + 1
  have hμ₀_pos : 0 < μ₀ := by positivity [le_max_right ω 0]
  have hM0 : 0 ≤ M := zero_le_one.trans hb.one_le
  refine ⟨μ₀, hμ₀_pos, fun μ hμ ↦ S.mem_resolventSet_generator hb ?_, ⟨M * μ₀, ?_⟩⟩
  · linarith [le_max_left ω 0, show max ω 0 + 1 ≤ μ from hμ]
  · rintro _ ⟨μ, hμ, rfl⟩
    have hω : ω ≤ max ω 0 := le_max_left ω 0
    have hμ' : max ω 0 + 1 ≤ μ := hμ
    have hμω : ω < μ := by linarith
    have hμpos : 0 < μ := hμ₀_pos.trans_le hμ
    have hratio : μ ≤ μ₀ * (μ - ω) := by
      calc μ = (μ - ω) + ω := (sub_add_cancel μ ω).symm
        _ ≤ (μ - ω) + max ω 0 * (μ - ω) :=
          add_le_add_right (hω.trans (le_mul_of_one_le_right (le_max_right ω 0) (by linarith))) _
        _ = μ₀ * (μ - ω) := by dsimp [μ₀]; ring
    change ‖μ • S.generator.resolvent μ‖ ≤ M * μ₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμpos]
    calc μ * ‖S.generator.resolvent μ‖
        ≤ μ * (M / (μ - ω)) :=
          mul_le_mul_of_nonneg_left (S.norm_generator_resolvent_le hb hμω) hμpos.le
      _ = M * (μ / (μ - ω)) := by ring
      _ ≤ M * μ₀ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr hμω)).mpr hratio) hM0

private lemma resolvent_ray_sup_nonneg {A : X →ₗ.[ℝ] X} {μ₀ : ℝ}
    (hbdd : BddAbove ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀)) :
    0 ≤ sSup ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀) :=
  (norm_nonneg (μ₀ • A.resolvent μ₀)).trans (le_csSup hbdd ⟨μ₀, Set.mem_Ici.mpr le_rfl, rfl⟩)

private lemma norm_resolvent_le_ray_sup_div {A : X →ₗ.[ℝ] X} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hbdd : BddAbove ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀))
    {μ : ℝ} (hμμ₀ : μ₀ ≤ μ) :
    ‖A.resolvent μ‖ ≤ sSup ((fun ν : ℝ ↦ ‖ν • A.resolvent ν‖) '' Set.Ici μ₀) / μ := by
  have hμpos : 0 < μ := hμ₀.trans_le hμμ₀
  rw [le_div_iff₀' hμpos]
  have hle : ‖μ • A.resolvent μ‖ ≤ sSup ((fun ν : ℝ ↦ ‖ν • A.resolvent ν‖) '' Set.Ici μ₀) :=
    le_csSup hbdd ⟨μ, hμμ₀, rfl⟩
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hμpos] at hle

/-- Uniform operator-norm bound on `resolventToGraph A μ hμ : X →L[ℝ] GraphDomain A` for `μ ≥ μ₀`
when `‖μ • R(μ, A)‖` is bounded on `[μ₀, ∞)`. -/
theorem exists_norm_resolventToGraph_le {A : X →ₗ.[ℝ] X} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hbdd : BddAbove ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀)) :
    ∃ C : ℝ, ∀ μ ≥ μ₀, ∀ hμ : μ ∈ A.resolventSet, ‖resolventToGraph A μ hμ‖ ≤ C := by
  let M : ℝ := sSup ((fun ν : ℝ ↦ ‖ν • A.resolvent ν‖) '' Set.Ici μ₀)
  have hM0 : 0 ≤ M := resolvent_ray_sup_nonneg hbdd
  refine ⟨1 + M + M / μ₀, fun μ hμμ₀ hμ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [GraphDomain.norm_def, coe_resolventToGraph_apply,
    val_resolventToGraph_apply, A.apply_resolvent hμ x]
  have hsmul : ‖μ • A.resolvent μ x‖ ≤ M * ‖x‖ :=
    ((μ • A.resolvent μ).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨μ, hμμ₀, rfl⟩) (norm_nonneg x))
  have hA_le : ‖μ • A.resolvent μ x - x‖ ≤ (1 + M) * ‖x‖ := by
    linarith [norm_sub_le (μ • A.resolvent μ x) x]
  have hR_le : ‖A.resolvent μ x‖ ≤ (M / μ₀) * ‖x‖ :=
    ((A.resolvent μ).le_opNorm x).trans <|
      mul_le_mul_of_nonneg_right
        ((norm_resolvent_le_ray_sup_div hμ₀ hbdd hμμ₀).trans
          (div_le_div_of_nonneg_left hM0 hμ₀ hμμ₀)) (norm_nonneg x)
  linarith

/-- Auxiliary nonnegative `EReal`-valued norm of `resolventToGraph A μ hμ`. -/
noncomputable def resolventToGraphNormEReal (A : X →ₗ.[ℝ] X) (μ : ℝ) : EReal := by
  classical
  exact if h : μ ∈ A.resolventSet then (‖resolventToGraph A μ h‖ : EReal) else 0

@[simp]
theorem resolventToGraphNormEReal_of_mem {A : X →ₗ.[ℝ] X} {μ : ℝ} (h : μ ∈ A.resolventSet) :
    resolventToGraphNormEReal A μ = (‖resolventToGraph A μ h‖ : EReal) := by
  classical
  unfold resolventToGraphNormEReal
  exact dite_eq_left h

/-- Auxiliary norm of `resolventOnGraph A μ hμ`, equal to `0` outside `A.resolventSet`. -/
noncomputable def resolventOnGraphNorm (A : X →ₗ.[ℝ] X) (μ : ℝ) : ℝ := by
  classical
  exact if h : μ ∈ A.resolventSet then ‖resolventOnGraph A μ h‖ else 0

@[simp]
theorem resolventOnGraphNorm_of_mem {A : X →ₗ.[ℝ] X} {μ : ℝ} (h : μ ∈ A.resolventSet) :
    resolventOnGraphNorm A μ = ‖resolventOnGraph A μ h‖ := by
  classical
  unfold resolventOnGraphNorm
  exact dite_eq_left h

/-- Auxiliary `GraphDomain`-valued evaluation of `resolventToGraph A μ hμ x`. -/
noncomputable def resolventToGraphApply (A : X →ₗ.[ℝ] X) (μ : ℝ) (x : X) : GraphDomain A := by
  classical
  exact if h : μ ∈ A.resolventSet then resolventToGraph A μ h x else 0

@[simp]
theorem resolventToGraphApply_of_mem {A : X →ₗ.[ℝ] X} {μ : ℝ} (h : μ ∈ A.resolventSet) (x : X) :
    resolventToGraphApply A μ x = resolventToGraph A μ h x := by
  classical
  unfold resolventToGraphApply
  exact dite_eq_left h

/-- Auxiliary operator norm `‖resolventToGraph A μ hμ ∘L B‖`, equal to `0` outside `ρ(A)`. -/
noncomputable def resolventToGraphCompNorm {A : X →ₗ.[ℝ] X} (B : GraphDomain A →L[ℝ] X)
    (μ : ℝ) : ℝ := by
  classical
  exact if h : μ ∈ A.resolventSet then ‖resolventToGraph A μ h ∘L B‖ else 0

@[simp]
theorem resolventToGraphCompNorm_of_mem {A : X →ₗ.[ℝ] X} {B : GraphDomain A →L[ℝ] X} {μ : ℝ}
    (h : μ ∈ A.resolventSet) :
    resolventToGraphCompNorm B μ = ‖resolventToGraph A μ h ∘L B‖ := by
  classical
  unfold resolventToGraphCompNorm
  exact dite_eq_left h

/-- Finite `limsup` form of the high-frequency `X → GraphDomain A` resolvent estimate. -/
theorem limsup_norm_resolventToGraph_lt_top {A : X →ₗ.[ℝ] X} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hρ : Set.Ici μ₀ ⊆ A.resolventSet)
    (hbdd : BddAbove ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀)) :
    Filter.limsup (resolventToGraphNormEReal A) Filter.atTop < ⊤ := by
  classical
  obtain ⟨C, hC⟩ := exists_norm_resolventToGraph_le hμ₀ hbdd
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (resolventToGraphNormEReal A) := by
    refine Filter.IsCoboundedUnder.of_frequently_ge (a := (0 : EReal)) <|
      Filter.Eventually.frequently <| Filter.Eventually.of_forall fun μ ↦ ?_
    by_cases h : μ ∈ A.resolventSet
    · rw [resolventToGraphNormEReal_of_mem h]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
    · unfold resolventToGraphNormEReal; rw [dite_eq_right h]
  refine (Filter.limsup_le_of_le hcob ?_).trans_lt (EReal.coe_lt_top C)
  filter_upwards [Filter.eventually_ge_atTop μ₀] with μ hμμ₀
  rw [resolventToGraphNormEReal_of_mem (hρ hμμ₀)]
  exact EReal.coe_le_coe_iff.mpr (hC μ hμμ₀ (hρ hμμ₀))

/-- Quantitative `O(1 / μ)` decay bound for `resolventOnGraph A μ hμ` when `μ ≥ μ₀ > 0`. -/
theorem norm_resolventOnGraph_le {A : X →ₗ.[ℝ] X} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hbdd : BddAbove ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀))
    {μ : ℝ} (hμμ₀ : μ₀ ≤ μ) (hμ : μ ∈ A.resolventSet) :
    ‖resolventOnGraph A μ hμ‖ ≤
      sSup ((fun ν : ℝ ↦ ‖ν • A.resolvent ν‖) '' Set.Ici μ₀) / μ := by
  let M : ℝ := sSup ((fun ν : ℝ ↦ ‖ν • A.resolvent ν‖) '' Set.Ici μ₀)
  have hM0 : 0 ≤ M := resolvent_ray_sup_nonneg hbdd
  have hμpos : 0 < μ := hμ₀.trans_le hμμ₀
  have hR := norm_resolvent_le_ray_sup_div hμ₀ hbdd hμμ₀
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hμpos.le) fun x ↦ ?_
  have hcomm : A (resolventOnGraph A μ hμ x).val = A.resolvent μ (A x.val) := by
    change A ⟨A.resolvent μ (x : X), A.resolvent_mem_domain hμ (x : X)⟩ = A.resolvent μ (A x.val)
    exact (A.resolvent_apply_comm hμ x.val).symm
  rw [GraphDomain.norm_def, coe_resolventOnGraph_apply, hcomm, GraphDomain.norm_def]
  have h1 : ‖A.resolvent μ (A x.val)‖ ≤ (M / μ) * ‖A x.val‖ :=
    ((A.resolvent μ).le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have h2 : ‖A.resolvent μ (x : X)‖ ≤ (M / μ) * ‖(x : X)‖ :=
    ((A.resolvent μ).le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  linarith

/-- Operator-norm convergence `‖R(μ, A)‖_{D(A) → D(A)} → 0` as `μ → +∞`. -/
theorem tendsto_norm_resolventOnGraph_atTop {A : X →ₗ.[ℝ] X} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hρ : Set.Ici μ₀ ⊆ A.resolventSet)
    (hbdd : BddAbove ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀)) :
    Filter.Tendsto (resolventOnGraphNorm A) Filter.atTop (𝓝 0) := by
  classical
  let M : ℝ := sSup ((fun ν : ℝ ↦ ‖ν • A.resolvent ν‖) '' Set.Ici μ₀)
  refine squeeze_zero' (Filter.Eventually.of_forall fun μ ↦ ?_) ?_
    (tendsto_const_nhds.div_atTop Filter.tendsto_id :
      Filter.Tendsto (fun μ : ℝ ↦ M / μ) Filter.atTop (𝓝 0))
  · unfold resolventOnGraphNorm; split_ifs <;> positivity
  · filter_upwards [Filter.eventually_ge_atTop μ₀] with μ hμμ₀
    rw [resolventOnGraphNorm_of_mem (hρ hμμ₀)]
    exact norm_resolventOnGraph_le hμ₀ hbdd hμμ₀ (hρ hμμ₀)

/-- Combined high-frequency graph-norm resolvent estimates on `X → GraphDomain A` and
`GraphDomain A → GraphDomain A`. -/
theorem resolvent_estimates_graphDomain {A : X →ₗ.[ℝ] X} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hρ : Set.Ici μ₀ ⊆ A.resolventSet)
    (hbdd : BddAbove ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀)) :
    Filter.limsup (resolventToGraphNormEReal A) Filter.atTop < ⊤ ∧
      Filter.Tendsto (resolventOnGraphNorm A) Filter.atTop (𝓝 0) :=
  ⟨limsup_norm_resolventToGraph_lt_top hμ₀ hρ hbdd,
    tendsto_norm_resolventOnGraph_atTop hμ₀ hρ hbdd⟩

/-- When `A.domain` is dense in `X`, `resolventToGraph A μ hμ x → 0` in `GraphDomain A` as
`μ → +∞` for every `x : X`. -/
theorem tendsto_resolventToGraph_apply_atTop {A : X →ₗ.[ℝ] X}
    (hdense : Dense (A.domain : Set X)) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hρ : Set.Ici μ₀ ⊆ A.resolventSet)
    (hbdd : BddAbove ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀)) (x : X) :
    Filter.Tendsto (fun μ : ℝ ↦ resolventToGraphApply A μ x) Filter.atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_resolventToGraph_le hμ₀ hbdd
  let C : ℝ := max C₀ 0 + 1
  have hCpos : 0 < C := by positivity [le_max_right C₀ 0]
  have hC : ∀ μ ≥ μ₀, ∀ hμ : μ ∈ A.resolventSet, ‖resolventToGraph A μ hμ‖ ≤ C :=
    fun μ hμμ₀ hμ ↦ (hC₀ μ hμμ₀ hμ).trans ((le_max_left C₀ 0).trans (by dsimp [C]; linarith))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy_mem, hxy⟩ :=
    Metric.mem_closure_iff.mp (hdense x) (ε / (2 * C)) (div_pos hε (by positivity))
  let yd : GraphDomain A := ⟨⟨y, hy_mem⟩⟩
  have hlim_y : Filter.Tendsto (fun μ : ℝ ↦ resolventOnGraphNorm A μ * ‖yd‖)
      Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_norm_resolventOnGraph_atTop hμ₀ hρ hbdd).mul_const ‖yd‖
  filter_upwards [Filter.eventually_ge_atTop μ₀,
    (Metric.tendsto_nhds.mp hlim_y) (ε / 2) (half_pos hε)] with μ hμμ₀ hy_small
  rw [resolventToGraphApply_of_mem (hρ hμμ₀), dist_zero_right]
  rw [resolventOnGraphNorm_of_mem (hρ hμμ₀), Real.dist_0_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hy_small
  have hsplit : resolventToGraph A μ (hρ hμμ₀) x =
      resolventToGraph A μ (hρ hμμ₀) (x - y) + resolventOnGraph A μ (hρ hμμ₀) yd := by
    rw [resolventOnGraph_def, ContinuousLinearMap.comp_apply, graphInclusion_apply, ← map_add,
      sub_add_cancel]
  have h1 : ‖resolventToGraph A μ (hρ hμμ₀) (x - y)‖ < ε / 2 := by
    have hdist_xy : ‖x - y‖ < ε / (2 * C) := by simpa only [dist_eq_norm] using hxy
    have hmul : C * (ε / (2 * C)) = ε / 2 := by field_simp
    calc ‖resolventToGraph A μ (hρ hμμ₀) (x - y)‖
        ≤ C * ‖x - y‖ := ((resolventToGraph A μ (hρ hμμ₀)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hC μ hμμ₀ (hρ hμμ₀)) (norm_nonneg _))
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hdist_xy hCpos
      _ = ε / 2 := hmul
  have h2 : ‖resolventOnGraph A μ (hρ hμμ₀) yd‖ < ε / 2 :=
    ((resolventOnGraph A μ (hρ hμμ₀)).le_opNorm yd).trans_lt hy_small
  rw [hsplit]
  linarith [norm_add_le (resolventToGraph A μ (hρ hμμ₀) (x - y))
    (resolventOnGraph A μ (hρ hμμ₀) yd)]

end ResolventEstimates

/-! ### Section 3: Compact resolvent-set perturbation and Neumann series -/

section CompactResolventPerturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- When `B : GraphDomain A →L[ℝ] X` is compact and `A` has dense domain with `μ • R(μ, A)`
bounded on `[μ₀, ∞)`, the operator norm `‖resolventToGraph A μ hμ ∘L B‖` tends to `0` as
`μ → +∞`. -/
theorem tendsto_norm_resolventToGraph_comp_atTop {A : X →ₗ.[ℝ] X}
    (hdense : Dense (A.domain : Set X)) {B : GraphDomain A →L[ℝ] X} (hB : IsCompactOperator B)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hρ : Set.Ici μ₀ ⊆ A.resolventSet)
    (hbdd : BddAbove ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀)) :
    Filter.Tendsto (resolventToGraphCompNorm B) Filter.atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_resolventToGraph_le hμ₀ hbdd
  let C : ℝ := max C₀ 0 + 1
  have hCpos : 0 < C := by positivity [le_max_right C₀ 0]
  have hC : ∀ μ ≥ μ₀, ∀ hμ : μ ∈ A.resolventSet, ‖resolventToGraph A μ hμ‖ ≤ C :=
    fun μ hμμ₀ hμ ↦ (hC₀ μ hμμ₀ hμ).trans ((le_max_left C₀ 0).trans (by dsimp [C]; linarith))
  have hK : IsCompact (closure (B '' Metric.closedBall (0 : GraphDomain A) 1)) :=
    hB.isCompact_closure_image_closedBall 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, _, hcover⟩ := hK.elim_nhds_subcover (fun z : X ↦ Metric.ball z (ε / (4 * C)))
    (fun z _ ↦ Metric.ball_mem_nhds z (div_pos hε (by positivity)))
  have hev_F : ∀ᶠ μ : ℝ in Filter.atTop, ∀ z ∈ F,
      ‖resolventToGraphApply A μ z‖ < ε / 4 := by
    rw [Filter.eventually_all_finset]
    intro z _
    have ht := tendsto_resolventToGraph_apply_atTop hdense hμ₀ hρ hbdd z
    simpa [dist_zero_right] using (Metric.tendsto_nhds.mp ht) (ε / 4) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop μ₀, hev_F] with μ hμμ₀ hFμ
  rw [resolventToGraphCompNorm_of_mem (hρ hμμ₀), Real.dist_0_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  have hmul_quarter : C * (ε / (4 * C)) = ε / 4 := by field_simp
  have hunit : ∀ u : GraphDomain A, ‖u‖ ≤ 1 →
      ‖(resolventToGraph A μ (hρ hμμ₀) ∘L B) u‖ ≤ ε / 2 := fun u hu ↦ by
    have hmem_ball : u ∈ Metric.closedBall (0 : GraphDomain A) 1 := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨z, hzF, hdist⟩ := Set.mem_iUnion₂.mp (hcover (subset_closure ⟨u, hmem_ball, rfl⟩))
    have hdist_le : ‖B u - z‖ ≤ ε / (4 * C) := by
      rw [Metric.mem_ball, dist_eq_norm] at hdist; exact hdist.le
    have h1 : ‖resolventToGraph A μ (hρ hμμ₀) (B u - z)‖ ≤ ε / 4 :=
      (((resolventToGraph A μ (hρ hμμ₀)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC μ hμμ₀ (hρ hμμ₀)) (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_left hdist_le hCpos.le).trans_eq hmul_quarter)
    have h2 : ‖resolventToGraph A μ (hρ hμμ₀) z‖ ≤ ε / 4 := by
      have hz := hFμ z hzF; rw [resolventToGraphApply_of_mem (hρ hμμ₀)] at hz; exact hz.le
    have hsplit : (resolventToGraph A μ (hρ hμμ₀) ∘L B) u =
        resolventToGraph A μ (hρ hμμ₀) (B u - z) + resolventToGraph A μ (hρ hμμ₀) z := by
      rw [ContinuousLinearMap.comp_apply, ← map_add, sub_add_cancel]
    rw [hsplit]
    linarith [norm_add_le (resolventToGraph A μ (hρ hμμ₀) (B u - z))
      (resolventToGraph A μ (hρ hμμ₀) z)]
  have hop : ‖resolventToGraph A μ (hρ hμμ₀) ∘L B‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun u ↦ ?_
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0, mul_zero, norm_eq_zero.mp hu0, map_zero, norm_zero]
    · have hupos : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' hu0
      have hv1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos), inv_mul_cancel₀ hu0]
      have hval := hunit (‖u‖⁻¹ • u) hv1
      rwa [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos),
        inv_mul_le_iff₀ hupos, mul_comm] at hval
  linarith

section CompleteSpace

variable [CompleteSpace X]

/-- Pointwise Neumann-series resolvent witness for `perturbByGraphCLM A B` whenever `μ ∈ ρ(A)` and
`‖resolventToGraph A μ hμ ∘L B‖ < 1`. -/
theorem isResolventAt_perturbByGraphCLM_of_norm_lt_one {A : X →ₗ.[ℝ] X}
    {B : GraphDomain A →L[ℝ] X} {μ : ℝ} (hμ : μ ∈ A.resolventSet)
    (hnorm : ‖resolventToGraph A μ hμ ∘L B‖ < 1) :
    Summable (fun k : ℕ ↦ (resolventToGraph A μ hμ ∘L B) ^ k) ∧
      LinearPMap.IsResolventAt (perturbByGraphCLM A B) μ
        (graphInclusion A ∘L (∑' k : ℕ, (resolventToGraph A μ hμ ∘L B) ^ k) ∘L
          resolventToGraph A μ hμ) := by
  have : CompleteSpace (GraphDomain A) :=
    GraphDomain.completeSpace (isClosed_of_resolventSet_nonempty ⟨μ, hμ⟩)
  let T : GraphDomain A →L[ℝ] GraphDomain A := resolventToGraph A μ hμ ∘L B
  have hunit : IsUnit (1 - T) := isUnit_one_sub_of_norm_lt_one hnorm
  have hpow_le : ∀ k : ℕ, ‖T ^ k‖ ≤ ‖T‖ ^ k := fun k ↦ match k with
    | 0 => by
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by rw [one_mul]; rfl
    | k + 1 => norm_pow_le' T k.succ_pos
  have hsum_norm : Summable (fun k : ℕ ↦ ‖T ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow_le
      (summable_geometric_of_lt_one (norm_nonneg T) hnorm)
  have hsummable : Summable (fun k : ℕ ↦ T ^ k) := hsum_norm.of_norm
  let S : GraphDomain A →L[ℝ] GraphDomain A := ∑' k : ℕ, T ^ k
  have hmul_left : (1 - T) * S = 1 := by
    have htend : Tendsto (fun n : ℕ ↦ (1 - T) * ∑ k ∈ Finset.range n, T ^ k) atTop
        (𝓝 ((1 - T) * S)) :=
      ((ContinuousLinearMap.mul ℝ (GraphDomain A →L[ℝ] GraphDomain A)
        (1 - T)).continuous.tendsto _).comp hsummable.hasSum.tendsto_sum_nat
    have htend' : Tendsto (fun n : ℕ ↦ 1 - T ^ n) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm)
    refine tendsto_nhds_unique htend (htend'.congr fun n ↦ ?_)
    simpa only [neg_sub] using (mul_neg_geom_sum T n).symm
  have hS_eq : S = Ring.inverse (1 - T) := by
    have h1 : Ring.inverse (1 - T) * ((1 - T) * S) = Ring.inverse (1 - T) := by
      rw [hmul_left, mul_one]
    rwa [← mul_assoc, Ring.inverse_mul_cancel (1 - T) hunit, one_mul] at h1
  have hleft_S : ∀ g : GraphDomain A, (1 - T) (S g) = g := fun g ↦ by
    change ((1 - T) * S) g = g; rw [hmul_left]; rfl
  have hright_S : ∀ g : GraphDomain A, S ((1 - T) g) = g := fun g ↦ by
    change (S * (1 - T)) g = g; rw [hS_eq, Ring.inverse_mul_cancel (1 - T) hunit]; rfl
  refine ⟨hsummable, fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · change (graphInclusion A ((∑' k : ℕ, T ^ k) (resolventToGraph A μ hμ y))) ∈
      (perturbByGraphCLM A B).domain
    rw [perturbByGraphCLM_domain, graphInclusion_apply]
    exact (S (resolventToGraph A μ hμ y)).coe_mem_domain
  · let u : GraphDomain A := S (resolventToGraph A μ hμ y)
    have hu_eq : u - resolventToGraph A μ hμ (B u) = resolventToGraph A μ hμ y := by
      have hl := hleft_S (resolventToGraph A μ hμ y)
      change u - T u = resolventToGraph A μ hμ y at hl
      exact hl
    have hu_add : u = resolventToGraph A μ hμ (y + B u) := by
      rw [map_add, ← hu_eq]; abel
    have hu_res : (u : X) = A.resolvent μ (y + B u) :=
      (congrArg (fun w : GraphDomain A ↦ (w : X)) hu_add).trans
        (coe_resolventToGraph_apply A μ hμ (y + B u))
    let r : A.domain := ⟨A.resolvent μ (y + B u), A.resolvent_mem_domain hμ (y + B u)⟩
    have hr_sub : (⟨(u : X), u.coe_mem_domain⟩ : A.domain) = r := Subtype.ext hu_res
    have hAr : A r = μ • A.resolvent μ (y + B u) - (y + B u) := A.apply_resolvent hμ (y + B u)
    change μ • (u : X) - (A ⟨(u : X), u.coe_mem_domain⟩ + B u) = y
    rw [hr_sub, hAr, ← hu_res]; abel
  · let xA : A.domain := ⟨(x : X), x.2⟩
    let g : GraphDomain A := ⟨xA⟩
    let z : X := μ • (x : X) - (perturbByGraphCLM A B) x
    have hz_split : z = (μ • (x : X) - A xA) - B g := by
      dsimp [z]; change μ • (x : X) - (A xA + B g) = _; abel
    have hRz : resolventToGraph A μ hμ z = (1 - T) g := by
      rw [hz_split, map_sub, show resolventToGraph A μ hμ (μ • (x : X) - A xA) = g from
        GraphDomain.ext (A.resolvent_smul_sub_apply hμ xA)]; rfl
    change graphInclusion A (S (resolventToGraph A μ hμ z)) = (x : X)
    rw [hRz, hright_S g, graphInclusion_apply]

/-- **Desch--Schappacher resolvent-set perturbation**: if `A` is densely defined with `[μ₀, ∞) ⊆
ρ(A)` and `μ • R(μ, A)` uniformly bounded on `[μ₀, ∞)`, and `B : GraphDomain A →L[ℝ] X` is compact,
then all sufficiently large `μ > μ₀` lie in `ρ(A + B)` with convergent Neumann series in
`GraphDomain A →L[ℝ] GraphDomain A`. -/
theorem exists_resolventSet_perturbByGraphCLM {A : X →ₗ.[ℝ] X}
    (hdense : Dense (A.domain : Set X)) {B : GraphDomain A →L[ℝ] X} (hB : IsCompactOperator B)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hρ : Set.Ici μ₀ ⊆ A.resolventSet)
    (hbdd : BddAbove ((fun μ : ℝ ↦ ‖μ • A.resolvent μ‖) '' Set.Ici μ₀)) :
    ∃ Λ ≥ μ₀, ∀ μ > Λ, ∀ hμ : μ ∈ A.resolventSet,
      μ ∈ (perturbByGraphCLM A B).resolventSet ∧
        Summable (fun k : ℕ ↦ (resolventToGraph A μ hμ ∘L B) ^ k) ∧
        (perturbByGraphCLM A B).resolvent μ =
          graphInclusion A ∘L (∑' k : ℕ, (resolventToGraph A μ hμ ∘L B) ^ k) ∘L
            resolventToGraph A μ hμ := by
  have hev := (Metric.tendsto_nhds.mp
    (tendsto_norm_resolventToGraph_comp_atTop hdense hB hμ₀ hρ hbdd)) 1 zero_lt_one
  rw [Filter.Eventually, Filter.mem_atTop_sets] at hev
  obtain ⟨Λ₀, hΛ₀⟩ := hev
  refine ⟨max μ₀ Λ₀, le_max_left μ₀ Λ₀, fun μ hμΛ hμ ↦ ?_⟩
  have hlt : ‖resolventToGraph A μ hμ ∘L B‖ < 1 := by
    have h1 : dist (resolventToGraphCompNorm B μ) 0 < 1 :=
      hΛ₀ μ ((le_max_right μ₀ Λ₀).trans hμΛ.le)
    rw [resolventToGraphCompNorm_of_mem hμ, Real.dist_0_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at h1
    exact h1
  obtain ⟨hsum, hR⟩ := isResolventAt_perturbByGraphCLM_of_norm_lt_one hμ hlt
  exact ⟨hR.mem_resolventSet, hsum, LinearPMap.resolvent_eq_of_isResolventAt hR⟩

/-! ### Section 4: Relatively compact perturbations of dissipative generators -/

/-- **Relatively compact dissipative perturbation theorem**: if `S` is a strongly continuous
semigroup on a Banach space `X` with generator `A`, `B : GraphDomain A →L[ℝ] X` is compact, and
`perturbByGraphCLM A B` is dissipative, then `perturbByGraphCLM A B` generates a contraction
semigroup on `X`. -/
theorem exists_contractionSemigroup_perturbByGraphCLM
    (S : StronglyContinuousSemigroup X) {A : X →ₗ.[ℝ] X} (hA : S.generator = A)
    {B : GraphDomain A →L[ℝ] X} (hB : IsCompactOperator B)
    (hdiss : IsDissipative (perturbByGraphCLM A B)) :
    ∃ T : ContractionSemigroup X,
      T.toStronglyContinuousSemigroup.generator = perturbByGraphCLM A B := by
  subst hA
  obtain ⟨μ₀, hμ₀, hρ, hbdd⟩ := exists_resolvent_ray_bddAbove S
  have hdense : Dense (S.generator.domain : Set X) := S.generator_domain ▸ S.dense_domain
  obtain ⟨Λ, hΛ₀, hpert⟩ := exists_resolventSet_perturbByGraphCLM hdense hB hμ₀ hρ hbdd
  have hμAB : Λ + 1 ∈ (perturbByGraphCLM S.generator B).resolventSet :=
    (hpert (Λ + 1) (lt_add_one Λ) (hρ (hΛ₀.trans (lt_add_one Λ).le))).1
  exact (hdiss.isMDissipative (by linarith : 0 < Λ + 1)
    (LinearPMap.smul_sub_bijective hμAB).surjective).exists_contractionSemigroup_generator_eq
    (by rw [perturbByGraphCLM_domain]; exact hdense)

end CompleteSpace

end CompactResolventPerturbation

end Papers.arxiv_2404_14090

end
