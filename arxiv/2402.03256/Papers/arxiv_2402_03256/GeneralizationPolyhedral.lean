module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Huang, Vishal Gupta,
   "Decision-Focused Learning with Directional Gradients", arXiv:2402.03256 (v4),
   https://arxiv.org/abs/2402.03256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.LinearSubgraphVC
public import Papers.arxiv_2402_03256.Generalization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Uniform Generalization Bounds for Polyhedral Feasible Sets

Augmented VC-linear-subgraph dimension, fixed-order vertex tie-breaking policies, Lebesgue-a.e.
uniqueness and continuity of plug-in policies under smooth conditional densities on compact convex
polyhedra, and uniform PGB generalization bounds for Michael Huang and Vishal Gupta,
*Decision-Focused Learning with Directional Gradients* (`arXiv:2402.03256v4`).

## Main declarations

* `Papers.«arxiv-2402.03256».augmentedPredictorClass`,
  `Papers.«arxiv-2402.03256».HasBoundedVCLinearSubgraphDim`,
  `Papers.«arxiv-2402.03256».hasBoundedVCLinearSubgraphDim_of_card_le_three`, and
  `Papers.«arxiv-2402.03256».hasVCLinearSubgraphDimLe_comp_map`: augmented predictor class,
  VC-linear-subgraph dimension bound, finite-class VC bound, and pullback VC transfer.
* `Papers.«arxiv-2402.03256».IsVertexTieBreakPolicy`,
  `Papers.«arxiv-2402.03256».exists_isVertexTieBreakPolicy`,
  `Papers.«arxiv-2402.03256».polyhedralPolicy_isPlugInPolicy`,
  `Papers.«arxiv-2402.03256».ae_plugInPolicy_eq_polyhedralPolicy`,
  `Papers.«arxiv-2402.03256».integral_trueDecisionLoss_eq_polyhedralPolicy`, and
  `Papers.«arxiv-2402.03256».tendsto_integral_trueDecisionLoss_polyhedralPolicy`: canonical vertex
  tie-breaking policies, a.e. coincidence of arbitrary measurable plug-in policies with vertex
  policies on polyhedra under smooth conditional densities, and pointwise-limit stability of the
  expected decision loss.
* `Papers.«arxiv-2402.03256».uniform_pgbLoss_sub_trueDecisionLoss_polyhedral` and
  `Papers.«arxiv-2402.03256».uniform_pgbLoss_sub_trueDecisionLoss_polyhedral_mul`: uniform PGB
  generalization error bounds for arbitrary plug-in policies over compact convex polyhedral
  feasible sets (additive and multiplicative forms, both valid for all `ν : ℕ`, including `ν = 0`).

## Source correspondence

Read against `1_Main.tex` (`arXiv:2402.03256v4`):

* `\label{assm:VC-dim}` (`1_Main.tex:595-605`): reuses `ProbabilityTheory.HasVCLinearSubgraphDimLe`.
* `\label{assn:BoundedVCDimension}` (`1_Main.tex:607-614`):
  `augmentedPredictorClass`, `HasBoundedVCLinearSubgraphDim`.
* `\label{thm:gen-bound-poly}` (`1_Main.tex:618-633, 1459-1576`):
  `uniform_pgbLoss_sub_trueDecisionLoss_polyhedral`,
  `uniform_pgbLoss_sub_trueDecisionLoss_polyhedral_mul`.

## Formalization notes

In `\label{thm:gen-bound-poly}` (`1_Main.tex:618-633`), both the additive and multiplicative bounds
hold for all `ν : ℕ` (including `ν = 0`, where `HasBoundedVCLinearSubgraphDim ℱ 0` forces `ℱ = ∅`
or `d = 0`, making all decision losses vanish identically) and apply to any optimal plug-in
policy `IsPlugInPolicy Z π` on a nonempty compact convex polyhedron under
`HasCountablePointwiseDenseVec ℱ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2402_03256

/-! ### Augmented VC-linear-subgraph dimension and vertex tie-breaking policies -/

section PolyhedralSetup

/-- Augmented predictor class `barℱ = {(x, y) ↦ f x + c • y | f ∈ ℱ, c : ℝ}` used in the
polyhedral generalization bound. -/
def augmentedPredictorClass {α : Type*} {d : ℕ}
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d))) :
    Set (α × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  {g | ∃ f ∈ ℱ, ∃ c : ℝ, g = fun p ↦ f p.1 + c • p.2}

/-- Definitional unfolding for `augmentedPredictorClass`. -/
theorem augmentedPredictorClass_def {α : Type*} {d : ℕ}
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d))) :
    augmentedPredictorClass ℱ =
      {g | ∃ f ∈ ℱ, ∃ c : ℝ, g = fun p ↦ f p.1 + c • p.2} := rfl

@[simp, grind =]
theorem mem_augmentedPredictorClass_iff {α : Type*} {d : ℕ}
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))}
    {g : α × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    g ∈ augmentedPredictorClass ℱ ↔ ∃ f ∈ ℱ, ∃ c : ℝ, g = fun p ↦ f p.1 + c • p.2 :=
  Iff.rfl

/-- Bounded VC-linear-subgraph dimension condition on the augmented predictor class:
`ProbabilityTheory.HasVCLinearSubgraphDimLe (augmentedPredictorClass ℱ) ν`. -/
def HasBoundedVCLinearSubgraphDim {α : Type*} {d : ℕ}
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d))) (ν : ℕ) : Prop :=
  HasVCLinearSubgraphDimLe (augmentedPredictorClass ℱ) ν

/-- Definitional unfolding for `HasBoundedVCLinearSubgraphDim`. -/
theorem hasBoundedVCLinearSubgraphDim_def {α : Type*} {d : ℕ}
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d))) (ν : ℕ) :
    HasBoundedVCLinearSubgraphDim ℱ ν =
      HasVCLinearSubgraphDimLe (augmentedPredictorClass ℱ) ν := rfl

@[simp, grind =]
theorem hasBoundedVCLinearSubgraphDim_iff {α : Type*} {d : ℕ}
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d))) (ν : ℕ) :
    HasBoundedVCLinearSubgraphDim ℱ ν ↔
      HasVCLinearSubgraphDimLe (augmentedPredictorClass ℱ) ν := Iff.rfl

/-- Restricting to a subclass `ℱ ⊆ 𝒢` preserves `HasBoundedVCLinearSubgraphDim`. -/
theorem HasBoundedVCLinearSubgraphDim.mono_left {α : Type*} {d : ℕ}
    {ℱ 𝒢 : Set (α → EuclideanSpace ℝ (Fin d))} (hsub : ℱ ⊆ 𝒢) {ν : ℕ}
    (h : HasBoundedVCLinearSubgraphDim 𝒢 ν) : HasBoundedVCLinearSubgraphDim ℱ ν :=
  HasVCLinearSubgraphDimLe.mono_left (fun _ hmem ↦ by
    obtain ⟨f, hf, c, hEq⟩ := hmem; exact ⟨f, hsub hf, c, hEq⟩) h

/-- Increasing the dimension bound `ν₁ ≤ ν₂` preserves `HasBoundedVCLinearSubgraphDim`. -/
theorem HasBoundedVCLinearSubgraphDim.mono_dim {α : Type*} {d : ℕ}
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {ν₁ ν₂ : ℕ} (hν : ν₁ ≤ ν₂)
    (h : HasBoundedVCLinearSubgraphDim ℱ ν₁) : HasBoundedVCLinearSubgraphDim ℱ ν₂ :=
  HasVCLinearSubgraphDimLe.mono_dim hν h

/-- Any finite class `ℱ` with `|ℱ| ≤ 3` satisfies `HasBoundedVCLinearSubgraphDim ℱ 3`. -/
theorem hasBoundedVCLinearSubgraphDim_of_card_le_three {α : Type*} {d : ℕ}
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} (s : Finset (α → EuclideanSpace ℝ (Fin d)))
    (hs_card : s.card ≤ 3) (hℱ_sub : ℱ ⊆ s) :
    HasBoundedVCLinearSubgraphDim ℱ 3 := by
  classical
  rw [hasBoundedVCLinearSubgraphDim_iff, hasVCLinearSubgraphDimLe_iff, hasVCDimLe_iff]
  intro S hS_card hshat
  let Q := ((α × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × ℝ)
  have h1d_vc : ∀ f : α → EuclideanSpace ℝ (Fin d),
      HasVCDimLe ((fun c : ℝ ↦ {q : Q | ⟪q.2.1, f q.1.1 + c • q.1.2⟫ ≤ q.2.2}) '' Set.univ)
        1 := fun f ↦ by
    rw [hasVCDimLe_iff]
    intro T hT hTshat
    obtain ⟨q₁, q₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
    rw [Finset.coe_insert, Finset.coe_singleton, shattersSet_iff] at hTshat
    obtain ⟨_, ⟨c₀₀, _, rfl⟩, h00⟩ := hTshat (Set.empty_subset _)
    obtain ⟨_, ⟨c₁₀, _, rfl⟩, h10⟩ := hTshat (by simp : ({q₁} : Set Q) ⊆ {q₁, q₂})
    obtain ⟨_, ⟨c₀₁, _, rfl⟩, h01⟩ := hTshat (by simp : ({q₂} : Set Q) ⊆ {q₁, q₂})
    obtain ⟨_, ⟨c₁₁, _, rfl⟩, h11⟩ := hTshat (Set.Subset.rfl : ({q₁, q₂} : Set Q) ⊆ _)
    let a (q : Q) : ℝ := ⟪q.2.1, f q.1.1⟫ - q.2.2
    let b (q : Q) : ℝ := ⟪q.2.1, q.1.2⟫
    have hlin : ∀ (c : ℝ) (q : Q), ⟪q.2.1, f q.1.1 + c • q.1.2⟫ ≤ q.2.2 ↔
        a q + c * b q ≤ 0 := fun c q ↦ by
      dsimp only [a, b]
      rw [inner_add_right, real_inner_smul_right]
      constructor <;> intro h <;> linarith
    have hmem : ∀ {c : ℝ} {U : Set Q},
        ({q₁, q₂} : Set Q) ∩ {q : Q | ⟪q.2.1, f q.1.1 + c • q.1.2⟫ ≤ q.2.2} = U →
        ∀ q ∈ U, a q + c * b q ≤ 0 := fun {c U} heq q hqU ↦
      (hlin c q).mp (heq.symm ▸ hqU).2
    have hnot : ∀ {c : ℝ} {U : Set Q},
        ({q₁, q₂} : Set Q) ∩ {q : Q | ⟪q.2.1, f q.1.1 + c • q.1.2⟫ ≤ q.2.2} = U →
        ∀ q ∈ ({q₁, q₂} : Set Q), q ∉ U → 0 < a q + c * b q := fun {c U} heq q hq hqU ↦
      lt_of_not_ge fun hle ↦ hqU (heq ▸ ⟨hq, (hlin c q).mpr hle⟩)
    have m00_1 := hnot h00 q₁ (by simp) id
    have m00_2 := hnot h00 q₂ (by simp) id
    have m10_1 := hmem h10 q₁ (by simp)
    have m10_2 := hnot h10 q₂ (by simp) (by simp [hne.symm])
    have m01_1 := hnot h01 q₁ (by simp) (by simp [hne])
    have m01_2 := hmem h01 q₂ (by simp)
    have m11_1 := hmem h11 q₁ (by simp)
    have m11_2 := hmem h11 q₂ (by simp)
    have h1 := mul_pos (by nlinarith : 0 < (c₀₁ - c₁₀) * b q₁)
      (by nlinarith : 0 < (c₁₀ - c₀₁) * b q₂)
    have h2 := mul_pos (by nlinarith : 0 < (c₀₀ - c₁₁) * b q₁)
      (by nlinarith : 0 < (c₀₀ - c₁₁) * b q₂)
    linarith [mul_pos h1 h2, sq_nonneg ((c₀₁ - c₁₀) * (c₀₀ - c₁₁) * b q₁ * b q₂),
      show ((c₀₁ - c₁₀) * b q₁ * ((c₁₀ - c₀₁) * b q₂)) *
          ((c₀₀ - c₁₁) * b q₁ * ((c₀₀ - c₁₁) * b q₂)) =
        -((c₀₁ - c₁₀) * (c₀₀ - c₁₁) * b q₁ * b q₂) ^ 2 by ring]
  let idx := fun p : S ↦ p.1
  let trace_f (f : α → EuclideanSpace ℝ (Fin d)) : Finset (Finset S) :=
    tupleTrace ((fun c : ℝ ↦ {q : Q | ⟪q.2.1, f q.1.1 + c • q.1.2⟫ ≤ q.2.2}) '' Set.univ) idx
  have htrace_card : ∀ f, (trace_f f).card ≤ 5 := fun f ↦ by
    have hbd := (h1d_vc f).card_tupleTrace_le_add_one_pow (x := idx)
    simp only [Fintype.card_coe, hS_card, pow_one] at hbd
    exact hbd
  let phi (U : Finset S) : Set Q := idx '' (U : Set S)
  have hcov : (Finset.univ : Finset (Finset S)) ⊆ s.biUnion trace_f := by
    intro U _
    have hUsub : phi U ⊆ (S : Set Q) := by rintro _ ⟨p, _, rfl⟩; exact p.2
    obtain ⟨_, ⟨g, hg_aug, rfl⟩, hEq⟩ := shattersSet_iff.mp hshat hUsub
    obtain ⟨f, hf, c, rfl⟩ := hg_aug
    refine Finset.mem_biUnion.mpr ⟨f, hℱ_sub hf, mem_tupleTrace_iff.mpr ⟨_, ⟨c, trivial, rfl⟩,
      fun p ↦ ?_⟩⟩
    simp only [Set.mem_ofPred_eq, idx]
    constructor
    · intro hpU
      have hmem : p.1 ∈ phi U := ⟨p, hpU, rfl⟩
      rw [← hEq] at hmem
      exact hmem.2
    · intro hgp
      have hmem : p.1 ∈ (S : Set Q) ∩ {q : Q | ⟪q.2.1, f q.1.1 + c • q.1.2⟫ ≤ q.2.2} :=
        ⟨p.2, hgp⟩
      rw [hEq] at hmem
      obtain ⟨p', hp', hp'_eq⟩ := hmem
      have : p = p' := Subtype.ext hp'_eq.symm
      simpa [this] using hp'
  have hcard_le : 2 ^ 4 ≤ s.card * 5 := by
    calc 2 ^ 4 = (Finset.univ : Finset (Finset S)).card := by simp [hS_card]
      _ ≤ (s.biUnion trace_f).card := Finset.card_le_card hcov
      _ ≤ ∑ f ∈ s, (trace_f f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ s, 5 := Finset.sum_le_sum fun f _ ↦ htrace_card f
      _ = s.card * 5 := by simp
  omega

/-- Fixed-order vertex tie-breaking plug-in policy on the extreme points of `Z`. -/
def IsVertexTieBreakPolicy {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d)))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (K : ℕ) (_ : NeZero K) (z : Fin K → EuclideanSpace ℝ (Fin d)),
    Function.Injective z ∧ Set.range z = Z.extremePoints ℝ ∧ π = polyhedralPolicy z

/-- Definitional unfolding for `IsVertexTieBreakPolicy`. -/
theorem isVertexTieBreakPolicy_def {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d)))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsVertexTieBreakPolicy Z π =
      ∃ (K : ℕ) (_ : NeZero K) (z : Fin K → EuclideanSpace ℝ (Fin d)),
        Function.Injective z ∧ Set.range z = Z.extremePoints ℝ ∧
          π = polyhedralPolicy z := rfl

/-- Any nonempty compact convex polyhedron admits a canonical vertex tie-breaking policy. -/
theorem exists_isVertexTieBreakPolicy {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZ_poly : TauCeti.IsConvexPolyhedron Z) (hZne : Z.Nonempty) (hZc : IsCompact Z) :
    ∃ π, IsVertexTieBreakPolicy Z π := by
  classical
  have hfin : (Z.extremePoints ℝ).Finite := isConvexPolyhedron_extremePoints_finite hZ_poly
  obtain ⟨z₀, hz₀, _⟩ := isCompact_exists_isMinOn_mem_extremePoints hZc hZne 0
  have : Fintype (Z.extremePoints ℝ) := hfin.fintype
  let e : Fin (Fintype.card (Z.extremePoints ℝ)) ≃ Z.extremePoints ℝ :=
    (Fintype.equivFin (Z.extremePoints ℝ)).symm
  have hcard_pos : 0 < Fintype.card (Z.extremePoints ℝ) :=
    Fintype.card_pos_iff.mpr ⟨⟨z₀, hz₀⟩⟩
  let _ : NeZero (Fintype.card (Z.extremePoints ℝ)) := ⟨hcard_pos.ne'⟩
  let z : Fin (Fintype.card (Z.extremePoints ℝ)) → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ (e k).1
  refine ⟨polyhedralPolicy z, Fintype.card (Z.extremePoints ℝ), inferInstance, z,
    Subtype.val_injective.comp e.injective, ?_, rfl⟩
  ext w
  simp only [Set.mem_range, z]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2,
    fun hw ↦ ⟨e.symm ⟨w, hw⟩, by simp⟩⟩

/-- Any canonical vertex-ordered `polyhedralPolicy z` whose range equals `Z.extremePoints ℝ` is a
plug-in policy on nonempty compact `Z`. -/
theorem polyhedralPolicy_isPlugInPolicy {d K : ℕ} [NeZero K]
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZne : Z.Nonempty) (hZc : IsCompact Z)
    {z : Fin K → EuclideanSpace ℝ (Fin d)} (hz_range : Set.range z = Z.extremePoints ℝ) :
    IsPlugInPolicy Z (polyhedralPolicy z) := by
  intro t
  refine ⟨extremePoints_subset (hz_range ▸ polyhedralPolicy_mem_range z t), fun w hw ↦ ?_⟩
  obtain ⟨e, he_ext, he_min⟩ := isCompact_exists_isMinOn_mem_extremePoints hZc hZne t
  rw [← hz_range] at he_ext
  obtain ⟨m, rfl⟩ := he_ext
  exact (polyhedralPolicy_isMin z t m).trans (he_min hw)

/-- Every vertex tie-breaking policy on a nonempty compact set `Z` is a plug-in policy. -/
theorem IsVertexTieBreakPolicy.isPlugInPolicy {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hπ : IsVertexTieBreakPolicy Z π) : IsPlugInPolicy Z π := by
  obtain ⟨_, _, _, _, hz_range, rfl⟩ := hπ
  exact polyhedralPolicy_isPlugInPolicy hZne hZc hz_range

/-- Every vertex tie-breaking policy is Borel measurable. -/
theorem IsVertexTieBreakPolicy.measurable {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hπ : IsVertexTieBreakPolicy Z π) : Measurable π := by
  obtain ⟨K, _, z, _, _, rfl⟩ := hπ
  exact measurable_polyhedralPolicy z

/-- Transfer of bounded VC-linear-subgraph dimension under pullback along `φ : Ω → β`. -/
theorem hasVCLinearSubgraphDimLe_comp_map {Ω β : Type*} {d ν : ℕ}
    (φ : Ω → β) {𝒢 : Set (β → EuclideanSpace ℝ (Fin d))}
    (hvc : HasVCLinearSubgraphDimLe 𝒢 ν) :
    HasVCLinearSubgraphDimLe ((fun g ω ↦ g (φ ω)) '' 𝒢) ν := by
  classical
  rw [hasVCLinearSubgraphDimLe_iff, hasVCDimLe_iff] at hvc ⊢
  intro S hS hshat
  let ψ : Ω × EuclideanSpace ℝ (Fin d) × ℝ → β × EuclideanSpace ℝ (Fin d) × ℝ :=
    fun q ↦ (φ q.1, q.2.1, q.2.2)
  have hinj : Set.InjOn ψ (S : Set (Ω × EuclideanSpace ℝ (Fin d) × ℝ)) := by
    intro q₁ hq₁ q₂ hq₂ hψ
    by_contra hne
    have hT : ({q₁} : Set _) ⊆ (S : Set _) := Set.singleton_subset_iff.mpr hq₁
    obtain ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, hEq⟩ := shattersSet_iff.mp hshat hT
    have hmem1 : q₁ ∈ (S : Set _) ∩ {q | ⟪q.2.1, g (φ q.1)⟫ ≤ q.2.2} := by
      rw [hEq]; exact Set.mem_singleton q₁
    have hq2_in : q₂ ∈ {q | ⟪q.2.1, g (φ q.1)⟫ ≤ q.2.2} := by
      have h1 := hmem1.2
      simp only [Set.mem_ofPred_eq] at h1 ⊢
      have hφ1 : φ q₁.1 = φ q₂.1 := congrArg Prod.fst hψ
      have hβ : q₁.2.1 = q₂.2.1 := congrArg (fun q ↦ q.2.1) hψ
      have hr : q₁.2.2 = q₂.2.2 := congrArg (fun q ↦ q.2.2) hψ
      simpa only [← hφ1, ← hβ, ← hr] using h1
    have hmem2 : q₂ ∈ ({q₁} : Set _) := by rw [← hEq]; exact ⟨hq₂, hq2_in⟩
    exact hne (Set.mem_singleton_iff.mp hmem2).symm
  have hcard : (S.image ψ).card = ν + 1 := by
    rw [Finset.card_image_of_injOn hinj, hS]
  refine hvc (S.image ψ) hcard ?_
  rw [shattersSet_iff]
  intro T hT
  let T₀ : Set _ := S ∩ ψ ⁻¹' T
  have hT₀ : T₀ ⊆ (S : Set _) := Set.inter_subset_left
  obtain ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, hEq⟩ := shattersSet_iff.mp hshat hT₀
  refine ⟨{q | ⟪q.2.1, g q.1⟫ ≤ q.2.2}, ⟨g, hg, rfl⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro r ⟨hrS, hrC⟩
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hrS)
    have hq_in : q ∈ (S : Set _) ∩ {q | ⟪q.2.1, g (φ q.1)⟫ ≤ q.2.2} := ⟨hqS, hrC⟩
    rw [hEq] at hq_in
    exact hq_in.2
  · intro r hrT
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hrT))
    have hqT₀ : q ∈ T₀ := ⟨hqS, hrT⟩
    rw [← hEq] at hqT₀
    exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem ψ hqS), hqT₀.2⟩

end PolyhedralSetup

/-! ### Tie-hyperplane nullity, plug-in policy coincidence, and continuity off ties -/

section PolyhedralTieNullity

/-- Union of pairwise vertex-difference hyperplanes `{t | ⟪t, z k - z j⟫ = 0}` for `k < j`. -/
def tieHyperplanes {d K : ℕ} (z : Fin K → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ (k : Fin K) (j : Fin K) (_ : k < j), {t | ⟪t, z k - z j⟫ = 0}

/-- Definitional unfolding for `tieHyperplanes`. -/
theorem tieHyperplanes_def {d K : ℕ} (z : Fin K → EuclideanSpace ℝ (Fin d)) :
    tieHyperplanes z =
      ⋃ (k : Fin K) (j : Fin K) (_ : k < j), {t | ⟪t, z k - z j⟫ = 0} := rfl

/-- `tieHyperplanes z` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_tieHyperplanes {d K : ℕ} (z : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsClosed (tieHyperplanes z) := by
  rw [tieHyperplanes_def]
  refine isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_iUnion_of_finite fun _ ↦ ?_
  exact isClosed_eq (continuous_id.inner continuous_const) continuous_const

/-- Whenever `z` is injective, `tieHyperplanes z` has zero Lebesgue measure in `ℝ^d`. -/
theorem volume_tieHyperplanes {d K : ℕ} {z : Fin K → EuclideanSpace ℝ (Fin d)}
    (hz_inj : Function.Injective z) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (tieHyperplanes z) = 0 := by
  rw [tieHyperplanes_def]
  refine measure_iUnion_null fun k ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hkj ↦ ?_
  have hne : z k - z j ≠ 0 := sub_ne_zero.mpr (hz_inj.ne hkj.ne)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker ((innerSL ℝ (z k - z j) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
  have hS_eq : (S : Set (EuclideanSpace ℝ (Fin d))) = {t | ⟪t, z k - z j⟫ = 0} := by
    ext t
    change (innerSL ℝ (z k - z j)) t = 0 ↔ ⟪t, z k - z j⟫ = 0
    rw [innerSL_apply_apply, real_inner_comm]
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : z k - z j ∈ S := htop ▸ Submodule.mem_top
    change (innerSL ℝ (z k - z j)) (z k - z j) = 0 at hmem
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hmem
    exact hne hmem
  rw [← hS_eq]
  exact Measure.addHaar_submodule volume S hS_ne

/-- Off `tieHyperplanes z`, `polyhedralPolicy z t` is the unique minimizer on `Z`. -/
theorem isUniqueMinAt_polyhedralPolicy_of_not_mem_tieHyperplanes {d K : ℕ} [NeZero K]
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZc : IsCompact Z)
    (hZ_poly : TauCeti.IsConvexPolyhedron Z) {z : Fin K → EuclideanSpace ℝ (Fin d)}
    (hz_range : Set.range z = Z.extremePoints ℝ) {t : EuclideanSpace ℝ (Fin d)}
    (ht : t ∉ tieHyperplanes z) :
    IsUniqueMinAt Z t (polyhedralPolicy z t) := by
  classical
  let k₀ : Fin K := polyhedralBestIdx z t
  have hk₀_mem : polyhedralPolicy z t ∈ Z :=
    extremePoints_subset (hz_range ▸ polyhedralPolicy_mem_range z t)
  refine ⟨hk₀_mem, fun w hw hw_ne ↦ ?_⟩
  have hstrict_idx : ∀ m : Fin K, m ≠ k₀ → ⟪t, z k₀⟫ < ⟪t, z m⟫ := by
    intro m hm
    have hle : ⟪t, z k₀⟫ ≤ ⟪t, z m⟫ := polyhedralBestIdx_isMin z t m
    refine lt_of_le_of_ne hle fun heq ↦ ht ?_
    rw [tieHyperplanes_def]
    rcases lt_or_gt_of_ne hm with hmk | hkm
    · refine Set.mem_iUnion₂.mpr ⟨m, k₀, Set.mem_iUnion.mpr ⟨hmk, ?_⟩⟩
      simp only [Set.mem_ofPred_eq, inner_sub_right, heq, sub_self]
    · refine Set.mem_iUnion₂.mpr ⟨k₀, m, Set.mem_iUnion.mpr ⟨hkm, ?_⟩⟩
      simp only [Set.mem_ofPred_eq, inner_sub_right, heq, sub_self]
  have hcl : closure (convexHull ℝ (Z.extremePoints ℝ)) = Z :=
    closure_convexHull_extremePoints hZc hZ_poly.convex
  have hfin : (Z.extremePoints ℝ).Finite := hz_range ▸ Set.finite_range z
  have hcomp : IsCompact (convexHull ℝ (Z.extremePoints ℝ)) := hfin.isCompact_convexHull ℝ
  have hhull_eq : convexHull ℝ (Z.extremePoints ℝ) = Z := by
    rw [← hcomp.isClosed.closure_eq, hcl]
  have hw_hull : w ∈ convexHull ℝ (Set.range z) := by
    rw [hz_range, hhull_eq]
    exact hw
  obtain ⟨ι, _, c, p, hc_nn, hc_sum, hp_mem, hp_sum⟩ := mem_convexHull_iff_exists_fintype.mp hw_hull
  choose idx hidx using hp_mem
  have hex_other : ∃ i : ι, c i ≠ 0 ∧ idx i ≠ k₀ := by
    by_contra hnot
    push Not at hnot
    have hterm : ∀ i : ι, c i • p i = c i • z k₀ := fun i ↦ by
      by_cases hci : c i = 0
      · simp [hci]
      · rw [← hidx i, hnot i hci]
    have hw_eq : w = z k₀ := by
      calc w = ∑ i : ι, c i • p i := hp_sum.symm
        _ = ∑ i : ι, c i • z k₀ := Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (∑ i : ι, c i) • z k₀ := (Finset.sum_smul).symm
        _ = z k₀ := by rw [hc_sum, one_smul]
    exact hw_ne hw_eq
  obtain ⟨i₀, hc_ne0, hidx_ne⟩ := hex_other
  have hc_pos : 0 < c i₀ := lt_of_le_of_ne (hc_nn i₀) hc_ne0.symm
  have hterm_pos : 0 < c i₀ * (⟪t, p i₀⟫ - ⟪t, z k₀⟫) := by
    rw [← hidx i₀]
    exact mul_pos hc_pos (sub_pos.mpr (hstrict_idx (idx i₀) hidx_ne))
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ c i * (⟪t, p i⟫ - ⟪t, z k₀⟫) := fun i _ ↦ by
    rw [← hidx i]
    by_cases him : idx i = k₀
    · simp [him]
    · exact mul_nonneg (hc_nn i) (sub_nonneg.mpr (hstrict_idx (idx i) him).le)
  have hsum_pos : 0 < ∑ i : ι, c i * (⟪t, p i⟫ - ⟪t, z k₀⟫) :=
    hterm_pos.trans_le (Finset.single_le_sum hterm_nn (Finset.mem_univ i₀))
  have hdiff_eq : ⟪t, w⟫ - ⟪t, polyhedralPolicy z t⟫ = ∑ i : ι, c i * (⟪t, p i⟫ - ⟪t, z k₀⟫) := by
    change ⟪t, w⟫ - ⟪t, z k₀⟫ = _
    calc ⟪t, w⟫ - ⟪t, z k₀⟫
        = ⟪t, ∑ i : ι, c i • p i⟫ - (∑ i : ι, c i) * ⟪t, z k₀⟫ := by
          rw [hp_sum, hc_sum, one_mul]
      _ = (∑ i : ι, c i * ⟪t, p i⟫) - (∑ i : ι, c i * ⟪t, z k₀⟫) := by
          simp only [inner_sum, real_inner_smul_right, Finset.sum_mul]
      _ = ∑ i : ι, c i * (⟪t, p i⟫ - ⟪t, z k₀⟫) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Off `tieHyperplanes z`, `polyhedralPolicy z` is locally constant and hence continuous at `t`. -/
theorem eventuallyEq_polyhedralPolicy_of_not_mem_tieHyperplanes {d K : ℕ} [NeZero K]
    (z : Fin K → EuclideanSpace ℝ (Fin d)) {t : EuclideanSpace ℝ (Fin d)}
    (ht : t ∉ tieHyperplanes z) :
    ∀ᶠ s in 𝓝 t, polyhedralPolicy z s = polyhedralPolicy z t := by
  let k₀ : Fin K := polyhedralBestIdx z t
  have hstrict : ∀ m : Fin K, m ≠ k₀ → ⟪t, z k₀⟫ < ⟪t, z m⟫ := fun m hm ↦ by
    refine lt_of_le_of_ne (polyhedralBestIdx_isMin z t m) fun heq ↦ ht ?_
    rw [tieHyperplanes_def]
    rcases lt_or_gt_of_ne hm with hmk | hkm
    · refine Set.mem_iUnion₂.mpr ⟨m, k₀, Set.mem_iUnion.mpr ⟨hmk, ?_⟩⟩
      simp only [Set.mem_ofPred_eq, inner_sub_right, heq, sub_self]
    · refine Set.mem_iUnion₂.mpr ⟨k₀, m, Set.mem_iUnion.mpr ⟨hkm, ?_⟩⟩
      simp only [Set.mem_ofPred_eq, inner_sub_right, heq, sub_self]
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ (m : Fin K) (_ : m ≠ k₀), {s | ⟪s, z k₀⟫ < ⟪s, z m⟫}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun m ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have htU : t ∈ U := Set.mem_iInter₂.mpr fun m hm ↦ hstrict m hm
  filter_upwards [hU_open.mem_nhds htU] with s hs
  have hs_min : polyhedralBestIdx z s = k₀ := (polyhedralBestIdx_eq_iff z s k₀).mpr
    ⟨fun m ↦ by
      rcases eq_or_ne m k₀ with rfl | hm
      · exact le_rfl
      · exact (Set.mem_iInter₂.mp hs m hm).le,
     fun j hj ↦ Set.mem_iInter₂.mp hs j hj.ne⟩
  simp only [polyhedralPolicy_def, hs_min, k₀]

/-- Under `HasLipschitzLogCondDensity`, `f (X ω)` avoids `tieHyperplanes z` almost surely. -/
theorem ae_not_mem_tieHyperplanes_of_condDensity {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ] {d K : ℕ}
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L) {z : Fin K → EuclideanSpace ℝ (Fin d)}
    (hz_inj : Function.Injective z) {f : α → EuclideanSpace ℝ (Fin d)} (hf : f ∈ ℱ)
    (hf_meas : Measurable f) :
    ∀ᵐ ω ∂μ, f (X ω) ∉ tieHyperplanes z := by
  let N : Set (EuclideanSpace ℝ (Fin d)) := tieHyperplanes z
  have hN_meas : MeasurableSet N := (isClosed_tieHyperplanes z).measurableSet
  have hN_vol : (volume : Measure (EuclideanSpace ℝ (Fin d))) N = 0 :=
    volume_tieHyperplanes hz_inj
  let T : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ f (X ω)
  have hT_meas : Measurable T := hf_meas.comp hX_meas
  obtain ⟨g, hg⟩ := hcond.2 f hf
  have hcomp := ProbabilityTheory.compProd_map_condDistrib (μ := μ)
    hY_meas.aemeasurable hT_meas.aemeasurable
  have hpre_eq : T ⁻¹' N = (fun ω ↦ (Y ω, T ω)) ⁻¹' (Set.univ ×ˢ N) := by
    ext ω; simp
  have hmeas_zero : μ (T ⁻¹' N) = 0 := by
    rw [hpre_eq, ← Measure.map_apply (hY_meas.prodMk hT_meas) (MeasurableSet.univ.prod hN_meas),
      ← hcomp, Measure.compProd_apply (MeasurableSet.univ.prod hN_meas)]
    have hae_zero : ∀ᵐ y ∂(μ.map Y),
        (ProbabilityTheory.condDistrib T Y μ y) (Prod.mk y ⁻¹' (Set.univ ×ˢ N)) = 0 := by
      filter_upwards [hg] with y ⟨_, hκy⟩
      have hpre_y : Prod.mk y ⁻¹' (Set.univ ×ˢ N) = N := by ext t; simp
      rw [hpre_y, hκy, withDensity_apply _ hN_meas]
      exact setLIntegral_measure_zero _ _ hN_vol
    exact (lintegral_congr_ae hae_zero).trans (by simp)
  have hset : {a | ¬ f (X a) ∉ tieHyperplanes z} = T ⁻¹' N := by ext a; simp [T, N]
  exact ae_iff.mpr (hset ▸ hmeas_zero)

/-- Any measurable plug-in policy `π` agrees `μ`-a.e. with `polyhedralPolicy z` along `f ∘ X`
under `HasLipschitzLogCondDensity`. -/
theorem ae_plugInPolicy_eq_polyhedralPolicy {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ] {d K : ℕ} [NeZero K]
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    (hZ_poly : TauCeti.IsConvexPolyhedron Z) {X : Ω → α} (hX_meas : Measurable X)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    {z : Fin K → EuclideanSpace ℝ (Fin d)} (hz_inj : Function.Injective z)
    (hz_range : Set.range z = Z.extremePoints ℝ) {f : α → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ ℱ) (hf_meas : Measurable f) :
    ∀ᵐ ω ∂μ, π (f (X ω)) = polyhedralPolicy z (f (X ω)) := by
  filter_upwards [ae_not_mem_tieHyperplanes_of_condDensity hX_meas hY_meas hcond hz_inj hf
    hf_meas] with ω hω
  exact (isUniqueMinAt_polyhedralPolicy_of_not_mem_tieHyperplanes hZ.2.1 hZ_poly hz_range
    hω).eq_of_isPlugInPolicy hπ

/-- Any measurable plug-in policy `π` yields the exact same expected true decision loss as
`polyhedralPolicy z` for every `f ∈ ℱ` under `HasLipschitzLogCondDensity`. -/
theorem integral_trueDecisionLoss_eq_polyhedralPolicy {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ] {d K : ℕ} [NeZero K]
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    (hZ_poly : TauCeti.IsConvexPolyhedron Z) {X : Ω → α} (hX_meas : Measurable X)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    {z : Fin K → EuclideanSpace ℝ (Fin d)} (hz_inj : Function.Injective z)
    (hz_range : Set.range z = Z.extremePoints ℝ) {f : α → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ ℱ) (hf_meas : Measurable f) :
    ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ =
      ∫ ω, trueDecisionLoss (polyhedralPolicy z) (f (X ω)) (Y ω) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_plugInPolicy_eq_polyhedralPolicy hZ hZ_poly hX_meas hY_meas hcond hπ hz_inj
    hz_range hf hf_meas] with ω hω
  simp only [trueDecisionLoss_apply, hω]

/-- Pointwise convergence `u k → f` implies convergence of the expected decision loss under
`polyhedralPolicy z` when `f ∈ ℱ` satisfies `HasLipschitzLogCondDensity`. -/
theorem tendsto_integral_trueDecisionLoss_polyhedralPolicy {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d K : ℕ} [NeZero K]
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {z : Fin K → EuclideanSpace ℝ (Fin d)} (hz_inj : Function.Injective z)
    (hz_range : Set.range z = Z.extremePoints ℝ) {f : α → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ ℱ) (hf_meas : Measurable f) {u : ℕ → α → EuclideanSpace ℝ (Fin d)}
    (hu_meas : ∀ k, Measurable (u k))
    (hu_lim : ∀ a, Tendsto (fun k ↦ u k a) atTop (𝓝 (f a))) :
    Tendsto (fun k ↦ ∫ ω, trueDecisionLoss (polyhedralPolicy z) (u k (X ω)) (Y ω) ∂μ)
      atTop (𝓝 (∫ ω, trueDecisionLoss (polyhedralPolicy z) (f (X ω)) (Y ω) ∂μ)) := by
  have hB : 0 ≤ B := hZ.2.2.1.le
  have hπ₀_plug : IsPlugInPolicy Z (polyhedralPolicy z) :=
    polyhedralPolicy_isPlugInPolicy hZ.1 hZ.2.1 hz_range
  have hπ₀_meas : Measurable (polyhedralPolicy z) := measurable_polyhedralPolicy z
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_
    (integrable_const B) ?_ ?_
  · intro k
    exact (continuous_inner.measurable.comp
      (hY_meas.prodMk (hπ₀_meas.comp ((hu_meas k).comp hX_meas)))).aestronglyMeasurable
  · intro k
    filter_upwards [hY_bnd] with ω hω
    rw [Real.norm_eq_abs, trueDecisionLoss_apply]
    exact (abs_real_inner_le_norm (Y ω) _).trans
      ((mul_le_mul hω (hZ.2.2.2 _ (hπ₀_plug _).1) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul B))
  · filter_upwards [ae_not_mem_tieHyperplanes_of_condDensity hX_meas hY_meas hcond hz_inj hf
      hf_meas] with ω hω
    have hev : ∀ᶠ s in 𝓝 (f (X ω)), polyhedralPolicy z s = polyhedralPolicy z (f (X ω)) :=
      eventuallyEq_polyhedralPolicy_of_not_mem_tieHyperplanes z hω
    have hpi_tend : Tendsto (fun k ↦ polyhedralPolicy z (u k (X ω))) atTop
        (𝓝 (polyhedralPolicy z (f (X ω)))) :=
      tendsto_const_nhds.congr' ((hu_lim (X ω)).eventually (hev.mono fun _ h ↦ h.symm))
    exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hpi_tend

end PolyhedralTieNullity

/-! ### Uniform generalization bounds for compact convex polyhedra -/

section PolyhedralGeneralization

private lemma two_mul_log_two_div_le_poly {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
  have h2_lt : 2 < 1 / δ := (lt_div_iff₀ hδ).2 (by linarith)
  rw [Real.log_div two_ne_zero hδ.ne', show Real.log (1 / δ) = -Real.log δ by
    rw [one_div, Real.log_inv]]
  linarith [Real.log_lt_log zero_lt_two h2_lt,
    show Real.log (1 / δ) = -Real.log δ by rw [one_div, Real.log_inv]]

/-- Pointwise decomposition of `|empAvg(pgbLoss) - E[ℓ]|` for `f ∈ ℱ₀` using the countable
two-shift augmented class `𝒢₀_h = {ω ↦ f (X ω) - h • Y ω, ω ↦ f (X ω) + 0 • Y ω | f ∈ ℱ₀}`. -/
theorem polyhedral_pgbLoss_pointwise_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d n K : ℕ} [NeZero K]
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {ℱ₀ : Set (α → EuclideanSpace ℝ (Fin d))} (hℱ₀_sub : ℱ₀ ⊆ ℱ)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    {z : Fin K → EuclideanSpace ℝ (Fin d)} (hz_range : Set.range z = Z.extremePoints ℝ)
    {h : ℝ} (hh : 0 < h) (hhL : h < 1 / L) {ωs : Fin n → Ω} (hωs : ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1)
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : f ∈ ℱ₀) :
    let Y_clip : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ if ‖Y ω‖ ≤ 1 then Y ω else 0
    let 𝒢₀_h : Set (Ω → EuclideanSpace ℝ (Fin d)) :=
      ((fun f ω ↦ f (X ω) + (-h) • Y ω) '' ℱ₀) ∪
        ((fun f ω ↦ f (X ω) + (0 : ℝ) • Y ω) '' ℱ₀)
    |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
        ∫ ω, trueDecisionLoss (polyhedralPolicy z) (f (X ω)) (Y ω) ∂μ| ≤
      3 * empiricalSupDiscrepancy μ (polyhedralDecisionLossClass Y_clip z 𝒢₀_h) ωs +
        (Real.exp 1 - 1) * B * L * h := by
  intro Y_clip 𝒢₀_h
  have hB : 0 < B := hZ.2.2.1
  let π := polyhedralPolicy z
  have hπ : IsPlugInPolicy Z π := polyhedralPolicy_isPlugInPolicy hZ.1 hZ.2.1 hz_range
  have hπ_meas : Measurable π := measurable_polyhedralPolicy z
  let ℱ_loss := polyhedralDecisionLossClass Y_clip z 𝒢₀_h
  have hY_clip_bd : ∀ ω, ‖Y_clip ω‖ ≤ 1 := fun ω ↦ by
    dsimp only [Y_clip]
    split_ifs with hω
    · exact hω
    · simp
  have hz_bd : ∀ k, ‖z k‖ ≤ B := fun k ↦
    hZ.2.2.2 _ (extremePoints_subset (hz_range ▸ Set.mem_range_self k))
  have hY_clip_meas : Measurable Y_clip :=
    Measurable.ite (measurableSet_le hY_meas.norm measurable_const) hY_meas measurable_const
  have hℱ_loss_meas : ∀ u ∈ ℱ_loss, Measurable u := by
    rintro _ ⟨g, hg, rfl⟩
    have hg_meas : Measurable g := by
      rcases hg with ⟨f', hf', rfl⟩ | ⟨f', hf', rfl⟩
      · exact ((hℱ_meas f' (hℱ₀_sub hf')).comp hX_meas).add (hY_meas.const_smul (-h))
      · exact ((hℱ_meas f' (hℱ₀_sub hf')).comp hX_meas).add (hY_meas.const_smul (0 : ℝ))
    exact continuous_inner.measurable.comp (hY_clip_meas.prodMk (hπ_meas.comp hg_meas))
  have hℱ_loss_int : ∀ u ∈ ℱ_loss, Integrable u μ := fun u hu ↦
    Integrable.of_bound (hℱ_loss_meas u hu).aestronglyMeasurable B (ae_of_all μ fun ω ↦
      (Real.norm_eq_abs _).trans_le
        ((abs_le_of_mem_polyhedralDecisionLossClass hY_clip_bd hz_bd hu ω).trans_eq (one_mul B)))
  have hbd : BddAbove ((fun u ↦ |empiricalExpectation ωs u - ∫ ω, u ω ∂μ|) '' ℱ_loss) := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hemp_le : |empiricalExpectation ωs u| ≤ B := by
      rw [empiricalExpectation_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [hB.le]
      · refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ (abs_le_of_mem_polyhedralDecisionLossClass hY_clip_bd
            hz_bd hu (ωs i)).trans_eq (one_mul B))) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
          ?_
        simp [Fintype.card_fin, (Nat.cast_pos.mpr hn_pos).ne']
    have hint_le : |∫ ω, u ω ∂μ| ≤ B := by
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (ae_of_all μ fun ω ↦ (Real.norm_eq_abs _).trans_le
          ((abs_le_of_mem_polyhedralDecisionLossClass hY_clip_bd hz_bd hu ω).trans_eq (one_mul B)))
    exact (abs_sub _ _).trans (by linarith)
  let u₁ : Ω → ℝ := fun ω ↦ ⟪Y_clip ω, π (f (X ω) - h • Y ω)⟫
  let u₂ : Ω → ℝ := fun ω ↦ ⟪Y_clip ω, π (f (X ω))⟫
  have hu₁ : u₁ ∈ ℱ_loss := by
    refine ⟨fun ω ↦ f (X ω) + (-h) • Y ω, Or.inl ⟨f, hf, rfl⟩, ?_⟩
    ext ω; simp [u₁, π, sub_eq_add_neg, neg_smul]
  have hu₂ : u₂ ∈ ℱ_loss := by
    refine ⟨fun ω ↦ f (X ω) + (0 : ℝ) • Y ω, Or.inr ⟨f, hf, rfl⟩, ?_⟩
    ext ω; simp [u₂, π]
  have hd₁ : |empiricalExpectation ωs u₁ - ∫ ω, u₁ ω ∂μ| ≤ empiricalSupDiscrepancy μ ℱ_loss ωs :=
    abs_sub_le_empiricalSupDiscrepancy hbd hu₁
  have hd₂ : |empiricalExpectation ωs u₂ - ∫ ω, u₂ ω ∂μ| ≤ empiricalSupDiscrepancy μ ℱ_loss ωs :=
    abs_sub_le_empiricalSupDiscrepancy hbd hu₂
  have hu₂_ae : u₂ =ᵐ[μ] fun ω ↦ trueDecisionLoss π (f (X ω)) (Y ω) := by
    filter_upwards [hY_bnd] with ω hω
    simp [u₂, Y_clip, hω, trueDecisionLoss_apply]
  have hu₁_emp : ∀ i : Fin n, u₁ (ωs i) = ⟪Y (ωs i), π (f (X (ωs i)) - h • Y (ωs i))⟫ :=
    fun i ↦ by simp [u₁, Y_clip, hωs i]
  have hu₂_emp : ∀ i : Fin n, u₂ (ωs i) = trueDecisionLoss π (f (X (ωs i))) (Y (ωs i)) :=
    fun i ↦ by simp [u₂, Y_clip, hωs i, trueDecisionLoss_apply]
  have hint_sub : ∫ ω, u₁ ω ∂μ - ∫ ω, u₂ ω ∂μ ≤ (Real.exp 1 - 1) * B * L * h := by
    rw [← integral_sub (hℱ_loss_int u₁ hu₁) (hℱ_loss_int u₂ hu₂)]
    have hae : (fun ω ↦ u₁ ω - u₂ ω) =ᵐ[μ]
        fun ω ↦ ⟪Y ω, π (f (X ω) - h • Y ω) - π (f (X ω))⟫ := by
      filter_upwards [hY_bnd] with ω hω
      simp only [u₁, u₂, Y_clip, hω, ↓reduceIte, inner_sub_right]
    rw [integral_congr_ae hae]
    exact integral_inner_sub_pi_le hZ hX_meas hY_meas hY_bnd hcond hπ hπ_meas (hℱ₀_sub hf)
      (hℱ_meas f (hℱ₀_sub hf)) hh hhL
  let L_n_pgb : ℝ := (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))
  let L_n_true : ℝ := (n : ℝ)⁻¹ * ∑ i, trueDecisionLoss π (f (X (ωs i))) (Y (ωs i))
  have hLn_true_eq : L_n_true = empiricalExpectation ωs u₂ := by
    dsimp only [L_n_true]; rw [empiricalExpectation_def, Fintype.card_fin]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hu₂_emp i).symm
  have hsum_nn : 0 ≤ L_n_pgb - L_n_true := by
    dsimp only [L_n_pgb, L_n_true]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦
      (pgbLoss_sub_trueDecisionLoss_le hZ.2.1 hh hπ (f (X (ωs i))) (Y (ωs i))).1)
  have hsum_le : L_n_pgb - L_n_true ≤
      empiricalExpectation ωs u₁ - empiricalExpectation ωs u₂ := by
    dsimp only [L_n_pgb, L_n_true]
    rw [← mul_sub, ← Finset.sum_sub_distrib, empiricalExpectation_def, empiricalExpectation_def,
      Fintype.card_fin, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [hu₁_emp i, hu₂_emp i, trueDecisionLoss_apply, ← inner_sub_right]
    exact (pgbLoss_sub_trueDecisionLoss_le hZ.2.1 hh hπ (f (X (ωs i))) (Y (ωs i))).2
  have hpart1 : |L_n_pgb - L_n_true| ≤
      2 * empiricalSupDiscrepancy μ ℱ_loss ωs + (Real.exp 1 - 1) * B * L * h := by
    rw [abs_of_nonneg hsum_nn]
    have hsplit : empiricalExpectation ωs u₁ - empiricalExpectation ωs u₂ =
        (empiricalExpectation ωs u₁ - ∫ ω, u₁ ω ∂μ) -
          (empiricalExpectation ωs u₂ - ∫ ω, u₂ ω ∂μ) +
          (∫ ω, u₁ ω ∂μ - ∫ ω, u₂ ω ∂μ) := by ring
    linarith [hsum_le, hsplit, (abs_le.mp hd₁).2, (abs_le.mp hd₂).1, hint_sub]
  have hpart2 : |L_n_true - ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ| ≤
      empiricalSupDiscrepancy μ ℱ_loss ωs := by
    rw [hLn_true_eq, integral_congr_ae hu₂_ae.symm]
    exact hd₂
  have htri := abs_add_le (L_n_pgb - L_n_true)
    (L_n_true - ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ)
  have hsum_eq : (L_n_pgb - L_n_true) +
      (L_n_true - ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ) =
      L_n_pgb - ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ := by ring
  rw [hsum_eq] at htri
  exact htri.trans (by linarith)

/-- Uniform generalization error bound for compact convex polyhedral `Z` and any plug-in policy
`π`, additive form valid for all `ν : ℕ` (including `ν = 0`): for `0 < δ < 1 / 2` and
`0 < h < 1 / L`, with probability at least `1 - δ`,
`sup_{f ∈ ℱ} |(n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i)) -`
`E[trueDecisionLoss π (f (X ω)) (Y ω)]| ≤ C * B * (L * h + √(ν * log (|Z_∠| + 1) / n) +`
`√(log (1 / δ) / n))`. -/
theorem uniform_pgbLoss_sub_trueDecisionLoss_polyhedral :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {d n ν : ℕ}, 0 < n →
      ∀ {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}, HasBoundedFeasibleSet Z B →
      TauCeti.IsConvexPolyhedron Z →
      ∀ {X : Ω → α}, Measurable X → ∀ {Y : Ω → EuclideanSpace ℝ (Fin d)},
      Measurable Y → HasUnitBoundedResponse μ Y →
      ∀ {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ},
      HasLipschitzLogCondDensity μ X Y ℱ L → HasBoundedVCLinearSubgraphDim ℱ ν →
      ∀ {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsPlugInPolicy Z π → HasCountablePointwiseDenseVec ℱ →
      (∀ f ∈ ℱ, Measurable f) → ∀ {h δ : ℝ}, 0 < h → h < 1 / L → 0 < δ → δ < 1 / 2 →
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
        {ωs : Fin n → Ω |
          sSup ((fun f ↦
            |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
              ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ|) '' ℱ) ≤
            C * B * (L * h +
              √((ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ)) +
              √(Real.log (1 / δ) / (n : ℝ)))} := by
  obtain ⟨C₀, hC₀_pos, hkm⟩ := hu_kallus_mao_polyhedral_generalization_bound
  refine ⟨6 * C₀ + 6, by positivity, ?_⟩
  intro Ω α _ _ μ _ d n ν hn Z B hZ hZ_poly X hX_meas Y hY_meas hY_bnd ℱ L hcond hvc π hπ
    hsep hℱ_meas h δ hh hhL hδ hδ1
  obtain ⟨π₀, K, hK, z, hz_inj, hz_range, rfl⟩ := exists_isVertexTieBreakPolicy hZ_poly hZ.1 hZ.2.1
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hsep
  have hB : 0 < B := hZ.2.2.1
  have hL : 0 < L := hcond.1
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  let Y_clip : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ if ‖Y ω‖ ≤ 1 then Y ω else 0
  let 𝒢₀_h : Set (Ω → EuclideanSpace ℝ (Fin d)) :=
    ((fun f ω ↦ f (X ω) + (-h) • Y ω) '' ℱ₀) ∪
      ((fun f ω ↦ f (X ω) + (0 : ℝ) • Y ω) '' ℱ₀)
  let ℱ_loss := polyhedralDecisionLossClass Y_clip z 𝒢₀_h
  have hY_clip_bd : ∀ ω, ‖Y_clip ω‖ ≤ 1 := fun ω ↦ by
    dsimp only [Y_clip]; split_ifs with hω <;> [exact hω; simp]
  have hz_bd : ∀ k, ‖z k‖ ≤ B := fun k ↦
    hZ.2.2.2 _ (extremePoints_subset (hz_range ▸ Set.mem_range_self k))
  have hK_eq : K = (Z.extremePoints ℝ).ncard := by
    rw [← hz_range, Set.ncard_range_of_injective hz_inj, Nat.card_fin]
  have h𝒢₀_sub : 𝒢₀_h ⊆ (fun g ω ↦ g (X ω, Y ω)) '' augmentedPredictorClass ℱ := by
    rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact ⟨fun p ↦ f p.1 + (-h) • p.2, ⟨f, hℱ₀_sub hf, -h, rfl⟩, rfl⟩
    · exact ⟨fun p ↦ f p.1 + (0 : ℝ) • p.2, ⟨f, hℱ₀_sub hf, 0, rfl⟩, rfl⟩
  have hvc_Ω : HasVCLinearSubgraphDimLe 𝒢₀_h ν :=
    (hasVCLinearSubgraphDimLe_comp_map (fun ω ↦ (X ω, Y ω)) hvc).mono_left h𝒢₀_sub
  have hℱ_loss_cnt : ℱ_loss.Countable := ((hℱ₀_cnt.image _).union (hℱ₀_cnt.image _)).image _
  have hℱ_loss_sep : HasCountablePointwiseDense ℱ_loss :=
    HasCountablePointwiseDense.of_countable hℱ_loss_cnt
  have hY_clip_meas : Measurable Y_clip :=
    Measurable.ite (measurableSet_le hY_meas.norm measurable_const) hY_meas measurable_const
  have hℱ_loss_meas : ∀ u ∈ ℱ_loss, Measurable u := by
    rintro _ ⟨g, hg, rfl⟩
    have hg_meas : Measurable g := by
      rcases hg with ⟨f', hf', rfl⟩ | ⟨f', hf', rfl⟩
      · exact ((hℱ_meas f' (hℱ₀_sub hf')).comp hX_meas).add (hY_meas.const_smul (-h))
      · exact ((hℱ_meas f' (hℱ₀_sub hf')).comp hX_meas).add (hY_meas.const_smul (0 : ℝ))
    exact continuous_inner.measurable.comp
      (hY_clip_meas.prodMk ((measurable_polyhedralPolicy z).comp hg_meas))
  have hconc := hkm μ hn zero_le_one hB.le hY_clip_bd hz_bd hvc_Ω hℱ_loss_sep hℱ_loss_meas hδ
    (by linarith : δ ≤ 1)
  have hAe_pi : ∀ᵐ ωs ∂Pn, ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1 := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq.symm ▸ hY_bnd)
  have hlog2 := two_mul_log_two_div_le_poly hδ hδ1
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hsqrt_log : √(Real.log (2 / δ) / (n : ℝ)) ≤ 2 * √(Real.log (1 / δ) / (n : ℝ)) := by
    have h2sq : 2 * √(Real.log (1 / δ) / (n : ℝ)) = √((4 * Real.log (1 / δ)) / (n : ℝ)) := by
      rw [show (4 * Real.log (1 / δ)) / (n : ℝ) = 2 ^ 2 * (Real.log (1 / δ) / (n : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    rw [h2sq]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hexp1 : Real.exp 1 - 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
  let radPoly : ℝ := √((ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ))
  let tail1 : ℝ := √(Real.log (1 / δ) / (n : ℝ))
  let rhs : ℝ := (6 * C₀ + 6) * B * (L * h + radPoly + tail1)
  have hrhs_nn : 0 ≤ rhs := by dsimp [rhs, radPoly, tail1]; positivity
  let thresh : ℝ := C₀ * 1 * B * (√((ν : ℝ) * Real.log ((K : ℝ) + 1) / (n : ℝ)) +
    √(Real.log (2 / δ) / (n : ℝ)))
  have hsub : {ωs : Fin n → Ω | empiricalSupDiscrepancy μ ℱ_loss ωs ≤ thresh} ∩
      {ωs : Fin n → Ω | ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1} ⊆
      {ωs : Fin n → Ω | sSup ((fun f ↦
        |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
          ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ|) '' ℱ) ≤ rhs} := by
    rintro ωs ⟨hdisc, hY_all⟩
    simp only [Set.mem_ofPred_eq] at hdisc hY_all ⊢
    rcases ℱ.eq_empty_or_nonempty with rfl | hne
    · simpa using hrhs_nn
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hbound_f₀ : ∀ f₀ ∈ ℱ₀,
        |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f₀ (X (ωs i))) (Y (ωs i))) -
          ∫ ω, trueDecisionLoss (polyhedralPolicy z) (f₀ (X ω)) (Y ω) ∂μ| ≤ rhs :=
      fun f₀ hf₀ ↦ by
        have hpt := polyhedral_pgbLoss_pointwise_le hZ hX_meas hY_meas hY_bnd hcond hℱ₀_sub
          hℱ_meas hz_range hh hhL hY_all hf₀
        dsimp only at hpt
        have hrad_le : 3 * empiricalSupDiscrepancy μ ℱ_loss ωs ≤
            6 * C₀ * B * (radPoly + tail1) := by
          have hK_real : (K : ℝ) = ((Z.extremePoints ℝ).ncard : ℝ) := by exact_mod_cast hK_eq
          have hrad_nn : 0 ≤ radPoly := Real.sqrt_nonneg _
          have h1 : 3 * thresh ≤ 6 * C₀ * B * (radPoly + tail1) := by
            dsimp only [thresh]
            rw [hK_real, mul_one]
            have hstep1 : C₀ * B * (radPoly + √(Real.log (2 / δ) / (n : ℝ))) ≤
                C₀ * B * (2 * radPoly + 2 * tail1) :=
              mul_le_mul_of_nonneg_left (add_le_add (by linarith) hsqrt_log) (by positivity)
            linarith
          exact (mul_le_mul_of_nonneg_left hdisc (by norm_num)).trans h1
        have hbias_le : (Real.exp 1 - 1) * B * L * h ≤ 6 * B * (L * h) := by
          calc (Real.exp 1 - 1) * B * L * h = (Real.exp 1 - 1) * (B * (L * h)) := by ring
            _ ≤ 6 * (B * (L * h)) := mul_le_mul_of_nonneg_right hexp1 (by positivity)
            _ = 6 * B * (L * h) := by ring
        dsimp only [rhs]
        have hextra_nn : 0 ≤ 6 * C₀ * B * (L * h) + 6 * B * (radPoly + tail1) := by
          dsimp only [radPoly, tail1]; positivity
        linarith [hpt, hrad_le, hbias_le, hextra_nn]
    obtain ⟨u, hu, hu_lim⟩ := hℱ₀_lim f hf
    have hemp_tend : Tendsto (fun k ↦
        (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (u k (X (ωs i))) (Y (ωs i))) atTop
        (𝓝 ((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i)))) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      have hpos : 0 < 2 * B / h + 1 := by positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hu_lim (X (ωs i))) (ε / (2 * B / h + 1))
        (div_pos hε hpos)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hlip := lipschitz_pgbLoss hZ hh (Y (ωs i)) (u k (X (ωs i))) (f (X (ωs i)))
      have hdist : ‖u k (X (ωs i)) - f (X (ωs i))‖ < ε / (2 * B / h + 1) := by
        simpa only [dist_eq_norm] using hN k hk
      calc |pgbLoss Z h (u k (X (ωs i))) (Y (ωs i)) -
              pgbLoss Z h (f (X (ωs i))) (Y (ωs i))|
          ≤ (2 * B / h) * ‖u k (X (ωs i)) - f (X (ωs i))‖ := hlip
        _ ≤ (2 * B / h + 1) * ‖u k (X (ωs i)) - f (X (ωs i))‖ := by
            gcongr; linarith
        _ < (2 * B / h + 1) * (ε / (2 * B / h + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    have hexp_tend := tendsto_integral_trueDecisionLoss_polyhedralPolicy hZ hX_meas hY_meas hY_bnd
      hcond hz_inj hz_range hf (hℱ_meas f hf) (fun k ↦ hℱ_meas _ (hℱ₀_sub (hu k))) hu_lim
    have hdiff_tend := (hemp_tend.sub hexp_tend).abs
    have hle_poly :
        |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
          ∫ ω, trueDecisionLoss (polyhedralPolicy z) (f (X ω)) (Y ω) ∂μ| ≤ rhs :=
      le_of_tendsto hdiff_tend (Eventually.of_forall fun k ↦ hbound_f₀ (u k) (hu k))
    dsimp only
    rwa [integral_trueDecisionLoss_eq_polyhedralPolicy hZ hZ_poly hX_meas hY_meas hcond hπ hz_inj
      hz_range hf (hℱ_meas f hf)]
  have hnull : Pn {ωs : Fin n → Ω | ¬ ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1} = 0 := ae_iff.mp hAe_pi
  have hmeas_inter : Pn.real {ωs : Fin n → Ω | empiricalSupDiscrepancy μ ℱ_loss ωs ≤ thresh} ≤
      Pn.real ({ωs : Fin n → Ω | empiricalSupDiscrepancy μ ℱ_loss ωs ≤ thresh} ∩
        {ωs : Fin n → Ω | ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1}) := by
    let A := {ωs : Fin n → Ω | empiricalSupDiscrepancy μ ℱ_loss ωs ≤ thresh}
    let C := {ωs : Fin n → Ω | ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1}
    have hsplit : A ⊆ (A ∩ C) ∪ Cᶜ := fun ωs hωs ↦
      (em (ωs ∈ C)).elim (fun hc ↦ Or.inl ⟨hωs, hc⟩) Or.inr
    have hnull_real : Pn.real Cᶜ = 0 := by
      rw [measureReal_def, show Cᶜ = {ωs : Fin n → Ω | ¬ ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1} from rfl,
        hnull, ENNReal.toReal_zero]
    linarith [(measureReal_mono hsplit (measure_ne_top Pn _)).trans
      (measureReal_union_le (μ := Pn) (A ∩ C) Cᶜ)]
  exact hconc.trans (hmeas_inter.trans (measureReal_mono hsub))

/-- Multiplicative form of `uniform_pgbLoss_sub_trueDecisionLoss_polyhedral`, valid for all `ν : ℕ`
(including `ν = 0`, where `HasBoundedVCLinearSubgraphDim ℱ 0` forces `ℱ = ∅` or `d = 0`):
`sup_{f ∈ ℱ} |empAvg(pgbLoss) - E[trueDecisionLoss]| ≤`
`C * (B * L * h + B * √(ν * log (|Z_∠| + 1) * log (1 / δ) / n))`. -/
theorem uniform_pgbLoss_sub_trueDecisionLoss_polyhedral_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {d n ν : ℕ}, 0 < n →
      ∀ {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}, HasBoundedFeasibleSet Z B →
      TauCeti.IsConvexPolyhedron Z →
      ∀ {X : Ω → α}, Measurable X → ∀ {Y : Ω → EuclideanSpace ℝ (Fin d)},
      Measurable Y → HasUnitBoundedResponse μ Y →
      ∀ {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ},
      HasLipschitzLogCondDensity μ X Y ℱ L → HasBoundedVCLinearSubgraphDim ℱ ν →
      ∀ {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsPlugInPolicy Z π → HasCountablePointwiseDenseVec ℱ →
      (∀ f ∈ ℱ, Measurable f) → ∀ {h δ : ℝ}, 0 < h → h < 1 / L → 0 < δ → δ < 1 / 2 →
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
        {ωs : Fin n → Ω |
          sSup ((fun f ↦
            |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
              ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ|) '' ℱ) ≤
            C * (B * L * h +
              B * √((ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) *
                Real.log (1 / δ) / (n : ℝ)))} := by
  obtain ⟨C₀, hC₀_pos, hpoly⟩ := uniform_pgbLoss_sub_trueDecisionLoss_polyhedral
  refine ⟨4 * C₀, by positivity, ?_⟩
  intro Ω α _ _ μ _ d n ν hn Z B hZ hZ_poly X hX_meas Y hY_meas hY_bnd ℱ L hcond hvc π hπ
    hsep hℱ_meas h δ hh hhL hδ hδ1
  have hB : 0 < B := hZ.2.2.1
  have hL : 0 < L := hcond.1
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have hzero : ∀ ωs : Fin n → Ω,
        sSup ((fun f ↦
          |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
            ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ|) '' ℱ) ≤
          4 * C₀ * (B * L * h +
            B * √(((0 : ℕ) : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) *
              Real.log (1 / δ) / (n : ℝ))) := by
      intro ωs
      have hrhs_nn : 0 ≤ 4 * C₀ * (B * L * h +
          B * √(((0 : ℕ) : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) *
            Real.log (1 / δ) / (n : ℝ))) := by
        simp only [Nat.cast_zero, zero_mul, zero_div, Real.sqrt_zero, mul_zero, add_zero]
        positivity
      rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
      · simpa using hrhs_nn
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hsub_zero : ∀ f : α → EuclideanSpace ℝ (Fin 0),
            |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
              ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ| = 0 := fun f ↦ by
          have hv : ∀ s : EuclideanSpace ℝ (Fin 0), valueObj Z s = 0 := fun s ↦ by
            have hz0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Z := by
              obtain ⟨z₀, hz₀⟩ := hZ.1
              simpa [Subsingleton.elim z₀ 0] using hz₀
            refine le_antisymm ?_ ?_
            · exact (valueObj_le hZ.2.1 s hz0).trans_eq (by simp)
            · exact le_valueObj_of_forall hZ.1 s fun w _ ↦ by simp [Subsingleton.elim w 0]
          have hpgb0 : ∀ s y : EuclideanSpace ℝ (Fin 0), pgbLoss Z h s y = 0 := fun s y ↦ by
            rw [pgbLoss_apply, hv, hv, sub_self, zero_div]
          have htrue0 : ∀ s y : EuclideanSpace ℝ (Fin 0), trueDecisionLoss π s y = 0 := fun s y ↦ by
            rw [trueDecisionLoss_apply, Subsingleton.elim y 0, inner_zero_left]
          simp_rw [hpgb0, htrue0]
          simp
        refine (csSup_le (Set.Nonempty.image _ ⟨f₀, hf₀⟩) ?_).trans hrhs_nn
        rintro _ ⟨f, _, rfl⟩
        exact (hsub_zero f).le
      · exfalso
        have hne_univ : (Set.univ : Set Ω).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hE ↦ by
          have := measure_univ (μ := μ)
          simp [hE] at this
        obtain ⟨ω₀, _⟩ := hne_univ
        let y₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
        let Q := (α × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × ℝ
        let q : Q := ((X ω₀, y₀), y₀, ⟪y₀, f₀ (X ω₀)⟫)
        have hy₀_sq : ⟪y₀, y₀⟫ = 1 := by simp [y₀]
        have hshat : ShattersSet (linearSubgraphSets (augmentedPredictorClass ℱ)) ({q} : Set Q)
          := by
          rw [shattersSet_iff]
          intro T hT
          rcases Set.subset_singleton_iff_eq.mp hT with rfl | rfl
          · refine ⟨_, ⟨fun p ↦ f₀ p.1 + (1 : ℝ) • p.2, ⟨f₀, hf₀, 1, rfl⟩, rfl⟩, ?_⟩
            ext p
            simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro rfl
            dsimp only [q]
            rw [inner_add_right, one_smul, hy₀_sq]
            linarith
          · refine ⟨_, ⟨fun p ↦ f₀ p.1 + (0 : ℝ) • p.2, ⟨f₀, hf₀, 0, rfl⟩, rfl⟩, ?_⟩
            ext p
            simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
              and_iff_left_iff_imp]
            rintro rfl
            dsimp only [q]
            simp
        exact (hasVCDimLe_iff.mp (hasVCLinearSubgraphDimLe_iff.mp hvc)) {q}
          (Finset.card_singleton q) (by simpa using hshat)
    calc 1 - δ ≤ 1 := by linarith
      _ = (Measure.pi fun _ : Fin n ↦ μ).real Set.univ := by rw [probReal_univ]
      _ = (Measure.pi fun _ : Fin n ↦ μ).real
            {ωs : Fin n → Ω |
              sSup ((fun f ↦
                |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
                  ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ|) '' ℱ) ≤
                4 * C₀ * (B * L * h +
                  B * √(((0 : ℕ) : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) *
                    Real.log (1 / δ) / (n : ℝ)))} := by
            congr 1; exact (Set.eq_univ_iff_forall.mpr hzero).symm
  · obtain ⟨π₀, K, hK, z, hz_inj, hz_range, rfl⟩ :=
      exists_isVertexTieBreakPolicy hZ_poly hZ.1 hZ.2.1
    have hK_eq : K = (Z.extremePoints ℝ).ncard := by
      rw [← hz_range, Set.ncard_range_of_injective hz_inj, Nat.card_fin]
    have hK1 : (1 : ℝ) ≤ (Z.extremePoints ℝ).ncard := by
      rw [← hK_eq]; exact_mod_cast NeZero.pos K
    have hlog2_gt : 1 / 2 < Real.log 2 := by
      have hlog4 := Real.log_lt_log (Real.exp_pos 1)
        (lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (4 : ℝ)))
      rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog4
      norm_num at hlog4; linarith
    let L1 : ℝ := Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1)
    let L2 : ℝ := Real.log (1 / δ)
    have h2_lt : 2 < 1 / δ := (lt_div_iff₀ hδ).mpr (by linarith)
    have hL1 : 1 / 2 < L1 := hlog2_gt.trans_le (Real.log_le_log zero_lt_two (by linarith))
    have hL2 : 1 / 2 < L2 := hlog2_gt.trans (Real.log_lt_log zero_lt_two h2_lt)
    have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    have h1_le_4L2 : 1 ≤ 4 * L2 := by linarith
    have h1_le_4nuL1 : 1 ≤ 4 * (ν : ℝ) * L1 := by nlinarith
    have hrad_bd : √((ν : ℝ) * L1 / (n : ℝ)) ≤ 2 * √((ν : ℝ) * L1 * L2 / (n : ℝ)) := by
      rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      calc (ν : ℝ) * L1 / (n : ℝ) ≤ (ν : ℝ) * L1 * (4 * L2) / (n : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            calc (ν : ℝ) * L1 = (ν : ℝ) * L1 * 1 := by ring
              _ ≤ (ν : ℝ) * L1 * (4 * L2) := mul_le_mul_of_nonneg_left h1_le_4L2 (by positivity)
        _ = 2 ^ 2 * ((ν : ℝ) * L1 * L2 / (n : ℝ)) := by ring
    have htail_bd : √(L2 / (n : ℝ)) ≤ 2 * √((ν : ℝ) * L1 * L2 / (n : ℝ)) := by
      rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      calc L2 / (n : ℝ) ≤ (4 * (ν : ℝ) * L1) * L2 / (n : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            calc L2 = 1 * L2 := by ring
              _ ≤ (4 * (ν : ℝ) * L1) * L2 := mul_le_mul_of_nonneg_right h1_le_4nuL1 (by linarith)
        _ = 2 ^ 2 * ((ν : ℝ) * L1 * L2 / (n : ℝ)) := by ring
    have hgen := hpoly hn hZ hZ_poly hX_meas hY_meas hY_bnd hcond hvc hπ hsep
      hℱ_meas hh hhL hδ hδ1
    refine hgen.trans (measureReal_mono fun ωs hωs ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hωs ⊢
    refine hωs.trans ?_
    have hLh_nn : 0 ≤ L * h := mul_nonneg hL.le hh.le
    calc C₀ * B * (L * h + √((ν : ℝ) * L1 / (n : ℝ)) + √(L2 / (n : ℝ)))
        ≤ C₀ * B * (4 * (L * h) + 4 * √((ν : ℝ) * L1 * L2 / (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₀_pos.le hB.le)
          linarith [hrad_bd, htail_bd, hLh_nn]
      _ = 4 * C₀ * (B * L * h + B * √((ν : ℝ) * L1 * L2 / (n : ℝ))) := by ring

end PolyhedralGeneralization

end Papers.arxiv_2402_03256

end
