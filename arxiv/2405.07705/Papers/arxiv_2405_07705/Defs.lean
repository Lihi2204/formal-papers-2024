module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Agarwal, Varun Jindal, "Set
   Convergences via bornology", arXiv:2405.07705, https://arxiv.org/abs/2405.07705. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.BornologyConvergence
public import PaperLib.Topology.Hyperspace.GapTopology
public import PaperLib.Topology.MetricSpace.AlmostConvex

/-!
# Core Definitions and Carrier Bridges for Set Convergences via Bornology

This module sets up the shared definitions and canonical carrier bridges for the formalization of
Yogesh Agarwal and Varun Jindal's *Set Convergences via bornology* (`arXiv:2405.07705v1`),
under standard Lean axioms:

- `nonemptySets`: bridges a Mathlib `Bornology X` to its nonempty bounded family
  $\mathcal{S} \subseteq \mathcal{P}_0(X)$, with canonical specializations for finite
  ($\mathcal{F}(X)$), metrically bounded ($\mathcal{B}_d(X)$), arbitrary nonempty
  ($\mathcal{P}_0(X)$), relatively compact ($\mathcal{K}(X)$), and totally bounded
  ($\mathcal{T}\mathcal{B}_d(X)$) subsets.
- `IsLowerBornConv`, `IsUpperBornConv`, `IsBornConv`: lower, upper, and two-sided bornological
  convergence along a filter for arbitrary nonempty families
  $\mathcal{S} \subseteq \mathcal{P}_0(X)$, together with exact equivalence bridges to
  `Bornology.IsLowerFilterLim`, `Bornology.IsUpperFilterLim`, and `Bornology.IsFilterLim`.
- `funEnlargement`: the variable-radius $f$-enlargement
  $B_d(A, f) = \bigcup_{x \in A} B_d(x, f(x))$ of a subset $A \subseteq X$ by a positive function
  $f \in \mathcal{Z}^+$, together with openness, monotonicity, closure-inclusion, and
  uniform-gap characterization lemmas (`pos_sInf_sub_iff`).
- `IsUpperFunEnlargementMiss`: the miss-type condition via $f$- and $g$-enlargements from
  Section 4.

## Main declarations

- `Papers.«arxiv-2405.07705».nonemptySets`, `Papers.«arxiv-2405.07705».finiteNonemptySets`,
  `Papers.«arxiv-2405.07705».boundedNonemptySets`,
  `Papers.«arxiv-2405.07705».univNonemptySets`,
  `Papers.«arxiv-2405.07705».relCompactNonemptySets`,
  `Papers.«arxiv-2405.07705».totallyBoundedNonemptySets`.
- `Papers.«arxiv-2405.07705».IsLowerBornConv`, `Papers.«arxiv-2405.07705».IsUpperBornConv`,
  `Papers.«arxiv-2405.07705».IsBornConv`.
- `Papers.«arxiv-2405.07705».funEnlargement`, `Papers.«arxiv-2405.07705».pos_sInf_sub_iff`,
  `Papers.«arxiv-2405.07705».IsUpperFunEnlargementMiss`.

## Source correspondence

- `Set_Convergences_via_bornology_YV.tex`, Section 2 (`Preliminaries`, L91-184) and Section 4
  (`funEnlargement` / $\mathcal{Z}^+$, L245-257).
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2405_07705

/-! ### Part 1: Nonempty-Bounded Families of a Bornology -/

section BornologyFamilies

/-- The family of nonempty `b`-bounded subsets of `X`, corresponding to the paper's convention
that a bornology is a hereditary, finite-union-closed cover in $\mathcal{P}_0(X)$. -/
def nonemptySets {X : Type*} (b : Bornology X) : Set (Set X) :=
  {S : Set X | S.Nonempty ∧ @Bornology.IsBounded X b S}

/-- Definitional unfolding of `nonemptySets`. -/
theorem nonemptySets_def {X : Type*} (b : Bornology X) :
    nonemptySets b = {S : Set X | S.Nonempty ∧ @Bornology.IsBounded X b S} := by rfl

@[simp, grind =]
theorem mem_nonemptySets {X : Type*} {b : Bornology X} {S : Set X} :
    S ∈ nonemptySets b ↔ S.Nonempty ∧ @Bornology.IsBounded X b S := by rfl

/-- Every member of `nonemptySets b` is nonempty. -/
theorem nonempty_of_mem_nonemptySets {X : Type*} {b : Bornology X} {S : Set X}
    (hS : S ∈ nonemptySets b) : S.Nonempty := hS.1

/-- Every member of `nonemptySets b` is bounded in `b`. -/
theorem isBounded_of_mem_nonemptySets {X : Type*} {b : Bornology X} {S : Set X}
    (hS : S ∈ nonemptySets b) : @Bornology.IsBounded X b S := hS.2

/-- Every singleton belongs to `nonemptySets b`. -/
theorem singleton_mem_nonemptySets {X : Type*} (b : Bornology X) (x : X) :
    ({x} : Set X) ∈ nonemptySets b :=
  ⟨Set.singleton_nonempty x, @Bornology.isBounded_singleton X b x⟩

/-- `nonemptySets b` is closed under binary unions. -/
theorem union_mem_nonemptySets {X : Type*} {b : Bornology X} {S₁ S₂ : Set X}
    (h₁ : S₁ ∈ nonemptySets b) (h₂ : S₂ ∈ nonemptySets b) :
    S₁ ∪ S₂ ∈ nonemptySets b :=
  ⟨h₁.1.mono Set.subset_union_left, @Bornology.IsBounded.union X b S₁ S₂ h₁.2 h₂.2⟩

/-- `nonemptySets b` is hereditary on nonempty subsets. -/
theorem subset_mem_nonemptySets {X : Type*} {b : Bornology X} {S₁ S₂ : Set X}
    (hne : S₁.Nonempty) (hsub : S₁ ⊆ S₂) (h₂ : S₂ ∈ nonemptySets b) :
    S₁ ∈ nonemptySets b :=
  ⟨hne, @Bornology.IsBounded.subset X b S₁ S₂ h₂.2 hsub⟩

/-- On a nonempty carrier, `nonemptySets b` is nonempty. -/
theorem nonempty_nonemptySets {X : Type*} [Nonempty X] (b : Bornology X) :
    (nonemptySets b).Nonempty :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨{x}, singleton_mem_nonemptySets b x⟩

/-- Monotonicity of `nonemptySets` along the bornology refinement order. -/
theorem nonemptySets_mono {X : Type*} {b₁ b₂ : Bornology X} (hb : b₁ ≤ b₂) :
    nonemptySets b₁ ⊆ nonemptySets b₂ :=
  fun _ ⟨hne, hbd⟩ ↦ ⟨hne, @Bornology.IsBounded.mono X b₁ b₂ _ hbd hb⟩

/-- The family $\mathcal{F}(X)$ of nonempty finite subsets of `X`. -/
def finiteNonemptySets (X : Type*) : Set (Set X) :=
  nonemptySets (⊥ : Bornology X)

/-- Definitional unfolding of `finiteNonemptySets`. -/
theorem finiteNonemptySets_def (X : Type*) :
    finiteNonemptySets X = nonemptySets (⊥ : Bornology X) := by rfl

@[simp, grind =]
theorem finiteNonemptySets_eq (X : Type*) :
    finiteNonemptySets X = {S : Set X | S.Nonempty ∧ S.Finite} := by
  ext S; simp [finiteNonemptySets_def, nonemptySets_def, Bornology.isBounded_bot_iff]

/-- The family $\mathcal{B}_d(X)$ of nonempty $d$-bounded subsets of a pseudometric space `X`. -/
def boundedNonemptySets (X : Type*) [PseudoMetricSpace X] : Set (Set X) :=
  nonemptySets (inferInstance : Bornology X)

/-- Definitional unfolding of `boundedNonemptySets`. -/
theorem boundedNonemptySets_def (X : Type*) [PseudoMetricSpace X] :
    boundedNonemptySets X = nonemptySets (inferInstance : Bornology X) := by rfl

@[simp, grind =]
theorem mem_boundedNonemptySets_iff {X : Type*} [PseudoMetricSpace X] {S : Set X} :
    S ∈ boundedNonemptySets X ↔ S.Nonempty ∧ Bornology.IsBounded S := by rfl

/-- The family $\mathcal{P}_0(X)$ of all nonempty subsets of `X`. -/
def univNonemptySets (X : Type*) : Set (Set X) :=
  nonemptySets (⊤ : Bornology X)

/-- Definitional unfolding of `univNonemptySets`. -/
theorem univNonemptySets_def (X : Type*) :
    univNonemptySets X = nonemptySets (⊤ : Bornology X) := by rfl

@[simp, grind =]
theorem univNonemptySets_eq (X : Type*) :
    univNonemptySets X = {S : Set X | S.Nonempty} := by
  ext S; simp [univNonemptySets_def, nonemptySets_def]

/-- The family $\mathcal{K}(X)$ of nonempty relatively compact subsets of `X`. -/
def relCompactNonemptySets (X : Type*) [TopologicalSpace X] [R0Space X] : Set (Set X) :=
  nonemptySets (Bornology.relativelyCompact X)

/-- Definitional unfolding of `relCompactNonemptySets`. -/
theorem relCompactNonemptySets_def (X : Type*) [TopologicalSpace X] [R0Space X] :
    relCompactNonemptySets X = nonemptySets (Bornology.relativelyCompact X) := by rfl

@[simp, grind =]
theorem mem_relCompactNonemptySets_iff {X : Type*} [TopologicalSpace X] [R0Space X] {S : Set X} :
    S ∈ relCompactNonemptySets X ↔ S.Nonempty ∧ IsCompact (closure S) := by
  rw [relCompactNonemptySets_def, mem_nonemptySets, Bornology.relativelyCompact.isBounded_iff]

/-- The family $\mathcal{T}\mathcal{B}_d(X)$ of nonempty totally bounded subsets of `X`. -/
def totallyBoundedNonemptySets (X : Type*) [UniformSpace X] : Set (Set X) :=
  nonemptySets (Bornology.totallyBounded X)

/-- Definitional unfolding of `totallyBoundedNonemptySets`. -/
theorem totallyBoundedNonemptySets_def (X : Type*) [UniformSpace X] :
    totallyBoundedNonemptySets X = nonemptySets (Bornology.totallyBounded X) := by rfl

@[simp, grind =]
theorem mem_totallyBoundedNonemptySets_iff {X : Type*} [UniformSpace X] {S : Set X} :
    S ∈ totallyBoundedNonemptySets X ↔ S.Nonempty ∧ TotallyBounded S := by
  rw [totallyBoundedNonemptySets_def, mem_nonemptySets, Bornology.isBounded_totallyBounded_iff]

/-- Every nonempty finite set is nonempty relatively compact on an $R_0$ space. -/
theorem finiteNonemptySets_subset_relCompact {X : Type*} [TopologicalSpace X] [R0Space X] :
    finiteNonemptySets X ⊆ relCompactNonemptySets X :=
  nonemptySets_mono bot_le

/-- Every nonempty relatively compact set is nonempty totally bounded. -/
theorem relCompactNonemptySets_subset_totallyBounded {X : Type*} [PseudoMetricSpace X] :
    relCompactNonemptySets X ⊆ totallyBoundedNonemptySets X :=
  nonemptySets_mono (Bornology.relativelyCompact_le_totallyBounded X)

/-- Every nonempty totally bounded set is nonempty metrically bounded. -/
theorem totallyBoundedNonemptySets_subset_bounded {X : Type*} [PseudoMetricSpace X] :
    totallyBoundedNonemptySets X ⊆ boundedNonemptySets X :=
  nonemptySets_mono (Bornology.totallyBounded_le_metric X)

/-- Every nonempty metrically bounded set belongs to `univNonemptySets X`. -/
theorem boundedNonemptySets_subset_univ {X : Type*} [PseudoMetricSpace X] :
    boundedNonemptySets X ⊆ univNonemptySets X :=
  nonemptySets_mono le_top

end BornologyFamilies

/-! ### Part 2: Bornological Convergence and Bridges -/

section BornologicalConvergence

variable {X : Type*} [PseudoMetricSpace X]

/-- Lower bornological convergence ($\mathcal{S}^-$-convergence) along a filter `L` for an
arbitrary family `𝒮 ⊆ 𝒫₀(X)`. -/
def IsLowerBornConv (𝒮 : Set (Set X)) {ι : Type*} (L : Filter ι)
    (A_ : ι → Set X) (A : Set X) : Prop :=
  ∀ S ∈ 𝒮, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, A ∩ S ⊆ Metric.thickening ε (A_ i)

/-- Definitional unfolding of `IsLowerBornConv`. -/
theorem isLowerBornConv_def (𝒮 : Set (Set X)) {ι : Type*} (L : Filter ι)
    (A_ : ι → Set X) (A : Set X) :
    IsLowerBornConv 𝒮 L A_ A =
      (∀ S ∈ 𝒮, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, A ∩ S ⊆ Metric.thickening ε (A_ i)) := by rfl

@[simp, grind =]
theorem isLowerBornConv_iff {𝒮 : Set (Set X)} {ι : Type*} {L : Filter ι}
    {A_ : ι → Set X} {A : Set X} :
    IsLowerBornConv 𝒮 L A_ A ↔
      ∀ S ∈ 𝒮, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, A ∩ S ⊆ Metric.thickening ε (A_ i) := by rfl

/-- Upper bornological convergence ($\mathcal{S}^+$-convergence) along a filter `L` for an
arbitrary family `𝒮 ⊆ 𝒫₀(X)`. -/
def IsUpperBornConv (𝒮 : Set (Set X)) {ι : Type*} (L : Filter ι)
    (A_ : ι → Set X) (A : Set X) : Prop :=
  ∀ S ∈ 𝒮, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, A_ i ∩ S ⊆ Metric.thickening ε A

/-- Definitional unfolding of `IsUpperBornConv`. -/
theorem isUpperBornConv_def (𝒮 : Set (Set X)) {ι : Type*} (L : Filter ι)
    (A_ : ι → Set X) (A : Set X) :
    IsUpperBornConv 𝒮 L A_ A =
      (∀ S ∈ 𝒮, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, A_ i ∩ S ⊆ Metric.thickening ε A) := by rfl

@[simp, grind =]
theorem isUpperBornConv_iff {𝒮 : Set (Set X)} {ι : Type*} {L : Filter ι}
    {A_ : ι → Set X} {A : Set X} :
    IsUpperBornConv 𝒮 L A_ A ↔
      ∀ S ∈ 𝒮, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, A_ i ∩ S ⊆ Metric.thickening ε A := by rfl

/-- Two-sided bornological convergence ($\mathcal{S}$-convergence) along a filter `L` for an
arbitrary family `𝒮 ⊆ 𝒫₀(X)`. -/
def IsBornConv (𝒮 : Set (Set X)) {ι : Type*} (L : Filter ι)
    (A_ : ι → Set X) (A : Set X) : Prop :=
  IsLowerBornConv 𝒮 L A_ A ∧ IsUpperBornConv 𝒮 L A_ A

/-- Definitional unfolding of `IsBornConv`. -/
theorem isBornConv_def (𝒮 : Set (Set X)) {ι : Type*} (L : Filter ι)
    (A_ : ι → Set X) (A : Set X) :
    IsBornConv 𝒮 L A_ A = (IsLowerBornConv 𝒮 L A_ A ∧ IsUpperBornConv 𝒮 L A_ A) := by rfl

@[simp, grind =]
theorem isBornConv_iff {𝒮 : Set (Set X)} {ι : Type*} {L : Filter ι}
    {A_ : ι → Set X} {A : Set X} :
    IsBornConv 𝒮 L A_ A ↔ IsLowerBornConv 𝒮 L A_ A ∧ IsUpperBornConv 𝒮 L A_ A := by rfl

/-- Antitonicity of `IsUpperBornConv` in the family `𝒮`. -/
theorem IsUpperBornConv.mono_family {𝒮₁ 𝒮₂ : Set (Set X)} {ι : Type*} {L : Filter ι}
    {A_ : ι → Set X} {A : Set X} (h : IsUpperBornConv 𝒮₂ L A_ A) (h𝒮 : 𝒮₁ ⊆ 𝒮₂) :
    IsUpperBornConv 𝒮₁ L A_ A :=
  fun S hS ε hε ↦ h S (h𝒮 hS) ε hε

/-- Exact equivalence between `IsLowerBornConv (nonemptySets b)` and PaperLib's
`Bornology.IsLowerFilterLim b`. -/
theorem isLowerBornConv_nonemptySets_iff {b : Bornology X} {ι : Type*} {L : Filter ι}
    {A_ : ι → Set X} {A : Set X} :
    IsLowerBornConv (nonemptySets b) L A_ A ↔ Bornology.IsLowerFilterLim b L A_ A := by
  refine ⟨fun h S hS ε hε ↦ ?_, fun h S hS ε hε ↦ h S hS.2 ε hε⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact Filter.Eventually.of_forall fun _ ↦ by simp
  · exact h S ⟨hSne, hS⟩ ε hε

/-- Exact equivalence between `IsUpperBornConv (nonemptySets b)` and PaperLib's
`Bornology.IsUpperFilterLim b`. -/
theorem isUpperBornConv_nonemptySets_iff {b : Bornology X} {ι : Type*} {L : Filter ι}
    {A_ : ι → Set X} {A : Set X} :
    IsUpperBornConv (nonemptySets b) L A_ A ↔ Bornology.IsUpperFilterLim b L A_ A := by
  refine ⟨fun h S hS ε hε ↦ ?_, fun h S hS ε hε ↦ h S hS.2 ε hε⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact Filter.Eventually.of_forall fun _ ↦ by simp
  · exact h S ⟨hSne, hS⟩ ε hε

/-- Exact equivalence between `IsBornConv (nonemptySets b)` and PaperLib's
`Bornology.IsFilterLim b`. -/
theorem isBornConv_nonemptySets_iff {b : Bornology X} {ι : Type*} {L : Filter ι}
    {A_ : ι → Set X} {A : Set X} :
    IsBornConv (nonemptySets b) L A_ A ↔ Bornology.IsFilterLim b L A_ A :=
  and_congr isLowerBornConv_nonemptySets_iff isUpperBornConv_nonemptySets_iff

/-- A bornology is stable under small enlargements iff every member of `nonemptySets b` has a
positive thickening in `nonemptySets b`. -/
theorem isEnlargementStable_iff_nonemptySets {b : Bornology X} :
    Bornology.IsEnlargementStable X b ↔
      ∀ S ∈ nonemptySets b, ∃ ε : ℝ, 0 < ε ∧ Metric.thickening ε S ∈ nonemptySets b := by
  rw [Bornology.isEnlargementStable_iff]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · obtain ⟨ζ, hζ, hbd⟩ := h S hS.2
    exact ⟨ζ, hζ, hS.1.mono (Metric.self_subset_thickening hζ S), hbd⟩
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨1, one_pos, by simp [@Bornology.isBounded_empty X b]⟩
    · obtain ⟨ζ, hζ, hmem⟩ := h S ⟨hSne, hS⟩
      exact ⟨ζ, hζ, hmem.2⟩

end BornologicalConvergence

/-! ### Part 3: Variable-Radius $f$-Enlargements and Section 4 Miss Condition -/

section FunEnlargement

variable {X : Type*} [PseudoMetricSpace X]

/-- The $f$-enlargement $B_d(A, f) = \bigcup_{x \in A} B_d(x, f(x))$ of a subset `A : Set X` by
a function `f : X → ℝ`. -/
def funEnlargement (A : Set X) (f : X → ℝ) : Set X :=
  ⋃ x ∈ A, Metric.ball x (f x)

/-- Definitional unfolding of `funEnlargement`. -/
theorem funEnlargement_def (A : Set X) (f : X → ℝ) :
    funEnlargement A f = ⋃ x ∈ A, Metric.ball x (f x) := by rfl

@[simp, grind =]
theorem mem_funEnlargement_iff {A : Set X} {f : X → ℝ} {y : X} :
    y ∈ funEnlargement A f ↔ ∃ x ∈ A, dist y x < f x := by
  simp [funEnlargement_def, Metric.mem_ball]

@[simp, grind =]
theorem funEnlargement_empty (f : X → ℝ) : funEnlargement (∅ : Set X) f = ∅ := by
  simp [funEnlargement_def]

@[simp]
theorem funEnlargement_const (A : Set X) (r : ℝ) :
    funEnlargement A (fun _ ↦ r) = Metric.thickening r A := by
  rw [funEnlargement_def, Metric.thickening_eq_biUnion_ball]

/-- Every `funEnlargement A f` is open in `X`. -/
theorem isOpen_funEnlargement (A : Set X) (f : X → ℝ) : IsOpen (funEnlargement A f) := by
  rw [funEnlargement_def]
  exact isOpen_biUnion fun x _ ↦ Metric.isOpen_ball

/-- If `∀ x ∈ A, 0 < f x`, then `A ⊆ funEnlargement A f`. -/
theorem subset_funEnlargement {A : Set X} {f : X → ℝ} (hf : ∀ x ∈ A, 0 < f x) :
    A ⊆ funEnlargement A f := fun x hx ↦
  mem_funEnlargement_iff.mpr ⟨x, hx, by simpa only [dist_self] using hf x hx⟩

/-- If `A.Nonempty` and `∀ x ∈ A, 0 < f x`, then `(funEnlargement A f).Nonempty`. -/
theorem nonempty_funEnlargement {A : Set X} (hA : A.Nonempty) {f : X → ℝ}
    (hf : ∀ x ∈ A, 0 < f x) : (funEnlargement A f).Nonempty :=
  hA.mono (subset_funEnlargement hf)

/-- Monotonicity of `funEnlargement` in the set argument. -/
theorem funEnlargement_mono_set {A B : Set X} (hAB : A ⊆ B) (f : X → ℝ) :
    funEnlargement A f ⊆ funEnlargement B f := by
  intro y hy
  obtain ⟨x, hxA, hdist⟩ := mem_funEnlargement_iff.mp hy
  exact mem_funEnlargement_iff.mpr ⟨x, hAB hxA, hdist⟩

/-- Monotonicity of `funEnlargement` in the radius function on `A`. -/
theorem funEnlargement_mono_fun {A : Set X} {f g : X → ℝ} (hfg : ∀ x ∈ A, f x ≤ g x) :
    funEnlargement A f ⊆ funEnlargement A g := by
  intro y hy
  obtain ⟨x, hxA, hdist⟩ := mem_funEnlargement_iff.mp hy
  exact mem_funEnlargement_iff.mpr ⟨x, hxA, hdist.trans_le (hfg x hxA)⟩

/-- Thickening of a `funEnlargement` lies inside `funEnlargement S g` when `f x + r ≤ g x` on
`S`. -/
theorem thickening_funEnlargement_subset {S : Set X} {f g : X → ℝ} {r : ℝ}
    (hr : ∀ x ∈ S, f x + r ≤ g x) :
    Metric.thickening r (funEnlargement S f) ⊆ funEnlargement S g := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.mp hz
  obtain ⟨x, hxS, hyx⟩ := mem_funEnlargement_iff.mp hy
  exact mem_funEnlargement_iff.mpr ⟨x, hxS,
    (dist_triangle z y x).trans_lt (by linarith [hr x hxS])⟩

/-- Closure of `funEnlargement S f` lies inside `funEnlargement S g` when `f` and `g` have a
positive uniform gap on `S`. -/
theorem closure_funEnlargement_subset {S : Set X} {f g : X → ℝ} {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ x ∈ S, r ≤ g x - f x) :
    closure (funEnlargement S f) ⊆ funEnlargement S g := by
  refine (Metric.closure_subset_thickening (half_pos hr0) (funEnlargement S f)).trans ?_
  refine thickening_funEnlargement_subset fun x hx ↦ ?_
  linarith [hr x hx]

omit [PseudoMetricSpace X] in
/-- Equivalence between `0 < sInf ((fun x ↦ g x - f x) '' S)` (guarding totalized `sInf`) and
existence of a uniform positive gap `∃ r > 0, ∀ x ∈ S, r ≤ g x - f x`, when `S.Nonempty`. -/
theorem pos_sInf_sub_iff {S : Set X} (hS : S.Nonempty) {f g : X → ℝ} :
    0 < sInf ((fun x ↦ g x - f x) '' S) ↔ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, r ≤ g x - f x := by
  constructor
  · intro hpos
    have hbdd : BddBelow ((fun x ↦ g x - f x) '' S) := by
      by_contra hnot
      rw [Real.sInf_of_not_bddBelow hnot] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨sInf ((fun x ↦ g x - f x) '' S), hpos, fun x hx ↦ ?_⟩
    exact csInf_le hbdd (Set.mem_image_of_mem _ hx)
  · rintro ⟨r, hr, hle⟩
    refine lt_of_lt_of_le hr (le_csInf (hS.image _) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hle x hx

/-- Miss-type convergence condition via variable-radius enlargements for a family
`𝒮 ⊆ 𝒫₀(X)`: whenever a closed set `A` misses `funEnlargement S g` (`S ∈ 𝒮`, `f, g > 0`,
`0 < sInf ((fun x ↦ g x - f x) '' S)`), `(A_ i)` eventually misses `funEnlargement S f` along
`L`. -/
def IsUpperFunEnlargementMiss (𝒮 : Set (Set X)) {ι : Type*} (L : Filter ι)
    (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X) : Prop :=
  ∀ S ∈ 𝒮, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
    0 < sInf ((fun x ↦ g x - f x) '' S) →
    Disjoint (A : Set X) (funEnlargement S g) →
    ∀ᶠ i in L, Disjoint (A_ i : Set X) (funEnlargement S f)

/-- Definitional unfolding of `IsUpperFunEnlargementMiss`. -/
theorem isUpperFunEnlargementMiss_def (𝒮 : Set (Set X)) {ι : Type*} (L : Filter ι)
    (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X) :
    IsUpperFunEnlargementMiss 𝒮 L A_ A =
      (∀ S ∈ 𝒮, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
        0 < sInf ((fun x ↦ g x - f x) '' S) →
        Disjoint (A : Set X) (funEnlargement S g) →
        ∀ᶠ i in L, Disjoint (A_ i : Set X) (funEnlargement S f)) := by rfl

@[simp, grind =]
theorem isUpperFunEnlargementMiss_iff {𝒮 : Set (Set X)} {ι : Type*} {L : Filter ι}
    {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    IsUpperFunEnlargementMiss 𝒮 L A_ A ↔
      ∀ S ∈ 𝒮, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
        0 < sInf ((fun x ↦ g x - f x) '' S) →
        Disjoint (A : Set X) (funEnlargement S g) →
        ∀ᶠ i in L, Disjoint (A_ i : Set X) (funEnlargement S f) := by rfl

end FunEnlargement

end Papers.arxiv_2405_07705
