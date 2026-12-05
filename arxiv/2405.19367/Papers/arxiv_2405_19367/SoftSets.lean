module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Sanabria, Adolfo Pimienta, Semiramis
   Zambrano, "Soft convex structures", arXiv:2405.19367 (v1), https://arxiv.org/abs/2405.19367v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Directed

/-!
# Soft Sets, Directed Families, and Soft Convex Structures

This module formalizes Section 1 and the foundational definitions of Section 2 (Definitions 2.1–2.3
and Propositions 2.1–2.2) of José Sanabria, Adolfo Pimienta, and Semiramis Zambrano,
*Soft convex structures* (`main.tex`, `arXiv:2405.19367v1`).

## Main declarations

- `Papers.arxiv_2405_19367.SoftSet`: soft set $(\Omega, E)$ on a universe $X$ with parameter
  type $E$, represented on the canonical Mathlib carrier `E → Set X`.
- `Papers.arxiv_2405_19367.softImage`, `Papers.arxiv_2405_19367.softPreimage`: soft image and
  soft preimage induced by a function $f : X \to Y$.
- `Papers.arxiv_2405_19367.IsSoftDownwardDirected`,
  `Papers.arxiv_2405_19367.IsSoftUpwardDirected`: soft downward and soft upward directedness.
- `Papers.arxiv_2405_19367.IsCrispConvexStructure`,
  `Papers.arxiv_2405_19367.IsSoftConvexStructure`: crisp convex structures on $X$ and soft convex
  structures on $X$ over $E$.
- `Papers.arxiv_2405_19367.IsSoftConvexSet`, `Papers.arxiv_2405_19367.IsSoftConcaveSet`:
  soft convex and soft concave sets.

## Source correspondence

- `main.tex` (Section 1, lines 104–161): soft sets, finite/non-finite
  soft sets, soft inclusion, equality, complement, null/absolute soft sets, binary and indexed soft
  union/intersection/difference, and soft functions (`softImage`, `softPreimage`).
- `main.tex` (Section 2, lines 166–223): directedness, soft convex structures, and soft convex
  and concave sets.

## Formalization Notes

Proposition 2.1 (`\label{P3.1}`, `main.tex:175-183`) claims four-way equivalence between soft
upward/downward directedness of $\{(\Omega_i, E)\}_{i \in I}$ and slicewise upward/downward
directedness of $\{\Omega_i(e)\}_{i \in I}$ for all $e \in E$. While `(1) ↔ (2)`, `(3) ↔ (4)`,
`(1) → (3)`, and `(2) → (4)` hold universally (and `(3) → (1)` holds when `Subsingleton E`),
the converse `(3) → (1)` fails whenever `Nontrivial E` and `Nonempty X`; see
`Papers.arxiv_2405_19367.sliceDirectedCounterexample_spec` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_19367

/-! ### Section 1: Soft Sets and Soft Functions -/

/-- A soft set $(\Omega, E)$ over a universe $X$ parameterized by $E$ (`main.tex`, Section 1,
lines 104–106), represented directly on the canonical function space `E → Set X`. -/
abbrev SoftSet (X E : Type*) := E → Set X

/-- A soft set $\Omega_E$ on $X$ is *finite* ($\Omega_E \in \mathcal{FS}_E(X)$) if $\Omega(e)$ is
finite for every parameter $e \in E$ (`main.tex`, Section 1, line 107). -/
@[expose] def IsFiniteSoftSet {X E : Type*} (Ω : SoftSet X E) : Prop :=
  ∀ e : E, (Ω e).Finite

@[simp]
theorem isFiniteSoftSet_iff {X E : Type*} (Ω : SoftSet X E) :
    IsFiniteSoftSet Ω ↔ ∀ e : E, (Ω e).Finite :=
  Iff.rfl

/-- A soft set $\Omega_E$ on $X$ is *non-finite* if it is not finite, i.e. $\Omega(e)$ is infinite
for some parameter $e \in E$ (`main.tex`, Section 1, line 107). -/
@[expose] def IsNonFiniteSoftSet {X E : Type*} (Ω : SoftSet X E) : Prop :=
  ¬ IsFiniteSoftSet Ω

theorem isNonFiniteSoftSet_iff {X E : Type*} (Ω : SoftSet X E) :
    IsNonFiniteSoftSet Ω ↔ ∃ e : E, (Ω e).Infinite := by
  rw [IsNonFiniteSoftSet, isFiniteSoftSet_iff, not_forall]
  rfl

/-- A soft set $\Omega_E$ is *non-null* if it differs from the null soft set $\Phi_E = \bot$, i.e.
$\Omega(e)$ is nonempty for some parameter $e \in E$ (`main.tex`, Section 1, lines 121–124). -/
@[expose] def IsNonNullSoftSet {X E : Type*} (Ω : SoftSet X E) : Prop :=
  Ω ≠ ⊥

theorem isNonNullSoftSet_iff {X E : Type*} (Ω : SoftSet X E) :
    IsNonNullSoftSet Ω ↔ ∃ e : E, (Ω e).Nonempty := by
  simp only [IsNonNullSoftSet, ne_eq, funext_iff, Pi.bot_apply, Set.bot_eq_empty, not_forall,
    Set.nonempty_iff_ne_empty]

/-- The soft image $f(\Omega, E)$ of a soft set $(\Omega, E)$ under a function $f : X \to Y$,
defined by $[f(\Omega)](e) = f(\Omega(e))$ for all $e \in E$ (`main.tex`, Section 1,
lines 155–160). -/
@[expose] def softImage {X Y E : Type*} (f : X → Y) (Ω : SoftSet X E) : SoftSet Y E :=
  fun e ↦ f '' Ω e

theorem softImage_def {X Y E : Type*} (f : X → Y) (Ω : SoftSet X E) :
    softImage f Ω = fun e ↦ f '' Ω e :=
  rfl

@[simp]
theorem softImage_apply {X Y E : Type*} (f : X → Y) (Ω : SoftSet X E) (e : E) :
    softImage f Ω e = f '' Ω e :=
  rfl

/-- The soft preimage $f^{-1}(\Theta, E)$ of a soft set $(\Theta, E)$ under a function
$f : X \to Y$, defined by $[f^{-1}(\Theta)](e) = f^{-1}(\Theta(e))$ for all $e \in E$
(`main.tex`, Section 1, lines 155–160). -/
@[expose] def softPreimage {X Y E : Type*} (f : X → Y) (Θ : SoftSet Y E) : SoftSet X E :=
  fun e ↦ f ⁻¹' Θ e

theorem softPreimage_def {X Y E : Type*} (f : X → Y) (Θ : SoftSet Y E) :
    softPreimage f Θ = fun e ↦ f ⁻¹' Θ e :=
  rfl

@[simp]
theorem softPreimage_apply {X Y E : Type*} (f : X → Y) (Θ : SoftSet Y E) (e : E) :
    softPreimage f Θ e = f ⁻¹' Θ e :=
  rfl

theorem softImage_le_iff_le_softPreimage {X Y E : Type*} (f : X → Y)
    (Ω : SoftSet X E) (Θ : SoftSet Y E) :
    softImage f Ω ≤ Θ ↔ Ω ≤ softPreimage f Θ := by
  simp only [Pi.le_def, softImage_apply, softPreimage_apply, Set.image_subset_iff]

theorem le_softPreimage_softImage {X Y E : Type*} (f : X → Y) (Ω : SoftSet X E) :
    Ω ≤ softPreimage f (softImage f Ω) :=
  (softImage_le_iff_le_softPreimage f Ω (softImage f Ω)).mp le_rfl

theorem softImage_softPreimage_le {X Y E : Type*} (f : X → Y) (Θ : SoftSet Y E) :
    softImage f (softPreimage f Θ) ≤ Θ :=
  (softImage_le_iff_le_softPreimage f (softPreimage f Θ) Θ).mpr le_rfl

theorem softImage_mono {X Y E : Type*} (f : X → Y) {Ω₁ Ω₂ : SoftSet X E} (h : Ω₁ ≤ Ω₂) :
    softImage f Ω₁ ≤ softImage f Ω₂ :=
  fun e ↦ Set.image_mono (h e)

theorem softPreimage_mono {X Y E : Type*} (f : X → Y) {Θ₁ Θ₂ : SoftSet Y E} (h : Θ₁ ≤ Θ₂) :
    softPreimage f Θ₁ ≤ softPreimage f Θ₂ :=
  fun e ↦ Set.preimage_mono (h e)

@[simp]
theorem softImage_sup {X Y E : Type*} (f : X → Y) (Ω₁ Ω₂ : SoftSet X E) :
    softImage f (Ω₁ ⊔ Ω₂) = softImage f Ω₁ ⊔ softImage f Ω₂ := by
  ext e y
  simp [Set.image_union]

@[simp]
theorem softImage_iSup {X Y E I : Type*} (f : X → Y) (Ω : I → SoftSet X E) :
    softImage f (⨆ i, Ω i) = ⨆ i, softImage f (Ω i) := by
  ext e y
  simp [Set.image_iUnion]

@[simp]
theorem softPreimage_iSup {X Y E I : Type*} (f : X → Y) (Θ : I → SoftSet Y E) :
    softPreimage f (⨆ i, Θ i) = ⨆ i, softPreimage f (Θ i) := by
  ext e x
  simp

theorem softImage_comp {X Y Z E : Type*} (g : Y → Z) (f : X → Y) (Ω : SoftSet X E) :
    softImage (g ∘ f) Ω = softImage g (softImage f Ω) := by
  ext e z
  simp [Set.image_image]

theorem softPreimage_comp {X Y Z E : Type*} (g : Y → Z) (f : X → Y) (Ξ : SoftSet Z E) :
    softPreimage (g ∘ f) Ξ = softPreimage f (softPreimage g Ξ) := by
  ext e x
  rfl

/-! ### Section 2: Directed Families and Soft Convex Structures -/

/-- A family $\{(\Omega_i, E) : i \in I\}$ of soft sets on $X$ is *soft downward directed* if for
every $i_1, i_2 \in I$ there exists $i_3 \in I$ with
$\Omega_{i_3} \widetilde{\subseteq} \Omega_{i_1}$ and
$\Omega_{i_3} \widetilde{\subseteq} \Omega_{i_2}$ (`main.tex`, Section 2, line 169). -/
@[expose] def IsSoftDownwardDirected {X E I : Type*} (Ω : I → SoftSet X E) : Prop :=
  Directed (· ≥ ·) Ω

@[simp]
theorem isSoftDownwardDirected_iff {X E I : Type*} (Ω : I → SoftSet X E) :
    IsSoftDownwardDirected Ω ↔ ∀ i₁ i₂ : I, ∃ i₃ : I, Ω i₃ ≤ Ω i₁ ∧ Ω i₃ ≤ Ω i₂ :=
  Iff.rfl

/-- A family $\{(\Omega_i, E) : i \in I\}$ of soft sets on $X$ is *soft upward directed* if for
every $i_1, i_2 \in I$ there exists $i_3 \in I$ with
$\Omega_{i_1} \widetilde{\subseteq} \Omega_{i_3}$ and
$\Omega_{i_2} \widetilde{\subseteq} \Omega_{i_3}$ (`main.tex`, Section 2, line 170). -/
@[expose] def IsSoftUpwardDirected {X E I : Type*} (Ω : I → SoftSet X E) : Prop :=
  Directed (· ≤ ·) Ω

@[simp]
theorem isSoftUpwardDirected_iff {X E I : Type*} (Ω : I → SoftSet X E) :
    IsSoftUpwardDirected Ω ↔ ∀ i₁ i₂ : I, ∃ i₃ : I, Ω i₁ ≤ Ω i₃ ∧ Ω i₂ ≤ Ω i₃ :=
  Iff.rfl

/-- A set-family $\mathcal{F} \subseteq \mathcal{S}_E(X)$ is *soft upward directed* when its
subtype embedding is soft upward directed (`main.tex`, Section 5, line 609). -/
@[expose] def IsSoftUpwardDirectedSet {X E : Type*} (ℱ : Set (SoftSet X E)) : Prop :=
  DirectedOn (· ≤ ·) ℱ

@[simp]
theorem isSoftUpwardDirectedSet_iff {X E : Type*} (ℱ : Set (SoftSet X E)) :
    IsSoftUpwardDirectedSet ℱ ↔
      ∀ Ω₁ ∈ ℱ, ∀ Ω₂ ∈ ℱ, ∃ Ω₃ ∈ ℱ, Ω₁ ≤ Ω₃ ∧ Ω₂ ≤ Ω₃ :=
  Iff.rfl

/-- Equivalence `(1) ↔ (2)` in Proposition 2.1 (`\label{P3.1}`, `main.tex:175-183`): a family of
soft sets is soft upward directed if and only if its complement family is soft downward directed. -/
theorem isSoftUpwardDirected_iff_compl_isSoftDownwardDirected {X E I : Type*}
    (Ω : I → SoftSet X E) :
    IsSoftUpwardDirected Ω ↔ IsSoftDownwardDirected (fun i ↦ (Ω i)ᶜ) := by
  simp only [isSoftUpwardDirected_iff, isSoftDownwardDirected_iff, compl_le_compl_iff_le]

/-- Equivalence `(3) ↔ (4)` in Proposition 2.1 (`\label{P3.1}`, `main.tex:175-183`): for every
parameter $e \in E$, $\{\Omega_i(e) : i \in I\}$ is upward directed if and only if
$\{\Omega_i^c(e) : i \in I\}$ is downward directed. -/
theorem forall_directed_slice_iff_compl {X E I : Type*} (Ω : I → SoftSet X E) :
    (∀ e : E, Directed (· ⊆ ·) (fun i ↦ Ω i e)) ↔
      (∀ e : E, Directed (· ⊇ ·) (fun i ↦ (Ω i)ᶜ e)) := by
  refine forall_congr' fun e ↦ ?_
  simp only [Directed, ge_iff_le, Pi.compl_apply, Set.compl_subset_compl]

/-- Forward implication `(1) → (3)` in Proposition 2.1 (`\label{P3.1}`, `main.tex:175-183`). -/
theorem IsSoftUpwardDirected.forall_directed_slice {X E I : Type*} {Ω : I → SoftSet X E}
    (h : IsSoftUpwardDirected Ω) (e : E) :
    Directed (· ⊆ ·) (fun i ↦ Ω i e) := by
  intro i₁ i₂
  obtain ⟨i₃, h₁, h₂⟩ := h i₁ i₂
  exact ⟨i₃, h₁ e, h₂ e⟩

/-- Forward implication `(2) → (4)` in Proposition 2.1 (`\label{P3.1}`, `main.tex:175-183`). -/
theorem IsSoftDownwardDirected.forall_directed_slice_compl {X E I : Type*} {Ω : I → SoftSet X E}
    (h : IsSoftDownwardDirected (fun i ↦ (Ω i)ᶜ)) (e : E) :
    Directed (· ⊇ ·) (fun i ↦ (Ω i)ᶜ e) :=
  (forall_directed_slice_iff_compl Ω).mp
    (((isSoftUpwardDirected_iff_compl_isSoftDownwardDirected Ω).mpr h).forall_directed_slice) e

/-- Converse `(3) → (1)` in Proposition 2.1 holds when `Subsingleton E` (in
particular, when $E$ is a singleton parameter set). -/
theorem isSoftUpwardDirected_of_forall_directed_slice_of_subsingleton {X E I : Type*}
    [Subsingleton E] {Ω : I → SoftSet X E}
    (h : ∀ e : E, Directed (· ⊆ ·) (fun i ↦ Ω i e)) :
    IsSoftUpwardDirected Ω := by
  intro i₁ i₂
  by_cases hE : Nonempty E
  · obtain ⟨e₀⟩ := hE
    obtain ⟨i₃, h₁, h₂⟩ := h e₀ i₁ i₂
    refine ⟨i₃, fun e ↦ ?_, fun e ↦ ?_⟩
    · rw [Subsingleton.elim e e₀]; exact h₁
    · rw [Subsingleton.elim e e₀]; exact h₂
  · exact ⟨i₁, fun e ↦ False.elim (hE ⟨e⟩), fun e ↦ False.elim (hE ⟨e⟩)⟩

/-- Counterexample family showing that `(3) → (1)` and `(4) → (1)` in Proposition 2.1
(`\label{P3.1}`, `main.tex:175-183`) fail whenever `Nonempty X` and `Nontrivial E`. -/
noncomputable def sliceDirectedCounterexampleFamily {X E : Type*} (x₀ : X) {e₁ e₂ : E}
    (_hne : e₁ ≠ e₂) : Bool → SoftSet X E := by
  classical
  exact fun b e ↦ match b with
    | false => if e = e₁ then {x₀} else ∅
    | true => if e = e₂ then {x₀} else ∅

/-- Verification that `sliceDirectedCounterexampleFamily` satisfies conditions `(3)` and `(4)` of
Proposition 2.1 for every $e \in E$, yet fails both `(1)` and `(2)`. -/
theorem sliceDirectedCounterexample_spec {X E : Type*} (x₀ : X) {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    let Ω := sliceDirectedCounterexampleFamily x₀ hne
    (∀ e : E, Directed (· ⊆ ·) (fun i ↦ Ω i e)) ∧
    (∀ e : E, Directed (· ⊇ ·) (fun i ↦ (Ω i)ᶜ e)) ∧
    ¬ IsSoftUpwardDirected Ω ∧
    ¬ IsSoftDownwardDirected (fun i ↦ (Ω i)ᶜ) := by
  classical
  intro Ω
  have h3 : ∀ e : E, Directed (· ⊆ ·) (fun i ↦ Ω i e) := by
    intro e i₁ i₂
    by_cases he₁ : e = e₁
    · refine ⟨false, ?_, ?_⟩
      · rcases i₁ with _ | _ <;> simp [Ω, sliceDirectedCounterexampleFamily, he₁, hne]
      · rcases i₂ with _ | _ <;> simp [Ω, sliceDirectedCounterexampleFamily, he₁, hne]
    · refine ⟨true, ?_, ?_⟩
      · rcases i₁ with _ | _ <;> simp [Ω, sliceDirectedCounterexampleFamily, he₁]
      · rcases i₂ with _ | _ <;> simp [Ω, sliceDirectedCounterexampleFamily, he₁]
  have h4 : ∀ e : E, Directed (· ⊇ ·) (fun i ↦ (Ω i)ᶜ e) :=
    (forall_directed_slice_iff_compl Ω).mp h3
  have hnot1 : ¬ IsSoftUpwardDirected Ω := by
    intro hup
    obtain ⟨i₃, h₁, h₂⟩ := hup false true
    rcases i₃ with _ | _
    · have hmem : x₀ ∈ Ω false e₂ := h₂ e₂ (by simp [Ω, sliceDirectedCounterexampleFamily])
      simp [Ω, sliceDirectedCounterexampleFamily, hne.symm] at hmem
    · have hmem : x₀ ∈ Ω true e₁ := h₁ e₁ (by simp [Ω, sliceDirectedCounterexampleFamily])
      simp [Ω, sliceDirectedCounterexampleFamily, hne] at hmem
  have hnot2 : ¬ IsSoftDownwardDirected (fun i ↦ (Ω i)ᶜ) := by
    rw [← isSoftUpwardDirected_iff_compl_isSoftDownwardDirected]
    exact hnot1
  exact ⟨h3, h4, hnot1, hnot2⟩

/-- A crisp convex structure $\Upsilon \subseteq \mathcal{P}(X)$ on a set $X$: contains
$\emptyset$ and $X$, and is closed under arbitrary intersections and upward directed unions
(`main.tex`, Section 2, lines 230–241). -/
structure IsCrispConvexStructure {X : Type*} (ϒ : Set (Set X)) : Prop where
  empty_mem : ∅ ∈ ϒ
  univ_mem : Set.univ ∈ ϒ
  sInter_mem : ∀ ℱ : Set (Set X), ℱ ⊆ ϒ → ⋂₀ ℱ ∈ ϒ
  sUnion_directed_mem : ∀ ℱ : Set (Set X), ℱ ⊆ ϒ → DirectedOn (· ⊆ ·) ℱ → ⋃₀ ℱ ∈ ϒ

theorem IsCrispConvexStructure.iInter_mem {X : Type*} {ϒ : Set (Set X)}
    (hϒ : IsCrispConvexStructure ϒ) {I : Type*} (A : I → Set X) (hA : ∀ i, A i ∈ ϒ) :
    (⋂ i, A i) ∈ ϒ := by
  rw [← Set.sInter_range]
  refine hϒ.sInter_mem (Set.range A) ?_
  rintro _ ⟨i, rfl⟩
  exact hA i

theorem IsCrispConvexStructure.iUnion_directed_mem {X : Type*} {ϒ : Set (Set X)}
    (hϒ : IsCrispConvexStructure ϒ) {I : Type*} (A : I → Set X) (hA : ∀ i, A i ∈ ϒ)
    (hdir : Directed (· ⊆ ·) A) :
    (⋃ i, A i) ∈ ϒ := by
  rw [← Set.sUnion_range]
  refine hϒ.sUnion_directed_mem (Set.range A) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact hA i
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
    obtain ⟨i₃, h₁, h₂⟩ := hdir i₁ i₂
    exact ⟨A i₃, ⟨i₃, rfl⟩, h₁, h₂⟩

/-- A *soft convex structure* $\zeta \subseteq \mathcal{S}_E(X)$ on $X$ over $E$ (`main.tex`,
Definition 2.2 `\label{D3.2}`, lines 196–203): contains $\Phi_E = \bot$ and $X_E = \top$, and is
closed under arbitrary soft intersections and soft upward directed unions. -/
structure IsSoftConvexStructure {X E : Type*} (ζ : Set (SoftSet X E)) : Prop where
  bot_mem : ⊥ ∈ ζ
  top_mem : ⊤ ∈ ζ
  sInf_mem : ∀ ℱ : Set (SoftSet X E), ℱ ⊆ ζ → sInf ℱ ∈ ζ
  sSup_directed_mem : ∀ ℱ : Set (SoftSet X E),
    ℱ ⊆ ζ → IsSoftUpwardDirectedSet ℱ → sSup ℱ ∈ ζ

theorem IsSoftConvexStructure.iInf_mem {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) {I : Type*} (Ω : I → SoftSet X E) (hΩ : ∀ i, Ω i ∈ ζ) :
    (⨅ i, Ω i) ∈ ζ := by
  rw [← sInf_range]
  refine hζ.sInf_mem (Set.range Ω) ?_
  rintro _ ⟨i, rfl⟩
  exact hΩ i

theorem IsSoftConvexStructure.iSup_directed_mem {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) {I : Type*} (Ω : I → SoftSet X E) (hΩ : ∀ i, Ω i ∈ ζ)
    (hdir : IsSoftUpwardDirected Ω) :
    (⨆ i, Ω i) ∈ ζ := by
  rw [← sSup_range]
  refine hζ.sSup_directed_mem (Set.range Ω) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact hΩ i
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
    obtain ⟨i₃, h₁, h₂⟩ := hdir i₁ i₂
    exact ⟨Ω i₃, ⟨i₃, rfl⟩, h₁, h₂⟩

/-- A soft set $\Omega_E$ on $X$ is *soft convex* in $(X, \zeta, E)$ if $\Omega_E \in \zeta$
(`main.tex`, Definition 2.3 `\label{D3.3}`, lines 207–209). -/
@[expose] def IsSoftConvexSet {X E : Type*} (ζ : Set (SoftSet X E)) (Ω : SoftSet X E) : Prop :=
  Ω ∈ ζ

@[simp]
theorem isSoftConvexSet_iff {X E : Type*} (ζ : Set (SoftSet X E)) (Ω : SoftSet X E) :
    IsSoftConvexSet ζ Ω ↔ Ω ∈ ζ :=
  Iff.rfl

/-- A soft set $\Omega_E$ on $X$ is *soft concave* in $(X, \zeta, E)$ if $\Omega_E^c \in \zeta$
(`main.tex`, Definition 2.3 `\label{D3.3}`, lines 207–209). -/
@[expose] def IsSoftConcaveSet {X E : Type*} (ζ : Set (SoftSet X E)) (Ω : SoftSet X E) : Prop :=
  Ωᶜ ∈ ζ

@[simp]
theorem isSoftConcaveSet_iff {X E : Type*} (ζ : Set (SoftSet X E)) (Ω : SoftSet X E) :
    IsSoftConcaveSet ζ Ω ↔ Ωᶜ ∈ ζ :=
  Iff.rfl

/-- Proposition 2.2(1) (`\label{P3.2}`, `main.tex:215`): $\Phi_E$ is soft concave. -/
theorem IsSoftConvexStructure.bot_isSoftConcaveSet {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) :
    IsSoftConcaveSet ζ ⊥ := by
  simpa using hζ.top_mem

/-- Proposition 2.2(1) (`\label{P3.2}`, `main.tex:215`): $X_E$ is soft concave. -/
theorem IsSoftConvexStructure.top_isSoftConcaveSet {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) :
    IsSoftConcaveSet ζ ⊤ := by
  simpa using hζ.bot_mem

/-- Proposition 2.2(2) (`\label{P3.2}`, `main.tex:216`): the union of any family of soft concave
sets is soft concave. -/
theorem IsSoftConvexStructure.iSup_isSoftConcaveSet {X E I : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) (Ω : I → SoftSet X E)
    (hΩ : ∀ i, IsSoftConcaveSet ζ (Ω i)) :
    IsSoftConcaveSet ζ (⨆ i, Ω i) := by
  rw [isSoftConcaveSet_iff, compl_iSup]
  exact hζ.iInf_mem (fun i ↦ (Ω i)ᶜ) hΩ

/-- Proposition 2.2(3) (`\label{P3.2}`, `main.tex:217`): the union of every soft downward directed
family of soft concave sets is soft concave. -/
theorem IsSoftConvexStructure.iSup_directed_isSoftConcaveSet {X E I : Type*}
    {ζ : Set (SoftSet X E)} (hζ : IsSoftConvexStructure ζ) (Ω : I → SoftSet X E)
    (hΩ : ∀ i, IsSoftConcaveSet ζ (Ω i)) (_hdir : IsSoftDownwardDirected Ω) :
    IsSoftConcaveSet ζ (⨆ i, Ω i) :=
  hζ.iSup_isSoftConcaveSet Ω hΩ

/-- Dual intersection counterpart to Proposition 2.2(3): the intersection of every soft downward
directed family of soft concave sets is soft concave. -/
theorem IsSoftConvexStructure.iInf_downwardDirected_isSoftConcaveSet {X E I : Type*}
    {ζ : Set (SoftSet X E)} (hζ : IsSoftConvexStructure ζ) (Ω : I → SoftSet X E)
    (hΩ : ∀ i, IsSoftConcaveSet ζ (Ω i)) (hdir : IsSoftDownwardDirected Ω) :
    IsSoftConcaveSet ζ (⨅ i, Ω i) := by
  rw [isSoftConcaveSet_iff, compl_iInf]
  refine hζ.iSup_directed_mem (fun i ↦ (Ω i)ᶜ) (fun i ↦ hΩ i) ?_
  intro i₁ i₂
  obtain ⟨i₃, h₁, h₂⟩ := hdir i₁ i₂
  exact ⟨i₃, compl_le_compl h₁, compl_le_compl h₂⟩

end Papers.arxiv_2405_19367
