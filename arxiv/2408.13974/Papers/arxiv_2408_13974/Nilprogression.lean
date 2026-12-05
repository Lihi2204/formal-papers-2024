module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Restricted van der Waerden
   Theorem for Nilprogressions", arXiv:2408.13974, https://arxiv.org/abs/2408.13974, DOI:
   https://doi.org/10.37236/13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.GroupTheory.Nilpotent

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Nilprogressions, Partition Regularity, and Small-Step Obstructions

This module formalizes the foundational definitions and Section 1 statements of Sayan Goswami,
*"Restricted van der Waerden theorem for nilprogressions"* (`arXiv:2408.13974`), in Lean with
standard axioms:

1. **Finite partitions, monochromatic sets, and partition regularity**: We formalize finite
   disjoint set partitions (`IsFinitePartition`), monochromaticity (`IsMonochromaticIn`),
   partition regular families of finite sets of natural numbers (`IsPartitionRegularFamily`), and
   equivalence bridges between finite-partition formulations and finite-palette colorings.
2. **Van der Waerden's theorem in partition-regular form**: Defining finite arithmetic progressions
   (`arithProgFinset`) and the family of positive-step progressions (`arithProgFamily`), we prove
   that every finite partition of `ℕ` admits monochromatic arithmetic progressions of every length
   (`van_der_waerden_partition`, `isPartitionRegularFamily_arithProgFamily`).
3. **Bounded-occurrence words and pairwise two-letter reconstruction**: We construct the finite set
   $\Sigma_{<k}$ of words over `Fin d` in which each letter occurs fewer than $k$ times
   (`boundedWords`), evaluate concrete rank-$2$ cardinalities ($5$, $19$, $69$), define ordered
   coordinate pairs (`OrderedPair`) and two-letter projections (`pairFilter`), and prove that any
   word over `Fin d` ($d \ge 2$) is uniquely determined by its $\binom{d}{2}$ two-letter
   projections (`eq_of_forall_pairFilter_eq`).
4. **Word evaluation, nilprogressions, and the restricted van der Waerden statement**: We define
   monoid word evaluation (`evalWord`), nilprogressions (`nilprogression`, `IsNilprogression`),
   non-degenerate nilprogressions (`IsNondegNilprogression`), exact generator counts
   (`HasExactGenerators`), and the restricted van der Waerden property for nilprogressions of step
   $s$, length $k$, and rank $d$ (`RestrictedNilprogressionVdW`).
5. **Small-step obstructions at $s = k = 1$ and $s = k = 2$**: We prove that in every group of
   nilpotency class at most $1$ the identity $gh = hg$ precludes non-degenerate nilprogressions of
   length $1$ and rank $d \ge 2$, and in every group of nilpotency class at most $2$ the identity
   $uv^2u = vu^2v$ precludes non-degenerate nilprogressions of length $2$ and rank $d \ge 2$, so
   `RestrictedNilprogressionVdW 1 1 d` and `RestrictedNilprogressionVdW 2 2 d` are both false for
   all $d \ge 2$.

## Main declarations

- `Papers.«arxiv-2408.13974».IsFinitePartition`,
  `Papers.«arxiv-2408.13974».IsMonochromaticIn`,
  `Papers.«arxiv-2408.13974».IsPartitionRegularFamily`,
  `Papers.«arxiv-2408.13974».exists_mono_of_isFinitePartition_iff_forall_coloring`,
  `Papers.«arxiv-2408.13974».exists_finset_mono_of_isFinitePartition_iff_forall_coloring`,
  `Papers.«arxiv-2408.13974».exists_mono_of_forall_finite_coloring`.
- `Papers.«arxiv-2408.13974».arithProgFinset`,
  `Papers.«arxiv-2408.13974».arithProgFamily`,
  `Papers.«arxiv-2408.13974».van_der_waerden_partition`,
  `Papers.«arxiv-2408.13974».isPartitionRegularFamily_arithProgFamily`,
  `Papers.«arxiv-2408.13974».isPartitionRegularFamily_biUnion_arithProgFamily`.
- `Papers.«arxiv-2408.13974».boundedWords`,
  `Papers.«arxiv-2408.13974».OrderedPair`,
  `Papers.«arxiv-2408.13974».pairFilter`,
  `Papers.«arxiv-2408.13974».eq_of_forall_pairFilter_eq`.
- `Papers.«arxiv-2408.13974».evalWord`,
  `Papers.«arxiv-2408.13974».nilprogression`,
  `Papers.«arxiv-2408.13974».IsNilprogression`,
  `Papers.«arxiv-2408.13974».IsNondegNilprogression`,
  `Papers.«arxiv-2408.13974».HasExactGenerators`,
  `Papers.«arxiv-2408.13974».RestrictedNilprogressionVdW`.
- `Papers.«arxiv-2408.13974».evalWord_comm_of_nilpotencyClass_le_one`,
  `Papers.«arxiv-2408.13974».not_isNondegNilprogression_step_one`,
  `Papers.«arxiv-2408.13974».not_restrictedNilprogressionVdW_one`,
  `Papers.«arxiv-2408.13974».mul_sq_mul_eq_of_nilpotencyClass_le_two`,
  `Papers.«arxiv-2408.13974».not_isNondegNilprogression_step_two`,
  `Papers.«arxiv-2408.13974».not_restrictedNilprogressionVdW_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.13974`, Section 1):
- Section 1, lines 119--121 (finite partitions, monochromatic subsets, partition regularity):
  `IsFinitePartition`, `IsMonochromaticIn`, `IsPartitionRegularFamily`.
- Theorem 1.1 (`\label{ Van der Waerden}`, lines 121--123): `arithProgFinset`, `arithProgFamily`,
  `van_der_waerden_partition`, `isPartitionRegularFamily_arithProgFamily`,
  `isPartitionRegularFamily_biUnion_arithProgFamily`.
- Section 1, lines 125--128 ($\Sigma_{<k}$, word evaluation, nilprogressions, non-degeneracy):
  `boundedWords`, `evalWord`, `nilprogression`, `IsNilprogression`, `IsNondegNilprogression`.
- Conjecture 1.2 (`\label{c}`, lines 130--132): `HasExactGenerators`,
  `RestrictedNilprogressionVdW` (parameterized by step `s`, length `k`, and rank `d` so both the
  literal `s = k` specialization and higher-step repairs are expressed uniformly).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2408_13974

/-! ### 1. Finite partitions, monochromatic sets, and partition regular families -/

section Partitions

/-- A finite collection `P : Finset (Set α)` is a finite disjoint partition of `S : Set α` if its
members are pairwise disjoint and their union equals `S`. -/
def IsFinitePartition {α : Type*} (S : Set α) (P : Finset (Set α)) : Prop :=
  (P : Set (Set α)).PairwiseDisjoint id ∧ (⋃ C ∈ P, C) = S

/-- Definitional equality for `IsFinitePartition`. -/
theorem isFinitePartition_def {α : Type*} (S : Set α) (P : Finset (Set α)) :
    IsFinitePartition S P =
      ((P : Set (Set α)).PairwiseDisjoint id ∧ (⋃ C ∈ P, C) = S) := by rfl

@[simp, grind =]
theorem isFinitePartition_iff {α : Type*} {S : Set α} {P : Finset (Set α)} :
    IsFinitePartition S P ↔
      (P : Set (Set α)).PairwiseDisjoint id ∧ (⋃ C ∈ P, C) = S := by rfl

/-- The singleton `{S}` forms a finite partition of any set `S : Set α`. -/
theorem isFinitePartition_singleton {α : Type*} (S : Set α) : IsFinitePartition S {S} := by
  simp [IsFinitePartition]

/-- The empty collection `∅` forms a finite partition of `∅ : Set α`. -/
theorem isFinitePartition_empty {α : Type*} : IsFinitePartition (∅ : Set α) ∅ := by
  simp [IsFinitePartition]

/-- Every piece of a finite partition of `S` is contained in `S`. -/
theorem IsFinitePartition.subset {α : Type*} {S : Set α} {P : Finset (Set α)}
    (hP : IsFinitePartition S P) {C : Set α} (hC : C ∈ P) : C ⊆ S := by
  intro x hx
  rw [← hP.2]
  exact Set.mem_biUnion hC hx

/-- Every point of `S` belongs to some piece of a finite partition `P` of `S`. -/
theorem IsFinitePartition.exists_mem {α : Type*} {S : Set α} {P : Finset (Set α)}
    (hP : IsFinitePartition S P) {x : α} (hx : x ∈ S) : ∃ C ∈ P, x ∈ C := by
  rw [← hP.2, Set.mem_iUnion₂] at hx
  rcases hx with ⟨C, hC, hxC⟩
  exact ⟨C, hC, hxC⟩

/-- A finite partition of a nonempty set `S` has at least one piece. -/
theorem IsFinitePartition.nonempty_of_nonempty {α : Type*} {S : Set α} {P : Finset (Set α)}
    (hS : S.Nonempty) (hP : IsFinitePartition S P) : P.Nonempty := by
  rcases hS with ⟨x, hx⟩
  rcases hP.exists_mem hx with ⟨C, hC, _⟩
  exact ⟨C, hC⟩

/-- Equivalence between finding a subset from `F : Set (Set α)` inside one piece of every finite
partition of a nonempty set `S` and finding a `c`-monochromatic subset `A ∈ F` with `A ⊆ S` under
every finite coloring `c : α → Fin r` (`1 ≤ r`). -/
theorem exists_mono_of_isFinitePartition_iff_forall_coloring {α : Type*} {S : Set α}
    (hS : S.Nonempty) (F : Set (Set α)) :
    (∀ P : Finset (Set α), IsFinitePartition S P → ∃ C ∈ P, ∃ A ∈ F, A ⊆ C) ↔
      (∀ r : ℕ, 1 ≤ r → ∀ c : α → Fin r, ∃ i : Fin r, ∃ A ∈ F, A ⊆ S ∧ ∀ x ∈ A, c x = i) := by
  classical
  refine ⟨fun hpart r _ c ↦ ?_, fun hcol P hP ↦ ?_⟩
  · let P : Finset (Set α) := Finset.univ.image (fun i : Fin r ↦ {x ∈ S | c x = i})
    have hP : IsFinitePartition S P := by
      refine ⟨?_, ?_⟩
      · intro C₁ hC₁ C₂ hC₂ hne
        rcases Finset.mem_image.mp hC₁ with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hC₂ with ⟨i₂, _, rfl⟩
        refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
        have hi : i₁ = i₂ := hx₁.2.symm.trans hx₂.2
        simp [hi]
      · ext x
        simp only [P, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
        refine ⟨?_, fun hx ↦ ⟨{y ∈ S | c y = c x}, ⟨c x, rfl⟩, hx, rfl⟩⟩
        rintro ⟨_, ⟨i, rfl⟩, hx⟩
        exact hx.1
    obtain ⟨C, hC, A, hAF, hAC⟩ := hpart P hP
    rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
    exact ⟨i, A, hAF, fun x hx ↦ (hAC hx).1, fun x hx ↦ (hAC hx).2⟩
  · have hPne : P.Nonempty := hP.nonempty_of_nonempty hS
    have hr : 1 ≤ P.card := Finset.card_pos.mpr hPne
    let e : P ≃ Fin P.card := P.equivFin
    let c : α → Fin P.card := fun x ↦
      if hx : x ∈ S then
        e ⟨(hP.exists_mem hx).choose, (hP.exists_mem hx).choose_spec.1⟩
      else
        ⟨0, hr⟩
    obtain ⟨i, A, hAF, hAS, hcA⟩ := hcol P.card hr c
    refine ⟨(e.symm i).1, (e.symm i).2, A, hAF, fun x hxA ↦ ?_⟩
    have hxS : x ∈ S := hAS hxA
    have hcx : c x = i := hcA x hxA
    have heq : e ⟨(hP.exists_mem hxS).choose, (hP.exists_mem hxS).choose_spec.1⟩ = i := by
      simpa [c, hxS] using hcx
    have hsub : (⟨(hP.exists_mem hxS).choose, (hP.exists_mem hxS).choose_spec.1⟩ : P) =
        e.symm i := e.injective (by simp [heq])
    have hCeq : (hP.exists_mem hxS).choose = (e.symm i).1 := congrArg Subtype.val hsub
    exact hCeq ▸ (hP.exists_mem hxS).choose_spec.2

/-- Specialization of `exists_mono_of_isFinitePartition_iff_forall_coloring` to a predicate
`p : Finset α → Prop` on finite subsets. -/
theorem exists_finset_mono_of_isFinitePartition_iff_forall_coloring {α : Type*} {S : Set α}
    (hS : S.Nonempty) (p : Finset α → Prop) :
    (∀ P : Finset (Set α), IsFinitePartition S P →
      ∃ C ∈ P, ∃ A : Finset α, (A : Set α) ⊆ C ∧ p A) ↔
    (∀ r : ℕ, 1 ≤ r → ∀ c : α → Fin r,
      ∃ i : Fin r, ∃ A : Finset α, (A : Set α) ⊆ S ∧ p A ∧ ∀ x ∈ A, c x = i) := by
  let F : Set (Set α) := {B | ∃ A : Finset α, p A ∧ (A : Set α) = B}
  have hiff := exists_mono_of_isFinitePartition_iff_forall_coloring hS F
  refine ⟨fun h r hr c ↦ ?_, fun h P hP ↦ ?_⟩
  · have hpart : ∀ P : Finset (Set α), IsFinitePartition S P → ∃ C ∈ P, ∃ B ∈ F, B ⊆ C := by
      intro P hP
      obtain ⟨C, hC, A, hAC, hpA⟩ := h P hP
      exact ⟨C, hC, (A : Set α), ⟨A, hpA, rfl⟩, hAC⟩
    obtain ⟨i, _, ⟨A, hpA, rfl⟩, hAS, hcA⟩ := hiff.mp hpart r hr c
    exact ⟨i, A, hAS, hpA, fun x hx ↦ hcA x hx⟩
  · have hcol : ∀ r : ℕ, 1 ≤ r → ∀ c : α → Fin r,
        ∃ i : Fin r, ∃ B ∈ F, B ⊆ S ∧ ∀ x ∈ B, c x = i := by
      intro r hr c
      obtain ⟨i, A, hAS, hpA, hcA⟩ := h r hr c
      exact ⟨i, (A : Set α), ⟨A, hpA, rfl⟩, hAS, fun x hx ↦ hcA x hx⟩
    obtain ⟨C, hC, _, ⟨A, hpA, rfl⟩, hAC⟩ := hiff.mpr hcol P hP
    exact ⟨C, hC, A, hAC, hpA⟩

/-- Converts a monochromaticity guarantee over all finite nonempty color types `κ : Type` into the
finite-partition property on a nonempty set `S : Set α`. -/
theorem exists_mono_of_forall_finite_coloring {α : Type*} {S : Set α} (hS : S.Nonempty)
    {F : Set (Set α)}
    (hcol : ∀ (κ : Type) [Finite κ] [Nonempty κ] (c : α → κ),
      ∃ i : κ, ∃ A ∈ F, A ⊆ S ∧ ∀ x ∈ A, c x = i)
    {P : Finset (Set α)} (hP : IsFinitePartition S P) :
    ∃ C ∈ P, ∃ A ∈ F, A ⊆ C := by
  refine (exists_mono_of_isFinitePartition_iff_forall_coloring hS F).mpr (fun r hr c ↦ ?_) P hP
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact hcol (Fin r) c

/-- A subset `A : Set α` is monochromatic with respect to `P : Finset (Set α)` if it is contained
in a single piece `C ∈ P`. -/
def IsMonochromaticIn {α : Type*} (P : Finset (Set α)) (A : Set α) : Prop :=
  ∃ C ∈ P, A ⊆ C

/-- Definitional equality for `IsMonochromaticIn`. -/
theorem isMonochromaticIn_def {α : Type*} (P : Finset (Set α)) (A : Set α) :
    IsMonochromaticIn P A = (∃ C ∈ P, A ⊆ C) := by rfl

@[simp, grind =]
theorem isMonochromaticIn_iff {α : Type*} {P : Finset (Set α)} {A : Set α} :
    IsMonochromaticIn P A ↔ ∃ C ∈ P, A ⊆ C := by rfl

/-- A family `F : Set (Finset ℕ)` of finite subsets of `ℕ` is partition regular if every finite
disjoint partition of `ℕ` contains a monochromatic member of `F`. -/
def IsPartitionRegularFamily (F : Set (Finset ℕ)) : Prop :=
  ∀ P : Finset (Set ℕ), IsFinitePartition Set.univ P → ∃ A ∈ F, IsMonochromaticIn P (A : Set ℕ)

/-- Definitional equality for `IsPartitionRegularFamily`. -/
theorem isPartitionRegularFamily_def (F : Set (Finset ℕ)) :
    IsPartitionRegularFamily F =
      (∀ P : Finset (Set ℕ), IsFinitePartition Set.univ P →
        ∃ A ∈ F, IsMonochromaticIn P (A : Set ℕ)) := by rfl

@[simp, grind =]
theorem isPartitionRegularFamily_iff {F : Set (Finset ℕ)} :
    IsPartitionRegularFamily F ↔
      ∀ P : Finset (Set ℕ), IsFinitePartition Set.univ P →
        ∃ A ∈ F, IsMonochromaticIn P (A : Set ℕ) := by rfl

/-- Upward monotonicity of `IsPartitionRegularFamily` with respect to family inclusion. -/
theorem IsPartitionRegularFamily.mono {F G : Set (Finset ℕ)} (hFG : F ⊆ G)
    (hF : IsPartitionRegularFamily F) : IsPartitionRegularFamily G := by
  intro P hP
  obtain ⟨A, hAF, hmono⟩ := hF P hP
  exact ⟨A, hFG hAF, hmono⟩

end Partitions

/-! ### 2. Van der Waerden's theorem in partition-regular form -/

section VanDerWaerden

/-- The `k`-term arithmetic progression `{a, a + d, ..., a + (k - 1) * d}` in `ℕ` as a finite set
`Finset ℕ`. -/
def arithProgFinset (a d k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun i ↦ a + i * d)

/-- Definitional equality for `arithProgFinset`. -/
theorem arithProgFinset_def (a d k : ℕ) :
    arithProgFinset a d k = (Finset.range k).image (fun i ↦ a + i * d) := by rfl

@[simp, grind =]
theorem mem_arithProgFinset {a d k x : ℕ} :
    x ∈ arithProgFinset a d k ↔ ∃ i < k, a + i * d = x := by
  simp [arithProgFinset]

/-- Every positive-step `k`-term arithmetic progression `arithProgFinset a d k` (`1 ≤ d`) has
cardinality `k`. -/
theorem card_arithProgFinset {a d k : ℕ} (hd : 1 ≤ d) :
    (arithProgFinset a d k).card = k := by
  rw [arithProgFinset, Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)

/-- The family of all `k`-term positive-step arithmetic progressions in `ℕ`. -/
def arithProgFamily (k : ℕ) : Set (Finset ℕ) :=
  {A | ∃ a d : ℕ, 1 ≤ d ∧ A = arithProgFinset a d k}

/-- Definitional equality for `arithProgFamily`. -/
theorem arithProgFamily_def (k : ℕ) :
    arithProgFamily k = {A | ∃ a d : ℕ, 1 ≤ d ∧ A = arithProgFinset a d k} := by rfl

@[simp, grind =]
theorem mem_arithProgFamily {k : ℕ} {A : Finset ℕ} :
    A ∈ arithProgFamily k ↔ ∃ a d : ℕ, 1 ≤ d ∧ A = arithProgFinset a d k := by rfl

/-- **Van der Waerden's theorem** in finite-partition form: for every finite disjoint partition `P`
of `ℕ` and every length `k : ℕ`, there exist `a, d : ℕ` with `1 ≤ d` such that the `k`-term
arithmetic progression `arithProgFinset a d k` is monochromatic in `P`. -/
theorem van_der_waerden_partition {P : Finset (Set ℕ)} (hP : IsFinitePartition Set.univ P)
    (k : ℕ) :
    ∃ a d : ℕ, 1 ≤ d ∧ IsMonochromaticIn P (arithProgFinset a d k : Set ℕ) := by
  have huniv : (Set.univ : Set ℕ).Nonempty := ⟨0, trivial⟩
  have hbridge := (exists_finset_mono_of_isFinitePartition_iff_forall_coloring huniv
    (fun A ↦ A ∈ arithProgFamily k)).mpr
  have hcol : ∀ r : ℕ, 1 ≤ r → ∀ c : ℕ → Fin r,
      ∃ i : Fin r, ∃ A : Finset ℕ,
        (A : Set ℕ) ⊆ Set.univ ∧ A ∈ arithProgFamily k ∧ ∀ x ∈ A, c x = i := by
    intro r _ c
    let N : ℕ := Nat.vanDerWaerden r k
    obtain ⟨i, a, d, hd, hu⟩ :=
      Nat.isArithProgRamsey_vanDerWaerden r k (fun x : Fin N ↦ c x.1)
    refine ⟨i, arithProgFinset a d k, Set.subset_univ _, ⟨a, d, hd, rfl⟩, fun x hx ↦ ?_⟩
    rcases mem_arithProgFinset.mp hx with ⟨u, huk, rfl⟩
    exact (hu u huk).choose_spec
  obtain ⟨C, hC, A, hAC, a, d, hd, rfl⟩ := hbridge hcol P hP
  exact ⟨a, d, hd, C, hC, hAC⟩

/-- For every length `k : ℕ`, the family `arithProgFamily k` of `k`-term positive-step arithmetic
progressions is partition regular. -/
theorem isPartitionRegularFamily_arithProgFamily (k : ℕ) :
    IsPartitionRegularFamily (arithProgFamily k) := by
  intro P hP
  obtain ⟨a, d, hd, hmono⟩ := van_der_waerden_partition hP k
  exact ⟨arithProgFinset a d k, ⟨a, d, hd, rfl⟩, hmono⟩

/-- The union `⋃ k ≥ 1, arithProgFamily k` of all finite-length positive-step arithmetic
progressions is partition regular. -/
theorem isPartitionRegularFamily_biUnion_arithProgFamily :
    IsPartitionRegularFamily (⋃ (k : ℕ) (_ : 1 ≤ k), arithProgFamily k) := by
  refine (isPartitionRegularFamily_arithProgFamily 1).mono ?_
  intro A hA
  exact Set.mem_iUnion₂.mpr ⟨1, le_rfl, hA⟩

end VanDerWaerden

/-! ### 3. Bounded-occurrence words and pairwise two-letter projections -/

section BoundedWords

/-- All words of exact length `n` over the finite alphabet `Fin d`, constructed recursively as a
`Finset (List (Fin d))`. -/
def listsOfLength (d : ℕ) : ℕ → Finset (List (Fin d))
  | 0 => {[]}
  | n + 1 =>
    (Finset.univ : Finset (Fin d)).biUnion fun a ↦
      (listsOfLength d n).map ⟨List.cons a, fun _ _ h ↦ (List.cons.inj h).2⟩

@[simp]
theorem listsOfLength_zero (d : ℕ) : listsOfLength d 0 = {[]} := by rfl

theorem listsOfLength_succ (d n : ℕ) :
    listsOfLength d (n + 1) =
      (Finset.univ : Finset (Fin d)).biUnion fun a ↦
        (listsOfLength d n).map ⟨List.cons a, fun _ _ h ↦ (List.cons.inj h).2⟩ := by rfl

@[simp, grind =]
theorem mem_listsOfLength {d n : ℕ} {w : List (Fin d)} :
    w ∈ listsOfLength d n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [listsOfLength]
  | succ n ih =>
    cases w with
    | nil => simp [listsOfLength]
    | cons b u =>
      simp only [listsOfLength_succ, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_map, List.length_cons, Nat.add_right_cancel_iff]
      refine ⟨?_, fun hu ↦ ⟨b, u, ih.mpr hu, rfl⟩⟩
      rintro ⟨a, v, hv, heq⟩
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact ih.mp hv

private lemma card_listsOfLength_filter_count_zero (n c : ℕ) :
    ((listsOfLength 2 n).filter (fun w ↦ w.count 0 = c)).card = n.choose c := by
  induction n generalizing c with
  | zero =>
    rcases c with _ | c
    · decide
    · simp
  | succ n ih =>
    rcases c with _ | c
    · rw [Nat.choose_zero_right]
      have hsub : (listsOfLength 2 (n + 1)).filter (fun w ↦ w.count 0 = 0) =
          {List.replicate (n + 1) 1} := by
        ext w
        simp only [Finset.mem_filter, mem_listsOfLength, Finset.mem_singleton]
        refine ⟨fun ⟨hlen, hc0⟩ ↦ ?_, fun h ↦ ?_⟩
        · apply List.eq_replicate_iff.mpr
          refine ⟨hlen, fun a ha ↦ ?_⟩
          fin_cases a
          · exfalso
            have hpos : 0 < w.count 0 := List.count_pos_iff.mpr ha
            omega
          · rfl
        · subst h
          refine ⟨List.length_replicate, ?_⟩
          rw [List.count_eq_zero]
          intro hmem
          exact absurd (List.eq_of_mem_replicate hmem) (by decide)
      rw [hsub, Finset.card_singleton]
    · rw [Nat.choose_succ_succ]
      let S₀ := (listsOfLength 2 n).filter (fun u ↦ u.count 0 = c)
      let S₁ := (listsOfLength 2 n).filter (fun u ↦ u.count 0 = c + 1)
      let f₀ : List (Fin 2) ↪ List (Fin 2) := ⟨List.cons 0, fun _ _ h ↦ (List.cons.inj h).2⟩
      let f₁ : List (Fin 2) ↪ List (Fin 2) := ⟨List.cons 1, fun _ _ h ↦ (List.cons.inj h).2⟩
      have hdecomp : (listsOfLength 2 (n + 1)).filter (fun w ↦ w.count 0 = c + 1) =
          S₀.map f₀ ∪ S₁.map f₁ := by
        ext w
        cases w with
        | nil => simp [S₀, S₁, f₀, f₁]
        | cons a u =>
          fin_cases a
          · simp only [Finset.mem_filter, mem_listsOfLength, List.length_cons,
              Nat.add_right_cancel_iff, Finset.mem_union, Finset.mem_map, S₀, S₁]
            refine ⟨fun ⟨hlen, hc⟩ ↦ Or.inl ⟨u, ⟨hlen, ?_⟩, rfl⟩, ?_⟩
            · simpa [List.count_cons_self] using hc
            · rintro (⟨v, ⟨hlen, hcv⟩, heq⟩ | ⟨v, _, heq⟩)
              · rcases List.cons.inj heq with ⟨_, rfl⟩
                exact ⟨hlen, by simpa [List.count_cons_self] using hcv⟩
              · exact absurd (List.cons.inj heq).1 (by decide)
          · simp only [Finset.mem_filter, mem_listsOfLength, List.length_cons,
              Nat.add_right_cancel_iff, Finset.mem_union, Finset.mem_map, S₀, S₁]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            refine ⟨fun ⟨hlen, hc⟩ ↦ Or.inr ⟨u, ⟨hlen, ?_⟩, rfl⟩, ?_⟩
            · simpa [List.count_cons_of_ne h10] using hc
            · rintro (⟨v, _, heq⟩ | ⟨v, ⟨hlen, hcv⟩, heq⟩)
              · exact absurd (List.cons.inj heq).1 (by decide)
              · rcases List.cons.inj heq with ⟨_, rfl⟩
                exact ⟨hlen, by simpa [List.count_cons_of_ne h10] using hcv⟩
      have hdisj : Disjoint (S₀.map f₀) (S₁.map f₁) := by
        rw [Finset.disjoint_left]
        intro w hw₀ hw₁
        rcases Finset.mem_map.mp hw₀ with ⟨u₀, _, rfl⟩
        rcases Finset.mem_map.mp hw₁ with ⟨u₁, _, heq⟩
        exact absurd (List.cons.inj heq).1 (by decide)
      rw [hdecomp, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        ih c, ih (c + 1), Nat.add_comm]

private lemma length_eq_sum_count {d : ℕ} (w : List (Fin d)) :
    w.length = ∑ i : Fin d, w.count i := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp [List.count_cons, Finset.sum_add_distrib, ih, Nat.add_comm]

/-- The finite set $\Sigma_{<k}$ of all words `w : List (Fin d)` in which every letter `i : Fin d`
occurs strictly fewer than `k` times (`w.count i < k`). -/
def boundedWords (d k : ℕ) : Finset (List (Fin d)) :=
  ((Finset.range (d * (k - 1) + 1)).biUnion (listsOfLength d)).filter
    (fun w ↦ ∀ i : Fin d, w.count i < k)

/-- Definitional equality for `boundedWords`. -/
theorem boundedWords_def (d k : ℕ) :
    boundedWords d k =
      ((Finset.range (d * (k - 1) + 1)).biUnion (listsOfLength d)).filter
        (fun w ↦ ∀ i : Fin d, w.count i < k) := by rfl

@[simp, grind =]
theorem mem_boundedWords {d k : ℕ} {w : List (Fin d)} :
    w ∈ boundedWords d k ↔ ∀ i : Fin d, w.count i < k := by
  simp only [boundedWords, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_listsOfLength, and_iff_right_iff_imp]
  intro hw
  refine ⟨w.length, ?_, rfl⟩
  rcases d with _ | d
  · rcases w with _ | ⟨a, _⟩
    · simp
    · exact Fin.elim0 a
  · have hk : 1 ≤ k := by
      have h0 := hw 0
      omega
    have hle : w.length ≤ ∑ _i : Fin (d + 1), (k - 1) := by
      rw [length_eq_sum_count]
      exact Finset.sum_le_sum fun i _ ↦ by have := hw i; omega
    have hsum : (∑ _i : Fin (d + 1), (k - 1)) = (d + 1) * (k - 1) := by simp
    omega

/-- Characterization of membership in `boundedWords d (k + 1)` by non-strict count bounds
`w.count i ≤ k`. -/
theorem mem_boundedWords_succ {d k : ℕ} {w : List (Fin d)} :
    w ∈ boundedWords d (k + 1) ↔ ∀ i : Fin d, w.count i ≤ k := by
  simp only [mem_boundedWords, Nat.lt_succ_iff]

/-- The empty word `[]` belongs to `boundedWords d k` whenever `1 ≤ k`. -/
theorem nil_mem_boundedWords {d k : ℕ} (hk : 1 ≤ k) : [] ∈ boundedWords d k := by
  rw [mem_boundedWords]
  intro _
  simp only [List.count_nil]
  omega

/-- Every single-letter word `[i]` belongs to `boundedWords d k` whenever `2 ≤ k`. -/
theorem singleton_mem_boundedWords {d k : ℕ} (hk : 2 ≤ k) (i : Fin d) :
    [i] ∈ boundedWords d k := by
  rw [mem_boundedWords]
  intro j
  by_cases hij : i = j <;> simp [hij] <;> omega

/-- Monotonicity of `boundedWords d k` in the occurrence bound `k`. -/
theorem boundedWords_mono {d k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    boundedWords d k₁ ⊆ boundedWords d k₂ := by
  intro w hw
  rw [mem_boundedWords] at hw ⊢
  exact fun i ↦ lt_of_lt_of_le (hw i) h

/-- Reversing a word preserves membership in `boundedWords d k`. -/
theorem reverse_mem_boundedWords {d k : ℕ} {w : List (Fin d)} :
    w.reverse ∈ boundedWords d k ↔ w ∈ boundedWords d k := by
  simp only [mem_boundedWords, List.count_reverse]

/-- Sublist downward closure of `boundedWords d k`. -/
theorem mem_boundedWords_of_sublist {d k : ℕ} {w₁ w₂ : List (Fin d)} (hsub : List.Sublist w₁ w₂)
    (hw₂ : w₂ ∈ boundedWords d k) : w₁ ∈ boundedWords d k := by
  rw [mem_boundedWords] at hw₂ ⊢
  exact fun i ↦ lt_of_le_of_lt (hsub.count_le i) (hw₂ i)

private lemma card_boundedWords_two_eq_sum (k : ℕ) :
    (boundedWords 2 k).card =
      ∑ c₀ ∈ Finset.range k, ∑ c₁ ∈ Finset.range k, (c₀ + c₁).choose c₀ := by
  have hpart : boundedWords 2 k =
      (Finset.range k ×ˢ Finset.range k).biUnion
        (fun p ↦ (listsOfLength 2 (p.1 + p.2)).filter (fun w ↦ w.count 0 = p.1)) := by
    ext w
    simp only [mem_boundedWords, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range,
      Finset.mem_filter, mem_listsOfLength, Prod.exists]
    refine ⟨fun hw ↦ ⟨w.count 0, w.count 1, ⟨hw 0, hw 1⟩, ?_, rfl⟩, ?_⟩
    · simpa [Fin.sum_univ_two] using length_eq_sum_count w
    · rintro ⟨c₀, c₁, ⟨hc₀, hc₁⟩, hlen, rfl⟩ i
      have hlen' : w.length = w.count 0 + w.count 1 := by
        simpa [Fin.sum_univ_two] using length_eq_sum_count w
      fin_cases i
      · exact hc₀
      · change w.count 1 < k
        omega
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_listsOfLength_filter_count_zero]
    rw [Finset.sum_product]
  · rintro ⟨a₀, a₁⟩ _ ⟨b₀, b₁⟩ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hwa hwb
    simp only [Finset.mem_filter, mem_listsOfLength] at hwa hwb
    have h0 : a₀ = b₀ := hwa.2.symm.trans hwb.2
    have h1 : a₁ = b₁ := by have := hwa.1; have := hwb.1; omega
    exact hne (Prod.ext h0 h1)

/-- At `d = 2` and `k = 2`, $\Sigma_{<2}$ has $5$ words (`[]`, `[0]`, `[1]`, `[0, 1]`, `[1, 0]`). -/
theorem card_boundedWords_two_two : (boundedWords 2 2).card = 5 := by
  rw [card_boundedWords_two_eq_sum]
  decide

/-- At `d = 2` and `k = 3`, $\Sigma_{<3}$ has $19$ words. -/
theorem card_boundedWords_two_three : (boundedWords 2 3).card = 19 := by
  rw [card_boundedWords_two_eq_sum]
  decide

/-- At `d = 2` and `k = 4`, $\Sigma_{<4}$ has $69$ words. -/
theorem card_boundedWords_two_four : (boundedWords 2 4).card = 69 := by
  rw [card_boundedWords_two_eq_sum]
  decide

/-- An ordered pair $(i, j)$ of indices in `Fin d` with $i < j$. -/
abbrev OrderedPair (d : ℕ) : Type := {p : Fin d × Fin d // p.1 < p.2}

/-- Two-letter projection of a word `w : List (Fin d)` onto an ordered coordinate pair
`p : OrderedPair d`, mapping `p.1.1 ↦ 0`, `p.1.2 ↦ 1`, and erasing all other letters. -/
def pairFilter {d : ℕ} (p : OrderedPair d) (w : List (Fin d)) : List (Fin 2) :=
  w.filterMap (fun r ↦ if r = p.1.1 then some 0 else if r = p.1.2 then some 1 else none)

/-- Definitional equality for `pairFilter`. -/
theorem pairFilter_def {d : ℕ} (p : OrderedPair d) (w : List (Fin d)) :
    pairFilter p w =
      w.filterMap (fun r ↦ if r = p.1.1 then some 0 else if r = p.1.2 then some 1 else none) := by
  rfl

@[simp, grind =]
theorem pairFilter_nil {d : ℕ} (p : OrderedPair d) : pairFilter p [] = [] := by rfl

@[simp]
theorem pairFilter_cons {d : ℕ} (p : OrderedPair d) (r : Fin d) (w : List (Fin d)) :
    pairFilter p (r :: w) =
      if r = p.1.1 then 0 :: pairFilter p w
      else if r = p.1.2 then 1 :: pairFilter p w
      else pairFilter p w := by
  rw [pairFilter_def, pairFilter_def, List.filterMap_cons]
  split_ifs with h1 h2 <;> rfl

@[simp]
theorem pairFilter_append {d : ℕ} (p : OrderedPair d) (w₁ w₂ : List (Fin d)) :
    pairFilter p (w₁ ++ w₂) = pairFilter p w₁ ++ pairFilter p w₂ := by
  simp [pairFilter]

@[simp]
theorem count_zero_pairFilter {d : ℕ} (p : OrderedPair d) (w : List (Fin d)) :
    (pairFilter p w).count 0 = w.count p.1.1 := by
  induction w with
  | nil => simp
  | cons r u ih =>
    by_cases h1 : r = p.1.1
    · subst h1
      simp [ih]
    · by_cases h2 : r = p.1.2
      · subst h2
        simp [h1, ih]
      · simp [h1, h2, ih]

@[simp]
theorem count_one_pairFilter {d : ℕ} (p : OrderedPair d) (w : List (Fin d)) :
    (pairFilter p w).count 1 = w.count p.1.2 := by
  induction w with
  | nil => simp
  | cons r u ih =>
    by_cases h1 : r = p.1.1
    · subst h1
      have hne : p.1.1 ≠ p.1.2 := p.2.ne
      simp [hne, ih]
    · by_cases h2 : r = p.1.2
      · subst h2
        simp [h1, ih]
      · simp [h1, h2, ih]

/-- Two-letter projection preserves membership in $\Sigma_{<k}$: if `w ∈ boundedWords d k`, then
`pairFilter p w ∈ boundedWords 2 k`. -/
theorem pairFilter_mem_boundedWords {d k : ℕ} (p : OrderedPair d) {w : List (Fin d)}
    (hw : w ∈ boundedWords d k) : pairFilter p w ∈ boundedWords 2 k := by
  rw [mem_boundedWords] at hw ⊢
  intro i
  fin_cases i
  · simpa using hw p.1.1
  · simpa using hw p.1.2

private lemma exists_pairFilter_ne_nil {d : ℕ} (hd : 2 ≤ d) (b : Fin d) (u : List (Fin d)) :
    ∃ p : OrderedPair d, pairFilter p (b :: u) ≠ [] := by
  by_cases hb : b.1 = 0
  · let p : OrderedPair d := ⟨(b, ⟨1, by omega⟩), by simp [Fin.lt_def, hb]⟩
    exact ⟨p, by simp [p]⟩
  · let p : OrderedPair d := ⟨(⟨0, by omega⟩, b), by simp [Fin.lt_def]; omega⟩
    have hne : b ≠ p.1.1 := by
      intro h
      exact hb (congrArg Fin.val h)
    exact ⟨p, by simp [hne, p]⟩

/-- **Pairwise Two-Letter Reconstruction Theorem**: for `2 ≤ d`, any word over `Fin d` is uniquely
determined by its $\binom{d}{2}$ two-letter projections `pairFilter p w`. -/
theorem eq_of_forall_pairFilter_eq {d : ℕ} (hd : 2 ≤ d) {w₁ w₂ : List (Fin d)}
    (h : ∀ p : OrderedPair d, pairFilter p w₁ = pairFilter p w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    rcases w₂ with _ | ⟨b, u₂⟩
    · rfl
    · obtain ⟨p, hp⟩ := exists_pairFilter_ne_nil hd b u₂
      exact absurd (h p).symm hp
  | cons a u₁ ih =>
    rcases w₂ with _ | ⟨b, u₂⟩
    · obtain ⟨p, hp⟩ := exists_pairFilter_ne_nil hd a u₁
      exact absurd (h p) hp
    · have hab : a = b := by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · let p : OrderedPair d := ⟨(a, b), hlt⟩
          have hp := h p
          have hba : b ≠ a := hlt.ne'
          simp [p, hba] at hp
        · rfl
        · let p : OrderedPair d := ⟨(b, a), hgt⟩
          have hp := h p
          have hab' : a ≠ b := hgt.ne'
          simp [p, hab'] at hp
      subst hab
      congr 1
      refine ih fun p ↦ ?_
      have hp := h p
      rw [pairFilter_cons, pairFilter_cons] at hp
      by_cases h1 : a = p.1.1
      · rw [ite_eq_left h1, ite_eq_left h1] at hp
        exact (List.cons.inj hp).2
      · by_cases h2 : a = p.1.2
        · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2] at hp
          exact (List.cons.inj hp).2
        · rwa [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2] at hp

end BoundedWords

/-! ### 4. Word evaluation, nilprogressions, non-degeneracy, and restricted van der Waerden -/

section Nilprogressions

/-- Evaluates a word `w : List (Fin d)` at `x : Fin d → G` in a monoid `G` as the ordered product
`(w.map x).prod`. -/
def evalWord {G : Type*} [Monoid G] {d : ℕ} (x : Fin d → G) (w : List (Fin d)) : G :=
  (w.map x).prod

/-- Definitional equality for `evalWord`. -/
theorem evalWord_def {G : Type*} [Monoid G] {d : ℕ} (x : Fin d → G) (w : List (Fin d)) :
    evalWord x w = (w.map x).prod := by rfl

@[simp, grind =]
theorem evalWord_nil {G : Type*} [Monoid G] {d : ℕ} (x : Fin d → G) :
    evalWord x [] = 1 := by rfl

@[simp, grind =]
theorem evalWord_cons {G : Type*} [Monoid G] {d : ℕ} (x : Fin d → G) (i : Fin d)
    (w : List (Fin d)) :
    evalWord x (i :: w) = x i * evalWord x w := by rfl

/-- Evaluating a single-letter word `[i]` at `x` yields `x i`. -/
theorem evalWord_singleton {G : Type*} [Monoid G] {d : ℕ} (x : Fin d → G) (i : Fin d) :
    evalWord x [i] = x i := by
  simp only [evalWord_cons, evalWord_nil, mul_one]

@[simp, grind =]
theorem evalWord_append {G : Type*} [Monoid G] {d : ℕ} (x : Fin d → G) (w₁ w₂ : List (Fin d)) :
    evalWord x (w₁ ++ w₂) = evalWord x w₁ * evalWord x w₂ := by
  simp [evalWord]

@[simp, grind =]
theorem evalWord_replicate {G : Type*} [Monoid G] {d : ℕ} (x : Fin d → G) (n : ℕ) (i : Fin d) :
    evalWord x (List.replicate n i) = x i ^ n := by
  simp [evalWord]

/-- Monoid homomorphisms preserve `evalWord`. -/
theorem map_evalWord {G H : Type*} [Monoid G] [Monoid H] {F : Type*} [FunLike F G H]
    [MonoidHomClass F G H] (f : F) {d : ℕ} (x : Fin d → G) (w : List (Fin d)) :
    f (evalWord x w) = evalWord (f ∘ x) w := by
  induction w with
  | nil => simp
  | cons i u ih => simp [ih]

/-- When two families `x, y : Fin d → G` commute letterwise (`∀ i j, Commute (x i) (y j)`),
`evalWord (fun i ↦ x i * y i) w` factors as `evalWord x w * evalWord y w`. -/
theorem evalWord_mul_commute {G : Type*} [Monoid G] {d : ℕ} {x y : Fin d → G}
    (hcomm : ∀ i j : Fin d, Commute (x i) (y j)) (w : List (Fin d)) :
    evalWord (fun i ↦ x i * y i) w = evalWord x w * evalWord y w := by
  induction w with
  | nil => simp
  | cons i u ih =>
    have hu : Commute (evalWord x u) (y i) := by
      clear ih
      induction u with
      | nil => simp
      | cons j v ihv =>
        rw [evalWord_cons]
        exact (hcomm j i).mul_left ihv
    calc
      x i * y i * evalWord (fun j ↦ x j * y j) u
          = x i * (y i * (evalWord x u * evalWord y u)) := by rw [ih, mul_assoc]
      _ = x i * (y i * evalWord x u * evalWord y u) := by rw [mul_assoc]
      _ = x i * (evalWord x u * y i * evalWord y u) := by rw [hu.eq]
      _ = (x i * evalWord x u) * (y i * evalWord y u) := by simp [mul_assoc]

/-- For a commuting pair `x : Fin 2 → G` (`Commute (x 0) (x 1)`), evaluating any two-letter word
`w : List (Fin 2)` collects powers as `x 0 ^ w.count 0 * x 1 ^ w.count 1`. -/
theorem evalWord_pair_commute {G : Type*} [Monoid G] {x : Fin 2 → G}
    (hcomm : Commute (x 0) (x 1)) (w : List (Fin 2)) :
    evalWord x w = x 0 ^ w.count 0 * x 1 ^ w.count 1 := by
  induction w with
  | nil => simp
  | cons i u ih =>
    fin_cases i
    · simp [ih, pow_succ', mul_assoc]
    · calc
        x 1 * evalWord x u
            = x 1 * x 0 ^ u.count 0 * x 1 ^ u.count 1 := by rw [ih, mul_assoc]
        _ = x 0 ^ u.count 0 * x 1 * x 1 ^ u.count 1 := by rw [(hcomm.pow_left _).symm.eq]
        _ = x 0 ^ (1 :: u).count 0 * x 1 ^ (1 :: u).count 1 := by
          simp [pow_succ', mul_assoc]

/-- Evaluating a word along a coordinate assignment that sends `p.1.1 ↦ y 0`, `p.1.2 ↦ y 1`, and
all other letters to `1` agrees with evaluating `y` on `pairFilter p w`. -/
theorem evalWord_ite_pairFilter {G : Type*} [Monoid G] {d : ℕ} (p : OrderedPair d)
    (y : Fin 2 → G) (w : List (Fin d)) :
    evalWord (fun r ↦ if r = p.1.1 then y 0 else if r = p.1.2 then y 1 else 1) w =
      evalWord y (pairFilter p w) := by
  induction w with
  | nil => simp
  | cons r u ih =>
    rw [evalWord_cons, pairFilter_cons]
    by_cases h1 : r = p.1.1
    · rw [ite_eq_left h1, ite_eq_left h1, evalWord_cons, ih]
    · by_cases h2 : r = p.1.2
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2,
          evalWord_cons, ih]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
          one_mul, ih]

/-- Coordinatewise evaluation of `evalWord` in a Pi product of monoids `(j : ι) → M j`. -/
theorem evalWord_pi {ι : Type*} {M : ι → Type*} [∀ j, Monoid (M j)] {d : ℕ}
    (x : ∀ j, Fin d → M j) (w : List (Fin d)) :
    evalWord (fun r j ↦ x j r) w = fun j ↦ evalWord (x j) w := by
  induction w with
  | nil => rfl
  | cons r u ih =>
    funext j
    simp [ih]

@[simp]
theorem evalWord_pi_apply {ι : Type*} {M : ι → Type*} [∀ j, Monoid (M j)] {d : ℕ}
    (x : ∀ j, Fin d → M j) (w : List (Fin d)) (j : ι) :
    evalWord (fun r i ↦ x i r) w j = evalWord (x j) w :=
  congrFun (evalWord_pi x w) j

/-- Lifting word-evaluation injectivity from rank `2` to arbitrary rank `2 ≤ d` via pairwise
two-letter projections. -/
theorem injOn_evalWord_of_pairFilter {G : Type*} [Monoid G] {d k : ℕ} (hd : 2 ≤ d)
    {x : Fin d → G}
    (hpair : ∀ p : OrderedPair d, ∃ (H : Type) (_ : Monoid H) (φ : G →* H) (y : Fin 2 → H),
      φ (x p.1.1) = y 0 ∧ φ (x p.1.2) = y 1 ∧
        (∀ r : Fin d, r ≠ p.1.1 → r ≠ p.1.2 → φ (x r) = 1) ∧
        Set.InjOn (evalWord y) (boundedWords 2 k)) :
    Set.InjOn (evalWord x) (boundedWords d k) := by
  intro w₁ hw₁ w₂ hw₂ heval
  refine eq_of_forall_pairFilter_eq hd fun p ↦ ?_
  obtain ⟨H, _, φ, y, hy0, hy1, hrest, hinj⟩ := hpair p
  have hφx : (φ ∘ x) = fun r ↦ if r = p.1.1 then y 0 else if r = p.1.2 then y 1 else 1 := by
    funext r
    change φ (x r) = _
    by_cases h1 : r = p.1.1
    · rw [ite_eq_left h1, h1, hy0]
    · by_cases h2 : r = p.1.2
      · rw [ite_eq_right h1, ite_eq_left h2, h2, hy1]
      · rw [ite_eq_right h1, ite_eq_right h2, hrest r h1 h2]
  have heq : evalWord y (pairFilter p w₁) = evalWord y (pairFilter p w₂) := by
    have hmap := congrArg φ heval
    rwa [map_evalWord, map_evalWord, hφx, evalWord_ite_pairFilter, evalWord_ite_pairFilter]
      at hmap
  exact hinj (pairFilter_mem_boundedWords p hw₁) (pairFilter_mem_boundedWords p hw₂) heq

/-- The nilprogression `{w(x₁, ..., x_d) * a : w ∈ Σ_{< k + 1}}` of length `k` and rank `d` in a
group `G` generated by steps `x : Fin d → G` and basepoint `a : G`. -/
noncomputable def nilprogression {G : Type*} [Group G] {d : ℕ}
    (x : Fin d → G) (a : G) (k : ℕ) : Finset G := by
  classical
  exact (boundedWords d (k + 1)).image (fun w ↦ evalWord x w * a)

/-- Explicit `Finset.image` characterization of `nilprogression` under `[DecidableEq G]`. -/
theorem nilprogression_def {G : Type*} [Group G] [DecidableEq G] {d : ℕ}
    (x : Fin d → G) (a : G) (k : ℕ) :
    nilprogression x a k = (boundedWords d (k + 1)).image (fun w ↦ evalWord x w * a) := by
  ext g
  simp [nilprogression]

@[simp, grind =]
theorem mem_nilprogression {G : Type*} [Group G] {d : ℕ} {x : Fin d → G} {a : G} {k : ℕ}
    {g : G} :
    g ∈ nilprogression x a k ↔ ∃ w ∈ boundedWords d (k + 1), evalWord x w * a = g := by
  classical
  simp [nilprogression]

@[simp]
theorem coe_nilprogression_subset_iff {G : Type*} [Group G] {d : ℕ} {x : Fin d → G} {a : G}
    {k : ℕ} {S : Set G} :
    (nilprogression x a k : Set G) ⊆ S ↔
      ∀ w ∈ boundedWords d (k + 1), evalWord x w * a ∈ S := by
  simp [Set.subset_def]

/-- The basepoint `a` always belongs to `nilprogression x a k` via the empty word `[]`. -/
theorem self_mem_nilprogression {G : Type*} [Group G] {d : ℕ}
    (x : Fin d → G) (a : G) (k : ℕ) :
    a ∈ nilprogression x a k :=
  mem_nilprogression.mpr ⟨[], nil_mem_boundedWords (Nat.succ_pos k), by simp⟩

/-- Every nilprogression is nonempty. -/
theorem nilprogression_nonempty {G : Type*} [Group G] {d : ℕ}
    (x : Fin d → G) (a : G) (k : ℕ) :
    (nilprogression x a k).Nonempty :=
  ⟨a, self_mem_nilprogression x a k⟩

/-- Upper bound `#(nilprogression x a k) ≤ #(boundedWords d (k + 1))`. -/
theorem card_nilprogression_le {G : Type*} [Group G] {d : ℕ}
    (x : Fin d → G) (a : G) (k : ℕ) :
    (nilprogression x a k).card ≤ (boundedWords d (k + 1)).card := by
  classical
  simpa [nilprogression] using Finset.card_image_le

@[simp]
theorem card_nilprogression_eq_iff_injOn {G : Type*} [Group G] {d : ℕ}
    {x : Fin d → G} {a : G} {k : ℕ} :
    (nilprogression x a k).card = (boundedWords d (k + 1)).card ↔
      Set.InjOn (evalWord x) (boundedWords d (k + 1)) := by
  classical
  rw [nilprogression, Finset.card_image_iff]
  refine ⟨fun h w₁ hw₁ w₂ hw₂ heq ↦ h hw₁ hw₂ (congrArg (· * a) heq),
    fun h w₁ hw₁ w₂ hw₂ heq ↦ h hw₁ hw₂ (mul_right_cancel heq)⟩

/-- A finite subset `A : Finset G` is a nilprogression of step `s`, length `k`, and rank `d` in
`G` if `G` is a nilpotent group of nilpotency class at most `s` and `A = nilprogression x a k` for
some `x : Fin d → G` and `a : G`. -/
def IsNilprogression (s k d : ℕ) (G : Type*) [Group G] (A : Finset G) : Prop :=
  Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ s ∧
    ∃ (x : Fin d → G) (a : G), A = nilprogression x a k

/-- Definitional equality for `IsNilprogression`. -/
theorem isNilprogression_def (s k d : ℕ) (G : Type*) [Group G] (A : Finset G) :
    IsNilprogression s k d G A =
      (Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ s ∧
        ∃ (x : Fin d → G) (a : G), A = nilprogression x a k) := by rfl

@[simp, grind =]
theorem isNilprogression_iff {s k d : ℕ} {G : Type*} [Group G] {A : Finset G} :
    IsNilprogression s k d G A ↔
      Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ s ∧
        ∃ (x : Fin d → G) (a : G), A = nilprogression x a k := by rfl

/-- A nilprogression `A : Finset G` of step `s`, length `k`, and rank `d` is non-degenerate if its
cardinality achieves the full word count `#A = #(boundedWords d (k + 1))`. -/
def IsNondegNilprogression (s k d : ℕ) (G : Type*) [Group G] (A : Finset G) : Prop :=
  IsNilprogression s k d G A ∧ A.card = (boundedWords d (k + 1)).card

/-- Definitional equality for `IsNondegNilprogression`. -/
theorem isNondegNilprogression_def (s k d : ℕ) (G : Type*) [Group G] (A : Finset G) :
    IsNondegNilprogression s k d G A =
      (IsNilprogression s k d G A ∧ A.card = (boundedWords d (k + 1)).card) := by rfl

@[simp, grind =]
theorem isNondegNilprogression_iff {s k d : ℕ} {G : Type*} [Group G] {A : Finset G} :
    IsNondegNilprogression s k d G A ↔
      IsNilprogression s k d G A ∧ A.card = (boundedWords d (k + 1)).card := by rfl

/-- Constructor for `IsNondegNilprogression` from injectivity of `evalWord x` on
`boundedWords d (k + 1)`. -/
theorem isNondegNilprogression_of_injOn {s k d : ℕ} {G : Type*} [Group G]
    (hNil : Group.IsNilpotent G) (hClass : Group.nilpotencyClass G ≤ s) {x : Fin d → G} (a : G)
    (hinj : Set.InjOn (evalWord x) (boundedWords d (k + 1))) :
    IsNondegNilprogression s k d G (nilprogression x a k) :=
  ⟨⟨hNil, hClass, x, a, rfl⟩, card_nilprogression_eq_iff_injOn.mpr hinj⟩

/-- Characterization of `IsNondegNilprogression` via injectivity of `evalWord` on
`boundedWords d (k + 1)`. -/
theorem isNondegNilprogression_iff_exists_injOn {s k d : ℕ} {G : Type*} [Group G] {A : Finset G} :
    IsNondegNilprogression s k d G A ↔
      Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ s ∧
        ∃ (x : Fin d → G) (a : G),
          A = nilprogression x a k ∧ Set.InjOn (evalWord x) (boundedWords d (k + 1)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hNil, hClass, x, a, rfl⟩, hcard⟩
    exact ⟨hNil, hClass, x, a, rfl, card_nilprogression_eq_iff_injOn.mp hcard⟩
  · rintro ⟨hNil, hClass, x, a, rfl, hinj⟩
    exact isNondegNilprogression_of_injOn hNil hClass a hinj

/-- A group `G` admits an exact generating set of cardinality `d` if there exists `S : Finset G`
with `S.card = d` and `Subgroup.closure (S : Set G) = ⊤`. -/
def HasExactGenerators (d : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ S : Finset G, S.card = d ∧ Subgroup.closure (S : Set G) = ⊤

/-- Definitional equality for `HasExactGenerators`. -/
theorem hasExactGenerators_def (d : ℕ) (G : Type*) [Group G] :
    HasExactGenerators d G =
      (∃ S : Finset G, S.card = d ∧ Subgroup.closure (S : Set G) = ⊤) := by rfl

@[simp, grind =]
theorem hasExactGenerators_iff {d : ℕ} {G : Type*} [Group G] :
    HasExactGenerators d G ↔
      ∃ S : Finset G, S.card = d ∧ Subgroup.closure (S : Set G) = ⊤ := by rfl

/-- Constructor for `HasExactGenerators d G` from an injective family `x : Fin d → G` whose range
generates `G`. -/
theorem hasExactGenerators_of_injective_closure {d : ℕ} {G : Type*} [Group G] {x : Fin d → G}
    (hinj : Function.Injective x) (hgen : Subgroup.closure (Set.range x) = ⊤) :
    HasExactGenerators d G := by
  classical
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · simpa using hgen

/-- The **Restricted van der Waerden Property for Nilprogressions** of nilpotency step `s`,
progression length `k`, and rank `d`: there exist an `s`-step nilpotent group `G` with `d`
generators and a subset `V ⊆ G` avoiding all non-degenerate nilprogressions of step `s`, length
`k + 1`, and rank `d`, such that every finite disjoint partition of `V` contains a non-degenerate
nilprogression of step `s`, length `k`, and rank `d` in one of its classes. -/
def RestrictedNilprogressionVdW (s k d : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G),
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ s ∧ HasExactGenerators d G ∧
      ∃ V : Set G,
        (∀ A : Finset G, (A : Set G) ⊆ V → ¬ IsNondegNilprogression s (k + 1) d G A) ∧
        (∀ P : Finset (Set G), IsFinitePartition V P →
          ∃ C ∈ P, ∃ A : Finset G, (A : Set G) ⊆ C ∧ IsNondegNilprogression s k d G A)

/-- Definitional equality for `RestrictedNilprogressionVdW`. -/
theorem restrictedNilprogressionVdW_def (s k d : ℕ) :
    RestrictedNilprogressionVdW s k d =
      (∃ (G : Type) (_ : Group G),
        Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ s ∧ HasExactGenerators d G ∧
          ∃ V : Set G,
            (∀ A : Finset G, (A : Set G) ⊆ V → ¬ IsNondegNilprogression s (k + 1) d G A) ∧
            (∀ P : Finset (Set G), IsFinitePartition V P →
              ∃ C ∈ P, ∃ A : Finset G, (A : Set G) ⊆ C ∧ IsNondegNilprogression s k d G A)) := by
  rfl

/-- Unfolding equivalence for `RestrictedNilprogressionVdW`. -/
theorem restrictedNilprogressionVdW_iff {s k d : ℕ} :
    RestrictedNilprogressionVdW s k d ↔
      ∃ (G : Type) (_ : Group G),
        Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ s ∧ HasExactGenerators d G ∧
          ∃ V : Set G,
            (∀ A : Finset G, (A : Set G) ⊆ V → ¬ IsNondegNilprogression s (k + 1) d G A) ∧
            (∀ P : Finset (Set G), IsFinitePartition V P →
              ∃ C ∈ P, ∃ A : Finset G, (A : Set G) ⊆ C ∧ IsNondegNilprogression s k d G A) := by
  rfl

end Nilprogressions

/-! ### 5. Small-step obstructions at `s = k = 1` and `s = k = 2` -/

section SmallStepObstructions

/-- Every nilpotent group `G` of nilpotency class at most `1` is commutative (`g * h = h * g` for
all `g, h : G`). -/
theorem evalWord_comm_of_nilpotencyClass_le_one {G : Type*} [Group G]
    (hNil : Group.IsNilpotent G) (hClass : Group.nilpotencyClass G ≤ 1) (g h : G) :
    g * h = h * g := by
  have : Group.IsNilpotent G := hNil
  have htop : Subgroup.upperCentralSeries G 1 = ⊤ :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hClass
  rw [Subgroup.upperCentralSeries_one] at htop
  have hg : g ∈ Subgroup.center G := htop ▸ Subgroup.mem_top g
  exact (Subgroup.mem_center_iff.mp hg h).symm

/-- In any nilpotent group `G` of nilpotency class at most `1`, `evalWord x` is never injective on
`boundedWords d 2` when `2 ≤ d`, witnessed by the commuting two-letter words `[i₀, i₁]` and
`[i₁, i₀]`. -/
theorem not_injOn_evalWord_step_one {G : Type*} [Group G]
    (hNil : Group.IsNilpotent G) (hClass : Group.nilpotencyClass G ≤ 1) {d : ℕ} (hd : 2 ≤ d)
    (x : Fin d → G) :
    ¬ Set.InjOn (evalWord x) (boundedWords d 2) := by
  intro hinj
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hw₁ : [i₀, i₁] ∈ boundedWords d 2 := by
    rw [mem_boundedWords]
    intro i
    by_cases h0 : i₀ = i
    · subst h0
      simp [hne.symm]
    · by_cases h1 : i₁ = i
      · subst h1
        simp [h0]
      · simp [h0, h1]
  have hw₂ : [i₁, i₀] ∈ boundedWords d 2 := by
    rw [mem_boundedWords]
    intro i
    by_cases h0 : i₀ = i
    · subst h0
      simp [hne.symm]
    · by_cases h1 : i₁ = i
      · subst h1
        simp [h0]
      · simp [h0, h1]
  have heval : evalWord x [i₀, i₁] = evalWord x [i₁, i₀] := by
    simpa [evalWord] using evalWord_comm_of_nilpotencyClass_le_one hNil hClass (x i₀) (x i₁)
  exact hne (List.cons.inj (hinj hw₁ hw₂ heval)).1

/-- No group `G` admits a non-degenerate nilprogression of step `1`, length `1`, and rank
`2 ≤ d`. -/
theorem not_isNondegNilprogression_step_one {G : Type*} [Group G] {d : ℕ} (hd : 2 ≤ d)
    (A : Finset G) :
    ¬ IsNondegNilprogression 1 1 d G A := by
  intro hA
  obtain ⟨hNil, hClass, x, _, _, hinj⟩ := isNondegNilprogression_iff_exists_injOn.mp hA
  exact not_injOn_evalWord_step_one hNil hClass hd x hinj

/-- **Disproof of literal step-`1`, length-`1` restricted van der Waerden**: for every rank
`2 ≤ d`, `RestrictedNilprogressionVdW 1 1 d` is false. -/
theorem not_restrictedNilprogressionVdW_one {d : ℕ} (hd : 2 ≤ d) :
    ¬ RestrictedNilprogressionVdW 1 1 d := by
  rintro ⟨G, _, _, _, _, V, _, hPart⟩
  obtain ⟨_, _, A, _, hA⟩ := hPart {V} (isFinitePartition_singleton V)
  exact not_isNondegNilprogression_step_one hd A hA

/-- Every nilpotent group `G` of nilpotency class at most `2` satisfies the identity
`u * (v * (v * u)) = v * (u * (u * v))` for all `u, v : G`, since `⁅u, v⁆` is central and
`u * v = ⁅u, v⁆ * (v * u)` commutes with `v * u`. -/
theorem mul_sq_mul_eq_of_nilpotencyClass_le_two {G : Type*} [Group G]
    (hNil : Group.IsNilpotent G) (hClass : Group.nilpotencyClass G ≤ 2) (u v : G) :
    u * (v * (v * u)) = v * (u * (u * v)) := by
  have : Group.IsNilpotent G := hNil
  have htop : Subgroup.upperCentralSeries G 2 = ⊤ :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hClass
  have hc : ⁅u, v⁆ ∈ Subgroup.center G := by
    rw [← Subgroup.upperCentralSeries_one]
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp (htop ▸ Subgroup.mem_top u) v
  have huv : u * v = ⁅u, v⁆ * (v * u) := by
    simp [commutatorElement_def, mul_assoc]
  have hcomm : (v * u) * ⁅u, v⁆ = ⁅u, v⁆ * (v * u) :=
    Subgroup.mem_center_iff.mp hc (v * u)
  calc
    u * (v * (v * u))
        = (u * v) * (v * u) := by simp [mul_assoc]
    _ = ⁅u, v⁆ * (v * u) * (v * u) := by rw [huv]
    _ = (v * u) * ⁅u, v⁆ * (v * u) := by rw [hcomm]
    _ = (v * u) * (⁅u, v⁆ * (v * u)) := by simp [mul_assoc]
    _ = (v * u) * (u * v) := by rw [← huv]
    _ = v * (u * (u * v)) := by simp [mul_assoc]

/-- In any nilpotent group `G` of nilpotency class at most `2`, `evalWord x` is never injective on
`boundedWords d 3` when `2 ≤ d`, witnessed by the four-letter words `[i₀, i₁, i₁, i₀]` and
`[i₁, i₀, i₀, i₁]`. -/
theorem not_injOn_evalWord_step_two {G : Type*} [Group G]
    (hNil : Group.IsNilpotent G) (hClass : Group.nilpotencyClass G ≤ 2) {d : ℕ} (hd : 2 ≤ d)
    (x : Fin d → G) :
    ¬ Set.InjOn (evalWord x) (boundedWords d 3) := by
  intro hinj
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hw₁ : [i₀, i₁, i₁, i₀] ∈ boundedWords d 3 := by
    rw [mem_boundedWords]
    intro i
    by_cases h0 : i₀ = i
    · subst h0
      simp [hne.symm]
    · by_cases h1 : i₁ = i
      · subst h1
        simp [h0]
      · simp [h0, h1]
  have hw₂ : [i₁, i₀, i₀, i₁] ∈ boundedWords d 3 := by
    rw [mem_boundedWords]
    intro i
    by_cases h0 : i₀ = i
    · subst h0
      simp [hne.symm]
    · by_cases h1 : i₁ = i
      · subst h1
        simp [h0]
      · simp [h0, h1]
  have heval : evalWord x [i₀, i₁, i₁, i₀] = evalWord x [i₁, i₀, i₀, i₁] := by
    simpa [evalWord] using mul_sq_mul_eq_of_nilpotencyClass_le_two hNil hClass (x i₀) (x i₁)
  exact hne (List.cons.inj (hinj hw₁ hw₂ heval)).1

/-- No group `G` admits a non-degenerate nilprogression of step `2`, length `2`, and rank
`2 ≤ d`. -/
theorem not_isNondegNilprogression_step_two {G : Type*} [Group G] {d : ℕ} (hd : 2 ≤ d)
    (A : Finset G) :
    ¬ IsNondegNilprogression 2 2 d G A := by
  intro hA
  obtain ⟨hNil, hClass, x, _, _, hinj⟩ := isNondegNilprogression_iff_exists_injOn.mp hA
  exact not_injOn_evalWord_step_two hNil hClass hd x hinj

/-- **Disproof of literal step-`2`, length-`2` restricted van der Waerden**: for every rank
`2 ≤ d`, `RestrictedNilprogressionVdW 2 2 d` is false. -/
theorem not_restrictedNilprogressionVdW_two {d : ℕ} (hd : 2 ≤ d) :
    ¬ RestrictedNilprogressionVdW 2 2 d := by
  rintro ⟨G, _, _, _, _, V, _, hPart⟩
  obtain ⟨_, _, A, _, hA⟩ := hPart {V} (isFinitePartition_singleton V)
  exact not_isNondegNilprogression_step_two hd A hA

end SmallStepObstructions

end Papers.arxiv_2408_13974
