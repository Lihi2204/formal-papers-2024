module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Monochromatic Polynomial
   sumset structures on $\mathbb{N}$: an ultrafilter proof", arXiv:2404.08724,
   https://arxiv.org/abs/2404.08724. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.RationalPartition
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Compactification.StoneCech

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Stone--Čech Ultrafilter Preliminaries for Sumset Structures on $\mathbb{N}$

Formalizes the filter, ultrafilter, Stone--Čech topology, continuous extension, and semigroup
addition preliminaries of Section 1.1 (`main.tex`) on canonical
`Mathlib` (`Ultrafilter`, `Filter.cofinite`, `Ultrafilter.map`, `Ultrafilter.extend`) and
`PaperLib` (`Ultrafilter.ultraAdd`) carriers.

## Main declarations

- `Papers.arxiv_2404_08724.posNat`, `Papers.arxiv_2404_08724.natSet`: canonical subsets of
  positive integers $\{1, 2, \dots\}$ and nonnegative integers $\{0, 1, 2, \dots\}$ inside `ℤ`.
- `Papers.arxiv_2404_08724.IsNonprincipal`,
  `Papers.arxiv_2404_08724.isNonprincipal_iff_forall_notMem_finite`,
  `Papers.arxiv_2404_08724.isNonprincipal_iff_forall_ne_pure`,
  `Papers.arxiv_2404_08724.exists_nonprincipal_mem_of_infinite`: nonprincipal ultrafilters and
  existence extending any infinite subset.
- `Papers.arxiv_2404_08724.exists_mem_of_subset_iUnion_finite`,
  `Papers.arxiv_2404_08724.exists_mem_of_eq_iUnion_finite`,
  `Papers.arxiv_2404_08724.exists_color_mem_of_coloring`: finite partition and finite coloring
  properties of ultrafilters.
- `Papers.arxiv_2404_08724.continuous_ultrafilterMap`,
  `Papers.arxiv_2404_08724.ultrafilterMap_eq_extend_pure`,
  `Papers.arxiv_2404_08724.posNat_mem_ultraAdd`,
  `Papers.arxiv_2404_08724.natSet_mem_ultraAdd`: Stone--Čech continuous extension of maps
  between discrete spaces and subsemigroup closure under `Ultrafilter.ultraAdd`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.08724`, submitted
2024-04-12), Section 1.1 (`Preliminaries`, lines 94--112).

## Formalization Notes

None in Section 1.1.
-/

public section

namespace Papers.arxiv_2404_08724

open Filter Set

section IntegerSubsets

/-- The positive integers $\{1, 2, 3, \dots\}$ viewed as a subset of `ℤ`. -/
@[expose] def posNat : Set ℤ := Set.Ici (1 : ℤ)

/-- Definitional unfolding of `posNat`. -/
lemma posNat_def : posNat = Set.Ici (1 : ℤ) := rfl

/-- Membership characterization for `posNat`. -/
@[simp, grind =]
lemma mem_posNat_iff {z : ℤ} : z ∈ posNat ↔ 0 < z := by
  simp only [posNat_def, Set.mem_Ici]
  omega

/-- `posNat` equals the image of `ℕ+` under the canonical inclusion into `ℤ`. -/
lemma posNat_eq_range_pnatCast : posNat = Set.range (fun n : ℕ+ ↦ (n : ℤ)) := by
  ext z
  rw [mem_posNat_iff, Set.mem_range]
  constructor
  · intro hz
    refine ⟨⟨z.toNat, by omega⟩, ?_⟩
    change ((z.toNat : ℕ) : ℤ) = z
    omega
  · rintro ⟨n, rfl⟩
    exact_mod_cast n.pos

/-- `posNat` is infinite. -/
theorem infinite_posNat : posNat.Infinite := by
  have hinj : Function.Injective (fun n : ℕ+ ↦ (n : ℤ)) := fun a b hab ↦
    PNat.coe_injective (Int.ofNat.inj hab)
  rw [posNat_eq_range_pnatCast]
  exact Set.infinite_range_of_injective hinj

/-- The nonnegative integers $\{0, 1, 2, \dots\}$ viewed as a subset of `ℤ`. -/
@[expose] def natSet : Set ℤ := Set.Ici (0 : ℤ)

/-- Definitional unfolding of `natSet`. -/
lemma natSet_def : natSet = Set.Ici (0 : ℤ) := rfl

/-- Membership characterization for `natSet`. -/
@[simp, grind =]
lemma mem_natSet_iff {z : ℤ} : z ∈ natSet ↔ 0 ≤ z := Iff.rfl

/-- `natSet` equals the image of `ℕ` under `Int.ofNat`. -/
lemma natSet_eq_range_natCast : natSet = Set.range (fun n : ℕ ↦ (n : ℤ)) := by
  ext z
  rw [mem_natSet_iff, Set.mem_range]
  exact ⟨fun hz ↦ ⟨z.toNat, by omega⟩, fun ⟨n, hn⟩ ↦ hn ▸ Int.natCast_nonneg n⟩

/-- `natSet` is infinite. -/
theorem infinite_natSet : natSet.Infinite := by
  rw [natSet_eq_range_natCast]
  exact Set.infinite_range_of_injective Nat.cast_injective

/-- Every positive integer is a nonnegative integer. -/
lemma posNat_subset_natSet : posNat ⊆ natSet := fun _ hz ↦ by
  rw [mem_posNat_iff] at hz
  rw [mem_natSet_iff]
  omega

end IntegerSubsets

section NonprincipalUltrafilters

variable {α : Type*}

/-- An ultrafilter `p : Ultrafilter α` is *nonprincipal* if it refines `Filter.cofinite`,
equivalently contains no finite sets. -/
@[expose] def IsNonprincipal (p : Ultrafilter α) : Prop :=
  (p : Filter α) ≤ Filter.cofinite

/-- Definitional unfolding of `IsNonprincipal`. -/
lemma isNonprincipal_def (p : Ultrafilter α) :
    IsNonprincipal p = ((p : Filter α) ≤ Filter.cofinite) := rfl

/-- Characterization of `IsNonprincipal`. -/
@[simp, grind =]
lemma isNonprincipal_iff {p : Ultrafilter α} :
    IsNonprincipal p ↔ (p : Filter α) ≤ Filter.cofinite := Iff.rfl

/-- A nonprincipal ultrafilter contains no finite set. -/
theorem IsNonprincipal.notMem_of_finite {p : Ultrafilter α} (hp : IsNonprincipal p)
    {s : Set α} (hs : s.Finite) : s ∉ p := fun hsp ↦
  Filter.compl_notMem hsp (hp hs.compl_mem_cofinite)

/-- The complement of any finite set belongs to every nonprincipal ultrafilter. -/
theorem IsNonprincipal.compl_mem_of_finite {p : Ultrafilter α} (hp : IsNonprincipal p)
    {s : Set α} (hs : s.Finite) : sᶜ ∈ p :=
  hp hs.compl_mem_cofinite

/-- An ultrafilter is nonprincipal if and only if it contains no finite sets. -/
theorem isNonprincipal_iff_forall_notMem_finite {p : Ultrafilter α} :
    IsNonprincipal p ↔ ∀ s : Set α, s.Finite → s ∉ p := by
  refine ⟨fun hp _ hs ↦ hp.notMem_of_finite hs, fun h s hs ↦ ?_⟩
  rw [← compl_compl s]
  exact Ultrafilter.compl_mem_iff_notMem.mpr (h sᶜ hs)

/-- An ultrafilter is nonprincipal if and only if it is not equal to any principal ultrafilter
`pure a`. -/
theorem isNonprincipal_iff_forall_ne_pure {p : Ultrafilter α} :
    IsNonprincipal p ↔ ∀ a : α, p ≠ pure a := by
  constructor
  · intro hp a ha
    have hmem : ({a} : Set α) ∈ p := by
      rw [ha]
      exact Ultrafilter.mem_pure.mpr rfl
    exact hp.notMem_of_finite (Set.finite_singleton a) hmem
  · intro hp
    rcases Ultrafilter.le_cofinite_or_eq_pure p with h | ⟨a, ha⟩
    · exact h
    · exact False.elim (hp a ha)

/-- A nonprincipal ultrafilter contains no singleton. -/
lemma IsNonprincipal.singleton_notMem {p : Ultrafilter α} (hp : IsNonprincipal p) (a : α) :
    ({a} : Set α) ∉ p :=
  hp.notMem_of_finite (Set.finite_singleton a)

/-- Every infinite subset `S : Set α` belongs to at least one nonprincipal ultrafilter on `α`. -/
theorem exists_nonprincipal_mem_of_infinite {S : Set α} (hS : S.Infinite) :
    ∃ p : Ultrafilter α, IsNonprincipal p ∧ S ∈ p := by
  let F : Filter α := Filter.cofinite ⊓ Filter.principal S
  have hne : F.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    rw [Filter.mem_cofinite] at hU
    have hdiff : (S \ Uᶜ).Infinite := hS.sdiff hU
    obtain ⟨x, hxS, hxU⟩ := hdiff.nonempty
    exact ⟨x, by simpa using hxU, hxS⟩
  refine ⟨Ultrafilter.of F, ?_, ?_⟩
  · exact (Ultrafilter.of_le F).trans inf_le_left
  · exact (Ultrafilter.of_le F).trans inf_le_right (Filter.mem_principal_self S)

end NonprincipalUltrafilters

section PartitionProperty

variable {α κ : Type*}

/-- If `S ∈ p` is covered by a finite family of sets `A i` (`[Finite κ]`), then some `S ∩ A i`
belongs to `p`. -/
theorem exists_mem_of_subset_iUnion_finite [Finite κ] {p : Ultrafilter α} {S : Set α}
    (hS : S ∈ p) {A : κ → Set α} (hcov : S ⊆ ⋃ i : κ, A i) :
    ∃ i : κ, S ∩ A i ∈ p := by
  have hunion : (⋃ i : κ, S ∩ A i) ∈ p := by
    refine Filter.mem_of_superset hS fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  have hfin : (Set.univ : Set κ).Finite := Set.finite_univ
  have hbi : (⋃ i ∈ (Set.univ : Set κ), S ∩ A i) ∈ p := by simpa using hunion
  obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff hfin).mp hbi
  exact ⟨i, hi⟩

/-- If `S ∈ p` is partitioned into finitely many subsets `A i`, then some part `A i` belongs to
`p`. -/
theorem exists_mem_of_eq_iUnion_finite [Finite κ] {p : Ultrafilter α} {S : Set α}
    (hS : S ∈ p) {A : κ → Set α} (hpart : S = ⋃ i : κ, A i) :
    ∃ i : κ, A i ∈ p := by
  obtain ⟨i, hi⟩ := exists_mem_of_subset_iUnion_finite hS (hpart.subset)
  exact ⟨i, Filter.mem_of_superset hi Set.inter_subset_right⟩

/-- For any finite coloring `c : α → κ` and any `S ∈ p`, there is a color `col : κ` whose
intersection with `S` lies in `p`. -/
theorem exists_color_mem_of_coloring [Finite κ] {p : Ultrafilter α} {S : Set α}
    (hS : S ∈ p) (c : α → κ) :
    ∃ col : κ, S ∩ {x : α | c x = col} ∈ p :=
  exists_mem_of_subset_iUnion_finite hS fun x _ ↦ Set.mem_iUnion.mpr ⟨c x, rfl⟩

end PartitionProperty

section StoneCechExtension

/-- The pushforward `Ultrafilter.map f : Ultrafilter α → Ultrafilter β` is continuous for the
Stone--Čech topology on ultrafilters. -/
theorem continuous_ultrafilterMap {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f : Ultrafilter α → Ultrafilter β) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨s, rfl⟩
  have hpre : (Ultrafilter.map f) ⁻¹' {u : Ultrafilter β | s ∈ u} =
      {p : Ultrafilter α | f ⁻¹' s ∈ p} := by
    ext p
    simp [Ultrafilter.mem_map]
  rw [hpre]
  exact ultrafilter_isOpen_basic (f ⁻¹' s)

/-- On the Stone--Čech space `Ultrafilter α` (viewed as the compactification of discrete `α`),
`Ultrafilter.map f` coincides with the universal Stone--Čech extension
`Ultrafilter.extend (pure ∘ f)`. -/
theorem ultrafilterMap_eq_extend_pure {α β : Type*} (f : α → β) :
    (Ultrafilter.map f : Ultrafilter α → Ultrafilter β) = Ultrafilter.extend (pure ∘ f) := by
  refine denseRange_pure.equalizer (continuous_ultrafilterMap f)
    (continuous_ultrafilter_extend (pure ∘ f)) ?_
  ext p
  simp [Ultrafilter.map_pure]

/-- `posNat` is closed under `Ultrafilter.ultraAdd`: if `posNat ∈ p` and `posNat ∈ q`, then
`posNat ∈ Ultrafilter.ultraAdd p q`. -/
theorem posNat_mem_ultraAdd {p q : Ultrafilter ℤ} (hp : posNat ∈ p) (hq : posNat ∈ q) :
    posNat ∈ Ultrafilter.ultraAdd p q := by
  rw [Ultrafilter.mem_ultraAdd]
  refine Filter.mem_of_superset hp fun x hx ↦ ?_
  refine Filter.mem_of_superset hq fun y hy ↦ ?_
  change x + y ∈ posNat
  rw [mem_posNat_iff] at hx hy ⊢
  omega

/-- `natSet` is closed under `Ultrafilter.ultraAdd`: if `natSet ∈ p` and `natSet ∈ q`, then
`natSet ∈ Ultrafilter.ultraAdd p q`. -/
theorem natSet_mem_ultraAdd {p q : Ultrafilter ℤ} (hp : natSet ∈ p) (hq : natSet ∈ q) :
    natSet ∈ Ultrafilter.ultraAdd p q := by
  rw [Ultrafilter.mem_ultraAdd]
  refine Filter.mem_of_superset hp fun x hx ↦ ?_
  refine Filter.mem_of_superset hq fun y hy ↦ ?_
  change x + y ∈ natSet
  rw [mem_natSet_iff] at hx hy ⊢
  omega

end StoneCechExtension

end Papers.arxiv_2404_08724
