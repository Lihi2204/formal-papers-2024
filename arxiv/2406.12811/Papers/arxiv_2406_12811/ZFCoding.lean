module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Bowler, Attila Joó,
   "Circuit-partition of infinite matroids", arXiv:2406.12811, https://arxiv.org/abs/2406.12811v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Bowler and Attila Joó,
"Circuit-partition of infinite matroids", arXiv:2406.12811v2 (2025-09-16),
https://arxiv.org/abs/2406.12811v2. Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2406_12811/README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
public import Mathlib.Combinatorics.Matroid.Minor.Delete

/-!
# ZFC Coding of Matroids and Signed Subsets in `H_ Θ`

This module constructs a universe-exact ZFC encoding and decoding bridge between a ground set
`E : Set α` (`α : Type u`), set families on `E`, matroids `M : Matroid α`, and signed subsets
`(pos, neg)` on the one hand, and elements of the hereditary cardinality set
`H_ Θ = ZFSet.hereditarilyLt Θ` (`Θ : Cardinal.{u}`) on the other.

Fixing a bijection `equiv : E ≃ {ξ : Ordinal.{u} // ξ < (#E).ord}` identifies `E` with the von
Neumann ordinal `(#E).ord.toZFSet : ZFSet.{u}`. Subsets of `E`, families of subsets of `E`,
matroids represented as pairs `(E, 𝒞)` of ground set and circuit family, and signed subsets
represented as ZFC functions `{⟨e, tag⟩}` with distinct ordinal sign tags `posTag = 1` and
`negTag = 0` all land in `H_ Θ` whenever `Θ` is an infinite cardinal strictly above `2 ^ #E`.
In particular, `Θ = Order.succ (max (Cardinal.aleph 1) (max lam (2 ^ #E)))` is a regular
uncountable cardinal strictly above any prescribed cardinal `lam` containing all encoded data
inside `H_ Θ`.

## Main declarations

* `GroundZFCoding`, `defaultGroundZFCoding`, `instNonemptyGroundZFCoding`: ordinal indexings of a
  ground set `E : Set α` below `(#E).ord`.
* `GroundZFCoding.groundZF`, `GroundZFCoding.elemZF`, `GroundZFCoding.elemZFEquiv`: the von Neumann
  ordinal `(#E).ord.toZFSet` and its canonical bijection with `E`.
* `GroundZFCoding.encodeSet`, `GroundZFCoding.decodeSet`: round-trip encoding and decoding of
  subsets of `E`, preserving Boolean operations, inclusion, disjointness, nonemptiness, finiteness,
  countability, `Set.ncard`, and `Cardinal.mk`.
* `GroundZFCoding.encodeFamily`, `GroundZFCoding.decodeFamily`, `GroundZFCoding.encodeMatroid`:
  encoding and decoding of set families (preserving `⋃₀`, pairwise disjointness, and cardinality)
  and matroids `(E, 𝒞)`.
* `GroundZFCoding.encodeFamily_circuits_restrict`, `GroundZFCoding.encodeFamily_circuits_delete`:
  exact ZFC separation formulas for the circuits of restrictions `M ↾ c.decodeSet Z` and deletions
  `M ＼ c.decodeSet Z`.
* `regularCodingBound`, `exists_regular_hereditarilyLt_bound`,
  `exists_regular_hereditarilyLt_bound_matroid`: regular uncountable cardinal bounds `Θ` putting
  ground sets, subsets, set families, and matroids into `H_ Θ`.
* `posTag`, `negTag`, `GroundZFCoding.encodeSignedPair`, `GroundZFCoding.decodeSignedPos`,
  `GroundZFCoding.decodeSignedNeg`, `GroundZFCoding.encodeSignedFamily`,
  `GroundZFCoding.decodeSignedFamily`: ZFC function coding of signed subsets `(pos, neg)` and
  families of signed subsets, with round-trip, single-valuedness, restriction/deletion,
  positive-extension domain, and `H_ Θ` membership theorems.

## Source correspondence

* `subs: set theory` (`GroundZFCoding`, `posTag`, `negTag`, `GroundZFCoding.encodeSignedPair`,
  `GroundZFCoding.encodeSignedPair_isFunc`)
* `subs: matroid` (`GroundZFCoding.encodeMatroid`, `GroundZFCoding.encodeFamily_circuits_restrict`,
  `GroundZFCoding.encodeFamily_circuits_delete`)
* `subs: oriented matroids` (`GroundZFCoding.encodeSignedPair`, `GroundZFCoding.decodeSignedPos`,
  `GroundZFCoding.decodeSignedNeg`, `GroundZFCoding.posDomain_encodeSignedPair`,
  `GroundZFCoding.decodeSignedNeg_eq_empty_of_forall_posTag`)
* `thm: fme match`, `thm: finitary matroid Lavio`, `thm: poscirc partition` (`regularCodingBound`,
  `exists_regular_hereditarilyLt_bound`, `exists_regular_hereditarilyLt_bound_matroid`,
  `GroundZFCoding.encodeSignedFamily_mem_hereditarilyLt`)

## Formalization Notes

None.
-/

public section

universe u

open Matroid
open scoped Cardinal ZFSet

namespace Papers.arxiv_2406_12811

/-! ### Ground-set ordinal indexing -/

section GroundCoding

variable {α : Type u}

/-- An ordinal indexing of a ground set `E : Set α` by the ordinals strictly below `(#E).ord`,
enabling a universe-exact ZFC encoding of subsets, families, matroids, and signed subsets on `E`.
-/
@[ext]
structure GroundZFCoding (E : Set α) where
  /-- Bijection identifying elements of `E` with ordinals below `(#E).ord`. -/
  equiv : E ≃ {ξ : Ordinal.{u} // ξ < (#E).ord}

/-- Canonical choice of an ordinal indexing `GroundZFCoding E` for any ground set `E : Set α`. -/
noncomputable def defaultGroundZFCoding (E : Set α) : GroundZFCoding E where
  equiv :=
    (Classical.choice (Cardinal.eq.1 (Cardinal.mk_ord_toType (#E)).symm)).trans
      Ordinal.ToType.mk.symm.toEquiv

/-- Every ground set `E : Set α` admits a `GroundZFCoding`. -/
noncomputable instance instNonemptyGroundZFCoding (E : Set α) : Nonempty (GroundZFCoding E) :=
  ⟨defaultGroundZFCoding E⟩

namespace GroundZFCoding

variable {E : Set α}

/-- The encoded ZFC ground set `(#E).ord.toZFSet : ZFSet.{u}`. -/
noncomputable def groundZF (_ : GroundZFCoding E) : ZFSet.{u} := (#E).ord.toZFSet

/-- Unfolding equation for `GroundZFCoding.groundZF`. -/
theorem groundZF_def (c : GroundZFCoding E) : c.groundZF = (#E).ord.toZFSet := by rfl

@[simp]
theorem card_groundZF (c : GroundZFCoding E) : c.groundZF.card = #E := by
  rw [groundZF_def, Ordinal.card_toZFSet, Cardinal.card_ord]

/-- The encoded ZFC ground set is a von Neumann ordinal. -/
theorem isOrdinal_groundZF (c : GroundZFCoding E) : c.groundZF.IsOrdinal :=
  ZFSet.isOrdinal_toZFSet (#E).ord

@[simp]
theorem transitiveClosure_groundZF (c : GroundZFCoding E) :
    c.groundZF.transitiveClosure = c.groundZF :=
  ZFSet.transitiveClosure_toZFSet (#E).ord

/-- The ZFC code `(c.equiv e).1.toZFSet` of an element `e : E`. -/
noncomputable def elemZF (c : GroundZFCoding E) (e : E) : ZFSet.{u} := (c.equiv e).1.toZFSet

/-- Unfolding equation for `GroundZFCoding.elemZF`. -/
theorem elemZF_def (c : GroundZFCoding E) (e : E) : c.elemZF e = (c.equiv e).1.toZFSet := by rfl

/-- Element coding `c.elemZF` is injective. -/
theorem elemZF_injective (c : GroundZFCoding E) : Function.Injective c.elemZF :=
  (Ordinal.toZFSet_injective.comp Subtype.val_injective).comp c.equiv.injective

@[simp, grind =]
theorem elemZF_inj (c : GroundZFCoding E) {e₁ e₂ : E} : c.elemZF e₁ = c.elemZF e₂ ↔ e₁ = e₂ :=
  c.elemZF_injective.eq_iff

@[simp]
theorem elemZF_mem_groundZF (c : GroundZFCoding E) (e : E) : c.elemZF e ∈ c.groundZF :=
  Ordinal.toZFSet_mem_toZFSet_iff.2 (c.equiv e).2

/-- Membership in `c.groundZF` expressed directly via `c.equiv`. -/
theorem mem_groundZF_iff_exists_equiv (c : GroundZFCoding E) {z : ZFSet.{u}} :
    z ∈ c.groundZF ↔ ∃ e : E, (c.equiv e).1.toZFSet = z := by
  rw [groundZF_def, Ordinal.mem_toZFSet_iff]
  exact ⟨fun ⟨ξ, hξ, hξz⟩ ↦ ⟨c.equiv.symm ⟨ξ, hξ⟩, by simpa using hξz⟩,
    fun ⟨e, he⟩ ↦ ⟨(c.equiv e).1, (c.equiv e).2, he⟩⟩

/-- Membership in `c.groundZF` characterized as being the code `c.elemZF e` of some `e : E`. -/
theorem mem_groundZF_iff (c : GroundZFCoding E) {z : ZFSet.{u}} :
    z ∈ c.groundZF ↔ ∃ e : E, c.elemZF e = z :=
  c.mem_groundZF_iff_exists_equiv

/-- The canonical bijection `E ≃ c.groundZF` induced by `c.elemZF`. -/
noncomputable def elemZFEquiv (c : GroundZFCoding E) : E ≃ c.groundZF where
  toFun e := ⟨c.elemZF e, c.elemZF_mem_groundZF e⟩
  invFun z := c.equiv.symm ⟨z.1.rank, by
    have hz : z.1 ∈ (#E).ord.toZFSet := by rw [← c.groundZF_def]; exact z.2
    obtain ⟨ξ, hξ, hξz⟩ := Ordinal.mem_toZFSet_iff.1 hz
    simpa [← hξz] using hξ⟩
  left_inv e := by apply c.equiv.injective; ext; simp [elemZF_def]
  right_inv z := by
    apply Subtype.ext
    have hz : z.1 ∈ (#E).ord.toZFSet := by rw [← c.groundZF_def]; exact z.2
    obtain ⟨ξ, _, hξz⟩ := Ordinal.mem_toZFSet_iff.1 hz
    change (c.equiv (c.equiv.symm ⟨z.1.rank, _⟩)).1.toZFSet = z.1
    rw [Equiv.apply_symm_apply]
    simp [← hξz]

@[simp]
theorem elemZFEquiv_apply_coe (c : GroundZFCoding E) (e : E) :
    (c.elemZFEquiv e : ZFSet.{u}) = c.elemZF e := by rfl

@[simp]
theorem elemZF_elemZFEquiv_symm (c : GroundZFCoding E) (z : c.groundZF) :
    c.elemZF (c.elemZFEquiv.symm z) = z.1 :=
  congrArg Subtype.val (c.elemZFEquiv.apply_symm_apply z)

@[simp]
theorem elemZFEquiv_symm_elemZF (c : GroundZFCoding E) (e : E)
    {h : c.elemZF e ∈ c.groundZF} : c.elemZFEquiv.symm ⟨c.elemZF e, h⟩ = e :=
  c.elemZFEquiv.symm_apply_eq.2 (Subtype.ext (c.elemZFEquiv_apply_coe e).symm)

/-! ### Encoding and decoding subsets of `E` -/

/-- The ZFC subset of `c.groundZF` encoding `S ∩ E`. -/
noncomputable def encodeSet (c : GroundZFCoding E) (S : Set α) : ZFSet.{u} :=
  c.groundZF.sep (fun z ↦ ∃ e : E, (e : α) ∈ S ∧ c.elemZF e = z)

/-- Unfolding equation for `GroundZFCoding.encodeSet`. -/
theorem encodeSet_def (c : GroundZFCoding E) (S : Set α) :
    c.encodeSet S = c.groundZF.sep (fun z ↦ ∃ e : E, (e : α) ∈ S ∧ c.elemZF e = z) := by rfl

/-- The subset of `E` decoded from a ZFC set `Z`. -/
def decodeSet (c : GroundZFCoding E) (Z : ZFSet.{u}) : Set α :=
  {a : α | ∃ ha : a ∈ E, c.elemZF ⟨a, ha⟩ ∈ Z}

/-- Unfolding equation for `GroundZFCoding.decodeSet`. -/
theorem decodeSet_def (c : GroundZFCoding E) (Z : ZFSet.{u}) :
    c.decodeSet Z = {a : α | ∃ ha : a ∈ E, c.elemZF ⟨a, ha⟩ ∈ Z} := by rfl

@[simp, grind =]
theorem mem_encodeSet_iff (c : GroundZFCoding E) {S : Set α} {z : ZFSet.{u}} :
    z ∈ c.encodeSet S ↔ ∃ e : E, (e : α) ∈ S ∧ c.elemZF e = z := by
  rw [encodeSet_def, ZFSet.mem_sep]
  exact ⟨And.right, fun ⟨e, heS, hez⟩ ↦ ⟨hez ▸ c.elemZF_mem_groundZF e, e, heS, hez⟩⟩

theorem elemZF_mem_encodeSet_iff (c : GroundZFCoding E) {S : Set α} {e : E} :
    c.elemZF e ∈ c.encodeSet S ↔ (e : α) ∈ S := by simp

/-- Every encoded set `c.encodeSet S` is a subset of `c.groundZF`. -/
theorem encodeSet_subset_groundZF (c : GroundZFCoding E) (S : Set α) :
    c.encodeSet S ⊆ c.groundZF := by rw [encodeSet_def]; exact ZFSet.sep_subset

@[simp, grind =]
theorem mem_decodeSet_iff (c : GroundZFCoding E) {Z : ZFSet.{u}} {a : α} :
    a ∈ c.decodeSet Z ↔ ∃ ha : a ∈ E, c.elemZF ⟨a, ha⟩ ∈ Z := by rfl

/-- Every decoded set `c.decodeSet Z` is a subset of `E`. -/
theorem decodeSet_subset (c : GroundZFCoding E) (Z : ZFSet.{u}) : c.decodeSet Z ⊆ E :=
  fun _ ha ↦ (c.mem_decodeSet_iff.1 ha).1

theorem mem_decodeSet_of_mem (c : GroundZFCoding E) {Z : ZFSet.{u}} {e : E} :
    (e : α) ∈ c.decodeSet Z ↔ c.elemZF e ∈ Z := by
  rw [mem_decodeSet_iff]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨e.2, h⟩⟩

@[simp, grind =]
theorem decodeSet_encodeSet (c : GroundZFCoding E) (S : Set α) :
    c.decodeSet (c.encodeSet S) = S ∩ E := by
  ext a; simp only [mem_decodeSet_iff, mem_encodeSet_iff, elemZF_inj, Set.mem_inter_iff]
  exact ⟨fun ⟨ha, e, heS, he⟩ ↦ ⟨by simpa [he] using heS, ha⟩,
    fun ⟨haS, haE⟩ ↦ ⟨haE, ⟨a, haE⟩, haS, rfl⟩⟩

/-- Round-trip decoding recovers `S` whenever `S ⊆ E`. -/
theorem decodeSet_encodeSet_of_subset (c : GroundZFCoding E) {S : Set α} (hS : S ⊆ E) :
    c.decodeSet (c.encodeSet S) = S := by rw [decodeSet_encodeSet, Set.inter_eq_left.2 hS]

@[simp, grind =]
theorem encodeSet_decodeSet (c : GroundZFCoding E) (Z : ZFSet.{u}) :
    c.encodeSet (c.decodeSet Z) = Z ∩ c.groundZF := by
  ext z; simp only [mem_encodeSet_iff, mem_decodeSet_iff, ZFSet.mem_inter]
  refine ⟨fun ⟨e, ⟨_, heZ⟩, hez⟩ ↦ ⟨hez ▸ heZ, hez ▸ c.elemZF_mem_groundZF e⟩,
    fun ⟨hzZ, hzg⟩ ↦ ?_⟩
  obtain ⟨e, rfl⟩ := c.mem_groundZF_iff.1 hzg
  exact ⟨e, ⟨e.2, hzZ⟩, rfl⟩

/-- Round-trip encoding recovers `Z` whenever `Z ⊆ c.groundZF`. -/
theorem encodeSet_decodeSet_of_subset (c : GroundZFCoding E) {Z : ZFSet.{u}}
    (hZ : Z ⊆ c.groundZF) : c.encodeSet (c.decodeSet Z) = Z := by
  rw [encodeSet_decodeSet, ZFSet.inter_eq_left_of_subset hZ]

theorem encodeSet_eq_encodeSet_iff_of_subset (c : GroundZFCoding E) {S T : Set α}
    (hS : S ⊆ E) (hT : T ⊆ E) : c.encodeSet S = c.encodeSet T ↔ S = T := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [← c.decodeSet_encodeSet_of_subset hS, ← c.decodeSet_encodeSet_of_subset hT, h]

theorem decodeSet_eq_decodeSet_iff (c : GroundZFCoding E) {Z₁ Z₂ : ZFSet.{u}} :
    c.decodeSet Z₁ = c.decodeSet Z₂ ↔ Z₁ ∩ c.groundZF = Z₂ ∩ c.groundZF := by
  refine ⟨fun h ↦ by rw [← c.encodeSet_decodeSet Z₁, ← c.encodeSet_decodeSet Z₂, h], fun h ↦ ?_⟩
  ext a; simp only [mem_decodeSet_iff]
  refine exists_congr fun ha ↦ ?_
  have h1 : c.elemZF ⟨a, ha⟩ ∈ Z₁ ↔ c.elemZF ⟨a, ha⟩ ∈ Z₁ ∩ c.groundZF := by
    simp [c.elemZF_mem_groundZF]
  have h2 : c.elemZF ⟨a, ha⟩ ∈ Z₂ ↔ c.elemZF ⟨a, ha⟩ ∈ Z₂ ∩ c.groundZF := by
    simp [c.elemZF_mem_groundZF]
  rw [h1, h2, h]

theorem decodeSet_eq_decodeSet_iff_of_subset (c : GroundZFCoding E) {Z₁ Z₂ : ZFSet.{u}}
    (h₁ : Z₁ ⊆ c.groundZF) (h₂ : Z₂ ⊆ c.groundZF) :
    c.decodeSet Z₁ = c.decodeSet Z₂ ↔ Z₁ = Z₂ := by
  rw [c.decodeSet_eq_decodeSet_iff, ZFSet.inter_eq_left_of_subset h₁,
    ZFSet.inter_eq_left_of_subset h₂]

/-! ### Boolean and order preservation for `encodeSet` and `decodeSet` -/

@[simp, grind =]
theorem encodeSet_empty (c : GroundZFCoding E) : c.encodeSet ∅ = ∅ := by ext z; simp

theorem encodeSet_insert_of_mem (c : GroundZFCoding E) {a : α} (ha : a ∈ E) (S : Set α) :
    c.encodeSet (insert a S) = insert (c.elemZF ⟨a, ha⟩) (c.encodeSet S) := by
  ext z; simp only [mem_encodeSet_iff, Set.mem_insert_iff, ZFSet.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, hea | heS, rfl⟩
    · exact Or.inl (by congr; exact Subtype.ext hea)
    · exact Or.inr ⟨e, heS, rfl⟩
  · rintro (rfl | ⟨e, heS, rfl⟩)
    · exact ⟨⟨a, ha⟩, Or.inl rfl, rfl⟩
    · exact ⟨e, Or.inr heS, rfl⟩

theorem encodeSet_insert_of_notMem (c : GroundZFCoding E) {a : α} (ha : a ∉ E) (S : Set α) :
    c.encodeSet (insert a S) = c.encodeSet S := by
  ext z; simp only [mem_encodeSet_iff, Set.mem_insert_iff]
  exact ⟨fun ⟨e, h, hz⟩ ↦ ⟨e, h.resolve_left fun hea ↦ ha (hea ▸ e.2), hz⟩,
    fun ⟨e, heS, hz⟩ ↦ ⟨e, Or.inr heS, hz⟩⟩

@[simp, grind =]
theorem encodeSet_union (c : GroundZFCoding E) (S T : Set α) :
    c.encodeSet (S ∪ T) = c.encodeSet S ∪ c.encodeSet T := by
  ext z; simp only [mem_encodeSet_iff, Set.mem_union, ZFSet.mem_union]
  exact ⟨fun ⟨e, h, hz⟩ ↦ h.imp (fun hS ↦ ⟨e, hS, hz⟩) (fun hT ↦ ⟨e, hT, hz⟩),
    fun h ↦ h.elim (fun ⟨e, hS, hz⟩ ↦ ⟨e, Or.inl hS, hz⟩) (fun ⟨e, hT, hz⟩ ↦ ⟨e, Or.inr hT, hz⟩)⟩

@[simp, grind =]
theorem encodeSet_inter (c : GroundZFCoding E) (S T : Set α) :
    c.encodeSet (S ∩ T) = c.encodeSet S ∩ c.encodeSet T := by
  ext z; simp only [mem_encodeSet_iff, Set.mem_inter_iff, ZFSet.mem_inter]
  refine ⟨fun ⟨e, ⟨hS, hT⟩, hz⟩ ↦ ⟨⟨e, hS, hz⟩, ⟨e, hT, hz⟩⟩, ?_⟩
  rintro ⟨⟨e₁, hS, rfl⟩, ⟨e₂, hT, he⟩⟩
  exact ⟨e₁, ⟨hS, c.elemZF_inj.1 he ▸ hT⟩, rfl⟩

@[simp, grind =]
theorem encodeSet_sdiff (c : GroundZFCoding E) (S T : Set α) :
    c.encodeSet (S \ T) = c.encodeSet S \ c.encodeSet T := by
  ext z; simp only [mem_encodeSet_iff, Set.mem_sdiff, ZFSet.mem_sdiff]
  refine ⟨?_, fun ⟨⟨e, hS, hz⟩, hnot⟩ ↦ ⟨e, ⟨hS, fun hT ↦ hnot ⟨e, hT, hz⟩⟩, hz⟩⟩
  rintro ⟨e, ⟨hS, hT⟩, rfl⟩
  exact ⟨⟨e, hS, rfl⟩, fun ⟨e', hT', he⟩ ↦ hT (c.elemZF_inj.1 he ▸ hT')⟩

@[gcongr]
theorem encodeSet_mono (c : GroundZFCoding E) {S T : Set α} (h : S ⊆ T) :
    c.encodeSet S ⊆ c.encodeSet T := fun _ hz ↦
  let ⟨e, heS, hez⟩ := c.mem_encodeSet_iff.1 hz; c.mem_encodeSet_iff.2 ⟨e, h heS, hez⟩

theorem encodeSet_subset_encodeSet_iff (c : GroundZFCoding E) {S T : Set α} :
    c.encodeSet S ⊆ c.encodeSet T ↔ S ∩ E ⊆ T ∩ E := by
  refine ⟨fun h a ⟨haS, haE⟩ ↦ ⟨(c.elemZF_mem_encodeSet_iff (e := ⟨a, haE⟩)).1
    (h ((c.elemZF_mem_encodeSet_iff (e := ⟨a, haE⟩)).2 haS)), haE⟩, fun h z hz ↦ ?_⟩
  obtain ⟨e, heS, rfl⟩ := c.mem_encodeSet_iff.1 hz
  exact c.elemZF_mem_encodeSet_iff.2 (h ⟨heS, e.2⟩).1

theorem encodeSet_subset_encodeSet_iff_of_subset (c : GroundZFCoding E) {S T : Set α}
    (hS : S ⊆ E) (hT : T ⊆ E) : c.encodeSet S ⊆ c.encodeSet T ↔ S ⊆ T := by
  rw [c.encodeSet_subset_encodeSet_iff, Set.inter_eq_left.2 hS, Set.inter_eq_left.2 hT]

theorem encodeSet_subset_iff (c : GroundZFCoding E) {S : Set α} {Z : ZFSet.{u}} :
    c.encodeSet S ⊆ Z ↔ S ∩ E ⊆ c.decodeSet Z := by
  refine ⟨fun h a ⟨haS, haE⟩ ↦ c.mem_decodeSet_iff.2
    ⟨haE, h ((c.elemZF_mem_encodeSet_iff (e := ⟨a, haE⟩)).2 haS)⟩, fun h z hz ↦ ?_⟩
  obtain ⟨e, heS, rfl⟩ := c.mem_encodeSet_iff.1 hz
  exact c.mem_decodeSet_of_mem.1 (h ⟨heS, e.2⟩)

theorem encodeSet_subset_iff_of_subset (c : GroundZFCoding E) {S : Set α} (hS : S ⊆ E)
    {Z : ZFSet.{u}} : c.encodeSet S ⊆ Z ↔ S ⊆ c.decodeSet Z := by
  rw [c.encodeSet_subset_iff, Set.inter_eq_left.2 hS]

theorem encodeSet_inter_eq_empty_iff_disjoint (c : GroundZFCoding E) {S : Set α}
    {Z : ZFSet.{u}} : c.encodeSet S ∩ Z = ∅ ↔ Disjoint (S ∩ E) (c.decodeSet Z) := by
  rw [Set.disjoint_left]
  refine ⟨fun h a ⟨haS, haE⟩ haZ ↦ ?_, fun h ↦ (ZFSet.eq_empty _).2 fun z hz ↦ ?_⟩
  · have hmem : c.elemZF ⟨a, haE⟩ ∈ c.encodeSet S ∩ Z :=
      ZFSet.mem_inter.2 ⟨c.elemZF_mem_encodeSet_iff.2 haS, (c.mem_decodeSet_iff.1 haZ).2⟩
    rw [h] at hmem; exact ZFSet.notMem_empty _ hmem
  · obtain ⟨hzS, hzZ⟩ := ZFSet.mem_inter.1 hz
    obtain ⟨e, heS, rfl⟩ := c.mem_encodeSet_iff.1 hzS
    exact h ⟨heS, e.2⟩ (c.mem_decodeSet_of_mem.2 hzZ)

theorem encodeSet_inter_eq_empty_iff_disjoint_of_subset (c : GroundZFCoding E) {S : Set α}
    (hS : S ⊆ E) {Z : ZFSet.{u}} : c.encodeSet S ∩ Z = ∅ ↔ Disjoint S (c.decodeSet Z) := by
  rw [c.encodeSet_inter_eq_empty_iff_disjoint, Set.inter_eq_left.2 hS]

theorem encodeSet_inter_encodeSet_eq_empty_iff_of_subset (c : GroundZFCoding E) {S T : Set α}
    (hS : S ⊆ E) (hT : T ⊆ E) : c.encodeSet S ∩ c.encodeSet T = ∅ ↔ Disjoint S T := by
  rw [c.encodeSet_inter_eq_empty_iff_disjoint_of_subset hS, c.decodeSet_encodeSet_of_subset hT]

theorem encodeSet_nonempty_iff (c : GroundZFCoding E) {S : Set α} :
    (c.encodeSet S).Nonempty ↔ (S ∩ E).Nonempty :=
  ⟨fun ⟨_, hz⟩ ↦ let ⟨e, heS, _⟩ := c.mem_encodeSet_iff.1 hz; ⟨e.1, heS, e.2⟩,
    fun ⟨a, haS, haE⟩ ↦ ⟨c.elemZF ⟨a, haE⟩, c.elemZF_mem_encodeSet_iff.2 haS⟩⟩

theorem encodeSet_nonempty_iff_of_subset (c : GroundZFCoding E) {S : Set α} (hS : S ⊆ E) :
    (c.encodeSet S).Nonempty ↔ S.Nonempty := by
  rw [c.encodeSet_nonempty_iff, Set.inter_eq_left.2 hS]

theorem encodeSet_eq_empty_iff_of_subset (c : GroundZFCoding E) {S : Set α} (hS : S ⊆ E) :
    c.encodeSet S = ∅ ↔ S = ∅ := by
  rw [← c.encodeSet_empty, c.encodeSet_eq_encodeSet_iff_of_subset hS (Set.empty_subset E)]

@[simp, grind =]
theorem decodeSet_empty (c : GroundZFCoding E) : c.decodeSet ∅ = ∅ := by ext a; simp

theorem decodeSet_insert_elemZF (c : GroundZFCoding E) (e : E) (Z : ZFSet.{u}) :
    c.decodeSet (insert (c.elemZF e) Z) = insert (e : α) (c.decodeSet Z) := by
  ext a; simp only [mem_decodeSet_iff, ZFSet.mem_insert_iff, Set.mem_insert_iff]
  refine ⟨fun ⟨ha, h⟩ ↦ h.imp (fun heq ↦ congrArg Subtype.val (c.elemZF_inj.1 heq))
      (fun hZ ↦ ⟨ha, hZ⟩), ?_⟩
  rintro (rfl | ⟨ha, hZ⟩)
  · exact ⟨e.2, Or.inl rfl⟩
  · exact ⟨ha, Or.inr hZ⟩

@[simp, grind =]
theorem decodeSet_union (c : GroundZFCoding E) (Z₁ Z₂ : ZFSet.{u}) :
    c.decodeSet (Z₁ ∪ Z₂) = c.decodeSet Z₁ ∪ c.decodeSet Z₂ := by
  ext a; simp only [mem_decodeSet_iff, ZFSet.mem_union, Set.mem_union]
  exact ⟨fun ⟨ha, h⟩ ↦ h.imp (fun h₁ ↦ ⟨ha, h₁⟩) (fun h₂ ↦ ⟨ha, h₂⟩),
    fun h ↦ h.elim (fun ⟨ha, h₁⟩ ↦ ⟨ha, Or.inl h₁⟩) (fun ⟨ha, h₂⟩ ↦ ⟨ha, Or.inr h₂⟩)⟩

@[simp, grind =]
theorem decodeSet_inter (c : GroundZFCoding E) (Z₁ Z₂ : ZFSet.{u}) :
    c.decodeSet (Z₁ ∩ Z₂) = c.decodeSet Z₁ ∩ c.decodeSet Z₂ := by
  ext a; simp only [mem_decodeSet_iff, ZFSet.mem_inter, Set.mem_inter_iff]
  exact ⟨fun ⟨ha, h₁, h₂⟩ ↦ ⟨⟨ha, h₁⟩, ⟨ha, h₂⟩⟩, fun ⟨⟨ha, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨ha, h₁, h₂⟩⟩

@[simp, grind =]
theorem decodeSet_sdiff (c : GroundZFCoding E) (Z₁ Z₂ : ZFSet.{u}) :
    c.decodeSet (Z₁ \ Z₂) = c.decodeSet Z₁ \ c.decodeSet Z₂ := by
  ext a; simp only [mem_decodeSet_iff, ZFSet.mem_sdiff, Set.mem_sdiff]
  exact ⟨fun ⟨ha, h₁, h₂⟩ ↦ ⟨⟨ha, h₁⟩, fun ⟨_, h₂'⟩ ↦ h₂ h₂'⟩,
    fun ⟨⟨ha, h₁⟩, hnot⟩ ↦ ⟨ha, h₁, fun h₂ ↦ hnot ⟨ha, h₂⟩⟩⟩

@[gcongr]
theorem decodeSet_mono (c : GroundZFCoding E) {Z₁ Z₂ : ZFSet.{u}} (h : Z₁ ⊆ Z₂) :
    c.decodeSet Z₁ ⊆ c.decodeSet Z₂ :=
  fun _ ha ↦ c.mem_decodeSet_iff.2 ⟨(c.mem_decodeSet_iff.1 ha).1, h (c.mem_decodeSet_iff.1 ha).2⟩

theorem decodeSet_subset_decodeSet_iff_of_subset (c : GroundZFCoding E) {Z₁ Z₂ : ZFSet.{u}}
    (h₁ : Z₁ ⊆ c.groundZF) (h₂ : Z₂ ⊆ c.groundZF) :
    c.decodeSet Z₁ ⊆ c.decodeSet Z₂ ↔ Z₁ ⊆ Z₂ := by
  rw [← c.encodeSet_subset_encodeSet_iff_of_subset (c.decodeSet_subset Z₁) (c.decodeSet_subset Z₂),
    c.encodeSet_decodeSet_of_subset h₁, c.encodeSet_decodeSet_of_subset h₂]

theorem disjoint_decodeSet_iff_of_subset (c : GroundZFCoding E) {Z₁ Z₂ : ZFSet.{u}}
    (h₁ : Z₁ ⊆ c.groundZF) : Disjoint (c.decodeSet Z₁) (c.decodeSet Z₂) ↔ Z₁ ∩ Z₂ = ∅ := by
  rw [Set.disjoint_iff_inter_eq_empty, ← c.decodeSet_inter, ← c.decodeSet_empty,
    c.decodeSet_eq_decodeSet_iff]
  have hsub : Z₁ ∩ Z₂ ⊆ c.groundZF := fun _ hz ↦ h₁ (ZFSet.mem_inter.1 hz).1
  simp [ZFSet.inter_eq_left_of_subset hsub]

theorem decodeSet_nonempty_iff (c : GroundZFCoding E) {Z : ZFSet.{u}} :
    (c.decodeSet Z).Nonempty ↔ (Z ∩ c.groundZF).Nonempty := by
  rw [← c.encodeSet_decodeSet Z, c.encodeSet_nonempty_iff_of_subset (c.decodeSet_subset Z)]

theorem decodeSet_nonempty_iff_of_subset (c : GroundZFCoding E) {Z : ZFSet.{u}}
    (hZ : Z ⊆ c.groundZF) : (c.decodeSet Z).Nonempty ↔ Z.Nonempty := by
  rw [c.decodeSet_nonempty_iff, ZFSet.inter_eq_left_of_subset hZ]

/-! ### Cardinality, finiteness, countability, and `ncard` preservation -/

/-- Canonical bijection between `c.decodeSet Z` and the ZFC set `Z ∩ c.groundZF`. -/
noncomputable def decodeSetEquivZF (c : GroundZFCoding E) (Z : ZFSet.{u}) :
    c.decodeSet Z ≃ (Z ∩ c.groundZF : ZFSet.{u}) where
  toFun x :=
    let hx := c.mem_decodeSet_iff.1 x.2
    ⟨c.elemZF ⟨x.1, hx.1⟩, ZFSet.mem_inter.2 ⟨hx.2, c.elemZF_mem_groundZF _⟩⟩
  invFun z :=
    let e := c.elemZFEquiv.symm ⟨z.1, (ZFSet.mem_inter.1 z.2).2⟩
    ⟨e.1, c.mem_decodeSet_of_mem.2 <| by
      rw [c.elemZF_elemZFEquiv_symm ⟨z.1, (ZFSet.mem_inter.1 z.2).2⟩]
      exact (ZFSet.mem_inter.1 z.2).1⟩
  left_inv x := by
    apply Subtype.ext; dsimp only
    rw [c.elemZFEquiv_symm_elemZF ⟨x.1, (c.mem_decodeSet_iff.1 x.2).1⟩]
  right_inv z := Subtype.ext (c.elemZF_elemZFEquiv_symm ⟨z.1, (ZFSet.mem_inter.1 z.2).2⟩)

@[simp, grind =]
theorem mk_decodeSet (c : GroundZFCoding E) (Z : ZFSet.{u}) :
    #(c.decodeSet Z) = (Z ∩ c.groundZF).card := by
  have h := Cardinal.lift_mk_eq.{u, u + 1, u + 1}.2 ⟨c.decodeSetEquivZF Z⟩
  rw [Cardinal.lift_id, ZFSet.cardinalMk_coe_sort, Cardinal.lift_inj] at h
  exact h

theorem mk_decodeSet_of_subset (c : GroundZFCoding E) {Z : ZFSet.{u}} (hZ : Z ⊆ c.groundZF) :
    #(c.decodeSet Z) = Z.card := by
  rw [c.mk_decodeSet, ZFSet.inter_eq_left_of_subset hZ]

@[simp, grind =]
theorem card_encodeSet (c : GroundZFCoding E) (S : Set α) :
    (c.encodeSet S).card = #(S ∩ E : Set α) := by
  rw [← c.decodeSet_encodeSet S, c.mk_decodeSet_of_subset (c.encodeSet_subset_groundZF S)]

theorem card_encodeSet_of_subset (c : GroundZFCoding E) {S : Set α} (hS : S ⊆ E) :
    (c.encodeSet S).card = #S := by rw [c.card_encodeSet, Set.inter_eq_left.2 hS]

theorem card_encodeSet_lt_aleph0_iff (c : GroundZFCoding E) (S : Set α) :
    (c.encodeSet S).card < Cardinal.aleph0 ↔ (S ∩ E).Finite := by
  rw [c.card_encodeSet, Cardinal.lt_aleph0_iff_set_finite]

theorem card_encodeSet_lt_aleph0_iff_of_subset (c : GroundZFCoding E) {S : Set α} (hS : S ⊆ E) :
    (c.encodeSet S).card < Cardinal.aleph0 ↔ S.Finite := by
  rw [c.card_encodeSet_lt_aleph0_iff, Set.inter_eq_left.2 hS]

theorem finite_decodeSet_iff (c : GroundZFCoding E) (Z : ZFSet.{u}) :
    (c.decodeSet Z).Finite ↔ (Z ∩ c.groundZF).card < Cardinal.aleph0 := by
  rw [← Cardinal.lt_aleph0_iff_set_finite, c.mk_decodeSet]

theorem finite_decodeSet_iff_of_subset (c : GroundZFCoding E) {Z : ZFSet.{u}}
    (hZ : Z ⊆ c.groundZF) : (c.decodeSet Z).Finite ↔ Z.card < Cardinal.aleph0 := by
  rw [c.finite_decodeSet_iff, ZFSet.inter_eq_left_of_subset hZ]

theorem countable_decodeSet_iff (c : GroundZFCoding E) (Z : ZFSet.{u}) :
    (c.decodeSet Z).Countable ↔ (Z ∩ c.groundZF).card ≤ Cardinal.aleph0 := by
  rw [← Cardinal.le_aleph0_iff_set_countable, c.mk_decodeSet]

@[simp, grind =]
theorem ncard_decodeSet (c : GroundZFCoding E) (Z : ZFSet.{u}) :
    (c.decodeSet Z).ncard = (Z ∩ c.groundZF).card.toNat := by
  rw [← c.mk_decodeSet, Cardinal.toNat_mk]; exact Set.ncard_ofPred (· ∈ c.decodeSet Z)

theorem ncard_decodeSet_of_subset (c : GroundZFCoding E) {Z : ZFSet.{u}} (hZ : Z ⊆ c.groundZF) :
    (c.decodeSet Z).ncard = Z.card.toNat := by
  rw [c.ncard_decodeSet, ZFSet.inter_eq_left_of_subset hZ]

theorem toNat_card_encodeSet (c : GroundZFCoding E) (S : Set α) :
    (c.encodeSet S).card.toNat = (S ∩ E).ncard := by
  rw [← c.decodeSet_encodeSet S, c.ncard_decodeSet_of_subset (c.encodeSet_subset_groundZF S)]

theorem toNat_card_encodeSet_of_subset (c : GroundZFCoding E) {S : Set α} (hS : S ⊆ E) :
    (c.encodeSet S).card.toNat = S.ncard := by
  rw [c.toNat_card_encodeSet, Set.inter_eq_left.2 hS]

/-! ### Encoding and decoding set families and matroids -/

/-- The ZFC set family `{c.encodeSet F | F ∈ ℱ ∧ F ⊆ E}` encoding a family `ℱ : Set (Set α)`. -/
noncomputable def encodeFamily (c : GroundZFCoding E) (ℱ : Set (Set α)) : ZFSet.{u} :=
  ZFSet.range fun F : {F : Set α // F ∈ ℱ ∧ F ⊆ E} ↦ c.encodeSet F.1

/-- Unfolding equation for `GroundZFCoding.encodeFamily`. -/
theorem encodeFamily_def (c : GroundZFCoding E) (ℱ : Set (Set α)) :
    c.encodeFamily ℱ = ZFSet.range fun F : {F : Set α // F ∈ ℱ ∧ F ⊆ E} ↦ c.encodeSet F.1 := by
  rfl

/-- The family of subsets of `E` decoded from a ZFC family `𝒵`. -/
def decodeFamily (c : GroundZFCoding E) (𝒵 : ZFSet.{u}) : Set (Set α) :=
  {S : Set α | ∃ Z ∈ 𝒵, Z ⊆ c.groundZF ∧ c.decodeSet Z = S}

/-- Unfolding equation for `GroundZFCoding.decodeFamily`. -/
theorem decodeFamily_def (c : GroundZFCoding E) (𝒵 : ZFSet.{u}) :
    c.decodeFamily 𝒵 = {S : Set α | ∃ Z ∈ 𝒵, Z ⊆ c.groundZF ∧ c.decodeSet Z = S} := by rfl

@[simp, grind =]
theorem mem_encodeFamily_iff (c : GroundZFCoding E) {ℱ : Set (Set α)} {Z : ZFSet.{u}} :
    Z ∈ c.encodeFamily ℱ ↔ ∃ F ∈ ℱ, F ⊆ E ∧ c.encodeSet F = Z := by
  rw [encodeFamily_def, ZFSet.mem_range]
  exact ⟨fun ⟨F, hF⟩ ↦ ⟨F.1, F.2.1, F.2.2, hF⟩, fun ⟨F, hF₁, hF₂, hFZ⟩ ↦ ⟨⟨F, hF₁, hF₂⟩, hFZ⟩⟩

theorem encodeSet_mem_encodeFamily_iff (c : GroundZFCoding E) {ℱ : Set (Set α)} {F : Set α}
    (hF : F ⊆ E) : c.encodeSet F ∈ c.encodeFamily ℱ ↔ F ∈ ℱ := by
  rw [mem_encodeFamily_iff]
  refine ⟨fun ⟨F', hF'ℱ, hF'E, heq⟩ ↦ ?_, fun hFℱ ↦ ⟨F, hFℱ, hF, rfl⟩⟩
  rwa [← (c.encodeSet_eq_encodeSet_iff_of_subset hF'E hF).1 heq]

/-- Every member of `c.encodeFamily ℱ` is a subset of `c.groundZF`. -/
theorem subset_groundZF_of_mem_encodeFamily (c : GroundZFCoding E) {ℱ : Set (Set α)}
    {Z : ZFSet.{u}} (hZ : Z ∈ c.encodeFamily ℱ) : Z ⊆ c.groundZF := by
  obtain ⟨F, _, _, rfl⟩ := c.mem_encodeFamily_iff.1 hZ; exact c.encodeSet_subset_groundZF F

/-- Every encoded family `c.encodeFamily ℱ` is a subset of `ZFSet.powerset c.groundZF`. -/
theorem encodeFamily_subset_powerset (c : GroundZFCoding E) (ℱ : Set (Set α)) :
    c.encodeFamily ℱ ⊆ ZFSet.powerset c.groundZF :=
  fun _ hZ ↦ ZFSet.mem_powerset.2 (c.subset_groundZF_of_mem_encodeFamily hZ)

@[simp, grind =]
theorem mem_decodeFamily_iff (c : GroundZFCoding E) {𝒵 : ZFSet.{u}} {S : Set α} :
    S ∈ c.decodeFamily 𝒵 ↔ ∃ Z ∈ 𝒵, Z ⊆ c.groundZF ∧ c.decodeSet Z = S := by rfl

/-- Every member of `c.decodeFamily 𝒵` is a subset of `E`. -/
theorem subset_ground_of_mem_decodeFamily (c : GroundZFCoding E) {𝒵 : ZFSet.{u}}
    {S : Set α} (hS : S ∈ c.decodeFamily 𝒵) : S ⊆ E := by
  obtain ⟨Z, _, _, rfl⟩ := c.mem_decodeFamily_iff.1 hS; exact c.decodeSet_subset Z

theorem decodeSet_mem_decodeFamily_iff (c : GroundZFCoding E) {𝒵 : ZFSet.{u}} {Z : ZFSet.{u}}
    (hZ : Z ⊆ c.groundZF) : c.decodeSet Z ∈ c.decodeFamily 𝒵 ↔ Z ∈ 𝒵 := by
  rw [mem_decodeFamily_iff]
  refine ⟨fun ⟨Z', hZ'𝒵, hZ'g, heq⟩ ↦ ?_, fun hZ𝒵 ↦ ⟨Z, hZ𝒵, hZ, rfl⟩⟩
  rwa [← (c.decodeSet_eq_decodeSet_iff_of_subset hZ'g hZ).1 heq]

@[simp, grind =]
theorem decodeFamily_encodeFamily (c : GroundZFCoding E) (ℱ : Set (Set α)) :
    c.decodeFamily (c.encodeFamily ℱ) = {F ∈ ℱ | F ⊆ E} := by
  ext S; simp only [mem_decodeFamily_iff, mem_encodeFamily_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hSℱ, hSE⟩ ↦ ⟨c.encodeSet S, ⟨S, hSℱ, hSE, rfl⟩,
    c.encodeSet_subset_groundZF S, c.decodeSet_encodeSet_of_subset hSE⟩⟩
  rintro ⟨_, ⟨F, hFℱ, hFE, rfl⟩, _, rfl⟩
  rw [c.decodeSet_encodeSet_of_subset hFE]; exact ⟨hFℱ, hFE⟩

/-- Round-trip family decoding recovers `ℱ` whenever all members of `ℱ` are subsets of `E`. -/
theorem decodeFamily_encodeFamily_of_subset (c : GroundZFCoding E) {ℱ : Set (Set α)}
    (hℱ : ∀ F ∈ ℱ, F ⊆ E) : c.decodeFamily (c.encodeFamily ℱ) = ℱ := by
  rw [decodeFamily_encodeFamily]
  exact Set.ext fun F ↦ ⟨And.left, fun hF ↦ ⟨hF, hℱ F hF⟩⟩

@[simp, grind =]
theorem encodeFamily_decodeFamily (c : GroundZFCoding E) (𝒵 : ZFSet.{u}) :
    c.encodeFamily (c.decodeFamily 𝒵) = 𝒵 ∩ ZFSet.powerset c.groundZF := by
  ext Z; simp only [mem_encodeFamily_iff, mem_decodeFamily_iff, ZFSet.mem_inter, ZFSet.mem_powerset]
  refine ⟨?_, fun ⟨hZ𝒵, hZg⟩ ↦ ⟨c.decodeSet Z, ⟨Z, hZ𝒵, hZg, rfl⟩, c.decodeSet_subset Z,
    c.encodeSet_decodeSet_of_subset hZg⟩⟩
  rintro ⟨_, ⟨Z', hZ'𝒵, hZ'g, rfl⟩, _, rfl⟩
  rw [c.encodeSet_decodeSet_of_subset hZ'g]; exact ⟨hZ'𝒵, hZ'g⟩

/-- Round-trip family encoding recovers `𝒵` whenever every member of `𝒵` is a subset of
`c.groundZF`. -/
theorem encodeFamily_decodeFamily_of_subset (c : GroundZFCoding E) {𝒵 : ZFSet.{u}}
    (h𝒵 : ∀ Z ∈ 𝒵, Z ⊆ c.groundZF) : c.encodeFamily (c.decodeFamily 𝒵) = 𝒵 := by
  rw [encodeFamily_decodeFamily]
  exact ZFSet.inter_eq_left_of_subset fun Z hZ ↦ ZFSet.mem_powerset.2 (h𝒵 Z hZ)

@[simp, grind =]
theorem encodeFamily_empty (c : GroundZFCoding E) : c.encodeFamily ∅ = ∅ := by ext Z; simp

@[simp, grind =]
theorem decodeFamily_empty (c : GroundZFCoding E) : c.decodeFamily ∅ = ∅ := by ext S; simp

@[simp, grind =]
theorem encodeFamily_union (c : GroundZFCoding E) (ℱ₁ ℱ₂ : Set (Set α)) :
    c.encodeFamily (ℱ₁ ∪ ℱ₂) = c.encodeFamily ℱ₁ ∪ c.encodeFamily ℱ₂ := by
  ext Z; simp only [mem_encodeFamily_iff, Set.mem_union, ZFSet.mem_union]
  exact ⟨fun ⟨F, hF, hFE, hz⟩ ↦ hF.imp (fun h₁ ↦ ⟨F, h₁, hFE, hz⟩) (fun h₂ ↦ ⟨F, h₂, hFE, hz⟩),
    fun h ↦ h.elim (fun ⟨F, h₁, hFE, hz⟩ ↦ ⟨F, Or.inl h₁, hFE, hz⟩)
      (fun ⟨F, h₂, hFE, hz⟩ ↦ ⟨F, Or.inr h₂, hFE, hz⟩)⟩

@[simp, grind =]
theorem encodeFamily_inter (c : GroundZFCoding E) (ℱ₁ ℱ₂ : Set (Set α)) :
    c.encodeFamily (ℱ₁ ∩ ℱ₂) = c.encodeFamily ℱ₁ ∩ c.encodeFamily ℱ₂ := by
  ext Z; simp only [mem_encodeFamily_iff, Set.mem_inter_iff, ZFSet.mem_inter]
  refine ⟨fun ⟨F, ⟨h₁, h₂⟩, hFE, hFZ⟩ ↦ ⟨⟨F, h₁, hFE, hFZ⟩, ⟨F, h₂, hFE, hFZ⟩⟩, ?_⟩
  rintro ⟨⟨F₁, h₁, hF₁E, rfl⟩, ⟨F₂, h₂, hF₂E, heq⟩⟩
  exact ⟨F₁, ⟨h₁, (c.encodeSet_eq_encodeSet_iff_of_subset hF₂E hF₁E).1 heq ▸ h₂⟩, hF₁E, rfl⟩

@[gcongr]
theorem encodeFamily_mono (c : GroundZFCoding E) {ℱ₁ ℱ₂ : Set (Set α)} (h : ℱ₁ ⊆ ℱ₂) :
    c.encodeFamily ℱ₁ ⊆ c.encodeFamily ℱ₂ := fun _ hZ ↦
  let ⟨F, hF₁, hFE, hFZ⟩ := c.mem_encodeFamily_iff.1 hZ
  c.mem_encodeFamily_iff.2 ⟨F, h hF₁, hFE, hFZ⟩

@[gcongr]
theorem decodeFamily_mono (c : GroundZFCoding E) {𝒵₁ 𝒵₂ : ZFSet.{u}} (h : 𝒵₁ ⊆ 𝒵₂) :
    c.decodeFamily 𝒵₁ ⊆ c.decodeFamily 𝒵₂ := fun _ hS ↦
  let ⟨Z, hZ₁, hZg, hZS⟩ := c.mem_decodeFamily_iff.1 hS
  c.mem_decodeFamily_iff.2 ⟨Z, h hZ₁, hZg, hZS⟩

/-- The ZFC union `⋃₀ (c.encodeFamily ℱ)` encodes `⋃₀ {F ∈ ℱ | F ⊆ E}`. -/
theorem sUnion_encodeFamily (c : GroundZFCoding E) (ℱ : Set (Set α)) :
    ⋃₀ (c.encodeFamily ℱ) = c.encodeSet (⋃₀ {F ∈ ℱ | F ⊆ E}) := by
  ext z
  simp only [ZFSet.mem_sUnion, mem_encodeFamily_iff, mem_encodeSet_iff, Set.mem_sUnion,
    Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨e, ⟨F, ⟨hFℱ, hFE⟩, heF⟩, hez⟩ ↦
    ⟨c.encodeSet F, ⟨F, hFℱ, hFE, rfl⟩, hez ▸ c.elemZF_mem_encodeSet_iff.2 heF⟩⟩
  rintro ⟨_, ⟨F, hFℱ, hFE, rfl⟩, hzF⟩
  obtain ⟨e, heF, rfl⟩ := c.mem_encodeSet_iff.1 hzF
  exact ⟨e, ⟨F, ⟨hFℱ, hFE⟩, heF⟩, rfl⟩

/-- When every member of `ℱ` is a subset of `E`, `⋃₀ (c.encodeFamily ℱ) = c.encodeSet (⋃₀ ℱ)`. -/
theorem sUnion_encodeFamily_of_subset (c : GroundZFCoding E) {ℱ : Set (Set α)}
    (hℱ : ∀ F ∈ ℱ, F ⊆ E) : ⋃₀ (c.encodeFamily ℱ) = c.encodeSet (⋃₀ ℱ) := by
  rw [c.sUnion_encodeFamily, show {F ∈ ℱ | F ⊆ E} = ℱ from Set.ext fun F ↦
    ⟨And.left, fun hF ↦ ⟨hF, hℱ F hF⟩⟩]

/-- The set-theoretic union `⋃₀ (c.decodeFamily 𝒵)` equals the decoding of
`⋃₀ (𝒵 ∩ ZFSet.powerset c.groundZF)`. -/
theorem sUnion_decodeFamily (c : GroundZFCoding E) (𝒵 : ZFSet.{u}) :
    ⋃₀ (c.decodeFamily 𝒵) = c.decodeSet (⋃₀ (𝒵 ∩ ZFSet.powerset c.groundZF)) := by
  ext a
  simp only [Set.mem_sUnion, mem_decodeFamily_iff, mem_decodeSet_iff, ZFSet.mem_sUnion,
    ZFSet.mem_inter, ZFSet.mem_powerset]
  exact ⟨fun ⟨_, ⟨Z, hZ𝒵, hZg, rfl⟩, ⟨ha, hZ⟩⟩ ↦ ⟨ha, Z, ⟨hZ𝒵, hZg⟩, hZ⟩,
    fun ⟨ha, Z, ⟨hZ𝒵, hZg⟩, hZ⟩ ↦ ⟨c.decodeSet Z, ⟨Z, hZ𝒵, hZg, rfl⟩, ⟨ha, hZ⟩⟩⟩

/-- When every member of `𝒵` is a subset of `c.groundZF`, `⋃₀ (c.decodeFamily 𝒵)` equals
`c.decodeSet (⋃₀ 𝒵)`. -/
theorem sUnion_decodeFamily_of_subset (c : GroundZFCoding E) {𝒵 : ZFSet.{u}}
    (h𝒵 : ∀ Z ∈ 𝒵, Z ⊆ c.groundZF) : ⋃₀ (c.decodeFamily 𝒵) = c.decodeSet (⋃₀ 𝒵) := by
  rw [c.sUnion_decodeFamily,
    ZFSet.inter_eq_left_of_subset (fun Z hZ ↦ ZFSet.mem_powerset.2 (h𝒵 Z hZ))]

/-- When every member of `ℱ` is a subset of `E`, pairwise disjointness of `c.encodeFamily ℱ` in
ZFC is equivalent to `ℱ.PairwiseDisjoint id`. -/
theorem pairwiseDisjoint_encodeFamily_iff (c : GroundZFCoding E) {ℱ : Set (Set α)}
    (hℱ : ∀ F ∈ ℱ, F ⊆ E) :
    (∀ Z₁ ∈ c.encodeFamily ℱ, ∀ Z₂ ∈ c.encodeFamily ℱ, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = ∅) ↔
      ℱ.PairwiseDisjoint id := by
  refine ⟨fun h F₁ hF₁ F₂ hF₂ hne ↦ ?_, fun h Z₁ hZ₁ Z₂ hZ₂ hne ↦ ?_⟩
  · have hF₁E := hℱ F₁ hF₁; have hF₂E := hℱ F₂ hF₂
    exact (c.encodeSet_inter_encodeSet_eq_empty_iff_of_subset hF₁E hF₂E).1
      (h _ ((c.encodeSet_mem_encodeFamily_iff hF₁E).2 hF₁)
        _ ((c.encodeSet_mem_encodeFamily_iff hF₂E).2 hF₂)
        fun heq ↦ hne ((c.encodeSet_eq_encodeSet_iff_of_subset hF₁E hF₂E).1 heq))
  · obtain ⟨F₁, hF₁, hF₁E, rfl⟩ := c.mem_encodeFamily_iff.1 hZ₁
    obtain ⟨F₂, hF₂, hF₂E, rfl⟩ := c.mem_encodeFamily_iff.1 hZ₂
    exact (c.encodeSet_inter_encodeSet_eq_empty_iff_of_subset hF₁E hF₂E).2
      (h hF₁ hF₂ fun heq ↦ hne (heq ▸ rfl))

/-- When every member of `𝒵` is a subset of `c.groundZF`, `(c.decodeFamily 𝒵).PairwiseDisjoint id`
holds iff distinct members of `𝒵` have empty ZFC intersection. -/
theorem pairwiseDisjoint_decodeFamily_iff (c : GroundZFCoding E) {𝒵 : ZFSet.{u}}
    (h𝒵 : ∀ Z ∈ 𝒵, Z ⊆ c.groundZF) :
    (c.decodeFamily 𝒵).PairwiseDisjoint id ↔
      ∀ Z₁ ∈ 𝒵, ∀ Z₂ ∈ 𝒵, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = ∅ := by
  have hsub : ∀ F ∈ c.decodeFamily 𝒵, F ⊆ E := fun _ hF ↦ c.subset_ground_of_mem_decodeFamily hF
  rw [← c.pairwiseDisjoint_encodeFamily_iff hsub, c.encodeFamily_decodeFamily_of_subset h𝒵]

/-- Canonical bijection between `c.decodeFamily 𝒵` and `𝒵 ∩ ZFSet.powerset c.groundZF`. -/
noncomputable def decodeFamilyEquivZF (c : GroundZFCoding E) (𝒵 : ZFSet.{u}) :
    c.decodeFamily 𝒵 ≃ (𝒵 ∩ ZFSet.powerset c.groundZF : ZFSet.{u}) where
  toFun S := ⟨c.encodeSet S.1, by
    obtain ⟨Z, hZ𝒵, hZg, hZS⟩ := c.mem_decodeFamily_iff.1 S.2
    rw [← hZS, c.encodeSet_decodeSet_of_subset hZg]
    exact ZFSet.mem_inter.2 ⟨hZ𝒵, ZFSet.mem_powerset.2 hZg⟩⟩
  invFun Z := ⟨c.decodeSet Z.1, c.mem_decodeFamily_iff.2
    ⟨Z.1, (ZFSet.mem_inter.1 Z.2).1, ZFSet.mem_powerset.1 (ZFSet.mem_inter.1 Z.2).2, rfl⟩⟩
  left_inv S := Subtype.ext (c.decodeSet_encodeSet_of_subset
    (c.subset_ground_of_mem_decodeFamily S.2))
  right_inv Z := Subtype.ext (c.encodeSet_decodeSet_of_subset
    (ZFSet.mem_powerset.1 (ZFSet.mem_inter.1 Z.2).2))

@[simp, grind =]
theorem mk_decodeFamily (c : GroundZFCoding E) (𝒵 : ZFSet.{u}) :
    #(c.decodeFamily 𝒵) = (𝒵 ∩ ZFSet.powerset c.groundZF).card := by
  have h := Cardinal.lift_mk_eq.{u, u + 1, u + 1}.2 ⟨c.decodeFamilyEquivZF 𝒵⟩
  rw [Cardinal.lift_id, ZFSet.cardinalMk_coe_sort, Cardinal.lift_inj] at h
  exact h

theorem mk_decodeFamily_of_subset (c : GroundZFCoding E) {𝒵 : ZFSet.{u}}
    (h𝒵 : ∀ Z ∈ 𝒵, Z ⊆ c.groundZF) : #(c.decodeFamily 𝒵) = 𝒵.card := by
  rw [c.mk_decodeFamily,
    ZFSet.inter_eq_left_of_subset (fun Z hZ ↦ ZFSet.mem_powerset.2 (h𝒵 Z hZ))]

@[simp, grind =]
theorem card_encodeFamily (c : GroundZFCoding E) (ℱ : Set (Set α)) :
    (c.encodeFamily ℱ).card = #{F ∈ ℱ | F ⊆ E} := by
  rw [← c.decodeFamily_encodeFamily ℱ,
    c.mk_decodeFamily_of_subset (fun _ hZ ↦ c.subset_groundZF_of_mem_encodeFamily hZ)]

theorem card_encodeFamily_of_subset (c : GroundZFCoding E) {ℱ : Set (Set α)}
    (hℱ : ∀ F ∈ ℱ, F ⊆ E) : (c.encodeFamily ℱ).card = #ℱ := by
  rw [c.card_encodeFamily, show {F ∈ ℱ | F ⊆ E} = ℱ from Set.ext fun F ↦
    ⟨And.left, fun hF ↦ ⟨hF, hℱ F hF⟩⟩]

theorem card_encodeFamily_lt_aleph0_iff_of_subset (c : GroundZFCoding E) {ℱ : Set (Set α)}
    (hℱ : ∀ F ∈ ℱ, F ⊆ E) : (c.encodeFamily ℱ).card < Cardinal.aleph0 ↔ ℱ.Finite := by
  rw [c.card_encodeFamily_of_subset hℱ, Cardinal.lt_aleph0_iff_set_finite]

theorem finite_decodeFamily_iff_of_subset (c : GroundZFCoding E) {𝒵 : ZFSet.{u}}
    (h𝒵 : ∀ Z ∈ 𝒵, Z ⊆ c.groundZF) :
    (c.decodeFamily 𝒵).Finite ↔ 𝒵.card < Cardinal.aleph0 := by
  rw [← Cardinal.lt_aleph0_iff_set_finite, c.mk_decodeFamily_of_subset h𝒵]

/-- The ZFC encoding `⟨c.groundZF, c.encodeFamily {C | M.IsCircuit C}⟩` of a matroid `M` as the
Kuratowski pair of its encoded ground set and encoded circuit family. -/
noncomputable def encodeMatroid {M : Matroid α} (c : GroundZFCoding M.E) : ZFSet.{u} :=
  ZFSet.pair c.groundZF (c.encodeFamily {C | M.IsCircuit C})

/-- Unfolding equation for `GroundZFCoding.encodeMatroid`. -/
theorem encodeMatroid_def {M : Matroid α} (c : GroundZFCoding M.E) :
    c.encodeMatroid = ZFSet.pair c.groundZF (c.encodeFamily {C | M.IsCircuit C}) := by rfl

/-- Separating the encoded circuits of `M` by inclusion inside `Z` yields the encoded circuits of
the restriction `M ↾ c.decodeSet Z`. -/
theorem encodeFamily_circuits_restrict {M : Matroid α} (c : GroundZFCoding M.E) (Z : ZFSet.{u}) :
    (c.encodeFamily {C | M.IsCircuit C}).sep (· ⊆ Z) =
      c.encodeFamily {C | (M ↾ c.decodeSet Z).IsCircuit C} := by
  ext W
  simp only [ZFSet.mem_sep, mem_encodeFamily_iff, Set.mem_ofPred_eq,
    Matroid.restrict_isCircuit_iff (c.decodeSet_subset Z)]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨C, hC, hCE, rfl⟩, hWZ⟩
    exact ⟨C, ⟨hC, (c.encodeSet_subset_iff_of_subset hCE).1 hWZ⟩, hCE, rfl⟩
  · rintro ⟨C, ⟨hC, hCZ⟩, hCE, rfl⟩
    exact ⟨⟨C, hC, hCE, rfl⟩, (c.encodeSet_subset_iff_of_subset hCE).2 hCZ⟩

/-- Separating the encoded circuits of `M` by disjointness from `Z` yields the encoded circuits of
the deletion `M ＼ c.decodeSet Z`. -/
theorem encodeFamily_circuits_delete {M : Matroid α} (c : GroundZFCoding M.E) (Z : ZFSet.{u}) :
    (c.encodeFamily {C | M.IsCircuit C}).sep (fun C ↦ C ∩ Z = ∅) =
      c.encodeFamily {C | (M ＼ c.decodeSet Z).IsCircuit C} := by
  ext W
  simp only [ZFSet.mem_sep, mem_encodeFamily_iff, Set.mem_ofPred_eq, Matroid.delete_isCircuit_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨C, hC, hCE, rfl⟩, hdisj⟩
    exact ⟨C, ⟨hC, (c.encodeSet_inter_eq_empty_iff_disjoint_of_subset hCE).1 hdisj⟩, hCE, rfl⟩
  · rintro ⟨C, ⟨hC, hdisj⟩, hCE, rfl⟩
    exact ⟨⟨C, hC, hCE, rfl⟩, (c.encodeSet_inter_eq_empty_iff_disjoint_of_subset hCE).2 hdisj⟩

/-! ### Membership in `H_ Θ` -/

/-- Whenever `#E < Θ`, the encoded ground set `c.groundZF` belongs to `H_ Θ`. -/
theorem groundZF_mem_hereditarilyLt (c : GroundZFCoding E) {Θ : Cardinal.{u}} (hE : #E < Θ) :
    c.groundZF ∈ H_ Θ := by
  rw [ZFSet.mem_hereditarilyLt_iff, c.transitiveClosure_groundZF, c.card_groundZF]; exact hE

/-- Whenever `#E < Θ`, every encoded subset `c.encodeSet S` belongs to `H_ Θ`. -/
theorem encodeSet_mem_hereditarilyLt (c : GroundZFCoding E) (S : Set α) {Θ : Cardinal.{u}}
    (hE : #E < Θ) : c.encodeSet S ∈ H_ Θ :=
  ZFSet.mem_hereditarilyLt_of_subset (c.encodeSet_subset_groundZF S)
    (c.groundZF_mem_hereditarilyLt hE)

/-- Whenever `ℵ₀ ≤ Θ` and `2 ^ #E < Θ`, `ZFSet.powerset c.groundZF ∈ H_ Θ`. -/
theorem powerset_groundZF_mem_hereditarilyLt (c : GroundZFCoding E) {Θ : Cardinal.{u}}
    (hΘ : Cardinal.aleph0 ≤ Θ) (h2E : (2 : Cardinal.{u}) ^ #E < Θ) :
    ZFSet.powerset c.groundZF ∈ H_ Θ := by
  rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_powerset, c.transitiveClosure_groundZF]
  refine ZFSet.card_union_le.trans_lt (Cardinal.add_lt_of_lt hΘ ?_ ?_)
  · rw [ZFSet.card_powerset, c.card_groundZF]; exact h2E
  · rw [c.card_groundZF]; exact (Cardinal.cantor #E).trans h2E

/-- Whenever `ℵ₀ ≤ Θ` and `2 ^ #E < Θ`, every encoded set family `c.encodeFamily ℱ` belongs to
`H_ Θ`. -/
theorem encodeFamily_mem_hereditarilyLt (c : GroundZFCoding E) (ℱ : Set (Set α))
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) (h2E : (2 : Cardinal.{u}) ^ #E < Θ) :
    c.encodeFamily ℱ ∈ H_ Θ :=
  ZFSet.mem_hereditarilyLt_of_subset (c.encodeFamily_subset_powerset ℱ)
    (c.powerset_groundZF_mem_hereditarilyLt hΘ h2E)

/-- Whenever `ℵ₀ ≤ Θ` and `2 ^ #M.E < Θ`, the encoded matroid `c.encodeMatroid` belongs to
`H_ Θ`. -/
theorem encodeMatroid_mem_hereditarilyLt {M : Matroid α} (c : GroundZFCoding M.E)
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) (h2E : (2 : Cardinal.{u}) ^ #M.E < Θ) :
    c.encodeMatroid ∈ H_ Θ :=
  ZFSet.kuratowskiPair_mem_hereditarilyLt hΘ
    (c.groundZF_mem_hereditarilyLt ((Cardinal.cantor #M.E).trans h2E))
    (c.encodeFamily_mem_hereditarilyLt {C | M.IsCircuit C} hΘ h2E)

end GroundZFCoding

/-! ### Regular uncountable `H_ Θ` bounds -/

/-- Explicit regular uncountable cardinal bound
`Order.succ (max (Cardinal.aleph 1) (max lam (2 ^ #E)))` strictly above `ℵ₀`, `lam`, `#E`, and
`2 ^ #E`. -/
noncomputable def regularCodingBound (E : Set α) (lam : Cardinal.{u}) : Cardinal.{u} :=
  Order.succ (max (Cardinal.aleph 1) (max lam ((2 : Cardinal.{u}) ^ #E)))

/-- Unfolding equation for `regularCodingBound`. -/
theorem regularCodingBound_def (E : Set α) (lam : Cardinal.{u}) :
    regularCodingBound E lam =
      Order.succ (max (Cardinal.aleph 1) (max lam ((2 : Cardinal.{u}) ^ #E))) := by rfl

/-- `regularCodingBound E lam` is a regular cardinal. -/
theorem isRegular_regularCodingBound (E : Set α) (lam : Cardinal.{u}) :
    (regularCodingBound E lam).IsRegular :=
  Cardinal.isRegular_succ (Cardinal.aleph0_lt_aleph_one.le.trans (le_max_left _ _))

/-- `regularCodingBound E lam` is uncountable (`ℵ₀ < regularCodingBound E lam`). -/
theorem aleph0_lt_regularCodingBound (E : Set α) (lam : Cardinal.{u}) :
    Cardinal.aleph0 < regularCodingBound E lam :=
  Cardinal.aleph0_lt_aleph_one.trans_le ((le_max_left _ _).trans (Order.le_succ _))

/-- `lam` lies strictly below `regularCodingBound E lam`. -/
theorem lt_regularCodingBound_left (E : Set α) (lam : Cardinal.{u}) :
    lam < regularCodingBound E lam :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)

/-- `2 ^ #E` lies strictly below `regularCodingBound E lam`. -/
theorem two_power_mk_lt_regularCodingBound (E : Set α) (lam : Cardinal.{u}) :
    (2 : Cardinal.{u}) ^ #E < regularCodingBound E lam :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)

/-- `#E` lies strictly below `regularCodingBound E lam`. -/
theorem mk_lt_regularCodingBound (E : Set α) (lam : Cardinal.{u}) :
    #E < regularCodingBound E lam :=
  (Cardinal.cantor #E).trans (two_power_mk_lt_regularCodingBound E lam)

/-- For any ground set `E : Set α` and cardinal `lam : Cardinal.{u}`, there exists a regular
uncountable cardinal `Θ` strictly above `lam`, `#E`, and `2 ^ #E` such that every encoded ground
set, subset, set family on `E`, and matroid with ground set `E` lies in `H_ Θ`. -/
theorem exists_regular_hereditarilyLt_bound (E : Set α) (lam : Cardinal.{u}) :
    ∃ Θ : Cardinal.{u},
      Θ.IsRegular ∧
      Cardinal.aleph0 < Θ ∧
      lam < Θ ∧
      #E < Θ ∧
      (2 : Cardinal.{u}) ^ #E < Θ ∧
      (∀ c : GroundZFCoding E, c.groundZF ∈ H_ Θ) ∧
      (∀ (c : GroundZFCoding E) (S : Set α), c.encodeSet S ∈ H_ Θ) ∧
      (∀ (c : GroundZFCoding E) (ℱ : Set (Set α)), c.encodeFamily ℱ ∈ H_ Θ) ∧
      (∀ (M : Matroid α) (_ : M.E = E) (c : GroundZFCoding M.E), c.encodeMatroid ∈ H_ Θ) :=
  ⟨regularCodingBound E lam, isRegular_regularCodingBound E lam,
    aleph0_lt_regularCodingBound E lam, lt_regularCodingBound_left E lam,
    mk_lt_regularCodingBound E lam, two_power_mk_lt_regularCodingBound E lam,
    fun c ↦ c.groundZF_mem_hereditarilyLt (mk_lt_regularCodingBound E lam),
    fun c S ↦ c.encodeSet_mem_hereditarilyLt S (mk_lt_regularCodingBound E lam),
    fun c ℱ ↦ c.encodeFamily_mem_hereditarilyLt ℱ
      (aleph0_lt_regularCodingBound E lam).le (two_power_mk_lt_regularCodingBound E lam),
    fun _ hME c ↦ c.encodeMatroid_mem_hereditarilyLt
      (aleph0_lt_regularCodingBound E lam).le (hME ▸ two_power_mk_lt_regularCodingBound E lam)⟩

/-- Specialization of `exists_regular_hereditarilyLt_bound` to a matroid `M : Matroid α`. -/
theorem exists_regular_hereditarilyLt_bound_matroid (M : Matroid α) (lam : Cardinal.{u}) :
    ∃ Θ : Cardinal.{u},
      Θ.IsRegular ∧
      Cardinal.aleph0 < Θ ∧
      lam < Θ ∧
      #M.E < Θ ∧
      (2 : Cardinal.{u}) ^ #M.E < Θ ∧
      (∀ c : GroundZFCoding M.E,
        c.groundZF ∈ H_ Θ ∧
        (∀ S : Set α, c.encodeSet S ∈ H_ Θ) ∧
        (∀ ℱ : Set (Set α), c.encodeFamily ℱ ∈ H_ Θ) ∧
        c.encodeMatroid ∈ H_ Θ) := by
  obtain ⟨Θ, hreg, hω, hlam, hE, h2E, hg, hS, hℱ, hM⟩ :=
    exists_regular_hereditarilyLt_bound M.E lam
  exact ⟨Θ, hreg, hω, hlam, hE, h2E, fun c ↦ ⟨hg c, hS c, hℱ c, hM M rfl c⟩⟩

end GroundCoding

/-! ### Encoding signed subsets as ZFC functions in `H_ Θ` -/

section SignedCoding

variable {α : Type u}

/-- ZFC ordinal tag `(1 : Ordinal).toZFSet` representing the positive sign `+1`. -/
noncomputable def posTag : ZFSet.{u} := (1 : Ordinal.{u}).toZFSet

/-- Unfolding equation for `posTag`. -/
theorem posTag_def : posTag.{u} = (1 : Ordinal.{u}).toZFSet := by rfl

/-- ZFC ordinal tag `(0 : Ordinal).toZFSet` representing the negative sign `-1`. -/
noncomputable def negTag : ZFSet.{u} := (0 : Ordinal.{u}).toZFSet

/-- Unfolding equation for `negTag`. -/
theorem negTag_def : negTag.{u} = (0 : Ordinal.{u}).toZFSet := by rfl

@[simp]
theorem posTag_ne_negTag : posTag.{u} ≠ negTag.{u} := Ordinal.toZFSet_injective.ne one_ne_zero

@[simp]
theorem negTag_ne_posTag : negTag.{u} ≠ posTag.{u} := posTag_ne_negTag.symm

/-- For every infinite cardinal `Θ ≥ ℵ₀`, `posTag ∈ H_ Θ`. -/
theorem posTag_mem_hereditarilyLt {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) :
    posTag.{u} ∈ H_ Θ := by
  rw [posTag_def, ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet,
    Ordinal.card_toZFSet, Ordinal.card_one]
  exact Cardinal.one_lt_aleph0.trans_le hΘ

/-- For every infinite cardinal `Θ ≥ ℵ₀`, `negTag ∈ H_ Θ`. -/
theorem negTag_mem_hereditarilyLt {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) :
    negTag.{u} ∈ H_ Θ := by
  rw [negTag_def, ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet,
    Ordinal.card_toZFSet, Ordinal.card_zero]
  exact Cardinal.aleph0_pos.trans_le hΘ

/-- For every infinite cardinal `Θ ≥ ℵ₀`, the sign pair `{negTag, posTag}` belongs to `H_ Θ`. -/
theorem tagPair_mem_hereditarilyLt {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) :
    ({negTag.{u}, posTag.{u}} : ZFSet.{u}) ∈ H_ Θ :=
  ZFSet.upair_mem_hereditarilyLt hΘ (negTag_mem_hereditarilyLt hΘ) (posTag_mem_hereditarilyLt hΘ)

private lemma card_prod_le (x y : ZFSet.{u}) : (ZFSet.prod x y).card ≤ x.card * y.card := by
  have hprod_eq : ZFSet.prod x y = ZFSet.range (fun p : Shrink.{u} x × Shrink.{u} y ↦
      ZFSet.pair ((equivShrink x).symm p.1).1 ((equivShrink y).symm p.2).1) := by
    ext z; simp only [ZFSet.mem_prod, ZFSet.mem_range, Prod.exists]
    exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦
        ⟨equivShrink x ⟨a, ha⟩, equivShrink y ⟨b, hb⟩, by simpa using hz.symm⟩,
      fun ⟨a, b, hz⟩ ↦ ⟨_, ((equivShrink x).symm a).2, _, ((equivShrink y).symm b).2, hz.symm⟩⟩
  rw [hprod_eq]
  have hle := Cardinal.lift_le.1 (ZFSet.lift_card_range_le.{u, u}
    (f := fun p : Shrink.{u} x × Shrink.{u} y ↦
      ZFSet.pair ((equivShrink x).symm p.1).1 ((equivShrink y).symm p.2).1))
  simpa [Cardinal.mk_prod, Cardinal.lift_id, ZFSet.card] using hle

private lemma mem_sUnion_sUnion_of_pair_mem {z t W : ZFSet.{u}} (h : ZFSet.pair z t ∈ W) :
    z ∈ ⋃₀ (⋃₀ W) :=
  ZFSet.mem_sUnion_of_mem (ZFSet.mem_singleton.2 rfl)
    (ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inl rfl) : ({z} : ZFSet.{u}) ∈ ZFSet.pair z t) h)

namespace GroundZFCoding

variable {E : Set α}

/-- Encodes a signed pair `(pos, neg)` as the ZFC function assigning `posTag` to elements of
`pos ∩ E` and `negTag` to elements of `(neg \ pos) ∩ E`. -/
noncomputable def encodeSignedPair (c : GroundZFCoding E) (pos neg : Set α) : ZFSet.{u} :=
  ZFSet.prod (c.encodeSet pos) {posTag} ∪ ZFSet.prod (c.encodeSet (neg \ pos)) {negTag}

/-- Unfolding equation for `GroundZFCoding.encodeSignedPair`. -/
theorem encodeSignedPair_def (c : GroundZFCoding E) (pos neg : Set α) :
    c.encodeSignedPair pos neg =
      ZFSet.prod (c.encodeSet pos) {posTag} ∪ ZFSet.prod (c.encodeSet (neg \ pos)) {negTag} := by
  rfl

/-- Decodes the positive part of a ZFC signed set `W`. -/
def decodeSignedPos (c : GroundZFCoding E) (W : ZFSet.{u}) : Set α :=
  {a : α | ∃ ha : a ∈ E, ZFSet.pair (c.elemZF ⟨a, ha⟩) posTag ∈ W}

/-- Unfolding equation for `GroundZFCoding.decodeSignedPos`. -/
theorem decodeSignedPos_def (c : GroundZFCoding E) (W : ZFSet.{u}) :
    c.decodeSignedPos W = {a : α | ∃ ha : a ∈ E, ZFSet.pair (c.elemZF ⟨a, ha⟩) posTag ∈ W} := by
  rfl

/-- Decodes the negative part of a ZFC signed set `W`. -/
def decodeSignedNeg (c : GroundZFCoding E) (W : ZFSet.{u}) : Set α :=
  {a : α | ∃ ha : a ∈ E, ZFSet.pair (c.elemZF ⟨a, ha⟩) negTag ∈ W}

/-- Unfolding equation for `GroundZFCoding.decodeSignedNeg`. -/
theorem decodeSignedNeg_def (c : GroundZFCoding E) (W : ZFSet.{u}) :
    c.decodeSignedNeg W = {a : α | ∃ ha : a ∈ E, ZFSet.pair (c.elemZF ⟨a, ha⟩) negTag ∈ W} := by
  rfl

/-- Membership characterization for `c.encodeSignedPair pos neg`. -/
theorem mem_encodeSignedPair_iff (c : GroundZFCoding E) {pos neg : Set α} {p : ZFSet.{u}} :
    p ∈ c.encodeSignedPair pos neg ↔
      ∃ e : E, ((e : α) ∈ pos ∧ p = ZFSet.pair (c.elemZF e) posTag) ∨
        ((e : α) ∉ pos ∧ (e : α) ∈ neg ∧ p = ZFSet.pair (c.elemZF e) negTag) := by
  rw [encodeSignedPair_def, ZFSet.mem_union, ZFSet.mem_prod, ZFSet.mem_prod]
  constructor
  · rintro (⟨z, hz, t, ht, rfl⟩ | ⟨z, hz, t, ht, rfl⟩)
    · rw [ZFSet.mem_singleton.1 ht]; obtain ⟨e, hepos, rfl⟩ := c.mem_encodeSet_iff.1 hz
      exact ⟨e, Or.inl ⟨hepos, rfl⟩⟩
    · rw [ZFSet.mem_singleton.1 ht]; obtain ⟨e, ⟨heneg, henpos⟩, rfl⟩ := c.mem_encodeSet_iff.1 hz
      exact ⟨e, Or.inr ⟨henpos, heneg, rfl⟩⟩
  · rintro ⟨e, ⟨hepos, rfl⟩ | ⟨henpos, heneg, rfl⟩⟩
    · exact Or.inl ⟨c.elemZF e, c.elemZF_mem_encodeSet_iff.2 hepos, posTag,
        ZFSet.mem_singleton.2 rfl, rfl⟩
    · exact Or.inr ⟨c.elemZF e, c.elemZF_mem_encodeSet_iff.2 ⟨heneg, henpos⟩, negTag,
        ZFSet.mem_singleton.2 rfl, rfl⟩

theorem mem_encodeSignedPair_iff_of_disjoint (c : GroundZFCoding E) {pos neg : Set α}
    (hdisj : Disjoint pos neg) {p : ZFSet.{u}} :
    p ∈ c.encodeSignedPair pos neg ↔
      ∃ e : E, ((e : α) ∈ pos ∧ p = ZFSet.pair (c.elemZF e) posTag) ∨
        ((e : α) ∈ neg ∧ p = ZFSet.pair (c.elemZF e) negTag) := by
  rw [c.mem_encodeSignedPair_iff]
  exact exists_congr fun e ↦ or_congr_right
    ⟨fun ⟨_, hneg, hp⟩ ↦ ⟨hneg, hp⟩,
      fun ⟨hneg, hp⟩ ↦ ⟨Set.disjoint_right.1 hdisj hneg, hneg, hp⟩⟩

theorem pair_posTag_mem_encodeSignedPair_iff (c : GroundZFCoding E) {pos neg : Set α} {e : E} :
    ZFSet.pair (c.elemZF e) posTag ∈ c.encodeSignedPair pos neg ↔ (e : α) ∈ pos := by
  rw [c.mem_encodeSignedPair_iff]
  refine ⟨?_, fun h ↦ ⟨e, Or.inl ⟨h, rfl⟩⟩⟩
  rintro ⟨e', ⟨he', hpair⟩ | ⟨_, _, hpair⟩⟩
  · rwa [c.elemZF_inj.1 (ZFSet.pair_inj.1 hpair).1]
  · exact (posTag_ne_negTag (ZFSet.pair_inj.1 hpair).2).elim

theorem pair_negTag_mem_encodeSignedPair_iff (c : GroundZFCoding E) {pos neg : Set α} {e : E} :
    ZFSet.pair (c.elemZF e) negTag ∈ c.encodeSignedPair pos neg ↔ (e : α) ∈ neg \ pos := by
  rw [c.mem_encodeSignedPair_iff]
  refine ⟨?_, fun ⟨hneg, hnpos⟩ ↦ ⟨e, Or.inr ⟨hnpos, hneg, rfl⟩⟩⟩
  rintro ⟨e', ⟨_, hpair⟩ | ⟨hnpos, hneg, hpair⟩⟩
  · exact (negTag_ne_posTag (ZFSet.pair_inj.1 hpair).2).elim
  · rw [c.elemZF_inj.1 (ZFSet.pair_inj.1 hpair).1]; exact ⟨hneg, hnpos⟩

/-- Every encoded signed pair is a subset of `ZFSet.prod c.groundZF {negTag, posTag}`. -/
theorem encodeSignedPair_subset_prod (c : GroundZFCoding E) (pos neg : Set α) :
    c.encodeSignedPair pos neg ⊆ ZFSet.prod c.groundZF {negTag, posTag} := by
  intro p hp
  obtain ⟨e, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := c.mem_encodeSignedPair_iff.1 hp
  · exact ZFSet.pair_mem_prod.2 ⟨c.elemZF_mem_groundZF e, ZFSet.mem_pair.2 (Or.inr rfl)⟩
  · exact ZFSet.pair_mem_prod.2 ⟨c.elemZF_mem_groundZF e, ZFSet.mem_pair.2 (Or.inl rfl)⟩

/-- `c.encodeSignedPair pos neg` is a ZFC function from `c.encodeSet (pos ∪ neg)` to
`{negTag, posTag}`. -/
theorem encodeSignedPair_isFunc (c : GroundZFCoding E) (pos neg : Set α) :
    ZFSet.IsFunc (c.encodeSet (pos ∪ neg)) {negTag, posTag} (c.encodeSignedPair pos neg) := by
  refine ⟨fun p hp ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨e, ⟨hpos, rfl⟩ | ⟨_, hneg, rfl⟩⟩ := c.mem_encodeSignedPair_iff.1 hp
    · exact ZFSet.pair_mem_prod.2
        ⟨c.elemZF_mem_encodeSet_iff.2 (Or.inl hpos), ZFSet.mem_pair.2 (Or.inr rfl)⟩
    · exact ZFSet.pair_mem_prod.2
        ⟨c.elemZF_mem_encodeSet_iff.2 (Or.inr hneg), ZFSet.mem_pair.2 (Or.inl rfl)⟩
  · obtain ⟨e, he, rfl⟩ := c.mem_encodeSet_iff.1 hz
    by_cases hpos : (e : α) ∈ pos
    · refine ⟨posTag, c.pair_posTag_mem_encodeSignedPair_iff.2 hpos, fun t ht ↦ ?_⟩
      obtain ⟨e', ⟨_, hpair⟩ | ⟨hnpos', _, hpair⟩⟩ := c.mem_encodeSignedPair_iff.1 ht
      · exact (ZFSet.pair_inj.1 hpair).2
      · exact (hnpos' (c.elemZF_inj.1 (ZFSet.pair_inj.1 hpair).1 ▸ hpos)).elim
    · refine ⟨negTag, c.pair_negTag_mem_encodeSignedPair_iff.2 ⟨he.resolve_left hpos, hpos⟩,
        fun t ht ↦ ?_⟩
      obtain ⟨e', ⟨hpos', hpair⟩ | ⟨_, _, hpair⟩⟩ := c.mem_encodeSignedPair_iff.1 ht
      · exact (hpos (c.elemZF_inj.1 (ZFSet.pair_inj.1 hpair).1 ▸ hpos')).elim
      · exact (ZFSet.pair_inj.1 hpair).2

/-- Every encoded signed pair `c.encodeSignedPair pos neg` is single-valued on first coordinates. -/
theorem encodeSignedPair_singleValued (c : GroundZFCoding E) (pos neg : Set α) :
    ∀ z t₁ t₂, ZFSet.pair z t₁ ∈ c.encodeSignedPair pos neg →
      ZFSet.pair z t₂ ∈ c.encodeSignedPair pos neg → t₁ = t₂ := by
  intro z t₁ t₂ h₁ h₂
  have hfunc := c.encodeSignedPair_isFunc pos neg
  obtain ⟨_, _, htuniq⟩ := hfunc.2 z (ZFSet.pair_mem_prod.1 (hfunc.1 h₁)).1
  exact (htuniq t₁ h₁).trans (htuniq t₂ h₂).symm

@[simp, grind =]
theorem mem_decodeSignedPos_iff (c : GroundZFCoding E) {W : ZFSet.{u}} {a : α} :
    a ∈ c.decodeSignedPos W ↔ ∃ ha : a ∈ E, ZFSet.pair (c.elemZF ⟨a, ha⟩) posTag ∈ W := by rfl

@[simp, grind =]
theorem mem_decodeSignedNeg_iff (c : GroundZFCoding E) {W : ZFSet.{u}} {a : α} :
    a ∈ c.decodeSignedNeg W ↔ ∃ ha : a ∈ E, ZFSet.pair (c.elemZF ⟨a, ha⟩) negTag ∈ W := by rfl

/-- Every decoded positive part `c.decodeSignedPos W` is a subset of `E`. -/
theorem decodeSignedPos_subset (c : GroundZFCoding E) (W : ZFSet.{u}) :
    c.decodeSignedPos W ⊆ E := fun _ ha ↦ (c.mem_decodeSignedPos_iff.1 ha).1

/-- Every decoded negative part `c.decodeSignedNeg W` is a subset of `E`. -/
theorem decodeSignedNeg_subset (c : GroundZFCoding E) (W : ZFSet.{u}) :
    c.decodeSignedNeg W ⊆ E := fun _ ha ↦ (c.mem_decodeSignedNeg_iff.1 ha).1

@[simp, grind =]
theorem decodeSignedPos_encodeSignedPair (c : GroundZFCoding E) (pos neg : Set α) :
    c.decodeSignedPos (c.encodeSignedPair pos neg) = pos ∩ E := by
  ext a
  simp only [mem_decodeSignedPos_iff, c.pair_posTag_mem_encodeSignedPair_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨ha, hpos⟩ ↦ ⟨hpos, ha⟩, fun ⟨hpos, ha⟩ ↦ ⟨ha, hpos⟩⟩

theorem decodeSignedPos_encodeSignedPair_of_subset (c : GroundZFCoding E) {pos : Set α}
    (hpos : pos ⊆ E) (neg : Set α) : c.decodeSignedPos (c.encodeSignedPair pos neg) = pos := by
  rw [decodeSignedPos_encodeSignedPair, Set.inter_eq_left.2 hpos]

@[simp, grind =]
theorem decodeSignedNeg_encodeSignedPair (c : GroundZFCoding E) (pos neg : Set α) :
    c.decodeSignedNeg (c.encodeSignedPair pos neg) = (neg \ pos) ∩ E := by
  ext a
  simp only [mem_decodeSignedNeg_iff, c.pair_negTag_mem_encodeSignedPair_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨h, ha⟩, fun ⟨h, ha⟩ ↦ ⟨ha, h⟩⟩

theorem decodeSignedNeg_encodeSignedPair_of_disjoint_subset (c : GroundZFCoding E)
    {pos neg : Set α} (hdisj : Disjoint pos neg) (hneg : neg ⊆ E) :
    c.decodeSignedNeg (c.encodeSignedPair pos neg) = neg := by
  rw [decodeSignedNeg_encodeSignedPair, hdisj.symm.sdiff_eq_left, Set.inter_eq_left.2 hneg]

/-- When `W` is single-valued on `c.groundZF`, `c.decodeSignedPos W` and `c.decodeSignedNeg W` are
disjoint. -/
theorem disjoint_decodeSignedPos_decodeSignedNeg (c : GroundZFCoding E) {W : ZFSet.{u}}
    (hsingle : ∀ z ∈ c.groundZF, ∀ t₁ t₂,
      ZFSet.pair z t₁ ∈ W → ZFSet.pair z t₂ ∈ W → t₁ = t₂) :
    Disjoint (c.decodeSignedPos W) (c.decodeSignedNeg W) := by
  rw [Set.disjoint_left]
  intro a hpos hneg
  obtain ⟨ha, hp⟩ := c.mem_decodeSignedPos_iff.1 hpos
  exact posTag_ne_negTag
    (hsingle _ (c.elemZF_mem_groundZF ⟨a, ha⟩) _ _ hp (c.mem_decodeSignedNeg_iff.1 hneg).2)

/-- Round-trip reconstruction of a single-valued ZFC signed set `W ⊆ c.groundZF × {negTag, posTag}`
from its decoded positive and negative parts. -/
theorem encodeSignedPair_decodeSigned (c : GroundZFCoding E) {W : ZFSet.{u}}
    (hsub : W ⊆ ZFSet.prod c.groundZF {negTag, posTag})
    (hsingle : ∀ z ∈ c.groundZF, ∀ t₁ t₂,
      ZFSet.pair z t₁ ∈ W → ZFSet.pair z t₂ ∈ W → t₁ = t₂) :
    c.encodeSignedPair (c.decodeSignedPos W) (c.decodeSignedNeg W) = W := by
  ext p
  rw [c.mem_encodeSignedPair_iff_of_disjoint (c.disjoint_decodeSignedPos_decodeSignedNeg hsingle)]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨_, ⟨hpos, rfl⟩ | ⟨hneg, rfl⟩⟩
    · exact (c.mem_decodeSignedPos_iff.1 hpos).2
    · exact (c.mem_decodeSignedNeg_iff.1 hneg).2
  · obtain ⟨z, hzg, t, ht, rfl⟩ := ZFSet.mem_prod.1 (hsub hp)
    obtain ⟨e, rfl⟩ := c.mem_groundZF_iff.1 hzg
    rcases ZFSet.mem_pair.1 ht with rfl | rfl
    · exact ⟨e, Or.inr ⟨c.mem_decodeSignedNeg_iff.2 ⟨e.2, hp⟩, rfl⟩⟩
    · exact ⟨e, Or.inl ⟨c.mem_decodeSignedPos_iff.2 ⟨e.2, hp⟩, rfl⟩⟩

theorem encodeSignedPair_eq_encodeSignedPair_iff_of_disjoint_subset (c : GroundZFCoding E)
    {pos₁ neg₁ pos₂ neg₂ : Set α}
    (hpos₁ : pos₁ ⊆ E) (hneg₁ : neg₁ ⊆ E) (hdisj₁ : Disjoint pos₁ neg₁)
    (hpos₂ : pos₂ ⊆ E) (hneg₂ : neg₂ ⊆ E) (hdisj₂ : Disjoint pos₂ neg₂) :
    c.encodeSignedPair pos₁ neg₁ = c.encodeSignedPair pos₂ neg₂ ↔ pos₁ = pos₂ ∧ neg₁ = neg₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · rw [← c.decodeSignedPos_encodeSignedPair_of_subset hpos₁ neg₁,
      ← c.decodeSignedPos_encodeSignedPair_of_subset hpos₂ neg₂, h]
  · rw [← c.decodeSignedNeg_encodeSignedPair_of_disjoint_subset hdisj₁ hneg₁,
      ← c.decodeSignedNeg_encodeSignedPair_of_disjoint_subset hdisj₂ hneg₂, h]

@[simp, grind =]
theorem encodeSignedPair_empty_empty (c : GroundZFCoding E) :
    c.encodeSignedPair ∅ ∅ = ∅ := by ext p; simp [c.mem_encodeSignedPair_iff]

/-! ### Restriction, deletion, and positive-extension domain correspondence for signed pairs -/

/-- Intersecting an encoded signed pair with `ZFSet.prod Z {negTag, posTag}` restricts both parts
to `c.decodeSet Z`. -/
theorem encodeSignedPair_inter_prod_tags (c : GroundZFCoding E) (pos neg : Set α)
    (Z : ZFSet.{u}) :
    c.encodeSignedPair (pos ∩ c.decodeSet Z) (neg ∩ c.decodeSet Z) =
      c.encodeSignedPair pos neg ∩ ZFSet.prod Z {negTag, posTag} := by
  ext p; simp only [ZFSet.mem_inter, c.mem_encodeSignedPair_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨e, ⟨⟨hpos, heZ⟩, rfl⟩ | ⟨hnpos, ⟨hneg, heZ⟩, rfl⟩⟩
    · exact ⟨⟨e, Or.inl ⟨hpos, rfl⟩⟩,
        ZFSet.pair_mem_prod.2 ⟨c.mem_decodeSet_of_mem.1 heZ, ZFSet.mem_pair.2 (Or.inr rfl)⟩⟩
    · exact ⟨⟨e, Or.inr ⟨fun hpos ↦ hnpos ⟨hpos, heZ⟩, hneg, rfl⟩⟩,
        ZFSet.pair_mem_prod.2 ⟨c.mem_decodeSet_of_mem.1 heZ, ZFSet.mem_pair.2 (Or.inl rfl)⟩⟩
  · rintro ⟨⟨e, ⟨hpos, rfl⟩ | ⟨hnpos, hneg, rfl⟩⟩, hprod⟩
    · exact ⟨e, Or.inl ⟨⟨hpos, c.mem_decodeSet_of_mem.2 (ZFSet.pair_mem_prod.1 hprod).1⟩, rfl⟩⟩
    · exact ⟨e, Or.inr ⟨fun h ↦ hnpos h.1,
        ⟨hneg, c.mem_decodeSet_of_mem.2 (ZFSet.pair_mem_prod.1 hprod).1⟩, rfl⟩⟩

/-- Subtracting `ZFSet.prod Z {negTag, posTag}` from an encoded signed pair deletes `c.decodeSet Z`
from both parts. -/
theorem encodeSignedPair_sdiff_prod_tags (c : GroundZFCoding E) (pos neg : Set α)
    (Z : ZFSet.{u}) :
    c.encodeSignedPair (pos \ c.decodeSet Z) (neg \ c.decodeSet Z) =
      c.encodeSignedPair pos neg \ ZFSet.prod Z {negTag, posTag} := by
  ext p; simp only [ZFSet.mem_sdiff, c.mem_encodeSignedPair_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨e, ⟨⟨hpos, hneZ⟩, rfl⟩ | ⟨hnpos, ⟨hneg, hneZ⟩, rfl⟩⟩
    · exact ⟨⟨e, Or.inl ⟨hpos, rfl⟩⟩,
        fun hprod ↦ hneZ (c.mem_decodeSet_of_mem.2 (ZFSet.pair_mem_prod.1 hprod).1)⟩
    · exact ⟨⟨e, Or.inr ⟨fun hpos ↦ hnpos ⟨hpos, hneZ⟩, hneg, rfl⟩⟩,
        fun hprod ↦ hneZ (c.mem_decodeSet_of_mem.2 (ZFSet.pair_mem_prod.1 hprod).1)⟩
  · rintro ⟨⟨e, ⟨hpos, rfl⟩ | ⟨hnpos, hneg, rfl⟩⟩, hnprod⟩
    · exact ⟨e, Or.inl ⟨⟨hpos, fun heZ ↦ hnprod (ZFSet.pair_mem_prod.2
        ⟨c.mem_decodeSet_of_mem.1 heZ, ZFSet.mem_pair.2 (Or.inr rfl)⟩)⟩, rfl⟩⟩
    · exact ⟨e, Or.inr ⟨fun h ↦ hnpos h.1, ⟨hneg, fun heZ ↦ hnprod (ZFSet.pair_mem_prod.2
        ⟨c.mem_decodeSet_of_mem.1 heZ, ZFSet.mem_pair.2 (Or.inl rfl)⟩)⟩, rfl⟩⟩

theorem encodeSignedPair_subset_prod_tags_iff (c : GroundZFCoding E) {pos neg : Set α}
    {Z : ZFSet.{u}} :
    c.encodeSignedPair pos neg ⊆ ZFSet.prod Z {negTag, posTag} ↔
      (pos ∪ neg) ∩ E ⊆ c.decodeSet Z := by
  refine ⟨fun h a ⟨ha, haE⟩ ↦ ?_, fun h p hp ↦ ?_⟩
  · by_cases hpos : a ∈ pos
    · exact c.mem_decodeSet_iff.2 ⟨haE,
        (ZFSet.pair_mem_prod.1 (h ((c.pair_posTag_mem_encodeSignedPair_iff (e := ⟨a, haE⟩)).2
          hpos))).1⟩
    · exact c.mem_decodeSet_iff.2 ⟨haE,
        (ZFSet.pair_mem_prod.1 (h ((c.pair_negTag_mem_encodeSignedPair_iff (e := ⟨a, haE⟩)).2
          ⟨ha.resolve_left hpos, hpos⟩))).1⟩
  · obtain ⟨e, ⟨hpos, rfl⟩ | ⟨_, hneg, rfl⟩⟩ := c.mem_encodeSignedPair_iff.1 hp
    · exact ZFSet.pair_mem_prod.2
        ⟨c.mem_decodeSet_of_mem.1 (h ⟨Or.inl hpos, e.2⟩), ZFSet.mem_pair.2 (Or.inr rfl)⟩
    · exact ZFSet.pair_mem_prod.2
        ⟨c.mem_decodeSet_of_mem.1 (h ⟨Or.inr hneg, e.2⟩), ZFSet.mem_pair.2 (Or.inl rfl)⟩

theorem encodeSignedPair_inter_prod_tags_eq_empty_iff (c : GroundZFCoding E) {pos neg : Set α}
    {Z : ZFSet.{u}} :
    c.encodeSignedPair pos neg ∩ ZFSet.prod Z {negTag, posTag} = ∅ ↔
      Disjoint ((pos ∪ neg) ∩ E) (c.decodeSet Z) := by
  rw [Set.disjoint_left]
  refine ⟨fun h a ⟨ha, haE⟩ haZ ↦ ?_, fun h ↦ (ZFSet.eq_empty _).2 fun p hp ↦ ?_⟩
  · by_cases hpos : a ∈ pos
    · have hmem : ZFSet.pair (c.elemZF ⟨a, haE⟩) posTag ∈
          c.encodeSignedPair pos neg ∩ ZFSet.prod Z {negTag, posTag} :=
        ZFSet.mem_inter.2 ⟨c.pair_posTag_mem_encodeSignedPair_iff.2 hpos,
          ZFSet.pair_mem_prod.2 ⟨(c.mem_decodeSet_iff.1 haZ).2, ZFSet.mem_pair.2 (Or.inr rfl)⟩⟩
      rw [h] at hmem; exact ZFSet.notMem_empty _ hmem
    · have hmem : ZFSet.pair (c.elemZF ⟨a, haE⟩) negTag ∈
          c.encodeSignedPair pos neg ∩ ZFSet.prod Z {negTag, posTag} :=
        ZFSet.mem_inter.2 ⟨c.pair_negTag_mem_encodeSignedPair_iff.2 ⟨ha.resolve_left hpos, hpos⟩,
          ZFSet.pair_mem_prod.2 ⟨(c.mem_decodeSet_iff.1 haZ).2, ZFSet.mem_pair.2 (Or.inl rfl)⟩⟩
      rw [h] at hmem; exact ZFSet.notMem_empty _ hmem
  · obtain ⟨hpW, hpZ⟩ := ZFSet.mem_inter.1 hp
    obtain ⟨e, ⟨hpos, rfl⟩ | ⟨_, hneg, rfl⟩⟩ := c.mem_encodeSignedPair_iff.1 hpW
    · exact h ⟨Or.inl hpos, e.2⟩ (c.mem_decodeSet_of_mem.2 (ZFSet.pair_mem_prod.1 hpZ).1)
    · exact h ⟨Or.inr hneg, e.2⟩ (c.mem_decodeSet_of_mem.2 (ZFSet.pair_mem_prod.1 hpZ).1)

/-- If every element of `W` is a positive pair `ZFSet.pair z posTag`, then `c.decodeSignedNeg W`
is empty. -/
theorem decodeSignedNeg_eq_empty_of_forall_posTag (c : GroundZFCoding E) {W : ZFSet.{u}}
    (hW : ∀ p ∈ W, ∃ z, p = ZFSet.pair z posTag) : c.decodeSignedNeg W = ∅ := by
  ext a; simp only [mem_decodeSignedNeg_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro ha hmem; obtain ⟨_, hz⟩ := hW _ hmem
  exact negTag_ne_posTag (ZFSet.pair_inj.1 hz).2

/-- The ZFC positive-domain formula `(⋃₀ (⋃₀ W)).sep (fun z ↦ ZFSet.pair z posTag ∈ W)` applied to
`W = c.encodeSignedPair pos neg` recovers `c.encodeSet pos`. -/
theorem posDomain_encodeSignedPair (c : GroundZFCoding E) (pos neg : Set α) :
    (⋃₀ (⋃₀ (c.encodeSignedPair pos neg))).sep
        (fun z ↦ ZFSet.pair z posTag ∈ c.encodeSignedPair pos neg) =
      c.encodeSet pos := by
  ext z; rw [ZFSet.mem_sep]
  refine ⟨fun ⟨_, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨e, ⟨hpos, hpair⟩ | ⟨_, _, hpair⟩⟩ := c.mem_encodeSignedPair_iff.1 hz
    · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.1 hpair; exact c.elemZF_mem_encodeSet_iff.2 hpos
    · exact (posTag_ne_negTag (ZFSet.pair_inj.1 hpair).2).elim
  · obtain ⟨e, hepos, rfl⟩ := c.mem_encodeSet_iff.1 hz
    have hmem : ZFSet.pair (c.elemZF e) posTag ∈ c.encodeSignedPair pos neg :=
      c.pair_posTag_mem_encodeSignedPair_iff.2 hepos
    exact ⟨mem_sUnion_sUnion_of_pair_mem hmem, hmem⟩

/-- Positive-extension domain correspondence: when `neg = ∅`, separating `⋃₀ (⋃₀ W)` by
`ZFSet.pair z posTag ∈ W` recovers `c.encodeSet pos`. -/
theorem posDomain_encodeSignedPair_empty (c : GroundZFCoding E) (pos : Set α) :
    (⋃₀ (⋃₀ (c.encodeSignedPair pos ∅))).sep
        (fun z ↦ ZFSet.pair z posTag ∈ c.encodeSignedPair pos ∅) =
      c.encodeSet pos := c.posDomain_encodeSignedPair pos ∅

/-- Decoding the ZFC positive-domain formula on any `W : ZFSet.{u}` yields `c.decodeSignedPos W`.
-/
theorem decodeSet_posDomain (c : GroundZFCoding E) (W : ZFSet.{u}) :
    c.decodeSet ((⋃₀ (⋃₀ W)).sep (fun z ↦ ZFSet.pair z posTag ∈ W)) = c.decodeSignedPos W := by
  ext a; simp only [mem_decodeSet_iff, ZFSet.mem_sep, mem_decodeSignedPos_iff]
  exact ⟨fun ⟨ha, _, hmem⟩ ↦ ⟨ha, hmem⟩,
    fun ⟨ha, hmem⟩ ↦ ⟨ha, mem_sUnion_sUnion_of_pair_mem hmem, hmem⟩⟩

/-- For any positive signed ZFC set `W` supported on `c.groundZF`, its ZFC positive domain equals
`c.encodeSet (c.decodeSignedPos W)` and `W = c.encodeSignedPair (c.decodeSignedPos W) ∅`. -/
theorem posDomain_and_eq_encodeSignedPair_of_forall_posTag (c : GroundZFCoding E) {W : ZFSet.{u}}
    (hW : ∀ p ∈ W, ∃ z ∈ c.groundZF, p = ZFSet.pair z posTag) :
    (⋃₀ (⋃₀ W)).sep (fun z ↦ ZFSet.pair z posTag ∈ W) = c.encodeSet (c.decodeSignedPos W) ∧
      c.encodeSignedPair (c.decodeSignedPos W) ∅ = W := by
  have hsub : W ⊆ ZFSet.prod c.groundZF {negTag, posTag} := fun p hp ↦
    let ⟨z, hzg, hz⟩ := hW p hp; hz ▸ ZFSet.pair_mem_prod.2 ⟨hzg, ZFSet.mem_pair.2 (Or.inr rfl)⟩
  have hsingle : ∀ z ∈ c.groundZF, ∀ t₁ t₂,
      ZFSet.pair z t₁ ∈ W → ZFSet.pair z t₂ ∈ W → t₁ = t₂ := by
    intro z _ t₁ t₂ h₁ h₂
    obtain ⟨_, _, hp₁⟩ := hW _ h₁; obtain ⟨_, _, hp₂⟩ := hW _ h₂
    exact (ZFSet.pair_inj.1 hp₁).2.trans (ZFSet.pair_inj.1 hp₂).2.symm
  have hneg : c.decodeSignedNeg W = ∅ :=
    c.decodeSignedNeg_eq_empty_of_forall_posTag fun p hp ↦ let ⟨z, _, hz⟩ := hW p hp; ⟨z, hz⟩
  have hW_eq : c.encodeSignedPair (c.decodeSignedPos W) ∅ = W := by
    rw [← hneg]; exact c.encodeSignedPair_decodeSigned hsub hsingle
  refine ⟨?_, hW_eq⟩
  have hdom := c.posDomain_encodeSignedPair_empty (c.decodeSignedPos W)
  rwa [hW_eq] at hdom

/-! ### Families of encoded signed pairs and `H_ Θ` membership -/

/-- Encodes a family `𝒮 : Set (Set α × Set α)` of signed subsets as the ZFC set
`{c.encodeSignedPair p.1 p.2 | p ∈ 𝒮}`. -/
noncomputable def encodeSignedFamily (c : GroundZFCoding E) (𝒮 : Set (Set α × Set α)) :
    ZFSet.{u} :=
  ZFSet.range fun p : 𝒮 ↦ c.encodeSignedPair p.1.1 p.1.2

/-- Unfolding equation for `GroundZFCoding.encodeSignedFamily`. -/
theorem encodeSignedFamily_def (c : GroundZFCoding E) (𝒮 : Set (Set α × Set α)) :
    c.encodeSignedFamily 𝒮 = ZFSet.range fun p : 𝒮 ↦ c.encodeSignedPair p.1.1 p.1.2 := by rfl

/-- Decodes a ZFC family `𝒲` of signed sets into a set of `(pos, neg)` pairs. -/
def decodeSignedFamily (c : GroundZFCoding E) (𝒲 : ZFSet.{u}) : Set (Set α × Set α) :=
  {p | ∃ W ∈ 𝒲, c.decodeSignedPos W = p.1 ∧ c.decodeSignedNeg W = p.2}

/-- Unfolding equation for `GroundZFCoding.decodeSignedFamily`. -/
theorem decodeSignedFamily_def (c : GroundZFCoding E) (𝒲 : ZFSet.{u}) :
    c.decodeSignedFamily 𝒲 =
      {p | ∃ W ∈ 𝒲, c.decodeSignedPos W = p.1 ∧ c.decodeSignedNeg W = p.2} := by rfl

@[simp, grind =]
theorem mem_encodeSignedFamily_iff (c : GroundZFCoding E) {𝒮 : Set (Set α × Set α)}
    {W : ZFSet.{u}} :
    W ∈ c.encodeSignedFamily 𝒮 ↔ ∃ p ∈ 𝒮, c.encodeSignedPair p.1 p.2 = W := by
  rw [encodeSignedFamily_def, ZFSet.mem_range]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨p, hp𝒮, hpW⟩ ↦ ⟨⟨p, hp𝒮⟩, hpW⟩⟩

@[simp, grind =]
theorem mem_decodeSignedFamily_iff (c : GroundZFCoding E) {𝒲 : ZFSet.{u}}
    {p : Set α × Set α} :
    p ∈ c.decodeSignedFamily 𝒲 ↔
      ∃ W ∈ 𝒲, c.decodeSignedPos W = p.1 ∧ c.decodeSignedNeg W = p.2 := by rfl

/-- Round-trip decoding of an encoded family of disjoint signed subsets of `E`. -/
theorem decodeSignedFamily_encodeSignedFamily_of_disjoint_subset (c : GroundZFCoding E)
    {𝒮 : Set (Set α × Set α)} (h𝒮 : ∀ p ∈ 𝒮, p.1 ⊆ E ∧ p.2 ⊆ E ∧ Disjoint p.1 p.2) :
    c.decodeSignedFamily (c.encodeSignedFamily 𝒮) = 𝒮 := by
  ext ⟨pos, neg⟩; simp only [mem_decodeSignedFamily_iff, mem_encodeSignedFamily_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨_, ⟨p, hp𝒮, rfl⟩, hpos, hneg⟩
    obtain ⟨hp1, hp2, hpdisj⟩ := h𝒮 p hp𝒮
    rw [c.decodeSignedPos_encodeSignedPair_of_subset hp1 p.2] at hpos
    rw [c.decodeSignedNeg_encodeSignedPair_of_disjoint_subset hpdisj hp2] at hneg
    have hpeq : p = (pos, neg) := Prod.ext hpos hneg
    rwa [← hpeq]
  · obtain ⟨h1, h2, hdisj⟩ := h𝒮 (pos, neg) h
    exact ⟨c.encodeSignedPair pos neg, ⟨(pos, neg), h, rfl⟩,
      c.decodeSignedPos_encodeSignedPair_of_subset h1 neg,
      c.decodeSignedNeg_encodeSignedPair_of_disjoint_subset hdisj h2⟩

/-- Round-trip encoding of a ZFC family of single-valued signed sets supported on `c.groundZF`. -/
theorem encodeSignedFamily_decodeSignedFamily_of_singleValued (c : GroundZFCoding E)
    {𝒲 : ZFSet.{u}}
    (hsub : ∀ W ∈ 𝒲, W ⊆ ZFSet.prod c.groundZF {negTag, posTag})
    (hsingle : ∀ W ∈ 𝒲, ∀ z ∈ c.groundZF, ∀ t₁ t₂,
      ZFSet.pair z t₁ ∈ W → ZFSet.pair z t₂ ∈ W → t₁ = t₂) :
    c.encodeSignedFamily (c.decodeSignedFamily 𝒲) = 𝒲 := by
  ext W; simp only [mem_encodeSignedFamily_iff, mem_decodeSignedFamily_iff]
  refine ⟨?_, fun hW ↦ ⟨(c.decodeSignedPos W, c.decodeSignedNeg W), ⟨W, hW, rfl, rfl⟩,
    c.encodeSignedPair_decodeSigned (hsub W hW) (hsingle W hW)⟩⟩
  rintro ⟨⟨_, _⟩, ⟨W', hW', rfl, rfl⟩, rfl⟩
  rwa [c.encodeSignedPair_decodeSigned (hsub W' hW') (hsingle W' hW')]

/-- Separating an encoded signed family by inclusion in `ZFSet.prod Z {negTag, posTag}` corresponds
to restricting the family to signed pairs supported inside `c.decodeSet Z`. -/
theorem encodeSignedFamily_sep_subset_prod_tags (c : GroundZFCoding E)
    {𝒮 : Set (Set α × Set α)} (h𝒮 : ∀ p ∈ 𝒮, p.1 ⊆ E ∧ p.2 ⊆ E) (Z : ZFSet.{u}) :
    (c.encodeSignedFamily 𝒮).sep (· ⊆ ZFSet.prod Z {negTag, posTag}) =
      c.encodeSignedFamily {p ∈ 𝒮 | p.1 ∪ p.2 ⊆ c.decodeSet Z} := by
  ext W; simp only [ZFSet.mem_sep, mem_encodeSignedFamily_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p, hp𝒮, rfl⟩, hsub⟩
    have hpe : p.1 ∪ p.2 ⊆ E := Set.union_subset (h𝒮 p hp𝒮).1 (h𝒮 p hp𝒮).2
    exact ⟨p, ⟨hp𝒮, by simpa [Set.inter_eq_left.2 hpe] using
      c.encodeSignedPair_subset_prod_tags_iff.1 hsub⟩, rfl⟩
  · rintro ⟨p, ⟨hp𝒮, hpZ⟩, rfl⟩
    have hpe : p.1 ∪ p.2 ⊆ E := Set.union_subset (h𝒮 p hp𝒮).1 (h𝒮 p hp𝒮).2
    exact ⟨⟨p, hp𝒮, rfl⟩,
      c.encodeSignedPair_subset_prod_tags_iff.2 (by simpa [Set.inter_eq_left.2 hpe] using hpZ)⟩

/-- Separating an encoded signed family by disjointness from `ZFSet.prod Z {negTag, posTag}`
corresponds to restricting the family to signed pairs disjoint from `c.decodeSet Z`. -/
theorem encodeSignedFamily_sep_disjoint_prod_tags (c : GroundZFCoding E)
    {𝒮 : Set (Set α × Set α)} (h𝒮 : ∀ p ∈ 𝒮, p.1 ⊆ E ∧ p.2 ⊆ E) (Z : ZFSet.{u}) :
    (c.encodeSignedFamily 𝒮).sep (fun W ↦ W ∩ ZFSet.prod Z {negTag, posTag} = ∅) =
      c.encodeSignedFamily {p ∈ 𝒮 | Disjoint (p.1 ∪ p.2) (c.decodeSet Z)} := by
  ext W; simp only [ZFSet.mem_sep, mem_encodeSignedFamily_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p, hp𝒮, rfl⟩, hdisj⟩
    have hpe : p.1 ∪ p.2 ⊆ E := Set.union_subset (h𝒮 p hp𝒮).1 (h𝒮 p hp𝒮).2
    exact ⟨p, ⟨hp𝒮, by simpa [Set.inter_eq_left.2 hpe] using
      c.encodeSignedPair_inter_prod_tags_eq_empty_iff.1 hdisj⟩, rfl⟩
  · rintro ⟨p, ⟨hp𝒮, hpZ⟩, rfl⟩
    have hpe : p.1 ∪ p.2 ⊆ E := Set.union_subset (h𝒮 p hp𝒮).1 (h𝒮 p hp𝒮).2
    exact ⟨⟨p, hp𝒮, rfl⟩,
      c.encodeSignedPair_inter_prod_tags_eq_empty_iff.2
        (by simpa [Set.inter_eq_left.2 hpe] using hpZ)⟩

/-- Every encoded signed family is a subset of
`ZFSet.powerset (ZFSet.prod c.groundZF {negTag, posTag})`. -/
theorem encodeSignedFamily_subset_powerset_prod (c : GroundZFCoding E)
    (𝒮 : Set (Set α × Set α)) :
    c.encodeSignedFamily 𝒮 ⊆ ZFSet.powerset (ZFSet.prod c.groundZF {negTag, posTag}) := fun _ hW ↦
  let ⟨p, _, hpW⟩ := c.mem_encodeSignedFamily_iff.1 hW
  ZFSet.mem_powerset.2 (hpW ▸ c.encodeSignedPair_subset_prod p.1 p.2)

/-- Whenever `ℵ₀ ≤ Θ` and `#E < Θ`, every encoded signed pair `c.encodeSignedPair pos neg` belongs
to `H_ Θ`. -/
theorem encodeSignedPair_mem_hereditarilyLt (c : GroundZFCoding E) (pos neg : Set α)
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) (hE : #E < Θ) :
    c.encodeSignedPair pos neg ∈ H_ Θ :=
  ZFSet.mem_hereditarilyLt_of_subset (c.encodeSignedPair_subset_prod pos neg)
    (ZFSet.prod_mem_hereditarilyLt hΘ (c.groundZF_mem_hereditarilyLt hE)
      (tagPair_mem_hereditarilyLt hΘ))

/-- Whenever `ℵ₀ ≤ Θ` and `2 ^ #E < Θ`, `ZFSet.powerset (ZFSet.prod c.groundZF {negTag, posTag})`
belongs to `H_ Θ`. -/
theorem powerset_prod_groundZF_tags_mem_hereditarilyLt (c : GroundZFCoding E)
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) (h2E : (2 : Cardinal.{u}) ^ #E < Θ) :
    ZFSet.powerset (ZFSet.prod c.groundZF {negTag, posTag}) ∈ H_ Θ := by
  set P : ZFSet.{u} := ZFSet.prod c.groundZF {negTag, posTag}
  have hP_mem : P ∈ H_ Θ :=
    ZFSet.prod_mem_hereditarilyLt hΘ
      (c.groundZF_mem_hereditarilyLt ((Cardinal.cantor #E).trans h2E))
      (tagPair_mem_hereditarilyLt hΘ)
  have hP_card : P.card ≤ #E * 2 := by
    have h := card_prod_le c.groundZF {negTag, posTag}
    rwa [c.card_groundZF, ZFSet.card_pair_of_ne negTag_ne_posTag] at h
  have h2P : (2 : Cardinal.{u}) ^ P.card < Θ := by
    refine (Cardinal.power_le_power_left two_ne_zero hP_card).trans_lt ?_
    rcases lt_or_ge #E Cardinal.aleph0 with hfin | hinf
    · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hfin
      rw [hn, show (n : Cardinal.{u}) * 2 = ((n * 2 : ℕ) : Cardinal.{u}) by simp,
        Cardinal.power_natCast]
      have hnat : (2 : Cardinal.{u}) ^ (n * 2) < Cardinal.aleph0 := by
        simpa [Nat.cast_pow] using (Cardinal.natCast_lt_aleph0 (n := 2 ^ (n * 2)) :
          ((2 ^ (n * 2) : ℕ) : Cardinal.{u}) < Cardinal.aleph0)
      exact hnat.trans_le hΘ
    · have h2le : (2 : Cardinal.{u}) ≤ Cardinal.aleph0 := by
        exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := 2)).le
      rw [Cardinal.mul_eq_left hinf (h2le.trans hinf) two_ne_zero]; exact h2E
  rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_powerset]
  refine ZFSet.card_union_le.trans_lt (Cardinal.add_lt_of_lt hΘ ?_
    (ZFSet.mem_hereditarilyLt_iff.1 hP_mem))
  rw [ZFSet.card_powerset]; exact h2P

/-- Whenever `ℵ₀ ≤ Θ` and `2 ^ #E < Θ`, every encoded family of signed pairs
`c.encodeSignedFamily 𝒮` belongs to `H_ Θ`. -/
theorem encodeSignedFamily_mem_hereditarilyLt (c : GroundZFCoding E)
    (𝒮 : Set (Set α × Set α)) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    (h2E : (2 : Cardinal.{u}) ^ #E < Θ) : c.encodeSignedFamily 𝒮 ∈ H_ Θ :=
  ZFSet.mem_hereditarilyLt_of_subset (c.encodeSignedFamily_subset_powerset_prod 𝒮)
    (c.powerset_prod_groundZF_tags_mem_hereditarilyLt hΘ h2E)

/-- Whenever `ℵ₀ ≤ Θ` and `2 ^ #E < Θ`, the Kuratowski pair
`ZFSet.pair c.groundZF (c.encodeSignedFamily 𝒮)` encoding an oriented matroid on `E` belongs to
`H_ Θ`. -/
theorem pair_groundZF_encodeSignedFamily_mem_hereditarilyLt (c : GroundZFCoding E)
    (𝒮 : Set (Set α × Set α)) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    (h2E : (2 : Cardinal.{u}) ^ #E < Θ) :
    ZFSet.pair c.groundZF (c.encodeSignedFamily 𝒮) ∈ H_ Θ :=
  ZFSet.kuratowskiPair_mem_hereditarilyLt hΘ
    (c.groundZF_mem_hereditarilyLt ((Cardinal.cantor #E).trans h2E))
    (c.encodeSignedFamily_mem_hereditarilyLt 𝒮 hΘ h2E)

end GroundZFCoding

end SignedCoding

end Papers.arxiv_2406_12811
