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

public import PaperLib.SetTheory.CumulativeHierarchy.ElementarySubmodel
public import Papers.arxiv_2406_12811.Farkas
public import Papers.arxiv_2406_12811.ZFCoding

import PaperLib.SetTheory.CumulativeHierarchy.ElementaryChain

/-!
# Oriented Matroids in Elementary Submodels and Balance of Restrictions

This module connects finitary oriented matroids `(M, O)` to elementary submodels
`ℰ ≺ H_ Θ` (`ZFSet.IsElementarySubmodel ℰ (H_ Θ)`) via the ZFC function coding of signed sets in
`Papers.arxiv_2406_12811.ZFCoding`, proves that restricting a finitary binary balanced oriented
matroid to an elementary submodel `ℰ` with `ℰ.card.ord.toZFSet ⊆ ℰ` preserves balance, and
constructs an explicit uncountable finitary binary balanced oriented matroid benchmark.

Specifically:
1. **ZFC encoding of orientations and minor closure in `ℰ ≺ H_ Θ`**:
   `GroundZFCoding.encodeSignedSet`, `GroundZFCoding.encodeOrientationCircuits`,
   `GroundZFCoding.encodeSubMatroidOrientation`, and `GroundZFCoding.encodeOrientation` represent
   signed sets, signed circuit signatures, and oriented matroids inside `H_ Θ` whenever `ℵ₀ ≤ Θ`
   and `2 ^ #E < Θ` (in particular at `regularCodingBound E lam`). If `c.encodeOrientation O ∈ ℰ`,
   first-order unique definability recovers `c.encodeMatroid ∈ ℰ`; moreover, under a fixed ambient
   coding `c : GroundZFCoding E₀` (`M.E ⊆ E₀`), deleting or restricting by `c.decodeSet Z` for
   `Z ∈ ℰ` preserves membership of `c.encodeSubMatroidOrientation` in `ℰ` with no re-indexing.
2. **Balance permanence under elementary-submodel restriction**:
   For any finitary binary balanced oriented matroid `(M, O)` with `M.E ⊆ E₀`, ambient coding
   `c : GroundZFCoding E₀`, and elementary submodel `ℰ ≺ H_ Θ` (`ℵ₀ ≤ Θ`) satisfying
   `ℰ.card.ord.toZFSet ⊆ ℰ` and `c.encodeSubMatroidOrientation O ∈ ℰ`, the restricted orientation
   on `M.E ∩ c.decodeSet ℰ` (and, when `E₀ = M.E`, on `c.decodeSet ℰ`) is balanced. The proof
   applies the binary Farkas dichotomy to `(M ／ (R \ D.supp)) ＼ (D.supp \ {e₀})`, combining
   restricted cocircuit minimality in the positive-cocircuit branch with `ZFSet.posExtDomFamily`,
   Soukup's maximal pairwise disjoint cardinality theorem, and binary circuit–cocircuit inner-sum
   orthogonality in the positive-circuit branch.
3. **Uncountable balanced binary oriented matroid benchmark**:
   An explicit uncountable direct sum of `3`-element binary circuits over
   `(Cardinal.aleph 1).ord.ToType × Fin 3` (`uncountableTriangleMatroid` and
   `uncountableTriangleOrientation`) jointly inhabits `IsBinary`, `Loopless`, uncountable ground
   set, nonempty cocircuits, `IsBalanced`, `AdmitsDirectedCircuitPartition`, and proper countable
   elementary-submodel restriction hypotheses.

## Main declarations

* `GroundZFCoding.encodeSignedSet`, `GroundZFCoding.encodeOrientationCircuits`,
  `GroundZFCoding.encodeSubMatroidOrientation`, `GroundZFCoding.encodeOrientation`:
  ZFC encodings of signed sets, signed circuit families, submatroid orientations, and orientations.
* `GroundZFCoding.encodeOrientation_mem_hereditarilyLt`,
  `GroundZFCoding.encodeOrientation_mem_hereditarilyLt_regularCodingBound`,
  `exists_regular_hereditarilyLt_bound_orientation`: `H_ Θ` bounds for encoded orientations.
* `GroundZFCoding.encodeFamily_circuits_mem_of_encodeOrientationCircuits_mem`,
  `GroundZFCoding.encodeMatroid_mem_of_encodeOrientation_mem`,
  `GroundZFCoding.encodeSubMatroidOrientation_delete_mem`,
  `GroundZFCoding.encodeSubMatroidOrientation_delete_mem_of_encodeOrientation_mem`,
  `GroundZFCoding.encodeSubMatroidOrientation_restrict_mem`: submodel definability of the
  underlying matroid and minor closure under deletion and restriction.
* `isBalanced_restrict_inter_decodeSet_of_isElementarySubmodel`,
  `isBalanced_restrict_of_eq_inter_decodeSet`,
  `isBalanced_restrict_decodeSet_of_isElementarySubmodel`: preservation of balance when restricting
  a finitary binary balanced oriented matroid to an elementary submodel.
* `triCycleMatroid`, `triCycleOrientation`, `uncountableTriangleMatroid`,
  `uncountableTriangleOrientation`,
  `exists_uncountable_isBinary_isBalanced_admitsDirectedCircuitPartition`,
  `exists_uncountable_elementarySubmodel_restrict_isBalanced_witness`: explicit uncountable
  finitary binary balanced oriented matroid and joint elementary-submodel restriction witness.

## Source correspondence

* `subs: set theory`, `sec: oriented` (`GroundZFCoding.encodeSignedSet`,
  `GroundZFCoding.encodeOrientationCircuits`, `GroundZFCoding.encodeSubMatroidOrientation`,
  `GroundZFCoding.encodeOrientation`, `GroundZFCoding.encodeOrientation_mem_hereditarilyLt`,
  `GroundZFCoding.encodeMatroid_mem_of_encodeOrientation_mem`,
  `GroundZFCoding.encodeSubMatroidOrientation_delete_mem`,
  `exists_regular_hereditarilyLt_bound_orientation`)
* `sec: oriented`, `lem: restrict balanced`
  (`isBalanced_restrict_inter_decodeSet_of_isElementarySubmodel`,
  `isBalanced_restrict_of_eq_inter_decodeSet`,
  `isBalanced_restrict_decodeSet_of_isElementarySubmodel`)
* `sec: oriented`, `thm: poscirc partition`
  (`uncountableTriangleMatroid`, `uncountableTriangleOrientation`,
  `exists_uncountable_isBinary_isBalanced_admitsDirectedCircuitPartition`,
  `exists_uncountable_elementarySubmodel_restrict_isBalanced_witness`)

## Formalization Notes

None.
-/

public section

universe u

open Matroid Set Function
open scoped Cardinal ZFSet

namespace Papers.arxiv_2406_12811

/-! ### 1. ZFC Encoding of Signed Sets, Orientations, and Elementary-Submodel Minor Closure -/

section OrientationCoding

variable {α : Type u}

private lemma singleton_mem_pair_iff {x y t : ZFSet.{u}} :
    ({x} : ZFSet.{u}) ∈ ZFSet.pair y t ↔ x = y := by
  rw [ZFSet.pair, ZFSet.mem_pair]
  refine ⟨?_, fun h ↦ Or.inl (by rw [h])⟩
  rintro (h1 | h2)
  · exact ZFSet.singleton_inj.mp h1
  · exact (ZFSet.mem_singleton.mp (h2 ▸ ZFSet.mem_pair.mpr (Or.inl rfl))).symm

namespace GroundZFCoding

section SignedSetCoding

variable {E : Set α}

/-- Encoding of the full ground set `E` under `c : GroundZFCoding E` equals `c.groundZF`. -/
@[simp, grind =]
theorem encodeSet_self (c : GroundZFCoding E) : c.encodeSet E = c.groundZF := by
  ext z
  simp only [c.mem_encodeSet_iff, c.mem_groundZF_iff]
  exact ⟨fun ⟨e, _, hz⟩ ↦ ⟨e, hz⟩, fun ⟨e, hz⟩ ↦ ⟨e, e.2, hz⟩⟩

/-- ZFC encoding of a signed set `X : SignedSet α` on `E` via `c.encodeSignedPair X.pos X.neg`. -/
noncomputable def encodeSignedSet (c : GroundZFCoding E) (X : SignedSet α) : ZFSet.{u} :=
  c.encodeSignedPair X.pos X.neg

/-- Unfolding equation for `GroundZFCoding.encodeSignedSet`. -/
theorem encodeSignedSet_def (c : GroundZFCoding E) (X : SignedSet α) :
    c.encodeSignedSet X = c.encodeSignedPair X.pos X.neg := by rfl

@[simp, grind =]
theorem encodeSignedSet_zero (c : GroundZFCoding E) : c.encodeSignedSet 0 = ∅ := by
  rw [encodeSignedSet_def, SignedSet.zero_pos, SignedSet.zero_neg, c.encodeSignedPair_empty_empty]

/-- Membership characterization for `c.encodeSignedSet X`. -/
theorem mem_encodeSignedSet_iff (c : GroundZFCoding E) {X : SignedSet α} {p : ZFSet.{u}} :
    p ∈ c.encodeSignedSet X ↔
      ∃ e : E, ((e : α) ∈ X.pos ∧ p = ZFSet.pair (c.elemZF e) posTag) ∨
        ((e : α) ∈ X.neg ∧ p = ZFSet.pair (c.elemZF e) negTag) := by
  rw [encodeSignedSet_def, c.mem_encodeSignedPair_iff_of_disjoint X.disjoint]

@[simp, grind =]
theorem pair_posTag_mem_encodeSignedSet_iff (c : GroundZFCoding E) {X : SignedSet α} {e : E} :
    ZFSet.pair (c.elemZF e) posTag ∈ c.encodeSignedSet X ↔ (e : α) ∈ X.pos :=
  c.pair_posTag_mem_encodeSignedPair_iff

@[simp, grind =]
theorem pair_negTag_mem_encodeSignedSet_iff (c : GroundZFCoding E) {X : SignedSet α} {e : E} :
    ZFSet.pair (c.elemZF e) negTag ∈ c.encodeSignedSet X ↔ (e : α) ∈ X.neg := by
  rw [encodeSignedSet_def, c.pair_negTag_mem_encodeSignedPair_iff, X.disjoint.symm.sdiff_eq_left]

@[simp, grind =]
theorem decodeSignedPos_encodeSignedSet (c : GroundZFCoding E) (X : SignedSet α) :
    c.decodeSignedPos (c.encodeSignedSet X) = X.pos ∩ E :=
  c.decodeSignedPos_encodeSignedPair X.pos X.neg

theorem decodeSignedPos_encodeSignedSet_of_subset (c : GroundZFCoding E) {X : SignedSet α}
    (hX : X.supp ⊆ E) : c.decodeSignedPos (c.encodeSignedSet X) = X.pos :=
  c.decodeSignedPos_encodeSignedPair_of_subset (X.pos_subset_supp.trans hX) X.neg

@[simp, grind =]
theorem decodeSignedNeg_encodeSignedSet (c : GroundZFCoding E) (X : SignedSet α) :
    c.decodeSignedNeg (c.encodeSignedSet X) = X.neg ∩ E := by
  rw [encodeSignedSet_def, c.decodeSignedNeg_encodeSignedPair, X.disjoint.symm.sdiff_eq_left]

theorem decodeSignedNeg_encodeSignedSet_of_subset (c : GroundZFCoding E) {X : SignedSet α}
    (hX : X.supp ⊆ E) : c.decodeSignedNeg (c.encodeSignedSet X) = X.neg :=
  c.decodeSignedNeg_encodeSignedPair_of_disjoint_subset X.disjoint (X.neg_subset_supp.trans hX)

/-- Injectivity of `c.encodeSignedSet` on signed sets supported inside `E`. -/
theorem encodeSignedSet_eq_encodeSignedSet_iff_of_subset (c : GroundZFCoding E)
    {X Y : SignedSet α} (hX : X.supp ⊆ E) (hY : Y.supp ⊆ E) :
    c.encodeSignedSet X = c.encodeSignedSet Y ↔ X = Y := by
  rw [encodeSignedSet_def, encodeSignedSet_def,
    c.encodeSignedPair_eq_encodeSignedPair_iff_of_disjoint_subset
      (X.pos_subset_supp.trans hX) (X.neg_subset_supp.trans hX) X.disjoint
      (Y.pos_subset_supp.trans hY) (Y.neg_subset_supp.trans hY) Y.disjoint,
    SignedSet.ext_iff]

/-- Restricting a signed set to `c.decodeSet Z` corresponds to intersecting its ZFC code with
`ZFSet.prod Z {negTag, posTag}`. -/
theorem encodeSignedSet_restrict (c : GroundZFCoding E) (X : SignedSet α) (Z : ZFSet.{u}) :
    c.encodeSignedSet (X.restrict (c.decodeSet Z)) =
      c.encodeSignedSet X ∩ ZFSet.prod Z {negTag, posTag} :=
  c.encodeSignedPair_inter_prod_tags X.pos X.neg Z

/-- Deleting `c.decodeSet Z` from a signed set corresponds to subtracting
`ZFSet.prod Z {negTag, posTag}` from its ZFC code. -/
theorem encodeSignedSet_sdiff (c : GroundZFCoding E) (X : SignedSet α) (Z : ZFSet.{u}) :
    c.encodeSignedSet (X.sdiff (c.decodeSet Z)) =
      c.encodeSignedSet X \ ZFSet.prod Z {negTag, posTag} :=
  c.encodeSignedPair_sdiff_prod_tags X.pos X.neg Z

/-- Encoding a disjoint union of signed sets equals the ZFC union of their encodings. -/
@[simp]
theorem encodeSignedSet_disjUnion (c : GroundZFCoding E) (X Y : SignedSet α)
    (h : Disjoint X.supp Y.supp) :
    c.encodeSignedSet (X.disjUnion Y h) = c.encodeSignedSet X ∪ c.encodeSignedSet Y := by
  ext p
  simp only [ZFSet.mem_union, c.mem_encodeSignedSet_iff, SignedSet.disjUnion_pos,
    SignedSet.disjUnion_neg_set, Set.mem_union]
  constructor
  · rintro ⟨e, ⟨hp | hp, rfl⟩ | ⟨hn | hn, rfl⟩⟩
    · exact Or.inl ⟨e, Or.inl ⟨hp, rfl⟩⟩
    · exact Or.inr ⟨e, Or.inl ⟨hp, rfl⟩⟩
    · exact Or.inl ⟨e, Or.inr ⟨hn, rfl⟩⟩
    · exact Or.inr ⟨e, Or.inr ⟨hn, rfl⟩⟩
  · rintro (⟨e, ⟨hp, rfl⟩ | ⟨hn, rfl⟩⟩ | ⟨e, ⟨hp, rfl⟩ | ⟨hn, rfl⟩⟩)
    · exact ⟨e, Or.inl ⟨Or.inl hp, rfl⟩⟩
    · exact ⟨e, Or.inr ⟨Or.inl hn, rfl⟩⟩
    · exact ⟨e, Or.inl ⟨Or.inr hp, rfl⟩⟩
    · exact ⟨e, Or.inr ⟨Or.inr hn, rfl⟩⟩

/-- Whenever `ℵ₀ ≤ Θ` and `#E < Θ`, every encoded signed set `c.encodeSignedSet X` lies in `H_ Θ`.
-/
theorem encodeSignedSet_mem_hereditarilyLt (c : GroundZFCoding E) (X : SignedSet α)
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) (hE : #E < Θ) :
    c.encodeSignedSet X ∈ H_ Θ :=
  c.encodeSignedPair_mem_hereditarilyLt X.pos X.neg hΘ hE

/-- Any finitely supported signed set `X` with `X.supp ⊆ c.decodeSet ℰ` has its ZFC encoding
`c.encodeSignedSet X` inside the elementary submodel `ℰ ≺ H_ Θ` (`ℵ₀ ≤ Θ`). -/
theorem encodeSignedSet_mem_of_finite_of_subset_decodeSet (c : GroundZFCoding E)
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) {ℰ : ZFSet.{u}}
    (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ)) {X : SignedSet α} (hfin : X.supp.Finite)
    (hsub : X.supp ⊆ c.decodeSet ℰ) : c.encodeSignedSet X ∈ ℰ := by
  have hpos_mem : posTag.{u} ∈ ℰ := by rw [posTag_def]; simpa using hℰ.nat_toZFSet_mem hΘ 1
  have hneg_mem : negTag.{u} ∈ ℰ := by rw [negTag_def]; simpa using hℰ.nat_toZFSet_mem hΘ 0
  have hW_sub_ℰ : c.encodeSignedSet X ⊆ ℰ := fun p hp ↦ by
    obtain ⟨e, ⟨hepos, rfl⟩ | ⟨heneg, rfl⟩⟩ := c.mem_encodeSignedSet_iff.mp hp
    · exact hℰ.kuratowskiPair_mem hΘ
        (c.mem_decodeSet_of_mem.mp (hsub (X.pos_subset_supp hepos))) hpos_mem
    · exact hℰ.kuratowskiPair_mem hΘ
        (c.mem_decodeSet_of_mem.mp (hsub (X.neg_subset_supp heneg))) hneg_mem
  have hXE : X.supp ⊆ E := hsub.trans (c.decodeSet_subset ℰ)
  let fPos : ↥X.pos → ZFSet.{u} := fun x ↦
    ZFSet.pair (c.elemZF ⟨x.1, hXE (X.pos_subset_supp x.2)⟩) posTag
  let fNeg : ↥X.neg → ZFSet.{u} := fun x ↦
    ZFSet.pair (c.elemZF ⟨x.1, hXE (X.neg_subset_supp x.2)⟩) negTag
  have hset_sub : (c.encodeSignedSet X : Set ZFSet.{u}) ⊆ range fPos ∪ range fNeg := fun p hp ↦ by
    obtain ⟨e, ⟨hepos, rfl⟩ | ⟨heneg, rfl⟩⟩ := c.mem_encodeSignedSet_iff.mp hp
    · exact Or.inl ⟨⟨e.1, hepos⟩, rfl⟩
    · exact Or.inr ⟨⟨e.1, heneg⟩, rfl⟩
  have _ : Finite ↥X.pos := (hfin.subset X.pos_subset_supp).to_subtype
  have _ : Finite ↥X.neg := (hfin.subset X.neg_subset_supp).to_subtype
  have hset_fin : (c.encodeSignedSet X : Set ZFSet.{u}).Finite :=
    ((Set.finite_range fPos).union (Set.finite_range fNeg)).subset hset_sub
  have hsep_eq : (H_ Θ).sep (· ∈ (c.encodeSignedSet X : Set ZFSet.{u})) = c.encodeSignedSet X := by
    ext z
    simp only [ZFSet.mem_sep, SetLike.mem_coe, and_iff_right_iff_imp]
    exact fun hz ↦ hℰ.subset (hW_sub_ℰ hz)
  exact hsep_eq ▸ hℰ.sep_mem_of_finite_subset hΘ hset_fin fun _ hz ↦ hW_sub_ℰ hz

end SignedSetCoding

section OrientationDefs

variable {E₀ : Set α} {M : Matroid α}

/-- ZFC encoding `{c.encodeSignedSet C | C ∈ O.circuits}` of the signed circuit signature of an
orientation `O : M.Orientation` relative to a ground-set coding `c : GroundZFCoding E₀`. -/
noncomputable def encodeOrientationCircuits (c : GroundZFCoding E₀) (O : M.Orientation) :
    ZFSet.{u} :=
  c.encodeSignedFamily {(C.pos, C.neg) | C ∈ O.circuits}

/-- Unfolding equation for `GroundZFCoding.encodeOrientationCircuits`. -/
theorem encodeOrientationCircuits_def (c : GroundZFCoding E₀) (O : M.Orientation) :
    c.encodeOrientationCircuits O = c.encodeSignedFamily {(C.pos, C.neg) | C ∈ O.circuits} := by
  rfl

@[simp, grind =]
theorem mem_encodeOrientationCircuits_iff (c : GroundZFCoding E₀) {O : M.Orientation}
    {W : ZFSet.{u}} :
    W ∈ c.encodeOrientationCircuits O ↔ ∃ C ∈ O.circuits, c.encodeSignedSet C = W := by
  rw [encodeOrientationCircuits_def, c.mem_encodeSignedFamily_iff]
  exact ⟨fun ⟨_, ⟨C, hC, rfl⟩, hW⟩ ↦ ⟨C, hC, hW⟩,
    fun ⟨C, hC, hW⟩ ↦ ⟨(C.pos, C.neg), ⟨C, hC, rfl⟩, hW⟩⟩

theorem encodeSignedSet_mem_encodeOrientationCircuits_iff (c : GroundZFCoding E₀)
    (hME : M.E ⊆ E₀) {O : M.Orientation} {X : SignedSet α} (hX : X.supp ⊆ E₀) :
    c.encodeSignedSet X ∈ c.encodeOrientationCircuits O ↔ X ∈ O.circuits := by
  rw [c.mem_encodeOrientationCircuits_iff]
  refine ⟨fun ⟨C, hC, heq⟩ ↦ ?_, fun hX' ↦ ⟨X, hX', rfl⟩⟩
  have hCE₀ : C.supp ⊆ E₀ := (O.isCircuit_of_mem hC).subset_ground.trans hME
  rwa [← (c.encodeSignedSet_eq_encodeSignedSet_iff_of_subset hCE₀ hX).mp heq]

/-- Whenever `ℵ₀ ≤ Θ` and `2 ^ #E₀ < Θ`, `c.encodeOrientationCircuits O ∈ H_ Θ`. -/
theorem encodeOrientationCircuits_mem_hereditarilyLt (c : GroundZFCoding E₀) (O : M.Orientation)
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) (h2E : (2 : Cardinal.{u}) ^ #E₀ < Θ) :
    c.encodeOrientationCircuits O ∈ H_ Θ :=
  c.encodeSignedFamily_mem_hereditarilyLt _ hΘ h2E

/-- Separating `c.encodeOrientationCircuits O` by exclusion of first coordinates in `Z` yields the
encoded signed circuits of the deletion `O.delete (c.decodeSet Z)`. -/
theorem encodeOrientationCircuits_delete [M.Finitary] (c : GroundZFCoding E₀) (hME : M.E ⊆ E₀)
    (O : M.Orientation) (Z : ZFSet.{u}) :
    (c.encodeOrientationCircuits O).sep (fun W ↦ ∀ p ∈ W, ∀ e ∈ Z, ∀ s, p ≠ ZFSet.pair e s) =
      c.encodeOrientationCircuits (O.delete (c.decodeSet Z)) := by
  ext W
  simp only [ZFSet.mem_sep, c.mem_encodeOrientationCircuits_iff, O.mem_delete_circuits_iff]
  constructor
  · rintro ⟨⟨C, hC, rfl⟩, hno⟩
    have hCE₀ : C.supp ⊆ E₀ := (O.isCircuit_of_mem hC).subset_ground.trans hME
    refine ⟨C, ⟨hC, disjoint_left.mpr fun a haC haZ ↦ ?_⟩, rfl⟩
    let ea : E₀ := ⟨a, hCE₀ haC⟩
    have heaZ : c.elemZF ea ∈ Z := c.mem_decodeSet_of_mem.mp haZ
    rcases haC with hapos | haneg
    · exact hno _ ((c.pair_posTag_mem_encodeSignedSet_iff (e := ea)).mpr hapos) _ heaZ posTag rfl
    · exact hno _ ((c.pair_negTag_mem_encodeSignedSet_iff (e := ea)).mpr haneg) _ heaZ negTag rfl
  · rintro ⟨C, ⟨hC, hdisj⟩, rfl⟩
    refine ⟨⟨C, hC, rfl⟩, fun p hp z hzZ s hp_eq ↦ ?_⟩
    obtain ⟨ea, ⟨hapos, rfl⟩ | ⟨haneg, rfl⟩⟩ := c.mem_encodeSignedSet_iff.mp hp
    · exact disjoint_left.mp hdisj (C.pos_subset_supp hapos)
        (c.mem_decodeSet_of_mem.mpr ((ZFSet.pair_inj.mp hp_eq).1 ▸ hzZ))
    · exact disjoint_left.mp hdisj (C.neg_subset_supp haneg)
        (c.mem_decodeSet_of_mem.mpr ((ZFSet.pair_inj.mp hp_eq).1 ▸ hzZ))

/-- Separating `c.encodeOrientationCircuits O` by first-coordinate membership in `Z` yields the
encoded signed circuits of `O.restrict` on `M.E ∩ c.decodeSet Z`. -/
theorem encodeOrientationCircuits_restrict [M.Finitary] (c : GroundZFCoding E₀) (hME : M.E ⊆ E₀)
    (O : M.Orientation) (Z : ZFSet.{u}) :
    (c.encodeOrientationCircuits O).sep (fun W ↦ ∀ p ∈ W, ∃ e ∈ Z, ∃ s, p = ZFSet.pair e s) =
      c.encodeOrientationCircuits
        (O.restrict (inter_subset_left : M.E ∩ c.decodeSet Z ⊆ M.E)) := by
  ext W
  simp only [ZFSet.mem_sep, c.mem_encodeOrientationCircuits_iff, O.mem_restrict_circuits_iff]
  constructor
  · rintro ⟨⟨C, hC, rfl⟩, hall⟩
    have hCE : C.supp ⊆ M.E := (O.isCircuit_of_mem hC).subset_ground
    refine ⟨C, ⟨hC, fun a haC ↦ ⟨hCE haC, ?_⟩⟩, rfl⟩
    let ea : E₀ := ⟨a, hME (hCE haC)⟩
    rcases haC with hapos | haneg
    · obtain ⟨z, hzZ, _, hp_eq⟩ :=
        hall _ ((c.pair_posTag_mem_encodeSignedSet_iff (e := ea)).mpr hapos)
      exact c.mem_decodeSet_of_mem.mpr ((ZFSet.pair_inj.mp hp_eq).1.symm ▸ hzZ)
    · obtain ⟨z, hzZ, _, hp_eq⟩ :=
        hall _ ((c.pair_negTag_mem_encodeSignedSet_iff (e := ea)).mpr haneg)
      exact c.mem_decodeSet_of_mem.mpr ((ZFSet.pair_inj.mp hp_eq).1.symm ▸ hzZ)
  · rintro ⟨C, ⟨hC, hsub⟩, rfl⟩
    refine ⟨⟨C, hC, rfl⟩, fun p hp ↦ ?_⟩
    obtain ⟨ea, ⟨hapos, rfl⟩ | ⟨haneg, rfl⟩⟩ := c.mem_encodeSignedSet_iff.mp hp
    · exact ⟨c.elemZF ea, c.mem_decodeSet_of_mem.mp (hsub (C.pos_subset_supp hapos)).2,
        posTag, rfl⟩
    · exact ⟨c.elemZF ea, c.mem_decodeSet_of_mem.mp (hsub (C.neg_subset_supp haneg)).2,
        negTag, rfl⟩

/-- ZFC encoding `⟨c.encodeSet M.E, c.encodeOrientationCircuits O⟩` of an orientation `O` of a
matroid `M` relative to an ambient ground-set coding `c : GroundZFCoding E₀`. -/
noncomputable def encodeSubMatroidOrientation (c : GroundZFCoding E₀) (O : M.Orientation) :
    ZFSet.{u} :=
  ZFSet.pair (c.encodeSet M.E) (c.encodeOrientationCircuits O)

/-- Unfolding equation for `GroundZFCoding.encodeSubMatroidOrientation`. -/
theorem encodeSubMatroidOrientation_def (c : GroundZFCoding E₀) (O : M.Orientation) :
    c.encodeSubMatroidOrientation O =
      ZFSet.pair (c.encodeSet M.E) (c.encodeOrientationCircuits O) := by rfl

/-- Whenever `ℵ₀ ≤ Θ` and `2 ^ #E₀ < Θ`, `c.encodeSubMatroidOrientation O ∈ H_ Θ`. -/
theorem encodeSubMatroidOrientation_mem_hereditarilyLt (c : GroundZFCoding E₀) (O : M.Orientation)
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) (h2E : (2 : Cardinal.{u}) ^ #E₀ < Θ) :
    c.encodeSubMatroidOrientation O ∈ H_ Θ :=
  ZFSet.kuratowskiPair_mem_hereditarilyLt hΘ
    (c.encodeSet_mem_hereditarilyLt M.E ((Cardinal.cantor #E₀).trans h2E))
    (c.encodeOrientationCircuits_mem_hereditarilyLt O hΘ h2E)

/-- ZFC encoding `⟨c.groundZF, c.encodeOrientationCircuits O⟩` of an orientation `O : M.Orientation`
under a coding `c : GroundZFCoding M.E` of `M.E`. -/
noncomputable def encodeOrientation (c : GroundZFCoding M.E) (O : M.Orientation) : ZFSet.{u} :=
  ZFSet.pair c.groundZF (c.encodeOrientationCircuits O)

/-- Unfolding equation for `GroundZFCoding.encodeOrientation`. -/
theorem encodeOrientation_def (c : GroundZFCoding M.E) (O : M.Orientation) :
    c.encodeOrientation O = ZFSet.pair c.groundZF (c.encodeOrientationCircuits O) := by rfl

/-- When `E₀ = M.E`, `c.encodeSubMatroidOrientation O` coincides with `c.encodeOrientation O`. -/
@[simp]
theorem encodeSubMatroidOrientation_eq_encodeOrientation (c : GroundZFCoding M.E)
    (O : M.Orientation) :
    c.encodeSubMatroidOrientation O = c.encodeOrientation O := by
  rw [encodeSubMatroidOrientation_def, encodeOrientation_def, c.encodeSet_self]

/-- Whenever `ℵ₀ ≤ Θ` and `2 ^ #M.E < Θ`, the encoded orientation `c.encodeOrientation O` lies in
`H_ Θ`. -/
theorem encodeOrientation_mem_hereditarilyLt (c : GroundZFCoding M.E) (O : M.Orientation)
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) (h2E : (2 : Cardinal.{u}) ^ #M.E < Θ) :
    c.encodeOrientation O ∈ H_ Θ :=
  c.encodeSubMatroidOrientation_eq_encodeOrientation O ▸
    c.encodeSubMatroidOrientation_mem_hereditarilyLt O hΘ h2E

/-- At `Θ = regularCodingBound M.E lam`, `c.encodeOrientation O` belongs to `H_ Θ`. -/
theorem encodeOrientation_mem_hereditarilyLt_regularCodingBound (c : GroundZFCoding M.E)
    (O : M.Orientation) (lam : Cardinal.{u}) :
    c.encodeOrientation O ∈ H_ (regularCodingBound M.E lam) :=
  c.encodeOrientation_mem_hereditarilyLt O
    (aleph0_lt_regularCodingBound M.E lam).le (two_power_mk_lt_regularCodingBound M.E lam)

private lemma mem_encodeSet_supp_iff_exists_singleton_mem (c : GroundZFCoding E₀)
    {X : SignedSet α} {x : ZFSet.{u}} :
    x ∈ c.encodeSet X.supp ↔ ∃ p ∈ c.encodeSignedSet X, ({x} : ZFSet.{u}) ∈ p := by
  constructor
  · intro hx
    obtain ⟨e, hesupp, rfl⟩ := c.mem_encodeSet_iff.mp hx
    rcases hesupp with hepos | heneg
    · exact ⟨_, c.pair_posTag_mem_encodeSignedSet_iff.mpr hepos, singleton_mem_pair_iff.mpr rfl⟩
    · exact ⟨_, c.pair_negTag_mem_encodeSignedSet_iff.mpr heneg, singleton_mem_pair_iff.mpr rfl⟩
  · rintro ⟨p, hp, hxp⟩
    obtain ⟨e, ⟨hepos, rfl⟩ | ⟨heneg, rfl⟩⟩ := c.mem_encodeSignedSet_iff.mp hp
    · rw [singleton_mem_pair_iff.mp hxp]
      exact c.elemZF_mem_encodeSet_iff.mpr (X.pos_subset_supp hepos)
    · rw [singleton_mem_pair_iff.mp hxp]
      exact c.elemZF_mem_encodeSet_iff.mpr (X.neg_subset_supp heneg)

private lemma encodeFamily_circuits_mem_hereditarilyLt_of_encodeOrientationCircuits_mem
    (c : GroundZFCoding E₀) (hME : M.E ⊆ E₀) {O : M.Orientation} {Θ : Cardinal.{u}}
    (hΘ : Cardinal.aleph0 ≤ Θ) (h𝒪 : c.encodeOrientationCircuits O ∈ H_ Θ) :
    c.encodeFamily {C | M.IsCircuit C} ∈ H_ Θ := by
  let 𝒪_z := c.encodeOrientationCircuits O
  let 𝒞_z := c.encodeFamily {C | M.IsCircuit C}
  have h𝒞_eq_range : 𝒞_z = ZFSet.range (fun W : Shrink.{u} 𝒪_z ↦
      (⋃₀ (⋃₀ ((equivShrink 𝒪_z).symm W).1)).sep
        (fun x ↦ ∃ p ∈ ((equivShrink 𝒪_z).symm W).1, ({x} : ZFSet.{u}) ∈ p)) := by
    ext z
    simp only [𝒞_z, c.mem_encodeFamily_iff, Set.mem_ofPred_eq, ZFSet.mem_range]
    constructor
    · rintro ⟨C, hC, _, rfl⟩
      obtain ⟨X, hX, rfl⟩ := O.exists_mem_circuits hC
      let W : 𝒪_z := ⟨c.encodeSignedSet X, c.mem_encodeOrientationCircuits_iff.mpr ⟨X, hX, rfl⟩⟩
      refine ⟨equivShrink 𝒪_z W, ?_⟩
      simp only [Equiv.symm_apply_apply]
      ext x
      rw [ZFSet.mem_sep, c.mem_encodeSet_supp_iff_exists_singleton_mem]
      exact ⟨And.right, fun ⟨p, hp, hxp⟩ ↦ ⟨ZFSet.mem_sUnion.mpr ⟨{x},
        ZFSet.mem_sUnion.mpr ⟨p, hp, hxp⟩, ZFSet.mem_singleton.mpr rfl⟩, p, hp, hxp⟩⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨X, hX, hW⟩ := c.mem_encodeOrientationCircuits_iff.mp ((equivShrink 𝒪_z).symm w).2
      have hX_circ : M.IsCircuit X.supp := O.isCircuit_of_mem hX
      refine ⟨X.supp, hX_circ, hX_circ.subset_ground.trans hME, ?_⟩
      ext x
      rw [ZFSet.mem_sep, ← hW, c.mem_encodeSet_supp_iff_exists_singleton_mem]
      exact ⟨fun ⟨p, hp, hxp⟩ ↦ ⟨ZFSet.mem_sUnion.mpr ⟨{x},
        ZFSet.mem_sUnion.mpr ⟨p, hp, hxp⟩, ZFSet.mem_singleton.mpr rfl⟩, p, hp, hxp⟩, And.right⟩
  let T : ZFSet.{u} := 𝒞_z ∪ 𝒪_z.transitiveClosure
  have htc_tr := ZFSet.isTransitive_transitiveClosure 𝒪_z
  have hT_trans : T.IsTransitive := fun y hy x hx ↦ (ZFSet.mem_union.mp hy).elim
    (fun hy𝒞 ↦ by
      obtain ⟨C, hC, _, rfl⟩ := c.mem_encodeFamily_iff.mp hy𝒞
      obtain ⟨X, hX, rfl⟩ := O.exists_mem_circuits hC
      obtain ⟨p, hp, hxp⟩ := c.mem_encodeSet_supp_iff_exists_singleton_mem.mp hx
      have hW𝒪 : c.encodeSignedSet X ∈ 𝒪_z :=
        c.mem_encodeOrientationCircuits_iff.mpr ⟨X, hX, rfl⟩
      exact ZFSet.mem_union.mpr (Or.inr (htc_tr.mem_trans (ZFSet.mem_singleton.mpr rfl)
        (htc_tr.mem_trans hxp (htc_tr.mem_trans hp (ZFSet.mem_transitiveClosure_of_mem hW𝒪))))))
    (fun hy𝒪 ↦ ZFSet.mem_union.mpr (Or.inr (htc_tr.mem_trans hx hy𝒪)))
  have h𝒞_card : 𝒞_z.card < Θ := by
    rw [h𝒞_eq_range]
    exact (Cardinal.lift_le.mp ZFSet.lift_card_range_le.{u, u}).trans_lt
      (ZFSet.card_lt_of_mem_hereditarilyLt h𝒪)
  exact ZFSet.mem_hereditarilyLt_iff.mpr
    ((ZFSet.card_mono (ZFSet.transitiveClosure_subset hT_trans
      (fun _ h ↦ ZFSet.mem_union.mpr (Or.inl h)))).trans_lt
      (ZFSet.card_union_le.trans_lt
        (Cardinal.add_lt_of_lt hΘ h𝒞_card (ZFSet.mem_hereditarilyLt_iff.mp h𝒪))))

/-- If `ℵ₀ ≤ Θ`, `ℰ ≺ H_ Θ`, `M.E ⊆ E₀`, and `c.encodeOrientationCircuits O ∈ ℰ`, then the encoded
underlying circuit family `c.encodeFamily {C | M.IsCircuit C}` also belongs to `ℰ`. -/
theorem encodeFamily_circuits_mem_of_encodeOrientationCircuits_mem (c : GroundZFCoding E₀)
    (hME : M.E ⊆ E₀) {O : M.Orientation} {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {ℰ : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (h𝒪 : c.encodeOrientationCircuits O ∈ ℰ) :
    c.encodeFamily {C | M.IsCircuit C} ∈ ℰ := by
  let 𝒪_z := c.encodeOrientationCircuits O
  let 𝒞_z := c.encodeFamily {C | M.IsCircuit C}
  have h𝒪H : 𝒪_z ∈ H_ Θ := hℰ.subset h𝒪
  have h𝒞H : 𝒞_z ∈ H_ Θ :=
    c.encodeFamily_circuits_mem_hereditarilyLt_of_encodeOrientationCircuits_mem hME hΘ h𝒪H
  have htr := ZFSet.isTransitive_hereditarilyLt Θ
  refine hℰ.mem_of_definable_unique
    (ZFSet.definable_forall (ZFSet.definable_iff
      (ZFSet.definable_mem (Fin.last 1) (Fin.castSucc 0))
      (ZFSet.definable_exists (ZFSet.definable_and
        (ZFSet.definable_mem_const (Fin.last 2) h𝒪H h𝒪)
        (ZFSet.definable_forall (ZFSet.definable_iff
          (ZFSet.definable_mem (Fin.last 3) (Fin.castSucc (Fin.castSucc (Fin.last 1))))
          (ZFSet.definable_bex_mem (Fin.castSucc (Fin.last 2))
            (ZFSet.definable_bex_mem (Fin.last 4)
              (ZFSet.definable_forall (ZFSet.definable_iff
                (ZFSet.definable_mem (Fin.last 6) (Fin.castSucc (Fin.last 5)))
                (ZFSet.definable_coe_eq (Fin.last 6)
                  (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 3)))))))))))))))
    h𝒞H fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  have hmem_char : ∀ z : (H_ Θ).toSubstructure, z.1 ∈ 𝒞_z ↔
      ∃ W : (H_ Θ).toSubstructure, W.1 ∈ 𝒪_z ∧ ∀ x : (H_ Θ).toSubstructure,
        x.1 ∈ z.1 ↔ ∃ p, ∃ _ : p ∈ W.1, ∃ u, ∃ _ : u ∈ p,
          ∀ t : (H_ Θ).toSubstructure, t.1 ∈ u ↔ t.1 = x.1 := by
    intro z
    constructor
    · intro hz𝒞
      obtain ⟨C, hC, _, hCz⟩ := c.mem_encodeFamily_iff.mp hz𝒞
      obtain ⟨X, hX, rfl⟩ := O.exists_mem_circuits hC
      have hW𝒪 : c.encodeSignedSet X ∈ 𝒪_z :=
        c.mem_encodeOrientationCircuits_iff.mpr ⟨X, hX, rfl⟩
      refine ⟨⟨c.encodeSignedSet X, htr.mem_trans hW𝒪 h𝒪H⟩, hW𝒪, fun x ↦ ?_⟩
      rw [← hCz, c.mem_encodeSet_supp_iff_exists_singleton_mem]
      exact ⟨fun ⟨p, hp, hxp⟩ ↦ ⟨p, hp, {x.1}, hxp, fun _ ↦ ZFSet.mem_singleton⟩,
        fun ⟨p, hp, u, hu, htu⟩ ↦ by
          have huH : u ∈ H_ Θ := htr.mem_trans hu (htr.mem_trans hp (htr.mem_trans hW𝒪 h𝒪H))
          have hu_eq : u = {x.1} :=
            ((ZFSet.instIsTransitiveClassHereditarilyLt Θ).forall_mem_iff_eq_iff_eq_singleton
              x.2 huH).mp fun w hwH ↦ htu ⟨w, hwH⟩
          exact ⟨p, hp, hu_eq ▸ hu⟩⟩
    · rintro ⟨W, hW𝒪, hx_iff⟩
      obtain ⟨X, hX, hXW⟩ := c.mem_encodeOrientationCircuits_iff.mp hW𝒪
      have hX_circ : M.IsCircuit X.supp := O.isCircuit_of_mem hX
      have hXE₀ : X.supp ⊆ E₀ := hX_circ.subset_ground.trans hME
      have hz_eq : z.1 = c.encodeSet X.supp := by
        ext w
        constructor
        · intro hwz
          have hwH : w ∈ H_ Θ := htr.mem_trans hwz z.2
          obtain ⟨p, hp, u, hu, htu⟩ := (hx_iff ⟨w, hwH⟩).mp hwz
          have huH : u ∈ H_ Θ := htr.mem_trans hu (htr.mem_trans hp W.2)
          have hu_eq : u = {w} :=
            ((ZFSet.instIsTransitiveClassHereditarilyLt Θ).forall_mem_iff_eq_iff_eq_singleton
              hwH huH).mp fun y hyH ↦ htu ⟨y, hyH⟩
          exact c.mem_encodeSet_supp_iff_exists_singleton_mem.mpr ⟨p, hXW.symm ▸ hp, hu_eq ▸ hu⟩
        · intro hwX
          obtain ⟨p, hp, hwp⟩ := c.mem_encodeSet_supp_iff_exists_singleton_mem.mp hwX
          have hpW : p ∈ W.1 := hXW ▸ hp
          have hwH : w ∈ H_ Θ := htr.mem_trans (ZFSet.mem_singleton.mpr rfl)
            (htr.mem_trans hwp (htr.mem_trans hpW W.2))
          exact (hx_iff ⟨w, hwH⟩).mpr ⟨p, hpW, {w}, hwp, fun _ ↦ ZFSet.mem_singleton⟩
      exact hz_eq ▸ (c.encodeSet_mem_encodeFamily_iff hXE₀).mpr hX_circ
  exact ⟨fun hv ↦ ZFSet.ext fun z ↦
      ⟨fun hzv ↦ (hmem_char ⟨z, htr.mem_trans hzv (v 0).2⟩).mpr
          ((hv ⟨z, htr.mem_trans hzv (v 0).2⟩).mp hzv),
        fun hz𝒞 ↦ (hv ⟨z, htr.mem_trans hz𝒞 h𝒞H⟩).mpr
          ((hmem_char ⟨z, htr.mem_trans hz𝒞 h𝒞H⟩).mp hz𝒞)⟩,
    fun hveq z ↦ hveq ▸ hmem_char z⟩

/-- If `ℵ₀ ≤ Θ`, `ℰ ≺ H_ Θ`, and `c.encodeOrientation O ∈ ℰ`, then the encoded underlying matroid
`c.encodeMatroid` belongs to `ℰ`. -/
theorem encodeMatroid_mem_of_encodeOrientation_mem (c : GroundZFCoding M.E) {O : M.Orientation}
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) {ℰ : ZFSet.{u}}
    (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ)) (hO : c.encodeOrientation O ∈ ℰ) :
    c.encodeMatroid ∈ ℰ := by
  rw [encodeOrientation_def] at hO
  rw [encodeMatroid_def]
  exact hℰ.kuratowskiPair_mem hΘ (hℰ.fst_mem_of_kuratowskiPair_mem hO)
    (c.encodeFamily_circuits_mem_of_encodeOrientationCircuits_mem Subset.rfl hΘ hℰ
      (hℰ.snd_mem_of_kuratowskiPair_mem hΘ hO))

/-- **Deletion closure in `ℰ ≺ H_ Θ`**: under an ambient coding `c : GroundZFCoding E₀` with
`M.E ⊆ E₀`, if `c.encodeSubMatroidOrientation O ∈ ℰ` and `Z ∈ ℰ`, then
`c.encodeSubMatroidOrientation (O.delete (c.decodeSet Z)) ∈ ℰ`. -/
theorem encodeSubMatroidOrientation_delete_mem [M.Finitary] (c : GroundZFCoding E₀)
    (hME : M.E ⊆ E₀) {O : M.Orientation} {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {ℰ Z : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (hO : c.encodeSubMatroidOrientation O ∈ ℰ) (hZ : Z ∈ ℰ) :
    c.encodeSubMatroidOrientation (O.delete (c.decodeSet Z)) ∈ ℰ := by
  rw [encodeSubMatroidOrientation_def] at hO ⊢
  have hEz : c.encodeSet M.E ∈ ℰ := hℰ.fst_mem_of_kuratowskiPair_mem hO
  have h𝒪z : c.encodeOrientationCircuits O ∈ ℰ := hℰ.snd_mem_of_kuratowskiPair_mem hΘ hO
  have hground_eq : c.encodeSet (M ＼ c.decodeSet Z).E = c.encodeSet M.E \ Z := by
    rw [delete_ground, c.encodeSet_sdiff, c.encodeSet_decodeSet]
    ext x
    simp only [ZFSet.mem_sdiff, ZFSet.mem_inter]
    exact ⟨fun ⟨hxM, hxnot⟩ ↦ ⟨hxM, fun hxZ ↦ hxnot ⟨hxZ, c.encodeSet_subset_groundZF M.E hxM⟩⟩,
      fun ⟨hxM, hxnot⟩ ↦ ⟨hxM, fun ⟨hxZ, _⟩ ↦ hxnot hxZ⟩⟩
  rw [hground_eq, ← c.encodeOrientationCircuits_delete hME O Z]
  exact hℰ.kuratowskiPair_mem hΘ (hℰ.sdiff_mem hEz hZ)
    (hℰ.sep_pairs_fst_notMem_mem hΘ h𝒪z hZ)

/-- Specialization of `encodeSubMatroidOrientation_delete_mem` to `E₀ = M.E`: if
`c.encodeOrientation O ∈ ℰ` and `Z ∈ ℰ`, then
`c.encodeSubMatroidOrientation (O.delete (c.decodeSet Z)) ∈ ℰ` under the same coding `c`. -/
theorem encodeSubMatroidOrientation_delete_mem_of_encodeOrientation_mem [M.Finitary]
    (c : GroundZFCoding M.E) {O : M.Orientation} {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {ℰ Z : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (hO : c.encodeOrientation O ∈ ℰ) (hZ : Z ∈ ℰ) :
    c.encodeSubMatroidOrientation (O.delete (c.decodeSet Z)) ∈ ℰ :=
  c.encodeSubMatroidOrientation_delete_mem Subset.rfl hΘ hℰ
    ((c.encodeSubMatroidOrientation_eq_encodeOrientation O).symm ▸ hO) hZ

/-- **Restriction closure in `ℰ ≺ H_ Θ`**: under an ambient coding `c : GroundZFCoding E₀` with
`M.E ⊆ E₀`, if `c.encodeSubMatroidOrientation O ∈ ℰ` and `Z ∈ ℰ`, then
`c.encodeSubMatroidOrientation (O.restrict inter_subset_left) ∈ ℰ` on `M.E ∩ c.decodeSet Z`. -/
theorem encodeSubMatroidOrientation_restrict_mem [M.Finitary] (c : GroundZFCoding E₀)
    (hME : M.E ⊆ E₀) {O : M.Orientation} {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {ℰ Z : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (hO : c.encodeSubMatroidOrientation O ∈ ℰ) (hZ : Z ∈ ℰ) :
    c.encodeSubMatroidOrientation
        (O.restrict (inter_subset_left : M.E ∩ c.decodeSet Z ⊆ M.E)) ∈ ℰ := by
  rw [encodeSubMatroidOrientation_def] at hO ⊢
  have hEz : c.encodeSet M.E ∈ ℰ := hℰ.fst_mem_of_kuratowskiPair_mem hO
  have h𝒪z : c.encodeOrientationCircuits O ∈ ℰ := hℰ.snd_mem_of_kuratowskiPair_mem hΘ hO
  have hground_eq : c.encodeSet (M ↾ (M.E ∩ c.decodeSet Z)).E = c.encodeSet M.E ∩ Z := by
    rw [restrict_ground_eq, c.encodeSet_inter, c.encodeSet_decodeSet]
    ext x
    simp only [ZFSet.mem_inter]
    exact ⟨fun ⟨hxM, hxZ, _⟩ ↦ ⟨hxM, hxZ⟩,
      fun ⟨hxM, hxZ⟩ ↦ ⟨hxM, hxZ, c.encodeSet_subset_groundZF M.E hxM⟩⟩
  rw [hground_eq, ← c.encodeOrientationCircuits_restrict hME O Z]
  exact hℰ.kuratowskiPair_mem hΘ (hℰ.inter_mem hEz hZ)
    (hℰ.sep_pairs_fst_mem_mem hΘ h𝒪z hZ)

end OrientationDefs

end GroundZFCoding

/-- For any oriented matroid `(M, O)` and cardinal `lam`, there exists a regular uncountable
cardinal `Θ > lam` placing `c.groundZF`, all encoded subsets/families, `c.encodeMatroid`, and
`c.encodeOrientation O` inside `H_ Θ` for every `c : GroundZFCoding M.E`. -/
theorem exists_regular_hereditarilyLt_bound_orientation {M : Matroid α} (O : M.Orientation)
    (lam : Cardinal.{u}) :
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
        c.encodeMatroid ∈ H_ Θ ∧
        c.encodeOrientation O ∈ H_ Θ) :=
  ⟨regularCodingBound M.E lam, isRegular_regularCodingBound M.E lam,
    aleph0_lt_regularCodingBound M.E lam, lt_regularCodingBound_left M.E lam,
    mk_lt_regularCodingBound M.E lam, two_power_mk_lt_regularCodingBound M.E lam,
    fun c ↦ ⟨c.groundZF_mem_hereditarilyLt (mk_lt_regularCodingBound M.E lam),
      fun S ↦ c.encodeSet_mem_hereditarilyLt S (mk_lt_regularCodingBound M.E lam),
      fun ℱ ↦ c.encodeFamily_mem_hereditarilyLt ℱ
        (aleph0_lt_regularCodingBound M.E lam).le (two_power_mk_lt_regularCodingBound M.E lam),
      c.encodeMatroid_mem_hereditarilyLt
        (aleph0_lt_regularCodingBound M.E lam).le (two_power_mk_lt_regularCodingBound M.E lam),
      c.encodeOrientation_mem_hereditarilyLt_regularCodingBound O lam⟩⟩

end OrientationCoding

/-! ### 2. Balance Preservation Under Restriction to an Elementary Submodel -/

section RestrictBalanced

variable {α : Type u}

private lemma posExtDomFamily_witness_mem {E₀ : Set α} (c : GroundZFCoding E₀)
    {M : Matroid α} {O : M.Orientation} {R : Set α} {C₁ : SignedSet α}
    (hC₁ : C₁ ∈ O.circuits) (hC₁_neg_sub : C₁.neg ⊆ R) :
    c.encodeSet (C₁.supp \ R) ∈
      ZFSet.posExtDomFamily (c.encodeOrientationCircuits O)
        (c.encodeSignedSet (C₁.restrict R)) posTag := by
  let F_set := C₁.restrict R
  let X_ext := SignedSet.posOf (C₁.supp \ R)
  have hdisj : Disjoint F_set.supp X_ext.supp := by
    rw [SignedSet.supp_restrict, SignedSet.supp_posOf]
    exact disjoint_sdiff_right.mono_left inter_subset_right
  have hC₁_eq : C₁ = F_set.disjUnion X_ext hdisj := by
    apply SignedSet.ext_apply
    intro x
    rw [SignedSet.disjUnion_apply]
    by_cases hxR : x ∈ R
    · have hx_not_ext : x ∉ X_ext.supp := by
        rw [SignedSet.supp_posOf]
        exact fun h ↦ h.2 hxR
      rw [SignedSet.restrict_apply_of_mem hxR, SignedSet.apply_of_notMem_supp hx_not_ext, add_zero]
    · rw [SignedSet.restrict_apply_of_notMem hxR, zero_add]
      by_cases hxC₁ : x ∈ C₁.supp
      · have hxpos : x ∈ C₁.pos := hxC₁.resolve_right fun hneg ↦ hxR (hC₁_neg_sub hneg)
        rw [SignedSet.apply_of_mem_pos hxpos,
          SignedSet.apply_of_mem_pos (show x ∈ X_ext.pos from ⟨hxC₁, hxR⟩)]
      · rw [SignedSet.apply_of_notMem_supp hxC₁,
          SignedSet.apply_of_notMem_supp (by rw [SignedSet.supp_posOf]; exact fun h ↦ hxC₁ h.1)]
  let W₁ := c.encodeSignedSet C₁
  let F_z := c.encodeSignedSet F_set
  have hW₁_mem : W₁ ∈ c.encodeOrientationCircuits O :=
    c.mem_encodeOrientationCircuits_iff.mpr ⟨C₁, hC₁, rfl⟩
  have hW₁_union : W₁ = F_z ∪ c.encodeSignedSet X_ext := by
    dsimp only [W₁, F_z]
    conv_lhs => rw [hC₁_eq]
    exact c.encodeSignedSet_disjUnion F_set X_ext hdisj
  have hdisj_z : F_z ∩ c.encodeSignedSet X_ext = ∅ := by
    refine (ZFSet.eq_empty _).mpr fun p hp ↦ ?_
    obtain ⟨hpF, hpX⟩ := ZFSet.mem_inter.mp hp
    obtain ⟨e₁, ⟨hp1, rfl⟩ | ⟨hn1, rfl⟩⟩ := c.mem_encodeSignedSet_iff.mp hpF <;>
      obtain ⟨e₂, ⟨hp2, hp_eq⟩ | ⟨hn2, _⟩⟩ := c.mem_encodeSignedSet_iff.mp hpX
    · obtain rfl := c.elemZF_inj.mp (ZFSet.pair_inj.mp hp_eq).1
      exact hp2.2 hp1.2
    · exact hn2
    · obtain rfl := c.elemZF_inj.mp (ZFSet.pair_inj.mp hp_eq).1
      exact hp2.2 hn1.2
    · exact hn2
  have hF_sub_W₁ : F_z ⊆ W₁ := fun p hp ↦ hW₁_union ▸ ZFSet.mem_union.mpr (Or.inl hp)
  have hsdiff_eq : W₁ \ F_z = c.encodeSignedPair (C₁.supp \ R) ∅ := by
    change W₁ \ F_z = c.encodeSignedSet X_ext
    ext p
    rw [ZFSet.mem_sdiff, hW₁_union, ZFSet.mem_union]
    exact ⟨fun ⟨h, hnot⟩ ↦ h.resolve_left hnot,
      fun h ↦ ⟨Or.inr h, fun hF ↦ ZFSet.notMem_empty p (hdisj_z ▸ ZFSet.mem_inter.mpr ⟨hF, h⟩)⟩⟩
  rw [ZFSet.mem_posExtDomFamily_iff]
  refine ⟨W₁, hW₁_mem, hF_sub_W₁, fun p hp ↦ ?_, ?_⟩
  · rw [hsdiff_eq] at hp
    obtain ⟨e, ⟨_, rfl⟩ | ⟨_, hneg, _⟩⟩ := c.mem_encodeSignedPair_iff.mp hp
    · exact ⟨c.elemZF e, rfl⟩
    · exact hneg.elim
  · rw [hsdiff_eq, c.posDomain_encodeSignedPair_empty]

private lemma posExtDomFamily_unpack {E₀ : Set α} (c : GroundZFCoding E₀)
    {M : Matroid α} [M.Finitary] (hME : M.E ⊆ E₀) {O : M.Orientation}
    {F_set : SignedSet α} (hF_E : F_set.supp ⊆ M.E) {U : ZFSet.{u}}
    (hU : U ∈ ZFSet.posExtDomFamily (c.encodeOrientationCircuits O)
      (c.encodeSignedSet F_set) posTag) :
    U ⊆ c.groundZF ∧
      U.card ≤ Cardinal.aleph0 ∧
      c.decodeSet U ⊆ M.E ∧
      ∃ hdisj : Disjoint F_set.supp (SignedSet.posOf (c.decodeSet U)).supp,
        F_set.disjUnion (SignedSet.posOf (c.decodeSet U)) hdisj ∈ O.circuits := by
  let F_z := c.encodeSignedSet F_set
  obtain ⟨W, hW_mem, hFW, htagW, hU_eq⟩ := ZFSet.mem_posExtDomFamily_iff.mp hU
  obtain ⟨C_U, hC_U, hC_U_eq⟩ := c.mem_encodeOrientationCircuits_iff.mp hW_mem
  have hWsdiff_pos : ∀ p ∈ W \ F_z, ∃ z ∈ c.groundZF, p = ZFSet.pair z posTag := by
    intro p hp
    obtain ⟨e, rfl⟩ := htagW p hp
    have hp_enc : ZFSet.pair e posTag ∈ c.encodeSignedPair C_U.pos C_U.neg := by
      rw [← c.encodeSignedSet_def, hC_U_eq]
      exact (ZFSet.mem_sdiff.mp hp).1
    exact ⟨e, (ZFSet.pair_mem_prod.mp (c.encodeSignedPair_subset_prod C_U.pos C_U.neg hp_enc)).1,
      rfl⟩
  obtain ⟨hdom_eq, hpair_eq⟩ := c.posDomain_and_eq_encodeSignedPair_of_forall_posTag hWsdiff_pos
  have hU_enc : U = c.encodeSet (c.decodeSignedPos (W \ F_z)) := hU_eq.trans hdom_eq
  have hU_sub_g : U ⊆ c.groundZF := hU_enc ▸ c.encodeSet_subset_groundZF _
  have hdecU_eq : c.decodeSet U = c.decodeSignedPos (W \ F_z) := by
    rw [hU_enc, c.decodeSet_encodeSet_of_subset (c.decodeSignedPos_subset _)]
  have hdecU_sub_pos : c.decodeSet U ⊆ C_U.pos := by
    rw [hdecU_eq]
    intro a ha
    obtain ⟨haE₀, hp_mem⟩ := c.mem_decodeSignedPos_iff.mp ha
    have hpW : ZFSet.pair (c.elemZF ⟨a, haE₀⟩) posTag ∈ c.encodeSignedSet C_U :=
      hC_U_eq ▸ (ZFSet.mem_sdiff.mp hp_mem).1
    exact c.pair_posTag_mem_encodeSignedSet_iff.mp hpW
  have hC_U_circ : M.IsCircuit C_U.supp := O.isCircuit_of_mem hC_U
  have hdecU_sub_E : c.decodeSet U ⊆ M.E :=
    hdecU_sub_pos.trans (C_U.pos_subset_supp.trans hC_U_circ.subset_ground)
  have hdecU_fin : (c.decodeSet U).Finite :=
    hC_U_circ.finite.subset (hdecU_sub_pos.trans C_U.pos_subset_supp)
  have hU_card_lt : U.card < Cardinal.aleph0 := by
    have h1 : (c.encodeSet (c.decodeSet U)).card < Cardinal.aleph0 :=
      (c.card_encodeSet_lt_aleph0_iff_of_subset (c.decodeSet_subset U)).mpr hdecU_fin
    rwa [c.encodeSet_decodeSet_of_subset hU_sub_g] at h1
  have hdisj : Disjoint F_set.supp (SignedSet.posOf (c.decodeSet U)).supp := by
    rw [SignedSet.supp_posOf, disjoint_left]
    intro a haF haU
    rw [hdecU_eq] at haU
    obtain ⟨haE₀, hp_sdiff⟩ := c.mem_decodeSignedPos_iff.mp haU
    obtain ⟨hpW, hp_not_F⟩ := ZFSet.mem_sdiff.mp hp_sdiff
    rcases haF with hapos | haneg
    · exact hp_not_F ((c.pair_posTag_mem_encodeSignedSet_iff (e := ⟨a, haE₀⟩)).mpr hapos)
    · have hp_neg : ZFSet.pair (c.elemZF ⟨a, haE₀⟩) negTag ∈ W :=
        hFW ((c.pair_negTag_mem_encodeSignedSet_iff (e := ⟨a, haE₀⟩)).mpr haneg)
      have hpW' :
          ZFSet.pair (c.elemZF ⟨a, haE₀⟩) posTag ∈ c.encodeSignedPair C_U.pos C_U.neg := by
        rwa [← c.encodeSignedSet_def, hC_U_eq]
      have hp_neg' :
          ZFSet.pair (c.elemZF ⟨a, haE₀⟩) negTag ∈ c.encodeSignedPair C_U.pos C_U.neg := by
        rwa [← c.encodeSignedSet_def, hC_U_eq]
      exact posTag_ne_negTag (c.encodeSignedPair_singleValued C_U.pos C_U.neg _ _ _ hpW' hp_neg')
  have hpos_sdiff : c.encodeSignedSet (SignedSet.posOf (c.decodeSet U)) = W \ F_z := by
    rw [c.encodeSignedSet_def, SignedSet.posOf_pos, SignedSet.posOf_neg_set, hdecU_eq, hpair_eq]
  have hW_union : c.encodeSignedSet (F_set.disjUnion (SignedSet.posOf (c.decodeSet U)) hdisj) =
      c.encodeSignedSet C_U := by
    rw [c.encodeSignedSet_disjUnion, hpos_sdiff, hC_U_eq]
    ext p
    rw [ZFSet.mem_union, ZFSet.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hF ↦ hFW hF) And.left,
      fun hpW ↦ (em (p ∈ F_z)).imp_right fun hn ↦ ⟨hpW, hn⟩⟩
  have hU_eq_CU : F_set.disjUnion (SignedSet.posOf (c.decodeSet U)) hdisj = C_U :=
    (c.encodeSignedSet_eq_encodeSignedSet_iff_of_subset
      (by rw [SignedSet.supp_disjUnion, SignedSet.supp_posOf]
          exact (union_subset hF_E hdecU_sub_E).trans hME)
      (hC_U_circ.subset_ground.trans hME)).mp hW_union
  exact ⟨hU_sub_g, hU_card_lt.le, hdecU_sub_E, hdisj, hU_eq_CU ▸ hC_U⟩

private lemma pos_cocircuit_branch_card_le {M : Matroid α} [M.Finitary]
    {O : M.Orientation} (hbal : IsBalanced O) {R : Set α} (hR : R ⊆ M.E)
    {D : SignedSet α} (hD : D ∈ (O.restrict hR).cocircuits) {e₀ : α} (he₀_pos : e₀ ∈ D.pos)
    {D₀ : SignedSet α}
    (hD₀ : D₀ ∈ ((O.contract (R \ D.supp)).delete (D.supp \ {e₀})).cocircuits)
    (hD₀_pos : D₀.IsPositive) (he₀D₀ : e₀ ∈ D₀.supp) :
    #D.pos ≤ #D.neg := by
  have hD_coc : (M ↾ R).IsCocircuit D.supp := (O.restrict hR).isCocircuit_of_mem hD
  have hDR : D.supp ⊆ R := hD_coc.subset_ground
  have he₀D : e₀ ∈ D.supp := D.pos_subset_supp he₀_pos
  have he₀R : e₀ ∈ R := hDR he₀D
  obtain ⟨_, D₁, hD₁_con, rfl⟩ :=
    ((O.contract (R \ D.supp)).mem_delete_cocircuits_iff (D.supp \ {e₀})).mp hD₀
  obtain ⟨hD₁, hD₁_disj⟩ := (O.mem_contract_cocircuits_iff (R \ D.supp)).mp hD₁_con
  have he₀D₁ : e₀ ∈ D₁.supp := (SignedSet.supp_sdiff D₁ _ ▸ he₀D₀).1
  have hD₁R_sub_D : D₁.supp ∩ R ⊆ D.supp := fun x ⟨hxD₁, hxR⟩ ↦
    by_contra fun hxD ↦ disjoint_left.mp hD₁_disj hxD₁ ⟨hxR, hxD⟩
  obtain ⟨K, hK_sub, hK_coc⟩ := (O.isCocircuit_of_mem hD₁).exists_subset_restrict_isCocircuit hR
    ⟨e₀, he₀D₁, he₀R⟩
  have hK_eq : K = D.supp :=
    hK_coc.isCircuit.eq_of_subset_isCircuit hD_coc.isCircuit (hK_sub.trans hD₁R_sub_D)
  have hD₁R_eq : D₁.supp ∩ R = D.supp := Subset.antisymm hD₁R_sub_D (hK_eq ▸ hK_sub)
  have hD₁_res_mem : D₁.restrict R ∈ (O.restrict hR).cocircuits :=
    (O.mem_restrict_cocircuits_iff hR).mpr
      ⟨by rwa [SignedSet.supp_restrict, hD₁R_eq], D₁, hD₁, rfl⟩
  have hD₁e₀_one : D₁ e₀ = 1 := by
    have h1 := SignedSet.isPositive_iff_forall_mem_supp.mp hD₀_pos e₀ he₀D₀
    rwa [SignedSet.sdiff_apply_of_notMem (fun (h : e₀ ∈ D.supp \ {e₀}) ↦ h.2 rfl)] at h1
  have _ : (M ↾ R).Finitary := by infer_instance
  have hD₁_res_eq : D₁.restrict R = D := by
    rcases (O.restrict hR).isSignature_cocircuits.eq_or_eq_neg_of_supp_eq hD hD₁_res_mem
        (by rw [SignedSet.supp_restrict, hD₁R_eq]) with hEq | hNeg
    · exact hEq
    · exfalso
      have hv := congr_arg (fun Z : SignedSet α ↦ Z e₀) hNeg
      rw [SignedSet.restrict_apply_of_mem he₀R, hD₁e₀_one, SignedSet.apply_neg,
        SignedSet.apply_of_mem_pos he₀_pos] at hv
      omega
  have hD₁neg_sub_R : D₁.neg ⊆ R := fun x hx ↦ by
    have hx_sdiff : x ∉ D₁.neg \ (D.supp \ {e₀}) := by
      have hemp : (D₁.sdiff (D.supp \ {e₀})).neg = ∅ := SignedSet.isPositive_iff.mp hD₀_pos
      rw [SignedSet.sdiff_neg_set] at hemp
      rw [hemp]
      exact notMem_empty x
    exact hDR (by_contra fun h ↦ hx_sdiff ⟨hx, h⟩).1
  have hDneg_eq : D.neg = D₁.neg := by
    rw [← hD₁_res_eq, SignedSet.restrict_neg_set, inter_eq_left.mpr hD₁neg_sub_R]
  have hDpos_sub : D.pos ⊆ D₁.pos := by
    rw [← hD₁_res_eq, SignedSet.restrict_pos]
    exact inter_subset_left
  calc
    #D.pos ≤ #D₁.pos := Cardinal.mk_le_mk_of_subset hDpos_sub
    _ = #D₁.neg := SignedSet.isBalanced_iff.mp (isBalanced_iff.mp hbal D₁ hD₁)
    _ = #D.neg := by rw [hDneg_eq]

private lemma pos_circuit_branch_card_le {E₀ : Set α} (c : GroundZFCoding E₀)
    {M : Matroid α} [M.Finitary] (hME : M.E ⊆ E₀) (hbin : M.IsBinary) {O : M.Orientation}
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) {ℰ : ZFSet.{u}}
    (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ)) (hcard : ℰ.card.ord.toZFSet ⊆ ℰ)
    (hO : c.encodeSubMatroidOrientation O ∈ ℰ)
    {D : SignedSet α}
    (hD : D ∈ (O.restrict (inter_subset_left : M.E ∩ c.decodeSet ℰ ⊆ M.E)).cocircuits)
    {e₀ : α} (he₀_pos : e₀ ∈ D.pos)
    {C₀ : SignedSet α}
    (hC₀ : C₀ ∈ ((O.contract ((M.E ∩ c.decodeSet ℰ) \ D.supp)).delete (D.supp \ {e₀})).circuits)
    (hC₀_pos : C₀.IsPositive) (he₀C₀ : e₀ ∈ C₀.supp) :
    #D.pos ≤ #D.neg := by
  classical
  let R : Set α := M.E ∩ c.decodeSet ℰ
  have hR : R ⊆ M.E := inter_subset_left
  have _ : (M ／ (R \ D.supp)).Finitary := (hbin.contract (R \ D.supp)).finitary
  have hD_coc : (M ↾ R).IsCocircuit D.supp := (O.restrict hR).isCocircuit_of_mem hD
  have hDR : D.supp ⊆ R := hD_coc.subset_ground
  have he₀D : e₀ ∈ D.supp := D.pos_subset_supp he₀_pos
  have he₀R : e₀ ∈ R := hDR he₀D
  obtain ⟨hC₀_con, hC₀_disj⟩ :=
    ((O.contract (R \ D.supp)).mem_delete_circuits_iff (D.supp \ {e₀})).mp hC₀
  obtain ⟨_, C₁, hC₁, hC₀_eq⟩ := (O.mem_contract_circuits_iff (R \ D.supp)).mp hC₀_con
  have hC₁_circ : M.IsCircuit C₁.supp := O.isCircuit_of_mem hC₁
  have he₀C₁ : e₀ ∈ C₁.supp := (SignedSet.supp_sdiff C₁ _ ▸ hC₀_eq ▸ he₀C₀).1
  have he₀C₁_pos : e₀ ∈ C₁.pos := by
    have h1 := SignedSet.isPositive_iff_forall_mem_supp.mp hC₀_pos e₀ he₀C₀
    rw [hC₀_eq, SignedSet.sdiff_apply_of_notMem (fun (h : e₀ ∈ R \ D.supp) ↦ h.2 he₀D)] at h1
    exact SignedSet.apply_eq_one_iff.mp h1
  have hC₁_inter_D : C₁.supp ∩ D.supp = {e₀} := by
    refine Subset.antisymm (fun x ⟨hxC₁, hxD⟩ ↦ mem_singleton_iff.mpr ?_)
      (singleton_subset_iff.mpr ⟨he₀C₁, he₀D⟩)
    by_contra hxne
    have hxC₀ : x ∈ C₀.supp := by
      rw [hC₀_eq, SignedSet.supp_sdiff]
      exact ⟨hxC₁, fun h ↦ h.2 hxD⟩
    exact disjoint_left.mp hC₀_disj hxC₀ ⟨hxD, hxne⟩
  have hC₁_neg_sub_R : C₁.neg ⊆ R := fun x hx ↦ by
    have hemp : C₁.neg \ (R \ D.supp) = ∅ := by
      rw [← SignedSet.sdiff_neg_set, ← hC₀_eq]
      exact SignedSet.isPositive_iff.mp hC₀_pos
    exact (by_contra fun h ↦ notMem_empty x (hemp ▸ ⟨hx, h⟩)).1
  have hC₁_sdiff_ne : (C₁.supp \ R).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty]
    intro hsub
    exact ((restrict_isCircuit_iff hR).mpr ⟨hC₁_circ, hsub⟩).inter_isCocircuit_ne_singleton
      hD_coc hC₁_inter_D
  have h𝒪_mem : c.encodeOrientationCircuits O ∈ ℰ := by
    rw [GroundZFCoding.encodeSubMatroidOrientation_def] at hO
    exact hℰ.snd_mem_of_kuratowskiPair_mem hΘ hO
  let F_set := C₁.restrict R
  have hF_mem : c.encodeSignedSet F_set ∈ ℰ :=
    c.encodeSignedSet_mem_of_finite_of_subset_decodeSet hΘ hℰ
      (hC₁_circ.finite.subset (SignedSet.supp_restrict C₁ R ▸ inter_subset_left))
      (by rw [SignedSet.supp_restrict]; exact inter_subset_right.trans inter_subset_right)
  have htag_mem : posTag.{u} ∈ ℰ := by rw [posTag_def]; simpa using hℰ.nat_toZFSet_mem hΘ 1
  let 𝒰 := ZFSet.posExtDomFamily (c.encodeOrientationCircuits O) (c.encodeSignedSet F_set) posTag
  have h𝒰_mem : 𝒰 ∈ ℰ := hℰ.posExtDomFamily_mem hΘ h𝒪_mem hF_mem htag_mem
  have hF_E : F_set.supp ⊆ M.E := by
    rw [SignedSet.supp_restrict]; exact inter_subset_right.trans hR
  have h𝒰_ctbl : ∀ U ∈ 𝒰, U.card ≤ Cardinal.aleph0 := fun U hU ↦
    (posExtDomFamily_unpack c hME hF_E hU).2.1
  have hC₁sdiff_E₀ : C₁.supp \ R ⊆ E₀ := sdiff_subset.trans (hC₁_circ.subset_ground.trans hME)
  have hC₁_wit_disj : Disjoint (C₁.supp \ R) (c.decodeSet ℰ) :=
    disjoint_left.mpr fun x ⟨hxC₁, hxR⟩ hxℰ ↦ hxR ⟨hC₁_circ.subset_ground hxC₁, hxℰ⟩
  have h𝒰_disj_wit : ∃ X ∈ 𝒰, X ≠ ∅ ∧ X ∩ ℰ = ∅ :=
    ⟨c.encodeSet (C₁.supp \ R), posExtDomFamily_witness_mem c hC₁ hC₁_neg_sub_R,
      (c.encodeSet_eq_empty_iff_of_subset hC₁sdiff_E₀).not.mpr hC₁_sdiff_ne.ne_empty,
      (c.encodeSet_inter_eq_empty_iff_disjoint_of_subset hC₁sdiff_E₀).mpr hC₁_wit_disj⟩
  obtain ⟨𝒴, h𝒴ℰ, hmax⟩ := hℰ.exists_isMaximalPairwiseDisjoint_mem h𝒰_mem
  have h𝒴_card : (𝒴 ∩ ℰ).card = ℰ.card :=
    (hℰ.card_lt_and_card_inter_eq_of_isMaximalPairwiseDisjoint hΘ hcard h𝒰_ctbl h𝒰_disj_wit
      h𝒴ℰ hmax).2
  obtain ⟨_, D', hD', hD'_res⟩ := (O.mem_restrict_cocircuits_iff hR).mp hD
  have hmeet_neg : ∀ U ∈ 𝒴 ∩ ℰ, (c.decodeSet U ∩ D.neg).Nonempty := by
    intro U hU_inter
    obtain ⟨hU𝒴, hUℰ⟩ := ZFSet.mem_inter.mp hU_inter
    obtain ⟨_, hU_ctbl, hdecU_E, hdisj_U, hC_U⟩ := posExtDomFamily_unpack c hME hF_E (hmax.1 hU𝒴)
    have hU_sub_ℰ : U ⊆ ℰ := hℰ.subset_of_mem_of_card_le_aleph0 hΘ hUℰ hU_ctbl
    have hdecU_R : c.decodeSet U ⊆ R := fun x hx ↦ ⟨hdecU_E hx, c.decodeSet_mono hU_sub_ℰ hx⟩
    let C_U := F_set.disjUnion (SignedSet.posOf (c.decodeSet U)) hdisj_U
    have hCU_R : C_U.supp ⊆ R := by
      rw [SignedSet.supp_disjUnion, SignedSet.supp_restrict, SignedSet.supp_posOf]
      exact union_subset inter_subset_right hdecU_R
    by_contra hnot_ne
    rw [not_nonempty_iff_eq_empty] at hnot_ne
    have hzero : C_U.innerSum D' = 0 := O.innerSum_eq_zero_of_isBinary hbin hC_U hD'
    have hSfin : (C_U.supp ∩ D'.supp).Finite :=
      (O.isCircuit_of_mem hC_U).finite.subset inter_subset_left
    rw [SignedSet.innerSum_eq_sum_toFinset hSfin] at hzero
    have he₀_mem_S : e₀ ∈ hSfin.toFinset := by
      rw [hSfin.mem_toFinset]
      have he₀F : e₀ ∈ F_set.supp := by rw [SignedSet.supp_restrict]; exact ⟨he₀C₁, he₀R⟩
      have he₀CU : e₀ ∈ C_U.supp := by rw [SignedSet.supp_disjUnion]; exact Or.inl he₀F
      have h : e₀ ∈ (D'.restrict R).supp := hD'_res ▸ he₀D
      exact ⟨he₀CU, (SignedSet.supp_restrict D' R ▸ h).1⟩
    have hnonneg : ∀ x ∈ hSfin.toFinset, 0 ≤ C_U x * D' x := by
      intro x hx
      obtain ⟨hxCU, hxD'⟩ := hSfin.mem_toFinset.mp hx
      have hxR : x ∈ R := hCU_R hxCU
      have hxD : x ∈ D.supp := by rw [hD'_res, SignedSet.supp_restrict]; exact ⟨hxD', hxR⟩
      have hD'x_eq : D' x = D x := by rw [hD'_res, SignedSet.restrict_apply_of_mem hxR]
      rw [hD'x_eq]
      rw [SignedSet.supp_disjUnion, SignedSet.supp_posOf] at hxCU
      rcases hxCU with hxF | hxU
      · have hxC₁ : x ∈ C₁.supp := (SignedSet.supp_restrict C₁ R ▸ hxF).1
        obtain rfl : x = e₀ := mem_singleton_iff.mp (hC₁_inter_D ▸ ⟨hxC₁, hxD⟩)
        rw [SignedSet.disjUnion_apply, SignedSet.restrict_apply_of_mem he₀R,
          SignedSet.apply_of_mem_pos he₀C₁_pos,
          SignedSet.apply_of_notMem_supp (disjoint_left.mp hdisj_U hxF), add_zero,
          SignedSet.apply_of_mem_pos he₀_pos]
        omega
      · have hx_not_F : x ∉ F_set.supp := fun h ↦
          disjoint_left.mp hdisj_U h (by rwa [SignedSet.supp_posOf])
        have hx_Dpos : x ∈ D.pos := hxD.resolve_right fun hn ↦ notMem_empty x (hnot_ne ▸ ⟨hxU, hn⟩)
        rw [SignedSet.disjUnion_apply, SignedSet.apply_of_notMem_supp hx_not_F, zero_add,
          SignedSet.apply_of_mem_pos (show x ∈ (SignedSet.posOf (c.decodeSet U)).pos from hxU),
          SignedSet.apply_of_mem_pos hx_Dpos]
        omega
    have he₀_val : C_U e₀ * D' e₀ = 1 := by
      have he₀F : e₀ ∈ F_set.supp := by rw [SignedSet.supp_restrict]; exact ⟨he₀C₁, he₀R⟩
      rw [show D' e₀ = D e₀ by rw [hD'_res, SignedSet.restrict_apply_of_mem he₀R],
        SignedSet.disjUnion_apply, SignedSet.restrict_apply_of_mem he₀R,
        SignedSet.apply_of_mem_pos he₀C₁_pos,
        SignedSet.apply_of_notMem_supp (disjoint_left.mp hdisj_U he₀F), add_zero,
        SignedSet.apply_of_mem_pos he₀_pos, mul_one]
    have hle_sum := Finset.single_le_sum hnonneg he₀_mem_S
    rw [he₀_val, hzero] at hle_sum
    omega
  let B : ZFSet.{u} := 𝒴 ∩ ℰ
  let pick : ↥B → ULift.{u + 1} ↥D.neg := fun b ↦
    ULift.up ⟨Classical.choose (hmeet_neg b.1 b.2), (Classical.choose_spec (hmeet_neg b.1 b.2)).2⟩
  have hpick_inj : Injective pick := by
    intro b₁ b₂ heq
    have hxval : (Classical.choose (hmeet_neg b₁.1 b₁.2) : α) =
        Classical.choose (hmeet_neg b₂.1 b₂.2) :=
      congrArg Subtype.val (ULift.up.inj heq)
    have hx₁ : Classical.choose (hmeet_neg b₁.1 b₁.2) ∈ c.decodeSet b₁.1 :=
      (Classical.choose_spec (hmeet_neg b₁.1 b₁.2)).1
    have hx₂ : Classical.choose (hmeet_neg b₁.1 b₁.2) ∈ c.decodeSet b₂.1 :=
      hxval.symm ▸ (Classical.choose_spec (hmeet_neg b₂.1 b₂.2)).1
    have hb₁𝒴 : b₁.1 ∈ 𝒴 := (ZFSet.mem_inter.mp b₁.2).1
    have hb₂𝒴 : b₂.1 ∈ 𝒴 := (ZFSet.mem_inter.mp b₂.2).1
    have hb₁g : b₁.1 ⊆ c.groundZF := (posExtDomFamily_unpack c hME hF_E (hmax.1 hb₁𝒴)).1
    have hne_empty : b₁.1 ∩ b₂.1 ≠ ∅ :=
      (c.disjoint_decodeSet_iff_of_subset hb₁g).not.mp fun hd ↦ disjoint_left.mp hd hx₁ hx₂
    exact Subtype.ext (by_contra fun hne ↦ hne_empty (hmax.2.1 b₁.1 hb₁𝒴 b₂.1 hb₂𝒴 hne))
  have hB_le_Dneg : B.card ≤ #D.neg := by
    have hmk := Cardinal.mk_le_of_injective hpick_inj
    rwa [ZFSet.cardinalMk_coe_sort, Cardinal.mk_uLift, Cardinal.lift_le] at hmk
  calc
    #D.pos ≤ #(c.decodeSet ℰ) :=
      Cardinal.mk_le_mk_of_subset (D.pos_subset_supp.trans (hDR.trans inter_subset_right))
    _ = (ℰ ∩ c.groundZF).card := c.mk_decodeSet ℰ
    _ ≤ ℰ.card := ZFSet.card_mono fun _ hz ↦ (ZFSet.mem_inter.mp hz).1
    _ ≤ #D.neg := h𝒴_card ▸ hB_le_Dneg

private lemma card_pos_le_card_neg_of_le {E₀ : Set α} (c : GroundZFCoding E₀)
    {M : Matroid α} [M.Finitary] (hME : M.E ⊆ E₀) (hbin : M.IsBinary) {O : M.Orientation}
    (hbal : IsBalanced O) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) {ℰ : ZFSet.{u}}
    (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ)) (hcard : ℰ.card.ord.toZFSet ⊆ ℰ)
    (hO : c.encodeSubMatroidOrientation O ∈ ℰ)
    {D : SignedSet α}
    (hD : D ∈ (O.restrict (inter_subset_left : M.E ∩ c.decodeSet ℰ ⊆ M.E)).cocircuits)
    (hle : #D.neg ≤ #D.pos) :
    #D.pos ≤ #D.neg := by
  let R : Set α := M.E ∩ c.decodeSet ℰ
  have hR : R ⊆ M.E := inter_subset_left
  have hD_coc : (M ↾ R).IsCocircuit D.supp := (O.restrict hR).isCocircuit_of_mem hD
  have hDpos_ne : D.pos.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hp_emp
    have hn_emp : D.neg = ∅ := by
      rw [hp_emp, Cardinal.mk_eq_zero (∅ : Set α), le_zero_iff, Cardinal.mk_eq_zero_iff,
        isEmpty_coe_sort] at hle
      exact hle
    exact hD_coc.nonempty.ne_empty (by rw [SignedSet.supp_def, hp_emp, hn_emp, union_empty])
  obtain ⟨e₀, he₀_pos⟩ := hDpos_ne
  have he₀D : e₀ ∈ D.supp := D.pos_subset_supp he₀_pos
  have he₀E : e₀ ∈ M.E := hR (hD_coc.subset_ground he₀D)
  let N := (M ／ (R \ D.supp)) ＼ (D.supp \ {e₀})
  have hN_bin : N.IsBinary := (hbin.contract (R \ D.supp)).delete (D.supp \ {e₀})
  have _ : (M ／ (R \ D.supp)).Finitary := (hbin.contract (R \ D.supp)).finitary
  let O_N : N.Orientation := (O.contract (R \ D.supp)).delete (D.supp \ {e₀})
  have he₀N : e₀ ∈ N.E := by
    rw [delete_ground, contract_ground]
    exact ⟨⟨he₀E, fun h ↦ h.2 he₀D⟩, fun h ↦ h.2 rfl⟩
  rcases exists_isPositive_circuit_xor_cocircuit_of_isBinary hN_bin O_N he₀N with
    ⟨⟨C₀, hC₀, hC₀_pos, he₀C₀⟩, -⟩ | ⟨-, ⟨D₀, hD₀, hD₀_pos, he₀D₀⟩⟩
  · exact pos_circuit_branch_card_le c hME hbin hΘ hℰ hcard hO hD he₀_pos hC₀ hC₀_pos he₀C₀
  · exact pos_cocircuit_branch_card_le hbal hR hD he₀_pos hD₀ hD₀_pos he₀D₀

/-- **Balance of Elementary-Submodel Restrictions (Submatroid Form)**: for any finitary binary
balanced oriented matroid `(M, O)` with `M.E ⊆ E₀`, ambient coding `c : GroundZFCoding E₀`, and
elementary submodel `ℰ ≺ H_ Θ` (`ℵ₀ ≤ Θ`) satisfying `ℰ.card.ord.toZFSet ⊆ ℰ` and
`c.encodeSubMatroidOrientation O ∈ ℰ`, the restricted orientation on `M.E ∩ c.decodeSet ℰ` is
balanced. -/
theorem isBalanced_restrict_inter_decodeSet_of_isElementarySubmodel
    {E₀ : Set α} (c : GroundZFCoding E₀) {M : Matroid α} [M.Finitary] (hME : M.E ⊆ E₀)
    (hbin : M.IsBinary) {O : M.Orientation} (hbal : IsBalanced O) {Θ : Cardinal.{u}}
    (hΘ : Cardinal.aleph0 ≤ Θ) {ℰ : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (hcard : ℰ.card.ord.toZFSet ⊆ ℰ) (hO : c.encodeSubMatroidOrientation O ∈ ℰ) :
    IsBalanced (O.restrict (inter_subset_left : M.E ∩ c.decodeSet ℰ ⊆ M.E)) := by
  rw [isBalanced_iff]
  intro D hD
  rw [SignedSet.isBalanced_iff]
  rcases le_total #D.neg #D.pos with hle | hle
  · exact le_antisymm (card_pos_le_card_neg_of_le c hME hbin hbal hΘ hℰ hcard hO hD hle) hle
  · have hnegD : -D ∈ (O.restrict (inter_subset_left : M.E ∩ c.decodeSet ℰ ⊆ M.E)).cocircuits :=
      (O.restrict _).isSignature_cocircuits.neg_mem hD
    have hle' : #(-D).neg ≤ #(-D).pos := hle
    exact le_antisymm hle (card_pos_le_card_neg_of_le c hME hbin hbal hΘ hℰ hcard hO hnegD hle')

/-- Dependent-subset wrapper for `isBalanced_restrict_inter_decodeSet_of_isElementarySubmodel`
allowing restriction to any set `R ⊆ M.E` satisfying `R = M.E ∩ c.decodeSet ℰ`. -/
theorem isBalanced_restrict_of_eq_inter_decodeSet
    {E₀ : Set α} (c : GroundZFCoding E₀) {M : Matroid α} [M.Finitary] (hME : M.E ⊆ E₀)
    (hbin : M.IsBinary) {O : M.Orientation} (hbal : IsBalanced O) {Θ : Cardinal.{u}}
    (hΘ : Cardinal.aleph0 ≤ Θ) {ℰ : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (hcard : ℰ.card.ord.toZFSet ⊆ ℰ) (hO : c.encodeSubMatroidOrientation O ∈ ℰ)
    {R : Set α} (hR : R ⊆ M.E) (hR_eq : R = M.E ∩ c.decodeSet ℰ) :
    IsBalanced (O.restrict hR) := by
  subst hR_eq
  exact isBalanced_restrict_inter_decodeSet_of_isElementarySubmodel c hME hbin hbal hΘ hℰ hcard hO

/-- **Balance of Elementary-Submodel Restrictions**: if `M` is finitary and binary,
`O : M.Orientation` is balanced, `c : GroundZFCoding M.E`, `ℰ ≺ H_ Θ` (`ℵ₀ ≤ Θ`) satisfies
`ℰ.card.ord.toZFSet ⊆ ℰ`, and `c.encodeOrientation O ∈ ℰ`, then the restriction
`O.restrict (c.decodeSet_subset ℰ)` of `O` to `c.decodeSet ℰ` is balanced. -/
theorem isBalanced_restrict_decodeSet_of_isElementarySubmodel
    {M : Matroid α} [M.Finitary] (c : GroundZFCoding M.E) (hbin : M.IsBinary) {O : M.Orientation}
    (hbal : IsBalanced O) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ) {ℰ : ZFSet.{u}}
    (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ)) (hcard : ℰ.card.ord.toZFSet ⊆ ℰ)
    (hO : c.encodeOrientation O ∈ ℰ) :
    IsBalanced (O.restrict (c.decodeSet_subset ℰ)) :=
  isBalanced_restrict_of_eq_inter_decodeSet c Subset.rfl hbin hbal hΘ hℰ hcard
    ((c.encodeSubMatroidOrientation_eq_encodeOrientation O).symm ▸ hO)
    (c.decodeSet_subset ℰ) (inter_eq_right.mpr (c.decodeSet_subset ℰ)).symm

end RestrictBalanced

/-! ### 3. Explicit Uncountable Balanced Binary Oriented Matroid Benchmark -/

section UncountableBenchmark

/-- Vector family over `ZMod 2` indexing an `ι`-indexed direct sum of `3`-element triangle circuits
on `ι × Fin 3`. -/
noncomputable def triCycleVec (ι : Type u) : ι × Fin 3 → ((ι × Fin 2) →₀ ZMod 2)
  | (i, 0) => Finsupp.single (i, 0) 1
  | (i, 1) => Finsupp.single (i, 1) 1
  | (i, 2) => Finsupp.single (i, 0) 1 + Finsupp.single (i, 1) 1

/-- Unfolding equations for `triCycleVec` on `(i, 0)`, `(i, 1)`, and `(i, 2)`. -/
theorem triCycleVec_def (ι : Type u) (i : ι) :
    triCycleVec ι (i, 0) = Finsupp.single (i, 0) 1 ∧
      triCycleVec ι (i, 1) = Finsupp.single (i, 1) 1 ∧
      triCycleVec ι (i, 2) = Finsupp.single (i, 0) 1 + Finsupp.single (i, 1) 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- The `ZMod 2`-representable matroid on `ι × Fin 3` whose circuits are the fibers
`{p | p.1 = i}`. -/
noncomputable def triCycleMatroid (ι : Type u) : Matroid (ι × Fin 3) :=
  vectorMatroid (ZMod 2) (triCycleVec ι) univ

/-- Unfolding equation for `triCycleMatroid`. -/
theorem triCycleMatroid_def (ι : Type u) :
    triCycleMatroid ι = vectorMatroid (ZMod 2) (triCycleVec ι) univ := by rfl

@[simp]
theorem triCycleMatroid_ground (ι : Type u) : (triCycleMatroid ι).E = univ := by rfl

/-- `triCycleMatroid ι` is finitary. -/
instance instFinitaryTriCycleMatroid (ι : Type u) : (triCycleMatroid ι).Finitary := by
  rw [triCycleMatroid_def]
  infer_instance

/-- `triCycleMatroid ι` is binary. -/
theorem isBinary_triCycleMatroid (ι : Type u) : (triCycleMatroid ι).IsBinary :=
  isBinary_iff.mpr (IsRepresentableOver.of_vectorMatroid rfl)

private lemma triCycleVec_eval (ι : Type u) (p : ι × Fin 3) (q : ι × Fin 2)
    [Decidable (p.1 = q.1)] :
    triCycleVec ι p q = if p.1 = q.1 then
      match p.2, q.2 with
      | 0, 0 | 1, 1 | 2, 0 | 2, 1 => 1
      | 0, 1 | 1, 0 => 0
      else 0 := by
  obtain ⟨i, a⟩ := p; obtain ⟨j, b⟩ := q
  by_cases hij : i = j
  · subst hij; fin_cases a <;> fin_cases b <;> simp [triCycleVec]
  · fin_cases a <;> fin_cases b <;> simp [triCycleVec, hij]

private lemma indep_triCycleMatroid_of_forall_exists_notMem {ι : Type u}
    {S : Set (ι × Fin 3)} (hall : ∀ i : ι, ∃ c : Fin 3, (i, c) ∉ S) :
    (triCycleMatroid ι).Indep S := by
  classical
  rw [triCycleMatroid_def, vectorMatroid_indep_iff, and_iff_right (subset_univ S),
    linearIndependent_iff']
  intro s g hsum x₀ hx₀s
  obtain ⟨⟨i, a₀⟩, hx₀S⟩ := x₀
  obtain ⟨c, hcS⟩ := hall i
  let coeff : Fin 3 → ZMod 2 := fun a ↦ ∑ x ∈ s.filter (fun x : S ↦ x.1 = (i, a)), g x
  have hcoeff_a₀ : coeff a₀ = g ⟨(i, a₀), hx₀S⟩ := by
    have hflt : s.filter (fun x : S ↦ x.1 = (i, a₀)) = {⟨(i, a₀), hx₀S⟩} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Subtype.ext_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Subtype.ext h : x = ⟨(i, a₀), hx₀S⟩) ▸ hx₀s, h⟩⟩
    rw [show coeff a₀ = ∑ x ∈ s.filter (fun x : S ↦ x.1 = (i, a₀)), g x from rfl,
      hflt, Finset.sum_singleton]
  have hcoeff_c : coeff c = 0 := by
    have hflt : s.filter (fun x : S ↦ x.1 = (i, c)) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun _ heq ↦ hcS (heq ▸ x.2)
    rw [show coeff c = ∑ x ∈ s.filter (fun x : S ↦ x.1 = (i, c)), g x from rfl,
      hflt, Finset.sum_empty]
  have heval_sum (b : Fin 2) :
      (∑ x ∈ s, g x • triCycleVec ι x.1) (i, b) =
        ∑ a : Fin 3, coeff a * triCycleVec ι (i, a) (i, b) := by
    let evalB : ((ι × Fin 2) →₀ ZMod 2) →+ ZMod 2 := ⟨⟨fun f ↦ f (i, b), rfl⟩, fun _ _ ↦ rfl⟩
    change evalB (∑ x ∈ s, g x • triCycleVec ι x.1) = _
    rw [map_sum]
    change (∑ x ∈ s, g x * triCycleVec ι x.1 (i, b)) = _
    rw [← Finset.sum_filter_add_sum_filter_not s (fun x : S ↦ x.1.1 = i)]
    have hother : ∑ x ∈ s.filter (fun x : S ↦ ¬ x.1.1 = i),
        g x * triCycleVec ι x.1 (i, b) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [triCycleVec_eval]; simp [(Finset.mem_filter.mp hx).2]
    rw [hother, add_zero]
    have hpart : s.filter (fun x : S ↦ x.1.1 = i) =
        Finset.biUnion Finset.univ (fun a : Fin 3 ↦ s.filter (fun x : S ↦ x.1 = (i, a))) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hxs, hxi⟩ ↦ ⟨x.1.2, hxs, Prod.ext hxi rfl⟩,
        fun ⟨_, hxs, hxa⟩ ↦ ⟨hxs, congrArg Prod.fst hxa⟩⟩
    rw [hpart, Finset.sum_biUnion (fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
      hne (Prod.mk.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)).2)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show coeff a * triCycleVec ι (i, a) (i, b) =
      ∑ x ∈ s.filter (fun x : S ↦ x.1 = (i, a)), g x * triCycleVec ι (i, a) (i, b) from
        Finset.sum_mul _ _ _]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  have hsum0 : coeff 0 + coeff 2 = 0 := by
    have h := congrArg (fun f : (ι × Fin 2) →₀ ZMod 2 ↦ f (i, 0)) hsum
    rw [heval_sum 0, Fin.sum_univ_three] at h; simpa [triCycleVec_eval] using h
  have hsum1 : coeff 1 + coeff 2 = 0 := by
    have h := congrArg (fun f : (ι × Fin 2) →₀ ZMod 2 ↦ f (i, 1)) hsum
    rw [heval_sum 1, Fin.sum_univ_three] at h; simpa [triCycleVec_eval] using h
  have hall_zero : ∀ k0 k1 k2 : ZMod 2,
      k0 + k2 = 0 → k1 + k2 = 0 → (k0 = 0 ∨ k1 = 0 ∨ k2 = 0) →
      k0 = 0 ∧ k1 = 0 ∧ k2 = 0 := by decide
  have hc_or : coeff 0 = 0 ∨ coeff 1 = 0 ∨ coeff 2 = 0 := by
    fin_cases c
    · exact Or.inl hcoeff_c
    · exact Or.inr (Or.inl hcoeff_c)
    · exact Or.inr (Or.inr hcoeff_c)
  obtain ⟨hz0, hz1, hz2⟩ := hall_zero (coeff 0) (coeff 1) (coeff 2) hsum0 hsum1 hc_or
  rw [← hcoeff_a₀]
  fin_cases a₀
  · exact hz0
  · exact hz1
  · exact hz2

private lemma not_indep_fiber_triCycleMatroid (ι : Type u) (i : ι) :
    ¬ (triCycleMatroid ι).Indep {p : ι × Fin 3 | p.1 = i} := by
  classical
  let F : Set (ι × Fin 3) := {p | p.1 = i}
  rw [triCycleMatroid_def, vectorMatroid_indep_iff]
  rintro ⟨-, hli⟩
  let x₀ : F := ⟨(i, 0), rfl⟩; let x₁ : F := ⟨(i, 1), rfl⟩; let x₂ : F := ⟨(i, 2), rfl⟩
  have h01 : x₀ ≠ x₁ := fun h ↦ by cases Subtype.mk.inj h
  have h02 : x₀ ≠ x₂ := fun h ↦ by cases Subtype.mk.inj h
  have h12 : x₁ ≠ x₂ := fun h ↦ by cases Subtype.mk.inj h
  let s : Finset F := {x₀, x₁, x₂}
  have hsum : ∑ x ∈ s, (1 : ZMod 2) • triCycleVec ι x.1 = 0 := by
    simp only [s, one_smul]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
    ext ⟨j, b⟩
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
    change triCycleVec ι (i, 0) (j, b) +
      (triCycleVec ι (i, 1) (j, b) + triCycleVec ι (i, 2) (j, b)) = 0
    rw [triCycleVec_eval, triCycleVec_eval, triCycleVec_eval]
    by_cases hij : i = j
    · subst hij
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      fin_cases b <;> simp [h11]
    · simp [hij]
  exact one_ne_zero (linearIndependent_iff'.mp hli s (fun _ ↦ 1) hsum x₀ (by simp [s]))

/-- The circuits of `triCycleMatroid ι` are precisely the `3`-element fibers `{p | p.1 = i}`. -/
theorem triCycleMatroid_isCircuit_iff {ι : Type u} {C : Set (ι × Fin 3)} :
    (triCycleMatroid ι).IsCircuit C ↔ ∃ i : ι, C = {p | p.1 = i} := by
  have hfiber_circ (i : ι) : (triCycleMatroid ι).IsCircuit {p | p.1 = i} := by
    rw [isCircuit_iff_forall_ssubset]
    refine ⟨dep_iff.mpr ⟨not_indep_fiber_triCycleMatroid ι i, subset_univ _⟩, fun J hJ ↦ ?_⟩
    refine indep_triCycleMatroid_of_forall_exists_notMem fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; by_contra hall; push Not at hall
      refine hJ.ne (Subset.antisymm hJ.subset fun p (hp : p.1 = j) ↦ ?_)
      rcases p with ⟨k, a⟩; change k = j at hp; exact hp ▸ hall a
    · exact ⟨0, fun hmem ↦ hji (hJ.subset hmem)⟩
  refine ⟨fun hC ↦ ?_, fun ⟨i, hCi⟩ ↦ hCi ▸ hfiber_circ i⟩
  have hnot_all : ¬ ∀ i : ι, ∃ c : Fin 3, (i, c) ∉ C :=
    fun hall ↦ hC.not_indep (indep_triCycleMatroid_of_forall_exists_notMem hall)
  push Not at hnot_all
  obtain ⟨i, hi⟩ := hnot_all
  have hsub : {p : ι × Fin 3 | p.1 = i} ⊆ C := by rintro ⟨j, a⟩ (hj : j = i); exact hj ▸ hi a
  exact ⟨i, ((hfiber_circ i).eq_of_subset_isCircuit hC hsub).symm⟩

/-- `triCycleMatroid ι` is loopless (every circuit has cardinality `3`). -/
instance instLooplessTriCycleMatroid (ι : Type u) : (triCycleMatroid ι).Loopless := by
  rw [loopless_iff_forall_isCircuit]
  intro C hC; obtain ⟨i, rfl⟩ := triCycleMatroid_isCircuit_iff.mp hC
  exact ⟨(i, 0), rfl, (i, 1), rfl, by simp⟩

/-- Signed circuit family on `triCycleMatroid ι`, orienting each fiber `{p | p.1 = i}` as
`posOf {p | p.1 = i}` and `negOf {p | p.1 = i}`. -/
def triCycleCircuits (ι : Type u) : Set (SignedSet (ι × Fin 3)) :=
  {X | ∃ i : ι, X = SignedSet.posOf {p | p.1 = i} ∨ X = SignedSet.negOf {p | p.1 = i}}

/-- Unfolding equation for `triCycleCircuits`. -/
theorem triCycleCircuits_def (ι : Type u) :
    triCycleCircuits ι =
      {X | ∃ i : ι, X = SignedSet.posOf {p | p.1 = i} ∨ X = SignedSet.negOf {p | p.1 = i}} := by
  rfl

private lemma fiber_eq_inj {ι : Type u} {i₁ i₂ : ι}
    (h : {p : ι × Fin 3 | p.1 = i₁} = {p : ι × Fin 3 | p.1 = i₂}) : i₁ = i₂ :=
  show (i₁, (0 : Fin 3)) ∈ {p : ι × Fin 3 | p.1 = i₂} from h ▸ rfl

/-- Canonical balanced orientation of `triCycleMatroid ι`. -/
def triCycleOrientation (ι : Type u) : (triCycleMatroid ι).Orientation where
  circuits := triCycleCircuits ι
  isSignature_circuits := by
    refine ⟨?_, ?_, ?_⟩
    · rintro X ⟨i, rfl | rfl⟩
      · exact ⟨triCycleMatroid_isCircuit_iff.mpr ⟨i, by simp⟩, i, Or.inr rfl⟩
      · exact ⟨triCycleMatroid_isCircuit_iff.mpr ⟨i, by simp⟩, i, Or.inl rfl⟩
    · intro C hC; obtain ⟨i, rfl⟩ := triCycleMatroid_isCircuit_iff.mp hC
      exact ⟨⟨(i, 0), rfl⟩, SignedSet.posOf {p | p.1 = i}, ⟨i, Or.inl rfl⟩, by simp⟩
    · rintro X ⟨i₁, rfl | rfl⟩ Y ⟨i₂, rfl | rfl⟩ hsupp <;>
        simp only [SignedSet.supp_posOf, SignedSet.supp_negOf] at hsupp <;>
        obtain rfl := fiber_eq_inj hsupp
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  circuit_elim := by
    rintro C₀ C₁ ⟨i₀, rfl | rfl⟩ ⟨i₁, rfl | rfl⟩ _ hneg _ ⟨he0, he1⟩
    · exact he1.elim
    · obtain rfl : i₀ = i₁ := he0.symm.trans he1; exact (hneg rfl).elim
    · exact he0.elim
    · exact he0.elim

@[simp]
theorem triCycleOrientation_circuits (ι : Type u) :
    (triCycleOrientation ι).circuits = triCycleCircuits ι := by rfl

/-- `triCycleOrientation ι` admits the positive circuit partition consisting of all fibers
`posOf {p | p.1 = i}`. -/
theorem admitsPosCircuitPartition_triCycleOrientation (ι : Type u) :
    AdmitsPosCircuitPartition (triCycleOrientation ι) := by
  rw [admitsPosCircuitPartition_iff]
  refine ⟨range fun i : ι ↦ SignedSet.posOf {p : ι × Fin 3 | p.1 = i}, ?_⟩
  rw [isPosCircuitPartition_iff]
  refine ⟨fun _ ⟨i, h⟩ ↦ h ▸ ⟨⟨i, Or.inl rfl⟩, SignedSet.isPositive_posOf _⟩, ?_, ?_⟩
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
    simp only [Function.onFun, SignedSet.supp_posOf]
    exact disjoint_left.mpr fun p hp1 hp2 ↦ hi_ne (hp1.symm.trans hp2)
  · ext ⟨i, _⟩
    simp only [mem_iUnion, exists_prop, mem_range, exists_exists_eq_and, SignedSet.supp_posOf,
      mem_ofPred_eq, triCycleMatroid_ground, mem_univ, iff_true]
    exact ⟨i, rfl⟩

/-- `triCycleOrientation ι` admits a directed circuit partition. -/
theorem admitsDirectedCircuitPartition_triCycleOrientation (ι : Type u) :
    AdmitsDirectedCircuitPartition (triCycleOrientation ι) :=
  (admitsDirectedCircuitPartition_iff_admitsPosCircuitPartition (triCycleOrientation ι)).mpr
    (admitsPosCircuitPartition_triCycleOrientation ι)

/-- `triCycleOrientation ι` is balanced. -/
theorem isBalanced_triCycleOrientation (ι : Type u) :
    IsBalanced (triCycleOrientation ι) :=
  (admitsPosCircuitPartition_triCycleOrientation ι).isBalanced_of_isBinary
    (isBinary_triCycleMatroid ι)

/-- Whenever `ι` is nonempty, `(triCycleOrientation ι).cocircuits` is nonempty. -/
theorem cocircuits_nonempty_triCycleOrientation {ι : Type u} [Nonempty ι] :
    (triCycleOrientation ι).cocircuits.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcirc : (triCycleMatroid ι).IsCircuit {p : ι × Fin 3 | p.1 = i₀} :=
    triCycleMatroid_isCircuit_iff.mpr ⟨i₀, rfl⟩
  have hss : ({(i₀, (0 : Fin 3))} : Set (ι × Fin 3)) ⊂ {p | p.1 = i₀} :=
    ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr rfl, fun hEq ↦ by
      have hmem : (i₀, (1 : Fin 3)) ∈ ({(i₀, (0 : Fin 3))} : Set (ι × Fin 3)) := hEq ▸ rfl
      simp at hmem⟩
  obtain ⟨K, hK, -⟩ :=
    (hcirc.ssubset_indep hss).exists_isCocircuit_inter_eq_mem (mem_singleton (i₀, 0))
  obtain ⟨D, hD, -⟩ := (triCycleOrientation ι).isSignature_cocircuits.exists_mem_supp_eq hK
  exact ⟨D, hD⟩

/-- Explicit uncountable finitary binary matroid `triCycleMatroid` indexed by
`(Cardinal.aleph 1).ord.ToType`. -/
noncomputable def uncountableTriangleMatroid :
    Matroid ((Cardinal.aleph (1 : Ordinal.{u})).ord.ToType × Fin 3) :=
  triCycleMatroid (Cardinal.aleph (1 : Ordinal.{u})).ord.ToType

/-- Unfolding equation for `uncountableTriangleMatroid`. -/
theorem uncountableTriangleMatroid_def :
    uncountableTriangleMatroid.{u} =
      triCycleMatroid (Cardinal.aleph (1 : Ordinal.{u})).ord.ToType := by rfl

/-- `uncountableTriangleMatroid` is finitary. -/
instance instFinitaryUncountableTriangleMatroid : uncountableTriangleMatroid.{u}.Finitary := by
  rw [uncountableTriangleMatroid_def]; infer_instance

/-- `uncountableTriangleMatroid` is loopless. -/
instance instLooplessUncountableTriangleMatroid : uncountableTriangleMatroid.{u}.Loopless := by
  rw [uncountableTriangleMatroid_def]; infer_instance

/-- Canonical balanced orientation of `uncountableTriangleMatroid`. -/
noncomputable def uncountableTriangleOrientation : uncountableTriangleMatroid.{u}.Orientation :=
  triCycleOrientation (Cardinal.aleph (1 : Ordinal.{u})).ord.ToType

@[simp]
theorem uncountableTriangleOrientation_circuits :
    uncountableTriangleOrientation.{u}.circuits =
      triCycleCircuits (Cardinal.aleph (1 : Ordinal.{u})).ord.ToType := by rfl

/-- The ground set of `uncountableTriangleMatroid` is uncountable (`ℵ₀ < #E`). -/
theorem aleph0_lt_mk_uncountableTriangleMatroid_ground :
    Cardinal.aleph0 < #uncountableTriangleMatroid.{u}.E := by
  let f : (Cardinal.aleph (1 : Ordinal.{u})).ord.ToType → uncountableTriangleMatroid.{u}.E :=
    fun i ↦ ⟨(i, 0), by simp [uncountableTriangleMatroid_def]⟩
  have hfinj : Injective f := fun _ _ h ↦ (Prod.mk.inj (Subtype.mk.inj h)).1
  have hle : Cardinal.aleph (1 : Ordinal.{u}) ≤ #uncountableTriangleMatroid.{u}.E :=
    (Cardinal.mk_ord_toType (Cardinal.aleph (1 : Ordinal.{u}))).symm.trans_le
      (Cardinal.mk_le_of_injective hfinj)
  exact Cardinal.aleph0_lt_aleph_one.trans_le hle

private instance instNonemptyAlephOneOrdToType :
    Nonempty (Cardinal.aleph (1 : Ordinal.{u})).ord.ToType := by
  rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
  exact (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne'

/-- **Uncountable Balanced Binary Oriented Matroid Benchmark**: `uncountableTriangleMatroid` and
`uncountableTriangleOrientation` jointly inhabit `IsBinary`, `Loopless`, uncountable ground-set
cardinality, nonempty cocircuit signature, `IsBalanced`, and `AdmitsDirectedCircuitPartition`. -/
theorem exists_uncountable_isBinary_isBalanced_admitsDirectedCircuitPartition :
    ∃ (M : Matroid ((Cardinal.aleph (1 : Ordinal.{u})).ord.ToType × Fin 3))
      (_ : M.Finitary) (O : M.Orientation),
      M.IsBinary ∧
      M.Loopless ∧
      Cardinal.aleph0 < #M.E ∧
      O.cocircuits.Nonempty ∧
      IsBalanced O ∧
      AdmitsDirectedCircuitPartition O := by
  exact ⟨uncountableTriangleMatroid.{u}, inferInstance, uncountableTriangleOrientation.{u},
    isBinary_triCycleMatroid _, inferInstance,
    aleph0_lt_mk_uncountableTriangleMatroid_ground,
    cocircuits_nonempty_triCycleOrientation,
    isBalanced_triCycleOrientation _,
    admitsDirectedCircuitPartition_triCycleOrientation _⟩

/-- **Joint Intended-Domain Non-Vacuity for Elementary-Submodel Restriction**: on the uncountable
binary balanced oriented matroid `(uncountableTriangleMatroid, uncountableTriangleOrientation)`,
there exist a regular uncountable cardinal `Θ`, a ground-set coding `c`, and a proper countable
elementary submodel `ℰ ≺ H_ Θ` satisfying all hypotheses of
`isBalanced_restrict_decodeSet_of_isElementarySubmodel`, yielding a countable balanced
restriction strictly smaller than `uncountableTriangleMatroid.E`. -/
theorem exists_uncountable_elementarySubmodel_restrict_isBalanced_witness :
    ∃ (Θ : Cardinal.{u}) (c : GroundZFCoding uncountableTriangleMatroid.{u}.E) (ℰ : ZFSet.{u}),
      Θ.IsRegular ∧
      Cardinal.aleph0 < Θ ∧
      ZFSet.IsElementarySubmodel ℰ (H_ Θ) ∧
      ℰ.card.ord.toZFSet ⊆ ℰ ∧
      c.encodeOrientation uncountableTriangleOrientation.{u} ∈ ℰ ∧
      #(c.decodeSet ℰ) ≤ Cardinal.aleph0 ∧
      #(c.decodeSet ℰ) < #uncountableTriangleMatroid.{u}.E ∧
      IsBalanced (uncountableTriangleOrientation.{u}.restrict (c.decodeSet_subset ℰ)) := by
  let M := uncountableTriangleMatroid.{u}
  let O := uncountableTriangleOrientation.{u}
  have hbin : M.IsBinary := isBinary_triCycleMatroid _
  have hbal : IsBalanced O := isBalanced_triCycleOrientation _
  let Θ := regularCodingBound M.E Cardinal.aleph0
  have hΘ_reg : Θ.IsRegular := isRegular_regularCodingBound M.E Cardinal.aleph0
  have hΘ_gt : Cardinal.aleph0 < Θ := aleph0_lt_regularCodingBound M.E Cardinal.aleph0
  let c : GroundZFCoding M.E := defaultGroundZFCoding M.E
  have hO_H : c.encodeOrientation O ∈ H_ Θ :=
    c.encodeOrientation_mem_hereditarilyLt_regularCodingBound O Cardinal.aleph0
  let seed : ZFSet.{u} := {c.encodeOrientation O}
  have hseed_sub : seed ⊆ H_ Θ := fun z hz ↦ (ZFSet.mem_singleton.mp hz) ▸ hO_H
  have hseed_card : seed.card ≤ Cardinal.aleph0 :=
    ZFSet.card_singleton.trans_le Cardinal.one_le_aleph0
  obtain ⟨ℰ, hℰ, hseed_ℰ, hℰ_card⟩ :=
    ZFSet.exists_isElementarySubmodel_hereditarilyLt_card_eq le_rfl hΘ_gt hseed_sub hseed_card
  have hcard_sub : ℰ.card.ord.toZFSet ⊆ ℰ := by
    rw [hℰ_card, Cardinal.ord_aleph0]
    intro z hz; obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hγ
    exact hℰ.nat_toZFSet_mem hΘ_gt.le n
  have hO_ℰ : c.encodeOrientation O ∈ ℰ := hseed_ℰ (ZFSet.mem_singleton.mpr rfl)
  have hdec_le : #(c.decodeSet ℰ) ≤ Cardinal.aleph0 := by
    rw [c.mk_decodeSet ℰ]
    exact (ZFSet.card_mono (fun _ hz ↦ (ZFSet.mem_inter.mp hz).1)).trans_eq hℰ_card
  exact ⟨Θ, c, ℰ, hΘ_reg, hΘ_gt, hℰ, hcard_sub, hO_ℰ, hdec_le,
    hdec_le.trans_lt aleph0_lt_mk_uncountableTriangleMatroid_ground,
    isBalanced_restrict_decodeSet_of_isElementarySubmodel c hbin hbal hΘ_gt.le
      hℰ hcard_sub hO_ℰ⟩

end UncountableBenchmark

end Papers.arxiv_2406_12811
