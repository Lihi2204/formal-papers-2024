module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2407_10891.MooreInterval
public import Papers.arxiv_2407_10891.PermFacet

/-!
# Part I: Active-Group Placement, Cube Partition, and Local Coordinates

Formalizes the geometric half of Part I of Kolomatskaia, *You Wouldn't Permutahedron*
(`arXiv:2407.10891`): the active-group placement algorithm assigning each facet `F : PermFacet n`
to a region of `MooreCube n = [0, 1] × [0, 2] × ⋯ × [0, n]`, the disjoint-partition theorem,
top-facet interior and dimension theorems, face refinement, and local block cube coordinates.
All theorems are proved under standard Lean axioms.

## Main declarations

* `PermFacet.letterOfCoord`, `PermFacet.leftCount`, `PermFacet.activeWidth`,
  `PermFacet.coordSet`, `PermFacet.region`, `PermFacet.closedRegion`: active-group placement
  regions in `MooreCube n`.
* `PermFacet.extendFacetAt`, `enclosingFacet`, `existsUnique_permFacet_mem`,
  `permFacet_region_pairwiseDisjoint`, `iUnion_permFacet_region`: main theorem that the facet
  regions disjointly partition `MooreCube n`.
* `PermFacet.region_top`, `PermFacet.mem_region_top_iff`, `PermFacet.card_openCoords_eq_dim`:
  top-facet interior and dimension characterizations.
* `PermFacet.Refines`, `PermFacet.closedRegion_subset_of_refines`,
  `PermFacet.mem_closedRegion_iff_refines`: face refinement and boundary consistency.
* `PermFacet.blockCoordIdx`, `PermFacet.blockLocalPoint`, `PermFacet.continuous_blockLocalPoint`,
  `PermFacet.blockLocalPoint_mem_region_top`, `PermFacet.restrictToBlock`,
  `PermFacet.blockLocalPoint_mem_restrictToBlock`: local block cube coordinates.

## Source correspondence

* Part I (`main.tex`, lines 371–387, 411, 456–461): `letterOfCoord`, `leftCount`, `activeWidth`,
  `coordSet`, `region`, `enclosingFacet`, `existsUnique_permFacet_mem`, `region_top`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

public section

namespace PermFacet

/-! ### Section 3: Active-Group Placement Algorithm, Regions, and Main Theorem -/

/-- The newest letter `n - 1 - j` placed at cube coordinate `j : Fin n`. -/
def letterOfCoord (n : ℕ) (j : Fin n) : Fin (n + 1) := ⟨n - 1 - j.val, by omega⟩

theorem letterOfCoord_val (n : ℕ) (j : Fin n) : (letterOfCoord n j).val = n - 1 - j.val := by rfl

theorem letterOfCoord_def (n : ℕ) (j : Fin n) : letterOfCoord n j = ⟨n - 1 - j.val, by omega⟩ := by
  rfl

@[simp] theorem letterOfCoord_last (n : ℕ) : letterOfCoord (n + 1) (Fin.last n) = 0 := by
  ext; simp [letterOfCoord_val]

@[simp] theorem letterOfCoord_castSucc (n : ℕ) (j : Fin n) :
    letterOfCoord (n + 1) j.castSucc = (letterOfCoord n j).succ := by
  ext; simp only [letterOfCoord_val, Fin.val_castSucc, Fin.val_succ]; omega

/-- Number of letters `x ≥ letterOfCoord n j` strictly to the left of the active block. -/
def leftCount {n : ℕ} (F : PermFacet n) (j : Fin n) : ℕ :=
  let a := letterOfCoord n j
  ((F.1.take (F.blockIdx a).val).map fun B ↦ (B.filter (a ≤ ·)).card).sum

/-- Width of the active interval for `letterOfCoord n j` in `F`. -/
def activeWidth {n : ℕ} (F : PermFacet n) (j : Fin n) : ℕ :=
  let a := letterOfCoord n j
  ((F.1[F.blockIdx a]).filter (a ≤ ·)).card - 1

theorem leftCount_def {n : ℕ} (F : PermFacet n) (j : Fin n) :
    F.leftCount j =
      ((F.1.take (F.blockIdx (letterOfCoord n j)).val).map fun B ↦
        (B.filter (letterOfCoord n j ≤ ·)).card).sum := by rfl

theorem activeWidth_def {n : ℕ} (F : PermFacet n) (j : Fin n) :
    F.activeWidth j =
      ((F.1[F.blockIdx (letterOfCoord n j)]).filter (letterOfCoord n j ≤ ·)).card - 1 := by rfl

theorem leftCount_eq_card_filter {n : ℕ} (F : PermFacet n) (j : Fin n) :
    F.leftCount j =
      (Finset.univ.filter fun x : Fin (n + 1) ↦
        letterOfCoord n j < x ∧
          (F.blockIdx x).val < (F.blockIdx (letterOfCoord n j)).val).card := by
  set a := letterOfCoord n j
  set k := F.blockIdx a
  rw [leftCount_def]
  have hP : ((F.1.take k.val).map fun B ↦ B.filter (a ≤ ·)).Pairwise Disjoint :=
    (F.pairwise_disjoint.take).map _ fun _ _ h ↦ Finset.disjoint_filter_filter h
  have hmap : ((F.1.take k.val).map fun B ↦ (B.filter (a ≤ ·)).card) =
      ((F.1.take k.val).map fun B ↦ B.filter (a ≤ ·)).map Finset.card := by
    rw [List.map_map]; rfl
  rw [hmap, ← card_foldr_union_of_pairwise hP]
  congr 1; ext x
  rw [mem_foldr_union_iff]
  simp only [List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨C, ⟨B, hB, rfl⟩, hxC⟩
    rcases Finset.mem_filter.1 hxC with ⟨hxB, hax⟩
    rcases List.getElem_of_mem hB with ⟨m, hm, rfl⟩
    have hmlt : m < k.val := by rw [List.length_take] at hm; omega
    have hxB' : x ∈ F.1[m]'(hmlt.trans k.isLt) := by simpa using hxB
    have hidx : F.blockIdx x = ⟨m, hmlt.trans k.isLt⟩ := F.blockIdx_eq_of_mem hxB'
    have hne : x ≠ a := fun hxa ↦ by
      have hval := congrArg Fin.val (hidx.symm.trans (by rw [hxa]))
      dsimp at hval; omega
    exact ⟨lt_of_le_of_ne hax hne.symm, by simp [hidx, hmlt]⟩
  · rintro ⟨hax, hlt⟩
    refine ⟨F.1[F.blockIdx x].filter (a ≤ ·), ⟨F.1[F.blockIdx x], ?_, rfl⟩,
      Finset.mem_filter.2 ⟨F.mem_getElem_blockIdx x, hax.le⟩⟩
    have hmem : F.1[F.blockIdx x] = (F.1.take k.val)[(F.blockIdx x).val]'(by
      rw [List.length_take]; omega) := by simp
    rw [hmem]; exact List.getElem_mem ..

theorem activeWidth_eq_card_filter {n : ℕ} (F : PermFacet n) (j : Fin n) :
    F.activeWidth j =
      (Finset.univ.filter fun x : Fin (n + 1) ↦
        letterOfCoord n j < x ∧ F.blockIdx x = F.blockIdx (letterOfCoord n j)).card := by
  set a := letterOfCoord n j
  rw [activeWidth_def]
  have ha : a ∈ (F.1[F.blockIdx a]).filter (a ≤ ·) :=
    Finset.mem_filter.2 ⟨F.mem_getElem_blockIdx a, le_rfl⟩
  rw [← Finset.card_erase_of_mem ha]
  congr 1; ext x
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
    F.mem_getElem_iff_eq_blockIdx]
  exact ⟨fun ⟨hne, hidx, hle⟩ ↦ ⟨lt_of_le_of_ne hle hne.symm, hidx⟩,
    fun ⟨hlt, hidx⟩ ↦ ⟨ne_of_gt hlt, hidx, hlt.le⟩⟩

theorem leftCount_add_activeWidth_eq_card_filter {n : ℕ} (F : PermFacet n) (j : Fin n) :
    F.leftCount j + F.activeWidth j =
      (Finset.univ.filter fun x : Fin (n + 1) ↦
        letterOfCoord n j < x ∧
          (F.blockIdx x).val ≤ (F.blockIdx (letterOfCoord n j)).val).card := by
  set a := letterOfCoord n j
  rw [leftCount_eq_card_filter, activeWidth_eq_card_filter]
  have hdisj : Disjoint
      (Finset.univ.filter fun x : Fin (n + 1) ↦ a < x ∧ (F.blockIdx x).val < (F.blockIdx a).val)
      (Finset.univ.filter fun x : Fin (n + 1) ↦ a < x ∧ F.blockIdx x = F.blockIdx a) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h2.2] at h1; exact lt_irrefl _ h1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h2]⟩),
    fun ⟨h1, h2⟩ ↦ (lt_or_eq_of_le h2).elim (fun h ↦ Or.inl ⟨h1, h⟩)
      (fun h ↦ Or.inr ⟨h1, Fin.ext h⟩)⟩

theorem leftCount_add_activeWidth_le {n : ℕ} (F : PermFacet n) (j : Fin n) :
    F.leftCount j + F.activeWidth j ≤ j.val + 1 := by
  rw [leftCount_add_activeWidth_eq_card_filter]
  have hle := Finset.card_le_card (s := Finset.univ.filter fun x : Fin (n + 1) ↦
    letterOfCoord n j < x ∧ (F.blockIdx x).val ≤ (F.blockIdx (letterOfCoord n j)).val)
    (t := Finset.univ.filter fun x : Fin (n + 1) ↦ letterOfCoord n j < x)
    (fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.1⟩)
  rw [card_filter_lt_fin] at hle
  have ha : (letterOfCoord n j).val = n - 1 - j.val := letterOfCoord_val n j
  omega

/-- Key recursion lemma (left count) for `G.restrictPred`. -/
theorem leftCount_castSucc {n : ℕ} (G : PermFacet (n + 1)) (j : Fin n) :
    G.leftCount j.castSucc = G.restrictPred.leftCount j := by
  rw [leftCount_eq_card_filter, leftCount_eq_card_filter, letterOfCoord_castSucc,
    card_filter_fin_succ _ (by simp)]
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_lt_succ_iff,
    blockIdx_lt_restrictPred_iff]

/-- Key recursion lemma (active width) for `G.restrictPred`. -/
theorem activeWidth_castSucc {n : ℕ} (G : PermFacet (n + 1)) (j : Fin n) :
    G.activeWidth j.castSucc = G.restrictPred.activeWidth j := by
  rw [activeWidth_eq_card_filter, activeWidth_eq_card_filter, letterOfCoord_castSucc,
    card_filter_fin_succ _ (by simp)]
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_lt_succ_iff,
    blockIdx_eq_restrictPred_iff]

private theorem card_filter_blockIdx_lt {n : ℕ} (F : PermFacet n) (k : ℕ) (hk : k ≤ F.1.length) :
    (Finset.univ.filter fun x : Fin (n + 1) ↦ (F.blockIdx x).val < k).card =
      ((F.1.take k).map Finset.card).sum := by
  rw [← card_foldr_union_of_pairwise F.pairwise_disjoint.take]
  congr 1; ext x; rw [mem_foldr_union_iff, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  constructor
  · intro hlt
    refine ⟨F.1[F.blockIdx x], ?_, F.mem_getElem_blockIdx x⟩
    have heq : F.1[F.blockIdx x] = (F.1.take k)[(F.blockIdx x).val]'(by
      rw [List.length_take]; omega) := by simp
    rw [heq]; exact List.getElem_mem ..
  · rintro ⟨B, hB, hxB⟩
    rcases List.getElem_of_mem hB with ⟨r, hr, rfl⟩
    have hrlt : r < k := by rw [List.length_take] at hr; omega
    have hidx := F.blockIdx_eq_of_mem (i := ⟨r, hrlt.trans_le hk⟩) (by simpa using hxB)
    simp [hidx, hrlt]

theorem leftCount_insertDiscrete_last {n : ℕ} (F : PermFacet n) (l : Fin (F.1.length + 1)) :
    (F.insertDiscrete l).leftCount (Fin.last n) = ((F.1.take l.val).map Finset.card).sum := by
  rw [leftCount_eq_card_filter, letterOfCoord_last, card_filter_fin_succ _ (by simp),
    ← card_filter_blockIdx_lt F l.val (Nat.le_of_lt_succ l.isLt)]
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pos,
    blockIdx_insertDiscrete_zero, blockIdx_insertDiscrete_succ]
  split_ifs with h <;> simp [h]; omega

theorem activeWidth_insertDiscrete_last {n : ℕ} (F : PermFacet n) (l : Fin (F.1.length + 1)) :
    (F.insertDiscrete l).activeWidth (Fin.last n) = 0 := by
  rw [activeWidth_eq_card_filter, letterOfCoord_last, card_filter_fin_succ _ (by simp)]
  have he : (Finset.univ.filter fun y : Fin (n + 1) ↦
      (0 : Fin (n + 2)) < y.succ ∧
        (F.insertDiscrete l).blockIdx y.succ = (F.insertDiscrete l).blockIdx 0) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro _ h; have hv := congrArg Fin.val h
    rw [blockIdx_insertDiscrete_zero, blockIdx_insertDiscrete_succ] at hv; split_ifs at hv <;> omega
  rw [he, Finset.card_empty]

theorem leftCount_insertIntoGroup_last {n : ℕ} (F : PermFacet n) (l : Fin F.1.length) :
    (F.insertIntoGroup l).leftCount (Fin.last n) = ((F.1.take l.val).map Finset.card).sum := by
  rw [leftCount_eq_card_filter, letterOfCoord_last, card_filter_fin_succ _ (by simp),
    ← card_filter_blockIdx_lt F l.val l.isLt.le]
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pos,
    blockIdx_insertIntoGroup_zero, blockIdx_insertIntoGroup_succ]

theorem activeWidth_insertIntoGroup_last {n : ℕ} (F : PermFacet n) (l : Fin F.1.length) :
    (F.insertIntoGroup l).activeWidth (Fin.last n) = (F.1[l]).card := by
  rw [activeWidth_eq_card_filter, letterOfCoord_last, card_filter_fin_succ _ (by simp)]
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pos,
    F.mem_getElem_iff_eq_blockIdx, Fin.ext_iff, blockIdx_insertIntoGroup_zero,
    blockIdx_insertIntoGroup_succ]

/-- Coordinate interval/singleton assigned to facet `F` at coordinate `j`. -/
def coordSet {n : ℕ} (F : PermFacet n) (j : Fin n) : Set ℝ :=
  if F.activeWidth j = 0 then {(F.leftCount j : ℝ)}
  else Set.Ioo (F.leftCount j : ℝ) ((F.leftCount j + F.activeWidth j : ℕ) : ℝ)

theorem coordSet_def {n : ℕ} (F : PermFacet n) (j : Fin n) :
    F.coordSet j =
      if F.activeWidth j = 0 then {(F.leftCount j : ℝ)}
      else Set.Ioo (F.leftCount j : ℝ) ((F.leftCount j + F.activeWidth j : ℕ) : ℝ) := by rfl

theorem coordSet_of_activeWidth_eq_zero {n : ℕ} (F : PermFacet n) (j : Fin n)
    (h : F.activeWidth j = 0) : F.coordSet j = {(F.leftCount j : ℝ)} := by
  rw [coordSet_def]; exact ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

theorem coordSet_of_activeWidth_ne_zero {n : ℕ} (F : PermFacet n) (j : Fin n)
    (h : F.activeWidth j ≠ 0) :
    F.coordSet j = Set.Ioo (F.leftCount j : ℝ) ((F.leftCount j + F.activeWidth j : ℕ) : ℝ) := by
  rw [coordSet_def]; exact ite_eq_right_iff.mpr fun h' ↦ (h h').elim

theorem coordSet_castSucc {n : ℕ} (G : PermFacet (n + 1)) (j : Fin n) :
    G.coordSet j.castSucc = G.restrictPred.coordSet j := by
  rw [coordSet_def, coordSet_def, leftCount_castSucc, activeWidth_castSucc]

/-- The open-and-singleton region of `MooreCube n` assigned to facet `F`. -/
def region {n : ℕ} (F : PermFacet n) : Set (MooreCube n) :=
  {p | ∀ j : Fin n, (p j : ℝ) ∈ F.coordSet j}

theorem mem_region_iff {n : ℕ} {F : PermFacet n} {p : MooreCube n} :
    p ∈ F.region ↔ ∀ j : Fin n, (p j : ℝ) ∈ F.coordSet j := Iff.rfl

/-- The closed box in `MooreCube n` bounding facet `F`. -/
def closedRegion {n : ℕ} (F : PermFacet n) : Set (MooreCube n) :=
  {p | ∀ j : Fin n, (F.leftCount j : ℝ) ≤ (p j : ℝ) ∧
    (p j : ℝ) ≤ ((F.leftCount j + F.activeWidth j : ℕ) : ℝ)}

theorem mem_closedRegion_iff {n : ℕ} {F : PermFacet n} {p : MooreCube n} :
    p ∈ F.closedRegion ↔ ∀ j : Fin n, (F.leftCount j : ℝ) ≤ (p j : ℝ) ∧
      (p j : ℝ) ≤ ((F.leftCount j + F.activeWidth j : ℕ) : ℝ) := Iff.rfl

theorem region_subset_closedRegion {n : ℕ} (F : PermFacet n) : F.region ⊆ F.closedRegion := by
  intro p hp j
  have hj := hp j
  by_cases h0 : F.activeWidth j = 0
  · rw [coordSet_of_activeWidth_eq_zero F j h0, Set.mem_singleton_iff] at hj
    rw [hj, h0, add_zero]; exact ⟨le_rfl, le_rfl⟩
  · rw [coordSet_of_activeWidth_ne_zero F j h0, Set.mem_Ioo] at hj
    exact ⟨hj.1.le, hj.2.le⟩

theorem region_nonempty {n : ℕ} (F : PermFacet n) : F.region.Nonempty := by
  refine ⟨fun j ↦ MooreInterval.mkReal ((F.leftCount j : ℝ) + (F.activeWidth j : ℝ) / 2)
    (by positivity) ?_, fun j ↦ ?_⟩
  · have hle : (F.leftCount j + F.activeWidth j : ℝ) ≤ (j.val + 1 : ℕ) := by
      exact_mod_cast F.leftCount_add_activeWidth_le j
    have hw : (0 : ℝ) ≤ F.activeWidth j := Nat.cast_nonneg _
    push_cast at hle ⊢; linarith
  · by_cases h0 : F.activeWidth j = 0
    · rw [coordSet_of_activeWidth_eq_zero F j h0]; simp [h0]
    · rw [coordSet_of_activeWidth_ne_zero F j h0]
      have hpos : (0 : ℝ) < F.activeWidth j := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
      simp only [MooreInterval.coe_mkReal, Set.mem_Ioo]
      constructor <;> (push_cast; linarith)

/-! #### Partition of `[0, n + 1]` by cumulative block sizes and the enclosing facet -/

private theorem prefixSum_strictMono {n : ℕ} (F : PermFacet n) :
    StrictMono fun k : Fin (F.1.length + 1) ↦ ((F.1.take k.val).map Finset.card).sum := by
  have hstep : ∀ k : ℕ, k < F.1.length →
      ((F.1.take k).map Finset.card).sum < ((F.1.take (k + 1)).map Finset.card).sum := by
    intro k hk
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    have hpos : 0 < (F.1[k]).card := (F.nonempty_of_mem (List.getElem_mem hk)).card_pos
    omega
  intro a b hab
  dsimp only
  have haux : ∀ d : ℕ, a.val + d + 1 ≤ F.1.length →
      ((F.1.take a.val).map Finset.card).sum <
        ((F.1.take (a.val + d + 1)).map Finset.card).sum := by
    intro d hd; induction d with
    | zero => exact hstep a.val (by omega)
    | succ d ih => exact (ih (by omega)).trans (hstep (a.val + d + 1) (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show a.val < b.val from hab)
  have hbd : b.val = a.val + d + 1 := by omega
  rw [hbd]; exact haux d (by have := b.isLt; omega)

private theorem prefixSum_succ {n : ℕ} (F : PermFacet n) (l : Fin F.1.length) :
    ((F.1.take (l.val + 1)).map Finset.card).sum =
      ((F.1.take l.val).map Finset.card).sum + (F.1[l]).card := by
  rw [List.take_add_one, List.getElem?_eq_getElem l.isLt, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]; rfl

private theorem prefixSum_eq_self {n : ℕ} (F : PermFacet n) :
    ((F.1.take F.1.length).map Finset.card).sum = n + 1 := by
  rw [List.take_length, F.sum_card_eq]

/-- Given `F : PermFacet n` and `x ∈ [0, n + 1]`, inserts `0` into `F` at the unique discrete
position or open block determined by `x`. -/
noncomputable def extendFacetAt {n : ℕ} (F : PermFacet n) (x : MooreInterval (n + 1)) :
    PermFacet (n + 1) := by
  classical
  let S : ℕ → ℕ := fun k ↦ ((F.1.take k).map Finset.card).sum
  let T : Finset ℕ := (Finset.range (F.1.length + 1)).filter fun k ↦ (S k : ℝ) ≤ (x : ℝ)
  have h0T : 0 ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos _), by
    simpa [S] using x.nonneg⟩
  let l : ℕ := T.max' ⟨0, h0T⟩
  have hlT : l ∈ T := Finset.max'_mem T ⟨0, h0T⟩
  have hl_lt : l < F.1.length + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hlT).1
  have hl_le : (S l : ℝ) ≤ (x : ℝ) := (Finset.mem_filter.1 hlT).2
  exact if hEq : (x : ℝ) = (S l : ℝ) then
    F.insertDiscrete ⟨l, hl_lt⟩
  else
    F.insertIntoGroup ⟨l, by
      by_contra hge
      have hleq : l = F.1.length := by omega
      have hmax : S l = n + 1 := by rw [hleq]; exact prefixSum_eq_self F
      exact hEq (le_antisymm (by rw [hmax]; exact x.le_natCast) hl_le)⟩

theorem extendFacetAt_restrictPred {n : ℕ} (F : PermFacet n) (x : MooreInterval (n + 1)) :
    (extendFacetAt F x).restrictPred = F := by
  classical
  unfold extendFacetAt; dsimp only; split_ifs <;> simp

theorem mem_coordSet_extendFacetAt_last {n : ℕ} (F : PermFacet n) (x : MooreInterval (n + 1)) :
    (x : ℝ) ∈ (extendFacetAt F x).coordSet (Fin.last n) := by
  classical
  unfold extendFacetAt; dsimp only
  split_ifs with hEq
  · rw [coordSet_of_activeWidth_eq_zero _ _ (activeWidth_insertDiscrete_last F _),
      leftCount_insertDiscrete_last]
    exact Set.mem_singleton_iff.2 hEq
  · set S : ℕ → ℕ := fun k ↦ ((F.1.take k).map Finset.card).sum
    set T : Finset ℕ := (Finset.range (F.1.length + 1)).filter fun k ↦ (S k : ℝ) ≤ (x : ℝ)
    have h0T : 0 ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos _), by
      simpa [S] using x.nonneg⟩
    set l : ℕ := T.max' ⟨0, h0T⟩
    have hlT : l ∈ T := Finset.max'_mem T ⟨0, h0T⟩
    have hl_lt : l < F.1.length + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hlT).1
    have hl_le : (S l : ℝ) ≤ (x : ℝ) := (Finset.mem_filter.1 hlT).2
    have hl_lt' : l < F.1.length := by
      by_contra hge
      have hleq : l = F.1.length := by omega
      have hmax : S l = n + 1 := by rw [hleq]; exact prefixSum_eq_self F
      have hxle : (x : ℝ) ≤ (S l : ℝ) := by rw [hmax]; exact x.le_natCast
      exact hEq (le_antisymm hxle hl_le)
    let lFin : Fin F.1.length := ⟨l, hl_lt'⟩
    have hpos : (F.1[lFin]).card ≠ 0 :=
      Nat.ne_of_gt (F.nonempty_of_mem (List.getElem_mem hl_lt')).card_pos
    rw [coordSet_of_activeWidth_ne_zero _ _ (by rw [activeWidth_insertIntoGroup_last]; exact hpos),
      leftCount_insertIntoGroup_last, activeWidth_insertIntoGroup_last]
    refine ⟨lt_of_le_of_ne hl_le (Ne.symm hEq), ?_⟩
    have hlt_next : (x : ℝ) < (S (l + 1) : ℝ) := by
      by_contra hge; push Not at hge
      have := Finset.le_max' T (l + 1)
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hge⟩)
      omega
    have hSnext : S (l + 1) = S l + (F.1[lFin]).card := prefixSum_succ F lFin
    rw [← hSnext]; exact hlt_next

/-- The unique facet of `PermFacet n` containing `p : MooreCube n`. -/
noncomputable def enclosingFacet : {n : ℕ} → MooreCube n → PermFacet n
  | 0, _ => PermFacet.uniqueZero
  | n + 1, p => extendFacetAt (enclosingFacet (fun j : Fin n ↦ p j.castSucc)) (p (Fin.last n))

@[simp] theorem enclosingFacet_zero (p : MooreCube 0) :
    enclosingFacet p = PermFacet.uniqueZero := by rfl

theorem enclosingFacet_succ {n : ℕ} (p : MooreCube (n + 1)) :
    enclosingFacet p =
      extendFacetAt (enclosingFacet (fun j : Fin n ↦ p j.castSucc)) (p (Fin.last n)) := by rfl

theorem mem_region_enclosingFacet : ∀ {n : ℕ} (p : MooreCube n), p ∈ (enclosingFacet p).region
  | 0, _ => fun j ↦ j.elim0
  | n + 1, p => fun j ↦
    Fin.lastCases (by rw [enclosingFacet_succ]; exact mem_coordSet_extendFacetAt_last _ _)
      (fun i ↦ by
        rw [enclosingFacet_succ, coordSet_castSucc, extendFacetAt_restrictPred]
        exact mem_region_enclosingFacet (fun k : Fin n ↦ p k.castSucc) i) j

private theorem not_mem_Ioo_prefixSum {n : ℕ} (F : PermFacet n) (l₁ : Fin (F.1.length + 1))
    (l₂ : Fin F.1.length) {r : ℝ}
    (h1 : r = (((F.1.take l₁.val).map Finset.card).sum : ℝ))
    (h2 : r ∈ Set.Ioo (((F.1.take l₂.val).map Finset.card).sum : ℝ)
      ((((F.1.take l₂.val).map Finset.card).sum + (F.1[l₂]).card : ℕ) : ℝ)) : False := by
  have hS := prefixSum_strictMono F
  rw [h1] at h2
  have hlt1 : ((F.1.take l₂.val).map Finset.card).sum <
      ((F.1.take l₁.val).map Finset.card).sum := by exact_mod_cast h2.1
  have hlt2 : ((F.1.take l₁.val).map Finset.card).sum <
      ((F.1.take (l₂.val + 1)).map Finset.card).sum := by
    rw [prefixSum_succ]; exact_mod_cast h2.2
  have h1' : (⟨l₂.val, by omega⟩ : Fin (F.1.length + 1)) < l₁ := hS.lt_iff_lt.1 hlt1
  have h2' : l₁ < ⟨l₂.val + 1, by omega⟩ := hS.lt_iff_lt.1 hlt2
  exact absurd h2' (not_lt_of_ge (Nat.succ_le_of_lt h1'))

theorem eq_of_mem_region_of_restrictPred_eq {n : ℕ} {G₁ G₂ : PermFacet (n + 1)}
    {x : MooreInterval (n + 1)} (hres : G₁.restrictPred = G₂.restrictPred)
    (h1 : (x : ℝ) ∈ G₁.coordSet (Fin.last n)) (h2 : (x : ℝ) ∈ G₂.coordSet (Fin.last n)) :
    G₁ = G₂ := by
  set F := G₁.restrictPred
  have hF1 : G₁.restrictPred = F := rfl
  have hF2 : G₂.restrictPred = F := hres.symm
  have hS := prefixSum_strictMono F
  rcases eq_insertDiscrete_or_insertIntoGroup hF1 with ⟨l₁, hG₁⟩ | ⟨l₁, hG₁⟩ <;>
    rcases eq_insertDiscrete_or_insertIntoGroup hF2 with ⟨l₂, hG₂⟩ | ⟨l₂, hG₂⟩ <;>
    rw [hG₁] at h1 ⊢ <;> rw [hG₂] at h2 ⊢
  · rw [coordSet_of_activeWidth_eq_zero _ _ (activeWidth_insertDiscrete_last F l₁),
      leftCount_insertDiscrete_last, Set.mem_singleton_iff] at h1
    rw [coordSet_of_activeWidth_eq_zero _ _ (activeWidth_insertDiscrete_last F l₂),
      leftCount_insertDiscrete_last, Set.mem_singleton_iff] at h2
    have heq : ((F.1.take l₁.val).map Finset.card).sum =
        ((F.1.take l₂.val).map Finset.card).sum := by exact_mod_cast h1.symm.trans h2
    rw [hS.injective heq]
  · rw [coordSet_of_activeWidth_eq_zero _ _ (activeWidth_insertDiscrete_last F l₁),
      leftCount_insertDiscrete_last, Set.mem_singleton_iff] at h1
    have hpos : (F.1[l₂]).card ≠ 0 :=
      Nat.ne_of_gt (F.nonempty_of_mem (List.getElem_mem l₂.isLt)).card_pos
    rw [coordSet_of_activeWidth_ne_zero _ _ (by rw [activeWidth_insertIntoGroup_last]; exact hpos),
      leftCount_insertIntoGroup_last, activeWidth_insertIntoGroup_last] at h2
    exact (not_mem_Ioo_prefixSum F l₁ l₂ h1 h2).elim
  · have hpos : (F.1[l₁]).card ≠ 0 :=
      Nat.ne_of_gt (F.nonempty_of_mem (List.getElem_mem l₁.isLt)).card_pos
    rw [coordSet_of_activeWidth_ne_zero _ _ (by rw [activeWidth_insertIntoGroup_last]; exact hpos),
      leftCount_insertIntoGroup_last, activeWidth_insertIntoGroup_last] at h1
    rw [coordSet_of_activeWidth_eq_zero _ _ (activeWidth_insertDiscrete_last F l₂),
      leftCount_insertDiscrete_last, Set.mem_singleton_iff] at h2
    exact (not_mem_Ioo_prefixSum F l₂ l₁ h2 h1).elim
  · have hpos1 : (F.1[l₁]).card ≠ 0 :=
      Nat.ne_of_gt (F.nonempty_of_mem (List.getElem_mem l₁.isLt)).card_pos
    have hpos2 : (F.1[l₂]).card ≠ 0 :=
      Nat.ne_of_gt (F.nonempty_of_mem (List.getElem_mem l₂.isLt)).card_pos
    rw [coordSet_of_activeWidth_ne_zero _ _ (by rw [activeWidth_insertIntoGroup_last]; exact hpos1),
      leftCount_insertIntoGroup_last, activeWidth_insertIntoGroup_last, Set.mem_Ioo] at h1
    rw [coordSet_of_activeWidth_ne_zero _ _ (by rw [activeWidth_insertIntoGroup_last]; exact hpos2),
      leftCount_insertIntoGroup_last, activeWidth_insertIntoGroup_last, Set.mem_Ioo] at h2
    have ha : (⟨l₁.val, by omega⟩ : Fin (F.1.length + 1)) < ⟨l₂.val + 1, by omega⟩ :=
      hS.lt_iff_lt.1 (by rw [prefixSum_succ]; exact_mod_cast h1.1.trans h2.2)
    have hb : (⟨l₂.val, by omega⟩ : Fin (F.1.length + 1)) < ⟨l₁.val + 1, by omega⟩ :=
      hS.lt_iff_lt.1 (by rw [prefixSum_succ]; exact_mod_cast h2.1.trans h1.2)
    have hle1 : l₁.val < l₂.val + 1 := ha; have hle2 : l₂.val < l₁.val + 1 := hb
    rw [show l₁ = l₂ from Fin.ext (by omega)]

theorem enclosingFacet_eq_of_mem :
    ∀ {n : ℕ} {F : PermFacet n} {p : MooreCube n}, p ∈ F.region → enclosingFacet p = F
  | 0, F, _, _ => F.eq_uniqueZero.symm
  | n + 1, G, p, hp =>
    eq_of_mem_region_of_restrictPred_eq (x := p (Fin.last n))
      (by
        rw [enclosingFacet_succ, extendFacetAt_restrictPred]
        exact enclosingFacet_eq_of_mem fun j ↦ by rw [← coordSet_castSucc]; exact hp j.castSucc)
      (mem_region_enclosingFacet p (Fin.last n)) (hp (Fin.last n))

end PermFacet

/-- Exported finder returning the unique facet of `PermFacet n` containing `p : MooreCube n`. -/
noncomputable abbrev enclosingFacet {n : ℕ} (p : MooreCube n) : PermFacet n :=
  PermFacet.enclosingFacet p

theorem mem_region_enclosingFacet {n : ℕ} (p : MooreCube n) : p ∈ (enclosingFacet p).region :=
  PermFacet.mem_region_enclosingFacet p

theorem enclosingFacet_eq_of_mem {n : ℕ} {F : PermFacet n} {p : MooreCube n} (hp : p ∈ F.region) :
    enclosingFacet p = F := PermFacet.enclosingFacet_eq_of_mem hp

/-- Part I Main Theorem (`main.tex`, L411): every point of `MooreCube n` lies in the region of a
unique facet of the `(n + 1)`-permutahedron. -/
theorem existsUnique_permFacet_mem {n : ℕ} (p : MooreCube n) :
    ∃! F : PermFacet n, p ∈ F.region :=
  ⟨enclosingFacet p, mem_region_enclosingFacet p, fun _ hF ↦ (enclosingFacet_eq_of_mem hF).symm⟩

/-- The facet regions of the `(n + 1)`-permutahedron are pairwise disjoint in `MooreCube n`. -/
theorem permFacet_region_pairwiseDisjoint (n : ℕ) :
    Pairwise fun F G : PermFacet n ↦ Disjoint F.region G.region := by
  intro F G hne
  rw [Set.disjoint_left]
  intro p hpF hpG
  exact hne ((enclosingFacet_eq_of_mem hpF).symm.trans (enclosingFacet_eq_of_mem hpG))

/-- The facet regions of the `(n + 1)`-permutahedron cover `MooreCube n`. -/
theorem iUnion_permFacet_region (n : ℕ) : (⋃ F : PermFacet n, F.region) = Set.univ := by
  ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨enclosingFacet p, mem_region_enclosingFacet p⟩

namespace PermFacet

/-! #### Top-dimensional facet interior and facet dimension theorem -/

@[simp] theorem leftCount_top (n : ℕ) (j : Fin n) : (top n).leftCount j = 0 := by
  rw [leftCount_eq_card_filter]
  have h : (Finset.univ.filter fun x : Fin (n + 1) ↦
      letterOfCoord n j < x ∧ ((top n).blockIdx x).val <
        ((top n).blockIdx (letterOfCoord n j)).val) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and, not_lt]
    intro _
    have h1 := ((top n).blockIdx x).isLt
    have h2 := ((top n).blockIdx (letterOfCoord n j)).isLt
    simp only [top_val, List.length_singleton] at h1 h2; omega
  rw [h, Finset.card_empty]

@[simp] theorem activeWidth_top (n : ℕ) (j : Fin n) : (top n).activeWidth j = j.val + 1 := by
  rw [activeWidth_eq_card_filter]
  have h : (Finset.univ.filter fun x : Fin (n + 1) ↦
      letterOfCoord n j < x ∧ (top n).blockIdx x = (top n).blockIdx (letterOfCoord n j)) =
      Finset.univ.filter fun x : Fin (n + 1) ↦ letterOfCoord n j < x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _; apply Fin.ext
    have h1 := ((top n).blockIdx x).isLt
    have h2 := ((top n).blockIdx (letterOfCoord n j)).isLt
    simp only [top_val, List.length_singleton] at h1 h2; omega
  rw [h, card_filter_lt_fin]
  have ha : (letterOfCoord n j).val = n - 1 - j.val := letterOfCoord_val n j
  omega

/-- Top-dimensional facet interior theorem (`main.tex`, L386): `top n` maps to the open interior
of `MooreCube n`. -/
theorem region_top (n : ℕ) :
    (top n).region = {p : MooreCube n |
      ∀ j : Fin n, 0 < (p j : ℝ) ∧ (p j : ℝ) < ((j.val + 1 : ℕ) : ℝ)} := by
  ext p
  simp only [mem_region_iff, Set.mem_ofPred_eq]
  refine forall_congr' fun j ↦ ?_
  rw [coordSet_of_activeWidth_ne_zero _ _ (by simp), leftCount_top, activeWidth_top]; simp

theorem mem_region_top_iff {n : ℕ} (p : MooreCube n) :
    p ∈ (top n).region ↔
      ∀ j : Fin n, (p j : ℝ) ≠ 0 ∧ (p j : ℝ) ≠ ((j.val + 1 : ℕ) : ℝ) := by
  rw [region_top]; simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun j ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨ne_of_gt h1, ne_of_lt h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (p j).nonneg h1.symm, lt_of_le_of_ne (p j).le_natCast h2⟩⟩

theorem mem_region_top_iff_length_enclosingFacet {n : ℕ} (p : MooreCube n) :
    p ∈ (top n).region ↔ (enclosingFacet p).1.length = 1 :=
  ⟨fun hp ↦ by rw [enclosingFacet_eq_of_mem hp, top_val, List.length_singleton],
    fun hlen ↦ eq_top_of_length_eq_one hlen ▸ mem_region_enclosingFacet p⟩

/-- Facet dimension theorem: the number of positive-width coordinates of `F` equals `F.dim`. -/
theorem card_openCoords_eq_dim : ∀ {n : ℕ} (F : PermFacet n),
    (Finset.univ.filter fun j : Fin n ↦ F.activeWidth j ≠ 0).card = F.dim
  | 0, F => by rw [F.eq_uniqueZero]; simp [dim_def]
  | n + 1, G => by
    set F := G.restrictPred; have ih := card_openCoords_eq_dim F
    have hcast : (Finset.univ.filter fun j : Fin n ↦ F.activeWidth j ≠ 0).card =
        ((Finset.univ.filter fun j : Fin (n + 1) ↦ G.activeWidth j ≠ 0).erase
          (Fin.last n)).card := by
      refine Finset.card_bij (fun j _ ↦ j.castSucc) ?_ (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        ?_
      · intro j hj
        exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by rw [activeWidth_castSucc]; exact (Finset.mem_filter.1 hj).2⟩⟩
      · intro j hj
        rcases Finset.mem_erase.1 hj with ⟨hne, hjf⟩
        refine ⟨j.castLT (Fin.val_lt_last hne), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          Fin.castSucc_castLT j _⟩
        rw [← activeWidth_castSucc G, Fin.castSucc_castLT]; exact (Finset.mem_filter.1 hjf).2
    have hsplit : (Finset.univ.filter fun j : Fin (n + 1) ↦ G.activeWidth j ≠ 0).card =
        (Finset.univ.filter fun j : Fin n ↦ F.activeWidth j ≠ 0).card +
          if G.activeWidth (Fin.last n) ≠ 0 then 1 else 0 := by
      rw [hcast]
      split_ifs with hlast
      · exact (Finset.card_erase_add_one
          (Finset.mem_filter.2 ⟨Finset.mem_univ (Fin.last n), hlast⟩)).symm
      · rw [add_zero, Finset.erase_eq_of_notMem (by simp [hlast])]
    rw [hsplit, ih]
    rcases eq_insertDiscrete_or_insertIntoGroup (F := F) (rfl : G.restrictPred = F) with
      ⟨l, hG⟩ | ⟨l, hG⟩
    · rw [hG, activeWidth_insertDiscrete_last]; simp [dim_def]
    · have hpos : (F.1[l]).card ≠ 0 :=
        Nat.ne_of_gt (F.nonempty_of_mem (List.getElem_mem l.isLt)).card_pos
      rw [hG, activeWidth_insertIntoGroup_last, ite_eq_left hpos]
      have hle := F.length_le; simp only [dim_def, insertIntoGroup_length]; omega

/-! ### Section 4: Face Refinement and Local Block Cube Coordinates -/

/-- `F.Refines G` means `F` is a subface of `G` in the `(n + 1)`-permutahedron. -/
def Refines {n : ℕ} (F G : PermFacet n) : Prop :=
  ∀ x y : Fin (n + 1), (G.blockIdx x).val < (G.blockIdx y).val →
    (F.blockIdx x).val < (F.blockIdx y).val

theorem refines_iff {n : ℕ} {F G : PermFacet n} :
    F.Refines G ↔ ∀ x y : Fin (n + 1), (G.blockIdx x).val < (G.blockIdx y).val →
      (F.blockIdx x).val < (F.blockIdx y).val := Iff.rfl

theorem Refines.refl {n : ℕ} (F : PermFacet n) : F.Refines F := fun _ _ h ↦ h

theorem Refines.trans {n : ℕ} {F G H : PermFacet n} (hFG : F.Refines G) (hGH : G.Refines H) :
    F.Refines H := fun x y h ↦ hFG x y (hGH x y h)

theorem Refines.to_top {n : ℕ} (F : PermFacet n) : F.Refines (top n) := by
  intro x y h
  have hx := ((top n).blockIdx x).isLt; have hy := ((top n).blockIdx y).isLt
  simp only [top_val, List.length_singleton] at hx hy; omega

theorem Refines.blockIdx_eq_of_eq {n : ℕ} {F G : PermFacet n} (hFG : F.Refines G)
    {x y : Fin (n + 1)} (h : F.blockIdx x = F.blockIdx y) : G.blockIdx x = G.blockIdx y := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := hFG x y hlt; rw [h] at this; exact lt_irrefl _ this
  · have := hFG y x hgt; rw [h] at this; exact lt_irrefl _ this

theorem Refines.blockIdx_le_of_le {n : ℕ} {F G : PermFacet n} (hFG : F.Refines G)
    {x y : Fin (n + 1)} (h : (F.blockIdx x).val ≤ (F.blockIdx y).val) :
    (G.blockIdx x).val ≤ (G.blockIdx y).val := by
  by_contra hgt; push Not at hgt; exact absurd (hFG y x hgt) (not_lt_of_ge h)

theorem Refines.restrictPred {n : ℕ} {F G : PermFacet (n + 1)} (hFG : F.Refines G) :
    F.restrictPred.Refines G.restrictPred := fun x y h ↦
  (blockIdx_lt_restrictPred_iff F x y).2
    (hFG x.succ y.succ ((blockIdx_lt_restrictPred_iff G x y).1 h))

theorem Refines.leftCount_le {n : ℕ} {F G : PermFacet n} (hFG : F.Refines G) (j : Fin n) :
    G.leftCount j ≤ F.leftCount j := by
  rw [leftCount_eq_card_filter, leftCount_eq_card_filter]
  exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (Finset.mem_filter.1 hx).2.1, hFG x _ (Finset.mem_filter.1 hx).2.2⟩

theorem Refines.leftCount_add_activeWidth_le {n : ℕ} {F G : PermFacet n} (hFG : F.Refines G)
    (j : Fin n) : F.leftCount j + F.activeWidth j ≤ G.leftCount j + G.activeWidth j := by
  rw [leftCount_add_activeWidth_eq_card_filter, leftCount_add_activeWidth_eq_card_filter]
  exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (Finset.mem_filter.1 hx).2.1, hFG.blockIdx_le_of_le (Finset.mem_filter.1 hx).2.2⟩

/-- If `F` refines `G`, then `F.closedRegion ⊆ G.closedRegion`. -/
theorem closedRegion_subset_of_refines {n : ℕ} {F G : PermFacet n} (hFG : F.Refines G) :
    F.closedRegion ⊆ G.closedRegion := by
  intro p hp j
  have h1 : (G.leftCount j : ℝ) ≤ (F.leftCount j : ℝ) := by exact_mod_cast hFG.leftCount_le j
  have h2 : ((F.leftCount j + F.activeWidth j : ℕ) : ℝ) ≤
      ((G.leftCount j + G.activeWidth j : ℕ) : ℝ) := by
    exact_mod_cast hFG.leftCount_add_activeWidth_le j
  exact ⟨h1.trans (hp j).1, (hp j).2.trans h2⟩

private theorem prefix_of_initial_segment {n : ℕ} (F : PermFacet n) (S : Finset (Fin (n + 1)))
    (hS : ∀ x y : Fin (n + 1), x ∈ S → y ∉ S → (F.blockIdx x).val < (F.blockIdx y).val) :
    ∃ k : Fin (F.1.length + 1), S.card = ((F.1.take k.val).map Finset.card).sum ∧
      ∀ x : Fin (n + 1), x ∈ S ↔ (F.blockIdx x).val < k.val := by
  by_cases hSe : S = ∅
  · exact ⟨0, by simp [hSe], fun x ↦ by simp [hSe]⟩
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hSe
    let img : Finset ℕ := S.image fun x ↦ (F.blockIdx x).val
    let m : ℕ := img.max' (hSne.image _)
    rcases Finset.mem_image.1 (Finset.max'_mem img (hSne.image _)) with ⟨x₀, hx₀S, hx₀m⟩
    have hm_lt : m < F.1.length := by
      change img.max' _ < F.1.length; rw [← hx₀m]; exact (F.blockIdx x₀).isLt
    have hmem : ∀ x : Fin (n + 1), x ∈ S ↔ (F.blockIdx x).val < m + 1 := fun x ↦
      ⟨fun hx ↦ Nat.lt_succ_of_le (Finset.le_max' img _ (Finset.mem_image_of_mem _ hx)),
        fun hlt ↦ by
          by_contra hxS
          have := hS x₀ x hx₀S hxS; rw [hx₀m] at this; omega⟩
    refine ⟨⟨m + 1, by omega⟩, ?_, hmem⟩
    rw [← card_filter_blockIdx_lt F (m + 1) (by omega)]
    congr 1; ext x; simp [hmem x]

private theorem refines_of_mem_region_mem_closedRegion :
    ∀ {n : ℕ} {F G : PermFacet n} {p : MooreCube n},
      p ∈ F.region → p ∈ G.closedRegion → F.Refines G
  | 0, F, G, _, _, _ => by rw [F.eq_uniqueZero, G.eq_uniqueZero]; exact Refines.refl _
  | n + 1, F, G, p, hpF, hpG => by
    set F' := F.restrictPred
    set G' := G.restrictPred
    have hih : F'.Refines G' := refines_of_mem_region_mem_closedRegion
      (fun j ↦ by rw [← coordSet_castSucc]; exact hpF j.castSucc)
      (fun j ↦ by have h := hpG j.castSucc; rwa [leftCount_castSucc, activeWidth_castSucc] at h)
    have hlastG := hpG (Fin.last n)
    have hlastF := hpF (Fin.last n)
    set LG : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun y ↦ (G.blockIdx y.succ).val < (G.blockIdx 0).val
    set LMG : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun y ↦ (G.blockIdx y.succ).val ≤ (G.blockIdx 0).val
    have hLG : LG.card = G.leftCount (Fin.last n) := by
      rw [leftCount_eq_card_filter, letterOfCoord_last,
        card_filter_fin_succ
          (fun x : Fin (n + 2) ↦ (0 : Fin (n + 2)) < x ∧ (G.blockIdx x).val < (G.blockIdx 0).val)
          (by simp)]
      refine congrArg Finset.card (Finset.ext fun y ↦ ?_)
      simp only [LG, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pos]
    have hLMG : LMG.card = G.leftCount (Fin.last n) + G.activeWidth (Fin.last n) := by
      rw [leftCount_add_activeWidth_eq_card_filter, letterOfCoord_last,
        card_filter_fin_succ
          (fun x : Fin (n + 2) ↦ (0 : Fin (n + 2)) < x ∧ (G.blockIdx x).val ≤ (G.blockIdx 0).val)
          (by simp)]
      refine congrArg Finset.card (Finset.ext fun y ↦ ?_)
      simp only [LMG, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pos]
    obtain ⟨k₁, hk₁_sum, hk₁_mem⟩ := prefix_of_initial_segment F' LG fun x y hx hy ↦ by
      simp only [LG, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx hy
      exact hih x y ((blockIdx_lt_restrictPred_iff G x y).2 (lt_of_lt_of_le hx hy))
    obtain ⟨k₂, hk₂_sum, hk₂_mem⟩ := prefix_of_initial_segment F' LMG fun x y hx hy ↦ by
      simp only [LMG, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx hy
      exact hih x y ((blockIdx_lt_restrictPred_iff G x y).2 (lt_of_le_of_lt hx hy))
    rw [hLG] at hk₁_sum; rw [hLMG] at hk₂_sum
    have hS := prefixSum_strictMono F'
    have h0_between : (∀ y : Fin (n + 1), (F'.blockIdx y).val < k₁.val →
          (F.blockIdx y.succ).val < (F.blockIdx 0).val) ∧
        (∀ y : Fin (n + 1), k₂.val ≤ (F'.blockIdx y).val →
          (F.blockIdx 0).val < (F.blockIdx y.succ).val) := by
      rcases eq_insertDiscrete_or_insertIntoGroup (F := F') (rfl : F.restrictPred = F') with
        ⟨l, hFl⟩ | ⟨l, hFl⟩
      · rw [hFl] at hlastF ⊢
        rw [coordSet_of_activeWidth_eq_zero _ _ (activeWidth_insertDiscrete_last F' l),
          leftCount_insertDiscrete_last, Set.mem_singleton_iff] at hlastF
        have hk1l : k₁.val ≤ l.val := hS.le_iff_le.1 (by
          have hle : (G.leftCount (Fin.last n) : ℝ) ≤
              (((F'.1.take l.val).map Finset.card).sum : ℝ) := hlastF ▸ hlastG.1
          rw [hk₁_sum] at hle; exact_mod_cast hle)
        have hlk2 : l.val ≤ k₂.val := hS.le_iff_le.1 (by
          have hle : (((F'.1.take l.val).map Finset.card).sum : ℝ) ≤
              ((G.leftCount (Fin.last n) + G.activeWidth (Fin.last n) : ℕ) : ℝ) :=
            hlastF ▸ hlastG.2
          rw [hk₂_sum] at hle; exact_mod_cast hle)
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · rw [blockIdx_insertDiscrete_zero, blockIdx_insertDiscrete_succ]
          split_ifs <;> omega
        · rw [blockIdx_insertDiscrete_zero, blockIdx_insertDiscrete_succ]
          split_ifs <;> omega
      · rw [hFl] at hlastF ⊢
        have hpos : (F'.1[l]).card ≠ 0 :=
          Nat.ne_of_gt (F'.nonempty_of_mem (List.getElem_mem l.isLt)).card_pos
        rw [coordSet_of_activeWidth_ne_zero _ _
            (by rw [activeWidth_insertIntoGroup_last]; exact hpos),
          leftCount_insertIntoGroup_last, activeWidth_insertIntoGroup_last, Set.mem_Ioo] at hlastF
        have hlt1 : ((F'.1.take k₁.val).map Finset.card).sum <
            ((F'.1.take (l.val + 1)).map Finset.card).sum := by
          rw [prefixSum_succ]
          have hlt : (G.leftCount (Fin.last n) : ℝ) <
              ((((F'.1.take l.val).map Finset.card).sum + (F'.1[l]).card : ℕ) : ℝ) :=
            lt_of_le_of_lt hlastG.1 hlastF.2
          rw [hk₁_sum] at hlt; exact_mod_cast hlt
        have hlt2 : ((F'.1.take l.val).map Finset.card).sum <
            ((F'.1.take k₂.val).map Finset.card).sum := by
          have hlt : (((F'.1.take l.val).map Finset.card).sum : ℝ) <
              ((G.leftCount (Fin.last n) + G.activeWidth (Fin.last n) : ℕ) : ℝ) :=
            lt_of_lt_of_le hlastF.1 hlastG.2
          rw [hk₂_sum] at hlt; exact_mod_cast hlt
        have h1' : k₁ < ⟨l.val + 1, by have := l.isLt; omega⟩ := hS.lt_iff_lt.1 hlt1
        have h2' : (⟨l.val, by have := l.isLt; omega⟩ : Fin (F'.1.length + 1)) < k₂ :=
          hS.lt_iff_lt.1 hlt2
        have hk1l : k₁.val ≤ l.val := Nat.lt_succ_iff.1 h1'
        have hlk2 : l.val < k₂.val := h2'
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · rw [blockIdx_insertIntoGroup_zero, blockIdx_insertIntoGroup_succ]; omega
        · rw [blockIdx_insertIntoGroup_zero, blockIdx_insertIntoGroup_succ]; omega
    intro x y
    refine Fin.cases ?_ (fun x' ↦ ?_) x <;> refine Fin.cases ?_ (fun y' ↦ ?_) y <;> intro hxy
    · exact absurd hxy (lt_irrefl _)
    · have hy' : y' ∉ LMG := by
        simp only [LMG, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hxy
      exact h0_between.2 y' (by have := (hk₂_mem y').not.1 hy'; omega)
    · exact h0_between.1 x' ((hk₁_mem x').1 (by
        simp only [LG, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxy))
    · exact (blockIdx_lt_restrictPred_iff F x' y').1
        (hih x' y' ((blockIdx_lt_restrictPred_iff G x' y').2 hxy))

/-- Boundary consistency theorem: for `p ∈ F.region`, `p ∈ G.closedRegion ↔ F.Refines G`. -/
theorem mem_closedRegion_iff_refines {n : ℕ} {F G : PermFacet n} {p : MooreCube n}
    (hp : p ∈ F.region) : p ∈ G.closedRegion ↔ F.Refines G :=
  ⟨refines_of_mem_region_mem_closedRegion hp,
    fun hFG ↦ closedRegion_subset_of_refines hFG (F.region_subset_closedRegion hp)⟩

/-! #### Local block cube coordinates -/

/-- The cube coordinate index in `Fin n` for the `k`-th local coordinate of block `B ∈ F.1`. -/
def blockCoordIdx {n : ℕ} (F : PermFacet n) {B : Finset (Fin (n + 1))} (hB : B ∈ F.1)
    (k : Fin (B.card - 1)) : Fin n :=
  have hcard : B.card = (B.card - 1) + 1 := by
    have := (F.nonempty_of_mem hB).card_pos; omega
  let e : Fin ((B.card - 1) + 1) ≃o B := B.orderIsoOfFin hcard
  let idx : Fin ((B.card - 1) + 1) := ⟨(B.card - 1) - 1 - k.val, by omega⟩
  let a : Fin (n + 1) := (e idx).1
  ⟨n - 1 - a.val, by
    have halt : a < (e ⟨B.card - 1, by omega⟩).1 :=
      e.strictMono (show idx < ⟨B.card - 1, by omega⟩ from by simp only [idx, Fin.lt_def]; omega)
    have htop : (e ⟨B.card - 1, by omega⟩).1.val ≤ n := Nat.lt_succ_iff.1 (e _).1.isLt
    have : a.val < n := lt_of_lt_of_le halt htop
    omega⟩

theorem letterOfCoord_blockCoordIdx {n : ℕ} (F : PermFacet n) {B : Finset (Fin (n + 1))}
    (hB : B ∈ F.1) (k : Fin (B.card - 1)) :
    letterOfCoord n (F.blockCoordIdx hB k) =
      (B.orderIsoOfFin (by have := (F.nonempty_of_mem hB).card_pos; omega)
        (letterOfCoord (B.card - 1) k)).1 := by
  have hcard : B.card = (B.card - 1) + 1 := by
    have := (F.nonempty_of_mem hB).card_pos; omega
  set e : Fin ((B.card - 1) + 1) ≃o B := B.orderIsoOfFin hcard
  set idx : Fin ((B.card - 1) + 1) := letterOfCoord (B.card - 1) k
  have hlt : idx < ⟨B.card - 1, by omega⟩ := by
    simp only [idx, Fin.lt_def, letterOfCoord_val]; omega
  have halt : (e idx).1 < (e ⟨B.card - 1, by omega⟩).1 := e.strictMono hlt
  have htop : (e ⟨B.card - 1, by omega⟩).1.val ≤ n := Nat.lt_succ_iff.1 (e _).1.isLt
  have ha_lt : (e idx).1.val < n := lt_of_lt_of_le halt htop
  ext
  change n - 1 - (n - 1 - (e ⟨B.card - 1 - 1 - k.val, _⟩).1.val) = (e idx).1.val
  have heq : (⟨B.card - 1 - 1 - k.val, by omega⟩ : Fin ((B.card - 1) + 1)) = idx := by ext; rfl
  rw [heq]; omega

private theorem card_filter_in_block {n : ℕ} {B : Finset (Fin (n + 1))} (hB : B.Nonempty)
    (P : Fin (n + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : Fin (n + 1) ↦ x ∈ B ∧ P x).card =
      (Finset.univ.filter fun m : Fin ((B.card - 1) + 1) ↦
        P (B.orderIsoOfFin (by have := hB.card_pos; omega) m).1).card := by
  have hcard : B.card = (B.card - 1) + 1 := by have := hB.card_pos; omega
  let e : Fin ((B.card - 1) + 1) ≃o B := B.orderIsoOfFin hcard
  refine Finset.card_bij (fun x hx ↦ e.symm ⟨x, (Finset.mem_filter.1 hx).2.1⟩) ?_ ?_ ?_
  · intro x hx; refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simpa [e] using (Finset.mem_filter.1 hx).2.2
  · intro x₁ _ x₂ _ h; have := congrArg (fun m ↦ (e m).1) h; simpa using this
  · intro m hm
    exact ⟨(e m).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (e m).2, (Finset.mem_filter.1 hm).2⟩,
      by simp⟩

/-- At each local coordinate `k` of block `B ∈ F.1`, the active width of `F` equals `k.val + 1`. -/
theorem activeWidth_blockCoord {n : ℕ} (F : PermFacet n) {B : Finset (Fin (n + 1))}
    (hB : B ∈ F.1) (k : Fin (B.card - 1)) :
    F.activeWidth (F.blockCoordIdx hB k) = k.val + 1 := by
  have hne := F.nonempty_of_mem hB
  have hcard : B.card = (B.card - 1) + 1 := by have := hne.card_pos; omega
  set e : Fin ((B.card - 1) + 1) ≃o B := B.orderIsoOfFin hcard
  set idx : Fin ((B.card - 1) + 1) := letterOfCoord (B.card - 1) k
  rcases List.getElem_of_mem hB with ⟨i, hi, rfl⟩
  have hidx : F.blockIdx (e idx).1 = ⟨i, hi⟩ := F.blockIdx_eq_of_mem (e idx).2
  rw [activeWidth_eq_card_filter, letterOfCoord_blockCoordIdx]
  have hf : (Finset.univ.filter fun x : Fin (n + 1) ↦
      (e idx).1 < x ∧ F.blockIdx x = F.blockIdx (e idx).1) =
      Finset.univ.filter fun x : Fin (n + 1) ↦ x ∈ F.1[i] ∧ (e idx).1 < x := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx]
    rw [← F.mem_getElem_iff_eq_blockIdx (i := ⟨i, hi⟩)]; exact and_comm
  rw [hf, card_filter_in_block hne]
  have hf2 : (Finset.univ.filter fun m : Fin ((F.1[i].card - 1) + 1) ↦ (e idx).1 < (e m).1) =
      Finset.univ.filter fun m : Fin ((F.1[i].card - 1) + 1) ↦ idx < m := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact e.lt_iff_lt
  rw [hf2, card_filter_lt_fin]
  have : idx.val = (F.1[i].card - 1) - 1 - k.val := letterOfCoord_val _ k; omega

/-- Local cube point in `MooreCube (B.card - 1)` extracted from `p ∈ F.closedRegion` for
`B ∈ F.1`. -/
def blockLocalPoint {n : ℕ} (F : PermFacet n) {B : Finset (Fin (n + 1))} (hB : B ∈ F.1)
    (p : MooreCube n) (hp : p ∈ F.closedRegion) : MooreCube (B.card - 1) :=
  fun k ↦
    let j := F.blockCoordIdx hB k
    MooreInterval.mkReal ((p j : ℝ) - (F.leftCount j : ℝ)) (sub_nonneg.2 (hp j).1) (by
      have h := (hp j).2; rw [F.activeWidth_blockCoord hB k] at h; push_cast at h ⊢; linarith)

@[simp] theorem coe_blockLocalPoint {n : ℕ} (F : PermFacet n) {B : Finset (Fin (n + 1))}
    (hB : B ∈ F.1) (p : MooreCube n) (hp : p ∈ F.closedRegion) (k : Fin (B.card - 1)) :
    (F.blockLocalPoint hB p hp k : ℝ) =
      (p (F.blockCoordIdx hB k) : ℝ) - (F.leftCount (F.blockCoordIdx hB k) : ℝ) := by
  simp [blockLocalPoint]

/-- Continuity of `blockLocalPoint` on `{p // p ∈ F.closedRegion}`. -/
@[fun_prop] theorem continuous_blockLocalPoint {n : ℕ} (F : PermFacet n)
    {B : Finset (Fin (n + 1))} (hB : B ∈ F.1) :
    Continuous fun p : {p : MooreCube n // p ∈ F.closedRegion} ↦
      F.blockLocalPoint hB p.1 p.2 := by
  refine continuous_pi fun k ↦ ?_
  have hcont : Continuous fun p : {p : MooreCube n // p ∈ F.closedRegion} ↦
      (p.1 (F.blockCoordIdx hB k) : ℝ) - (F.leftCount (F.blockCoordIdx hB k) : ℝ) :=
    (MooreInterval.continuous_coe.comp
      ((continuous_apply (F.blockCoordIdx hB k)).comp continuous_subtype_val)).sub continuous_const
  have hfun : (fun p : {p : MooreCube n // p ∈ F.closedRegion} ↦ F.blockLocalPoint hB p.1 p.2 k) =
      fun p ↦ ⟨(p.1 (F.blockCoordIdx hB k) : ℝ) - (F.leftCount (F.blockCoordIdx hB k) : ℝ),
        ⟨sub_nonneg.2 (p.2 _).1, by
          have h := (p.2 (F.blockCoordIdx hB k)).2
          rw [F.activeWidth_blockCoord hB k] at h; push_cast at h ⊢; linarith⟩⟩ := by
    funext p; apply MooreInterval.ext; exact coe_blockLocalPoint F hB p.1 p.2 k
  rw [hfun]; exact hcont.subtype_mk _

/-- Interior points `p ∈ F.region` map under `blockLocalPoint` into the open interior of
`MooreCube (B.card - 1)`. -/
theorem blockLocalPoint_mem_region_top {n : ℕ} (F : PermFacet n) {B : Finset (Fin (n + 1))}
    (hB : B ∈ F.1) {p : MooreCube n} (hp : p ∈ F.region) :
    F.blockLocalPoint hB p (F.region_subset_closedRegion hp) ∈ (top (B.card - 1)).region := by
  rw [region_top]; intro k; simp only [coe_blockLocalPoint]
  have hj := hp (F.blockCoordIdx hB k)
  rw [coordSet_of_activeWidth_ne_zero _ _ (by rw [F.activeWidth_blockCoord hB k]; omega),
    F.activeWidth_blockCoord hB k, Set.mem_Ioo] at hj
  push_cast at hj ⊢; exact ⟨by linarith, by linarith⟩

/-- Restriction of a facet `F : PermFacet n` to any nonempty subset `B : Finset (Fin (n + 1))`,
re-indexed order-preservingly via `B.orderIsoOfFin`. -/
def restrictToBlock {n : ℕ} (F : PermFacet n) {B : Finset (Fin (n + 1))} (hB : B.Nonempty) :
    PermFacet (B.card - 1) :=
  pullFacet (fun m ↦ (B.orderIsoOfFin (by have := hB.card_pos; omega) m).1) F

theorem restrictToBlock_def {n : ℕ} (F : PermFacet n) {B : Finset (Fin (n + 1))} (hB : B.Nonempty) :
    F.restrictToBlock hB =
      pullFacet (fun m ↦ (B.orderIsoOfFin (by have := hB.card_pos; omega) m).1) F := by rfl

/-- Boundary local-coordinate compatibility: if `p ∈ F.region` and `F.Refines G`, then for every
block `B ∈ G.1`, `G.blockLocalPoint hB p` lies in the region of `F.restrictToBlock`. -/
theorem blockLocalPoint_mem_restrictToBlock {n : ℕ} {F G : PermFacet n} (hFG : F.Refines G)
    {B : Finset (Fin (n + 1))} (hB : B ∈ G.1) {p : MooreCube n} (hp : p ∈ F.region) :
    G.blockLocalPoint hB p (closedRegion_subset_of_refines hFG (F.region_subset_closedRegion hp)) ∈
      (F.restrictToBlock (G.nonempty_of_mem hB)).region := by
  have hne := G.nonempty_of_mem hB
  set e : Fin ((B.card - 1) + 1) ≃o B := B.orderIsoOfFin (by have := hne.card_pos; omega)
  rcases List.getElem_of_mem hB with ⟨iB, hiB, rfl⟩
  intro k
  set j := G.blockCoordIdx hB k
  set m_k : Fin ((G.1[iB].card - 1) + 1) := letterOfCoord (G.1[iB].card - 1) k
  set a := letterOfCoord n j
  have ha_eq : a = (e m_k).1 := G.letterOfCoord_blockCoordIdx hB k
  have hGidx_a : G.blockIdx a = ⟨iB, hiB⟩ := G.blockIdx_eq_of_mem (ha_eq ▸ (e m_k).2)
  have hleft : F.leftCount j = G.leftCount j + (F.restrictToBlock hne).leftCount k := by
    rw [leftCount_eq_card_filter, leftCount_eq_card_filter, leftCount_eq_card_filter]
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Fin (n + 1) ↦ a < x ∧ (G.blockIdx x).val < (G.blockIdx a).val)
        (Finset.univ.filter fun x : Fin (n + 1) ↦
          x ∈ G.1[iB] ∧ a < x ∧ (F.blockIdx x).val < (F.blockIdx a).val) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2
      have hGx := (G.blockIdx_eq_of_mem (i := ⟨iB, hiB⟩) h2.1).trans hGidx_a.symm
      rw [hGx] at h1; exact lt_irrefl _ h1.2
    have hunion : (Finset.univ.filter fun x : Fin (n + 1) ↦
          a < x ∧ (F.blockIdx x).val < (F.blockIdx a).val) =
        (Finset.univ.filter fun x : Fin (n + 1) ↦
          a < x ∧ (G.blockIdx x).val < (G.blockIdx a).val) ∪
        (Finset.univ.filter fun x : Fin (n + 1) ↦
          x ∈ G.1[iB] ∧ a < x ∧ (F.blockIdx x).val < (F.blockIdx a).val) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hax, hlt⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, hFG x a h2⟩) fun h ↦ h.2⟩
      rcases lt_or_eq_of_le (hFG.blockIdx_le_of_le hlt.le) with hGlt | hGeq
      · exact Or.inl ⟨hax, hGlt⟩
      · exact Or.inr ⟨(G.mem_getElem_iff_eq_blockIdx (i := ⟨iB, hiB⟩)).2
          ((Fin.ext hGeq).trans hGidx_a), hax, hlt⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, card_filter_in_block hne]
    congr 2; ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictToBlock,
      blockIdx_lt_pullFacet_iff, ha_eq]
    exact and_congr e.lt_iff_lt Iff.rfl
  have hwidth : F.activeWidth j = (F.restrictToBlock hne).activeWidth k := by
    rw [activeWidth_eq_card_filter, activeWidth_eq_card_filter]
    have hf : (Finset.univ.filter fun x : Fin (n + 1) ↦ a < x ∧ F.blockIdx x = F.blockIdx a) =
        Finset.univ.filter fun x : Fin (n + 1) ↦
          x ∈ G.1[iB] ∧ a < x ∧ F.blockIdx x = F.blockIdx a := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(G.mem_getElem_iff_eq_blockIdx (i := ⟨iB, hiB⟩)).2
        ((hFG.blockIdx_eq_of_eq h2).trans hGidx_a), h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hf, card_filter_in_block hne]
    congr 1; ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictToBlock,
      blockIdx_eq_pullFacet_iff, ha_eq]
    exact and_congr e.lt_iff_lt Iff.rfl
  have hpj := hp j; simp only [coe_blockLocalPoint]
  by_cases hw0 : F.activeWidth j = 0
  · rw [coordSet_of_activeWidth_eq_zero _ _ hw0, Set.mem_singleton_iff] at hpj
    rw [coordSet_of_activeWidth_eq_zero _ _ (hwidth ▸ hw0), Set.mem_singleton_iff, hpj, hleft]
    push_cast; ring
  · rw [coordSet_of_activeWidth_ne_zero _ _ hw0, Set.mem_Ioo, hleft, hwidth] at hpj
    rw [coordSet_of_activeWidth_ne_zero _ _ (hwidth ▸ hw0), Set.mem_Ioo]
    push_cast at hpj ⊢; exact ⟨by linarith, by linarith⟩

end PermFacet

end

end Papers.arxiv_2407_10891
