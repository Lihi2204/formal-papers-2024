module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "Constructions of Turán
   systems that are tight up to a multiplicative constant", arXiv:2406.07443,
   https://arxiv.org/abs/2406.07443, DOI: https://doi.org/10.1016/j.aim.2025.110148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Degeneracy
public import PaperLib.Combinatorics.Hypergraph.CoveringSystem

/-!
# Right Extensions, Covering Balls, and Turán Covering Recursion

Combinatorial right-extension machinery on `TauCeti.UniformHypergraph` for Pikhurko's recursive
construction of Turán `(n, r + R, r)`-systems (`main.tex`):

1. **Order-sorted initial segments (`initSegment`)**: the `<`-sorted `l`-element prefix of a
   finite subset `X : Finset α` over any `[LinearOrder α]`, characterized via `<`-separation
   (`eq_initSegment_iff`) and prefix-deletion invariance (`initSegment_sdiff_of_subset`).
2. **Complete right-extension (`rightExtendComplete`)**: extending an `l`-uniform hypergraph `H` on
   `Fin n` to target uniformity `r` by retaining all `r`-subsets whose initial `l`-segment lies in
   `H.edges`.
3. **Covering ball (`coverBall`) and uncovered `k`-subsets (`uncoveredSubsets`)**: the `k`-subsets
   of `V` containing at least one edge of `S` and its complement `T` inside
   `(univ : Finset V).powersetCard k`.
4. **General right-extension (`shiftAboveEmb`, `rightExtendFamily`) and prefix-max counting**:
   extending a family `T` of `k`-subsets of `Fin n` by size-indexed `(r - k)`-uniform hypergraphs
   `G m` on `(y, n)` via `shiftAboveEmb y`, exact fiberwise edge count
   `card_edges_rightExtendFamily`, `powersetCardWithMax`, and the binomial identity
   `sum_choose_max_mul_choose_above`.
5. **Deterministic Turán covering recursion
   (`isTuranSystem_rightExtendComplete_union_rightExtendFamily`)**:
   proof that `(rightExtendComplete S r).union (rightExtendFamily r k (uncoveredSubsets S k) G)` is
   a Turán `(r + R, r)`-system whenever each `G m` is a Turán `(r - k + R, r - k)`-system.

## Main declarations

- `Papers.arxiv_2406_07443.initSegment`, `initSegment_def`, `initSegment_zero`,
  `initSegment_subset`, `card_initSegment`, `card_initSegment_of_le`, `initSegment_of_card_le`,
  `initSegment_self`, `lt_of_mem_initSegment_of_mem_sdiff`, `eq_initSegment_iff`,
  `initSegment_sdiff_of_subset`, `initSegment_union_of_forall_lt`
- `Papers.arxiv_2406_07443.rightExtendComplete`, `rightExtendComplete_def`,
  `edges_rightExtendComplete`, `mem_edges_rightExtendComplete_iff`,
  `rightExtendComplete_eq_empty_of_lt`, `rightExtendComplete_self`, `rightExtendComplete_complete`,
  `rightExtendComplete_empty`, `rightExtendComplete_mono`,
  `card_edges_rightExtendComplete_complete`
- `Papers.arxiv_2406_07443.coverBall`, `coverBall_def`, `mem_coverBall_iff`,
  `mem_coverBall_iff_powersetCard`, `coverBall_subset_powersetCard`, `coverBall_mono`,
  `uncoveredSubsets`, `uncoveredSubsets_def`, `mem_uncoveredSubsets_iff`,
  `mem_uncoveredSubsets_iff_forall_not_subset`, `uncoveredSubsets_subset_powersetCard`,
  `uncoveredSubsets_anti`
- `Papers.arxiv_2406_07443.shiftAboveEmb`, `shiftAboveEmb_def`, `val_shiftAboveEmb`,
  `lt_shiftAboveEmb`, `strictMono_shiftAboveEmb`, `mem_range_shiftAboveEmb_iff`,
  `exists_map_shiftAboveEmb_eq_of_forall_lt`
- `Papers.arxiv_2406_07443.powersetCardWithMax`, `powersetCardWithMax_def`,
  `mem_powersetCardWithMax_iff`, `card_powersetCardWithMax`,
  `Papers.arxiv_2406_07443.rightExtendFamily`, `rightExtendFamily_def`,
  `edges_rightExtendFamily`, `mem_edges_rightExtendFamily_iff`,
  `union_map_mem_rightExtendFamily`, `mem_edges_rightExtendFamily_iff_exists`,
  `card_edges_rightExtendFamily`, `sum_choose_max_mul_choose_above`
- `Papers.arxiv_2406_07443.isTuranSystem_rightExtendComplete_union_rightExtendFamily`,
  `isTuranSystem_rightExtendComplete_union_rightExtendFamily_one`,
  `card_edges_rightExtendComplete_union_rightExtendFamily_le`
- `Papers.arxiv_2406_07443.exists_nontrivial_rightExtension_witnesses`

## Source correspondence

All labels below refer to `main.tex`:

- `main.tex:215-226` (right extensions `\extend{H}{K}{n}{m}` and covering ball `\Ball(H)`):
  `initSegment`, `rightExtendComplete`, `coverBall`, `uncoveredSubsets`, `shiftAboveEmb`,
  `rightExtendFamily`.
- `\label{lm:main}` (`main.tex:231-292`, specifically `255, 265-272, 291`):
  `card_powersetCardWithMax`, `card_edges_rightExtendFamily`, `sum_choose_max_mul_choose_above`,
  `isTuranSystem_rightExtendComplete_union_rightExtendFamily_one`,
  `card_edges_rightExtendComplete_union_rightExtendFamily_le`.
- `\label{lm:General}` (`main.tex:315-375`, specifically `334-348, 355-360`):
  `coverBall`, `uncoveredSubsets`, `initSegment_sdiff_of_subset`,
  `isTuranSystem_rightExtendComplete_union_rightExtendFamily`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph PaperLib.UniformHypergraph

namespace TauCeti.UniformHypergraph
export PaperLib.UniformHypergraph (IsTuranSystem)
end TauCeti.UniformHypergraph

namespace Papers.arxiv_2406_07443

/-! ### 1. Order-sorted initial segments -/

section InitSegment

variable {α : Type*} [LinearOrder α]

/-- The `<`-initial `l`-element segment of a finite subset `X : Finset α`, obtained by sorting `X`
in ascending order and taking its first `l` elements (or all of `X` when `#X ≤ l`). -/
def initSegment (l : ℕ) (X : Finset α) : Finset α :=
  ((X.sort (· ≤ ·)).take l).toFinset

/-- Definitional unfolding of `initSegment l X`. -/
lemma initSegment_def (l : ℕ) (X : Finset α) :
    initSegment l X = ((X.sort (· ≤ ·)).take l).toFinset := by rfl

/-- The `0`-initial segment of any finite set is empty. -/
@[simp, grind =] lemma initSegment_zero (X : Finset α) : initSegment 0 X = ∅ := by
  simp [initSegment_def]

/-- Every element of `initSegment l X` belongs to `X`. -/
lemma initSegment_subset (l : ℕ) (X : Finset α) : initSegment l X ⊆ X := fun _ ha ↦
  (mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp ha))

/-- The cardinality of `initSegment l X` is `min l #X`. -/
theorem card_initSegment (l : ℕ) (X : Finset α) : #(initSegment l X) = min l #X := by
  have hnd : ((X.sort (· ≤ ·)).take l).Nodup := (X.sort_nodup (· ≤ ·)).take
  rw [initSegment_def, List.toFinset_card_of_nodup hnd, List.length_take, length_sort]

/-- When `l ≤ #X`, `initSegment l X` has exact cardinality `l`. -/
lemma card_initSegment_of_le {l : ℕ} {X : Finset α} (hl : l ≤ #X) :
    #(initSegment l X) = l := by
  rw [card_initSegment, min_eq_left hl]

/-- When `#X ≤ l`, `initSegment l X` equals `X`. -/
theorem initSegment_of_card_le {l : ℕ} {X : Finset α} (hl : #X ≤ l) :
    initSegment l X = X := by
  rw [initSegment_def, List.take_of_length_le (by simpa using hl), sort_toFinset]

/-- Taking the initial `#X`-segment of `X` returns `X`. -/
@[simp, grind =] lemma initSegment_self (X : Finset α) : initSegment #X X = X :=
  initSegment_of_card_le le_rfl

/-- Every element of `initSegment l X` is strictly less than every element of `X \ initSegment l X`.
-/
theorem lt_of_mem_initSegment_of_mem_sdiff {l : ℕ} {X : Finset α} {y x : α}
    (hy : y ∈ initSegment l X) (hx : x ∈ X \ initSegment l X) : y < x := by
  rw [initSegment_def, List.mem_toFinset] at hy
  rcases mem_sdiff.mp hx with ⟨hxX, hxI⟩
  rw [initSegment_def, List.mem_toFinset] at hxI
  have hy_idx : ∃ i, ∃ hi : i < (X.sort (· ≤ ·)).length,
      i < l ∧ (X.sort (· ≤ ·))[i] = y := by
    rw [List.mem_take_iff_getElem] at hy
    rcases hy with ⟨i, hi, hy_eq⟩
    exact ⟨i, by omega, by omega, hy_eq⟩
  have hx_mem : x ∈ X.sort (· ≤ ·) := (mem_sort (· ≤ ·)).mpr hxX
  rcases List.mem_iff_getElem.mp hx_mem with ⟨j, hj, hx_eq⟩
  rcases hy_idx with ⟨i, hi, hil, hy_eq⟩
  have hlj : l ≤ j := by
    by_contra! hjl
    exact hxI (List.mem_take_iff_getElem.mpr ⟨j, Nat.lt_min.mpr ⟨hjl, hj⟩, hx_eq⟩)
  rw [← hy_eq, ← hx_eq]
  exact (X.sortedLT_sort).getElem_lt_getElem_of_lt (by omega)

/-- Characterization of `initSegment l X`: a subset `Y ⊆ X` of cardinality `l` equals
`initSegment l X` iff every element of `Y` is strictly smaller than every element of `X \ Y`. -/
theorem eq_initSegment_iff {l : ℕ} {X Y : Finset α} (hYX : Y ⊆ X) (hY : #Y = l) :
    Y = initSegment l X ↔ ∀ y ∈ Y, ∀ x ∈ X \ Y, y < x := by
  constructor
  · rintro rfl y hy x hx
    exact lt_of_mem_initSegment_of_mem_sdiff hy hx
  · intro hlt
    have hlX : l ≤ #X := hY ▸ card_le_card hYX
    have hcard : #(initSegment l X) = #Y := by rw [card_initSegment_of_le hlX, hY]
    refine (eq_of_subset_of_card_le ?_ hcard.symm.le).symm
    intro x hxI
    by_contra hxY
    have hxX : x ∈ X := initSegment_subset l X hxI
    have hnotSub : ¬ Y ⊆ initSegment l X := by
      intro hsub
      exact hxY ((eq_of_subset_of_card_le hsub hcard.le) ▸ hxI)
    rcases not_subset.mp hnotSub with ⟨y, hyY, hyI⟩
    have hyx : y < x := hlt y hyY x (mem_sdiff.mpr ⟨hxX, hxY⟩)
    have hxy : x < y :=
      lt_of_mem_initSegment_of_mem_sdiff hxI (mem_sdiff.mpr ⟨hYX hyY, hyI⟩)
    exact lt_asymm hyx hxy

/-- Removing an `R`-element subset `Z` from the initial `k`-segment `Y` of `X` leaves the initial
`(k - R)`-segment of `X \ Z`. -/
theorem initSegment_sdiff_of_subset {k R : ℕ} {X Y Z : Finset α}
    (hY : Y = initSegment k X) (hkX : k ≤ #X) (hZY : Z ⊆ Y) (hZ : #Z = R) :
    initSegment (k - R) (X \ Z) = Y \ Z := by
  symm
  have hYX : Y ⊆ X := hY ▸ initSegment_subset k X
  have hYcard : #Y = k := by rw [hY, card_initSegment_of_le hkX]
  refine (eq_initSegment_iff (sdiff_subset_sdiff hYX Subset.rfl) ?_).mpr fun y hy x hx ↦ ?_
  · rw [card_sdiff_of_subset hZY, hYcard, hZ]
  · rw [mem_sdiff] at hy hx
    have hxY : x ∉ Y := fun hxY' ↦ hx.2 (mem_sdiff.mpr ⟨hxY', (mem_sdiff.mp hx.1).2⟩)
    have hsep := (eq_initSegment_iff hYX hYcard).mp hY
    exact hsep y hy.1 x (mem_sdiff.mpr ⟨(mem_sdiff.mp hx.1).1, hxY⟩)

/-- If every element of `Y` is strictly smaller than every element of `U`, then `Y` is the initial
`#Y`-segment of `Y ∪ U`. -/
theorem initSegment_union_of_forall_lt {k : ℕ} {Y U : Finset α} (hYk : #Y = k)
    (hlt : ∀ y ∈ Y, ∀ x ∈ U, y < x) :
    initSegment k (Y ∪ U) = Y := by
  symm
  refine (eq_initSegment_iff subset_union_left hYk).mpr fun y hy x hx ↦ ?_
  rw [mem_sdiff, mem_union] at hx
  exact hlt y hy x (hx.1.resolve_left hx.2)

end InitSegment

/-! ### 2. Complete right-extension (`rightExtendComplete`) -/

section RightExtendComplete

/-- The complete right-extension of an `l`-uniform hypergraph `H` on `Fin n` to target uniformity
`r`, consisting of all `r`-subsets `X ⊆ Fin n` whose `<`-initial `l`-segment belongs to `H.edges`.
Parameterized directly by `r` to avoid dependent uniformity casts when forming unions with
`rightExtendFamily`. -/
def rightExtendComplete {l n : ℕ} (H : UniformHypergraph l (Fin n)) (r : ℕ) :
    UniformHypergraph r (Fin n) where
  edges := ((univ : Finset (Fin n)).powersetCard r).filter fun X ↦ initSegment l X ∈ H.edges
  edge_card _ hX := (mem_powersetCard.mp (mem_filter.mp hX).1).2

/-- Definitional unfolding of `rightExtendComplete H r`. -/
lemma rightExtendComplete_def {l n : ℕ} (H : UniformHypergraph l (Fin n)) (r : ℕ) :
    rightExtendComplete H r =
      ⟨((univ : Finset (Fin n)).powersetCard r).filter fun X ↦ initSegment l X ∈ H.edges,
        fun _ hX ↦ (mem_powersetCard.mp (mem_filter.mp hX).1).2⟩ := by rfl

/-- The hyperedge finset of `rightExtendComplete H r`. -/
@[grind =] lemma edges_rightExtendComplete {l n : ℕ} (H : UniformHypergraph l (Fin n))
    (r : ℕ) :
    (rightExtendComplete H r).edges =
      ((univ : Finset (Fin n)).powersetCard r).filter fun X ↦ initSegment l X ∈ H.edges := by
  rfl

/-- Membership characterization of `(rightExtendComplete H r).edges`. -/
@[simp, grind =] lemma mem_edges_rightExtendComplete_iff {l n r : ℕ}
    {H : UniformHypergraph l (Fin n)} {X : Finset (Fin n)} :
    X ∈ (rightExtendComplete H r).edges ↔ #X = r ∧ initSegment l X ∈ H.edges := by
  simp [edges_rightExtendComplete, mem_filter, mem_powersetCard]

/-- When `r < l`, `rightExtendComplete H r` has no hyperedges. -/
theorem rightExtendComplete_eq_empty_of_lt {l n r : ℕ} (H : UniformHypergraph l (Fin n))
    (hrl : r < l) : rightExtendComplete H r = empty r (Fin n) := by
  ext X
  simp only [mem_edges_rightExtendComplete_iff, edges_empty, notMem_empty, iff_false, not_and]
  intro hXr hmem
  have h1 : #(initSegment l X) = l := H.edge_card _ hmem
  have h2 : #(initSegment l X) = r := by rw [card_initSegment, hXr, min_eq_right hrl.le]
  omega

/-- Extending an `l`-uniform hypergraph to target uniformity `l` leaves it unchanged. -/
@[simp] theorem rightExtendComplete_self {l n : ℕ} (H : UniformHypergraph l (Fin n)) :
    rightExtendComplete H l = H := by
  ext X
  simp only [mem_edges_rightExtendComplete_iff]
  refine ⟨fun ⟨hXl, hmem⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rwa [initSegment_of_card_le hXl.le] at hmem
  · have hXl : #X = l := H.edge_card X hmem
    exact ⟨hXl, (initSegment_of_card_le hXl.le).symm ▸ hmem⟩

/-- The complete right-extension of the empty hypergraph is empty. -/
@[simp] theorem rightExtendComplete_empty (l n r : ℕ) :
    rightExtendComplete (empty l (Fin n)) r = empty r (Fin n) := by
  ext X; simp

/-- When `l ≤ r`, the complete right-extension of `complete l (Fin n)` is `complete r (Fin n)`. -/
theorem rightExtendComplete_complete {l n r : ℕ} (hlr : l ≤ r) :
    rightExtendComplete (complete l (Fin n)) r = complete r (Fin n) := by
  ext X
  simp only [mem_edges_rightExtendComplete_iff, mem_edges_complete]
  refine ⟨fun ⟨hXr, _⟩ ↦ hXr, fun hXr ↦ ?_⟩
  exact ⟨hXr, card_initSegment_of_le (hXr ▸ hlr)⟩

/-- When `l ≤ r`, `rightExtendComplete (complete l (Fin n)) r` has `n.choose r` hyperedges. -/
theorem card_edges_rightExtendComplete_complete {l n r : ℕ} (hlr : l ≤ r) :
    #(rightExtendComplete (complete l (Fin n)) r).edges = n.choose r := by
  rw [rightExtendComplete_complete hlr, card_edges_complete, Fintype.card_fin]

/-- Monotonicity of `rightExtendComplete` under hyperedge inclusion. -/
lemma rightExtendComplete_mono {l n r : ℕ} {H₁ H₂ : UniformHypergraph l (Fin n)}
    (hsub : H₁.edges ⊆ H₂.edges) :
    (rightExtendComplete H₁ r).edges ⊆ (rightExtendComplete H₂ r).edges := fun _ hX ↦
  mem_edges_rightExtendComplete_iff.mpr
    ⟨(mem_edges_rightExtendComplete_iff.mp hX).1,
      hsub (mem_edges_rightExtendComplete_iff.mp hX).2⟩

end RightExtendComplete

/-! ### 3. Covering balls and uncovered subsets -/

section CoverBall

variable {l : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The **`k`-covering ball** of an `l`-uniform hypergraph `S` on `V`: all `k`-element subsets of
`V` that contain at least one hyperedge of `S`. -/
def coverBall (S : UniformHypergraph l V) (k : ℕ) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard k).filter fun B ↦ ∃ e ∈ S.edges, e ⊆ B

/-- Definitional unfolding of `coverBall S k`. -/
lemma coverBall_def (S : UniformHypergraph l V) (k : ℕ) :
    coverBall S k = ((univ : Finset V).powersetCard k).filter fun B ↦ ∃ e ∈ S.edges, e ⊆ B := by
  rfl

/-- Membership characterization of `coverBall S k`. -/
@[simp, grind =] lemma mem_coverBall_iff {S : UniformHypergraph l V} {k : ℕ} {B : Finset V} :
    B ∈ coverBall S k ↔ #B = k ∧ ∃ e ∈ S.edges, e ⊆ B := by
  simp [coverBall_def, mem_filter, mem_powersetCard]

/-- Equivalent `powersetCard`-intersection form of `coverBall S k`:
`B ∈ coverBall S k ↔ #B = k ∧ ∃ e ∈ B.powersetCard l, e ∈ S.edges`. -/
theorem mem_coverBall_iff_powersetCard {S : UniformHypergraph l V} {k : ℕ} {B : Finset V} :
    B ∈ coverBall S k ↔ #B = k ∧ ∃ e ∈ B.powersetCard l, e ∈ S.edges := by
  rw [mem_coverBall_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨e, heS, heB⟩
    exact ⟨e, mem_powersetCard.mpr ⟨heB, S.edge_card e heS⟩, heS⟩
  · rintro ⟨e, heB, heS⟩
    exact ⟨e, heS, (mem_powersetCard.mp heB).1⟩

/-- Every set in `coverBall S k` has cardinality `k`. -/
lemma coverBall_subset_powersetCard (S : UniformHypergraph l V) (k : ℕ) :
    coverBall S k ⊆ (univ : Finset V).powersetCard k :=
  filter_subset _ _

/-- Monotonicity of `coverBall` under hyperedge inclusion. -/
lemma coverBall_mono {S₁ S₂ : UniformHypergraph l V} (hsub : S₁.edges ⊆ S₂.edges) (k : ℕ) :
    coverBall S₁ k ⊆ coverBall S₂ k := fun _ hB ↦ by
  rcases mem_coverBall_iff.mp hB with ⟨hBk, e, he, heB⟩
  exact mem_coverBall_iff.mpr ⟨hBk, e, hsub he, heB⟩

/-- The `k`-element subsets of `V` not covered by `S`, i.e.,
`(univ : Finset V).powersetCard k \ coverBall S k`. -/
def uncoveredSubsets (S : UniformHypergraph l V) (k : ℕ) : Finset (Finset V) :=
  (univ : Finset V).powersetCard k \ coverBall S k

/-- Definitional unfolding of `uncoveredSubsets S k`. -/
lemma uncoveredSubsets_def (S : UniformHypergraph l V) (k : ℕ) :
    uncoveredSubsets S k = (univ : Finset V).powersetCard k \ coverBall S k := by rfl

/-- Membership characterization of `uncoveredSubsets S k` in terms of `Y.powersetCard l`. -/
@[simp, grind =] lemma mem_uncoveredSubsets_iff {S : UniformHypergraph l V} {k : ℕ}
    {Y : Finset V} :
    Y ∈ uncoveredSubsets S k ↔ #Y = k ∧ ∀ e ∈ Y.powersetCard l, e ∉ S.edges := by
  rw [uncoveredSubsets_def, mem_sdiff, mem_powersetCard, mem_coverBall_iff_powersetCard]
  refine ⟨fun ⟨⟨_, hYk⟩, hnot⟩ ↦ ⟨hYk, fun e he heS ↦ hnot ⟨hYk, e, he, heS⟩⟩, ?_⟩
  rintro ⟨hYk, hmiss⟩
  refine ⟨⟨subset_univ Y, hYk⟩, fun ⟨_, e, he, heS⟩ ↦ hmiss e he heS⟩

/-- Membership characterization of `uncoveredSubsets S k` in terms of all edges of `S`. -/
theorem mem_uncoveredSubsets_iff_forall_not_subset {S : UniformHypergraph l V} {k : ℕ}
    {Y : Finset V} :
    Y ∈ uncoveredSubsets S k ↔ #Y = k ∧ ∀ e ∈ S.edges, ¬ e ⊆ Y := by
  rw [uncoveredSubsets_def, mem_sdiff, mem_powersetCard, mem_coverBall_iff]
  refine ⟨fun ⟨⟨_, hYk⟩, hnot⟩ ↦ ⟨hYk, fun e heS heY ↦ hnot ⟨hYk, e, heS, heY⟩⟩, ?_⟩
  rintro ⟨hYk, hmiss⟩
  exact ⟨⟨subset_univ Y, hYk⟩, fun ⟨_, e, heS, heY⟩ ↦ hmiss e heS heY⟩

/-- Every uncovered `k`-subset belongs to `(univ : Finset V).powersetCard k`. -/
lemma uncoveredSubsets_subset_powersetCard (S : UniformHypergraph l V) (k : ℕ) :
    uncoveredSubsets S k ⊆ (univ : Finset V).powersetCard k :=
  sdiff_subset

/-- Antitonicity of `uncoveredSubsets` under hyperedge inclusion. -/
lemma uncoveredSubsets_anti {S₁ S₂ : UniformHypergraph l V} (hsub : S₁.edges ⊆ S₂.edges) (k : ℕ) :
    uncoveredSubsets S₂ k ⊆ uncoveredSubsets S₁ k :=
  sdiff_subset_sdiff Subset.rfl (coverBall_mono hsub k)

end CoverBall

/-! ### 4. Right-hand vertex shifting, `powersetCardWithMax`, and `rightExtendFamily` -/

section RightExtendFamily

/-- Order-preserving embedding of `Fin (n - 1 - y.val)` onto `{x : Fin n // y < x}`, sending `i`
to `⟨y.val + 1 + i.val, _⟩`. -/
def shiftAboveEmb {n : ℕ} (y : Fin n) : Fin (n - 1 - y.val) ↪ Fin n where
  toFun i := ⟨y.val + 1 + i.val, by omega⟩
  inj' i j h := by
    ext
    have hval := congrArg Fin.val h
    dsimp at hval
    omega

/-- Definitional unfolding of `shiftAboveEmb y`. -/
lemma shiftAboveEmb_def {n : ℕ} (y : Fin n) :
    shiftAboveEmb y =
      ⟨fun i ↦ ⟨y.val + 1 + i.val, by omega⟩, fun i j h ↦ by
        ext
        have hval := congrArg Fin.val h
        dsimp at hval
        omega⟩ := by rfl

/-- Value of `shiftAboveEmb y i`. -/
@[simp, grind =] lemma val_shiftAboveEmb {n : ℕ} (y : Fin n) (i : Fin (n - 1 - y.val)) :
    (shiftAboveEmb y i).val = y.val + 1 + i.val := by rfl

/-- Every vertex in the image of `shiftAboveEmb y` is strictly greater than `y`. -/
theorem lt_shiftAboveEmb {n : ℕ} (y : Fin n) (i : Fin (n - 1 - y.val)) :
    y < shiftAboveEmb y i := by
  change y.val < (shiftAboveEmb y i).val
  rw [val_shiftAboveEmb]
  omega

/-- `shiftAboveEmb y` is strictly increasing. -/
theorem strictMono_shiftAboveEmb {n : ℕ} (y : Fin n) : StrictMono (shiftAboveEmb y) := by
  intro i j hij
  change (shiftAboveEmb y i).val < (shiftAboveEmb y j).val
  rw [val_shiftAboveEmb, val_shiftAboveEmb]
  omega

/-- The range of `shiftAboveEmb y` is `{x : Fin n | y < x}`. -/
theorem mem_range_shiftAboveEmb_iff {n : ℕ} {y x : Fin n} :
    x ∈ Set.range (shiftAboveEmb y) ↔ y < x := by
  refine ⟨?_, fun hyx ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    exact lt_shiftAboveEmb y i
  · have hlt : y.val < x.val := hyx
    have hxlt : x.val < n := x.isLt
    refine ⟨⟨x.val - (y.val + 1), by omega⟩, ?_⟩
    ext
    rw [val_shiftAboveEmb]
    dsimp only
    omega

/-- Any finset `U ⊆ Fin n` whose elements all exceed `y` is the `shiftAboveEmb y`-image of a
unique finset `W ⊆ Fin (n - 1 - y.val)` of the same cardinality. -/
theorem exists_map_shiftAboveEmb_eq_of_forall_lt {n : ℕ} {y : Fin n} {U : Finset (Fin n)}
    (hU : ∀ x ∈ U, y < x) :
    ∃ W : Finset (Fin (n - 1 - y.val)), W.map (shiftAboveEmb y) = U ∧ #W = #U := by
  let W : Finset (Fin (n - 1 - y.val)) :=
    U.preimage (shiftAboveEmb y) (shiftAboveEmb y).injective.injOn
  have hmap : W.map (shiftAboveEmb y) = U := by
    ext x
    simp only [W, mem_map, mem_preimage]
    refine ⟨?_, fun hxU ↦ ?_⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · rcases mem_range_shiftAboveEmb_iff.mpr (hU x hxU) with ⟨i, rfl⟩
      exact ⟨i, hxU, rfl⟩
  refine ⟨W, hmap, ?_⟩
  rw [← hmap, card_map]

/-- All `k`-element subsets of `Fin n` whose maximum element equals `y : Fin n`. -/
def powersetCardWithMax {n : ℕ} (k : ℕ) (y : Fin n) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter fun Y ↦ ∃ hY : Y.Nonempty, Y.max' hY = y

/-- Definitional unfolding of `powersetCardWithMax k y`. -/
lemma powersetCardWithMax_def {n : ℕ} (k : ℕ) (y : Fin n) :
    powersetCardWithMax k y =
      ((univ : Finset (Fin n)).powersetCard k).filter fun Y ↦
        ∃ hY : Y.Nonempty, Y.max' hY = y := by
  rfl

/-- Membership characterization of `powersetCardWithMax k y`. -/
@[simp, grind =] lemma mem_powersetCardWithMax_iff {n k : ℕ} {y : Fin n} {Y : Finset (Fin n)} :
    Y ∈ powersetCardWithMax k y ↔ #Y = k ∧ y ∈ Y ∧ ∀ x ∈ Y, x ≤ y := by
  rw [powersetCardWithMax_def, mem_filter, mem_powersetCard]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, hYk⟩, hY, rfl⟩
    exact ⟨hYk, Y.max'_mem hY, fun x hx ↦ Y.le_max' x hx⟩
  · rintro ⟨hYk, hyY, hle⟩
    exact ⟨⟨subset_univ Y, hYk⟩, ⟨y, hyY⟩, (max'_eq_iff Y ⟨y, hyY⟩ y).mpr ⟨hyY, hle⟩⟩

private lemma card_filter_lt_fin {n : ℕ} (y : Fin n) :
    #((univ : Finset (Fin n)).filter (· < y)) = y.val := by
  rw [← card_range y.val]
  symm
  refine Finset.card_bij
    (fun (m : ℕ) (hm : m ∈ range y.val) ↦ (⟨m, Nat.lt_trans (mem_range.mp hm) y.isLt⟩ : Fin n))
    (fun m hm ↦ mem_filter.mpr ⟨mem_univ _, show (⟨m, _⟩ : Fin n) < y from mem_range.mp hm⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) ?_
  intro x hx
  have hxy : x.val < y.val := (mem_filter.mp hx).2
  exact ⟨x.val, mem_range.mpr hxy, Fin.ext rfl⟩

/-- When `1 ≤ k`, the number of `k`-element subsets of `Fin n` with maximum `y` equals
`y.val.choose (k - 1)`. -/
theorem card_powersetCardWithMax {n k : ℕ} (hk : 1 ≤ k) (y : Fin n) :
    #(powersetCardWithMax k y) = y.val.choose (k - 1) := by
  let below : Finset (Fin n) := (univ : Finset (Fin n)).filter (· < y)
  have hbelow_card : #below = y.val := card_filter_lt_fin y
  rw [← hbelow_card, ← card_powersetCard (k - 1) below]
  symm
  refine Finset.card_bij (fun A _ ↦ insert y A) ?_ ?_ ?_
  · intro A hA
    rcases mem_powersetCard.mp hA with ⟨hAbelow, hAcard⟩
    have hyA : y ∉ A := fun hy ↦ lt_irrefl y (mem_filter.mp (hAbelow hy)).2
    refine mem_powersetCardWithMax_iff.mpr ⟨?_, mem_insert_self y A, fun x hx ↦ ?_⟩
    · rw [card_insert_of_notMem hyA, hAcard]; omega
    · rcases mem_insert.mp hx with rfl | hxA
      · exact le_rfl
      · exact (mem_filter.mp (hAbelow hxA)).2.le
  · intro A₁ hA₁ A₂ hA₂ hEq
    have hy₁ : y ∉ A₁ := fun hy ↦ lt_irrefl y (mem_filter.mp ((mem_powersetCard.mp hA₁).1 hy)).2
    have hy₂ : y ∉ A₂ := fun hy ↦ lt_irrefl y (mem_filter.mp ((mem_powersetCard.mp hA₂).1 hy)).2
    rw [← erase_insert hy₁, ← erase_insert hy₂, hEq]
  · intro Y hY
    rcases mem_powersetCardWithMax_iff.mp hY with ⟨hYk, hyY, hle⟩
    refine ⟨Y.erase y, mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩, insert_erase hyY⟩
    · rcases mem_erase.mp hx with ⟨hxy, hxY⟩
      exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hle x hxY) hxy⟩
    · rw [card_erase_of_mem hyY, hYk]

/-- The general right-extension of a family `T : Finset (Finset (Fin n))` by a size-indexed family
`G` of `(r - k)`-uniform hypergraphs on `Fin m`: an `r`-subset `X ⊆ Fin n` is included iff
`Y := initSegment k X` lies in `T` (and is nonempty with maximum `y`), and
`X = Y ∪ Z.map (shiftAboveEmb y)` for some `Z ∈ (G (n - 1 - y.val)).edges`. -/
def rightExtendFamily {n : ℕ} (r k : ℕ) (T : Finset (Finset (Fin n)))
    (G : (m : ℕ) → UniformHypergraph (r - k) (Fin m)) : UniformHypergraph r (Fin n) where
  edges := ((univ : Finset (Fin n)).powersetCard r).filter fun X ↦
    let Y := initSegment k X
    Y ∈ T ∧ if hY : Y.Nonempty then
      ∃ Z ∈ (G (n - 1 - (Y.max' hY).val)).edges, X = Y ∪ Z.map (shiftAboveEmb (Y.max' hY))
    else False
  edge_card _ hX := (mem_powersetCard.mp (mem_filter.mp hX).1).2

/-- Definitional unfolding of `rightExtendFamily r k T G`. -/
lemma rightExtendFamily_def {n : ℕ} (r k : ℕ) (T : Finset (Finset (Fin n)))
    (G : (m : ℕ) → UniformHypergraph (r - k) (Fin m)) :
    rightExtendFamily r k T G =
      ⟨((univ : Finset (Fin n)).powersetCard r).filter fun X ↦
        let Y := initSegment k X
        Y ∈ T ∧ if hY : Y.Nonempty then
          ∃ Z ∈ (G (n - 1 - (Y.max' hY).val)).edges, X = Y ∪ Z.map (shiftAboveEmb (Y.max' hY))
        else False,
      fun _ hX ↦ (mem_powersetCard.mp (mem_filter.mp hX).1).2⟩ := by rfl

/-- The hyperedge finset of `rightExtendFamily r k T G`. -/
lemma edges_rightExtendFamily {n : ℕ} (r k : ℕ) (T : Finset (Finset (Fin n)))
    (G : (m : ℕ) → UniformHypergraph (r - k) (Fin m)) :
    (rightExtendFamily r k T G).edges =
      ((univ : Finset (Fin n)).powersetCard r).filter fun X ↦
        let Y := initSegment k X
        Y ∈ T ∧ if hY : Y.Nonempty then
          ∃ Z ∈ (G (n - 1 - (Y.max' hY).val)).edges, X = Y ∪ Z.map (shiftAboveEmb (Y.max' hY))
        else False := by
  rfl

/-- Membership characterization of `(rightExtendFamily r k T G).edges`. -/
@[simp, grind =] lemma mem_edges_rightExtendFamily_iff {n r k : ℕ}
    {T : Finset (Finset (Fin n))} {G : (m : ℕ) → UniformHypergraph (r - k) (Fin m)}
    {X : Finset (Fin n)} :
    X ∈ (rightExtendFamily r k T G).edges ↔
      #X = r ∧ initSegment k X ∈ T ∧ ∃ hY : (initSegment k X).Nonempty,
        ∃ Z ∈ (G (n - 1 - ((initSegment k X).max' hY).val)).edges,
          X = initSegment k X ∪ Z.map (shiftAboveEmb ((initSegment k X).max' hY)) := by
  rw [edges_rightExtendFamily, mem_filter, mem_powersetCard]
  refine ⟨fun ⟨⟨_, hXr⟩, hYT, hdite⟩ ↦ ?_, fun ⟨hXr, hYT, hY, Z, hZ, hEq⟩ ↦ ?_⟩
  · by_cases hY : (initSegment k X).Nonempty
    · simp only [hY, ↓reduceDIte] at hdite
      exact ⟨hXr, hYT, hY, hdite⟩
    · simp only [hY, ↓reduceDIte] at hdite
  · refine ⟨⟨subset_univ X, hXr⟩, hYT, ?_⟩
    simp only [hY, ↓reduceDIte]
    exact ⟨Z, hZ, hEq⟩

/-- Joining any nonempty `k`-element set `Y ∈ T` with the shifted image of an edge `Z` of
`G (n - 1 - (Y.max' hY).val)` yields a hyperedge of `rightExtendFamily r k T G` when `k ≤ r`. -/
theorem union_map_mem_rightExtendFamily {n r k : ℕ} (hkr : k ≤ r)
    {T : Finset (Finset (Fin n))} {G : (m : ℕ) → UniformHypergraph (r - k) (Fin m)}
    {Y : Finset (Fin n)} (hYT : Y ∈ T) (hYk : #Y = k) (hY : Y.Nonempty)
    {Z : Finset (Fin (n - 1 - (Y.max' hY).val))}
    (hZ : Z ∈ (G (n - 1 - (Y.max' hY).val)).edges) :
    Y ∪ Z.map (shiftAboveEmb (Y.max' hY)) ∈ (rightExtendFamily r k T G).edges := by
  let y := Y.max' hY
  let U := Z.map (shiftAboveEmb y)
  have hlt : ∀ w ∈ Y, ∀ x ∈ U, w < x := by
    intro w hw x hx
    rcases mem_map.mp hx with ⟨i, _, rfl⟩
    exact lt_of_le_of_lt (Y.le_max' w hw) (lt_shiftAboveEmb y i)
  have hdisj : Disjoint Y U := disjoint_left.mpr fun w hwY hwU ↦ lt_irrefl w (hlt w hwY w hwU)
  have hcard : #(Y ∪ U) = r := by
    have hZcard : #Z = r - k := (G (n - 1 - y.val)).edge_card Z hZ
    have hUcard : #U = r - k := by rw [← hZcard]; exact card_map _
    rw [card_union_of_disjoint hdisj, hYk, hUcard]
    omega
  have hinit : initSegment k (Y ∪ U) = Y := initSegment_union_of_forall_lt hYk hlt
  refine mem_edges_rightExtendFamily_iff.mpr ⟨hcard, ?_, ?_⟩
  · rwa [hinit]
  · rw [hinit]
    exact ⟨hY, Z, hZ, rfl⟩

/-- Existential edge characterization of `rightExtendFamily r k T G` when `k ≤ r` and all elements
of `T` have cardinality `k`. -/
theorem mem_edges_rightExtendFamily_iff_exists {n r k : ℕ} (hkr : k ≤ r)
    {T : Finset (Finset (Fin n))} (hT : ∀ Y ∈ T, #Y = k)
    {G : (m : ℕ) → UniformHypergraph (r - k) (Fin m)} {X : Finset (Fin n)} :
    X ∈ (rightExtendFamily r k T G).edges ↔
      ∃ Y ∈ T, ∃ hY : Y.Nonempty, ∃ Z ∈ (G (n - 1 - (Y.max' hY).val)).edges,
        X = Y ∪ Z.map (shiftAboveEmb (Y.max' hY)) := by
  constructor
  · intro hX
    rcases mem_edges_rightExtendFamily_iff.mp hX with ⟨_, hYT, hY, Z, hZ, hEq⟩
    exact ⟨initSegment k X, hYT, hY, Z, hZ, hEq⟩
  · rintro ⟨Y, hYT, hY, Z, hZ, rfl⟩
    exact union_map_mem_rightExtendFamily hkr hYT (hT Y hYT) hY hZ

/-- Exact fiberwise edge-count formula for `rightExtendFamily r k T G` indexed by the maximum `y`
of the initial `k`-segment `Y ∈ T`. -/
theorem card_edges_rightExtendFamily {n r k : ℕ} (hkr : k ≤ r)
    (T : Finset (Finset (Fin n))) (G : (m : ℕ) → UniformHypergraph (r - k) (Fin m)) :
    #(rightExtendFamily r k T G).edges =
      ∑ y : Fin n, #(T ∩ powersetCardWithMax k y) * #(G (n - 1 - y.val)).edges := by
  let S := (univ : Finset (Fin n)).sigma fun y ↦
    (T ∩ powersetCardWithMax k y) ×ˢ (G (n - 1 - y.val)).edges
  have hS_card :
      #S = ∑ y : Fin n, #(T ∩ powersetCardWithMax k y) * #(G (n - 1 - y.val)).edges := by
    simp [S, card_sigma, card_product]
  rw [← hS_card]
  symm
  refine Finset.card_bij (fun p _ ↦ p.2.1 ∪ p.2.2.map (shiftAboveEmb p.1)) ?_ ?_ ?_
  · rintro ⟨y, Y, Z⟩ hp
    rcases mem_sigma.mp hp with ⟨_, hp_prod⟩
    rcases mem_product.mp hp_prod with ⟨hY_inter, hZ⟩
    rcases mem_inter.mp hY_inter with ⟨hYT, hYmax⟩
    rcases mem_powersetCardWithMax_iff.mp hYmax with ⟨hYk, hyY, hle⟩
    have hY : Y.Nonempty := ⟨y, hyY⟩
    have hmax : Y.max' hY = y := (max'_eq_iff Y hY y).mpr ⟨hyY, hle⟩
    have hmem : ∀ y' (hy' : Y.max' hY = y') (Z' : Finset (Fin (n - 1 - y'.val)))
        (hZ' : Z' ∈ (G (n - 1 - y'.val)).edges),
        Y ∪ Z'.map (shiftAboveEmb y') ∈ (rightExtendFamily r k T G).edges := by
      rintro y' rfl Z' hZ'
      exact union_map_mem_rightExtendFamily hkr hYT hYk hY hZ'
    exact hmem y hmax Z hZ
  · rintro ⟨y₁, Y₁, Z₁⟩ hp₁ ⟨y₂, Y₂, Z₂⟩ hp₂ hEq
    rcases mem_inter.mp (mem_product.mp (mem_sigma.mp hp₁).2).1 with ⟨_, hY₁max⟩
    rcases mem_inter.mp (mem_product.mp (mem_sigma.mp hp₂).2).1 with ⟨_, hY₂max⟩
    rcases mem_powersetCardWithMax_iff.mp hY₁max with ⟨hY₁k, hy₁Y₁, hle₁⟩
    rcases mem_powersetCardWithMax_iff.mp hY₂max with ⟨hY₂k, hy₂Y₂, hle₂⟩
    have hinit₁ : initSegment k (Y₁ ∪ Z₁.map (shiftAboveEmb y₁)) = Y₁ :=
      initSegment_union_of_forall_lt hY₁k fun w hw x hx ↦ by
        rcases mem_map.mp hx with ⟨i, _, rfl⟩
        exact lt_of_le_of_lt (hle₁ w hw) (lt_shiftAboveEmb y₁ i)
    have hinit₂ : initSegment k (Y₂ ∪ Z₂.map (shiftAboveEmb y₂)) = Y₂ :=
      initSegment_union_of_forall_lt hY₂k fun w hw x hx ↦ by
        rcases mem_map.mp hx with ⟨i, _, rfl⟩
        exact lt_of_le_of_lt (hle₂ w hw) (lt_shiftAboveEmb y₂ i)
    obtain rfl : Y₁ = Y₂ := by rw [← hinit₁, ← hinit₂, hEq]
    have hy_eq : y₁ = y₂ := by
      have hmax₁ : Y₁.max' ⟨y₁, hy₁Y₁⟩ = y₁ := (max'_eq_iff Y₁ ⟨y₁, hy₁Y₁⟩ y₁).mpr ⟨hy₁Y₁, hle₁⟩
      have hmax₂ : Y₁.max' ⟨y₁, hy₁Y₁⟩ = y₂ := (max'_eq_iff Y₁ ⟨y₁, hy₁Y₁⟩ y₂).mpr ⟨hy₂Y₂, hle₂⟩
      rw [← hmax₁, ← hmax₂]
    subst hy_eq
    have hdisj₁ : Disjoint Y₁ (Z₁.map (shiftAboveEmb y₁)) :=
      disjoint_left.mpr fun w hwY hwZ ↦ by
        rcases mem_map.mp hwZ with ⟨i, _, rfl⟩
        exact absurd (lt_of_le_of_lt (hle₁ _ hwY) (lt_shiftAboveEmb y₁ i)) (lt_irrefl _)
    have hdisj₂ : Disjoint Y₁ (Z₂.map (shiftAboveEmb y₁)) :=
      disjoint_left.mpr fun w hwY hwZ ↦ by
        rcases mem_map.mp hwZ with ⟨i, _, rfl⟩
        exact absurd (lt_of_le_of_lt (hle₁ _ hwY) (lt_shiftAboveEmb y₁ i)) (lt_irrefl _)
    have hmap_eq : Z₁.map (shiftAboveEmb y₁) = Z₂.map (shiftAboveEmb y₁) := by
      have hs1 := congrArg (· \ Y₁) hEq
      simpa [union_sdiff_cancel_left hdisj₁, union_sdiff_cancel_left hdisj₂] using hs1
    obtain rfl : Z₁ = Z₂ := map_injective (shiftAboveEmb y₁) hmap_eq
    rfl
  · intro X hX
    rcases mem_edges_rightExtendFamily_iff.mp hX with ⟨hXr, hYT, hY, Z, hZ, hEq⟩
    let Y := initSegment k X
    have hYk : #Y = k := card_initSegment_of_le (hXr ▸ hkr)
    let y := Y.max' hY
    refine ⟨⟨y, Y, Z⟩, mem_sigma.mpr ⟨mem_univ y, mem_product.mpr ⟨?_, hZ⟩⟩, hEq.symm⟩
    exact mem_inter.mpr ⟨hYT, mem_powersetCardWithMax_iff.mpr
      ⟨hYk, Y.max'_mem hY, fun x hx ↦ Y.le_max' x hx⟩⟩

/-- Binomial identity decomposing `n.choose r` by the `k`-th smallest element `y : Fin n`:
`∑ y : Fin n, y.val.choose (k - 1) * (n - 1 - y.val).choose (r - k) = n.choose r` for
`1 ≤ k ≤ r`. -/
theorem sum_choose_max_mul_choose_above {n r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    ∑ y : Fin n, y.val.choose (k - 1) * (n - 1 - y.val).choose (r - k) = n.choose r := by
  let T : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  let G : (m : ℕ) → UniformHypergraph (r - k) (Fin m) := fun m ↦ complete (r - k) (Fin m)
  have hfull : rightExtendFamily r k T G = complete r (Fin n) := by
    ext X
    rw [mem_edges_rightExtendFamily_iff, mem_edges_complete]
    refine ⟨fun ⟨hXr, _⟩ ↦ hXr, fun hXr ↦ ?_⟩
    have hY_mem : initSegment k X ∈ T :=
      mem_powersetCard.mpr ⟨subset_univ _, card_initSegment_of_le (hXr ▸ hkr)⟩
    have hY_ne : (initSegment k X).Nonempty :=
      card_pos.mp (by rw [card_initSegment_of_le (hXr ▸ hkr)]; omega)
    let y := (initSegment k X).max' hY_ne
    have hU_lt : ∀ x ∈ X \ initSegment k X, y < x := fun x hx ↦
      lt_of_mem_initSegment_of_mem_sdiff ((initSegment k X).max'_mem hY_ne) hx
    rcases exists_map_shiftAboveEmb_eq_of_forall_lt hU_lt with ⟨Z, hZmap, hZcard⟩
    have hZ_mem : Z ∈ (G (n - 1 - y.val)).edges := by
      rw [mem_edges_complete, hZcard, card_sdiff_of_subset (initSegment_subset k X), hXr,
        card_initSegment_of_le (hXr ▸ hkr)]
    refine ⟨hXr, hY_mem, hY_ne, Z, hZ_mem, ?_⟩
    rw [hZmap, union_sdiff_of_subset (initSegment_subset k X)]
  have hcount := card_edges_rightExtendFamily hkr T G
  rw [hfull, card_edges_complete, Fintype.card_fin] at hcount
  rw [hcount]
  refine sum_congr rfl fun y _ ↦ ?_
  have hinter : T ∩ powersetCardWithMax k y = powersetCardWithMax k y := by
    refine inter_eq_right.mpr fun Y hY ↦ ?_
    exact mem_powersetCard.mpr ⟨subset_univ Y, (mem_powersetCardWithMax_iff.mp hY).1⟩
  rw [hinter, card_powersetCardWithMax hk y, card_edges_complete, Fintype.card_fin]

end RightExtendFamily

/-! ### 5. Deterministic Turán `(r + R)`-covering recursion -/

section TuranCoveringRecursion

/-- **Deterministic Turán covering recursion**: for any `1 ≤ k`, `R ≤ k`, `k ≤ r`, any
`(k - R)`-uniform hypergraph `S` on `Fin n`, and any family `G` of Turán
`(r - k + R, r - k)`-systems on `Fin m`, the union
`(rightExtendComplete S r).union (rightExtendFamily r k (uncoveredSubsets S k) G)` is a Turán
`(r + R, r)`-system on `Fin n`. -/
theorem isTuranSystem_rightExtendComplete_union_rightExtendFamily {n r R k : ℕ}
    (hk : 1 ≤ k) (hRk : R ≤ k) (hkr : k ≤ r) (S : UniformHypergraph (k - R) (Fin n))
    {G : (m : ℕ) → UniformHypergraph (r - k) (Fin m)}
    (hG : ∀ m, (G m).IsTuranSystem (r - k + R)) :
    ((rightExtendComplete S r).union
      (rightExtendFamily r k (uncoveredSubsets S k) G)).IsTuranSystem (r + R) := by
  rw [isTuranSystem_def]
  intro X hX
  let Y := initSegment k X
  have hkX : k ≤ #X := by omega
  have hY_sub : Y ⊆ X := initSegment_subset k X
  have hY_card : #Y = k := card_initSegment_of_le hkX
  have hY_ne : Y.Nonempty := card_pos.mp (by omega)
  by_cases hYT : Y ∈ uncoveredSubsets S k
  · let y := Y.max' hY_ne
    have hU_lt : ∀ x ∈ X \ Y, y < x := fun x hx ↦
      lt_of_mem_initSegment_of_mem_sdiff (Y.max'_mem hY_ne) hx
    rcases exists_map_shiftAboveEmb_eq_of_forall_lt hU_lt with ⟨W, hWmap, hWcard⟩
    have hW_size : #W = r - k + R := by
      rw [hWcard, card_sdiff_of_subset hY_sub, hX, hY_card]
      omega
    have hGm := hG (n - 1 - y.val)
    rw [isTuranSystem_def] at hGm
    rcases hGm W hW_size with ⟨Z, hZ, hZW⟩
    refine ⟨Y ∪ Z.map (shiftAboveEmb y), mem_union_edges_iff.mpr (Or.inr ?_), ?_⟩
    · exact union_map_mem_rightExtendFamily hkr hYT hY_card hY_ne hZ
    · refine union_subset hY_sub ?_
      have hmap_sub : Z.map (shiftAboveEmb y) ⊆ W.map (shiftAboveEmb y) :=
        map_subset_map.mpr hZW
      rw [hWmap] at hmap_sub
      exact hmap_sub.trans sdiff_subset
  · rw [mem_uncoveredSubsets_iff, not_and] at hYT
    push Not at hYT
    rcases hYT hY_card with ⟨e, he_pow, heS⟩
    rcases mem_powersetCard.mp he_pow with ⟨heY, he_card⟩
    let Z := Y \ e
    have hZY : Z ⊆ Y := sdiff_subset
    have hZ_card : #Z = R := by rw [card_sdiff_of_subset heY, hY_card, he_card]; omega
    have hZX : Z ⊆ X := hZY.trans hY_sub
    have hX_sdiff : #(X \ Z) = r := by rw [card_sdiff_of_subset hZX, hX, hZ_card]; omega
    have hinit : initSegment (k - R) (X \ Z) = e := by
      rw [initSegment_sdiff_of_subset rfl hkX hZY hZ_card]
      exact Finset.sdiff_sdiff_eq_self heY
    refine ⟨X \ Z, mem_union_edges_iff.mpr (Or.inl ?_), sdiff_subset⟩
    exact mem_edges_rightExtendComplete_iff.mpr ⟨hX_sdiff, hinit ▸ heS⟩

/-- Specialization of `isTuranSystem_rightExtendComplete_union_rightExtendFamily` to `R = 1`. -/
theorem isTuranSystem_rightExtendComplete_union_rightExtendFamily_one {n r k : ℕ}
    (hk : 1 ≤ k) (hkr : k ≤ r) (S : UniformHypergraph (k - 1) (Fin n))
    {G : (m : ℕ) → UniformHypergraph (r - k) (Fin m)}
    (hG : ∀ m, (G m).IsTuranSystem (r - k + 1)) :
    ((rightExtendComplete S r).union
      (rightExtendFamily r k (uncoveredSubsets S k) G)).IsTuranSystem (r + 1) :=
  isTuranSystem_rightExtendComplete_union_rightExtendFamily hk hk hkr S hG

/-- Edge-count upper bound for the recursive union hypergraph. -/
theorem card_edges_rightExtendComplete_union_rightExtendFamily_le {n r R k : ℕ}
    (hkr : k ≤ r) (S : UniformHypergraph (k - R) (Fin n))
    (G : (m : ℕ) → UniformHypergraph (r - k) (Fin m)) :
    #((rightExtendComplete S r).union
      (rightExtendFamily r k (uncoveredSubsets S k) G)).edges ≤
        #(rightExtendComplete S r).edges +
          ∑ y : Fin n, #(uncoveredSubsets S k ∩ powersetCardWithMax k y) *
            #(G (n - 1 - y.val)).edges :=
  (card_edges_union_le _ _).trans_eq (by rw [card_edges_rightExtendFamily hkr _ G])

end TuranCoveringRecursion

/-! ### 6. Non-vacuity and separation witnesses -/

section Witnesses

private def omitZeroSingletons (m : ℕ) : UniformHypergraph 1 (Fin m) where
  edges := ((univ : Finset (Fin m)).filter fun x ↦ x.val ≠ 0).image singleton
  edge_card e he := by
    rcases mem_image.mp he with ⟨x, _, rfl⟩
    simp

private lemma isTuranSystem_omitZeroSingletons (m : ℕ) :
    (omitZeroSingletons m).IsTuranSystem 2 := by
  rw [isTuranSystem_def]
  intro X hX
  by_cases h0 : ∃ y ∈ X, y.val ≠ 0
  · rcases h0 with ⟨y, hyX, hy0⟩
    refine ⟨{y}, ?_, singleton_subset_iff.mpr hyX⟩
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ y, hy0⟩, rfl⟩
  · exfalso
    push Not at h0
    have hm : 0 < m := by
      rcases card_pos.mp (by omega : 0 < #X) with ⟨y, _⟩
      exact y.pos
    have hsub : X ⊆ ({⟨0, hm⟩} : Finset (Fin m)) := fun y hy ↦
      mem_singleton.mpr (Fin.ext (h0 y hy))
    have hcard := card_le_card hsub
    simp at hcard
    omega

private lemma not_mem_witness_123
    (S : UniformHypergraph 1 (Fin 5)) (hS : S.edges = {{(0 : Fin 5)}})
    (G : (m : ℕ) → UniformHypergraph 1 (Fin m)) (hG : G = omitZeroSingletons) :
    ({(1 : Fin 5), 2, 3} : Finset (Fin 5)) ∉
      ((rightExtendComplete S 3).union
        (rightExtendFamily 3 2 (uncoveredSubsets S 2) G)).edges := by
  intro hmem
  rcases mem_union_edges_iff.mp hmem with hleft | hright
  · rcases mem_edges_rightExtendComplete_iff.mp hleft with ⟨_, hinit⟩
    rw [hS, mem_singleton] at hinit
    have hsub : ({(0 : Fin 5)} : Finset (Fin 5)) ⊆ ({(1 : Fin 5), 2, 3} : Finset (Fin 5)) := by
      rw [← hinit]
      exact initSegment_subset 1 _
    have h0 : (0 : Fin 5) ∈ ({(1 : Fin 5), 2, 3} : Finset (Fin 5)) := hsub (mem_singleton_self _)
    revert h0; decide
  · rcases mem_edges_rightExtendFamily_iff.mp hright with ⟨_, _, hY, Z, hZ, hEq⟩
    have h123 : initSegment 2 ({(1 : Fin 5), 2, 3} : Finset (Fin 5)) = {(1 : Fin 5), 2} := by
      symm
      refine (eq_initSegment_iff (by decide) (by decide)).mpr fun y hy x hx ↦ ?_
      rw [mem_sdiff] at hx
      have hx3 : x = 3 := by
        rcases mem_insert.mp hx.1 with rfl | h1
        · exact absurd (by decide) hx.2
        · rcases mem_insert.mp h1 with rfl | h2
          · exact absurd (by decide) hx.2
          · exact mem_singleton.mp h2
      subst hx3
      rcases mem_insert.mp hy with rfl | h1
      · decide
      · rw [mem_singleton.mp h1]; decide
    have hmax : (initSegment 2 ({(1 : Fin 5), 2, 3} : Finset (Fin 5))).max' hY = (2 : Fin 5) := by
      refine (max'_eq_iff _ hY (2 : Fin 5)).mpr ⟨?_, fun x hx ↦ ?_⟩
      · rw [h123]; decide
      · rw [h123] at hx; revert x hx; decide
    have h3mem : (3 : Fin 5) ∈ ({(1 : Fin 5), 2, 3} : Finset (Fin 5)) := by decide
    rw [hEq, mem_union] at h3mem
    rcases h3mem with h3Y | h3map
    · rw [h123] at h3Y
      revert h3Y; decide
    · have hrefute : ∀ y' (Z' : Finset (Fin (5 - 1 - y'.val))),
          y' = (2 : Fin 5) → Z' ∈ (G (5 - 1 - y'.val)).edges →
          (3 : Fin 5) ∈ Z'.map (shiftAboveEmb y') → False := by
        rintro y' Z' rfl hZ' h3'
        rw [hG] at hZ'
        rcases mem_image.mp hZ' with ⟨x, hx_filt, rfl⟩
        have hx0 : x.val ≠ 0 := (mem_filter.mp hx_filt).2
        rcases mem_map.mp h3' with ⟨i, hi, hi3⟩
        rw [mem_singleton.mp hi] at hi3
        have hval := congrArg Fin.val hi3
        rw [val_shiftAboveEmb] at hval
        dsimp at hval
        have h2val : (2 : Fin 5).val = 2 := rfl
        omega
      exact hrefute _ Z hmax hZ h3map

/-- Concrete nontrivial witness for `rightExtendComplete`, `uncoveredSubsets`, `rightExtendFamily`,
and `isTuranSystem_rightExtendComplete_union_rightExtendFamily`: on `Fin 5` (`r = 3, k = 2, R = 1`),
`S = {{0}}` yields a Turán `(4, 3)`-system `H` containing `{0, 2, 3}` while omitting `{1, 2, 3}`
(hence strictly smaller than `complete 3 (Fin 5)`). -/
theorem exists_nontrivial_rightExtension_witnesses :
    ∃ (H : UniformHypergraph 3 (Fin 5)),
      H.IsTuranSystem 4 ∧
      ({(0 : Fin 5), 2, 3} : Finset (Fin 5)) ∈ H.edges ∧
      ({(1 : Fin 5), 2, 3} : Finset (Fin 5)) ∉ H.edges ∧
      #H.edges < (5 : ℕ).choose 3 := by
  let S : UniformHypergraph 1 (Fin 5) :=
    ⟨{{(0 : Fin 5)}}, fun e he ↦ by rw [mem_singleton.mp he]; simp⟩
  let G : (m : ℕ) → UniformHypergraph 1 (Fin m) := omitZeroSingletons
  let H := (rightExtendComplete S 3).union (rightExtendFamily 3 2 (uncoveredSubsets S 2) G)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · exact isTuranSystem_rightExtendComplete_union_rightExtendFamily
      (n := 5) (r := 3) (R := 1) (k := 2) (by decide) (by decide) (by decide) S
      isTuranSystem_omitZeroSingletons
  · refine mem_union_edges_iff.mpr (Or.inl (mem_edges_rightExtendComplete_iff.mpr ⟨by decide, ?_⟩))
    have hinit : initSegment 1 ({(0 : Fin 5), 2, 3} : Finset (Fin 5)) = {(0 : Fin 5)} := by
      symm
      refine (eq_initSegment_iff (by decide) (by decide)).mpr fun y hy x hx ↦ ?_
      rw [mem_singleton.mp hy]
      rw [mem_sdiff] at hx
      revert x hx; decide
    rw [hinit]
    exact mem_singleton_self _
  · exact not_mem_witness_123 S rfl G rfl
  · have hcard5 : #(complete 3 (Fin 5)).edges = (5 : ℕ).choose 3 := by
      rw [card_edges_complete, Fintype.card_fin]
    rw [← hcard5]
    refine card_lt_card ⟨?_, fun hsub ↦ ?_⟩
    · intro e he
      exact mem_edges_complete.mpr (H.edge_card e he)
    · have h123 : ({(1 : Fin 5), 2, 3} : Finset (Fin 5)) ∈ (complete 3 (Fin 5)).edges :=
        mem_edges_complete.mpr (by decide)
      exact not_mem_witness_123 S rfl G rfl (hsub h123)

end Witnesses

end Papers.arxiv_2406_07443
