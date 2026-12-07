module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walaa Asakly and Noor Kezil,
   "Counting symmetric and non-symmetric peaks in a set partition", arXiv:2401.01687 (v3),
   https://arxiv.org/abs/2401.01687. Original paper copyright (c) 2024 Walaa Asakly and
   Noor Kezil, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.NestingTree

import TauCeti.Order.Partition.Finpartition

/-!
# Set Partitions $P_{n,k}$, Canonical Sequential Forms, and Restricted Growth Words

Foundational set-partition and restricted-growth-function (RGF) infrastructure for
`arXiv:2401.01687v3` (Walaa Asakly and Noor Kezil, *Counting symmetric and non-symmetric peaks
in a set partition*):

- **Finite set partitions $P_{n,k}$ and ordered blocks**: `setPartitionsIcc`,
  `card_setPartitionsIcc`, `orderedBlockList`, `strictMono_min_orderedBlockList`, `blockIndexOf`,
  `canonicalWord`, `canonicalWordOfCard`, and `canonicalList`.
- **Restricted growth functions and canonical bijection**: `IsRestrictedGrowth`, `rgfFinset`,
  `firstOcc`, `strictMono_firstOcc`, `isRestrictedGrowth_iff_step_bound`, `ofRestrictedGrowth`,
  `canonicalSeqEquiv`, `sum_setPartitionsIcc_eq_sum_rgfFinset`, and `card_rgfFinset`.

## Main declarations

- `Papers.arxiv_2401_01687.setPartitionsIcc`,
  `Papers.arxiv_2401_01687.card_setPartitionsIcc`,
  `Papers.arxiv_2401_01687.orderedBlockList`,
  `Papers.arxiv_2401_01687.strictMono_min_orderedBlockList`,
  `Papers.arxiv_2401_01687.blockIndexOf`,
  `Papers.arxiv_2401_01687.canonicalWord`,
  `Papers.arxiv_2401_01687.canonicalWordOfCard`,
  `Papers.arxiv_2401_01687.canonicalList`,
  `Papers.arxiv_2401_01687.IsRestrictedGrowth`,
  `Papers.arxiv_2401_01687.rgfFinset`,
  `Papers.arxiv_2401_01687.firstOcc`,
  `Papers.arxiv_2401_01687.strictMono_firstOcc`,
  `Papers.arxiv_2401_01687.isRestrictedGrowth_iff_step_bound`,
  `Papers.arxiv_2401_01687.ofRestrictedGrowth`,
  `Papers.arxiv_2401_01687.canonicalSeqEquiv`,
  `Papers.arxiv_2401_01687.sum_setPartitionsIcc_eq_sum_rgfFinset`,
  `Papers.arxiv_2401_01687.card_rgfFinset`.

## Source correspondence

  - Section 1 (`main.tex`, lines 51–70): $P_{n,k}$, $|P_{n,k}| = S_{n,k}$, minimum-ordered blocks
    $\min B_1 < \dots < \min B_k$, canonical sequential form $\pi_1 \pi_2 \cdots \pi_n$, and
    restricted growth words $1(1)^*2(2)^*\cdots k(k)^*$.
-/

@[expose] public section

namespace Papers.arxiv_2401_01687

open scoped Finset

private lemma val_le_of_strictMono_fin {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (a : Fin m) : a.val ≤ (f a).val := by
  suffices ∀ (r : ℕ) (hr : r < m), r ≤ (f ⟨r, hr⟩).val from this a.val a.isLt
  intro r; induction r with
  | zero => intro _; exact Nat.zero_le _
  | succ r ih =>
    intro hr; have h1 := ih (Nat.lt_of_succ_lt hr)
    have h2 : (f ⟨r, Nat.lt_of_succ_lt hr⟩).val < (f ⟨r + 1, hr⟩).val :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
    omega

/-! ### 1. Finite set partitions $P_{n,k}$, ordered blocks, and canonical sequential words -/

/-- The finite set $P_{n,k}$ of set partitions of $[n] = \{1, \dots, n\}$ into `k` blocks. -/
def setPartitionsIcc (n k : ℕ) : Finset (Finpartition (Finset.Icc 1 n)) :=
  Finset.univ.filter fun P ↦ #P.parts = k

/-- Definitional unfolding of `setPartitionsIcc`. -/
theorem setPartitionsIcc_def (n k : ℕ) :
    setPartitionsIcc n k = Finset.univ.filter fun P ↦ #P.parts = k := by
  unfold setPartitionsIcc; rfl

@[simp, grind =] theorem mem_setPartitionsIcc {n k : ℕ} {P : Finpartition (Finset.Icc 1 n)} :
    P ∈ setPartitionsIcc n k ↔ #P.parts = k := Finset.mem_filter_univ P

/-- The cardinality of $P_{n,k}$ equals the Stirling number of the second kind $S_{n,k}$. -/
@[simp, grind =] theorem card_setPartitionsIcc (n k : ℕ) :
    #(setPartitionsIcc n k) = n.stirlingSecond k := by
  rw [setPartitionsIcc_def, Finpartition.card_filter_card_parts_eq, Nat.card_Icc,
    Nat.add_sub_cancel]

section OrderedBlocks
variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- Blocks of `P : Finpartition s` listed in strictly increasing order of minimum element. -/
def orderedBlockList (P : Finpartition s) : List (Finset α) :=
  List.ofFn fun i : Fin #P.parts ↦ (PaperLib.Finpartition.orderedBlocks P i).1

/-- Definitional unfolding of `orderedBlockList`. -/
theorem orderedBlockList_def (P : Finpartition s) :
    orderedBlockList P =
      List.ofFn fun i : Fin #P.parts ↦ (PaperLib.Finpartition.orderedBlocks P i).1 := rfl

@[simp, grind =] theorem length_orderedBlockList (P : Finpartition s) :
    (orderedBlockList P).length = #P.parts := by
  rw [orderedBlockList_def]; exact List.length_ofFn

@[simp, grind =] theorem getElem_orderedBlockList (P : Finpartition s) (i : ℕ)
    (hi : i < (orderedBlockList P).length) :
    (orderedBlockList P)[i] =
      (PaperLib.Finpartition.orderedBlocks P ⟨i, (length_orderedBlockList P) ▸ hi⟩).1 := by
  simp [orderedBlockList_def]

/-- Every entry of `orderedBlockList P` is a block in `P.parts`. -/
theorem orderedBlockList_mem_parts (P : Finpartition s) {i : ℕ}
    (hi : i < (orderedBlockList P).length) : (orderedBlockList P)[i] ∈ P.parts := by
  rw [getElem_orderedBlockList]; exact (PaperLib.Finpartition.orderedBlocks P _).2

@[simp, grind =] theorem mem_orderedBlockList_iff (P : Finpartition s) (B : Finset α) :
    B ∈ orderedBlockList P ↔ B ∈ P.parts := by
  rw [orderedBlockList_def, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (PaperLib.Finpartition.orderedBlocks P i).2,
    fun hB ↦ ⟨(PaperLib.Finpartition.orderedBlocks P).symm ⟨B, hB⟩, by simp⟩⟩

/-- `orderedBlockList P` contains no duplicate blocks. -/
theorem nodup_orderedBlockList (P : Finpartition s) : (orderedBlockList P).Nodup := by
  rw [orderedBlockList_def]
  exact List.nodup_ofFn.mpr
    (Subtype.val_injective.comp (PaperLib.Finpartition.orderedBlocks P).injective)

/-- Blocks in `orderedBlockList P` have strictly increasing minimum elements. -/
theorem strictMono_min_orderedBlockList (P : Finpartition s) {i j : ℕ} (hij : i < j)
    (hj : j < (orderedBlockList P).length) :
    ((orderedBlockList P)[i]'(hij.trans hj)).min'
        (P.nonempty_of_mem_parts (orderedBlockList_mem_parts P (hij.trans hj))) <
      ((orderedBlockList P)[j]'hj).min'
        (P.nonempty_of_mem_parts (orderedBlockList_mem_parts P hj)) := by
  have hi' : i < #P.parts := (length_orderedBlockList P) ▸ hij.trans hj
  have hj' : j < #P.parts := (length_orderedBlockList P) ▸ hj
  simpa only [getElem_orderedBlockList, PaperLib.Finpartition.blockMin_def] using
    PaperLib.Finpartition.strictMono_blockMin_orderedBlocks P
      (Fin.mk_lt_mk.mpr hij : (⟨i, hi'⟩ : Fin _) < ⟨j, hj'⟩)

/-- The 0-based minimum-ordered block index `b : Fin #P.parts` of the block containing `x ∈ s`. -/
def blockIndexOf (P : Finpartition s) {x : α} (hx : x ∈ s) : Fin #P.parts :=
  (PaperLib.Finpartition.orderedBlocks P).symm ⟨P.part x, P.part_mem.mpr hx⟩

/-- Definitional unfolding of `blockIndexOf`. -/
theorem blockIndexOf_def (P : Finpartition s) {x : α} (hx : x ∈ s) :
    blockIndexOf P hx =
      (PaperLib.Finpartition.orderedBlocks P).symm ⟨P.part x, P.part_mem.mpr hx⟩ := rfl

@[simp, grind =] theorem orderedBlocks_blockIndexOf (P : Finpartition s) {x : α} (hx : x ∈ s) :
    PaperLib.Finpartition.orderedBlocks P (blockIndexOf P hx) =
      ⟨P.part x, P.part_mem.mpr hx⟩ := by
  rw [blockIndexOf_def]; exact (PaperLib.Finpartition.orderedBlocks P).apply_symm_apply _

/-- Every `x ∈ s` belongs to `(PaperLib.Finpartition.orderedBlocks P (blockIndexOf P hx)).1`. -/
theorem mem_orderedBlocks_blockIndexOf (P : Finpartition s) {x : α} (hx : x ∈ s) :
    x ∈ (PaperLib.Finpartition.orderedBlocks P (blockIndexOf P hx)).1 := by
  rw [orderedBlocks_blockIndexOf]; exact P.mem_part hx

/-- Every `x ∈ s` belongs to `(orderedBlockList P)[blockIndexOf P hx]`. -/
theorem mem_orderedBlockList_blockIndexOf (P : Finpartition s) {x : α} (hx : x ∈ s) :
    x ∈ (orderedBlockList P)[(blockIndexOf P hx).val]'(by
      rw [length_orderedBlockList]; exact (blockIndexOf P hx).isLt) := by
  rw [getElem_orderedBlockList]; exact mem_orderedBlocks_blockIndexOf P hx

@[simp] theorem blockIndexOf_eq_iff (P : Finpartition s) {x : α} (hx : x ∈ s)
    (b : Fin #P.parts) :
    blockIndexOf P hx = b ↔ x ∈ (PaperLib.Finpartition.orderedBlocks P b).1 := by
  rw [blockIndexOf_def, Equiv.symm_apply_eq, Subtype.ext_iff]
  exact ⟨fun h ↦ h ▸ P.mem_part hx,
    fun h ↦ P.part_eq_of_mem (PaperLib.Finpartition.orderedBlocks P b).2 h⟩

/-- Elements `x, y ∈ s` have equal `blockIndexOf` iff they lie in the same block of `P`. -/
theorem blockIndexOf_eq_blockIndexOf_iff (P : Finpartition s) {x y : α} (hx : x ∈ s)
    (hy : y ∈ s) : blockIndexOf P hx = blockIndexOf P hy ↔ P.part x = P.part y := by
  rw [blockIndexOf_def, blockIndexOf_def, Equiv.apply_eq_iff_eq, Subtype.ext_iff]

/-- Comparing block indices is equivalent to comparing the minima of the blocks of `x` and `y`. -/
theorem blockIndexOf_lt_blockIndexOf_iff (P : Finpartition s) {x y : α} (hx : x ∈ s)
    (hy : y ∈ s) : blockIndexOf P hx < blockIndexOf P hy ↔
      PaperLib.Finpartition.blockMin P (P.part_mem.mpr hx) <
        PaperLib.Finpartition.blockMin P (P.part_mem.mpr hy) := by
  rw [← (PaperLib.Finpartition.strictMono_blockMin_orderedBlocks P).lt_iff_lt]
  have hx' : PaperLib.Finpartition.blockMin P
      (PaperLib.Finpartition.orderedBlocks P (blockIndexOf P hx)).2 =
      PaperLib.Finpartition.blockMin P (P.part_mem.mpr hx) := by
    simp only [PaperLib.Finpartition.blockMin_def, orderedBlocks_blockIndexOf]
  have hy' : PaperLib.Finpartition.blockMin P
      (PaperLib.Finpartition.orderedBlocks P (blockIndexOf P hy)).2 =
      PaperLib.Finpartition.blockMin P (P.part_mem.mpr hy) := by
    simp only [PaperLib.Finpartition.blockMin_def, orderedBlocks_blockIndexOf]
  rw [hx', hy']

@[simp] theorem blockIndexOf_blockMin_orderedBlocks (P : Finpartition s) (b : Fin #P.parts) :
    blockIndexOf P (P.le (PaperLib.Finpartition.orderedBlocks P b).2
      (PaperLib.Finpartition.blockMin_mem P (PaperLib.Finpartition.orderedBlocks P b).2)) = b :=
  (blockIndexOf_eq_iff P _ b).mpr
    (PaperLib.Finpartition.blockMin_mem P (PaperLib.Finpartition.orderedBlocks P b).2)

end OrderedBlocks

private lemma succ_val_mem_Icc {n : ℕ} (i : Fin n) : i.val + 1 ∈ Finset.Icc 1 n :=
  Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le i.val), Nat.succ_le_of_lt i.isLt⟩

/-- The 0-based canonical sequential word `Fin n → Fin #P.parts` of
`P : Finpartition (Finset.Icc 1 n)`. -/
def canonicalWord {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) : Fin n → Fin #P.parts :=
  fun i ↦ blockIndexOf P (x := i.val + 1)
    (Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le i.val), Nat.succ_le_of_lt i.isLt⟩)

/-- Definitional unfolding of `canonicalWord`. -/
theorem canonicalWord_def {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    canonicalWord P = fun i ↦ blockIndexOf P (x := i.val + 1)
      (Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le i.val), Nat.succ_le_of_lt i.isLt⟩) := rfl

@[simp, grind =] theorem canonicalWord_apply {n : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (i : Fin n) : canonicalWord P i = blockIndexOf P (x := i.val + 1)
      (Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le i.val), Nat.succ_le_of_lt i.isLt⟩) := rfl

/-- Casted 0-based canonical sequential word `Fin n → Fin k` of `P` when `#P.parts = k`. -/
def canonicalWordOfCard {n k : ℕ} (P : Finpartition (Finset.Icc 1 n)) (h : #P.parts = k) :
    Fin n → Fin k := fun i ↦ (canonicalWord P i).cast h

/-- Definitional unfolding of `canonicalWordOfCard`. -/
theorem canonicalWordOfCard_def {n k : ℕ} (P : Finpartition (Finset.Icc 1 n)) (h : #P.parts = k) :
    canonicalWordOfCard P h = fun i ↦ (canonicalWord P i).cast h := rfl

@[simp, grind =] theorem canonicalWordOfCard_apply {n k : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (h : #P.parts = k) (i : Fin n) : canonicalWordOfCard P h i = (canonicalWord P i).cast h := rfl

@[simp, grind =] theorem val_canonicalWordOfCard {n k : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (h : #P.parts = k) (i : Fin n) :
    (canonicalWordOfCard P h i).val = (canonicalWord P i).val := by
  rw [canonicalWordOfCard_apply, Fin.val_cast]

/-- The 1-based canonical sequential list $\pi_1 \pi_2 \cdots \pi_n$ of `P`. -/
def canonicalList {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) : List ℕ :=
  List.ofFn fun i : Fin n ↦ (canonicalWord P i).val + 1

/-- Definitional unfolding of `canonicalList`. -/
theorem canonicalList_def {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    canonicalList P = List.ofFn fun i : Fin n ↦ (canonicalWord P i).val + 1 := rfl

@[simp, grind =] theorem length_canonicalList {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    (canonicalList P).length = n := by
  rw [canonicalList_def]; exact List.length_ofFn

@[simp, grind =] theorem getElem_canonicalList {n : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (i : ℕ) (hi : i < (canonicalList P).length) :
    (canonicalList P)[i] =
      (canonicalWord P ⟨i, (length_canonicalList P) ▸ hi⟩).val + 1 := by
  simp [canonicalList_def]

/-! ### 2. Restricted growth words and first occurrences -/

/-- A word `w : Fin n → Fin k` is a *restricted growth function* (RGF) if `w` is surjective and
every letter strictly smaller than `w i` occurs strictly to the left of `i`. -/
def IsRestrictedGrowth {n k : ℕ} (w : Fin n → Fin k) : Prop :=
  Function.Surjective w ∧ ∀ (i : Fin n) (a : Fin k), a < w i → ∃ j : Fin n, j < i ∧ w j = a

/-- Definitional unfolding of `IsRestrictedGrowth`. -/
theorem isRestrictedGrowth_def {n k : ℕ} (w : Fin n → Fin k) : IsRestrictedGrowth w =
    (Function.Surjective w ∧
      ∀ (i : Fin n) (a : Fin k), a < w i → ∃ j : Fin n, j < i ∧ w j = a) := rfl

/-- Characterization of `IsRestrictedGrowth` as a logical conjunction. -/
theorem isRestrictedGrowth_iff {n k : ℕ} {w : Fin n → Fin k} : IsRestrictedGrowth w ↔
    Function.Surjective w ∧ ∀ (i : Fin n) (a : Fin k), a < w i → ∃ j : Fin n, j < i ∧ w j = a :=
  Iff.rfl

/-- Decidability of `IsRestrictedGrowth` on `Fin n → Fin k`. -/
instance instDecidableIsRestrictedGrowth {n k : ℕ} (w : Fin n → Fin k) :
    Decidable (IsRestrictedGrowth w) := decidable_of_iff _ isRestrictedGrowth_iff.symm

/-- The finite set of all restricted growth functions `Fin n → Fin k`. -/
def rgfFinset (n k : ℕ) : Finset (Fin n → Fin k) := Finset.univ.filter IsRestrictedGrowth

/-- Definitional unfolding of `rgfFinset`. -/
theorem rgfFinset_def (n k : ℕ) : rgfFinset n k = Finset.univ.filter IsRestrictedGrowth := rfl

@[simp, grind =] theorem mem_rgfFinset {n k : ℕ} {w : Fin n → Fin k} :
    w ∈ rgfFinset n k ↔ IsRestrictedGrowth w := by
  rw [rgfFinset_def]; exact Finset.mem_filter_univ w

/-- Order-preserving map sending each letter `a : Fin k` to its first occurrence in an RGF `w`. -/
def firstOcc {n k : ℕ} {w : Fin n → Fin k} (hw : IsRestrictedGrowth w) : Fin k →o Fin n where
  toFun a := (Finset.univ.filter fun i : Fin n ↦ w i = a).min'
    (let ⟨i, hi⟩ := hw.1 a; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  monotone' a b hab := by
    rcases hab.eq_or_lt with rfl | hlt; · exact le_rfl
    set sb := Finset.univ.filter fun i : Fin n ↦ w i = b
    have hb_ne : sb.Nonempty :=
      let ⟨i, hi⟩ := hw.1 b; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hb_eq : w (sb.min' hb_ne) = b := (Finset.mem_filter.mp (sb.min'_mem hb_ne)).2
    obtain ⟨j, hj_lt, hj_eq⟩ := hw.2 (sb.min' hb_ne) a (by rw [hb_eq]; exact hlt)
    exact (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_eq⟩)).trans hj_lt.le

/-- Evaluating an RGF `w` at `firstOcc hw a` returns `a`. -/
theorem apply_firstOcc {n k : ℕ} {w : Fin n → Fin k}
    (hw : IsRestrictedGrowth w) (a : Fin k) : w (firstOcc hw a) = a := by
  dsimp only [firstOcc, OrderHom.coe_mk]
  generalize_proofs hne
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (hne a))).2

/-- `firstOcc hw a` is less than or equal to every index `i` with `w i = a`. -/
theorem firstOcc_le_of_eq {n k : ℕ} {w : Fin n → Fin k} (hw : IsRestrictedGrowth w) {i : Fin n}
    {a : Fin k} (h : w i = a) : firstOcc hw a ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)

/-- First-occurrence positions of `0, 1, ..., k - 1` in an RGF are strictly increasing. -/
theorem strictMono_firstOcc {n k : ℕ} {w : Fin n → Fin k} (hw : IsRestrictedGrowth w) :
    StrictMono (firstOcc hw) := fun a b hab ↦ by
  obtain ⟨j, hj_lt, hj_eq⟩ := hw.2 (firstOcc hw b) a (by rw [apply_firstOcc hw]; exact hab)
  exact (firstOcc_le_of_eq hw hj_eq).trans_lt hj_lt

/-- Every letter strictly before `firstOcc hw a` in an RGF `w` is strictly less than `a`. -/
theorem lt_of_lt_firstOcc {n k : ℕ} {w : Fin n → Fin k} (hw : IsRestrictedGrowth w) {j : Fin n}
    {a : Fin k} (hj : j < firstOcc hw a) : w j < a :=
  (strictMono_firstOcc hw).lt_iff_lt.mp ((firstOcc_le_of_eq hw rfl).trans_lt hj)

/-- Every letter strictly before `firstOcc hw a` in an RGF `w` is distinct from `a`. -/
theorem ne_of_lt_firstOcc {n k : ℕ} {w : Fin n → Fin k} (hw : IsRestrictedGrowth w) {j : Fin n}
    {a : Fin k} (hj : j < firstOcc hw a) : w j ≠ a := (lt_of_lt_firstOcc hw hj).ne

/-- In an RGF `w : Fin n → Fin k`, the first occurrence of `a` has index at least `a.val`. -/
theorem le_val_firstOcc {n k : ℕ} {w : Fin n → Fin k} (hw : IsRestrictedGrowth w) (a : Fin k) :
    a.val ≤ (firstOcc hw a).val := val_le_of_strictMono_fin (strictMono_firstOcc hw) a

/-- Every nonempty restricted growth word begins with the minimum letter `0`. -/
theorem IsRestrictedGrowth.apply_zero {n k : ℕ} {w : Fin n → Fin k} (hw : IsRestrictedGrowth w)
    (hn : 1 ≤ n) (hk : 1 ≤ k) : w ⟨0, hn⟩ = ⟨0, hk⟩ := by
  by_contra hne
  obtain ⟨j, hj, -⟩ := hw.2 ⟨0, hn⟩ ⟨0, hk⟩
    (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)))
  exact Nat.not_lt_zero j.val hj

/-- Every word in `rgfFinset n k` with `1 ≤ k` has positive length `1 ≤ n`. -/
theorem one_le_length_of_isRestrictedGrowth {n k : ℕ} {w : Fin n → Fin k}
    (hw : IsRestrictedGrowth w) (hk : 1 ≤ k) : 1 ≤ n := by
  obtain ⟨i, _⟩ := hw.1 ⟨0, hk⟩; exact Nat.zero_lt_of_lt i.isLt

/-- Equivalence between `IsRestrictedGrowth` and the stepwise prefix-maximum characterization
$1(1)^*2(2)^*\cdots k(k)^*$ when `1 ≤ n` and `1 ≤ k`. -/
theorem isRestrictedGrowth_iff_step_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (w : Fin n → Fin k) :
    IsRestrictedGrowth w ↔
      Function.Surjective w ∧ w ⟨0, hn⟩ = ⟨0, hk⟩ ∧
      ∀ (i : ℕ) (hi : i + 1 < n),
        (w ⟨i + 1, hi⟩).val ≤
          (Finset.Iic (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n)).sup'
            Finset.nonempty_Iic (fun j ↦ (w j).val) + 1 := by
  refine ⟨fun hw ↦ ⟨hw.1, hw.apply_zero hn hk, fun i hi ↦ ?_⟩,
    fun ⟨hsurj, hw0, hstep⟩ ↦ ⟨hsurj, ?_⟩⟩
  · set M := (Finset.Iic (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n)).sup'
      Finset.nonempty_Iic (fun j ↦ (w j).val)
    by_contra hgt; push Not at hgt
    obtain ⟨j, hj_lt, hj_eq⟩ := hw.2 ⟨i + 1, hi⟩ ⟨M + 1, hgt.trans (w ⟨i + 1, hi⟩).isLt⟩ hgt
    have hle : (w j).val ≤ M := Finset.le_sup' (fun j : Fin n ↦ (w j).val)
      (Finset.mem_Iic.mpr (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hj_lt)))
    have hval : (w j).val = M + 1 := congrArg Fin.val hj_eq; omega
  · suffices ∀ (m : ℕ) (hm : m < n) (a : Fin k),
        a < w ⟨m, hm⟩ → ∃ j : Fin n, j < ⟨m, hm⟩ ∧ w j = a from fun i a ha ↦ this i.val i.isLt a ha
    intro m; refine Nat.strong_induction_on m fun m ih hm a ha ↦ ?_
    cases m with
    | zero =>
      rw [show (⟨0, hm⟩ : Fin n) = ⟨0, hn⟩ from rfl, hw0] at ha
      exact absurd ha (Nat.not_lt_zero a.val)
    | succ m =>
      obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup'
        (s := Finset.Iic (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n)) Finset.nonempty_Iic
        (fun j : Fin n ↦ (w j).val)
      have hj₀_le : j₀.val ≤ m := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj₀_mem)
      have hbound : (w ⟨m + 1, hm⟩).val ≤ (w j₀).val + 1 := by simpa only [hj₀_eq] using hstep m hm
      have ha_le : a.val ≤ (w j₀).val := by have : a.val < (w ⟨m + 1, hm⟩).val := ha; omega
      rcases ha_le.eq_or_lt with heq | hlt
      · exact ⟨j₀, Nat.lt_succ_of_le hj₀_le, Fin.ext heq.symm⟩
      · obtain ⟨j, hj_lt, hj_w⟩ := ih j₀.val (Nat.lt_succ_of_le hj₀_le) j₀.isLt a hlt
        exact ⟨j, hj_lt.trans (Nat.lt_succ_of_le hj₀_le), hj_w⟩

/-! ### 3. Canonical bijection between $P_{n,k}$ and restricted growth words -/

/-- The canonical sequential word `canonicalWord P` of `P : Finpartition (Finset.Icc 1 n)` is an
RGF. -/
theorem isRestrictedGrowth_canonicalWord {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    IsRestrictedGrowth (canonicalWord P) := by
  refine ⟨fun a ↦ ?_, fun i a ha ↦ ?_⟩
  · set y := PaperLib.Finpartition.blockMin P (PaperLib.Finpartition.orderedBlocks P a).2
    have hy_mem : y ∈ Finset.Icc 1 n :=
      P.le (PaperLib.Finpartition.orderedBlocks P a).2
        (PaperLib.Finpartition.blockMin_mem P (PaperLib.Finpartition.orderedBlocks P a).2)
    obtain ⟨hy1, hyn⟩ := Finset.mem_Icc.mp hy_mem
    refine ⟨⟨y - 1, by omega⟩, ?_⟩
    rw [canonicalWord_apply]; convert blockIndexOf_blockMin_orderedBlocks P a using 2; dsimp; omega
  · set y := PaperLib.Finpartition.blockMin P (PaperLib.Finpartition.orderedBlocks P a).2
    have hy_mem : y ∈ Finset.Icc 1 n :=
      P.le (PaperLib.Finpartition.orderedBlocks P a).2
        (PaperLib.Finpartition.blockMin_mem P (PaperLib.Finpartition.orderedBlocks P a).2)
    obtain ⟨hy1, hyn⟩ := Finset.mem_Icc.mp hy_mem
    have ha_eq : a = blockIndexOf P hy_mem := (blockIndexOf_blockMin_orderedBlocks P a).symm
    rw [canonicalWord_apply, ha_eq, blockIndexOf_lt_blockIndexOf_iff] at ha
    have hmy : PaperLib.Finpartition.blockMin P (P.part_mem.mpr hy_mem) = y := by
      rw [PaperLib.Finpartition.blockMin_def P (P.part_mem.mpr hy_mem)]
      have hy_def : y = ((PaperLib.Finpartition.orderedBlocks P a).1).min'
          (P.nonempty_of_mem_parts (PaperLib.Finpartition.orderedBlocks P a).2) :=
        PaperLib.Finpartition.blockMin_def P (PaperLib.Finpartition.orderedBlocks P a).2
      have hcongr : ∀ (A B : Finset ℕ) hA hB, A = B → A.min' hA = B.min' hB :=
        by rintro _ _ _ _ rfl; rfl
      exact (hcongr _ _ _ _ (PaperLib.Finpartition.part_blockMin_orderedBlocks P a)).trans
        hy_def.symm
    have hy_lt : y < i.val + 1 :=
      lt_of_lt_of_le (hmy ▸ ha)
        (PaperLib.Finpartition.blockMin_le P _ (P.mem_part (succ_val_mem_Icc i)))
    refine ⟨⟨y - 1, by omega⟩, by change y - 1 < i.val; omega, ?_⟩
    rw [canonicalWord_apply]; convert blockIndexOf_blockMin_orderedBlocks P a using 2; dsimp; omega

/-- The casted canonical sequential word `canonicalWordOfCard P h` is an RGF. -/
theorem isRestrictedGrowth_canonicalWordOfCard {n k : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (h : #P.parts = k) : IsRestrictedGrowth (canonicalWordOfCard P h) := by
  subst h; exact isRestrictedGrowth_canonicalWord P

/-- The 1-based fiber `{i.val + 1 | w i = b} ⊆ Finset.Icc 1 n` of letter `b : Fin k` in `w`. -/
def rgfFiber {n k : ℕ} (w : Fin n → Fin k) (b : Fin k) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ w i = b).map
    ⟨fun i : Fin n ↦ i.val + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩

/-- Definitional unfolding of `rgfFiber`. -/
theorem rgfFiber_def {n k : ℕ} (w : Fin n → Fin k) (b : Fin k) : rgfFiber w b =
    (Finset.univ.filter fun i : Fin n ↦ w i = b).map
      ⟨fun i : Fin n ↦ i.val + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩ := rfl

private lemma mem_rgfFiber {n k : ℕ} {w : Fin n → Fin k} {b : Fin k} {m : ℕ} :
    m ∈ rgfFiber w b ↔ ∃ i : Fin n, w i = b ∧ i.val + 1 = m := by
  simp only [rgfFiber_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

private lemma succ_val_mem_rgfFiber_iff {n k : ℕ} {w : Fin n → Fin k} {b : Fin k} (i : Fin n) :
    i.val + 1 ∈ rgfFiber w b ↔ w i = b := by
  rw [mem_rgfFiber]
  exact ⟨fun ⟨j, hj, heq⟩ ↦ by obtain rfl : j = i := Fin.ext (Nat.succ.inj heq); exact hj,
    fun h ↦ ⟨i, h, rfl⟩⟩

private lemma rgfFiber_nonempty {n k : ℕ} {w : Fin n → Fin k} (hsurj : Function.Surjective w)
    (b : Fin k) : (rgfFiber w b).Nonempty :=
  let ⟨i, hi⟩ := hsurj b; ⟨i.val + 1, (succ_val_mem_rgfFiber_iff i).mpr hi⟩

private lemma disjoint_rgfFiber {n k : ℕ} {w : Fin n → Fin k} {b₁ b₂ : Fin k} (hne : b₁ ≠ b₂) :
    Disjoint (rgfFiber w b₁) (rgfFiber w b₂) :=
  Finset.disjoint_left.mpr fun _ hm₁ hm₂ ↦ by
    obtain ⟨i₁, rfl, hm⟩ := mem_rgfFiber.mp hm₁
    obtain ⟨i₂, rfl, rfl⟩ := mem_rgfFiber.mp hm₂
    exact hne (congrArg w (Fin.ext (Nat.succ.inj hm)))

private lemma rgfFiber_injective {n k : ℕ} {w : Fin n → Fin k} (hsurj : Function.Surjective w) :
    Function.Injective (rgfFiber w) := fun b₁ b₂ heq ↦ by
  by_contra hne; obtain ⟨m, hm⟩ := rgfFiber_nonempty hsurj b₁
  exact Finset.disjoint_left.mp (disjoint_rgfFiber hne) hm (heq ▸ hm)

/-- Set partition of `Finset.Icc 1 n` into the `k` nonempty fibers of an RGF `w : Fin n → Fin k`. -/
def ofRestrictedGrowth {n k : ℕ} (w : Fin n → Fin k) (hw : IsRestrictedGrowth w) :
    Finpartition (Finset.Icc 1 n) where
  parts := Finset.univ.image (rgfFiber w)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; rintro _ hB₁ _ hB₂ hne
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₁)
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₂)
    exact disjoint_rgfFiber fun hb ↦ hne (congrArg (rgfFiber w) hb)
  sup_parts := by
    ext m; simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_univ, true_and,
      mem_rgfFiber, Finset.mem_Icc]
    exact ⟨fun ⟨_, i, _, hm⟩ ↦ ⟨by omega, by omega⟩,
      fun ⟨hm1, hmn⟩ ↦ ⟨w ⟨m - 1, by omega⟩, ⟨m - 1, by omega⟩, rfl, by dsimp; omega⟩⟩
  bot_notMem := fun hbot ↦ by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hbot
    exact (rgfFiber_nonempty hw.1 b).ne_empty hb

/-- The `parts` field of `ofRestrictedGrowth w hw` equals `Finset.univ.image (rgfFiber w)`. -/
@[simp, grind =] theorem parts_ofRestrictedGrowth {n k : ℕ} (w : Fin n → Fin k)
    (hw : IsRestrictedGrowth w) :
    (ofRestrictedGrowth w hw).parts = Finset.univ.image (rgfFiber w) :=
  rfl

/-- `ofRestrictedGrowth w hw` has `k` blocks. -/
@[grind =] theorem card_parts_ofRestrictedGrowth {n k : ℕ} (w : Fin n → Fin k)
    (hw : IsRestrictedGrowth w) : #(ofRestrictedGrowth w hw).parts = k := by
  rw [parts_ofRestrictedGrowth, Finset.card_image_of_injective _ (rgfFiber_injective hw.1),
    Finset.card_fin]

private lemma part_ofRestrictedGrowth_succ_val {n k : ℕ} (w : Fin n → Fin k)
    (hw : IsRestrictedGrowth w) (i : Fin n) :
    (ofRestrictedGrowth w hw).part (i.val + 1) = rgfFiber w (w i) :=
  (ofRestrictedGrowth w hw).part_eq_of_mem
    (parts_ofRestrictedGrowth w hw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    ((succ_val_mem_rgfFiber_iff i).mpr rfl)

private lemma blockMin_ofRestrictedGrowth_rgfFiber {n k : ℕ} (w : Fin n → Fin k)
    (hw : IsRestrictedGrowth w) (b : Fin k)
    (hB : rgfFiber w b ∈ (ofRestrictedGrowth w hw).parts) :
    PaperLib.Finpartition.blockMin (ofRestrictedGrowth w hw) hB = (firstOcc hw b).val + 1 := by
  refine le_antisymm (PaperLib.Finpartition.blockMin_le (ofRestrictedGrowth w hw) hB
    ((succ_val_mem_rgfFiber_iff _).mpr (apply_firstOcc hw b))) ?_
  obtain ⟨i, hi_eq, hm_eq⟩ :=
    mem_rgfFiber.mp (PaperLib.Finpartition.blockMin_mem (ofRestrictedGrowth w hw) hB)
  have hle : (firstOcc hw b).val ≤ i.val := firstOcc_le_of_eq hw hi_eq
  omega

private lemma strictMono_fin_self_eq_id {k : ℕ} {c : Fin k → Fin k} (hc : StrictMono c)
    (b : Fin k) : c b = b := by
  have hc_rev : StrictMono (fun x : Fin k ↦ (c x.rev).rev) := fun _ _ hlt ↦
    Fin.rev_lt_rev.mpr (hc (Fin.rev_lt_rev.mpr hlt))
  have h1 := val_le_of_strictMono_fin hc b; have h2 := val_le_of_strictMono_fin hc_rev b.rev
  simp only [Fin.rev_rev, Fin.val_rev] at h2
  have hb := b.isLt; have hcb := (c b).isLt; exact Fin.ext (by omega)

/-- Unconditional canonical sequential bijection between $k$-block set partitions of
`[n] = Finset.Icc 1 n` and restricted growth functions `Fin n → Fin k`, valid for all `n, k : ℕ`. -/
def canonicalSeqEquiv (n k : ℕ) :
    {P : Finpartition (Finset.Icc 1 n) // #P.parts = k} ≃
      {w : Fin n → Fin k // IsRestrictedGrowth w} where
  toFun := fun ⟨P, h⟩ ↦ ⟨canonicalWordOfCard P h, isRestrictedGrowth_canonicalWordOfCard P h⟩
  invFun := fun ⟨w, hw⟩ ↦ ⟨ofRestrictedGrowth w hw, card_parts_ofRestrictedGrowth w hw⟩
  left_inv := fun ⟨P, h⟩ ↦ by
    apply Subtype.ext; refine Finpartition.ext_of_part fun m hm ↦ ?_
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    let i : Fin n := ⟨m - 1, by omega⟩
    have hi_eq : i.val + 1 = m := by dsimp [i]; omega
    rw [← hi_eq, part_ofRestrictedGrowth_succ_val]; ext x; rw [mem_rgfFiber]
    refine ⟨fun ⟨j, hj, hxj⟩ ↦ ?_, fun hx ↦ ?_⟩
    · subst hxj
      rw [← (blockIndexOf_eq_blockIndexOf_iff P _ _).mp (Fin.cast_injective h hj)]
      exact P.mem_part (succ_val_mem_Icc j)
    · obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp (P.part_subset (i.val + 1) hx)
      let j : Fin n := ⟨x - 1, by omega⟩
      have hj_eq : j.val + 1 = x := by dsimp [j]; omega
      refine ⟨j, ?_, hj_eq⟩
      simp only [canonicalWordOfCard_apply, canonicalWord_apply, Fin.cast_inj,
        blockIndexOf_eq_blockIndexOf_iff]
      rw [hj_eq]; exact P.part_eq_of_mem (P.part_mem.mpr (succ_val_mem_Icc i)) hx
  right_inv := fun ⟨w, hw⟩ ↦ by
    apply Subtype.ext
    set P := ofRestrictedGrowth w hw; set hc := card_parts_ofRestrictedGrowth w hw
    let c : Fin k → Fin k := fun b ↦ canonicalWordOfCard P hc (firstOcc hw b)
    have hmin : ∀ b : Fin k,
        PaperLib.Finpartition.blockMin P (P.part_mem.mpr (succ_val_mem_Icc (firstOcc hw b))) =
          (firstOcc hw b).val + 1 := fun b ↦ by
      have hp : P.part ((firstOcc hw b).val + 1) = rgfFiber w b := by
        rw [part_ofRestrictedGrowth_succ_val, apply_firstOcc hw]
      have hB : rgfFiber w b ∈ P.parts := hp ▸ P.part_mem.mpr (succ_val_mem_Icc _)
      simpa only [PaperLib.Finpartition.blockMin_def, hp] using
        blockMin_ofRestrictedGrowth_rgfFiber w hw b hB
    have hc_mono : StrictMono c := fun b₁ b₂ hlt ↦ by
      simp only [c, canonicalWordOfCard_apply, canonicalWord_apply, Fin.cast_lt_cast,
        blockIndexOf_lt_blockIndexOf_iff, hmin]
      exact Nat.succ_lt_succ (strictMono_firstOcc hw hlt)
    funext i
    have hsame : canonicalWordOfCard P hc i = c (w i) := by
      simp only [c, canonicalWordOfCard_apply, canonicalWord_apply, Fin.cast_inj,
        blockIndexOf_eq_blockIndexOf_iff]
      rw [part_ofRestrictedGrowth_succ_val, part_ofRestrictedGrowth_succ_val, apply_firstOcc hw]
    exact hsame.trans (strictMono_fin_self_eq_id hc_mono (w i))

@[simp, grind =] theorem canonicalSeqEquiv_apply {n k : ℕ}
    (x : {P : Finpartition (Finset.Icc 1 n) // #P.parts = k}) :
    (canonicalSeqEquiv n k x).1 = canonicalWordOfCard x.1 x.2 := rfl

@[simp, grind =] theorem canonicalSeqEquiv_symm_apply {n k : ℕ}
    (y : {w : Fin n → Fin k // IsRestrictedGrowth w}) :
    ((canonicalSeqEquiv n k).symm y).1 = ofRestrictedGrowth y.1 y.2 := rfl

@[grind =] theorem canonicalWordOfCard_canonicalSeqEquiv_symm {n k : ℕ}
    (y : {w : Fin n → Fin k // IsRestrictedGrowth w}) :
    canonicalWordOfCard ((canonicalSeqEquiv n k).symm y).1 ((canonicalSeqEquiv n k).symm y).2 =
      y.1 := congrArg Subtype.val ((canonicalSeqEquiv n k).apply_symm_apply y)

/-- Transporting a sum over `setPartitionsIcc n k` to `rgfFinset n k`. -/
theorem sum_setPartitionsIcc_eq_sum_rgfFinset {M : Type*} [AddCommMonoid M] (n k : ℕ)
    (g : Finpartition (Finset.Icc 1 n) → M) (f : (Fin n → Fin k) → M)
    (hgf : ∀ (P : Finpartition (Finset.Icc 1 n)) (h : #P.parts = k),
      g P = f (canonicalWordOfCard P h)) :
    ∑ P ∈ setPartitionsIcc n k, g P = ∑ w ∈ rgfFinset n k, f w := by
  refine Finset.sum_bij (fun P hP ↦ canonicalWordOfCard P (mem_setPartitionsIcc.mp hP))
    (fun P _ ↦ mem_rgfFinset.mpr (isRestrictedGrowth_canonicalWordOfCard P _))
    (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun w hw ↦ ?_)
    (fun P hP ↦ hgf P (mem_setPartitionsIcc.mp hP))
  · have hEq : canonicalSeqEquiv n k ⟨P₁, mem_setPartitionsIcc.mp hP₁⟩ =
        canonicalSeqEquiv n k ⟨P₂, mem_setPartitionsIcc.mp hP₂⟩ := Subtype.ext heq
    exact congrArg Subtype.val ((canonicalSeqEquiv n k).injective hEq)
  · set y : {w : Fin n → Fin k // IsRestrictedGrowth w} := ⟨w, mem_rgfFinset.mp hw⟩
    exact ⟨((canonicalSeqEquiv n k).symm y).1,
      mem_setPartitionsIcc.mpr ((canonicalSeqEquiv n k).symm y).2,
      canonicalWordOfCard_canonicalSeqEquiv_symm y⟩

/-- The number of RGFs `Fin n → Fin k` equals the Stirling number of the second kind $S_{n,k}$. -/
@[simp, grind =] theorem card_rgfFinset (n k : ℕ) : #(rgfFinset n k) = n.stirlingSecond k := by
  rw [← card_setPartitionsIcc n k]
  simpa using (sum_setPartitionsIcc_eq_sum_rgfFinset n k
    (fun _ ↦ (1 : ℕ)) (fun _ ↦ 1) (fun _ _ ↦ rfl)).symm

end Papers.arxiv_2401_01687
