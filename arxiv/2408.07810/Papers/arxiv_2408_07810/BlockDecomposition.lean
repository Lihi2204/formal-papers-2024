module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Maximal Contiguous Block and Gap Decompositions on `Fin n`

Formalizes the block and gap decompositions of subsets of `Fin n` from Section 2.1 of Ethan
Partida, *Shifted and threshold matroids* (`arXiv:2408.07810v2`, Definition `\label{defn:blocks}`),
under standard Lean axioms: contiguous subsets (`IsContiguousFinset`), maximal blocks
(`IsMaximalBlockOf`), left-to-right block and gap lists (`blocks`, `gaps`), uniqueness
(`eq_blocks_iff`), and block-suffix subsets (`blockSuffix`).

## Main declarations

- `Papers.arxiv_2408_07810.IsContiguousFinset`
- `Papers.arxiv_2408_07810.IsMaximalBlockOf`
- `Papers.arxiv_2408_07810.blocks`, `Papers.arxiv_2408_07810.gaps`
- `Papers.arxiv_2408_07810.mem_blocks_iff_isMaximalBlockOf`
- `Papers.arxiv_2408_07810.eq_blocks_of_forall_lt`, `Papers.arxiv_2408_07810.eq_blocks_iff`
- `Papers.arxiv_2408_07810.blockSuffix`, `Papers.arxiv_2408_07810.blockSuffix_eq_filter_ge_min'`

## Source correspondence

- `submission.tex` (`arXiv:2408.07810v2`, Section 2.1, L292–299):
  `\label{defn:blocks}`.
-/

public section

namespace Papers.arxiv_2408_07810

/-- A subset `B ⊆ Fin n` is **contiguous** if it is nonempty and order-convex. -/
def IsContiguousFinset {n : ℕ} (B : Finset (Fin n)) : Prop :=
  B.Nonempty ∧ ∀ ⦃x y z : Fin n⦄, x ∈ B → z ∈ B → x ≤ y → y ≤ z → y ∈ B

/-- Unfolded equality definition of `IsContiguousFinset`. -/
theorem isContiguousFinset_def {n : ℕ} (B : Finset (Fin n)) :
    IsContiguousFinset B =
      (B.Nonempty ∧ ∀ ⦃x y z : Fin n⦄, x ∈ B → z ∈ B → x ≤ y → y ≤ z → y ∈ B) := by rfl

/-- Equivalence characterization of `IsContiguousFinset`. -/
@[simp] theorem isContiguousFinset_iff {n : ℕ} {B : Finset (Fin n)} :
    IsContiguousFinset B ↔
      B.Nonempty ∧ ∀ ⦃x y z : Fin n⦄, x ∈ B → z ∈ B → x ≤ y → y ≤ z → y ∈ B := Iff.rfl

/-- Contiguous sets are nonempty. -/
theorem IsContiguousFinset.nonempty {n : ℕ} {B : Finset (Fin n)} (hB : IsContiguousFinset B) :
    B.Nonempty := hB.1

/-- Every contiguous `Finset (Fin n)` equals the closed interval `[B.min', B.max']`. -/
theorem IsContiguousFinset.eq_Icc_min'_max' {n : ℕ} {B : Finset (Fin n)}
    (hB : IsContiguousFinset B) (hne : B.Nonempty := hB.nonempty) :
    B = Finset.Icc (B.min' hne) (B.max' hne) := by
  ext y; simp only [Finset.mem_Icc]
  exact ⟨fun hy ↦ ⟨Finset.min'_le B y hy, Finset.le_max' B y hy⟩,
    fun ⟨h1, h2⟩ ↦ hB.2 (Finset.min'_mem B hne) (Finset.max'_mem B hne) h1 h2⟩

/-- Closed intervals `Finset.Icc a b` (`a ≤ b`) are contiguous. -/
theorem isContiguousFinset_Icc {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    IsContiguousFinset (Finset.Icc a b) :=
  ⟨⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩, fun _ _ _ hx hz hxy hyz ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1.trans hxy, hyz.trans (Finset.mem_Icc.mp hz).2⟩⟩

/-- A `Finset (Fin n)` is contiguous iff it is a nonempty closed interval `Finset.Icc a b`. -/
theorem isContiguousFinset_iff_exists_Icc {n : ℕ} {B : Finset (Fin n)} :
    IsContiguousFinset B ↔ ∃ a b : Fin n, a ≤ b ∧ B = Finset.Icc a b :=
  ⟨fun hB ↦ ⟨B.min' hB.nonempty, B.max' hB.nonempty,
    Finset.min'_le B _ (Finset.max'_mem B hB.nonempty), hB.eq_Icc_min'_max'⟩,
    fun ⟨_, _, hab, hEq⟩ ↦ hEq ▸ isContiguousFinset_Icc hab⟩

/-- Cardinality formula for a contiguous `Finset (Fin n)`. -/
theorem IsContiguousFinset.card_eq {n : ℕ} {B : Finset (Fin n)} (hB : IsContiguousFinset B)
    (hne : B.Nonempty := hB.nonempty) : B.card = (B.max' hne).val + 1 - (B.min' hne).val :=
  (congrArg Finset.card (hB.eq_Icc_min'_max' hne)).trans (Fin.card_Icc _ _)

/-- `B` is an **inclusion-maximal contiguous subset** (maximal block) of `T`. -/
def IsMaximalBlockOf {n : ℕ} (T B : Finset (Fin n)) : Prop :=
  B ⊆ T ∧ IsContiguousFinset B ∧
    ∀ ⦃B' : Finset (Fin n)⦄, B ⊆ B' → B' ⊆ T → IsContiguousFinset B' → B' = B

/-- Unfolded equality definition of `IsMaximalBlockOf`. -/
theorem isMaximalBlockOf_def {n : ℕ} (T B : Finset (Fin n)) :
    IsMaximalBlockOf T B = (B ⊆ T ∧ IsContiguousFinset B ∧
      ∀ ⦃B' : Finset (Fin n)⦄, B ⊆ B' → B' ⊆ T → IsContiguousFinset B' → B' = B) := by rfl

/-- Equivalence characterization of `IsMaximalBlockOf`. -/
@[simp] theorem isMaximalBlockOf_iff {n : ℕ} {T B : Finset (Fin n)} :
    IsMaximalBlockOf T B ↔ B ⊆ T ∧ IsContiguousFinset B ∧
      ∀ ⦃B' : Finset (Fin n)⦄, B ⊆ B' → B' ⊆ T → IsContiguousFinset B' → B' = B := Iff.rfl

/-- Computable left-to-right list of inclusion-maximal contiguous subsets (**blocks**) of `T`. -/
def blocks {n : ℕ} (T : Finset (Fin n)) : List (Finset (Fin n)) :=
  ((List.finRange n).filter fun a ↦ decide (a ∈ T ∧ ∀ p : Fin n, p.val + 1 = a.val → p ∉ T)).map
    fun a ↦ Finset.univ.filter fun x : Fin n ↦ a ≤ x ∧ Finset.Icc a x ⊆ T

/-- Unfolded definition of `blocks`. -/
theorem blocks_def {n : ℕ} (T : Finset (Fin n)) :
    blocks T = ((List.finRange n).filter
        fun a ↦ decide (a ∈ T ∧ ∀ p : Fin n, p.val + 1 = a.val → p ∉ T)).map
      fun a ↦ Finset.univ.filter fun x : Fin n ↦ a ≤ x ∧ Finset.Icc a x ⊆ T := by rfl

/-- Computable left-to-right list of **gaps** of `T`, defined as `blocks (Finset.univ \ T)`. -/
def gaps {n : ℕ} (T : Finset (Fin n)) : List (Finset (Fin n)) := blocks (Finset.univ \ T)

/-- Unfolded definition of `gaps`. -/
theorem gaps_def {n : ℕ} (T : Finset (Fin n)) : gaps T = blocks (Finset.univ \ T) := by rfl

/-- Simplification lemma rewriting `gaps T` to `blocks (Finset.univ \ T)`. -/
@[simp] theorem gaps_eq_blocks_sdiff {n : ℕ} (T : Finset (Fin n)) :
    gaps T = blocks (Finset.univ \ T) := by rfl

private abbrev isBlockStart {n : ℕ} (T : Finset (Fin n)) (a : Fin n) : Prop :=
  a ∈ T ∧ ∀ p : Fin n, p.val + 1 = a.val → p ∉ T
private abbrev blockFrom {n : ℕ} (T : Finset (Fin n)) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ a ≤ x ∧ Finset.Icc a x ⊆ T
private abbrev blockStarts {n : ℕ} (T : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun a ↦ decide (isBlockStart T a)
private theorem blocks_eq_map_blockStarts {n : ℕ} (T : Finset (Fin n)) :
    blocks T = (blockStarts T).map (blockFrom T) := by rfl
private theorem mem_blockStarts_iff {n : ℕ} {T : Finset (Fin n)} {a : Fin n} :
    a ∈ blockStarts T ↔ isBlockStart T a := by simp [blockStarts]
private theorem pairwise_lt_blockStarts {n : ℕ} (T : Finset (Fin n)) :
    (blockStarts T).Pairwise (· < ·) :=
  List.Pairwise.filter _ <| List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by simpa using hij
private theorem self_mem_blockFrom {n : ℕ} {T : Finset (Fin n)} {a : Fin n} (ha : a ∈ T) :
    a ∈ blockFrom T a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by simp [ha]⟩
private theorem blockFrom_subset {n : ℕ} (T : Finset (Fin n)) (a : Fin n) :
    blockFrom T a ⊆ T := fun _ hx ↦
  (Finset.mem_filter.mp hx).2.2 (Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hx).2.1, le_rfl⟩)
private theorem isContiguousFinset_blockFrom {n : ℕ} {T : Finset (Fin n)} {a : Fin n}
    (ha : a ∈ T) : IsContiguousFinset (blockFrom T a) :=
  ⟨⟨a, self_mem_blockFrom ha⟩, fun _ _ _ hx hz hxy hyz ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1.trans hxy, fun _ hw ↦
      (Finset.mem_filter.mp hz).2.2
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hw).1, (Finset.mem_Icc.mp hw).2.trans hyz⟩)⟩⟩
private theorem min'_blockFrom {n : ℕ} {T : Finset (Fin n)} {a : Fin n} (ha : a ∈ T)
    (hne : (blockFrom T a).Nonempty) : (blockFrom T a).min' hne = a :=
  le_antisymm (Finset.min'_le _ a (self_mem_blockFrom ha))
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1
private theorem isMaximalBlockOf_blockFrom {n : ℕ} {T : Finset (Fin n)} {a : Fin n}
    (ha : isBlockStart T a) : IsMaximalBlockOf T (blockFrom T a) := by
  refine ⟨blockFrom_subset T a, isContiguousFinset_blockFrom ha.1, fun B' hsub hB'T hB' ↦
    Finset.Subset.antisymm (fun y hy ↦ ?_) hsub⟩
  have haB' : a ∈ B' := hsub (self_mem_blockFrom ha.1)
  have hay : a ≤ y := by
    by_contra hlt; push Not at hlt
    let p : Fin n := ⟨a.val - 1, by have := a.isLt; omega⟩
    exact ha.2 p (by have := Fin.lt_def.mp hlt; dsimp [p]; omega) (hB'T (hB'.2 hy haB'
      (Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; dsimp [p]; omega))
      (Fin.le_def.mpr (Nat.sub_le a.val 1))))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay, fun _ hw ↦
    hB'T (hB'.2 haB' hy (Finset.mem_Icc.mp hw).1 (Finset.mem_Icc.mp hw).2)⟩
private theorem eq_blockFrom_of_isMaximalBlockOf {n : ℕ} {T B : Finset (Fin n)}
    (hB : IsMaximalBlockOf T B) :
    isBlockStart T (B.min' hB.2.1.nonempty) ∧ B = blockFrom T (B.min' hB.2.1.nonempty) := by
  let a := B.min' hB.2.1.nonempty
  have haB := Finset.min'_mem B hB.2.1.nonempty; have haT := hB.1 haB
  have hsub : B ⊆ blockFrom T a := fun _ hy ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.min'_le B _ hy, fun _ hw ↦
      hB.1 (hB.2.1.2 haB hy (Finset.mem_Icc.mp hw).1 (Finset.mem_Icc.mp hw).2)⟩
  refine ⟨⟨haT, fun p hp hpT ↦ ?_⟩,
    (hB.2.2 hsub (blockFrom_subset T a) (isContiguousFinset_blockFrom haT)).symm⟩
  let b := B.max' hB.2.1.nonempty
  have hab := Fin.le_def.mp (Finset.min'_le B b (Finset.max'_mem B hB.2.1.nonempty))
  have hins : insert p B = Finset.Icc p b := by
    rw [hB.2.1.eq_Icc_min'_max']; ext x
    simp only [Finset.mem_insert, Finset.mem_Icc, Fin.ext_iff, Fin.le_def]; omega
  have heq' := hB.2.2 (Finset.subset_insert p B) (Finset.insert_subset hpT hB.1)
    (hins ▸ isContiguousFinset_Icc (Fin.le_def.mpr (by omega)))
  have := Fin.le_def.mp (Finset.min'_le B p (heq' ▸ Finset.mem_insert_self p B)); omega

/-- Membership in `blocks T` coincides with `IsMaximalBlockOf T`. -/
theorem mem_blocks_iff_isMaximalBlockOf {n : ℕ} {T B : Finset (Fin n)} :
    B ∈ blocks T ↔ IsMaximalBlockOf T B := by
  rw [blocks_eq_map_blockStarts, List.mem_map]
  refine ⟨fun ⟨_, ha, hEq⟩ ↦ hEq ▸ isMaximalBlockOf_blockFrom (mem_blockStarts_iff.mp ha),
    fun hB ↦ let ⟨ha, hEq⟩ := eq_blockFrom_of_isMaximalBlockOf hB
      ⟨_, mem_blockStarts_iff.mpr ha, hEq.symm⟩⟩

/-- Any block in `blocks T` is an inclusion-maximal contiguous subset of `T`. -/
theorem isMaximalBlockOf_of_mem_blocks {n : ℕ} {T B : Finset (Fin n)} (hB : B ∈ blocks T) :
    IsMaximalBlockOf T B := mem_blocks_iff_isMaximalBlockOf.mp hB

/-- Any block in `blocks T` is contiguous. -/
theorem isContiguousFinset_of_mem_blocks {n : ℕ} {T B : Finset (Fin n)} (hB : B ∈ blocks T) :
    IsContiguousFinset B := (isMaximalBlockOf_of_mem_blocks hB).2.1

/-- Any block in `blocks T` is nonempty. -/
theorem nonempty_of_mem_blocks {n : ℕ} {T B : Finset (Fin n)} (hB : B ∈ blocks T) :
    B.Nonempty := (isContiguousFinset_of_mem_blocks hB).nonempty

/-- The `r`-th block of `blocks T` is contiguous. -/
theorem getElem_blocks_isContiguousFinset {n : ℕ} {T : Finset (Fin n)} (r : ℕ)
    (hr : r < (blocks T).length) : IsContiguousFinset ((blocks T)[r]) :=
  isContiguousFinset_of_mem_blocks (List.getElem_mem hr)

/-- The `r`-th block of `blocks T` is nonempty. -/
theorem getElem_blocks_nonempty {n : ℕ} {T : Finset (Fin n)} (r : ℕ)
    (hr : r < (blocks T).length) : ((blocks T)[r]).Nonempty :=
  (getElem_blocks_isContiguousFinset r hr).nonempty

/-- Any block in `blocks T` is a subset of `T`. -/
theorem subset_of_mem_blocks {n : ℕ} {T B : Finset (Fin n)} (hB : B ∈ blocks T) : B ⊆ T :=
  (isMaximalBlockOf_of_mem_blocks hB).1

/-- The `r`-th block of `blocks T` is a subset of `T`. -/
theorem getElem_blocks_subset {n : ℕ} {T : Finset (Fin n)} (r : ℕ)
    (hr : r < (blocks T).length) : (blocks T)[r] ⊆ T :=
  subset_of_mem_blocks (List.getElem_mem hr)

/-- Interval representation of any block in `blocks T`. -/
theorem eq_Icc_min'_max'_of_mem_blocks {n : ℕ} {T B : Finset (Fin n)} (hB : B ∈ blocks T)
    (hne : B.Nonempty := nonempty_of_mem_blocks hB) :
    B = Finset.Icc (B.min' hne) (B.max' hne) :=
  (isContiguousFinset_of_mem_blocks hB).eq_Icc_min'_max' hne

private theorem getElem_blocks_min'_eq {n : ℕ} {T : Finset (Fin n)} (r : ℕ)
    (hr : r < (blocks T).length) (hne : ((blocks T)[r]).Nonempty) :
    ((blocks T)[r]).min' hne =
      (blockStarts T)[r]'(by simpa [blocks_eq_map_blockStarts] using hr) := by
  have hr' : r < (blockStarts T).length := by simpa [blocks_eq_map_blockStarts] using hr
  have heq : (blocks T)[r] = blockFrom T ((blockStarts T)[r]'hr') := by
    simp [blocks_eq_map_blockStarts]
  exact (show ((blocks T)[r]).min' hne = (blockFrom T ((blockStarts T)[r]'hr')).min' (heq ▸ hne)
    by congr 1).trans (min'_blockFrom (mem_blockStarts_iff.mp (List.getElem_mem hr')).1 _)

/-- Elements in earlier blocks of `T` lie strictly below elements of later blocks by at least
`2`. -/
theorem val_add_one_lt_of_lt_blocks {n : ℕ} {T : Finset (Fin n)} {i j : ℕ} (hij : i < j)
    (hj : j < (blocks T).length) {x y : Fin n} (hx : x ∈ (blocks T)[i])
    (hy : y ∈ (blocks T)[j]) : x.val + 1 < y.val := by
  have hi' : i < (blockStarts T).length := by simpa [blocks_eq_map_blockStarts] using hij.trans hj
  have hj' : j < (blockStarts T).length := by simpa [blocks_eq_map_blockStarts] using hj
  let ai := (blockStarts T)[i]'hi'; let aj := (blockStarts T)[j]'hj'
  have haij := List.pairwise_iff_getElem.mp (pairwise_lt_blockStarts T) i j hi' hj' hij
  have hx' := (Finset.mem_filter.mp (show x ∈ blockFrom T ai by
    simpa [blocks_eq_map_blockStarts, ai] using hx)).2
  have hy' := (Finset.mem_filter.mp (show y ∈ blockFrom T aj by
    simpa [blocks_eq_map_blockStarts, aj] using hy)).2.1
  have hxaj : x.val + 1 < aj.val := by
    by_contra hge; push Not at hge
    let p : Fin n := ⟨aj.val - 1, by have := aj.isLt; omega⟩
    exact (mem_blockStarts_iff.mp (List.getElem_mem hj')).2 p
      (by have := Fin.lt_def.mp haij; dsimp [p]; omega) (hx'.2 (Finset.mem_Icc.mpr
        ⟨Fin.le_def.mpr (by have := Fin.lt_def.mp haij; dsimp [p]; omega),
          Fin.le_def.mpr (by dsimp [p]; omega)⟩))
  have := Fin.le_def.mp hy'; omega

/-- Separation between `max'` of block `r` and `min'` of block `r + 1`. -/
theorem max'_getElem_blocks_add_one_lt_min'_succ {n : ℕ} {T : Finset (Fin n)} {r : ℕ}
    (hr : r + 1 < (blocks T).length)
    (h₀ : ((blocks T)[r]).Nonempty := getElem_blocks_nonempty r (Nat.lt_of_succ_lt hr))
    (h₁ : ((blocks T)[r + 1]).Nonempty := getElem_blocks_nonempty (r + 1) hr) :
    (((blocks T)[r]).max' h₀).val + 1 < (((blocks T)[r + 1]).min' h₁).val :=
  val_add_one_lt_of_lt_blocks (Nat.lt_succ_self r) hr
    (Finset.max'_mem _ h₀) (Finset.min'_mem _ h₁)

/-- The predecessor of the minimum of any block (`> 0`) is not in `T`. -/
theorem pred_min'_getElem_blocks_notMem {n : ℕ} {T : Finset (Fin n)} {r : ℕ}
    (hr : r < (blocks T).length) {h : ((blocks T)[r]).Nonempty}
    (hpos : 0 < (((blocks T)[r]).min' h).val) :
    (⟨(((blocks T)[r]).min' h).val - 1,
      by have := (((blocks T)[r]).min' h).isLt; omega⟩ : Fin n) ∉ T :=
  (mem_blockStarts_iff.mp (List.getElem_mem (by simpa [blocks_eq_map_blockStarts] using hr))).2 _
    (by rw [← getElem_blocks_min'_eq r hr h]; dsimp; omega)

/-- The predecessor of the minimum of block `r + 1` is not in `T`. -/
theorem pred_min'_getElem_blocks_succ_notMem {n : ℕ} {T : Finset (Fin n)} {r : ℕ}
    (hr : r + 1 < (blocks T).length)
    (h₁ : ((blocks T)[r + 1]).Nonempty := getElem_blocks_nonempty (r + 1) hr) :
    (⟨(((blocks T)[r + 1]).min' h₁).val - 1,
      by have := (((blocks T)[r + 1]).min' h₁).isLt; omega⟩ : Fin n) ∉ T :=
  pred_min'_getElem_blocks_notMem hr (by
    have := max'_getElem_blocks_add_one_lt_min'_succ hr
      (getElem_blocks_nonempty r (Nat.lt_of_succ_lt hr)) h₁; omega)

/-- The successor of the maximum of any block (`+ 1 < n`) is not in `T`. -/
theorem succ_max'_getElem_blocks_notMem {n : ℕ} {T : Finset (Fin n)} {r : ℕ}
    (hr : r < (blocks T).length) {h : ((blocks T)[r]).Nonempty}
    (hlt : (((blocks T)[r]).max' h).val + 1 < n) :
    (⟨(((blocks T)[r]).max' h).val + 1, hlt⟩ : Fin n) ∉ T := by
  intro hmem; have hmax := isMaximalBlockOf_of_mem_blocks (List.getElem_mem hr)
  let s : Fin n := ⟨(((blocks T)[r]).max' h).val + 1, hlt⟩
  have hins : insert s ((blocks T)[r]) = Finset.Icc (((blocks T)[r]).min' h) s := by
    have hIcc := hmax.2.1.eq_Icc_min'_max' h
    ext x; conv_lhs => rw [Finset.mem_insert, hIcc]
    simp only [Finset.mem_Icc, Fin.ext_iff, Fin.le_def]
    have := Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ h)); dsimp [s] at *; omega
  have heq := hmax.2.2 (Finset.subset_insert s _) (Finset.insert_subset hmem hmax.1)
    (hins ▸ isContiguousFinset_Icc (Fin.le_def.mpr (by
      have := Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ h)); dsimp [s]; omega)))
  have := Fin.le_def.mp (Finset.le_max' _ s (heq ▸ Finset.mem_insert_self s _))
  dsimp [s] at this; omega

/-- The blocks in `blocks T` are pairwise disjoint. -/
theorem pairwise_disjoint_blocks {n : ℕ} (T : Finset (Fin n)) : (blocks T).Pairwise Disjoint :=
  List.pairwise_iff_getElem.mpr fun _ _ _ hj hij ↦ Finset.disjoint_left.mpr fun _ hxi hxj ↦
    by have := val_add_one_lt_of_lt_blocks hij hj hxi hxj; omega

/-- Every element of `T` belongs to some block in `blocks T`. -/
theorem mem_iff_exists_mem_blocks {n : ℕ} {T : Finset (Fin n)} {x : Fin n} :
    x ∈ T ↔ ∃ B ∈ blocks T, x ∈ B := by
  refine ⟨fun hxT ↦ ?_, fun ⟨_, hB, hxB⟩ ↦ subset_of_mem_blocks hB hxB⟩
  let S := Finset.univ.filter fun a : Fin n ↦ a ≤ x ∧ Finset.Icc a x ⊆ T
  have hSne : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by simp [hxT]⟩⟩
  let a := S.min' hSne; have haS := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hstart : isBlockStart T a := ⟨haS.2 (Finset.mem_Icc.mpr ⟨le_rfl, haS.1⟩), fun p hp hpT ↦ by
    have hsub : Finset.Icc p x ⊆ T := fun w hw ↦ by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hw).1 with rfl | hlt
      · exact hpT
      · exact haS.2 (Finset.mem_Icc.mpr
          ⟨Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; omega), (Finset.mem_Icc.mp hw).2⟩)
    have := Fin.le_def.mp (Finset.min'_le S p (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.le_def.mpr (by have := Fin.le_def.mp haS.1; omega), hsub⟩))
    omega⟩
  exact ⟨blockFrom T a, List.mem_map.mpr ⟨a, mem_blockStarts_iff.mpr hstart, rfl⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS.1, haS.2⟩⟩

private theorem mem_foldr_union_iff {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α} :
    x ∈ L.foldr (· ∪ ·) (∅ : Finset α) ↔ ∃ B ∈ L, x ∈ B := by
  induction L <;> simp [*]

private theorem card_foldr_union_of_pairwise_disjoint {α : Type*} [DecidableEq α]
    {L : List (Finset α)} (hd : L.Pairwise Disjoint) :
    (L.foldr (· ∪ ·) (∅ : Finset α)).card = (L.map Finset.card).sum := by
  induction L with
  | nil => simp
  | cons B L ih =>
    obtain ⟨hBL, hdL⟩ := List.pairwise_cons.mp hd
    have hdisj : Disjoint B (L.foldr (· ∪ ·) (∅ : Finset α)) := Finset.disjoint_left.mpr
      fun _ hxB hxU ↦ let ⟨_, hB'L, hxB'⟩ := mem_foldr_union_iff.mp hxU
      Finset.disjoint_left.mp (hBL _ hB'L) hxB hxB'
    change (B ∪ L.foldr (· ∪ ·) (∅ : Finset α)).card = B.card + (L.map Finset.card).sum
    rw [Finset.card_union_of_disjoint hdisj, ih hdL]

/-- The union of all blocks of `T` equals `T`. -/
@[simp] theorem foldr_union_blocks {n : ℕ} (T : Finset (Fin n)) :
    (blocks T).foldr (· ∪ ·) ∅ = T := by
  ext x; rw [mem_foldr_union_iff, mem_iff_exists_mem_blocks]

/-- The sum of block cardinalities of `T` equals `T.card`. -/
@[simp] theorem sum_map_card_blocks {n : ℕ} (T : Finset (Fin n)) :
    ((blocks T).map Finset.card).sum = T.card := by
  rw [← card_foldr_union_of_pairwise_disjoint (pairwise_disjoint_blocks T), foldr_union_blocks]

/-- The empty set has no blocks. -/
@[simp] theorem blocks_empty {n : ℕ} : blocks (∅ : Finset (Fin n)) = [] := by
  cases h : blocks (∅ : Finset (Fin n)) with
  | nil => rfl
  | cons B _ =>
    have hB : B ∈ blocks (∅ : Finset (Fin n)) := by simp [h]
    exact ((Finset.notMem_empty _ (subset_of_mem_blocks hB
      (nonempty_of_mem_blocks hB).choose_spec))).elim

/-- `blocks T` is empty iff `T = ∅`. -/
@[simp] theorem blocks_eq_nil_iff {n : ℕ} {T : Finset (Fin n)} : blocks T = [] ↔ T = ∅ :=
  ⟨fun h ↦ by rw [← foldr_union_blocks T, h]; rfl, fun h ↦ h ▸ blocks_empty⟩

/-- `blocks T` has positive length iff `T` is nonempty. -/
theorem length_blocks_pos_iff {n : ℕ} {T : Finset (Fin n)} :
    0 < (blocks T).length ↔ T.Nonempty := by
  rw [List.length_pos_iff_ne_nil, ne_eq, blocks_eq_nil_iff, Finset.nonempty_iff_ne_empty]

/-- The number of blocks of `T` is at most `T.card`. -/
theorem length_blocks_le_card {n : ℕ} (T : Finset (Fin n)) : (blocks T).length ≤ T.card := by
  rw [← sum_map_card_blocks T]
  have h1 : ∀ B ∈ blocks T, 1 ≤ B.card := fun B hB ↦ Finset.card_pos.mpr (nonempty_of_mem_blocks hB)
  generalize blocks T = L at h1
  induction L with
  | nil => simp
  | cons B rest ih =>
    have := h1 B List.mem_cons_self; have := ih fun B' hB' ↦ h1 B' (List.mem_cons_of_mem B hB')
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] {L₁ L₂ : List α}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a as ih => cases L₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b bs =>
      obtain ⟨ha_lt, has_pw⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb_lt, hbs_pw⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | habs; · rfl
        rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hbas; · rfl
        exact absurd (hb_lt a habs) (not_lt_of_gt (ha_lt b hbas))
      subst hab; refine congrArg (a :: ·) (ih has_pw hbs_pw fun x ↦ ?_)
      have hm := hmem x; simp only [List.mem_cons] at hm
      exact ⟨fun hx ↦ (hm.mp (Or.inr hx)).resolve_left fun hEq ↦ (ha_lt x hx).ne' hEq,
        fun hx ↦ (hm.mpr (Or.inr hx)).resolve_left fun hEq ↦ (hb_lt x hx).ne' hEq⟩

/-- Uniqueness of block decomposition from contiguity, strict separation, and union. -/
theorem eq_blocks_of_forall_lt {n : ℕ} {T : Finset (Fin n)} {L : List (Finset (Fin n))}
    (hcont : ∀ B ∈ L, IsContiguousFinset B)
    (hsep : ∀ (r : ℕ) (hr : r + 1 < L.length), ∀ x ∈ L[r], ∀ y ∈ L[r + 1], x.val + 1 < y.val)
    (huni : L.foldr (· ∪ ·) ∅ = T) : L = blocks T := by
  have hsep_all : ∀ {i j : ℕ} (hij : i < j) (hj : j < L.length),
      ∀ x ∈ L[i], ∀ y ∈ L[j], x.val + 1 < y.val := by
    intro i j hij; induction j with
    | zero => omega
    | succ m ih =>
      intro hm x hx y hy
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | him
      · exact hsep i hm x hx y hy
      · obtain ⟨z, hz⟩ := (hcont L[m] (List.getElem_mem (Nat.lt_of_succ_lt hm))).nonempty
        have := ih him (Nat.lt_of_succ_lt hm) x hx z hz; have := hsep m hm z hz y hy; omega
  have hmemT : ∀ {z : Fin n}, z ∈ T ↔ ∃ (s : ℕ) (hs : s < L.length), z ∈ L[s] := fun {z} ↦ by
    rw [← huni, mem_foldr_union_iff]; simp [List.mem_iff_getElem]
  have hmax : ∀ r (hr : r < L.length), IsMaximalBlockOf T L[r] := fun r hr ↦ by
    refine ⟨fun x hx ↦ hmemT.mpr ⟨r, hr, hx⟩, hcont L[r] (List.getElem_mem hr),
      fun B' hsub hB'T hB' ↦ Finset.Subset.antisymm (fun y hy ↦ ?_) hsub⟩
    obtain ⟨s, hs, hyL⟩ := hmemT.mp (hB'T hy)
    have hnot : ∀ {u v : ℕ} (hu : u < L.length) (hv : v < L.length) (huv : u < v)
        {a b : Fin n} (ha : a ∈ L[u]) (hb : b ∈ L[v]) (haB' : a ∈ B') (hbB' : b ∈ B'), False := by
      intro u v hu hv huv a b ha hb haB' hbB'
      let bu := (L[u]).max' (hcont L[u] (List.getElem_mem hu)).nonempty
      have hbu_lt := hsep_all huv hv bu (Finset.max'_mem _ _) b hb
      let q : Fin n := ⟨bu.val + 1, by have := b.isLt; omega⟩
      have hqB' : q ∈ B' := hB'.2 haB' hbB'
        (Fin.le_def.mpr (by have := Fin.le_def.mp (Finset.le_max' _ a ha); dsimp [q]; omega))
        (Fin.le_def.mpr (by dsimp [q]; omega))
      obtain ⟨t, ht, hqL⟩ := hmemT.mp (hB'T hqB')
      rcases lt_trichotomy t u with hlt | rfl | hut
      · have := hsep_all hlt hu q hqL bu (Finset.max'_mem _ _); dsimp [q] at this; omega
      · have := Fin.le_def.mp (Finset.le_max' _ q hqL); dsimp [q] at this; omega
      · have := hsep_all hut ht bu (Finset.max'_mem _ _) q hqL; dsimp [q] at this; omega
    obtain ⟨x₀, hx₀⟩ := (hcont L[r] (List.getElem_mem hr)).nonempty
    rcases lt_trichotomy s r with hsr | rfl | hrs
    · exact (hnot (hsr.trans hr) hr hsr hyL hx₀ hy (hsub hx₀)).elim
    · exact hyL
    · exact (hnot hr hs hrs hx₀ hyL (hsub hx₀) hy).elim
  let S : List (Fin n) := List.ofFn fun r : Fin L.length ↦
    (L[r.val]).min' (hcont L[r.val] (List.getElem_mem r.isLt)).nonempty
  have hS_pw : S.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    Fin.lt_def.mpr (by
      have hi' : i < L.length := by simpa [S] using hi
      have hj' : j < L.length := by simpa [S] using hj
      have hmin_i : S[i] ∈ L[i] := by simp [S, Finset.min'_mem]
      have hmin_j : S[j] ∈ L[j] := by simp [S, Finset.min'_mem]
      have := hsep_all hij hj' (S[i]) hmin_i (S[j]) hmin_j; omega)
  have hS_eq : S = blockStarts T :=
    list_eq_of_pairwise_lt hS_pw (pairwise_lt_blockStarts T) fun a ↦ by
      rw [mem_blockStarts_iff]; refine ⟨fun haS ↦ ?_, fun ha ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp haS
        simpa [S] using (eq_blockFrom_of_isMaximalBlockOf (hmax i (by simpa [S] using hi))).1
      · obtain ⟨s, hs, haL⟩ := hmemT.mp ha.1
        let ms := (L[s]).min' (hcont L[s] (List.getElem_mem hs)).nonempty
        have hEq := (eq_blockFrom_of_isMaximalBlockOf (hmax s hs)).2
        have ha_mem : a ∈ blockFrom T ms := hEq ▸ haL
        have hsub : blockFrom T a ⊆ L[s] := fun x hx ↦ hEq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha_mem).2.1.trans (Finset.mem_filter.mp hx).2.1,
            fun w hw ↦ by
              rcases le_or_gt a w with haw | hwa
              · exact (Finset.mem_filter.mp hx).2.2
                  (Finset.mem_Icc.mpr ⟨haw, (Finset.mem_Icc.mp hw).2⟩)
              · exact (Finset.mem_filter.mp ha_mem).2.2
                  (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hw).1, hwa.le⟩)⟩
        have hEq' := (isMaximalBlockOf_blockFrom ha).2.2 hsub
          (fun x hx ↦ hmemT.mpr ⟨s, hs, hx⟩) (hcont L[s] (List.getElem_mem hs))
        have hmin_eq : a = ms := by
          rw [← min'_blockFrom ha.1 ⟨a, self_mem_blockFrom ha.1⟩]; congr 1; exact hEq'.symm
        have hSs : S[s]'(by simp [S, hs]) = ms := by simp [S, ms]
        exact hmin_eq ▸ hSs ▸ List.getElem_mem (by simp [S, hs])
  have hlen_eq : L.length = (blocks T).length := by
    rw [blocks_eq_map_blockStarts, List.length_map, ← hS_eq, List.length_ofFn]
  refine List.ext_getElem hlen_eq fun i hi₁ _ ↦ ?_
  have h1 := (eq_blockFrom_of_isMaximalBlockOf (hmax i hi₁)).2
  have hSs : S[i]'(by simp [S, hi₁]) = (L[i]).min' (hmax i hi₁).2.1.nonempty := by simp [S]
  have hget : (blockStarts T)[i]'(by rw [← hS_eq]; simp [S, hi₁]) = S[i]'(by simp [S, hi₁]) := by
    simp [hS_eq]
  simpa [blocks_eq_map_blockStarts, hget, hSs] using h1

/-- Uniqueness of block decomposition from `max'`/`min'` gap separation. -/
theorem eq_blocks_of_max'_lt_min' {n : ℕ} {T : Finset (Fin n)} {L : List (Finset (Fin n))}
    (hcont : ∀ B ∈ L, IsContiguousFinset B)
    (hsep : ∀ (r : ℕ) (hr : r + 1 < L.length) (h₀ : (L[r]).Nonempty) (h₁ : (L[r + 1]).Nonempty),
      ((L[r]).max' h₀).val + 1 < ((L[r + 1]).min' h₁).val)
    (huni : L.foldr (· ∪ ·) ∅ = T) : L = blocks T :=
  eq_blocks_of_forall_lt hcont (fun r hr x hx y hy ↦ by
    have h₀ := (hcont L[r] (List.getElem_mem (Nat.lt_of_succ_lt hr))).nonempty
    have h₁ := (hcont L[r + 1] (List.getElem_mem hr)).nonempty
    have := Fin.le_def.mp (Finset.le_max' _ x hx); have := Fin.le_def.mp (Finset.min'_le _ y hy)
    have := hsep r hr h₀ h₁; omega) huni

/-- Full characterization of when a list `L` equals `blocks T`. -/
theorem eq_blocks_iff {n : ℕ} {T : Finset (Fin n)} {L : List (Finset (Fin n))} :
    L = blocks T ↔ (∀ B ∈ L, IsContiguousFinset B) ∧
      (∀ (r : ℕ) (hr : r + 1 < L.length) (h₀ : (L[r]).Nonempty) (h₁ : (L[r + 1]).Nonempty),
        ((L[r]).max' h₀).val + 1 < ((L[r + 1]).min' h₁).val) ∧
      L.foldr (· ∪ ·) ∅ = T :=
  ⟨by rintro rfl; exact ⟨fun _ hB ↦ isContiguousFinset_of_mem_blocks hB,
      fun _ hr h₀ h₁ ↦ max'_getElem_blocks_add_one_lt_min'_succ hr h₀ h₁, foldr_union_blocks T⟩,
    fun ⟨h1, h2, h3⟩ ↦ eq_blocks_of_max'_lt_min' h1 h2 h3⟩

/-- Union of the suffix of blocks of `T` starting at block index `i`. -/
def blockSuffix {n : ℕ} (T : Finset (Fin n)) (i : ℕ) : Finset (Fin n) :=
  ((blocks T).drop i).foldr (· ∪ ·) ∅

/-- Unfolded definition of `blockSuffix`. -/
theorem blockSuffix_def {n : ℕ} (T : Finset (Fin n)) (i : ℕ) :
    blockSuffix T i = ((blocks T).drop i).foldr (· ∪ ·) ∅ := by rfl

/-- `blockSuffix T 0` equals `T`. -/
@[simp] theorem blockSuffix_zero {n : ℕ} (T : Finset (Fin n)) : blockSuffix T 0 = T := by
  simp [blockSuffix]

/-- `blockSuffix T i` is empty once `i ≥ (blocks T).length`. -/
@[simp] theorem blockSuffix_of_length_le {n : ℕ} (T : Finset (Fin n)) {i : ℕ}
    (hi : (blocks T).length ≤ i) : blockSuffix T i = ∅ := by
  simp [blockSuffix, List.drop_eq_nil_of_le hi]

/-- Every `blockSuffix T i` is a subset of `T`. -/
theorem blockSuffix_subset {n : ℕ} (T : Finset (Fin n)) (i : ℕ) : blockSuffix T i ⊆ T := by
  intro x hx; rw [blockSuffix, mem_foldr_union_iff] at hx
  exact subset_of_mem_blocks (List.mem_of_mem_drop hx.choose_spec.1) hx.choose_spec.2

/-- Cardinality of `blockSuffix T i` equals the sum of suffix block cardinalities. -/
theorem card_blockSuffix {n : ℕ} (T : Finset (Fin n)) (i : ℕ) :
    (blockSuffix T i).card = (((blocks T).drop i).map Finset.card).sum :=
  card_foldr_union_of_pairwise_disjoint (List.Pairwise.drop (i := i) (pairwise_disjoint_blocks T))

/-- `blockSuffix T i` consists of all elements of `T` at least `(blocks T)[i].min'`. -/
theorem blockSuffix_eq_filter_ge_min' {n : ℕ} (T : Finset (Fin n)) {i : ℕ}
    (hi : i < (blocks T).length)
    (hne : ((blocks T)[i]).Nonempty := getElem_blocks_nonempty i hi) :
    blockSuffix T i = T.filter fun x ↦ ((blocks T)[i]).min' hne ≤ x := by
  ext x; simp only [blockSuffix, mem_foldr_union_iff, Finset.mem_filter]; constructor
  · rintro ⟨B, hBd, hxB⟩; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hBd
    simp only [List.getElem_drop] at hxB
    have hik : i + k < (blocks T).length := by rw [List.length_drop] at hk; omega
    refine ⟨getElem_blocks_subset (i + k) hik hxB, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Finset.min'_le _ x (by simpa using hxB)
    · have := val_add_one_lt_of_lt_blocks (show i < i + k by omega) hik
        (Finset.min'_mem _ hne) hxB; exact Fin.le_def.mpr (by omega)
  · rintro ⟨hxT, hge⟩; obtain ⟨B, hB, hxB⟩ := mem_iff_exists_mem_blocks.mp hxT
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB
    have hij : i ≤ j := by
      by_contra hlt; push Not at hlt
      have := val_add_one_lt_of_lt_blocks hlt hi hxB (Finset.min'_mem _ hne)
      have := Fin.le_def.mp hge; omega
    have hjd : j - i < ((blocks T).drop i).length := by rw [List.length_drop]; omega
    have hget : ((blocks T).drop i)[j - i]'hjd = (blocks T)[j] := by
      rw [List.getElem_drop]; congr 1; omega
    exact ⟨(blocks T)[j], hget ▸ List.getElem_mem hjd, hxB⟩

/-- Every element `x ∈ T` lies in a unique indexed block `(blocks T)[j]`. -/
theorem mem_blocks_index_of_mem {n : ℕ} {T : Finset (Fin n)} {x : Fin n} (hxT : x ∈ T) :
    ∃ (j : ℕ) (hj : j < (blocks T).length), x ∈ (blocks T)[j]'hj := by
  obtain ⟨B, hB, hxB⟩ := mem_iff_exists_mem_blocks.mp hxT
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB; exact ⟨j, hj, hxB⟩

/-- Every element of `T` is bounded above by the maximum of the last block of `T`. -/
theorem le_last_max'_of_mem {n : ℕ} {T : Finset (Fin n)} (hℓ : 0 < (blocks T).length)
    {x : Fin n} (hx : x ∈ T) :
    x.val ≤ (((blocks T)[(blocks T).length - 1]'(Nat.sub_lt hℓ Nat.one_pos)).max'
      (getElem_blocks_nonempty _ _)).val := by
  obtain ⟨j, hj, hxB⟩ := mem_blocks_index_of_mem hx
  have hj_le : j ≤ (blocks T).length - 1 := by omega
  rcases eq_or_lt_of_le hj_le with rfl | hlt
  · exact Fin.le_def.mp (Finset.le_max' _ x hxB)
  · have hlt_val := val_add_one_lt_of_lt_blocks hlt (Nat.sub_lt hℓ Nat.one_pos) hxB
      (Finset.max'_mem _ (getElem_blocks_nonempty _ _))
    omega

end Papers.arxiv_2408_07810
