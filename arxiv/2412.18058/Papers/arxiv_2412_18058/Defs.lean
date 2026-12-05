module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha Du Preez, William Q. Erickson,
   Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski,
   Kyle Rosengartner, "Robinson-Schensted shapes arising from cycle decompositions",
   arXiv:2412.18058 (v1), https://arxiv.org/abs/2412.18058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.GroupTheory.Perm.Partition

/-!
# Core Definitions: Cycle-Type Shapes, Bounding Boxes, and Admissible Tableaux

This module establishes the foundational definitions and shared API for the formalization of
`arXiv:2412.18058v1` under standard Lean axioms, inside `namespace Papers.arxiv_2412_18058`:

1. Cycle-type conjugacy classes `conjClass α` ($\mathcal{C}_\alpha$), Robinson--Schensted shapes
   `rskShape σ` ($\mathrm{sh}(\sigma)$), attainable shape sets `attainableShapes α`
   ($\mathcal{S}_\alpha$), and bounding boxes `boundingBox α` ($\mathcal{B}_\alpha$).
2. Partition constructors `partitionOfList` for explicit cycle types and Young diagram shapes.
3. Column words `colWord`, reverse column words `revColWord`, vertical column reflections
   `colReverseCellsEquiv` and `colReverse` ($Q^\uparrow$), sized permutation relabelings
   `relabelOfCard` ($\sigma \cdot T$), **admissible** standard Young tableaux `IsAdmissible`, and
   the swapped admissible tableau `colSuperstandardSwapTwoThree`.

## Main declarations

- `Papers.arxiv_2412_18058.conjClass`, `Papers.arxiv_2412_18058.rskShape`,
  `Papers.arxiv_2412_18058.attainableShapes`: $\mathcal{C}_\alpha$, $\mathrm{sh}(\sigma)$, and
  $\mathcal{S}_\alpha$.
- `Papers.arxiv_2412_18058.boundingRowBound`, `Papers.arxiv_2412_18058.boundingColBound`,
  `Papers.arxiv_2412_18058.boundingBox`: dimensions and set $\mathcal{B}_\alpha$.
- `Papers.arxiv_2412_18058.partitionOfList`: `n.Partition` constructor from positive lists.
- `Papers.arxiv_2412_18058.colWord`, `Papers.arxiv_2412_18058.revColWord`,
  `Papers.arxiv_2412_18058.colWord_colSuperstandard`,
  `Papers.arxiv_2412_18058.eq_colSuperstandard_iff_colWord_eq_finRange`: column words and $T_\mu$.
- `Papers.arxiv_2412_18058.colReverseCellsEquiv`, `Papers.arxiv_2412_18058.colReverse`,
  `Papers.arxiv_2412_18058.relabelOfCard`: vertical column reflection $Q^\uparrow$ and sized
  relabeling $\sigma \cdot T$.
- `Papers.arxiv_2412_18058.IsAdmissible`, `Papers.arxiv_2412_18058.isAdmissible_iff_gravity`,
  `Papers.arxiv_2412_18058.isAdmissible_colSuperstandard`,
  `Papers.arxiv_2412_18058.not_isAdmissible_rowSuperstandard_two_one`,
  `Papers.arxiv_2412_18058.colSuperstandardSwapTwoThree`,
  `Papers.arxiv_2412_18058.isAdmissible_colSuperstandardSwapTwoThree`: admissible tableaux.

## Source correspondence

Formalizes Sections 1--2 definitions and Section 3 definitions of `arXiv:2412.18058v1`:

- `\label{S_alpha}` (`main.tex:145, 397`): `conjClass`, `rskShape`, `attainableShapes`.
- `\label{B}`, `\label{B again}` (`main.tex:158-160, 417-422`): `boundingRowBound`,
  `boundingColBound`, `boundingBox`, `mem_parts_one_iff_getLast_sort_eq_one`.
- `\label{Tdown}` (`main.tex:498-505`): `colWord`, `revColWord`, `colWord_colSuperstandard`,
  `eq_colSuperstandard_iff_colWord_eq_finRange`, `colReverseCellsEquiv`, `colReverse`,
  `relabelOfCard`.
- `\label{def:admissible}` (`main.tex:508-516`): `IsAdmissible`, `isAdmissible_iff_gravity`,
  `isAdmissible_colSuperstandard`, `not_isAdmissible_rowSuperstandard_two_one`.
- `\label{constr:alpha2=colambda1=3}`, `\label{constr:2}` (`main.tex:1087, 1451`):
  `colSuperstandardSwapTwoThree`, `isAdmissible_colSuperstandardSwapTwoThree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_18058

open TauCeti

/-! ### Conjugacy classes, Robinson--Schensted shapes, and bounding boxes -/

/-- The conjugacy class $\mathcal{C}_\alpha \subseteq S_n$ of permutations whose full cycle-type
multiset equals `α.parts` (equivalently `σ.partition.parts = α.parts`). -/
def conjClass {n : ℕ} (α : n.Partition) : Set (Equiv.Perm (Fin n)) :=
  {σ : Equiv.Perm (Fin n) | σ.fullCycleType = α.parts}

/-- Unapplied defining equation for `conjClass`. -/
theorem conjClass_def {n : ℕ} (α : n.Partition) :
    conjClass α = {σ : Equiv.Perm (Fin n) | σ.fullCycleType = α.parts} := by rfl

/-- Membership in `conjClass α` holds iff `σ.fullCycleType = α.parts`. -/
@[simp, grind =]
theorem mem_conjClass_iff {n : ℕ} {α : n.Partition} {σ : Equiv.Perm (Fin n)} :
    σ ∈ conjClass α ↔ σ.fullCycleType = α.parts := by rfl

/-- Membership in `conjClass α` expressed via `Equiv.Perm.partition`. -/
theorem mem_conjClass_iff_partition {n : ℕ} {α : n.Partition} {σ : Equiv.Perm (Fin n)} :
    σ ∈ conjClass α ↔ σ.partition.parts = α.parts := by
  rw [mem_conjClass_iff, Equiv.Perm.fullCycleType_def]

/-- The Robinson--Schensted shape $\mathrm{sh}(\sigma) \vdash n$ of `σ : Equiv.Perm (Fin n)`. -/
noncomputable def rskShape {n : ℕ} (σ : Equiv.Perm (Fin n)) : n.Partition :=
  (TauCeti.rsk n σ).1

/-- Unapplied defining equation for `rskShape`. -/
theorem rskShape_def {n : ℕ} :
    (rskShape : Equiv.Perm (Fin n) → n.Partition) = fun σ ↦ (TauCeti.rsk n σ).1 := by rfl

/-- Evaluation of `rskShape` via `TauCeti.rsk`. -/
@[simp, grind =]
theorem rskShape_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rskShape σ = (TauCeti.rsk n σ).1 := by rfl

/-- The set $\mathcal{S}_\alpha = \{\mathrm{sh}(\sigma) : \sigma \in \mathcal{C}_\alpha\}$ of
Robinson--Schensted shapes arising from permutations of cycle type `α`. -/
noncomputable def attainableShapes {n : ℕ} (α : n.Partition) : Set n.Partition :=
  rskShape '' conjClass α

/-- Unapplied defining equation for `attainableShapes`. -/
theorem attainableShapes_def {n : ℕ} (α : n.Partition) :
    attainableShapes α = rskShape '' conjClass α := by rfl

/-- A partition `lam` belongs to `attainableShapes α` iff some `σ` with `σ.fullCycleType = α.parts`
has Robinson--Schensted shape `lam`. -/
@[simp, grind =]
theorem mem_attainableShapes_iff {n : ℕ} {α lam : n.Partition} :
    lam ∈ attainableShapes α ↔
      ∃ σ : Equiv.Perm (Fin n), σ.fullCycleType = α.parts ∧ rskShape σ = lam := by
  simp [attainableShapes_def]

/-- Maximum number of rows $n - r + \#\{i : \alpha_i = 2\} + \delta_{1, \alpha_r}$ allowed in the
bounding box $\mathcal{B}_\alpha$ of a cycle type `α : n.Partition`. -/
def boundingRowBound {n : ℕ} (α : n.Partition) : ℕ :=
  n - α.parts.card + α.parts.count 2 + if (1 : ℕ) ∈ α.parts then 1 else 0

/-- Defining equation for `boundingRowBound`. -/
@[simp, grind =]
theorem boundingRowBound_apply {n : ℕ} (α : n.Partition) :
    boundingRowBound α =
      n - α.parts.card + α.parts.count 2 + if (1 : ℕ) ∈ α.parts then 1 else 0 := by rfl

/-- Maximum number of columns $n - r + \#\{i : \alpha_i = 1\}$ allowed in the bounding box
$\mathcal{B}_\alpha$ of a cycle type `α : n.Partition`. -/
def boundingColBound {n : ℕ} (α : n.Partition) : ℕ :=
  n - α.parts.card + α.parts.count 1

/-- Defining equation for `boundingColBound`. -/
@[simp, grind =]
theorem boundingColBound_apply {n : ℕ} (α : n.Partition) :
    boundingColBound α = n - α.parts.card + α.parts.count 1 := by rfl

private theorem getLast_eq_one_of_pairwise_ge :
    ∀ {l : List ℕ} (hne : l ≠ []), l.Pairwise (· ≥ ·) → (∀ x ∈ l, 1 ≤ x) → 1 ∈ l →
      l.getLast hne = 1
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, _, _, h1 => (List.mem_singleton.mp h1).symm
  | a :: b :: rest, _, hpw, hpos, h1 => by
    rw [List.getLast_cons (List.cons_ne_nil b rest)]
    rcases List.mem_cons.mp h1 with rfl | hmem
    · have hle : (b :: rest).getLast (List.cons_ne_nil b rest) ≤ 1 :=
        (List.pairwise_cons.mp hpw).1 _ (List.getLast_mem (List.cons_ne_nil b rest))
      have hge : 1 ≤ (b :: rest).getLast (List.cons_ne_nil b rest) :=
        hpos _ (List.mem_cons_of_mem _ (List.getLast_mem (List.cons_ne_nil b rest)))
      omega
    · exact getLast_eq_one_of_pairwise_ge (List.cons_ne_nil b rest)
        (List.pairwise_cons.mp hpw).2 (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)) hmem

/-- Because parts of `α : n.Partition` are positive and sorted weakly decreasingly, `1 ∈ α.parts`
agrees with the Kronecker condition $\alpha_r = 1$ on the smallest part of `α`. -/
theorem mem_parts_one_iff_getLast_sort_eq_one {n : ℕ} (α : n.Partition)
    (hne : (α.parts.sort (· ≥ ·)) ≠ []) :
    (1 : ℕ) ∈ α.parts ↔ (α.parts.sort (· ≥ ·)).getLast hne = 1 := by
  have hmem_last : (α.parts.sort (· ≥ ·)).getLast hne ∈ α.parts :=
    (Multiset.mem_sort (· ≥ ·)).mp (List.getLast_mem hne)
  refine ⟨fun h1 ↦ getLast_eq_one_of_pairwise_ge hne (α.parts.pairwise_sort (· ≥ ·))
    (fun x hx ↦ α.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
    ((Multiset.mem_sort (· ≥ ·)).mpr h1), fun h ↦ h ▸ hmem_last⟩

/-- The bounding box $\mathcal{B}_\alpha$ of partitions of `n` whose Young diagram has at most
`boundingRowBound α` rows and at most `boundingColBound α` columns. -/
def boundingBox {n : ℕ} (α : n.Partition) : Set n.Partition :=
  {lam : n.Partition |
    (YoungDiagram.ofPartition lam).colLen 0 ≤ boundingRowBound α ∧
      (YoungDiagram.ofPartition lam).rowLen 0 ≤ boundingColBound α}

/-- Unapplied defining equation for `boundingBox`. -/
theorem boundingBox_def {n : ℕ} (α : n.Partition) :
    boundingBox α =
      {lam : n.Partition |
        (YoungDiagram.ofPartition lam).colLen 0 ≤ boundingRowBound α ∧
          (YoungDiagram.ofPartition lam).rowLen 0 ≤ boundingColBound α} := by rfl

/-- Membership characterization for `boundingBox α`. -/
@[simp, grind =]
theorem mem_boundingBox_iff {n : ℕ} {α lam : n.Partition} :
    lam ∈ boundingBox α ↔
      (YoungDiagram.ofPartition lam).colLen 0 ≤ boundingRowBound α ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ boundingColBound α := by rfl

/-- Constructs a partition of `n` from an explicit list `l : List ℕ` of positive integers summing
to `n`. -/
def partitionOfList {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    n.Partition where
  parts := ↑l
  parts_pos {x} hx := hpos x (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hsum

/-- The multiset of parts of `partitionOfList l hpos hsum` is `(l : Multiset ℕ)`. -/
@[simp, grind =]
theorem parts_partitionOfList {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    (partitionOfList l hpos hsum).parts = (l : Multiset ℕ) := by rfl

/-- When `l` is sorted weakly decreasingly, sorting the parts of `partitionOfList l hpos hsum`
recovers `l` itself. -/
theorem sort_parts_partitionOfList {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n)
    (hsort : l.Pairwise (· ≥ ·)) :
    (partitionOfList l hpos hsum).parts.sort (· ≥ ·) = l := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    ((partitionOfList l hpos hsum).parts.pairwise_sort (· ≥ ·)) hsort
  exact Multiset.coe_eq_coe.mp ((l : Multiset ℕ).sort_eq (r := (· ≥ ·)))

/-- Row lengths of `YoungDiagram.ofPartition (partitionOfList l hpos hsum)` when `l` is sorted
weakly decreasingly. -/
theorem rowLens_ofPartition_partitionOfList {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = n) (hsort : l.Pairwise (· ≥ ·)) :
    (YoungDiagram.ofPartition (partitionOfList l hpos hsum)).rowLens = l := by
  set ν := partitionOfList l hpos hsum
  have hlen : (YoungDiagram.ofPartition ν).rowLens.length = l.length := by simp [ν]
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hgetL :
      (YoungDiagram.ofPartition ν).rowLens[i]'hi₁ = (YoungDiagram.ofPartition ν).rowLen i :=
    (List.getD_eq_getElem _ 0 hi₁).symm.trans (YoungDiagram.getD_rowLens _ i)
  rw [hgetL, YoungDiagram.rowLen_ofPartition, sort_parts_partitionOfList l hpos hsum hsort,
    List.getD_eq_getElem _ 0 hi₂]

/-! ### Vertical column reflection, column words, and sized relabelings -/

/-- Reflecting the row coordinate of any cell `c` of `μ` inside its column yields a cell of `μ`. -/
theorem colReverse_mem {μ : YoungDiagram} (c : ↥μ.cells) :
    (μ.colLen c.1.2 - 1 - c.1.1, c.1.2) ∈ μ := by
  have hi : c.1.1 < μ.colLen c.1.2 :=
    YoungDiagram.mem_iff_lt_colLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
  exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)

/-- Involutive equivalence on `↥μ.cells` reversing each column: `(i, j) ↦ (μ.colLen j - 1 - i, j)`.
-/
def colReverseCellsEquiv (μ : YoungDiagram) : ↥μ.cells ≃ ↥μ.cells where
  toFun c := ⟨(μ.colLen c.1.2 - 1 - c.1.1, c.1.2), colReverse_mem c⟩
  invFun c := ⟨(μ.colLen c.1.2 - 1 - c.1.1, c.1.2), colReverse_mem c⟩
  left_inv c := by
    have hi : c.1.1 < μ.colLen c.1.2 :=
      YoungDiagram.mem_iff_lt_colLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
    exact Subtype.ext (Prod.ext (by dsimp only; omega) rfl)
  right_inv c := by
    have hi : c.1.1 < μ.colLen c.1.2 :=
      YoungDiagram.mem_iff_lt_colLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)
    exact Subtype.ext (Prod.ext (by dsimp only; omega) rfl)

/-- Evaluating `colReverseCellsEquiv` reflects the row coordinate inside its column. -/
@[simp, grind =]
theorem colReverseCellsEquiv_apply (μ : YoungDiagram) (c : ↥μ.cells) :
    colReverseCellsEquiv μ c = ⟨(μ.colLen c.1.2 - 1 - c.1.1, c.1.2), colReverse_mem c⟩ := by rfl

/-- `colReverseCellsEquiv` is its own inverse. -/
@[simp, grind =]
theorem colReverseCellsEquiv_symm (μ : YoungDiagram) :
    (colReverseCellsEquiv μ).symm = colReverseCellsEquiv μ := by rfl

/-- Applying `colReverseCellsEquiv` twice returns the original cell. -/
@[grind =]
theorem colReverseCellsEquiv_colReverseCellsEquiv (μ : YoungDiagram) (c : ↥μ.cells) :
    colReverseCellsEquiv μ (colReverseCellsEquiv μ c) = c :=
  (colReverseCellsEquiv μ).symm_apply_apply c

/-- `colReverseCellsEquiv` is involutive on `↥μ.cells`. -/
theorem colReverseCellsEquiv_involutive (μ : YoungDiagram) :
    Function.Involutive (colReverseCellsEquiv μ) := colReverseCellsEquiv_colReverseCellsEquiv μ

section TableauWords

variable {μ : YoungDiagram}

/-- The column word of a `μ`-tableau, reading each column top-to-bottom from left to right. -/
def colWord (t : YoungTableau μ) : List (Fin μ.card) :=
  (List.range (μ.rowLen 0)).flatMap fun j ↦
    List.ofFn fun i : Fin (μ.colLen j) ↦ t ⟨(i, j), YoungDiagram.mem_iff_lt_colLen.mpr i.isLt⟩

/-- Defining equation for `colWord`. -/
theorem colWord_def (t : YoungTableau μ) :
    colWord t = (List.range (μ.rowLen 0)).flatMap fun j ↦
      List.ofFn fun i : Fin (μ.colLen j) ↦ t ⟨(i, j), YoungDiagram.mem_iff_lt_colLen.mpr i.isLt⟩ :=
  by rfl

/-- The reverse column word of a `μ`-tableau, reading each column bottom-to-top from left to right.
-/
def revColWord (t : YoungTableau μ) : List (Fin μ.card) :=
  (List.range (μ.rowLen 0)).flatMap fun j ↦
    (List.ofFn fun i : Fin (μ.colLen j) ↦
      t ⟨(i, j), YoungDiagram.mem_iff_lt_colLen.mpr i.isLt⟩).reverse

/-- Defining equation for `revColWord`. -/
theorem revColWord_def (t : YoungTableau μ) :
    revColWord t = (List.range (μ.rowLen 0)).flatMap fun j ↦
      (List.ofFn fun i : Fin (μ.colLen j) ↦
        t ⟨(i, j), YoungDiagram.mem_iff_lt_colLen.mpr i.isLt⟩).reverse := by rfl

/-- The column word of a tableau on `⊥` is empty. -/
@[simp, grind =]
theorem colWord_bot (t : YoungTableau (⊥ : YoungDiagram)) : colWord t = [] := by simp [colWord_def]

/-- The reverse column word of a tableau on `⊥` is empty. -/
@[simp, grind =]
theorem revColWord_bot (t : YoungTableau (⊥ : YoungDiagram)) : revColWord t = [] := by
  simp [revColWord_def]

private theorem sum_map_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem sum_map_colLen_range_rowLen_zero (μ : YoungDiagram) :
    ((List.range (μ.rowLen 0)).map μ.colLen).sum = μ.card := by
  have hlen : (List.range (μ.rowLen 0)).map μ.colLen = μ.transpose.rowLens := by
    rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose]
    exact List.map_congr_left fun j _ ↦ (YoungDiagram.rowLen_transpose μ j).symm
  rw [hlen, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_transpose]

/-- The length of `colWord t` equals `μ.card`. -/
@[simp, grind =]
theorem length_colWord (t : YoungTableau μ) : (colWord t).length = μ.card := by
  rw [colWord_def, List.length_flatMap]
  simpa only [List.length_ofFn] using sum_map_colLen_range_rowLen_zero μ

/-- The length of `revColWord t` equals `μ.card`. -/
@[simp, grind =]
theorem length_revColWord (t : YoungTableau μ) : (revColWord t).length = μ.card := by
  rw [revColWord_def, List.length_flatMap]
  simpa only [List.length_reverse, List.length_ofFn] using sum_map_colLen_range_rowLen_zero μ

private theorem getElem_flatMap_ofFn {α : Type*} (m : ℕ) (f : ℕ → ℕ)
    (g : (j : ℕ) → Fin (f j) → α) {j i : ℕ} (hj : j < m) (hi : i < f j) :
    ∃ hlt : (∑ k ∈ Finset.range j, f k) + i <
        ((List.range m).flatMap fun k ↦ List.ofFn (g k)).length,
      ((List.range m).flatMap fun k ↦ List.ofFn (g k))[(∑ k ∈ Finset.range j, f k) + i]'hlt =
        g j ⟨i, hi⟩ := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
    · obtain ⟨hlt, heq⟩ := ih hjm
      exact ⟨Nat.lt_of_lt_of_le hlt (by simp), by rw [List.getElem_append_left hlt, heq]⟩
    · have hlenL : ((List.range j).flatMap fun k ↦ List.ofFn (g k)).length =
          ∑ k ∈ Finset.range j, f k := by
        rw [List.length_flatMap]; simpa only [List.length_ofFn] using sum_map_range j f
      have hlt : (∑ k ∈ Finset.range j, f k) + i <
          ((List.range j).flatMap fun k ↦ List.ofFn (g k)).length + (List.ofFn (g j)).length := by
        rw [hlenL, List.length_ofFn]; omega
      refine ⟨by simpa only [List.length_append] using hlt, ?_⟩
      rw [List.getElem_append_right (by rw [hlenL]; omega), List.getElem_ofFn]
      exact congrArg (g j) (Fin.ext (by dsimp only; omega))

/-- Indexing into `colWord t` at the transposed reading index of `c` recovers `t c`. -/
theorem getElem_colWord_readingIndex_transpose (t : YoungTableau μ) (c : ↥μ.cells) :
    (colWord t)[YoungDiagram.readingIndex μ.transpose c.1.swap]'(by
      rw [length_colWord, ← YoungDiagram.card_transpose]
      exact YoungDiagram.readingIndex_lt_card (YoungDiagram.mem_transpose.mpr c.2)) = t c := by
  have hc : (c.1.1, c.1.2) ∈ μ := c.2
  have hj : c.1.2 < μ.rowLen 0 :=
    (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 c.1.1 (Nat.zero_le _))
  obtain ⟨_, heq⟩ := getElem_flatMap_ofFn (μ.rowLen 0) μ.colLen
    (fun k r ↦ t ⟨(r, k), YoungDiagram.mem_iff_lt_colLen.mpr r.isLt⟩) hj
    (YoungDiagram.mem_iff_lt_colLen.mp hc)
  have hidx : YoungDiagram.readingIndex μ.transpose c.1.swap =
      (∑ k ∈ Finset.range c.1.2, μ.colLen k) + c.1.1 := by simp [YoungDiagram.readingIndex_def]
  simp only [colWord_def, hidx]; exact heq

/-- A `μ`-tableau is uniquely determined by its column word. -/
theorem colWord_injective : Function.Injective (colWord (μ := μ)) := fun t₁ t₂ h ↦
  Equiv.ext fun c ↦ by
    rw [← getElem_colWord_readingIndex_transpose t₁ c,
      ← getElem_colWord_readingIndex_transpose t₂ c]
    simp only [h]

/-- Every label in `Fin μ.card` occurs in `colWord t`. -/
@[simp]
theorem mem_colWord (t : YoungTableau μ) (x : Fin μ.card) : x ∈ colWord t := by
  obtain ⟨c, rfl⟩ := t.surjective x
  rw [← getElem_colWord_readingIndex_transpose t c]; exact List.getElem_mem _

/-- `colWord t` is a permutation of `List.finRange μ.card`. -/
theorem colWord_perm_finRange (t : YoungTableau μ) : (colWord t).Perm (List.finRange μ.card) :=
  ((List.subperm_of_subset (List.nodup_finRange μ.card) fun x _ ↦ mem_colWord t x).perm_of_length_le
    (by simp)).symm

/-- `colWord t` has no duplicate entries. -/
theorem nodup_colWord (t : YoungTableau μ) : (colWord t).Nodup :=
  (colWord_perm_finRange t).nodup_iff.mpr (List.nodup_finRange μ.card)

/-- Relabeling a tableau maps its column word by the relabeling permutation. -/
@[simp, grind =]
theorem colWord_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    colWord (YoungTableau.relabel σ t) = (colWord t).map σ := by
  simp [colWord_def, List.map_flatMap, List.map_ofFn, Function.comp_def]

/-- Relabeling a tableau maps its reverse column word by the relabeling permutation. -/
@[simp, grind =]
theorem revColWord_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    revColWord (YoungTableau.relabel σ t) = (revColWord t).map σ := by
  simp [revColWord_def, List.map_flatMap, List.map_reverse, List.map_ofFn, Function.comp_def]

/-- The vertical reflection $t^\uparrow$ of a `μ`-tableau `t`, reversing each column vertically. -/
def colReverse (t : YoungTableau μ) : YoungTableau μ := (colReverseCellsEquiv μ).trans t

/-- Defining equation for `colReverse`. -/
theorem colReverse_def (t : YoungTableau μ) :
    colReverse t = (colReverseCellsEquiv μ).trans t := by rfl

/-- Evaluating `colReverse t` at `c` evaluates `t` at `colReverseCellsEquiv μ c`. -/
@[simp, grind =]
theorem colReverse_apply (t : YoungTableau μ) (c : ↥μ.cells) :
    colReverse t c = t (colReverseCellsEquiv μ c) := by rfl

/-- The inverse cell lookup of `colReverse t` reflects `t.symm k` vertically. -/
@[simp, grind =]
theorem colReverse_symm_apply (t : YoungTableau μ) (k : Fin μ.card) :
    (colReverse t).symm k = colReverseCellsEquiv μ (t.symm k) := by rfl

/-- Reflecting the columns of a tableau twice recovers the original tableau. -/
@[simp, grind =]
theorem colReverse_colReverse (t : YoungTableau μ) : colReverse (colReverse t) = t :=
  Equiv.ext fun c ↦ by
    rw [colReverse_apply, colReverse_apply, colReverseCellsEquiv_colReverseCellsEquiv]

/-- `colReverse` is an involution. -/
theorem colReverse_involutive : Function.Involutive (colReverse (μ := μ)) := colReverse_colReverse

/-- `colReverse` is injective. -/
theorem colReverse_injective : Function.Injective (colReverse (μ := μ)) :=
  colReverse_involutive.injective

/-- Vertical column reflection preserves the column index of every label. -/
@[simp, grind =]
theorem colIndex_colReverse (t : YoungTableau μ) (k : Fin μ.card) :
    YoungTableau.colIndex (colReverse t) k = YoungTableau.colIndex t k := by
  rw [YoungTableau.colIndex_def, YoungTableau.colIndex_def, colReverse_symm_apply,
    colReverseCellsEquiv_apply]

/-- Vertical column reflection sends row index `r` in column `j` to `μ.colLen j - 1 - r`. -/
@[simp, grind =]
theorem rowIndex_colReverse (t : YoungTableau μ) (k : Fin μ.card) :
    YoungTableau.rowIndex (colReverse t) k =
      μ.colLen (YoungTableau.colIndex t k) - 1 - YoungTableau.rowIndex t k := by
  rw [YoungTableau.rowIndex_def, YoungTableau.rowIndex_def, YoungTableau.colIndex_def,
    colReverse_symm_apply, colReverseCellsEquiv_apply]

/-- Vertical column reflection commutes with `YoungTableau.relabel`. -/
@[simp, grind =]
theorem colReverse_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    colReverse (YoungTableau.relabel σ t) = YoungTableau.relabel σ (colReverse t) :=
  Equiv.ext fun c ↦ by simp only [colReverse_apply, YoungTableau.relabel_apply]

/-- The column word of `colReverse t` equals the reverse column word of `t`. -/
@[simp, grind =]
theorem colWord_colReverse_eq_revColWord (t : YoungTableau μ) :
    colWord (colReverse t) = revColWord t := by
  rw [colWord_def, revColWord_def]
  refine List.flatMap_congr fun j _ ↦ List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_ofFn] at hi₁
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, colReverse_apply,
    colReverseCellsEquiv_apply]

/-- The reverse column word of `colReverse t` equals the column word of `t`. -/
@[simp, grind =]
theorem revColWord_colReverse (t : YoungTableau μ) : revColWord (colReverse t) = colWord t := by
  rw [← colWord_colReverse_eq_revColWord, colReverse_colReverse]

/-- Every label in `Fin μ.card` occurs in `revColWord t`. -/
@[simp]
theorem mem_revColWord (t : YoungTableau μ) (x : Fin μ.card) : x ∈ revColWord t := by
  rw [← colWord_colReverse_eq_revColWord]; exact mem_colWord (colReverse t) x

/-- `revColWord t` is a permutation of `List.finRange μ.card`. -/
theorem revColWord_perm_finRange (t : YoungTableau μ) :
    (revColWord t).Perm (List.finRange μ.card) :=
  colWord_colReverse_eq_revColWord t ▸ colWord_perm_finRange (colReverse t)

/-- `revColWord t` has no duplicate entries. -/
theorem nodup_revColWord (t : YoungTableau μ) : (revColWord t).Nodup :=
  (revColWord_perm_finRange t).nodup_iff.mpr (List.nodup_finRange μ.card)

/-- A `μ`-tableau is uniquely determined by its reverse column word. -/
theorem revColWord_injective : Function.Injective (revColWord (μ := μ)) := fun _ _ h ↦
  colReverse_injective <| colWord_injective <| by
    simpa only [colWord_colReverse_eq_revColWord] using h

/-- Sized relabeling $\sigma \cdot t$ of a `μ`-tableau `t` by `σ : Equiv.Perm (Fin n)` along
`h : μ.card = n`. -/
def relabelOfCard {μ : YoungDiagram} {n : ℕ} (h : μ.card = n) (σ : Equiv.Perm (Fin n))
    (t : YoungTableau μ) : YoungTableau μ :=
  YoungTableau.relabel ((finCongr h.symm).permCongr σ) t

/-- Defining equation for `relabelOfCard`. -/
theorem relabelOfCard_def {n : ℕ} (h : μ.card = n) (σ : Equiv.Perm (Fin n)) (t : YoungTableau μ) :
    relabelOfCard h σ t = YoungTableau.relabel ((finCongr h.symm).permCongr σ) t := by rfl

/-- Evaluating `relabelOfCard h σ t` at `c` applies `σ` via `Fin.cast`. -/
theorem relabelOfCard_apply {n : ℕ} (h : μ.card = n) (σ : Equiv.Perm (Fin n))
    (t : YoungTableau μ) (c : ↥μ.cells) :
    relabelOfCard h σ t c = Fin.cast h.symm (σ (Fin.cast h (t c))) := by simp [relabelOfCard_def]

/-- Numeric value of `relabelOfCard h σ t` at `c`. -/
@[simp, grind =]
theorem relabelOfCard_apply_val {n : ℕ} (h : μ.card = n) (σ : Equiv.Perm (Fin n))
    (t : YoungTableau μ) (c : ↥μ.cells) :
    (relabelOfCard h σ t c).val = (σ (Fin.cast h (t c))).val := by simp [relabelOfCard_def]

/-- Relabeling by `1 : Equiv.Perm (Fin n)` is the identity on tableaux. -/
@[simp, grind =]
theorem relabelOfCard_one {n : ℕ} (h : μ.card = n) (t : YoungTableau μ) :
    relabelOfCard h 1 t = t := Equiv.ext fun c ↦ by simp [relabelOfCard_def]

/-- Sized relabeling respects permutation multiplication. -/
@[simp, grind =]
theorem relabelOfCard_mul {n : ℕ} (h : μ.card = n) (σ τ : Equiv.Perm (Fin n)) (t : YoungTableau μ) :
    relabelOfCard h (σ * τ) t = relabelOfCard h σ (relabelOfCard h τ t) :=
  Equiv.ext fun c ↦ by simp [relabelOfCard_def]

/-- Composing two sized relabelings multiplies their permutations. -/
theorem relabelOfCard_relabelOfCard {n : ℕ} (h : μ.card = n) (σ τ : Equiv.Perm (Fin n))
    (t : YoungTableau μ) :
    relabelOfCard h σ (relabelOfCard h τ t) = relabelOfCard h (σ * τ) t :=
  (relabelOfCard_mul h σ τ t).symm

/-- Sized relabeling by `σ⁻¹` undoes sized relabeling by `σ`. -/
@[simp, grind =]
theorem relabelOfCard_inv_self {n : ℕ} (h : μ.card = n) (σ : Equiv.Perm (Fin n))
    (t : YoungTableau μ) : relabelOfCard h σ⁻¹ (relabelOfCard h σ t) = t := by
  rw [← relabelOfCard_mul, inv_mul_cancel, relabelOfCard_one]

/-- Sized relabeling by `σ` undoes sized relabeling by `σ⁻¹`. -/
@[simp, grind =]
theorem relabelOfCard_self_inv {n : ℕ} (h : μ.card = n) (σ : Equiv.Perm (Fin n))
    (t : YoungTableau μ) : relabelOfCard h σ (relabelOfCard h σ⁻¹ t) = t := by
  rw [← relabelOfCard_mul, mul_inv_cancel, relabelOfCard_one]

/-- When `h` is `rfl`, `relabelOfCard rfl σ t` coincides with `YoungTableau.relabel σ t`. -/
@[simp, grind =]
theorem relabelOfCard_rfl (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    relabelOfCard rfl σ t = YoungTableau.relabel σ t :=
  Equiv.ext fun c ↦ by simp [relabelOfCard_def]

/-- For a fixed permutation `σ`, `relabelOfCard h σ` is injective on tableaux. -/
theorem relabelOfCard_injective {n : ℕ} (h : μ.card = n) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (relabelOfCard h σ) := fun _ _ heq ↦ by
  simpa using congrArg (relabelOfCard h σ⁻¹) heq

/-- For a fixed tableau `t`, `σ ↦ relabelOfCard h σ t` is injective on `Equiv.Perm (Fin n)`. -/
theorem relabelOfCard_left_injective {n : ℕ} (h : μ.card = n) (t : YoungTableau μ) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ relabelOfCard h σ t) := by
  subst h; intro σ₁ σ₂ heq; refine Equiv.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := t.surjective x
  simpa [relabelOfCard_def] using Equiv.congr_fun heq c

/-- Any two `μ`-tableaux differ by a unique sized relabeling in `Equiv.Perm (Fin n)`. -/
theorem existsUnique_relabelOfCard_eq {n : ℕ} (h : μ.card = n) (t t' : YoungTableau μ) :
    ∃! σ : Equiv.Perm (Fin n), relabelOfCard h σ t = t' := by
  subst h
  exact ⟨YoungTableau.relabelPerm t t', by simp,
    fun σ hσ ↦ relabelOfCard_left_injective rfl t (hσ.trans (by simp))⟩

/-- Vertical column reflection commutes with `relabelOfCard`. -/
@[simp, grind =]
theorem colReverse_relabelOfCard {n : ℕ} (h : μ.card = n) (σ : Equiv.Perm (Fin n))
    (t : YoungTableau μ) :
    colReverse (relabelOfCard h σ t) = relabelOfCard h σ (colReverse t) := by
  simp [relabelOfCard_def]

/-! ### Column-superstandard and admissible standard Young tableaux -/

/-- Every entry of `StandardYoungTableau.colSuperstandard μ` in column `j₁` is strictly less than
every entry in a later column `j₂ > j₁`. -/
theorem colSuperstandard_lt_of_snd_lt {c₁ c₂ : ↥μ.cells} (h : c₁.1.2 < c₂.1.2) :
    StandardYoungTableau.colSuperstandard μ c₁ < StandardYoungTableau.colSuperstandard μ c₂ :=
  Fin.lt_def.mpr <| by
    rw [StandardYoungTableau.colSuperstandard_apply_val,
      StandardYoungTableau.colSuperstandard_apply_val]
    exact YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt
      (YoungDiagram.mem_transpose.mpr c₁.2) h

/-- `StandardYoungTableau.colSuperstandard μ` ($T_\mu$) has column word `List.finRange μ.card`. -/
@[simp, grind =]
theorem colWord_colSuperstandard (μ : YoungDiagram) :
    colWord (StandardYoungTableau.colSuperstandard μ).toTableau = List.finRange μ.card := by
  refine List.ext_getElem (by rw [length_colWord, List.length_finRange]) fun k hk₁ hk₂ ↦ ?_
  obtain ⟨c, hc⟩ := (StandardYoungTableau.colSuperstandard μ).surjective ⟨k, by simpa using hk₂⟩
  have hidx : YoungDiagram.readingIndex μ.transpose c.1.swap = k := by
    simpa only [StandardYoungTableau.colSuperstandard_apply_val] using congrArg Fin.val hc
  subst hidx; apply Fin.ext
  have hget := getElem_colWord_readingIndex_transpose
    (StandardYoungTableau.colSuperstandard μ).toTableau c
  rw [List.getElem_finRange, Fin.val_cast, hget, StandardYoungTableau.toTableau_apply, hc]

/-- A standard Young tableau equals `colSuperstandard μ` iff its column word is
`List.finRange μ.card`. -/
theorem eq_colSuperstandard_iff_colWord_eq_finRange (T : StandardYoungTableau μ) :
    T = StandardYoungTableau.colSuperstandard μ ↔ colWord T.toTableau = List.finRange μ.card := by
  refine ⟨fun h ↦ h ▸ colWord_colSuperstandard μ, fun h ↦ ?_⟩
  have htab := colWord_injective (h.trans (colWord_colSuperstandard μ).symm)
  exact StandardYoungTableau.ext fun c ↦ DFunLike.congr_fun htab c

/-- For any `σ : Equiv.Perm (Fin n)` with `h : μ.card = n`, the reverse column word of
`relabelOfCard h σ (colReverse (colSuperstandard μ).toTableau)` cast to `Fin n` is `List.ofFn σ`.
-/
@[simp, grind =]
theorem map_revColWord_relabelOfCard_colSuperstandard {n : ℕ} (h : μ.card = n)
    (σ : Equiv.Perm (Fin n)) :
    (revColWord (relabelOfCard h σ
        (colReverse (StandardYoungTableau.colSuperstandard μ).toTableau))).map (Fin.cast h) =
      List.ofFn σ := by
  subst h; simp [List.ofFn_eq_map]

/-- Entries of `colReverse Q.toTableau` strictly decrease down each column. -/
theorem colReverse_col_anti (Q : StandardYoungTableau μ)
    {i₁ i₂ j : ℕ} (h : i₁ < i₂) (hcell : (i₂, j) ∈ μ) :
    colReverse Q.toTableau ⟨(i₂, j), hcell⟩ <
      colReverse Q.toTableau ⟨(i₁, j), μ.up_left_mem h.le le_rfl hcell⟩ := by
  have hi₂ : i₂ < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hcell
  simp only [colReverse_apply, colReverseCellsEquiv_apply, StandardYoungTableau.toTableau_apply]
  exact Q.col_strict (by omega) (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))

/-- A standard Young tableau `Q` is **admissible** if the entries in its vertical column reflection
`colReverse Q.toTableau` ($Q^\uparrow$) strictly increase from left to right along every row. -/
def IsAdmissible (Q : StandardYoungTableau μ) : Prop :=
  ∀ ⦃i j₁ j₂ : ℕ⦄ (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
    colReverse Q.toTableau ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ <
      colReverse Q.toTableau ⟨(i, j₂), hcell⟩

/-- Defining equation for `IsAdmissible`. -/
theorem isAdmissible_def (Q : StandardYoungTableau μ) :
    IsAdmissible Q ↔ ∀ ⦃i j₁ j₂ : ℕ⦄ (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
      colReverse Q.toTableau ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ <
        colReverse Q.toTableau ⟨(i, j₂), hcell⟩ := by rfl

/-- Unfolding equivalence for `IsAdmissible`. -/
@[simp, grind =]
theorem isAdmissible_iff (Q : StandardYoungTableau μ) :
    IsAdmissible Q ↔ ∀ ⦃i j₁ j₂ : ℕ⦄ (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
      colReverse Q.toTableau ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ <
        colReverse Q.toTableau ⟨(i, j₂), hcell⟩ := by rfl

/-- Adjacent-column characterization of admissibility. -/
theorem isAdmissible_iff_succ (Q : StandardYoungTableau μ) :
    IsAdmissible Q ↔ ∀ ⦃i j : ℕ⦄ (hcell : (i, j + 1) ∈ μ),
      colReverse Q.toTableau ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) hcell⟩ <
        colReverse Q.toTableau ⟨(i, j + 1), hcell⟩ := by
  rw [isAdmissible_iff]
  refine ⟨fun h i j hcell ↦ h (Nat.lt_succ_self j) hcell, fun h i j₁ j₂ hj hcell ↦ ?_⟩
  induction j₂ with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ j₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact (ih hj' (μ.up_left_mem le_rfl (Nat.le_succ j₂) hcell)).trans (h hcell)
    · exact h hcell

/-- Bottom-justified ("gravity") characterization of admissibility: at every height `d` measured
upward from the bottom of each column, the entries of `Q` strictly increase across columns. -/
theorem isAdmissible_iff_gravity (Q : StandardYoungTableau μ) :
    IsAdmissible Q ↔ ∀ ⦃j₁ j₂ d : ℕ⦄ (hj : j₁ < j₂) (hd : d < μ.colLen j₂),
      Q ⟨(μ.colLen j₁ - 1 - d, j₁),
        YoungDiagram.mem_iff_lt_colLen.mpr (by have := μ.colLen_anti j₁ j₂ hj.le; omega)⟩ <
        Q ⟨(μ.colLen j₂ - 1 - d, j₂), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ := by
  rw [isAdmissible_iff]
  exact ⟨fun h _ _ _ hj hd ↦ by
      simpa only [colReverse_apply, colReverseCellsEquiv_apply,
        StandardYoungTableau.toTableau_apply] using h hj (YoungDiagram.mem_iff_lt_colLen.mpr hd),
    fun h _ _ _ hj hcell ↦ by
      simpa only [colReverse_apply, colReverseCellsEquiv_apply,
        StandardYoungTableau.toTableau_apply] using h hj (YoungDiagram.mem_iff_lt_colLen.mp hcell)⟩

/-- The column-superstandard tableau `colSuperstandard μ` ($T_\mu$) is admissible for every `μ`. -/
theorem isAdmissible_colSuperstandard (μ : YoungDiagram) :
    IsAdmissible (StandardYoungTableau.colSuperstandard μ) := by
  rw [isAdmissible_iff]
  intro _ _ _ hj _
  simp only [colReverse_apply, colReverseCellsEquiv_apply, StandardYoungTableau.toTableau_apply]
  exact colSuperstandard_lt_of_snd_lt hj

/-- Concrete negative benchmark: `rowSuperstandard` of shape `(2, 1)` is not admissible. -/
theorem not_isAdmissible_rowSuperstandard_two_one :
    ¬ IsAdmissible
        (StandardYoungTableau.rowSuperstandard (YoungDiagram.ofRowLens [2, 1] (by decide))) := by
  set μ := YoungDiagram.ofRowLens [2, 1] (by decide)
  have hrow0 : μ.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLens (hw := by decide) ⟨0, by decide⟩
  have h10 : ((1, 0) : ℕ × ℕ) ∈ μ := YoungDiagram.mem_ofRowLens.mpr ⟨by decide, by decide⟩
  have hn20 : ((2, 0) : ℕ × ℕ) ∉ μ := by simp [μ, YoungDiagram.mem_ofRowLens]
  have h01 : ((0, 1) : ℕ × ℕ) ∈ μ := YoungDiagram.mem_ofRowLens.mpr ⟨by decide, by decide⟩
  have hn11 : ((1, 1) : ℕ × ℕ) ∉ μ := by simp [μ, YoungDiagram.mem_ofRowLens]
  have hcol0 : μ.colLen 0 = 2 := by
    have := YoungDiagram.mem_iff_lt_colLen.mp h10
    have := mt YoungDiagram.mem_iff_lt_colLen.mpr hn20; omega
  have hcol1 : μ.colLen 1 = 1 := by
    have := YoungDiagram.mem_iff_lt_colLen.mp h01
    have := mt YoungDiagram.mem_iff_lt_colLen.mpr hn11; omega
  intro hadm
  have hlt := isAdmissible_def _ |>.mp hadm (i := 0) (j₁ := 0) (j₂ := 1) (by omega) h01
  simp only [colReverse_apply, colReverseCellsEquiv_apply, StandardYoungTableau.toTableau_apply,
    Fin.lt_def, StandardYoungTableau.rowSuperstandard_apply_val, hcol0, hcol1] at hlt
  change μ.readingIndex (1, 0) < μ.readingIndex (0, 1) at hlt
  rw [YoungDiagram.readingIndex_one_zero, YoungDiagram.readingIndex_zero, hrow0] at hlt; omega

/-- A Young diagram with `μ.colLen 0 = 3` and `2 ≤ μ.colLen 1` has at least `5` cells. -/
theorem five_le_card_of_colLen (hcol0 : μ.colLen 0 = 3) (hcol1 : 2 ≤ μ.colLen 1) :
    5 ≤ μ.card := by
  have hmem : ((1, 1) : ℕ × ℕ) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hlt := (StandardYoungTableau.colSuperstandard μ ⟨(1, 1), hmem⟩).isLt
  rw [StandardYoungTableau.colSuperstandard_apply_val, Prod.swap_prod_mk,
    YoungDiagram.readingIndex_def, Finset.sum_range_one, YoungDiagram.rowLen_transpose,
    hcol0] at hlt
  omega

private theorem colSuperstandard_eq_two_iff (hcol0 : μ.colLen 0 = 3) (c : ↥μ.cells) :
    (StandardYoungTableau.colSuperstandard μ c).val = 2 ↔ c.1 = (2, 0) := by
  rw [StandardYoungTableau.colSuperstandard_apply_val]; rcases c with ⟨⟨i, j⟩, hc⟩; dsimp only
  refine ⟨fun hval ↦ ?_, fun h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [YoungDiagram.readingIndex_zero]⟩
  rcases j with _ | j
  · simp only [Prod.swap_prod_mk, YoungDiagram.readingIndex_zero] at hval; exact Prod.ext hval rfl
  · exfalso; simp only [Prod.swap_prod_mk, YoungDiagram.readingIndex_def] at hval
    have hsum : 3 ≤ ∑ x ∈ Finset.range (j + 1), μ.transpose.rowLen x := by
      simpa only [Finset.sum_range_one, YoungDiagram.rowLen_transpose, hcol0] using
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega) :
          Finset.range 1 ⊆ Finset.range (j + 1)) (f := μ.transpose.rowLen)
    omega

private theorem colSuperstandard_eq_three_iff (hcol0 : μ.colLen 0 = 3) (c : ↥μ.cells) :
    (StandardYoungTableau.colSuperstandard μ c).val = 3 ↔ c.1 = (0, 1) := by
  rw [StandardYoungTableau.colSuperstandard_apply_val]; rcases c with ⟨⟨i, j⟩, hc⟩
  have hi : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
  dsimp only; refine ⟨fun hval ↦ ?_, fun h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp [YoungDiagram.readingIndex_one_zero, YoungDiagram.rowLen_transpose, hcol0]⟩
  rcases j with _ | _ | j
  · simp only [Prod.swap_prod_mk, YoungDiagram.readingIndex_zero] at hval; omega
  · rw [Prod.swap_prod_mk, YoungDiagram.readingIndex_def] at hval; dsimp only at hval
    rw [Finset.sum_range_one, YoungDiagram.rowLen_transpose, hcol0] at hval
    exact Prod.ext (by omega) rfl
  · exfalso; rw [Prod.swap_prod_mk, YoungDiagram.readingIndex_def] at hval; dsimp only at hval
    rw [Finset.sum_range_succ] at hval
    have hsum : 3 ≤ ∑ x ∈ Finset.range (j + 1), μ.transpose.rowLen x := by
      simpa only [Finset.sum_range_one, YoungDiagram.rowLen_transpose, hcol0] using
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega) :
          Finset.range 1 ⊆ Finset.range (j + 1)) (f := μ.transpose.rowLen)
    have hlast : 1 ≤ μ.transpose.rowLen (j + 1) := by
      rw [YoungDiagram.rowLen_transpose]
      have := μ.colLen_anti (j + 1) (j + 1 + 1) (by omega); omega
    omega

private theorem swap_two_three_colSuperstandard_lt (hcol0 : μ.colLen 0 = 3)
    (hcol1 : 2 ≤ μ.colLen 1) {c₁ c₂ : ↥μ.cells}
    (hnot23 : ¬ (c₁.1 = (2, 0) ∧ c₂.1 = (0, 1))) (hnot32 : ¬ (c₁.1 = (0, 1) ∧ c₂.1 = (2, 0)))
    (hlt : StandardYoungTableau.colSuperstandard μ c₁ <
        StandardYoungTableau.colSuperstandard μ c₂) :
    Equiv.swap ⟨2, Nat.lt_of_lt_of_le (by omega) (five_le_card_of_colLen hcol0 hcol1)⟩
        ⟨3, Nat.lt_of_lt_of_le (by omega) (five_le_card_of_colLen hcol0 hcol1)⟩
        (StandardYoungTableau.colSuperstandard μ c₁) <
      Equiv.swap ⟨2, Nat.lt_of_lt_of_le (by omega) (five_le_card_of_colLen hcol0 hcol1)⟩
        ⟨3, Nat.lt_of_lt_of_le (by omega) (five_le_card_of_colLen hcol0 hcol1)⟩
        (StandardYoungTableau.colSuperstandard μ c₂) := by
  have hn : 5 ≤ μ.card := five_le_card_of_colLen hcol0 hcol1
  have hval : ∀ x : Fin μ.card,
      (Equiv.swap ⟨2, Nat.lt_of_lt_of_le (by omega) hn⟩
          ⟨3, Nat.lt_of_lt_of_le (by omega) hn⟩ x).val =
        if x.val = 2 then 3 else if x.val = 3 then 2 else x.val := fun x ↦ by
    by_cases h2 : x = ⟨2, Nat.lt_of_lt_of_le (by omega) hn⟩
    · subst h2; simp
    · by_cases h3 : x = ⟨3, Nat.lt_of_lt_of_le (by omega) hn⟩
      · subst h3; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]
        simp [show x.val ≠ 2 from fun h ↦ h2 (Fin.ext h),
          show x.val ≠ 3 from fun h ↦ h3 (Fin.ext h)]
  have hn23 : ¬ ((StandardYoungTableau.colSuperstandard μ c₁).val = 2 ∧
      (StandardYoungTableau.colSuperstandard μ c₂).val = 3) := by
    rwa [colSuperstandard_eq_two_iff hcol0, colSuperstandard_eq_three_iff hcol0]
  have hn32 : ¬ ((StandardYoungTableau.colSuperstandard μ c₁).val = 3 ∧
      (StandardYoungTableau.colSuperstandard μ c₂).val = 2) := by
    rwa [colSuperstandard_eq_three_iff hcol0, colSuperstandard_eq_two_iff hcol0]
  have hlt' := Fin.lt_def.mp hlt
  simp only [Fin.lt_def, hval]; split_ifs <;> omega

/-- When `μ.colLen 0 = 3` and `2 ≤ μ.colLen 1`, the standard Young tableau obtained from
`colSuperstandard μ` by transposing the `0`-indexed entries `2` at `(2, 0)` and `3` at `(0, 1)`
(corresponding to the `1`-indexed entries `3` and `4` in `arXiv:2412.18058v1`). -/
noncomputable def colSuperstandardSwapTwoThree (μ : YoungDiagram) (hcol0 : μ.colLen 0 = 3)
    (hcol1 : 2 ≤ μ.colLen 1) : StandardYoungTableau μ where
  toTableau := YoungTableau.relabel
    (Equiv.swap ⟨2, Nat.lt_of_lt_of_le (by decide) (five_le_card_of_colLen hcol0 hcol1)⟩
      ⟨3, Nat.lt_of_lt_of_le (by decide) (five_le_card_of_colLen hcol0 hcol1)⟩)
    (StandardYoungTableau.colSuperstandard μ).toTableau
  row_strict' hj hcell := by
    simp only [YoungTableau.relabel_apply, StandardYoungTableau.toTableau_apply]
    exact swap_two_three_colSuperstandard_lt hcol0 hcol1
      (by simp only [Prod.mk.injEq]; omega) (by simp only [Prod.mk.injEq]; omega)
      ((StandardYoungTableau.colSuperstandard μ).row_strict hj hcell)
  col_strict' hi hcell := by
    simp only [YoungTableau.relabel_apply, StandardYoungTableau.toTableau_apply]
    exact swap_two_three_colSuperstandard_lt hcol0 hcol1
      (by simp only [Prod.mk.injEq]; omega) (by simp only [Prod.mk.injEq]; omega)
      ((StandardYoungTableau.colSuperstandard μ).col_strict hi hcell)

/-- Underlying tableau of `colSuperstandardSwapTwoThree` as a relabeling of `colSuperstandard`. -/
theorem toTableau_colSuperstandardSwapTwoThree (μ : YoungDiagram) (hcol0 : μ.colLen 0 = 3)
    (hcol1 : 2 ≤ μ.colLen 1) :
    (colSuperstandardSwapTwoThree μ hcol0 hcol1).toTableau =
      YoungTableau.relabel
        (Equiv.swap ⟨2, Nat.lt_of_lt_of_le (by omega) (five_le_card_of_colLen hcol0 hcol1)⟩
          ⟨3, Nat.lt_of_lt_of_le (by omega) (five_le_card_of_colLen hcol0 hcol1)⟩)
        (StandardYoungTableau.colSuperstandard μ).toTableau := by rfl

/-- Numeric entry of `colSuperstandardSwapTwoThree`: swaps `(2, 0) ↦ 3` and `(0, 1) ↦ 2`. -/
theorem colSuperstandardSwapTwoThree_apply_val (μ : YoungDiagram) (hcol0 : μ.colLen 0 = 3)
    (hcol1 : 2 ≤ μ.colLen 1) (c : ↥μ.cells) :
    (colSuperstandardSwapTwoThree μ hcol0 hcol1 c).val =
      if c.1 = (2, 0) then 3 else if c.1 = (0, 1) then 2
      else (StandardYoungTableau.colSuperstandard μ c).val := by
  have hn : 5 ≤ μ.card := five_le_card_of_colLen hcol0 hcol1
  rw [← StandardYoungTableau.toTableau_apply, toTableau_colSuperstandardSwapTwoThree,
    YoungTableau.relabel_apply, StandardYoungTableau.toTableau_apply]
  by_cases hc20 : c.1 = (2, 0)
  · simp [hc20, show StandardYoungTableau.colSuperstandard μ c =
        ⟨2, Nat.lt_of_lt_of_le (by omega) hn⟩ from
      Fin.ext ((colSuperstandard_eq_two_iff hcol0 c).mpr hc20)]
  · by_cases hc01 : c.1 = (0, 1)
    · simp [hc01, show StandardYoungTableau.colSuperstandard μ c =
          ⟨3, Nat.lt_of_lt_of_le (by omega) hn⟩ from
        Fin.ext ((colSuperstandard_eq_three_iff hcol0 c).mpr hc01)]
    · rw [Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hc20 ((colSuperstandard_eq_two_iff hcol0 c).mp (congrArg Fin.val h)))
        (fun h ↦ hc01 ((colSuperstandard_eq_three_iff hcol0 c).mp (congrArg Fin.val h)))]
      simp [hc20, hc01]

/-- Away from `(2, 0)` and `(0, 1)`, `colSuperstandardSwapTwoThree` equals `colSuperstandard`. -/
theorem colSuperstandardSwapTwoThree_apply_of_ne (μ : YoungDiagram) (hcol0 : μ.colLen 0 = 3)
    (hcol1 : 2 ≤ μ.colLen 1) (c : ↥μ.cells) (h20 : c.1 ≠ (2, 0)) (h01 : c.1 ≠ (0, 1)) :
    colSuperstandardSwapTwoThree μ hcol0 hcol1 c = StandardYoungTableau.colSuperstandard μ c := by
  apply Fin.ext; rw [colSuperstandardSwapTwoThree_apply_val]; simp [h20, h01]

/-- When `μ.colLen 0 = 3` and `2 ≤ μ.colLen 1`, `colSuperstandardSwapTwoThree μ hcol0 hcol1` is
admissible. -/
theorem isAdmissible_colSuperstandardSwapTwoThree (μ : YoungDiagram) (hcol0 : μ.colLen 0 = 3)
    (hcol1 : 2 ≤ μ.colLen 1) : IsAdmissible (colSuperstandardSwapTwoThree μ hcol0 hcol1) := by
  rw [isAdmissible_iff]
  intro i j₁ j₂ hj hcell
  rw [toTableau_colSuperstandardSwapTwoThree]
  simp only [colReverse_relabel, YoungTableau.relabel_apply, colReverse_apply,
    StandardYoungTableau.toTableau_apply]
  refine swap_two_three_colSuperstandard_lt hcol0 hcol1 ?_ ?_
    (isAdmissible_def _ |>.mp (isAdmissible_colSuperstandard μ) hj hcell) <;>
    simp only [colReverseCellsEquiv_apply, Prod.mk.injEq] <;>
    rintro ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ <;> omega

end TableauWords

end Papers.arxiv_2412_18058
