module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v1, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06249.Cubes

/-!
# Cube Neighborhoods, Finite-Volume Truncations, Non-Overlap, and Extremal Blocks

Neighborhood sets (`intersectBlocks`, `blocksAbove`, `blocksBelow`, and starred/set variants),
explicit bijections onto `ℕ`, constructive finite-scale truncations `truncBlocksBelow`, the
non-overlapping configuration event `IsNonOverlap` (`Δ`), and inclusion-minimal/maximal block
projections `minBlocks` and `maxBlocks` on `HierCube d`.

## Main declarations

* `Papers.arxiv_2406_06249.intersectBlocks`, `Papers.arxiv_2406_06249.intersectBlocksStrict`,
  `Papers.arxiv_2406_06249.blocksAbove`, `Papers.arxiv_2406_06249.blocksStrictAbove`,
  `Papers.arxiv_2406_06249.blocksBelow`, `Papers.arxiv_2406_06249.blocksStrictBelow`, and
  their `*Set` unions over `S : Set (HierCube d)`.
* `Papers.arxiv_2406_06249.blocksAboveEquivNat`,
  `Papers.arxiv_2406_06249.blocksStrictAboveEquivNat`: explicit bijections along ancestor rays.
* `Papers.arxiv_2406_06249.truncBlocksBelow`: constructive finset truncation below scale `n`,
  yielding finiteness of `blocksBelow Λ ∩ scaleBlocks d j` and `blocksAbove B ∩ blocksBelow Λ`.
* `Papers.arxiv_2406_06249.IsNonOverlap`, `Papers.arxiv_2406_06249.measurableSet_isNonOverlap`:
  the non-overlapping configuration event `Δ` and its neighborhood characterizations.
* `Papers.arxiv_2406_06249.minBlocks`, `Papers.arxiv_2406_06249.maxBlocks`,
  `Papers.arxiv_2406_06249.measurable_maxBlocks`: minimal and maximal block projections.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249`), Sections 2.1 ($\mathbb{I}_B$, $\Delta$) and 3.1
($\mathbb{A}_B$, $\mathbb{B}_B$, starred neighborhoods, $\min$, $\max$, $\mathbb{B}_\Lambda^{(n)}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open MeasureTheory Set

section Neighborhoods

/-- The set of hierarchical dyadic cubes intersecting `B` (`𝕀_B`). -/
def intersectBlocks {d : ℕ} (B : HierCube d) : Set (HierCube d) := {B' | ¬Disjoint B'.toSet B.toSet}

theorem intersectBlocks_def {d : ℕ} (B : HierCube d) :
    intersectBlocks B = {B' | ¬Disjoint B'.toSet B.toSet} := by rw [intersectBlocks]

@[simp, grind =] theorem mem_intersectBlocks {d : ℕ} {B B' : HierCube d} :
    B' ∈ intersectBlocks B ↔ ¬Disjoint B'.toSet B.toSet := Iff.rfl

/-- The set of hierarchical dyadic cubes strictly intersecting `B`, excluding `B` (`𝕀_B^*`). -/
def intersectBlocksStrict {d : ℕ} (B : HierCube d) : Set (HierCube d) := intersectBlocks B \ {B}

theorem intersectBlocksStrict_def {d : ℕ} (B : HierCube d) :
    intersectBlocksStrict B = intersectBlocks B \ {B} := by rw [intersectBlocksStrict]

@[simp, grind =] theorem mem_intersectBlocksStrict {d : ℕ} {B B' : HierCube d} :
    B' ∈ intersectBlocksStrict B ↔ ¬Disjoint B'.toSet B.toSet ∧ B' ≠ B := Iff.rfl

/-- The union of `intersectBlocks B` over `B ∈ S` (`𝕀_S`). -/
def intersectBlocksSet {d : ℕ} (S : Set (HierCube d)) : Set (HierCube d) :=
  ⋃ B ∈ S, intersectBlocks B

theorem intersectBlocksSet_def {d : ℕ} (S : Set (HierCube d)) :
    intersectBlocksSet S = ⋃ B ∈ S, intersectBlocks B := by rw [intersectBlocksSet]

@[simp, grind =] theorem mem_intersectBlocksSet {d : ℕ} {S : Set (HierCube d)} {B' : HierCube d} :
    B' ∈ intersectBlocksSet S ↔ ∃ B ∈ S, ¬Disjoint B'.toSet B.toSet := by
  simp only [intersectBlocksSet_def, mem_iUnion, mem_intersectBlocks, exists_prop]

/-- The union of `intersectBlocksStrict B` over `B ∈ S` (`𝕀_S^*`). -/
def intersectBlocksStrictSet {d : ℕ} (S : Set (HierCube d)) : Set (HierCube d) :=
  ⋃ B ∈ S, intersectBlocksStrict B

theorem intersectBlocksStrictSet_def {d : ℕ} (S : Set (HierCube d)) :
    intersectBlocksStrictSet S = ⋃ B ∈ S, intersectBlocksStrict B := by
  rw [intersectBlocksStrictSet]

@[simp, grind =]
theorem mem_intersectBlocksStrictSet {d : ℕ} {S : Set (HierCube d)} {B' : HierCube d} :
    B' ∈ intersectBlocksStrictSet S ↔ ∃ B ∈ S, ¬Disjoint B'.toSet B.toSet ∧ B' ≠ B := by
  simp only [intersectBlocksStrictSet_def, mem_iUnion, mem_intersectBlocksStrict, exists_prop]

section PosDim

variable {d : ℕ} [NeZero d]

/-- The set of cubes containing `B`, including `B` (`𝔸_B`). -/
def blocksAbove (B : HierCube d) : Set (HierCube d) := {B' | B ≤ B'}

theorem blocksAbove_def (B : HierCube d) : blocksAbove B = {B' | B ≤ B'} := by rw [blocksAbove]

@[simp, grind =] theorem mem_blocksAbove {B B' : HierCube d} : B' ∈ blocksAbove B ↔ B ≤ B' :=
  Iff.rfl

/-- The set of cubes strictly containing `B` (`𝔸_B^*`). -/
def blocksStrictAbove (B : HierCube d) : Set (HierCube d) := {B' | B < B'}

theorem blocksStrictAbove_def (B : HierCube d) : blocksStrictAbove B = {B' | B < B'} := by
  rw [blocksStrictAbove]

@[simp, grind =] theorem mem_blocksStrictAbove {B B' : HierCube d} :
    B' ∈ blocksStrictAbove B ↔ B < B' := Iff.rfl

/-- `blocksStrictAbove B` equals `blocksAbove B \ {B}`. -/
theorem blocksStrictAbove_eq_sdiff (B : HierCube d) :
    blocksStrictAbove B = blocksAbove B \ {B} := by
  ext B'; simp [lt_iff_le_and_ne, eq_comm]

/-- The cubes strictly above `B` are precisely the cubes above `B.parent`. -/
theorem blocksStrictAbove_eq_blocksAbove_parent (B : HierCube d) :
    blocksStrictAbove B = blocksAbove B.parent := by
  ext B'; simp only [mem_blocksStrictAbove, mem_blocksAbove]
  exact ⟨HierCube.parent_le_of_lt, lt_of_lt_of_le B.lt_parent⟩

/-- The set of cubes contained in `B`, including `B` (`𝔹_B`). -/
def blocksBelow (B : HierCube d) : Set (HierCube d) := {B' | B' ≤ B}

theorem blocksBelow_def (B : HierCube d) : blocksBelow B = {B' | B' ≤ B} := by rw [blocksBelow]

@[simp, grind =] theorem mem_blocksBelow {B B' : HierCube d} : B' ∈ blocksBelow B ↔ B' ≤ B :=
  Iff.rfl

/-- The set of cubes strictly contained in `B` (`𝔹_B^*`). -/
def blocksStrictBelow (B : HierCube d) : Set (HierCube d) := {B' | B' < B}

theorem blocksStrictBelow_def (B : HierCube d) : blocksStrictBelow B = {B' | B' < B} := by
  rw [blocksStrictBelow]

@[simp, grind =] theorem mem_blocksStrictBelow {B B' : HierCube d} :
    B' ∈ blocksStrictBelow B ↔ B' < B := Iff.rfl

/-- `blocksStrictBelow B` equals `blocksBelow B \ {B}`. -/
theorem blocksStrictBelow_eq_sdiff (B : HierCube d) :
    blocksStrictBelow B = blocksBelow B \ {B} := by
  ext B'; simp [lt_iff_le_and_ne]

/-- The union of `blocksAbove B` over `B ∈ S` (`𝔸_S`). -/
def blocksAboveSet (S : Set (HierCube d)) : Set (HierCube d) := ⋃ B ∈ S, blocksAbove B

theorem blocksAboveSet_def (S : Set (HierCube d)) :
    blocksAboveSet S = ⋃ B ∈ S, blocksAbove B := by rw [blocksAboveSet]

@[simp, grind =] theorem mem_blocksAboveSet {S : Set (HierCube d)} {B' : HierCube d} :
    B' ∈ blocksAboveSet S ↔ ∃ B ∈ S, B ≤ B' := by
  simp only [blocksAboveSet_def, mem_iUnion, mem_blocksAbove, exists_prop]

/-- The union of `blocksStrictAbove B` over `B ∈ S` (`𝔸_S^*`). -/
def blocksStrictAboveSet (S : Set (HierCube d)) : Set (HierCube d) :=
  ⋃ B ∈ S, blocksStrictAbove B

theorem blocksStrictAboveSet_def (S : Set (HierCube d)) :
    blocksStrictAboveSet S = ⋃ B ∈ S, blocksStrictAbove B := by rw [blocksStrictAboveSet]

@[simp, grind =] theorem mem_blocksStrictAboveSet {S : Set (HierCube d)} {B' : HierCube d} :
    B' ∈ blocksStrictAboveSet S ↔ ∃ B ∈ S, B < B' := by
  simp only [blocksStrictAboveSet_def, mem_iUnion, mem_blocksStrictAbove, exists_prop]

/-- The union of `blocksBelow B` over `B ∈ S` (`𝔹_S`). -/
def blocksBelowSet (S : Set (HierCube d)) : Set (HierCube d) := ⋃ B ∈ S, blocksBelow B

theorem blocksBelowSet_def (S : Set (HierCube d)) :
    blocksBelowSet S = ⋃ B ∈ S, blocksBelow B := by rw [blocksBelowSet]

@[simp, grind =] theorem mem_blocksBelowSet {S : Set (HierCube d)} {B' : HierCube d} :
    B' ∈ blocksBelowSet S ↔ ∃ B ∈ S, B' ≤ B := by
  simp only [blocksBelowSet_def, mem_iUnion, mem_blocksBelow, exists_prop]

/-- The union of `blocksStrictBelow B` over `B ∈ S` (`𝔹_S^*`). -/
def blocksStrictBelowSet (S : Set (HierCube d)) : Set (HierCube d) :=
  ⋃ B ∈ S, blocksStrictBelow B

theorem blocksStrictBelowSet_def (S : Set (HierCube d)) :
    blocksStrictBelowSet S = ⋃ B ∈ S, blocksStrictBelow B := by rw [blocksStrictBelowSet]

@[simp, grind =] theorem mem_blocksStrictBelowSet {S : Set (HierCube d)} {B' : HierCube d} :
    B' ∈ blocksStrictBelowSet S ↔ ∃ B ∈ S, B' < B := by
  simp only [blocksStrictBelowSet_def, mem_iUnion, mem_blocksStrictBelow, exists_prop]

/-- A cube intersects `B` if and only if it lies above or below `B`. -/
theorem intersectBlocks_eq_union_above_below (B : HierCube d) :
    intersectBlocks B = blocksAbove B ∪ blocksBelow B := by
  ext B'; simp only [mem_intersectBlocks, mem_union, mem_blocksAbove, mem_blocksBelow]
  rw [not_disjoint_iff_comparable, or_comm]

/-- A cube strictly intersects `B` if and only if it lies strictly above or strictly below `B`. -/
theorem intersectBlocksStrict_eq_union_strictAbove_strictBelow (B : HierCube d) :
    intersectBlocksStrict B = blocksStrictAbove B ∪ blocksStrictBelow B := by
  ext B'
  simp only [mem_intersectBlocksStrict, mem_union, mem_blocksStrictAbove, mem_blocksStrictBelow]
  rw [disjoint_comm, not_disjoint_iff_comparable]
  exact ⟨fun ⟨h, hne⟩ ↦ h.elim (fun h₁ ↦ Or.inl (lt_of_le_of_ne h₁ hne.symm))
    (fun h₂ ↦ Or.inr (lt_of_le_of_ne h₂ hne)),
    fun h ↦ h.elim (fun h₁ ↦ ⟨Or.inl h₁.le, h₁.ne'⟩) (fun h₂ ↦ ⟨Or.inr h₂.le, h₂.ne⟩)⟩

/-- `intersectBlocksSet S` decomposes as `blocksAboveSet S ∪ blocksBelowSet S`. -/
theorem intersectBlocksSet_eq_union_above_below (S : Set (HierCube d)) :
    intersectBlocksSet S = blocksAboveSet S ∪ blocksBelowSet S := by
  ext B'
  simp only [mem_intersectBlocksSet, mem_union, mem_blocksAboveSet, mem_blocksBelowSet,
    not_disjoint_iff_comparable]
  exact ⟨fun ⟨B, hB, h⟩ ↦ h.elim (fun h₁ ↦ Or.inr ⟨B, hB, h₁⟩) (fun h₂ ↦ Or.inl ⟨B, hB, h₂⟩),
    fun h ↦ h.elim (fun ⟨B, hB, h₁⟩ ↦ ⟨B, hB, Or.inr h₁⟩) (fun ⟨B, hB, h₂⟩ ↦ ⟨B, hB, Or.inl h₂⟩)⟩

/-- `intersectBlocksStrictSet S` decomposes as
`blocksStrictAboveSet S ∪ blocksStrictBelowSet S`. -/
theorem intersectBlocksStrictSet_eq_union_strictAbove_strictBelow (S : Set (HierCube d)) :
    intersectBlocksStrictSet S = blocksStrictAboveSet S ∪ blocksStrictBelowSet S := by
  ext B'
  simp only [mem_intersectBlocksStrictSet, mem_union, mem_blocksStrictAboveSet,
    mem_blocksStrictBelowSet, not_disjoint_iff_comparable]
  constructor
  · rintro ⟨B, hB, h | h, hne⟩
    · exact Or.inr ⟨B, hB, lt_of_le_of_ne h hne⟩
    · exact Or.inl ⟨B, hB, lt_of_le_of_ne h hne.symm⟩
  · rintro (⟨B, hB, h⟩ | ⟨B, hB, h⟩)
    · exact ⟨B, hB, Or.inr h.le, h.ne'⟩
    · exact ⟨B, hB, Or.inl h.le, h.ne⟩

/-- Cubes strictly above `B` are disjoint from cubes below `B`. -/
theorem disjoint_blocksStrictAbove_blocksBelow (B : HierCube d) :
    Disjoint (blocksStrictAbove B) (blocksBelow B) := by
  rw [Set.disjoint_left]; intro B' h₁ h₂
  simp only [mem_blocksStrictAbove, mem_blocksBelow] at h₁ h₂; exact not_lt_of_ge h₂ h₁

/-- Cubes above `B` are disjoint from cubes strictly below `B`. -/
theorem disjoint_blocksAbove_blocksStrictBelow (B : HierCube d) :
    Disjoint (blocksAbove B) (blocksStrictBelow B) := by
  rw [Set.disjoint_left]; intro B' h₁ h₂
  simp only [mem_blocksAbove, mem_blocksStrictBelow] at h₁ h₂; exact not_lt_of_ge h₁ h₂

/-- Explicit bijection between `blocksAbove B` and `ℕ`, indexing ancestors by scale offset. -/
def blocksAboveEquivNat (B : HierCube d) : blocksAbove B ≃ ℕ where
  toFun B' := (B'.1.scale - B.scale).toNat
  invFun n := ⟨B.iterParent n, B.le_iterParent n⟩
  left_inv B' := Subtype.ext (HierCube.iterParent_eq_of_le B'.2)
  right_inv n := by simp only [HierCube.iterParent_scale]; omega

@[simp] theorem blocksAboveEquivNat_apply (B : HierCube d) (B' : blocksAbove B) :
    blocksAboveEquivNat B B' = (B'.1.scale - B.scale).toNat := by rw [blocksAboveEquivNat]; rfl

@[simp] theorem blocksAboveEquivNat_symm_apply (B : HierCube d) (n : ℕ) :
    ((blocksAboveEquivNat B).symm n : HierCube d) = B.iterParent n := by
  rw [blocksAboveEquivNat]; rfl

/-- Explicit bijection between `blocksStrictAbove B` and `ℕ`. -/
def blocksStrictAboveEquivNat (B : HierCube d) : blocksStrictAbove B ≃ ℕ where
  toFun B' := (B'.1.scale - B.scale - 1).toNat
  invFun n := ⟨B.iterParent (n + 1), by
    rw [mem_blocksStrictAbove, lt_iff_le_and_ne]
    refine ⟨B.le_iterParent (n + 1), fun h ↦ ?_⟩
    have hs := congrArg HierCube.scale h; simp only [HierCube.iterParent_scale] at hs; omega⟩
  left_inv B' := by
    apply Subtype.ext; dsimp only
    have hs : B.scale < B'.1.scale := scale_lt_of_lt B'.2
    have hnat : (B'.1.scale - B.scale - 1).toNat + 1 = (B'.1.scale - B.scale).toNat := by omega
    rw [hnat]; exact HierCube.iterParent_eq_of_le B'.2.le
  right_inv n := by dsimp only; simp only [HierCube.iterParent_scale]; omega

@[simp] theorem blocksStrictAboveEquivNat_apply (B : HierCube d) (B' : blocksStrictAbove B) :
    blocksStrictAboveEquivNat B B' = (B'.1.scale - B.scale - 1).toNat := by
  rw [blocksStrictAboveEquivNat]; rfl

@[simp] theorem blocksStrictAboveEquivNat_symm_apply (B : HierCube d) (n : ℕ) :
    ((blocksStrictAboveEquivNat B).symm n : HierCube d) = B.iterParent (n + 1) := by
  rw [blocksStrictAboveEquivNat]; rfl

end PosDim

end Neighborhoods

section Truncation

variable {d : ℕ} [NeZero d]

private lemma mem_iterate_children {Λ B : HierCube d} {k : ℕ} :
    B ∈ Nat.iterate (fun s : Finset (HierCube d) ↦ s.biUnion HierCube.children) k {Λ} ↔
      B ≤ Λ ∧ B.scale = Λ.scale - k := by
  induction k generalizing B with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton, Nat.cast_zero, sub_zero]
    exact ⟨by rintro rfl; exact ⟨le_rfl, rfl⟩, fun ⟨hle, hs⟩ ↦ eq_of_le_of_scale_eq hle hs⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [Finset.mem_biUnion, HierCube.mem_children, ih]
    constructor
    · rintro ⟨C, ⟨hCΛ, hCs⟩, rfl⟩
      refine ⟨B.le_parent.trans hCΛ, ?_⟩; simp only [HierCube.parent_scale] at hCs; omega
    · rintro ⟨hBΛ, hBs⟩
      have hBlt : B < Λ := lt_of_le_of_ne hBΛ fun h ↦ by rw [h] at hBs; omega
      refine ⟨B.parent, ⟨HierCube.parent_le_of_lt hBlt, ?_⟩, rfl⟩
      simp only [HierCube.parent_scale]; omega

omit [NeZero d] in
/-- The finite set of hierarchical dyadic cubes below `Λ` whose scale is at least `n`. -/
def truncBlocksBelow (Λ : HierCube d) (n : ℤ) : Finset (HierCube d) :=
  if n ≤ Λ.scale then
    (Finset.range ((Λ.scale - n).toNat + 1)).biUnion fun k ↦
      Nat.iterate (fun s : Finset (HierCube d) ↦ s.biUnion HierCube.children) k {Λ}
  else ∅

omit [NeZero d] in
theorem truncBlocksBelow_def (Λ : HierCube d) (n : ℤ) :
    truncBlocksBelow Λ n =
      if n ≤ Λ.scale then
        (Finset.range ((Λ.scale - n).toNat + 1)).biUnion fun k ↦
          Nat.iterate (fun s : Finset (HierCube d) ↦ s.biUnion HierCube.children) k {Λ}
      else ∅ := by rw [truncBlocksBelow]

@[simp, grind =]
theorem mem_truncBlocksBelow {Λ B : HierCube d} {n : ℤ} :
    B ∈ truncBlocksBelow Λ n ↔ B ≤ Λ ∧ n ≤ B.scale := by
  rw [truncBlocksBelow_def]
  split_ifs with hn
  · simp only [Finset.mem_biUnion, Finset.mem_range, mem_iterate_children]
    exact ⟨fun ⟨_, hk, hBΛ, hBs⟩ ↦ ⟨hBΛ, by omega⟩, fun ⟨hBΛ, hnB⟩ ↦
      ⟨(Λ.scale - B.scale).toNat, by have := scale_le_of_le hBΛ; omega, hBΛ,
        by have := scale_le_of_le hBΛ; omega⟩⟩
  · simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun hBΛ hnB ↦ hn (hnB.trans (scale_le_of_le hBΛ))

/-- When `Λ.scale < n`, `truncBlocksBelow Λ n` is empty. -/
theorem truncBlocksBelow_eq_empty_of_lt {Λ : HierCube d} {n : ℤ} (h : Λ.scale < n) :
    truncBlocksBelow Λ n = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hB ↦ by
    have := scale_le_of_le (mem_truncBlocksBelow.1 hB).1
    have := (mem_truncBlocksBelow.1 hB).2; omega

/-- There are only finitely many cubes below `Λ` at any given scale `j`. -/
theorem blocksBelow_inter_scale_finite (Λ : HierCube d) (j : ℤ) :
    (blocksBelow Λ ∩ scaleBlocks d j).Finite := by
  refine (truncBlocksBelow Λ j).finite_toSet.subset fun B hB ↦ ?_
  simp only [mem_inter_iff, mem_blocksBelow, mem_scaleBlocks] at hB
  simp only [Finset.mem_coe, mem_truncBlocksBelow]; exact ⟨hB.1, hB.2.ge⟩

/-- There are only finitely many cubes lying between `B` and `Λ`. -/
theorem blocksAbove_inter_blocksBelow_finite (B Λ : HierCube d) :
    (blocksAbove B ∩ blocksBelow Λ).Finite := by
  refine (truncBlocksBelow Λ B.scale).finite_toSet.subset fun B' hB' ↦ ?_
  simp only [mem_inter_iff, mem_blocksAbove, mem_blocksBelow] at hB'
  simp only [Finset.mem_coe, mem_truncBlocksBelow]; exact ⟨hB'.2, scale_le_of_le hB'.1⟩

/-- The interval `blocksAbove B ∩ blocksBelow Λ` as a filtered finite set. -/
theorem blocksAbove_inter_blocksBelow_eq_filter (B Λ : HierCube d) :
    blocksAbove B ∩ blocksBelow Λ = ↑((truncBlocksBelow Λ B.scale).filter fun B' ↦ B ≤ B') := by
  ext B'
  simp only [mem_inter_iff, mem_blocksAbove, mem_blocksBelow, Finset.mem_coe, Finset.mem_filter,
    mem_truncBlocksBelow]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₂, scale_le_of_le h₁⟩, h₁⟩, fun ⟨⟨h₂, _⟩, h₁⟩ ↦ ⟨h₁, h₂⟩⟩

end Truncation

section NonOverlap

/-- A configuration `S : Set (HierCube d)` is non-overlapping (`Δ`) if its blocks have pairwise
disjoint realizations. -/
def IsNonOverlap {d : ℕ} (S : Set (HierCube d)) : Prop := S.PairwiseDisjoint HierCube.toSet

theorem isNonOverlap_def {d : ℕ} (S : Set (HierCube d)) :
    IsNonOverlap S ↔ S.PairwiseDisjoint HierCube.toSet := Iff.rfl

theorem isNonOverlap_iff {d : ℕ} {S : Set (HierCube d)} :
    IsNonOverlap S ↔ ∀ B ∈ S, ∀ B' ∈ S, B ≠ B' → Disjoint B.toSet B'.toSet := Iff.rfl

/-- `IsNonOverlap S` holds if and only if `S` is disjoint from `intersectBlocksStrictSet S`. -/
theorem isNonOverlap_iff_disjoint_intersectBlocksStrictSet {d : ℕ} {S : Set (HierCube d)} :
    IsNonOverlap S ↔ Disjoint S (intersectBlocksStrictSet S) := by
  rw [isNonOverlap_iff, Set.disjoint_left]
  constructor
  · intro h B' hB'S hB'I
    obtain ⟨B, hBS, hnd, hne⟩ := mem_intersectBlocksStrictSet.1 hB'I
    exact hnd (h B' hB'S B hBS hne)
  · intro h B hBS B' hB'S hne; by_contra hnd
    exact h hB'S (mem_intersectBlocksStrictSet.2 ⟨B, hBS, fun hd ↦ hnd hd.symm, hne.symm⟩)

/-- The empty configuration is non-overlapping. -/
theorem isNonOverlap_empty (d : ℕ) : IsNonOverlap (∅ : Set (HierCube d)) := fun _ h ↦ False.elim h

/-- Every singleton configuration is non-overlapping. -/
theorem isNonOverlap_singleton {d : ℕ} (B : HierCube d) : IsNonOverlap {B} :=
  Set.pairwiseDisjoint_singleton _ _

/-- A pair `{B, B'}` is non-overlapping if and only if `B = B'` or `B` and `B'` are disjoint. -/
theorem isNonOverlap_pair {d : ℕ} {B B' : HierCube d} :
    IsNonOverlap {B, B'} ↔ B = B' ∨ Disjoint B.toSet B'.toSet := by
  rw [isNonOverlap_def, Set.pairwiseDisjoint_insert]
  constructor
  · rintro ⟨_, h⟩
    by_cases heq : B = B'
    · exact Or.inl heq
    · exact Or.inr (h B' (mem_singleton B') heq)
  · rintro (rfl | hdisj)
    · refine ⟨Set.pairwiseDisjoint_singleton _ _, fun _ h _ ↦ ?_⟩; subst h; contradiction
    · refine ⟨Set.pairwiseDisjoint_singleton _ _, fun C hC _ ↦ ?_⟩
      rw [mem_singleton_iff] at hC; subst hC; exact hdisj

/-- Distinct cubes `{B, B'}` are non-overlapping if and only if their sets are disjoint. -/
theorem isNonOverlap_pair_iff_disjoint {d : ℕ} {B B' : HierCube d} (hne : B ≠ B') :
    IsNonOverlap {B, B'} ↔ Disjoint B.toSet B'.toSet := by
  rw [isNonOverlap_pair]; exact or_iff_right hne

/-- Inserting `B` preserves `IsNonOverlap` iff `B` is disjoint from every other block in `S`. -/
theorem isNonOverlap_insert {d : ℕ} {B : HierCube d} {S : Set (HierCube d)} :
    IsNonOverlap (insert B S) ↔ IsNonOverlap S ∧ ∀ B' ∈ S, B ≠ B' → Disjoint B.toSet B'.toSet :=
  Set.pairwiseDisjoint_insert

/-- Inserting a fresh block `B ∉ S` preserves `IsNonOverlap` iff `S` is disjoint from
`intersectBlocks B`. -/
theorem isNonOverlap_insert_of_notMem {d : ℕ} {B : HierCube d} {S : Set (HierCube d)}
    (hB : B ∉ S) :
    IsNonOverlap (insert B S) ↔ IsNonOverlap S ∧ Disjoint S (intersectBlocks B) := by
  rw [isNonOverlap_insert, Set.disjoint_left]
  refine and_congr_right fun _ ↦ ⟨fun h B' hB' hI ↦ ?_, fun h B' hB' _ ↦ ?_⟩
  · exact (mem_intersectBlocks.1 hI) (h B' hB' (fun heq ↦ hB (heq ▸ hB'))).symm
  · by_contra hnd; exact h hB' (mem_intersectBlocks.2 fun hd ↦ hnd hd.symm)

/-- Subsets of non-overlapping configurations are non-overlapping. -/
theorem isNonOverlap_subset {d : ℕ} {S T : Set (HierCube d)} (hST : S ⊆ T)
    (hT : IsNonOverlap T) : IsNonOverlap S := hT.subset hST

/-- The non-overlap event `Δ` is measurable in `Set (HierCube d)`. -/
theorem measurableSet_isNonOverlap (d : ℕ) :
    MeasurableSet {S : Set (HierCube d) | IsNonOverlap S} :=
  measurableSet_setOfPred.2 <| Measurable.forall fun B ↦ .imp (measurable_set_mem B)
    (.forall fun B' ↦ .imp (measurable_set_mem B') (.imp measurable_const measurable_const))

section PosDim

variable {d : ℕ} [NeZero d]

/-- In positive dimension, `IsNonOverlap S` holds iff `S` is disjoint from
`blocksStrictAboveSet S`. -/
theorem isNonOverlap_iff_disjoint_blocksStrictAboveSet {S : Set (HierCube d)} :
    IsNonOverlap S ↔ Disjoint S (blocksStrictAboveSet S) := by
  rw [isNonOverlap_iff, Set.disjoint_left]
  constructor
  · intro h B' hB'S hB'A
    obtain ⟨B, hBS, hlt⟩ := mem_blocksStrictAboveSet.1 hB'A
    exact not_disjoint_iff_comparable.2 (Or.inl hlt.le) (h B hBS B' hB'S hlt.ne)
  · intro h B hBS B' hB'S hne; by_contra hnd
    rcases not_disjoint_iff_comparable.1 hnd with hle | hle
    · exact h hB'S (mem_blocksStrictAboveSet.2 ⟨B, hBS, lt_of_le_of_ne hle hne⟩)
    · exact h hBS (mem_blocksStrictAboveSet.2 ⟨B', hB'S, lt_of_le_of_ne hle hne.symm⟩)

/-- In positive dimension, `IsNonOverlap S` holds iff `S` is disjoint from
`blocksStrictBelowSet S`. -/
theorem isNonOverlap_iff_disjoint_blocksStrictBelowSet {S : Set (HierCube d)} :
    IsNonOverlap S ↔ Disjoint S (blocksStrictBelowSet S) := by
  rw [isNonOverlap_iff, Set.disjoint_left]
  constructor
  · intro h B hBS hBA
    obtain ⟨B', hB'S, hlt⟩ := mem_blocksStrictBelowSet.1 hBA
    exact not_disjoint_iff_comparable.2 (Or.inl hlt.le) (h B hBS B' hB'S hlt.ne)
  · intro h B hBS B' hB'S hne; by_contra hnd
    rcases not_disjoint_iff_comparable.1 hnd with hle | hle
    · exact h hBS (mem_blocksStrictBelowSet.2 ⟨B', hB'S, lt_of_le_of_ne hle hne⟩)
    · exact h hB'S (mem_blocksStrictBelowSet.2 ⟨B, hBS, lt_of_le_of_ne hle hne.symm⟩)

end PosDim

end NonOverlap

section MinMaxBlocks

variable {d : ℕ} [NeZero d]

/-- The inclusion-minimal cubes of `S`. -/
def minBlocks (S : Set (HierCube d)) : Set (HierCube d) := {B ∈ S | ∀ B' ∈ S, B' ≤ B → B' = B}

theorem minBlocks_def (S : Set (HierCube d)) :
    minBlocks S = {B ∈ S | ∀ B' ∈ S, B' ≤ B → B' = B} := by rw [minBlocks]

@[simp, grind =] theorem mem_minBlocks {S : Set (HierCube d)} {B : HierCube d} :
    B ∈ minBlocks S ↔ B ∈ S ∧ ∀ B' ∈ S, B' ≤ B → B' = B := Iff.rfl

/-- `minBlocks S` is a subset of `S`. -/
theorem minBlocks_subset (S : Set (HierCube d)) : minBlocks S ⊆ S := fun _ h ↦ h.1

/-- `minBlocks S` equals `S \ blocksStrictAboveSet S`. -/
theorem minBlocks_eq_sdiff (S : Set (HierCube d)) : minBlocks S = S \ blocksStrictAboveSet S := by
  ext B; simp only [mem_minBlocks, mem_sdiff, mem_blocksStrictAboveSet, not_exists, not_and]
  refine and_congr_right fun _ ↦
    ⟨fun h B' hB' hlt ↦ hlt.ne (h B' hB' hlt.le), fun h B' hB' hle ↦ ?_⟩
  by_contra hne; exact h B' hB' (lt_of_le_of_ne hle hne)

/-- The minimal cubes of any configuration are non-overlapping. -/
theorem isNonOverlap_minBlocks (S : Set (HierCube d)) : IsNonOverlap (minBlocks S) := by
  rw [isNonOverlap_iff_disjoint_blocksStrictAboveSet, Set.disjoint_left]
  intro B hB hBA; obtain ⟨B', hB', hlt⟩ := mem_blocksStrictAboveSet.1 hBA
  exact hlt.ne ((mem_minBlocks.1 hB).2 B' (minBlocks_subset S hB') hlt.le)

/-- The inclusion-maximal cubes of `S`. -/
def maxBlocks (S : Set (HierCube d)) : Set (HierCube d) := {B ∈ S | ∀ B' ∈ S, B ≤ B' → B' = B}

theorem maxBlocks_def (S : Set (HierCube d)) :
    maxBlocks S = {B ∈ S | ∀ B' ∈ S, B ≤ B' → B' = B} := by rw [maxBlocks]

@[simp, grind =] theorem mem_maxBlocks {S : Set (HierCube d)} {B : HierCube d} :
    B ∈ maxBlocks S ↔ B ∈ S ∧ ∀ B' ∈ S, B ≤ B' → B' = B := Iff.rfl

/-- `maxBlocks S` is a subset of `S`. -/
theorem maxBlocks_subset (S : Set (HierCube d)) : maxBlocks S ⊆ S := fun _ h ↦ h.1

/-- `maxBlocks S` equals `S \ blocksStrictBelowSet S`. -/
theorem maxBlocks_eq_sdiff (S : Set (HierCube d)) : maxBlocks S = S \ blocksStrictBelowSet S := by
  ext B; simp only [mem_maxBlocks, mem_sdiff, mem_blocksStrictBelowSet, not_exists, not_and]
  refine and_congr_right fun _ ↦
    ⟨fun h B' hB' hlt ↦ hlt.ne' (h B' hB' hlt.le), fun h B' hB' hle ↦ ?_⟩
  by_contra hne; exact h B' hB' (lt_of_le_of_ne hle (Ne.symm hne))

/-- The maximal cubes of any configuration are non-overlapping. -/
theorem isNonOverlap_maxBlocks (S : Set (HierCube d)) : IsNonOverlap (maxBlocks S) := by
  rw [isNonOverlap_iff_disjoint_blocksStrictBelowSet, Set.disjoint_left]
  intro B hB hBB; obtain ⟨B', hB', hlt⟩ := mem_blocksStrictBelowSet.1 hBB
  exact hlt.ne' ((mem_maxBlocks.1 hB).2 B' (maxBlocks_subset S hB') hlt.le)

/-- Every cube in a finite finset `s` contains a minimal cube in `minBlocks s`. -/
theorem exists_mem_minBlocks_le_of_finite (s : Finset (HierCube d)) :
    ∀ B ∈ s, ∃ M ∈ minBlocks (s : Set (HierCube d)), M ≤ B := by
  intro B hB
  let t : Finset (HierCube d) := s.filter fun M ↦ M ≤ B
  obtain ⟨M, hMt, hMmin⟩ := Finset.exists_min_image t HierCube.scale
    ⟨B, Finset.mem_filter.2 ⟨hB, le_rfl⟩⟩
  rw [Finset.mem_filter] at hMt
  refine ⟨M, mem_minBlocks.2 ⟨Finset.mem_coe.2 hMt.1, fun M' hM's hM'M ↦ ?_⟩, hMt.2⟩
  exact eq_of_le_of_scale_eq hM'M (le_antisymm (scale_le_of_le hM'M)
    (hMmin M' (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hM's, hM'M.trans hMt.2⟩)))

/-- If the scales in `S` are bounded above, every cube in `S` is contained in a maximal cube in
`maxBlocks S`. -/
theorem exists_mem_maxBlocks_le_of_bddAbove {S : Set (HierCube d)}
    (hbdd : ∃ N : ℤ, ∀ B ∈ S, B.scale ≤ N) : ∀ B ∈ S, ∃ M ∈ maxBlocks S, B ≤ M := by
  intro B hB; obtain ⟨N, hN⟩ := hbdd
  obtain ⟨_, ⟨M, hMS, rfl, hBM⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun j ↦ ∃ M ∈ S, M.scale = j ∧ B ≤ M)
    ⟨N, fun _ ⟨M', hM'S, hM'j, _⟩ ↦ hM'j ▸ hN M' hM'S⟩ ⟨B.scale, B, hB, rfl, le_rfl⟩
  refine ⟨M, mem_maxBlocks.2 ⟨hMS, fun M' hM'S hMM' ↦ ?_⟩, hBM⟩
  have hle : M'.scale ≤ M.scale := hmax M'.scale ⟨M', hM'S, rfl, hBM.trans hMM'⟩
  exact (eq_of_le_of_scale_eq hMM' (le_antisymm (scale_le_of_le hMM') hle)).symm

/-- For a downward-closed set of cubes whose scales are bounded above, `S` equals the union of
`blocksBelow M` over `M ∈ maxBlocks S`. -/
theorem blocksBelowSet_maxBlocks_eq_of_downwardClosed {S : Set (HierCube d)}
    (hbdd : ∃ N : ℤ, ∀ B ∈ S, B.scale ≤ N)
    (hdown : ∀ ⦃B B' : HierCube d⦄, B ∈ S → B' ≤ B → B' ∈ S) :
    blocksBelowSet (maxBlocks S) = S := by
  ext B; rw [mem_blocksBelowSet]
  exact ⟨fun ⟨_, hM, hBM⟩ ↦ hdown (maxBlocks_subset S hM) hBM,
    fun hB ↦ exists_mem_maxBlocks_le_of_bddAbove hbdd B hB⟩

/-- For a finite set of cubes, `blocksBelowSet (maxBlocks S)` equals `blocksBelowSet S`. -/
theorem blocksBelowSet_maxBlocks_of_finite {S : Set (HierCube d)} (hS : S.Finite) :
    blocksBelowSet (maxBlocks S) = blocksBelowSet S := by
  have hbdd : ∃ N : ℤ, ∀ B ∈ S, B.scale ≤ N := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
    · exact ⟨0, fun _ h ↦ False.elim h⟩
    · obtain ⟨M, _, hmax⟩ := Finset.exists_max_image hS.toFinset HierCube.scale
        ⟨B₀, hS.mem_toFinset.2 hB₀⟩
      exact ⟨M.scale, fun B hB ↦ hmax B (hS.mem_toFinset.2 hB)⟩
  ext B'; simp only [mem_blocksBelowSet]
  refine ⟨fun ⟨M, hM, hB'M⟩ ↦ ⟨M, maxBlocks_subset S hM, hB'M⟩, fun ⟨B, hBS, hB'B⟩ ↦ ?_⟩
  obtain ⟨M, hM, hBM⟩ := exists_mem_maxBlocks_le_of_bddAbove hbdd B hBS
  exact ⟨M, hM, hB'B.trans hBM⟩

/-- The projection `maxBlocks : Set (HierCube d) → Set (HierCube d)` is measurable. -/
theorem measurable_maxBlocks : Measurable (maxBlocks (d := d)) := by
  refine measurable_set_iff.2 fun B ↦ ?_
  have heq : (fun S : Set (HierCube d) ↦ B ∈ maxBlocks S) =
      fun S ↦ B ∈ S ∧ ∀ B' : HierCube d, B < B' → B' ∉ S := by
    ext S; simp only [mem_maxBlocks]
    refine and_congr_right fun _ ↦ ⟨fun h B' hlt hB'S ↦ hlt.ne' (h B' hB'S hlt.le), ?_⟩
    intro h B' hB'S hle; by_contra hne; exact h B' (lt_of_le_of_ne hle (Ne.symm hne)) hB'S
  rw [heq]
  exact (measurable_set_mem B).and
    (.forall fun B' ↦ .imp measurable_const (measurable_set_notMem B'))

/-- Removing `blocksBelow B` from `maxBlocks ω` coincides with removing
`blocksStrictBelowSet (ω \ {B}) ∪ blocksBelow B` from `ω \ {B}`. -/
theorem maxBlocks_sdiff_blocksBelow_eq (ω : Set (HierCube d)) (B : HierCube d) :
    maxBlocks ω \ blocksBelow B =
      (ω \ {B}) \ (blocksStrictBelowSet (ω \ {B}) ∪ blocksBelow B) := by
  ext M
  simp only [mem_sdiff, mem_maxBlocks, mem_blocksBelow, mem_singleton_iff, mem_union,
    mem_blocksStrictBelowSet, not_or, not_exists, not_and]
  constructor
  · rintro ⟨⟨hMω, hmax⟩, hMB⟩
    refine ⟨⟨hMω, fun h ↦ hMB (h ▸ le_rfl)⟩, ?_, hMB⟩
    exact fun B' ⟨hB', _⟩ hlt ↦ hlt.ne' (hmax B' hB' hlt.le)
  · rintro ⟨⟨hMω, _⟩, hmax, hMB⟩
    refine ⟨⟨hMω, fun B' hB'ω hMB' ↦ ?_⟩, hMB⟩
    by_contra hne
    exact hmax B' ⟨hB'ω, fun heq ↦ hMB (heq ▸ hMB')⟩ (lt_of_le_of_ne hMB' (Ne.symm hne))

/-- Strict-below variant of `maxBlocks_sdiff_blocksBelow_eq`. -/
theorem maxBlocks_sdiff_blocksBelow_eq_strict (ω : Set (HierCube d)) (B : HierCube d) :
    maxBlocks ω \ blocksBelow B =
      (ω \ {B}) \ (blocksStrictBelowSet (ω \ {B}) ∪ blocksStrictBelow B) := by
  rw [maxBlocks_sdiff_blocksBelow_eq]; ext M
  simp only [mem_sdiff, mem_singleton_iff, mem_union, mem_blocksStrictBelowSet,
    mem_blocksStrictBelow, mem_blocksBelow, not_or, not_exists, not_and]
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ↦ ⟨⟨h₁, h₂⟩, h₃, fun hlt ↦ h₄ hlt.le⟩,
    fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ↦ ⟨⟨h₁, h₂⟩, h₃, fun hle ↦ h₄ (lt_of_le_of_ne hle h₂)⟩⟩

/-- Deleting `B` from `ω` does not alter `maxBlocks · \ blocksBelow B`. -/
theorem maxBlocks_sdiff_singleton_sdiff_blocksBelow (ω : Set (HierCube d)) (B : HierCube d) :
    maxBlocks (ω \ {B}) \ blocksBelow B = maxBlocks ω \ blocksBelow B := by
  rw [maxBlocks_sdiff_blocksBelow_eq, maxBlocks_sdiff_blocksBelow_eq]; simp only [sdiff_idem]

/-- The maximal cubes of `ω` avoid `blocksStrictAbove B` iff `ω` intersects `blocksStrictAbove B`
either emptily or infinitely often. -/
theorem disjoint_maxBlocks_blocksStrictAbove_iff (ω : Set (HierCube d)) (B : HierCube d) :
    Disjoint (maxBlocks ω) (blocksStrictAbove B) ↔
      Disjoint ω (blocksStrictAbove B) ∨ (ω ∩ blocksStrictAbove B).Infinite := by
  constructor
  · intro hdisj
    by_cases hfin : (ω ∩ blocksStrictAbove B).Finite
    · left; rw [Set.disjoint_left]; intro C hCω hCA
      obtain ⟨M, hMT, hMmax⟩ := Finset.exists_max_image hfin.toFinset HierCube.scale
        ⟨C, hfin.mem_toFinset.2 ⟨hCω, hCA⟩⟩
      rw [Set.Finite.mem_toFinset] at hMT
      have hMmaxBlocks : M ∈ maxBlocks ω := by
        refine mem_maxBlocks.2 ⟨hMT.1, fun M' hM'ω hMM' ↦ ?_⟩
        have hle := hMmax M' (hfin.mem_toFinset.2 ⟨hM'ω, lt_of_lt_of_le hMT.2 hMM'⟩)
        exact (eq_of_le_of_scale_eq hMM' (le_antisymm (scale_le_of_le hMM') hle)).symm
      exact Set.disjoint_left.1 hdisj hMmaxBlocks hMT.2
    · exact Or.inr hfin
  · rintro (hdisj | hinf)
    · exact hdisj.mono_left (maxBlocks_subset ω)
    · rw [Set.disjoint_left]; intro M hM hMA; apply hinf
      refine (blocksAbove_inter_blocksBelow_finite B M).subset fun C hC ↦
        ⟨mem_blocksAbove.2 hC.2.le, mem_blocksBelow.2 ?_⟩
      rcases comparable_of_le hC.2.le hMA.le with hCM | hMC
      · exact hCM
      · exact ((mem_maxBlocks.1 hM).2 C hC.1 hMC).le

end MinMaxBlocks

end Papers.arxiv_2406_06249
