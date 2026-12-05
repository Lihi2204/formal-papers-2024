module

/- Source paper attribution (adapted work):
Krishna Menon, "Sum of squares of hook lengths and contents", arXiv:2403.05072,
https://arxiv.org/abs/2403.05072 (published in Australasian Journal of Combinatorics,
Volume 92(1) (2025), pp. 70-79). Original paper copyright (c) 2024 Krishna Menon,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original author or licensor is implied. See
Papers/arxiv_2403_05072/README.md. -/

public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.Partitions

/-!
# Hook-Content Configurations, Diagonal Hooks, and Hook Shapes (`arXiv:2403.05072`)

This module establishes the core definitions, characterizations, and cardinality identities for
Krishna Menon, *Sum of squares of hook lengths and contents* (`arXiv:2403.05072`), built directly
on `Mathlib` and `TauCeti` `YoungDiagram`, `Nat.Partition`, `YoungDiagram.hook`,
`YoungDiagram.hookLength`, and `YoungDiagram.cellContent`.

Note that `YoungDiagram` indexes cells `(i, j) : ℕ × ℕ` starting from `(0, 0)`, whereas the
source preprint uses 1-based matrix coordinates `(i + 1, j + 1)`. Every combinatorial invariant
(hook membership, hook length, cell content `j - i`, diagonal hook membership, and hook shape)
is invariant under this shift.

## Main declarations

- **Diagonal hooks & content cells**: `YoungDiagram.diagIdx`, `YoungDiagram.mem_hook_diag_iff`,
  `YoungDiagram.contentArmLeg`, `YoungDiagram.card_contentArmLeg`.
- **Hook shape predicate (`λ = H((1, 1))`)**: `YoungDiagram.IsHookDiagram`,
  `Nat.Partition.IsHookDiagram`, `YoungDiagram.isHookDiagram_iff_cells_eq_hook_zero`.
- **Quadratic configuration sets & partitions (`k = 2`)**: `YoungDiagram.hookTriples`,
  `YoungDiagram.cellPairs`, `YoungDiagram.contentTriples`, `YoungDiagram.hookTriples₁`,
  `YoungDiagram.hookTriples₂`, `YoungDiagram.hookTriples₃`, `YoungDiagram.cellPairs₁`,
  `YoungDiagram.cellPairs₂`, together with exact membership characterizations, disjointness, union
  decompositions, and cardinality formulas.
- **General `k`-label configuration sets (`k ≥ 1`)**: `YoungDiagram.hookConfigs`,
  `YoungDiagram.cellConfigs`, `YoungDiagram.contentConfigs` and their cardinality identities.
- **Worked example**: `Nat.Partition.example5542` and verification of Example `objex` from
  Section 2.

## Source correspondence

All references are to `main.tex`:
- Section 1 (Preliminaries): `YoungDiagram.diagIdx`, `YoungDiagram.contentArmLeg`.
- Section 2 (`proofsec`, `objex`): `YoungDiagram.hookTriples`, `YoungDiagram.cellPairs`,
  `YoungDiagram.contentTriples`, `YoungDiagram.hookTriples₁`, `YoungDiagram.hookTriples₂`,
  `YoungDiagram.hookTriples₃`, `YoungDiagram.cellPairs₁`, `YoungDiagram.cellPairs₂`,
  `Nat.Partition.example5542`.
- Section 4 (Other powers): `YoungDiagram.IsHookDiagram`, `Nat.Partition.IsHookDiagram`,
  `YoungDiagram.hookConfigs`, `YoungDiagram.cellConfigs`, `YoungDiagram.contentConfigs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace YoungDiagram

/-! ### Diagonal hooks and content-cell sets -/

/-- The index `min u.1 u.2` of the unique diagonal hook `(d, d)` containing cell `u`. -/
def diagIdx (u : ℕ × ℕ) : ℕ :=
  min u.1 u.2

/-- Explicit formula for `YoungDiagram.diagIdx`. -/
theorem diagIdx_def (u : ℕ × ℕ) : diagIdx u = min u.1 u.2 :=
  rfl

@[simp, grind =]
theorem diagIdx_mk (i j : ℕ) : diagIdx (i, j) = min i j :=
  rfl

/-- For any cell `u ∈ μ`, the diagonal cell `(diagIdx u, diagIdx u)` also lies in `μ`. -/
theorem diag_diagIdx_mem {μ : YoungDiagram} {u : ℕ × ℕ} (hu : u ∈ μ) :
    (diagIdx u, diagIdx u) ∈ μ :=
  μ.up_left_mem (min_le_left _ _) (min_le_right _ _) hu

/-- Each cell `u ∈ μ` lies in a unique diagonal hook, namely that of `(diagIdx u, diagIdx u)`. -/
theorem mem_hook_diag_iff {μ : YoungDiagram} {u : ℕ × ℕ} (hu : u ∈ μ) (d : ℕ) :
    u ∈ μ.hook (d, d) ↔ d = diagIdx u := by
  rw [mem_hook]
  constructor
  · rintro (rfl | ⟨_, hu1, hu2⟩ | ⟨_, hu2, hu1⟩)
    · simp [diagIdx]
    · dsimp only at hu1 hu2
      rw [diagIdx, hu1, min_eq_left hu2.le]
    · dsimp only at hu1 hu2
      rw [diagIdx, hu2, min_eq_right hu1.le]
  · rintro rfl
    rcases lt_trichotomy u.1 u.2 with hlt | heq | hgt
    · refine Or.inr (Or.inl ⟨hu, ?_, ?_⟩)
      · simp [diagIdx, hlt.le]
      · simpa [diagIdx, hlt.le] using hlt
    · refine Or.inl ?_
      ext <;> simp [diagIdx, heq]
    · refine Or.inr (Or.inr ⟨hu, ?_, ?_⟩)
      · simp [diagIdx, hgt.le]
      · simpa [diagIdx, hgt.le] using hgt

/-- The finite set of cells `v ∈ μ` in the same diagonal hook as `u` that lie either in the same
row strictly to the left of `u` or in the same column strictly above `u`. -/
def contentArmLeg (μ : YoungDiagram) (u : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun v ↦
    diagIdx v = diagIdx u ∧ ((v.1 = u.1 ∧ v.2 < u.2) ∨ (v.2 = u.2 ∧ v.1 < u.1))

/-- Explicit filter formula for `YoungDiagram.contentArmLeg`. -/
theorem contentArmLeg_def (μ : YoungDiagram) (u : ℕ × ℕ) :
    μ.contentArmLeg u =
      μ.cells.filter fun v ↦
        diagIdx v = diagIdx u ∧ ((v.1 = u.1 ∧ v.2 < u.2) ∨ (v.2 = u.2 ∧ v.1 < u.1)) :=
  rfl

@[simp, grind =]
theorem mem_contentArmLeg {μ : YoungDiagram} {u v : ℕ × ℕ} :
    v ∈ μ.contentArmLeg u ↔
      v ∈ μ ∧ diagIdx v = diagIdx u ∧ ((v.1 = u.1 ∧ v.2 < u.2) ∨ (v.2 = u.2 ∧ v.1 < u.1)) := by
  simp [contentArmLeg_def]

/-- Every cell in `μ.contentArmLeg u` belongs to `μ.cells`. -/
theorem contentArmLeg_subset_cells (μ : YoungDiagram) (u : ℕ × ℕ) :
    μ.contentArmLeg u ⊆ μ.cells :=
  Finset.filter_subset _ _

/-- Equivalence with the diagonal-hook wording: when `u ∈ μ`, `v ∈ μ.contentArmLeg u` iff `v`
lies in the same diagonal hook `(d, d)` as `u` and is either strictly left of `u` in its row or
strictly above `u` in its column. -/
theorem mem_contentArmLeg_iff_exists_diagHook {μ : YoungDiagram} {u v : ℕ × ℕ} (hu : u ∈ μ) :
    v ∈ μ.contentArmLeg u ↔
      v ∈ μ ∧ (∃ d, (d, d) ∈ μ ∧ u ∈ μ.hook (d, d) ∧ v ∈ μ.hook (d, d)) ∧
        ((v.1 = u.1 ∧ v.2 < u.2) ∨ (v.2 = u.2 ∧ v.1 < u.1)) := by
  rw [mem_contentArmLeg]
  refine and_congr_right fun hv ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro hdiag
    exact ⟨diagIdx u, diag_diagIdx_mem hu, (mem_hook_diag_iff hu _).mpr rfl,
      (mem_hook_diag_iff hv _).mpr hdiag.symm⟩
  · rintro ⟨d, _, hud, hvd⟩
    exact ((mem_hook_diag_iff hv d).mp hvd).symm.trans ((mem_hook_diag_iff hu d).mp hud)

/-- Diagonal cells have empty `contentArmLeg`. -/
@[simp, grind =]
theorem contentArmLeg_of_diag_eq {μ : YoungDiagram} {u : ℕ × ℕ} (h : u.1 = u.2) :
    μ.contentArmLeg u = ∅ := by
  ext v
  simp only [mem_contentArmLeg, Finset.notMem_empty, iff_false, not_and]
  intro _ hdiag hpos
  simp only [diagIdx_def, h, min_self] at hdiag
  rcases hpos with ⟨hv1, hv2⟩ | ⟨hv2, hv1⟩ <;> omega

/-- Explicit coordinate characterization of `contentArmLeg` strictly above the main diagonal. -/
theorem mem_contentArmLeg_of_lt {μ : YoungDiagram} {u v : ℕ × ℕ} (hu : u ∈ μ) (h : u.1 < u.2) :
    v ∈ μ.contentArmLeg u ↔ v.1 = u.1 ∧ u.1 ≤ v.2 ∧ v.2 < u.2 := by
  rw [mem_contentArmLeg]
  constructor
  · rintro ⟨_, hdiag, ⟨hv1, hv2⟩ | ⟨hv2, hv1⟩⟩
    · simp only [diagIdx_def, hv1, min_eq_left h.le] at hdiag
      omega
    · simp only [diagIdx_def, hv2, min_eq_left h.le] at hdiag
      omega
  · rintro ⟨hv1, hlo, hhi⟩
    have hv : v ∈ μ := μ.up_left_mem (by omega) hhi.le hu
    refine ⟨hv, ?_, Or.inl ⟨hv1, hhi⟩⟩
    simp only [diagIdx_def, hv1]
    omega

/-- Explicit coordinate characterization of `contentArmLeg` strictly below the main diagonal. -/
theorem mem_contentArmLeg_of_gt {μ : YoungDiagram} {u v : ℕ × ℕ} (hu : u ∈ μ) (h : u.2 < u.1) :
    v ∈ μ.contentArmLeg u ↔ v.2 = u.2 ∧ u.2 ≤ v.1 ∧ v.1 < u.1 := by
  rw [mem_contentArmLeg]
  constructor
  · rintro ⟨_, hdiag, ⟨hv1, hv2⟩ | ⟨hv2, hv1⟩⟩
    · simp only [diagIdx_def, hv1, min_eq_right h.le] at hdiag
      omega
    · simp only [diagIdx_def, hv2, min_eq_right h.le] at hdiag
      omega
  · rintro ⟨hv2, hlo, hhi⟩
    have hv : v ∈ μ := μ.up_left_mem hhi.le (by omega) hu
    refine ⟨hv, ?_, Or.inr ⟨hv2, hhi⟩⟩
    simp only [diagIdx_def, hv2]
    omega

/-- For every cell `u ∈ μ`, the cardinality of `μ.contentArmLeg u` equals `|cellContent u|`. -/
@[simp, grind =]
theorem card_contentArmLeg {μ : YoungDiagram} {u : ℕ × ℕ} (hu : u ∈ μ) :
    (μ.contentArmLeg u).card = (cellContent u).natAbs := by
  rcases lt_trichotomy u.1 u.2 with hlt | heq | hgt
  · have himg : μ.contentArmLeg u = (Finset.Ico u.1 u.2).image (fun j ↦ (u.1, j)) := by
      ext v
      simp only [mem_contentArmLeg_of_lt hu hlt, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨hv1, hlo, hhi⟩
        exact ⟨v.2, ⟨hlo, hhi⟩, Prod.ext hv1.symm rfl⟩
      · rintro ⟨j, ⟨hlo, hhi⟩, rfl⟩
        exact ⟨rfl, hlo, hhi⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Ico,
      cellContent_mk]
    omega
  · rw [contentArmLeg_of_diag_eq heq, Finset.card_empty, cellContent_def, heq, sub_self,
      Int.natAbs_zero]
  · have himg : μ.contentArmLeg u = (Finset.Ico u.2 u.1).image (fun i ↦ (i, u.2)) := by
      ext v
      simp only [mem_contentArmLeg_of_gt hu hgt, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨hv2, hlo, hhi⟩
        exact ⟨v.1, ⟨hlo, hhi⟩, Prod.ext rfl hv2.symm⟩
      · rintro ⟨i, ⟨hlo, hhi⟩, rfl⟩
        exact ⟨rfl, hlo, hhi⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Ico,
      cellContent_mk]
    omega

/-- In `ℤ`, the square of `(μ.contentArmLeg u).card` equals `cellContent u ^ 2` for `u ∈ μ`. -/
theorem intCast_card_contentArmLeg_sq {μ : YoungDiagram} {u : ℕ × ℕ} (hu : u ∈ μ) :
    ((μ.contentArmLeg u).card : ℤ) ^ 2 = cellContent u ^ 2 := by
  rw [card_contentArmLeg hu, Int.natAbs_sq]

/-! ### Hook diagrams (`λ = H((1, 1))`) -/

/-- A Young diagram `μ` is a **hook diagram** (`μ = H((0, 0))` when nonempty) if it contains no
cell `(1, 1)` off the first row and first column. -/
def IsHookDiagram (μ : YoungDiagram) : Prop :=
  (1, 1) ∉ μ

/-- Definitional characterization of `YoungDiagram.IsHookDiagram`. -/
theorem isHookDiagram_def (μ : YoungDiagram) : μ.IsHookDiagram ↔ (1, 1) ∉ μ :=
  Iff.rfl

/-- Decidability of `YoungDiagram.IsHookDiagram`. -/
instance instDecidablePredIsHookDiagram : DecidablePred IsHookDiagram :=
  fun μ ↦ inferInstanceAs (Decidable ((1, 1) ∉ μ))

/-- A Young diagram is a hook diagram if and only if every cell lies in row `0` or column `0`. -/
theorem isHookDiagram_iff_forall {μ : YoungDiagram} :
    μ.IsHookDiagram ↔ ∀ c ∈ μ, c.1 = 0 ∨ c.2 = 0 := by
  rw [isHookDiagram_def]
  constructor
  · intro hnot c hc
    by_contra hne
    push Not at hne
    exact hnot (μ.up_left_mem (by omega) (by omega) hc)
  · intro h hmem
    have := h (1, 1) hmem
    omega

/-- Any nonempty Young diagram contains the top-left cell `(0, 0)`. -/
theorem zero_zero_mem_of_card_pos {μ : YoungDiagram} (hμ : 0 < μ.card) : (0, 0) ∈ μ := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hμ
  exact μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) ((mem_cells c).mp hc)

/-- For any nonempty Young diagram `μ`, `μ.IsHookDiagram` holds if and only if `μ.cells` equals
the hook `μ.hook (0, 0)` of the top-left cell. -/
theorem isHookDiagram_iff_cells_eq_hook_zero {μ : YoungDiagram} (hμ : 0 < μ.card) :
    μ.IsHookDiagram ↔ μ.cells = μ.hook (0, 0) := by
  have h00 : (0, 0) ∈ μ := zero_zero_mem_of_card_pos hμ
  rw [isHookDiagram_iff_forall]
  constructor
  · intro h
    refine Finset.Subset.antisymm ?_ (hook_subset_cells h00)
    intro c hc
    rw [mem_hook]
    rcases h c hc with hc1 | hc2
    · rcases Nat.eq_zero_or_pos c.2 with hc2' | hc2'
      · exact Or.inl (Prod.ext hc1 hc2')
      · exact Or.inr (Or.inl ⟨hc, hc1, hc2'⟩)
    · rcases Nat.eq_zero_or_pos c.1 with hc1' | hc1'
      · exact Or.inl (Prod.ext hc1' hc2)
      · exact Or.inr (Or.inr ⟨hc, hc2, hc1'⟩)
  · intro heq c hc
    have hchk : c ∈ μ.hook (0, 0) := heq ▸ hc
    rw [mem_hook] at hchk
    rcases hchk with rfl | ⟨_, hc1, _⟩ | ⟨_, hc2, _⟩ <;> simp_all

/-- Row-length characterization of `YoungDiagram.IsHookDiagram`. -/
theorem isHookDiagram_iff_rowLen_le_one {μ : YoungDiagram} :
    μ.IsHookDiagram ↔ μ.rowLen 1 ≤ 1 := by
  rw [isHookDiagram_def, mem_iff_lt_rowLen, not_lt]

/-- Column-length characterization of `YoungDiagram.IsHookDiagram`. -/
theorem isHookDiagram_iff_colLen_le_one {μ : YoungDiagram} :
    μ.IsHookDiagram ↔ μ.colLen 1 ≤ 1 := by
  rw [isHookDiagram_def, mem_iff_lt_colLen, not_lt]

end YoungDiagram

namespace Nat.Partition

/-- A partition `lam` of `n` is a **hook** (`lam = H((1, 1))`) if its Young diagram is a hook
diagram. -/
def IsHookDiagram {n : ℕ} (lam : n.Partition) : Prop :=
  (YoungDiagram.ofPartition lam).IsHookDiagram

/-- Definitional characterization of `Nat.Partition.IsHookDiagram`. -/
@[simp, grind =]
theorem isHookDiagram_iff {n : ℕ} (lam : n.Partition) :
    lam.IsHookDiagram ↔ (YoungDiagram.ofPartition lam).IsHookDiagram :=
  Iff.rfl

/-- Decidability of `Nat.Partition.IsHookDiagram`. -/
instance instDecidablePredIsHookDiagram {n : ℕ} : DecidablePred (IsHookDiagram (n := n)) :=
  fun lam ↦ inferInstanceAs (Decidable (YoungDiagram.IsHookDiagram (YoungDiagram.ofPartition lam)))

/-- For `1 ≤ n`, a partition `lam : n.Partition` is a hook iff its Young diagram equals the hook
of its top-left cell. -/
theorem isHookDiagram_iff_cells_eq_hook_zero {n : ℕ} (hn : 1 ≤ n) (lam : n.Partition) :
    lam.IsHookDiagram ↔
      (YoungDiagram.ofPartition lam).cells = (YoungDiagram.ofPartition lam).hook (0, 0) :=
  YoungDiagram.isHookDiagram_iff_cells_eq_hook_zero
    (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hn)

end Nat.Partition

namespace YoungDiagram

/-! ### Quadratic sets `H(μ)`, `N(μ)`, `C(μ)` and their decompositions (`k = 2`) -/

/-- The set `H(μ)` of triples `(u, v₁, v₂)` with `u ∈ μ` and `v₁, v₂ ∈ H(u)`. -/
def hookTriples (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  (μ.cells ×ˢ (μ.cells ×ˢ μ.cells)).filter fun p ↦ p.2.1 ∈ μ.hook p.1 ∧ p.2.2 ∈ μ.hook p.1

/-- Explicit filter formula for `YoungDiagram.hookTriples`. -/
theorem hookTriples_def (μ : YoungDiagram) :
    μ.hookTriples =
      (μ.cells ×ˢ (μ.cells ×ˢ μ.cells)).filter fun p ↦
        p.2.1 ∈ μ.hook p.1 ∧ p.2.2 ∈ μ.hook p.1 :=
  rfl

@[simp, grind =]
theorem mem_hookTriples {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.hookTriples ↔ p.1 ∈ μ ∧ p.2.1 ∈ μ.hook p.1 ∧ p.2.2 ∈ μ.hook p.1 := by
  simp only [hookTriples_def, Finset.mem_filter, Finset.mem_product, mem_cells]
  constructor
  · rintro ⟨⟨hu, _, _⟩, h1, h2⟩
    exact ⟨hu, h1, h2⟩
  · rintro ⟨hu, h1, h2⟩
    exact ⟨⟨hu, hook_subset_cells hu h1, hook_subset_cells hu h2⟩, h1, h2⟩

/-- The cardinality of `H(μ)` is `∑ u ∈ μ.cells, μ.hookLength u ^ 2`. -/
@[simp, grind =]
theorem card_hookTriples (μ : YoungDiagram) :
    μ.hookTriples.card = ∑ u ∈ μ.cells, μ.hookLength u ^ 2 := by
  have hmaps : ∀ p ∈ μ.hookTriples, p.1 ∈ μ.cells := fun p hp ↦ (mem_hookTriples.mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hfib : μ.hookTriples.filter (fun p ↦ p.1 = u) = {u} ×ˢ (μ.hook u ×ˢ μ.hook u) := by
    ext ⟨a, v₁, v₂⟩
    simp only [Finset.mem_filter, mem_hookTriples, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, rfl⟩
      exact ⟨rfl, h1, h2⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨⟨hu, h1, h2⟩, rfl⟩
  rw [hfib, Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul, card_hook,
    sq]

/-- The set `N(μ)` of ordered pairs `(v₁, v₂)` of cells in `μ`. -/
def cellPairs (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  μ.cells ×ˢ μ.cells

/-- Explicit product formula for `YoungDiagram.cellPairs`. -/
theorem cellPairs_def (μ : YoungDiagram) : μ.cellPairs = μ.cells ×ˢ μ.cells :=
  rfl

@[simp, grind =]
theorem mem_cellPairs {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.cellPairs ↔ p.1 ∈ μ ∧ p.2 ∈ μ := by
  simp [cellPairs_def]

/-- The cardinality of `N(μ)` is `μ.card ^ 2`. -/
@[simp, grind =]
theorem card_cellPairs (μ : YoungDiagram) : μ.cellPairs.card = μ.card ^ 2 := by
  rw [cellPairs_def, Finset.card_product, YoungDiagram.card, sq]

/-- The set `C(μ)` of triples `(u, v₁, v₂)` with `u ∈ μ` and `v₁, v₂` in the same diagonal hook
as `u` lying strictly left in its row or strictly above in its column. -/
def contentTriples (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  (μ.cells ×ˢ (μ.cells ×ˢ μ.cells)).filter fun p ↦
    p.2.1 ∈ μ.contentArmLeg p.1 ∧ p.2.2 ∈ μ.contentArmLeg p.1

/-- Explicit filter formula for `YoungDiagram.contentTriples`. -/
theorem contentTriples_def (μ : YoungDiagram) :
    μ.contentTriples =
      (μ.cells ×ˢ (μ.cells ×ˢ μ.cells)).filter fun p ↦
        p.2.1 ∈ μ.contentArmLeg p.1 ∧ p.2.2 ∈ μ.contentArmLeg p.1 :=
  rfl

@[simp, grind =]
theorem mem_contentTriples {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.contentTriples ↔
      p.1 ∈ μ ∧ p.2.1 ∈ μ.contentArmLeg p.1 ∧ p.2.2 ∈ μ.contentArmLeg p.1 := by
  simp only [contentTriples_def, Finset.mem_filter, Finset.mem_product, mem_cells]
  constructor
  · rintro ⟨⟨hu, _, _⟩, h1, h2⟩
    exact ⟨hu, h1, h2⟩
  · rintro ⟨hu, h1, h2⟩
    exact ⟨⟨hu, contentArmLeg_subset_cells μ p.1 h1, contentArmLeg_subset_cells μ p.1 h2⟩, h1, h2⟩

/-- The cardinality of `C(μ)` is `∑ u ∈ μ.cells, (cellContent u).natAbs ^ 2`. -/
@[simp, grind =]
theorem card_contentTriples (μ : YoungDiagram) :
    μ.contentTriples.card = ∑ u ∈ μ.cells, (cellContent u).natAbs ^ 2 := by
  have hmaps : ∀ p ∈ μ.contentTriples, p.1 ∈ μ.cells := fun p hp ↦ (mem_contentTriples.mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hfib : μ.contentTriples.filter (fun p ↦ p.1 = u) =
      {u} ×ˢ (μ.contentArmLeg u ×ˢ μ.contentArmLeg u) := by
    ext ⟨a, v₁, v₂⟩
    simp only [Finset.mem_filter, mem_contentTriples, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, rfl⟩
      exact ⟨rfl, h1, h2⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨⟨hu, h1, h2⟩, rfl⟩
  rw [hfib, Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
    card_contentArmLeg hu, sq]

/-- Over `ℤ`, the cardinality of `C(μ)` equals `∑ u ∈ μ.cells, cellContent u ^ 2`. -/
theorem cast_card_contentTriples (μ : YoungDiagram) :
    (μ.contentTriples.card : ℤ) = ∑ u ∈ μ.cells, cellContent u ^ 2 := by
  rw [card_contentTriples, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← card_contentArmLeg hu]
  exact intCast_card_contentArmLeg_sq hu

/-- The subset `H₁(μ) ⊆ H(μ)` where `v₁` and `v₂` share neither row nor column, or at least one
of `v₁, v₂` equals `u`. -/
def hookTriples₁ (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  μ.hookTriples.filter fun p ↦
    (p.2.1.1 ≠ p.2.2.1 ∧ p.2.1.2 ≠ p.2.2.2) ∨ p.2.1 = p.1 ∨ p.2.2 = p.1

/-- Explicit filter formula for `YoungDiagram.hookTriples₁`. -/
theorem hookTriples₁_def (μ : YoungDiagram) :
    μ.hookTriples₁ =
      μ.hookTriples.filter fun p ↦
        (p.2.1.1 ≠ p.2.2.1 ∧ p.2.1.2 ≠ p.2.2.2) ∨ p.2.1 = p.1 ∨ p.2.2 = p.1 :=
  rfl

@[simp, grind =]
theorem mem_hookTriples₁ {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.hookTriples₁ ↔
      p ∈ μ.hookTriples ∧
        ((p.2.1.1 ≠ p.2.2.1 ∧ p.2.1.2 ≠ p.2.2.2) ∨ p.2.1 = p.1 ∨ p.2.2 = p.1) := by
  simp [hookTriples₁_def]

/-- Every triple in `H₁(μ)` belongs to `H(μ)`. -/
theorem hookTriples₁_subset (μ : YoungDiagram) : μ.hookTriples₁ ⊆ μ.hookTriples :=
  Finset.filter_subset _ _

/-- The subset `N₁(μ) ⊆ N(μ)` where the two chosen cells lie in strictly opposite SW–NE order or
share a row or column. -/
def cellPairs₁ (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  μ.cellPairs.filter fun p ↦
    (p.1.1 > p.2.1 ∧ p.1.2 < p.2.2) ∨ (p.2.1 > p.1.1 ∧ p.2.2 < p.1.2) ∨
      p.1.1 = p.2.1 ∨ p.1.2 = p.2.2

/-- Explicit filter formula for `YoungDiagram.cellPairs₁`. -/
theorem cellPairs₁_def (μ : YoungDiagram) :
    μ.cellPairs₁ =
      μ.cellPairs.filter fun p ↦
        (p.1.1 > p.2.1 ∧ p.1.2 < p.2.2) ∨ (p.2.1 > p.1.1 ∧ p.2.2 < p.1.2) ∨
          p.1.1 = p.2.1 ∨ p.1.2 = p.2.2 :=
  rfl

@[simp, grind =]
theorem mem_cellPairs₁ {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.cellPairs₁ ↔
      p ∈ μ.cellPairs ∧
        ((p.1.1 > p.2.1 ∧ p.1.2 < p.2.2) ∨ (p.2.1 > p.1.1 ∧ p.2.2 < p.1.2) ∨
          p.1.1 = p.2.1 ∨ p.1.2 = p.2.2) := by
  simp [cellPairs₁_def]

/-- Every pair in `N₁(μ)` belongs to `N(μ)`. -/
theorem cellPairs₁_subset (μ : YoungDiagram) : μ.cellPairs₁ ⊆ μ.cellPairs :=
  Finset.filter_subset _ _

/-- The complement `N₂(μ) = N(μ) \ N₁(μ)`. -/
def cellPairs₂ (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  μ.cellPairs \ μ.cellPairs₁

/-- Explicit difference formula for `YoungDiagram.cellPairs₂`. -/
theorem cellPairs₂_def (μ : YoungDiagram) : μ.cellPairs₂ = μ.cellPairs \ μ.cellPairs₁ :=
  rfl

/-- Membership in `N₂(μ)`: the two chosen cells lie in strictly comparable NW–SE order. -/
@[simp, grind =]
theorem mem_cellPairs₂ {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.cellPairs₂ ↔
      p ∈ μ.cellPairs ∧
        ((p.1.1 < p.2.1 ∧ p.1.2 < p.2.2) ∨ (p.2.1 < p.1.1 ∧ p.2.2 < p.1.2)) := by
  rw [cellPairs₂_def, Finset.mem_sdiff, mem_cellPairs₁]
  constructor
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, ?_⟩
    push Not at hnot
    have hnot' := hnot hp
    omega
  · rintro ⟨hp, hord⟩
    refine ⟨hp, ?_⟩
    intro ⟨_, h1⟩
    omega

/-- Every pair in `N₂(μ)` belongs to `N(μ)`. -/
theorem cellPairs₂_subset (μ : YoungDiagram) : μ.cellPairs₂ ⊆ μ.cellPairs :=
  Finset.sdiff_subset

/-- The subsets `N₁(μ)` and `N₂(μ)` are disjoint. -/
theorem disjoint_cellPairs₁_cellPairs₂ (μ : YoungDiagram) :
    Disjoint μ.cellPairs₁ μ.cellPairs₂ :=
  disjoint_sdiff_self_right

/-- The subsets `N₁(μ)` and `N₂(μ)` partition `N(μ)`. -/
theorem cellPairs₁_union_cellPairs₂ (μ : YoungDiagram) :
    μ.cellPairs₁ ∪ μ.cellPairs₂ = μ.cellPairs :=
  Finset.union_sdiff_of_subset (cellPairs₁_subset μ)

/-- Cardinality of `N(μ)` splits as `|N₁(μ)| + |N₂(μ)|`. -/
theorem card_cellPairs_eq (μ : YoungDiagram) :
    μ.cellPairs.card = μ.cellPairs₁.card + μ.cellPairs₂.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_cellPairs₁_cellPairs₂ μ),
    cellPairs₁_union_cellPairs₂]

/-- The subset `H₂(μ) ⊆ H(μ) \ H₁(μ)` whose labels do not all lie in a single diagonal hook. -/
def hookTriples₂ (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  (μ.hookTriples \ μ.hookTriples₁).filter fun p ↦
    ¬ (diagIdx p.2.1 = diagIdx p.1 ∧ diagIdx p.2.2 = diagIdx p.1)

/-- Explicit filter formula for `YoungDiagram.hookTriples₂`. -/
theorem hookTriples₂_def (μ : YoungDiagram) :
    μ.hookTriples₂ =
      (μ.hookTriples \ μ.hookTriples₁).filter fun p ↦
        ¬ (diagIdx p.2.1 = diagIdx p.1 ∧ diagIdx p.2.2 = diagIdx p.1) :=
  rfl

/-- Coordinate characterization of `H₂(μ)`: all three cells lie in the same row with `u` strictly
below the main diagonal (`u.2 < u.1`), or in the same column with `u` strictly above (`u.1 < u.2`),
and neither `v₁` nor `v₂` equals `u`. -/
@[simp, grind =]
theorem mem_hookTriples₂ {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.hookTriples₂ ↔
      p.1 ∈ μ ∧ p.2.1 ∈ μ ∧ p.2.2 ∈ μ ∧
        ((p.2.1.1 = p.1.1 ∧ p.2.2.1 = p.1.1 ∧
            p.1.2 < p.2.1.2 ∧ p.1.2 < p.2.2.2 ∧ p.1.2 < p.1.1) ∨
         (p.2.1.2 = p.1.2 ∧ p.2.2.2 = p.1.2 ∧
            p.1.1 < p.2.1.1 ∧ p.1.1 < p.2.2.1 ∧ p.1.1 < p.1.2)) := by
  rcases p with ⟨u, v₁, v₂⟩
  rw [hookTriples₂_def, Finset.mem_filter, Finset.mem_sdiff, mem_hookTriples₁, mem_hookTriples]
  dsimp only
  constructor
  · rintro ⟨⟨⟨hu, hv1h, hv2h⟩, hnot1⟩, hnotdiag⟩
    have hv1m : v₁ ∈ μ := hook_subset_cells hu hv1h
    have hv2m : v₂ ∈ μ := hook_subset_cells hu hv2h
    refine ⟨hu, hv1m, hv2m, ?_⟩
    push Not at hnot1
    obtain ⟨hrc, hne1, hne2⟩ := hnot1 ⟨hu, hv1h, hv2h⟩
    rw [mem_hook] at hv1h hv2h
    rcases hv1h with rfl | ⟨_, h1r, h1c⟩ | ⟨_, h1c, h1r⟩
    · exact absurd rfl hne1
    · rcases hv2h with rfl | ⟨_, h2r, h2c⟩ | ⟨_, h2c, h2r⟩
      · exact absurd rfl hne2
      · refine Or.inl ⟨h1r, h2r, h1c, h2c, ?_⟩
        by_contra hle
        apply hnotdiag
        simp only [diagIdx_def, h1r, h2r]
        omega
      · exfalso
        rcases hrc (by omega) with heqc
        omega
    · rcases hv2h with rfl | ⟨_, h2r, h2c⟩ | ⟨_, h2c, h2r⟩
      · exact absurd rfl hne2
      · exfalso
        rcases hrc (by omega) with heqc
        omega
      · refine Or.inr ⟨h1c, h2c, h1r, h2r, ?_⟩
        by_contra hle
        apply hnotdiag
        simp only [diagIdx_def, h1c, h2c]
        omega
  · rintro ⟨hu, hv1m, hv2m, hcases⟩
    rcases hcases with ⟨h1r, h2r, h1c, h2c, hdiag⟩ | ⟨h1c, h2c, h1r, h2r, hdiag⟩
    · have hv1h : v₁ ∈ μ.hook u := mem_hook.mpr (Or.inr (Or.inl ⟨hv1m, h1r, h1c⟩))
      have hv2h : v₂ ∈ μ.hook u := mem_hook.mpr (Or.inr (Or.inl ⟨hv2m, h2r, h2c⟩))
      refine ⟨⟨⟨hu, hv1h, hv2h⟩, ?_⟩, ?_⟩
      · intro ⟨_, hcond⟩
        rcases hcond with ⟨hrne, _⟩ | rfl | rfl
        · exact hrne (h1r.trans h2r.symm)
        · exact h1c.ne rfl
        · exact h2c.ne rfl
      · intro ⟨hd1, _⟩
        simp only [diagIdx_def, h1r] at hd1
        omega
    · have hv1h : v₁ ∈ μ.hook u := mem_hook.mpr (Or.inr (Or.inr ⟨hv1m, h1c, h1r⟩))
      have hv2h : v₂ ∈ μ.hook u := mem_hook.mpr (Or.inr (Or.inr ⟨hv2m, h2c, h2r⟩))
      refine ⟨⟨⟨hu, hv1h, hv2h⟩, ?_⟩, ?_⟩
      · intro ⟨_, hcond⟩
        rcases hcond with ⟨_, hcne⟩ | rfl | rfl
        · exact hcne (h1c.trans h2c.symm)
        · exact h1r.ne rfl
        · exact h2r.ne rfl
      · intro ⟨hd1, _⟩
        simp only [diagIdx_def, h1c] at hd1
        omega

/-- Every triple in `H₂(μ)` belongs to `H(μ)`. -/
theorem hookTriples₂_subset (μ : YoungDiagram) : μ.hookTriples₂ ⊆ μ.hookTriples :=
  (Finset.filter_subset _ _).trans Finset.sdiff_subset

/-- The subset `H₃(μ) = H(μ) \ (H₁(μ) ∪ H₂(μ))`. -/
def hookTriples₃ (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  μ.hookTriples \ (μ.hookTriples₁ ∪ μ.hookTriples₂)

/-- Explicit difference formula for `YoungDiagram.hookTriples₃`. -/
theorem hookTriples₃_def (μ : YoungDiagram) :
    μ.hookTriples₃ = μ.hookTriples \ (μ.hookTriples₁ ∪ μ.hookTriples₂) :=
  rfl

/-- Coordinate characterization of `H₃(μ)`: all three cells lie in a single diagonal hook, in
the same row (with `u.1 ≤ u.2`) or same column (with `u.2 ≤ u.1`), and `v₁, v₂ ≠ u`. -/
@[simp, grind =]
theorem mem_hookTriples₃ {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.hookTriples₃ ↔
      p.1 ∈ μ ∧ p.2.1 ∈ μ ∧ p.2.2 ∈ μ ∧
        ((p.2.1.1 = p.1.1 ∧ p.2.2.1 = p.1.1 ∧
            p.1.2 < p.2.1.2 ∧ p.1.2 < p.2.2.2 ∧ p.1.1 ≤ p.1.2) ∨
         (p.2.1.2 = p.1.2 ∧ p.2.2.2 = p.1.2 ∧
            p.1.1 < p.2.1.1 ∧ p.1.1 < p.2.2.1 ∧ p.1.2 ≤ p.1.1)) := by
  rcases p with ⟨u, v₁, v₂⟩
  rw [hookTriples₃_def, Finset.mem_sdiff, Finset.mem_union, mem_hookTriples₁, mem_hookTriples₂,
    mem_hookTriples]
  dsimp only
  constructor
  · rintro ⟨⟨hu, hv1h, hv2h⟩, hnot12⟩
    have hv1m : v₁ ∈ μ := hook_subset_cells hu hv1h
    have hv2m : v₂ ∈ μ := hook_subset_cells hu hv2h
    refine ⟨hu, hv1m, hv2m, ?_⟩
    obtain ⟨hnot1, hnot2⟩ := not_or.mp hnot12
    push Not at hnot1
    obtain ⟨hrc, hne1, hne2⟩ := hnot1 ⟨hu, hv1h, hv2h⟩
    rw [mem_hook] at hv1h hv2h
    rcases hv1h with rfl | ⟨_, h1r, h1c⟩ | ⟨_, h1c, h1r⟩
    · exact absurd rfl hne1
    · rcases hv2h with rfl | ⟨_, h2r, h2c⟩ | ⟨_, h2c, h2r⟩
      · exact absurd rfl hne2
      · refine Or.inl ⟨h1r, h2r, h1c, h2c, ?_⟩
        by_contra hlt
        exact hnot2 ⟨hu, hv1m, hv2m, Or.inl ⟨h1r, h2r, h1c, h2c, Nat.lt_of_not_ge hlt⟩⟩
      · exfalso
        rcases hrc (by omega) with heqc
        omega
    · rcases hv2h with rfl | ⟨_, h2r, h2c⟩ | ⟨_, h2c, h2r⟩
      · exact absurd rfl hne2
      · exfalso
        rcases hrc (by omega) with heqc
        omega
      · refine Or.inr ⟨h1c, h2c, h1r, h2r, ?_⟩
        by_contra hlt
        exact hnot2 ⟨hu, hv1m, hv2m, Or.inr ⟨h1c, h2c, h1r, h2r, Nat.lt_of_not_ge hlt⟩⟩
  · rintro ⟨hu, hv1m, hv2m, hcases⟩
    rcases hcases with ⟨h1r, h2r, h1c, h2c, hdiag⟩ | ⟨h1c, h2c, h1r, h2r, hdiag⟩
    · have hv1h : v₁ ∈ μ.hook u := mem_hook.mpr (Or.inr (Or.inl ⟨hv1m, h1r, h1c⟩))
      have hv2h : v₂ ∈ μ.hook u := mem_hook.mpr (Or.inr (Or.inl ⟨hv2m, h2r, h2c⟩))
      refine ⟨⟨hu, hv1h, hv2h⟩, ?_⟩
      rintro (⟨_, hcond⟩ | ⟨_, _, _, h2cases⟩)
      · rcases hcond with ⟨hrne, _⟩ | rfl | rfl
        · exact hrne (h1r.trans h2r.symm)
        · exact h1c.ne rfl
        · exact h2c.ne rfl
      · rcases h2cases with ⟨_, _, _, _, hlt⟩ | ⟨_, h2c', _, _, _⟩ <;> omega
    · have hv1h : v₁ ∈ μ.hook u := mem_hook.mpr (Or.inr (Or.inr ⟨hv1m, h1c, h1r⟩))
      have hv2h : v₂ ∈ μ.hook u := mem_hook.mpr (Or.inr (Or.inr ⟨hv2m, h2c, h2r⟩))
      refine ⟨⟨hu, hv1h, hv2h⟩, ?_⟩
      rintro (⟨_, hcond⟩ | ⟨_, _, _, h2cases⟩)
      · rcases hcond with ⟨_, hcne⟩ | rfl | rfl
        · exact hcne (h1c.trans h2c.symm)
        · exact h1r.ne rfl
        · exact h2r.ne rfl
      · rcases h2cases with ⟨_, h2r', _, _, _⟩ | ⟨_, _, _, _, hlt⟩ <;> omega

/-- Every triple in `H₃(μ)` belongs to `H(μ)`. -/
theorem hookTriples₃_subset (μ : YoungDiagram) : μ.hookTriples₃ ⊆ μ.hookTriples :=
  Finset.sdiff_subset

/-- The subsets `H₁(μ)` and `H₂(μ)` are disjoint. -/
theorem disjoint_hookTriples₁_hookTriples₂ (μ : YoungDiagram) :
    Disjoint μ.hookTriples₁ μ.hookTriples₂ :=
  Finset.disjoint_left.mpr fun _ hp1 hp2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp2).1).2 hp1

/-- The subsets `H₁(μ)` and `H₃(μ)` are disjoint. -/
theorem disjoint_hookTriples₁_hookTriples₃ (μ : YoungDiagram) :
    Disjoint μ.hookTriples₁ μ.hookTriples₃ :=
  Finset.disjoint_left.mpr fun _ hp1 hp3 ↦
    (Finset.mem_sdiff.mp hp3).2 (Finset.mem_union_left _ hp1)

/-- The subsets `H₂(μ)` and `H₃(μ)` are disjoint. -/
theorem disjoint_hookTriples₂_hookTriples₃ (μ : YoungDiagram) :
    Disjoint μ.hookTriples₂ μ.hookTriples₃ :=
  Finset.disjoint_left.mpr fun _ hp2 hp3 ↦
    (Finset.mem_sdiff.mp hp3).2 (Finset.mem_union_right _ hp2)

/-- The subsets `H₁(μ)`, `H₂(μ)`, and `H₃(μ)` partition `H(μ)`. -/
theorem hookTriples_union_eq (μ : YoungDiagram) :
    μ.hookTriples₁ ∪ μ.hookTriples₂ ∪ μ.hookTriples₃ = μ.hookTriples := by
  rw [hookTriples₃_def, Finset.union_sdiff_of_subset]
  exact Finset.union_subset (hookTriples₁_subset μ) (hookTriples₂_subset μ)

/-- Cardinality of `H(μ)` splits as `|H₁(μ)| + |H₂(μ)| + |H₃(μ)|`. -/
theorem card_hookTriples_eq (μ : YoungDiagram) :
    μ.hookTriples.card = μ.hookTriples₁.card + μ.hookTriples₂.card + μ.hookTriples₃.card := by
  have h12 : Disjoint μ.hookTriples₁ μ.hookTriples₂ := disjoint_hookTriples₁_hookTriples₂ μ
  have h123 : Disjoint (μ.hookTriples₁ ∪ μ.hookTriples₂) μ.hookTriples₃ :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_hookTriples₁_hookTriples₃ μ, disjoint_hookTriples₂_hookTriples₃ μ⟩
  rw [← hookTriples_union_eq μ, Finset.card_union_of_disjoint h123,
    Finset.card_union_of_disjoint h12]

/-! ### General `k`-label configuration sets `H^k(μ)`, `N^k(μ)`, `C^k(μ)` -/

/-- The set `H^k(μ)` of configurations `(u, v)` with `u ∈ μ` and `v : Fin k → μ.hook u`. -/
def hookConfigs (μ : YoungDiagram) (k : ℕ) : Finset ((ℕ × ℕ) × (Fin k → ℕ × ℕ)) :=
  (μ.cells ×ˢ Fintype.piFinset fun _ : Fin k ↦ μ.cells).filter
    fun p ↦ ∀ i : Fin k, p.2 i ∈ μ.hook p.1

/-- Explicit filter formula for `YoungDiagram.hookConfigs`. -/
theorem hookConfigs_def (μ : YoungDiagram) (k : ℕ) :
    μ.hookConfigs k =
      (μ.cells ×ˢ Fintype.piFinset fun _ : Fin k ↦ μ.cells).filter
        fun p ↦ ∀ i : Fin k, p.2 i ∈ μ.hook p.1 :=
  rfl

@[simp, grind =]
theorem mem_hookConfigs {μ : YoungDiagram} {k : ℕ} {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} :
    p ∈ μ.hookConfigs k ↔ p.1 ∈ μ ∧ ∀ i : Fin k, p.2 i ∈ μ.hook p.1 := by
  simp only [hookConfigs_def, Finset.mem_filter, Finset.mem_product, mem_cells,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨hu, _⟩, hv⟩
    exact ⟨hu, hv⟩
  · rintro ⟨hu, hv⟩
    exact ⟨⟨hu, fun i ↦ hook_subset_cells hu (hv i)⟩, hv⟩

/-- The cardinality of `H^k(μ)` is `∑ u ∈ μ.cells, μ.hookLength u ^ k`. -/
@[simp, grind =]
theorem card_hookConfigs (μ : YoungDiagram) (k : ℕ) :
    (μ.hookConfigs k).card = ∑ u ∈ μ.cells, μ.hookLength u ^ k := by
  have hmaps : ∀ p ∈ μ.hookConfigs k, p.1 ∈ μ.cells := fun p hp ↦ (mem_hookConfigs.mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hfib : (μ.hookConfigs k).filter (fun p ↦ p.1 = u) =
      {u} ×ˢ Fintype.piFinset fun _ : Fin k ↦ μ.hook u := by
    ext ⟨a, v⟩
    simp only [Finset.mem_filter, mem_hookConfigs, Finset.mem_product, Finset.mem_singleton,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨_, hv⟩, rfl⟩
      exact ⟨rfl, hv⟩
    · rintro ⟨rfl, hv⟩
      exact ⟨⟨hu, hv⟩, rfl⟩
  rw [hfib, Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_piFinset_const,
    card_hook]

/-- The set `N^k(μ)` of `k`-tuples `v : Fin k → μ.cells`. -/
def cellConfigs (μ : YoungDiagram) (k : ℕ) : Finset (Fin k → ℕ × ℕ) :=
  Fintype.piFinset fun _ : Fin k ↦ μ.cells

/-- Explicit formula for `YoungDiagram.cellConfigs`. -/
theorem cellConfigs_def (μ : YoungDiagram) (k : ℕ) :
    μ.cellConfigs k = Fintype.piFinset fun _ : Fin k ↦ μ.cells :=
  rfl

@[simp, grind =]
theorem mem_cellConfigs {μ : YoungDiagram} {k : ℕ} {v : Fin k → ℕ × ℕ} :
    v ∈ μ.cellConfigs k ↔ ∀ i : Fin k, v i ∈ μ := by
  simp [cellConfigs_def]

/-- The cardinality of `N^k(μ)` is `μ.card ^ k`. -/
@[simp, grind =]
theorem card_cellConfigs (μ : YoungDiagram) (k : ℕ) :
    (μ.cellConfigs k).card = μ.card ^ k := by
  rw [cellConfigs_def, Fintype.card_piFinset_const, YoungDiagram.card]

/-- The set `C^k(μ)` of configurations `(u, v)` with `u ∈ μ` and `v : Fin k → μ.contentArmLeg u`.
-/
def contentConfigs (μ : YoungDiagram) (k : ℕ) : Finset ((ℕ × ℕ) × (Fin k → ℕ × ℕ)) :=
  (μ.cells ×ˢ Fintype.piFinset fun _ : Fin k ↦ μ.cells).filter
    fun p ↦ ∀ i : Fin k, p.2 i ∈ μ.contentArmLeg p.1

/-- Explicit filter formula for `YoungDiagram.contentConfigs`. -/
theorem contentConfigs_def (μ : YoungDiagram) (k : ℕ) :
    μ.contentConfigs k =
      (μ.cells ×ˢ Fintype.piFinset fun _ : Fin k ↦ μ.cells).filter
        fun p ↦ ∀ i : Fin k, p.2 i ∈ μ.contentArmLeg p.1 :=
  rfl

@[simp, grind =]
theorem mem_contentConfigs {μ : YoungDiagram} {k : ℕ} {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} :
    p ∈ μ.contentConfigs k ↔ p.1 ∈ μ ∧ ∀ i : Fin k, p.2 i ∈ μ.contentArmLeg p.1 := by
  simp only [contentConfigs_def, Finset.mem_filter, Finset.mem_product, mem_cells,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨hu, _⟩, hv⟩
    exact ⟨hu, hv⟩
  · rintro ⟨hu, hv⟩
    exact ⟨⟨hu, fun i ↦ contentArmLeg_subset_cells μ p.1 (hv i)⟩, hv⟩

/-- The cardinality of `C^k(μ)` is `∑ u ∈ μ.cells, (cellContent u).natAbs ^ k`. -/
@[simp, grind =]
theorem card_contentConfigs (μ : YoungDiagram) (k : ℕ) :
    (μ.contentConfigs k).card = ∑ u ∈ μ.cells, (cellContent u).natAbs ^ k := by
  have hmaps : ∀ p ∈ μ.contentConfigs k, p.1 ∈ μ.cells := fun p hp ↦ (mem_contentConfigs.mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hfib : (μ.contentConfigs k).filter (fun p ↦ p.1 = u) =
      {u} ×ˢ Fintype.piFinset fun _ : Fin k ↦ μ.contentArmLeg u := by
    ext ⟨a, v⟩
    simp only [Finset.mem_filter, mem_contentConfigs, Finset.mem_product, Finset.mem_singleton,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨_, hv⟩, rfl⟩
      exact ⟨rfl, hv⟩
    · rintro ⟨rfl, hv⟩
      exact ⟨⟨hu, hv⟩, rfl⟩
  rw [hfib, Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_piFinset_const,
    card_contentArmLeg hu]

end YoungDiagram

/-! ### Concrete partition example `(5, 5, 4, 2)` and hook-shape witnesses -/

namespace Nat.Partition

/-- The partition `(5, 5, 4, 2) ⊢ 16` from Example `objex` of `arXiv:2403.05072`. -/
def example5542 : (16 : ℕ).Partition :=
  Nat.Partition.ofSums 16 {5, 5, 4, 2} (by decide)

@[simp]
theorem example5542_parts : example5542.parts = {5, 5, 4, 2} := by
  simp [example5542, Multiset.filter_eq_self]

/-- Non-hook witness: `(5, 5, 4, 2)` contains cell `(1, 1)` (1-indexed `(2, 2)`), so it is not a
hook diagram. -/
theorem not_isHookDiagram_example5542 : ¬ example5542.IsHookDiagram := by
  rw [isHookDiagram_iff, YoungDiagram.isHookDiagram_def, not_not,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition, example5542_parts]
  have hsort : ({5, 5, 4, 2} : Multiset ℕ).sort (· ≥ ·) = [5, 5, 4, 2] := by
    change (([5, 5, 4, 2] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = [5, 5, 4, 2]
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (by decide)
  rw [hsort]
  decide

/-- Membership of the three sample tuples from Example `objex` (shifted to 0-based coordinates) in
`H(λ)`, `N(λ)`, and `C(λ)` for `λ = (5, 5, 4, 2)`. -/
theorem example5542_objex_witnesses :
    ((0, 2), (0, 3), (2, 2)) ∈ (YoungDiagram.ofPartition example5542).hookTriples ∧
      ((1, 1), (1, 1)) ∈ (YoungDiagram.ofPartition example5542).cellPairs ∧
      ((1, 4), (1, 3), (1, 1)) ∈ (YoungDiagram.ofPartition example5542).contentTriples := by
  set μ := YoungDiagram.ofPartition example5542
  have hsort : example5542.parts.sort (· ≥ ·) = [5, 5, 4, 2] := by
    rw [example5542_parts]
    change (([5, 5, 4, 2] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = [5, 5, 4, 2]
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (by decide)
  have hmem : ∀ i j : ℕ, (i, j) ∈ μ ↔ j < ([5, 5, 4, 2] : List ℕ).getD i 0 := fun i j ↦ by
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition, hsort]
  refine ⟨?_, ?_, ?_⟩
  · rw [YoungDiagram.mem_hookTriples]
    refine ⟨(hmem 0 2).mpr (by decide), ?_, ?_⟩
    · exact YoungDiagram.mem_hook.mpr
        (Or.inr (Or.inl ⟨(hmem 0 3).mpr (by decide), rfl, by dsimp; omega⟩))
    · exact YoungDiagram.mem_hook.mpr
        (Or.inr (Or.inr ⟨(hmem 2 2).mpr (by decide), rfl, by dsimp; omega⟩))
  · rw [YoungDiagram.mem_cellPairs]
    exact ⟨(hmem 1 1).mpr (by decide), (hmem 1 1).mpr (by decide)⟩
  · rw [YoungDiagram.mem_contentTriples]
    have h14 : (1, 4) ∈ μ := (hmem 1 4).mpr (by decide)
    refine ⟨h14, ?_, ?_⟩
    · exact (YoungDiagram.mem_contentArmLeg_of_lt h14 (by dsimp; omega)).mpr
        ⟨rfl, by dsimp; omega, by dsimp; omega⟩
    · exact (YoungDiagram.mem_contentArmLeg_of_lt h14 (by dsimp; omega)).mpr
        ⟨rfl, by dsimp; omega, by dsimp; omega⟩

/-- Positive hook witness: the partition `(3, 1) ⊢ 4` (`TauCeti.Nat.Partition.singletonSecondRow 2`)
is a hook diagram. -/
theorem isHookDiagram_singletonSecondRow (k : ℕ) :
    (TauCeti.Nat.Partition.singletonSecondRow k).IsHookDiagram := by
  rw [isHookDiagram_iff, YoungDiagram.isHookDiagram_iff_rowLen_le_one,
    YoungDiagram.rowLen_ofPartition_singletonSecondRow_one]

end Nat.Partition
