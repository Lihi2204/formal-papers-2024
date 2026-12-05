module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.VerticalStrip

/-!
# Core Combinatorial Definitions for Growth Diagrams and Littlewood Identities

Foundational strip finsets, partition families, halving and doubling operations on Young diagrams,
and local growth rule structures for Florian Schreier-Aigner, *Growth diagram proofs for the
Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`). All declarations in this module rely
only on standard Lean axioms.

## Main declarations

- Lattice/enumeration helpers: `rowLen_sup`, `rowLen_inf`, `colLen_sup`, `colLen_inf`,
  `transpose_sup`, `transpose_inf`, `card_sdiff_of_le`, `card_sdiff_eq_iff_of_le`,
  `diagramsOfCard`.
- Commutation finsets (§2.2): `upSet`, `downSet`, `downSetUpTo`, `upDualSet`, `downDualSet`,
  `downDualSetPair`.
- Partition families, halving/doubling, and projection finsets (§3.1): `allPartitions`,
  `evenRowPartitions`, `evenColPartitions`, `kAsymPartitions`, `lamMinus`, `lamPlus`,
  `oddRowCount`, `doubleRows`, `projUpSet`, `projDownSet`, `projDualDownSet`, `projDownUnion`,
  `projDualDownUnion`.
- Growth rule structures (§2.3, §3.2): `LocalGrowthRules`, `LocalGrowthRules.IsSymmetric`,
  `LocalDualGrowthRules`, `LocalTriangularGrowthRules`, `LocalTriangularDualGrowthRules`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Young's Lattice and Finite Diagram Enumeration Helpers -/

/-- Scoped decidable equality on `YoungDiagram` induced by equality of finite cell sets. -/
scoped instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram :=
  fun μ ν ↦ decidable_of_iff (μ.cells = ν.cells)
    ⟨fun h ↦ by ext c; simpa [← YoungDiagram.mem_cells] using congrArg (c ∈ ·) h,
      congrArg YoungDiagram.cells⟩
private theorem nat_eq_of_forall_lt_iff {a b : ℕ} (h : ∀ k, k < a ↔ k < b) : a = b :=
  le_antisymm (not_lt.mp fun hlt ↦ lt_irrefl b ((h b).mp hlt))
    (not_lt.mp fun hlt ↦ lt_irrefl a ((h a).mpr hlt))

/-- Row lengths of `lam ⊔ rho` in Young's lattice are pointwise maxima. -/
@[simp, grind =] theorem rowLen_sup (lam rho : YoungDiagram) (i : ℕ) :
    (lam ⊔ rho).rowLen i = max (lam.rowLen i) (rho.rowLen i) :=
  nat_eq_of_forall_lt_iff fun j ↦ by simp [← YoungDiagram.mem_iff_lt_rowLen, lt_max_iff]
/-- Row lengths of `lam ⊓ rho` in Young's lattice are pointwise minima. -/
@[simp, grind =] theorem rowLen_inf (lam rho : YoungDiagram) (i : ℕ) :
    (lam ⊓ rho).rowLen i = min (lam.rowLen i) (rho.rowLen i) :=
  nat_eq_of_forall_lt_iff fun j ↦ by simp [← YoungDiagram.mem_iff_lt_rowLen, lt_min_iff]
/-- Column lengths of `lam ⊔ rho` in Young's lattice are pointwise maxima. -/
@[simp, grind =] theorem colLen_sup (lam rho : YoungDiagram) (j : ℕ) :
    (lam ⊔ rho).colLen j = max (lam.colLen j) (rho.colLen j) :=
  nat_eq_of_forall_lt_iff fun i ↦ by simp [← YoungDiagram.mem_iff_lt_colLen, lt_max_iff]
/-- Column lengths of `lam ⊓ rho` in Young's lattice are pointwise minima. -/
@[simp, grind =] theorem colLen_inf (lam rho : YoungDiagram) (j : ℕ) :
    (lam ⊓ rho).colLen j = min (lam.colLen j) (rho.colLen j) :=
  nat_eq_of_forall_lt_iff fun i ↦ by simp [← YoungDiagram.mem_iff_lt_colLen, lt_min_iff]
/-- Conjugation commutes with join in Young's lattice. -/
@[simp, grind =] theorem transpose_sup (lam rho : YoungDiagram) :
    (lam ⊔ rho).transpose = lam.transpose ⊔ rho.transpose := by ext c; simp
/-- Conjugation commutes with meet in Young's lattice. -/
@[simp, grind =] theorem transpose_inf (lam rho : YoungDiagram) :
    (lam ⊓ rho).transpose = lam.transpose ⊓ rho.transpose := by ext c; simp
private theorem card_mono {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.card ≤ ν.card :=
  Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h)
/-- Cell count of a skew shape `ν / μ` when `μ ≤ ν`. -/
theorem card_sdiff_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) :
    (ν.cells \ μ.cells).card = ν.card - μ.card :=
  Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h)
/-- For `μ ≤ ν`, the skew diagram `ν / μ` has `k` cells iff `ν.card = μ.card + k`. -/
theorem card_sdiff_eq_iff_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) {k : ℕ} :
    (ν.cells \ μ.cells).card = k ↔ ν.card = μ.card + k := by
  have := card_mono h; rw [card_sdiff_of_le h]; omega

/-- The finite set of all Young diagrams with exactly `N` cells. -/
def diagramsOfCard (N : ℕ) : Finset YoungDiagram :=
  Finset.univ.image (YoungDiagram.ofPartition (n := N))
theorem diagramsOfCard_def (N : ℕ) :
    diagramsOfCard N = Finset.univ.image (YoungDiagram.ofPartition (n := N)) := by rfl
@[simp, grind =] theorem mem_diagramsOfCard {μ : YoungDiagram} {N : ℕ} :
    μ ∈ diagramsOfCard N ↔ μ.card = N := by
  rw [diagramsOfCard_def, Finset.mem_image]
  refine ⟨by rintro ⟨p, -, rfl⟩; exact YoungDiagram.card_ofPartition p, fun h ↦ ?_⟩
  subst h
  exact ⟨TauCeti.shapePartition μ, Finset.mem_univ _, TauCeti.ofPartition_shapePartition μ⟩

/-! ### Decidability of Horizontal and Vertical Strip Relations -/

private theorem interlacedBy_iff_lt {μ ν : YoungDiagram} :
    μ.InterlacedBy ν ↔ ∀ i < max (μ.colLen 0) (ν.colLen 0),
      μ.rowLen (i + 1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i := by
  rw [YoungDiagram.interlacedBy_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
  · exact h i hi
  · rw [not_lt, max_le_iff] at hi; rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega),
      YoungDiagram.rowLen_eq_zero_of_colLen_le hi.2,
      YoungDiagram.rowLen_eq_zero_of_colLen_le hi.1]; exact ⟨le_rfl, le_rfl⟩
private theorem isVerticalStrip_iff_lt {μ ν : YoungDiagram} :
    μ.IsVerticalStrip ν ↔ ∀ i < max (μ.colLen 0) (ν.colLen 0),
      ν.rowLen i ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i + 1 := by
  rw [YoungDiagram.isVerticalStrip_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
  · exact h i hi
  · rw [not_lt, max_le_iff] at hi; rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi.1,
      YoungDiagram.rowLen_eq_zero_of_colLen_le hi.2]; omega
/-- Scoped decidability instance for horizontal-strip interlacing `μ.InterlacedBy ν`. -/
scoped instance instDecidableInterlacedBy (μ ν : YoungDiagram) : Decidable (μ.InterlacedBy ν) :=
  decidable_of_iff (∀ i ∈ Finset.range (max (μ.colLen 0) (ν.colLen 0)),
    μ.rowLen (i + 1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i)
    (by simp only [Finset.mem_range, ← interlacedBy_iff_lt])
/-- Scoped decidability instance for the vertical-strip relation `μ.IsVerticalStrip ν`. -/
scoped instance instDecidableIsVerticalStrip (μ ν : YoungDiagram) :
    Decidable (μ.IsVerticalStrip ν) :=
  decidable_of_iff (∀ i ∈ Finset.range (max (μ.colLen 0) (ν.colLen 0)),
    ν.rowLen i ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i + 1)
    (by simp only [Finset.mem_range, ← isVerticalStrip_iff_lt])

/-! ### Commutation Strip Finsets -/

/-- Upper horizontal-strip commutation finset `𝒰(lam, rho, k)`. -/
def upSet (lam rho : YoungDiagram) (k : ℕ) : Finset YoungDiagram :=
  (diagramsOfCard ((lam ⊔ rho).card + k)).filter fun ν ↦ ν.InterlacedBy lam ∧ ν.InterlacedBy rho
theorem upSet_def (lam rho : YoungDiagram) (k : ℕ) :
    upSet lam rho k = (diagramsOfCard ((lam ⊔ rho).card + k)).filter fun ν ↦
      ν.InterlacedBy lam ∧ ν.InterlacedBy rho := by rfl
@[simp, grind =] theorem mem_upSet {lam rho ν : YoungDiagram} {k : ℕ} : ν ∈ upSet lam rho k ↔
    ν.InterlacedBy lam ∧ ν.InterlacedBy rho ∧ ν.card = (lam ⊔ rho).card + k := by
  rw [upSet_def, Finset.mem_filter, mem_diagramsOfCard]; tauto
theorem mem_upSet_iff_sdiff {lam rho ν : YoungDiagram} {k : ℕ} : ν ∈ upSet lam rho k ↔
    ν.InterlacedBy lam ∧ ν.InterlacedBy rho ∧ (ν.cells \ (lam ⊔ rho).cells).card = k := by
  rw [mem_upSet]; exact and_congr_right fun h1 ↦ and_congr_right fun h2 ↦
    (card_sdiff_eq_iff_of_le (sup_le h1.le h2.le)).symm
theorem upSet_comm (lam rho : YoungDiagram) (k : ℕ) : upSet lam rho k = upSet rho lam k := by
  ext ν; simp only [mem_upSet, sup_comm]; tauto

/-- Lower horizontal-strip commutation finset `𝒟(lam, rho, k)`. -/
def downSet (lam rho : YoungDiagram) (k : ℕ) : Finset YoungDiagram :=
  (diagramsOfCard ((lam ⊓ rho).card - k)).filter fun μ ↦
    lam.InterlacedBy μ ∧ rho.InterlacedBy μ ∧ μ.card + k = (lam ⊓ rho).card
theorem downSet_def (lam rho : YoungDiagram) (k : ℕ) :
    downSet lam rho k = (diagramsOfCard ((lam ⊓ rho).card - k)).filter fun μ ↦
      lam.InterlacedBy μ ∧ rho.InterlacedBy μ ∧ μ.card + k = (lam ⊓ rho).card := by rfl
@[simp, grind =] theorem mem_downSet {lam rho μ : YoungDiagram} {k : ℕ} : μ ∈ downSet lam rho k ↔
    lam.InterlacedBy μ ∧ rho.InterlacedBy μ ∧ μ.card + k = (lam ⊓ rho).card := by
  rw [downSet_def, Finset.mem_filter, mem_diagramsOfCard]
  exact ⟨fun h ↦ h.2, fun ⟨h1, h2, hc⟩ ↦ ⟨by omega, h1, h2, hc⟩⟩
theorem mem_downSet_iff_sdiff {lam rho μ : YoungDiagram} {k : ℕ} : μ ∈ downSet lam rho k ↔
    lam.InterlacedBy μ ∧ rho.InterlacedBy μ ∧ ((lam ⊓ rho).cells \ μ.cells).card = k := by
  rw [mem_downSet]; refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ?_
  rw [card_sdiff_eq_iff_of_le (le_inf h1.le h2.le), eq_comm]
theorem downSet_comm (lam rho : YoungDiagram) (k : ℕ) :
    downSet lam rho k = downSet rho lam k := by ext μ; simp only [mem_downSet, inf_comm]; tauto
theorem downSet_eq_empty_of_gt {lam rho : YoungDiagram} {k : ℕ} (hk : (lam ⊓ rho).card < k) :
    downSet lam rho k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ; rw [mem_downSet] at hμ; omega
theorem disjoint_downSet {lam rho : YoungDiagram} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (downSet lam rho i) (downSet lam rho j) := by
  rw [Finset.disjoint_left]; intro μ hi hj; rw [mem_downSet] at hi hj; omega

/-- Cumulative lower commutation union `⋃_{i=0}^k 𝒟(lam, rho, i)`. -/
def downSetUpTo (lam rho : YoungDiagram) (k : ℕ) : Finset YoungDiagram :=
  (Finset.range (k + 1)).biUnion (downSet lam rho)
theorem downSetUpTo_def (lam rho : YoungDiagram) (k : ℕ) :
    downSetUpTo lam rho k = (Finset.range (k + 1)).biUnion (downSet lam rho) := by rfl
theorem mem_downSetUpTo {lam rho μ : YoungDiagram} {k : ℕ} :
    μ ∈ downSetUpTo lam rho k ↔ ∃ i ≤ k, μ ∈ downSet lam rho i := by
  rw [downSetUpTo_def, Finset.mem_biUnion]; simp only [Finset.mem_range, Nat.lt_succ_iff]
@[simp, grind =] theorem mem_downSetUpTo_iff_card {lam rho μ : YoungDiagram} {k : ℕ} :
    μ ∈ downSetUpTo lam rho k ↔
      lam.InterlacedBy μ ∧ rho.InterlacedBy μ ∧ (lam ⊓ rho).card ≤ μ.card + k := by
  rw [mem_downSetUpTo]; refine ⟨?_, fun ⟨h1, h2, hle⟩ ↦ ?_⟩
  · rintro ⟨i, hik, hμ⟩; rw [mem_downSet] at hμ; exact ⟨hμ.1, hμ.2.1, by omega⟩
  · have := card_mono (le_inf h1.le h2.le)
    exact ⟨(lam ⊓ rho).card - μ.card, by omega, mem_downSet.mpr ⟨h1, h2, by omega⟩⟩
theorem card_downSetUpTo (lam rho : YoungDiagram) (k : ℕ) :
    (downSetUpTo lam rho k).card = ∑ i ∈ Finset.range (k + 1), (downSet lam rho i).card := by
  rw [downSetUpTo_def]; exact Finset.card_biUnion fun _ _ _ _ hij ↦ disjoint_downSet hij
theorem downSetUpTo_comm (lam rho : YoungDiagram) (k : ℕ) :
    downSetUpTo lam rho k = downSetUpTo rho lam k := by
  ext μ; simp only [mem_downSetUpTo_iff_card, inf_comm]; tauto
theorem mem_downSetUpTo_comm {lam rho μ : YoungDiagram} {k : ℕ} :
    μ ∈ downSetUpTo lam rho k ↔ μ ∈ downSetUpTo rho lam k := by rw [downSetUpTo_comm]

/-- Dual upper commutation finset `𝒰^*(lam, rho, k)` (`lam ≺' ν` and `rho ≺ ν`). -/
def upDualSet (lam rho : YoungDiagram) (k : ℕ) : Finset YoungDiagram :=
  (diagramsOfCard ((lam ⊔ rho).card + k)).filter fun ν ↦
    ν.IsVerticalStrip lam ∧ ν.InterlacedBy rho
theorem upDualSet_def (lam rho : YoungDiagram) (k : ℕ) :
    upDualSet lam rho k = (diagramsOfCard ((lam ⊔ rho).card + k)).filter fun ν ↦
      ν.IsVerticalStrip lam ∧ ν.InterlacedBy rho := by rfl
@[simp, grind =] theorem mem_upDualSet {lam rho ν : YoungDiagram} {k : ℕ} :
    ν ∈ upDualSet lam rho k ↔
      ν.IsVerticalStrip lam ∧ ν.InterlacedBy rho ∧ ν.card = (lam ⊔ rho).card + k := by
  rw [upDualSet_def, Finset.mem_filter, mem_diagramsOfCard]; tauto
theorem mem_upDualSet_iff_sdiff {lam rho ν : YoungDiagram} {k : ℕ} : ν ∈ upDualSet lam rho k ↔
    ν.IsVerticalStrip lam ∧ ν.InterlacedBy rho ∧ (ν.cells \ (lam ⊔ rho).cells).card = k := by
  rw [mem_upDualSet]; exact and_congr_right fun h1 ↦ and_congr_right fun h2 ↦
    (card_sdiff_eq_iff_of_le (sup_le h1.le h2.le)).symm

/-- Dual lower commutation finset `𝒟^*(lam, rho, k)` (`μ ≺ lam` and `μ ≺' rho`). -/
def downDualSet (lam rho : YoungDiagram) (k : ℕ) : Finset YoungDiagram :=
  (diagramsOfCard ((lam ⊓ rho).card - k)).filter fun μ ↦
    lam.InterlacedBy μ ∧ rho.IsVerticalStrip μ ∧ μ.card + k = (lam ⊓ rho).card
theorem downDualSet_def (lam rho : YoungDiagram) (k : ℕ) :
    downDualSet lam rho k = (diagramsOfCard ((lam ⊓ rho).card - k)).filter fun μ ↦
      lam.InterlacedBy μ ∧ rho.IsVerticalStrip μ ∧ μ.card + k = (lam ⊓ rho).card := by rfl
@[simp, grind =] theorem mem_downDualSet {lam rho μ : YoungDiagram} {k : ℕ} :
    μ ∈ downDualSet lam rho k ↔
      lam.InterlacedBy μ ∧ rho.IsVerticalStrip μ ∧ μ.card + k = (lam ⊓ rho).card := by
  rw [downDualSet_def, Finset.mem_filter, mem_diagramsOfCard]
  exact ⟨fun h ↦ h.2, fun ⟨h1, h2, hc⟩ ↦ ⟨by omega, h1, h2, hc⟩⟩
theorem mem_downDualSet_iff_sdiff {lam rho μ : YoungDiagram} {k : ℕ} : μ ∈ downDualSet lam rho k ↔
    lam.InterlacedBy μ ∧ rho.IsVerticalStrip μ ∧ ((lam ⊓ rho).cells \ μ.cells).card = k := by
  rw [mem_downDualSet]; refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ?_
  rw [card_sdiff_eq_iff_of_le (le_inf h1.le h2.le), eq_comm]
theorem downDualSet_eq_empty_of_gt {lam rho : YoungDiagram} {k : ℕ} (hk : (lam ⊓ rho).card < k) :
    downDualSet lam rho k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ; rw [mem_downDualSet] at hμ; omega
theorem disjoint_downDualSet {lam rho : YoungDiagram} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (downDualSet lam rho i) (downDualSet lam rho j) := by
  rw [Finset.disjoint_left]; intro μ hi hj; rw [mem_downDualSet] at hi hj; omega

/-- Two-fiber dual domain `𝒟^*(lam, rho, k) ∪ 𝒟^*(lam, rho, k - 1)` with `𝒟^*(·, ·, -1) = ∅`. -/
def downDualSetPair (lam rho : YoungDiagram) : ℕ → Finset YoungDiagram
  | 0 => downDualSet lam rho 0
  | k + 1 => downDualSet lam rho (k + 1) ∪ downDualSet lam rho k
theorem downDualSetPair_def (lam rho : YoungDiagram) (k : ℕ) :
    downDualSetPair lam rho k = match k with
      | 0 => downDualSet lam rho 0
      | k + 1 => downDualSet lam rho (k + 1) ∪ downDualSet lam rho k := by cases k <;> rfl
@[simp, grind =] theorem downDualSetPair_zero (lam rho : YoungDiagram) :
    downDualSetPair lam rho 0 = downDualSet lam rho 0 := by rfl
@[simp, grind =] theorem downDualSetPair_succ (lam rho : YoungDiagram) (k : ℕ) :
    downDualSetPair lam rho (k + 1) =
      downDualSet lam rho (k + 1) ∪ downDualSet lam rho k := by rfl
theorem mem_downDualSetPair {lam rho μ : YoungDiagram} {k : ℕ} : μ ∈ downDualSetPair lam rho k ↔
    μ ∈ downDualSet lam rho k ∨ (1 ≤ k ∧ μ ∈ downDualSet lam rho (k - 1)) := by cases k <;> simp
theorem mem_downDualSetPair_iff_card {lam rho μ : YoungDiagram} {k : ℕ} :
    μ ∈ downDualSetPair lam rho k ↔ lam.InterlacedBy μ ∧ rho.IsVerticalStrip μ ∧
      (μ.card + k = (lam ⊓ rho).card ∨ μ.card + k = (lam ⊓ rho).card + 1) := by
  rw [mem_downDualSetPair, mem_downDualSet, mem_downDualSet]; refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2, hc⟩ | ⟨_, h1, h2, hc⟩); · exact ⟨h1, h2, Or.inl hc⟩
    exact ⟨h1, h2, Or.inr (by omega)⟩
  · rintro ⟨h1, h2, hc | hc⟩; · exact Or.inl ⟨h1, h2, hc⟩
    have := card_mono (le_inf h1.le h2.le); exact Or.inr ⟨by omega, h1, h2, by omega⟩
theorem card_downDualSetPair_zero (lam rho : YoungDiagram) :
    (downDualSetPair lam rho 0).card = (downDualSet lam rho 0).card := by rfl
theorem card_downDualSetPair_succ (lam rho : YoungDiagram) (k : ℕ) :
    (downDualSetPair lam rho (k + 1)).card =
      (downDualSet lam rho (k + 1)).card + (downDualSet lam rho k).card := by
  rw [downDualSetPair_succ, Finset.card_union_of_disjoint (disjoint_downDualSet (by omega))]

/-! ### Partition Families, Halving/Doubling Maps, and Projection Finsets -/

/-- The family `ℙ` of all Young diagrams (partitions). -/
def allPartitions : Set YoungDiagram := Set.univ
theorem allPartitions_def : allPartitions = Set.univ := by rfl
@[simp] theorem mem_allPartitions (lam : YoungDiagram) : lam ∈ allPartitions := by trivial
instance instDecidableMemAllPartitions : DecidablePred (· ∈ allPartitions) :=
  fun _ ↦ decidable_of_iff True (by simp)

/-- The family `ℙ_e` of Young diagrams whose row lengths (parts) are all even. -/
def evenRowPartitions : Set YoungDiagram := {lam | ∀ i, Even (lam.rowLen i)}
theorem evenRowPartitions_def : evenRowPartitions = {lam | ∀ i, Even (lam.rowLen i)} := by rfl
@[simp, grind =] theorem mem_evenRowPartitions {lam : YoungDiagram} :
    lam ∈ evenRowPartitions ↔ ∀ i, Even (lam.rowLen i) := by rfl
theorem bot_mem_evenRowPartitions : (⊥ : YoungDiagram) ∈ evenRowPartitions := by simp
private theorem mem_evenRowPartitions_iff_lt {lam : YoungDiagram} :
    lam ∈ evenRowPartitions ↔ ∀ i < lam.colLen 0, Even (lam.rowLen i) := by
  rw [mem_evenRowPartitions]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i < lam.colLen 0
  · exact h i hi
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hi)]; exact Even.zero
instance instDecidableMemEvenRowPartitions : DecidablePred (· ∈ evenRowPartitions) :=
  fun lam ↦ decidable_of_iff (∀ i ∈ Finset.range (lam.colLen 0), Even (lam.rowLen i))
    (by simp only [Finset.mem_range, ← mem_evenRowPartitions_iff_lt])

/-- The family `ℙ_e'` of Young diagrams whose column lengths are all even. -/
def evenColPartitions : Set YoungDiagram := {lam | ∀ j, Even (lam.colLen j)}
theorem evenColPartitions_def : evenColPartitions = {lam | ∀ j, Even (lam.colLen j)} := by rfl
@[simp, grind =] theorem mem_evenColPartitions {lam : YoungDiagram} :
    lam ∈ evenColPartitions ↔ ∀ j, Even (lam.colLen j) := by rfl
theorem bot_mem_evenColPartitions : (⊥ : YoungDiagram) ∈ evenColPartitions := by simp
@[grind =] theorem transpose_mem_evenColPartitions_iff {lam : YoungDiagram} :
    lam.transpose ∈ evenColPartitions ↔ lam ∈ evenRowPartitions := by simp
@[grind =] theorem transpose_mem_evenRowPartitions_iff {lam : YoungDiagram} :
    lam.transpose ∈ evenRowPartitions ↔ lam ∈ evenColPartitions := by simp
private theorem mem_evenColPartitions_iff_lt {lam : YoungDiagram} :
    lam ∈ evenColPartitions ↔ ∀ j < lam.rowLen 0, Even (lam.colLen j) := by
  rw [← transpose_mem_evenRowPartitions_iff, mem_evenRowPartitions_iff_lt]
  simp [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose]
instance instDecidableMemEvenColPartitions : DecidablePred (· ∈ evenColPartitions) :=
  fun lam ↦ decidable_of_iff (∀ j ∈ Finset.range (lam.rowLen 0), Even (lam.colLen j))
    (by simp only [Finset.mem_range, ← mem_evenColPartitions_iff_lt])

/-- The family `ℙ_asym^k` of `k`-asymmetric partitions (Ayyer–Kumari convention). -/
def kAsymPartitions (k : ℤ) : Set YoungDiagram :=
  {lam | ∀ i < lam.durfee,
    if 0 ≤ k then lam.frobeniusLeg i = lam.frobeniusArm i + k.toNat
    else lam.frobeniusArm i = lam.frobeniusLeg i + (-k).toNat}
theorem kAsymPartitions_def (k : ℤ) : kAsymPartitions k = {lam | ∀ i < lam.durfee,
    if 0 ≤ k then lam.frobeniusLeg i = lam.frobeniusArm i + k.toNat
    else lam.frobeniusArm i = lam.frobeniusLeg i + (-k).toNat} := by rfl
@[simp, grind =] theorem mem_kAsymPartitions_iff {k : ℤ} {lam : YoungDiagram} :
    lam ∈ kAsymPartitions k ↔
      ∀ i < lam.durfee, (lam.frobeniusLeg i : ℤ) - (lam.frobeniusArm i : ℤ) = k := by
  rw [kAsymPartitions_def]
  change (∀ i < lam.durfee, if 0 ≤ k then lam.frobeniusLeg i = lam.frobeniusArm i + k.toNat
    else lam.frobeniusArm i = lam.frobeniusLeg i + (-k).toNat) ↔ _
  refine forall₂_congr fun i _ ↦ ?_; split_ifs with hk <;> omega
theorem mem_kAsymPartitions_one_iff {lam : YoungDiagram} :
    lam ∈ kAsymPartitions 1 ↔
      ∀ i < lam.durfee, lam.frobeniusLeg i = lam.frobeniusArm i + 1 := by
  rw [mem_kAsymPartitions_iff]; exact forall₂_congr fun _ _ ↦ by omega
theorem mem_kAsymPartitions_neg_one_iff {lam : YoungDiagram} :
    lam ∈ kAsymPartitions (-1) ↔
      ∀ i < lam.durfee, lam.frobeniusArm i = lam.frobeniusLeg i + 1 := by
  rw [mem_kAsymPartitions_iff]; exact forall₂_congr fun _ _ ↦ by omega
theorem bot_mem_kAsymPartitions (k : ℤ) : (⊥ : YoungDiagram) ∈ kAsymPartitions k := by simp
@[grind =] theorem transpose_mem_kAsymPartitions_iff (k : ℤ) (lam : YoungDiagram) :
    lam.transpose ∈ kAsymPartitions k ↔ lam ∈ kAsymPartitions (-k) := by
  simp only [mem_kAsymPartitions_iff, YoungDiagram.durfee_transpose,
    YoungDiagram.frobeniusLeg_transpose, YoungDiagram.frobeniusArm_transpose]
  exact forall₂_congr fun _ _ ↦ by omega
instance instDecidableMemKAsymPartitions (k : ℤ) : DecidablePred (· ∈ kAsymPartitions k) :=
  fun lam ↦ decidable_of_iff
    (∀ i ∈ Finset.range lam.durfee, (lam.frobeniusLeg i : ℤ) - (lam.frobeniusArm i : ℤ) = k)
    (by simp only [Finset.mem_range, ← mem_kAsymPartitions_iff])

private theorem rowLen_ofRowLensFin_map (lam : YoungDiagram) (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (hf : Antitone fun i : Fin (lam.colLen 0) ↦ f (lam.rowLen i)) (i : ℕ) :
    (YoungDiagram.ofRowLensFin (fun j : Fin (lam.colLen 0) ↦ f (lam.rowLen j)) hf).rowLen i =
      f (lam.rowLen i) := by
  by_cases hi : i < lam.colLen 0
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hi), hf0]
private theorem antitone_rowLen_div_two (lam : YoungDiagram) :
    Antitone (fun i : Fin (lam.colLen 0) ↦ lam.rowLen i / 2) :=
  fun _ _ hij ↦ Nat.div_le_div_right (lam.rowLen_anti _ _ hij)
/-- Floor-halved Young diagram `lam⁻` with row lengths `⌊lam_i / 2⌋`. -/
def lamMinus (lam : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i ↦ lam.rowLen i / 2) (antitone_rowLen_div_two lam)
theorem lamMinus_def (lam : YoungDiagram) :
    lamMinus lam = YoungDiagram.ofRowLensFin (fun i : Fin (lam.colLen 0) ↦ lam.rowLen i / 2)
      (fun _ _ hij ↦ Nat.div_le_div_right (lam.rowLen_anti _ _ hij)) := by rfl
@[simp, grind =] theorem rowLen_lamMinus (lam : YoungDiagram) (i : ℕ) :
    (lamMinus lam).rowLen i = lam.rowLen i / 2 := by
  exact rowLen_ofRowLensFin_map lam (· / 2) rfl (antitone_rowLen_div_two lam) i
@[simp] theorem lamMinus_bot : lamMinus ⊥ = ⊥ := YoungDiagram.rowLen_injective (by ext i; simp)

private theorem antitone_rowLen_add_one_div_two (lam : YoungDiagram) :
    Antitone (fun i : Fin (lam.colLen 0) ↦ (lam.rowLen i + 1) / 2) :=
  fun i j hij ↦ by dsimp; have := lam.rowLen_anti i j hij; omega
/-- Ceiling-halved Young diagram `lam⁺` with row lengths `⌈lam_i / 2⌉ = (lam_i + 1) / 2`. -/
def lamPlus (lam : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i ↦ (lam.rowLen i + 1) / 2) (antitone_rowLen_add_one_div_two lam)
theorem lamPlus_def (lam : YoungDiagram) :
    lamPlus lam = YoungDiagram.ofRowLensFin (fun i : Fin (lam.colLen 0) ↦ (lam.rowLen i + 1) / 2)
      (fun i j hij ↦ by dsimp; have := lam.rowLen_anti i j hij; omega) := by rfl
@[simp, grind =] theorem rowLen_lamPlus (lam : YoungDiagram) (i : ℕ) :
    (lamPlus lam).rowLen i = (lam.rowLen i + 1) / 2 := by
  exact rowLen_ofRowLensFin_map lam (fun n ↦ (n + 1) / 2) rfl
    (antitone_rowLen_add_one_div_two lam) i
@[simp] theorem lamPlus_bot : lamPlus ⊥ = ⊥ := YoungDiagram.rowLen_injective (by ext i; simp)
theorem lamMinus_le_lamPlus (lam : YoungDiagram) : lamMinus lam ≤ lamPlus lam :=
  YoungDiagram.le_of_forall_rowLen_le fun i ↦ by simp; omega

/-- Number `odd(lam)` of odd parts (odd row lengths) of `lam`. -/
def oddRowCount (lam : YoungDiagram) : ℕ :=
  ((Finset.range (lam.colLen 0)).filter fun i ↦ Odd (lam.rowLen i)).card
theorem oddRowCount_def (lam : YoungDiagram) : oddRowCount lam =
    ((Finset.range (lam.colLen 0)).filter fun i ↦ Odd (lam.rowLen i)).card := by rfl
@[simp] theorem oddRowCount_bot : oddRowCount ⊥ = 0 := by simp [oddRowCount_def]
theorem oddRowCount_eq_card_filter_of_le {lam : YoungDiagram} {N : ℕ} (hN : lam.colLen 0 ≤ N) :
    oddRowCount lam = ((Finset.range N).filter fun i ↦ Odd (lam.rowLen i)).card := by
  rw [oddRowCount_def]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hi, ho⟩ ↦ ⟨hi.trans_le hN, ho⟩, fun ⟨_, ho⟩ ↦ ⟨?_, ho⟩⟩
  by_contra hge; rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hge)] at ho
  exact Nat.not_odd_zero ho
private theorem antitone_two_mul_rowLen (μ : YoungDiagram) :
    Antitone (fun i : Fin (μ.colLen 0) ↦ 2 * μ.rowLen i) :=
  fun _ _ hij ↦ Nat.mul_le_mul_left 2 (μ.rowLen_anti _ _ hij)
/-- Row-doubled Young diagram `2μ` with row lengths `(2μ)_i = 2 μ_i`. -/
def doubleRows (μ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i ↦ 2 * μ.rowLen i) (antitone_two_mul_rowLen μ)
theorem doubleRows_def (μ : YoungDiagram) :
    doubleRows μ = YoungDiagram.ofRowLensFin (fun i : Fin (μ.colLen 0) ↦ 2 * μ.rowLen i)
      (fun _ _ hij ↦ Nat.mul_le_mul_left 2 (μ.rowLen_anti _ _ hij)) := by rfl
@[simp, grind =] theorem rowLen_doubleRows (μ : YoungDiagram) (i : ℕ) :
    (doubleRows μ).rowLen i = 2 * μ.rowLen i := by
  exact rowLen_ofRowLensFin_map μ (2 * ·) rfl (antitone_two_mul_rowLen μ) i
@[simp] theorem doubleRows_bot : doubleRows ⊥ = ⊥ :=
  YoungDiagram.rowLen_injective (by ext i; simp)
@[simp] theorem card_doubleRows (μ : YoungDiagram) : (doubleRows μ).card = 2 * μ.card := by
  have hcol : (doubleRows μ).colLen 0 ≤ μ.colLen 0 := by
    exact YoungDiagram.colLen_zero_ofRowLensFin_le _ (antitone_two_mul_rowLen μ)
  rw [YoungDiagram.card_eq_sum_range_rowLen (doubleRows μ) hcol,
    YoungDiagram.card_eq_sum_range_rowLen μ le_rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ rowLen_doubleRows μ i
theorem doubleRows_mem_evenRowPartitions (μ : YoungDiagram) :
    doubleRows μ ∈ evenRowPartitions := by
  rw [mem_evenRowPartitions]; intro i; rw [rowLen_doubleRows]; exact ⟨μ.rowLen i, two_mul _⟩
theorem doubleRows_injective : Function.Injective doubleRows := by
  intro μ ν h; refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  have hi := congrArg (fun d ↦ d.rowLen i) h; simp only [rowLen_doubleRows] at hi; omega
@[simp] theorem lamMinus_doubleRows (μ : YoungDiagram) : lamMinus (doubleRows μ) = μ :=
  YoungDiagram.rowLen_injective (by ext i; simp)
@[simp] theorem lamPlus_doubleRows (μ : YoungDiagram) : lamPlus (doubleRows μ) = μ :=
  YoungDiagram.rowLen_injective (by ext i; simp; omega)

/-- Projection upper strip finset `𝒰_X(lam, k)` (`ν ∈ X`, `lam ≺ ν`, `|ν / lam| = k`). -/
noncomputable def projUpSet (X : Set YoungDiagram) (lam : YoungDiagram) (k : ℕ) :
    Finset YoungDiagram :=
  @Finset.filter _ (fun ν ↦ ν ∈ X ∧ ν.InterlacedBy lam) (Classical.decPred _)
    (diagramsOfCard (lam.card + k))
theorem projUpSet_def (X : Set YoungDiagram) (lam : YoungDiagram) (k : ℕ) :
    projUpSet X lam k = @Finset.filter _ (fun ν ↦ ν ∈ X ∧ ν.InterlacedBy lam)
      (Classical.decPred _) (diagramsOfCard (lam.card + k)) := by rfl
@[simp, grind =] theorem mem_projUpSet {X : Set YoungDiagram} {lam ν : YoungDiagram} {k : ℕ} :
    ν ∈ projUpSet X lam k ↔ ν ∈ X ∧ ν.InterlacedBy lam ∧ ν.card = lam.card + k := by
  rw [projUpSet_def, @Finset.mem_filter, mem_diagramsOfCard]; tauto
theorem mem_projUpSet_iff_sdiff {X : Set YoungDiagram} {lam ν : YoungDiagram} {k : ℕ} :
    ν ∈ projUpSet X lam k ↔ ν ∈ X ∧ ν.InterlacedBy lam ∧ (ν.cells \ lam.cells).card = k := by
  rw [mem_projUpSet]
  exact and_congr_right fun _ ↦ and_congr_right fun h ↦ (card_sdiff_eq_iff_of_le h.le).symm
@[simp] theorem projUpSet_allPartitions (lam : YoungDiagram) (k : ℕ) :
    projUpSet allPartitions lam k = upSet lam lam k := by ext ν; simp

/-- Projection lower strip finset `𝒟_X(lam, k)` (`μ ∈ X`, `μ ≺ lam`, `|lam / μ| = k`). -/
noncomputable def projDownSet (X : Set YoungDiagram) (lam : YoungDiagram) (k : ℕ) :
    Finset YoungDiagram :=
  @Finset.filter _ (fun μ ↦ μ ∈ X ∧ lam.InterlacedBy μ ∧ μ.card + k = lam.card)
    (Classical.decPred _) (diagramsOfCard (lam.card - k))
theorem projDownSet_def (X : Set YoungDiagram) (lam : YoungDiagram) (k : ℕ) :
    projDownSet X lam k = @Finset.filter _ (fun μ ↦ μ ∈ X ∧ lam.InterlacedBy μ ∧
      μ.card + k = lam.card) (Classical.decPred _) (diagramsOfCard (lam.card - k)) := by rfl
@[simp, grind =] theorem mem_projDownSet {X : Set YoungDiagram} {lam μ : YoungDiagram} {k : ℕ} :
    μ ∈ projDownSet X lam k ↔ μ ∈ X ∧ lam.InterlacedBy μ ∧ μ.card + k = lam.card := by
  rw [projDownSet_def, @Finset.mem_filter, mem_diagramsOfCard]
  exact ⟨fun h ↦ h.2, fun ⟨hx, h1, hc⟩ ↦ ⟨by omega, hx, h1, hc⟩⟩
theorem mem_projDownSet_iff_sdiff {X : Set YoungDiagram} {lam μ : YoungDiagram} {k : ℕ} :
    μ ∈ projDownSet X lam k ↔ μ ∈ X ∧ lam.InterlacedBy μ ∧ (lam.cells \ μ.cells).card = k := by
  rw [mem_projDownSet]; refine and_congr_right fun _ ↦ and_congr_right fun h ↦ ?_
  rw [card_sdiff_eq_iff_of_le h.le, eq_comm]
theorem projDownSet_eq_empty_of_gt {X : Set YoungDiagram} {lam : YoungDiagram} {k : ℕ}
    (hk : lam.card < k) : projDownSet X lam k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ; rw [mem_projDownSet] at hμ; omega
theorem disjoint_projDownSet {X : Set YoungDiagram} {lam : YoungDiagram} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (projDownSet X lam i) (projDownSet X lam j) := by
  rw [Finset.disjoint_left]; intro μ hi hj; rw [mem_projDownSet] at hi hj; omega
@[simp] theorem projDownSet_allPartitions (lam : YoungDiagram) (k : ℕ) :
    projDownSet allPartitions lam k = downSet lam lam k := by ext μ; simp

/-- Projection dual lower strip finset `𝒟^*_X(lam, k)` (`μ ∈ X`, `μ ≺' lam`, `|lam / μ| = k`). -/
noncomputable def projDualDownSet (X : Set YoungDiagram) (lam : YoungDiagram) (k : ℕ) :
    Finset YoungDiagram :=
  @Finset.filter _ (fun μ ↦ μ ∈ X ∧ lam.IsVerticalStrip μ ∧ μ.card + k = lam.card)
    (Classical.decPred _) (diagramsOfCard (lam.card - k))
theorem projDualDownSet_def (X : Set YoungDiagram) (lam : YoungDiagram) (k : ℕ) :
    projDualDownSet X lam k = @Finset.filter _ (fun μ ↦ μ ∈ X ∧ lam.IsVerticalStrip μ ∧
      μ.card + k = lam.card) (Classical.decPred _) (diagramsOfCard (lam.card - k)) := by rfl
@[simp, grind =] theorem mem_projDualDownSet {X : Set YoungDiagram} {lam μ : YoungDiagram}
    {k : ℕ} :
    μ ∈ projDualDownSet X lam k ↔ μ ∈ X ∧ lam.IsVerticalStrip μ ∧ μ.card + k = lam.card := by
  rw [projDualDownSet_def, @Finset.mem_filter, mem_diagramsOfCard]
  exact ⟨fun h ↦ h.2, fun ⟨hx, h1, hc⟩ ↦ ⟨by omega, hx, h1, hc⟩⟩
theorem mem_projDualDownSet_iff_sdiff {X : Set YoungDiagram} {lam μ : YoungDiagram} {k : ℕ} :
    μ ∈ projDualDownSet X lam k ↔
      μ ∈ X ∧ lam.IsVerticalStrip μ ∧ (lam.cells \ μ.cells).card = k := by
  rw [mem_projDualDownSet]; refine and_congr_right fun _ ↦ and_congr_right fun h ↦ ?_
  rw [card_sdiff_eq_iff_of_le h.le, eq_comm]
theorem projDualDownSet_eq_empty_of_gt {X : Set YoungDiagram} {lam : YoungDiagram} {k : ℕ}
    (hk : lam.card < k) : projDualDownSet X lam k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ; rw [mem_projDualDownSet] at hμ; omega
theorem disjoint_projDualDownSet {X : Set YoungDiagram} {lam : YoungDiagram} {i j : ℕ}
    (hij : i ≠ j) : Disjoint (projDualDownSet X lam i) (projDualDownSet X lam j) := by
  rw [Finset.disjoint_left]; intro μ hi hj; rw [mem_projDualDownSet] at hi hj; omega

/-- Indexed union `⋃_{i ∈ indexSet lam k} 𝒟_X(lam, i)` for boundary projection rules. -/
noncomputable def projDownUnion (X : Set YoungDiagram) (indexSet : YoungDiagram → ℕ → Finset ℕ)
    (lam : YoungDiagram) (k : ℕ) : Finset YoungDiagram :=
  (indexSet lam k).biUnion (projDownSet X lam)
theorem projDownUnion_def (X : Set YoungDiagram) (indexSet : YoungDiagram → ℕ → Finset ℕ)
    (lam : YoungDiagram) (k : ℕ) :
    projDownUnion X indexSet lam k = (indexSet lam k).biUnion (projDownSet X lam) := by rfl
theorem mem_projDownUnion {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    {lam μ : YoungDiagram} {k : ℕ} :
    μ ∈ projDownUnion X indexSet lam k ↔ ∃ i ∈ indexSet lam k, μ ∈ projDownSet X lam i := by
  rw [projDownUnion_def, Finset.mem_biUnion]
@[simp, grind =] theorem mem_projDownUnion_iff_card {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {lam μ : YoungDiagram} {k : ℕ} :
    μ ∈ projDownUnion X indexSet lam k ↔
      μ ∈ X ∧ lam.InterlacedBy μ ∧ ∃ i ∈ indexSet lam k, μ.card + i = lam.card := by
  rw [mem_projDownUnion]; simp only [mem_projDownSet]; tauto
theorem card_projDownUnion (X : Set YoungDiagram) (indexSet : YoungDiagram → ℕ → Finset ℕ)
    (lam : YoungDiagram) (k : ℕ) :
    (projDownUnion X indexSet lam k).card = ∑ i ∈ indexSet lam k, (projDownSet X lam i).card := by
  rw [projDownUnion_def]; exact Finset.card_biUnion fun _ _ _ _ hij ↦ disjoint_projDownSet hij

/-- Indexed union `⋃_{i ∈ indexSet lam k} 𝒟^*_X(lam, i)` for dual boundary projection rules. -/
noncomputable def projDualDownUnion (X : Set YoungDiagram)
    (indexSet : YoungDiagram → ℕ → Finset ℕ) (lam : YoungDiagram) (k : ℕ) : Finset YoungDiagram :=
  (indexSet lam k).biUnion (projDualDownSet X lam)
theorem projDualDownUnion_def (X : Set YoungDiagram) (indexSet : YoungDiagram → ℕ → Finset ℕ)
    (lam : YoungDiagram) (k : ℕ) :
    projDualDownUnion X indexSet lam k =
      (indexSet lam k).biUnion (projDualDownSet X lam) := by rfl
theorem mem_projDualDownUnion {X : Set YoungDiagram} {indexSet : YoungDiagram → ℕ → Finset ℕ}
    {lam μ : YoungDiagram} {k : ℕ} :
    μ ∈ projDualDownUnion X indexSet lam k ↔
      ∃ i ∈ indexSet lam k, μ ∈ projDualDownSet X lam i := by
  rw [projDualDownUnion_def, Finset.mem_biUnion]
@[simp, grind =] theorem mem_projDualDownUnion_iff_card {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {lam μ : YoungDiagram} {k : ℕ} :
    μ ∈ projDualDownUnion X indexSet lam k ↔
      μ ∈ X ∧ lam.IsVerticalStrip μ ∧ ∃ i ∈ indexSet lam k, μ.card + i = lam.card := by
  rw [mem_projDualDownUnion]; simp only [mem_projDualDownSet]; tauto
theorem card_projDualDownUnion (X : Set YoungDiagram) (indexSet : YoungDiagram → ℕ → Finset ℕ)
    (lam : YoungDiagram) (k : ℕ) : (projDualDownUnion X indexSet lam k).card =
      ∑ i ∈ indexSet lam k, (projDualDownSet X lam i).card := by
  rw [projDualDownUnion_def]
  exact Finset.card_biUnion fun _ _ _ _ hij ↦ disjoint_projDualDownSet hij

/-! ### Local and Triangular Growth Rule Structures -/

/-- Local growth rules `F_{lam, rho, k} : ⋃_{i=0}^k 𝒟(lam, rho, i) ≃ 𝒰(lam, rho, k)`. -/
structure LocalGrowthRules where
  /-- The local growth rule bijection for `(lam, rho, k)`. -/
  rule (lam rho : YoungDiagram) (k : ℕ) :
    {μ // μ ∈ downSetUpTo lam rho k} ≃ {ν // ν ∈ upSet lam rho k}

/-- Symmetry condition `F_{lam, rho, k}(μ) = F_{rho, lam, k}(μ)` on local growth rules. -/
def LocalGrowthRules.IsSymmetric (F : LocalGrowthRules) : Prop :=
  ∀ (lam rho : YoungDiagram) (k : ℕ) (μ : YoungDiagram) (h : μ ∈ downSetUpTo lam rho k),
    (F.rule lam rho k ⟨μ, h⟩).1 = (F.rule rho lam k ⟨μ, mem_downSetUpTo_comm.mp h⟩).1
theorem LocalGrowthRules.isSymmetric_def (F : LocalGrowthRules) :
    F.IsSymmetric = ∀ (lam rho : YoungDiagram) (k : ℕ) (μ : YoungDiagram)
      (h : μ ∈ downSetUpTo lam rho k),
      (F.rule lam rho k ⟨μ, h⟩).1 = (F.rule rho lam k ⟨μ, mem_downSetUpTo_comm.mp h⟩).1 := by rfl
@[simp, grind =] theorem LocalGrowthRules.isSymmetric_iff {F : LocalGrowthRules} :
    F.IsSymmetric ↔ ∀ (lam rho : YoungDiagram) (k : ℕ) (μ : YoungDiagram)
      (h : μ ∈ downSetUpTo lam rho k),
      (F.rule lam rho k ⟨μ, h⟩).1 = (F.rule rho lam k ⟨μ, mem_downSetUpTo_comm.mp h⟩).1 := by rfl
theorem LocalGrowthRules.IsSymmetric.apply_eq {F : LocalGrowthRules} (hF : F.IsSymmetric)
    (lam rho : YoungDiagram) (k : ℕ) (μ : YoungDiagram)
    (h₁ : μ ∈ downSetUpTo lam rho k) (h₂ : μ ∈ downSetUpTo rho lam k) :
    (F.rule lam rho k ⟨μ, h₁⟩).1 = (F.rule rho lam k ⟨μ, h₂⟩).1 := hF lam rho k μ h₁
theorem LocalGrowthRules.IsSymmetric.symm_apply_eq {F : LocalGrowthRules} (hF : F.IsSymmetric)
    (lam rho : YoungDiagram) (k : ℕ) (ν : YoungDiagram)
    (h₁ : ν ∈ upSet lam rho k) (h₂ : ν ∈ upSet rho lam k) :
    ((F.rule lam rho k).symm ⟨ν, h₁⟩).1 = ((F.rule rho lam k).symm ⟨ν, h₂⟩).1 := by
  set x := (F.rule lam rho k).symm ⟨ν, h₁⟩
  have hx : (F.rule lam rho k x).1 = ν := by simp [x]
  have hx' : F.rule rho lam k ⟨x.1, mem_downSetUpTo_comm.mp x.2⟩ = ⟨ν, h₂⟩ := by
    apply Subtype.ext; rw [← hF.apply_eq lam rho k x.1 x.2, hx]
  simpa using congrArg (fun y ↦ ((F.rule rho lam k).symm y).1) hx'

/-- Local dual growth rules `F^*_{lam, rho, k} : 𝒟^*(k) ∪ 𝒟^*(k - 1) ≃ 𝒰^*(lam, rho, k)`. -/
structure LocalDualGrowthRules where
  /-- The local dual growth rule bijection for `(lam, rho, k)`. -/
  rule (lam rho : YoungDiagram) (k : ℕ) :
    {μ // μ ∈ downDualSetPair lam rho k} ≃ {ν // ν ∈ upDualSet lam rho k}

/-- Local triangular growth rules extending `LocalGrowthRules` with boundary bijections. -/
structure LocalTriangularGrowthRules (X : Set YoungDiagram)
    (indexSet : YoungDiagram → ℕ → Finset ℕ) extends LocalGrowthRules where
  /-- Every index in `indexSet lam k` is at most `k`. -/
  index_subset : ∀ (lam : YoungDiagram) (k : ℕ), indexSet lam k ⊆ Finset.range (k + 1)
  /-- The boundary projection bijection for `(lam, k)`. -/
  projRule (lam : YoungDiagram) (k : ℕ) :
    {μ // μ ∈ projDownUnion X indexSet lam k} ≃ {ν // ν ∈ projUpSet X lam k}

/-- Local triangular dual growth rules extending `LocalDualGrowthRules` with boundary rules. -/
structure LocalTriangularDualGrowthRules (X : Set YoungDiagram)
    (indexSet : YoungDiagram → ℕ → Finset ℕ) extends LocalDualGrowthRules where
  /-- Every index in `indexSet lam k` is at most `k`. -/
  index_subset : ∀ (lam : YoungDiagram) (k : ℕ), indexSet lam k ⊆ Finset.range (k + 1)
  /-- The dual boundary projection bijection for `(lam, k)`. -/
  projRule (lam : YoungDiagram) (k : ℕ) :
    {μ // μ ∈ projDualDownUnion X indexSet lam k} ≃ {ν // ν ∈ projUpSet X lam k}

end Papers.arxiv_2404_04014
