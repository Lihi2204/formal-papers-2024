module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Embedding
public import Papers.arxiv_2403_16243.Corners

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Corner Subset Families `𝒟^k`, `𝒰^k`, and Dual Row/Column Insertion Rules

This module builds on `Papers.arxiv_2403_16243.Corners` to formalize Sections 2.2–2.3 of
Frieden and Schreier-Aigner (`arXiv:2403.16243`) under standard Lean axioms:

- Partition builders `muOfCorners` and `nuOfCorners` removing/adding sets of corners.
- The finite families `DSet` (`𝒟^k(λ, ρ)`), `USet` (`𝒰^k(λ, ρ)`), and `DSetUnion`
  (`𝒟^k(λ, ρ) ∪ 𝒟^{k-1}(λ, ρ)`), subset bijections `muOfCornersEquiv`, `nuOfCornersEquiv`,
  `muOfIdxEquiv`, `muOfIdxUnionEquiv`, `nuOfIdxEquiv`, and the cardinality identity eq. (2.5).
- The dual row and column insertion bijections `rowRule` (`F^{row}`) and `colRule` (`F^{col}`),
  their recursive characterization (eq. (2.6)), and transpose duality (eq. (2.8)).
-/

public section

namespace Papers.arxiv_2403_16243

open YoungDiagram

/-- Local decidable equality on `YoungDiagram` derived from `decidableEqYD`. -/
local instance instDecidableEqYD : DecidableEq YoungDiagram := decidableEqYD

/-! ### 1. `𝒟^k(λ, ρ)`, `𝒰^k(λ, ρ)`, Subset Bijections, and Eq. (2.5) -/

/-- The Young diagram obtained by removing the upper closures of cells in `R` from `lam ⊓ rho`. -/
def muOfCorners (lam rho : YoungDiagram) (R : Finset (ℕ × ℕ)) : YoungDiagram where
  cells := (lam ⊓ rho).cells.filter fun d => ∀ c ∈ R, ¬ c ≤ d
  isLowerSet := fun _ _ hle hd₂ => by
    simp only [Finset.mem_coe, Finset.mem_filter, mem_cells] at hd₂ ⊢
    exact ⟨(lam ⊓ rho).isLowerSet hle hd₂.1, fun c hc hcd => hd₂.2 c hc (le_trans hcd hle)⟩

theorem mem_muOfCorners_iff {lam rho : YoungDiagram} {R : Finset (ℕ × ℕ)}
    (hR : R ⊆ removableCorners lam rho) {d : ℕ × ℕ} :
    d ∈ muOfCorners lam rho R ↔ d ∈ lam ⊓ rho ∧ d ∉ R := by
  change d ∈ (muOfCorners lam rho R).cells ↔ _
  simp only [muOfCorners, Finset.mem_filter, mem_cells]
  refine ⟨fun ⟨hd, h⟩ => ⟨hd, fun hmem => h d hmem le_rfl⟩,
    fun ⟨hd, hn⟩ => ⟨hd, fun c hc hcd => ?_⟩⟩
  have hcor := (mem_removableCorners.mp (hR hc)).isCorner
  rw [isCorner_def] at hcor
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · exact hn hc
  · rcases lt_iff_le_and_ne.mp hlt with ⟨hle, hne⟩
    have hlt' : c.1 < d.1 ∨ c.2 < d.2 := by
      rcases lt_or_eq_of_le hle.1 with h1 | h1
      · exact Or.inl h1
      · rcases lt_or_eq_of_le hle.2 with h2 | h2
        · exact Or.inr h2
        · exact absurd (Prod.ext h1 h2) hne
    rcases hlt' with h1 | h2
    · exact hcor.2.2 ((lam ⊓ rho).isLowerSet (Prod.mk_le_mk.mpr ⟨h1, hle.2⟩) hd)
    · exact hcor.2.1 ((lam ⊓ rho).isLowerSet (Prod.mk_le_mk.mpr ⟨hle.1, h2⟩) hd)

theorem cells_muOfCorners {lam rho : YoungDiagram} {R : Finset (ℕ × ℕ)}
    (hR : R ⊆ removableCorners lam rho) :
    (muOfCorners lam rho R).cells = (lam ⊓ rho).cells \ R := by
  ext d; rw [mem_cells, mem_muOfCorners_iff hR, Finset.mem_sdiff, mem_cells]

theorem muOfCorners_le_inf (lam rho : YoungDiagram) (R : Finset (ℕ × ℕ)) :
    muOfCorners lam rho R ≤ lam ⊓ rho :=
  fun _ hd => (Finset.mem_filter.mp ((mem_cells _).mp hd)).1

theorem muOfCorners_empty (lam rho : YoungDiagram) : muOfCorners lam rho ∅ = lam ⊓ rho := by
  ext d; simp [muOfCorners]

theorem muOfCorners_singleton {lam rho : YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∈ removableCorners lam rho) : muOfCorners lam rho {c} = (lam ⊓ rho).erase c := by
  ext d
  simp only [mem_cells, mem_muOfCorners_iff (Finset.singleton_subset_iff.mpr hc),
    (mem_removableCorners.mp hc).isCorner.mem_erase_iff, Finset.mem_singleton]

theorem muOfCorners_sdiff_eq {lam rho : YoungDiagram} {R : Finset (ℕ × ℕ)}
    (hR : R ⊆ removableCorners lam rho) :
    (lam ⊓ rho).cells \ (muOfCorners lam rho R).cells = R := by
  rw [cells_muOfCorners hR,
    Finset.sdiff_sdiff_eq_self (hR.trans (removableCorners_subset_cells _ _))]

theorem card_muOfCorners {lam rho : YoungDiagram} {R : Finset (ℕ × ℕ)}
    (hR : R ⊆ removableCorners lam rho) :
    (muOfCorners lam rho R).card + R.card = (lam ⊓ rho).card := by
  change (muOfCorners lam rho R).cells.card + R.card = (lam ⊓ rho).cells.card
  rw [cells_muOfCorners hR,
    Finset.card_sdiff_add_card_eq_card (hR.trans (removableCorners_subset_cells _ _))]

theorem muOfCorners_strips {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {R : Finset (ℕ × ℕ)} (hR : R ⊆ removableCorners lam rho) :
    lam.InterlacedBy (muOfCorners lam rho R) ∧ rho.IsVerticalStrip (muOfCorners lam rho R) := by
  have hcompat' := (isCompatiblePair_def lam rho).mp hcompat
  refine ⟨interlacedBy_iff_mem.mpr ⟨(muOfCorners_le_inf _ _ _).trans inf_le_left, fun d hd => ?_⟩,
    isVerticalStrip_iff_mem.mpr ⟨(muOfCorners_le_inf _ _ _).trans inf_le_right, fun d hd => ?_⟩⟩
  · exact (mem_muOfCorners_iff hR).mpr ⟨(interlacedBy_iff_mem.mp hcompat'.1).2 d hd,
      fun h => (isRemovableCorner_iff_mem_notMem.mp (mem_removableCorners.mp (hR h))).2.2.1 hd⟩
  · exact (mem_muOfCorners_iff hR).mpr ⟨(isVerticalStrip_iff_mem.mp hcompat'.2).2 d hd,
      fun h => (isRemovableCorner_iff_mem_notMem.mp (mem_removableCorners.mp (hR h))).2.2.2 hd⟩

theorem muOfCorners_transpose {lam rho : YoungDiagram} {R : Finset (ℕ × ℕ)}
    (hR : R ⊆ removableCorners lam rho) :
    (muOfCorners lam rho R).transpose =
      muOfCorners rho.transpose lam.transpose (R.image Prod.swap) := by
  have hR' : R.image Prod.swap ⊆ removableCorners rho.transpose lam.transpose :=
    removableCorners_transpose lam rho ▸ Finset.image_subset_image hR
  ext d
  simp only [mem_cells, mem_transpose, mem_muOfCorners_iff hR, mem_muOfCorners_iff hR', mem_inf]
  have hm : d ∈ R.image Prod.swap ↔ d.swap ∈ R :=
    ⟨fun h => by rcases Finset.mem_image.mp h with ⟨_, hx, rfl⟩; simpa using hx,
     fun h => Finset.mem_image.mpr ⟨d.swap, h, Prod.swap_swap d⟩⟩
  rw [hm]; tauto

private theorem mem_finset_sup_yd {α : Type*} {S : Finset α} {f : α → YoungDiagram}
    {d : ℕ × ℕ} : d ∈ S.sup f ↔ ∃ c ∈ S, d ∈ f c := by
  classical
  induction S using Finset.induction with
  | empty => simp [notMem_bot]
  | insert _ _ _ ih => rw [Finset.sup_insert, mem_sup, ih]; simp

/-- The Young diagram obtained by adjoining all cells in `S` to `lam ⊔ rho`. -/
def nuOfCorners (lam rho : YoungDiagram) (S : Finset (ℕ × ℕ)) : YoungDiagram :=
  (lam ⊔ rho) ⊔ S.sup fun c => (lam ⊔ rho).addCell c

theorem mem_nuOfCorners_iff {lam rho : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ addableCorners lam rho) {d : ℕ × ℕ} :
    d ∈ nuOfCorners lam rho S ↔ d ∈ lam ⊔ rho ∨ d ∈ S := by
  rw [nuOfCorners, mem_sup, mem_finset_sup_yd]
  refine ⟨?_, fun h => h.elim Or.inl fun hd => Or.inr ⟨d, hd, mem_addCell_self _ _⟩⟩
  rintro (h | ⟨c, hc, hdc⟩)
  · exact Or.inl h
  · rcases (mem_addableCorners.mp (hS hc)).isAddable.mem_addCell_iff.mp hdc with h | rfl
    · exact Or.inl h
    · exact Or.inr hc

theorem cells_nuOfCorners {lam rho : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ addableCorners lam rho) :
    (nuOfCorners lam rho S).cells = (lam ⊔ rho).cells ∪ S := by
  ext d; rw [mem_cells, mem_nuOfCorners_iff hS, Finset.mem_union, mem_cells]

theorem sup_le_nuOfCorners (lam rho : YoungDiagram) (S : Finset (ℕ × ℕ)) :
    lam ⊔ rho ≤ nuOfCorners lam rho S := le_sup_left

theorem nuOfCorners_empty (lam rho : YoungDiagram) : nuOfCorners lam rho ∅ = lam ⊔ rho := by
  simp [nuOfCorners]

theorem nuOfCorners_singleton {lam rho : YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∈ addableCorners lam rho) : nuOfCorners lam rho {c} = (lam ⊔ rho).addCell c := by
  ext d
  simp only [mem_cells, mem_nuOfCorners_iff (Finset.singleton_subset_iff.mpr hc),
    (mem_addableCorners.mp hc).isAddable.mem_addCell_iff, Finset.mem_singleton]

theorem nuOfCorners_sdiff_eq {lam rho : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ addableCorners lam rho) :
    (nuOfCorners lam rho S).cells \ (lam ⊔ rho).cells = S := by
  rw [cells_nuOfCorners hS,
    Finset.union_sdiff_cancel_left ((addableCorners_disjoint_sup lam rho).mono_left hS).symm]

theorem card_nuOfCorners {lam rho : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ addableCorners lam rho) :
    (nuOfCorners lam rho S).card = (lam ⊔ rho).card + S.card := by
  change (nuOfCorners lam rho S).cells.card = (lam ⊔ rho).cells.card + S.card
  rw [cells_nuOfCorners hS,
    Finset.card_union_of_disjoint ((addableCorners_disjoint_sup lam rho).mono_left hS).symm]

theorem nuOfCorners_strips {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ addableCorners lam rho) :
    (nuOfCorners lam rho S).IsVerticalStrip lam ∧ (nuOfCorners lam rho S).InterlacedBy rho := by
  have hsup := isCompatiblePair_iff_sup.mp hcompat
  refine ⟨isVerticalStrip_iff_mem.mpr
      ⟨le_sup_left.trans (sup_le_nuOfCorners _ _ _), fun d hd => ?_⟩,
    interlacedBy_iff_mem.mpr ⟨le_sup_right.trans (sup_le_nuOfCorners _ _ _), fun d hd => ?_⟩⟩
  · rcases (mem_nuOfCorners_iff hS).mp hd with h1 | h2
    · exact (isVerticalStrip_iff_mem.mp hsup.1).2 d h1
    · exact (isVerticalStrip_iff_mem.mp
        (isAddableCorner_iff.mp (mem_addableCorners.mp (hS h2))).2.1).2 d
        (mem_addCell_self _ _)
  · rcases (mem_nuOfCorners_iff hS).mp hd with h1 | h2
    · exact (interlacedBy_iff_mem.mp hsup.2).2 d h1
    · exact (interlacedBy_iff_mem.mp
        (isAddableCorner_iff.mp (mem_addableCorners.mp (hS h2))).2.2).2 d
        (mem_addCell_self _ _)

theorem nuOfCorners_transpose {lam rho : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ addableCorners lam rho) :
    (nuOfCorners lam rho S).transpose =
      nuOfCorners rho.transpose lam.transpose (S.image Prod.swap) := by
  have hS' : S.image Prod.swap ⊆ addableCorners rho.transpose lam.transpose :=
    addableCorners_transpose lam rho ▸ Finset.image_subset_image hS
  ext d
  simp only [mem_cells, mem_transpose, mem_nuOfCorners_iff hS, mem_nuOfCorners_iff hS', mem_sup]
  have hm : d ∈ S.image Prod.swap ↔ d.swap ∈ S :=
    ⟨fun h => by rcases Finset.mem_image.mp h with ⟨_, hx, rfl⟩; simpa using hx,
     fun h => Finset.mem_image.mpr ⟨d.swap, h, Prod.swap_swap d⟩⟩
  rw [hm]; tauto

private theorem sdiff_subset_removableCorners_of_strips {lam rho mu : YoungDiagram}
    (h1 : lam.InterlacedBy mu) (h2 : rho.IsVerticalStrip mu) :
    (lam ⊓ rho).cells \ mu.cells ⊆ removableCorners lam rho := by
  intro c hc
  rw [Finset.mem_sdiff, mem_cells, mem_cells] at hc
  rw [mem_removableCorners, isRemovableCorner_iff_mem_notMem]
  have hlam : (c.1 + 1, c.2) ∉ lam := fun h => hc.2 ((interlacedBy_iff_mem.mp h1).2 c h)
  have hrho : (c.1, c.2 + 1) ∉ rho := fun h => hc.2 ((isVerticalStrip_iff_mem.mp h2).2 c h)
  exact ⟨isCompatiblePair_of_down h1 h2,
    (isCorner_def _ _).mpr ⟨hc.1, fun h => hrho (mem_inf.mp h).2, fun h => hlam (mem_inf.mp h).1⟩,
    hlam, hrho⟩

private theorem sdiff_subset_addableCorners_of_strips {lam rho nu : YoungDiagram}
    (h1 : nu.IsVerticalStrip lam) (h2 : nu.InterlacedBy rho) :
    nu.cells \ (lam ⊔ rho).cells ⊆ addableCorners lam rho := by
  intro c hc
  rw [Finset.mem_sdiff, mem_cells, mem_cells] at hc
  rw [mem_addableCorners, isAddableCorner_iff]
  have hadd : (lam ⊔ rho).IsAddable c := (isAddable_def _ _).mpr ⟨hc.2, fun d hd => by
    rcases Prod.lt_iff.mp hd with ⟨h1lt, h2le⟩ | ⟨h1le, h2lt⟩
    · have hp : (c.1 - 1, c.2) ∈ rho := (interlacedBy_iff_mem.mp h2).2 (c.1 - 1, c.2)
        (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ c.1)] using hc.1)
      exact mem_sup.mpr (Or.inr (rho.up_left_mem (by omega) h2le hp))
    · have hp : (c.1, c.2 - 1) ∈ lam := (isVerticalStrip_iff_mem.mp h1).2 (c.1, c.2 - 1)
        (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ c.2)] using hc.1)
      exact mem_sup.mpr (Or.inl (lam.up_left_mem h1le (by omega) hp))⟩
  have hle : (lam ⊔ rho).addCell c ≤ nu := addCell_le_iff.mpr ⟨sup_le h1.le h2.le, hc.1⟩
  exact ⟨hadd,
    isVerticalStrip_iff_mem.mpr ⟨le_sup_left.trans (le_addCell _ _),
      fun d hd => (isVerticalStrip_iff_mem.mp h1).2 d (hle hd)⟩,
    interlacedBy_iff_mem.mpr ⟨le_sup_right.trans (le_addCell _ _),
      fun d hd => (interlacedBy_iff_mem.mp h2).2 d (hle hd)⟩⟩

/-- The set `𝒟^k(lam, rho)` of partitions `μ` with `μ ≺ lam`, `μ ≺' rho`, and
`|(lam ⊓ rho) / μ| = k`. -/
def DSet (lam rho : YoungDiagram) (k : ℕ) : Finset YoungDiagram :=
  if IsCompatiblePair lam rho then
    ((removableCorners lam rho).powersetCard k).image (muOfCorners lam rho)
  else ∅

theorem mem_DSet {lam rho mu : YoungDiagram} {k : ℕ} :
    mu ∈ DSet lam rho k ↔
      lam.InterlacedBy mu ∧ rho.IsVerticalStrip mu ∧ ((lam ⊓ rho).cells \ mu.cells).card = k := by
  unfold DSet
  split_ifs with hcompat
  · simp only [Finset.mem_image, Finset.mem_powersetCard]
    refine ⟨fun ⟨R, ⟨hR, hc⟩, heq⟩ => heq ▸ ⟨(muOfCorners_strips hcompat hR).1,
        (muOfCorners_strips hcompat hR).2, by rw [muOfCorners_sdiff_eq hR, hc]⟩,
      fun ⟨h1, h2, hc⟩ => ?_⟩
    have hsub := sdiff_subset_removableCorners_of_strips h1 h2
    refine ⟨(lam ⊓ rho).cells \ mu.cells, ⟨hsub, hc⟩, YoungDiagram.ext ?_⟩
    rw [cells_muOfCorners hsub,
      Finset.sdiff_sdiff_eq_self (cells_subset_iff.mpr (le_inf h1.le h2.le))]
  · simp only [Finset.notMem_empty, false_iff]
    exact fun ⟨h1, h2, _⟩ => hcompat (isCompatiblePair_of_down h1 h2)

theorem isCompatiblePair_of_mem_DSet {lam rho mu : YoungDiagram} {k : ℕ}
    (h : mu ∈ DSet lam rho k) : IsCompatiblePair lam rho :=
  isCompatiblePair_of_down (mem_DSet.mp h).1 (mem_DSet.mp h).2.1

theorem DSet_eq_empty_of_not_compatible {lam rho : YoungDiagram} {k : ℕ}
    (h : ¬ IsCompatiblePair lam rho) : DSet lam rho k = ∅ := by
  simp [DSet, h]

theorem mem_DSet_transpose {lam rho mu : YoungDiagram} {k : ℕ} :
    mu.transpose ∈ DSet rho.transpose lam.transpose k ↔ mu ∈ DSet lam rho k := by
  simp only [mem_DSet, ← transpose_inf, inf_comm]
  have h1 : rho.transpose.InterlacedBy mu.transpose ↔ rho.IsVerticalStrip mu :=
    isVerticalStrip_iff_interlacedBy_transpose.symm
  have h2 : lam.transpose.IsVerticalStrip mu.transpose ↔ lam.InterlacedBy mu := by
    rw [isVerticalStrip_iff_interlacedBy_transpose, transpose_transpose, transpose_transpose]
  have heq : (lam ⊓ rho).transpose.cells \ mu.transpose.cells =
      ((lam ⊓ rho).cells \ mu.cells).image Prod.swap := by
    ext c; simp only [Finset.mem_sdiff, mem_cells, mem_transpose, Finset.mem_image]
    exact ⟨fun hc => ⟨c.swap, hc, Prod.swap_swap c⟩, fun ⟨_, hd, h⟩ => h ▸ by simpa using hd⟩
  rw [h1, h2, heq, Finset.card_image_of_injective _ Prod.swap_injective]; tauto

/-- The set `𝒰^k(lam, rho)` of partitions `ν` with `lam ≺' ν`, `rho ≺ ν`, and
`|ν / (lam ⊔ rho)| = k`. -/
def USet (lam rho : YoungDiagram) (k : ℕ) : Finset YoungDiagram :=
  if IsCompatiblePair lam rho then
    ((addableCorners lam rho).powersetCard k).image (nuOfCorners lam rho)
  else ∅

theorem mem_USet {lam rho nu : YoungDiagram} {k : ℕ} :
    nu ∈ USet lam rho k ↔
      nu.IsVerticalStrip lam ∧ nu.InterlacedBy rho ∧ (nu.cells \ (lam ⊔ rho).cells).card = k := by
  unfold USet
  split_ifs with hcompat
  · simp only [Finset.mem_image, Finset.mem_powersetCard]
    refine ⟨fun ⟨S, ⟨hS, hc⟩, heq⟩ => heq ▸ ⟨(nuOfCorners_strips hcompat hS).1,
        (nuOfCorners_strips hcompat hS).2, by rw [nuOfCorners_sdiff_eq hS, hc]⟩,
      fun ⟨h1, h2, hc⟩ => ?_⟩
    have hsub := sdiff_subset_addableCorners_of_strips h1 h2
    refine ⟨nu.cells \ (lam ⊔ rho).cells, ⟨hsub, hc⟩, YoungDiagram.ext ?_⟩
    rw [cells_nuOfCorners hsub,
      Finset.union_sdiff_of_subset (cells_subset_iff.mpr (sup_le h1.le h2.le))]
  · simp only [Finset.notMem_empty, false_iff]
    exact fun ⟨h1, h2, _⟩ => hcompat (isCompatiblePair_of_up h1 h2)

theorem isCompatiblePair_of_mem_USet {lam rho nu : YoungDiagram} {k : ℕ}
    (h : nu ∈ USet lam rho k) : IsCompatiblePair lam rho :=
  isCompatiblePair_of_up (mem_USet.mp h).1 (mem_USet.mp h).2.1

theorem USet_eq_empty_of_not_compatible {lam rho : YoungDiagram} {k : ℕ}
    (h : ¬ IsCompatiblePair lam rho) : USet lam rho k = ∅ := by
  simp [USet, h]

theorem mem_USet_transpose {lam rho nu : YoungDiagram} {k : ℕ} :
    nu.transpose ∈ USet rho.transpose lam.transpose k ↔ nu ∈ USet lam rho k := by
  simp only [mem_USet, ← transpose_sup, sup_comm]
  have h1 : nu.transpose.IsVerticalStrip rho.transpose ↔ nu.InterlacedBy rho := by
    rw [isVerticalStrip_iff_interlacedBy_transpose, transpose_transpose, transpose_transpose]
  have h2 : nu.transpose.InterlacedBy lam.transpose ↔ nu.IsVerticalStrip lam :=
    isVerticalStrip_iff_interlacedBy_transpose.symm
  have heq : nu.transpose.cells \ (lam ⊔ rho).transpose.cells =
      (nu.cells \ (lam ⊔ rho).cells).image Prod.swap := by
    ext c; simp only [Finset.mem_sdiff, mem_cells, mem_transpose, Finset.mem_image]
    exact ⟨fun hc => ⟨c.swap, hc, Prod.swap_swap c⟩, fun ⟨_, hd, h⟩ => h ▸ by simpa using hd⟩
  rw [h1, h2, heq, Finset.card_image_of_injective _ Prod.swap_injective]; tauto

/-- Bijection between `k`-subsets of removable inner corners and `𝒟^k(lam, rho)`. -/
def muOfCornersEquiv (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) (k : ℕ) :
    {R : Finset (ℕ × ℕ) // R ⊆ removableCorners lam rho ∧ R.card = k} ≃
      {mu : YoungDiagram // mu ∈ DSet lam rho k} where
  toFun R := ⟨muOfCorners lam rho R.1, mem_DSet.mpr
    ⟨(muOfCorners_strips hcompat R.2.1).1, (muOfCorners_strips hcompat R.2.1).2,
      by rw [muOfCorners_sdiff_eq R.2.1, R.2.2]⟩⟩
  invFun mu := ⟨(lam ⊓ rho).cells \ mu.1.cells,
    ⟨sdiff_subset_removableCorners_of_strips (mem_DSet.mp mu.2).1 (mem_DSet.mp mu.2).2.1,
      (mem_DSet.mp mu.2).2.2⟩⟩
  left_inv R := Subtype.ext (muOfCorners_sdiff_eq R.2.1)
  right_inv mu := Subtype.ext (YoungDiagram.ext (by
    have hmu := mem_DSet.mp mu.2
    rw [cells_muOfCorners (sdiff_subset_removableCorners_of_strips hmu.1 hmu.2.1),
      Finset.sdiff_sdiff_eq_self (cells_subset_iff.mpr (le_inf hmu.1.le hmu.2.1.le))]))

@[simp]
theorem muOfCornersEquiv_apply (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (k : ℕ) (R : {R : Finset (ℕ × ℕ) // R ⊆ removableCorners lam rho ∧ R.card = k}) :
    (muOfCornersEquiv lam rho hcompat k R).1 = muOfCorners lam rho R.1 := by rfl

@[simp]
theorem muOfCornersEquiv_symm_apply (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (k : ℕ) (mu : {mu : YoungDiagram // mu ∈ DSet lam rho k}) :
    ((muOfCornersEquiv lam rho hcompat k).symm mu).1 = (lam ⊓ rho).cells \ mu.1.cells := by rfl

/-- Bijection between `k`-subsets of addable outer corners and `𝒰^k(lam, rho)`. -/
def nuOfCornersEquiv (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) (k : ℕ) :
    {S : Finset (ℕ × ℕ) // S ⊆ addableCorners lam rho ∧ S.card = k} ≃
      {nu : YoungDiagram // nu ∈ USet lam rho k} where
  toFun S := ⟨nuOfCorners lam rho S.1, mem_USet.mpr
    ⟨(nuOfCorners_strips hcompat S.2.1).1, (nuOfCorners_strips hcompat S.2.1).2,
      by rw [nuOfCorners_sdiff_eq S.2.1, S.2.2]⟩⟩
  invFun nu := ⟨nu.1.cells \ (lam ⊔ rho).cells,
    ⟨sdiff_subset_addableCorners_of_strips (mem_USet.mp nu.2).1 (mem_USet.mp nu.2).2.1,
      (mem_USet.mp nu.2).2.2⟩⟩
  left_inv S := Subtype.ext (nuOfCorners_sdiff_eq S.2.1)
  right_inv nu := Subtype.ext (YoungDiagram.ext (by
    have hnu := mem_USet.mp nu.2
    rw [cells_nuOfCorners (sdiff_subset_addableCorners_of_strips hnu.1 hnu.2.1),
      Finset.union_sdiff_of_subset (cells_subset_iff.mpr (sup_le hnu.1.le hnu.2.1.le))]))

@[simp]
theorem nuOfCornersEquiv_apply (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (k : ℕ) (S : {S : Finset (ℕ × ℕ) // S ⊆ addableCorners lam rho ∧ S.card = k}) :
    (nuOfCornersEquiv lam rho hcompat k S).1 = nuOfCorners lam rho S.1 := by rfl

@[simp]
theorem nuOfCornersEquiv_symm_apply (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (k : ℕ) (nu : {nu : YoungDiagram // nu ∈ USet lam rho k}) :
    ((nuOfCornersEquiv lam rho hcompat k).symm nu).1 = nu.1.cells \ (lam ⊔ rho).cells := by rfl

theorem card_DSet {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho) (k : ℕ) :
    (DSet lam rho k).card = (remCount lam rho).choose k := by
  rw [DSet, ite_eq_left_iff.mpr (fun hn => absurd hcompat hn), Finset.card_image_iff.mpr,
    Finset.card_powersetCard, remCount_def]
  intro R₁ hR₁ R₂ hR₂ heq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hR₁ hR₂
  rw [← muOfCorners_sdiff_eq hR₁.1, heq, muOfCorners_sdiff_eq hR₂.1]

theorem card_USet {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho) (k : ℕ) :
    (USet lam rho k).card = (remCount lam rho + 1).choose k := by
  rw [USet, ite_eq_left_iff.mpr (fun hn => absurd hcompat hn), Finset.card_image_iff.mpr,
    Finset.card_powersetCard, card_addableCorners hcompat]
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
  rw [← nuOfCorners_sdiff_eq hS₁.1, heq, nuOfCorners_sdiff_eq hS₂.1]

/-- Combinatorial up-down cardinality identity (eq. (2.5)):
`|𝒰^k(lam, rho)| = |𝒟^k(lam, rho)| + |𝒟^{k-1}(lam, rho)|` for all `lam, rho, k`. -/
theorem card_USet_eq_card_DSet_add (lam rho : YoungDiagram) (k : ℕ) :
    (USet lam rho k).card =
      (DSet lam rho k).card + if k = 0 then 0 else (DSet lam rho (k - 1)).card := by
  by_cases hcompat : IsCompatiblePair lam rho
  · rw [card_USet hcompat, card_DSet hcompat]
    cases k with
    | zero => simp
    | succ k' =>
      rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero k')), Nat.add_sub_cancel,
        card_DSet hcompat, Nat.choose_succ_succ, add_comm]
  · simp [USet_eq_empty_of_not_compatible hcompat, DSet_eq_empty_of_not_compatible hcompat]

/-- The disjoint union `𝒟^k(lam, rho) ∪ 𝒟^{k-1}(lam, rho)` (with `𝒟^{-1} = ∅`). -/
def DSetUnion (lam rho : YoungDiagram) (k : ℕ) : Finset YoungDiagram :=
  DSet lam rho k ∪ if k = 0 then ∅ else DSet lam rho (k - 1)

theorem mem_DSetUnion {lam rho mu : YoungDiagram} {k : ℕ} :
    mu ∈ DSetUnion lam rho k ↔
      mu ∈ DSet lam rho k ∨ (k ≠ 0 ∧ mu ∈ DSet lam rho (k - 1)) := by
  unfold DSetUnion; split_ifs with h0 <;> simp [h0]

theorem disjoint_DSet_pred (lam rho : YoungDiagram) {k : ℕ} (hk : k ≠ 0) :
    Disjoint (DSet lam rho k) (DSet lam rho (k - 1)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => by
    have := (mem_DSet.mp h1).2.2; have := (mem_DSet.mp h2).2.2; omega

theorem isCompatiblePair_of_mem_DSetUnion {lam rho mu : YoungDiagram} {k : ℕ}
    (h : mu ∈ DSetUnion lam rho k) : IsCompatiblePair lam rho :=
  (mem_DSetUnion.mp h).elim isCompatiblePair_of_mem_DSet fun h2 => isCompatiblePair_of_mem_DSet h2.2

theorem mem_DSetUnion_transpose {lam rho mu : YoungDiagram} {k : ℕ} :
    mu.transpose ∈ DSetUnion rho.transpose lam.transpose k ↔ mu ∈ DSetUnion lam rho k := by
  simp only [mem_DSetUnion, mem_DSet_transpose]

theorem card_DSetUnion (lam rho : YoungDiagram) (k : ℕ) :
    (DSetUnion lam rho k).card = (USet lam rho k).card := by
  rw [card_USet_eq_card_DSet_add, DSetUnion]
  split_ifs with h0
  · simp
  · rw [Finset.card_union_of_disjoint (disjoint_DSet_pred lam rho h0)]

/-- The partition `μ^{(R)}` obtained by removing the removable corners indexed by `R`. -/
def muOfIdx (lam rho : YoungDiagram) (R : Finset (Fin (remCount lam rho))) : YoungDiagram :=
  muOfCorners lam rho (R.image (remCorner lam rho))

theorem muOfIdx_def (lam rho : YoungDiagram) (R : Finset (Fin (remCount lam rho))) :
    muOfIdx lam rho R = muOfCorners lam rho (R.image (remCorner lam rho)) := by rfl

private theorem image_remCorner_subset (lam rho : YoungDiagram)
    (R : Finset (Fin (remCount lam rho))) :
    R.image (remCorner lam rho) ⊆ removableCorners lam rho := fun _ hc => by
  rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩; exact remCorner_mem lam rho i

theorem mem_muOfIdx_iff (lam rho : YoungDiagram) (R : Finset (Fin (remCount lam rho)))
    {d : ℕ × ℕ} : d ∈ muOfIdx lam rho R ↔ d ∈ lam ⊓ rho ∧ d ∉ R.image (remCorner lam rho) :=
  mem_muOfCorners_iff (image_remCorner_subset lam rho R)

theorem cells_muOfIdx (lam rho : YoungDiagram) (R : Finset (Fin (remCount lam rho))) :
    (muOfIdx lam rho R).cells = (lam ⊓ rho).cells \ R.image (remCorner lam rho) :=
  cells_muOfCorners (image_remCorner_subset lam rho R)

theorem card_muOfIdx (lam rho : YoungDiagram) (R : Finset (Fin (remCount lam rho))) :
    (muOfIdx lam rho R).card + R.card = (lam ⊓ rho).card := by
  rw [muOfIdx_def]
  simpa [Finset.card_image_of_injective _ (remCorner_injective lam rho)] using
    card_muOfCorners (image_remCorner_subset lam rho R)

theorem muOfIdx_mem_DSet {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) : muOfIdx lam rho R ∈ DSet lam rho R.card := by
  have hsub := image_remCorner_subset lam rho R
  exact mem_DSet.mpr ⟨(muOfCorners_strips hcompat hsub).1, (muOfCorners_strips hcompat hsub).2, by
    rw [muOfIdx_def, muOfCorners_sdiff_eq hsub,
      Finset.card_image_of_injective _ (remCorner_injective lam rho)]⟩

theorem muOfIdx_transpose (lam rho : YoungDiagram) (R : Finset (Fin (remCount lam rho))) :
    (muOfIdx lam rho R).transpose =
      muOfIdx rho.transpose lam.transpose
        (R.image fun i => i.rev.cast (remCount_transpose lam rho).symm) := by
  rw [muOfIdx_def, muOfIdx_def, muOfCorners_transpose (image_remCorner_subset lam rho R)]
  congr 1; ext c; simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by rw [remCorner_transpose, Fin.rev_rev]⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨remCorner lam rho i, ⟨i, hi, rfl⟩, by rw [remCorner_transpose, Fin.rev_rev]⟩

/-- The partition `ν^{(S)}` obtained by adding the addable corners indexed by `S`. -/
def nuOfIdx (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) : YoungDiagram :=
  nuOfCorners lam rho (S.image (addCorner lam rho hcompat))

theorem nuOfIdx_def (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) :
    nuOfIdx lam rho hcompat S = nuOfCorners lam rho (S.image (addCorner lam rho hcompat)) := by rfl

private theorem image_addCorner_subset (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (S : Finset (Fin (remCount lam rho + 1))) :
    S.image (addCorner lam rho hcompat) ⊆ addableCorners lam rho := fun _ hc => by
  rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩; exact addCorner_mem lam rho hcompat j

theorem mem_nuOfIdx_iff (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) {d : ℕ × ℕ} :
    d ∈ nuOfIdx lam rho hcompat S ↔ d ∈ lam ⊔ rho ∨ d ∈ S.image (addCorner lam rho hcompat) :=
  mem_nuOfCorners_iff (image_addCorner_subset lam rho hcompat S)

theorem cells_nuOfIdx (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) :
    (nuOfIdx lam rho hcompat S).cells = (lam ⊔ rho).cells ∪ S.image (addCorner lam rho hcompat) :=
  cells_nuOfCorners (image_addCorner_subset lam rho hcompat S)

theorem card_nuOfIdx (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) :
    (nuOfIdx lam rho hcompat S).card = (lam ⊔ rho).card + S.card := by
  rw [nuOfIdx_def]
  simpa [Finset.card_image_of_injective _ (addCorner_injective lam rho hcompat)] using
    card_nuOfCorners (image_addCorner_subset lam rho hcompat S)

theorem nuOfIdx_mem_USet {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) :
    nuOfIdx lam rho hcompat S ∈ USet lam rho S.card := by
  have hsub := image_addCorner_subset lam rho hcompat S
  exact mem_USet.mpr ⟨(nuOfCorners_strips hcompat hsub).1, (nuOfCorners_strips hcompat hsub).2, by
    rw [nuOfIdx_def, nuOfCorners_sdiff_eq hsub,
      Finset.card_image_of_injective _ (addCorner_injective lam rho hcompat)]⟩

theorem nuOfIdx_transpose (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) :
    (nuOfIdx lam rho hcompat S).transpose =
      nuOfIdx rho.transpose lam.transpose (isCompatiblePair_transpose hcompat)
        (S.image fun j => j.rev.cast (congrArg (· + 1) (remCount_transpose lam rho).symm)) := by
  rw [nuOfIdx_def, nuOfIdx_def, nuOfCorners_transpose (image_addCorner_subset lam rho hcompat S)]
  congr 1; ext c; simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, by rw [addCorner_transpose, Fin.rev_rev]⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨addCorner lam rho hcompat j, ⟨j, hj, rfl⟩, by rw [addCorner_transpose, Fin.rev_rev]⟩

private theorem image_preimage_eq {n : ℕ} {f : Fin n → ℕ × ℕ} {A B : Finset (ℕ × ℕ)}
    (himg : Finset.univ.image f = A) (hB : B ⊆ A) :
    (Finset.univ.filter fun i : Fin n => f i ∈ B).image f = B := by
  ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hi, h⟩ => h ▸ hi, fun hc => ?_⟩
  rcases Finset.mem_image.mp (himg.symm ▸ hB hc) with ⟨i, _, rfl⟩
  exact ⟨i, hc, rfl⟩

theorem muOfIdx_mem_DSet_of_card {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {k : ℕ} (hk : R.card = k) :
    muOfIdx lam rho R ∈ DSet lam rho k := by
  subst hk; exact muOfIdx_mem_DSet hcompat R

theorem muOfIdx_mem_DSetUnion {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {k : ℕ}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) :
    muOfIdx lam rho R ∈ DSetUnion lam rho k :=
  mem_DSetUnion.mpr (hR.elim (fun h1 => Or.inl (muOfIdx_mem_DSet_of_card hcompat h1))
    (fun ⟨hk, h2⟩ => Or.inr ⟨hk, muOfIdx_mem_DSet_of_card hcompat h2⟩))

theorem nuOfIdx_mem_USet_of_card {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {S : Finset (Fin (remCount lam rho + 1))} {k : ℕ} (hk : S.card = k) :
    nuOfIdx lam rho hcompat S ∈ USet lam rho k := by
  subst hk; exact nuOfIdx_mem_USet hcompat S

/-- Bijection between `k`-element index subsets `R ⊆ Fin d` and `𝒟^k(lam, rho)`. -/
def muOfIdxEquiv (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) (k : ℕ) :
    {R : Finset (Fin (remCount lam rho)) // R.card = k} ≃
      {mu : YoungDiagram // mu ∈ DSet lam rho k} where
  toFun R := ⟨muOfIdx lam rho R.1, muOfIdx_mem_DSet_of_card hcompat R.2⟩
  invFun mu :=
    ⟨Finset.univ.filter fun i => remCorner lam rho i ∈ (lam ⊓ rho).cells \ mu.1.cells, by
      have hm := mem_DSet.mp mu.2
      rw [← Finset.card_image_of_injective _ (remCorner_injective lam rho),
        image_preimage_eq (image_remCorner lam rho)
          (sdiff_subset_removableCorners_of_strips hm.1 hm.2.1), hm.2.2]⟩
  left_inv R := Subtype.ext (by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [muOfIdx_def, muOfCorners_sdiff_eq (image_remCorner_subset lam rho R.1), Finset.mem_image]
    exact ⟨fun ⟨_, hj, h⟩ => remCorner_injective lam rho h ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩)
  right_inv mu := Subtype.ext (YoungDiagram.ext (by
    have hm := mem_DSet.mp mu.2
    have hsub := sdiff_subset_removableCorners_of_strips hm.1 hm.2.1
    dsimp only
    rw [muOfIdx_def, image_preimage_eq (image_remCorner lam rho) hsub, cells_muOfCorners hsub,
      Finset.sdiff_sdiff_eq_self (cells_subset_iff.mpr (le_inf hm.1.le hm.2.1.le))]))

@[simp]
theorem muOfIdxEquiv_apply (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) (k : ℕ)
    (R : {R : Finset (Fin (remCount lam rho)) // R.card = k}) :
    (muOfIdxEquiv lam rho hcompat k R).1 = muOfIdx lam rho R.1 := by rfl

/-- Bijection between index subsets `R ⊆ Fin d` of size `k` or `k - 1` and
`𝒟^k(lam, rho) ∪ 𝒟^{k-1}(lam, rho)`. -/
def muOfIdxUnionEquiv (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) (k : ℕ) :
    {R : Finset (Fin (remCount lam rho)) // R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)} ≃
      {mu : YoungDiagram // mu ∈ DSetUnion lam rho k} where
  toFun R := ⟨muOfIdx lam rho R.1, muOfIdx_mem_DSetUnion hcompat R.2⟩
  invFun mu :=
    ⟨Finset.univ.filter fun i => remCorner lam rho i ∈ (lam ⊓ rho).cells \ mu.1.cells, by
      rcases mem_DSetUnion.mp mu.2 with h1 | ⟨hk, h2⟩
      · left; have hm := mem_DSet.mp h1
        rw [← Finset.card_image_of_injective _ (remCorner_injective lam rho),
          image_preimage_eq (image_remCorner lam rho)
            (sdiff_subset_removableCorners_of_strips hm.1 hm.2.1), hm.2.2]
      · right; have hm := mem_DSet.mp h2
        exact ⟨hk, by rw [← Finset.card_image_of_injective _ (remCorner_injective lam rho),
          image_preimage_eq (image_remCorner lam rho)
            (sdiff_subset_removableCorners_of_strips hm.1 hm.2.1), hm.2.2]⟩⟩
  left_inv R := Subtype.ext (by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [muOfIdx_def, muOfCorners_sdiff_eq (image_remCorner_subset lam rho R.1), Finset.mem_image]
    exact ⟨fun ⟨_, hj, h⟩ => remCorner_injective lam rho h ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩)
  right_inv mu := Subtype.ext (YoungDiagram.ext (by
    have hst : lam.InterlacedBy mu.1 ∧ rho.IsVerticalStrip mu.1 := by
      rcases mem_DSetUnion.mp mu.2 with h1 | ⟨_, h2⟩
      · exact ⟨(mem_DSet.mp h1).1, (mem_DSet.mp h1).2.1⟩
      · exact ⟨(mem_DSet.mp h2).1, (mem_DSet.mp h2).2.1⟩
    have hsub := sdiff_subset_removableCorners_of_strips hst.1 hst.2
    dsimp only
    rw [muOfIdx_def, image_preimage_eq (image_remCorner lam rho) hsub, cells_muOfCorners hsub,
      Finset.sdiff_sdiff_eq_self (cells_subset_iff.mpr (le_inf hst.1.le hst.2.le))]))

@[simp]
theorem muOfIdxUnionEquiv_apply (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (k : ℕ) (R : {R : Finset (Fin (remCount lam rho)) // R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)}) :
    (muOfIdxUnionEquiv lam rho hcompat k R).1 = muOfIdx lam rho R.1 := by rfl

/-- Bijection between `k`-element index subsets `S ⊆ Fin (d + 1)` and `𝒰^k(lam, rho)`. -/
def nuOfIdxEquiv (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) (k : ℕ) :
    {S : Finset (Fin (remCount lam rho + 1)) // S.card = k} ≃
      {nu : YoungDiagram // nu ∈ USet lam rho k} where
  toFun S := ⟨nuOfIdx lam rho hcompat S.1, nuOfIdx_mem_USet_of_card hcompat S.2⟩
  invFun nu :=
    ⟨Finset.univ.filter fun j => addCorner lam rho hcompat j ∈ nu.1.cells \ (lam ⊔ rho).cells, by
      have hn := mem_USet.mp nu.2
      rw [← Finset.card_image_of_injective _ (addCorner_injective lam rho hcompat),
        image_preimage_eq (image_addCorner lam rho hcompat)
          (sdiff_subset_addableCorners_of_strips hn.1 hn.2.1), hn.2.2]⟩
  left_inv S := Subtype.ext (by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [nuOfIdx_def, nuOfCorners_sdiff_eq (image_addCorner_subset lam rho hcompat S.1),
      Finset.mem_image]
    exact ⟨fun ⟨_, hl, h⟩ => addCorner_injective lam rho hcompat h ▸ hl, fun hj => ⟨j, hj, rfl⟩⟩)
  right_inv nu := Subtype.ext (YoungDiagram.ext (by
    have hn := mem_USet.mp nu.2
    have hsub := sdiff_subset_addableCorners_of_strips hn.1 hn.2.1
    dsimp only
    rw [nuOfIdx_def, image_preimage_eq (image_addCorner lam rho hcompat) hsub,
      cells_nuOfCorners hsub,
      Finset.union_sdiff_of_subset (cells_subset_iff.mpr (sup_le hn.1.le hn.2.1.le))]))

@[simp]
theorem nuOfIdxEquiv_apply (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) (k : ℕ)
    (S : {S : Finset (Fin (remCount lam rho + 1)) // S.card = k}) :
    (nuOfIdxEquiv lam rho hcompat k S).1 = nuOfIdx lam rho hcompat S.1 := by rfl

/-! ### 2. Dual Row and Column Insertion Bijections `F^{row}` and `F^{col}` -/

/-- Index-level dual row insertion map: shifts `R ⊆ Fin d` by `Fin.succ`, inserting `0` when
`|R| ≠ k`. -/
def rowIdxFun (d k : ℕ) (R : Finset (Fin d)) : Finset (Fin (d + 1)) :=
  if R.card = k then R.map (Fin.succEmb d) else insert 0 (R.map (Fin.succEmb d))

theorem rowIdxFun_def (d k : ℕ) (R : Finset (Fin d)) :
    rowIdxFun d k R =
      if R.card = k then R.map (Fin.succEmb d) else insert 0 (R.map (Fin.succEmb d)) := by rfl

/-- Index-level dual column insertion map: embeds `R ⊆ Fin d` via `Fin.castSucc`, inserting
`Fin.last d` when `|R| ≠ k`. -/
def colIdxFun (d k : ℕ) (R : Finset (Fin d)) : Finset (Fin (d + 1)) :=
  if R.card = k then R.map Fin.castSuccEmb else insert (Fin.last d) (R.map Fin.castSuccEmb)

theorem colIdxFun_def (d k : ℕ) (R : Finset (Fin d)) :
    colIdxFun d k R =
      if R.card = k then R.map Fin.castSuccEmb
      else insert (Fin.last d) (R.map Fin.castSuccEmb) := by
  rfl

private def shiftInsertEquiv {d : ℕ} (e : Fin d ↪ Fin (d + 1)) (p : Fin (d + 1))
    (hp : ∀ j, j ≠ p ↔ j ∈ Set.range e) (k : ℕ) :
    {R : Finset (Fin d) // R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)} ≃
      {S : Finset (Fin (d + 1)) // S.card = k} := by
  have hmap : ∀ S : Finset (Fin (d + 1)),
      (Finset.univ.filter fun i : Fin d => e i ∈ S).map e = S.erase p := fun S => by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨(hp (e i)).mpr ⟨i, rfl⟩, hi⟩
    · rintro ⟨hne, hj⟩; rcases (hp j).mp hne with ⟨i, rfl⟩; exact ⟨i, hj, rfl⟩
  refine
    { toFun := fun R => ⟨if R.1.card = k then R.1.map e else insert p (R.1.map e), by
        split_ifs with h
        · rw [Finset.card_map, h]
        · have hnot : p ∉ R.1.map e := fun hm => by
            rcases Finset.mem_map.mp hm with ⟨i, _, hi⟩; exact (hp p).mpr ⟨i, hi⟩ rfl
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
          rcases R.2 with h1 | ⟨hk, h2⟩
          · exact absurd h1 h
          · omega⟩
      invFun := fun S => ⟨Finset.univ.filter fun i : Fin d => e i ∈ S.1, by
        have hc : (Finset.univ.filter fun i : Fin d => e i ∈ S.1).card = (S.1.erase p).card := by
          rw [← Finset.card_map e, hmap]
        rw [hc]
        by_cases hmem : p ∈ S.1
        · right; have hk : k ≠ 0 := by have := Finset.card_pos.mpr ⟨p, hmem⟩; omega
          exact ⟨hk, by rw [Finset.card_erase_of_mem hmem, S.2]⟩
        · left; rw [Finset.erase_eq_of_notMem hmem, S.2]⟩
      left_inv := fun R => Subtype.ext (by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : e i ≠ p := (hp (e i)).mpr ⟨i, rfl⟩
        split_ifs <;> simp [hne])
      right_inv := fun S => Subtype.ext (by
        have hc : (Finset.univ.filter fun i : Fin d => e i ∈ S.1).card = (S.1.erase p).card := by
          rw [← Finset.card_map e, hmap]
        dsimp only; rw [hc, hmap]
        by_cases hmem : p ∈ S.1
        · have hne : (S.1.erase p).card ≠ k := by
            have := Finset.card_pos.mpr ⟨p, hmem⟩
            rw [Finset.card_erase_of_mem hmem, S.2]; omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Finset.insert_erase hmem]
        · rw [Finset.erase_eq_of_notMem hmem, ite_eq_left_iff.mpr (fun h => absurd S.2 h)]) }

private def rowIdxEquiv (d k : ℕ) :
    {R : Finset (Fin d) // R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)} ≃
      {S : Finset (Fin (d + 1)) // S.card = k} :=
  shiftInsertEquiv (Fin.succEmb d) 0 (fun j => by
    refine Fin.cases ?_ ?_ j
    · simp [Fin.succEmb]
    · intro i; simp [Fin.succEmb]) k

private def colIdxEquiv (d k : ℕ) :
    {R : Finset (Fin d) // R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)} ≃
      {S : Finset (Fin (d + 1)) // S.card = k} :=
  shiftInsertEquiv Fin.castSuccEmb (Fin.last d) (fun j => by
    by_cases h : j = Fin.last d
    · subst h
      exact ⟨fun hne => absurd rfl hne, fun ⟨i, hi⟩ => absurd hi (Fin.castSucc_ne_last i)⟩
    · refine ⟨fun _ => ⟨⟨j.1, ?_⟩, Fin.ext rfl⟩, fun _ => h⟩
      have hlt := j.2
      have hne : j.1 ≠ d := fun he => h (Fin.ext he)
      omega) k

/-- The dual row insertion local bijection `F^{row}_{lam, rho, k}` from
`𝒟^k(lam, rho) ∪ 𝒟^{k-1}(lam, rho)` to `𝒰^k(lam, rho)`. -/
def rowRule (lam rho : YoungDiagram) (k : ℕ) :
    {mu : YoungDiagram // mu ∈ DSetUnion lam rho k} ≃
      {nu : YoungDiagram // nu ∈ USet lam rho k} :=
  if hcompat : IsCompatiblePair lam rho then
    ((muOfIdxUnionEquiv lam rho hcompat k).symm.trans (rowIdxEquiv (remCount lam rho) k)).trans
      (nuOfIdxEquiv lam rho hcompat k)
  else
    { toFun := fun mu => False.elim (hcompat (isCompatiblePair_of_mem_DSetUnion mu.2))
      invFun := fun nu => False.elim (hcompat (isCompatiblePair_of_mem_USet nu.2))
      left_inv := fun mu => False.elim (hcompat (isCompatiblePair_of_mem_DSetUnion mu.2))
      right_inv := fun nu => False.elim (hcompat (isCompatiblePair_of_mem_USet nu.2)) }

/-- The dual column insertion local bijection `F^{col}_{lam, rho, k}` from
`𝒟^k(lam, rho) ∪ 𝒟^{k-1}(lam, rho)` to `𝒰^k(lam, rho)`. -/
def colRule (lam rho : YoungDiagram) (k : ℕ) :
    {mu : YoungDiagram // mu ∈ DSetUnion lam rho k} ≃
      {nu : YoungDiagram // nu ∈ USet lam rho k} :=
  if hcompat : IsCompatiblePair lam rho then
    ((muOfIdxUnionEquiv lam rho hcompat k).symm.trans (colIdxEquiv (remCount lam rho) k)).trans
      (nuOfIdxEquiv lam rho hcompat k)
  else
    { toFun := fun mu => False.elim (hcompat (isCompatiblePair_of_mem_DSetUnion mu.2))
      invFun := fun nu => False.elim (hcompat (isCompatiblePair_of_mem_USet nu.2))
      left_inv := fun mu => False.elim (hcompat (isCompatiblePair_of_mem_DSetUnion mu.2))
      right_inv := fun nu => False.elim (hcompat (isCompatiblePair_of_mem_USet nu.2)) }

theorem rowRule_muOfIdx {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho) (k : ℕ)
    (R : Finset (Fin (remCount lam rho))) (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) :
    (rowRule lam rho k ⟨muOfIdx lam rho R, muOfIdx_mem_DSetUnion hcompat hR⟩).1 =
      nuOfIdx lam rho hcompat (rowIdxFun (remCount lam rho) k R) := by
  have hdef : rowRule lam rho k =
      ((muOfIdxUnionEquiv lam rho hcompat k).symm.trans (rowIdxEquiv (remCount lam rho) k)).trans
        (nuOfIdxEquiv lam rho hcompat k) := by simp only [rowRule, hcompat, ↓reduceDIte]
  have harg : (⟨muOfIdx lam rho R, muOfIdx_mem_DSetUnion hcompat hR⟩ :
      {mu // mu ∈ DSetUnion lam rho k}) = muOfIdxUnionEquiv lam rho hcompat k ⟨R, hR⟩ := rfl
  rw [hdef, harg, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem colRule_muOfIdx {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho) (k : ℕ)
    (R : Finset (Fin (remCount lam rho))) (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) :
    (colRule lam rho k ⟨muOfIdx lam rho R, muOfIdx_mem_DSetUnion hcompat hR⟩).1 =
      nuOfIdx lam rho hcompat (colIdxFun (remCount lam rho) k R) := by
  have hdef : colRule lam rho k =
      ((muOfIdxUnionEquiv lam rho hcompat k).symm.trans (colIdxEquiv (remCount lam rho) k)).trans
        (nuOfIdxEquiv lam rho hcompat k) := by simp only [colRule, hcompat, ↓reduceDIte]
  have harg : (⟨muOfIdx lam rho R, muOfIdx_mem_DSetUnion hcompat hR⟩ :
      {mu // mu ∈ DSetUnion lam rho k}) = muOfIdxUnionEquiv lam rho hcompat k ⟨R, hR⟩ := rfl
  rw [hdef, harg, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem inf_mem_DSetUnion_one {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho) :
    lam ⊓ rho ∈ DSetUnion lam rho 1 :=
  mem_DSetUnion.mpr (Or.inr ⟨Nat.one_ne_zero, by
    simpa [muOfIdx_def, muOfCorners_empty] using muOfIdx_mem_DSet hcompat ∅⟩)

theorem erase_mem_DSetUnion_one {lam rho : YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∈ removableCorners lam rho) : (lam ⊓ rho).erase c ∈ DSetUnion lam rho 1 := by
  have hcompat := (mem_removableCorners.mp hc).isCompatiblePair
  have hsub := Finset.singleton_subset_iff.mpr hc
  exact mem_DSetUnion.mpr (Or.inl (by
    rw [← muOfCorners_singleton hc, mem_DSet]
    exact ⟨(muOfCorners_strips hcompat hsub).1, (muOfCorners_strips hcompat hsub).2,
      by rw [muOfCorners_sdiff_eq hsub, Finset.card_singleton]⟩))

theorem rowRule_one_inf {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho) :
    (rowRule lam rho 1 ⟨lam ⊓ rho, inf_mem_DSetUnion_one hcompat⟩).1 =
      (lam ⊔ rho).addCell (addCorner lam rho hcompat 0) := by
  have hR : (∅ : Finset (Fin (remCount lam rho))).card = 1 ∨
      (1 ≠ 0 ∧ (∅ : Finset (Fin (remCount lam rho))).card = 1 - 1) :=
    Or.inr ⟨Nat.one_ne_zero, rfl⟩
  have heq : (⟨muOfIdx lam rho ∅, muOfIdx_mem_DSetUnion hcompat hR⟩ :
      {mu // mu ∈ DSetUnion lam rho 1}) =
      ⟨lam ⊓ rho, inf_mem_DSetUnion_one hcompat⟩ := Subtype.ext (muOfCorners_empty lam rho)
  rw [← heq, rowRule_muOfIdx hcompat 1 ∅ hR, rowIdxFun_def, nuOfIdx_def]
  simp [nuOfCorners_singleton (addCorner_mem lam rho hcompat 0)]

theorem rowRule_one_erase {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    (i : Fin (remCount lam rho)) :
    (rowRule lam rho 1 ⟨(lam ⊓ rho).erase (remCorner lam rho i),
      erase_mem_DSetUnion_one (remCorner_mem lam rho i)⟩).1 =
      (lam ⊔ rho).addCell (addCorner lam rho hcompat i.succ) := by
  have hR : ({i} : Finset (Fin (remCount lam rho))).card = 1 ∨
      (1 ≠ 0 ∧ ({i} : Finset (Fin (remCount lam rho))).card = 1 - 1) :=
    Or.inl (Finset.card_singleton i)
  have heq : (⟨muOfIdx lam rho {i}, muOfIdx_mem_DSetUnion hcompat hR⟩ :
      {mu // mu ∈ DSetUnion lam rho 1}) =
      ⟨(lam ⊓ rho).erase (remCorner lam rho i),
        erase_mem_DSetUnion_one (remCorner_mem lam rho i)⟩ :=
    Subtype.ext (by simp [muOfIdx_def, muOfCorners_singleton (remCorner_mem lam rho i)])
  rw [← heq, rowRule_muOfIdx hcompat 1 {i} hR, rowIdxFun_def, nuOfIdx_def]
  simp [Fin.succEmb, nuOfCorners_singleton (addCorner_mem lam rho hcompat i.succ)]

theorem colRule_one_inf {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho) :
    (colRule lam rho 1 ⟨lam ⊓ rho, inf_mem_DSetUnion_one hcompat⟩).1 =
      (lam ⊔ rho).addCell (addCorner lam rho hcompat (Fin.last _)) := by
  have hR : (∅ : Finset (Fin (remCount lam rho))).card = 1 ∨
      (1 ≠ 0 ∧ (∅ : Finset (Fin (remCount lam rho))).card = 1 - 1) :=
    Or.inr ⟨Nat.one_ne_zero, rfl⟩
  have heq : (⟨muOfIdx lam rho ∅, muOfIdx_mem_DSetUnion hcompat hR⟩ :
      {mu // mu ∈ DSetUnion lam rho 1}) =
      ⟨lam ⊓ rho, inf_mem_DSetUnion_one hcompat⟩ := Subtype.ext (muOfCorners_empty lam rho)
  rw [← heq, colRule_muOfIdx hcompat 1 ∅ hR, colIdxFun_def, nuOfIdx_def]
  simp [nuOfCorners_singleton (addCorner_mem lam rho hcompat (Fin.last _))]

theorem colRule_one_erase {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    (i : Fin (remCount lam rho)) :
    (colRule lam rho 1 ⟨(lam ⊓ rho).erase (remCorner lam rho i),
      erase_mem_DSetUnion_one (remCorner_mem lam rho i)⟩).1 =
      (lam ⊔ rho).addCell (addCorner lam rho hcompat i.castSucc) := by
  have hR : ({i} : Finset (Fin (remCount lam rho))).card = 1 ∨
      (1 ≠ 0 ∧ ({i} : Finset (Fin (remCount lam rho))).card = 1 - 1) :=
    Or.inl (Finset.card_singleton i)
  have heq : (⟨muOfIdx lam rho {i}, muOfIdx_mem_DSetUnion hcompat hR⟩ :
      {mu // mu ∈ DSetUnion lam rho 1}) =
      ⟨(lam ⊓ rho).erase (remCorner lam rho i),
        erase_mem_DSetUnion_one (remCorner_mem lam rho i)⟩ :=
    Subtype.ext (by simp [muOfIdx_def, muOfCorners_singleton (remCorner_mem lam rho i)])
  rw [← heq, colRule_muOfIdx hcompat 1 {i} hR, colIdxFun_def, nuOfIdx_def]
  simp only [Finset.card_singleton, ↓reduceIte, Finset.map_singleton, Fin.coe_castSuccEmb,
    Finset.image_singleton]
  exact nuOfCorners_singleton (addCorner_mem lam rho hcompat i.castSucc)

/-- Every removed cell in `(lam ⊓ rho) \ mu` for `mu ∈ DSetUnion lam rho k` is removable. -/
theorem sdiff_subset_rem_of_union {lam rho mu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) : (lam ⊓ rho).cells \ mu.cells ⊆ removableCorners lam rho := by
  rcases mem_DSetUnion.mp hmu with h1 | ⟨_, h2⟩
  · exact sdiff_subset_removableCorners_of_strips (mem_DSet.mp h1).1 (mem_DSet.mp h1).2.1
  · exact sdiff_subset_removableCorners_of_strips (mem_DSet.mp h2).1 (mem_DSet.mp h2).2.1

private theorem rule_recursion_aux {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {k : ℕ} (F : ∀ k', {mu // mu ∈ DSetUnion lam rho k'} → YoungDiagram)
    (e : Fin (remCount lam rho) ↪ Fin (remCount lam rho + 1)) (p : Fin (remCount lam rho + 1))
    (hF : ∀ R (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)),
      F k ⟨muOfIdx lam rho R, muOfIdx_mem_DSetUnion hcompat hR⟩ =
        nuOfIdx lam rho hcompat (if R.card = k then R.map e else insert p (R.map e)))
    (hF0 : F 1 ⟨lam ⊓ rho, inf_mem_DSetUnion_one hcompat⟩ =
      (lam ⊔ rho).addCell (addCorner lam rho hcompat p))
    (hF1 : ∀ i, F 1 ⟨(lam ⊓ rho).erase (remCorner lam rho i),
        erase_mem_DSetUnion_one (remCorner_mem lam rho i)⟩ =
      (lam ⊔ rho).addCell (addCorner lam rho hcompat (e i)))
    (μ : {mu : YoungDiagram // mu ∈ DSetUnion lam rho k}) :
    (F k μ).cells \ (lam ⊔ rho).cells =
      let X := (lam ⊓ rho).cells \ μ.1.cells
      let body := X.attach.biUnion fun x =>
        (F 1 ⟨(lam ⊓ rho).erase x.1,
          erase_mem_DSetUnion_one (sdiff_subset_rem_of_union μ.2 x.2)⟩).cells \ (lam ⊔ rho).cells
      if X.card = k then body
      else ((F 1 ⟨lam ⊓ rho, inf_mem_DSetUnion_one hcompat⟩).cells \ (lam ⊔ rho).cells) ∪ body := by
  rcases (muOfIdxUnionEquiv lam rho hcompat k).surjective μ with ⟨⟨R, hR⟩, hμ⟩
  have hμ' : μ = ⟨muOfIdx lam rho R, muOfIdx_mem_DSetUnion hcompat hR⟩ := hμ.symm
  subst hμ'
  have hX : (lam ⊓ rho).cells \ (muOfIdx lam rho R).cells = R.image (remCorner lam rho) :=
    muOfCorners_sdiff_eq (image_remCorner_subset lam rho R)
  have hXc : ((lam ⊓ rho).cells \ (muOfIdx lam rho R).cells).card = R.card := by
    rw [hX, Finset.card_image_of_injective _ (remCorner_injective lam rho)]
  have hadd_sdiff : ∀ j, ((lam ⊔ rho).addCell (addCorner lam rho hcompat j)).cells \
      (lam ⊔ rho).cells = {addCorner lam rho hcompat j} := fun j => by
    have ha := (addCorner_isAddableCorner lam rho hcompat j).isAddable
    rw [ha.cells_addCell_eq_insert, Finset.insert_sdiff_of_notMem _ ha.notMem, Finset.sdiff_self]
    rfl
  dsimp only
  rw [hF R hR, nuOfIdx_def, nuOfCorners_sdiff_eq (image_addCorner_subset lam rho hcompat _),
    hXc, hF0, hadd_sdiff p]
  have hbody : ((lam ⊓ rho).cells \ (muOfIdx lam rho R).cells).attach.biUnion (fun x =>
      (F 1 ⟨(lam ⊓ rho).erase x.1, erase_mem_DSetUnion_one
        (sdiff_subset_rem_of_union (muOfIdx_mem_DSetUnion hcompat hR) x.2)⟩).cells \
        (lam ⊔ rho).cells) = (R.map e).image (addCorner lam rho hcompat) := by
    ext c; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨x, hx, hc⟩
      rcases Finset.mem_image.mp (hX ▸ hx) with ⟨i, hi, rfl⟩
      rw [hF1 i, hadd_sdiff (e i), Finset.mem_singleton] at hc
      exact ⟨e i, ⟨i, hi, rfl⟩, hc.symm⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨remCorner lam rho i, hX.symm ▸ Finset.mem_image_of_mem _ hi, ?_⟩
      rw [hF1 i, hadd_sdiff (e i), Finset.mem_singleton]
  rw [hbody]
  split_ifs
  · rfl
  · rw [Finset.image_insert, Finset.singleton_union]

/-- Recursive characterization of the dual row insertion bijection (eq. (2.6)). -/
theorem rowRule_recursion {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho) {k : ℕ}
    (μ : {mu : YoungDiagram // mu ∈ DSetUnion lam rho k}) :
    (rowRule lam rho k μ).1.cells \ (lam ⊔ rho).cells =
      let X := (lam ⊓ rho).cells \ μ.1.cells
      let body := X.attach.biUnion fun x =>
        (rowRule lam rho 1 ⟨(lam ⊓ rho).erase x.1,
          erase_mem_DSetUnion_one (sdiff_subset_rem_of_union μ.2 x.2)⟩).1.cells \ (lam ⊔ rho).cells
      if X.card = k then body
      else ((rowRule lam rho 1 ⟨lam ⊓ rho, inf_mem_DSetUnion_one hcompat⟩).1.cells \
        (lam ⊔ rho).cells) ∪ body :=
  rule_recursion_aux hcompat (fun k' x => (rowRule lam rho k' x).1) (Fin.succEmb _) 0
    (fun R hR => rowRule_muOfIdx hcompat k R hR) (rowRule_one_inf hcompat)
    (rowRule_one_erase hcompat) μ

/-- Recursive characterization of the dual column insertion bijection (eq. (2.6)). -/
theorem colRule_recursion {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho) {k : ℕ}
    (μ : {mu : YoungDiagram // mu ∈ DSetUnion lam rho k}) :
    (colRule lam rho k μ).1.cells \ (lam ⊔ rho).cells =
      let X := (lam ⊓ rho).cells \ μ.1.cells
      let body := X.attach.biUnion fun x =>
        (colRule lam rho 1 ⟨(lam ⊓ rho).erase x.1,
          erase_mem_DSetUnion_one (sdiff_subset_rem_of_union μ.2 x.2)⟩).1.cells \ (lam ⊔ rho).cells
      if X.card = k then body
      else ((colRule lam rho 1 ⟨lam ⊓ rho, inf_mem_DSetUnion_one hcompat⟩).1.cells \
        (lam ⊔ rho).cells) ∪ body :=
  rule_recursion_aux hcompat (fun k' x => (colRule lam rho k' x).1) Fin.castSuccEmb (Fin.last _)
    (fun R hR => colRule_muOfIdx hcompat k R hR) (colRule_one_inf hcompat)
    (colRule_one_erase hcompat) μ

private theorem rev_castSucc {d : ℕ} (i : Fin d) : i.castSucc.rev = i.rev.succ := by
  ext; simp [Fin.val_rev]; omega

/-- Transpose duality between dual column insertion and dual row insertion:
`(F^{col}_{lam, rho, k}(μ))' = F^{row}_{rho', lam', k}(μ')`. -/
theorem colRule_transpose_eq_rowRule (lam rho : YoungDiagram) (k : ℕ)
    (μ : {mu : YoungDiagram // mu ∈ DSetUnion lam rho k}) :
    (colRule lam rho k μ).1.transpose =
      (rowRule rho.transpose lam.transpose k
        ⟨μ.1.transpose, mem_DSetUnion_transpose.mpr μ.2⟩).1 := by
  have hcompat := isCompatiblePair_of_mem_DSetUnion μ.2
  have hcompat' := isCompatiblePair_transpose hcompat
  obtain ⟨⟨R, hR⟩, rfl⟩ := (muOfIdxUnionEquiv lam rho hcompat k).surjective μ
  set R' : Finset (Fin (remCount rho.transpose lam.transpose)) :=
    R.image fun i => i.rev.cast (remCount_transpose lam rho).symm
  have hRc : R'.card = R.card := Finset.card_image_of_injective _ fun _ _ h =>
    Fin.rev_injective (Fin.ext (by simpa [Fin.ext_iff] using h))
  have hR' : R'.card = k ∨ (k ≠ 0 ∧ R'.card = k - 1) := hRc ▸ hR
  have htr : (⟨(muOfIdx lam rho R).transpose,
      mem_DSetUnion_transpose.mpr (muOfIdx_mem_DSetUnion hcompat hR)⟩ :
      {mu // mu ∈ DSetUnion rho.transpose lam.transpose k}) =
      ⟨muOfIdx rho.transpose lam.transpose R', muOfIdx_mem_DSetUnion hcompat' hR'⟩ :=
    Subtype.ext (muOfIdx_transpose lam rho R)
  change (colRule lam rho k ⟨muOfIdx lam rho R, muOfIdx_mem_DSetUnion hcompat hR⟩).1.transpose =
    (rowRule rho.transpose lam.transpose k
      ⟨(muOfIdx lam rho R).transpose,
        mem_DSetUnion_transpose.mpr (muOfIdx_mem_DSetUnion hcompat hR)⟩).1
  rw [htr, colRule_muOfIdx hcompat k R hR, rowRule_muOfIdx hcompat' k R' hR', nuOfIdx_transpose]
  congr 1; rw [colIdxFun_def, rowIdxFun_def, hRc]
  have hcast_eq : ∀ i : Fin (remCount lam rho),
      i.castSucc.rev.cast (congrArg (· + 1) (remCount_transpose lam rho).symm) =
        (i.rev.cast (remCount_transpose lam rho).symm).succ := fun i =>
    Fin.ext (by simp [rev_castSucc])
  have hlast_eq : (Fin.last (remCount lam rho)).rev.cast
      (congrArg (· + 1) (remCount_transpose lam rho).symm) = 0 :=
    Fin.ext (by simp [Fin.rev_last])
  split_ifs
  · ext j; simp only [Finset.mem_image, Finset.mem_map, Fin.coe_castSuccEmb, Fin.coe_succEmb, R']
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i.rev.cast (remCount_transpose lam rho).symm, ⟨i, hi, rfl⟩, (hcast_eq i).symm⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i.castSucc, ⟨i, hi, rfl⟩, hcast_eq i⟩
  · ext j; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb,
      Fin.coe_succEmb, R']
    constructor
    · rintro ⟨_, h, rfl⟩
      rcases h with rfl | ⟨i, hi, rfl⟩
      · exact Or.inl hlast_eq
      · exact Or.inr ⟨i.rev.cast (remCount_transpose lam rho).symm, ⟨i, hi, rfl⟩, (hcast_eq i).symm⟩
    · intro h
      rcases h with rfl | ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      · exact ⟨Fin.last _, Or.inl rfl, hlast_eq⟩
      · exact ⟨i.castSucc, Or.inr ⟨i, hi, rfl⟩, hcast_eq i⟩

/-- Transpose duality between dual row insertion and dual column insertion:
`(F^{row}_{lam, rho, k}(μ))' = F^{col}_{rho', lam', k}(μ')`. -/
theorem rowRule_transpose_eq_colRule (lam rho : YoungDiagram) (k : ℕ)
    (μ : {mu : YoungDiagram // mu ∈ DSetUnion lam rho k}) :
    (rowRule lam rho k μ).1.transpose =
      (colRule rho.transpose lam.transpose k
        ⟨μ.1.transpose, mem_DSetUnion_transpose.mpr μ.2⟩).1 := by
  have h := colRule_transpose_eq_rowRule rho.transpose lam.transpose k
    ⟨μ.1.transpose, mem_DSetUnion_transpose.mpr μ.2⟩
  have hcongr : ∀ (lam' rho' : YoungDiagram) (h1 : lam' = lam) (h2 : rho' = rho)
      (μ' : {mu : YoungDiagram // mu ∈ DSetUnion lam' rho' k}),
      μ'.1 = μ.1 → (rowRule lam' rho' k μ').1 = (rowRule lam rho k μ).1 := by
    rintro _ _ rfl rfl ⟨m, hm⟩ hval; cases Subtype.ext hval; rfl
  rw [hcongr _ _ (transpose_transpose lam) (transpose_transpose rho) _
    (transpose_transpose μ.1)] at h
  exact (congrArg YoungDiagram.transpose h).symm.trans (transpose_transpose _)

end Papers.arxiv_2403_16243
