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

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Fin.Rev
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.VerticalStrip

import Mathlib.Data.Finset.Sort

/-!
# Removable/Addable Corners and Quebecois Interlacing

This module formalizes the combinatorial corner geometry for a pair of partitions `(λ, ρ)` from
Sections 2.2 and 4.2–4.3 of Frieden and Schreier-Aigner (`arXiv:2403.16243`), using
standard Lean axioms:

- Compatible pairs (`IsCompatiblePair`), removable inner corners of `λ ⊓ ρ` (`IsRemovableCorner`,
  `removableCorners`), and addable outer corners of `λ ⊔ ρ` (`IsAddableCorner`, `addableCorners`),
  with row-length characterizations and transpose symmetry.
- The corner-count identity `|addableCorners λ ρ| = |removableCorners λ ρ| + 1` for compatible
  pairs, monotone enumerations `remCorner` and `addCorner`, interlacing, and transpose reversal.
- Quebecois coordinates (`ptLR`, `ptUL`) and their strict partial order (`ptLt`) establishing
  `O_0 < I_1 < O_1 < ⋯ < I_d < O_d` and its `R_i`/`S̄_j` variants.
-/

public section

namespace Papers.arxiv_2403_16243

open YoungDiagram

/-! ### 1. Strip Characterizations and Compatible Pairs -/

/-- Decidable equality on `YoungDiagram` via its finite cell set. -/
def decidableEqYD : DecidableEq YoungDiagram :=
  fun a b => decidable_of_iff (a.cells = b.cells) YoungDiagram.ext_iff.symm

/-- Cell-membership characterization of a horizontal strip `lam / mu`. -/
theorem interlacedBy_iff_mem {lam mu : YoungDiagram} :
    lam.InterlacedBy mu ↔ mu ≤ lam ∧ ∀ c : ℕ × ℕ, (c.1 + 1, c.2) ∈ lam → c ∈ mu := by
  rw [interlacedBy_iff, le_iff_forall_rowLen_le]
  refine ⟨fun h => ⟨fun i => (h i).2, fun ⟨r, k⟩ hm => ?_⟩, fun ⟨hle, hs⟩ i => ⟨?_, hle i⟩⟩
  · rw [mem_iff_lt_rowLen] at hm ⊢; exact lt_of_lt_of_le hm (h r).1
  · by_contra hlt; push Not at hlt
    have := mem_iff_lt_rowLen.mp (hs (i, mu.rowLen i) (mem_iff_lt_rowLen.mpr hlt)); omega

/-- Cell-membership characterization of a vertical strip `rho / mu`. -/
theorem isVerticalStrip_iff_mem {rho mu : YoungDiagram} :
    rho.IsVerticalStrip mu ↔ mu ≤ rho ∧ ∀ c : ℕ × ℕ, (c.1, c.2 + 1) ∈ rho → c ∈ mu := by
  rw [isVerticalStrip_iff, le_iff_forall_rowLen_le]
  refine ⟨fun h => ⟨fun i => (h i).1, fun ⟨r, k⟩ hm => ?_⟩, fun ⟨hle, hs⟩ i => ⟨hle i, ?_⟩⟩
  · rw [mem_iff_lt_rowLen] at hm ⊢; dsimp only at hm; have := (h r).2; omega
  · by_contra hlt; push Not at hlt
    have := mem_iff_lt_rowLen.mp (hs (i, mu.rowLen i) (mem_iff_lt_rowLen.mpr (by omega))); omega

private theorem rowLen_inf (lam rho : YoungDiagram) (i : ℕ) :
    (lam ⊓ rho).rowLen i = min (lam.rowLen i) (rho.rowLen i) :=
  le_antisymm (le_min (rowLen_le_of_le inf_le_left i) (rowLen_le_of_le inf_le_right i))
    (le_rowLen_of_forall_mem fun _ hj => mem_inf.mpr
      ⟨mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hj (min_le_left _ _)),
       mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hj (min_le_right _ _))⟩)

private theorem rowLen_sup (lam rho : YoungDiagram) (i : ℕ) :
    (lam ⊔ rho).rowLen i = max (lam.rowLen i) (rho.rowLen i) := by
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    rcases mem_sup.mp (mem_iff_lt_rowLen.mpr hlt) with h | h <;>
      · have := mem_iff_lt_rowLen.mp h; omega
  · exact max_le (rowLen_le_of_le le_sup_left i) (rowLen_le_of_le le_sup_right i)

/-- Transpose distributes over meet of Young diagrams. -/
theorem transpose_inf (lam rho : YoungDiagram) :
    (lam ⊓ rho).transpose = lam.transpose ⊓ rho.transpose := by
  ext c; simp [mem_cells, mem_transpose, mem_inf]

/-- Transpose distributes over join of Young diagrams. -/
theorem transpose_sup (lam rho : YoungDiagram) :
    (lam ⊔ rho).transpose = lam.transpose ⊔ rho.transpose := by
  ext c; simp [mem_cells, mem_transpose, mem_sup]

/-- Two Young diagrams `(lam, rho)` form a compatible pair when `lam / (lam ⊓ rho)` is a
horizontal strip and `rho / (lam ⊓ rho)` is a vertical strip. -/
def IsCompatiblePair (lam rho : YoungDiagram) : Prop :=
  lam.InterlacedBy (lam ⊓ rho) ∧ rho.IsVerticalStrip (lam ⊓ rho)

theorem isCompatiblePair_def (lam rho : YoungDiagram) :
    IsCompatiblePair lam rho ↔ lam.InterlacedBy (lam ⊓ rho) ∧ rho.IsVerticalStrip (lam ⊓ rho) := by
  exact Iff.rfl

theorem isCompatiblePair_iff_rowLen {lam rho : YoungDiagram} :
    IsCompatiblePair lam rho ↔
      ∀ i, lam.rowLen (i + 1) ≤ rho.rowLen i ∧ rho.rowLen i ≤ lam.rowLen i + 1 := by
  rw [isCompatiblePair_def, interlacedBy_iff, isVerticalStrip_iff]
  constructor
  · intro ⟨h1, h2⟩ i
    have a := (h1 i).1; have b := (h2 i).2; rw [rowLen_inf] at a b; omega
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> rw [rowLen_inf]
    · have := (h i).1; have := lam.rowLen_anti i (i + 1) (Nat.le_succ i); omega
    · have := (h i).2; omega

theorem isCompatiblePair_iff_sup {lam rho : YoungDiagram} :
    IsCompatiblePair lam rho ↔
      (lam ⊔ rho).IsVerticalStrip lam ∧ (lam ⊔ rho).InterlacedBy rho := by
  rw [isCompatiblePair_iff_rowLen, isVerticalStrip_iff, interlacedBy_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [rowLen_sup]; have := (h i).2; omega
    · rw [rowLen_sup, rowLen_sup]; have := (h i).1
      have := rho.rowLen_anti i (i + 1) (Nat.le_succ i); omega
  · intro ⟨h1, h2⟩ i
    have a := (h1 i).2; have b := (h2 i).1; rw [rowLen_sup] at a b; omega

theorem isCompatiblePair_self (lam : YoungDiagram) : IsCompatiblePair lam lam :=
  isCompatiblePair_iff_rowLen.mpr fun i =>
    ⟨lam.rowLen_anti i (i + 1) (Nat.le_succ i), Nat.le_succ _⟩

theorem isCompatiblePair_transpose {lam rho : YoungDiagram} (h : IsCompatiblePair lam rho) :
    IsCompatiblePair rho.transpose lam.transpose := by
  rw [isCompatiblePair_def] at h ⊢
  rw [← transpose_inf, inf_comm]
  exact ⟨isVerticalStrip_iff_interlacedBy_transpose.mp h.2,
    isVerticalStrip_iff_interlacedBy_transpose.mpr (by simpa [transpose_transpose] using h.1)⟩

theorem isCompatiblePair_transpose_iff {lam rho : YoungDiagram} :
    IsCompatiblePair rho.transpose lam.transpose ↔ IsCompatiblePair lam rho :=
  ⟨fun h => by simpa [transpose_transpose] using isCompatiblePair_transpose h,
    isCompatiblePair_transpose⟩

theorem isCompatiblePair_of_down {lam rho mu : YoungDiagram}
    (h1 : lam.InterlacedBy mu) (h2 : rho.IsVerticalStrip mu) : IsCompatiblePair lam rho := by
  rw [isCompatiblePair_iff_rowLen]; intro i
  have := h1.rowLen_succ_le i; have := h1.rowLen_le i
  have := h2.rowLen_le i; have := h2.rowLen_le_succ i; omega

theorem isCompatiblePair_of_up {lam rho nu : YoungDiagram}
    (h1 : nu.IsVerticalStrip lam) (h2 : nu.InterlacedBy rho) : IsCompatiblePair lam rho := by
  rw [isCompatiblePair_iff_rowLen]; intro i
  have := h1.rowLen_le (i + 1); have := h1.rowLen_le_succ i
  have := h2.rowLen_succ_le i; have := h2.rowLen_le i; omega

instance instDecidableIsCompatiblePair (lam rho : YoungDiagram) :
    Decidable (IsCompatiblePair lam rho) := by
  refine decidable_of_iff
    (∀ i < max (lam.colLen 0) (rho.colLen 0) + 1,
      lam.rowLen (i + 1) ≤ rho.rowLen i ∧ rho.rowLen i ≤ lam.rowLen i + 1) ?_
  rw [isCompatiblePair_iff_rowLen]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : i < max (lam.colLen 0) (rho.colLen 0) + 1
  · exact h i hi
  · have h1 : lam.rowLen (i + 1) = 0 := rowLen_eq_zero_of_colLen_le (by omega)
    have h2 : rho.rowLen i = 0 := rowLen_eq_zero_of_colLen_le (by omega)
    omega

/-! ### 2. Removable Inner Corners and Addable Outer Corners -/

/-- A cell `c` is a removable inner corner with respect to `(lam, rho)` if `c` is an inner corner
of `lam ⊓ rho` such that erasing `c` leaves a horizontal strip in `lam` and a vertical strip in
`rho`. -/
def IsRemovableCorner (lam rho : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  (lam ⊓ rho).IsCorner c ∧
    lam.InterlacedBy ((lam ⊓ rho).erase c) ∧
    rho.IsVerticalStrip ((lam ⊓ rho).erase c)

theorem isRemovableCorner_iff {lam rho : YoungDiagram} {c : ℕ × ℕ} :
    IsRemovableCorner lam rho c ↔
      (lam ⊓ rho).IsCorner c ∧
        lam.InterlacedBy ((lam ⊓ rho).erase c) ∧
        rho.IsVerticalStrip ((lam ⊓ rho).erase c) := by
  exact Iff.rfl

theorem IsRemovableCorner.isCorner {lam rho : YoungDiagram} {c : ℕ × ℕ}
    (h : IsRemovableCorner lam rho c) : (lam ⊓ rho).IsCorner c := h.1

theorem IsRemovableCorner.isCompatiblePair {lam rho : YoungDiagram} {c : ℕ × ℕ}
    (h : IsRemovableCorner lam rho c) : IsCompatiblePair lam rho :=
  isCompatiblePair_of_down h.2.1 h.2.2

theorem isRemovableCorner_iff_mem_notMem {lam rho : YoungDiagram} {c : ℕ × ℕ} :
    IsRemovableCorner lam rho c ↔
      IsCompatiblePair lam rho ∧ (lam ⊓ rho).IsCorner c ∧
        (c.1 + 1, c.2) ∉ lam ∧ (c.1, c.2 + 1) ∉ rho := by
  constructor
  · intro h
    refine ⟨h.isCompatiblePair, h.1, fun hm => ?_, fun hm => ?_⟩
    · exact notMem_erase ((interlacedBy_iff_mem.mp h.2.1).2 c hm)
    · exact notMem_erase ((isVerticalStrip_iff_mem.mp h.2.2).2 c hm)
  · rintro ⟨hcompat, hcor, hlam, hrho⟩
    refine ⟨hcor, interlacedBy_iff_mem.mpr ⟨(erase_le _ _).trans inf_le_left, fun d hd => ?_⟩,
      isVerticalStrip_iff_mem.mpr ⟨(erase_le _ _).trans inf_le_right, fun d hd => ?_⟩⟩
    · exact hcor.mem_erase_iff.mpr
        ⟨(interlacedBy_iff_mem.mp hcompat.1).2 d hd, fun heq => hlam (heq ▸ hd)⟩
    · exact hcor.mem_erase_iff.mpr
        ⟨(isVerticalStrip_iff_mem.mp hcompat.2).2 d hd, fun heq => hrho (heq ▸ hd)⟩

theorem isRemovableCorner_iff_rowLen {lam rho : YoungDiagram} {c : ℕ × ℕ} :
    IsRemovableCorner lam rho c ↔
      IsCompatiblePair lam rho ∧
        rho.rowLen c.1 = c.2 + 1 ∧ c.2 + 1 ≤ lam.rowLen c.1 ∧ lam.rowLen (c.1 + 1) ≤ c.2 := by
  rcases c with ⟨r, k⟩
  rw [isRemovableCorner_iff_mem_notMem, isCorner_def]
  simp only [mem_inf]
  simp only [mem_iff_lt_rowLen, not_and_or, not_lt]
  constructor
  · rintro ⟨hc, ⟨⟨h1, h2⟩, _, _⟩, hlam, hrho⟩; exact ⟨hc, by omega, by omega, hlam⟩
  · rintro ⟨hc, h1, h2, h3⟩
    exact ⟨hc, ⟨⟨by omega, by omega⟩, Or.inr (by omega), Or.inl h3⟩, h3, by omega⟩

instance instDecidableIsRemovableCorner (lam rho : YoungDiagram) (c : ℕ × ℕ) :
    Decidable (IsRemovableCorner lam rho c) :=
  decidable_of_iff' _ isRemovableCorner_iff_rowLen

theorem isRemovableCorner_transpose {lam rho : YoungDiagram} {c : ℕ × ℕ} :
    IsRemovableCorner rho.transpose lam.transpose c ↔ IsRemovableCorner lam rho c.swap := by
  rw [isRemovableCorner_iff, isRemovableCorner_iff, ← transpose_inf, inf_comm,
    isCorner_transpose, erase_transpose,
    isVerticalStrip_iff_interlacedBy_transpose (μ := lam.transpose),
    transpose_transpose, transpose_transpose,
    ← isVerticalStrip_iff_interlacedBy_transpose]
  tauto

/-- A cell `c` is an addable outer corner with respect to `(lam, rho)` if `c` is an addable cell
of `lam ⊔ rho` such that adding `c` yields a vertical strip over `lam` and a horizontal strip
over `rho`. -/
def IsAddableCorner (lam rho : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  (lam ⊔ rho).IsAddable c ∧
    ((lam ⊔ rho).addCell c).IsVerticalStrip lam ∧
    ((lam ⊔ rho).addCell c).InterlacedBy rho

theorem isAddableCorner_iff {lam rho : YoungDiagram} {c : ℕ × ℕ} :
    IsAddableCorner lam rho c ↔
      (lam ⊔ rho).IsAddable c ∧
        ((lam ⊔ rho).addCell c).IsVerticalStrip lam ∧
        ((lam ⊔ rho).addCell c).InterlacedBy rho := by
  exact Iff.rfl

theorem IsAddableCorner.isAddable {lam rho : YoungDiagram} {c : ℕ × ℕ}
    (h : IsAddableCorner lam rho c) : (lam ⊔ rho).IsAddable c := h.1

theorem IsAddableCorner.isCompatiblePair {lam rho : YoungDiagram} {c : ℕ × ℕ}
    (h : IsAddableCorner lam rho c) : IsCompatiblePair lam rho :=
  isCompatiblePair_of_up h.2.1 h.2.2

theorem isAddableCorner_iff_rowLen {lam rho : YoungDiagram} {c : ℕ × ℕ} :
    IsAddableCorner lam rho c ↔
      IsCompatiblePair lam rho ∧
        c.2 = lam.rowLen c.1 ∧ rho.rowLen c.1 ≤ lam.rowLen c.1 ∧
          ∀ r', c.1 = r' + 1 → c.2 < rho.rowLen r' := by
  constructor
  · intro h
    have hcompat := h.isCompatiblePair
    have hadd := isAddable_iff_rowLen.mp h.1
    have hvs := h.2.1.rowLen_le_succ c.1
    rw [h.1.rowLen_addCell, ite_eq_left_iff.mpr (fun hn => absurd rfl hn), rowLen_sup] at hvs
    have hrho_le : rho.rowLen c.1 ≤ lam.rowLen c.1 := by omega
    have hc2 : c.2 = lam.rowLen c.1 := by have := hadd.1; rw [rowLen_sup] at this; omega
    refine ⟨hcompat, hc2, hrho_le, fun r' hr' => ?_⟩
    have hint := h.2.2.rowLen_succ_le r'
    rw [h.1.rowLen_addCell, ite_eq_left_iff.mpr (fun hn => absurd hr' hn), ← hr', rowLen_sup]
      at hint
    omega
  · rintro ⟨hcompat, hc2, hrho_le, hprev⟩
    have hsup := isCompatiblePair_iff_sup.mp hcompat
    have hadd : (lam ⊔ rho).IsAddable c := by
      rw [isAddable_iff_rowLen]
      refine ⟨by rw [rowLen_sup]; omega, fun r' hr' => ?_⟩
      rw [rowLen_sup]; exact lt_of_lt_of_le (hprev r' hr') (le_max_right _ _)
    refine ⟨hadd, isVerticalStrip_iff.mpr fun i => ?_, interlacedBy_iff.mpr fun i => ?_⟩
    · rw [hadd.rowLen_addCell]
      have hi := (isVerticalStrip_iff.mp hsup.1) i
      split_ifs with heq
      · subst heq; rw [rowLen_sup]; omega
      · exact hi
    · rw [hadd.rowLen_addCell, hadd.rowLen_addCell]
      have hi := (interlacedBy_iff.mp hsup.2) i
      split_ifs with h1 h2 h2
      · omega
      · have := hprev i h1; rw [← h1, rowLen_sup]; omega
      · omega
      · exact hi

theorem isAddableCorner_iff_isAddable {lam rho : YoungDiagram} {c : ℕ × ℕ} :
    IsAddableCorner lam rho c ↔
      IsCompatiblePair lam rho ∧ (lam ⊔ rho).IsAddable c ∧
        (c.1 = 0 ∨ (c.1 - 1, c.2) ∈ rho) ∧ (c.2 = 0 ∨ (c.1, c.2 - 1) ∈ lam) := by
  rw [isAddableCorner_iff_rowLen]
  constructor
  · rintro ⟨hc, hc2, hrl, hp⟩
    have hadd : (lam ⊔ rho).IsAddable c := isAddable_iff_rowLen.mpr
      ⟨by rw [rowLen_sup]; omega, fun r' hr' => by
        rw [rowLen_sup]; exact lt_of_lt_of_le (hp r' hr') (le_max_right _ _)⟩
    refine ⟨hc, hadd, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos c.1 with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (mem_iff_lt_rowLen.mpr (hp (c.1 - 1) (by omega)))
    · rcases Nat.eq_zero_or_pos c.2 with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (mem_iff_lt_rowLen.mpr (by omega))
  · rintro ⟨hc, hadd, h1, h2⟩
    have hs := hadd.snd_eq_rowLen; rw [rowLen_sup] at hs
    have hrl : rho.rowLen c.1 ≤ lam.rowLen c.1 := by
      rcases h2 with h0 | hm
      · omega
      · rw [mem_iff_lt_rowLen] at hm; have := (isCompatiblePair_iff_rowLen.mp hc c.1).2; omega
    refine ⟨hc, by omega, hrl, fun r' hr' => ?_⟩
    rcases h1 with h0 | hm
    · omega
    · rw [mem_iff_lt_rowLen] at hm; simpa [hr'] using hm

instance instDecidableIsAddableCorner (lam rho : YoungDiagram) (c : ℕ × ℕ) :
    Decidable (IsAddableCorner lam rho c) := by
  refine decidable_of_iff
    (IsCompatiblePair lam rho ∧ c.2 = lam.rowLen c.1 ∧ rho.rowLen c.1 ≤ lam.rowLen c.1 ∧
      (c.1 = 0 ∨ c.2 < rho.rowLen (c.1 - 1))) ?_
  rw [isAddableCorner_iff_rowLen]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine ⟨fun h r' hr' => ?_, fun h => ?_⟩
  · rcases h with h0 | hlt
    · omega
    · simpa [hr'] using hlt
  · rcases Nat.eq_zero_or_pos c.1 with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (h (c.1 - 1) (by omega))

theorem isAddableCorner_transpose {lam rho : YoungDiagram} {c : ℕ × ℕ} :
    IsAddableCorner rho.transpose lam.transpose c ↔ IsAddableCorner lam rho c.swap := by
  rw [isAddableCorner_iff, isAddableCorner_iff, ← transpose_sup, sup_comm,
    isAddable_transpose, addCell_transpose,
    isVerticalStrip_iff_interlacedBy_transpose (μ := ((lam ⊔ rho).addCell c.swap).transpose),
    transpose_transpose, transpose_transpose,
    ← isVerticalStrip_iff_interlacedBy_transpose]
  tauto

/-- The finite set of removable inner corners of `(lam, rho)`. -/
def removableCorners (lam rho : YoungDiagram) : Finset (ℕ × ℕ) :=
  (lam ⊓ rho).corners.filter (IsRemovableCorner lam rho)

@[simp]
theorem mem_removableCorners {lam rho : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ removableCorners lam rho ↔ IsRemovableCorner lam rho c := by
  simp only [removableCorners, Finset.mem_filter, mem_corners, and_iff_right_iff_imp]
  exact IsRemovableCorner.isCorner

theorem removableCorners_subset_corners (lam rho : YoungDiagram) :
    removableCorners lam rho ⊆ (lam ⊓ rho).corners := Finset.filter_subset _ _

theorem removableCorners_subset_cells (lam rho : YoungDiagram) :
    removableCorners lam rho ⊆ (lam ⊓ rho).cells :=
  (removableCorners_subset_corners lam rho).trans (corners_subset_cells _)

theorem removableCorners_eq_empty_of_not_compatible {lam rho : YoungDiagram}
    (h : ¬ IsCompatiblePair lam rho) : removableCorners lam rho = ∅ := by
  ext c; simp only [mem_removableCorners, Finset.notMem_empty, iff_false]
  exact fun hc => h hc.isCompatiblePair

theorem removableCorners_transpose (lam rho : YoungDiagram) :
    removableCorners rho.transpose lam.transpose = (removableCorners lam rho).image Prod.swap := by
  ext c; simp only [mem_removableCorners, Finset.mem_image]
  exact ⟨fun h => ⟨c.swap, isRemovableCorner_transpose.mp h, Prod.swap_swap c⟩,
    fun ⟨_, hd, heq⟩ => heq ▸ isRemovableCorner_transpose.mpr (by simpa using hd)⟩

/-- The finite set of addable outer corners of `(lam, rho)`. -/
def addableCorners (lam rho : YoungDiagram) : Finset (ℕ × ℕ) :=
  (lam ⊔ rho).addables.filter (IsAddableCorner lam rho)

@[simp]
theorem mem_addableCorners {lam rho : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ addableCorners lam rho ↔ IsAddableCorner lam rho c := by
  simp only [addableCorners, Finset.mem_filter, mem_addables, and_iff_right_iff_imp]
  exact IsAddableCorner.isAddable

theorem addableCorners_subset_addables (lam rho : YoungDiagram) :
    addableCorners lam rho ⊆ (lam ⊔ rho).addables := Finset.filter_subset _ _

theorem addableCorners_disjoint_sup (lam rho : YoungDiagram) :
    Disjoint (addableCorners lam rho) (lam ⊔ rho).cells :=
  Finset.disjoint_left.mpr fun c hc hm =>
    (mem_addableCorners.mp hc).isAddable.notMem ((mem_cells c).mp hm)

theorem addableCorners_eq_empty_of_not_compatible {lam rho : YoungDiagram}
    (h : ¬ IsCompatiblePair lam rho) : addableCorners lam rho = ∅ := by
  ext c; simp only [mem_addableCorners, Finset.notMem_empty, iff_false]
  exact fun hc => h hc.isCompatiblePair

theorem addableCorners_transpose (lam rho : YoungDiagram) :
    addableCorners rho.transpose lam.transpose = (addableCorners lam rho).image Prod.swap := by
  ext c; simp only [mem_addableCorners, Finset.mem_image]
  exact ⟨fun h => ⟨c.swap, isAddableCorner_transpose.mp h, Prod.swap_swap c⟩,
    fun ⟨_, hd, heq⟩ => heq ▸ isAddableCorner_transpose.mpr (by simpa using hd)⟩

/-- The number `d` of removable inner corners of `(lam, rho)`. -/
def remCount (lam rho : YoungDiagram) : ℕ :=
  (removableCorners lam rho).card

theorem remCount_def (lam rho : YoungDiagram) :
    remCount lam rho = (removableCorners lam rho).card := by
  rfl

theorem remCount_transpose (lam rho : YoungDiagram) :
    remCount rho.transpose lam.transpose = remCount lam rho := by
  rw [remCount_def, remCount_def, removableCorners_transpose,
    Finset.card_image_of_injective _ Prod.swap_injective]

/-! ### 3. Corner Count Identity, Enumerations, and Interlacing -/

private def cornerState (lam rho : YoungDiagram) (m : ℕ) : Bool :=
  if m % 2 = 0 then decide (m / 2 ≠ 0 ∧ lam.rowLen (m / 2) = rho.rowLen (m / 2 - 1))
  else decide (rho.rowLen (m / 2) ≤ lam.rowLen (m / 2))

private theorem cornerState_zero (lam rho : YoungDiagram) : cornerState lam rho 0 = false := by
  simp [cornerState]

private theorem cornerState_even (lam rho : YoungDiagram) (r : ℕ) :
    cornerState lam rho (2 * r) = decide (r ≠ 0 ∧ lam.rowLen r = rho.rowLen (r - 1)) := by
  simp [cornerState]

private theorem cornerState_odd (lam rho : YoungDiagram) (r : ℕ) :
    cornerState lam rho (2 * r + 1) = decide (rho.rowLen r ≤ lam.rowLen r) := by
  have h2 : (2 * r + 1) / 2 = r := by omega
  simp [cornerState, h2]

private def boolUpSet (B : ℕ → Bool) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun m => B m = false ∧ B (m + 1) = true

private def boolDownSet (B : ℕ → Bool) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun m => B m = true ∧ B (m + 1) = false

private theorem card_boolUpSet_eq (B : ℕ → Bool) (h0 : B 0 = false) (k : ℕ) :
    (boolUpSet B k).card = (boolDownSet B k).card + if B k then 1 else 0 := by
  induction k with
  | zero => simp [boolUpSet, boolDownSet, h0]
  | succ k ih =>
    have hnk : k ∉ (Finset.range k).filter (fun m => B m = false ∧ B (m + 1) = true) := by simp
    have hnk' : k ∉ (Finset.range k).filter (fun m => B m = true ∧ B (m + 1) = false) := by simp
    simp only [boolUpSet, boolDownSet, Finset.range_add_one, Finset.filter_insert] at ih ⊢
    cases h1 : B k <;> cases h2 : B (k + 1) <;> simp_all

private theorem card_fin_filter_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n => j.1 < k).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : (Finset.univ.filter fun j : Fin n => j.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin n => j.1 < k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [heq, Finset.card_insert_of_notMem (by simp), ih (by omega)]

private theorem boolUpSet_interlacing (B : ℕ → Bool) (h0 : B 0 = false) {M d : ℕ}
    (hd : (boolDownSet B M).card = d) (hu : (boolUpSet B M).card = d + 1) (i : Fin d) :
    (boolUpSet B M).orderEmbOfFin hu i.castSucc < (boolDownSet B M).orderEmbOfFin hd i ∧
      (boolDownSet B M).orderEmbOfFin hd i < (boolUpSet B M).orderEmbOfFin hu i.succ := by
  set u := (boolUpSet B M).orderEmbOfFin hu
  set v := (boolDownSet B M).orderEmbOfFin hd
  set k := v i
  have hkM : k ∈ boolDownSet B M := Finset.orderEmbOfFin_mem _ hd i
  have hk_lt : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hkM).1
  have hBk : B k = true := (Finset.mem_filter.mp hkM).2.1
  have hdn_eq : boolDownSet B k = (Finset.univ.filter fun j : Fin d => j.1 < i.1).image v := by
    ext m; simp only [boolDownSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hmk, hBm⟩
      have hmM : m ∈ Set.range v := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hmk hk_lt), hBm⟩
      rcases hmM with ⟨j, rfl⟩
      exact ⟨j, v.lt_iff_lt.mp hmk, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨v.lt_iff_lt.mpr hj, (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hd j)).2⟩
  have hup_eq : boolUpSet B k = (Finset.univ.filter fun j : Fin (d + 1) => u j < k).image u := by
    ext m; simp only [boolUpSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hmk, hBm⟩
      have hmM : m ∈ Set.range u := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hmk hk_lt), hBm⟩
      rcases hmM with ⟨j, rfl⟩
      exact ⟨j, hmk, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hu j)).2⟩
  have hfc : (Finset.univ.filter fun j : Fin (d + 1) => u j < k).card = i.1 + 1 := by
    have h1 := card_boolUpSet_eq B h0 k
    rw [hBk, hdn_eq, Finset.card_image_of_injective _ v.injective,
      card_fin_filter_lt i.1 (Nat.le_of_lt i.2), hup_eq,
      Finset.card_image_of_injective _ u.injective] at h1
    simpa using h1
  constructor
  · by_contra hge; push Not at hge
    have hsub : (Finset.univ.filter fun j : Fin (d + 1) => u j < k) ⊆
        Finset.univ.filter fun j : Fin (d + 1) => j.1 < i.1 := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact u.lt_iff_lt.mp (lt_of_lt_of_le hj hge)
    have hle := Finset.card_le_card hsub
    rw [hfc, card_fin_filter_lt i.1 (by omega)] at hle; omega
  · have hle_k : k ≤ u i.succ := by
      by_contra hlt; push Not at hlt
      have hsub : (Finset.univ.filter fun j : Fin (d + 1) => j.1 < i.1 + 2) ⊆
          Finset.univ.filter fun j : Fin (d + 1) => u j < k := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_le_of_lt (u.monotone (show j ≤ i.succ by change j.1 ≤ i.1 + 1; omega)) hlt
      have hle := Finset.card_le_card hsub
      rw [hfc, card_fin_filter_lt (i.1 + 2) (by omega)] at hle; omega
    have hne : k ≠ u i.succ := fun heq => by
      have hBu := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hu i.succ)).2.1
      rw [← heq, hBk] at hBu; cases hBu
    exact lt_of_le_of_ne hle_k hne

private def remRows (lam rho : YoungDiagram) : Finset ℕ := (removableCorners lam rho).image Prod.fst
private def addRows (lam rho : YoungDiagram) : Finset ℕ := (addableCorners lam rho).image Prod.fst

private theorem mem_remRows {lam rho : YoungDiagram} {r : ℕ} :
    r ∈ remRows lam rho ↔
      IsCompatiblePair lam rho ∧ lam.rowLen (r + 1) < rho.rowLen r ∧
        rho.rowLen r ≤ lam.rowLen r := by
  simp only [remRows, Finset.mem_image, mem_removableCorners, isRemovableCorner_iff_rowLen]
  constructor
  · rintro ⟨⟨r', k⟩, ⟨hc, h1, h2, h3⟩, rfl⟩
    dsimp only at h1 h2 h3 ⊢
    exact ⟨hc, by omega, by omega⟩
  · rintro ⟨hc, h1, h2⟩
    refine ⟨(r, rho.rowLen r - 1), ⟨hc, ?_, ?_, ?_⟩, rfl⟩ <;> dsimp only <;> omega

private theorem mem_addRows {lam rho : YoungDiagram} {r : ℕ} :
    r ∈ addRows lam rho ↔
      IsCompatiblePair lam rho ∧ rho.rowLen r ≤ lam.rowLen r ∧
        (r = 0 ∨ lam.rowLen r < rho.rowLen (r - 1)) := by
  simp only [addRows, Finset.mem_image, mem_addableCorners, isAddableCorner_iff_rowLen]
  constructor
  · rintro ⟨⟨r', k⟩, ⟨hc, h1, h2, h3⟩, rfl⟩
    refine ⟨hc, h2, ?_⟩
    rcases Nat.eq_zero_or_pos r' with h0 | hp
    · exact Or.inl h0
    · exact Or.inr (h1 ▸ h3 (r' - 1) (by omega))
  · rintro ⟨hc, h1, h2⟩
    refine ⟨(r, lam.rowLen r), ⟨hc, rfl, h1, fun r' hr' => ?_⟩, rfl⟩
    dsimp only at hr' ⊢
    rcases h2 with h0 | hlt
    · omega
    · have hsub : r - 1 = r' := by omega
      rwa [hsub] at hlt

private theorem card_remRows (lam rho : YoungDiagram) : (remRows lam rho).card = remCount lam rho :=
  (Finset.card_image_iff.mpr fun _ hc _ hd h =>
    (mem_removableCorners.mp hc).isCorner.eq_of_fst_eq (mem_removableCorners.mp hd).isCorner h)

private theorem card_addRows_eq_card_addableCorners (lam rho : YoungDiagram) :
    (addRows lam rho).card = (addableCorners lam rho).card :=
  Finset.card_image_iff.mpr fun _ hc _ hd h =>
    (mem_addableCorners.mp hc).isAddable.eq_of_fst_eq (mem_addableCorners.mp hd).isAddable h

private def cornerBound (lam rho : YoungDiagram) : ℕ := max (lam.colLen 0) (rho.colLen 0) + 1

private theorem cornerState_bound (lam rho : YoungDiagram) :
    cornerState lam rho (2 * cornerBound lam rho) = true := by
  rw [cornerState_even, decide_eq_true_iff]
  have h1 : lam.rowLen (cornerBound lam rho) = 0 :=
    rowLen_eq_zero_of_colLen_le (by simp [cornerBound]; omega)
  have h2 : rho.rowLen (cornerBound lam rho - 1) = 0 :=
    rowLen_eq_zero_of_colLen_le (by simp [cornerBound])
  exact ⟨by simp [cornerBound], by omega⟩

private theorem boolUpSet_eq_image_addRows {lam rho : YoungDiagram}
    (hcompat : IsCompatiblePair lam rho) :
    boolUpSet (cornerState lam rho) (2 * cornerBound lam rho) =
      (addRows lam rho).image (2 * ·) := by
  ext m
  simp only [boolUpSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image, mem_addRows]
  constructor
  · rintro ⟨_, h0, h1⟩
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · rw [cornerState_even, decide_eq_false_iff_not] at h0
      rw [cornerState_odd, decide_eq_true_iff] at h1
      refine ⟨r, ⟨hcompat, h1, ?_⟩, rfl⟩
      rcases Nat.eq_zero_or_pos r with rfl | hp
      · exact Or.inl rfl
      · right; have hle := (isCompatiblePair_iff_rowLen.mp hcompat (r - 1)).1
        rw [Nat.sub_add_cancel hp] at hle
        have hne : lam.rowLen r ≠ rho.rowLen (r - 1) := fun he => h0 ⟨by omega, he⟩
        omega
    · exfalso; rw [cornerState_odd, decide_eq_false_iff_not] at h0
      have hev : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [hev, cornerState_even, decide_eq_true_iff, Nat.add_sub_cancel] at h1
      have := lam.rowLen_anti r (r + 1) (Nat.le_succ r); omega
  · rintro ⟨r, ⟨_, hle, hor⟩, rfl⟩
    have hr_lt : r < cornerBound lam rho := by
      by_contra hge; push Not at hge
      rcases hor with rfl | hlt
      · simp [cornerBound] at hge
      · have : rho.rowLen (r - 1) = 0 :=
          rowLen_eq_zero_of_colLen_le (by simp [cornerBound] at hge; omega)
        omega
    refine ⟨by omega, ?_, by rw [cornerState_odd, decide_eq_true_iff]; exact hle⟩
    rw [cornerState_even, decide_eq_false_iff_not]
    rintro ⟨hne, heq⟩
    rcases hor with rfl | hlt
    · exact hne rfl
    · omega

private theorem boolDownSet_eq_image_remRows {lam rho : YoungDiagram}
    (hcompat : IsCompatiblePair lam rho) :
    boolDownSet (cornerState lam rho) (2 * cornerBound lam rho) =
      (remRows lam rho).image (fun r => 2 * r + 1) := by
  ext m
  simp only [boolDownSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image, mem_remRows]
  constructor
  · rintro ⟨_, h0, h1⟩
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · exfalso; rw [cornerState_even, decide_eq_true_iff] at h0
      rw [cornerState_odd, decide_eq_false_iff_not] at h1
      have := rho.rowLen_anti (r - 1) r (Nat.sub_le r 1); omega
    · rw [cornerState_odd, decide_eq_true_iff] at h0
      have hev : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [hev, cornerState_even, decide_eq_false_iff_not, Nat.add_sub_cancel] at h1
      have hle := (isCompatiblePair_iff_rowLen.mp hcompat r).1
      have hne : lam.rowLen (r + 1) ≠ rho.rowLen r := fun he => h1 ⟨Nat.succ_ne_zero r, he⟩
      exact ⟨r, ⟨hcompat, by omega, h0⟩, rfl⟩
  · rintro ⟨r, ⟨_, hlt, hle⟩, rfl⟩
    have hr_lt : r < cornerBound lam rho := by
      by_contra hge; push Not at hge
      have : rho.rowLen r = 0 := rowLen_eq_zero_of_colLen_le (by simp [cornerBound] at hge; omega)
      omega
    have hev : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
    refine ⟨by omega, by rw [cornerState_odd, decide_eq_true_iff]; exact hle, ?_⟩
    rw [hev, cornerState_even, decide_eq_false_iff_not, Nat.add_sub_cancel]
    rintro ⟨_, heq⟩; omega

/-- For a compatible pair `(lam, rho)`, there is one more addable outer corner than removable
inner corner. -/
theorem card_addableCorners {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho) :
    (addableCorners lam rho).card = remCount lam rho + 1 := by
  rw [← card_addRows_eq_card_addableCorners, ← card_remRows]
  have hcnt := card_boolUpSet_eq (cornerState lam rho) (cornerState_zero lam rho)
    (2 * cornerBound lam rho)
  rw [cornerState_bound, boolUpSet_eq_image_addRows hcompat, boolDownSet_eq_image_remRows hcompat,
    Finset.card_image_of_injective _ (fun _ _ h => by omega),
    Finset.card_image_of_injective _ (fun _ _ h => by omega)] at hcnt
  simpa using hcnt

/-- The `i`-th removable inner corner of `(lam, rho)`, ordered by strictly increasing row. -/
def remCorner (lam rho : YoungDiagram) (i : Fin (remCount lam rho)) : ℕ × ℕ :=
  let r := (remRows lam rho).orderEmbOfFin (card_remRows lam rho) i
  (r, rho.rowLen r - 1)

/-- The `j`-th addable outer corner of `(lam, rho)`, ordered by strictly increasing row. -/
def addCorner (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho + 1)) : ℕ × ℕ :=
  let r := (addRows lam rho).orderEmbOfFin
    ((card_addRows_eq_card_addableCorners lam rho).trans (card_addableCorners hcompat)) j
  (r, lam.rowLen r)

theorem remCorner_mem (lam rho : YoungDiagram) (i : Fin (remCount lam rho)) :
    remCorner lam rho i ∈ removableCorners lam rho := by
  rcases mem_remRows.mp (Finset.orderEmbOfFin_mem (remRows lam rho) (card_remRows lam rho) i)
    with ⟨hc, h1, h2⟩
  rw [mem_removableCorners, isRemovableCorner_iff_rowLen]
  refine ⟨hc, ?_, ?_, ?_⟩ <;> dsimp only [remCorner] <;> omega

theorem remCorner_isRemovableCorner (lam rho : YoungDiagram) (i : Fin (remCount lam rho)) :
    IsRemovableCorner lam rho (remCorner lam rho i) :=
  mem_removableCorners.mp (remCorner_mem lam rho i)

theorem remCorner_snd_add_one (lam rho : YoungDiagram) (i : Fin (remCount lam rho)) :
    (remCorner lam rho i).2 + 1 = rho.rowLen (remCorner lam rho i).1 :=
  (isRemovableCorner_iff_rowLen.mp (remCorner_isRemovableCorner lam rho i)).2.1.symm

theorem remCorner_fst_strictMono (lam rho : YoungDiagram) :
    StrictMono (fun i => (remCorner lam rho i).1) :=
  ((remRows lam rho).orderEmbOfFin (card_remRows lam rho)).strictMono

theorem remCorner_snd_strictAnti (lam rho : YoungDiagram) :
    StrictAnti (fun i => (remCorner lam rho i).2) := by
  intro i j hij
  have h1 := isRemovableCorner_iff_rowLen.mp (remCorner_isRemovableCorner lam rho i)
  have h2 := isRemovableCorner_iff_rowLen.mp (remCorner_isRemovableCorner lam rho j)
  have hfst : (remCorner lam rho i).1 + 1 ≤ (remCorner lam rho j).1 :=
    remCorner_fst_strictMono lam rho hij
  have := lam.rowLen_anti _ _ hfst
  dsimp only; omega

theorem remCorner_injective (lam rho : YoungDiagram) : Function.Injective (remCorner lam rho) :=
  fun _ _ h => (remCorner_fst_strictMono lam rho).injective (congrArg Prod.fst h)

theorem image_remCorner (lam rho : YoungDiagram) :
    Finset.univ.image (remCorner lam rho) = removableCorners lam rho :=
  Finset.eq_of_subset_of_card_le (fun _ hc => by
      rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩; exact remCorner_mem lam rho i)
    (by rw [Finset.card_image_of_injective _ (remCorner_injective lam rho), Finset.card_univ,
      Fintype.card_fin, remCount_def])

theorem range_remCorner (lam rho : YoungDiagram) :
    Set.range (remCorner lam rho) = (removableCorners lam rho : Set (ℕ × ℕ)) := by
  rw [← image_remCorner, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem addCorner_mem (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho + 1)) :
    addCorner lam rho hcompat j ∈ addableCorners lam rho := by
  rcases mem_addRows.mp (Finset.orderEmbOfFin_mem (addRows lam rho) _ j) with ⟨_, hle, hor⟩
  rw [mem_addableCorners, isAddableCorner_iff_rowLen]
  refine ⟨hcompat, rfl, hle, fun r' hr' => ?_⟩
  dsimp only [addCorner] at hr' ⊢
  rcases hor with h0 | hlt
  · omega
  · rw [hr'] at hlt ⊢; simpa using hlt

theorem addCorner_isAddableCorner (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho + 1)) :
    IsAddableCorner lam rho (addCorner lam rho hcompat j) :=
  mem_addableCorners.mp (addCorner_mem lam rho hcompat j)

theorem addCorner_snd_eq_rowLen (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho + 1)) :
    (addCorner lam rho hcompat j).2 = lam.rowLen (addCorner lam rho hcompat j).1 := by
  rfl

theorem addCorner_fst_strictMono (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) :
    StrictMono (fun j => (addCorner lam rho hcompat j).1) :=
  ((addRows lam rho).orderEmbOfFin _).strictMono

theorem addCorner_snd_strictAnti (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) :
    StrictAnti (fun j => (addCorner lam rho hcompat j).2) := by
  intro i j hij
  have h1 := isAddableCorner_iff_rowLen.mp (addCorner_isAddableCorner lam rho hcompat i)
  have h2 := isAddableCorner_iff_rowLen.mp (addCorner_isAddableCorner lam rho hcompat j)
  have hfst : (addCorner lam rho hcompat i).1 < (addCorner lam rho hcompat j).1 :=
    addCorner_fst_strictMono lam rho hcompat hij
  have hprev := h2.2.2.2 ((addCorner lam rho hcompat j).1 - 1) (by omega)
  have hanti := rho.rowLen_anti (addCorner lam rho hcompat i).1
    ((addCorner lam rho hcompat j).1 - 1) (by omega)
  dsimp only; omega

theorem addCorner_injective (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) :
    Function.Injective (addCorner lam rho hcompat) :=
  fun _ _ h => (addCorner_fst_strictMono lam rho hcompat).injective (congrArg Prod.fst h)

theorem image_addCorner (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) :
    Finset.univ.image (addCorner lam rho hcompat) = addableCorners lam rho :=
  Finset.eq_of_subset_of_card_le (fun _ hc => by
      rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩; exact addCorner_mem lam rho hcompat j)
    (by
      rw [Finset.card_image_of_injective _ (addCorner_injective lam rho hcompat), Finset.card_univ,
        Fintype.card_fin, card_addableCorners hcompat])

theorem range_addCorner (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) :
    Set.range (addCorner lam rho hcompat) = (addableCorners lam rho : Set (ℕ × ℕ)) := by
  rw [← image_addCorner lam rho hcompat, Finset.coe_image, Finset.coe_univ, Set.image_univ]

private theorem interlacing_rows_aux (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (i : Fin (remCount lam rho)) :
    (addCorner lam rho hcompat i.castSucc).1 ≤ (remCorner lam rho i).1 ∧
      (remCorner lam rho i).1 < (addCorner lam rho hcompat i.succ).1 := by
  have hup := boolUpSet_eq_image_addRows hcompat
  have hdn := boolDownSet_eq_image_remRows hcompat
  have hd : (boolDownSet (cornerState lam rho) (2 * cornerBound lam rho)).card =
      remCount lam rho := by
    rw [hdn, Finset.card_image_of_injective _ (fun _ _ h => by omega), card_remRows]
  have hu : (boolUpSet (cornerState lam rho) (2 * cornerBound lam rho)).card =
      remCount lam rho + 1 := by
    rw [hup, Finset.card_image_of_injective _ (fun _ _ h => by omega),
      card_addRows_eq_card_addableCorners, card_addableCorners hcompat]
  have hf_up : (fun j => 2 * (addCorner lam rho hcompat j).1) =
      (boolUpSet (cornerState lam rho) (2 * cornerBound lam rho)).orderEmbOfFin hu :=
    Finset.orderEmbOfFin_unique hu
      (fun j => hup.symm ▸ Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem Prod.fst (addCorner_mem lam rho hcompat j)))
      (fun _ _ hab => by
        have := addCorner_fst_strictMono lam rho hcompat hab; dsimp only at *; omega)
  have hf_dn : (fun j => 2 * (remCorner lam rho j).1 + 1) =
      (boolDownSet (cornerState lam rho) (2 * cornerBound lam rho)).orderEmbOfFin hd :=
    Finset.orderEmbOfFin_unique hd
      (fun j => hdn.symm ▸ Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem Prod.fst (remCorner_mem lam rho j)))
      (fun _ _ hab => by have := remCorner_fst_strictMono lam rho hab; dsimp only at *; omega)
  have hint := boolUpSet_interlacing (cornerState lam rho) (cornerState_zero lam rho) hd hu i
  rw [← hf_up, ← hf_dn] at hint
  dsimp only at hint; omega

theorem addCorner_fst_le_remCorner_fst (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (i : Fin (remCount lam rho)) :
    (addCorner lam rho hcompat i.castSucc).1 ≤ (remCorner lam rho i).1 :=
  (interlacing_rows_aux lam rho hcompat i).1

theorem remCorner_fst_lt_addCorner_fst (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (i : Fin (remCount lam rho)) :
    (remCorner lam rho i).1 < (addCorner lam rho hcompat i.succ).1 :=
  (interlacing_rows_aux lam rho hcompat i).2

theorem addCorner_snd_le_remCorner_snd (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (i : Fin (remCount lam rho)) :
    (addCorner lam rho hcompat i.succ).2 ≤ (remCorner lam rho i).2 := by
  have hrem := isRemovableCorner_iff_rowLen.mp (remCorner_isRemovableCorner lam rho i)
  have hfst : (remCorner lam rho i).1 + 1 ≤ (addCorner lam rho hcompat i.succ).1 :=
    remCorner_fst_lt_addCorner_fst lam rho hcompat i
  have := lam.rowLen_anti _ _ hfst
  rw [addCorner_snd_eq_rowLen]; omega

theorem remCorner_snd_lt_addCorner_snd (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (i : Fin (remCount lam rho)) :
    (remCorner lam rho i).2 < (addCorner lam rho hcompat i.castSucc).2 := by
  have hrem := isRemovableCorner_iff_rowLen.mp (remCorner_isRemovableCorner lam rho i)
  have := lam.rowLen_anti _ _ (addCorner_fst_le_remCorner_fst lam rho hcompat i)
  rw [addCorner_snd_eq_rowLen]; omega

/-- Reversal of removable corners under transpose `(lam, rho) ↦ (rho', lam')`. -/
theorem remCorner_transpose (lam rho : YoungDiagram) (i : Fin (remCount lam rho)) :
    remCorner rho.transpose lam.transpose (i.cast (remCount_transpose lam rho).symm) =
      (remCorner lam rho i.rev).swap := by
  have hfst : (fun k : Fin (remCount rho.transpose lam.transpose) =>
      (remCorner lam rho (k.cast (remCount_transpose lam rho)).rev).2) =
      (remRows rho.transpose lam.transpose).orderEmbOfFin
        (card_remRows rho.transpose lam.transpose) :=
    Finset.orderEmbOfFin_unique _
      (fun k => Finset.mem_image_of_mem Prod.fst
        (removableCorners_transpose lam rho ▸ Finset.mem_image_of_mem Prod.swap
          (remCorner_mem lam rho _)))
      (fun a b hab => remCorner_snd_strictAnti lam rho
        (Fin.rev_lt_rev.mpr (show (a.cast _).1 < (b.cast _).1 from hab)))
  have h1 : (remCorner rho.transpose lam.transpose
      (i.cast (remCount_transpose lam rho).symm)).1 = (remCorner lam rho i.rev).2 := by
    have := congrFun hfst (i.cast (remCount_transpose lam rho).symm)
    simpa [remCorner] using this.symm
  have hm2 : IsRemovableCorner rho.transpose lam.transpose (remCorner lam rho i.rev).swap :=
    isRemovableCorner_transpose.mpr (by simpa using remCorner_isRemovableCorner lam rho i.rev)
  exact (remCorner_isRemovableCorner _ _ _).isCorner.eq_of_fst_eq hm2.isCorner h1

/-- Reversal of addable corners under transpose `(lam, rho) ↦ (rho', lam')`. -/
theorem addCorner_transpose (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho + 1)) :
    addCorner rho.transpose lam.transpose (isCompatiblePair_transpose hcompat)
      (j.cast (congrArg (· + 1) (remCount_transpose lam rho).symm)) =
      (addCorner lam rho hcompat j.rev).swap := by
  have hc : remCount rho.transpose lam.transpose + 1 = remCount lam rho + 1 :=
    congrArg (· + 1) (remCount_transpose lam rho)
  have hfst : (fun k : Fin (remCount rho.transpose lam.transpose + 1) =>
      (addCorner lam rho hcompat (k.cast hc).rev).2) =
      (addRows rho.transpose lam.transpose).orderEmbOfFin
        ((card_addRows_eq_card_addableCorners _ _).trans
          (card_addableCorners (isCompatiblePair_transpose hcompat))) :=
    Finset.orderEmbOfFin_unique _
      (fun k => Finset.mem_image_of_mem Prod.fst
        (addableCorners_transpose lam rho ▸ Finset.mem_image_of_mem Prod.swap
          (addCorner_mem lam rho hcompat _)))
      (fun a b hab => addCorner_snd_strictAnti lam rho hcompat
        (Fin.rev_lt_rev.mpr (show (a.cast _).1 < (b.cast _).1 from hab)))
  have h1 : (addCorner rho.transpose lam.transpose (isCompatiblePair_transpose hcompat)
      (j.cast hc.symm)).1 = (addCorner lam rho hcompat j.rev).2 := by
    have := congrFun hfst (j.cast hc.symm)
    simpa [addCorner] using this.symm
  have hm2 : IsAddableCorner rho.transpose lam.transpose (addCorner lam rho hcompat j.rev).swap :=
    isAddableCorner_transpose.mpr (by simpa using addCorner_isAddableCorner lam rho hcompat j.rev)
  exact (addCorner_isAddableCorner _ _ _ _).isAddable.eq_of_fst_eq hm2.isAddable h1

/-! ### 4. Quebecois Coordinates and Strict Interlacing Order -/

/-- Lower-right Quebecois coordinate of cell `(r, k)` (monomial `q^{-k} t^r`), used for `R_i` and
`S_j = O_j`. -/
def ptLR (c : ℕ × ℕ) : ℤ × ℤ := (-(c.2 : ℤ), (c.1 : ℤ))

theorem ptLR_def (c : ℕ × ℕ) : ptLR c = (-(c.2 : ℤ), (c.1 : ℤ)) := by rfl

@[simp] theorem ptLR_fst (c : ℕ × ℕ) : (ptLR c).1 = -(c.2 : ℤ) := by rfl
@[simp] theorem ptLR_snd (c : ℕ × ℕ) : (ptLR c).2 = (c.1 : ℤ) := by rfl
@[simp] theorem ptLR_swap (c : ℕ × ℕ) : ptLR c.swap = (-(ptLR c).2, -(ptLR c).1) := by
  simp [ptLR_def]

/-- Upper-left Quebecois coordinate of cell `(r, k)` (monomial `q^{-k-1} t^{r+1}`), used for
`I_i = R̄_i` and `S̄_j`. -/
def ptUL (c : ℕ × ℕ) : ℤ × ℤ := (-(c.2 : ℤ) - 1, (c.1 : ℤ) + 1)

theorem ptUL_def (c : ℕ × ℕ) : ptUL c = (-(c.2 : ℤ) - 1, (c.1 : ℤ) + 1) := by rfl

@[simp] theorem ptUL_fst (c : ℕ × ℕ) : (ptUL c).1 = -(c.2 : ℤ) - 1 := by rfl
@[simp] theorem ptUL_snd (c : ℕ × ℕ) : (ptUL c).2 = (c.1 : ℤ) + 1 := by rfl
@[simp] theorem ptUL_swap (c : ℕ × ℕ) : ptUL c.swap = (-(ptUL c).2, -(ptUL c).1) := by
  ext <;> simp [ptUL_def] <;> omega

/-- Strict coordinatewise partial order on Quebecois lattice points `ℤ × ℤ`. -/
def ptLt (p q : ℤ × ℤ) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q

theorem ptLt_def (p q : ℤ × ℤ) : ptLt p q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q := by exact Iff.rfl
theorem ptLt_irrefl (p : ℤ × ℤ) : ¬ ptLt p p := fun h => h.2.2 rfl

theorem ptLt_trans {p q r : ℤ × ℤ} (h1 : ptLt p q) (h2 : ptLt q r) : ptLt p r := by
  refine ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1, fun heq => h1.2.2 ?_⟩
  subst heq; exact Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2.1 h2.2.1)

theorem ptLt_asymm {p q : ℤ × ℤ} (h : ptLt p q) : ¬ ptLt q p :=
  fun h' => ptLt_irrefl p (ptLt_trans h h')

private theorem ptLt_intro {p q : ℤ × ℤ} (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2)
    (h3 : p.1 < q.1 ∨ p.2 < q.2) : ptLt p q :=
  ⟨h1, h2, fun heq => by subst heq; omega⟩

private theorem ptLt_LR_LR_of_lt {c₁ c₂ : ℕ × ℕ} (h1 : c₁.1 < c₂.1) (h2 : c₂.2 < c₁.2) :
    ptLt (ptLR c₁) (ptLR c₂) :=
  ptLt_intro (by simp; omega) (by simp; omega) (Or.inr (by simp; omega))

private theorem ptLt_UL_UL_of_lt {c₁ c₂ : ℕ × ℕ} (h1 : c₁.1 < c₂.1) (h2 : c₂.2 < c₁.2) :
    ptLt (ptUL c₁) (ptUL c₂) :=
  ptLt_intro (by simp; omega) (by simp; omega) (Or.inr (by simp; omega))

private theorem ptLt_LR_UL_of_lt {c₁ c₂ : ℕ × ℕ} (h1 : c₁.1 < c₂.1) (h2 : c₂.2 < c₁.2) :
    ptLt (ptLR c₁) (ptUL c₂) :=
  ptLt_intro (by simp; omega) (by simp; omega) (Or.inr (by simp; omega))

private theorem ptLt_UL_LR_of_lt {c₁ c₂ : ℕ × ℕ} (h1 : c₁.1 < c₂.1) (h2 : c₂.2 < c₁.2) :
    ptLt (ptUL c₁) (ptLR c₂) :=
  ptLt_intro (by simp; omega) (by simp; omega) (Or.inl (by simp; omega))

theorem ptLt_O_O {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {j₁ j₂ : Fin (remCount lam rho + 1)} (h : j₁ < j₂) :
    ptLt (ptLR (addCorner lam rho hcompat j₁)) (ptLR (addCorner lam rho hcompat j₂)) :=
  ptLt_LR_LR_of_lt (addCorner_fst_strictMono lam rho hcompat h)
    (addCorner_snd_strictAnti lam rho hcompat h)

theorem ptLt_Sbar_Sbar {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {j₁ j₂ : Fin (remCount lam rho + 1)} (h : j₁ < j₂) :
    ptLt (ptUL (addCorner lam rho hcompat j₁)) (ptUL (addCorner lam rho hcompat j₂)) :=
  ptLt_UL_UL_of_lt (addCorner_fst_strictMono lam rho hcompat h)
    (addCorner_snd_strictAnti lam rho hcompat h)

theorem ptLt_O_Sbar {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {j₁ j₂ : Fin (remCount lam rho + 1)} (h : j₁ < j₂) :
    ptLt (ptLR (addCorner lam rho hcompat j₁)) (ptUL (addCorner lam rho hcompat j₂)) :=
  ptLt_LR_UL_of_lt (addCorner_fst_strictMono lam rho hcompat h)
    (addCorner_snd_strictAnti lam rho hcompat h)

theorem ptLt_Sbar_O {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {j₁ j₂ : Fin (remCount lam rho + 1)} (h : j₁ < j₂) :
    ptLt (ptUL (addCorner lam rho hcompat j₁)) (ptLR (addCorner lam rho hcompat j₂)) :=
  ptLt_UL_LR_of_lt (addCorner_fst_strictMono lam rho hcompat h)
    (addCorner_snd_strictAnti lam rho hcompat h)

theorem ptLt_I_I {lam rho : YoungDiagram} {i₁ i₂ : Fin (remCount lam rho)} (h : i₁ < i₂) :
    ptLt (ptUL (remCorner lam rho i₁)) (ptUL (remCorner lam rho i₂)) :=
  ptLt_UL_UL_of_lt (remCorner_fst_strictMono lam rho h) (remCorner_snd_strictAnti lam rho h)

theorem ptLt_R_R {lam rho : YoungDiagram} {i₁ i₂ : Fin (remCount lam rho)} (h : i₁ < i₂) :
    ptLt (ptLR (remCorner lam rho i₁)) (ptLR (remCorner lam rho i₂)) :=
  ptLt_LR_LR_of_lt (remCorner_fst_strictMono lam rho h) (remCorner_snd_strictAnti lam rho h)

theorem ptLt_R_I {lam rho : YoungDiagram} {i₁ i₂ : Fin (remCount lam rho)} (h : i₁ < i₂) :
    ptLt (ptLR (remCorner lam rho i₁)) (ptUL (remCorner lam rho i₂)) :=
  ptLt_LR_UL_of_lt (remCorner_fst_strictMono lam rho h) (remCorner_snd_strictAnti lam rho h)

theorem ptLt_I_R {lam rho : YoungDiagram} {i₁ i₂ : Fin (remCount lam rho)} (h : i₁ < i₂) :
    ptLt (ptUL (remCorner lam rho i₁)) (ptLR (remCorner lam rho i₂)) :=
  ptLt_UL_LR_of_lt (remCorner_fst_strictMono lam rho h) (remCorner_snd_strictAnti lam rho h)

private theorem interlace_le_aux {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {j : Fin (remCount lam rho + 1)} {i : Fin (remCount lam rho)} (h : j.1 ≤ i.1) :
    (addCorner lam rho hcompat j).1 ≤ (remCorner lam rho i).1 ∧
      (remCorner lam rho i).2 < (addCorner lam rho hcompat j).2 :=
  ⟨le_trans ((addCorner_fst_strictMono lam rho hcompat).monotone (show j ≤ i.castSucc from h))
      (addCorner_fst_le_remCorner_fst lam rho hcompat i),
   lt_of_lt_of_le (remCorner_snd_lt_addCorner_snd lam rho hcompat i)
      ((addCorner_snd_strictAnti lam rho hcompat).antitone (show j ≤ i.castSucc from h))⟩

private theorem interlace_lt_aux {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {i : Fin (remCount lam rho)} {j : Fin (remCount lam rho + 1)} (h : i.1 < j.1) :
    (remCorner lam rho i).1 < (addCorner lam rho hcompat j).1 ∧
      (addCorner lam rho hcompat j).2 ≤ (remCorner lam rho i).2 :=
  ⟨lt_of_lt_of_le (remCorner_fst_lt_addCorner_fst lam rho hcompat i)
      ((addCorner_fst_strictMono lam rho hcompat).monotone (show i.succ ≤ j from h)),
   le_trans ((addCorner_snd_strictAnti lam rho hcompat).antitone (show i.succ ≤ j from h))
      (addCorner_snd_le_remCorner_snd lam rho hcompat i)⟩

theorem ptLt_O_I {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {j : Fin (remCount lam rho + 1)} {i : Fin (remCount lam rho)} (h : j.1 ≤ i.1) :
    ptLt (ptLR (addCorner lam rho hcompat j)) (ptUL (remCorner lam rho i)) := by
  have ⟨h1, h2⟩ := interlace_le_aux hcompat h
  exact ptLt_intro (by simp; omega) (by simp; omega) (Or.inr (by simp; omega))

theorem ptLt_I_O {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {i : Fin (remCount lam rho)} {j : Fin (remCount lam rho + 1)} (h : i.1 < j.1) :
    ptLt (ptUL (remCorner lam rho i)) (ptLR (addCorner lam rho hcompat j)) := by
  have ⟨h1, h2⟩ := interlace_lt_aux hcompat h
  exact ptLt_intro (by simp; omega) (by simp; omega) (Or.inl (by simp; omega))

theorem ptLt_O_R {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {j : Fin (remCount lam rho + 1)} {i : Fin (remCount lam rho)} (h : j.1 ≤ i.1) :
    ptLt (ptLR (addCorner lam rho hcompat j)) (ptLR (remCorner lam rho i)) := by
  have ⟨h1, h2⟩ := interlace_le_aux hcompat h
  exact ptLt_intro (by simp; omega) (by simp; omega) (Or.inl (by simp; omega))

theorem ptLt_R_O {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {i : Fin (remCount lam rho)} {j : Fin (remCount lam rho + 1)} (h : i.1 < j.1) :
    ptLt (ptLR (remCorner lam rho i)) (ptLR (addCorner lam rho hcompat j)) := by
  have ⟨h1, h2⟩ := interlace_lt_aux hcompat h
  exact ptLt_intro (by simp; omega) (by simp; omega) (Or.inr (by simp; omega))

theorem ptLt_Sbar_I {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {j : Fin (remCount lam rho + 1)} {i : Fin (remCount lam rho)} (h : j.1 ≤ i.1) :
    ptLt (ptUL (addCorner lam rho hcompat j)) (ptUL (remCorner lam rho i)) := by
  have ⟨h1, h2⟩ := interlace_le_aux hcompat h
  exact ptLt_intro (by simp; omega) (by simp; omega) (Or.inl (by simp; omega))

theorem ptLt_I_Sbar {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {i : Fin (remCount lam rho)} {j : Fin (remCount lam rho + 1)} (h : i.1 < j.1) :
    ptLt (ptUL (remCorner lam rho i)) (ptUL (addCorner lam rho hcompat j)) := by
  have ⟨h1, h2⟩ := interlace_lt_aux hcompat h
  exact ptLt_intro (by simp; omega) (by simp; omega) (Or.inr (by simp; omega))

end Papers.arxiv_2403_16243
