module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seunghwan Oh, John R. Schmitt, Xianzhi
   Wang, "Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to Martin
   Gardner’s minimum no-3-in-a-line problem", arXiv:2401.03119,
   https://arxiv.org/abs/2401.03119v1, DOI: https://doi.org/10.1016/j.ejc.2024.104095. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03119.Defs

import Mathlib.Order.Lattice.Nat

/-!
# Minimum No-3-in-a-Line Function, Board Symmetries, and Figure Witnesses (`arXiv:2401.03119v1`)

Defines Martin Gardner's minimum no-3-in-a-line function `minNoThreeInALine` ($m_3(n)$), proves
functoriality of `NoThreeInALine`, `IsDefinedLine`, `definedLinesFinset`, `IsLonelyQueen`,
`lonelyQueensFinset`, and `IsGoodPlacement` under lattice translation (`vadd`), counter-clockwise
$90^\circ$ rotation (`rot90`), and coordinate transposition (`Prod.swap`), reduces odd-board lower
bounds on $m_3(2m + 1)$ to `centeredBoard m`, and verifies the concrete placements from Figures 1
and 2 and small boards in `arXiv:2401.03119v1`.

## Main declarations

- **Minimum no-3-in-a-line function**: `exists_isGoodPlacement_of_finset`,
  `exists_isGoodPlacement_squareBoard`, `exists_isGoodPlacement_centeredBoard`,
  `minNoThreeInALine`, `minNoThreeInALine_le_card`,
  `exists_isGoodPlacement_card_eq_minNoThreeInALine`, `le_minNoThreeInALine_iff`,
  `isGoodPlacement_finset_iff`.
- **Symmetries and centered reduction**: `noThreeInALine_image_iff`, `isDefinedLine_image_iff`,
  `definedLinesFinset_image`, `isLonelyQueen_image_iff`, `lonelyQueensFinset_image`,
  `isGoodPlacement_image_iff`, `QueenLine.vadd`, `le_minNoThreeInALine_iff_centeredBoard`,
  `rot90`, `rot90Equiv`, `QueenLine.rot90`, `isGoodPlacement_centeredBoard_image_rot90`,
  `QueenLine.swap`, `isGoodPlacement_centeredBoard_image_swap`.
- **Small boards and figure witnesses**: `minNoThreeInALine_zero`, `minNoThreeInALine_one`,
  `fig1Placement` (`10on9by9.tex`), `fig2Placement` (`lonelyQueen5by5.tex`),
  `goodPlacement5Card6` ($m_3(5) \le 6$).

## Source correspondence

`No3_1mod4Case.tex` (`arXiv:2401.03119v1`):
- Section 1 (`\label{fig:10on9by9}`, Table 1, lines 151–197): `minNoThreeInALine`,
  `fig1Placement`, `minNoThreeInALine_one`, `goodPlacement5Card6`.
- Section 2 (`\label{section:definitions}`, lines 231–242):
  `le_minNoThreeInALine_iff_centeredBoard`, `fig2Placement`.
- Section 3 (lines 584, 601): `rot90`, `isGoodPlacement_centeredBoard_image_rot90`,
  `isGoodPlacement_centeredBoard_image_swap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_03119

open Combinatorics.Chessboard
open scoped Pointwise

/-! ### 1. Existence of Good Placements and `minNoThreeInALine` -/

section MinFunction

/-- Every finite board `B : Finset (ℤ × ℤ)` admits a good placement. -/
theorem exists_isGoodPlacement_of_finset (B : Finset (ℤ × ℤ)) :
    ∃ Q : Finset (ℤ × ℤ), IsGoodPlacement (B : Set (ℤ × ℤ)) Q := by
  classical
  let F : Finset (Finset (ℤ × ℤ)) :=
    B.powerset.filter (fun Q ↦ NoThreeInALine (Q : Set (ℤ × ℤ)))
  obtain ⟨Q, hQF, hQmax⟩ := F.exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset B), by simp⟩⟩
  have hQF' := Finset.mem_filter.mp hQF
  refine ⟨Q, isGoodPlacement_def _ _ |>.mpr ⟨Finset.coe_subset.mpr (Finset.mem_powerset.mp hQF'.1),
    hQF'.2, fun p hpB hpQ hi ↦ ?_⟩⟩
  have hle := hQmax (insert p Q) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.insert_subset_iff.mpr ⟨Finset.mem_coe.mp hpB, Finset.mem_powerset.mp hQF'.1⟩),
    by simpa only [Finset.coe_insert] using hi⟩)
  rw [Finset.card_insert_of_notMem hpQ] at hle
  omega

/-- Every `n × n` square board `squareBoard n` admits a good placement. -/
theorem exists_isGoodPlacement_squareBoard (n : ℕ) :
    ∃ Q : Finset (ℤ × ℤ), IsGoodPlacement (squareBoard n) Q := by
  simpa only [coe_squareBoardFinset] using exists_isGoodPlacement_of_finset (squareBoardFinset n)

/-- Every centered `(2 * m + 1) × (2 * m + 1)` board admits a good placement. -/
theorem exists_isGoodPlacement_centeredBoard (m : ℕ) :
    ∃ Q : Finset (ℤ × ℤ), IsGoodPlacement (centeredBoard m) Q := by
  simpa only [coe_centeredBoardFinset] using
    exists_isGoodPlacement_of_finset (centeredBoardFinset m)

/-- Gardner's minimum no-3-in-a-line number $m_3(n)$ on `squareBoard n`. -/
noncomputable def minNoThreeInALine (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ Q : Finset (ℤ × ℤ), IsGoodPlacement (squareBoard n) Q ∧ Q.card = k}

lemma minNoThreeInALine_def (n : ℕ) :
    minNoThreeInALine n =
      sInf {k : ℕ | ∃ Q : Finset (ℤ × ℤ), IsGoodPlacement (squareBoard n) Q ∧ Q.card = k} := by
  rfl

/-- Every good placement on `squareBoard n` has cardinality at least `minNoThreeInALine n`. -/
theorem minNoThreeInALine_le_card {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsGoodPlacement (squareBoard n) Q) : minNoThreeInALine n ≤ Q.card :=
  Nat.sInf_le ⟨Q, hQ, rfl⟩

/-- For every `n`, there exists a good placement on `squareBoard n` attaining `minNoThreeInALine n`.
-/
theorem exists_isGoodPlacement_card_eq_minNoThreeInALine (n : ℕ) :
    ∃ Q : Finset (ℤ × ℤ), IsGoodPlacement (squareBoard n) Q ∧ Q.card = minNoThreeInALine n :=
  let ⟨Q, hQ⟩ := exists_isGoodPlacement_squareBoard n
  Nat.sInf_mem
    (s := {k : ℕ | ∃ Q : Finset (ℤ × ℤ), IsGoodPlacement (squareBoard n) Q ∧ Q.card = k})
    ⟨Q.card, Q, hQ, rfl⟩

theorem le_minNoThreeInALine_iff {n k : ℕ} :
    k ≤ minNoThreeInALine n ↔
      ∀ Q : Finset (ℤ × ℤ), IsGoodPlacement (squareBoard n) Q → k ≤ Q.card :=
  ⟨fun hk _ hQ ↦ hk.trans (minNoThreeInALine_le_card hQ), fun h ↦
    let ⟨Q, hQ, hcard⟩ := exists_isGoodPlacement_card_eq_minNoThreeInALine n
    hcard ▸ h Q hQ⟩

/-- Finite decidable characterization of `IsGoodPlacement` on `(B : Set (ℤ × ℤ))` for finite
boards `B : Finset (ℤ × ℤ)`. -/
theorem isGoodPlacement_finset_iff {B Q : Finset (ℤ × ℤ)} :
    IsGoodPlacement (B : Set (ℤ × ℤ)) Q ↔
      Q ⊆ B ∧
        (∀ L ∈ Q.biUnion fun p ↦ (Finset.univ : Finset QueenSlope).image (QueenLine.through · p),
          (Q.filter (fun p ↦ L.Covers p)).card ≤ 2) ∧
        ∀ p ∈ B \ Q, ∃ L ∈ definedLinesFinset Q, L.Covers p := by
  rw [isGoodPlacement_iff_covered, Finset.coe_subset, noThreeInALine_finset_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h L _ ↦ h L, fun h L ↦ ?_⟩
    by_cases hne : (Q.filter (fun p ↦ L.Covers p)).Nonempty
    · obtain ⟨p, hp⟩ := hne
      rw [Finset.mem_filter] at hp
      exact h L (Finset.mem_biUnion.mpr ⟨p, hp.1, Finset.mem_image.mpr
        ⟨L.slope, Finset.mem_univ _, (QueenLine.covers_iff_eq_through.mp hp.2).symm⟩⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  · simp only [Finset.mem_sdiff, Finset.mem_coe]
    exact ⟨fun h p ⟨hpB, hpQ⟩ ↦ h p hpB hpQ, fun h p hpB hpQ ↦ h p ⟨hpB, hpQ⟩⟩

end MinFunction

/-! ### 2. Functoriality Under Line-Preserving Equivalences and Board Symmetries -/

section EquivTransfer

variable {e : (ℤ × ℤ) ≃ (ℤ × ℤ)} {eL : QueenLine ≃ QueenLine}

theorem noThreeInALine_image_iff (hcov : ∀ L p, (eL L).Covers (e p) ↔ L.Covers p)
    {S : Set (ℤ × ℤ)} : NoThreeInALine (e '' S) ↔ NoThreeInALine S := by
  rw [noThreeInALine_def, noThreeInALine_def]
  refine ⟨fun h L p₁ hp₁ p₂ hp₂ p₃ hp₃ h1 h2 h3 ↦ ?_, fun h L u hu v hv w hw h1 h2 h3 ↦ ?_⟩
  · rcases h (eL L) (e p₁) ⟨p₁, hp₁, rfl⟩ (e p₂) ⟨p₂, hp₂, rfl⟩ (e p₃) ⟨p₃, hp₃, rfl⟩
      ((hcov L p₁).mpr h1) ((hcov L p₂).mpr h2) ((hcov L p₃).mpr h3) with d | d | d
    exacts [Or.inl (e.injective d), Or.inr (Or.inl (e.injective d)),
      Or.inr (Or.inr (e.injective d))]
  · obtain ⟨p₁, hp₁, rfl⟩ := hu
    obtain ⟨p₂, hp₂, rfl⟩ := hv
    obtain ⟨p₃, hp₃, rfl⟩ := hw
    rw [← eL.apply_symm_apply L, hcov] at h1 h2 h3
    rcases h (eL.symm L) p₁ hp₁ p₂ hp₂ p₃ hp₃ h1 h2 h3 with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

theorem isDefinedLine_image_iff (hcov : ∀ L p, (eL L).Covers (e p) ↔ L.Covers p)
    {S : Set (ℤ × ℤ)} {L : QueenLine} : IsDefinedLine (e '' S) (eL L) ↔ IsDefinedLine S L := by
  rw [isDefinedLine_def, isDefinedLine_def]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hpq, hLp, hLq⟩ ↦
    ⟨p, hp, q, hq, fun h ↦ hpq (congrArg e h), (hcov L p).mp hLp, (hcov L q).mp hLq⟩,
   fun ⟨p, hp, q, hq, hpq, hLp, hLq⟩ ↦ ⟨e p, ⟨p, hp, rfl⟩, e q, ⟨q, hq, rfl⟩,
    e.injective.ne hpq, (hcov L p).mpr hLp, (hcov L q).mpr hLq⟩⟩

/-- Defined lines are functorial under line-preserving equivalences. -/
theorem definedLinesFinset_image (hcov : ∀ L p, (eL L).Covers (e p) ↔ L.Covers p)
    (Q : Finset (ℤ × ℤ)) : definedLinesFinset (Q.image e) = (definedLinesFinset Q).image eL := by
  ext L
  simp only [mem_definedLinesFinset_iff, Finset.mem_image, Finset.coe_image]
  exact ⟨fun hL ↦ ⟨eL.symm L, (isDefinedLine_image_iff hcov).mp
      (by simpa only [eL.apply_symm_apply] using hL), eL.apply_symm_apply L⟩,
    fun ⟨_, hL', h⟩ ↦ h ▸ (isDefinedLine_image_iff hcov).mpr hL'⟩

theorem isLonelyQueen_image_iff (hcov : ∀ L p, (eL L).Covers (e p) ↔ L.Covers p)
    {S : Set (ℤ × ℤ)} {q : ℤ × ℤ} : IsLonelyQueen (e '' S) (e q) ↔ IsLonelyQueen S q := by
  rw [isLonelyQueen_iff_not_isDefinedLine, isLonelyQueen_iff_not_isDefinedLine]
  refine and_congr e.injective.mem_set_image ⟨fun h L hL hLq ↦
    h (eL L) ((isDefinedLine_image_iff hcov).mpr hL) ((hcov L q).mpr hLq), fun h L hL hLq ↦ ?_⟩
  rw [← eL.apply_symm_apply L] at hL hLq
  exact h (eL.symm L) ((isDefinedLine_image_iff hcov).mp hL) ((hcov (eL.symm L) q).mp hLq)

/-- Lonely queens are functorial under line-preserving equivalences. -/
theorem lonelyQueensFinset_image (hcov : ∀ L p, (eL L).Covers (e p) ↔ L.Covers p)
    (Q : Finset (ℤ × ℤ)) : lonelyQueensFinset (Q.image e) = (lonelyQueensFinset Q).image e := by
  ext q
  simp only [mem_lonelyQueensFinset_iff, Finset.mem_image, Finset.coe_image]
  exact ⟨fun hq ↦ let ⟨q₀, _, h⟩ := hq.mem; ⟨q₀, (isLonelyQueen_image_iff hcov).mp (h ▸ hq), h⟩,
    fun ⟨q₀, hq₀, h⟩ ↦ h ▸ (isLonelyQueen_image_iff hcov).mpr hq₀⟩

theorem isGoodPlacement_image_iff (hcov : ∀ L p, (eL L).Covers (e p) ↔ L.Covers p)
    {B : Set (ℤ × ℤ)} {Q : Finset (ℤ × ℤ)} :
    IsGoodPlacement (e '' B) (Q.image e) ↔ IsGoodPlacement B Q := by
  rw [isGoodPlacement_def, isGoodPlacement_def, Finset.coe_image,
    Set.image_subset_image_iff e.injective, noThreeInALine_image_iff hcov]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h p hpB hpQ hi ↦
    h (e p) ⟨p, hpB, rfl⟩ (fun hm ↦ hpQ (e.injective.mem_finset_image.mp hm))
      (Set.image_insert_eq ▸ (noThreeInALine_image_iff hcov).mpr hi), ?_⟩
  rintro h _ ⟨p, hpB, rfl⟩ hpQ hi
  exact h p hpB (fun hm ↦ hpQ (Finset.mem_image_of_mem e hm))
    ((noThreeInALine_image_iff hcov).mp (Set.image_insert_eq ▸ hi))

end EquivTransfer

/-! #### Translation symmetry (`vadd`) -/

section Translation

/-- Translate a `QueenLine` by a lattice vector `a : ℤ × ℤ`. -/
def QueenLine.vadd (L : QueenLine) (a : ℤ × ℤ) : QueenLine where
  slope := L.slope
  intercept := match L.slope with
    | .vertical => L.intercept + a.1
    | .horizontal => L.intercept + a.2
    | .diagPos => L.intercept + (a.1 - a.2)
    | .diagNeg => L.intercept + (a.1 + a.2)

@[simp] lemma QueenLine.slope_vadd (L : QueenLine) (a : ℤ × ℤ) :
    (L.vadd a).slope = L.slope := by rfl

/-- Bundled equivalence `QueenLine ≃ QueenLine` given by translation by `a : ℤ × ℤ`. -/
def QueenLine.vaddEquiv (a : ℤ × ℤ) : QueenLine ≃ QueenLine where
  toFun L := L.vadd a
  invFun L := L.vadd (-a)
  left_inv L := by rcases L with ⟨s, c⟩; cases s <;> ext <;> simp [QueenLine.vadd] <;> omega
  right_inv L := by rcases L with ⟨s, c⟩; cases s <;> ext <;> simp [QueenLine.vadd] <;> omega

@[simp] lemma QueenLine.vaddEquiv_apply (a : ℤ × ℤ) (L : QueenLine) :
    QueenLine.vaddEquiv a L = L.vadd a := by rfl

lemma QueenLine.vadd_covers_vadd (a : ℤ × ℤ) (L : QueenLine) (p : ℤ × ℤ) :
    (L.vadd a).Covers (a +ᵥ p) ↔ L.Covers p := by
  rcases L with ⟨s, c⟩
  cases s <;>
    simp only [QueenLine.vadd, vadd_eq_add, Prod.fst_add, Prod.snd_add,
      covers_vertical_iff, covers_horizontal_iff, covers_diagPos_iff, covers_diagNeg_iff] <;>
    omega

private lemma vaddCov (a : ℤ × ℤ) (L : QueenLine) (p : ℤ × ℤ) :
    (QueenLine.vaddEquiv a L).Covers (Equiv.addLeft a p) ↔ L.Covers p :=
  QueenLine.vadd_covers_vadd a L p

/-- Translation invariance of `NoThreeInALine`. -/
theorem noThreeInALine_vadd (a : ℤ × ℤ) (S : Set (ℤ × ℤ)) :
    NoThreeInALine (a +ᵥ S) ↔ NoThreeInALine S := noThreeInALine_image_iff (vaddCov a)

/-- Translation equivariance of `IsDefinedLine`. -/
theorem isDefinedLine_vadd (a : ℤ × ℤ) (S : Set (ℤ × ℤ)) (L : QueenLine) :
    IsDefinedLine (a +ᵥ S) (L.vadd a) ↔ IsDefinedLine S L := isDefinedLine_image_iff (vaddCov a)

/-- Translation equivariance of `definedLinesFinset`. -/
theorem definedLinesFinset_vadd (a : ℤ × ℤ) (Q : Finset (ℤ × ℤ)) :
    definedLinesFinset (a +ᵥ Q) = (definedLinesFinset Q).image (fun L ↦ L.vadd a) :=
  definedLinesFinset_image (vaddCov a) Q

/-- Translation equivariance of `IsLonelyQueen`. -/
theorem isLonelyQueen_vadd (a : ℤ × ℤ) (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) :
    IsLonelyQueen (a +ᵥ S) (a +ᵥ q) ↔ IsLonelyQueen S q := isLonelyQueen_image_iff (vaddCov a)

/-- Translation equivariance of `lonelyQueensFinset`. -/
theorem lonelyQueensFinset_vadd (a : ℤ × ℤ) (Q : Finset (ℤ × ℤ)) :
    lonelyQueensFinset (a +ᵥ Q) = a +ᵥ lonelyQueensFinset Q :=
  lonelyQueensFinset_image (vaddCov a) Q

/-- Translation invariance of `IsGoodPlacement`. -/
theorem isGoodPlacement_vadd (a : ℤ × ℤ) (B : Set (ℤ × ℤ)) (Q : Finset (ℤ × ℤ)) :
    IsGoodPlacement (a +ᵥ B) (a +ᵥ Q) ↔ IsGoodPlacement B Q :=
  isGoodPlacement_image_iff (vaddCov a)

/-- Odd-board reduction of $m_3(2m + 1)$ to `centeredBoard m`. -/
theorem le_minNoThreeInALine_iff_centeredBoard (m k : ℕ) :
    k ≤ minNoThreeInALine (2 * m + 1) ↔
      ∀ Q : Finset (ℤ × ℤ), IsGoodPlacement (centeredBoard m) Q → k ≤ Q.card := by
  rw [le_minNoThreeInALine_iff]
  let a : ℤ × ℤ := (-(m : ℤ) - 1, -(m : ℤ) - 1)
  refine ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦ ?_⟩
  · simpa only [Finset.card_vadd_finset] using h (-a +ᵥ Q) (by
      simpa only [neg_vadd_vadd] using (isGoodPlacement_vadd (-a) (a +ᵥ squareBoard (2 * m + 1)) Q)
        |>.mpr (centeredBoard_eq_vadd_squareBoard m ▸ hQ))
  · simpa only [Finset.card_vadd_finset] using h (a +ᵥ Q) (centeredBoard_eq_vadd_squareBoard m ▸
      (isGoodPlacement_vadd a (squareBoard (2 * m + 1)) Q).mpr hQ)

end Translation

/-! #### Counter-clockwise $90^\circ$ rotation (`rot90`) -/

section Rotation

/-- Counter-clockwise $90^\circ$ rotation `(x, y) ↦ (-y, x)` on $\mathbb{Z} \times \mathbb{Z}$. -/
def rot90 (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1)

lemma rot90_def (p : ℤ × ℤ) : rot90 p = (-p.2, p.1) := by rfl

@[simp] lemma fst_rot90 (p : ℤ × ℤ) : (rot90 p).1 = -p.2 := by rfl

@[simp] lemma snd_rot90 (p : ℤ × ℤ) : (rot90 p).2 = p.1 := by rfl

/-- Bundled equivalence `(ℤ × ℤ) ≃ (ℤ × ℤ)` for counter-clockwise $90^\circ$ rotation. -/
def rot90Equiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := rot90
  invFun p := (p.2, -p.1)
  left_inv p := by ext <;> simp [rot90]
  right_inv p := by ext <;> simp [rot90]

@[simp] lemma rot90Equiv_apply (p : ℤ × ℤ) : rot90Equiv p = rot90 p := by rfl

@[simp] lemma rot90Equiv_symm_apply (p : ℤ × ℤ) : rot90Equiv.symm p = (p.2, -p.1) := by rfl

lemma rot90_injective : Function.Injective rot90 := rot90Equiv.injective

/-- Counter-clockwise $90^\circ$ rotation of a `QueenLine`. -/
def QueenLine.rot90 (L : QueenLine) : QueenLine where
  slope := match L.slope with
    | .vertical => .horizontal
    | .horizontal => .vertical
    | .diagPos => .diagNeg
    | .diagNeg => .diagPos
  intercept := match L.slope with
    | .vertical => L.intercept
    | .horizontal => -L.intercept
    | .diagPos => L.intercept
    | .diagNeg => -L.intercept

/-- Bundled equivalence `QueenLine ≃ QueenLine` for counter-clockwise $90^\circ$ rotation. -/
def QueenLine.rot90Equiv : QueenLine ≃ QueenLine where
  toFun := QueenLine.rot90
  invFun L :=
    ⟨match L.slope with
      | .vertical => .horizontal
      | .horizontal => .vertical
      | .diagPos => .diagNeg
      | .diagNeg => .diagPos,
     match L.slope with
      | .vertical => -L.intercept
      | .horizontal => L.intercept
      | .diagPos => -L.intercept
      | .diagNeg => L.intercept⟩
  left_inv L := by rcases L with ⟨s, c⟩; cases s <;> ext <;> simp [QueenLine.rot90]
  right_inv L := by rcases L with ⟨s, c⟩; cases s <;> ext <;> simp [QueenLine.rot90]

@[simp] lemma QueenLine.rot90Equiv_apply (L : QueenLine) : QueenLine.rot90Equiv L = L.rot90 := by
  rfl

@[simp] lemma QueenLine.rot90_covers_rot90 (L : QueenLine) (p : ℤ × ℤ) :
    L.rot90.Covers (Papers.arxiv_2401_03119.rot90 p) ↔ L.Covers p := by
  rcases L with ⟨s, c⟩
  cases s <;>
    simp only [QueenLine.rot90, fst_rot90, snd_rot90, covers_vertical_iff,
      covers_horizontal_iff, covers_diagPos_iff, covers_diagNeg_iff] <;>
    omega

lemma rot90_mem_centeredBoard_iff {m : ℕ} {p : ℤ × ℤ} :
    rot90 p ∈ centeredBoard m ↔ p ∈ centeredBoard m := by
  simp only [fst_rot90, snd_rot90, mem_centeredBoard_iff]
  omega

@[simp] theorem image_rot90_centeredBoard (m : ℕ) :
    rot90 '' centeredBoard m = centeredBoard m := by
  ext p
  exact ⟨fun ⟨_, hq, h⟩ ↦ h ▸ rot90_mem_centeredBoard_iff.mpr hq, fun hp ↦
    ⟨rot90Equiv.symm p, rot90_mem_centeredBoard_iff.mp (by simpa only [← rot90Equiv_apply,
      rot90Equiv.apply_symm_apply] using hp), rot90Equiv.apply_symm_apply p⟩⟩

private lemma rot90Cov (L : QueenLine) (p : ℤ × ℤ) :
    (QueenLine.rot90Equiv L).Covers (rot90Equiv p) ↔ L.Covers p := QueenLine.rot90_covers_rot90 L p

/-- Rotation invariance of `NoThreeInALine`. -/
theorem noThreeInALine_image_rot90 (S : Set (ℤ × ℤ)) :
    NoThreeInALine (rot90 '' S) ↔ NoThreeInALine S := noThreeInALine_image_iff rot90Cov

/-- Rotation equivariance of `IsDefinedLine`. -/
theorem isDefinedLine_image_rot90 (S : Set (ℤ × ℤ)) (L : QueenLine) :
    IsDefinedLine (rot90 '' S) L.rot90 ↔ IsDefinedLine S L := isDefinedLine_image_iff rot90Cov

/-- Rotation equivariance of `definedLinesFinset`. -/
theorem definedLinesFinset_image_rot90 (Q : Finset (ℤ × ℤ)) :
    definedLinesFinset (Q.image rot90) = (definedLinesFinset Q).image QueenLine.rot90 :=
  definedLinesFinset_image rot90Cov Q

/-- Rotation equivariance of `IsLonelyQueen`. -/
theorem isLonelyQueen_image_rot90 (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) :
    IsLonelyQueen (rot90 '' S) (rot90 q) ↔ IsLonelyQueen S q := isLonelyQueen_image_iff rot90Cov

/-- Rotation equivariance of `lonelyQueensFinset`. -/
theorem lonelyQueensFinset_image_rot90 (Q : Finset (ℤ × ℤ)) :
    lonelyQueensFinset (Q.image rot90) = (lonelyQueensFinset Q).image rot90 :=
  lonelyQueensFinset_image rot90Cov Q

/-- Rotation invariance of `IsGoodPlacement`. -/
theorem isGoodPlacement_image_rot90 (B : Set (ℤ × ℤ)) (Q : Finset (ℤ × ℤ)) :
    IsGoodPlacement (rot90 '' B) (Q.image rot90) ↔ IsGoodPlacement B Q :=
  isGoodPlacement_image_iff rot90Cov

/-- Rotation invariance of `IsGoodPlacement` on `centeredBoard m`. -/
theorem isGoodPlacement_centeredBoard_image_rot90 (m : ℕ) (Q : Finset (ℤ × ℤ)) :
    IsGoodPlacement (centeredBoard m) (Q.image rot90) ↔ IsGoodPlacement (centeredBoard m) Q := by
  have h : rot90 '' centeredBoard m = centeredBoard m := image_rot90_centeredBoard m
  simpa only [h] using isGoodPlacement_image_rot90 (centeredBoard m) Q

end Rotation

/-! #### Coordinate transposition symmetry (`Prod.swap`) -/

section Transposition

/-- Reflection across the main diagonal $y = x$ on a `QueenLine`. -/
def QueenLine.swap (L : QueenLine) : QueenLine where
  slope := match L.slope with
    | .vertical => .horizontal
    | .horizontal => .vertical
    | .diagPos => .diagPos
    | .diagNeg => .diagNeg
  intercept := match L.slope with
    | .vertical => L.intercept
    | .horizontal => L.intercept
    | .diagPos => -L.intercept
    | .diagNeg => L.intercept

@[simp] lemma QueenLine.swap_swap (L : QueenLine) : L.swap.swap = L := by
  rcases L with ⟨s, c⟩
  cases s <;> ext <;> simp [QueenLine.swap]

/-- Bundled involutive equivalence `QueenLine ≃ QueenLine` for coordinate transposition. -/
def QueenLine.swapEquiv : QueenLine ≃ QueenLine where
  toFun := QueenLine.swap
  invFun := QueenLine.swap
  left_inv := QueenLine.swap_swap
  right_inv := QueenLine.swap_swap

@[simp] lemma QueenLine.swapEquiv_apply (L : QueenLine) : QueenLine.swapEquiv L = L.swap := by rfl

@[simp] lemma QueenLine.swap_covers_swap (L : QueenLine) (p : ℤ × ℤ) :
    L.swap.Covers p.swap ↔ L.Covers p := by
  rcases L with ⟨s, c⟩
  cases s <;>
    simp only [QueenLine.swap, Prod.fst_swap, Prod.snd_swap, covers_vertical_iff,
      covers_horizontal_iff, covers_diagPos_iff, covers_diagNeg_iff] <;>
    omega

lemma swap_mem_centeredBoard_iff {m : ℕ} {p : ℤ × ℤ} :
    p.swap ∈ centeredBoard m ↔ p ∈ centeredBoard m := by
  simp only [mem_centeredBoard_iff, Prod.fst_swap, Prod.snd_swap]
  tauto

@[simp] theorem image_swap_centeredBoard (m : ℕ) :
    Prod.swap '' centeredBoard m = centeredBoard m := by
  ext p
  exact ⟨fun ⟨_, hq, h⟩ ↦ h ▸ swap_mem_centeredBoard_iff.mpr hq,
    fun hp ↦ ⟨p.swap, swap_mem_centeredBoard_iff.mpr hp, Prod.swap_swap p⟩⟩

private lemma swapCov (L : QueenLine) (p : ℤ × ℤ) :
    (QueenLine.swapEquiv L).Covers (Equiv.prodComm ℤ ℤ p) ↔ L.Covers p :=
  QueenLine.swap_covers_swap L p

/-- Swap invariance of `NoThreeInALine`. -/
theorem noThreeInALine_image_swap (S : Set (ℤ × ℤ)) :
    NoThreeInALine (Prod.swap '' S) ↔ NoThreeInALine S := noThreeInALine_image_iff swapCov

/-- Swap equivariance of `IsDefinedLine`. -/
theorem isDefinedLine_image_swap (S : Set (ℤ × ℤ)) (L : QueenLine) :
    IsDefinedLine (Prod.swap '' S) L.swap ↔ IsDefinedLine S L := isDefinedLine_image_iff swapCov

/-- Swap equivariance of `definedLinesFinset`. -/
theorem definedLinesFinset_image_swap (Q : Finset (ℤ × ℤ)) :
    definedLinesFinset (Q.image Prod.swap) = (definedLinesFinset Q).image QueenLine.swap :=
  definedLinesFinset_image swapCov Q

/-- Swap equivariance of `IsLonelyQueen`. -/
theorem isLonelyQueen_image_swap (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) :
    IsLonelyQueen (Prod.swap '' S) q.swap ↔ IsLonelyQueen S q := isLonelyQueen_image_iff swapCov

/-- Swap equivariance of `lonelyQueensFinset`. -/
theorem lonelyQueensFinset_image_swap (Q : Finset (ℤ × ℤ)) :
    lonelyQueensFinset (Q.image Prod.swap) = (lonelyQueensFinset Q).image Prod.swap :=
  lonelyQueensFinset_image swapCov Q

/-- Swap invariance of `IsGoodPlacement`. -/
theorem isGoodPlacement_image_swap (B : Set (ℤ × ℤ)) (Q : Finset (ℤ × ℤ)) :
    IsGoodPlacement (Prod.swap '' B) (Q.image Prod.swap) ↔ IsGoodPlacement B Q :=
  isGoodPlacement_image_iff swapCov

/-- Swap invariance of `IsGoodPlacement` on `centeredBoard m`. -/
theorem isGoodPlacement_centeredBoard_image_swap (m : ℕ) (Q : Finset (ℤ × ℤ)) :
    IsGoodPlacement (centeredBoard m) (Q.image Prod.swap) ↔
      IsGoodPlacement (centeredBoard m) Q := by
  simpa only [image_swap_centeredBoard] using isGoodPlacement_image_swap (centeredBoard m) Q

end Transposition

/-! ### 3. Small-Board Evaluations and Compiled Figure Witnesses -/

section Witnesses

/-- Degenerate boundary value $m_3(0) = 0$. -/
theorem minNoThreeInALine_zero : minNoThreeInALine 0 = 0 :=
  le_antisymm (minNoThreeInALine_le_card (Q := ∅) ((isGoodPlacement_def _ _).mpr
    ⟨by simp, by simp, fun p hp _ ↦ by simp only [mem_squareBoard_iff] at hp; omega⟩))
    (Nat.zero_le _)

/-- Small-board evaluation $m_3(1) = 1$. -/
theorem minNoThreeInALine_one : minNoThreeInALine 1 = 1 := by
  apply le_antisymm
  · refine minNoThreeInALine_le_card (Q := {(1, 1)}) ((isGoodPlacement_def _ _).mpr
      ⟨fun p hp ↦ ?_, by simpa using noThreeInALine_singleton _, fun p hp hpQ _ ↦ ?_⟩)
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hp
      subst hp
      rw [mem_squareBoard_iff]
      omega
    · rw [mem_squareBoard_iff] at hp
      exact hpQ (Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega)))
  · rw [le_minNoThreeInALine_iff]
    intro Q hQ
    by_contra hlt
    have h0 : Q.card = 0 := by omega
    rw [Finset.card_eq_zero] at h0
    subst h0
    exact ((isGoodPlacement_def _ _).mp hQ).2.2 (1, 1) (by rw [mem_squareBoard_iff]; omega)
      (Finset.notMem_empty _) (by simpa using noThreeInALine_singleton (1, 1))

/-- Maximal good placement of $10$ queens on the centered $9 \times 9$ board `centeredBoard 4` with
no lonely queens. -/
@[expose] def fig1Placement : Finset (ℤ × ℤ) :=
  {(-3, 2), (-3, 3), (-2, 3), (-2, 0), (-1, -1), (-1, 0), (0, 1), (0, 2), (1, -1), (1, 1)}

@[simp] theorem card_fig1Placement : fig1Placement.card = 10 := by decide

/-- `fig1Placement` is a good placement on `centeredBoard 4`. -/
theorem isGoodPlacement_fig1Placement : IsGoodPlacement (centeredBoard 4) fig1Placement := by
  rw [← coe_centeredBoardFinset, isGoodPlacement_finset_iff]
  decide

/-- `fig1Placement` has no lonely queens. -/
theorem lonelyQueensFinset_fig1Placement : lonelyQueensFinset fig1Placement = ∅ := by decide

/-- Upper bound $m_3(9) \le 10$ witnessed by `fig1Placement`. -/
theorem minNoThreeInALine_nine_le_ten : minNoThreeInALine 9 ≤ 10 := by
  let a : ℤ × ℤ := (5, 5)
  have hgood : IsGoodPlacement (squareBoard 9) (a +ᵥ fig1Placement) := by
    rw [show (9 : ℕ) = 2 * 4 + 1 by rfl, squareBoard_two_mul_add_one_eq_vadd_centeredBoard,
      show ((↑(4 : ℕ) : ℤ) + 1, (↑(4 : ℕ) : ℤ) + 1) = a by rfl, isGoodPlacement_vadd]
    exact isGoodPlacement_fig1Placement
  simpa only [Finset.card_vadd_finset, card_fig1Placement] using minNoThreeInALine_le_card hgood

/-- Good placement of $9$ queens on the centered $5 \times 5$ board `centeredBoard 2` with unique
lonely queen `(0, 2)`. -/
@[expose] def fig2Placement : Finset (ℤ × ℤ) :=
  {(-2, -2), (2, -2), (-1, -1), (1, -1), (-1, 0), (1, 0), (-2, 1), (2, 1), (0, 2)}

@[simp] theorem card_fig2Placement : fig2Placement.card = 9 := by decide

/-- `fig2Placement` is a good placement on `centeredBoard 2`. -/
theorem isGoodPlacement_fig2Placement : IsGoodPlacement (centeredBoard 2) fig2Placement := by
  rw [← coe_centeredBoardFinset, isGoodPlacement_finset_iff]
  decide

/-- `fig2Placement` has unique lonely queen `(0, 2)` in the topmost row. -/
theorem lonelyQueensFinset_fig2Placement : lonelyQueensFinset fig2Placement = {(0, 2)} := by decide

/-- Optimal size-$6$ good placement on `centeredBoard 2`, witnessing $m_3(5) \le 6$. -/
@[expose] def goodPlacement5Card6 : Finset (ℤ × ℤ) :=
  {(-2, -2), (-2, -1), (-1, -2), (-1, 0), (0, -1), (0, 0)}

@[simp] theorem card_goodPlacement5Card6 : goodPlacement5Card6.card = 6 := by decide

/-- `goodPlacement5Card6` is a good placement on `centeredBoard 2`. -/
theorem isGoodPlacement_goodPlacement5Card6 :
    IsGoodPlacement (centeredBoard 2) goodPlacement5Card6 := by
  rw [← coe_centeredBoardFinset, isGoodPlacement_finset_iff]
  decide

/-- Upper bound $m_3(5) \le 6$ from `goodPlacement5Card6`. -/
theorem minNoThreeInALine_five_le_six : minNoThreeInALine 5 ≤ 6 := by
  let a : ℤ × ℤ := (3, 3)
  have hgood : IsGoodPlacement (squareBoard 5) (a +ᵥ goodPlacement5Card6) := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, squareBoard_two_mul_add_one_eq_vadd_centeredBoard,
      show ((↑(2 : ℕ) : ℤ) + 1, (↑(2 : ℕ) : ℤ) + 1) = a by rfl, isGoodPlacement_vadd]
    exact isGoodPlacement_goodPlacement5Card6
  simpa only [Finset.card_vadd_finset, card_goodPlacement5Card6] using
    minNoThreeInALine_le_card hgood

end Witnesses

end Papers.arxiv_2401_03119
