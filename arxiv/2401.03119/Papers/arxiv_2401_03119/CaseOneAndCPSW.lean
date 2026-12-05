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

public import Papers.arxiv_2401_03119.Symmetries
public import Papers.arxiv_2401_03119.LinearFactors
public import PaperLib.Combinatorics.Additive.ZeroSumGrid
public import Mathlib.Combinatorics.Nullstellensatz

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Case 1, CPSW Lower Bound, Base Case $n = 5$, and $4k + 3$ Remarks (`arXiv:2401.03119v1`)

Formalizes Alon's Combinatorial Nullstellensatz (Theorem 3), Nica's
Combinatorial Nullstellensatz for Zero-Sum Grids (Theorem 4), the
three-type line-padding construction, the full Cooper–Pikhurko–Schmitt–Warrington lower bound on
$m_3(n)$ for all $n \ge 1$ (Theorem 1), Case 1 of Theorem 2 in Section 3,
the unconditional $n = 5$ evaluation $m_3(5) = 6$ in Section 4.1, and the partial $n = 4k + 3$
lower bounds and central-monomial barrier in Section 4.2 of Oh, Schmitt, and Wang, *Repeatedly
applying the Combinatorial Nullstellensatz for Zero-sum Grids to Martin Gardner's minimum
no-3-in-a-line problem* (`arXiv:2401.03119v1`), all proved under standard Lean axioms.

## Main declarations

- **Combinatorial Nullstellensätze**: `alon_combinatorial_nullstellensatz` (Theorem 3),
  `nica_combinatorial_nullstellensatz_zeroSum` (Theorem 4).
- **Line-padding construction**: `exists_padded_queenLines`.
- **CPSW lower bound**: `cooper_pikhurko_schmitt_warrington` (Theorem 1).
- **Section 3, Case 1**: `caseOne_not_isGoodPlacement_of_slope_lt`,
  `caseOne_not_isGoodPlacement`, `four_mul_add_one_le_card_centeredBoard`,
  `four_mul_add_one_le_minNoThreeInALine`.
- **Section 4.1 ($n = 5$ base case)**: `five_le_card_nonLonely_of_all_slopes`,
  `card_ge_six_on_centeredBoard_two`, `minNoThreeInALine_five_eq_six`.
- **Section 4.2 ($n = 4k + 3$ remarks)**: `four_mul_add_four_le_card_of_diag_le`,
  `four_mul_add_four_le_card_of_two_le_lonely`, `coeff_four_mul_add_three_barrier_eq_zero`.

## Source correspondence

`No3_1mod4Case.tex` (`arXiv:2401.03119v1`):
- Section 1 (`\label{theorem:CPSW14}`,
  lines 171–224): `cooper_pikhurko_schmitt_warrington`, `alon_combinatorial_nullstellensatz`,
  `nica_combinatorial_nullstellensatz_zeroSum`.
- Section 3, Case 1 (`\label{eq:factor}`, lines 253–288): `exists_padded_queenLines`,
  `caseOne_not_isGoodPlacement_of_slope_lt`, `caseOne_not_isGoodPlacement`,
  `four_mul_add_one_le_card_centeredBoard`, `four_mul_add_one_le_minNoThreeInALine`.
- Section 4.1 (lines 198–200, 646): `five_le_card_nonLonely_of_all_slopes`,
  `card_ge_six_on_centeredBoard_two`, `minNoThreeInALine_five_eq_six`.
- Section 4.2 (`\label{eq:factorfor4k+3}`, lines 651–666):
  `four_mul_add_four_le_card_of_diag_le`, `four_mul_add_four_le_card_of_two_le_lonely`,
  `coeff_four_mul_add_three_barrier_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_03119

open Combinatorics.Chessboard MvPolynomial PaperLib.MvPolynomial

/-! ### 1. Combinatorial Nullstellensatz Statements (Theorems 3 and 4) -/

section Nullstellensatz

/-- **Alon's Combinatorial Nullstellensatz**: over an arbitrary field `F`, if
`f ∈ F[x_1, …, x_n]` has `f.totalDegree = ∑ i, t i`, nonzero `t`-coefficient, and
`t i < (S i).card` for each `i`, then `f` is nonzero at some grid point in `∏ i, S i`. -/
theorem alon_combinatorial_nullstellensatz {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (t : Fin n →₀ ℕ) (hdeg : f.totalDegree = t.degree)
    (hcoeff : f.coeff t ≠ 0) (S : Fin n → Finset F) (hS : ∀ i, t i < (S i).card) :
    ∃ s : Fin n → F, (∀ i, s i ∈ S i) ∧ eval s f ≠ 0 :=
  MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero f t hcoeff hdeg S hS

/-- **Nica's Combinatorial Nullstellensatz for Zero-Sum Grids**: over an arbitrary field `F`, if
`f ∈ F[x_1, …, x_n]` has `f.totalDegree = 1 + ∑ i, t i`, nonzero `t`-coefficient, and each `S i`
is a zero-sum subset of `F` with `t i < (S i).card`, then `f` is nonzero at some grid point in
`∏ i, S i`. -/
theorem nica_combinatorial_nullstellensatz_zeroSum {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (t : Fin n →₀ ℕ) (hdeg : f.totalDegree = 1 + t.degree)
    (hcoeff : f.coeff t ≠ 0) (S : Fin n → Finset F)
    (hzero : ∀ i, IsZeroSumSubset (S i)) (hS : ∀ i, t i < (S i).card) :
    ∃ s : Fin n → F, (∀ i, s i ∈ S i) ∧ eval s f ≠ 0 :=
  PaperLib.MvPolynomial.combinatorial_nullstellensatz_zeroSum f t hcoeff hdeg S hS hzero

end Nullstellensatz

/-! ### 2. Three-Type Line Padding and Round-Robin Assignment -/

section LinePadding

private lemma univ_queenSlope_eq :
    (Finset.univ : Finset QueenSlope) = {.vertical, .horizontal, .diagPos, .diagNeg} := by
  ext s
  cases s <;> simp

private lemma sum_queenSlope {M : Type*} [AddCommMonoid M] (f : QueenSlope → M) :
    ∑ s : QueenSlope, f s = f .vertical + f .horizontal + f .diagPos + f .diagNeg := by
  rw [univ_queenSlope_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ac_rfl

private lemma card_queenLine_eq_sum_slope (S : Finset QueenLine) :
    S.card = (S.filter (fun L ↦ L.slope = .vertical)).card +
      (S.filter (fun L ↦ L.slope = .horizontal)).card +
      (S.filter (fun L ↦ L.slope = .diagPos)).card +
      (S.filter (fun L ↦ L.slope = .diagNeg)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := QueenLine.slope) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), sum_queenSlope]

private lemma exists_superset_int_card_eq (I : Finset ℤ) {m : ℕ} (hm : I.card ≤ m) :
    ∃ J : Finset ℤ, I ⊆ J ∧ J.card = m := by
  let c₀ : ℤ := if h : I.Nonempty then I.max' h + 1 else 0
  have hlt : ∀ x ∈ I, x < c₀ := by
    intro x hx
    have hne : I.Nonempty := ⟨x, hx⟩
    simp only [c₀, hne, ↓reduceDIte]
    have hle := Finset.le_max' I x hx
    omega
  let extra : Finset ℤ := (Finset.range (m - I.card)).image (fun i : ℕ ↦ c₀ + (i : ℤ))
  have hdisj : Disjoint I extra := by
    rw [Finset.disjoint_right]
    intro x hx hxI
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have := hlt _ hxI
    omega
  have hinj : Function.Injective (fun i : ℕ ↦ c₀ + (i : ℤ)) := fun a b h ↦ by
    dsimp at h
    omega
  refine ⟨I ∪ extra, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    Finset.card_range]
  omega

private lemma exists_padded_single_slope (s : QueenSlope) (A : Finset QueenLine)
    (hslope : ∀ L ∈ A, L.slope = s) {m : ℕ} (hcard : A.card ≤ m) :
    ∃ P : Finset QueenLine, A ⊆ P ∧ (∀ L ∈ P, L.slope = s) ∧ P.card = m := by
  let I : Finset ℤ := A.image QueenLine.intercept
  obtain ⟨J, hIJ, hJcard⟩ := exists_superset_int_card_eq I (Finset.card_image_le.trans hcard)
  have hinj : Function.Injective (QueenLine.mk s) := fun _ _ h ↦ congrArg QueenLine.intercept h
  refine ⟨J.image (QueenLine.mk s), fun L hL ↦ ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨L.intercept, hIJ (Finset.mem_image_of_mem _ hL), ?_⟩
    exact QueenLine.ext (hslope L hL).symm rfl
  · intro L hL
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hL
    rfl
  · rw [Finset.card_image_of_injective _ hinj, hJcard]

/-- **Three-type line-padding construction**: given a good placement `Q` on `B`, target counts
`target : QueenSlope → ℕ`, and a slope assignment `assign` on lonely queens satisfying
`|slopeLines Q s| + |{q ∈ Q' | assign q = s}| ≤ target s` for all slopes `s`, there exists a finite
line set `S` containing `definedLinesFinset Q`, having exactly `target s` lines of each slope `s`,
and covering every square of `B`. -/
theorem exists_padded_queenLines {B : Set (ℤ × ℤ)} {Q : Finset (ℤ × ℤ)}
    (hQ : IsGoodPlacement B Q) (target : QueenSlope → ℕ) (assign : ℤ × ℤ → QueenSlope)
    (htarget : ∀ s : QueenSlope,
      (slopeLines Q s).card + ((lonelyQueensFinset Q).filter (fun q ↦ assign q = s)).card ≤
        target s) :
    ∃ S : Finset QueenLine,
      definedLinesFinset Q ⊆ S ∧
      (∀ s : QueenSlope, (S.filter (fun L ↦ L.slope = s)).card = target s) ∧
      S.card = target .vertical + target .horizontal + target .diagPos + target .diagNeg ∧
      ∀ p ∈ B, ∃ L ∈ S, L.Covers p := by
  let base (s : QueenSlope) : Finset QueenLine :=
    slopeLines Q s ∪
      ((lonelyQueensFinset Q).filter (fun q ↦ assign q = s)).image (QueenLine.through s)
  have hbase_slope : ∀ s : QueenSlope, ∀ L ∈ base s, L.slope = s := by
    intro s L hL
    rcases Finset.mem_union.mp hL with h1 | h2
    · exact (mem_slopeLines_iff.mp h1).2
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2
      exact QueenLine.slope_through s q
  have hbase_card : ∀ s : QueenSlope, (base s).card ≤ target s := fun s ↦
    (Finset.card_union_le _ _).trans
      ((Nat.add_le_add_left Finset.card_image_le _).trans (htarget s))
  choose P hbaseP hPslope hPcard using fun s ↦
    exists_padded_single_slope s (base s) (hbase_slope s) (hbase_card s)
  let S : Finset QueenLine := (Finset.univ : Finset QueenSlope).biUnion P
  have hfilter : ∀ s : QueenSlope, S.filter (fun L ↦ L.slope = s) = P s := by
    intro s
    ext L
    simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨s', hLs'⟩, hs⟩ ↦ ?_, fun hLs ↦ ⟨⟨s, hLs⟩, hPslope s L hLs⟩⟩
    have heq : s' = s := (hPslope s' L hLs').symm.trans hs
    exact heq ▸ hLs'
  have hsub : definedLinesFinset Q ⊆ S := by
    intro L hL
    refine Finset.mem_biUnion.mpr ⟨L.slope, Finset.mem_univ _, hbaseP L.slope ?_⟩
    exact Finset.mem_union_left _ (mem_slopeLines_iff.mpr ⟨hL, rfl⟩)
  have hscard : ∀ s : QueenSlope, (S.filter (fun L ↦ L.slope = s)).card = target s := by
    intro s
    rw [hfilter s, hPcard s]
  refine ⟨S, hsub, hscard, ?_, ?_⟩
  · rw [card_queenLine_eq_sum_slope, hscard, hscard, hscard, hscard]
  · intro p hpB
    rcases hQ.mem_lonely_or_exists_definedLine_covers hpB with hlon | ⟨L, hL, hcov⟩
    · refine ⟨QueenLine.through (assign p) p, ?_, QueenLine.through_covers_self _ p⟩
      refine Finset.mem_biUnion.mpr ⟨assign p, Finset.mem_univ _, hbaseP (assign p) ?_⟩
      refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
      exact Finset.mem_filter.mpr ⟨hlon, rfl⟩
    · exact ⟨L, hsub hL, hcov⟩

private lemma exists_assign_card_eq (A : Finset (ℤ × ℤ)) (slot : ℕ → QueenSlope) :
    ∃ assign : ℤ × ℤ → QueenSlope, ∀ t : QueenSlope,
      (A.filter (fun q ↦ assign q = t)).card =
        ((Finset.range A.card).filter (fun i ↦ slot i = t)).card := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ .vertical, fun _ ↦ by simp⟩
  | insert a s has ih =>
    obtain ⟨assign, hassign⟩ := ih
    refine ⟨Function.update assign a (slot s.card), fun t ↦ ?_⟩
    have hcongr : s.filter (fun q ↦ Function.update assign a (slot s.card) q = t) =
        s.filter (fun q ↦ assign q = t) :=
      Finset.filter_congr fun q hq ↦ by
        rw [Function.update_of_ne (fun h : q = a ↦ has (h ▸ hq))]
    rw [Finset.card_insert_of_notMem has, Finset.range_add_one, Finset.filter_insert,
      Finset.filter_insert, Function.update_self, hcongr]
    split_ifs with hst
    · rw [Finset.card_insert_of_notMem (fun h ↦ has (Finset.mem_filter.mp h).1),
        Finset.card_insert_of_notMem
          (fun h ↦ Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)),
        hassign t]
    · exact hassign t

private lemma card_filter_mod_four (n : ℕ) :
    ((Finset.range n).filter (fun i ↦ i % 4 = 0)).card = (n + 3) / 4 ∧
    ((Finset.range n).filter (fun i ↦ i % 4 = 1)).card = (n + 2) / 4 ∧
    ((Finset.range n).filter (fun i ↦ i % 4 = 2)).card = (n + 1) / 4 ∧
    ((Finset.range n).filter (fun i ↦ i % 4 = 3)).card = n / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnot (P : ℕ → Prop) [DecidablePred P] : n ∉ (Finset.range n).filter P :=
      fun h ↦ Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    simp only [Finset.range_add_one, Finset.filter_insert, apply_ite Finset.card,
      Finset.card_insert_of_notMem (hnot _), ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    exact ⟨by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega⟩

private lemma card_filter_mod_two (n : ℕ) :
    ((Finset.range n).filter (fun i ↦ i % 2 = 0)).card = (n + 1) / 2 ∧
    ((Finset.range n).filter (fun i ↦ i % 2 = 1)).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnot (P : ℕ → Prop) [DecidablePred P] : n ∉ (Finset.range n).filter P :=
      fun h ↦ Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    simp only [Finset.range_add_one, Finset.filter_insert, apply_ite Finset.card,
      Finset.card_insert_of_notMem (hnot _), ih.1, ih.2]
    exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩

private def slotVDHN (i : ℕ) : QueenSlope :=
  if i % 4 = 0 then .vertical
  else if i % 4 = 1 then .diagPos
  else if i % 4 = 2 then .horizontal
  else .diagNeg

private lemma exists_assign_vdhn (A : Finset (ℤ × ℤ)) :
    ∃ assign : ℤ × ℤ → QueenSlope,
      (A.filter (fun q ↦ assign q = .vertical)).card = (A.card + 3) / 4 ∧
      (A.filter (fun q ↦ assign q = .diagPos)).card = (A.card + 2) / 4 ∧
      (A.filter (fun q ↦ assign q = .horizontal)).card = (A.card + 1) / 4 ∧
      (A.filter (fun q ↦ assign q = .diagNeg)).card = A.card / 4 := by
  obtain ⟨assign, h⟩ := exists_assign_card_eq A slotVDHN
  obtain ⟨h0, h1, h2, h3⟩ := card_filter_mod_four A.card
  refine ⟨assign, ?_, ?_, ?_, ?_⟩
  · rw [h, ← h0]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [slotVDHN]; split_ifs <;> simp <;> omega)
  · rw [h, ← h1]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [slotVDHN]; split_ifs <;> simp <;> omega)
  · rw [h, ← h2]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [slotVDHN]; split_ifs <;> simp <;> omega)
  · rw [h, ← h3]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [slotVDHN]; split_ifs <;> simp <;> omega)

private def slotVHDN (i : ℕ) : QueenSlope :=
  if i % 4 = 0 then .vertical
  else if i % 4 = 1 then .horizontal
  else if i % 4 = 2 then .diagPos
  else .diagNeg

private lemma exists_assign_vhdn (A : Finset (ℤ × ℤ)) :
    ∃ assign : ℤ × ℤ → QueenSlope,
      (A.filter (fun q ↦ assign q = .vertical)).card = (A.card + 3) / 4 ∧
      (A.filter (fun q ↦ assign q = .horizontal)).card = (A.card + 2) / 4 ∧
      (A.filter (fun q ↦ assign q = .diagPos)).card = (A.card + 1) / 4 ∧
      (A.filter (fun q ↦ assign q = .diagNeg)).card = A.card / 4 := by
  obtain ⟨assign, h⟩ := exists_assign_card_eq A slotVHDN
  obtain ⟨h0, h1, h2, h3⟩ := card_filter_mod_four A.card
  refine ⟨assign, ?_, ?_, ?_, ?_⟩
  · rw [h, ← h0]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [slotVHDN]; split_ifs <;> simp <;> omega)
  · rw [h, ← h1]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [slotVHDN]; split_ifs <;> simp <;> omega)
  · rw [h, ← h2]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [slotVHDN]; split_ifs <;> simp <;> omega)
  · rw [h, ← h3]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [slotVHDN]; split_ifs <;> simp <;> omega)

private def slotVH (i : ℕ) : QueenSlope :=
  if i % 2 = 0 then .vertical else .horizontal

private lemma exists_assign_vh (A : Finset (ℤ × ℤ)) :
    ∃ assign : ℤ × ℤ → QueenSlope,
      (A.filter (fun q ↦ assign q = .vertical)).card = (A.card + 1) / 2 ∧
      (A.filter (fun q ↦ assign q = .horizontal)).card = A.card / 2 ∧
      (A.filter (fun q ↦ assign q = .diagPos)).card = 0 ∧
      (A.filter (fun q ↦ assign q = .diagNeg)).card = 0 := by
  obtain ⟨assign, h⟩ := exists_assign_card_eq A slotVH
  obtain ⟨h0, h1⟩ := card_filter_mod_two A.card
  refine ⟨assign, ?_, ?_, ?_, ?_⟩
  · rw [h, ← h0]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [slotVH]; split_ifs <;> simp <;> omega)
  · rw [h, ← h1]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [slotVH]; split_ifs <;> simp <;> omega)
  · rw [h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; simp only [slotVH]; split_ifs <;> simp
  · rw [h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; simp only [slotVH]; split_ifs <;> simp

/-- Common Combinatorial Nullstellensatz contradiction engine over `ℚ`: if `S` covers `I ×ˢ I`,
`S.card = 2 * d`, `[x^d y^d] ∏_{L ∈ S} L.slope.homogPoly ℚ ≠ 0`, and `d < I.card`, we get a
contradiction. -/
private lemma false_of_covering_queenLines_coeff_ne_zero {B : Set (ℤ × ℤ)} (I : Finset ℤ)
    (hIB : ∀ x ∈ I, ∀ y ∈ I, (x, y) ∈ B) {S : Finset QueenLine}
    (hcov : ∀ p ∈ B, ∃ L ∈ S, L.Covers p) {d : ℕ} (hcard : S.card = 2 * d) (hdI : d < I.card)
    (hcoeff0 : (∏ L ∈ S, L.slope.homogPoly ℚ).coeff
      (Finsupp.single 0 d + Finsupp.single 1 d) ≠ 0) :
    False := by
  let t : Fin 2 →₀ ℕ := Finsupp.single 0 d + Finsupp.single 1 d
  have htdeg : t.degree = 2 * d := by
    simp only [t, map_add, Finsupp.degree_single]
    omega
  let f : MvPolynomial (Fin 2) ℚ := ∏ L ∈ S, L.poly ℚ
  have hf_eq : f = ∏ L ∈ S, (L.slope.homogPoly ℚ - C (L.intercept : ℚ)) :=
    Finset.prod_congr rfl fun L _ ↦ L.poly_def ℚ
  have hcoeff : f.coeff t ≠ 0 := by
    rw [hf_eq, coeff_prod_sub_C_of_card_le S (fun L ↦ L.slope.homogPoly ℚ)
      (fun L ↦ (L.intercept : ℚ)) (fun L _ ↦ L.slope.totalDegree_homogPoly_le ℚ)
      (by omega : S.card ≤ t.degree)]
    exact hcoeff0
  have hdeg_le : f.totalDegree ≤ t.degree := by
    rw [hf_eq, htdeg, ← hcard]
    exact totalDegree_prod_sub_C_le S (fun L ↦ L.slope.homogPoly ℚ)
      (fun L ↦ (L.intercept : ℚ)) (fun L _ ↦ L.slope.totalDegree_homogPoly_le ℚ)
  have hdeg_ge : t.degree ≤ f.totalDegree := by
    have hmem : t ∈ f.support := mem_support_iff.mpr hcoeff
    calc
      t.degree = t.sum fun _ e ↦ e := by rw [Finsupp.degree_apply]; rfl
      _ ≤ f.totalDegree := le_totalDegree hmem
  let G : Fin 2 → Finset ℚ := fun _ ↦ I.image (Int.cast : ℤ → ℚ)
  have hG : ∀ i : Fin 2, t i < (G i).card := by
    intro i
    rw [Finset.card_image_of_injective I Int.cast_injective]
    match i with
    | ⟨0, _⟩ => simpa [t] using hdI
    | ⟨1, _⟩ => simpa [t] using hdI
  obtain ⟨s, hsG, hsne⟩ :=
    alon_combinatorial_nullstellensatz f t (le_antisymm hdeg_le hdeg_ge) hcoeff G hG
  obtain ⟨x, hxI, hx⟩ := Finset.mem_image.mp (hsG 0)
  obtain ⟨y, hyI, hy⟩ := Finset.mem_image.mp (hsG 1)
  obtain ⟨L, hLS, hLcov⟩ := hcov (x, y) (hIB x hxI y hyI)
  have hs_eq : s = boardCoord ℚ (x, y) :=
    funext (Fin.forall_fin_two.mpr ⟨by rw [boardCoord_zero]; exact hx.symm,
      by rw [boardCoord_one]; exact hy.symm⟩)
  rw [hs_eq] at hsne
  exact hsne (prod_queenLine_poly_eval_eq_zero_of_covers ℚ hLS hLcov)

private lemma neg_one_pow_mul_natCast_ne_zero (m c : ℕ) (hc : 0 < c) :
    (-1 : ℚ) ^ m * (c : ℚ) ≠ 0 :=
  mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr hc.ne')

end LinePadding

/-! ### 3. Cooper–Pikhurko–Schmitt–Warrington Lower Bound (Theorem 1) -/

section CPSW

/-- **Cooper–Pikhurko–Schmitt–Warrington Theorem**: for every `n ≥ 1`, Gardner's minimum
no-3-in-a-line number `minNoThreeInALine n` is at least `n - 1` when `n % 4 = 3`, and at least `n`
otherwise. -/
theorem cooper_pikhurko_schmitt_warrington (n : ℕ) (hn : 1 ≤ n) :
    (if n % 4 = 3 then n - 1 else n) ≤ minNoThreeInALine n := by
  rw [le_minNoThreeInALine_iff]
  intro Q hQ
  let I : Finset ℤ := Finset.Icc (1 : ℤ) n
  have hIcard : I.card = n := by
    rw [Int.card_Icc]
    omega
  have hIB : ∀ x ∈ I, ∀ y ∈ I, (x, y) ∈ squareBoard n := by
    intro x hx y hy
    rw [Finset.mem_Icc] at hx hy
    rw [mem_squareBoard_iff]
    omega
  have hlon_le : (lonelyQueensFinset Q).card ≤ Q.card :=
    Finset.card_le_card (lonelyQueensFinset_subset Q)
  have hsl_v := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .vertical
  have hsl_h := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .horizontal
  have hsl_p := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .diagPos
  have hsl_n := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .diagNeg
  let k : ℕ := n / 4
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · -- Case `n = 4 * k` (`1 ≤ k`)
    have hn_eq : n = 4 * k := by omega
    have hk : 1 ≤ k := by omega
    simp only [show ¬ n % 4 = 3 by omega, ↓reduceIte]
    by_contra hlt
    obtain ⟨assign, hav, hap, hah, han⟩ := exists_assign_vdhn (lonelyQueensFinset Q)
    let target : QueenSlope → ℕ
      | .vertical => 2 * k
      | .horizontal => 2 * k - 1
      | .diagPos => 2 * k
      | .diagNeg => 2 * k - 1
    obtain ⟨S, -, hSslope, hScard, hScov⟩ := exists_padded_queenLines hQ target assign (by
      intro s; cases s <;> simp only [target, hav, hap, hah, han] <;> omega)
    refine false_of_covering_queenLines_coeff_ne_zero I hIB hScov (d := 4 * k - 1)
      (by simp only [target] at hScard; omega) (by omega) ?_
    rw [prod_queenLine_homogPoly_eq, hSslope .vertical, hSslope .horizontal,
      hSslope .diagPos, hSslope .diagNeg]
    simpa only [target] using (coeff_even_four_mul_queenHomog ℚ k hk).trans_ne
      (neg_one_pow_mul_natCast_ne_zero k _ (choose_two_mul_sub_one_pos k hk))
  · -- Case `n = 4 * k + 1`
    have hn_eq : n = 4 * k + 1 := by omega
    simp only [show ¬ n % 4 = 3 by omega, ↓reduceIte]
    by_contra hlt
    obtain ⟨assign, hav, hap, hah, han⟩ := exists_assign_vdhn (lonelyQueensFinset Q)
    let target : QueenSlope → ℕ := fun _ ↦ 2 * k
    obtain ⟨S, -, hSslope, hScard, hScov⟩ := exists_padded_queenLines hQ target assign (by
      intro s; cases s <;> simp only [target, hav, hap, hah, han] <;> omega)
    refine false_of_covering_queenLines_coeff_ne_zero I hIB hScov (d := 4 * k)
      (by simp only [target] at hScard; omega) (by omega) ?_
    rw [prod_queenLine_homogPoly_eq, hSslope .vertical, hSslope .horizontal,
      hSslope .diagPos, hSslope .diagNeg]
    simpa only [target, show 2 * k + 2 * k = 4 * k by omega] using
      (coeff_balanced_queenHomog ℚ (2 * k) k).trans_ne
        (neg_one_pow_mul_natCast_ne_zero k _ (choose_two_mul_pos k))
  · -- Case `n = 4 * k + 2`
    have hn_eq : n = 4 * k + 2 := by omega
    simp only [show ¬ n % 4 = 3 by omega, ↓reduceIte]
    by_contra hlt
    obtain ⟨assign, hav, hah, hap, han⟩ := exists_assign_vhdn (lonelyQueensFinset Q)
    let target : QueenSlope → ℕ
      | .vertical => 2 * k + 1
      | .horizontal => 2 * k + 1
      | .diagPos => 2 * k
      | .diagNeg => 2 * k
    obtain ⟨S, -, hSslope, hScard, hScov⟩ := exists_padded_queenLines hQ target assign (by
      intro s; cases s <;> simp only [target, hav, hah, hap, han] <;> omega)
    refine false_of_covering_queenLines_coeff_ne_zero I hIB hScov (d := 4 * k + 1)
      (by simp only [target] at hScard; omega) (by omega) ?_
    rw [prod_queenLine_homogPoly_eq, hSslope .vertical, hSslope .horizontal,
      hSslope .diagPos, hSslope .diagNeg]
    simpa only [target, show (2 * k + 1) + 2 * k = 4 * k + 1 by omega] using
      (coeff_balanced_queenHomog ℚ (2 * k + 1) k).trans_ne
        (neg_one_pow_mul_natCast_ne_zero k _ (choose_two_mul_pos k))
  · -- Case `n = 4 * k + 3`
    have hn_eq : n = 4 * k + 3 := by omega
    simp only [h3, ↓reduceIte]
    by_contra hlt
    obtain ⟨assign, hav, hah, hap, han⟩ := exists_assign_vhdn (lonelyQueensFinset Q)
    let target : QueenSlope → ℕ
      | .vertical => 2 * k + 2
      | .horizontal => 2 * k + 2
      | .diagPos => 2 * k
      | .diagNeg => 2 * k
    obtain ⟨S, -, hSslope, hScard, hScov⟩ := exists_padded_queenLines hQ target assign (by
      intro s; cases s <;> simp only [target, hav, hah, hap, han] <;> omega)
    refine false_of_covering_queenLines_coeff_ne_zero I hIB hScov (d := 4 * k + 2)
      (by simp only [target] at hScard; omega) (by omega) ?_
    rw [prod_queenLine_homogPoly_eq, hSslope .vertical, hSslope .horizontal,
      hSslope .diagPos, hSslope .diagNeg]
    simpa only [target, show (2 * k + 2) + 2 * k = 4 * k + 2 by omega] using
      (coeff_balanced_queenHomog ℚ (2 * k + 2) k).trans_ne
        (neg_one_pow_mul_natCast_ne_zero k _ (choose_two_mul_pos k))

end CPSW

/-! ### 4. Section 3, Case 1 on Centered $(4k + 1) \times (4k + 1)$ Boards -/

section CaseOne

private lemma card_centeredIcc (m : ℕ) : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
  rw [Int.card_Icc]
  omega

private lemma mem_centeredBoard_of_mem_Icc (m : ℕ) :
    ∀ x ∈ Finset.Icc (-(m : ℤ)) m, ∀ y ∈ Finset.Icc (-(m : ℤ)) m, (x, y) ∈ centeredBoard m := by
  intro x hx y hy
  rw [Finset.mem_Icc] at hx hy
  rw [mem_centeredBoard_iff]
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

/-- No good placement `Q` of size `≤ 4 * k + 1` on `centeredBoard (2 * k)` can satisfy
`Q.card < 4 * k + 1`, `(lonelyQueensFinset Q).card ≠ 1`, or `(slopeLines Q s).card < 2 * k` for
some slope `s`. -/
theorem caseOne_not_isGoodPlacement_of_slope_lt {k : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hcard : Q.card ≤ 4 * k + 1)
    (hcase : Q.card < 4 * k + 1 ∨ (lonelyQueensFinset Q).card ≠ 1 ∨
      ∃ s : QueenSlope, (slopeLines Q s).card < 2 * k) :
    False := by
  have hlon_le : (lonelyQueensFinset Q).card ≤ Q.card :=
    Finset.card_le_card (lonelyQueensFinset_subset Q)
  have hsl_v := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .vertical
  have hsl_h := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .horizontal
  have hsl_p := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .diagPos
  have hsl_n := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .diagNeg
  have hex_assign : ∃ assign : ℤ × ℤ → QueenSlope, ∀ s : QueenSlope,
      (slopeLines Q s).card + ((lonelyQueensFinset Q).filter (fun q ↦ assign q = s)).card ≤
        2 * k := by
    by_cases h12 : Q.card < 4 * k + 1 ∨ (lonelyQueensFinset Q).card ≠ 1
    · obtain ⟨assign, hav, hap, hah, han⟩ := exists_assign_vdhn (lonelyQueensFinset Q)
      refine ⟨assign, fun s ↦ ?_⟩
      cases s <;> simp only [hav, hap, hah, han] <;> omega
    · push Not at h12
      rcases hcase with hlt | hne | ⟨s₀, hs₀⟩
      · omega
      · exact False.elim (hne h12.2)
      · refine ⟨fun _ ↦ s₀, fun s ↦ ?_⟩
        by_cases hs : s₀ = s
        · subst hs
          rw [Finset.filter_true_of_mem (fun _ _ ↦ rfl), h12.2]
          omega
        · rw [Finset.filter_false_of_mem (fun _ _ ↦ hs), Finset.card_empty, add_zero]
          cases s <;> omega
  obtain ⟨assign, hassign⟩ := hex_assign
  obtain ⟨S, -, hSslope, hScard, hScov⟩ :=
    exists_padded_queenLines hQ (fun _ ↦ 2 * k) assign hassign
  refine false_of_covering_queenLines_coeff_ne_zero (Finset.Icc (-(↑(2 * k) : ℤ)) ↑(2 * k))
    (mem_centeredBoard_of_mem_Icc (2 * k)) hScov (d := 4 * k) (by omega)
    (by rw [card_centeredIcc]; omega) ?_
  rw [prod_queenLine_homogPoly_eq, hSslope .vertical, hSslope .horizontal,
    hSslope .diagPos, hSslope .diagNeg]
  simpa only [show 2 * k + 2 * k = 4 * k by omega] using
    (coeff_balanced_queenHomog ℚ (2 * k) k).trans_ne
      (neg_one_pow_mul_natCast_ne_zero k _ (choose_two_mul_pos k))

/-- No good placement `Q` of size at most `4 * k + 1` on `centeredBoard (2 * k)` can have
`Q.card < 4 * k + 1`, `(lonelyQueensFinset Q).card ≠ 1`, or a non-lonely queen missing one of the
four defined-line slope directions. -/
theorem caseOne_not_isGoodPlacement {k : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hcard : Q.card ≤ 4 * k + 1)
    (hcase : Q.card < 4 * k + 1 ∨ (lonelyQueensFinset Q).card ≠ 1 ∨
      ∃ q ∈ Q \ lonelyQueensFinset Q,
        ∃ s : QueenSlope, ¬ ∃ L ∈ slopeLines Q s, L.Covers q) :
    False := by
  refine caseOne_not_isGoodPlacement_of_slope_lt hQ hcard ?_
  rcases hcase with hlt | hne | ⟨q, hq, s, hnocov⟩
  · exact Or.inl hlt
  · exact Or.inr (Or.inl hne)
  · by_cases hlt : Q.card < 4 * k + 1
    · exact Or.inl hlt
    · by_cases hne : (lonelyQueensFinset Q).card ≠ 1
      · exact Or.inr (Or.inl hne)
      · push Not at hlt hne
        have hle := two_mul_card_definedLinesSlope_le hQ.noThreeInALine s
        refine Or.inr (Or.inr ⟨s, ?_⟩)
        by_contra hge
        have heq : Q.card - (lonelyQueensFinset Q).card = 2 * (slopeLines Q s).card := by omega
        exact hnocov (exists_slopeLine_covers_of_card_eq hQ.noThreeInALine s heq hq)

/-- Every good placement on `centeredBoard (2 * k)` has size at least `4 * k + 1`. -/
theorem four_mul_add_one_le_card_centeredBoard {k : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsGoodPlacement (centeredBoard (2 * k)) Q) :
    4 * k + 1 ≤ Q.card := by
  by_contra hlt
  push Not at hlt
  exact caseOne_not_isGoodPlacement hQ hlt.le (Or.inl hlt)

/-- Unconditional lower bound `4 * k + 1 ≤ minNoThreeInALine (4 * k + 1)` for all `k : ℕ`. -/
theorem four_mul_add_one_le_minNoThreeInALine (k : ℕ) :
    4 * k + 1 ≤ minNoThreeInALine (4 * k + 1) := by
  have h : 4 * k + 1 ≤ minNoThreeInALine (2 * (2 * k) + 1) :=
    (le_minNoThreeInALine_iff_centeredBoard (2 * k) (4 * k + 1)).mpr
      fun _ hQ ↦ four_mul_add_one_le_card_centeredBoard hQ
  simpa only [show 2 * (2 * k) + 1 = 4 * k + 1 by omega] using h

end CaseOne

/-! ### 5. Section 4.1: Unconditional Base Case $m_3(5) = 6$ -/

section BaseCaseFive

/-- If a non-lonely queen `q ∈ Q \ lonelyQueensFinset Q` lies on a defined line of every slope
`s : QueenSlope`, then `Q \ lonelyQueensFinset Q` contains at least `5` queens (`q` together with
at least one distinct partner queen along each of the four slopes). -/
theorem five_le_card_nonLonely_of_all_slopes {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ}
    (hq : q ∈ Q \ lonelyQueensFinset Q)
    (hcov : ∀ s : QueenSlope, ∃ L ∈ slopeLines Q s, L.Covers q) :
    5 ≤ (Q \ lonelyQueensFinset Q).card := by
  choose L hLs hLq using hcov
  have hpartner : ∀ s : QueenSlope,
      ∃ r ∈ (Q \ lonelyQueensFinset Q).erase q, (L s).Covers r := by
    intro s
    have hdef : IsDefinedLine (Q : Set (ℤ × ℤ)) (L s) :=
      mem_definedLinesFinset_iff.mp (mem_slopeLines_iff.mp (hLs s)).1
    rw [isDefinedLine_def] at hdef
    obtain ⟨u, huQ, v, hvQ, huv, hLu, hLv⟩ := hdef
    by_cases huq : u = q
    · refine ⟨v, Finset.mem_erase.mpr ⟨fun hvq ↦ huv (huq.trans hvq.symm), ?_⟩, hLv⟩
      exact mem_sdiff_lonelyQueensFinset_iff_exists_definedLine.mpr
        ⟨Finset.mem_coe.mp hvQ, L s, (mem_slopeLines_iff.mp (hLs s)).1, hLv⟩
    · refine ⟨u, Finset.mem_erase.mpr ⟨huq, ?_⟩, hLu⟩
      exact mem_sdiff_lonelyQueensFinset_iff_exists_definedLine.mpr
        ⟨Finset.mem_coe.mp huQ, L s, (mem_slopeLines_iff.mp (hLs s)).1, hLu⟩
  choose r hr_mem hLr using hpartner
  have hinj : Function.Injective r := by
    intro s₁ s₂ hrs
    have hne : q ≠ r s₁ := (Finset.mem_erase.mp (hr_mem s₁)).1.symm
    have hLeq : L s₁ = L s₂ :=
      QueenLine.eq_of_covers_two hne (hLq s₁) (hLr s₁) (hLq s₂) (hrs ▸ hLr s₂)
    calc
      s₁ = (L s₁).slope := (mem_slopeLines_iff.mp (hLs s₁)).2.symm
      _ = (L s₂).slope := congrArg QueenLine.slope hLeq
      _ = s₂ := (mem_slopeLines_iff.mp (hLs s₂)).2
  have hle : ((Finset.univ : Finset QueenSlope).image r).card ≤
      ((Q \ lonelyQueensFinset Q).erase q).card :=
    Finset.card_le_card (Finset.image_subset_iff.mpr fun s _ ↦ hr_mem s)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_queenSlope,
    Finset.card_erase_of_mem hq] at hle
  omega

/-- Every good placement on the centered $5 \times 5$ board `centeredBoard 2` has size at least
`6`. -/
theorem card_ge_six_on_centeredBoard_two {Q : Finset (ℤ × ℤ)}
    (hQ : IsGoodPlacement (centeredBoard 2) Q) :
    6 ≤ Q.card := by
  by_contra hlt
  have hcard : Q.card ≤ 4 * 1 + 1 := by omega
  have hQ' : IsGoodPlacement (centeredBoard (2 * 1)) Q := hQ
  by_cases hcase : Q.card < 4 * 1 + 1 ∨ (lonelyQueensFinset Q).card ≠ 1 ∨
      ∃ q ∈ Q \ lonelyQueensFinset Q, ∃ s : QueenSlope, ¬ ∃ L ∈ slopeLines Q s, L.Covers q
  · exact caseOne_not_isGoodPlacement hQ' hcard hcase
  · push Not at hcase
    obtain ⟨hge, hlon, hall⟩ := hcase
    have hdiff : (Q \ lonelyQueensFinset Q).card = 4 := by
      rw [Finset.card_sdiff_of_subset (lonelyQueensFinset_subset Q)]
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (Q \ lonelyQueensFinset Q).card)
    have h5 := five_le_card_nonLonely_of_all_slopes hq (hall q hq)
    omega

/-- Unconditional exact value $m_3(5) = 6$. -/
theorem minNoThreeInALine_five_eq_six : minNoThreeInALine 5 = 6 := by
  refine le_antisymm minNoThreeInALine_five_le_six ?_
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, le_minNoThreeInALine_iff_centeredBoard]
  exact fun _ hQ ↦ card_ge_six_on_centeredBoard_two hQ

end BaseCaseFive

/-! ### 6. Section 4.2: Partial Lower Bounds and Polynomial Barrier for $n = 4k + 3$ -/

section FourModThree

/-- Any good placement `Q` on `centeredBoard (2 * k + 1)` with at most `2 * k` defined lines in
each diagonal direction (`+1` and `-1`) has size `4 * k + 4 ≤ Q.card`. -/
theorem four_mul_add_four_le_card_of_diag_le {k : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsGoodPlacement (centeredBoard (2 * k + 1)) Q)
    (hpos : (slopeLines Q .diagPos).card ≤ 2 * k)
    (hneg : (slopeLines Q .diagNeg).card ≤ 2 * k) :
    4 * k + 4 ≤ Q.card := by
  by_contra hlt
  have hlon_le : (lonelyQueensFinset Q).card ≤ Q.card :=
    Finset.card_le_card (lonelyQueensFinset_subset Q)
  have hsl_v := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .vertical
  have hsl_h := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .horizontal
  obtain ⟨assign, hav, hah, hap, han⟩ := exists_assign_vh (lonelyQueensFinset Q)
  let target : QueenSlope → ℕ
    | .vertical => 2 * k + 2
    | .horizontal => 2 * k + 2
    | .diagPos => 2 * k
    | .diagNeg => 2 * k
  obtain ⟨S, -, hSslope, hScard, hScov⟩ := exists_padded_queenLines hQ target assign (by
    intro s; cases s <;> simp only [target, hav, hah, hap, han] <;> omega)
  refine false_of_covering_queenLines_coeff_ne_zero (Finset.Icc (-(↑(2 * k + 1) : ℤ)) ↑(2 * k + 1))
    (mem_centeredBoard_of_mem_Icc (2 * k + 1)) hScov (d := 4 * k + 2)
    (by simp only [target] at hScard; omega) (by rw [card_centeredIcc]; omega) ?_
  rw [prod_queenLine_homogPoly_eq, hSslope .vertical, hSslope .horizontal,
    hSslope .diagPos, hSslope .diagNeg]
  simpa only [target, show (2 * k + 2) + 2 * k = 4 * k + 2 by omega] using
    (coeff_balanced_queenHomog ℚ (2 * k + 2) k).trans_ne
      (neg_one_pow_mul_natCast_ne_zero k _ (choose_two_mul_pos k))

/-- Any good placement `Q` on `centeredBoard (2 * k + 1)` with `2 ≤ (lonelyQueensFinset Q).card`
satisfies `4 * k + 4 ≤ Q.card`. -/
theorem four_mul_add_four_le_card_of_two_le_lonely {k : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsGoodPlacement (centeredBoard (2 * k + 1)) Q)
    (hlon : 2 ≤ (lonelyQueensFinset Q).card) :
    4 * k + 4 ≤ Q.card := by
  by_contra hlt
  have hp := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .diagPos
  have hn := two_mul_card_definedLinesSlope_le hQ.noThreeInALine .diagNeg
  exact hlt (four_mul_add_four_le_card_of_diag_le hQ (by omega) (by omega))

/-- For any set `S` of queen lines containing `2 * k + 1` lines in each of the four slope
directions, the central top-degree monomial $x^{4k+2} y^{4k+2}$ has coefficient `0` in
`∏ L ∈ S, L.poly R` over any commutative ring `R`. -/
theorem coeff_four_mul_add_three_barrier_eq_zero (R : Type*) [CommRing R] {k : ℕ}
    {S : Finset QueenLine}
    (hS : ∀ s : QueenSlope, (S.filter (fun L ↦ L.slope = s)).card = 2 * k + 1) :
    (∏ L ∈ S, L.poly R).coeff (Finsupp.single 0 (4 * k + 2) + Finsupp.single 1 (4 * k + 2)) =
      0 := by
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (4 * k + 2) + Finsupp.single 1 (4 * k + 2)
  have hd : S.card ≤ d.degree := by
    rw [card_queenLine_eq_sum_slope, hS .vertical, hS .horizontal, hS .diagPos, hS .diagNeg]
    simp only [d, map_add, Finsupp.degree_single]
    omega
  change (∏ L ∈ S, L.poly R).coeff d = 0
  rw [Finset.prod_congr rfl (fun L _ ↦ L.poly_def R),
    coeff_prod_sub_C_of_card_le S (fun L ↦ L.slope.homogPoly R) (fun L ↦ (L.intercept : R))
      (fun L _ ↦ L.slope.totalDegree_homogPoly_le R) hd,
    prod_queenLine_homogPoly_eq, hS .vertical, hS .horizontal, hS .diagPos, hS .diagNeg]
  exact coeff_odd_balanced_queenHomog_eq_zero R k

end FourModThree

end Papers.arxiv_2401_03119
