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
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Case 2 Polynomials, Linear System, and Counterexamples (`arXiv:2401.03119v1`, Section 3)

Formalizes the polynomials $f_1, f_2, f_3, f_4$, subleading $[x^{4k}y^{4k}]$ coefficients,
zero-sum Combinatorial Nullstellensatz vanishing, geometric intercept identities, and the
$8 \times 8$ homogeneous linear system in Section 3, Case 2 of Oh, Schmitt, and Wang
(`arXiv:2401.03119v1`, `No3_1mod4Case.tex`, lines 290–588:
`\label{eq:f1factor}`–`\label{collectedcoefficients}`, `\label{lonelylocation1}`–
`\label{eqn:slopesplus1B}`, and `\label{eqn:nullA}`).

## Main declarations

- **Case 2 configurations**: `IsCaseTwoConfig`, `isCaseTwoConfig_iff_all_slopes_covered`,
  `card_definedLinesFinset_of_card_slopeLines`, `IsCaseTwoConfig.image_rot90`.
- **Case 2 polynomials and coefficients**: `caseTwoPoly`, `totalDegree_caseTwoPoly_le`,
  `eval_boardCoord_caseTwoPoly_eq_zero`, `coeff_caseTwoPoly_vertical`,
  `coeff_caseTwoPoly_horizontal`, `coeff_caseTwoPoly_diagPos`, `coeff_caseTwoPoly_diagNeg`,
  `coeff_caseTwoPoly_eq_zero`.
- **Geometric and linear-system equations**: `sum_vertical_sub_horizontal_eq_diagPos`,
  `sum_vertical_add_horizontal_eq_diagNeg`, `caseTwoVec`, `omegaCoeff`, `omegaCoeff_ne_zero`,
  `caseTwoMatrix`, `paperCaseTwoMatrix`, `caseTwoMatrix_mulVec_eq_zero`,
  `caseTwoMatrix_mulVec_eq_zero_iff`, `paperCaseTwoMatrix_mulVec_eq_zero_iff`,
  `caseTwo_lonely_fst_eq`, `caseTwo_lonely_snd_eq`, `caseTwo_sum_fst_eq_zero`,
  `caseTwo_sum_snd_eq_zero`, `caseTwo_sum_intercept_eq_zero_of_lonely_zero`,
  `caseTwoVec_eq_zero_of_lonely_zero`.
- **Source-errata counterexamples**: `exists_counterexample_paper_f2_coeff` (refuting the printed
  $\gamma$-sum sign in `\label{f2coefficient}`, lines 377–380) and `cexPlacement9`,
  `cexPlacement9_counterexample` (witnessing the rank-$6$, $90^\circ$-invariant nullspace of the
  repaired matrix `caseTwoMatrix k` vs. `paperCaseTwoMatrix k`, line 544).
-/

public section

namespace Papers.arxiv_2401_03119

open Combinatorics.Chessboard MvPolynomial PaperLib.MvPolynomial
open scoped Matrix

/-! ### 1. Case 2 Configuration Predicate and Rotation Equivariance -/

/-- A Case 2 configuration on `centeredBoard (2 * k)`: a good placement `Q` of `4 * k + 1` queens
with unique lonely queen `q₀` and `2 * k` defined lines of each slope. -/
def IsCaseTwoConfig (k : ℕ) (Q : Finset (ℤ × ℤ)) (q₀ : ℤ × ℤ) : Prop :=
  IsGoodPlacement (centeredBoard (2 * k)) Q ∧ Q.card = 4 * k + 1 ∧
    lonelyQueensFinset Q = {q₀} ∧ ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k

lemma isCaseTwoConfig_def (k : ℕ) (Q : Finset (ℤ × ℤ)) (q₀ : ℤ × ℤ) :
    IsCaseTwoConfig k Q q₀ ↔ IsGoodPlacement (centeredBoard (2 * k)) Q ∧ Q.card = 4 * k + 1 ∧
      lonelyQueensFinset Q = {q₀} ∧ ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k := by rfl

lemma IsCaseTwoConfig.mem_lonelyQueensFinset {k : ℕ} {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (h : IsCaseTwoConfig k Q q₀) : q₀ ∈ lonelyQueensFinset Q := by
  rw [h.2.2.1]; exact Finset.mem_singleton_self q₀

private lemma IsCaseTwoConfig.card_sdiff_lonely {k : ℕ} {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (h : IsCaseTwoConfig k Q q₀) : Q.card - (lonelyQueensFinset Q).card = 4 * k := by
  rw [h.2.1, h.2.2.1, Finset.card_singleton]; omega

/-- Equivalence between `IsCaseTwoConfig` and every non-lonely queen of `Q` participating in a
defined line of each of the four slopes. -/
theorem isCaseTwoConfig_iff_all_slopes_covered (k : ℕ) (Q : Finset (ℤ × ℤ)) (q₀ : ℤ × ℤ) :
    IsCaseTwoConfig k Q q₀ ↔ IsGoodPlacement (centeredBoard (2 * k)) Q ∧ Q.card = 4 * k + 1 ∧
      lonelyQueensFinset Q = {q₀} ∧
      ∀ q ∈ Q \ lonelyQueensFinset Q, ∀ s : QueenSlope, ∃ L ∈ slopeLines Q s, L.Covers q := by
  rw [isCaseTwoConfig_def]
  refine and_congr_right fun hgood ↦ and_congr_right fun hcard ↦ and_congr_right fun hlon ↦ ?_
  have hno : NoThreeInALine (Q : Set (ℤ × ℤ)) := hgood.noThreeInALine
  have hlon_card : (lonelyQueensFinset Q).card = 1 := by rw [hlon, Finset.card_singleton]
  refine ⟨fun hs q hq s ↦ exists_slopeLine_covers_of_card_eq hno s
    (by rw [hcard, hlon_card, hs s]; omega) hq, fun hall s ↦ ?_⟩
  have heq := card_nonLonely_eq_two_mul_card_definedLinesSlope hno s (fun q hq ↦ hall q hq s)
  rw [hcard, hlon_card] at heq; omega

private lemma queenSlope_univ_eq :
    (Finset.univ : Finset QueenSlope) = {.vertical, .horizontal, .diagPos, .diagNeg} := by
  ext s; cases s <;> simp

/-- When each of the four slopes has `2 * k` defined lines, `Q` defines `8 * k` lines in total. -/
theorem card_definedLinesFinset_of_card_slopeLines {Q : Finset (ℤ × ℤ)} {k : ℕ}
    (hs : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k) :
    (definedLinesFinset Q).card = 8 * k := by
  rw [Finset.card_eq_sum_card_fiberwise (f := QueenLine.slope) (t := Finset.univ)
    (fun L _ ↦ Finset.mem_univ L.slope), queenSlope_univ_eq]
  simp only [← slopeLines_def, hs]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; omega

private lemma rot90_mk (s : QueenSlope) (c : ℤ) :
    (⟨s, c⟩ : QueenLine).rot90 = match s with
      | .vertical => ⟨.horizontal, c⟩ | .horizontal => ⟨.vertical, -c⟩
      | .diagPos => ⟨.diagNeg, c⟩ | .diagNeg => ⟨.diagPos, -c⟩ := by
  have h (q : ℤ × ℤ) :
      (⟨s, c⟩ : QueenLine).rot90.Covers q ↔ (⟨s, c⟩ : QueenLine).Covers (rot90Equiv.symm q) := by
    simpa only [← rot90Equiv_apply, rot90Equiv.apply_symm_apply] using
      QueenLine.rot90_covers_rot90 ⟨s, c⟩ (rot90Equiv.symm q)
  (cases s <;> refine QueenLine.ext_covers fun q ↦ ?_ <;> (rw [h q]; simp)); all_goals omega

private lemma slopeLines_image_rot90_eq (Q : Finset (ℤ × ℤ)) (s : QueenSlope) :
    slopeLines (Q.image rot90) s =
      (slopeLines Q (match s with
        | .vertical => .horizontal | .horizontal => .vertical
        | .diagPos => .diagNeg | .diagNeg => .diagPos)).image QueenLine.rot90 := by
  ext M; simp only [mem_slopeLines_iff, definedLinesFinset_image_rot90, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨t, c⟩, hL, rfl⟩, hs⟩
    exact ⟨⟨t, c⟩, ⟨hL, by rw [rot90_mk] at hs; cases t <;> cases s <;> simp_all⟩, rfl⟩
  · rintro ⟨⟨t, c⟩, ⟨hL, hts⟩, rfl⟩
    exact ⟨⟨⟨t, c⟩, hL, rfl⟩, by dsimp at hts; subst hts; rw [rot90_mk]; cases s <;> rfl⟩

private lemma rot90_queenLine_injective : Function.Injective QueenLine.rot90 := fun _ _ h ↦ by
  rw [← QueenLine.rot90Equiv_apply, ← QueenLine.rot90Equiv_apply] at h
  exact QueenLine.rot90Equiv.injective h

/-- Counter-clockwise $90^\circ$ rotation preserves `IsCaseTwoConfig`, sending `q₀` to `rot90 q₀`.
-/
theorem IsCaseTwoConfig.image_rot90 {k : ℕ} {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (h : IsCaseTwoConfig k Q q₀) : IsCaseTwoConfig k (Q.image rot90) (rot90 q₀) := by
  rw [isCaseTwoConfig_def] at h ⊢
  refine ⟨(isGoodPlacement_centeredBoard_image_rot90 (2 * k) Q).mpr h.1,
    by rw [Finset.card_image_of_injective Q rot90_injective, h.2.1],
    by rw [lonelyQueensFinset_image_rot90, h.2.2.1, Finset.image_singleton], fun s ↦ ?_⟩
  rw [slopeLines_image_rot90_eq, Finset.card_image_of_injective _ rot90_queenLine_injective,
    h.2.2.2]

/-! ### 2. Case 2 Polynomials $f_1, f_2, f_3, f_4$ and $[x^{4k} y^{4k}]$ Coefficients -/

/-- The Case 2 bivariate polynomial $f_s \in R[x, y]$ obtained by multiplying the product of all
defined lines of `Q` by the line of slope `s` through `q₀`. -/
noncomputable def caseTwoPoly (R : Type*) [CommRing R] (Q : Finset (ℤ × ℤ))
    (q₀ : ℤ × ℤ) (s : QueenSlope) : MvPolynomial (Fin 2) R :=
  (QueenLine.through s q₀).poly R * ∏ L ∈ definedLinesFinset Q, L.poly R

lemma caseTwoPoly_def (R : Type*) [CommRing R] (Q : Finset (ℤ × ℤ))
    (q₀ : ℤ × ℤ) (s : QueenSlope) : caseTwoPoly R Q q₀ s =
      (QueenLine.through s q₀).poly R * ∏ L ∈ definedLinesFinset Q, L.poly R := by rfl

private lemma through_notMem_definedLinesFinset {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hq₀ : q₀ ∈ lonelyQueensFinset Q) (s : QueenSlope) :
    QueenLine.through s q₀ ∉ definedLinesFinset Q :=
  fun hmem ↦ not_covers_of_mem_lonelyQueensFinset hq₀ hmem (QueenLine.through_covers_self s q₀)

/-- When each of the four slopes has `2 * k` defined lines, `caseTwoPoly R Q q₀ s` has total degree
at most `8 * k + 1`. -/
theorem totalDegree_caseTwoPoly_le (R : Type*) [CommRing R] {Q : Finset (ℤ × ℤ)}
    {k : ℕ} (hs : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k)
    (q₀ : ℤ × ℤ) (s : QueenSlope) : (caseTwoPoly R Q q₀ s).totalDegree ≤ 8 * k + 1 := by
  rw [caseTwoPoly_def]
  have hprod :
      (∏ L ∈ definedLinesFinset Q, L.poly R).totalDegree ≤ (definedLinesFinset Q).card := by
    simp only [QueenLine.poly_def]
    exact totalDegree_prod_sub_C_le (definedLinesFinset Q) (fun L ↦ L.slope.homogPoly R)
      (fun L ↦ (L.intercept : R)) fun L _ ↦ L.slope.totalDegree_homogPoly_le R
  calc
    ((QueenLine.through s q₀).poly R * ∏ L ∈ definedLinesFinset Q, L.poly R).totalDegree
      ≤ ((QueenLine.through s q₀).poly R).totalDegree +
          (∏ L ∈ definedLinesFinset Q, L.poly R).totalDegree := totalDegree_mul _ _
    _ ≤ 1 + (definedLinesFinset Q).card :=
          Nat.add_le_add ((QueenLine.through s q₀).totalDegree_poly_le R) hprod
    _ = 8 * k + 1 := by rw [card_definedLinesFinset_of_card_slopeLines hs]; omega

/-- Under `IsGoodPlacement B Q` with `lonelyQueensFinset Q = {q₀}`, `caseTwoPoly R Q q₀ s` vanishes
on every square `p ∈ B`. -/
theorem eval_boardCoord_caseTwoPoly_eq_zero (R : Type*) [CommRing R] {B : Set (ℤ × ℤ)}
    {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ} (hgood : IsGoodPlacement B Q)
    (hlon : lonelyQueensFinset Q = {q₀}) (s : QueenSlope) {p : ℤ × ℤ} (hp : p ∈ B) :
    eval (boardCoord R p) (caseTwoPoly R Q q₀ s) = 0 := by
  rw [caseTwoPoly_def, map_mul]
  rcases hgood.mem_lonely_or_exists_definedLine_covers hp with hmem | ⟨L, hL, hcov⟩
  · rw [hlon, Finset.mem_singleton] at hmem; subst hmem
    rw [(QueenLine.through s p).eval_boardCoord_poly_eq_zero_of_covers R
      (QueenLine.through_covers_self s p), zero_mul]
  · rw [prod_queenLine_poly_eval_eq_zero_of_covers R hL hcov, mul_zero]

private lemma degree_centralMonomial (k : ℕ) :
    (Finsupp.single (0 : Fin 2) (4 * k) + Finsupp.single (1 : Fin 2) (4 * k)).degree = 8 * k := by
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega

private def erasedWeight (R : Type*) [Ring R] (k : ℕ) (s t : QueenSlope) : R :=
  let a : R := (-1 : R) ^ k * ((2 * k).choose k : R)
  let b : R := (-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R)
  match s, t with
  | .vertical, .vertical | .horizontal, .horizontal | .diagPos, .vertical | .diagPos, .diagPos
  | .diagNeg, .vertical | .diagNeg, .horizontal | .diagNeg, .diagNeg => a
  | .diagPos, .horizontal => -a
  | .vertical, .diagPos | .vertical, .diagNeg | .horizontal, .diagNeg => b
  | .horizontal, .diagPos => -b
  | .vertical, .horizontal | .horizontal, .vertical | .diagPos, .diagNeg | .diagNeg, .diagPos => 0

private lemma card_filter_insert_through {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ} {k : ℕ}
    (hq₀ : q₀ ∈ lonelyQueensFinset Q) (hs : ∀ t : QueenSlope, (slopeLines Q t).card = 2 * k)
    (s t : QueenSlope) :
    ((insert (QueenLine.through s q₀) (definedLinesFinset Q)).filter
      (fun L ↦ L.slope = t)).card = if s = t then 2 * k + 1 else 2 * k := by
  rw [Finset.filter_insert]; simp only [QueenLine.slope_through, ← slopeLines_def]
  split_ifs with hst
  · subst hst; rw [Finset.card_insert_of_notMem (fun h ↦
      through_notMem_definedLinesFinset hq₀ s (mem_slopeLines_iff.mp h).1), hs s]
  · exact hs t

private lemma coeff_caseTwoPoly_eq_sum_erasedWeight (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ} (hq₀ : q₀ ∈ lonelyQueensFinset Q)
    (hs : ∀ t : QueenSlope, (slopeLines Q t).card = 2 * k) (s : QueenSlope) :
    (caseTwoPoly R Q q₀ s).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      -(((QueenLine.through s q₀).intercept : R) * erasedWeight R k s s +
        erasedWeight R k s .vertical * ∑ L ∈ slopeLines Q .vertical, (L.intercept : R) +
        erasedWeight R k s .horizontal * ∑ L ∈ slopeLines Q .horizontal, (L.intercept : R) +
        erasedWeight R k s .diagPos * ∑ L ∈ slopeLines Q .diagPos, (L.intercept : R) +
        erasedWeight R k s .diagNeg * ∑ L ∈ slopeLines Q .diagNeg, (L.intercept : R)) := by
  let S : Finset QueenLine := insert (QueenLine.through s q₀) (definedLinesFinset Q)
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)
  have hnotMem := through_notMem_definedLinesFinset hq₀ s
  have hd : d.degree + 1 = S.card := by
    rw [degree_centralMonomial, Finset.card_insert_of_notMem hnotMem,
      card_definedLinesFinset_of_card_slopeLines hs]
  rw [caseTwoPoly_def, ← Finset.prod_insert hnotMem]; simp only [QueenLine.poly_def]
  rw [coeff_prod_sub_C_of_degree_add_one S (fun L ↦ L.slope.homogPoly R)
    (fun L ↦ (L.intercept : R)) (fun L _ ↦ L.slope.isHomogeneous_homogPoly R) hd]
  congr 1
  have hw : ∀ r ∈ S,
      (∏ L ∈ S.erase r, L.slope.homogPoly R).coeff d = erasedWeight R k s r.slope := by
    intro r hr; rw [prod_queenLine_homogPoly_eq R (S.erase r)]
    simp only [card_filter_slope_erase S r hr]; dsimp only [S, d]
    simp only [card_filter_insert_through hq₀ hs s]
    cases s <;> cases hr_s : r.slope <;> simp only [erasedWeight, ↓reduceIte, reduceCtorEq,
      Nat.add_sub_cancel]
    exacts [coeff_f1_alpha R k, coeff_f1_beta R k, coeff_f1_gamma R k hk, coeff_f1_delta R k hk,
      coeff_f2_alpha R k, coeff_f2_beta R k, coeff_f2_gamma R k hk, coeff_f2_delta R k hk,
      coeff_f3_alpha R k hk, coeff_f3_beta R k hk, coeff_f3_gamma R k, coeff_f3_delta R k hk,
      coeff_f4_alpha R k hk, coeff_f4_beta R k hk, coeff_f4_gamma R k hk, coeff_f4_delta R k]
  rw [Finset.sum_congr rfl fun r hr ↦ by rw [hw r hr], Finset.sum_insert hnotMem,
    QueenLine.slope_through, ← Finset.sum_fiberwise_of_maps_to (s := definedLinesFinset Q)
      (t := Finset.univ) (g := QueenLine.slope) (fun L _ ↦ Finset.mem_univ L.slope),
    queenSlope_univ_eq]
  have hfib : ∀ t : QueenSlope,
      ∑ r ∈ (definedLinesFinset Q).filter (fun L ↦ L.slope = t),
        (r.intercept : R) * erasedWeight R k s r.slope =
        erasedWeight R k s t * ∑ r ∈ slopeLines Q t, (r.intercept : R) := by
    intro t; rw [← slopeLines_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [(mem_slopeLines_iff.mp hr).2, mul_comm]
  simp only [hfib]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

/-- Subleading $[x^{4k} y^{4k}]$ coefficient of $f_1 = \mathrm{caseTwoPoly}\;R\;Q\;q_0\;\infty$. -/
theorem coeff_caseTwoPoly_vertical (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ} (hq₀ : q₀ ∈ lonelyQueensFinset Q)
    (hs : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k) :
    (caseTwoPoly R Q q₀ .vertical).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      -((-1 : R) ^ k * ((2 * k).choose k : R) *
          ((q₀.1 : R) + ∑ L ∈ slopeLines Q .vertical, (L.intercept : R)) +
        (-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R) *
          ∑ L ∈ slopeLines Q .diagPos, (L.intercept : R) +
        (-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R) *
          ∑ L ∈ slopeLines Q .diagNeg, (L.intercept : R)) := by
  rw [coeff_caseTwoPoly_eq_sum_erasedWeight R hk hq₀ hs .vertical]
  simp only [erasedWeight, QueenLine.intercept_through_vertical]; ring

/-- Subleading $[x^{4k} y^{4k}]$ coefficient of $f_2 = \mathrm{caseTwoPoly}\;R\;Q\;q_0\;0$, with
$-(-1)^k \binom{2k - 1}{k - 1}$ on the positive-diagonal intercept sum inside the outer negation.
-/
theorem coeff_caseTwoPoly_horizontal (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ} (hq₀ : q₀ ∈ lonelyQueensFinset Q)
    (hs : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k) :
    (caseTwoPoly R Q q₀ .horizontal).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      -((-1 : R) ^ k * ((2 * k).choose k : R) *
          ((q₀.2 : R) + ∑ L ∈ slopeLines Q .horizontal, (L.intercept : R)) -
        (-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R) *
          ∑ L ∈ slopeLines Q .diagPos, (L.intercept : R) +
        (-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R) *
          ∑ L ∈ slopeLines Q .diagNeg, (L.intercept : R)) := by
  rw [coeff_caseTwoPoly_eq_sum_erasedWeight R hk hq₀ hs .horizontal]
  simp only [erasedWeight, QueenLine.intercept_through_horizontal]; ring

/-- Subleading $[x^{4k} y^{4k}]$ coefficient of $f_3 = \mathrm{caseTwoPoly}\;R\;Q\;q_0\;(+1)$. -/
theorem coeff_caseTwoPoly_diagPos (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ} (hq₀ : q₀ ∈ lonelyQueensFinset Q)
    (hs : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k) :
    (caseTwoPoly R Q q₀ .diagPos).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      -((-1 : R) ^ k * ((2 * k).choose k : R) *
          ∑ L ∈ slopeLines Q .vertical, (L.intercept : R) -
        (-1 : R) ^ k * ((2 * k).choose k : R) *
          ∑ L ∈ slopeLines Q .horizontal, (L.intercept : R) +
        (-1 : R) ^ k * ((2 * k).choose k : R) *
          ((q₀.1 - q₀.2 : R) + ∑ L ∈ slopeLines Q .diagPos, (L.intercept : R))) := by
  rw [coeff_caseTwoPoly_eq_sum_erasedWeight R hk hq₀ hs .diagPos]
  simp only [erasedWeight, QueenLine.intercept_through_diagPos, Int.cast_sub]; ring

/-- Subleading $[x^{4k} y^{4k}]$ coefficient of $f_4 = \mathrm{caseTwoPoly}\;R\;Q\;q_0\;(-1)$. -/
theorem coeff_caseTwoPoly_diagNeg (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ} (hq₀ : q₀ ∈ lonelyQueensFinset Q)
    (hs : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k) :
    (caseTwoPoly R Q q₀ .diagNeg).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      -((-1 : R) ^ k * ((2 * k).choose k : R) *
          ∑ L ∈ slopeLines Q .vertical, (L.intercept : R) +
        (-1 : R) ^ k * ((2 * k).choose k : R) *
          ∑ L ∈ slopeLines Q .horizontal, (L.intercept : R) +
        (-1 : R) ^ k * ((2 * k).choose k : R) *
          ((q₀.1 + q₀.2 : R) + ∑ L ∈ slopeLines Q .diagNeg, (L.intercept : R))) := by
  rw [coeff_caseTwoPoly_eq_sum_erasedWeight R hk hq₀ hs .diagNeg]
  simp only [erasedWeight, QueenLine.intercept_through_diagNeg, Int.cast_add]; ring

/-- Zero-sum Combinatorial Nullstellensatz vanishing: under `IsCaseTwoConfig k Q q₀`,
`[x^(4k) y^(4k)] (caseTwoPoly ℚ Q q₀ s) = 0` for all `s`. -/
theorem coeff_caseTwoPoly_eq_zero {k : ℕ} {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hcfg : IsCaseTwoConfig k Q q₀) (s : QueenSlope) :
    (caseTwoPoly ℚ Q q₀ s).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) = 0 := by
  refine coeff_eq_zero_of_eval_zero_Icc_neg (caseTwoPoly ℚ Q q₀ s)
    (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k))
    (by rw [degree_centralMonomial, Nat.add_comm 1]
        exact totalDegree_caseTwoPoly_le ℚ hcfg.2.2.2 q₀ s)
    (fun _ ↦ 2 * k) (fun i ↦ by fin_cases i <;> simp <;> omega) fun v hv ↦ ?_
  have hfun : (fun i : Fin 2 ↦ (v i : ℚ)) = boardCoord ℚ (v 0, v 1) := by
    funext i; fin_cases i <;> simp
  have hp : (v 0, v 1) ∈ centeredBoard (2 * k) := by
    rw [mem_centeredBoard_iff]
    exact ⟨(Finset.mem_Icc.mp (hv 0)).1, (Finset.mem_Icc.mp (hv 0)).2,
      (Finset.mem_Icc.mp (hv 1)).1, (Finset.mem_Icc.mp (hv 1)).2⟩
  rw [hfun]; exact eval_boardCoord_caseTwoPoly_eq_zero ℚ hcfg.1 hcfg.2.2.1 s hp

/-! ### 3. Geometric Intercept Identities -/

private lemma sum_nonLonely_slope {Q : Finset (ℤ × ℤ)} {k : ℕ}
    (hno : NoThreeInALine (Q : Set (ℤ × ℤ)))
    (hcard : Q.card - (lonelyQueensFinset Q).card = 4 * k)
    (hs : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k) (s : QueenSlope) :
    ∑ q ∈ Q \ lonelyQueensFinset Q, (QueenLine.through s q).intercept =
      2 * ∑ L ∈ slopeLines Q s, L.intercept :=
  sum_intercept_nonLonely_eq_two_mul_sum_definedLines hno s fun _ hq ↦
    exists_slopeLine_covers_of_card_eq hno s (by rw [hcard, hs s]; omega) hq

/-- Positive-diagonal intercept sum relation:
$\sum \alpha_i - \sum \beta_i - \sum \gamma_i = 0$. -/
theorem sum_vertical_sub_horizontal_eq_diagPos {Q : Finset (ℤ × ℤ)} {k : ℕ}
    (hno : NoThreeInALine (Q : Set (ℤ × ℤ)))
    (hcard : Q.card - (lonelyQueensFinset Q).card = 4 * k)
    (hs : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k) :
    ∑ L ∈ slopeLines Q .vertical, L.intercept - ∑ L ∈ slopeLines Q .horizontal, L.intercept -
      ∑ L ∈ slopeLines Q .diagPos, L.intercept = 0 := by
  have hv := sum_nonLonely_slope hno hcard hs .vertical
  have hh := sum_nonLonely_slope hno hcard hs .horizontal
  have hp := sum_nonLonely_slope hno hcard hs .diagPos
  simp only [QueenLine.intercept_through_vertical, QueenLine.intercept_through_horizontal,
    QueenLine.intercept_through_diagPos, Finset.sum_sub_distrib] at hv hh hp; omega

/-- Negative-antidiagonal intercept sum relation:
$\sum \alpha_i + \sum \beta_i - \sum \delta_i = 0$. -/
theorem sum_vertical_add_horizontal_eq_diagNeg {Q : Finset (ℤ × ℤ)} {k : ℕ}
    (hno : NoThreeInALine (Q : Set (ℤ × ℤ)))
    (hcard : Q.card - (lonelyQueensFinset Q).card = 4 * k)
    (hs : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k) :
    ∑ L ∈ slopeLines Q .vertical, L.intercept + ∑ L ∈ slopeLines Q .horizontal, L.intercept -
      ∑ L ∈ slopeLines Q .diagNeg, L.intercept = 0 := by
  have hv := sum_nonLonely_slope hno hcard hs .vertical
  have hh := sum_nonLonely_slope hno hcard hs .horizontal
  have hn := sum_nonLonely_slope hno hcard hs .diagNeg
  simp only [QueenLine.intercept_through_vertical, QueenLine.intercept_through_horizontal,
    QueenLine.intercept_through_diagNeg, Finset.sum_add_distrib] at hv hh hn; omega

/-! ### 4. The $8 \times 8$ Homogeneous Linear System and Unconditional Consequences -/

/-- The $8$-component vector
$(\alpha_0, \beta_0, \gamma_0, \delta_0, \sum \alpha_j, \sum \beta_j, \sum \gamma_j, \sum \delta_j)$
of lonely-queen intercepts and slope-intercept sums. -/
def caseTwoVec (R : Type*) [Ring R] (Q : Finset (ℤ × ℤ)) (q₀ : ℤ × ℤ) : Fin 8 → R :=
  ![(q₀.1 : R), (q₀.2 : R), (q₀.1 - q₀.2 : R), (q₀.1 + q₀.2 : R),
    ∑ L ∈ slopeLines Q .vertical, (L.intercept : R),
    ∑ L ∈ slopeLines Q .horizontal, (L.intercept : R),
    ∑ L ∈ slopeLines Q .diagPos, (L.intercept : R),
    ∑ L ∈ slopeLines Q .diagNeg, (L.intercept : R)]

lemma caseTwoVec_def (R : Type*) [Ring R] (Q : Finset (ℤ × ℤ)) (q₀ : ℤ × ℤ) :
    caseTwoVec R Q q₀ = ![(q₀.1 : R), (q₀.2 : R), (q₀.1 - q₀.2 : R), (q₀.1 + q₀.2 : R),
      ∑ L ∈ slopeLines Q .vertical, (L.intercept : R),
      ∑ L ∈ slopeLines Q .horizontal, (L.intercept : R),
      ∑ L ∈ slopeLines Q .diagPos, (L.intercept : R),
      ∑ L ∈ slopeLines Q .diagNeg, (L.intercept : R)] := by rfl

/-- Central signed binomial factor $\omega_k := (-1)^k \binom{2k}{k}$. -/
def omegaCoeff (k : ℕ) : ℚ := (-1 : ℚ) ^ k * ((2 * k).choose k : ℚ)

lemma omegaCoeff_def (k : ℕ) : omegaCoeff k = (-1 : ℚ) ^ k * ((2 * k).choose k : ℚ) := by rfl

/-- Nonvanishing of $\omega_k = (-1)^k \binom{2k}{k}$ for every `k : ℕ`. -/
theorem omegaCoeff_ne_zero (k : ℕ) : omegaCoeff k ≠ 0 :=
  mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (choose_two_mul_pos k).ne')

private lemma omegaCoeff_div_two_eq {k : ℕ} (hk : 1 ≤ k) :
    omegaCoeff k / 2 = (-1 : ℚ) ^ k * ((2 * k - 1).choose (k - 1) : ℚ) := by
  have hch : ((2 * k).choose k : ℚ) = 2 * ((2 * k - 1).choose (k - 1) : ℚ) := by
    exact_mod_cast two_mul_choose_two_mul_sub_one k hk
  rw [omegaCoeff_def, hch]; ring

/-- Repaired $8 \times 8$ coefficient matrix $A$ of Case 2, with entry
`(1, 6) = -(omegaCoeff k / 2)` matching `coeff_caseTwoPoly_horizontal`. -/
def caseTwoMatrix (k : ℕ) : Matrix (Fin 8) (Fin 8) ℚ :=
  let ω := omegaCoeff k
  ![![ω, 0, 0, 0, ω, 0, ω / 2, ω / 2], ![0, ω, 0, 0, 0, ω, -(ω / 2), ω / 2],
    ![0, 0, ω, 0, ω, -ω, ω, 0], ![0, 0, 0, ω, ω, ω, 0, ω],
    ![1, -1, -1, 0, 0, 0, 0, 0], ![1, 1, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, -1, -1, 0], ![0, 0, 0, 0, 1, 1, 0, -1]]

lemma caseTwoMatrix_def (k : ℕ) : caseTwoMatrix k =
    let ω := omegaCoeff k
    ![![ω, 0, 0, 0, ω, 0, ω / 2, ω / 2], ![0, ω, 0, 0, 0, ω, -(ω / 2), ω / 2],
      ![0, 0, ω, 0, ω, -ω, ω, 0], ![0, 0, 0, ω, ω, ω, 0, ω],
      ![1, -1, -1, 0, 0, 0, 0, 0], ![1, 1, 0, -1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, -1, -1, 0], ![0, 0, 0, 0, 1, 1, 0, -1]] := by rfl

/-- Unnegated $8 \times 8$ coefficient matrix carrying `omegaCoeff k / 2` at `(1, 6)`. -/
def paperCaseTwoMatrix (k : ℕ) : Matrix (Fin 8) (Fin 8) ℚ :=
  let ω := omegaCoeff k
  ![![ω, 0, 0, 0, ω, 0, ω / 2, ω / 2], ![0, ω, 0, 0, 0, ω, ω / 2, ω / 2],
    ![0, 0, ω, 0, ω, -ω, ω, 0], ![0, 0, 0, ω, ω, ω, 0, ω],
    ![1, -1, -1, 0, 0, 0, 0, 0], ![1, 1, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, -1, -1, 0], ![0, 0, 0, 0, 1, 1, 0, -1]]

lemma paperCaseTwoMatrix_def (k : ℕ) : paperCaseTwoMatrix k =
    let ω := omegaCoeff k
    ![![ω, 0, 0, 0, ω, 0, ω / 2, ω / 2], ![0, ω, 0, 0, 0, ω, ω / 2, ω / 2],
      ![0, 0, ω, 0, ω, -ω, ω, 0], ![0, 0, 0, ω, ω, ω, 0, ω],
      ![1, -1, -1, 0, 0, 0, 0, 0], ![1, 1, 0, -1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, -1, -1, 0], ![0, 0, 0, 0, 1, 1, 0, -1]] := by rfl

/-- Under `IsCaseTwoConfig k Q q₀` (`1 ≤ k`), `caseTwoVec ℚ Q q₀` lies in the nullspace of
`caseTwoMatrix k`. -/
theorem caseTwoMatrix_mulVec_eq_zero {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hcfg : IsCaseTwoConfig k Q q₀) : caseTwoMatrix k *ᵥ caseTwoVec ℚ Q q₀ = 0 := by
  have hq₀ := hcfg.mem_lonelyQueensFinset; have hs := hcfg.2.2.2
  have hv := coeff_caseTwoPoly_eq_zero hcfg .vertical
  rw [coeff_caseTwoPoly_vertical ℚ hk hq₀ hs, ← omegaCoeff_def, ← omegaCoeff_div_two_eq hk] at hv
  have hh := coeff_caseTwoPoly_eq_zero hcfg .horizontal
  rw [coeff_caseTwoPoly_horizontal ℚ hk hq₀ hs, ← omegaCoeff_def, ← omegaCoeff_div_two_eq hk] at hh
  have hp := coeff_caseTwoPoly_eq_zero hcfg .diagPos
  rw [coeff_caseTwoPoly_diagPos ℚ hk hq₀ hs, ← omegaCoeff_def] at hp
  have hn := coeff_caseTwoPoly_eq_zero hcfg .diagNeg
  rw [coeff_caseTwoPoly_diagNeg ℚ hk hq₀ hs, ← omegaCoeff_def] at hn
  have gp := congrArg (Int.cast : ℤ → ℚ)
    (sum_vertical_sub_horizontal_eq_diagPos hcfg.1.noThreeInALine hcfg.card_sdiff_lonely hs)
  have gn := congrArg (Int.cast : ℤ → ℚ)
    (sum_vertical_add_horizontal_eq_diagNeg hcfg.1.noThreeInALine hcfg.card_sdiff_lonely hs)
  push_cast at gp gn; funext i
  (fin_cases i <;>
    simp [caseTwoMatrix_def, caseTwoVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]);
    all_goals linarith

private lemma mulVec_row_eq {M : Matrix (Fin 8) (Fin 8) ℚ} {x : Fin 8 → ℚ} (h : M *ᵥ x = 0)
    (i : Fin 8) :
    M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 + M i 3 * x 3 +
      M i 4 * x 4 + M i 5 * x 5 + M i 6 * x 6 + M i 7 * x 7 = 0 := by
  simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Pi.zero_apply] using congrFun h i

private lemma cancel_omega {k : ℕ} {y : ℚ} (h : omegaCoeff k * y = 0) : y = 0 :=
  (mul_eq_zero.mp h).resolve_left (omegaCoeff_ne_zero k)

/-- Exact nullspace characterization of `caseTwoMatrix k`: rank $6$, with $2$-dimensional nullspace
parameterized freely by `(x 4, x 5)`. -/
theorem caseTwoMatrix_mulVec_eq_zero_iff (k : ℕ) (x : Fin 8 → ℚ) :
    caseTwoMatrix k *ᵥ x = 0 ↔
      x 0 = -2 * x 4 ∧ x 1 = -2 * x 5 ∧ x 2 = -2 * (x 4 - x 5) ∧
        x 3 = -2 * (x 4 + x 5) ∧ x 6 = x 4 - x 5 ∧ x 7 = x 4 + x 5 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1, hx2, hx3, hx6, hx7⟩ ↦ ?_⟩
  · have e0 : x 0 + x 4 + (x 6 + x 7) / 2 = 0 := cancel_omega (k := k)
      (by have z := mulVec_row_eq h 0; simp [caseTwoMatrix_def] at z; linarith)
    have e1 : x 1 + x 5 + (-x 6 + x 7) / 2 = 0 := cancel_omega (k := k)
      (by have z := mulVec_row_eq h 1; simp [caseTwoMatrix_def] at z; linarith)
    have e2 : x 2 + x 4 - x 5 + x 6 = 0 := cancel_omega (k := k)
      (by have z := mulVec_row_eq h 2; simp [caseTwoMatrix_def] at z; linarith)
    have e3 : x 3 + x 4 + x 5 + x 7 = 0 := cancel_omega (k := k)
      (by have z := mulVec_row_eq h 3; simp [caseTwoMatrix_def] at z; linarith)
    have e6 : x 4 - x 5 - x 6 = 0 := by
      have z := mulVec_row_eq h 6; simp [caseTwoMatrix_def] at z; linarith
    have e7 : x 4 + x 5 - x 7 = 0 := by
      have z := mulVec_row_eq h 7; simp [caseTwoMatrix_def] at z; linarith
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · funext i
    (fin_cases i <;> simp [caseTwoMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      hx0, hx1, hx2, hx3, hx6, hx7]); all_goals ring

/-- Exact nullspace characterization of `paperCaseTwoMatrix k`: the unnegated `(1, 6)` entry
collapses the nullspace to the $1$-dimensional span of `(1, 1, 0, 2, -1/2, -1/2, 0, -1)`. -/
theorem paperCaseTwoMatrix_mulVec_eq_zero_iff (k : ℕ) (x : Fin 8 → ℚ) :
    paperCaseTwoMatrix k *ᵥ x = 0 ↔
      x 0 = -x 7 ∧ x 1 = -x 7 ∧ x 2 = 0 ∧ x 3 = -2 * x 7 ∧
        x 4 = x 7 / 2 ∧ x 5 = x 7 / 2 ∧ x 6 = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6⟩ ↦ ?_⟩
  · have e0 : x 0 + x 4 + (x 6 + x 7) / 2 = 0 := cancel_omega (k := k)
      (by have z := mulVec_row_eq h 0; simp [paperCaseTwoMatrix_def] at z; linarith)
    have e1 : x 1 + x 5 + (x 6 + x 7) / 2 = 0 := cancel_omega (k := k)
      (by have z := mulVec_row_eq h 1; simp [paperCaseTwoMatrix_def] at z; linarith)
    have e2 : x 2 + x 4 - x 5 + x 6 = 0 := cancel_omega (k := k)
      (by have z := mulVec_row_eq h 2; simp [paperCaseTwoMatrix_def] at z; linarith)
    have e3 : x 3 + x 4 + x 5 + x 7 = 0 := cancel_omega (k := k)
      (by have z := mulVec_row_eq h 3; simp [paperCaseTwoMatrix_def] at z; linarith)
    have e4 : x 0 - x 1 - x 2 = 0 := by
      have z := mulVec_row_eq h 4; simp [paperCaseTwoMatrix_def] at z; linarith
    have e6 : x 4 - x 5 - x 6 = 0 := by
      have z := mulVec_row_eq h 6; simp [paperCaseTwoMatrix_def] at z; linarith
    have e7 : x 4 + x 5 - x 7 = 0 := by
      have z := mulVec_row_eq h 7; simp [paperCaseTwoMatrix_def] at z; linarith
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  · funext i
    (fin_cases i <;> simp [paperCaseTwoMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      hx0, hx1, hx2, hx3, hx4, hx5, hx6]); all_goals ring

/-- Unconditional horizontal coordinate identity for the lonely queen in Case 2:
`q₀.1 = -2 * ∑ L ∈ slopeLines Q .vertical, L.intercept`. -/
theorem caseTwo_lonely_fst_eq {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hcfg : IsCaseTwoConfig k Q q₀) : q₀.1 = -2 * ∑ L ∈ slopeLines Q .vertical, L.intercept := by
  have h := ((caseTwoMatrix_mulVec_eq_zero_iff k _).mp (caseTwoMatrix_mulVec_eq_zero hk hcfg)).1
  simp only [caseTwoVec_def, Matrix.cons_val_zero] at h
  exact Int.cast_injective (α := ℚ) (by push_cast; exact h)

/-- Unconditional vertical coordinate identity for the lonely queen in Case 2:
`q₀.2 = -2 * ∑ L ∈ slopeLines Q .horizontal, L.intercept`. -/
theorem caseTwo_lonely_snd_eq {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hcfg : IsCaseTwoConfig k Q q₀) : q₀.2 = -2 * ∑ L ∈ slopeLines Q .horizontal, L.intercept := by
  have h := ((caseTwoMatrix_mulVec_eq_zero_iff k _).mp (caseTwoMatrix_mulVec_eq_zero hk hcfg)).2.1
  simp only [caseTwoVec_def, Matrix.cons_val_one, Matrix.cons_val_zero] at h
  exact Int.cast_injective (α := ℚ) (by push_cast; exact h)

/-- Unconditional vanishing of the total $x$-coordinate sum $\sum_{q \in Q} q_1 = 0$ in Case 2. -/
theorem caseTwo_sum_fst_eq_zero {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hcfg : IsCaseTwoConfig k Q q₀) : ∑ q ∈ Q, q.1 = 0 := by
  have hsum := sum_nonLonely_slope hcfg.1.noThreeInALine hcfg.card_sdiff_lonely hcfg.2.2.2 .vertical
  simp only [QueenLine.intercept_through_vertical] at hsum
  have hsplit := Finset.sum_sdiff (lonelyQueensFinset_subset Q) (f := Prod.fst)
  rw [hsum, hcfg.2.2.1, Finset.sum_singleton, caseTwo_lonely_fst_eq hk hcfg] at hsplit; omega

/-- Unconditional vanishing of the total $y$-coordinate sum $\sum_{q \in Q} q_2 = 0$ in Case 2. -/
theorem caseTwo_sum_snd_eq_zero {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hcfg : IsCaseTwoConfig k Q q₀) : ∑ q ∈ Q, q.2 = 0 := by
  have hsum := sum_nonLonely_slope hcfg.1.noThreeInALine hcfg.card_sdiff_lonely
    hcfg.2.2.2 .horizontal
  simp only [QueenLine.intercept_through_horizontal] at hsum
  have hsplit := Finset.sum_sdiff (lonelyQueensFinset_subset Q) (f := Prod.snd)
  rw [hsum, hcfg.2.2.1, Finset.sum_singleton, caseTwo_lonely_snd_eq hk hcfg] at hsplit; omega

/-- When `q₀ = (0, 0)`, the intercept sum over `slopeLines Q s` vanishes for all four slopes `s`. -/
theorem caseTwo_sum_intercept_eq_zero_of_lonely_zero {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} (hcfg : IsCaseTwoConfig k Q (0, 0)) (s : QueenSlope) :
    ∑ L ∈ slopeLines Q s, L.intercept = 0 := by
  have hv := caseTwo_lonely_fst_eq hk hcfg; have hh := caseTwo_lonely_snd_eq hk hcfg
  have hp := sum_vertical_sub_horizontal_eq_diagPos hcfg.1.noThreeInALine hcfg.card_sdiff_lonely
    hcfg.2.2.2
  have hn := sum_vertical_add_horizontal_eq_diagNeg hcfg.1.noThreeInALine hcfg.card_sdiff_lonely
    hcfg.2.2.2
  cases s <;> omega

/-- When `q₀ = (0, 0)`, `caseTwoVec ℚ Q (0, 0) = 0`. -/
theorem caseTwoVec_eq_zero_of_lonely_zero {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} (hcfg : IsCaseTwoConfig k Q (0, 0)) : caseTwoVec ℚ Q (0, 0) = 0 := by
  have h0 : ∀ s : QueenSlope, ∑ L ∈ slopeLines Q s, (L.intercept : ℚ) = 0 := fun s ↦ by
    exact_mod_cast caseTwo_sum_intercept_eq_zero_of_lonely_zero hk hcfg s
  funext i; fin_cases i <;> simp [caseTwoVec_def, h0]

/-! ### 5. Compiling Counterexamples Refuting Eq. `\label{f2coefficient}` and Printed Matrix $A$ -/

/-- Elementary $k = 1$ algebraic counterexample over $\mathbb{Q}$ on distinct line intercepts
$\beta_0 = 0$, $\alpha = (1, -1)$, $\beta = (1, -1)$, $\gamma = (1, 0)$, $\delta = (0, -1)$: the
actual $[x^4 y^4]$ coefficient of $f_2$ is $-2$, whereas the unnegated $\gamma$-sum formula gives
$0$. -/
theorem exists_counterexample_paper_f2_coeff :
    ∃ (β₀ : ℤ) (α β γ δ : Fin 2 → ℤ),
      Function.Injective α ∧ Function.Injective β ∧
      Function.Injective γ ∧ Function.Injective δ ∧ (∀ i, β i ≠ β₀) ∧
      ((X 1 - C (β₀ : ℚ)) * ∏ j : Fin 2,
        ((X 0 - C (α j : ℚ)) * (X 1 - C (β j : ℚ)) *
          (X 0 - X 1 - C (γ j : ℚ)) * (X 0 + X 1 - C (δ j : ℚ))) :
        MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 4 + Finsupp.single 1 4) ≠
      (-1 : ℚ) ^ 1 * ((2 * 1).choose 1 : ℚ) * (-(β₀ : ℚ) + ∑ j : Fin 2, -(β j : ℚ)) +
        (-1 : ℚ) ^ 1 * ((2 * 1 - 1).choose (1 - 1) : ℚ) * (∑ j : Fin 2, -(γ j : ℚ)) +
        (-1 : ℚ) ^ 1 * ((2 * 1 - 1).choose (1 - 1) : ℚ) * (∑ j : Fin 2, -(δ j : ℚ)) := by
  have hinj : ∀ a b : ℤ, a ≠ b → Function.Injective ![a, b] := fun a b _ i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨0, ![1, -1], ![1, -1], ![1, 0], ![0, -1], hinj 1 (-1) (by decide),
    hinj 1 (-1) (by decide), hinj 1 0 (by decide), hinj 0 (-1) (by decide),
    by intro i; fin_cases i <;> decide, ?_⟩
  let S : Finset QueenLine :=
    {⟨.horizontal, 0⟩, ⟨.vertical, 1⟩, ⟨.vertical, -1⟩, ⟨.horizontal, 1⟩, ⟨.horizontal, -1⟩,
      ⟨.diagPos, 1⟩, ⟨.diagPos, 0⟩, ⟨.diagNeg, 0⟩, ⟨.diagNeg, -1⟩}
  have hprod : ((X 1 - C ((0 : ℤ) : ℚ)) * ∏ j : Fin 2,
      ((X 0 - C ((![1, -1] j : ℤ) : ℚ)) * (X 1 - C ((![1, -1] j : ℤ) : ℚ)) *
        (X 0 - X 1 - C ((![1, 0] j : ℤ) : ℚ)) * (X 0 + X 1 - C ((![0, -1] j : ℤ) : ℚ))) :
      MvPolynomial (Fin 2) ℚ) = ∏ L ∈ S, (L.slope.homogPoly ℚ - C (L.intercept : ℚ)) := by
    rw [Fin.prod_univ_two]; dsimp only [S]; repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    simp only [QueenSlope.homogPoly_vertical, QueenSlope.homogPoly_horizontal,
      QueenSlope.homogPoly_diagPos, QueenSlope.homogPoly_diagNeg, Matrix.cons_val_zero,
      Matrix.cons_val_one]; push_cast; ring
  have hc0 : S.card = 9 := by decide
  have hcv : (S.filter (fun L ↦ L.slope = .vertical)).card = 2 := by decide
  have hch : (S.filter (fun L ↦ L.slope = .horizontal)).card = 3 := by decide
  have hcp : (S.filter (fun L ↦ L.slope = .diagPos)).card = 2 := by decide
  have hcn : (S.filter (fun L ↦ L.slope = .diagNeg)).card = 2 := by decide
  have hd : (Finsupp.single (0 : Fin 2) 4 + Finsupp.single (1 : Fin 2) 4).degree + 1 = S.card := by
    rw [hc0]; exact congrArg (· + 1) (degree_centralMonomial 1)
  rw [hprod, coeff_prod_sub_C_of_degree_add_one S (fun L ↦ L.slope.homogPoly ℚ)
    (fun L ↦ (L.intercept : ℚ)) (fun L _ ↦ L.slope.isHomogeneous_homogPoly ℚ) hd]
  have hw : ∀ r ∈ S, (∏ L ∈ S.erase r, L.slope.homogPoly ℚ).coeff
      (Finsupp.single 0 4 + Finsupp.single 1 4) = erasedWeight ℚ 1 .horizontal r.slope := by
    intro r hr; rw [prod_queenLine_homogPoly_eq ℚ (S.erase r)]
    simp only [card_filter_slope_erase S r hr, hcv, hch, hcp, hcn]; cases hr_s : r.slope
    exacts [coeff_f2_alpha ℚ 1, coeff_f2_beta ℚ 1, coeff_f2_gamma ℚ 1 le_rfl,
      coeff_f2_delta ℚ 1 le_rfl]
  rw [Finset.sum_congr rfl fun r hr ↦ by rw [hw r hr]]; dsimp only [S]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, Fin.sum_univ_two]
  have c21 : ((2 * 1).choose 1 : ℚ) = 2 := by decide
  have c10 : ((2 * 1 - 1).choose (1 - 1) : ℚ) = 1 := by decide
  simp only [erasedWeight, c21, c10, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Placement of $9$ queens on `centeredBoard 4` ($9 \times 9$, $k = 2$) with no three in a line,
unique lonely queen `(-4, 4) ≠ (0, 0)`, and $4$ defined lines of each slope whose Case 2
polynomials $f_1, f_2, f_3, f_4$ (and those of its $90^\circ$ rotation) all have zero $[x^8 y^8]$
coefficient. -/
@[expose] def cexPlacement9 : Finset (ℤ × ℤ) :=
  {(-4, 4), (-1, -1), (-1, 0), (0, -2), (0, 1), (1, -2), (1, 1), (2, -1), (2, 0)}

theorem cexPlacement9_subset_centeredBoardFinset :
    cexPlacement9 ⊆ centeredBoardFinset 4 := by decide

theorem cexPlacement9_subset_centeredBoard :
    (cexPlacement9 : Set (ℤ × ℤ)) ⊆ centeredBoard 4 := by
  rw [← coe_centeredBoardFinset]
  exact Finset.coe_subset.mpr cexPlacement9_subset_centeredBoardFinset

@[simp] theorem card_cexPlacement9 : cexPlacement9.card = 9 := by decide

theorem noThreeInALine_cexPlacement9 : NoThreeInALine (cexPlacement9 : Set (ℤ × ℤ)) := by
  rw [noThreeInALine_finset_iff_forall_mem]; decide

theorem lonelyQueensFinset_cexPlacement9 :
    lonelyQueensFinset cexPlacement9 = {(-4, 4)} := by decide

theorem card_slopeLines_cexPlacement9 (s : QueenSlope) :
    (slopeLines cexPlacement9 s).card = 4 := by cases s <;> decide

private lemma sum_slopeLines_cexPlacement9 :
    (∑ L ∈ slopeLines cexPlacement9 .vertical, (L.intercept : ℚ) = 2) ∧
      (∑ L ∈ slopeLines cexPlacement9 .horizontal, (L.intercept : ℚ) = -2) ∧
      (∑ L ∈ slopeLines cexPlacement9 .diagPos, (L.intercept : ℚ) = 4) ∧
      (∑ L ∈ slopeLines cexPlacement9 .diagNeg, (L.intercept : ℚ) = 0) := by
  have h : (∑ L ∈ slopeLines cexPlacement9 .vertical, L.intercept = 2) ∧
      (∑ L ∈ slopeLines cexPlacement9 .horizontal, L.intercept = -2) ∧
      (∑ L ∈ slopeLines cexPlacement9 .diagPos, L.intercept = 4) ∧
      (∑ L ∈ slopeLines cexPlacement9 .diagNeg, L.intercept = 0) := by decide
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1,
    by exact_mod_cast h.2.2.1, by exact_mod_cast h.2.2.2⟩

private lemma coeff_caseTwoPoly_two_eq_zero {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hq₀ : q₀ ∈ lonelyQueensFinset Q) (hs : ∀ t : QueenSlope, (slopeLines Q t).card = 2 * 2)
    (hv : (q₀.1 : ℚ) = -2 * ∑ L ∈ slopeLines Q .vertical, (L.intercept : ℚ))
    (hh : (q₀.2 : ℚ) = -2 * ∑ L ∈ slopeLines Q .horizontal, (L.intercept : ℚ))
    (hp : ∑ L ∈ slopeLines Q .diagPos, (L.intercept : ℚ) =
      ∑ L ∈ slopeLines Q .vertical, (L.intercept : ℚ) -
        ∑ L ∈ slopeLines Q .horizontal, (L.intercept : ℚ))
    (hn : ∑ L ∈ slopeLines Q .diagNeg, (L.intercept : ℚ) =
      ∑ L ∈ slopeLines Q .vertical, (L.intercept : ℚ) +
        ∑ L ∈ slopeLines Q .horizontal, (L.intercept : ℚ))
    (s : QueenSlope) :
    (caseTwoPoly ℚ Q q₀ s).coeff (Finsupp.single 0 8 + Finsupp.single 1 8) = 0 := by
  have c42 : ((2 * 2).choose 2 : ℚ) = 6 := by decide
  have c31 : ((2 * 2 - 1).choose (2 - 1) : ℚ) = 3 := by decide
  change (caseTwoPoly ℚ Q q₀ s).coeff (Finsupp.single 0 (4 * 2) + Finsupp.single 1 (4 * 2)) = 0
  cases s
  · rw [coeff_caseTwoPoly_vertical ℚ (by decide) hq₀ hs, c42, c31, hv, hp, hn]; ring
  · rw [coeff_caseTwoPoly_horizontal ℚ (by decide) hq₀ hs, c42, c31, hh, hp, hn]; ring
  · rw [coeff_caseTwoPoly_diagPos ℚ (by decide) hq₀ hs, c42, hv, hh, hp]; ring
  · rw [coeff_caseTwoPoly_diagNeg ℚ (by decide) hq₀ hs, c42, hv, hh, hn]; ring

/-- All four Case 2 polynomials of `cexPlacement9` have vanishing $[x^8 y^8]$ coefficient. -/
theorem coeff_caseTwoPoly_cexPlacement9_eq_zero (s : QueenSlope) :
    (caseTwoPoly ℚ cexPlacement9 (-4, 4) s).coeff
      (Finsupp.single 0 8 + Finsupp.single 1 8) = 0 := by
  obtain ⟨hv, hh, hp, hn⟩ := sum_slopeLines_cexPlacement9
  exact coeff_caseTwoPoly_two_eq_zero
    (by rw [lonelyQueensFinset_cexPlacement9]; exact Finset.mem_singleton_self _)
    card_slopeLines_cexPlacement9 (by rw [hv]; norm_num) (by rw [hh]; norm_num)
    (by linarith) (by linarith) s

private def cexPlacement9Rot90 : Finset (ℤ × ℤ) :=
  {(-4, -4), (1, -1), (0, -1), (2, 0), (-1, 0), (2, 1), (-1, 1), (1, 2), (0, 2)}

private lemma cexPlacement9_image_rot90_eq : cexPlacement9.image rot90 = cexPlacement9Rot90 := by
  simp only [cexPlacement9, Finset.image_insert, Finset.image_singleton, rot90_def]; decide

private lemma sum_slopeLines_cexPlacement9Rot90 :
    lonelyQueensFinset cexPlacement9Rot90 = {(-4, -4)} ∧
      (∀ t : QueenSlope, (slopeLines cexPlacement9Rot90 t).card = 4) ∧
      (∑ L ∈ slopeLines cexPlacement9Rot90 .vertical, (L.intercept : ℚ) = 2) ∧
      (∑ L ∈ slopeLines cexPlacement9Rot90 .horizontal, (L.intercept : ℚ) = 2) ∧
      (∑ L ∈ slopeLines cexPlacement9Rot90 .diagPos, (L.intercept : ℚ) = 0) ∧
      (∑ L ∈ slopeLines cexPlacement9Rot90 .diagNeg, (L.intercept : ℚ) = 4) := by
  have h : (∑ L ∈ slopeLines cexPlacement9Rot90 .vertical, L.intercept = 2) ∧
      (∑ L ∈ slopeLines cexPlacement9Rot90 .horizontal, L.intercept = 2) ∧
      (∑ L ∈ slopeLines cexPlacement9Rot90 .diagPos, L.intercept = 0) ∧
      (∑ L ∈ slopeLines cexPlacement9Rot90 .diagNeg, L.intercept = 4) := by decide
  exact ⟨by decide, fun t ↦ by cases t <;> decide, by exact_mod_cast h.1,
    by exact_mod_cast h.2.1, by exact_mod_cast h.2.2.1, by exact_mod_cast h.2.2.2⟩

/-- All four Case 2 polynomials of the $90^\circ$-rotated placement `cexPlacement9.image rot90`
(with lonely queen `(-4, -4)`) also have vanishing $[x^8 y^8]$ coefficient. -/
theorem coeff_caseTwoPoly_cexPlacement9_rot90_eq_zero (s : QueenSlope) :
    (caseTwoPoly ℚ (cexPlacement9.image rot90) (-4, -4) s).coeff
      (Finsupp.single 0 8 + Finsupp.single 1 8) = 0 := by
  rw [cexPlacement9_image_rot90_eq]
  obtain ⟨hlon, hs, hv, hh, hp, hn⟩ := sum_slopeLines_cexPlacement9Rot90
  exact coeff_caseTwoPoly_two_eq_zero (by rw [hlon]; exact Finset.mem_singleton_self _) hs
    (by rw [hv]; norm_num) (by rw [hh]; norm_num) (by linarith) (by linarith) s

private lemma caseTwoVec_cexPlacement9_eq :
    caseTwoVec ℚ cexPlacement9 (-4, 4) = ![-4, 4, -8, 0, 2, -2, 4, 0] := by
  obtain ⟨hv, hh, hp, hn⟩ := sum_slopeLines_cexPlacement9
  funext i; (fin_cases i <;> simp [caseTwoVec_def, hv, hh, hp, hn]); norm_num

/-- `caseTwoVec ℚ cexPlacement9 (-4, 4)` lies in the nullspace of `caseTwoMatrix 2`. -/
theorem caseTwoMatrix_mulVec_cexPlacement9_eq_zero :
    caseTwoMatrix 2 *ᵥ caseTwoVec ℚ cexPlacement9 (-4, 4) = 0 := by
  rw [caseTwoVec_cexPlacement9_eq, caseTwoMatrix_mulVec_eq_zero_iff]; norm_num

/-- `caseTwoVec ℚ cexPlacement9 (-4, 4)` is NOT in the nullspace of `paperCaseTwoMatrix 2`. -/
theorem paperCaseTwoMatrix_mulVec_cexPlacement9_ne_zero :
    paperCaseTwoMatrix 2 *ᵥ caseTwoVec ℚ cexPlacement9 (-4, 4) ≠ 0 := by
  rw [caseTwoVec_cexPlacement9_eq, Ne, paperCaseTwoMatrix_mulVec_eq_zero_iff]; norm_num

/-- Bundled $9 \times 9$ (`k = 2`) counterexample on `centeredBoard 4`: `cexPlacement9` has size
$9$, `NoThreeInALine`, unique lonely queen `(-4, 4) ≠ (0, 0)`, $4$ defined lines per slope,
vanishing $[x^8 y^8]$ coefficients on all four Case 2 polynomials of `cexPlacement9` and of
`cexPlacement9.image rot90`, and lies in the nullspace of `caseTwoMatrix 2` while violating
`paperCaseTwoMatrix 2 *ᵥ x = 0`. -/
theorem cexPlacement9_counterexample :
    cexPlacement9 ⊆ centeredBoardFinset 4 ∧ cexPlacement9.card = 9 ∧
      NoThreeInALine (cexPlacement9 : Set (ℤ × ℤ)) ∧
      lonelyQueensFinset cexPlacement9 = {(-4, 4)} ∧
      (∀ s : QueenSlope, (slopeLines cexPlacement9 s).card = 4) ∧
      (∀ s : QueenSlope, (caseTwoPoly ℚ cexPlacement9 (-4, 4) s).coeff
        (Finsupp.single 0 8 + Finsupp.single 1 8) = 0) ∧
      lonelyQueensFinset (cexPlacement9.image rot90) = {(-4, -4)} ∧
      (∀ s : QueenSlope, (caseTwoPoly ℚ (cexPlacement9.image rot90) (-4, -4) s).coeff
        (Finsupp.single 0 8 + Finsupp.single 1 8) = 0) ∧
      caseTwoMatrix 2 *ᵥ caseTwoVec ℚ cexPlacement9 (-4, 4) = 0 ∧
      paperCaseTwoMatrix 2 *ᵥ caseTwoVec ℚ cexPlacement9 (-4, 4) ≠ 0 ∧
      ((-4 : ℤ), (4 : ℤ)) ≠ (0, 0) :=
  ⟨cexPlacement9_subset_centeredBoardFinset, card_cexPlacement9, noThreeInALine_cexPlacement9,
    lonelyQueensFinset_cexPlacement9, card_slopeLines_cexPlacement9,
    coeff_caseTwoPoly_cexPlacement9_eq_zero,
    by rw [cexPlacement9_image_rot90_eq]; exact sum_slopeLines_cexPlacement9Rot90.1,
    coeff_caseTwoPoly_cexPlacement9_rot90_eq_zero,
    caseTwoMatrix_mulVec_cexPlacement9_eq_zero,
    paperCaseTwoMatrix_mulVec_cexPlacement9_ne_zero, by decide⟩

end Papers.arxiv_2401_03119
