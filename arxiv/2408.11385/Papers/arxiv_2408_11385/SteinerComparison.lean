module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2408_11385.Optimality
public import Papers.arxiv_2408_11385.SteinerTrees

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Comparison of Length-Minimizing LED Trees with Euclidean Steiner Trees

Geometric angle bounds, positive-cone interior characterization, sharp vertex-local dichotomy,
and counterexample for stationary and length-minimizing LED trees compared with fixed-topology
Euclidean Steiner trees (`arXiv:2408.11385v1`, `\label{secComparisonLEDSteiner}`) under standard
Lean axioms:

1. **Root-child angle lower bound (`2π / 3 ≤ angle u_i^L u_i^R`)**: at any stationary point `β`,
   `stationaryY leaves β (.root, b) = 1`; whenever `u_i^L ≠ -u_i^R` at an inner child `i` of
   `.root`, `cos ϱ = (1 / (1 + 1)) * cos ϑ ≤ 1 / 2` with `2 * ϱ = angle u_i^L u_i^R`; and
   unconditionally, `2 * Real.pi / 3 ≤ angle u_i^L u_i^R`.
2. **Relative interior cone and strict angle comparison (`ϑ < ϱ < π / 2`)**: at every locally
   forked non-root inner vertex `i` (`u_i^L ≠ u_i^U ∧ u_i^R ≠ u_i^U`, in particular under
   `IsProperlyForked`), `u_i^L, u_i^R` are linearly independent, `-u_i^U` is a strictly positive
   linear combination of `u_i^L` and `u_i^R`, and `ϑ < ϱ < Real.pi / 2`.
3. **Sharp vertex-local dichotomy and counterexample**: at any non-root inner vertex `i` of any
   stationary point, either `i` is locally forked (`u_i^L + u_i^R ≠ 0`, `ϑ < ϱ < Real.pi / 2`) or
   locally degenerate (`u_i^L + u_i^R = 0`, `angle u_i^L u_i^R = Real.pi`, and every nonzero
   hyperboloid tangent vector `w` with `⟪u_i^L - u_i^R, w⟫ = 0` is orthogonal to `u_i^L` and
   `-u_i^U`); an explicit regular length minimizer on `treeFour` witnesses `¬ IsProperlyForked`
   alongside a non-root vertex with `u_i^L + u_i^R ≠ 0`, `ϱ = Real.pi / 3`, and `ϑ = 0`.

## Main declarations

- `Papers.«arxiv-2408.11385».stationaryY_root_eq_one`,
  `Papers.«arxiv-2408.11385».cos_angle_uLeft_uBisector_eq`,
  `Papers.«arxiv-2408.11385».cos_halfAngle_eq_of_rootChild`,
  `Papers.«arxiv-2408.11385».cos_halfAngle_le_half_of_rootChild`,
  `Papers.«arxiv-2408.11385».cos_halfAngle_le_half_of_rootChild_of_isProperlyForked`,
  `Papers.«arxiv-2408.11385».two_pi_div_three_le_angle_of_rootChild`,
  `Papers.«arxiv-2408.11385».two_pi_div_three_le_angle_of_rootChild_of_isLengthMinimizer`.
- `Papers.«arxiv-2408.11385».locallyForked_iff_uLeft_ne_neg_uRight`,
  `Papers.«arxiv-2408.11385».neg_uUp_mem_strictCone_of_forked`,
  `Papers.«arxiv-2408.11385».neg_uUp_mem_strictCone_of_isProperlyForked`,
  `Papers.«arxiv-2408.11385».angle_neg_uUp_uBisector_lt_of_forked`,
  `Papers.«arxiv-2408.11385».angle_neg_uUp_uBisector_lt_of_isProperlyForked`,
  `Papers.«arxiv-2408.11385».angle_neg_uUp_uBisector_lt_of_isLengthMinimizer`.
- `Papers.«arxiv-2408.11385».stationary_vertex_degenerate_angles`,
  `Papers.«arxiv-2408.11385».stationary_vertex_angle_dichotomy`,
  `Papers.«arxiv-2408.11385».treeFour_not_properlyForked_minimizer`,
  `Papers.«arxiv-2408.11385».exists_not_properlyForked_minimizer_angle_ne_pi_div_two`.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secComparisonLEDSteiner}`, lines 914–927).

## Formalization notes

At Section 10 (`arXiv:2408.11385v1`, line 926), the text asserts that
if a length-minimizing LED tree is not properly forked, then `\varrho = \vartheta = \pi / 2`.
In fact, this property is vertex-local rather than tree-global: at any locally degenerate
non-root inner vertex (`u_i^L = u_i^U` or `u_i^R = u_i^U`, equivalently `u_i^L = -u_i^R`),
`u_i^L + u_i^R = 0`, the child angle is `\pi` (half-angle `\pi / 2`), and every nonzero
hyperboloid tangent vector satisfies angle `\pi / 2` with `u_i^L` and `-u_i^U`
(`stationary_vertex_angle_dichotomy`), whereas a regular length minimizer satisfying
`¬ IsProperlyForked` at one vertex can remain locally forked at another with `\varrho ≠ \pi / 2`
and `\vartheta ≠ \pi / 2` (`exists_not_properlyForked_minimizer_angle_ne_pi_div_two`).
-/

public section

namespace Papers.arxiv_2408_11385

open Finset InnerProductGeometry Set
open scoped BigOperators RealInnerProductSpace

/-! ### 1. Root-Child Angle Lower Bound `2π / 3 ≤ angle u_i^L u_i^R` -/

section RootChildAngleBound

variable {t : BinaryTree Unit} {n : ℕ}

private lemma norm_uUp_of_child {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    {p i : InnerVertex t} {b : Bool} (hch : child p b = Sum.inl i) :
    ‖uUp β i‖ = 1 :=
  norm_uUp hch (hpos (p, b))

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

/-- At any stationary point `β` on a non-nil tree `.node () l r`, the canonical KKT multiplier on
both root edges equals `1`. -/
theorem stationaryY_root_eq_one {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hstat : IsStationaryPoint leaves β) (b : Bool) :
    stationaryY leaves β (.root, b) = 1 := by
  have hpos := ((isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1).2.1
  obtain ⟨hKTy, hY, _⟩ := (isPaperKKT_iff_reduced _ _ hpos).1 (stationaryXY_isPaperKKT hstat)
  have hbal := (eqKTy_iff leaves β (stationaryY leaves β)).1 hKTy |>.1 .root (parentInner_root l r)
  have hsum := (eqY_iff (stationaryX leaves β) (stationaryY leaves β)).1 hY |>.1 .root
    (parentInner_root l r)
  rw [lemma1 hstat, smul_neg, ← neg_smul, ← add_smul] at hbal
  have huR_ne : uRight leaves β .root ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_uRight (hpos (.root, true))]; exact one_ne_zero)
  have hdiff := (smul_eq_zero.1 hbal).resolve_right huR_ne
  cases b <;> linarith

/-- General angle-cosine identity at any non-root inner vertex `i` (`child p b = Sum.inl i`) of
any stationary point `β` where `uLeft leaves β i ≠ -uRight leaves β i`:
`cos (angle u_i^L u_i^{LR}) = (y_{p, b} / (1 + y_{p, b})) * cos (angle (-u_i^U) u_i^{LR})`. -/
theorem cos_angle_uLeft_uBisector_eq
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) {p i : InnerVertex t} {b : Bool}
    (hch : child p b = Sum.inl i) (hopp : uLeft leaves β i ≠ -uRight leaves β i) :
    Real.cos (angle (uLeft leaves β i) (uBisector leaves β i)) =
      (stationaryY leaves β (p, b) / (1 + stationaryY leaves β (p, b))) *
        Real.cos (angle (-uUp β i) (uBisector leaves β i)) := by
  have hpos := ((isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1).2.1
  obtain ⟨hKTy, hY, _⟩ := (isPaperKKT_iff_reduced _ _ hpos).1 (stationaryXY_isPaperKKT hstat)
  have hbal := (eqKTy_iff leaves β (stationaryY leaves β)).1 hKTy |>.2 p i b hch
  have hsum := (eqY_iff (stationaryX leaves β) (stationaryY leaves β)).1 hY |>.2.2 p i b hch
  have hyU : 0 < stationaryY leaves β (p, b) := stationaryY_pos hstat (p, b)
  have hnL := norm_uLeft (hpos (i, false))
  have hnB := norm_uBisector hopp
  have hnU : ‖-uUp β i‖ = 1 := by rw [norm_neg]; exact norm_uUp_of_child hpos hch
  have heq := inner_uLeft_uBisector_eq_inner_uRight (hpos (i, false)) (hpos (i, true))
  have hdot := congrArg (fun v ↦ ⟪v, uBisector leaves β i⟫) hbal
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hdot
  rw [← heq, ← add_mul, hsum] at hdot
  have hcomb : (1 + stationaryY leaves β (p, b)) * ⟪uLeft leaves β i, uBisector leaves β i⟫ =
      stationaryY leaves β (p, b) * ⟪-uUp β i, uBisector leaves β i⟫ := by
    rw [inner_neg_left]; linarith
  rw [inner_eq_cos_angle_of_norm_eq_one hnL hnB,
    inner_eq_cos_angle_of_norm_eq_one hnU hnB] at hcomb
  field_simp [show 1 + stationaryY leaves β (p, b) ≠ 0 by linarith]
  linarith

/-- Root-child angle-cosine and double-angle identity: if `i` is an inner child of `.root` at a
stationary point `β` with `u_i^L ≠ -u_i^R`, then
`cos ϱ = (1 / (1 + 1)) * cos ϑ`, `ϱ = angle u_i^R u_i^{LR}`, and `2 * ϱ = angle u_i^L u_i^R`. -/
theorem cos_halfAngle_eq_of_rootChild {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hstat : IsStationaryPoint leaves β)
    {i : InnerVertex (.node () l r)} {b : Bool} (hch : child .root b = Sum.inl i)
    (hopp : uLeft leaves β i ≠ -uRight leaves β i) :
    let ϱ := angle (uLeft leaves β i) (uBisector leaves β i)
    let ϑ := angle (-uUp β i) (uBisector leaves β i)
    Real.cos ϱ = (1 / (1 + 1)) * Real.cos ϑ ∧
      ϱ = angle (uRight leaves β i) (uBisector leaves β i) ∧
      2 * ϱ = angle (uLeft leaves β i) (uRight leaves β i) := by
  have hpos := ((isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1).2.1
  have hcos := cos_angle_uLeft_uBisector_eq hstat hch hopp
  rw [stationaryY_root_eq_one hstat b] at hcos
  exact ⟨hcos, angle_uLeft_uBisector_eq_angle_uRight (hpos (i, false)) (hpos (i, true)),
    two_mul_angle_uLeft_uBisector (hpos (i, false)) (hpos (i, true)) hopp⟩

/-- Half-angle cosine bound `cos ϱ ≤ 1 / 2` at an inner child `i` of `.root` of a stationary point
`β` whenever `u_i^L ≠ -u_i^R`. -/
theorem cos_halfAngle_le_half_of_rootChild {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hstat : IsStationaryPoint leaves β)
    {i : InnerVertex (.node () l r)} {b : Bool} (hch : child .root b = Sum.inl i)
    (hopp : uLeft leaves β i ≠ -uRight leaves β i) :
    Real.cos (angle (uLeft leaves β i) (uBisector leaves β i)) ≤ 1 / 2 := by
  have hcos := (cos_halfAngle_eq_of_rootChild hstat hch hopp).1
  linarith [Real.cos_le_one (angle (-uUp β i) (uBisector leaves β i))]

/-- Half-angle cosine bound `cos ϱ ≤ 1 / 2` and `2 * ϱ = angle u_i^L u_i^R` at an inner child `i`
of `.root` of any properly forked stationary point `β`. -/
theorem cos_halfAngle_le_half_of_rootChild_of_isProperlyForked {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hpf : IsProperlyForked leaves β)
    {i : InnerVertex (.node () l r)} {b : Bool} (hch : child .root b = Sum.inl i) :
    Real.cos (angle (uLeft leaves β i) (uBisector leaves β i)) ≤ 1 / 2 ∧
      2 * angle (uLeft leaves β i) (uBisector leaves β i) =
        angle (uLeft leaves β i) (uRight leaves β i) := by
  have hi : parentInner i ≠ none := by rw [parentInner_child_eq_inl hch]; simp
  have hopp := lemma3 hpf hi
  have hstat := ((isProperlyForked_iff leaves β).1 hpf).1
  exact ⟨cos_halfAngle_le_half_of_rootChild hstat hch hopp,
    (cos_halfAngle_eq_of_rootChild hstat hch hopp).2.2⟩

/-- Unconditional root-child angle lower bound: at any stationary point `β` (whether properly
forked or not) and any inner child `i` of `.root`, `2π / 3 ≤ angle u_i^L u_i^R`. -/
theorem two_pi_div_three_le_angle_of_rootChild {l r : BinaryTree Unit} {n : ℕ}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hstat : IsStationaryPoint leaves β)
    {i : InnerVertex (.node () l r)} {b : Bool} (hch : child .root b = Sum.inl i) :
    2 * Real.pi / 3 ≤ angle (uLeft leaves β i) (uRight leaves β i) := by
  have hpos := ((isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1).2.1
  obtain ⟨hKTy, hY, _⟩ := (isPaperKKT_iff_reduced _ _ hpos).1 (stationaryXY_isPaperKKT hstat)
  have hbal := (eqKTy_iff leaves β (stationaryY leaves β)).1 hKTy |>.2 .root i b hch
  have hsum := (eqY_iff (stationaryX leaves β) (stationaryY leaves β)).1 hY |>.2.2 .root i b hch
  rw [stationaryY_root_eq_one hstat b] at hbal hsum
  set yL := stationaryY leaves β (i, false)
  set yR := stationaryY leaves β (i, true)
  have hL := norm_uLeft (hpos (i, false))
  have hR := norm_uRight (hpos (i, true))
  have hsq := congrArg (fun v ↦ ‖v‖ ^ 2)
    (show yL • uLeft leaves β i + yR • uRight leaves β i = -uUp β i by
      rw [one_smul] at hbal; exact eq_neg_of_add_eq_zero_left hbal)
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_neg, hL, hR, norm_uUp_of_child hpos hch,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right] at hsq
  have hprod_eq : 2 * (yL * yR) * (1 - ⟪uLeft leaves β i, uRight leaves β i⟫) = 3 := by
    nlinarith [hsum, hsq]
  have hprod_le : yL * yR ≤ 1 := by nlinarith [sq_nonneg (yL - yR), hsum]
  have hdp_nonneg : 0 ≤ 1 - ⟪uLeft leaves β i, uRight leaves β i⟫ := by
    have hsub := norm_sub_sq_real (uLeft leaves β i) (uRight leaves β i)
    rw [hL, hR] at hsub
    nlinarith [sq_nonneg ‖uLeft leaves β i - uRight leaves β i‖]
  have hcos_le : Real.cos (angle (uLeft leaves β i) (uRight leaves β i)) ≤
      Real.cos (2 * Real.pi / 3) := by
    rw [← inner_eq_cos_angle_of_norm_eq_one hL hR, cos_two_pi_div_three]
    nlinarith
  exact (Real.strictAntiOn_cos.le_iff_ge
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).1 hcos_le

/-- Root-child angle lower bound `2π / 3 ≤ angle u_i^L u_i^R` for any regular global length
minimizer `β`. -/
theorem two_pi_div_three_le_angle_of_rootChild_of_isLengthMinimizer {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hreg : IsRegular leaves β)
    (hmin : IsLengthMinimizer leaves β) {i : InnerVertex (.node () l r)} {b : Bool}
    (hch : child .root b = Sum.inl i) :
    2 * Real.pi / 3 ≤ angle (uLeft leaves β i) (uRight leaves β i) :=
  two_pi_div_three_le_angle_of_rootChild (isStationaryPoint_of_isLengthMinimizer hreg hmin) hch

end RootChildAngleBound

/-! ### 2. Relative Interior Cone and Strict Angle Bound `ϑ < ϱ < π / 2` -/

section ForkedConeAndAngles

variable {t : BinaryTree Unit} {n : ℕ}

private lemma linearIndependent_pair_of_unit {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) (hopp : u ≠ -v) :
    LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg0 : g 0 = 0 := by
    by_contra h0
    have huv : u = (-(g 1 / g 0)) • v := by
      apply smul_right_injective (M := EuclideanSpace ℝ (Fin n)) h0
      dsimp only
      rw [smul_smul, mul_neg, mul_div_cancel₀ _ h0, neg_smul]
      exact eq_neg_of_add_eq_zero_left hg
    have hnorm := (congrArg norm huv).symm
    rw [hu, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_eq (zero_le_one' ℝ)] at hnorm
    rcases hnorm with h1 | h1
    · exact hne (by rw [huv, h1, one_smul])
    · exact hopp (by rw [huv, h1, neg_one_smul])
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hg
    exact (smul_eq_zero.1 hg).resolve_right (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero))
  intro k
  fin_cases k <;> assumption

/-- At any non-root inner vertex `i` of a stationary point `β`, local non-degeneracy
`u_i^L ≠ u_i^U ∧ u_i^R ≠ u_i^U` is equivalent to `u_i^L ≠ -u_i^R`. -/
theorem locallyForked_iff_uLeft_ne_neg_uRight
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none) :
    (uLeft leaves β i ≠ uUp β i ∧ uRight leaves β i ≠ uUp β i) ↔
      uLeft leaves β i ≠ -uRight leaves β i := by
  simpa only [ne_eq, not_or] using
    (degenerate_vertex_iff_of_isStationaryPoint hstat hi).not

/-- At any locally forked non-root inner vertex `i` of a stationary point `β`, the child unit
vectors `u_i^L, u_i^R` are linearly independent and `-u_i^U` lies in the relative interior of
their positive cone: `∃ a b > 0, -u_i^U = a • u_i^L + b • u_i^R`. -/
theorem neg_uUp_mem_strictCone_of_forked
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none)
    (hLU : uLeft leaves β i ≠ uUp β i) (hRU : uRight leaves β i ≠ uUp β i) :
    LinearIndependent ℝ ![uLeft leaves β i, uRight leaves β i] ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        -uUp β i = a • uLeft leaves β i + b • uRight leaves β i := by
  obtain ⟨_, hpos, hdir⟩ := (isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1
  have hopp : uLeft leaves β i ≠ -uRight leaves β i :=
    (locallyForked_iff_uLeft_ne_neg_uRight hstat hi).1 ⟨hLU, hRU⟩
  refine ⟨linearIndependent_pair_of_unit (norm_uLeft (hpos (i, false)))
    (norm_uRight (hpos (i, true))) (hdir i) hopp, ?_⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨bp, _, hch⟩ := (parentEdge_eq_parentInner i).2 p hp
  obtain ⟨hKTy, _⟩ := (isPaperKKT_iff_reduced _ _ hpos).1 (stationaryXY_isPaperKKT hstat)
  have hbal := (eqKTy_iff leaves β (stationaryY leaves β)).1 hKTy |>.2 p i bp hch
  have hyL : 0 < stationaryY leaves β (i, false) := stationaryY_pos hstat (i, false)
  have hyR : 0 < stationaryY leaves β (i, true) := stationaryY_pos hstat (i, true)
  have hyU : 0 < stationaryY leaves β (p, bp) := stationaryY_pos hstat (p, bp)
  refine ⟨stationaryY leaves β (i, false) / stationaryY leaves β (p, bp),
    stationaryY leaves β (i, true) / stationaryY leaves β (p, bp),
    div_pos hyL hyU, div_pos hyR hyU, ?_⟩
  apply smul_right_injective (M := EuclideanSpace ℝ (Fin n)) hyU.ne'
  dsimp only
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hyU.ne', mul_div_cancel₀ _ hyU.ne',
    smul_neg]
  exact (eq_neg_of_add_eq_zero_left hbal).symm

/-- Relative-interior cone representation `-u_i^U = a • u_i^L + b • u_i^R` (`a, b > 0`) with
linearly independent `(u_i^L, u_i^R)` at every non-root inner vertex of a properly forked
stationary point `β`. -/
theorem neg_uUp_mem_strictCone_of_isProperlyForked
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none) :
    LinearIndependent ℝ ![uLeft leaves β i, uRight leaves β i] ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        -uUp β i = a • uLeft leaves β i + b • uRight leaves β i :=
  let ⟨hstat, hfork⟩ := (isProperlyForked_iff leaves β).1 hpf
  let ⟨_, hLU, hRU⟩ := hfork i hi
  neg_uUp_mem_strictCone_of_forked hstat hi hLU hRU

/-- Strict angle inequality `angle (-u_i^U) u_i^{LR} < angle u_i^L u_i^{LR} < π / 2` at any
locally forked non-root inner vertex `i` of a stationary point `β`. -/
theorem angle_neg_uUp_uBisector_lt_of_forked
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none)
    (hLU : uLeft leaves β i ≠ uUp β i) (hRU : uRight leaves β i ≠ uUp β i) :
    angle (-uUp β i) (uBisector leaves β i) < angle (uLeft leaves β i) (uBisector leaves β i) ∧
      angle (uLeft leaves β i) (uBisector leaves β i) < Real.pi / 2 := by
  have hpos := ((isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1).2.1
  have hopp : uLeft leaves β i ≠ -uRight leaves β i :=
    (locallyForked_iff_uLeft_ne_neg_uRight hstat hi).1 ⟨hLU, hRU⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨b, _, hch⟩ := (parentEdge_eq_parentInner i).2 p hp
  set ϱ := angle (uLeft leaves β i) (uBisector leaves β i)
  set ϑ := angle (-uUp β i) (uBisector leaves β i)
  have hw_pos : 0 < ‖uLeft leaves β i + uRight leaves β i‖ :=
    norm_pos_iff.2 fun h0 ↦ hopp (eq_neg_of_add_eq_zero_left h0)
  have hcosϱ_pos : 0 < Real.cos ϱ := by
    rw [← inner_eq_cos_angle_of_norm_eq_one (norm_uLeft (hpos (i, false))) (norm_uBisector hopp),
      inner_uLeft_uBisector (hpos (i, false)) (hpos (i, true))]
    positivity
  have hcos_eq := cos_angle_uLeft_uBisector_eq hstat hch hopp
  have hy_pos := stationaryY_pos hstat (p, b)
  have hfrac_pos : 0 < stationaryY leaves β (p, b) / (1 + stationaryY leaves β (p, b)) := by
    positivity
  have hfrac_lt : stationaryY leaves β (p, b) / (1 + stationaryY leaves β (p, b)) < 1 :=
    (div_lt_one (by linarith)).2 (by linarith)
  have hcosϑ_pos : 0 < Real.cos ϑ := by
    by_contra hle
    have hnonpos : Real.cos ϱ ≤ 0 := by
      rw [hcos_eq]
      exact mul_nonpos_of_nonneg_of_nonpos hfrac_pos.le (not_lt.1 hle)
    linarith
  have hcos_lt : Real.cos ϱ < Real.cos ϑ := by
    rw [hcos_eq]; exact mul_lt_of_lt_one_left hcosϑ_pos hfrac_lt
  have hϑ_lt_ϱ : ϑ < ϱ :=
    (Real.strictAntiOn_cos.lt_iff_gt ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩).1 hcos_lt
  have hϱ_lt : ϱ < Real.pi / 2 := by
    have hcos_pi2 : Real.cos (Real.pi / 2) < Real.cos ϱ := by
      rw [Real.cos_pi_div_two]; exact hcosϱ_pos
    exact (Real.strictAntiOn_cos.lt_iff_gt
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩).1 hcos_pi2
  exact ⟨hϑ_lt_ϱ, hϱ_lt⟩

/-- Strict angle inequality `angle (-u_i^U) u_i^{LR} < angle u_i^L u_i^{LR} < π / 2` at every
non-root inner vertex `i` of a properly forked stationary point `β`. -/
theorem angle_neg_uUp_uBisector_lt_of_isProperlyForked
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none) :
    angle (-uUp β i) (uBisector leaves β i) < angle (uLeft leaves β i) (uBisector leaves β i) ∧
      angle (uLeft leaves β i) (uBisector leaves β i) < Real.pi / 2 :=
  let ⟨hstat, hfork⟩ := (isProperlyForked_iff leaves β).1 hpf
  let ⟨_, hLU, hRU⟩ := hfork i hi
  angle_neg_uUp_uBisector_lt_of_forked hstat hi hLU hRU

/-- Strict angle inequality at a locally forked non-root inner vertex `i` of a regular global
length minimizer `β`. -/
theorem angle_neg_uUp_uBisector_lt_of_isLengthMinimizer
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hreg : IsRegular leaves β) (hmin : IsLengthMinimizer leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none)
    (hLU : uLeft leaves β i ≠ uUp β i) (hRU : uRight leaves β i ≠ uUp β i) :
    angle (-uUp β i) (uBisector leaves β i) < angle (uLeft leaves β i) (uBisector leaves β i) ∧
      angle (uLeft leaves β i) (uBisector leaves β i) < Real.pi / 2 :=
  angle_neg_uUp_uBisector_lt_of_forked (isStationaryPoint_of_isLengthMinimizer hreg hmin)
    hi hLU hRU

end ForkedConeAndAngles

/-! ### 3. Sharp Vertex-Local Dichotomy and Counterexample -/

section DichotomyAndCounterexample

variable {t : BinaryTree Unit} {n : ℕ}

private lemma angle_eq_pi_div_two_of_inner_zero {u w : EuclideanSpace ℝ (Fin n)}
    (hdot : ⟪u, w⟫ = 0) : angle u w = Real.pi / 2 := by
  have hcos : Real.cos (angle u w) = Real.cos (Real.pi / 2) := by
    rw [cos_angle, hdot, zero_div, Real.cos_pi_div_two]
  exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos

/-- Degenerate-vertex geometry at a non-root inner vertex `i` of a stationary point `β`: when
`u_i^L = u_i^U ∨ u_i^R = u_i^U` (equivalently `u_i^L = -u_i^R`), the sum `u_i^L + u_i^R`
vanishes, `angle u_i^L u_i^R = π`, and every nonzero vector `w` satisfying
`⟪u_i^L - u_i^R, w⟫ = 0` forms angle `π / 2` with both `u_i^L` and `-u_i^U`. -/
theorem stationary_vertex_degenerate_angles
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none)
    (hdeg : uLeft leaves β i = uUp β i ∨ uRight leaves β i = uUp β i) :
    uLeft leaves β i + uRight leaves β i = 0 ∧
      angle (uLeft leaves β i) (uRight leaves β i) = Real.pi ∧
      ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 → ⟪uLeft leaves β i - uRight leaves β i, w⟫ = 0 →
        angle (uLeft leaves β i) w = Real.pi / 2 ∧ angle (-uUp β i) w = Real.pi / 2 := by
  have hpos := ((isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1).2.1
  have hopp : uLeft leaves β i = -uRight leaves β i :=
    (degenerate_vertex_iff_of_isStationaryPoint hstat hi).1 hdeg
  have hsum : uLeft leaves β i + uRight leaves β i = 0 := by rw [hopp, neg_add_cancel]
  have hL := norm_uLeft (hpos (i, false))
  have hR := norm_uRight (hpos (i, true))
  have hang : angle (uLeft leaves β i) (uRight leaves β i) = Real.pi := by
    have hcos : Real.cos (angle (uLeft leaves β i) (uRight leaves β i)) = Real.cos Real.pi := by
      rw [← inner_eq_cos_angle_of_norm_eq_one hL hR,
        show uRight leaves β i = -uLeft leaves β i by rw [hopp, neg_neg], inner_neg_right,
        real_inner_self_eq_norm_sq, hL, one_pow, Real.cos_pi]
    exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hcos
  refine ⟨hsum, hang, fun w _ htan ↦ ?_⟩
  have hwL : ⟪uLeft leaves β i, w⟫ = 0 := by
    rw [show uRight leaves β i = -uLeft leaves β i by rw [hopp, neg_neg], sub_neg_eq_add,
      ← two_smul ℝ, real_inner_smul_left] at htan
    linarith
  have hwR : ⟪uRight leaves β i, w⟫ = 0 := by
    rw [show uRight leaves β i = -uLeft leaves β i by rw [hopp, neg_neg], inner_neg_left, hwL,
      neg_zero]
  have hwU : ⟪-uUp β i, w⟫ = 0 := by
    rw [inner_neg_left]
    rcases hdeg with hLU | hRU
    · rw [← hLU, hwL, neg_zero]
    · rw [← hRU, hwR, neg_zero]
  exact ⟨angle_eq_pi_div_two_of_inner_zero hwL, angle_eq_pi_div_two_of_inner_zero hwU⟩

/-- **Sharp vertex-local dichotomy**: at any non-root inner vertex `i` of any stationary point
`β`, exactly one of the locally forked case (`u_i^L ≠ u_i^U ∧ u_i^R ≠ u_i^U`, `u_i^L + u_i^R ≠ 0`,
and `ϑ < ϱ < π / 2`) or the locally degenerate case (`u_i^L = u_i^U ∨ u_i^R = u_i^U`,
`u_i^L + u_i^R = 0`, child angle `π`, and orthogonal hyperboloid-tangent angles `π / 2`) holds. -/
theorem stationary_vertex_angle_dichotomy
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none) :
    Xor
      ((uLeft leaves β i ≠ uUp β i ∧ uRight leaves β i ≠ uUp β i) ∧
        uLeft leaves β i + uRight leaves β i ≠ 0 ∧
        angle (-uUp β i) (uBisector leaves β i) <
          angle (uLeft leaves β i) (uBisector leaves β i) ∧
        angle (uLeft leaves β i) (uBisector leaves β i) < Real.pi / 2)
      ((uLeft leaves β i = uUp β i ∨ uRight leaves β i = uUp β i) ∧
        uLeft leaves β i + uRight leaves β i = 0 ∧
        angle (uLeft leaves β i) (uRight leaves β i) = Real.pi ∧
        ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 → ⟪uLeft leaves β i - uRight leaves β i, w⟫ = 0 →
          angle (uLeft leaves β i) w = Real.pi / 2 ∧ angle (-uUp β i) w = Real.pi / 2) := by
  by_cases hdeg : uLeft leaves β i = uUp β i ∨ uRight leaves β i = uUp β i
  · right
    obtain ⟨hsum, hang, htan⟩ := stationary_vertex_degenerate_angles hstat hi hdeg
    exact ⟨⟨hdeg, hsum, hang, htan⟩, fun h ↦ by rcases hdeg with h0 | h0 <;> tauto⟩
  · left
    push Not at hdeg
    have hopp := (locallyForked_iff_uLeft_ne_neg_uRight hstat hi).1 hdeg
    have hsum_ne : uLeft leaves β i + uRight leaves β i ≠ 0 :=
      fun h0 ↦ hopp (eq_neg_of_add_eq_zero_left h0)
    obtain ⟨hϑ, hϱ⟩ := angle_neg_uUp_uBisector_lt_of_forked hstat hi hdeg.1 hdeg.2
    exact ⟨⟨hdeg, hsum_ne, hϑ, hϱ⟩, fun h ↦ hsum_ne h.2.1⟩

private lemma dist_fin2_eq_of_sq {x₁ x₂ y₁ y₂ d : ℝ} (hd : 0 ≤ d)
    (h : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 = d ^ 2) :
    dist (!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) !₂[y₁, y₂] = d := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, Real.sqrt_sq hd]

private lemma unitDir_fin2_eq {x₁ x₂ y₁ y₂ d u₁ u₂ : ℝ} (hd : 0 < d)
    (hdist : dist (!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) !₂[y₁, y₂] = d)
    (h0 : x₁ - y₁ = d * u₁) (h1 : x₂ - y₂ = d * u₂) :
    unitDir (!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) !₂[y₁, y₂] = !₂[u₁, u₂] := by
  rw [unitDir_def, ← dist_eq_norm, hdist]
  ext k
  fin_cases k
  · change d⁻¹ * (x₁ - y₁) = u₁; rw [h0, inv_mul_cancel_left₀ hd.ne']
  · change d⁻¹ * (x₂ - y₂) = u₂; rw [h1, inv_mul_cancel_left₀ hd.ne']

/-- Explicit 4-leaf counterexample on `treeFour` showing that `¬ IsProperlyForked` does not
force `ϱ = π / 2` or `ϑ = π / 2` globally across non-root inner vertices: with leaves
`A = (-1, 0)`, `B = (-3, 0)`, `C = (2, √3)`, `D = (2, -√3)` and inner vertices `R = (0, 0)`,
`X = (-2, 0)`, `Y = (1, 0)`, `(leaves, β)` is regular, a global length minimizer, and stationary,
yet `¬ IsProperlyForked leaves β` (as `u_X^L = u_X^U`), while at `Y = .right .root` one has
`u_Y^L + u_Y^R ≠ 0`, `angle u_Y^L u_Y^{LR} = π / 3 ≠ π / 2`, and
`angle (-u_Y^U) u_Y^{LR} = 0 ≠ π / 2`. -/
theorem treeFour_not_properlyForked_minimizer :
    let leaves := leaves4 !₂[-1, 0] !₂[-3, 0] !₂[2, √3] !₂[2, -√3]
    let β := beta4 !₂[0, 0] !₂[-2, 0] !₂[1, 0]
    let Y : InnerVertex treeFour := .right .root
    parentInner Y ≠ none ∧
      IsRegular leaves β ∧
      IsLengthMinimizer leaves β ∧
      IsStationaryPoint leaves β ∧
      ¬ IsProperlyForked leaves β ∧
      uLeft leaves β Y + uRight leaves β Y ≠ 0 ∧
      angle (uLeft leaves β Y) (uBisector leaves β Y) = Real.pi / 3 ∧
      angle (-uUp β Y) (uBisector leaves β Y) = 0 ∧
      angle (uLeft leaves β Y) (uBisector leaves β Y) ≠ Real.pi / 2 ∧
      angle (-uUp β Y) (uBisector leaves β Y) ≠ Real.pi / 2 := by
  set leaves := leaves4 !₂[-1, 0] !₂[-3, 0] !₂[2, √3] !₂[2, -√3]
  set β := beta4 !₂[0, 0] !₂[-2, 0] !₂[1, 0]
  set Y : InnerVertex treeFour := .right .root
  set X : InnerVertex treeFour := .left .root
  have hs3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd_RX : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-2, 0] = 2 :=
    dist_fin2_eq_of_sq (by norm_num) (by norm_num)
  have hd_RY : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 1 :=
    dist_fin2_eq_of_sq (by norm_num) (by norm_num)
  have hd_XA : dist (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 0] = 1 :=
    dist_fin2_eq_of_sq (by norm_num) (by norm_num)
  have hd_XB : dist (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-3, 0] = 1 :=
    dist_fin2_eq_of_sq (by norm_num) (by norm_num)
  have hd_YC : dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, √3] = 2 :=
    dist_fin2_eq_of_sq (by norm_num) (by nlinarith [hs3_sq])
  have hd_YD : dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, -√3] = 2 :=
    dist_fin2_eq_of_sq (by norm_num) (by nlinarith [hs3_sq])
  have hfeas : β ∈ feasibleSet leaves := by
    rw [mem_feasibleSet_treeFour_iff]; dsimp only [β]
    rw [beta4_root, beta4_left, beta4_right, hd_XA, hd_XB, hd_YC, hd_YD, hd_RX, hd_RY]; norm_num
  have hpos : ∀ e : TreeEdge treeFour, 0 < edgeLen leaves β e := by
    rintro ⟨i, b⟩
    refine treeFour_elim (P := fun i ↦ ∀ b, 0 < edgeLen leaves β (i, b)) ?_ ?_ ?_ i b
    · intro b; cases b
      · change 0 < dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-2, 0]; rw [hd_RX]; norm_num
      · change 0 < dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0]; rw [hd_RY]; norm_num
    · intro b; cases b
      · change 0 < dist (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 0]; rw [hd_XA]; norm_num
      · change 0 < dist (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-3, 0]; rw [hd_XB]; norm_num
    · intro b; cases b
      · change 0 < dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, √3]; rw [hd_YC]; norm_num
      · change 0 < dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, -√3]; rw [hd_YD]; norm_num
  have huL_R : uLeft leaves β .root = !₂[1, 0] :=
    unitDir_fin2_eq (by norm_num) hd_RX (by norm_num) (by norm_num)
  have huR_R : uRight leaves β .root = !₂[-1, 0] :=
    unitDir_fin2_eq (by norm_num) hd_RY (by norm_num) (by norm_num)
  have huL_X : uLeft leaves β X = !₂[-1, 0] :=
    unitDir_fin2_eq (by norm_num) hd_XA (by norm_num) (by norm_num)
  have huR_X : uRight leaves β X = !₂[1, 0] :=
    unitDir_fin2_eq (by norm_num) hd_XB (by norm_num) (by norm_num)
  have huU_X : uUp β X = !₂[-1, 0] := by
    rw [uUp_eq_neg_uLeft_of_leftChild (leaves := leaves) (p := .root) rfl, huL_R]
    ext k; fin_cases k <;> simp
  have huL_Y : uLeft leaves β Y = !₂[-1 / 2, -√3 / 2] :=
    unitDir_fin2_eq (by norm_num) hd_YC (by norm_num) (by ring)
  have huR_Y : uRight leaves β Y = !₂[-1 / 2, √3 / 2] :=
    unitDir_fin2_eq (by norm_num) hd_YD (by norm_num) (by ring)
  have huU_Y : uUp β Y = !₂[1, 0] := by
    rw [uUp_eq_neg_uRight_of_rightChild (leaves := leaves) (p := .root) rfl, huR_R]
    ext k; fin_cases k <;> simp
  have hdir : ∀ i : InnerVertex treeFour, uLeft leaves β i ≠ uRight leaves β i := by
    refine treeFour_elim ?_ ?_ ?_
    · rw [huL_R, huR_R]; intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0; norm_num at h0
    · rw [huL_X, huR_X]; intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0; norm_num at h0
    · rw [huL_Y, huR_Y]; intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp at h1; linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  have hreg : IsRegular leaves β := (isRegular_iff leaves β).2 ⟨hfeas, hpos, hdir⟩
  let y : TreeEdge treeFour → ℝ
    | (.root, _) => 1
    | (.left .root, false) => 1 / 2
    | (.left .root, true) => 3 / 2
    | (.right .root, _) => 1
  let x : InnerVertex treeFour → ℝ := fun i ↦ 1 - y (i, true)
  have hy_pos : ∀ e : TreeEdge treeFour, 0 < y e := by
    rintro ⟨i, b⟩
    refine treeFour_elim (P := fun i ↦ ∀ b, 0 < y (i, b)) ?_ ?_ ?_ i b <;>
      intro b <;> cases b <;> dsimp [y] <;> norm_num
  have hY : EqY x y := by
    refine eqY_of_root_and_child (fun r hr ↦ ?_)
      (treeFour_elim (P := fun p ↦ ∀ c b, child p b = Sum.inl c →
        y (c, false) + y (c, true) = y (p, b) + 1) ?_ ?_ ?_)
    · rw [innerVertex_eq_root_of_parentInner_none hr]; dsimp [y]; norm_num
    · intro c b hch
      cases b <;> simp only [child_false, child_true, leftChild_root, rightChild_root,
        rootVertex_node, Sum.map_inl, Sum.inl.injEq] at hch <;> subst hch <;>
        dsimp [y] <;> norm_num
    · intro c b hch; cases b <;> simp at hch
    · intro c b hch; cases b <;> simp at hch
  have hKTy : EqKTy leaves β y := by
    refine (eqKTy_node_iff leaves β y).2 ⟨?_,
      treeFour_elim (P := fun p ↦ ∀ i b, child p b = Sum.inl i →
        y (i, false) • uLeft leaves β i + y (i, true) • uRight leaves β i +
          y (p, b) • uUp β i = 0) ?_ ?_ ?_⟩
    · rw [huL_R, huR_R]; dsimp [y]; ext k; fin_cases k <;> simp
    · intro i b hch; cases b
      · simp only [child_false, leftChild_root, rootVertex_node, Sum.map_inl,
          Sum.inl.injEq] at hch
        subst hch; change _ • uLeft leaves β X + _ • uRight leaves β X + _ • uUp β X = 0
        rw [huL_X, huR_X, huU_X]; dsimp [y]; ext k; fin_cases k <;> simp; norm_num
      · simp only [child_true, rightChild_root, rootVertex_node, Sum.map_inl,
          Sum.inl.injEq] at hch
        subst hch; change _ • uLeft leaves β Y + _ • uRight leaves β Y + _ • uUp β Y = 0
        rw [huL_Y, huR_Y, huU_Y]; dsimp [y]; ext k; fin_cases k <;> simp; ring
    · intro i b hch; cases b <;> simp at hch
    · intro i b hch; cases b <;> simp at hch
  have hkkt : IsPaperKKT leaves β (edgeLen leaves β) x y :=
    isPaperKKT_edgeLen_of_eqKTy_of_eqY hfeas hpos hKTy hY fun e ↦ (hy_pos e).le
  have hmin : IsLengthMinimizer leaves β := isLengthMinimizer_of_isPaperKKT_pos hpos hkkt hy_pos
  have hstat : IsStationaryPoint leaves β := isStationaryPoint_of_isLengthMinimizer hreg hmin
  have hnot_pf : ¬ IsProperlyForked leaves β := fun hpf ↦
    (((isProperlyForked_iff leaves β).1 hpf).2 X (by decide)).2.1 (huL_X.trans huU_X.symm)
  have hsum_Y : uLeft leaves β Y + uRight leaves β Y = !₂[-1, 0] := by
    rw [huL_Y, huR_Y]; ext k; fin_cases k <;> simp; ring
  have hsum_Y_ne : uLeft leaves β Y + uRight leaves β Y ≠ 0 := by
    rw [hsum_Y]; intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at h
  have hnorm_sum_Y : ‖uLeft leaves β Y + uRight leaves β Y‖ = 1 := by
    rw [hsum_Y, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [norm_neg, norm_one, norm_zero]
  have hB_Y : uBisector leaves β Y = !₂[-1, 0] := by
    rw [uBisector_eq_smul, hnorm_sum_Y, inv_one, one_smul, hsum_Y]
  have hnegU_Y : -uUp β Y = !₂[-1, 0] := by
    rw [huU_Y]; ext k; fin_cases k <;> simp
  have hang_ϱ : angle (uLeft leaves β Y) (uBisector leaves β Y) = Real.pi / 3 := by
    have hnB : ‖uBisector leaves β Y‖ = 1 := by rw [hB_Y, ← hsum_Y]; exact hnorm_sum_Y
    have hdot : ⟪uLeft leaves β Y, uBisector leaves β Y⟫ = 1 / 2 := by
      rw [huL_Y, hB_Y, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    have hcos : Real.cos (angle (uLeft leaves β Y) (uBisector leaves β Y)) =
        Real.cos (Real.pi / 3) := by
      rw [← inner_eq_cos_angle_of_norm_eq_one (norm_uLeft (hpos (Y, false))) hnB, hdot,
        Real.cos_pi_div_three]
    exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos
  have hang_ϑ : angle (-uUp β Y) (uBisector leaves β Y) = 0 := by
    rw [hnegU_Y, ← hB_Y, angle_self (hB_Y ▸ hsum_Y ▸ hsum_Y_ne)]
  refine ⟨by decide, hreg, hmin, hstat, hnot_pf, hsum_Y_ne, hang_ϱ, hang_ϑ, ?_, ?_⟩
  · rw [hang_ϱ]; intro h; linarith [Real.pi_pos]
  · rw [hang_ϑ]; intro h; linarith [Real.pi_pos]

/-- Existential counterexample to the tree-global reading of the non-properly-forked angle claim:
there exists a regular length-minimizing (and stationary) 4-leaf LED tree `β` with
`¬ IsProperlyForked leaves β` and a non-root inner vertex `i` where `u_i^L + u_i^R ≠ 0`,
`angle u_i^L u_i^{LR} = π / 3 ≠ π / 2`, and `angle (-u_i^U) u_i^{LR} = 0 ≠ π / 2`. -/
theorem exists_not_properlyForked_minimizer_angle_ne_pi_div_two :
    ∃ (leaves : LeafVertex treeFour → EuclideanSpace ℝ (Fin 2))
      (β : ConfigSpace treeFour 2) (i : InnerVertex treeFour),
      parentInner i ≠ none ∧
      IsRegular leaves β ∧
      IsLengthMinimizer leaves β ∧
      IsStationaryPoint leaves β ∧
      ¬ IsProperlyForked leaves β ∧
      uLeft leaves β i + uRight leaves β i ≠ 0 ∧
      angle (uLeft leaves β i) (uBisector leaves β i) = Real.pi / 3 ∧
      angle (-uUp β i) (uBisector leaves β i) = 0 ∧
      angle (uLeft leaves β i) (uBisector leaves β i) ≠ Real.pi / 2 ∧
      angle (-uUp β i) (uBisector leaves β i) ≠ Real.pi / 2 :=
  ⟨_, _, _, treeFour_not_properlyForked_minimizer⟩

end DichotomyAndCounterexample

end Papers.arxiv_2408_11385
