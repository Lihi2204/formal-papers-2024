module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "The Heawood approach to
   Tait colorings and defining vertex sets", arXiv:2411.15992, https://arxiv.org/abs/2411.15992v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15992.CircularLadderGraph
public import Papers.arxiv_2411_15992.Heawood
public import Papers.arxiv_2411_15992.ZebraDefs

import Mathlib.Tactic.FinCases

/-!
# Tait Coloring Count for Circular Ladders and the Worked Prism Example $CL_3$

This module connects the combinatorial planar map `circularLadderRot` on the circular ladder graph
$CL_n = C_n \square P_2$ (`circularLadder n`, $2 < n$) to Heawood spin vectors, proves E. Yu.
Lerner's exact formula for the number $\chi'_3(CL_n)$ of Tait colorings of $CL_n$, and establishes
the complete worked example on the triangular prism $CL_3$ (Heawood vectors, main SLE kernel,
two-element free variable sets, minimal defining sets, and full zebra classification), under
standard Lean axioms.

## Main declarations

* Planarity and facial spin-sum bridge on $CL_n$:
  - `Papers.arxiv_2411_15992.isTopologicallyPlanar_circularLadder`: topological planarity of
    `circularLadder n` for $2 < n$.
  - `Papers.arxiv_2411_15992.clQuadFace`, `Papers.arxiv_2411_15992.clInnerFace`,
    `Papers.arxiv_2411_15992.clOuterFace`,
    `Papers.arxiv_2411_15992.face_circularLadderRot_cases`: complete classification of
    `Face (circularLadderRot hn)` into $n$ quadrilaterals and $2$ opposite $n$-gons, together with
    their `faceVertSet` and `faceSpinSum` evaluations.
  - `Papers.arxiv_2411_15992.isHeawoodVector_circularLadderRot_iff`,
    `Papers.arxiv_2411_15992.heawoodVectorCircularLadderEquiv`,
    `Papers.arxiv_2411_15992.card_heawoodVector_circularLadderRot`: identification and exact
    cardinality of `HeawoodVector (circularLadderRot hn)`.
* Exact Tait coloring count for $CL_n$:
  - `Papers.arxiv_2411_15992.taitColoringCount_circularLadder_of_even`,
    `Papers.arxiv_2411_15992.taitColoringCount_circularLadder_of_odd`,
    `Papers.arxiv_2411_15992.taitColoringCount_circularLadder`: $\chi'_3(CL_n) = 2^n + 8$ for
    even $n > 2$ and $\chi'_3(CL_n) = 2^n - 2$ for odd $n > 2$, plus the corresponding counts for
    `TaitColoringClass (circularLadder n)`.
* Worked example on the prism graph $CL_3$:
  - `Papers.arxiv_2411_15992.cl3Rot`, `Papers.arxiv_2411_15992.cl3OuterFace`: concentric
    rotation scheme on `circularLadder 3` and quadrilateral external face
    `{(0, 0), (1, 0), (1, 1), (0, 1)}`.
  - `Papers.arxiv_2411_15992.taitColoringCount_circularLadder_three`,
    `Papers.arxiv_2411_15992.card_taitColoringClass_circularLadder_three`,
    `Papers.arxiv_2411_15992.card_heawoodVector_cl3Rot`,
    `Papers.arxiv_2411_15992.isHeawoodVector_cl3Rot_iff`: exact Tait and Heawood counts and the
    two opposite-triangle Heawood vectors on $CL_3$.
  - `Papers.arxiv_2411_15992.mem_ker_mainSLEMap_cl3_iff`,
    `Papers.arxiv_2411_15992.cl3KerLinearEquiv`,
    `Papers.arxiv_2411_15992.isMainSLEFreeSet_cl3_two_iff`,
    `Papers.arxiv_2411_15992.isMainSLEFreeSet_cl3_iff`: explicit $2$-dimensional main-SLE
    solution space and characterization of the $12$ two-element free variable sets as the non-rung
    pairs.
  - `Papers.arxiv_2411_15992.isDefiningSet_cl3_iff_nonempty`,
    `Papers.arxiv_2411_15992.isMinimalDefiningSet_cl3_singleton`,
    `Papers.arxiv_2411_15992.not_isMinimalDefiningSet_cl3_of_two_le_ncard`: every singleton vertex
    is minimal defining ($m(CL_3) = 1$), and no set of size $\ge 2$ is minimal defining.
  - `Papers.arxiv_2411_15992.isZebra_cl3_rung`, `Papers.arxiv_2411_15992.isZebra_cl3_two_iff`,
    `Papers.arxiv_2411_15992.card_ge_two_of_isZebra_cl3`,
    `Papers.arxiv_2411_15992.isZebra_cl3_transversal`,
    `Papers.arxiv_2411_15992.isZebra_cl3_three_iff`,
    `Papers.arxiv_2411_15992.exists_isZebra_subset_cl3_of_ncard_eq_three`: complete classification
    of zebras of cardinality $\le 3$ on $CL_3$ and proof that every subset of size $\ge 3$ contains
    a zebra.

## Source correspondence

* Section 1 (`main.tex`, lines 118–128) and Section 2.4
  (lines 258–269): statement and proof of Theorem 4 computing $\chi'_3(CL_n)$.
* Section 1 (lines 132–179, Figure 1 `\label{pic:1}`) and Section 3 (lines 276–279): worked example
  on $CL_3$ with vertex dictionary $1 \leftrightarrow (0,0)$, $2 \leftrightarrow (1,0)$,
  $3 \leftrightarrow (2,0)$, $4 \leftrightarrow (1,1)$, $5 \leftrightarrow (2,1)$,
  $6 \leftrightarrow (0,1)$, external face $(1, 2, 4, 6)$, two-element rung zebras, transversal
  three-element zebras, free variable sets, and singleton minimal defining sets.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15992

open Finset Function SimpleGraph

/-! ### 1. Topological Planarity, Faces, and Heawood Vectors on `CL_n` -/

/-- For `2 < n`, the circular ladder graph `circularLadder n` is topologically planar in `ℂ`. -/
theorem isTopologicallyPlanar_circularLadder {n : ℕ} (hn : 2 < n) :
    (circularLadder n).IsTopologicallyPlanar :=
  isTopologicallyPlanar_of_isPlanarMap
    (connected_circularLadder hn)
    (edgeSet_nonempty_of_twoConnected (isVertexConnected_two_circularLadder hn))
    (isPlanarMap_circularLadderRot hn)

/-- The `i`-th quadrilateral face of `circularLadderRot hn`. -/
def clQuadFace {n : ℕ} (hn : 2 < n) (i : Fin n) : Face (circularLadderRot hn) :=
  faceOf (circularLadderRot hn) (clQuadDart hn i)

/-- The inner `n`-gon face of `circularLadderRot hn` on `{x | x.2 = 0}`. -/
def clInnerFace {n : ℕ} (hn : 2 < n) : Face (circularLadderRot hn) :=
  faceOf (circularLadderRot hn) (clInnerDart hn)

/-- The outer `n`-gon face of `circularLadderRot hn` on `{x | x.2 = 1}`. -/
def clOuterFace {n : ℕ} (hn : 2 < n) : Face (circularLadderRot hn) :=
  faceOf (circularLadderRot hn) (clOuterDart hn)

/-- Every face of `circularLadderRot hn` is either `clQuadFace hn i` for some `i : Fin n`,
`clInnerFace hn`, or `clOuterFace hn`. -/
theorem face_circularLadderRot_cases {n : ℕ} (hn : 2 < n) (f : Face (circularLadderRot hn)) :
    (∃ i : Fin n, f = clQuadFace hn i) ∨ f = clInnerFace hn ∨ f = clOuterFace hn := by
  obtain ⟨d, rfl⟩ := faceOf_surjective (circularLadderRot hn) f
  rcases sameCycle_circularLadderRot_cases hn d with ⟨i, hsc⟩ | hsc | hsc
  · exact Or.inl ⟨i, faceOf_eq_iff.mpr hsc.symm⟩
  · exact Or.inr (Or.inl (faceOf_eq_iff.mpr hsc.symm))
  · exact Or.inr (Or.inr (faceOf_eq_iff.mpr hsc.symm))

private lemma faceVertSet_faceOf_eq_image {V : Type*} {G : SimpleGraph V}
    (R : G.RotationScheme) (d : G.Dart) :
    faceVertSet R (faceOf R d) =
      (fun d' : G.Dart ↦ d'.fst) '' {d' | R.facePerm.SameCycle d d'} := by
  ext v
  simp only [mem_faceVertSet_iff, faceOf_eq_iff, Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun d' ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Vertex set of the `i`-th quadrilateral face `clQuadFace hn i`. -/
theorem faceVertSet_clQuadFace {n : ℕ} [NeZero n] (hn : 2 < n) (i : Fin n) :
    faceVertSet (circularLadderRot hn) (clQuadFace hn i) =
      {(i, 0), (i + 1, 0), (i + 1, 1), (i, 1)} := by
  unfold clQuadFace
  rw [faceVertSet_faceOf_eq_image, faceVertSet_clQuadDart hn i]

/-- Vertex set of the inner `n`-gon face `clInnerFace hn`. -/
theorem faceVertSet_clInnerFace {n : ℕ} (hn : 2 < n) :
    faceVertSet (circularLadderRot hn) (clInnerFace hn) = {x : Fin n × Fin 2 | x.2 = 0} := by
  unfold clInnerFace
  rw [faceVertSet_faceOf_eq_image, faceVertSet_clInnerDart hn]

/-- Vertex set of the outer `n`-gon face `clOuterFace hn`. -/
theorem faceVertSet_clOuterFace {n : ℕ} (hn : 2 < n) :
    faceVertSet (circularLadderRot hn) (clOuterFace hn) = {x : Fin n × Fin 2 | x.2 = 1} := by
  unfold clOuterFace
  rw [faceVertSet_faceOf_eq_image, faceVertSet_clOuterDart hn]

/-- Evaluation of `faceSpinSum` on the `i`-th quadrilateral face `clQuadFace hn i`. -/
theorem faceSpinSum_clQuadFace {n : ℕ} [NeZero n] (hn : 2 < n)
    (σ : Fin n × Fin 2 → ZMod 3) (i : Fin n) :
    faceSpinSum (circularLadderRot hn) σ (clQuadFace hn i) =
      σ (i, 0) + σ (i + 1, 0) + σ (i + 1, 1) + σ (i, 1) := by
  unfold clQuadFace
  rw [faceSpinSum_eq_faceWalk_sum (isVertexConnected_two_circularLadder hn)
      (isPlanarMap_circularLadderRot hn) σ (clQuadDart hn i),
    faceWalk_clQuadDart hn i]
  simp [add_assoc]

/-- Evaluation of `faceSpinSum` on the inner `n`-gon face `clInnerFace hn`. -/
theorem faceSpinSum_clInnerFace {n : ℕ} (hn : 2 < n) (σ : Fin n × Fin 2 → ZMod 3) :
    faceSpinSum (circularLadderRot hn) σ (clInnerFace hn) = ∑ i : Fin n, σ (i, 0) := by
  let s : Finset (Fin n × Fin 2) := Finset.univ.image (fun i : Fin n ↦ (i, (0 : Fin 2)))
  have hs : faceVertSet (circularLadderRot hn) (clInnerFace hn) = (s : Set (Fin n × Fin 2)) := by
    rw [faceVertSet_clInnerFace hn]
    ext ⟨i, b⟩
    fin_cases b
    · simp [s]
    · simp [s, show (1 : Fin 2) ≠ 0 by decide]
  rw [faceSpinSum_eq_sum_of_faceVertSet_eq (circularLadderRot hn) σ (clInnerFace hn) s hs,
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]

/-- Evaluation of `faceSpinSum` on the outer `n`-gon face `clOuterFace hn`. -/
theorem faceSpinSum_clOuterFace {n : ℕ} (hn : 2 < n) (σ : Fin n × Fin 2 → ZMod 3) :
    faceSpinSum (circularLadderRot hn) σ (clOuterFace hn) = ∑ i : Fin n, σ (i, 1) := by
  let s : Finset (Fin n × Fin 2) := Finset.univ.image (fun i : Fin n ↦ (i, (1 : Fin 2)))
  have hs : faceVertSet (circularLadderRot hn) (clOuterFace hn) = (s : Set (Fin n × Fin 2)) := by
    rw [faceVertSet_clOuterFace hn]
    ext ⟨i, b⟩
    fin_cases b
    · simp [s, show (0 : Fin 2) ≠ 1 by decide]
    · simp [s]
  rw [faceSpinSum_eq_sum_of_faceVertSet_eq (circularLadderRot hn) σ (clOuterFace hn) s hs,
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]

/-- A vertex assignment `σ` is proper for every face of `circularLadderRot hn` if and only if its
spin sums vanish on all `n` quadrilateral faces and both `n`-gon faces. -/
theorem forall_isProperForFace_circularLadderRot_iff {n : ℕ} [NeZero n] (hn : 2 < n)
    (σ : Fin n × Fin 2 → ZMod 3) :
    (∀ f : Face (circularLadderRot hn), IsProperForFace (circularLadderRot hn) σ f) ↔
      (∀ i : Fin n, σ (i, 0) + σ (i + 1, 0) + σ (i + 1, 1) + σ (i, 1) = 0) ∧
        (∑ i : Fin n, σ (i, 0) = 0) ∧
        (∑ i : Fin n, σ (i, 1) = 0) := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · have hi := h (clQuadFace hn i)
      rwa [isProperForFace_iff, faceSpinSum_clQuadFace hn σ i] at hi
    · have hin := h (clInnerFace hn)
      rwa [isProperForFace_iff, faceSpinSum_clInnerFace hn σ] at hin
    · have hout := h (clOuterFace hn)
      rwa [isProperForFace_iff, faceSpinSum_clOuterFace hn σ] at hout
  · rintro ⟨hquad, hinner, houter⟩ f
    rcases face_circularLadderRot_cases hn f with ⟨i, rfl⟩ | rfl | rfl
    · rw [isProperForFace_iff, faceSpinSum_clQuadFace hn σ i]; exact hquad i
    · rw [isProperForFace_iff, faceSpinSum_clInnerFace hn σ]; exact hinner
    · rw [isProperForFace_iff, faceSpinSum_clOuterFace hn σ]; exact houter

/-- On `circularLadderRot hn`, `IsHeawoodVector` coincides with `IsCircularLadderProperSpin`. -/
theorem isHeawoodVector_circularLadderRot_iff {n : ℕ} [NeZero n] (hn : 2 < n)
    (σ : Fin n × Fin 2 → ZMod 3) :
    IsHeawoodVector (circularLadderRot hn) σ ↔ IsCircularLadderProperSpin σ := by
  rw [isHeawoodVector_iff, isSpinVector_iff, forall_isProperForFace_circularLadderRot_iff hn σ,
    isCircularLadderProperSpin_def]

/-- Equivalence between `HeawoodVector (circularLadderRot hn)` and proper spin assignments on
`circularLadder n`. -/
def heawoodVectorCircularLadderEquiv {n : ℕ} [NeZero n] (hn : 2 < n) :
    HeawoodVector (circularLadderRot hn) ≃
      {σ : Fin n × Fin 2 → ZMod 3 // IsCircularLadderProperSpin σ} :=
  Equiv.subtypeEquivRight (isHeawoodVector_circularLadderRot_iff hn)

/-- Three times the number of Heawood vectors on `circularLadderRot hn` equals `2 ^ n + 8` when
`n > 2` is even. -/
theorem three_mul_card_heawoodVector_circularLadderRot_of_even {n : ℕ} (hn : 2 < n)
    (hev : Even n) :
    3 * Nat.card (HeawoodVector (circularLadderRot hn)) = 2 ^ n + 8 := by
  have : NeZero n := ⟨by omega⟩
  rw [Nat.card_congr (heawoodVectorCircularLadderEquiv hn), Nat.card_eq_fintype_card,
    three_mul_card_circularLadderProperSpin_of_even hn hev]

/-- Three times the number of Heawood vectors on `circularLadderRot hn` equals `2 ^ n - 2` when
`n > 2` is odd. -/
theorem three_mul_card_heawoodVector_circularLadderRot_of_odd {n : ℕ} (hn : 2 < n)
    (hodd : Odd n) :
    3 * Nat.card (HeawoodVector (circularLadderRot hn)) = 2 ^ n - 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [Nat.card_congr (heawoodVectorCircularLadderEquiv hn), Nat.card_eq_fintype_card,
    three_mul_card_circularLadderProperSpin_of_odd hn hodd]

/-- Exact number of Heawood vectors on `circularLadderRot hn` for even `n > 2`. -/
theorem card_heawoodVector_circularLadderRot_of_even {n : ℕ} (hn : 2 < n) (hev : Even n) :
    Nat.card (HeawoodVector (circularLadderRot hn)) = (2 ^ n + 8) / 3 := by
  have := three_mul_card_heawoodVector_circularLadderRot_of_even hn hev
  omega

/-- Exact number of Heawood vectors on `circularLadderRot hn` for odd `n > 2`. -/
theorem card_heawoodVector_circularLadderRot_of_odd {n : ℕ} (hn : 2 < n) (hodd : Odd n) :
    Nat.card (HeawoodVector (circularLadderRot hn)) = (2 ^ n - 2) / 3 := by
  have := three_mul_card_heawoodVector_circularLadderRot_of_odd hn hodd
  omega

/-- Unified formula for the number of Heawood vectors on `circularLadderRot hn` (`2 < n`). -/
theorem card_heawoodVector_circularLadderRot {n : ℕ} (hn : 2 < n) :
    Nat.card (HeawoodVector (circularLadderRot hn)) =
      if Even n then (2 ^ n + 8) / 3 else (2 ^ n - 2) / 3 := by
  split_ifs with hev
  · exact card_heawoodVector_circularLadderRot_of_even hn hev
  · exact card_heawoodVector_circularLadderRot_of_odd hn (Nat.not_even_iff_odd.mp hev)

/-! ### 2. Exact Number of Tait Colorings of `CL_n` -/

/-- For even `n > 2`, the circular ladder graph `circularLadder n` has `2 ^ n + 8` Tait
colorings. -/
theorem taitColoringCount_circularLadder_of_even {n : ℕ} (hn : 2 < n) (hev : Even n) :
    taitColoringCount (circularLadder n) = 2 ^ n + 8 := by
  rw [taitColoringCount_eq_three_mul_card_heawood
      (isVertexConnected_two_circularLadder hn)
      (isRegularOfDegree_three_circularLadder hn)
      (isPlanarMap_circularLadderRot hn),
    three_mul_card_heawoodVector_circularLadderRot_of_even hn hev]

/-- For odd `n > 2`, the circular ladder graph `circularLadder n` has `2 ^ n - 2` Tait colorings. -/
theorem taitColoringCount_circularLadder_of_odd {n : ℕ} (hn : 2 < n) (hodd : Odd n) :
    taitColoringCount (circularLadder n) = 2 ^ n - 2 := by
  rw [taitColoringCount_eq_three_mul_card_heawood
      (isVertexConnected_two_circularLadder hn)
      (isRegularOfDegree_three_circularLadder hn)
      (isPlanarMap_circularLadderRot hn),
    three_mul_card_heawoodVector_circularLadderRot_of_odd hn hodd]

/-- Exact formula for the number `χ'_3(CL_n)` of Tait colorings of the circular ladder graph `CL_n`
for all `n > 2`: `2 ^ n + 8` if `n` is even, and `2 ^ n - 2` if `n` is odd. -/
theorem taitColoringCount_circularLadder {n : ℕ} (hn : 2 < n) :
    taitColoringCount (circularLadder n) = if Even n then 2 ^ n + 8 else 2 ^ n - 2 := by
  split_ifs with hev
  · exact taitColoringCount_circularLadder_of_even hn hev
  · exact taitColoringCount_circularLadder_of_odd hn (Nat.not_even_iff_odd.mp hev)

/-- Number of cyclic-shift Tait coloring classes `K(CL_n)` for even `n > 2`. -/
theorem card_taitColoringClass_circularLadder_of_even {n : ℕ} (hn : 2 < n) (hev : Even n) :
    Nat.card (TaitColoringClass (circularLadder n)) = (2 ^ n + 8) / 3 := by
  rw [card_taitColoringClass_eq
      (isVertexConnected_two_circularLadder hn)
      (isRegularOfDegree_three_circularLadder hn)
      (isPlanarMap_circularLadderRot hn),
    card_heawoodVector_circularLadderRot_of_even hn hev]

/-- Number of cyclic-shift Tait coloring classes `K(CL_n)` for odd `n > 2`. -/
theorem card_taitColoringClass_circularLadder_of_odd {n : ℕ} (hn : 2 < n) (hodd : Odd n) :
    Nat.card (TaitColoringClass (circularLadder n)) = (2 ^ n - 2) / 3 := by
  rw [card_taitColoringClass_eq
      (isVertexConnected_two_circularLadder hn)
      (isRegularOfDegree_three_circularLadder hn)
      (isPlanarMap_circularLadderRot hn),
    card_heawoodVector_circularLadderRot_of_odd hn hodd]

/-- Unified formula for the number of Tait coloring classes `K(CL_n)` (`2 < n`). -/
theorem card_taitColoringClass_circularLadder {n : ℕ} (hn : 2 < n) :
    Nat.card (TaitColoringClass (circularLadder n)) =
      if Even n then (2 ^ n + 8) / 3 else (2 ^ n - 2) / 3 := by
  split_ifs with hev
  · exact card_taitColoringClass_circularLadder_of_even hn hev
  · exact card_taitColoringClass_circularLadder_of_odd hn (Nat.not_even_iff_odd.mp hev)

/-! ### 3. Worked Prism Example: `CL_3`, Main SLE Free Sets, and Minimal Defining Sets -/

/-- Concentric planar rotation scheme on the `6`-vertex triangular prism `circularLadder 3`. -/
abbrev cl3Rot : (circularLadder 3).RotationScheme :=
  circularLadderRot (by decide : 2 < 3)

/-- Unbounded quadrilateral face `{(0, 0), (1, 0), (1, 1), (0, 1)}` of `cl3Rot` (corresponding to
the outer cycle `(1, 2, 4, 6)` in the plane drawing of `CL_3`). -/
def cl3OuterFace : Face cl3Rot :=
  faceOf cl3Rot (clQuadDart (by decide : 2 < 3) 0)

/-- Vertex set of `cl3OuterFace` on `circularLadder 3`. -/
theorem faceVertSet_cl3OuterFace :
    faceVertSet cl3Rot cl3OuterFace = {(0, 0), (1, 0), (1, 1), (0, 1)} :=
  faceVertSet_clQuadFace (by decide : 2 < 3) 0

/-- The triangular prism `circularLadder 3` has `6` Tait colorings. -/
theorem taitColoringCount_circularLadder_three :
    taitColoringCount (circularLadder 3) = 6 := by
  rw [taitColoringCount_circularLadder_of_odd (by decide : 2 < 3) (by decide : Odd 3)]
  norm_num

/-- The triangular prism `circularLadder 3` has `2` cyclic-shift classes of Tait colorings. -/
theorem card_taitColoringClass_circularLadder_three :
    Nat.card (TaitColoringClass (circularLadder 3)) = 2 := by
  rw [card_taitColoringClass_circularLadder_of_odd (by decide : 2 < 3) (by decide : Odd 3)]
  norm_num

/-- `cl3Rot` admits `2` Heawood spin vectors. -/
theorem card_heawoodVector_cl3Rot :
    Nat.card (HeawoodVector cl3Rot) = 2 := by
  rw [card_heawoodVector_circularLadderRot_of_odd (by decide : 2 < 3) (by decide : Odd 3)]
  norm_num

/-- Exact characterization of the two Heawood vectors on `cl3Rot`: either `+1` on `{x | x.2 = 0}`
and `-1` on `{x | x.2 = 1}`, or `-1` on `{x | x.2 = 0}` and `+1` on `{x | x.2 = 1}`. -/
theorem isHeawoodVector_cl3Rot_iff (σ : Fin 3 × Fin 2 → ZMod 3) :
    IsHeawoodVector cl3Rot σ ↔
      (∀ i : Fin 3, σ (i, 0) = 1 ∧ σ (i, 1) = -1) ∨
        (∀ i : Fin 3, σ (i, 0) = -1 ∧ σ (i, 1) = 1) := by
  rw [isHeawoodVector_circularLadderRot_iff (by decide : 2 < 3),
    isCircularLadderProperSpin_three_iff]

/-- Positive Heawood vector on `CL_3`: `+1` on the inner triangle and `-1` on the outer triangle. -/
def cl3PosSpin (v : Fin 3 × Fin 2) : ZMod 3 :=
  if v.2 = 0 then 1 else -1

/-- Negative Heawood vector on `CL_3`: `-1` on the inner triangle and `+1` on the outer triangle. -/
def cl3NegSpin (v : Fin 3 × Fin 2) : ZMod 3 :=
  if v.2 = 0 then -1 else 1

/-- `cl3PosSpin` is a Heawood vector on `cl3Rot`. -/
theorem isHeawoodVector_cl3PosSpin : IsHeawoodVector cl3Rot cl3PosSpin :=
  (isHeawoodVector_cl3Rot_iff cl3PosSpin).mpr (Or.inl fun _ ↦ ⟨rfl, rfl⟩)

/-- `cl3NegSpin` is a Heawood vector on `cl3Rot`. -/
theorem isHeawoodVector_cl3NegSpin : IsHeawoodVector cl3Rot cl3NegSpin :=
  (isHeawoodVector_cl3Rot_iff cl3NegSpin).mpr (Or.inr fun _ ↦ ⟨rfl, rfl⟩)

private lemma cl3PosSpin_ne_cl3NegSpin (v : Fin 3 × Fin 2) : cl3PosSpin v ≠ cl3NegSpin v := by
  unfold cl3PosSpin cl3NegSpin
  by_cases hb : v.2 = 0 <;> simp only [hb, ↓reduceIte] <;> decide

private lemma zmod3_three_rungs_eq_zero {r₀ r₁ r₂ : ZMod 3}
    (h01 : r₀ + r₁ = 0) (h12 : r₁ + r₂ = 0) (h20 : r₂ + r₀ = 0) :
    r₀ = 0 ∧ r₁ = 0 ∧ r₂ = 0 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -h01 + h12 - h20 + r₀ * h3
  · linear_combination -h01 - h12 + h20 + r₁ * h3
  · linear_combination h01 - h12 - h20 + r₂ * h3

/-- Exact characterization of the solution space `ker (mainSLEMap cl3Rot f_out)` for any choice of
external face `f_out : Face cl3Rot`: opposite values on each of the three rungs together with zero
sum around the inner triangle. -/
theorem mem_ker_mainSLEMap_cl3_iff (f_out : Face cl3Rot) (σ : Fin 3 × Fin 2 → ZMod 3) :
    σ ∈ LinearMap.ker (mainSLEMap cl3Rot f_out) ↔
      σ (0, 0) + σ (0, 1) = 0 ∧
        σ (1, 0) + σ (1, 1) = 0 ∧
        σ (2, 0) + σ (2, 1) = 0 ∧
        σ (0, 0) + σ (1, 0) + σ (2, 0) = 0 := by
  have hn3 : 2 < 3 := by decide
  rw [mem_ker_mainSLEMap_iff_forall_isProperForFace
      (isVertexConnected_two_circularLadder hn3)
      (isRegularOfDegree_three_circularLadder hn3)
      (isPlanarMap_circularLadderRot hn3) f_out σ,
    forall_isProperForFace_circularLadderRot_iff hn3 σ, Fin.sum_univ_three, Fin.sum_univ_three]
  constructor
  · rintro ⟨hquad, hin, _⟩
    have hq0 : (σ (0, 0) + σ (0, 1)) + (σ (1, 0) + σ (1, 1)) = 0 := by
      have h := hquad 0
      change σ (0, 0) + σ (1, 0) + σ (1, 1) + σ (0, 1) = 0 at h
      linear_combination h
    have hq1 : (σ (1, 0) + σ (1, 1)) + (σ (2, 0) + σ (2, 1)) = 0 := by
      have h := hquad 1
      change σ (1, 0) + σ (2, 0) + σ (2, 1) + σ (1, 1) = 0 at h
      linear_combination h
    have hq2 : (σ (2, 0) + σ (2, 1)) + (σ (0, 0) + σ (0, 1)) = 0 := by
      have h := hquad 2
      change σ (2, 0) + σ (0, 0) + σ (0, 1) + σ (2, 1) = 0 at h
      linear_combination h
    obtain ⟨hr0, hr1, hr2⟩ := zmod3_three_rungs_eq_zero hq0 hq1 hq2
    exact ⟨hr0, hr1, hr2, hin⟩
  · rintro ⟨hr0, hr1, hr2, hin⟩
    refine ⟨fun i ↦ ?_, hin, ?_⟩
    · fin_cases i
      · change σ (0, 0) + σ (1, 0) + σ (1, 1) + σ (0, 1) = 0
        linear_combination hr0 + hr1
      · change σ (1, 0) + σ (2, 0) + σ (2, 1) + σ (1, 1) = 0
        linear_combination hr1 + hr2
      · change σ (2, 0) + σ (0, 0) + σ (0, 1) + σ (2, 1) = 0
        linear_combination hr2 + hr0
    · linear_combination hr0 + hr1 + hr2 - hin

private def cl3KerVec (a b : ZMod 3) : Fin 3 × Fin 2 → ZMod 3
  | (⟨0, _⟩, ⟨0, _⟩) => a
  | (⟨0, _⟩, ⟨1, _⟩) => -a
  | (⟨1, _⟩, ⟨0, _⟩) => b
  | (⟨1, _⟩, ⟨1, _⟩) => -b
  | (⟨2, _⟩, ⟨0, _⟩) => -(a + b)
  | (⟨2, _⟩, ⟨1, _⟩) => a + b

private lemma cl3KerVec_mem_ker (f_out : Face cl3Rot) (a b : ZMod 3) :
    cl3KerVec a b ∈ LinearMap.ker (mainSLEMap cl3Rot f_out) := by
  rw [mem_ker_mainSLEMap_cl3_iff]
  change a + -a = 0 ∧ b + -b = 0 ∧ -(a + b) + (a + b) = 0 ∧ a + b + -(a + b) = 0
  exact ⟨by abel, by abel, by abel, by abel⟩

/-- Explicit `ZMod 3`-linear equivalence `(ZMod 3 × ZMod 3) ≃ₗ[ZMod 3]` onto
`ker (mainSLEMap cl3Rot f_out)` parameterizing all main-SLE solutions by `(σ (0, 0), σ (1, 0))`. -/
noncomputable def cl3KerLinearEquiv (f_out : Face cl3Rot) :
    (ZMod 3 × ZMod 3) ≃ₗ[ZMod 3] LinearMap.ker (mainSLEMap cl3Rot f_out) where
  toFun p := ⟨cl3KerVec p.1 p.2, cl3KerVec_mem_ker f_out p.1 p.2⟩
  map_add' p q := by
    apply Subtype.ext; ext ⟨i, c⟩
    fin_cases i <;> fin_cases c <;> simp [cl3KerVec] <;> abel
  map_smul' r p := by
    apply Subtype.ext; ext ⟨i, c⟩
    fin_cases i <;> fin_cases c <;> simp [cl3KerVec] <;> ring
  invFun σ := (σ.1 (0, 0), σ.1 (1, 0))
  left_inv p := Prod.ext rfl rfl
  right_inv := fun ⟨σ, hσ⟩ ↦ by
    obtain ⟨hr0, hr1, hr2, hin⟩ := (mem_ker_mainSLEMap_cl3_iff f_out σ).mp hσ
    apply Subtype.ext; ext ⟨i, c⟩
    fin_cases i <;> fin_cases c
    · rfl
    · change -σ (0, 0) = σ (0, 1); linear_combination -hr0
    · rfl
    · change -σ (1, 0) = σ (1, 1); linear_combination -hr1
    · change -(σ (0, 0) + σ (1, 0)) = σ (2, 0); linear_combination -hin
    · change σ (0, 0) + σ (1, 0) = σ (2, 1); linear_combination hin - hr2

/-- The solution space `ker (mainSLEMap cl3Rot f_out)` on `CL_3` has dimension `2` over `ZMod 3`. -/
theorem finrank_ker_mainSLEMap_cl3 (f_out : Face cl3Rot) :
    Module.finrank (ZMod 3) (LinearMap.ker (mainSLEMap cl3Rot f_out)) = 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← (cl3KerLinearEquiv f_out).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- On `CL_3`, a `2`-element vertex subset `S` is a set of free variables for the main SLE if and
only if `S` is none of the three rungs `{(0, 0), (0, 1)}`, `{(1, 0), (1, 1)}`,
`{(2, 0), (2, 1)}`. -/
theorem isMainSLEFreeSet_cl3_two_iff (f_out : Face cl3Rot) {S : Set (Fin 3 × Fin 2)}
    (hS : S.ncard = 2) :
    IsMainSLEFreeSet cl3Rot f_out S ↔
      S ≠ {(0, 0), (0, 1)} ∧ S ≠ {(1, 0), (1, 1)} ∧ S ≠ {(2, 0), (2, 1)} := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (LinearMap.ker (mainSLEMap cl3Rot f_out)) := Fintype.ofFinite _
  have hcard_S : Fintype.card S = 2 := (Set.fintypeCard_eq_ncard S).trans hS
  have hcard_ker : Fintype.card (LinearMap.ker (mainSLEMap cl3Rot f_out)) = 9 := by
    rw [← Fintype.card_congr (cl3KerLinearEquiv f_out).toEquiv, Fintype.card_prod, ZMod.card]
  have hcard_cod : Fintype.card (S → ZMod 3) = 9 := by
    rw [Fintype.card_fun, ZMod.card, hcard_S]; norm_num
  rw [isMainSLEFreeSet_def]
  change Function.Bijective (mainSLERestrictLinearMap cl3Rot f_out S) ↔ _
  rw [Fintype.bijective_iff_injective_and_card, hcard_ker, hcard_cod]
  simp only [and_true]
  constructor
  · intro hinj
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hw : cl3KerLinearEquiv f_out (0, 1) ≠ 0 := fun h ↦
        absurd (congrArg Prod.snd ((cl3KerLinearEquiv f_out).injective
          (h.trans (map_zero _).symm))) (by decide)
      refine hw (hinj ?_); rw [map_zero]; ext ⟨v, hv⟩
      rcases hv with rfl | rfl <;> simp [cl3KerLinearEquiv, cl3KerVec]
    · rintro rfl
      have hw : cl3KerLinearEquiv f_out (1, 0) ≠ 0 := fun h ↦
        absurd (congrArg Prod.fst ((cl3KerLinearEquiv f_out).injective
          (h.trans (map_zero _).symm))) (by decide)
      refine hw (hinj ?_); rw [map_zero]; ext ⟨v, hv⟩
      rcases hv with rfl | rfl <;> simp [cl3KerLinearEquiv, cl3KerVec]
    · rintro rfl
      have hw : cl3KerLinearEquiv f_out (1, -1) ≠ 0 := fun h ↦
        absurd (congrArg Prod.fst ((cl3KerLinearEquiv f_out).injective
          (h.trans (map_zero _).symm))) (by decide)
      refine hw (hinj ?_); rw [map_zero]; ext ⟨v, hv⟩
      rcases hv with rfl | rfl <;> simp [cl3KerLinearEquiv, cl3KerVec]
  · rintro ⟨hne0, hne1, hne2⟩
    rw [injective_iff_map_eq_zero]; intro σ hσ0
    obtain ⟨⟨a, b⟩, rfl⟩ := (cl3KerLinearEquiv f_out).surjective σ
    let T : Finset (Fin 3 × Fin 2) := Finset.univ.filter (· ∈ S)
    have hT_card : #T = 2 := by
      rw [← Fintype.card_coe]
      exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [T])).trans hcard_S
    obtain ⟨u, w, huw, hT_eq⟩ := Finset.card_eq_two.mp hT_card
    have hmem_iff : ∀ x, x ∈ S ↔ x = u ∨ x = w := fun x ↦ by
      have hx : x ∈ T ↔ x ∈ ({u, w} : Finset (Fin 3 × Fin 2)) := by rw [hT_eq]
      simpa [T] using hx
    have hS_eq : S = {u, w} := Set.ext hmem_iff
    rcases u with ⟨u₁, u₂⟩; rcases w with ⟨w₁, w₂⟩
    have huw1 : u₁ ≠ w₁ := by
      intro h1; subst h1
      have hb_ne : u₂ ≠ w₂ := fun h2 ↦ huw (Prod.ext rfl h2)
      have hrung : ({(u₁, u₂), (u₁, w₂)} : Set (Fin 3 × Fin 2)) = {(u₁, 0), (u₁, 1)} := by
        fin_cases u₂ <;> fin_cases w₂
        exacts [(hb_ne rfl).elim, rfl, Set.pair_comm (u₁, 1) (u₁, 0), (hb_ne rfl).elim]
      rw [hrung] at hS_eq; fin_cases u₁; exacts [hne0 hS_eq, hne1 hS_eq, hne2 hS_eq]
    have hu0 : cl3KerVec a b (u₁, u₂) = 0 :=
      congrFun hσ0 ⟨(u₁, u₂), (hmem_iff _).mpr (Or.inl rfl)⟩
    have hw0 : cl3KerVec a b (w₁, w₂) = 0 :=
      congrFun hσ0 ⟨(w₁, w₂), (hmem_iff _).mpr (Or.inr rfl)⟩
    have hu_z : cl3KerVec a b (u₁, 0) = 0 := by
      fin_cases u₁ <;> fin_cases u₂ <;> simp only [cl3KerVec, neg_eq_zero] at hu0 ⊢ <;> exact hu0
    have hw_z : cl3KerVec a b (w₁, 0) = 0 := by
      fin_cases w₁ <;> fin_cases w₂ <;> simp only [cl3KerVec, neg_eq_zero] at hw0 ⊢ <;> exact hw0
    have hab : (a, b) = (0, 0) := by
      fin_cases u₁ <;> fin_cases w₁ <;> simp only [cl3KerVec] at hu_z hw_z
      · exact (huw1 rfl).elim
      · exact Prod.ext hu_z hw_z
      · exact Prod.ext hu_z (by linear_combination -hu_z - hw_z)
      · exact Prod.ext hw_z hu_z
      · exact (huw1 rfl).elim
      · exact Prod.ext (by linear_combination -hu_z - hw_z) hu_z
      · exact Prod.ext hw_z (by linear_combination -hu_z - hw_z)
      · exact Prod.ext (by linear_combination -hu_z - hw_z) hw_z
      · exact (huw1 rfl).elim
    exact (congrArg (cl3KerLinearEquiv f_out) hab).trans (map_zero _)

/-- Exact characterization of all free variable sets for the main SLE on `CL_3`: a vertex subset
`S` is a set of free variables if and only if `S` has cardinality `2` and is none of the three rungs
`{(0, 0), (0, 1)}`, `{(1, 0), (1, 1)}`, `{(2, 0), (2, 1)}`. -/
theorem isMainSLEFreeSet_cl3_iff (f_out : Face cl3Rot) (S : Set (Fin 3 × Fin 2)) :
    IsMainSLEFreeSet cl3Rot f_out S ↔
      S.ncard = 2 ∧ S ≠ {(0, 0), (0, 1)} ∧ S ≠ {(1, 0), (1, 1)} ∧ S ≠ {(2, 0), (2, 1)} := by
  constructor
  · intro hfree
    classical
    let _ : Fintype S := Fintype.ofFinite S
    let _ : Fintype (LinearMap.ker (mainSLEMap cl3Rot f_out)) := Fintype.ofFinite _
    have hcard_ker : Fintype.card (LinearMap.ker (mainSLEMap cl3Rot f_out)) = 9 := by
      rw [← Fintype.card_congr (cl3KerLinearEquiv f_out).toEquiv, Fintype.card_prod, ZMod.card]
    have hbij : Fintype.card (LinearMap.ker (mainSLEMap cl3Rot f_out)) =
        Fintype.card (S → ZMod 3) :=
      Fintype.card_congr (Equiv.ofBijective _ hfree)
    rw [hcard_ker, Fintype.card_fun, ZMod.card, Set.fintypeCard_eq_ncard] at hbij
    have hS2 : S.ncard = 2 :=
      (Nat.pow_right_injective (by decide : 2 ≤ 3) (by simpa using hbij)).symm
    exact ⟨hS2, (isMainSLEFreeSet_cl3_two_iff f_out hS2).mp hfree⟩
  · rintro ⟨hS2, hne⟩
    exact (isMainSLEFreeSet_cl3_two_iff f_out hS2).mpr hne

/-- On `CL_3`, a vertex subset `S` is a defining set for Heawood vectors if and only if `S` is
nonempty. -/
theorem isDefiningSet_cl3_iff_nonempty (S : Set (Fin 3 × Fin 2)) :
    IsDefiningSet cl3Rot S ↔ S.Nonempty := by
  rw [isDefiningSet_iff]
  have hspin_cases : ∀ σ, IsHeawoodVector cl3Rot σ → σ = cl3PosSpin ∨ σ = cl3NegSpin :=
    fun σ hσ ↦ (isHeawoodVector_cl3Rot_iff σ).mp hσ |>.imp
      (fun h ↦ by ext ⟨i, b⟩; fin_cases b; exacts [(h i).1, (h i).2])
      (fun h ↦ by ext ⟨i, b⟩; fin_cases b; exacts [(h i).1, (h i).2])
  refine ⟨fun hdef ↦ ?_, fun ⟨v, hvS⟩ σ₁ σ₂ h₁ h₂ heq ↦ ?_⟩
  · by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
    exact cl3PosSpin_ne_cl3NegSpin (0, 0)
      (congrFun (hdef isHeawoodVector_cl3PosSpin isHeawoodVector_cl3NegSpin
        (Set.eqOn_empty _ _)) (0, 0))
  · rcases hspin_cases σ₁ h₁ with rfl | rfl <;> rcases hspin_cases σ₂ h₂ with rfl | rfl
    · rfl
    · exact (cl3PosSpin_ne_cl3NegSpin v (heq hvS)).elim
    · exact (cl3PosSpin_ne_cl3NegSpin v (heq hvS).symm).elim
    · rfl

/-- Every singleton vertex `{v}` on `CL_3` is a minimal defining set (`m(CL_3) = 1`). -/
theorem isMinimalDefiningSet_cl3_singleton (v : Fin 3 × Fin 2) :
    IsMinimalDefiningSet cl3Rot {v} := by
  rw [isMinimalDefiningSet_iff]
  refine ⟨(isDefiningSet_cl3_iff_nonempty {v}).mpr ⟨v, rfl⟩, fun u hu ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hu, Set.sdiff_self, isDefiningSet_cl3_iff_nonempty]
  exact Set.not_nonempty_empty

/-- No vertex subset of `CL_3` of cardinality at least `2` (in particular, neither a `2`-element
main-SLE free set nor any `3`-element subset) is a minimal defining set. -/
theorem not_isMinimalDefiningSet_cl3_of_two_le_ncard {S : Set (Fin 3 × Fin 2)}
    (hS : 2 ≤ S.ncard) : ¬ IsMinimalDefiningSet cl3Rot S := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let T : Finset (Fin 3 × Fin 2) := Finset.univ.filter (· ∈ S)
  have hT_card : 1 < #T := by
    have hcard : Fintype.card S = S.ncard := Set.fintypeCard_eq_ncard S
    have hco : #T = Fintype.card S := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [T])
    omega
  obtain ⟨u, huT, w, hwT, huw⟩ := Finset.one_lt_card.mp hT_card
  rw [isMinimalDefiningSet_iff]; rintro ⟨_, hmin⟩
  exact hmin u (Finset.mem_filter.mp huT).2
    ((isDefiningSet_cl3_iff_nonempty (S \ {u})).mpr ⟨w, (Finset.mem_filter.mp hwT).2, huw.symm⟩)

/-- Exact characterization of minimal defining sets on `CL_3`: `S` is minimal defining if and only
if `S.ncard = 1`. -/
theorem isMinimalDefiningSet_cl3_iff_ncard_eq_one (S : Set (Fin 3 × Fin 2)) :
    IsMinimalDefiningSet cl3Rot S ↔ S.ncard = 1 := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = S.ncard := Set.fintypeCard_eq_ncard S
  refine ⟨fun hmin ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (isDefiningSet_cl3_iff_nonempty S).mp hmin.1
    have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
    by_contra hne1; exact not_isMinimalDefiningSet_cl3_of_two_le_ncard (by omega) hmin
  · obtain ⟨⟨v, hv⟩, huniq⟩ := Fintype.card_eq_one_iff.mp (hcard.trans h1)
    have hS_eq : S = {v} :=
      Set.ext fun x ↦ ⟨fun hx ↦ congrArg Subtype.val (huniq ⟨x, hx⟩), fun hx ↦ hx.symm ▸ hv⟩
    exact hS_eq ▸ isMinimalDefiningSet_cl3_singleton v

/-! ### 4. Complete Zebra Classification on `CL_3` -/

private instance : DecidableRel (circularLadder 3).WalkStep :=
  fun u v ↦ decidable_of_iff (u = v ∨ (circularLadder 3).Adj u v) (walkStep_iff _ u v).symm

private abbrev cl3NoHoles : Fin 0 → List (Fin 3 × Fin 2) := fun i ↦ i.elim0

private def cl3FaceSet : Fin 5 → Finset (Fin 3 × Fin 2)
  | ⟨0, _⟩ => {(0, 0), (1, 0), (1, 1), (0, 1)}
  | ⟨1, _⟩ => {(1, 0), (2, 0), (2, 1), (1, 1)}
  | ⟨2, _⟩ => {(2, 0), (0, 0), (0, 1), (2, 1)}
  | ⟨3, _⟩ => {(0, 0), (1, 0), (2, 0)}
  | ⟨4, _⟩ => {(0, 1), (1, 1), (2, 1)}

private def cl3FaceByIdx : Fin 5 → Face cl3Rot
  | ⟨0, _⟩ => cl3OuterFace
  | ⟨1, _⟩ => clQuadFace (by decide : 2 < 3) 1
  | ⟨2, _⟩ => clQuadFace (by decide : 2 < 3) 2
  | ⟨3, _⟩ => clInnerFace (by decide : 2 < 3)
  | ⟨4, _⟩ => clOuterFace (by decide : 2 < 3)

private lemma cl3FaceByIdx_surjective (f : Face cl3Rot) : ∃ k : Fin 5, f = cl3FaceByIdx k := by
  rcases face_circularLadderRot_cases (by decide : 2 < 3) f with ⟨i, rfl⟩ | rfl | rfl
  · fin_cases i; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

private lemma mem_faceVertSet_cl3FaceByIdx (k : Fin 5) (v : Fin 3 × Fin 2) :
    v ∈ faceVertSet cl3Rot (cl3FaceByIdx k) ↔ v ∈ cl3FaceSet k := by
  rcases v with ⟨j, b⟩; fin_cases k
  · change (j, b) ∈ faceVertSet cl3Rot cl3OuterFace ↔ (j, b) ∈ cl3FaceSet 0
    rw [faceVertSet_cl3OuterFace]; simp [cl3FaceSet]
  · change (j, b) ∈ faceVertSet cl3Rot (clQuadFace (by decide : 2 < 3) 1) ↔ (j, b) ∈ cl3FaceSet 1
    rw [faceVertSet_clQuadFace (by decide : 2 < 3) 1]
    simp [cl3FaceSet, show (1 : Fin 3) + 1 = 2 by decide]
  · change (j, b) ∈ faceVertSet cl3Rot (clQuadFace (by decide : 2 < 3) 2) ↔ (j, b) ∈ cl3FaceSet 2
    rw [faceVertSet_clQuadFace (by decide : 2 < 3) 2]
    simp [cl3FaceSet, show (2 : Fin 3) + 1 = 0 by decide]
  · change (j, b) ∈ faceVertSet cl3Rot (clInnerFace (by decide : 2 < 3)) ↔ (j, b) ∈ cl3FaceSet 3
    rw [faceVertSet_clInnerFace (by decide : 2 < 3)]
    fin_cases j <;> fin_cases b <;> simp [cl3FaceSet]
  · change (j, b) ∈ faceVertSet cl3Rot (clOuterFace (by decide : 2 < 3)) ↔ (j, b) ∈ cl3FaceSet 4
    rw [faceVertSet_clOuterFace (by decide : 2 < 3)]
    fin_cases j <;> fin_cases b <;> simp [cl3FaceSet]

private lemma cl3_dart_faces_eq {u v : Fin 3 × Fin 2} {k₁ k₂ : Fin 5}
    (honly : ∀ r : Fin 5, u ∈ cl3FaceSet r → v ∈ cl3FaceSet r → r = k₁ ∨ r = k₂)
    (d : (circularLadder 3).Dart) (hu : d.fst = u) (hv : d.snd = v) :
    (faceOf cl3Rot d = cl3FaceByIdx k₁ ∧ faceOf cl3Rot d.symm = cl3FaceByIdx k₂) ∨
      (faceOf cl3Rot d = cl3FaceByIdx k₂ ∧ faceOf cl3Rot d.symm = cl3FaceByIdx k₁) := by
  obtain ⟨a, ha⟩ := cl3FaceByIdx_surjective (faceOf cl3Rot d)
  obtain ⟨b, hb⟩ := cl3FaceByIdx_surjective (faceOf cl3Rot d.symm)
  have hua : u ∈ cl3FaceSet a := (mem_faceVertSet_cl3FaceByIdx a u).mp (ha ▸ ⟨d, rfl, hu⟩)
  have hva : v ∈ cl3FaceSet a := (mem_faceVertSet_cl3FaceByIdx a v).mp
    (ha ▸ ⟨cl3Rot.facePerm d, faceOf_facePerm cl3Rot d, (cl3Rot.fst_rot d.symm).trans hv⟩)
  have hvb : v ∈ cl3FaceSet b := (mem_faceVertSet_cl3FaceByIdx b v).mp (hb ▸ ⟨d.symm, rfl, hv⟩)
  have hub : u ∈ cl3FaceSet b := (mem_faceVertSet_cl3FaceByIdx b u).mp
    (hb ▸ ⟨cl3Rot.facePerm d.symm, faceOf_facePerm cl3Rot d.symm,
      (cl3Rot.fst_rot d.symm.symm).trans hu⟩)
  have hab : a ≠ b := fun h ↦
    faceOf_ne_faceOf_symm (isVertexConnected_two_circularLadder (by decide : 2 < 3))
      (isPlanarMap_circularLadderRot (by decide : 2 < 3)) d (ha.trans (h ▸ hb.symm))
  rcases honly a hua hva with rfl | rfl <;> rcases honly b hub hvb with rfl | rfl
  exacts [(hab rfl).elim, Or.inl ⟨ha, hb⟩, Or.inr ⟨ha, hb⟩, (hab rfl).elim]

private lemma mem_cycleEdgeSet_iff_fin {V : Type*} (C : List V) (e : Sym2 V) :
    e ∈ SimpleGraph.cycleEdgeSet C ↔
      ∃ i : Fin C.length,
        e = s(C[i.val], C[(i.val + 1) % C.length]'(Nat.mod_lt _
          (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) :=
  ⟨fun ⟨⟨_, _⟩, ⟨i, hi, hp⟩, he⟩ ↦
    ⟨⟨i, hi⟩, he.trans (by rw [congrArg Prod.fst hp, congrArg Prod.snd hp])⟩,
   fun ⟨i, hi⟩ ↦ hi ▸ ⟨(_, _), ⟨i.val, i.isLt, rfl⟩, rfl⟩⟩

private lemma cl3FaceByIdx_mem_internal_of_adj_outer {C : List (Fin 3 × Fin 2)}
    (hC : IsSimpleCycle (circularLadder 3) C) {u v : Fin 3 × Fin 2}
    (hadj : (circularLadder 3).Adj u v) {k : Fin 5}
    (honly : ∀ r : Fin 5, u ∈ cl3FaceSet r → v ∈ cl3FaceSet r → r = 0 ∨ r = k)
    (he : s(u, v) ∈ SimpleGraph.cycleEdgeSet C) :
    cl3FaceByIdx k ∈ cycleInternalFaces cl3Rot cl3OuterFace C := by
  let d : (circularLadder 3).Dart := ⟨(u, v), hadj⟩
  have hχ := isCycleSide_cycleDartSide (isPlanarMap_circularLadderRot (by decide : 2 < 3)) hC
  have hne : cycleDartSide cl3Rot C d.symm ≠ cycleDartSide cl3Rot C d := by
    rw [hχ.2.2.1 d he]; cases cycleDartSide cl3Rot C d <;> decide
  change cycleFaceSide cl3Rot C (cl3FaceByIdx k) ≠ cycleFaceSide cl3Rot C (cl3FaceByIdx 0)
  rcases cl3_dart_faces_eq honly d rfl rfl with ⟨hd0, hdk⟩ | ⟨hdk, hd0⟩ <;>
    rw [← hd0, ← hdk, cycleFaceSide_faceOf, cycleFaceSide_faceOf]
  exacts [hne, hne.symm]

private lemma cl3_dart_mem_faceBody_of_both {C : List (Fin 3 × Fin 2)}
    {u v : Fin 3 × Fin 2} {k₁ k₂ : Fin 5}
    (honly : ∀ r : Fin 5, u ∈ cl3FaceSet r → v ∈ cl3FaceSet r → r = k₁ ∨ r = k₂)
    (hk₁ : cl3FaceByIdx k₁ ∈ cycleInternalFaces cl3Rot cl3OuterFace C)
    (hk₂ : cl3FaceByIdx k₂ ∈ cycleInternalFaces cl3Rot cl3OuterFace C)
    (d : (circularLadder 3).Dart) (hu : d.fst = u) (hv : d.snd = v) :
    faceOf cl3Rot d ∈ cycleInternalFaces cl3Rot cl3OuterFace C \
        ⋃ i : Fin 0, cycleInternalFaces cl3Rot cl3OuterFace (cl3NoHoles i) ∧
      faceOf cl3Rot d.symm ∈ cycleInternalFaces cl3Rot cl3OuterFace C \
        ⋃ i : Fin 0, cycleInternalFaces cl3Rot cl3OuterFace (cl3NoHoles i) := by
  rcases cl3_dart_faces_eq honly d hu hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hk₁, hk₂]

private lemma ncard_coe_cl3Finset (A : Finset (Fin 3 × Fin 2)) :
    (A : Set (Fin 3 × Fin 2)).ncard = #A := by
  classical
  let _ : Fintype (A : Set (Fin 3 × Fin 2)) := Fintype.ofFinite _
  rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)

private def mkNoHoleZebraStruct (C : List (Fin 3 × Fin 2))
    (hC : IsSimpleCycle (circularLadder 3) C)
    (W : Set (Fin 3 × Fin 2)) (hW_sub : W ⊆ {v | v ∈ C})
    (heven : Even (W ∩ {v | v ∈ C}).ncard) (m : ℕ) (pS pE : Fin m → Fin 3 × Fin 2)
    (pW : ∀ j : Fin m, (circularLadder 3).Walk (pS j) (pE j))
    (hpath : ∀ j, (pW j).IsPath) (hne : ∀ j, pS j ≠ pE j)
    (hW_eq : W = ⋃ j, ({pS j, pE j} : Set (Fin 3 × Fin 2)))
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint {v | v ∈ (pW j₁).support} {v | v ∈ (pW j₂).support})
    (hint : ∀ j, ∀ v ∈ (pW j).support.tail.dropLast,
      v ∈ cycleInternalVerts cl3Rot cl3OuterFace C)
    (hdart : ∀ j, ∀ d ∈ (pW j).darts,
      faceOf cl3Rot d ∈ cycleInternalFaces cl3Rot cl3OuterFace C \
          ⋃ i : Fin 0, cycleInternalFaces cl3Rot cl3OuterFace (cl3NoHoles i) ∧
        faceOf cl3Rot d.symm ∈ cycleInternalFaces cl3Rot cl3OuterFace C \
          ⋃ i : Fin 0, cycleInternalFaces cl3Rot cl3OuterFace (cl3NoHoles i)) :
    ZebraStruct cl3Rot cl3OuterFace where
  outerCycle := C; isSimpleCycle_outer := hC; numHoles := 0; holeCycle := cl3NoHoles
  isSimpleCycle_hole := fun i ↦ i.elim0; hole_subset_internal := fun i ↦ i.elim0
  pairwise_disjoint_holes := fun i ↦ i.elim0; chosenVerts := W
  chosenVerts_subset := fun _ hx ↦ Or.inl (hW_sub hx); even_chosen_outer := heven
  even_chosen_hole := fun i ↦ i.elim0; numPaths := m; pathStart := pS; pathEnd := pE
  pathWalk := pW; isPath_pathWalk := hpath; pathStart_ne_pathEnd := hne
  chosenVerts_eq_endpoints := hW_eq; pairwise_disjoint_paths := hdisj
  path_internal_subset := fun j v hv ↦ ⟨hint j v hv, by simp⟩; path_dart_mem_faceBody := hdart

private lemma isZebra_of_pureCycle {C : List (Fin 3 × Fin 2)}
    (hC : IsSimpleCycle (circularLadder 3) C) :
    IsZebra cl3Rot cl3OuterFace {v | v ∈ C} := by
  refine ⟨mkNoHoleZebraStruct C hC ∅ (Set.empty_subset _) (by simp [Even.zero])
    0 (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
    (fun j ↦ j.elim0) (by ext; simp) (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0), ?_⟩
  change {v | v ∈ C} = (({v | v ∈ C} ∪ ⋃ i : Fin 0, {v | v ∈ cl3NoHoles i}) ∪
    ⋃ j : Fin 0, _) \ ∅
  ext x; simp

private lemma isZebra_of_oneChord {C : List (Fin 3 × Fin 2)}
    (hC : IsSimpleCycle (circularLadder 3) C) {u w : Fin 3 × Fin 2}
    (hadj : (circularLadder 3).Adj u w) (hu : u ∈ C) (hw : w ∈ C) {k₁ k₂ : Fin 5}
    (honly : ∀ r : Fin 5, u ∈ cl3FaceSet r → w ∈ cl3FaceSet r → r = k₁ ∨ r = k₂)
    (hk₁ : cl3FaceByIdx k₁ ∈ cycleInternalFaces cl3Rot cl3OuterFace C)
    (hk₂ : cl3FaceByIdx k₂ ∈ cycleInternalFaces cl3Rot cl3OuterFace C) :
    IsZebra cl3Rot cl3OuterFace ({v | v ∈ C} \ {u, w}) := by
  let Wf : Finset (Fin 3 × Fin 2) := {u, w}
  have heven : Even (({u, w} : Set (Fin 3 × Fin 2)) ∩ {v | v ∈ C}).ncard := by
    have heq : ({u, w} : Set (Fin 3 × Fin 2)) ∩ {v | v ∈ C} = (Wf : Set (Fin 3 × Fin 2)) := by
      ext x; simp only [Wf, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
    rw [heq, ncard_coe_cl3Finset, Finset.card_pair hadj.ne]; exact ⟨1, rfl⟩
  refine ⟨mkNoHoleZebraStruct C hC {u, w}
    (fun _ hx ↦ by rcases hx with rfl | rfl <;> assumption) heven
    1 (fun _ ↦ u) (fun _ ↦ w) (fun _ ↦ Walk.cons hadj Walk.nil)
    (fun _ ↦ Walk.IsPath.mk' (by simp [hadj.ne])) (fun _ ↦ hadj.ne) (by ext; simp)
    (fun j₁ j₂ hj ↦ (hj (Subsingleton.elim j₁ j₂)).elim)
    (fun _ _ hv ↦ by simp at hv)
    (fun _ d hd ↦ by
      simp only [Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd; subst hd
      exact cl3_dart_mem_faceBody_of_both honly hk₁ hk₂ ⟨(u, w), hadj⟩ rfl rfl), ?_⟩
  change {v | v ∈ C} \ {u, w} = (({v | v ∈ C} ∪ ⋃ i : Fin 0, {v | v ∈ cl3NoHoles i}) ∪
    ⋃ _ : Fin 1, {v | v ∈ (Walk.cons hadj Walk.nil).support}) \ {u, w}
  ext x; simp; tauto

private lemma isZebra_of_twoChords {C : List (Fin 3 × Fin 2)}
    (hC : IsSimpleCycle (circularLadder 3) C) {u₀ w₀ u₁ w₁ : Fin 3 × Fin 2}
    (hadj₀ : (circularLadder 3).Adj u₀ w₀) (hadj₁ : (circularLadder 3).Adj u₁ w₁)
    (hu₀ : u₀ ∈ C) (hw₀ : w₀ ∈ C) (hu₁ : u₁ ∈ C) (hw₁ : w₁ ∈ C)
    (hcard4 : #({u₀, w₀, u₁, w₁} : Finset (Fin 3 × Fin 2)) = 4) {a₁ a₂ b₁ b₂ : Fin 5}
    (honly₀ : ∀ r : Fin 5, u₀ ∈ cl3FaceSet r → w₀ ∈ cl3FaceSet r → r = a₁ ∨ r = a₂)
    (ha₁ : cl3FaceByIdx a₁ ∈ cycleInternalFaces cl3Rot cl3OuterFace C)
    (ha₂ : cl3FaceByIdx a₂ ∈ cycleInternalFaces cl3Rot cl3OuterFace C)
    (honly₁ : ∀ r : Fin 5, u₁ ∈ cl3FaceSet r → w₁ ∈ cl3FaceSet r → r = b₁ ∨ r = b₂)
    (hb₁ : cl3FaceByIdx b₁ ∈ cycleInternalFaces cl3Rot cl3OuterFace C)
    (hb₂ : cl3FaceByIdx b₂ ∈ cycleInternalFaces cl3Rot cl3OuterFace C) :
    IsZebra cl3Rot cl3OuterFace ({v | v ∈ C} \ {u₀, w₀, u₁, w₁}) := by
  let Wf : Finset (Fin 3 × Fin 2) := {u₀, w₀, u₁, w₁}
  have hWf4 : #Wf = 4 := hcard4
  have hdisj01 : Disjoint ({u₀, w₀} : Set (Fin 3 × Fin 2)) {u₁, w₁} := by
    rw [Set.disjoint_left]; intro x hx0 hx1
    let B : Finset (Fin 3 × Fin 2) := if x = u₁ then {u₀, w₀, w₁} else {u₀, w₀, u₁}
    have hsub : Wf ⊆ B := fun y hy ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 hx1
      dsimp only [Wf, B] at hy ⊢; split_ifs with hxu₁
      · subst hxu₁; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hx0 with rfl | rfl <;> tauto
      · have hxw₁ : x = w₁ := hx1.resolve_left hxu₁
        subst hxw₁; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hx0 with rfl | rfl <;> tauto
    have hB3 : #B ≤ 3 := by dsimp only [B]; split_ifs <;> exact Finset.card_le_three
    have := Finset.card_le_card hsub; omega
  have heven : Even (({u₀, w₀, u₁, w₁} : Set (Fin 3 × Fin 2)) ∩ {v | v ∈ C}).ncard := by
    have heq : ({u₀, w₀, u₁, w₁} : Set (Fin 3 × Fin 2)) ∩ {v | v ∈ C} =
        (Wf : Set (Fin 3 × Fin 2)) := by
      ext x; simp only [Wf, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl | rfl | rfl <;> assumption⟩⟩
    rw [heq, ncard_coe_cl3Finset, hcard4]; exact ⟨2, rfl⟩
  let pS : Fin 2 → Fin 3 × Fin 2 | ⟨0, _⟩ => u₀ | ⟨1, _⟩ => u₁
  let pE : Fin 2 → Fin 3 × Fin 2 | ⟨0, _⟩ => w₀ | ⟨1, _⟩ => w₁
  let pW : ∀ j : Fin 2, (circularLadder 3).Walk (pS j) (pE j)
    | ⟨0, _⟩ => Walk.cons hadj₀ Walk.nil | ⟨1, _⟩ => Walk.cons hadj₁ Walk.nil
  refine ⟨mkNoHoleZebraStruct C hC {u₀, w₀, u₁, w₁}
    (fun _ hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> assumption) heven 2 pS pE pW
    (fun j ↦ by
      fin_cases j
      · exact Walk.IsPath.mk' (by change [u₀, w₀].Nodup; simp [hadj₀.ne])
      · exact Walk.IsPath.mk' (by change [u₁, w₁].Nodup; simp [hadj₁.ne]))
    (fun j ↦ by fin_cases j; exacts [hadj₀.ne, hadj₁.ne])
    (by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion,
        Fin.exists_fin_two]
      change (x = u₀ ∨ x = w₀ ∨ x = u₁ ∨ x = w₁) ↔ (x = u₀ ∨ x = w₀) ∨ (x = u₁ ∨ x = w₁); tauto)
    (fun j₁ j₂ hj ↦ by
      fin_cases j₁ <;> fin_cases j₂
      · exact (hj rfl).elim
      · change Disjoint {v | v ∈ [u₀, w₀]} {v | v ∈ [u₁, w₁]}
        exact Set.disjoint_left.mpr fun x h1 h2 ↦ Set.disjoint_left.mp hdisj01
          (by simpa using h1) (by simpa using h2)
      · change Disjoint {v | v ∈ [u₁, w₁]} {v | v ∈ [u₀, w₀]}
        exact Set.disjoint_left.mpr fun x h1 h2 ↦ Set.disjoint_left.mp hdisj01.symm
          (by simpa using h1) (by simpa using h2)
      · exact (hj rfl).elim)
    (fun j _ hv ↦ by fin_cases j <;> simp [pW] at hv)
    (fun j d hd ↦ by
      fin_cases j
      · simp only [pW, Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd; subst hd
        exact cl3_dart_mem_faceBody_of_both honly₀ ha₁ ha₂ ⟨(u₀, w₀), hadj₀⟩ rfl rfl
      · simp only [pW, Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd; subst hd
        exact cl3_dart_mem_faceBody_of_both honly₁ hb₁ hb₂ ⟨(u₁, w₁), hadj₁⟩ rfl rfl), ?_⟩
  change {v | v ∈ C} \ {u₀, w₀, u₁, w₁} =
    (({v | v ∈ C} ∪ ⋃ i : Fin 0, {v | v ∈ cl3NoHoles i}) ∪
      ⋃ j : Fin 2, {v | v ∈ (pW j).support}) \ {u₀, w₀, u₁, w₁}
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Fin.exists_fin_two,
    IsEmpty.exists_iff, or_false]
  change (x ∈ C ∧ x ∉ ({u₀, w₀, u₁, w₁} : Set _)) ↔
    ((x ∈ C ∨ x ∈ [u₀, w₀] ∨ x ∈ [u₁, w₁]) ∧ x ∉ ({u₀, w₀, u₁, w₁} : Set _))
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private def cl3OuterCycleList : List (Fin 3 × Fin 2) := [(0, 0), (1, 0), (1, 1), (0, 1)]

private lemma isSimpleCycle_cl3OuterCycleList :
    IsSimpleCycle (circularLadder 3) cl3OuterCycleList :=
  ⟨⟨List.cons_ne_nil _ _, by decide, by decide⟩, by decide, by decide⟩

private lemma cl3OuterCycle_internalFaces :
    cl3FaceByIdx 1 ∈ cycleInternalFaces cl3Rot cl3OuterFace cl3OuterCycleList ∧
      cl3FaceByIdx 2 ∈ cycleInternalFaces cl3Rot cl3OuterFace cl3OuterCycleList ∧
      cl3FaceByIdx 3 ∈ cycleInternalFaces cl3Rot cl3OuterFace cl3OuterCycleList ∧
      cl3FaceByIdx 4 ∈ cycleInternalFaces cl3Rot cl3OuterFace cl3OuterCycleList :=
  ⟨cl3FaceByIdx_mem_internal_of_adj_outer isSimpleCycle_cl3OuterCycleList (u := (1, 0))
      (v := (1, 1)) (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide),
   cl3FaceByIdx_mem_internal_of_adj_outer isSimpleCycle_cl3OuterCycleList (u := (0, 0))
      (v := (0, 1)) (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide),
   cl3FaceByIdx_mem_internal_of_adj_outer isSimpleCycle_cl3OuterCycleList (u := (0, 0))
      (v := (1, 0)) (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide),
   cl3FaceByIdx_mem_internal_of_adj_outer isSimpleCycle_cl3OuterCycleList (u := (0, 1))
      (v := (1, 1)) (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide)⟩

private lemma cl3OuterCycle_internalVerts :
    ((2, 0) : Fin 3 × Fin 2) ∈ cycleInternalVerts cl3Rot cl3OuterFace cl3OuterCycleList ∧
      ((2, 1) : Fin 3 × Fin 2) ∈ cycleInternalVerts cl3Rot cl3OuterFace cl3OuterCycleList := by
  obtain ⟨_, _, h3, h4⟩ := cl3OuterCycle_internalFaces
  exact ⟨⟨Set.mem_biUnion h3 ((mem_faceVertSet_cl3FaceByIdx 3 (2, 0)).mpr (by decide)), by decide⟩,
    ⟨Set.mem_biUnion h4 ((mem_faceVertSet_cl3FaceByIdx 4 (2, 1)).mpr (by decide)), by decide⟩⟩

private lemma cl3OuterCycle_dart_mem_faceBody {d : (circularLadder 3).Dart}
    (hnot : d.fst ∉ cl3FaceSet 0 ∨ d.snd ∉ cl3FaceSet 0) :
    faceOf cl3Rot d ∈ cycleInternalFaces cl3Rot cl3OuterFace cl3OuterCycleList \
        ⋃ i : Fin 0, cycleInternalFaces cl3Rot cl3OuterFace (cl3NoHoles i) ∧
      faceOf cl3Rot d.symm ∈ cycleInternalFaces cl3Rot cl3OuterFace cl3OuterCycleList \
        ⋃ i : Fin 0, cycleInternalFaces cl3Rot cl3OuterFace (cl3NoHoles i) := by
  obtain ⟨h1, h2, h3, h4⟩ := cl3OuterCycle_internalFaces
  have hmem : ∀ f : Face cl3Rot, f ≠ cl3OuterFace →
      f ∈ cycleInternalFaces cl3Rot cl3OuterFace cl3OuterCycleList := fun f hf ↦ by
    obtain ⟨k, rfl⟩ := cl3FaceByIdx_surjective f
    fin_cases k; exacts [(hf rfl).elim, h1, h2, h3, h4]
  have hne : ∀ e : (circularLadder 3).Dart,
      e.fst ∉ cl3FaceSet 0 ∨ e.snd ∉ cl3FaceSet 0 → faceOf cl3Rot e ≠ cl3OuterFace :=
    fun e he h0 ↦ by
      have h0' : faceOf cl3Rot e = cl3FaceByIdx 0 := h0
      rcases he with hf | hs
      · exact hf ((mem_faceVertSet_cl3FaceByIdx 0 e.fst).mp (h0' ▸ ⟨e, rfl, rfl⟩))
      · exact hs ((mem_faceVertSet_cl3FaceByIdx 0 e.snd).mp
          (h0' ▸ ⟨cl3Rot.facePerm e, faceOf_facePerm cl3Rot e, cl3Rot.fst_rot e.symm⟩))
  exact ⟨⟨hmem _ (hne d hnot), by simp⟩, ⟨hmem _ (hne d.symm hnot.symm), by simp⟩⟩

private lemma isZebra_cl3OuterCycle_twoEdgePath {u m w : Fin 3 × Fin 2}
    (h1 : (circularLadder 3).Adj u m) (h2 : (circularLadder 3).Adj m w) (huw : u ≠ w)
    (hu : u ∈ cl3OuterCycleList) (hw : w ∈ cl3OuterCycleList)
    (hm_in : m ∈ cycleInternalVerts cl3Rot cl3OuterFace cl3OuterCycleList)
    (hm_not0 : m ∉ cl3FaceSet 0) :
    IsZebra cl3Rot cl3OuterFace (({v | v ∈ cl3OuterCycleList} ∪ {u, m, w}) \ {u, w}) := by
  let p : (circularLadder 3).Walk u w := Walk.cons h1 (Walk.cons h2 Walk.nil)
  let Wf : Finset (Fin 3 × Fin 2) := {u, w}
  have heven : Even (({u, w} : Set (Fin 3 × Fin 2)) ∩ {v | v ∈ cl3OuterCycleList}).ncard := by
    have heq : ({u, w} : Set (Fin 3 × Fin 2)) ∩ {v | v ∈ cl3OuterCycleList} =
        (Wf : Set (Fin 3 × Fin 2)) := by
      ext x; simp only [Wf, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
    rw [heq, ncard_coe_cl3Finset, Finset.card_pair huw]; exact ⟨1, rfl⟩
  refine ⟨mkNoHoleZebraStruct cl3OuterCycleList isSimpleCycle_cl3OuterCycleList {u, w}
    (fun _ hx ↦ by rcases hx with rfl | rfl <;> assumption) heven
    1 (fun _ ↦ u) (fun _ ↦ w) (fun _ ↦ p) (fun _ ↦ Walk.IsPath.mk' (by simp [p, h1.ne, h2.ne, huw]))
    (fun _ ↦ huw) (by ext; simp)
    (fun j₁ j₂ hj ↦ (hj (Subsingleton.elim j₁ j₂)).elim)
    (fun _ v hv ↦ by
      simp only [p, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.mem_singleton] at hv
      exact hv ▸ hm_in)
    (fun _ d hd ↦ by
      simp only [p, Walk.darts_cons, Walk.darts_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      rcases hd with rfl | rfl
      · exact cl3OuterCycle_dart_mem_faceBody (Or.inr hm_not0)
      · exact cl3OuterCycle_dart_mem_faceBody (Or.inl hm_not0)), ?_⟩
  change (({v | v ∈ cl3OuterCycleList} ∪ {u, m, w}) \ {u, w}) =
    (({v | v ∈ cl3OuterCycleList} ∪ ⋃ i : Fin 0, {v | v ∈ cl3NoHoles i}) ∪
      ⋃ _ : Fin 1, {v | v ∈ p.support}) \ {u, w}
  ext x; simp [p]; tauto

/-- Each of the three rungs `{(0, 0), (0, 1)}`, `{(1, 0), (1, 1)}`, and `{(2, 0), (2, 1)}` is a
`2`-element zebra of `cl3Rot` with respect to `cl3OuterFace`. -/
theorem isZebra_cl3_rung (i : Fin 3) : IsZebra cl3Rot cl3OuterFace {(i, 0), (i, 1)} := by
  fin_cases i
  · let C₀ : List (Fin 3 × Fin 2) := [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0)]
    have hC₀ : IsSimpleCycle (circularLadder 3) C₀ :=
      ⟨⟨List.cons_ne_nil _ _, by decide, by decide⟩, by decide, by decide⟩
    have hf1 := cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (1, 0)) (v := (1, 1))
      (k := 1) (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide)
    have hZ := isZebra_of_twoChords hC₀ (u₀ := (1, 0)) (w₀ := (2, 0))
      (u₁ := (1, 1)) (w₁ := (2, 1)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hf1
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 0)) (v := (1, 0))
        (k := 3) (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
      (by decide) hf1
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 1)) (v := (1, 1))
        (k := 4) (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
    rwa [show ({v | v ∈ C₀} \ {(1, 0), (2, 0), (1, 1), (2, 1)} : Set _) =
      {((0 : Fin 3), 0), ((0 : Fin 3), 1)} by ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [C₀]]
      at hZ
  · let C₀ : List (Fin 3 × Fin 2) := [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 1)]
    have hC₀ : IsSimpleCycle (circularLadder 3) C₀ :=
      ⟨⟨List.cons_ne_nil _ _, by decide, by decide⟩, by decide, by decide⟩
    have hf2 := cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 0)) (v := (0, 1))
      (k := 2) (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide)
    have hZ := isZebra_of_twoChords hC₀ (u₀ := (0, 0)) (w₀ := (2, 0))
      (u₁ := (2, 1)) (w₁ := (0, 1)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hf2
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 0)) (v := (1, 0))
        (k := 3) (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
      (by decide) hf2
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 1)) (v := (1, 1))
        (k := 4) (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
    rwa [show ({v | v ∈ C₀} \ {(0, 0), (2, 0), (2, 1), (0, 1)} : Set _) =
      {((1 : Fin 3), 0), ((1 : Fin 3), 1)} by ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [C₀]]
      at hZ
  · let pIn : (circularLadder 3).Walk (0, 0) (1, 0) :=
      Walk.cons (by decide : (circularLadder 3).Adj (0, 0) (2, 0))
        (Walk.cons (by decide : (circularLadder 3).Adj (2, 0) (1, 0)) Walk.nil)
    let pOut : (circularLadder 3).Walk (1, 1) (0, 1) :=
      Walk.cons (by decide : (circularLadder 3).Adj (1, 1) (2, 1))
        (Walk.cons (by decide : (circularLadder 3).Adj (2, 1) (0, 1)) Walk.nil)
    let pS : Fin 2 → Fin 3 × Fin 2 | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (1, 1)
    let pE : Fin 2 → Fin 3 × Fin 2 | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (0, 1)
    let pW : ∀ j : Fin 2, (circularLadder 3).Walk (pS j) (pE j) | ⟨0, _⟩ => pIn | ⟨1, _⟩ => pOut
    let Wf : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 0), (1, 1), (0, 1)}
    have heven : Even (({(0, 0), (1, 0), (1, 1), (0, 1)} : Set (Fin 3 × Fin 2)) ∩
        {v | v ∈ cl3OuterCycleList}).ncard := by
      have heq : ({(0, 0), (1, 0), (1, 1), (0, 1)} : Set (Fin 3 × Fin 2)) ∩
          {v | v ∈ cl3OuterCycleList} = (Wf : Set (Fin 3 × Fin 2)) := by
        ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [Wf, cl3OuterCycleList]
      rw [heq, ncard_coe_cl3Finset]; exact ⟨2, by decide⟩
    refine ⟨mkNoHoleZebraStruct cl3OuterCycleList isSimpleCycle_cl3OuterCycleList
      {(0, 0), (1, 0), (1, 1), (0, 1)}
      (fun _ hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> decide) heven
      2 pS pE pW (fun j ↦ by fin_cases j <;> exact Walk.IsPath.mk' (by decide))
      (fun j ↦ by fin_cases j <;> decide)
      (by ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [Fin.exists_fin_two, pS, pE])
      (fun j₁ j₂ hj ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · exact (hj rfl).elim
        · change Disjoint {v | v ∈ pIn.support} {v | v ∈ pOut.support}
          rw [Set.disjoint_left]; intro ⟨x, b⟩ h1 h2
          fin_cases x <;> fin_cases b <;> simp [pIn, pOut] at h1 h2
        · change Disjoint {v | v ∈ pOut.support} {v | v ∈ pIn.support}
          rw [Set.disjoint_left]; intro ⟨x, b⟩ h1 h2
          fin_cases x <;> fin_cases b <;> simp [pIn, pOut] at h1 h2
        · exact (hj rfl).elim)
      (fun j v hv ↦ by
        fin_cases j <;> simp only [pW, pIn, pOut, Walk.support_cons, Walk.support_nil,
          List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.mem_singleton] at hv
        exacts [hv ▸ cl3OuterCycle_internalVerts.1, hv ▸ cl3OuterCycle_internalVerts.2])
      (fun j d hd ↦ by
        fin_cases j <;>
          simp only [pW, pIn, pOut, Walk.darts_cons, Walk.darts_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hd <;> rcases hd with rfl | rfl
        exacts [cl3OuterCycle_dart_mem_faceBody (Or.inr (by decide)),
          cl3OuterCycle_dart_mem_faceBody (Or.inl (by decide)),
          cl3OuterCycle_dart_mem_faceBody (Or.inr (by decide)),
          cl3OuterCycle_dart_mem_faceBody (Or.inl (by decide))]), ?_⟩
    change ({((2 : Fin 3), 0), ((2 : Fin 3), 1)} : Set (Fin 3 × Fin 2)) =
      (({v | v ∈ cl3OuterCycleList} ∪ ⋃ i : Fin 0, {v | v ∈ cl3NoHoles i}) ∪
        ⋃ j : Fin 2, {v | v ∈ (pW j).support}) \ {(0, 0), (1, 0), (1, 1), (0, 1)}
    ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;>
      simp [cl3OuterCycleList, Fin.exists_fin_two, pS, pE, pW, pIn, pOut]

private lemma not_isMainSLEFreeSet_of_nonempty_combSupport_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {R : G.RotationScheme} {f_out : Face R}
    {c : InternalFace R f_out → ZMod 3} {S : Set V}
    (hne : (mainSLECombSupport R f_out c).Nonempty)
    (hsub : mainSLECombSupport R f_out c ⊆ S) :
    ¬ IsMainSLEFreeSet R f_out S := by
  classical
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  intro hfree; obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨σ, hσ⟩ := hfree.2 (fun u : S ↦ if u.1 = v₀ then 1 else 0)
  have hpair := sum_mainSLEComb_mul_eq_sum_mul_mainSLEMap R f_out c σ.1
  have hrhs : ∑ f : InternalFace R f_out, c f * mainSLEMap R f_out σ.1 f = 0 := by
    have hker : mainSLEMap R f_out σ.1 = 0 := LinearMap.mem_ker.mp σ.2
    exact Finset.sum_eq_zero fun f _ ↦ by simp [congrFun hker f]
  have hlhs : ∑ v : V, mainSLEComb R f_out c v * σ.1 v = mainSLEComb R f_out c v₀ := by
    rw [Finset.sum_eq_single v₀]
    · have hv₀_val : σ.1 v₀ = 1 := by simpa using congrFun hσ ⟨v₀, hsub hv₀⟩
      rw [hv₀_val, mul_one]
    · intro v _ hvv₀
      by_cases hvc : mainSLEComb R f_out c v = 0
      · rw [hvc, zero_mul]
      · have hv_val : σ.1 v = 0 := by
          simpa [hvv₀] using congrFun hσ ⟨v, hsub (mem_mainSLECombSupport_iff.mpr hvc)⟩
        rw [hv_val, mul_zero]
    · intro habs; exact (habs (Finset.mem_univ v₀)).elim
  exact (mem_mainSLECombSupport_iff.mp hv₀) (hlhs.symm.trans (hpair.trans hrhs))

/-- The empty set is not a zebra on `CL_3`. -/
theorem not_isZebra_cl3_empty : ¬ IsZebra cl3Rot cl3OuterFace ∅ := fun hZ ↦
  (not_isBipartite_circularLadder_iff_odd (by decide : 2 < 3)).mpr (by decide : Odd 3)
    (isBipartite_of_isZebra_empty
      (isVertexConnected_two_circularLadder (by decide : 2 < 3))
      (isRegularOfDegree_three_circularLadder (by decide : 2 < 3))
      (isPlanarMap_circularLadderRot (by decide : 2 < 3)) hZ)

/-- No singleton vertex `{v}` is a zebra on `CL_3`. -/
theorem not_isZebra_cl3_singleton (v : Fin 3 × Fin 2) :
    ¬ IsZebra cl3Rot cl3OuterFace {v} := by
  intro hZ
  obtain ⟨c, hc⟩ := isMainSLESupport_of_isZebra
    (isVertexConnected_two_circularLadder (by decide : 2 < 3))
    (isRegularOfDegree_three_circularLadder (by decide : 2 < 3))
    (isPlanarMap_circularLadderRot (by decide : 2 < 3)) hZ
  let w : Fin 3 × Fin 2 := (v.1 + 1, v.2)
  have hvw_fst : v.1 ≠ w.1 := by rcases v with ⟨i, _⟩; dsimp only [w]; fin_cases i <;> decide
  have hvw : v ≠ w := fun h ↦ hvw_fst (congrArg Prod.fst h)
  let Wf : Finset (Fin 3 × Fin 2) := {v, w}
  have hncard : ({v, w} : Set (Fin 3 × Fin 2)).ncard = 2 := by
    have heq : ({v, w} : Set (Fin 3 × Fin 2)) = (Wf : Set (Fin 3 × Fin 2)) := by simp [Wf]
    rw [heq, ncard_coe_cl3Finset, Finset.card_pair hvw]
  have hnot_rung : ∀ i : Fin 3, ({v, w} : Set (Fin 3 × Fin 2)) ≠ {(i, 0), (i, 1)} := fun i heq ↦ by
    have hv_mem : v ∈ ({(i, 0), (i, 1)} : Set _) := heq ▸ Set.mem_insert v {w}
    have hw_mem : w ∈ ({(i, 0), (i, 1)} : Set _) := heq ▸ Set.mem_insert_of_mem v rfl
    have hvi : v.1 = i := by rcases hv_mem with h | h <;> exact congrArg Prod.fst h
    have hwi : w.1 = i := by rcases hw_mem with h | h <;> exact congrArg Prod.fst h
    exact hvw_fst (hvi.trans hwi.symm)
  exact not_isMainSLEFreeSet_of_nonempty_combSupport_subset
    ⟨v, hc ▸ Set.mem_singleton v⟩
    (hc ▸ (Set.subset_insert w {v}).trans (by rw [Set.pair_comm]))
    ((isMainSLEFreeSet_cl3_two_iff cl3OuterFace hncard).mpr
      ⟨hnot_rung 0, hnot_rung 1, hnot_rung 2⟩)

/-- Every zebra on `CL_3` has cardinality at least `2`. -/
theorem card_ge_two_of_isZebra_cl3 {S : Set (Fin 3 × Fin 2)}
    (hZ : IsZebra cl3Rot cl3OuterFace S) : 2 ≤ S.ncard := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = S.ncard := Set.fintypeCard_eq_ncard S
  by_contra hlt
  rcases (by omega : Fintype.card S = 0 ∨ Fintype.card S = 1) with h0 | h1
  · have hempty : S = ∅ :=
      Set.ext fun x ↦ ⟨fun hx ↦ (Fintype.card_eq_zero_iff.mp h0).elim ⟨x, hx⟩, False.elim⟩
    exact not_isZebra_cl3_empty (hempty ▸ hZ)
  · obtain ⟨⟨v, hv⟩, huniq⟩ := Fintype.card_eq_one_iff.mp h1
    have hS_eq : S = {v} :=
      Set.ext fun x ↦ ⟨fun hx ↦ congrArg Subtype.val (huniq ⟨x, hx⟩), fun hx ↦ hx.symm ▸ hv⟩
    exact not_isZebra_cl3_singleton v (hS_eq ▸ hZ)

/-- Exact classification of `2`-element zebras on `CL_3`: a `2`-element subset `S` is a zebra if
and only if `S` is one of the three rungs `{(0, 0), (0, 1)}`, `{(1, 0), (1, 1)}`, or
`{(2, 0), (2, 1)}`. -/
theorem isZebra_cl3_two_iff {S : Set (Fin 3 × Fin 2)} (hS : S.ncard = 2) :
    IsZebra cl3Rot cl3OuterFace S ↔
      S = {(0, 0), (0, 1)} ∨ S = {(1, 0), (1, 1)} ∨ S = {(2, 0), (2, 1)} := by
  constructor
  · intro hZ
    obtain ⟨c, hc⟩ := isMainSLESupport_of_isZebra
      (isVertexConnected_two_circularLadder (by decide : 2 < 3))
      (isRegularOfDegree_three_circularLadder (by decide : 2 < 3))
      (isPlanarMap_circularLadderRot (by decide : 2 < 3)) hZ
    have hne : S.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty; simp at hS
    have hnfree := not_isMainSLEFreeSet_of_nonempty_combSupport_subset (hc ▸ hne) (le_of_eq hc.symm)
    rw [isMainSLEFreeSet_cl3_two_iff cl3OuterFace hS] at hnfree
    by_contra hnot
    exact hnfree ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr (Or.inl h)),
      fun h ↦ hnot (Or.inr (Or.inr h))⟩
  · rintro (rfl | rfl | rfl); exacts [isZebra_cl3_rung 0, isZebra_cl3_rung 1, isZebra_cl3_rung 2]

/-- Every transversal `3`-element subset `{(0, b₀), (1, b₁), (2, b₂)}` choosing one vertex from
each rung of `CL_3` is a zebra. -/
theorem isZebra_cl3_transversal (b₀ b₁ b₂ : Fin 2) :
    IsZebra cl3Rot cl3OuterFace {(0, b₀), (1, b₁), (2, b₂)} := by
  fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂
  · let C₀ : List (Fin 3 × Fin 2) := [(0, 0), (1, 0), (2, 0)]
    have hZ := isZebra_of_pureCycle (C := C₀)
      ⟨⟨List.cons_ne_nil _ _, by decide, by decide⟩, by decide, by decide⟩
    rwa [show ({v | v ∈ C₀} : Set _) = {(0, 0), (1, 0), (2, 0)} by
      ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [C₀]] at hZ
  · have hZ := isZebra_cl3OuterCycle_twoEdgePath (u := (1, 1)) (m := (2, 1)) (w := (0, 1))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      cl3OuterCycle_internalVerts.2 (by decide)
    rwa [show (({v | v ∈ cl3OuterCycleList} ∪ {(1, 1), (2, 1), (0, 1)}) \ {(1, 1), (0, 1)} :
        Set _) = {(0, 0), (1, 0), (2, 1)} by
      ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [cl3OuterCycleList]] at hZ
  · let C₀ : List (Fin 3 × Fin 2) := [(0, 0), (2, 0), (2, 1), (1, 1), (0, 1)]
    have hC₀ : IsSimpleCycle (circularLadder 3) C₀ :=
      ⟨⟨List.cons_ne_nil _ _, by decide, by decide⟩, by decide, by decide⟩
    have hZ := isZebra_of_oneChord hC₀ (u := (2, 1)) (w := (0, 1))
      (by decide) (by decide) (by decide) (k₁ := 2) (k₂ := 4) (by decide)
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 0)) (v := (0, 1))
        (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 1)) (v := (1, 1))
        (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
    rwa [show ({v | v ∈ C₀} \ {(2, 1), (0, 1)} : Set _) = {(0, 0), (1, 1), (2, 0)} by
      ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [C₀]] at hZ
  · let C₀ : List (Fin 3 × Fin 2) := [(0, 0), (1, 0), (1, 1), (2, 1), (2, 0)]
    have hC₀ : IsSimpleCycle (circularLadder 3) C₀ :=
      ⟨⟨List.cons_ne_nil _ _, by decide, by decide⟩, by decide, by decide⟩
    have hZ := isZebra_of_oneChord hC₀ (u := (1, 0)) (w := (2, 0))
      (by decide) (by decide) (by decide) (k₁ := 1) (k₂ := 3) (by decide)
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (1, 0)) (v := (1, 1))
        (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 0)) (v := (1, 0))
        (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
    rwa [show ({v | v ∈ C₀} \ {(1, 0), (2, 0)} : Set _) = {(0, 0), (1, 1), (2, 1)} by
      ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [C₀]] at hZ
  · let C₀ : List (Fin 3 × Fin 2) := [(1, 0), (1, 1), (0, 1), (2, 1), (2, 0)]
    have hC₀ : IsSimpleCycle (circularLadder 3) C₀ :=
      ⟨⟨List.cons_ne_nil _ _, by decide, by decide⟩, by decide, by decide⟩
    have hZ := isZebra_of_oneChord hC₀ (u := (1, 1)) (w := (2, 1))
      (by decide) (by decide) (by decide) (k₁ := 1) (k₂ := 4) (by decide)
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (1, 0)) (v := (1, 1))
        (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 1)) (v := (1, 1))
        (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
    rwa [show ({v | v ∈ C₀} \ {(1, 1), (2, 1)} : Set _) = {(0, 1), (1, 0), (2, 0)} by
      ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [C₀]] at hZ
  · let C₀ : List (Fin 3 × Fin 2) := [(1, 0), (2, 0), (2, 1), (0, 1), (0, 0)]
    have hC₀ : IsSimpleCycle (circularLadder 3) C₀ :=
      ⟨⟨List.cons_ne_nil _ _, by decide, by decide⟩, by decide, by decide⟩
    have hZ := isZebra_of_oneChord hC₀ (u := (0, 0)) (w := (2, 0))
      (by decide) (by decide) (by decide) (k₁ := 2) (k₂ := 3) (by decide)
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 0)) (v := (0, 1))
        (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
      (cl3FaceByIdx_mem_internal_of_adj_outer hC₀ (u := (0, 0)) (v := (1, 0))
        (by decide) (by decide) (by rw [mem_cycleEdgeSet_iff_fin]; decide))
    rwa [show ({v | v ∈ C₀} \ {(0, 0), (2, 0)} : Set _) = {(0, 1), (1, 0), (2, 1)} by
      ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [C₀]] at hZ
  · have hZ := isZebra_cl3OuterCycle_twoEdgePath (u := (0, 0)) (m := (2, 0)) (w := (1, 0))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      cl3OuterCycle_internalVerts.1 (by decide)
    rwa [show (({v | v ∈ cl3OuterCycleList} ∪ {(0, 0), (2, 0), (1, 0)}) \ {(0, 0), (1, 0)} :
        Set _) = {(0, 1), (1, 1), (2, 0)} by
      ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [cl3OuterCycleList]] at hZ
  · let C₀ : List (Fin 3 × Fin 2) := [(0, 1), (1, 1), (2, 1)]
    have hZ := isZebra_of_pureCycle (C := C₀)
      ⟨⟨List.cons_ne_nil _ _, by decide, by decide⟩, by decide, by decide⟩
    rwa [show ({v | v ∈ C₀} : Set _) = {(0, 1), (1, 1), (2, 1)} by
      ext ⟨x, b⟩; fin_cases x <;> fin_cases b <;> simp [C₀]] at hZ

private lemma fin3_transversal_of_no_rung {S : Set (Fin 3 × Fin 2)} (hS : 3 ≤ S.ncard)
    (hno_rung : ∀ i : Fin 3, ¬ ((i, 0) ∈ S ∧ (i, 1) ∈ S)) :
    ∃ b₀ b₁ b₂ : Fin 2, S = {(0, b₀), (1, b₁), (2, b₂)} := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : 3 ≤ Fintype.card S := (Set.fintypeCard_eq_ncard S) ▸ hS
  let proj : S → Fin 3 := fun x ↦ x.1.1
  have hinj : Function.Injective proj := by
    rintro ⟨⟨i₁, b₁⟩, h₁⟩ ⟨⟨i₂, b₂⟩, h₂⟩ heq; dsimp only [proj] at heq; subst heq
    by_cases hb : b₁ = b₂
    · subst hb; rfl
    · exfalso; fin_cases b₁ <;> fin_cases b₂
      exacts [hb rfl, hno_rung i₁ ⟨h₁, h₂⟩, hno_rung i₁ ⟨h₂, h₁⟩, hb rfl]
  have hcard_eq : Fintype.card S = 3 :=
    le_antisymm (by simpa using Fintype.card_le_of_injective proj hinj) hcard
  have hsurj : Function.Surjective proj :=
    (Fintype.bijective_iff_injective_and_card proj).mpr ⟨hinj, by simp [hcard_eq]⟩ |>.2
  obtain ⟨⟨⟨i₀, b₀⟩, h₀⟩, hi₀⟩ := hsurj 0
  obtain ⟨⟨⟨i₁, b₁⟩, h₁⟩, hi₁⟩ := hsurj 1
  obtain ⟨⟨⟨i₂, b₂⟩, h₂⟩, hi₂⟩ := hsurj 2
  dsimp only [proj] at hi₀ hi₁ hi₂; subst hi₀ hi₁ hi₂; refine ⟨b₀, b₁, b₂, ?_⟩
  let Z : Finset (Fin 3 × Fin 2) := {(0, b₀), (1, b₁), (2, b₂)}
  let T : Finset (Fin 3 × Fin 2) := Finset.univ.filter (· ∈ S)
  have hT_card : #T = 3 := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [T])).trans hcard_eq
  have hZ_card : #Z = 3 := by fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> decide
  have hZT : Z = T := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by
      simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl <;> assumption) (by omega)
  ext x; have hx : x ∈ T ↔ x ∈ Z := by rw [hZT]
  simpa [T, Z] using hx

/-- Every subset `S` of `CL_3` of cardinality at least `3` contains a zebra (`Z ⊆ S`). -/
theorem exists_isZebra_subset_cl3_of_ncard_ge_three {S : Set (Fin 3 × Fin 2)}
    (hS : 3 ≤ S.ncard) : ∃ Z ⊆ S, IsZebra cl3Rot cl3OuterFace Z := by
  by_cases hrung : ∃ i : Fin 3, (i, 0) ∈ S ∧ (i, 1) ∈ S
  · obtain ⟨i, hi0, hi1⟩ := hrung
    exact ⟨{(i, 0), (i, 1)}, fun _ hx ↦ hx.elim (fun h ↦ h ▸ hi0) (fun h ↦ h ▸ hi1),
      isZebra_cl3_rung i⟩
  · obtain ⟨b₀, b₁, b₂, rfl⟩ := fin3_transversal_of_no_rung hS fun i hi ↦ hrung ⟨i, hi⟩
    exact ⟨_, Set.Subset.rfl, isZebra_cl3_transversal b₀ b₁ b₂⟩

/-- Every `3`-element vertex subset of `CL_3` contains a zebra. -/
theorem exists_isZebra_subset_cl3_of_ncard_eq_three {S : Set (Fin 3 × Fin 2)}
    (hS : S.ncard = 3) : ∃ Z ⊆ S, IsZebra cl3Rot cl3OuterFace Z :=
  exists_isZebra_subset_cl3_of_ncard_ge_three (by omega)

private def cl3RungWitnessParam : Fin 3 → ZMod 3 × ZMod 3
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (1, 0) | ⟨2, _⟩ => (1, -1)

/-- Exact classification of `3`-element zebras on `CL_3`: a `3`-element subset `S` is a zebra if
and only if `S` is one of the `8` transversal subsets `{(0, b₀), (1, b₁), (2, b₂)}`. -/
theorem isZebra_cl3_three_iff {S : Set (Fin 3 × Fin 2)} (hS : S.ncard = 3) :
    IsZebra cl3Rot cl3OuterFace S ↔
      ∃ b₀ b₁ b₂ : Fin 2, S = {(0, b₀), (1, b₁), (2, b₂)} := by
  classical
  refine ⟨fun hZ ↦ fin3_transversal_of_no_rung (by omega) fun i ⟨hi0, hi1⟩ ↦ ?_,
    by rintro ⟨b₀, b₁, b₂, rfl⟩; exact isZebra_cl3_transversal b₀ b₁ b₂⟩
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (InternalFace cl3Rot cl3OuterFace) := Fintype.ofFinite _
  have hcard : Fintype.card S = 3 := (Set.fintypeCard_eq_ncard S).trans hS
  obtain ⟨c, hc⟩ := isMainSLESupport_of_isZebra
    (isVertexConnected_two_circularLadder (by decide : 2 < 3))
    (isRegularOfDegree_three_circularLadder (by decide : 2 < 3))
    (isPlanarMap_circularLadderRot (by decide : 2 < 3)) hZ
  let T : Finset (Fin 3 × Fin 2) := Finset.univ.filter (· ∈ S)
  have hT_card : #T = 3 := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [T])).trans hcard
  have hi01 : ((i, 0) : Fin 3 × Fin 2) ≠ (i, 1) := fun h ↦ by cases h
  have hsub : ({(i, 0), (i, 1)} : Finset (Fin 3 × Fin 2)) ⊂ T :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp only [Finset.mem_insert, Finset.mem_singleton] at hx;
           exact hx.elim (fun h ↦ h ▸ hi0) (fun h ↦ h ▸ hi1)⟩,
       fun heq ↦ by have hc2 := Finset.card_pair hi01; rw [heq] at hc2; omega⟩
  obtain ⟨v, hvT, hv_not⟩ := Finset.exists_of_ssubset hsub
  have hvS : v ∈ S := (Finset.mem_filter.mp hvT).2
  have hvi : v.1 ≠ i := by rcases v with ⟨j, b⟩; intro hj; subst hj; fin_cases b <;> simp at hv_not
  let σ := cl3KerLinearEquiv cl3OuterFace (cl3RungWitnessParam i)
  have hσ_rung : ∀ b : Fin 2, σ.1 (i, b) = 0 := fun b ↦ by
    fin_cases i <;> fin_cases b <;> simp [σ, cl3RungWitnessParam, cl3KerLinearEquiv, cl3KerVec]
  have hσ_v : σ.1 v ≠ 0 := by
    rcases v with ⟨j, b⟩; fin_cases i <;> fin_cases j <;> fin_cases b
    all_goals first | exact (hvi rfl).elim |
      (simp only [σ, cl3RungWitnessParam, cl3KerLinearEquiv, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, cl3KerVec]; decide)
  have hpair := sum_mainSLEComb_mul_eq_sum_mul_mainSLEMap cl3Rot cl3OuterFace c σ.1
  have hrhs : ∑ f : InternalFace cl3Rot cl3OuterFace,
      c f * mainSLEMap cl3Rot cl3OuterFace σ.1 f = 0 := by
    have hker : mainSLEMap cl3Rot cl3OuterFace σ.1 = 0 := LinearMap.mem_ker.mp σ.2
    exact Finset.sum_eq_zero fun f _ ↦ by simp [congrFun hker f]
  let U : Finset (Fin 3 × Fin 2) := insert v {(i, 0), (i, 1)}
  have hT_eq : U = T := by
    have hcard_ins : #U = 3 := by
      dsimp only [U]; rw [Finset.card_insert_of_notMem hv_not, Finset.card_pair hi01]
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by omega)
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hvT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩]
  have hlhs : ∑ u : Fin 3 × Fin 2, mainSLEComb cl3Rot cl3OuterFace c u * σ.1 u =
      mainSLEComb cl3Rot cl3OuterFace c v * σ.1 v := by
    rw [Finset.sum_eq_single v]
    · intro u _ huv
      by_cases huc : mainSLEComb cl3Rot cl3OuterFace c u = 0
      · rw [huc, zero_mul]
      · have huT : u ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, hc ▸ mem_mainSLECombSupport_iff.mpr huc⟩
        rw [← hT_eq] at huT; simp only [U, Finset.mem_insert, Finset.mem_singleton] at huT
        rcases huT with rfl | rfl | rfl
        exacts [(huv rfl).elim, by rw [hσ_rung 0, mul_zero], by rw [hσ_rung 1, mul_zero]]
    · intro habs; exact (habs (Finset.mem_univ v)).elim
  exact (mem_mainSLECombSupport_iff.mp (hc ▸ hvS))
    ((mul_eq_zero.mp (hlhs.symm.trans (hpair.trans hrhs))).resolve_right hσ_v)

end Papers.arxiv_2411_15992
