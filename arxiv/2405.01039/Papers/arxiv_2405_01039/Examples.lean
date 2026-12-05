module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01039.Algorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Example 1 (Figure 3 and Table 1) and Non-Degenerate Witnesses

This module formalizes **Example 1** (Section 3, Figure 3, and Table 1) of Yasuko Matsui,
Takeshi Naitoh, and Ping Zhan, *"A first efficient algorithm for enumerating all the extreme points
of a bisubmodular polyhedron"* (`arXiv:2405.01039`), on ground set `Fin 2` (`n = 2`) with the four
extreme points `x^* = (2, 3)`, `x_1 = (2, 1)`, `x_2 = (1, 0)`, and `x_3 = (0, 1)`.

## Main definitions

* `ex1XStar`, `ex1X1`, `ex1X2`, `ex1X3`: the four extreme points of Figure 3.
* `example1Fn`: the bisubmodular function `f : 3^{Fin 2} → ℝ` defining the polyhedron `P_*(f)` of
  Figure 3.

## Main results

* `isBisubmodularSystem_example1Fn`: `example1Fn` is a bisubmodular system (`f ∅ = 0` and
  bisubmodular on all pairs of signed subsets of `Fin 2`).
* `extremePoints_example1Fn`: `extremePoints ℝ (bisubmodularPolyhedron example1Fn) =
  {ex1XStar, ex1X1, ex1X2, ex1X3}` (4 extreme points).
* `vertexHasse_ex1XStar`, `vertexHasse_ex1X1`, `vertexHasse_ex1X2`, `vertexHasse_ex1X3`: exact
  Figure 3 Hasse diagrams `ℋ(x^*)`, `ℋ(x_1)`, `ℋ(x_2)`, `ℋ(x_3)`.
* `example1_reverseSearchTrace`, `example1_algorithm2_outputs`: exact 8-step Table 1 execution
  trace and exact output sequence `[ex1XStar, ex1X1, ex1X2, ex1X3]` of `algorithm2RunM`.
* `example1_nonvacuity_witness`: unconditional non-degenerate witness instantiating Theorems
  `th:ext`, `th:adjac`, `th:complexity`, Proposition `th:delay`, and Lemma `capacity`.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

section Example1

/-! ### Vertices and bisubmodular function of Figure 3 -/

/-- Root extreme point `x^* = (2, 3)` of Figure 3 (Example 1). -/
def ex1XStar : Fin 2 → ℝ
  | 0 => 2
  | 1 => 3

/-- Extreme point `x_1 = (2, 1)` of Figure 3 (Example 1). -/
def ex1X1 : Fin 2 → ℝ
  | 0 => 2
  | 1 => 1

/-- Extreme point `x_2 = (1, 0)` of Figure 3 (Example 1). -/
def ex1X2 : Fin 2 → ℝ
  | 0 => 1
  | 1 => 0

/-- Extreme point `x_3 = (0, 1)` of Figure 3 (Example 1). -/
def ex1X3 : Fin 2 → ℝ
  | 0 => 0
  | 1 => 1

/-- The support function of `{x^*, x_1, x_2, x_3}` defining the bisubmodular polyhedron `P_*(f)`
of Figure 3 (Example 1). -/
def example1Fn (A : SignedSubset (Fin 2)) : ℝ :=
  max (max (evalSigned ex1XStar A) (evalSigned ex1X1 A))
    (max (evalSigned ex1X2 A) (evalSigned ex1X3 A))

/-! ### Finite `3 × 3` encoding of `SignedSubset (Fin 2)` -/

private lemma fin2_one_ne_zero : ((1 : Fin 2) ≠ 0) := by decide
private lemma fin2_zero_ne_one : ((0 : Fin 2) ≠ 1) := by decide

private def fin3Sign : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1

private def fin3Join (a b : Fin 3) : Fin 3 :=
  match a, b with
  | 0, y => y
  | x, 0 => x
  | 1, 1 => 1
  | 2, 2 => 2
  | _, _ => 0

private def fin3Meet (a b : Fin 3) : Fin 3 :=
  if a = b then a else 0

private def codeToSigned (c : Fin 3 × Fin 3) : SignedSubset (Fin 2) where
  pos := Finset.univ.filter (fun i : Fin 2 => (if i = 0 then c.1 else c.2) = 1)
  neg := Finset.univ.filter (fun i : Fin 2 => (if i = 0 then c.1 else c.2) = 2)
  disjoint := by
    rw [Finset.disjoint_left]
    intro i hp hn
    have h1 := (Finset.mem_filter.1 hp).2
    have h2 := (Finset.mem_filter.1 hn).2
    rw [h1] at h2
    exact absurd h2 (by decide)

private def signedToCode (A : SignedSubset (Fin 2)) : Fin 3 × Fin 3 :=
  (if (0 : Fin 2) ∈ A.pos then 1 else if (0 : Fin 2) ∈ A.neg then 2 else 0,
   if (1 : Fin 2) ∈ A.pos then 1 else if (1 : Fin 2) ∈ A.neg then 2 else 0)

private lemma codeToSigned_signedToCode (A : SignedSubset (Fin 2)) :
    codeToSigned (signedToCode A) = A := by
  ext i
  · fin_cases i
    · by_cases hp : (0 : Fin 2) ∈ A.pos
      · simp [codeToSigned, signedToCode, hp]
      · by_cases hn : (0 : Fin 2) ∈ A.neg <;> simp [codeToSigned, signedToCode, hp, hn]
    · by_cases hp : (1 : Fin 2) ∈ A.pos
      · simp [codeToSigned, signedToCode, hp]
      · by_cases hn : (1 : Fin 2) ∈ A.neg <;> simp [codeToSigned, signedToCode, hp, hn]
  · fin_cases i
    · by_cases hp : (0 : Fin 2) ∈ A.pos
      · have hn : (0 : Fin 2) ∉ A.neg := Finset.disjoint_left.1 A.disjoint hp
        simp [codeToSigned, signedToCode, hp, hn]
      · by_cases hn : (0 : Fin 2) ∈ A.neg <;> simp [codeToSigned, signedToCode, hp, hn]
    · by_cases hp : (1 : Fin 2) ∈ A.pos
      · have hn : (1 : Fin 2) ∉ A.neg := Finset.disjoint_left.1 A.disjoint hp
        simp [codeToSigned, signedToCode, hp, hn]
      · by_cases hn : (1 : Fin 2) ∈ A.neg <;> simp [codeToSigned, signedToCode, hp, hn]

private lemma codeToSigned_charVec (c : Fin 3 × Fin 3) (i : Fin 2) :
    (codeToSigned c).charVec i = fin3Sign (if i = 0 then c.1 else c.2) := by
  rcases c with ⟨a, b⟩
  fin_cases i
  · fin_cases a
    · exact SignedSubset.charVec_of_notMem_support (by simp [codeToSigned])
    · exact SignedSubset.charVec_of_mem_pos (by simp [codeToSigned])
    · exact SignedSubset.charVec_of_mem_neg (by simp [codeToSigned])
  · fin_cases b
    · exact SignedSubset.charVec_of_notMem_support (by simp [codeToSigned])
    · exact SignedSubset.charVec_of_mem_pos (by simp [codeToSigned])
    · exact SignedSubset.charVec_of_mem_neg (by simp [codeToSigned])

private lemma codeToSigned_reducedUnion (c₁ c₂ : Fin 3 × Fin 3) :
    (codeToSigned c₁).reducedUnion (codeToSigned c₂) =
      codeToSigned (fin3Join c₁.1 c₂.1, fin3Join c₁.2 c₂.2) := by
  rcases c₁ with ⟨a₁, b₁⟩
  rcases c₂ with ⟨a₂, b₂⟩
  ext i
  · fin_cases i
    · fin_cases a₁ <;> fin_cases a₂ <;>
        simp [codeToSigned, SignedSubset.mem_reducedUnion_pos, fin3Join]
    · fin_cases b₁ <;> fin_cases b₂ <;>
        simp [codeToSigned, SignedSubset.mem_reducedUnion_pos, fin3Join]
  · fin_cases i
    · fin_cases a₁ <;> fin_cases a₂ <;>
        simp [codeToSigned, SignedSubset.mem_reducedUnion_neg, fin3Join]
    · fin_cases b₁ <;> fin_cases b₂ <;>
        simp [codeToSigned, SignedSubset.mem_reducedUnion_neg, fin3Join]

private lemma codeToSigned_reducedInter (c₁ c₂ : Fin 3 × Fin 3) :
    (codeToSigned c₁).reducedInter (codeToSigned c₂) =
      codeToSigned (fin3Meet c₁.1 c₂.1, fin3Meet c₁.2 c₂.2) := by
  rcases c₁ with ⟨a₁, b₁⟩
  rcases c₂ with ⟨a₂, b₂⟩
  ext i
  · fin_cases i
    · fin_cases a₁ <;> fin_cases a₂ <;>
        simp [codeToSigned, SignedSubset.mem_reducedInter_pos, fin3Meet]
    · fin_cases b₁ <;> fin_cases b₂ <;>
        simp [codeToSigned, SignedSubset.mem_reducedInter_pos, fin3Meet]
  · fin_cases i
    · fin_cases a₁ <;> fin_cases a₂ <;>
        simp [codeToSigned, SignedSubset.mem_reducedInter_neg, fin3Meet]
    · fin_cases b₁ <;> fin_cases b₂ <;>
        simp [codeToSigned, SignedSubset.mem_reducedInter_neg, fin3Meet]

private def ex1ValInt (c : Fin 3 × Fin 3) : ℤ :=
  let s0 := fin3Sign c.1
  let s1 := fin3Sign c.2
  max (max (2 * s0 + 3 * s1) (2 * s0 + s1)) (max s0 s1)

private lemma evalSigned_fin2 (x : Fin 2 → ℝ) (A : SignedSubset (Fin 2)) :
    evalSigned x A = x 0 * (A.charVec 0 : ℝ) + x 1 * (A.charVec 1 : ℝ) := by
  rw [evalSigned_eq_sum_charVec, Fin.sum_univ_two]
  ring

private lemma example1Fn_codeToSigned (c : Fin 3 × Fin 3) :
    example1Fn (codeToSigned c) = (ex1ValInt c : ℝ) := by
  simp only [example1Fn, evalSigned_fin2, codeToSigned_charVec, ex1ValInt,
    ex1XStar, ex1X1, ex1X2, ex1X3, fin2_one_ne_zero, ↓reduceIte,
    Int.cast_max, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf

private lemma ex1ValInt_bisub :
    ∀ c₁ c₂ : Fin 3 × Fin 3,
      ex1ValInt (fin3Join c₁.1 c₂.1, fin3Join c₁.2 c₂.2) +
        ex1ValInt (fin3Meet c₁.1 c₂.1, fin3Meet c₁.2 c₂.2) ≤
      ex1ValInt c₁ + ex1ValInt c₂ := by
  decide

/-- `example1Fn` is a bisubmodular system on `Fin 2`. -/
theorem isBisubmodularSystem_example1Fn : IsBisubmodularSystem example1Fn := by
  rw [isBisubmodularSystem_iff, isBisubmodular_iff]
  refine ⟨?_, ?_⟩
  · intro A B
    rw [← codeToSigned_signedToCode A, ← codeToSigned_signedToCode B,
      codeToSigned_reducedUnion, codeToSigned_reducedInter,
      example1Fn_codeToSigned, example1Fn_codeToSigned,
      example1Fn_codeToSigned, example1Fn_codeToSigned]
    exact_mod_cast ex1ValInt_bisub (signedToCode A) (signedToCode B)
  · simp [example1Fn, evalSigned_empty]

/-! ### Explicit evaluation table and extreme point characterization -/

private lemma ex1_val_pos0 : example1Fn (SignedSubset.singlePos (0 : Fin 2)) = 2 := by
  have h : SignedSubset.singlePos (0 : Fin 2) = codeToSigned (1, 0) := by
    ext i <;> fin_cases i <;>
      simp [codeToSigned, SignedSubset.pos_singlePos, SignedSubset.neg_singlePos]
  rw [h, example1Fn_codeToSigned]; norm_num [ex1ValInt, fin3Sign]

private lemma ex1_val_neg0 : example1Fn (SignedSubset.singleNeg (0 : Fin 2)) = 0 := by
  have h : SignedSubset.singleNeg (0 : Fin 2) = codeToSigned (2, 0) := by
    ext i <;> fin_cases i <;>
      simp [codeToSigned, SignedSubset.pos_singleNeg, SignedSubset.neg_singleNeg]
  rw [h, example1Fn_codeToSigned]; norm_num [ex1ValInt, fin3Sign]

private lemma ex1_val_pos1 : example1Fn (SignedSubset.singlePos (1 : Fin 2)) = 3 := by
  have h : SignedSubset.singlePos (1 : Fin 2) = codeToSigned (0, 1) := by
    ext i <;> fin_cases i <;>
      simp [codeToSigned, SignedSubset.pos_singlePos, SignedSubset.neg_singlePos]
  rw [h, example1Fn_codeToSigned]; norm_num [ex1ValInt, fin3Sign]

private lemma ex1_val_neg1 : example1Fn (SignedSubset.singleNeg (1 : Fin 2)) = 0 := by
  have h : SignedSubset.singleNeg (1 : Fin 2) = codeToSigned (0, 2) := by
    ext i <;> fin_cases i <;>
      simp [codeToSigned, SignedSubset.pos_singleNeg, SignedSubset.neg_singleNeg]
  rw [h, example1Fn_codeToSigned]; norm_num [ex1ValInt, fin3Sign]

private lemma ex1_val_11 : example1Fn (codeToSigned (1, 1)) = 5 := by
  rw [example1Fn_codeToSigned]; norm_num [ex1ValInt, fin3Sign]

private lemma ex1_val_12 : example1Fn (codeToSigned (1, 2)) = 1 := by
  rw [example1Fn_codeToSigned]; norm_num [ex1ValInt, fin3Sign]

private lemma ex1_val_21 : example1Fn (codeToSigned (2, 1)) = 1 := by
  rw [example1Fn_codeToSigned]; norm_num [ex1ValInt, fin3Sign]

private lemma ex1_val_22 : example1Fn (codeToSigned (2, 2)) = -1 := by
  rw [example1Fn_codeToSigned]; norm_num [ex1ValInt, fin3Sign]

private lemma poly_ineqs {x : Fin 2 → ℝ} (hx : x ∈ bisubmodularPolyhedron example1Fn) :
    x 0 ≤ 2 ∧ 0 ≤ x 0 ∧ x 1 ≤ 3 ∧ 0 ≤ x 1 ∧
    x 0 + x 1 ≤ 5 ∧ x 0 - x 1 ≤ 1 ∧ -x 0 + x 1 ≤ 1 ∧ 1 ≤ x 0 + x 1 := by
  have h := mem_bisubmodularPolyhedron_iff.1 hx
  have h10 := h (SignedSubset.singlePos 0)
  have h20 := h (SignedSubset.singleNeg 0)
  have h01 := h (SignedSubset.singlePos 1)
  have h02 := h (SignedSubset.singleNeg 1)
  have h11 := h (codeToSigned (1, 1))
  have h12 := h (codeToSigned (1, 2))
  have h21 := h (codeToSigned (2, 1))
  have h22 := h (codeToSigned (2, 2))
  simp only [evalSigned_singlePos, evalSigned_singleNeg, ex1_val_pos0, ex1_val_neg0,
    ex1_val_pos1, ex1_val_neg1] at h10 h20 h01 h02
  simp only [evalSigned_fin2, codeToSigned_charVec, fin2_one_ne_zero, ↓reduceIte,
    fin3Sign, Int.cast_one, Int.cast_neg, ex1_val_11, ex1_val_12, ex1_val_21,
    ex1_val_22] at h11 h12 h21 h22
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma ex1XStar_mem_poly : ex1XStar ∈ bisubmodularPolyhedron example1Fn :=
  mem_bisubmodularPolyhedron_iff.2 fun _ => le_trans (le_max_left _ _) (le_max_left _ _)

private lemma ex1X1_mem_poly : ex1X1 ∈ bisubmodularPolyhedron example1Fn :=
  mem_bisubmodularPolyhedron_iff.2 fun _ => le_trans (le_max_right _ _) (le_max_left _ _)

private lemma ex1X2_mem_poly : ex1X2 ∈ bisubmodularPolyhedron example1Fn :=
  mem_bisubmodularPolyhedron_iff.2 fun _ => le_trans (le_max_left _ _) (le_max_right _ _)

private lemma ex1X3_mem_poly : ex1X3 ∈ bisubmodularPolyhedron example1Fn :=
  mem_bisubmodularPolyhedron_iff.2 fun _ => le_trans (le_max_right _ _) (le_max_right _ _)

private lemma fin2_ext {x y : Fin 2 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i; fin_cases i <;> assumption

theorem ex1XStar_mem_extremePoints :
    ex1XStar ∈ extremePoints ℝ (bisubmodularPolyhedron example1Fn) := by
  refine ⟨ex1XStar_mem_poly, fun y hy z hz hseg => ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
  have hy' := poly_ineqs hy
  have hz' := poly_ineqs hz
  have h0 : a * y 0 + b * z 0 = 2 := by
    have := congrFun heq 0; simpa [ex1XStar] using this
  have h1 : a * y 1 + b * z 1 = 3 := by
    have := congrFun heq 1; simpa [ex1XStar] using this
  exact fin2_ext (by simp [ex1XStar]; nlinarith) (by simp [ex1XStar]; nlinarith)

theorem ex1X1_mem_extremePoints :
    ex1X1 ∈ extremePoints ℝ (bisubmodularPolyhedron example1Fn) := by
  refine ⟨ex1X1_mem_poly, fun y hy z hz hseg => ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
  have hy' := poly_ineqs hy
  have hz' := poly_ineqs hz
  have h0 : a * y 0 + b * z 0 = 2 := by
    have := congrFun heq 0; simpa [ex1X1] using this
  have h1 : a * y 1 + b * z 1 = 1 := by
    have := congrFun heq 1; simpa [ex1X1] using this
  have hy0 : y 0 = 2 := by nlinarith
  have hz0 : z 0 = 2 := by nlinarith
  exact fin2_ext (by simp [ex1X1, hy0]) (by simp [ex1X1]; nlinarith)

theorem ex1X2_mem_extremePoints :
    ex1X2 ∈ extremePoints ℝ (bisubmodularPolyhedron example1Fn) := by
  refine ⟨ex1X2_mem_poly, fun y hy z hz hseg => ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
  have hy' := poly_ineqs hy
  have hz' := poly_ineqs hz
  have h0 : a * y 0 + b * z 0 = 1 := by
    have := congrFun heq 0; simpa [ex1X2] using this
  have h1 : a * y 1 + b * z 1 = 0 := by
    have := congrFun heq 1; simpa [ex1X2] using this
  have hy1 : y 1 = 0 := by nlinarith
  have hz1 : z 1 = 0 := by nlinarith
  exact fin2_ext (by simp [ex1X2]; nlinarith) (by simp [ex1X2, hy1])

theorem ex1X3_mem_extremePoints :
    ex1X3 ∈ extremePoints ℝ (bisubmodularPolyhedron example1Fn) := by
  refine ⟨ex1X3_mem_poly, fun y hy z hz hseg => ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
  have hy' := poly_ineqs hy
  have hz' := poly_ineqs hz
  have h0 : a * y 0 + b * z 0 = 0 := by
    have := congrFun heq 0; simpa [ex1X3] using this
  have h1 : a * y 1 + b * z 1 = 1 := by
    have := congrFun heq 1; simpa [ex1X3] using this
  have hy0 : y 0 = 0 := by nlinarith
  have hz0 : z 0 = 0 := by nlinarith
  exact fin2_ext (by simp [ex1X3, hy0]) (by simp [ex1X3]; nlinarith)

/-- Exact extreme point set of Figure 3 (Example 1): `{x^*, x_1, x_2, x_3}`. -/
theorem extremePoints_example1Fn :
    extremePoints ℝ (bisubmodularPolyhedron example1Fn) =
      {ex1XStar, ex1X1, ex1X2, ex1X3} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨C, hCmax, hCmatch⟩ :=
      (mem_extremePoints_bisubmodularPolyhedron_iff isBisubmodularSystem_example1Fn).1 hx
    have htight := (matchesChain_iff_forall_evalSigned_eq
      isBisubmodularSystem_example1Fn.map_empty hCmax).1 hCmatch
    have hcard := isMaximalSignedChain_iff.1 hCmax
    have h1 := htight ⟨1, by simp⟩
    have h2 := htight ⟨2, by simp⟩
    have hlt01 : C 0 < C ⟨1, by simp⟩ := hcard.2 (by decide)
    have hlt12 : C ⟨1, by simp⟩ < C ⟨2, by simp⟩ := hcard.2 (by decide)
    have hsc01 : (C 0).support.card < (C ⟨1, by simp⟩).support.card :=
      Finset.card_lt_card (SignedSubset.lt_iff_le_and_support_ssubset.1 hlt01).2
    have hsc12 : (C ⟨1, by simp⟩).support.card < (C ⟨2, by simp⟩).support.card :=
      Finset.card_lt_card (SignedSubset.lt_iff_le_and_support_ssubset.1 hlt12).2
    have hsc0 : (C 0).support.card = 0 := by rw [hcard.1]; simp
    have hsc2le : (C ⟨2, by simp⟩).support.card ≤ 2 := by
      simpa using Finset.card_le_univ (C ⟨2, by simp⟩).support
    have hc1 : (C ⟨1, by simp⟩).pos.card + (C ⟨1, by simp⟩).neg.card = 1 := by
      rw [← SignedSubset.card_support]; omega
    have hc2 : (C ⟨2, by simp⟩).pos.card + (C ⟨2, by simp⟩).neg.card = 2 := by
      rw [← SignedSubset.card_support]; omega
    have h12 : C ⟨1, by simp⟩ ≤ C ⟨2, by simp⟩ := hlt12.le
    have hcode1 := codeToSigned_signedToCode (C ⟨1, by simp⟩)
    have hcode2 := codeToSigned_signedToCode (C ⟨2, by simp⟩)
    rw [← hcode1] at h1 hc1 h12
    rw [← hcode2] at h2 hc2 h12
    rcases hs1 : signedToCode (C ⟨1, by simp⟩) with ⟨a₁, b₁⟩
    rcases hs2 : signedToCode (C ⟨2, by simp⟩) with ⟨a₂, b₂⟩
    rw [hs1] at h1 hc1 h12
    rw [hs2] at h2 hc2 h12
    simp only [evalSigned_fin2, codeToSigned_charVec, example1Fn_codeToSigned,
      fin2_one_ne_zero, ↓reduceIte] at h1 h2
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
    all_goals
      try (exfalso; revert hc1; decide)
      try (exfalso; revert hc2; decide)
      try (exfalso; have hle := SignedSubset.le_iff.1 h12; revert hle; decide)
    all_goals
      simp only [fin3Sign, ex1ValInt] at h1 h2
      norm_num at h1 h2
      first
      | (left; exact fin2_ext (by simp [ex1XStar]; linarith) (by simp [ex1XStar]; linarith))
      | (right; left; exact fin2_ext (by simp [ex1X1]; linarith) (by simp [ex1X1]; linarith))
      | (right; right; left;
         exact fin2_ext (by simp [ex1X2]; linarith) (by simp [ex1X2]; linarith))
      | (right; right; right;
         exact fin2_ext (by simp [ex1X3]; linarith) (by simp [ex1X3]; linarith))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ex1XStar_mem_extremePoints
    · exact ex1X1_mem_extremePoints
    · exact ex1X2_mem_extremePoints
    · exact ex1X3_mem_extremePoints

/-- The four extreme points of Example 1 are pairwise distinct, so `|V| = 4`. -/
theorem card_extremePoints_example1Fn :
    (finite_extremePoints_bisubmodularPolyhedron isBisubmodularSystem_example1Fn).toFinset.card =
      4 := by
  have h1 : (finite_extremePoints_bisubmodularPolyhedron
      isBisubmodularSystem_example1Fn).toFinset =
      {ex1XStar, ex1X1, ex1X2, ex1X3} := by
    ext x
    simp [extremePoints_example1Fn]
  rw [h1]
  have hne1 : ex1XStar ≠ ex1X1 := fun h => by
    have := congrFun h 1; norm_num [ex1XStar, ex1X1] at this
  have hne2 : ex1XStar ≠ ex1X2 := fun h => by
    have := congrFun h 0; norm_num [ex1XStar, ex1X2] at this
  have hne3 : ex1XStar ≠ ex1X3 := fun h => by
    have := congrFun h 0; norm_num [ex1XStar, ex1X3] at this
  have hne4 : ex1X1 ≠ ex1X2 := fun h => by
    have := congrFun h 0; norm_num [ex1X1, ex1X2] at this
  have hne5 : ex1X1 ≠ ex1X3 := fun h => by
    have := congrFun h 0; norm_num [ex1X1, ex1X3] at this
  have hne6 : ex1X2 ≠ ex1X3 := fun h => by
    have := congrFun h 0; norm_num [ex1X2, ex1X3] at this
  simp [hne1, hne2, hne3, hne4, hne5, hne6]

/-! ### Exact Figure 3 Hasse diagrams -/

private lemma fin2_bidirectedBoundary_cases {v : Fin 2 → ℤ} (hv : IsBidirectedBoundary v) :
    v = arcPos 0 0 ∨ v = arcPos 1 1 ∨ v = arcPos 0 1 ∨
    v = arcNeg 0 0 ∨ v = arcNeg 1 1 ∨ v = arcNeg 0 1 ∨
    v = arcDiff 0 1 ∨ v = arcDiff 1 0 := by
  rcases isBidirectedBoundary_iff.1 hv with ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl (arcPos_comm 1 0)))
    · exact Or.inr (Or.inl rfl)
  · fin_cases i <;> fin_cases j
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (arcNeg_comm 1 0))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

private lemma dotInt_fin2 (v w : Fin 2 → ℤ) : dotInt v w = v 0 * w 0 + v 1 * w 1 := by
  rw [dotInt_eq_sum, Fin.sum_univ_two]

private lemma mem_vertexSignedPoset_ex1_int_iff (x0 x1 : ℤ) {x : Fin 2 → ℝ}
    (hx0 : x 0 = (x0 : ℝ)) (hx1 : x 1 = (x1 : ℝ)) (v : Fin 2 → ℤ) :
    v ∈ (vertexSignedPoset example1Fn x).arcs ↔
      IsBidirectedBoundary v ∧
        ∀ c : Fin 3 × Fin 3,
          x0 * fin3Sign c.1 + x1 * fin3Sign c.2 = ex1ValInt c →
            v 0 * fin3Sign c.1 + v 1 * fin3Sign c.2 ≤ 0 := by
  rw [mem_vertexSignedPoset_iff]
  constructor
  · rintro ⟨hb, hall⟩
    refine ⟨hb, fun c hc => ?_⟩
    have hmem : codeToSigned c ∈ tightFamily example1Fn x := by
      rw [mem_tightFamily_iff, evalSigned_fin2, example1Fn_codeToSigned, hx0, hx1,
        codeToSigned_charVec, codeToSigned_charVec]
      simp only [fin2_one_ne_zero, ↓reduceIte]
      exact_mod_cast hc
    have hdot := hall _ hmem
    rw [dotInt_fin2, codeToSigned_charVec, codeToSigned_charVec] at hdot
    simpa only [fin2_one_ne_zero, ↓reduceIte] using hdot
  · rintro ⟨hb, hall⟩
    refine ⟨hb, fun A hA => ?_⟩
    rw [← codeToSigned_signedToCode A] at hA ⊢
    rw [mem_tightFamily_iff, evalSigned_fin2, example1Fn_codeToSigned, hx0, hx1,
      codeToSigned_charVec, codeToSigned_charVec] at hA
    simp only [fin2_one_ne_zero, ↓reduceIte] at hA
    have hc : x0 * fin3Sign (signedToCode A).1 + x1 * fin3Sign (signedToCode A).2 =
        ex1ValInt (signedToCode A) := by
      exact_mod_cast hA
    have hdot := hall (signedToCode A) hc
    rw [dotInt_fin2, codeToSigned_charVec, codeToSigned_charVec]
    simpa only [fin2_one_ne_zero, ↓reduceIte] using hdot

private lemma vertexSignedPoset_ex1XStar :
    (vertexSignedPoset example1Fn ex1XStar).arcs = {arcNeg 1 1, arcNeg 0 1} := by
  ext v
  rw [mem_vertexSignedPoset_ex1_int_iff 2 3 (by simp [ex1XStar]) (by simp [ex1XStar])]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hb, hall⟩
    have h10 := hall (1, 0) (by decide)
    have h01 := hall (0, 1) (by decide)
    have h21 := hall (2, 1) (by decide)
    simp only [fin3Sign] at h10 h01 h21
    rcases fin2_bidirectedBoundary_cases hb with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [arcPos_apply, arcNeg_apply, arcDiff_apply,
      fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte] at h10 h01 h21
    all_goals first | omega | (left; rfl) | (right; rfl)
  · rintro (rfl | rfl)
    · refine ⟨isBidirectedBoundary_arcNeg 1 1, ?_⟩
      simp only [arcNeg_apply, fin2_zero_ne_one, ↓reduceIte]
      decide
    · refine ⟨isBidirectedBoundary_arcNeg 0 1, ?_⟩
      simp only [arcNeg_apply, fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte]
      decide

private lemma vertexSignedPoset_ex1X1 :
    (vertexSignedPoset example1Fn ex1X1).arcs =
      {arcPos 1 1, arcNeg 0 1, arcDiff 1 0, arcNeg 0 0} := by
  ext v
  rw [mem_vertexSignedPoset_ex1_int_iff 2 1 (by simp [ex1X1]) (by simp [ex1X1])]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hb, hall⟩
    have h10 := hall (1, 0) (by decide)
    have h12 := hall (1, 2) (by decide)
    simp only [fin3Sign] at h10 h12
    rcases fin2_bidirectedBoundary_cases hb with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [arcPos_apply, arcNeg_apply, arcDiff_apply,
      fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte] at h10 h12
    all_goals first | omega | (left; rfl) | (right; left; rfl) |
      (right; right; left; rfl) | (right; right; right; rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨isBidirectedBoundary_arcPos 1 1, ?_⟩
      simp only [arcPos_apply, fin2_zero_ne_one, ↓reduceIte]
      decide
    · refine ⟨isBidirectedBoundary_arcNeg 0 1, ?_⟩
      simp only [arcNeg_apply, fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte]
      decide
    · refine ⟨isBidirectedBoundary_arcDiff (by decide), ?_⟩
      simp only [arcDiff_apply, fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte]
      decide
    · refine ⟨isBidirectedBoundary_arcNeg 0 0, ?_⟩
      simp only [arcNeg_apply, fin2_one_ne_zero, ↓reduceIte]
      decide

private lemma vertexSignedPoset_ex1X2 :
    (vertexSignedPoset example1Fn ex1X2).arcs = {arcPos 0 1, arcDiff 1 0, arcPos 1 1} := by
  ext v
  rw [mem_vertexSignedPoset_ex1_int_iff 1 0 (by simp [ex1X2]) (by simp [ex1X2])]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hb, hall⟩
    have h02 := hall (0, 2) (by decide)
    have h12 := hall (1, 2) (by decide)
    have h22 := hall (2, 2) (by decide)
    simp only [fin3Sign] at h02 h12 h22
    rcases fin2_bidirectedBoundary_cases hb with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [arcPos_apply, arcNeg_apply, arcDiff_apply,
      fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte] at h02 h12 h22
    all_goals first | omega | (left; rfl) | (right; left; rfl) | (right; right; rfl)
  · rintro (rfl | rfl | rfl)
    · refine ⟨isBidirectedBoundary_arcPos 0 1, ?_⟩
      simp only [arcPos_apply, fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte]
      decide
    · refine ⟨isBidirectedBoundary_arcDiff (by decide), ?_⟩
      simp only [arcDiff_apply, fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte]
      decide
    · refine ⟨isBidirectedBoundary_arcPos 1 1, ?_⟩
      simp only [arcPos_apply, fin2_zero_ne_one, ↓reduceIte]
      decide

private lemma vertexSignedPoset_ex1X3 :
    (vertexSignedPoset example1Fn ex1X3).arcs = {arcPos 0 1, arcDiff 0 1, arcPos 0 0} := by
  ext v
  rw [mem_vertexSignedPoset_ex1_int_iff 0 1 (by simp [ex1X3]) (by simp [ex1X3])]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hb, hall⟩
    have h20 := hall (2, 0) (by decide)
    have h21 := hall (2, 1) (by decide)
    have h22 := hall (2, 2) (by decide)
    simp only [fin3Sign] at h20 h21 h22
    rcases fin2_bidirectedBoundary_cases hb with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [arcPos_apply, arcNeg_apply, arcDiff_apply,
      fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte] at h20 h21 h22
    all_goals first | omega | (left; rfl) | (right; left; rfl) | (right; right; rfl)
  · rintro (rfl | rfl | rfl)
    · refine ⟨isBidirectedBoundary_arcPos 0 1, ?_⟩
      simp only [arcPos_apply, fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte]
      decide
    · refine ⟨isBidirectedBoundary_arcDiff (by decide), ?_⟩
      simp only [arcDiff_apply, fin2_one_ne_zero, fin2_zero_ne_one, ↓reduceIte]
      decide
    · refine ⟨isBidirectedBoundary_arcPos 0 0, ?_⟩
      simp only [arcPos_apply, fin2_one_ne_zero, ↓reduceIte]
      decide

private lemma not_diffVertexSelfloops_self {u : Fin 2 → ℤ} : ¬ DiffVertexSelfloops u u := by
  intro h
  rcases diffVertexSelfloops_iff.1 h with ⟨i, j, hij, hu1, hu2⟩
  rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;>
    (have hi := congrFun (h1.symm.trans h2) i;
     simp [arcPos_apply, arcNeg_apply, hij] at hi)

/-- Exact Figure 3 Hasse diagram `ℋ(x^*) = {-2(2), -1-2}`. -/
theorem vertexHasse_ex1XStar :
    (vertexHasse example1Fn ex1XStar).arcs = {arcNeg 1 1, arcNeg 0 1} := by
  have hT := (isSignedPoset_vertexSignedPoset ex1XStar_mem_extremePoints).isTransitive
  ext w
  rw [vertexHasse_eq_hasseDiagram, mem_hasseDiagram_iff_not_decomp hT, vertexSignedPoset_ex1XStar]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun u hu v hv _ _ heq => ?_, fun u hu v hv hds heq => ?_⟩
      · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
           simp [arcNeg_apply] at h0 h1)
      · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first
          | exact absurd hds not_diffVertexSelfloops_self
          | (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
             simp [arcNeg_apply] at h0 h1)
    · refine ⟨Or.inr rfl, fun u hu v hv _ _ heq => ?_, fun u hu v hv hds heq => ?_⟩
      · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
           simp [arcNeg_apply] at h0 h1)
      · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first
          | exact absurd hds not_diffVertexSelfloops_self
          | (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
             simp [arcNeg_apply] at h0 h1)

/-- Exact Figure 3 Hasse diagram `ℋ(x_1) = {+2(2), -1-2}`. -/
theorem vertexHasse_ex1X1 :
    (vertexHasse example1Fn ex1X1).arcs = {arcPos 1 1, arcNeg 0 1} := by
  have hT := (isSignedPoset_vertexSignedPoset ex1X1_mem_extremePoints).isTransitive
  ext w
  rw [vertexHasse_eq_hasseDiagram, mem_hasseDiagram_iff_not_decomp hT, vertexSignedPoset_ex1X1]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw, hadd, _⟩
    rcases hw with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      apply hadd (arcNeg 0 1) (Or.inr (Or.inl rfl)) (arcPos 1 1) (Or.inl rfl)
      · rintro ⟨h1, _⟩; rcases isSelfloop_iff.1 h1 with ⟨i, hi | hi⟩ <;>
          (have h0 := congrFun hi 0; have h1' := congrFun hi 1;
           fin_cases i <;> simp [arcNeg_apply, arcPos_apply] at h0 h1')
      · rw [oppositelyIncident_iff]; exact ⟨1, by simp [arcNeg_apply, arcPos_apply]⟩
      · funext i; fin_cases i <;> simp [arcDiff_apply, arcNeg_apply, arcPos_apply]
    · exfalso
      apply hadd (arcDiff 1 0) (Or.inr (Or.inr (Or.inl rfl)))
        (arcNeg 0 1) (Or.inr (Or.inl rfl))
      · rintro ⟨h1, _⟩; rcases isSelfloop_iff.1 h1 with ⟨i, hi | hi⟩ <;>
          (have h0 := congrFun hi 0; have h1' := congrFun hi 1;
           fin_cases i <;> simp [arcDiff_apply, arcPos_apply, arcNeg_apply] at h0 h1')
      · rw [oppositelyIncident_iff]; exact ⟨1, by simp [arcDiff_apply, arcNeg_apply]⟩
      · funext i; fin_cases i <;> simp [arcDiff_apply, arcNeg_apply]
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun u hu v hv _ _ heq => ?_, fun u hu v hv hds heq => ?_⟩
      · rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
           simp [arcPos_apply, arcNeg_apply, arcDiff_apply] at h0 h1)
      · rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd hds not_diffVertexSelfloops_self
          | (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
             simp [arcPos_apply, arcNeg_apply, arcDiff_apply] at h0 h1)
    · refine ⟨Or.inr (Or.inl rfl), fun u hu v hv _ _ heq => ?_, fun u hu v hv hds heq => ?_⟩
      · rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
           simp [arcPos_apply, arcNeg_apply, arcDiff_apply] at h0 h1)
      · rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd hds not_diffVertexSelfloops_self
          | (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
             simp [arcPos_apply, arcNeg_apply, arcDiff_apply] at h0 h1)

/-- Exact Figure 3 Hasse diagram `ℋ(x_2) = {+1+2, -1+2}`. -/
theorem vertexHasse_ex1X2 :
    (vertexHasse example1Fn ex1X2).arcs = {arcPos 0 1, arcDiff 1 0} := by
  have hT := (isSignedPoset_vertexSignedPoset ex1X2_mem_extremePoints).isTransitive
  ext w
  rw [vertexHasse_eq_hasseDiagram, mem_hasseDiagram_iff_not_decomp hT, vertexSignedPoset_ex1X2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw, hadd, _⟩
    rcases hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      apply hadd (arcPos 0 1) (Or.inl rfl) (arcDiff 1 0) (Or.inr (Or.inl rfl))
      · rintro ⟨h1, _⟩; rcases isSelfloop_iff.1 h1 with ⟨i, hi | hi⟩ <;>
          (have h0 := congrFun hi 0; have h1' := congrFun hi 1;
           fin_cases i <;> simp [arcPos_apply, arcNeg_apply] at h0 h1')
      · rw [oppositelyIncident_iff]; exact ⟨0, by simp [arcPos_apply, arcDiff_apply]⟩
      · funext i; fin_cases i <;> simp [arcPos_apply, arcDiff_apply]
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun u hu v hv _ _ heq => ?_, fun u hu v hv hds heq => ?_⟩
      · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
           simp [arcPos_apply, arcDiff_apply] at h0 h1)
      · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first
          | exact absurd hds not_diffVertexSelfloops_self
          | (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
             simp [arcPos_apply, arcDiff_apply] at h0 h1)
    · refine ⟨Or.inr (Or.inl rfl), fun u hu v hv _ _ heq => ?_, fun u hu v hv hds heq => ?_⟩
      · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
           simp [arcPos_apply, arcDiff_apply] at h0 h1)
      · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first
          | exact absurd hds not_diffVertexSelfloops_self
          | (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
             simp [arcPos_apply, arcDiff_apply] at h0 h1)

/-- Exact Figure 3 Hasse diagram `ℋ(x_3) = {+1+2, +1-2}`. -/
theorem vertexHasse_ex1X3 :
    (vertexHasse example1Fn ex1X3).arcs = {arcPos 0 1, arcDiff 0 1} := by
  have hT := (isSignedPoset_vertexSignedPoset ex1X3_mem_extremePoints).isTransitive
  ext w
  rw [vertexHasse_eq_hasseDiagram, mem_hasseDiagram_iff_not_decomp hT, vertexSignedPoset_ex1X3]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw, hadd, _⟩
    rcases hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      apply hadd (arcPos 0 1) (Or.inl rfl) (arcDiff 0 1) (Or.inr (Or.inl rfl))
      · rintro ⟨h1, _⟩; rcases isSelfloop_iff.1 h1 with ⟨i, hi | hi⟩ <;>
          (have h0 := congrFun hi 0; have h1' := congrFun hi 1;
           fin_cases i <;> simp [arcPos_apply, arcNeg_apply] at h0 h1')
      · rw [oppositelyIncident_iff]; exact ⟨1, by simp [arcPos_apply, arcDiff_apply]⟩
      · funext i; fin_cases i <;> simp [arcPos_apply, arcDiff_apply]
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun u hu v hv _ _ heq => ?_, fun u hu v hv hds heq => ?_⟩
      · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
           simp [arcPos_apply, arcDiff_apply] at h0 h1)
      · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first
          | exact absurd hds not_diffVertexSelfloops_self
          | (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
             simp [arcPos_apply, arcDiff_apply] at h0 h1)
    · refine ⟨Or.inr (Or.inl rfl), fun u hu v hv _ _ heq => ?_, fun u hu v hv hds heq => ?_⟩
      · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
           simp [arcPos_apply, arcDiff_apply] at h0 h1)
      · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first
          | exact absurd hds not_diffVertexSelfloops_self
          | (have h0 := congrFun heq 0; have h1 := congrFun heq 1;
             simp [arcPos_apply, arcDiff_apply] at h0 h1)

/-! ### Exact Table 1 reverse lists, capacities, local search function, and Algorithm 2 output -/

/-- The root vertex computed by eqs. `eq:x^*_1` and `eq:x^*_2` is `x^* = (2, 3)`. -/
theorem optVertex_example1Fn : optVertex example1Fn = ex1XStar := by
  refine fin2_ext ?_ ?_
  · rw [optVertex_apply]
    have ht0 : tailPos (0 : Fin 2) = codeToSigned (1, 1) := by
      ext i <;> fin_cases i <;> simp [mem_tailPos_pos, tailPos_neg, codeToSigned]
    have hs0 : strictTailPos (0 : Fin 2) = SignedSubset.singlePos 1 := by
      ext i <;> fin_cases i <;>
        simp [mem_strictTailPos_pos, strictTailPos_neg,
          SignedSubset.pos_singlePos, SignedSubset.neg_singlePos]
    rw [ht0, hs0, ex1_val_11, ex1_val_pos1]
    norm_num [ex1XStar]
  · rw [optVertex_apply]
    have ht1 : tailPos (1 : Fin 2) = SignedSubset.singlePos 1 := by
      ext i <;> fin_cases i <;>
        simp [mem_tailPos_pos, tailPos_neg,
          SignedSubset.pos_singlePos, SignedSubset.neg_singlePos]
    have hs1 : strictTailPos (1 : Fin 2) = ∅ := by
      ext i <;> fin_cases i <;> simp [mem_strictTailPos_pos, strictTailPos_neg]
    rw [ht1, hs1, ex1_val_pos1, isBisubmodularSystem_example1Fn.map_empty]
    norm_num [ex1XStar]

private lemma fin2_downward_list :
    ((List.finRange 2).reverse.flatMap fun j =>
      (List.finRange 2).reverse.flatMap fun i =>
        if i = j then [arcNeg j j]
        else if i < j then [arcNeg i j, arcDiff i j]
        else []) = [arcNeg 1 1, arcNeg 0 1, arcDiff 0 1, arcNeg 0 0] := by
  have hfr : (List.finRange 2).reverse = [1, 0] := by decide
  rw [hfr]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, ↓reduceIte, fin2_zero_ne_one, fin2_one_ne_zero]
  have hlt01 : (0 : Fin 2) < 1 := by decide
  have hnlt10 : ¬ (1 : Fin 2) < 0 := by decide
  simp only [hlt01, hnlt10, ↓reduceIte, List.cons_append, List.nil_append]

private lemma arc_ne_of_val0 {a b : Fin 2 → ℤ} (h : a 0 ≠ b 0) : a ≠ b :=
  fun heq => h (congrFun heq 0)

private lemma arc_ne_of_val1 {a b : Fin 2 → ℤ} (h : a 1 ≠ b 1) : a ≠ b :=
  fun heq => h (congrFun heq 1)

theorem reverseArcList_ex1XStar :
    reverseArcList example1Fn ex1XStar = [arcNeg 1 1, arcNeg 0 1] := by
  have hp : ∀ a : Fin 2 → ℤ,
      (decide (a = arcNeg 1 1) || decide (a = arcNeg 0 1)) = true ↔
        a ∈ (vertexHasse example1Fn ex1XStar).arcs := by
    intro a; rw [vertexHasse_ex1XStar]; simp
  rw [reverseArcList_eq_filter example1Fn ex1XStar _ hp, fin2_downward_list]
  have h1 : arcDiff (0 : Fin 2) 1 ≠ arcNeg 1 1 :=
    arc_ne_of_val0 (by simp [arcDiff_apply, arcNeg_apply])
  have h2 : arcDiff (0 : Fin 2) 1 ≠ arcNeg 0 1 :=
    arc_ne_of_val0 (by simp [arcDiff_apply, arcNeg_apply])
  have h3 : arcNeg (0 : Fin 2) 0 ≠ arcNeg 1 1 := arc_ne_of_val0 (by simp [arcNeg_apply])
  have h4 : arcNeg (0 : Fin 2) 0 ≠ arcNeg 0 1 := arc_ne_of_val0 (by simp [arcNeg_apply])
  simp [h1, h2, h3, h4]

theorem reverseArcList_ex1X1 :
    reverseArcList example1Fn ex1X1 = [arcNeg 0 1] := by
  have hp : ∀ a : Fin 2 → ℤ,
      (decide (a = arcPos 1 1) || decide (a = arcNeg 0 1)) = true ↔
        a ∈ (vertexHasse example1Fn ex1X1).arcs := by
    intro a; rw [vertexHasse_ex1X1]; simp
  rw [reverseArcList_eq_filter example1Fn ex1X1 _ hp, fin2_downward_list]
  have h1 : arcNeg (1 : Fin 2) 1 ≠ arcPos 1 1 :=
    arc_ne_of_val1 (by simp [arcNeg_apply, arcPos_apply])
  have h2 : arcNeg (1 : Fin 2) 1 ≠ arcNeg 0 1 := arc_ne_of_val0 (by simp [arcNeg_apply])
  have h3 : arcDiff (0 : Fin 2) 1 ≠ arcPos 1 1 :=
    arc_ne_of_val0 (by simp [arcDiff_apply, arcPos_apply])
  have h4 : arcDiff (0 : Fin 2) 1 ≠ arcNeg 0 1 :=
    arc_ne_of_val0 (by simp [arcDiff_apply, arcNeg_apply])
  have h5 : arcNeg (0 : Fin 2) 0 ≠ arcPos 1 1 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcPos_apply])
  have h6 : arcNeg (0 : Fin 2) 0 ≠ arcNeg 0 1 := arc_ne_of_val0 (by simp [arcNeg_apply])
  simp [h1, h2, h3, h4, h5, h6]

theorem reverseArcList_ex1X2 :
    reverseArcList example1Fn ex1X2 = [] := by
  have hp : ∀ a : Fin 2 → ℤ,
      (decide (a = arcPos 0 1) || decide (a = arcDiff 1 0)) = true ↔
        a ∈ (vertexHasse example1Fn ex1X2).arcs := by
    intro a; rw [vertexHasse_ex1X2]; simp
  rw [reverseArcList_eq_filter example1Fn ex1X2 _ hp, fin2_downward_list]
  have h1 : arcNeg (1 : Fin 2) 1 ≠ arcPos 0 1 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcPos_apply])
  have h2 : arcNeg (1 : Fin 2) 1 ≠ arcDiff 1 0 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcDiff_apply])
  have h3 : arcNeg (0 : Fin 2) 1 ≠ arcPos 0 1 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcPos_apply])
  have h4 : arcNeg (0 : Fin 2) 1 ≠ arcDiff 1 0 :=
    arc_ne_of_val1 (by simp [arcNeg_apply, arcDiff_apply])
  have h5 : arcDiff (0 : Fin 2) 1 ≠ arcPos 0 1 :=
    arc_ne_of_val1 (by simp [arcDiff_apply, arcPos_apply])
  have h6 : arcDiff (0 : Fin 2) 1 ≠ arcDiff 1 0 := arc_ne_of_val0 (by simp [arcDiff_apply])
  have h7 : arcNeg (0 : Fin 2) 0 ≠ arcPos 0 1 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcPos_apply])
  have h8 : arcNeg (0 : Fin 2) 0 ≠ arcDiff 1 0 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcDiff_apply])
  simp [h1, h2, h3, h4, h5, h6, h7, h8]

theorem reverseArcList_ex1X3 :
    reverseArcList example1Fn ex1X3 = [arcDiff 0 1] := by
  have hp : ∀ a : Fin 2 → ℤ,
      (decide (a = arcPos 0 1) || decide (a = arcDiff 0 1)) = true ↔
        a ∈ (vertexHasse example1Fn ex1X3).arcs := by
    intro a; rw [vertexHasse_ex1X3]; simp
  rw [reverseArcList_eq_filter example1Fn ex1X3 _ hp, fin2_downward_list]
  have h1 : arcNeg (1 : Fin 2) 1 ≠ arcPos 0 1 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcPos_apply])
  have h2 : arcNeg (1 : Fin 2) 1 ≠ arcDiff 0 1 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcDiff_apply])
  have h3 : arcNeg (0 : Fin 2) 1 ≠ arcPos 0 1 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcPos_apply])
  have h4 : arcNeg (0 : Fin 2) 1 ≠ arcDiff 0 1 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcDiff_apply])
  have h5 : arcNeg (0 : Fin 2) 0 ≠ arcPos 0 1 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcPos_apply])
  have h6 : arcNeg (0 : Fin 2) 0 ≠ arcDiff 0 1 :=
    arc_ne_of_val0 (by simp [arcNeg_apply, arcDiff_apply])
  simp [h1, h2, h3, h4, h5, h6]

private lemma arcCapacity_eq_of_isGreatest {x : Fin 2 → ℝ}
    (hx : x ∈ bisubmodularPolyhedron example1Fn) {a : Fin 2 → ℤ} (ha : IsBidirectedBoundary a)
    {c : ℝ} (hc_nonneg : 0 ≤ c) (hc_mem : x + c • arcReal a ∈ bisubmodularPolyhedron example1Fn)
    (hc_ub : ∀ α : ℝ, 0 ≤ α → x + α • arcReal a ∈ bisubmodularPolyhedron example1Fn → α ≤ c) :
    arcCapacity example1Fn x a = c := by
  rw [arcCapacity_eq_dirCapacity]
  have hg := dirCapacity_isGreatest hx (arcReal_ne_zero ha.ne_zero)
  have hreal : (fun k => (a k : ℝ)) = arcReal a := by funext k; exact (arcReal_apply a k).symm
  rw [hreal]
  exact le_antisymm (hc_ub _ hg.1.1 hg.1.2) (hg.2 ⟨hc_nonneg, hc_mem⟩)

private lemma ex1_step_xStar_neg11 :
    ex1XStar + (1 : ℝ) • arcReal (arcNeg 1 1) = ex1X1 := by
  refine fin2_ext ?_ ?_
  · simp [ex1XStar, ex1X1, arcReal_apply, arcNeg_apply]
  · simp [ex1XStar, ex1X1, arcReal_apply, arcNeg_apply]; norm_num

private lemma ex1_step_xStar_neg01 :
    ex1XStar + (2 : ℝ) • arcReal (arcNeg 0 1) = ex1X3 := by
  refine fin2_ext ?_ ?_
  · simp [ex1XStar, ex1X3, arcReal_apply, arcNeg_apply]
  · simp [ex1XStar, ex1X3, arcReal_apply, arcNeg_apply]; norm_num

private lemma ex1_step_x1_neg01 :
    ex1X1 + (1 : ℝ) • arcReal (arcNeg 0 1) = ex1X2 := by
  refine fin2_ext ?_ ?_
  · simp [ex1X1, ex1X2, arcReal_apply, arcNeg_apply]; norm_num
  · simp [ex1X1, ex1X2, arcReal_apply, arcNeg_apply]

private lemma ex1_step_x1_pos11 :
    ex1X1 + (1 : ℝ) • arcReal (arcPos 1 1) = ex1XStar := by
  refine fin2_ext ?_ ?_
  · simp [ex1X1, ex1XStar, arcReal_apply, arcPos_apply]
  · simp [ex1X1, ex1XStar, arcReal_apply, arcPos_apply]; norm_num

private lemma ex1_step_x2_pos01 :
    ex1X2 + (1 : ℝ) • arcReal (arcPos 0 1) = ex1X1 := by
  refine fin2_ext ?_ ?_
  · simp [ex1X2, ex1X1, arcReal_apply, arcPos_apply]; norm_num
  · simp [ex1X2, ex1X1, arcReal_apply, arcPos_apply]

private lemma ex1_step_x3_pos01 :
    ex1X3 + (2 : ℝ) • arcReal (arcPos 0 1) = ex1XStar := by
  refine fin2_ext ?_ ?_
  · simp [ex1X3, ex1XStar, arcReal_apply, arcPos_apply]
  · simp [ex1X3, ex1XStar, arcReal_apply, arcPos_apply]; norm_num

private lemma ex1_step_x3_diff01 :
    ex1X3 + (1 : ℝ) • arcReal (arcDiff 0 1) = ex1X2 := by
  refine fin2_ext ?_ ?_ <;> simp [ex1X3, ex1X2, arcReal_apply, arcDiff_apply]

theorem arcCapacity_ex1XStar_neg11 :
    arcCapacity example1Fn ex1XStar (arcNeg 1 1) = 1 := by
  refine arcCapacity_eq_of_isGreatest ex1XStar_mem_poly (isBidirectedBoundary_arcNeg 1 1)
    (by norm_num) (ex1_step_xStar_neg11.symm ▸ ex1X1_mem_poly) fun α _ hα => ?_
  have h := (poly_ineqs hα).2.2.2.2.2.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex1XStar, arcReal_apply, arcNeg_apply,
    fin2_zero_ne_one, ↓reduceIte] at h
  norm_num at h; linarith

theorem arcCapacity_ex1XStar_neg01 :
    arcCapacity example1Fn ex1XStar (arcNeg 0 1) = 2 := by
  refine arcCapacity_eq_of_isGreatest ex1XStar_mem_poly (isBidirectedBoundary_arcNeg 0 1)
    (by norm_num) (ex1_step_xStar_neg01.symm ▸ ex1X3_mem_poly) fun α _ hα => ?_
  have h := (poly_ineqs hα).2.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex1XStar, arcReal_apply, arcNeg_apply,
    fin2_zero_ne_one, ↓reduceIte] at h
  norm_num at h; linarith

theorem arcCapacity_ex1X1_neg01 :
    arcCapacity example1Fn ex1X1 (arcNeg 0 1) = 1 := by
  refine arcCapacity_eq_of_isGreatest ex1X1_mem_poly (isBidirectedBoundary_arcNeg 0 1)
    (by norm_num) (ex1_step_x1_neg01.symm ▸ ex1X2_mem_poly) fun α _ hα => ?_
  have h := (poly_ineqs hα).2.2.2.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex1X1, arcReal_apply, arcNeg_apply,
    fin2_one_ne_zero, ↓reduceIte] at h
  norm_num at h; linarith

theorem arcCapacity_ex1X1_pos11 :
    arcCapacity example1Fn ex1X1 (arcPos 1 1) = 1 := by
  refine arcCapacity_eq_of_isGreatest ex1X1_mem_poly (isBidirectedBoundary_arcPos 1 1)
    (by norm_num) (ex1_step_x1_pos11.symm ▸ ex1XStar_mem_poly) fun α _ hα => ?_
  have h := (poly_ineqs hα).2.2.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex1X1, arcReal_apply, arcPos_apply,
    ↓reduceIte] at h
  norm_num at h; linarith

theorem arcCapacity_ex1X2_pos01 :
    arcCapacity example1Fn ex1X2 (arcPos 0 1) = 1 := by
  refine arcCapacity_eq_of_isGreatest ex1X2_mem_poly (isBidirectedBoundary_arcPos 0 1)
    (by norm_num) (ex1_step_x2_pos01.symm ▸ ex1X1_mem_poly) fun α _ hα => ?_
  have h := (poly_ineqs hα).1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex1X2, arcReal_apply, arcPos_apply,
    fin2_zero_ne_one, ↓reduceIte] at h
  norm_num at h; linarith

theorem arcCapacity_ex1X3_pos01 :
    arcCapacity example1Fn ex1X3 (arcPos 0 1) = 2 := by
  refine arcCapacity_eq_of_isGreatest ex1X3_mem_poly (isBidirectedBoundary_arcPos 0 1)
    (by norm_num) (ex1_step_x3_pos01.symm ▸ ex1XStar_mem_poly) fun α _ hα => ?_
  have h := (poly_ineqs hα).1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex1X3, arcReal_apply, arcPos_apply,
    fin2_zero_ne_one, ↓reduceIte] at h
  norm_num at h; linarith

theorem arcCapacity_ex1X3_diff01 :
    arcCapacity example1Fn ex1X3 (arcDiff 0 1) = 1 := by
  refine arcCapacity_eq_of_isGreatest ex1X3_mem_poly (isBidirectedBoundary_arcDiff (by decide))
    (by norm_num) (ex1_step_x3_diff01.symm ▸ ex1X2_mem_poly) fun α _ hα => ?_
  have h := (poly_ineqs hα).2.2.2.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex1X3, arcReal_apply, arcDiff_apply,
    fin2_one_ne_zero, ↓reduceIte] at h
  norm_num at h; linarith

theorem localSearchFn_ex1X1 : localSearchFn example1Fn ex1X1 = ex1XStar := by
  have hne : ex1X1 ≠ optVertex example1Fn := by
    rw [optVertex_example1Fn]
    intro h; have := congrFun h 1; norm_num [ex1X1, ex1XStar] at this
  have harc : localSearchArc example1Fn ex1X1 = arcPos 1 1 := by
    refine localSearchArc_eq_arcPos_of_max ?_ (fun k _ => Fin.le_last k) le_rfl ?_
      (fun k _ _ => Fin.le_last k)
    · rw [mem_upwardCoords_iff]
      exact Or.inl ⟨1, le_rfl, by rw [vertexHasse_ex1X1]; exact Or.inl rfl⟩
    · rw [vertexHasse_ex1X1]; exact Or.inl rfl
  rw [localSearchFn_of_ne hne, harc, arcCapacity_ex1X1_pos11, ex1_step_x1_pos11]

theorem localSearchFn_ex1X2 : localSearchFn example1Fn ex1X2 = ex1X1 := by
  have hne : ex1X2 ≠ optVertex example1Fn := by
    rw [optVertex_example1Fn]
    intro h; have := congrFun h 0; norm_num [ex1X2, ex1XStar] at this
  have harc : localSearchArc example1Fn ex1X2 = arcPos 0 1 := by
    refine localSearchArc_eq_arcPos_of_max ?_ (fun k _ => Fin.le_last k) (by decide) ?_ ?_
    · rw [mem_upwardCoords_iff]
      exact Or.inl ⟨0, by decide, by rw [vertexHasse_ex1X2]; exact Or.inl rfl⟩
    · rw [vertexHasse_ex1X2]; exact Or.inl rfl
    · intro k _ hk
      rw [vertexHasse_ex1X2] at hk
      fin_cases k
      · exact le_rfl
      · exfalso
        rcases hk with h | h
        · have := congrFun h 0; simp [arcPos_apply] at this
        · have := congrFun h 0; simp [arcPos_apply, arcDiff_apply] at this
  rw [localSearchFn_of_ne hne, harc, arcCapacity_ex1X2_pos01, ex1_step_x2_pos01]

theorem localSearchFn_ex1X3 : localSearchFn example1Fn ex1X3 = ex1XStar := by
  have hne : ex1X3 ≠ optVertex example1Fn := by
    rw [optVertex_example1Fn]
    intro h; have := congrFun h 0; norm_num [ex1X3, ex1XStar] at this
  have harc : localSearchArc example1Fn ex1X3 = arcPos 0 1 := by
    refine localSearchArc_eq_arcPos_of_max ?_ (fun k _ => Fin.le_last k) (by decide) ?_ ?_
    · rw [mem_upwardCoords_iff]
      exact Or.inl ⟨0, by decide, by rw [vertexHasse_ex1X3]; exact Or.inl rfl⟩
    · rw [vertexHasse_ex1X3]; exact Or.inl rfl
    · intro k _ hk
      rw [vertexHasse_ex1X3] at hk
      fin_cases k
      · exact le_rfl
      · exfalso
        rcases hk with h | h
        · have := congrFun h 0; simp [arcPos_apply] at this
        · have := congrFun h 0; simp [arcPos_apply, arcDiff_apply] at this
  rw [localSearchFn_of_ne hne, harc, arcCapacity_ex1X3_pos01, ex1_step_x3_pos01]

/-- Exact 8-step Table 1 execution trace of Algorithm 2 on Example 1 (Figure 3). -/
theorem example1_reverseSearchTrace :
    reverseSearchTrace (bisubmodularLocalSearchSystem isBisubmodularSystem_example1Fn) =
      [.reverseAccept ex1XStar ex1X1 0,
       .reverseAccept ex1X1 ex1X2 0,
       .forwardStep ex1X2 ex1X1,
       .forwardStep ex1X1 ex1XStar,
       .reverseAccept ex1XStar ex1X3 1,
       .reverseReject ex1X3 ex1X2 0,
       .forwardStep ex1X3 ex1XStar,
       .stop ex1XStar] := by
  set S := bisubmodularLocalSearchSystem isBisubmodularSystem_example1Fn
  have hroot : S.root = ex1XStar := by
    rw [bisubmodularLocalSearchSystem_root, optVertex_example1Fn]
  have hadjStar : S.adj ex1XStar = [ex1X1, ex1X3] := by
    rw [bisubmodularLocalSearchSystem_adj, reverseArcList_ex1XStar]
    simp only [List.map_cons, List.map_nil, arcCapacity_ex1XStar_neg11, arcCapacity_ex1XStar_neg01,
      ex1_step_xStar_neg11, ex1_step_xStar_neg01]
  have hadj1 : S.adj ex1X1 = [ex1X2] := by
    rw [bisubmodularLocalSearchSystem_adj, reverseArcList_ex1X1]
    simp only [List.map_cons, List.map_nil, arcCapacity_ex1X1_neg01, ex1_step_x1_neg01]
  have hadj2 : S.adj ex1X2 = [] := by
    rw [bisubmodularLocalSearchSystem_adj, reverseArcList_ex1X2]
    rfl
  have hadj3 : S.adj ex1X3 = [ex1X2] := by
    rw [bisubmodularLocalSearchSystem_adj, reverseArcList_ex1X3]
    simp only [List.map_cons, List.map_nil, arcCapacity_ex1X3_diff01, ex1_step_x3_diff01]
  have hp1 : S.parent ex1X1 = ex1XStar := by
    rw [bisubmodularLocalSearchSystem_parent, localSearchFn_ex1X1]
  have hp2 : S.parent ex1X2 = ex1X1 := by
    rw [bisubmodularLocalSearchSystem_parent, localSearchFn_ex1X2]
  have hp3 : S.parent ex1X3 = ex1XStar := by
    rw [bisubmodularLocalSearchSystem_parent, localSearchFn_ex1X3]
  have hne1 : ex1X1 ≠ ex1XStar := fun h => by
    have := congrFun h 1; norm_num [ex1X1, ex1XStar] at this
  have hne2 : ex1X2 ≠ ex1XStar := fun h => by
    have := congrFun h 0; norm_num [ex1X2, ex1XStar] at this
  have hne3 : ex1X3 ≠ ex1XStar := fun h => by
    have := congrFun h 0; norm_num [ex1X3, ex1XStar] at this
  have hne13 : ex1X1 ≠ ex1X3 := fun h => by
    have := congrFun h 0; norm_num [ex1X1, ex1X3] at this
  have hlen_le : (reverseSearchTrace S).length ≤ 25 := by
    have hcost := totalCost_reverseSearchTrace_le S (fun _ => 1) 4 1 1 1 1
      (fun x _ => by
        rw [bisubmodularLocalSearchSystem_adj, List.length_map]
        exact length_reverseArcList_le example1Fn x)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl
    have hsum : ((reverseSearchTrace S).map (fun _ => (1 : ℕ))).sum =
        (reverseSearchTrace S).length := by
      simp
    rw [hsum, bisubmodularLocalSearchSystem_verts, card_extremePoints_example1Fn] at hcost
    omega
  rw [← reverseSearchIter_eq_reverseSearchTrace_of_length_le S hlen_le, hroot]
  -- Step 1: (x*, 0) -> reverseAccept x* x1 0, (x1, 0)
  rw [reverseSearchIter_succ, reverseSearchStep_of_lt S ex1XStar (by simp [hadjStar])]
  simp only [hadjStar, List.getElem_cons_zero, hp1, ↓reduceIte]
  -- Step 2: (x1, 0) -> reverseAccept x1 x2 0, (x2, 0)
  rw [reverseSearchIter_succ, reverseSearchStep_of_lt S ex1X1 (by simp [hadj1])]
  simp only [hadj1, List.getElem_cons_zero, hp2, ↓reduceIte]
  -- Step 3: (x2, 0) -> forwardStep x2 x1, (x1, 1)
  rw [reverseSearchIter_succ, reverseSearchStep_of_not_lt S ex1X2 (by simp [hadj2])]
  simp only [hroot, hne2, ↓reduceIte, hp2, hadj1, List.idxOf_cons_self]
  -- Step 4: (x1, 1) -> forwardStep x1 x*, (x*, 1)
  rw [reverseSearchIter_succ, reverseSearchStep_of_not_lt S ex1X1 (by simp [hadj1])]
  simp only [hroot, hne1, ↓reduceIte, hp1, hadjStar, List.idxOf_cons_self]
  -- Step 5: (x*, 1) -> reverseAccept x* x3 1, (x3, 0)
  rw [reverseSearchIter_succ, reverseSearchStep_of_lt S ex1XStar (by simp [hadjStar])]
  simp only [hadjStar, List.getElem_cons_succ, List.getElem_cons_zero, hp3, ↓reduceIte]
  -- Step 6: (x3, 0) -> reverseReject x3 x2 0, (x3, 1)
  rw [reverseSearchIter_succ, reverseSearchStep_of_lt S ex1X3 (by simp [hadj3])]
  simp only [hadj3, List.getElem_cons_zero, hp2, hne13, ↓reduceIte]
  -- Step 7: (x3, 1) -> forwardStep x3 x*, (x*, 2)
  rw [reverseSearchIter_succ, reverseSearchStep_of_not_lt S ex1X3 (by simp [hadj3])]
  simp only [hroot, hne3, ↓reduceIte, hp3, hadjStar, List.idxOf_cons_ne _ hne13,
    List.idxOf_cons_self]
  -- Step 8: (x*, 2) -> stop x*, none
  rw [reverseSearchIter_succ, reverseSearchStep_of_not_lt S ex1XStar (by simp [hadjStar])]
  simp only [hroot, ↓reduceIte]

/-- Exact Table 1 output sequence of Algorithm 2 on Example 1: `[x^*, x_1, x_2, x_3]` for any
fuel `K ≥ 8`. -/
theorem example1_algorithm2_outputs {K : ℕ} (hK : 8 ≤ K) :
    (algorithm2RunM example1Fn K).ret = [ex1XStar, ex1X1, ex1X2, ex1X3] := by
  have hlen :
      (reverseSearchTrace (bisubmodularLocalSearchSystem isBisubmodularSystem_example1Fn)).length =
        8 := by
    rw [example1_reverseSearchTrace]; rfl
  have hsim := algorithm2RunM_simulates isBisubmodularSystem_example1Fn (hlen ▸ hK)
  rw [hsim.1, reverseSearchOutputs_eq, bisubmodularLocalSearchSystem_root, optVertex_example1Fn,
    example1_reverseSearchTrace]
  simp only [List.filterMap_cons, List.filterMap_nil,
    ReverseSearchEvent.output?_reverseAccept, ReverseSearchEvent.output?_reverseReject,
    ReverseSearchEvent.output?_forwardStep, ReverseSearchEvent.output?_stop]

/-- Unconditional non-degenerate joint witness on `Fin 2` (`|V| = 4 > 1`) instantiating the main
theorems of the paper: `th:ext`, `th:adjac`, `th:valif2`, `th:complexity`, and `th:delay`. -/
theorem example1_nonvacuity_witness :
    IsBisubmodularSystem example1Fn ∧
    AdjacentVertices example1Fn ex1XStar ex1X1 ∧
    (algorithm2RunM example1Fn 8).ret = [ex1XStar, ex1X1, ex1X2, ex1X3] ∧
    (algorithm2RunM example1Fn 8).time ≤ 20 * (2 + 1) ^ 4 * 4 ∧
    algorithm2WorkingSpace 2 ≤ 12 * (2 + 1) ^ 2 ∧
    (algorithm2InitM example1Fn).time ≤ 20 * (2 + 1) ^ 6 ∧
    maxDelayCost (algorithm2EventCost example1Fn)
      (reverseSearchTrace (bisubmodularLocalSearchSystem isBisubmodularSystem_example1Fn)) ≤
      20 * (2 + 1) ^ 6 := by
  have hlen :
      (reverseSearchTrace (bisubmodularLocalSearchSystem isBisubmodularSystem_example1Fn)).length ≤
        8 := by
    rw [example1_reverseSearchTrace]; decide
  have hcomp := algorithm2_complexity isBisubmodularSystem_example1Fn hlen
  dsimp only at hcomp
  have hdel := algorithm2_delay isBisubmodularSystem_example1Fn
  have hadj : AdjacentVertices example1Fn ex1XStar ex1X1 := by
    have ha : arcNeg 1 1 ∈ (vertexHasse example1Fn ex1XStar).arcs := by
      rw [vertexHasse_ex1XStar]; exact Or.inl rfl
    have hstep := step_along_vertexHasse isBisubmodularSystem_example1Fn
      ex1XStar_mem_extremePoints ha
    dsimp only at hstep
    rw [arcCapacity_ex1XStar_neg11, ex1_step_xStar_neg11] at hstep
    exact hstep.2.2.1
  rw [card_extremePoints_example1Fn] at hcomp
  exact ⟨isBisubmodularSystem_example1Fn, hadj, example1_algorithm2_outputs le_rfl,
    hcomp.2.2.2.1, hcomp.2.2.2.2, hdel.1, hdel.2⟩

end Example1

end Papers.arxiv_2405_01039
