module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Galindo, Jessica McDonald, "On
   graphs with chromatic number and maximum degree both equal to nine", arXiv:2408.12693 (v1),
   https://arxiv.org/abs/2408.12693v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The `97`-Vertex Building Block `H^*`

Formalization of the `97`-vertex building block `H^*` from Section 5 of Rachel Galindo and Jessica
McDonald, *"On graphs with chromatic number and maximum degree both equal to nine"*
(`arXiv:2408.12693`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `HStar`, `hstarPortOffset`, `hstarNbrList`, `hstarAdj_iff_mem`: explicit definition and exact
  neighbor-list characterization of `H^*` on `Fin 97`.
- `hstar_degree_eq`, `hstar_maxDegree`, `hstar_card_edgeFinset`, `hstar_averageDegree`,
  `hstar_averageDegree_gt`: degree dichotomy (`8` on the `15` low vertices, `9` on the `82` high
  vertices), `Δ(H^*) = 9`, `429` edges, and average degree `858 / 97 > 8.75`.
- `hstarColor8`, `hstarColor9`, `swap2345`, `hstar_chromaticNumber`,
  `chromaticNumber_hstar_induce_compl_cut`, `not_hstar_isVertexCritical`: `χ(H^*) = 9`, `χ(H^* - 8)
  = 8`, and failure of `9`-vertex-criticality (`χ(H^* - 17) = 9`).
- `hstarColor2`, `hstar_high_mono_edges`, `hstar_no_high_triangle_and_K4`: exact `2`-coloring
  classification of high monochromatic edges and proof that `H^*` has no high triangle meeting a
  high `K₄` at one vertex.

## Source correspondence

Corresponds to `main.tex`, Section 5 (`H^*`, lines 730–779).

## Formalization notes

None.
-/

namespace Papers.arxiv_2408_12693

public section

open scoped Finset

/-! ### 1. Definition and Neighbor-List Characterization of `HStar` -/

section HStarDef

/-- Starting vertex index `33 + 16 * i` of branch `i : Fin 4` in `HStar`. -/
@[expose] def hstarPortOffset (i : Fin 4) : ℕ := 33 + 16 * i.val

private def b0NB (i : Fin 4) : ℕ := 21 + i.val

private def b0PA (i : Fin 4) : ℕ := 25 + i.val / 2

private def b1NA (i : Fin 4) : ℕ := 27 + i.val

private def b1PB (i : Fin 4) : ℕ := 31 + i.val / 2

private def branchAdjBool (i : Fin 4) (a b : ℕ) : Bool :=
  let o := hstarPortOffset i
  let inB :=
    (a == b0NB i && (o + 2 ≤ b && b ≤ o + 5)) ||
    (a == b0PA i && (o + 8 ≤ b && b ≤ o + 11)) ||
    (a == b1NA i && (b == o || b == o + 1 || b == o + 6 || b == o + 7)) ||
    (a == b1PB i && (o + 12 ≤ b && b ≤ o + 15))
  let inBranch :=
    if o ≤ a && b < o + 16 then
      let x := a - o
      let y := b - o
      (y < 4) ||
      (4 ≤ x && y < 8) ||
      (x < 4 && y == x + 4) ||
      ((x == 0 || x == 1 || x == 6 || x == 7) && (8 ≤ y && y < 12)) ||
      ((2 ≤ x && x ≤ 5) && (12 ≤ y && y < 16)) ||
      ((8 ≤ x && x < 12) && (12 ≤ y && y < 16))
    else false
  inB || inBranch

/-- Boolean adjacency predicate for `HStar`. -/
def hstarAdjBool (u v : Fin 97) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (u != v) &&
    ((b < 9) ||
     (a == 8 && b == 9) ||
     (9 ≤ a && b ≤ 16) ||
     (a == 16 && (b == 17 || b == 18)) ||
     ((10 ≤ a && a ≤ 12) && b == 19) ||
     ((13 ≤ a && a ≤ 15) && b == 20) ||
     (17 ≤ a && b ≤ 20) ||
     (a == 17 && (21 ≤ b && b ≤ 25)) ||
     (a == 19 && (21 ≤ b && b ≤ 23)) ||
     (a == 18 && (27 ≤ b && b ≤ 31)) ||
     (a == 20 && (27 ≤ b && b ≤ 29)) ||
     (a == 21 && (b == 27 || b == 28 || b == 30)) ||
     (a == 22 && (b == 27 || b == 29 || b == 30)) ||
     (a == 23 && (b == 28 || b == 29 || b == 30)) ||
     (a == 24 && (b == 28 || b == 29 || b == 30 || b == 32)) ||
     (a == 26 && b == 27) ||
     branchAdjBool 0 a b || branchAdjBool 1 a b ||
     branchAdjBool 2 a b || branchAdjBool 3 a b)

private lemma hstarAdjBool_symm (u v : Fin 97) :
    hstarAdjBool u v = hstarAdjBool v u := by
  simp only [hstarAdjBool, bne_comm, min_comm, max_comm]

/-- The `97`-vertex graph `H^*` consisting of a `K₉` (`0..8`), a cut edge `8 ~ 9` into a `K₈`
(`9..16`), a `16`-vertex central gadget `B` (`17..32`), and four `16`-vertex branches (`33..96`),
each carrying a pair of `K₄` cliques joined by a four-edge matching. -/
def HStar : SimpleGraph (Fin 97) where
  Adj u v := hstarAdjBool u v = true
  symm := ⟨fun u v h ↦ by rw [hstarAdjBool_symm]; exact h⟩
  loopless := ⟨fun u h ↦ by simp [hstarAdjBool] at h⟩

/-- Decidable adjacency instance for `HStar`. -/
instance instDecidableRelHStar : DecidableRel HStar.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (hstarAdjBool u v = true))

private lemma hstar_adj_def (u v : Fin 97) : HStar.Adj u v ↔ hstarAdjBool u v = true := Iff.rfl

private def hstarBranchNbrList (i r : ℕ) : List ℕ :=
  let o := 33 + 16 * i
  match r with
  | 0 => [27 + i, o + 1, o + 2, o + 3, o + 4, o + 8, o + 9, o + 10, o + 11]
  | 1 => [27 + i, o, o + 2, o + 3, o + 5, o + 8, o + 9, o + 10, o + 11]
  | 2 => [21 + i, o, o + 1, o + 3, o + 6, o + 12, o + 13, o + 14, o + 15]
  | 3 => [21 + i, o, o + 1, o + 2, o + 7, o + 12, o + 13, o + 14, o + 15]
  | 4 => [21 + i, o, o + 5, o + 6, o + 7, o + 12, o + 13, o + 14, o + 15]
  | 5 => [21 + i, o + 1, o + 4, o + 6, o + 7, o + 12, o + 13, o + 14, o + 15]
  | 6 => [27 + i, o + 2, o + 4, o + 5, o + 7, o + 8, o + 9, o + 10, o + 11]
  | 7 => [27 + i, o + 3, o + 4, o + 5, o + 6, o + 8, o + 9, o + 10, o + 11]
  | 8 => [25 + i / 2, o, o + 1, o + 6, o + 7, o + 12, o + 13, o + 14, o + 15]
  | 9 => [25 + i / 2, o, o + 1, o + 6, o + 7, o + 12, o + 13, o + 14, o + 15]
  | 10 => [25 + i / 2, o, o + 1, o + 6, o + 7, o + 12, o + 13, o + 14, o + 15]
  | 11 => [25 + i / 2, o, o + 1, o + 6, o + 7, o + 12, o + 13, o + 14, o + 15]
  | _ => [31 + i / 2, o + 2, o + 3, o + 4, o + 5, o + 8, o + 9, o + 10, o + 11]

private def hstarNbrList33Fun (n : ℕ) : List ℕ :=
  match n with
  | 0 => [1, 2, 3, 4, 5, 6, 7, 8]
  | 1 => [0, 2, 3, 4, 5, 6, 7, 8]
  | 2 => [0, 1, 3, 4, 5, 6, 7, 8]
  | 3 => [0, 1, 2, 4, 5, 6, 7, 8]
  | 4 => [0, 1, 2, 3, 5, 6, 7, 8]
  | 5 => [0, 1, 2, 3, 4, 6, 7, 8]
  | 6 => [0, 1, 2, 3, 4, 5, 7, 8]
  | 7 => [0, 1, 2, 3, 4, 5, 6, 8]
  | 8 => [0, 1, 2, 3, 4, 5, 6, 7, 9]
  | 9 => [8, 10, 11, 12, 13, 14, 15, 16]
  | 10 => [9, 11, 12, 13, 14, 15, 16, 19]
  | 11 => [9, 10, 12, 13, 14, 15, 16, 19]
  | 12 => [9, 10, 11, 13, 14, 15, 16, 19]
  | 13 => [9, 10, 11, 12, 14, 15, 16, 20]
  | 14 => [9, 10, 11, 12, 13, 15, 16, 20]
  | 15 => [9, 10, 11, 12, 13, 14, 16, 20]
  | 16 => [9, 10, 11, 12, 13, 14, 15, 17, 18]
  | 17 => [16, 18, 19, 20, 21, 22, 23, 24, 25]
  | 18 => [16, 17, 19, 20, 27, 28, 29, 30, 31]
  | 19 => [10, 11, 12, 17, 18, 20, 21, 22, 23]
  | 20 => [13, 14, 15, 17, 18, 19, 27, 28, 29]
  | 21 => [17, 19, 27, 28, 30, 35, 36, 37, 38]
  | 22 => [17, 19, 27, 29, 30, 51, 52, 53, 54]
  | 23 => [17, 19, 28, 29, 30, 67, 68, 69, 70]
  | 24 => [17, 28, 29, 30, 32, 83, 84, 85, 86]
  | 25 => [17, 41, 42, 43, 44, 57, 58, 59, 60]
  | 26 => [27, 73, 74, 75, 76, 89, 90, 91, 92]
  | 27 => [18, 20, 21, 22, 26, 33, 34, 39, 40]
  | 28 => [18, 20, 21, 23, 24, 49, 50, 55, 56]
  | 29 => [18, 20, 22, 23, 24, 65, 66, 71, 72]
  | 30 => [18, 21, 22, 23, 24, 81, 82, 87, 88]
  | 31 => [18, 45, 46, 47, 48, 61, 62, 63, 64]
  | 32 => [24, 77, 78, 79, 80, 93, 94, 95, 96]
  | _ => []

/-- Explicit neighbor list (by vertex index `0..96`) of each vertex in `HStar`. -/
def hstarNbrList (v : Fin 97) : List ℕ :=
  if v.val < 33 then hstarNbrList33Fun v.val
  else hstarBranchNbrList ((v.val - 33) / 16) ((v.val - 33) % 16)

private def hstarNbrList33 (a : Fin 33) : List ℕ := hstarNbrList33Fun a.val

private lemma hstarNbrList_lt33_eq {v : Fin 97} (hv : v.val < 33) :
    hstarNbrList v = hstarNbrList33 ⟨v.val, hv⟩ := by
  simp [hstarNbrList, hv, hstarNbrList33]

private lemma hstarNbrList_ge33_eq {v : Fin 97} (hv : 33 ≤ v.val) :
    hstarNbrList v = hstarBranchNbrList ((v.val - 33) / 16) ((v.val - 33) % 16) := by
  simp [hstarNbrList, show ¬ v.val < 33 by omega]

private lemma hstarNbrList33_props (a : Fin 33) :
    (hstarNbrList33 a).Nodup ∧ (∀ k ∈ hstarNbrList33 a, k < 97) ∧
      (hstarNbrList33 a).length = if a.val < 8 ∨ (9 ≤ a.val ∧ a.val ≤ 15) then 8 else 9 := by
  fin_cases a <;> decide

private lemma hstarBranchNbrList_props (i : Fin 4) (r : Fin 16) :
    (hstarBranchNbrList i.val r.val).Nodup ∧
      (∀ k ∈ hstarBranchNbrList i.val r.val, k < 97) ∧
      (hstarBranchNbrList i.val r.val).length = 9 := by
  fin_cases i <;> fin_cases r <;> decide

private lemma hstarNbrList_nodup_lt_len (v : Fin 97) :
    (hstarNbrList v).Nodup ∧ (∀ k ∈ hstarNbrList v, k < 97) ∧
      (hstarNbrList v).length = if v.val < 8 ∨ (9 ≤ v.val ∧ v.val ≤ 15) then 8 else 9 := by
  by_cases hv : v.val < 33
  · rw [hstarNbrList_lt33_eq hv]
    exact hstarNbrList33_props ⟨v.val, hv⟩
  · have hv33 : 33 ≤ v.val := by omega
    have hv97 := v.isLt
    rw [hstarNbrList_ge33_eq hv33, ite_eq_right (by omega)]
    exact hstarBranchNbrList_props ⟨(v.val - 33) / 16, by omega⟩
      ⟨(v.val - 33) % 16, Nat.mod_lt _ (by decide)⟩

private def branchPortB (i r : ℕ) : ℕ :=
  if r == 0 || r == 1 || r == 6 || r == 7 then 27 + i
  else if r ≤ 5 then 21 + i
  else if r ≤ 11 then 25 + i / 2
  else 31 + i / 2

private lemma mem_hstarBranchNbrList_iff_lt33_aux (i : ℕ) (r : Fin 16) {v : ℕ} (hv : v < 33) :
    v ∈ hstarBranchNbrList i r.val ↔ v = branchPortB i r.val := by
  fin_cases r <;> simp [hstarBranchNbrList, branchPortB] <;> omega

private lemma mem_hstarBranchNbrList_iff_lt33 {i r v : ℕ} (hr : r < 16) (hv : v < 33) :
    v ∈ hstarBranchNbrList i r ↔ v = branchPortB i r :=
  mem_hstarBranchNbrList_iff_lt33_aux i ⟨r, hr⟩ hv

private lemma hstarNbrList33_lt21_lt33 (a : Fin 21) :
    ∀ k ∈ hstarNbrList33 ⟨a.val, by omega⟩, k < 33 := by
  fin_cases a <;> decide

private lemma hstarAdjBool_lt33_eq (a : Fin 33) (v : Fin 97) :
    hstarAdjBool ⟨a.val, by omega⟩ v = true ↔ v.val ∈ hstarNbrList33 a := by
  revert v
  fin_cases a <;> decide

private lemma branchAdjBool_ge33 {k : Fin 4} {a b : ℕ} (ha : 33 ≤ a) :
    branchAdjBool k a b = true ↔
      hstarPortOffset k ≤ a ∧ b < hstarPortOffset k + 16 ∧
        (let x := a - hstarPortOffset k; let y := b - hstarPortOffset k
         (y < 4) ∨ (4 ≤ x ∧ y < 8) ∨ (x < 4 ∧ y = x + 4) ∨
         ((x = 0 ∨ x = 1 ∨ x = 6 ∨ x = 7) ∧ (8 ≤ y ∧ y < 12)) ∨
         ((2 ≤ x ∧ x ≤ 5) ∧ (12 ≤ y ∧ y < 16)) ∨
         ((8 ≤ x ∧ x < 12) ∧ (12 ≤ y ∧ y < 16))) := by
  have hk := k.isLt
  have hb0 : a ≠ b0NB k := by dsimp [b0NB]; omega
  have hb1 : a ≠ b0PA k := by dsimp [b0PA]; omega
  have hb2 : a ≠ b1NA k := by dsimp [b1NA]; omega
  have hb3 : a ≠ b1PB k := by dsimp [b1PB]; omega
  simp only [branchAdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    hb0, hb1, hb2, hb3, false_and, or_self, false_or]
  split_ifs with hwin
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]
    exact ⟨fun h ↦ ⟨hwin.1, hwin.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  · simp only [false_iff, not_and]
    intro h1 h2 _; exact hwin ⟨h1, h2⟩

private lemma mem_hstarBranchNbrList_iff_zero (i : ℕ) (r s : Fin 16) :
    33 + 16 * i + s.val ∈ hstarBranchNbrList i r.val ↔
      33 + s.val ∈ hstarBranchNbrList 0 r.val := by
  have hslt := s.isLt
  fin_cases r <;>
    · simp only [hstarBranchNbrList, List.mem_cons, List.not_mem_nil, or_false]
      omega

private lemma branchInner_iff_zero (r s : Fin 16) :
    (let x := min r.val s.val; let y := max r.val s.val
     r ≠ s ∧
       ((y < 4) ∨ (4 ≤ x ∧ y < 8) ∨ (x < 4 ∧ y = x + 4) ∨
        ((x = 0 ∨ x = 1 ∨ x = 6 ∨ x = 7) ∧ (8 ≤ y ∧ y < 12)) ∨
        ((2 ≤ x ∧ x ≤ 5) ∧ (12 ≤ y ∧ y < 16)) ∨
        ((8 ≤ x ∧ x < 12) ∧ (12 ≤ y ∧ y < 16)))) ↔
      33 + s.val ∈ hstarBranchNbrList 0 r.val := by
  revert s
  fin_cases r <;> decide

private lemma hstarAdjBool_ge33_ge33 {u v : Fin 97} (hu : 33 ≤ u.val) (hv : 33 ≤ v.val) :
    hstarAdjBool u v = true ↔
      u ≠ v ∧
        (branchAdjBool 0 (min u.val v.val) (max u.val v.val) = true ∨
         branchAdjBool 1 (min u.val v.val) (max u.val v.val) = true ∨
         branchAdjBool 2 (min u.val v.val) (max u.val v.val) = true ∨
         branchAdjBool 3 (min u.val v.val) (max u.val v.val) = true) := by
  have ha33 : 33 ≤ min u.val v.val := le_min hu hv
  have hb33 : 33 ≤ max u.val v.val := le_trans hu (le_max_left _ _)
  have hb9 : ¬ max u.val v.val < 9 := by omega
  have hb16 : ¬ max u.val v.val ≤ 16 := by omega
  have hb20 : ¬ max u.val v.val ≤ 20 := by omega
  have h0 : decide (max u.val v.val < 9) = false := decide_eq_false hb9
  have h1 : (min u.val v.val == 8 && max u.val v.val == 9) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 8)]
  have h2 : (9 ≤ min u.val v.val && max u.val v.val ≤ 16) = false := by
    rw [decide_eq_false hb16, Bool.and_false]
  have h3 : (min u.val v.val == 16 &&
      (max u.val v.val == 17 || max u.val v.val == 18)) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 16)]
  have h4 : ((10 ≤ min u.val v.val && min u.val v.val ≤ 12) &&
      max u.val v.val == 19) = false := by
    simp [beq_false_of_ne (by omega : max u.val v.val ≠ 19)]
  have h5 : ((13 ≤ min u.val v.val && min u.val v.val ≤ 15) &&
      max u.val v.val == 20) = false := by
    simp [beq_false_of_ne (by omega : max u.val v.val ≠ 20)]
  have h6 : (17 ≤ min u.val v.val && max u.val v.val ≤ 20) = false := by
    rw [decide_eq_false hb20, Bool.and_false]
  have h7 : (min u.val v.val == 17 &&
      (21 ≤ max u.val v.val && max u.val v.val ≤ 25)) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 17)]
  have h8 : (min u.val v.val == 19 &&
      (21 ≤ max u.val v.val && max u.val v.val ≤ 23)) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 19)]
  have h9 : (min u.val v.val == 18 &&
      (27 ≤ max u.val v.val && max u.val v.val ≤ 31)) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 18)]
  have h10 : (min u.val v.val == 20 &&
      (27 ≤ max u.val v.val && max u.val v.val ≤ 29)) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 20)]
  have h11 : (min u.val v.val == 21 &&
      (max u.val v.val == 27 || max u.val v.val == 28 || max u.val v.val == 30)) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 21)]
  have h12 : (min u.val v.val == 22 &&
      (max u.val v.val == 27 || max u.val v.val == 29 || max u.val v.val == 30)) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 22)]
  have h13 : (min u.val v.val == 23 &&
      (max u.val v.val == 28 || max u.val v.val == 29 || max u.val v.val == 30)) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 23)]
  have h14 : (min u.val v.val == 24 &&
      (max u.val v.val == 28 || max u.val v.val == 29 ||
       max u.val v.val == 30 || max u.val v.val == 32)) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 24)]
  have h15 : (min u.val v.val == 26 && max u.val v.val == 27) = false := by
    simp [beq_false_of_ne (by omega : min u.val v.val ≠ 26)]
  have hsimp : hstarAdjBool u v =
      ((u != v) &&
        (branchAdjBool 0 (min u.val v.val) (max u.val v.val) ||
         branchAdjBool 1 (min u.val v.val) (max u.val v.val) ||
         branchAdjBool 2 (min u.val v.val) (max u.val v.val) ||
         branchAdjBool 3 (min u.val v.val) (max u.val v.val))) := by
    simp only [hstarAdjBool, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      Bool.false_or]
  rw [hsimp, Bool.and_eq_true, bne_iff_ne]
  simp only [Bool.or_eq_true, or_assoc]

private lemma branchAdjBool_eq_iff (k : Fin 4) {u v : Fin 97}
    (hu : 33 ≤ u.val) (hv : 33 ≤ v.val) :
    branchAdjBool k (min u.val v.val) (max u.val v.val) = true ↔
      (u.val - 33) / 16 = k.val ∧ (v.val - 33) / 16 = k.val ∧
        (let x := min ((u.val - 33) % 16) ((v.val - 33) % 16)
         let y := max ((u.val - 33) % 16) ((v.val - 33) % 16)
         (y < 4) ∨ (4 ≤ x ∧ y < 8) ∨ (x < 4 ∧ y = x + 4) ∨
         ((x = 0 ∨ x = 1 ∨ x = 6 ∨ x = 7) ∧ (8 ≤ y ∧ y < 12)) ∨
         ((2 ≤ x ∧ x ≤ 5) ∧ (12 ≤ y ∧ y < 16)) ∨
         ((8 ≤ x ∧ x < 12) ∧ (12 ≤ y ∧ y < 16))) := by
  have hk : hstarPortOffset k = 33 + 16 * k.val := rfl
  rw [branchAdjBool_ge33 (le_min hu hv), hk]
  have hult := u.isLt
  have hvlt := v.isLt
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hi : (u.val - 33) / 16 = k.val := by omega
    have hj : (v.val - 33) / 16 = k.val := by omega
    have hmin : min u.val v.val - (33 + 16 * k.val) =
        min ((u.val - 33) % 16) ((v.val - 33) % 16) := by omega
    have hmax : max u.val v.val - (33 + 16 * k.val) =
        max ((u.val - 33) % 16) ((v.val - 33) % 16) := by omega
    rw [hmin, hmax] at h3
    exact ⟨hi, hj, h3⟩
  · rintro ⟨hi, hj, h3⟩
    have hmin : min u.val v.val - (33 + 16 * k.val) =
        min ((u.val - 33) % 16) ((v.val - 33) % 16) := by omega
    have hmax : max u.val v.val - (33 + 16 * k.val) =
        max ((u.val - 33) % 16) ((v.val - 33) % 16) := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [hmin, hmax]
    exact h3

private lemma hstarAdj_ge33_ge33 {u v : Fin 97} (hu : 33 ≤ u.val) (hv : 33 ≤ v.val) :
    HStar.Adj u v ↔ v.val ∈ hstarNbrList u := by
  rw [hstarNbrList_ge33_eq hu, hstar_adj_def, hstarAdjBool_ge33_ge33 hu hv]
  have hult := u.isLt
  have hvlt := v.isLt
  set i := (u.val - 33) / 16
  set r := (u.val - 33) % 16
  set j := (v.val - 33) / 16
  set s := (v.val - 33) % 16
  have hi : i < 4 := by dsimp [i]; omega
  have hj : j < 4 := by dsimp [j]; omega
  have hr : r < 16 := Nat.mod_lt _ (by decide)
  have hs : s < 16 := Nat.mod_lt _ (by decide)
  have hu_eq : u.val = 33 + 16 * i + r := by dsimp [i, r]; omega
  have hv_eq : v.val = 33 + 16 * j + s := by dsimp [j, s]; omega
  simp only [branchAdjBool_eq_iff 0 hu hv, branchAdjBool_eq_iff 1 hu hv,
    branchAdjBool_eq_iff 2 hu hv, branchAdjBool_eq_iff 3 hu hv]
  by_cases hij : i = j
  · have hbr := (branchInner_iff_zero ⟨r, hr⟩ ⟨s, hs⟩).trans
      (mem_hstarBranchNbrList_iff_zero i ⟨r, hr⟩ ⟨s, hs⟩).symm
    dsimp only at hbr
    let P :=
      let x := min ((u.val - 33) % 16) ((v.val - 33) % 16)
      let y := max ((u.val - 33) % 16) ((v.val - 33) % 16)
      (y < 4) ∨ (4 ≤ x ∧ y < 8) ∨ (x < 4 ∧ y = x + 4) ∨
      ((x = 0 ∨ x = 1 ∨ x = 6 ∨ x = 7) ∧ (8 ≤ y ∧ y < 12)) ∨
      ((2 ≤ x ∧ x ≤ 5) ∧ (12 ≤ y ∧ y < 16)) ∨
      ((8 ≤ x ∧ x < 12) ∧ (12 ≤ y ∧ y < 16))
    have hcond_eq :
        ((i = (0 : Fin 4).val ∧ j = (0 : Fin 4).val ∧ P) ∨
         (i = (1 : Fin 4).val ∧ j = (1 : Fin 4).val ∧ P) ∨
         (i = (2 : Fin 4).val ∧ j = (2 : Fin 4).val ∧ P) ∨
         (i = (3 : Fin 4).val ∧ j = (3 : Fin 4).val ∧ P)) ↔ P := by
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h
      · intro h
        have hii : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hii with h0 | h0 | h0 | h0
        · exact Or.inl ⟨h0, by change i = j at hij; omega, h⟩
        · exact Or.inr (Or.inl ⟨h0, by change i = j at hij; omega, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h0, by change i = j at hij; omega, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h0, by change i = j at hij; omega, h⟩))
    have hne_iff : u ≠ v ↔ (⟨r, hr⟩ : Fin 16) ≠ ⟨s, hs⟩ := by
      rw [ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff]; dsimp only; omega
    change u ≠ v ∧
      ((i = (0 : Fin 4).val ∧ j = (0 : Fin 4).val ∧ P) ∨
       (i = (1 : Fin 4).val ∧ j = (1 : Fin 4).val ∧ P) ∨
       (i = (2 : Fin 4).val ∧ j = (2 : Fin 4).val ∧ P) ∨
       (i = (3 : Fin 4).val ∧ j = (3 : Fin 4).val ∧ P)) ↔ _
    rw [hcond_eq, show P ↔
      (let x := min r s; let y := max r s
       (y < 4) ∨ (4 ≤ x ∧ y < 8) ∨ (x < 4 ∧ y = x + 4) ∨
       ((x = 0 ∨ x = 1 ∨ x = 6 ∨ x = 7) ∧ (8 ≤ y ∧ y < 12)) ∨
       ((2 ≤ x ∧ x ≤ 5) ∧ (12 ≤ y ∧ y < 16)) ∨
       ((8 ≤ x ∧ x < 12) ∧ (12 ≤ y ∧ y < 16))) from Iff.rfl, hv_eq, ← hij]
    constructor
    · rintro ⟨hne, hc⟩; exact hbr.mp ⟨hne_iff.mp hne, hc⟩
    · intro hvmem; have ⟨hne, hc⟩ := hbr.mpr hvmem; exact ⟨hne_iff.mpr hne, hc⟩
  · constructor
    · rintro ⟨_, (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)⟩ <;>
        exact absurd (h1.trans h2.symm) hij
    · intro hmem
      have aux : ∀ r0 : Fin 16, v.val ∈ hstarBranchNbrList i r0.val → False := by
        intro r0 hr0
        fin_cases r0 <;> simp [hstarBranchNbrList] at hr0 <;> omega
      exact absurd hmem (aux ⟨r, hr⟩)

private lemma mem_hstarNbrList33_lt21_ge33 (a : Fin 21) (k : ℕ)
    (hk : k ∈ hstarNbrList33 ⟨a.val, by omega⟩) : k < 33 :=
  hstarNbrList33_lt21_lt33 a k hk

private lemma mem_hstarNbrList33_21_33_ge33 (v12 : Fin 12) (i r : ℕ)
    (hi : i < 4) (hr : r < 16) :
    33 + 16 * i + r ∈ hstarNbrList33 ⟨v12.val + 21, by omega⟩ ↔
      v12.val + 21 = branchPortB i r := by
  have hi_eq : (⟨i, hi⟩ : Fin 4).val = i := rfl
  have hr_eq : (⟨r, hr⟩ : Fin 16).val = r := rfl
  rw [← hi_eq, ← hr_eq]
  generalize (⟨i, hi⟩ : Fin 4) = i'
  generalize (⟨r, hr⟩ : Fin 16) = r'
  revert r'
  fin_cases v12 <;> fin_cases i' <;> decide

/-- Exact neighbor-list characterization of adjacency in `HStar`. -/
theorem hstarAdj_iff_mem (u v : Fin 97) : HStar.Adj u v ↔ v.val ∈ hstarNbrList u := by
  by_cases hu : u.val < 33
  · rw [hstar_adj_def, hstarNbrList_lt33_eq hu]
    exact hstarAdjBool_lt33_eq ⟨u.val, hu⟩ v
  · by_cases hv : v.val < 33
    · rw [HStar.adj_comm, hstar_adj_def, hstarNbrList_ge33_eq (by omega)]
      have hult := u.isLt
      set i := (u.val - 33) / 16
      set r := (u.val - 33) % 16
      have hi : i < 4 := by dsimp [i]; omega
      have hr : r < 16 := Nat.mod_lt _ (by decide)
      have hu_eq : u.val = 33 + 16 * i + r := by dsimp [i, r]; omega
      rw [hstarAdjBool_lt33_eq ⟨v.val, hv⟩ u, mem_hstarBranchNbrList_iff_lt33 hr hv]
      by_cases hv21 : v.val < 21
      · have hlt33 := mem_hstarNbrList33_lt21_ge33 ⟨v.val, hv21⟩ u.val
        have hge21 : 21 ≤ branchPortB i r := by dsimp [branchPortB]; split_ifs <;> omega
        exact ⟨fun h ↦ absurd (hlt33 h) (by omega), fun h ↦ absurd h (by omega)⟩
      · have hvf : (⟨v.val, hv⟩ : Fin 33) = ⟨(⟨v.val - 21, by omega⟩ : Fin 12).val + 21,
            by omega⟩ := Fin.ext (by simp; omega)
        have heq : (⟨v.val - 21, by omega⟩ : Fin 12).val + 21 = v.val := by simp; omega
        have hmem := mem_hstarNbrList33_21_33_ge33 ⟨v.val - 21, by omega⟩ i r hi hr
        rw [← hu_eq, ← hvf, heq] at hmem
        exact hmem
    · exact hstarAdj_ge33_ge33 (by omega) (by omega)

private lemma hstar_adj_le8_aux (a : Fin 9) (b : Fin 97) :
    HStar.Adj ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩ b ↔
      (b.val ≤ 8 ∧ a.val ≠ b.val) ∨ (a.val = 8 ∧ b.val = 9) := by
  rw [hstarAdj_iff_mem, hstarNbrList_lt33_eq (Nat.lt_trans a.isLt (by decide))]
  revert b; fin_cases a <;> decide

/-- Adjacency characterization for vertices in `D = {0..8}` of `HStar`. -/
theorem hstar_adj_le8_iff {u v : Fin 97} (hu : u.val ≤ 8) :
    HStar.Adj u v ↔ (v.val ≤ 8 ∧ u ≠ v) ∨ (u.val = 8 ∧ v.val = 9) := by
  have hu_eq : u = ⟨(⟨u.val, by omega⟩ : Fin 9).val,
      Nat.lt_trans (⟨u.val, by omega⟩ : Fin 9).isLt (by decide)⟩ := Fin.ext rfl
  simpa only [Fin.ext_iff, ne_eq] using hu_eq ▸ hstar_adj_le8_aux ⟨u.val, by omega⟩ v

/-- Adjacency characterization for `9` in `HStar`. -/
theorem hstar_adj_nine_iff {v : Fin 97} :
    HStar.Adj 9 v ↔ v.val = 8 ∨ (10 ≤ v.val ∧ v.val ≤ 16) := by
  rw [hstarAdj_iff_mem, hstarNbrList_lt33_eq (by decide)]
  change v.val ∈ [8, 10, 11, 12, 13, 14, 15, 16] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Adjacency characterization for vertices `10..15` in `HStar`. -/
theorem hstar_adj_ten_fifteen_iff {u v : Fin 97} (h10 : 10 ≤ u.val) (h15 : u.val ≤ 15) :
    HStar.Adj u v ↔
      (9 ≤ v.val ∧ v.val ≤ 16 ∧ u ≠ v) ∨
        (u.val ≤ 12 ∧ v.val = 19) ∨ (13 ≤ u.val ∧ v.val = 20) := by
  have aux : ∀ a : Fin 6, ∀ b : Fin 97,
      HStar.Adj ⟨a.val + 10, by have := a.isLt; omega⟩ b ↔
        (9 ≤ b.val ∧ b.val ≤ 16 ∧ a.val + 10 ≠ b.val) ∨
          (a.val + 10 ≤ 12 ∧ b.val = 19) ∨ (13 ≤ a.val + 10 ∧ b.val = 20) := by
    intro a b
    rw [hstarAdj_iff_mem, hstarNbrList_lt33_eq (by have := a.isLt; dsimp only; omega)]
    fin_cases a <;>
      · simp only [hstarNbrList33, hstarNbrList33Fun, List.mem_cons, List.not_mem_nil, or_false]
        omega
  have hu_eq : u = ⟨(⟨u.val - 10, by omega⟩ : Fin 6).val + 10, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hres := aux ⟨u.val - 10, by omega⟩ v
  rw [← hu_eq] at hres
  simpa only [Fin.ext_iff, ne_eq, show (⟨u.val - 10, by omega⟩ : Fin 6).val + 10 = u.val by
    dsimp only; omega] using hres

/-- Adjacency characterization for `16` in `HStar`. -/
theorem hstar_adj_16_iff {v : Fin 97} :
    HStar.Adj 16 v ↔ (9 ≤ v.val ∧ v.val ≤ 15) ∨ v.val = 17 ∨ v.val = 18 := by
  rw [hstarAdj_iff_mem, hstarNbrList_lt33_eq (by decide)]
  change v.val ∈ [9, 10, 11, 12, 13, 14, 15, 17, 18] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Every two distinct vertices in `{17, 18, 19, 20}` are adjacent in `HStar`. -/
theorem hstar_adj_17_20 {u v : Fin 97} (hu1 : 17 ≤ u.val) (hu2 : u.val ≤ 20)
    (hv1 : 17 ≤ v.val) (hv2 : v.val ≤ 20) (hne : u ≠ v) : HStar.Adj u v := by
  have aux : ∀ a : Fin 4, ∀ b : Fin 97, 17 ≤ b.val → b.val ≤ 20 → a.val + 17 ≠ b.val →
      HStar.Adj ⟨a.val + 17, by have := a.isLt; omega⟩ b := by
    intro a b hb1 hb2 hne'
    rw [hstarAdj_iff_mem, hstarNbrList_lt33_eq (by have := a.isLt; dsimp only; omega)]
    fin_cases a <;>
      · simp only [hstarNbrList33, hstarNbrList33Fun, List.mem_cons, List.not_mem_nil, or_false]
        dsimp only at hne' ⊢; omega
  have hu_eq : u = ⟨(⟨u.val - 17, by omega⟩ : Fin 4).val + 17, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hu_eq]
  exact aux ⟨u.val - 17, by omega⟩ v hv1 hv2
    (by dsimp only; have := Fin.val_injective.ne hne; omega)

private lemma port_div_mod (i : Fin 4) {m : ℕ} (hm : m < 16) :
    (hstarPortOffset i + m - 33) / 16 = i.val ∧ (hstarPortOffset i + m - 33) % 16 = m := by
  dsimp [hstarPortOffset]; exact ⟨by omega, by omega⟩

/-- Port matching edges `(o_i + t, o_i + t + 4)` (`t < 4`) exist in `HStar`. -/
theorem hstar_adj_port_match (i t : Fin 4) :
    HStar.Adj ⟨hstarPortOffset i + t.val, by dsimp [hstarPortOffset]; omega⟩
      ⟨hstarPortOffset i + t.val + 4, by dsimp [hstarPortOffset]; omega⟩ := by
  rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq (by dsimp [hstarPortOffset]; omega),
    (port_div_mod i (by have := t.isLt; omega)).1, (port_div_mod i (by have := t.isLt; omega)).2]
  fin_cases t <;> simp [hstarBranchNbrList, hstarPortOffset]

/-- Branch twin pairs `(o_i + 2*q, o_i + 2*q + 1)` (`q < 4`) are adjacent in `HStar`. -/
theorem hstar_adj_port_twin (i q : Fin 4) :
    HStar.Adj ⟨hstarPortOffset i + 2 * q.val, by dsimp [hstarPortOffset]; omega⟩
      ⟨hstarPortOffset i + 2 * q.val + 1, by dsimp [hstarPortOffset]; omega⟩ := by
  rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq (by dsimp [hstarPortOffset]; omega),
    (port_div_mod i (by have := q.isLt; omega)).1, (port_div_mod i (by have := q.isLt; omega)).2]
  fin_cases q <;> simp [hstarBranchNbrList, hstarPortOffset]

/-- `o_i + 2*q` is not adjacent in `HStar` to `o_i + (2*q + 5) % 8` (its twin's match). -/
theorem hstar_not_adj_twin_match_left (i q : Fin 4) :
    ¬ HStar.Adj ⟨hstarPortOffset i + 2 * q.val, by dsimp [hstarPortOffset]; omega⟩
      ⟨hstarPortOffset i + (2 * q.val + 5) % 8, by dsimp [hstarPortOffset]; omega⟩ := by
  rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq (by dsimp [hstarPortOffset]; omega),
    (port_div_mod i (by have := q.isLt; omega)).1, (port_div_mod i (by have := q.isLt; omega)).2]
  fin_cases q <;> simp [hstarBranchNbrList, hstarPortOffset] <;> omega

/-- `o_i + 2*q + 1` is not adjacent in `HStar` to `o_i + (2*q + 4) % 8` (its twin's match). -/
theorem hstar_not_adj_twin_match_right (i q : Fin 4) :
    ¬ HStar.Adj ⟨hstarPortOffset i + 2 * q.val + 1, by dsimp [hstarPortOffset]; omega⟩
      ⟨hstarPortOffset i + (2 * q.val + 4) % 8, by dsimp [hstarPortOffset]; omega⟩ := by
  rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq (by dsimp [hstarPortOffset]; omega)]
  dsimp only
  rw [add_assoc (hstarPortOffset i),
    (port_div_mod i (by have := q.isLt; omega)).1,
    (port_div_mod i (by have := q.isLt; omega)).2]
  fin_cases q <;> simp [hstarBranchNbrList, hstarPortOffset] <;> omega

end HStarDef

/-! ### 2. Degrees, Edge Count, Average Degree, Colorings, and Non-Criticality -/

section HStarProperties

/-- Every vertex of `HStar` has degree `8` (the `15` low vertices in `D \ {8}` and `A \ {16}`)
or degree `9` (the remaining `82` high vertices). -/
theorem hstar_degree_eq (v : Fin 97) :
    HStar.degree v = if v.val < 8 ∨ (9 ≤ v.val ∧ v.val ≤ 15) then 8 else 9 := by
  obtain ⟨hnodup, hlt, hlen⟩ := hstarNbrList_nodup_lt_len v
  rw [← hlen, ← List.toFinset_card_of_nodup hnodup]
  change #(HStar.neighborFinset v) = #(hstarNbrList v).toFinset
  refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_)
    (fun w₁ _ w₂ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset, hstarAdj_iff_mem] at hw
    exact List.mem_toFinset.mpr hw
  · rw [List.mem_toFinset] at hk
    refine ⟨⟨k, hlt k hk⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, hstarAdj_iff_mem]
    exact hk

/-- The maximum degree of `HStar` is `9`. -/
theorem hstar_maxDegree : HStar.maxDegree = 9 := by
  apply le_antisymm
  · refine HStar.maxDegree_le_of_forall_degree_le 9 fun v ↦ ?_
    rw [hstar_degree_eq]
    split_ifs <;> omega
  · have hd8 : HStar.degree 8 = 9 := by rw [hstar_degree_eq]; simp
    exact hd8 ▸ HStar.degree_le_maxDegree 8

/-- `HStar` has `429` edges (`(15 * 8 + 82 * 9) / 2 = 429`). -/
theorem hstar_card_edgeFinset : #HStar.edgeFinset = 429 := by
  have hsum := HStar.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 97, HStar.degree v = 858 := by
    rw [Finset.sum_congr rfl fun v _ ↦ hstar_degree_eq v]
    decide
  omega

/-- The average degree of `HStar` is `858 / 97` (`≈ 8.84536 > 8.75`). -/
theorem hstar_averageDegree : HStar.averageDegree = 858 / 97 := by
  rw [SimpleGraph.averageDegree_def, hstar_card_edgeFinset]
  norm_num

/-- The average degree of `HStar` exceeds the Kostochka–Yancey bound `8.75 = 35 / 4`. -/
theorem hstar_averageDegree_gt : (35 : ℝ) / 4 < HStar.averageDegree := by
  rw [hstar_averageDegree]
  norm_num

/-- Valid `8`-coloring of `HStar - 8`. -/
@[expose] def hstarColor8 (v : Fin 97) : Fin 8 :=
  if h8 : v.val < 8 then ⟨v.val, h8⟩
  else if v.val == 8 then 0
  else if v.val == 9 then 5
  else if v.val == 10 then 1
  else if v.val == 11 then 2
  else if v.val == 12 then 3
  else if v.val == 13 then 4
  else if v.val == 14 then 6
  else if v.val == 15 then 7
  else if v.val == 16 then 0
  else if v.val == 17 then 2
  else if v.val == 18 then 3
  else if v.val == 19 then 4
  else if v.val == 20 then 5
  else if v.val ≤ 26 then 0
  else if v.val ≤ 32 then 1
  else
    let r := (v.val - 33) % 16
    if r == 0 || r == 5 then 2
    else if r == 1 || r == 4 then 3
    else if r == 2 || r == 7 then 4
    else if r == 3 || r == 6 then 5
    else if r < 12 then 6
    else 7

/-- Valid `9`-coloring of `HStar` extending `hstarColor8` by assigning color `8` to `8`. -/
@[expose] def hstarColor9 (v : Fin 97) : Fin 9 :=
  if v.val == 8 then 8 else (hstarColor8 v).castSucc

/-- Involutive color permutation on `Fin 9` swapping `2 ↔ 3` and `4 ↔ 5`. -/
@[expose] def swap2345 (c : Fin 9) : Fin 9 :=
  if c == 2 then 3
  else if c == 3 then 2
  else if c == 4 then 5
  else if c == 5 then 4
  else c

/-- `swap2345` is an involution on `Fin 9`. -/
theorem swap2345_involutive : Function.Involutive swap2345 := by
  intro c; fin_cases c <;> decide

/-- `swap2345` is injective on `Fin 9`. -/
theorem swap2345_injective : Function.Injective swap2345 :=
  swap2345_involutive.injective

private lemma hstarColor8_ge33_eq {v : Fin 97} (hv : 33 ≤ v.val) :
    hstarColor8 v =
      let r := (v.val - 33) % 16
      if r == 0 || r == 5 then 2
      else if r == 1 || r == 4 then 3
      else if r == 2 || r == 7 then 4
      else if r == 3 || r == 6 then 5
      else if r < 12 then 6
      else 7 := by
  have hnot : ∀ k ≤ 32, (v.val == k) = false := fun k hk ↦ beq_false_of_ne (by omega)
  simp only [hstarColor8, show ¬ v.val < 8 by omega, show ¬ v.val ≤ 26 by omega,
    show ¬ v.val ≤ 32 by omega, hnot 8 (by decide), hnot 9 (by decide), hnot 10 (by decide),
    hnot 11 (by decide), hnot 12 (by decide), hnot 13 (by decide), hnot 14 (by decide),
    hnot 15 (by decide), hnot 16 (by decide), hnot 17 (by decide), hnot 18 (by decide),
    hnot 19 (by decide), hnot 20 (by decide), Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]

private lemma hstarColor8_b0_aux (bf : Fin 6) : hstarColor8 ⟨bf.val + 21, by omega⟩ = 0 := by
  fin_cases bf <;> decide

private lemma hstarColor8_b0 {b : Fin 97} (hb1 : 21 ≤ b.val) (hb2 : b.val ≤ 26) :
    hstarColor8 b = 0 := by
  have hb_eq : b = ⟨(b.val - 21) + 21, by omega⟩ := Fin.ext (by simp; omega)
  rw [hb_eq]
  exact hstarColor8_b0_aux ⟨b.val - 21, by omega⟩

private lemma hstarColor8_b1_aux (bf : Fin 6) : hstarColor8 ⟨bf.val + 27, by omega⟩ = 1 := by
  fin_cases bf <;> decide

private lemma hstarColor8_b1 {b : Fin 97} (hb1 : 27 ≤ b.val) (hb2 : b.val ≤ 32) :
    hstarColor8 b = 1 := by
  have hb_eq : b = ⟨(b.val - 27) + 27, by omega⟩ := Fin.ext (by simp; omega)
  rw [hb_eq]
  exact hstarColor8_b1_aux ⟨b.val - 27, by omega⟩

private def branchColor8 (r : ℕ) : Fin 8 :=
  if r == 0 || r == 5 then 2
  else if r == 1 || r == 4 then 3
  else if r == 2 || r == 7 then 4
  else if r == 3 || r == 6 then 5
  else if r < 12 then 6
  else 7

private lemma hstarColor8_ge2_of_ge33 {v : Fin 97} (hv : 33 ≤ v.val) :
    2 ≤ (hstarColor8 v).val := by
  rw [hstarColor8_ge33_eq hv]
  dsimp only
  split_ifs <;> decide

private lemma hstarColor8_valid_lt33 :
    ∀ u v : Fin 33, u.val ≠ 8 → v.val ≠ 8 →
      hstarAdjBool ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = true →
      hstarColor8 ⟨u.val, by omega⟩ ≠ hstarColor8 ⟨v.val, by omega⟩ := by
  intro u
  fin_cases u <;> decide

private lemma hstarColor8_valid_ge33_branch (i : Fin 4) :
    (List.range 16).all (fun r ↦
      (hstarBranchNbrList i.val r).all (fun k ↦
        !decide (33 ≤ k) || branchColor8 r != branchColor8 ((k - 33) % 16))) = true := by
  fin_cases i <;> decide

private lemma hstarColor8_lt33_ge33_ne {u v : Fin 97}
    (hu33 : u.val < 33) (hv33 : 33 ≤ v.val) (hadj : HStar.Adj u v) :
    hstarColor8 u ≠ hstarColor8 v := by
  rw [hstarAdj_iff_mem, hstarNbrList_lt33_eq hu33] at hadj
  have hu21 : 21 ≤ u.val := by
    by_contra hlt
    exact absurd (hstarNbrList33_lt21_lt33 ⟨u.val, by omega⟩ v.val hadj) (by omega)
  have hu_lt2 : (hstarColor8 u).val < 2 := by
    by_cases hu26 : u.val ≤ 26
    · rw [hstarColor8_b0 hu21 hu26]; decide
    · rw [hstarColor8_b1 (by omega) (by omega)]; decide
  have hv_ge2 := hstarColor8_ge2_of_ge33 hv33
  intro h
  have := congrArg Fin.val h
  omega

/-- `hstarColor8` properly `8`-colors `HStar - 8`. -/
theorem hstarColor8_valid {u v : Fin 97} (hu : u ≠ 8) (hv : v ≠ 8) (hadj : HStar.Adj u v) :
    hstarColor8 u ≠ hstarColor8 v := by
  by_cases hu33 : u.val < 33
  · by_cases hv33 : v.val < 33
    · have hu8 : u.val ≠ 8 := fun h ↦ hu (Fin.ext h)
      have hv8 : v.val ≠ 8 := fun h ↦ hv (Fin.ext h)
      exact hstarColor8_valid_lt33 ⟨u.val, hu33⟩ ⟨v.val, hv33⟩ hu8 hv8
        ((hstar_adj_def ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).mp hadj)
    · exact hstarColor8_lt33_ge33_ne hu33 (by omega) hadj
  · by_cases hv33 : v.val < 33
    · exact Ne.symm (hstarColor8_lt33_ge33_ne hv33 (by omega) hadj.symm)
    · have hu33' : 33 ≤ u.val := by omega
      have hv33' : 33 ≤ v.val := by omega
      have hult := u.isLt
      rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq hu33'] at hadj
      set i := (u.val - 33) / 16
      set r := (u.val - 33) % 16
      have hi : i < 4 := by dsimp [i]; omega
      have hr : r < 16 := Nat.mod_lt _ (by decide)
      have hbr := hstarColor8_valid_ge33_branch ⟨i, hi⟩
      rw [List.all_eq_true] at hbr
      have hr_mem := hbr r (List.mem_range.mpr hr)
      rw [List.all_eq_true] at hr_mem
      have hk := hr_mem v.val hadj
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le, bne_iff_ne,
        ne_eq] at hk
      rcases hk with hbad | hne
      · omega
      · rw [hstarColor8_ge33_eq hu33', hstarColor8_ge33_eq hv33']
        exact hne

/-- `hstarColor9` properly `9`-colors `HStar`. -/
theorem hstarColor9_valid {u v : Fin 97} (hadj : HStar.Adj u v) :
    hstarColor9 u ≠ hstarColor9 v := by
  by_cases hu : u = 8
  · subst hu
    have hvne : v ≠ 8 := hadj.ne.symm
    have hv8 : (v.val == 8) = false := beq_false_of_ne (fun h ↦ hvne (Fin.ext h))
    have hlt := (hstarColor8 v).isLt
    simp only [hstarColor9, hv8, Bool.false_eq_true, ↓reduceIte, ne_eq, Fin.ext_iff]
    change ¬ (8 : Fin 9).val = (hstarColor8 v).castSucc.val
    simp only [Fin.val_castSucc]
    omega
  · by_cases hv : v = 8
    · subst hv
      have hu8 : (u.val == 8) = false := beq_false_of_ne (fun h ↦ hu (Fin.ext h))
      have hlt := (hstarColor8 u).isLt
      simp only [hstarColor9, hu8, Bool.false_eq_true, ↓reduceIte, ne_eq, Fin.ext_iff]
      change ¬ (hstarColor8 u).castSucc.val = (8 : Fin 9).val
      simp only [Fin.val_castSucc]
      omega
    · have hu8 : (u.val == 8) = false := beq_false_of_ne (fun h ↦ hu (Fin.ext h))
      have hv8 : (v.val == 8) = false := beq_false_of_ne (fun h ↦ hv (Fin.ext h))
      have hne := hstarColor8_valid hu hv hadj
      simp only [hstarColor9, hu8, hv8, Bool.false_eq_true, ↓reduceIte, ne_eq, Fin.ext_iff,
        Fin.val_castSucc]
      exact fun h ↦ hne (Fin.ext h)

private lemma swap2345_branchColor8_ne (m : Fin 8) :
    swap2345 (branchColor8 m.val).castSucc ≠ (branchColor8 m.val).castSucc := by
  fin_cases m <;> decide

/-- On corresponding vertices `m : Fin 8` of two glued ports, `swap2345 ∘ hstarColor9` and
`hstarColor9` always assign distinct colors. -/
theorem hstarColor9_swap2345_ne_port (i j : Fin 4) (m : Fin 8) :
    swap2345 (hstarColor9 ⟨hstarPortOffset i + m.val, by dsimp [hstarPortOffset]; omega⟩) ≠
      hstarColor9 ⟨hstarPortOffset j + m.val, by dsimp [hstarPortOffset]; omega⟩ := by
  have hi : hstarPortOffset i + m.val ≥ 33 := by dsimp [hstarPortOffset]; omega
  have hj : hstarPortOffset j + m.val ≥ 33 := by dsimp [hstarPortOffset]; omega
  have hmod_i : (hstarPortOffset i + m.val - 33) % 16 = m.val := by
    dsimp [hstarPortOffset]
    rw [show 33 + 16 * i.val + m.val - 33 = 16 * i.val + m.val by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  have hmod_j : (hstarPortOffset j + m.val - 33) % 16 = m.val := by
    dsimp [hstarPortOffset]
    rw [show 33 + 16 * j.val + m.val - 33 = 16 * j.val + m.val by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  simp only [hstarColor9, show ¬ (hstarPortOffset i + m.val == 8) = true by
    simp [hstarPortOffset]; omega, show ¬ (hstarPortOffset j + m.val == 8) = true by
    simp [hstarPortOffset]; omega, Bool.false_eq_true, ↓reduceIte]
  rw [hstarColor8_ge33_eq hi, hstarColor8_ge33_eq hj, hmod_i, hmod_j]
  exact swap2345_branchColor8_ne m

private lemma hstar_k9_adj (i j : Fin 9) :
    HStar.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ i ≠ j := by
  rw [hstarAdj_iff_mem, hstarNbrList_lt33_eq (Nat.lt_trans i.isLt (by decide))]
  fin_cases i <;> fin_cases j <;> decide

private lemma nine_le_hstar_chromaticNumber : (9 : ℕ∞) ≤ HStar.chromaticNumber := by
  let emb : (⊤ : SimpleGraph (Fin 9)) ↪g HStar :=
    { toFun := fun i ↦ ⟨i.val, by omega⟩
      inj' := fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      map_rel_iff' := fun {i j} ↦ hstar_k9_adj i j }
  have hle := SimpleGraph.chromaticNumber_mono_of_hom emb.toHom
  rwa [SimpleGraph.chromaticNumber_top] at hle

/-- The chromatic number of `HStar` is `9`. -/
theorem hstar_chromaticNumber : HStar.chromaticNumber = 9 := by
  refine le_antisymm ?_ nine_le_hstar_chromaticNumber
  exact SimpleGraph.Colorable.chromaticNumber_le
    ⟨SimpleGraph.Coloring.mk hstarColor9 (fun hadj ↦ hstarColor9_valid hadj)⟩

private lemma hstar_k8_adj (i j : Fin 8) :
    HStar.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ i ≠ j := by
  rw [hstarAdj_iff_mem, hstarNbrList_lt33_eq (Nat.lt_trans i.isLt (by decide))]
  fin_cases i <;> fin_cases j <;> decide

/-- Deleting the cut vertex `8` from `HStar` leaves a graph with chromatic number `8`. -/
theorem chromaticNumber_hstar_induce_compl_cut :
    (HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).chromaticNumber = 8 := by
  refine le_antisymm ?_ ?_
  · exact SimpleGraph.Colorable.chromaticNumber_le
      ⟨SimpleGraph.Coloring.mk (fun x ↦ hstarColor8 x.1)
        (fun {x y} hadj ↦ hstarColor8_valid x.2 y.2 hadj)⟩
  · let emb : (⊤ : SimpleGraph (Fin 8)) ↪g HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97)) :=
      { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega⟩
        inj' := fun i j h ↦ Fin.ext (by
          have hv := congrArg (fun x : ({(8 : Fin 97)}ᶜ : Set (Fin 97)) ↦ x.1.val) h
          simp only at hv; omega)
        map_rel_iff' := fun {i j} ↦ hstar_k8_adj i j }
    have hle := SimpleGraph.chromaticNumber_mono_of_hom emb.toHom
    rwa [SimpleGraph.chromaticNumber_top] at hle

/-- `HStar` is not `9`-vertex-critical because deleting vertex `17` leaves the `K₉` on `0..8`
intact, so `χ(H^* - 17) = 9`. -/
theorem not_hstar_isVertexCritical : ¬ HStar.IsVertexCritical 9 := by
  intro hcrit
  let emb : (⊤ : SimpleGraph (Fin 9)) ↪g HStar.induce ({(17 : Fin 97)}ᶜ : Set (Fin 97)) :=
    { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega⟩
      inj' := fun i j h ↦ Fin.ext (by
        have hv := congrArg (fun x : ({(17 : Fin 97)}ᶜ : Set (Fin 97)) ↦ x.1.val) h
        simp only at hv; omega)
      map_rel_iff' := fun {i j} ↦ hstar_k9_adj i j }
  have hle := SimpleGraph.chromaticNumber_mono_of_hom emb.toHom
  rw [SimpleGraph.chromaticNumber_top] at hle
  exact (hcrit.2 17).not_ge hle

end HStarProperties

/-! ### 3. High `2`-Coloring and Structural Impossibility of `F` in `HStar` -/

section HStarFreeness

/-- Canonical `2`-coloring of the high gadget+branch vertices `{17..96}` of `HStar`:
`17, 19, 27..32, r ∈ {2..5, 8..11} ↦ false` and `18, 20, 21..26, r ∈ {0, 1, 6, 7, 12..15} ↦ true`.
-/
@[expose] def hstarColor2 (v : Fin 97) : Bool :=
  if v.val == 17 || v.val == 19 then false
  else if v.val == 18 || v.val == 20 then true
  else if 21 ≤ v.val && v.val ≤ 26 then true
  else if 27 ≤ v.val && v.val ≤ 32 then false
  else if 33 ≤ v.val then
    let r := (v.val - 33) % 16
    r == 0 || r == 1 || r == 6 || r == 7 || 12 ≤ r
  else false

private lemma hstarColor2_ge33_eq {v : Fin 97} (hv : 33 ≤ v.val) :
    hstarColor2 v =
      let r := (v.val - 33) % 16
      r == 0 || r == 1 || r == 6 || r == 7 || 12 ≤ r := by
  simp only [hstarColor2]
  have h1 : ¬ (v.val == 17 || v.val == 19) = true := by simp; omega
  have h2 : ¬ (v.val == 18 || v.val == 20) = true := by simp; omega
  have h3 : ¬ (21 ≤ v.val && v.val ≤ 26) = true := by simp; omega
  have h4 : ¬ (27 ≤ v.val && v.val ≤ 32) = true := by simp; omega
  simp [h1, h2, h3, h4, hv]

/-- `hstarColor2` is invariant across matching port indices `0..7` modulo `16`. -/
theorem hstarColor2_port_eq (i j : Fin 4) (m : Fin 8) :
    hstarColor2 ⟨hstarPortOffset i + m.val, by dsimp [hstarPortOffset]; omega⟩ =
      hstarColor2 ⟨hstarPortOffset j + m.val, by dsimp [hstarPortOffset]; omega⟩ := by
  have hi : 33 ≤ hstarPortOffset i + m.val := by dsimp [hstarPortOffset]; omega
  have hj : 33 ≤ hstarPortOffset j + m.val := by dsimp [hstarPortOffset]; omega
  rw [hstarColor2_ge33_eq hi, hstarColor2_ge33_eq hj]
  have hmi : (hstarPortOffset i + m.val - 33) % 16 = m.val := by
    dsimp [hstarPortOffset]
    rw [show 33 + 16 * i.val + m.val - 33 = 16 * i.val + m.val by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  have hmj : (hstarPortOffset j + m.val - 33) % 16 = m.val := by
    dsimp [hstarPortOffset]
    rw [show 33 + 16 * j.val + m.val - 33 = 16 * j.val + m.val by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [hmi, hmj]

private def branchColor2 (r : ℕ) : Bool :=
  r == 0 || r == 1 || r == 6 || r == 7 || 12 ≤ r

private lemma hstar_high_mono_edges_lt33 :
    ∀ u v : Fin 16,
      hstarAdjBool ⟨u.val + 17, by omega⟩ ⟨v.val + 17, by omega⟩ = true →
      hstarColor2 ⟨u.val + 17, by omega⟩ = hstarColor2 ⟨v.val + 17, by omega⟩ →
      (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) ∨
      (u.val = 1 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 1) := by
  intro u
  fin_cases u <;> decide

private lemma hstar_high_mono_edges_cross_false (i : Fin 4) (r : Fin 16) :
    hstarColor2 ⟨branchPortB i.val r.val, by
      dsimp [branchPortB]; split_ifs <;> omega⟩ ≠ branchColor2 r.val := by
  revert r; fin_cases i <;> decide

private lemma hstar_high_mono_edges_branch (i : Fin 4) :
    (List.range 16).all (fun r ↦
      (hstarBranchNbrList i.val r).all (fun k ↦
        !decide (33 ≤ k) || (branchColor2 r != branchColor2 ((k - 33) % 16)) ||
        (decide (r < 8) &&
          ((r % 2 == 0 && k == 33 + 16 * i.val + r + 1) ||
           (r % 2 == 1 && k == 33 + 16 * i.val + r - 1))))) = true := by
  fin_cases i <;> decide

/-- Exact classification of all monochromatic edges of `hstarColor2` on `{17..96}`:
only `(17, 19)`, `(18, 20)`, and the branch twin pairs `{o + 2*t, o + 2*t + 1}` (`t < 4`). -/
theorem hstar_high_mono_edges {u v : Fin 97} (hu : 17 ≤ u.val) (hv : 17 ≤ v.val)
    (hadj : HStar.Adj u v) (hcol : hstarColor2 u = hstarColor2 v) :
    (u.val = 17 ∧ v.val = 19) ∨ (u.val = 19 ∧ v.val = 17) ∨
    (u.val = 18 ∧ v.val = 20) ∨ (u.val = 20 ∧ v.val = 18) ∨
    (∃ i < 4, ∃ t < 4,
      (u.val = 33 + 16 * i + 2 * t ∧ v.val = 33 + 16 * i + 2 * t + 1) ∨
      (u.val = 33 + 16 * i + 2 * t + 1 ∧ v.val = 33 + 16 * i + 2 * t)) := by
  by_cases hu33 : u.val < 33
  · by_cases hv33 : v.val < 33
    · have hu_eq : u = ⟨(u.val - 17) + 17, by omega⟩ := Fin.ext (by simp; omega)
      have hv_eq : v = ⟨(v.val - 17) + 17, by omega⟩ := Fin.ext (by simp; omega)
      have hadj' : hstarAdjBool ⟨(u.val - 17) + 17, by omega⟩
          ⟨(v.val - 17) + 17, by omega⟩ = true := by
        rw [← hu_eq, ← hv_eq]; exact (hstar_adj_def u v).mp hadj
      have hcol' : hstarColor2 ⟨(u.val - 17) + 17, by omega⟩ =
          hstarColor2 ⟨(v.val - 17) + 17, by omega⟩ := by
        rw [← hu_eq, ← hv_eq]; exact hcol
      have hres := hstar_high_mono_edges_lt33 ⟨u.val - 17, by omega⟩ ⟨v.val - 17, by omega⟩
        hadj' hcol'
      rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only at h1 h2; exact Or.inl ⟨by omega, by omega⟩
      · dsimp only at h1 h2; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · dsimp only at h1 h2; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · dsimp only at h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exfalso
      have hv33' : 33 ≤ v.val := by omega
      have hvlt := v.isLt
      have hadj' : HStar.Adj v u := hadj.symm
      rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq hv33'] at hadj'
      set i := (v.val - 33) / 16
      set r := (v.val - 33) % 16
      have hi : i < 4 := by dsimp [i]; omega
      have hr : r < 16 := Nat.mod_lt _ (by decide)
      have hport := (mem_hstarBranchNbrList_iff_lt33 hr hu33).mp hadj'
      have hu_eq : u = ⟨branchPortB i r, by dsimp [branchPortB]; split_ifs <;> omega⟩ :=
        Fin.ext hport
      rw [hu_eq, hstarColor2_ge33_eq hv33'] at hcol
      exact hstar_high_mono_edges_cross_false ⟨i, hi⟩ ⟨r, hr⟩ hcol
  · by_cases hv33 : v.val < 33
    · exfalso
      have hu33' : 33 ≤ u.val := by omega
      have hult := u.isLt
      rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq hu33'] at hadj
      set i := (u.val - 33) / 16
      set r := (u.val - 33) % 16
      have hi : i < 4 := by dsimp [i]; omega
      have hr : r < 16 := Nat.mod_lt _ (by decide)
      have hport := (mem_hstarBranchNbrList_iff_lt33 hr hv33).mp hadj
      have hv_eq : v = ⟨branchPortB i r, by dsimp [branchPortB]; split_ifs <;> omega⟩ :=
        Fin.ext hport
      rw [hv_eq, hstarColor2_ge33_eq hu33'] at hcol
      exact hstar_high_mono_edges_cross_false ⟨i, hi⟩ ⟨r, hr⟩ hcol.symm
    · have hu33' : 33 ≤ u.val := by omega
      have hv33' : 33 ≤ v.val := by omega
      have hult := u.isLt
      rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq hu33'] at hadj
      set i := (u.val - 33) / 16
      set r := (u.val - 33) % 16
      have hi : i < 4 := by dsimp [i]; omega
      have hr : r < 16 := Nat.mod_lt _ (by decide)
      have hu_eq : u.val = 33 + 16 * i + r := by dsimp [i, r]; omega
      rw [hstarColor2_ge33_eq hu33', hstarColor2_ge33_eq hv33'] at hcol
      have hbr := hstar_high_mono_edges_branch ⟨i, hi⟩
      rw [List.all_eq_true] at hbr
      have hr_mem := hbr r (List.mem_range.mpr hr)
      rw [List.all_eq_true] at hr_mem
      have hk := hr_mem v.val hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, not_le, bne_iff_ne, ne_eq, decide_eq_true_eq,
        beq_iff_eq] at hk
      rcases hk with (hbad | hne) | ⟨hr8, hpair⟩
      · omega
      · exact absurd hcol hne
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, r / 2, by omega, ?_⟩)))
        rcases hpair with ⟨hm, hveq⟩ | ⟨hm, hveq⟩
        · left; omega
        · right; omega

/-- Every high neighbor of `19` other than `17` is also a neighbor of `17`. -/
theorem hstar_17_adj_of_19_adj {w : Fin 97} (hw : 17 ≤ w.val) (hw17 : w.val ≠ 17)
    (hadj : HStar.Adj 19 w) : HStar.Adj 17 w := by
  rw [hstarAdj_iff_mem, hstarNbrList_lt33_eq (by decide)] at hadj ⊢
  change w.val ∈ [10, 11, 12, 17, 18, 20, 21, 22, 23] at hadj
  change w.val ∈ [16, 18, 19, 20, 21, 22, 23, 24, 25]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hadj ⊢
  omega

/-- Every high neighbor of `20` other than `18` is also a neighbor of `18`. -/
theorem hstar_18_adj_of_20_adj {w : Fin 97} (hw : 17 ≤ w.val) (hw18 : w.val ≠ 18)
    (hadj : HStar.Adj 20 w) : HStar.Adj 18 w := by
  rw [hstarAdj_iff_mem, hstarNbrList_lt33_eq (by decide)] at hadj ⊢
  change w.val ∈ [13, 14, 15, 17, 18, 19, 27, 28, 29] at hadj
  change w.val ∈ [16, 17, 19, 20, 27, 28, 29, 30, 31]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hadj ⊢
  omega

private lemma hstar_twin_nbr_left_aux (i : ℕ) (tf : Fin 4) (w : ℕ)
    (hw : w ∈ hstarBranchNbrList i (2 * tf.val)) :
    w = 33 + 16 * i + 2 * tf.val + 1 ∨
    w = 33 + 16 * i + (2 * tf.val + 4) % 8 ∨
    w ∈ hstarBranchNbrList i (2 * tf.val + 1) := by
  fin_cases tf <;>
    · simp only [hstarBranchNbrList, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      omega

/-- Any neighbor of a branch vertex `o + 2*t` (`i, t < 4`) in `HStar` is either its twin
`o + 2*t + 1`, its internal matching partner `o + ((2*t + 4) % 8)`, or a common neighbor with
its twin `o + 2*t + 1`. -/
theorem hstar_twin_nbr_left {i t : ℕ} (hi : i < 4) (ht : t < 4) {w : Fin 97}
    (hadj : HStar.Adj ⟨33 + 16 * i + 2 * t, by omega⟩ w) :
    w.val = 33 + 16 * i + 2 * t + 1 ∨
    w.val = 33 + 16 * i + (2 * t + 4) % 8 ∨
    HStar.Adj ⟨33 + 16 * i + 2 * t + 1, by omega⟩ w := by
  rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq (by dsimp; omega)] at hadj
  rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq (by dsimp; omega)]
  have hm1 : (33 + 16 * i + 2 * t - 33) / 16 = i := by omega
  have hm2 : (33 + 16 * i + 2 * t - 33) % 16 = 2 * t := by omega
  have hm3 : (33 + 16 * i + 2 * t + 1 - 33) / 16 = i := by omega
  have hm4 : (33 + 16 * i + 2 * t + 1 - 33) % 16 = 2 * t + 1 := by omega
  rw [hm1, hm2] at hadj
  rw [hm3, hm4]
  exact hstar_twin_nbr_left_aux i ⟨t, ht⟩ w.val hadj

private lemma hstar_twin_nbr_right_aux (i : ℕ) (tf : Fin 4) (w : ℕ)
    (hw : w ∈ hstarBranchNbrList i (2 * tf.val + 1)) :
    w = 33 + 16 * i + 2 * tf.val ∨
    w = 33 + 16 * i + (2 * tf.val + 5) % 8 ∨
    w ∈ hstarBranchNbrList i (2 * tf.val) := by
  fin_cases tf <;>
    · simp only [hstarBranchNbrList, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      omega

/-- Symmetric twin-neighborhood lemma for `o + 2*t + 1`. -/
theorem hstar_twin_nbr_right {i t : ℕ} (hi : i < 4) (ht : t < 4) {w : Fin 97}
    (hadj : HStar.Adj ⟨33 + 16 * i + 2 * t + 1, by omega⟩ w) :
    w.val = 33 + 16 * i + 2 * t ∨
    w.val = 33 + 16 * i + (2 * t + 5) % 8 ∨
    HStar.Adj ⟨33 + 16 * i + 2 * t, by omega⟩ w := by
  rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq (by dsimp; omega)] at hadj
  rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq (by dsimp; omega)]
  have hm1 : (33 + 16 * i + 2 * t + 1 - 33) / 16 = i := by omega
  have hm2 : (33 + 16 * i + 2 * t + 1 - 33) % 16 = 2 * t + 1 := by omega
  have hm3 : (33 + 16 * i + 2 * t - 33) / 16 = i := by omega
  have hm4 : (33 + 16 * i + 2 * t - 33) % 16 = 2 * t := by omega
  rw [hm1, hm2] at hadj
  rw [hm3, hm4]
  exact hstar_twin_nbr_right_aux i ⟨t, ht⟩ w.val hadj

private def pairBucket (w : ℕ) : ℕ :=
  if w = 17 ∨ w = 19 then 1
  else if w = 18 ∨ w = 20 then 2
  else if 33 ≤ w then 3 + (w - 33) / 2
  else 100 + w

private lemma pairBucket_card_le_two {a b c : Fin 97}
    (hab : pairBucket a.val = pairBucket b.val) (hac : pairBucket a.val = pairBucket c.val) :
    a = b ∨ a = c ∨ b = c := by
  dsimp [pairBucket] at hab hac
  split_ifs at hab hac <;> simp only [Fin.ext_iff] <;> omega

private def hstarAdjNat (a b : ℕ) : Bool :=
  if ha : a < 97 then
    if hb : b < 97 then hstarAdjBool ⟨a, ha⟩ ⟨b, hb⟩ else false
  else false

private lemma hstarAdjNat_of_adj {a b : Fin 97} (hab : HStar.Adj a b) :
    hstarAdjNat a.val b.val = true := by
  simp only [hstarAdjNat, a.isLt, b.isLt, ↓reduceDIte]
  exact (hstar_adj_def a b).mp hab

private lemma hstar_ge21_lt33_nbr_pairBucket (k : Fin 12) :
    let l := hstarNbrList ⟨k.val + 21, by omega⟩
    l.all (fun a ↦ l.all (fun b ↦ !(hstarAdjNat a b) || pairBucket a == pairBucket b)) = true := by
  fin_cases k <;> decide

private lemma hstar_no_triangle_in_nbr_of_ge21_lt33 {u x y z : Fin 97}
    (hu21 : 21 ≤ u.val) (hu33 : u.val < 33)
    (hux : HStar.Adj u x) (huy : HStar.Adj u y) (huz : HStar.Adj u z)
    (hxy : HStar.Adj x y) (hxz : HStar.Adj x z) (hyz : HStar.Adj y z) : False := by
  have hp : ∀ a b : Fin 97, HStar.Adj u a → HStar.Adj u b → HStar.Adj a b →
      pairBucket a.val = pairBucket b.val := by
    intro a b hua hub hab
    rw [hstarAdj_iff_mem] at hua hub
    have hu_eq : u = ⟨(u.val - 21) + 21, by omega⟩ := Fin.ext (by simp; omega)
    rw [hu_eq] at hua hub
    have hchk := hstar_ge21_lt33_nbr_pairBucket ⟨u.val - 21, by omega⟩
    rw [List.all_eq_true] at hchk
    have ha := hchk a.val hua
    rw [List.all_eq_true] at ha
    have hb := ha b.val hub
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, hstarAdjNat_of_adj hab] at hb
    rcases hb with hbad | heq
    · cases hbad
    · exact heq
  rcases pairBucket_card_le_two (hp x y hux huy hxy) (hp x z hux huz hxz) with
    rfl | rfl | rfl
  · exact hxy.ne rfl
  · exact hxz.ne rfl
  · exact hyz.ne rfl

private lemma hstar_17_20_ext_nbr_card (u : Fin 4) :
    let l := hstarNbrList ⟨u.val + 17, by omega⟩
    l.all (fun a ↦ !(a == 16 || 21 ≤ a) ||
      (l.filter (fun w ↦ (w == 8 || 16 ≤ w) && hstarAdjNat a w)).length ≤ 1) = true := by
  fin_cases u <;> decide

private lemma hstar_17_20_ext_unique_nbr {u a b c : Fin 97}
    (hu17 : 17 ≤ u.val) (hu20 : u.val ≤ 20)
    (ha : a.val = 16 ∨ 21 ≤ a.val) (hb : b.val = 8 ∨ 16 ≤ b.val) (hc : c.val = 8 ∨ 16 ≤ c.val)
    (hua : HStar.Adj u a) (hub : HStar.Adj u b) (huc : HStar.Adj u c)
    (hab : HStar.Adj a b) (hac : HStar.Adj a c) (hbc : b ≠ c) : False := by
  rw [hstarAdj_iff_mem] at hua hub huc
  let u4 : Fin 4 := ⟨u.val - 17, by omega⟩
  have hu_eq : u = ⟨u4.val + 17, by omega⟩ := Fin.ext (by simp [u4]; omega)
  rw [hu_eq] at hua hub huc
  have hchk := hstar_17_20_ext_nbr_card u4
  rw [List.all_eq_true] at hchk
  have ha_chk := hchk a.val hua
  have ha_cond : (a.val == 16 || 21 ≤ a.val) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact ha
  simp only [ha_cond, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ha_chk
  let f := (hstarNbrList ⟨u4.val + 17, by omega⟩).filter
    (fun w ↦ (w == 8 || 16 ≤ w) && hstarAdjNat a.val w)
  have hf_len : f.length ≤ 1 := ha_chk
  have hb_in : b.val ∈ f := by
    rw [List.mem_filter]
    refine ⟨hub, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨hb, hstarAdjNat_of_adj hab⟩
  have hc_in : c.val ∈ f := by
    rw [List.mem_filter]
    refine ⟨huc, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨hc, hstarAdjNat_of_adj hac⟩
  have hcard : ({b.val, c.val} : Finset ℕ).card ≤ f.toFinset.card := by
    refine Finset.card_le_card fun w hw ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [List.mem_toFinset]
    rcases hw with rfl | rfl <;> assumption
  have hcard2 : ({b.val, c.val} : Finset ℕ).card = 2 :=
    Finset.card_pair (fun h ↦ hbc (Fin.ext h))
  have hle := f.toFinset_card_le
  omega

private lemma hstar_branch_high_nbr_pairBucket (i : Fin 4) :
    (List.range 8).all (fun r ↦
      let l := hstarBranchNbrList i.val (r + 8)
      l.all (fun a ↦
        l.all (fun b ↦ !(hstarAdjNat a b) || pairBucket a == pairBucket b))) = true := by
  fin_cases i <;> decide

private lemma hstar_no_triangle_in_nbr_of_branch_high {i r : ℕ} (hi : i < 4)
    (hr8 : 8 ≤ r) (hr16 : r < 16) {u x y z : Fin 97}
    (hu_eq : u.val = 33 + 16 * i + r)
    (hux : HStar.Adj u x) (huy : HStar.Adj u y) (huz : HStar.Adj u z)
    (hxy : HStar.Adj x y) (hxz : HStar.Adj x z) (hyz : HStar.Adj y z) : False := by
  have hp : ∀ a b : Fin 97, HStar.Adj u a → HStar.Adj u b → HStar.Adj a b →
      pairBucket a.val = pairBucket b.val := by
    intro a b hua hub hab
    rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq (by omega)] at hua hub
    have hd1 : (u.val - 33) / 16 = i := by omega
    have hm1 : (u.val - 33) % 16 = r := by omega
    rw [hd1, hm1, show r = (r - 8) + 8 by omega] at hua hub
    have hchk := hstar_branch_high_nbr_pairBucket ⟨i, hi⟩
    rw [List.all_eq_true] at hchk
    have hr_chk := hchk (r - 8) (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at hr_chk
    have ha := hr_chk a.val hua
    rw [List.all_eq_true] at ha
    have hb := ha b.val hub
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, hstarAdjNat_of_adj hab] at hb
    rcases hb with hbad | heq
    · cases hbad
    · exact heq
  rcases pairBucket_card_le_two (hp x y hux huy hxy) (hp x z hux huz hxz) with
    rfl | rfl | rfl
  · exact hxy.ne rfl
  · exact hxz.ne rfl
  · exact hyz.ne rfl

private lemma hstar_branch_low_ext_unique_check (i : Fin 4) :
    (List.range 8).all (fun r ↦
      let lo := 33 + 16 * i.val + (if r < 4 then 0 else 4)
      let hiB := 33 + 16 * i.val + (if r < 4 then 4 else 8)
      let twin := 33 + 16 * i.val + (if r % 2 = 0 then r + 1 else r - 1)
      let l := hstarBranchNbrList i.val r
      l.all (fun a ↦ !(a < lo || hiB ≤ a) ||
        l.all (fun b ↦ !(hstarAdjNat a b) || b == twin))) = true := by
  fin_cases i <;> decide

private lemma hstar_branch_low_ext_unique {i r : ℕ} (hi : i < 4) (hr : r < 8) {u a b : Fin 97}
    (hu_eq : u.val = 33 + 16 * i + r)
    (ha_ext : a.val < 33 + 16 * i + (if r < 4 then 0 else 4) ∨
      33 + 16 * i + (if r < 4 then 4 else 8) ≤ a.val)
    (hua : HStar.Adj u a) (hub : HStar.Adj u b) (hab : HStar.Adj a b) :
    b.val = 33 + 16 * i + (if r % 2 = 0 then r + 1 else r - 1) := by
  rw [hstarAdj_iff_mem, hstarNbrList_ge33_eq (by omega)] at hua hub
  have hd1 : (u.val - 33) / 16 = i := by omega
  have hm1 : (u.val - 33) % 16 = r := by omega
  rw [hd1, hm1] at hua hub
  have hchk := hstar_branch_low_ext_unique_check ⟨i, hi⟩
  rw [List.all_eq_true] at hchk
  have hr_chk := hchk r (List.mem_range.mpr hr)
  rw [List.all_eq_true] at hr_chk
  have ha := hr_chk a.val hua
  have ha_cond : (a.val < 33 + 16 * i + (if r < 4 then 0 else 4) ||
      33 + 16 * i + (if r < 4 then 4 else 8) ≤ a.val) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact ha_ext
  simp only [ha_cond, Bool.not_true, Bool.false_or] at ha
  rw [List.all_eq_true] at ha
  have hb := ha b.val hub
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, hstarAdjNat_of_adj hab] at hb
  rcases hb with hbad | heq
  · cases hbad
  · exact heq

private lemma hstar_17_20_ext_indep (u : Fin 4) :
    let l := hstarNbrList ⟨u.val + 17, by omega⟩
    l.all (fun a ↦ !(a == 16 || 21 ≤ a) ||
      l.all (fun b ↦ !(b == 16 || 21 ≤ b) || !(hstarAdjNat a b))) = true := by
  fin_cases u <;> decide

private lemma not_adj_eight_of_17_20 {v3 w : Fin 97}
    (h17 : 17 ≤ v3.val) (hw : w.val = 8) (hadj : HStar.Adj v3 w) : False := by
  have hweq : w = 8 := Fin.ext hw
  rw [hweq, HStar.adj_comm, hstarAdj_iff_mem, hstarNbrList_lt33_eq (by decide)] at hadj
  change v3.val ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9] at hadj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hadj
  omega

private lemma ico4_not_five_mem {a b c d e : Fin 97} {lo hiB : ℕ}
    (hnodup : [a, b, c, d, e].Nodup)
    (ha : lo ≤ a.val ∧ a.val < hiB) (hb : lo ≤ b.val ∧ b.val < hiB)
    (hc : lo ≤ c.val ∧ c.val < hiB) (hd : lo ≤ d.val ∧ d.val < hiB)
    (he : lo ≤ e.val ∧ e.val < hiB) (hc4 : hiB - lo = 4) : False := by
  have hcard : ({a, b, c, d, e} : Finset (Fin 97)).card ≤ (Finset.Ico lo hiB).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    rw [Finset.mem_coe, Finset.mem_Ico]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde, _⟩
  have hc5 : ({a, b, c, d, e} : Finset (Fin 97)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
  have hico : (Finset.Ico lo hiB).card = 4 := by rw [Nat.card_Ico]; exact hc4
  omega

private lemma hstar_17_20_clique_mem {v3 a b c : Fin 97}
    (hv1 : 17 ≤ v3.val) (hv2 : v3.val ≤ 20) (ha : a.val = 8 ∨ 16 ≤ a.val)
    (hb : b.val = 8 ∨ 16 ≤ b.val) (hc : c.val = 8 ∨ 16 ≤ c.val)
    (hva : HStar.Adj v3 a) (hvb : HStar.Adj v3 b) (hvc : HStar.Adj v3 c)
    (hab : HStar.Adj a b) (hac : HStar.Adj a c) (hbc : b ≠ c) :
    17 ≤ a.val ∧ a.val ≤ 20 := by
  by_contra haext
  have hae : a.val = 16 ∨ 21 ≤ a.val := by
    rcases ha with h | h
    · exact absurd hva (not_adj_eight_of_17_20 hv1 h)
    · omega
  exact hstar_17_20_ext_unique_nbr hv1 hv2 hae hb hc hva hvb hvc hab hac hbc

private lemma hstar_branch_low_clique_mem {i r : ℕ} (hi : i < 4) (hr : r < 8)
    {v3 a b c : Fin 97} (hv3 : v3.val = 33 + 16 * i + r)
    (hva : HStar.Adj v3 a) (hvb : HStar.Adj v3 b) (hvc : HStar.Adj v3 c)
    (hab : HStar.Adj a b) (hac : HStar.Adj a c) (hbc : b ≠ c) :
    33 + 16 * i + (if r < 4 then 0 else 4) ≤ a.val ∧
      a.val < 33 + 16 * i + (if r < 4 then 4 else 8) := by
  by_contra haext
  have hbb := hstar_branch_low_ext_unique hi hr hv3 (by omega) hva hvb hab
  have hcb := hstar_branch_low_ext_unique hi hr hv3 (by omega) hva hvc hac
  exact hbc (Fin.ext (hbb.trans hcb.symm))

private lemma hstar_no_high_triangle_and_K4_17_20 {v1 v2 v3 v4 v5 v6 : Fin 97}
    (hnodup : [v1, v2, v3, v4, v5, v6].Nodup) (hv17 : 17 ≤ v3.val) (hv20 : v3.val ≤ 20)
    (hh1 : v1.val = 8 ∨ 16 ≤ v1.val) (hh2 : v2.val = 8 ∨ 16 ≤ v2.val)
    (hh4 : v4.val = 8 ∨ 16 ≤ v4.val) (hh5 : v5.val = 8 ∨ 16 ≤ v5.val)
    (hh6 : v6.val = 8 ∨ 16 ≤ v6.val)
    (h12 : HStar.Adj v1 v2) (h31 : HStar.Adj v3 v1) (h32 : HStar.Adj v3 v2)
    (h34 : HStar.Adj v3 v4) (h35 : HStar.Adj v3 v5) (h36 : HStar.Adj v3 v6)
    (h45 : HStar.Adj v4 v5) (h46 : HStar.Adj v4 v6) (h56 : HStar.Adj v5 v6)
    (h45n : v4 ≠ v5) (h46n : v4 ≠ v6) (h56n : v5 ≠ v6) : False := by
  have h4 := hstar_17_20_clique_mem hv17 hv20 hh4 hh5 hh6 h34 h35 h36 h45 h46 h56n
  have h5 := hstar_17_20_clique_mem hv17 hv20 hh5 hh4 hh6 h35 h34 h36 h45.symm h56 h46n
  have h6 := hstar_17_20_clique_mem hv17 hv20 hh6 hh4 hh5 h36 h34 h35 h46.symm h56.symm h45n
  have h1_ext : v1.val = 16 ∨ 21 ≤ v1.val := by
    have h1_ne : ¬ (17 ≤ v1.val ∧ v1.val ≤ 20) := fun ⟨h1a, h1b⟩ ↦
      ico4_not_five_mem (hnodup.sublist (.cons_cons v1 (.cons v2 (.refl _))))
        ⟨h1a, Nat.lt_succ_of_le h1b⟩ ⟨hv17, Nat.lt_succ_of_le hv20⟩
        ⟨h4.1, Nat.lt_succ_of_le h4.2⟩ ⟨h5.1, Nat.lt_succ_of_le h5.2⟩
        ⟨h6.1, Nat.lt_succ_of_le h6.2⟩ rfl
    rcases hh1 with h | h
    · exact absurd h31 (not_adj_eight_of_17_20 hv17 h)
    · omega
  have h2_ext : v2.val = 16 ∨ 21 ≤ v2.val := by
    have h2_ne : ¬ (17 ≤ v2.val ∧ v2.val ≤ 20) := fun ⟨h2a, h2b⟩ ↦
      ico4_not_five_mem (hnodup.sublist (.cons v1 (.refl _)))
        ⟨h2a, Nat.lt_succ_of_le h2b⟩ ⟨hv17, Nat.lt_succ_of_le hv20⟩
        ⟨h4.1, Nat.lt_succ_of_le h4.2⟩ ⟨h5.1, Nat.lt_succ_of_le h5.2⟩
        ⟨h6.1, Nat.lt_succ_of_le h6.2⟩ rfl
    rcases hh2 with h | h
    · exact absurd h32 (not_adj_eight_of_17_20 hv17 h)
    · omega
  rw [hstarAdj_iff_mem] at h31 h32
  have hv3_eq : v3 = ⟨(v3.val - 17) + 17, by omega⟩ := Fin.ext (by simp; omega)
  rw [hv3_eq] at h31 h32
  have hchk := hstar_17_20_ext_indep ⟨v3.val - 17, by omega⟩
  rw [List.all_eq_true] at hchk
  have h1 := hchk v1.val h31
  have h1c : (v1.val == 16 || 21 ≤ v1.val) = true := by simpa using h1_ext
  simp only [h1c, Bool.not_true, Bool.false_or] at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 v2.val h32
  have h2c : (v2.val == 16 || 21 ≤ v2.val) = true := by simpa using h2_ext
  simp only [h2c, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h2
  exact Bool.false_ne_true (h2.symm.trans (hstarAdjNat_of_adj h12))

/-- In `HStar`, no six distinct high vertices (`v.val = 8 ∨ 16 ≤ v.val`) form a triangle
`v₁ ~ v₃ ~ v₂ ~ v₁` and a `K₄` `{v₃, v₄, v₅, v₆}` meeting at `v₃`. -/
theorem hstar_no_high_triangle_and_K4 {v1 v2 v3 v4 v5 v6 : Fin 97}
    (hnodup : [v1, v2, v3, v4, v5, v6].Nodup)
    (hh1 : v1.val = 8 ∨ 16 ≤ v1.val) (hh2 : v2.val = 8 ∨ 16 ≤ v2.val)
    (hh3 : v3.val = 8 ∨ 16 ≤ v3.val) (hh4 : v4.val = 8 ∨ 16 ≤ v4.val)
    (hh5 : v5.val = 8 ∨ 16 ≤ v5.val) (hh6 : v6.val = 8 ∨ 16 ≤ v6.val)
    (h12 : HStar.Adj v1 v2) (h31 : HStar.Adj v3 v1) (h32 : HStar.Adj v3 v2)
    (hcl : HStar.IsClique {v3, v4, v5, v6}) : False := by
  have hnodup' := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨_, _, ⟨h34n, h35n, h36n⟩, ⟨h45n, h46n⟩, h56n, _⟩
  have h34 := hcl (by simp) (by simp) h34n
  have h35 := hcl (by simp) (by simp) h35n
  have h36 := hcl (by simp) (by simp) h36n
  have h45 := hcl (by simp) (by simp) h45n
  have h46 := hcl (by simp) (by simp) h46n
  have h56 := hcl (by simp) (by simp) h56n
  rcases hh3 with h38 | h3_16
  · have hv3eq : v3 = 8 := Fin.ext h38
    rw [hv3eq, hstarAdj_iff_mem, hstarNbrList_lt33_eq (by decide)] at h34
    change v4.val ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9] at h34
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h34
    rcases hh4 with h48 | h4_16 <;> omega
  · by_cases hv3_16 : v3.val = 16
    · have hv3eq : v3 = 16 := Fin.ext hv3_16
      rw [hv3eq, hstarAdj_iff_mem, hstarNbrList_lt33_eq (by decide)] at h34 h35 h36
      change v4.val ∈ [9, 10, 11, 12, 13, 14, 15, 17, 18] at h34
      change v5.val ∈ [9, 10, 11, 12, 13, 14, 15, 17, 18] at h35
      change v6.val ∈ [9, 10, 11, 12, 13, 14, 15, 17, 18] at h36
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h34 h35 h36
      have h45v : v4.val ≠ v5.val := Fin.val_injective.ne h45n
      have h46v : v4.val ≠ v6.val := Fin.val_injective.ne h46n
      have h56v : v5.val ≠ v6.val := Fin.val_injective.ne h56n
      rcases hh4 with h4 | h4 <;> rcases hh5 with h5 | h5 <;> rcases hh6 with h6 | h6 <;> omega
    · by_cases hv3_20 : v3.val ≤ 20
      · exact hstar_no_high_triangle_and_K4_17_20 hnodup' (by omega) hv3_20 hh1 hh2 hh4 hh5 hh6
          h12 h31 h32 h34 h35 h36 h45 h46 h56 h45n h46n h56n
      · by_cases hv3_33 : v3.val < 33
        · exact hstar_no_triangle_in_nbr_of_ge21_lt33 (by omega) hv3_33 h34 h35 h36 h45 h46 h56
        · have hv3_33' : 33 ≤ v3.val := by omega
          have hv3lt := v3.isLt
          set i := (v3.val - 33) / 16
          set r := (v3.val - 33) % 16
          have hi : i < 4 := by dsimp [i]; omega
          have hr : r < 16 := Nat.mod_lt _ (by decide)
          have hv3_eq : v3.val = 33 + 16 * i + r := by dsimp [i, r]; omega
          by_cases hr8 : 8 ≤ r
          · exact hstar_no_triangle_in_nbr_of_branch_high hi hr8 hr hv3_eq
              h34 h35 h36 h45 h46 h56
          · have hr8' : r < 8 := by omega
            let lo := 33 + 16 * i + (if r < 4 then 0 else 4)
            let hiB := 33 + 16 * i + (if r < 4 then 4 else 8)
            have h4_in := hstar_branch_low_clique_mem hi hr8' hv3_eq h34 h35 h36 h45 h46 h56n
            have h5_in :=
              hstar_branch_low_clique_mem hi hr8' hv3_eq h35 h34 h36 h45.symm h56 h46n
            have h6_in :=
              hstar_branch_low_clique_mem hi hr8' hv3_eq h36 h34 h35 h46.symm h56.symm h45n
            have hv3_lo : lo ≤ v3.val ∧ v3.val < hiB := by dsimp [lo, hiB]; split_ifs <;> omega
            have hc4 : hiB - lo = 4 := by dsimp [lo, hiB]; split_ifs <;> omega
            have h1_ext : v1.val < lo ∨ hiB ≤ v1.val := by
              by_contra h1in
              exact ico4_not_five_mem (hnodup'.sublist (.cons_cons v1 (.cons v2 (.refl _))))
                (by omega) hv3_lo h4_in h5_in h6_in hc4
            have h2_ext : v2.val < lo ∨ hiB ≤ v2.val := by
              by_contra h2in
              exact ico4_not_five_mem (hnodup'.sublist (.cons v1 (.refl _)))
                (by omega) hv3_lo h4_in h5_in h6_in hc4
            have h2b := hstar_branch_low_ext_unique hi hr8' hv3_eq h1_ext h31 h32 h12
            by_cases hmod : r % 2 = 0 <;> by_cases hr4 : r < 4 <;>
              simp only [hmod, hr4, ↓reduceIte, lo, hiB] at h2b h2_ext <;> omega

end HStarFreeness

end

end Papers.arxiv_2408_12693
