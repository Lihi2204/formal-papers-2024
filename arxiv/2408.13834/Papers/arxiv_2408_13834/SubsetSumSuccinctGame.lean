module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "An NP-hard generalization of
   Nim", arXiv:2408.13834 (v1), https://arxiv.org/abs/2408.13834v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13834.SubsetSumEquilibrium
public import Papers.arxiv_2408_13834.SuccinctOccupationGame

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Size
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

/-!
# Concrete Succinct Encoding of the Subset Sum Occupation Game

This module compiles any Subset Sum tuple `(ts, t) : List ℕ × ℕ` into a concrete well-formed
`SuccinctOccupationGame` (`rawSubsetSumSuccinctGame (ts, t)`) realizing the Definition 2.1
occupation game `(subsetSumGame ts.length (fun i ↦ ts[i]) t, Finset.univ)`:

1. **Move-family circuit (`movesFormulaCircuit`)**: builds the De Morgan Boolean circuit on
   `9 + 4 * n` atom-indicator inputs expressing $O = O_1 \cup O_2$.
2. **Compiler and well-formedness (`rawSubsetSumSuccinctGame`,
   `rawSubsetSumSuccinctGame_wellFormed`)**: realizes $X = \mathrm{Fin}\, |X|$ via linear interval
   partition of $[0, |X|)$ using `intervalCircuit` and `unionIntervalCircuit`.
3. **Truth preservation (`rawSubsetSumSuccinctGame_eq_truth`)**: constructs the explicit carrier
   bijection `subsetSumCarrierEquiv` and applies `OccupationGame.truth_map_equiv` to prove that
   `g.toOccupationGame.truth g.positionSet = (subsetSumGame ...).truth Finset.univ`.

## Main declarations

- `Papers.arxiv_2408_13834.movesFormulaBody`
- `Papers.arxiv_2408_13834.movesFormulaGatesAux`
- `Papers.arxiv_2408_13834.movesFormulaGates`
- `Papers.arxiv_2408_13834.movesFormulaCircuit`
- `Papers.arxiv_2408_13834.movesFormulaCircuit_code`
- `Papers.arxiv_2408_13834.evalCircuit_movesFormulaCircuit`
- `Papers.arxiv_2408_13834.yStart`
- `Papers.arxiv_2408_13834.statesFormulaCircuit`
- `Papers.arxiv_2408_13834.rawSubsetSumSuccinctGame`
- `Papers.arxiv_2408_13834.rawSubsetSumSuccinctGame_wellFormed`
- `Papers.arxiv_2408_13834.rawSubsetSumSuccinctGame_eq_truth`
-/

public section

namespace Papers.arxiv_2408_13834

open Cslib.Circuits Function PaperLib.Computability Set

/-! ### 1. Move-family circuit formula for `subsetSumGame` -/

section MovesFormula

private lemma getD_append_left' {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right' {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma getD_append_cons_offset {α : Type*} (l : List α) (x : α) (xs : List α) (d : α) :
    (l ++ x :: xs).getD l.length d = x := by
  rw [getD_append_right' _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

/-- Five-gate disjunctive accumulator body for block `i` in `movesFormulaGates`. -/
@[expose]
def movesFormulaBody (m i : ℕ) : List (Boolean.Op × List ℕ) :=
  let base := m + 7 + 5 * i
  [(.and, [9 + 4 * i + 2, 9 + 4 * i + 3]),
   (.or, [base, 3]),
   (.and, [9 + 4 * i, 9 + 4 * i + 1]),
   (.and, [base + 2, base + 1]),
   (.or, [m + 6 + 5 * i, base + 3])]

/-- Recursive prefix of `movesFormulaGates` up to block `k`. -/
@[expose]
def movesFormulaGatesAux (m : ℕ) : ℕ → List (Boolean.Op × List ℕ)
  | 0 =>
    [(.and, [0, 1]), (.and, [m, 2]),
     (.and, [4, 5]), (.and, [m + 2, 6]), (.and, [m + 3, 7]), (.and, [m + 4, 8]),
     (.const false, [])]
  | k + 1 => movesFormulaGatesAux m k ++ movesFormulaBody m k

/-- Gate list on `9 + 4 * n` atom-indicator inputs computing `O₁ ∪ O₂`, with output wire
`9 + 4 * n + 8 + 5 * n`. -/
@[expose]
def movesFormulaGates (n : ℕ) : List (Boolean.Op × List ℕ) :=
  let m := 9 + 4 * n
  movesFormulaGatesAux m 0 ++ (List.range n).flatMap (movesFormulaBody m) ++
    [(.and, [m + 1, m + 6 + 5 * n]), (.or, [m + 7 + 5 * n, m + 5])]

private lemma movesFormulaGatesAux_eq_flatMap (m k : ℕ) :
    movesFormulaGatesAux m 0 ++ (List.range k).flatMap (movesFormulaBody m) =
      movesFormulaGatesAux m k := by
  induction k with
  | zero => simp [movesFormulaGatesAux]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ih,
      movesFormulaGatesAux]

private lemma length_movesFormulaGatesAux (m k : ℕ) :
    (movesFormulaGatesAux m k).length = 7 + 5 * k := by
  induction k with
  | zero => simp [movesFormulaGatesAux]
  | succ k ih => simp [movesFormulaGatesAux, movesFormulaBody, ih]; omega

private lemma length_movesFormulaGates (n : ℕ) :
    (movesFormulaGates n).length = 9 + 5 * n := by
  rw [movesFormulaGates, movesFormulaGatesAux_eq_flatMap]
  simp [length_movesFormulaGatesAux]; omega

private lemma isCodeFrom_movesFormulaGatesAux (n k : ℕ) (hk : k ≤ n) :
    Program.IsCodeFrom Boolean.signature (9 + 4 * n) 0
      (movesFormulaGatesAux (9 + 4 * n) k) := by
  set m := 9 + 4 * n
  induction k with
  | zero =>
    simp only [movesFormulaGatesAux]
    repeat rw [Program.isCodeFrom_cons]
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩,
      ⟨rfl, by simp⟩, by simp [Program.IsCodeFrom]⟩ <;>
      · intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega
  | succ k ih =>
    rw [movesFormulaGatesAux, Program.isCodeFrom_append]
    refine ⟨ih (by omega), ?_⟩
    rw [length_movesFormulaGatesAux, movesFormulaBody]
    repeat rw [Program.isCodeFrom_cons]
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩,
      by simp [Program.IsCodeFrom]⟩ <;>
      · intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega

private lemma isCodeFrom_movesFormulaGates (n : ℕ) :
    Program.IsCodeFrom Boolean.signature (9 + 4 * n) 0 (movesFormulaGates n) := by
  rw [movesFormulaGates, movesFormulaGatesAux_eq_flatMap, Program.isCodeFrom_append]
  refine ⟨isCodeFrom_movesFormulaGatesAux n n le_rfl, ?_⟩
  rw [length_movesFormulaGatesAux, Program.isCodeFrom_cons, Program.isCodeFrom_cons]
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, by simp [Program.IsCodeFrom]⟩ <;>
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega

/-- De Morgan Boolean circuit for the `moves` set-family formula of `subsetSumGame`. -/
def movesFormulaCircuit (n : ℕ) : Circuit Boolean.signature (9 + 4 * n) 1 :=
  mkCircuit (9 + 4 * n) (movesFormulaGates n) (9 + 4 * n + 8 + 5 * n)

theorem movesFormulaCircuit_code (n : ℕ) :
    (movesFormulaCircuit n).code = (movesFormulaGates n, [9 + 4 * n + 8 + 5 * n]) :=
  mkCircuit_code (isCodeFrom_movesFormulaGates n)
    (by rw [length_movesFormulaGates]; omega)

private lemma evalCode_movesFormulaGatesAux (n : ℕ) (w : Fin (9 + 4 * n) → Bool) :
    ∀ k ≤ n,
      let m := 9 + 4 * n
      let vals := evalCode Boolean.interpretation false (List.ofFn w)
        (movesFormulaGatesAux m k)
      vals.length = m + 7 + 5 * k ∧
      (∀ j < m, vals.getD j false = (List.ofFn w).getD j false) ∧
      vals.getD (m + 1) false =
        (w ⟨0, by omega⟩ && w ⟨1, by omega⟩ && w ⟨2, by omega⟩) ∧
      vals.getD (m + 5) false =
        (w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩ &&
          w ⟨7, by omega⟩ && w ⟨8, by omega⟩) ∧
      vals.getD (m + 6 + 5 * k) false =
        decide (∃ i : Fin n, i.1 < k ∧
          w ⟨9 + 4 * i.1, by omega⟩ = true ∧
          w ⟨9 + 4 * i.1 + 1, by omega⟩ = true ∧
          ((w ⟨9 + 4 * i.1 + 2, by omega⟩ = true ∧ w ⟨9 + 4 * i.1 + 3, by omega⟩ = true) ∨
            w ⟨3, by omega⟩ = true)) := by
  intro k hk
  let m := 9 + 4 * n
  set x0 := List.ofFn w
  have hx0 : x0.length = m := by simp [x0, m]
  have hxj : ∀ j (hj : j < 9 + 4 * n), x0.getD j false = w ⟨j, hj⟩ := fun j hj ↦ by
    simp [x0, List.getD_eq_getElem?_getD, hj]
  induction k with
  | zero =>
    dsimp only
    rw [movesFormulaGatesAux]
    set g0 : Boolean.Op × List ℕ := (.and, [0, 1])
    set g1 : Boolean.Op × List ℕ := (.and, [m, 2])
    set g2 : Boolean.Op × List ℕ := (.and, [4, 5])
    set g3 : Boolean.Op × List ℕ := (.and, [m + 2, 6])
    set g4 : Boolean.Op × List ℕ := (.and, [m + 3, 7])
    set g5 : Boolean.Op × List ℕ := (.and, [m + 4, 8])
    set g6 : Boolean.Op × List ℕ := (.const false, [])
    have hstep0 : evalCode Boolean.interpretation false x0 [g0] =
        x0 ++ [w ⟨0, by omega⟩ && w ⟨1, by omega⟩] := by
      rw [evalCode_and_step, hxj 0 (by omega), hxj 1 (by omega)]
    set x1 := x0 ++ [w ⟨0, by omega⟩ && w ⟨1, by omega⟩]
    have hx1 : x1.length = m + 1 := by simp [x1, hx0]
    have hstep1 : evalCode Boolean.interpretation false x1 [g1] =
        x1 ++ [w ⟨0, by omega⟩ && w ⟨1, by omega⟩ && w ⟨2, by omega⟩] := by
      rw [evalCode_and_step]
      have ha : x1.getD m false = (w ⟨0, by omega⟩ && w ⟨1, by omega⟩) := by
        rw [← hx0]; exact getD_append_cons_offset x0 _ [] false
      have hb : x1.getD 2 false = w ⟨2, by omega⟩ := by
        rw [getD_append_left' _ _ _ (by omega), hxj 2 (by omega)]
      rw [ha, hb]
    set x2 := x1 ++ [w ⟨0, by omega⟩ && w ⟨1, by omega⟩ && w ⟨2, by omega⟩]
    have hx2 : x2.length = m + 2 := by simp [x2, hx1]
    have hstep2 : evalCode Boolean.interpretation false x2 [g2] =
        x2 ++ [w ⟨4, by omega⟩ && w ⟨5, by omega⟩] := by
      rw [evalCode_and_step]
      have ha : x2.getD 4 false = w ⟨4, by omega⟩ := by
        rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
          hxj 4 (by omega)]
      have hb : x2.getD 5 false = w ⟨5, by omega⟩ := by
        rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
          hxj 5 (by omega)]
      rw [ha, hb]
    set x3 := x2 ++ [w ⟨4, by omega⟩ && w ⟨5, by omega⟩]
    have hx3 : x3.length = m + 3 := by simp [x3, hx2]
    have hstep3 : evalCode Boolean.interpretation false x3 [g3] =
        x3 ++ [w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩] := by
      rw [evalCode_and_step]
      have ha : x3.getD (m + 2) false = (w ⟨4, by omega⟩ && w ⟨5, by omega⟩) := by
        rw [← hx2]; exact getD_append_cons_offset x2 _ [] false
      have hb : x3.getD 6 false = w ⟨6, by omega⟩ := by
        rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
          getD_append_left' _ _ _ (by omega), hxj 6 (by omega)]
      rw [ha, hb]
    set x4 := x3 ++ [w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩]
    have hx4 : x4.length = m + 4 := by simp [x4, hx3]
    have hstep4 : evalCode Boolean.interpretation false x4 [g4] =
        x4 ++ [w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩ && w ⟨7, by omega⟩] := by
      rw [evalCode_and_step]
      have ha : x4.getD (m + 3) false =
          (w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩) := by
        rw [← hx3]; exact getD_append_cons_offset x3 _ [] false
      have hb : x4.getD 7 false = w ⟨7, by omega⟩ := by
        rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
          getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
          hxj 7 (by omega)]
      rw [ha, hb]
    set x5 := x4 ++ [w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩ && w ⟨7, by omega⟩]
    have hx5 : x5.length = m + 5 := by simp [x5, hx4]
    have hstep5 : evalCode Boolean.interpretation false x5 [g5] =
        x5 ++ [w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩ && w ⟨7, by omega⟩ &&
          w ⟨8, by omega⟩] := by
      rw [evalCode_and_step]
      have ha : x5.getD (m + 4) false =
          (w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩ && w ⟨7, by omega⟩) := by
        rw [← hx4]; exact getD_append_cons_offset x4 _ [] false
      have hb : x5.getD 8 false = w ⟨8, by omega⟩ := by
        rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
          getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
          getD_append_left' _ _ _ (by omega), hxj 8 (by omega)]
      rw [ha, hb]
    set x6 := x5 ++ [w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩ && w ⟨7, by omega⟩ &&
      w ⟨8, by omega⟩]
    have hx6 : x6.length = m + 6 := by simp [x6, hx5]
    have hstep6 : evalCode Boolean.interpretation false x6 [g6] = x6 ++ [false] :=
      evalCode_const_step x6 false
    have hall : evalCode Boolean.interpretation false x0 [g0, g1, g2, g3, g4, g5, g6] =
        x6 ++ [false] := by
      rw [show [g0, g1, g2, g3, g4, g5, g6] =
          [g0] ++ ([g1] ++ ([g2] ++ ([g3] ++ ([g4] ++ ([g5] ++ [g6]))))) from rfl]
      rw [evalCode_append, hstep0, evalCode_append, hstep1, evalCode_append, hstep2,
        evalCode_append, hstep3, evalCode_append, hstep4, evalCode_append, hstep5, hstep6]
    change (evalCode Boolean.interpretation false x0 [g0, g1, g2, g3, g4, g5, g6]).length = _ ∧ _
    rw [hall]
    refine ⟨by dsimp only [m] at hx6; simp [hx6], ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega)]
    · rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega)]
      rw [show 9 + 4 * n + 1 = x1.length from hx1.symm]
      exact getD_append_cons_offset x1 _ [] false
    · rw [getD_append_left' _ _ _ (by omega)]
      rw [show 9 + 4 * n + 5 = x5.length from hx5.symm]
      exact getD_append_cons_offset x5 _ [] false
    · have hf : decide (∃ i : Fin n, i.1 < 0 ∧
          w ⟨9 + 4 * i.1, by omega⟩ = true ∧
          w ⟨9 + 4 * i.1 + 1, by omega⟩ = true ∧
          ((w ⟨9 + 4 * i.1 + 2, by omega⟩ = true ∧ w ⟨9 + 4 * i.1 + 3, by omega⟩ = true) ∨
            w ⟨3, by omega⟩ = true)) = false := by simp
      rw [hf, show 9 + 4 * n + 6 + 5 * 0 = x6.length from by dsimp only [m] at hx6; omega]
      exact getD_append_cons_offset x6 false [] false
  | succ k ih =>
    obtain ⟨hlen, hpre, ho1, ho2, hacc⟩ := ih (by omega)
    dsimp only
    rw [movesFormulaGatesAux, evalCode_append]
    simp only [movesFormulaBody]
    set vals0 := evalCode Boolean.interpretation false x0 (movesFormulaGatesAux m k)
    set base := m + 7 + 5 * k
    have hvals0_len : vals0.length = base := by dsimp only [vals0, base, m]; rw [hlen]
    have hvals0_j : ∀ j (hj : j < 9 + 4 * n), vals0.getD j false = w ⟨j, hj⟩ := fun j hj ↦ by
      rw [hpre j hj, hxj j hj]
    set b0 := w ⟨9 + 4 * k + 2, by omega⟩ && w ⟨9 + 4 * k + 3, by omega⟩
    have hstep0 : evalCode Boolean.interpretation false vals0
        [(.and, [9 + 4 * k + 2, 9 + 4 * k + 3])] = vals0 ++ [b0] := by
      rw [evalCode_and_step, hvals0_j (9 + 4 * k + 2) (by omega),
        hvals0_j (9 + 4 * k + 3) (by omega)]
    set vals1 := vals0 ++ [b0]
    have hv1_len : vals1.length = base + 1 := by simp [vals1, hvals0_len]
    set b1 := b0 || w ⟨3, by omega⟩
    have hstep1 : evalCode Boolean.interpretation false vals1 [(.or, [base, 3])] =
        vals1 ++ [b1] := by
      rw [evalCode_or_step]
      have ha : vals1.getD base false = b0 := by
        rw [← hvals0_len]; exact getD_append_cons_offset vals0 b0 [] false
      have hb : vals1.getD 3 false = w ⟨3, by omega⟩ := by
        rw [getD_append_left' _ _ _ (by omega), hvals0_j 3 (by omega)]
      rw [ha, hb]
    set vals2 := vals1 ++ [b1]
    have hv2_len : vals2.length = base + 2 := by simp [vals2, hv1_len]
    set b2 := w ⟨9 + 4 * k, by omega⟩ && w ⟨9 + 4 * k + 1, by omega⟩
    have hstep2 : evalCode Boolean.interpretation false vals2
        [(.and, [9 + 4 * k, 9 + 4 * k + 1])] = vals2 ++ [b2] := by
      rw [evalCode_and_step, getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega), hvals0_j (9 + 4 * k) (by omega),
        getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        hvals0_j (9 + 4 * k + 1) (by omega)]
    set vals3 := vals2 ++ [b2]
    have hv3_len : vals3.length = base + 3 := by simp [vals3, hv2_len]
    set b3 := b2 && b1
    have hstep3 : evalCode Boolean.interpretation false vals3
        [(.and, [base + 2, base + 1])] = vals3 ++ [b3] := by
      rw [evalCode_and_step]
      have ha : vals3.getD (base + 2) false = b2 := by
        rw [← hv2_len]; exact getD_append_cons_offset vals2 b2 [] false
      have hb : vals3.getD (base + 1) false = b1 := by
        rw [getD_append_left' _ _ _ (by omega), ← hv1_len]
        exact getD_append_cons_offset vals1 b1 [] false
      rw [ha, hb]
    set vals4 := vals3 ++ [b3]
    have hv4_len : vals4.length = base + 4 := by simp [vals4, hv3_len]
    set b4 := vals0.getD (m + 6 + 5 * k) false || b3
    have hstep4 : evalCode Boolean.interpretation false vals4
        [(.or, [m + 6 + 5 * k, base + 3])] = vals4 ++ [b4] := by
      rw [evalCode_or_step]
      have ha : vals4.getD (m + 6 + 5 * k) false = vals0.getD (m + 6 + 5 * k) false := by
        rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
          getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega)]
      have hb : vals4.getD (base + 3) false = b3 := by
        rw [← hv3_len]; exact getD_append_cons_offset vals3 b3 [] false
      rw [ha, hb]
    have hbody : evalCode Boolean.interpretation false vals0
        [(.and, [9 + 4 * k + 2, 9 + 4 * k + 3]), (.or, [base, 3]),
         (.and, [9 + 4 * k, 9 + 4 * k + 1]), (.and, [base + 2, base + 1]),
         (.or, [m + 6 + 5 * k, base + 3])] = vals4 ++ [b4] := by
      rw [show [(.and, [9 + 4 * k + 2, 9 + 4 * k + 3]), (.or, [base, 3]),
            (.and, [9 + 4 * k, 9 + 4 * k + 1]), (.and, [base + 2, base + 1]),
            (.or, [m + 6 + 5 * k, base + 3])] =
          [(Boolean.Op.and, [9 + 4 * k + 2, 9 + 4 * k + 3])] ++
            ([(Boolean.Op.or, [base, 3])] ++
              ([(Boolean.Op.and, [9 + 4 * k, 9 + 4 * k + 1])] ++
                ([(Boolean.Op.and, [base + 2, base + 1])] ++
                  [(Boolean.Op.or, [m + 6 + 5 * k, base + 3])]))) from rfl]
      rw [evalCode_append, hstep0, evalCode_append, hstep1, evalCode_append, hstep2,
        evalCode_append, hstep3, hstep4]
    rw [hbody]
    refine ⟨by rw [List.length_append, List.length_singleton, hv4_len]; dsimp only [base, m]; omega,
      ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega)]
      exact hpre j hj
    · rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega)]
      exact ho1
    · rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega),
        getD_append_left' _ _ _ (by omega)]
      exact ho2
    · have hpos : m + 6 + 5 * (k + 1) = vals4.length := by rw [hv4_len]; omega
      rw [show 9 + 4 * n + 6 + 5 * (k + 1) = vals4.length from hpos]
      rw [getD_append_right' _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
      dsimp only [b4, b3, b2, b1, b0, m]
      rw [hacc]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨i, hi, hrest⟩ | ⟨⟨h9a, h9b⟩, h9c⟩)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hrest⟩
        · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, h9a, h9b, h9c⟩
      · rintro ⟨i, hi, hrest⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inl ⟨i, hlt, hrest⟩
        · right
          rcases i with ⟨iv, hiv⟩
          dsimp only at heq hrest
          subst heq
          exact ⟨⟨hrest.1, hrest.2.1⟩, hrest.2.2⟩

theorem evalCircuit_movesFormulaCircuit (n : ℕ) (w : Fin (9 + 4 * n) → Bool) :
    (movesFormulaCircuit n).eval Boolean.interpretation w 0 =
      (((w ⟨0, by omega⟩ && w ⟨1, by omega⟩ && w ⟨2, by omega⟩) &&
          decide (∃ i : Fin n,
            w ⟨9 + 4 * i.1, by omega⟩ = true ∧
            w ⟨9 + 4 * i.1 + 1, by omega⟩ = true ∧
            ((w ⟨9 + 4 * i.1 + 2, by omega⟩ = true ∧ w ⟨9 + 4 * i.1 + 3, by omega⟩ = true) ∨
              w ⟨3, by omega⟩ = true))) ||
        (w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩ &&
          w ⟨7, by omega⟩ && w ⟨8, by omega⟩)) := by
  rw [movesFormulaCircuit, evalCircuit_mkCircuit (isCodeFrom_movesFormulaGates n)
    (by rw [length_movesFormulaGates]; omega)]
  unfold Boolean.evalOutput
  rw [movesFormulaGates, movesFormulaGatesAux_eq_flatMap, evalCode_append]
  let m := 9 + 4 * n
  set vals0 := evalCode Boolean.interpretation false (List.ofFn w) (movesFormulaGatesAux m n)
  obtain ⟨hlen, _, ho1, ho2, hacc⟩ := evalCode_movesFormulaGatesAux n w n le_rfl
  have hvals0_len : vals0.length = m + 7 + 5 * n := by dsimp only [vals0, m]; exact hlen
  set o1bit := w ⟨0, by omega⟩ && w ⟨1, by omega⟩ && w ⟨2, by omega⟩
  set accBit := decide (∃ i : Fin n, i.1 < n ∧
    w ⟨9 + 4 * i.1, by omega⟩ = true ∧ w ⟨9 + 4 * i.1 + 1, by omega⟩ = true ∧
    ((w ⟨9 + 4 * i.1 + 2, by omega⟩ = true ∧ w ⟨9 + 4 * i.1 + 3, by omega⟩ = true) ∨
      w ⟨3, by omega⟩ = true))
  have hstep1 : evalCode Boolean.interpretation false vals0 [(.and, [m + 1, m + 6 + 5 * n])] =
      vals0 ++ [o1bit && accBit] := by
    rw [evalCode_and_step, ho1, hacc]
  set vals1 := vals0 ++ [o1bit && accBit]
  have hv1_len : vals1.length = m + 8 + 5 * n := by simp [vals1, hvals0_len]; omega
  set o2bit := w ⟨4, by omega⟩ && w ⟨5, by omega⟩ && w ⟨6, by omega⟩ &&
    w ⟨7, by omega⟩ && w ⟨8, by omega⟩
  have hstep2 : evalCode Boolean.interpretation false vals1 [(.or, [m + 7 + 5 * n, m + 5])] =
      vals1 ++ [(o1bit && accBit) || o2bit] := by
    rw [evalCode_or_step]
    have ha : vals1.getD (m + 7 + 5 * n) false = (o1bit && accBit) := by
      rw [← hvals0_len]
      exact getD_append_cons_offset vals0 (o1bit && accBit) [] false
    have hb : vals1.getD (m + 5) false = o2bit := by
      rw [getD_append_left' _ _ _ (by rw [hvals0_len]; omega), ho2]
    rw [ha, hb]
  rw [show [(.and, [m + 1, m + 6 + 5 * n]), (.or, [m + 7 + 5 * n, m + 5])] =
      [(Boolean.Op.and, [m + 1, m + 6 + 5 * n])] ++
        [(Boolean.Op.or, [m + 7 + 5 * n, m + 5])] from rfl]
  rw [evalCode_append, hstep1, hstep2]
  have hpos : m + 8 + 5 * n = vals1.length := hv1_len.symm
  rw [hpos, getD_append_right' _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
  have hacc_eq : accBit = decide (∃ i : Fin n,
      w ⟨9 + 4 * i.1, by omega⟩ = true ∧ w ⟨9 + 4 * i.1 + 1, by omega⟩ = true ∧
      ((w ⟨9 + 4 * i.1 + 2, by omega⟩ = true ∧ w ⟨9 + 4 * i.1 + 3, by omega⟩ = true) ∨
        w ⟨3, by omega⟩ = true)) := by
    dsimp only [accBit]
    congr 1
    simp only [propext_iff]
    constructor
    · rintro ⟨i, _, hr⟩; exact ⟨i, hr⟩
    · rintro ⟨i, hr⟩; exact ⟨i, i.isLt, hr⟩
  rw [hacc_eq]

end MovesFormula

/-! ### 2. Concrete succinct compiler `rawSubsetSumSuccinctGame` -/

section RawSuccinctGame

/-- Starting index of block $Y_i$ inside the linear carrier `Fin numElems` for `(ts, t)`. -/
@[expose]
def yStart (ts : List ℕ) (t i : ℕ) : ℕ :=
  2 * ts.length + (2 * ts.length * t + ts.length - 1) + (ts.take i).sum

/-- Two-input De Morgan conjunction circuit used for `states` in `rawSubsetSumSuccinctGame`. -/
def statesFormulaCircuit : Circuit Boolean.signature 2 1 :=
  mkCircuit 2 [(.and, [0, 1])] 2

private lemma evalCircuit_statesFormula (w : Fin 2 → Bool) :
    statesFormulaCircuit.eval Boolean.interpretation w 0 = (w 0 && w 1) := by
  have hg : Program.IsCodeFrom Boolean.signature 2 0 [(.and, [0, 1])] := by
    rw [Program.isCodeFrom_cons]
    refine ⟨⟨rfl, fun x hx ↦ ?_⟩, by simp [Program.IsCodeFrom]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  rw [statesFormulaCircuit, evalCircuit_mkCircuit hg (by simp)]
  rw [Boolean.evalOutput, evalCode_and_step, getD_append_right' _ _ _ (by simp),
    List.length_ofFn, Nat.sub_self, List.getD_cons_zero]
  simp [List.getD_eq_getElem?_getD]

/-- Polynomial-time compiler sending any Subset Sum tuple `p = (ts, t)` to a concrete well-formed
`SuccinctOccupationGame` representing `(subsetSumGame ts.length (fun i ↦ ts[i]) t, Finset.univ)`. -/
@[expose]
def rawSubsetSumSuccinctGame (p : List ℕ × ℕ) : SuccinctOccupationGame :=
  let ts := p.1
  let t := p.2
  let n := ts.length
  let yBase := 2 * n + (2 * n * t + n - 1)
  let numElems := yBase + ts.sum
  let k := numElems.size
  let emptyC : Σ m, Circuit Boolean.signature m 1 := ⟨k, constCircuit k false⟩
  let fullC : Σ m, Circuit Boolean.signature m 1 := ⟨k, constCircuit k true⟩
  let vC : Σ m, Circuit Boolean.signature m 1 := ⟨k, intervalCircuit k 0 n⟩
  let wC : Σ m, Circuit Boolean.signature m 1 := ⟨k, intervalCircuit k n (2 * n)⟩
  let lC : Σ m, Circuit Boolean.signature m 1 := ⟨k, intervalCircuit k (2 * n) yBase⟩
  let yC : Σ m, Circuit Boolean.signature m 1 := ⟨k, intervalCircuit k yBase numElems⟩
  let yvC : Σ m, Circuit Boolean.signature m 1 :=
    ⟨k, unionIntervalCircuit k yBase numElems 0 n⟩
  let stateAtoms : List CardAtom := [⟨vC, wC, 0, 0⟩, ⟨wC, vC, 0, 1⟩]
  let baseMoveAtoms : List CardAtom :=
    [⟨wC, emptyC, 0, 0⟩,
     ⟨vC, emptyC, 0, 1⟩,
     ⟨emptyC, vC, 1, 0⟩,
     ⟨lC, emptyC, 0, 0⟩,
     ⟨yvC, emptyC, 0, 0⟩,
     ⟨wC, emptyC, 0, 1⟩,
     ⟨emptyC, wC, 1, 0⟩,
     ⟨lC, emptyC, 0, 1⟩,
     ⟨emptyC, lC, 1, 0⟩]
  let blockMoveAtoms : List CardAtom :=
    (List.range n).flatMap fun i ↦
      let d := ts.getD i 0
      let ys := yStart ts t i
      let yiC : Σ m, Circuit Boolean.signature m 1 := ⟨k, intervalCircuit k ys (ys + d)⟩
      [⟨yC, emptyC, 0, d⟩,
       ⟨emptyC, yiC, d, 0⟩,
       ⟨lC, emptyC, 0, 2 * n * d⟩,
       ⟨emptyC, lC, 2 * n * d, 0⟩]
  { numBits := k
    numElems := numElems
    position := fullC
    states := ⟨stateAtoms, ⟨2, statesFormulaCircuit⟩⟩
    moves := ⟨baseMoveAtoms ++ blockMoveAtoms, ⟨9 + 4 * n, movesFormulaCircuit n⟩⟩ }

private lemma length_flatMap_quad {α : Type*} (l : List ℕ) (f : ℕ → List α)
    (hf : ∀ i, (f i).length = 4) : (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.length_append, hf a, ih]; omega

theorem rawSubsetSumSuccinctGame_wellFormed (p : List ℕ × ℕ) :
    (rawSubsetSumSuccinctGame p).WellFormed := by
  rw [SuccinctOccupationGame.wellFormed_iff, SuccinctSetFamily.wellFormed_iff,
    SuccinctSetFamily.wellFormed_iff]
  simp only [CardAtom.wellFormed_iff]
  dsimp only [rawSubsetSumSuccinctGame]
  refine ⟨Nat.le_of_lt (Nat.lt_size_self _), rfl, ⟨?_, rfl⟩, ⟨?_, ?_⟩⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · rw [List.mem_flatMap] at ha
      rcases ha with ⟨i, _, hi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rw [List.length_append, length_flatMap_quad _ _ (fun _ ↦ rfl), List.length_range]
    simp

/-! ### 3. Carrier bijection and `OccupationGame.truth` preservation -/

private lemma sum_fin_eq_list_sum (ts : List ℕ) : (∑ i : Fin ts.length, ts[i]) = ts.sum := by
  induction ts with
  | nil => simp
  | cons d ds ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.sum_cons]
    exact congrArg (d + ·) ih

private lemma take_sum_add_getElem_eq {ts : List ℕ} {i : ℕ} (hi : i < ts.length) :
    (ts.take i).sum + ts[i] = (ts.take (i + 1)).sum := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append,
    List.sum_singleton]

private lemma take_sum_le_take_sum {ts : List ℕ} {i j : ℕ} (hij : i ≤ j) :
    (ts.take i).sum ≤ (ts.take j).sum := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    by_cases hlt : m < ts.length
    · rw [← take_sum_add_getElem_eq hlt]
      omega
    · have h1 : ts.take (m + 1) = ts := List.take_of_length_le (by omega)
      have h2 : ts.take m = ts := List.take_of_length_le (by omega)
      rw [h1]
      rw [h2] at ih
      exact ih

private lemma take_sum_add_lt_sum {ts : List ℕ} {i : ℕ} (hi : i < ts.length)
    {k : ℕ} (hk : k < ts[i]) :
    (ts.take i).sum + k < ts.sum := by
  have h1 : (ts.take (i + 1)).sum ≤ (ts.take ts.length).sum :=
    take_sum_le_take_sum (by omega)
  rw [List.take_length, ← take_sum_add_getElem_eq hi] at h1
  omega

private noncomputable def sigmaFinEquiv (ts : List ℕ) :
    (Σ i : Fin ts.length, Fin ts[i]) ≃ Fin ts.sum := by
  refine Equiv.ofBijective
    (fun s ↦ ⟨(ts.take s.1.1).sum + s.2.1, take_sum_add_lt_sum s.1.isLt s.2.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · rintro ⟨⟨i₁, hi₁⟩, ⟨m₁, hm₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨m₂, hm₂⟩⟩ heq
    have hm₁' : m₁ < ts[i₁] := hm₁
    have hm₂' : m₂ < ts[i₂] := hm₂
    have hval : (ts.take i₁).sum + m₁ = (ts.take i₂).sum + m₂ :=
      congrArg Fin.val heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hle : (ts.take (i₁ + 1)).sum ≤ (ts.take i₂).sum := take_sum_le_take_sum (by omega)
      rw [← take_sum_add_getElem_eq hi₁] at hle
      omega
    · obtain rfl : m₁ = m₂ := by omega
      rfl
    · have hle : (ts.take (i₂ + 1)).sum ≤ (ts.take i₁).sum := take_sum_le_take_sum (by omega)
      rw [← take_sum_add_getElem_eq hi₂] at hle
      omega
  · simp only [Fintype.card_sigma, Fintype.card_fin]
    exact sum_fin_eq_list_sum ts

private lemma sigmaFinEquiv_val (ts : List ℕ) (s : Σ i : Fin ts.length, Fin ts[i]) :
    (sigmaFinEquiv ts s).1 = (ts.take s.1.1).sum + s.2.1 := rfl

private noncomputable def subsetSumCarrierEquiv (ts : List ℕ) (t : ℕ) :
    SubsetSumCarrier ts.length (fun i ↦ ts[i]) t ≃
      Fin (rawSubsetSumSuccinctGame (ts, t)).numElems := by
  let n := ts.length
  let yBase := 2 * n + (2 * n * t + n - 1)
  let fwd : SubsetSumCarrier n (fun i ↦ ts[i]) t → Fin (yBase + ts.sum) := fun x ↦
    match x with
    | Sum.inl (Sum.inl i) => ⟨i.1, by omega⟩
    | Sum.inl (Sum.inr i) => ⟨n + i.1, by omega⟩
    | Sum.inr (Sum.inl l) => ⟨2 * n + l.1, by omega⟩
    | Sum.inr (Sum.inr s) => ⟨yBase + (sigmaFinEquiv ts s).1, by omega⟩
  refine Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨?_, ?_⟩)
  · intro x₁ x₂ heq
    have hv : (fwd x₁).1 = (fwd x₂).1 := congrArg Fin.val heq
    rcases x₁ with (i₁ | i₁) | (l₁ | s₁) <;> rcases x₂ with (i₂ | i₂) | (l₂ | s₂) <;>
      dsimp only [fwd] at hv
    · exact congrArg (fun k ↦ Sum.inl (Sum.inl k)) (Fin.ext hv)
    · omega
    · omega
    · omega
    · omega
    · exact congrArg (fun k ↦ Sum.inl (Sum.inr k)) (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · omega
    · exact congrArg (fun k ↦ Sum.inr (Sum.inl k)) (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · omega
    · have hs : sigmaFinEquiv ts s₁ = sigmaFinEquiv ts s₂ := Fin.ext (by omega)
      exact congrArg (fun s ↦ Sum.inr (Sum.inr s)) ((sigmaFinEquiv ts).injective hs)
  · simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    rw [sum_fin_eq_list_sum]
    dsimp only [rawSubsetSumSuccinctGame, yBase, n]
    omega

private lemma subsetSumCarrierEquiv_vEmb (ts : List ℕ) (t : ℕ) (i : Fin ts.length) :
    (subsetSumCarrierEquiv ts t (vEmb ts.length (fun j ↦ ts[j]) t i)).1 = i.1 := rfl

private lemma subsetSumCarrierEquiv_wEmb (ts : List ℕ) (t : ℕ) (i : Fin ts.length) :
    (subsetSumCarrierEquiv ts t (wEmb ts.length (fun j ↦ ts[j]) t i)).1 = ts.length + i.1 := rfl

private lemma subsetSumCarrierEquiv_lEmb (ts : List ℕ) (t : ℕ)
    (l : Fin (2 * ts.length * t + ts.length - 1)) :
    (subsetSumCarrierEquiv ts t (lEmb ts.length (fun j ↦ ts[j]) t l)).1 =
      2 * ts.length + l.1 := rfl

private lemma subsetSumCarrierEquiv_yPieceEmb (ts : List ℕ) (t : ℕ) (i : Fin ts.length)
    (k : Fin ts[i]) :
    (subsetSumCarrierEquiv ts t (yPieceEmb ts.length (fun j ↦ ts[j]) t i k)).1 =
      yStart ts t i.1 + k.1 := by
  rw [yPieceEmb_apply]
  change 2 * ts.length + (2 * ts.length * t + ts.length - 1) +
      (sigmaFinEquiv ts ⟨i, k⟩).1 = yStart ts t i.1 + k.1
  rw [sigmaFinEquiv_val]
  dsimp only [yStart]
  omega

theorem rawSubsetSumSuccinctGame_eq_truth (p : List ℕ × ℕ) :
    let g := rawSubsetSumSuccinctGame p
    g.positionSet = Finset.univ ∧
      g.positionSet ∈ g.toOccupationGame.states ∧
      g.toOccupationGame.truth g.positionSet =
        (subsetSumGame p.1.length (fun i ↦ p.1[i]) p.2).truth Finset.univ := by
  rcases p with ⟨ts, t⟩
  let tsFun : Fin ts.length → ℕ := fun i ↦ ts[i]
  let n := ts.length
  let yBase := 2 * n + (2 * n * t + n - 1)
  let numElems := yBase + ts.sum
  let k := numElems.size
  let g := rawSubsetSumSuccinctGame (ts, t)
  let e : SubsetSumCarrier ts.length tsFun t ≃ Fin g.numElems := subsetSumCarrierEquiv ts t
  have hlt2k : ∀ x ≤ numElems, x < 2 ^ k := fun x hx ↦
    Nat.lt_of_le_of_lt hx (Nat.lt_size_self numElems)
  have hg_pos : g.position = ⟨k, constCircuit k true⟩ := rfl
  have hg_states : g.states =
      ⟨[⟨⟨k, intervalCircuit k 0 n⟩, ⟨k, intervalCircuit k n (2 * n)⟩, 0, 0⟩,
        ⟨⟨k, intervalCircuit k n (2 * n)⟩, ⟨k, intervalCircuit k 0 n⟩, 0, 1⟩],
       ⟨2, statesFormulaCircuit⟩⟩ := rfl
  have hposSet : g.positionSet = Finset.univ := by
    rw [SuccinctOccupationGame.positionSet_def, hg_pos]
    ext x
    rw [mem_regionFinset_iff, evalCircuitOnNat_constCircuit]
    simp
  have hvReg : (vSet ts.length tsFun t).map e.toEmbedding =
      regionFinset g.numElems ⟨k, intervalCircuit k 0 n⟩ := by
    ext x
    rw [Finset.mem_map, mem_regionFinset_iff,
      evalCircuitOnNat_intervalCircuit k 0 n x.1 (hlt2k 0 (by omega))
        (hlt2k n (by omega)) (hlt2k x.1 (Nat.le_of_lt x.isLt)), decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_vSet_iff] at ha
      rcases ha with ⟨i, rfl⟩
      change 0 ≤ (e (vEmb ts.length tsFun t i)).1 ∧
        (e (vEmb ts.length tsFun t i)).1 < n
      rw [subsetSumCarrierEquiv_vEmb]
      exact ⟨Nat.zero_le _, i.isLt⟩
    · rintro ⟨_, hx⟩
      refine ⟨vEmb ts.length tsFun t ⟨x.1, hx⟩, by simp, ?_⟩
      exact Fin.ext (subsetSumCarrierEquiv_vEmb ts t ⟨x.1, hx⟩)
  have hwReg : (wSet ts.length tsFun t).map e.toEmbedding =
      regionFinset g.numElems ⟨k, intervalCircuit k n (2 * n)⟩ := by
    ext x
    rw [Finset.mem_map, mem_regionFinset_iff,
      evalCircuitOnNat_intervalCircuit k n (2 * n) x.1 (hlt2k n (by omega))
        (hlt2k (2 * n) (by omega)) (hlt2k x.1 (Nat.le_of_lt x.isLt)), decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_wSet_iff] at ha
      rcases ha with ⟨i, rfl⟩
      change n ≤ (e (wEmb ts.length tsFun t i)).1 ∧
        (e (wEmb ts.length tsFun t i)).1 < 2 * n
      rw [subsetSumCarrierEquiv_wEmb]
      dsimp only [n]
      omega
    · rintro ⟨hx1, hx2⟩
      refine ⟨wEmb ts.length tsFun t ⟨x.1 - n, by omega⟩, by simp, ?_⟩
      apply Fin.ext
      rw [Equiv.coe_toEmbedding, subsetSumCarrierEquiv_wEmb]
      dsimp only [n]
      omega
  have hlReg : (lSet ts.length tsFun t).map e.toEmbedding =
      regionFinset g.numElems ⟨k, intervalCircuit k (2 * n) yBase⟩ := by
    ext x
    rw [Finset.mem_map, mem_regionFinset_iff,
      evalCircuitOnNat_intervalCircuit k (2 * n) yBase x.1 (hlt2k (2 * n) (by omega))
        (hlt2k yBase (by omega)) (hlt2k x.1 (Nat.le_of_lt x.isLt)), decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_lSet_iff] at ha
      rcases ha with ⟨l, rfl⟩
      change 2 * n ≤ (e (lEmb ts.length tsFun t l)).1 ∧
        (e (lEmb ts.length tsFun t l)).1 < yBase
      rw [subsetSumCarrierEquiv_lEmb]
      dsimp only [yBase, n]
      omega
    · rintro ⟨hx1, hx2⟩
      have hx2' : x.1 < 2 * ts.length + (2 * ts.length * t + ts.length - 1) := hx2
      have hx1' : 2 * ts.length ≤ x.1 := hx1
      refine ⟨lEmb ts.length tsFun t ⟨x.1 - 2 * ts.length, by omega⟩, by simp, ?_⟩
      apply Fin.ext
      rw [Equiv.coe_toEmbedding, subsetSumCarrierEquiv_lEmb]
      dsimp only
      omega
  have hyReg : (ySet ts.length tsFun t).map e.toEmbedding =
      regionFinset g.numElems ⟨k, intervalCircuit k yBase numElems⟩ := by
    ext x
    rw [Finset.mem_map, mem_regionFinset_iff,
      evalCircuitOnNat_intervalCircuit k yBase numElems x.1 (hlt2k yBase (by omega))
        (hlt2k numElems le_rfl) (hlt2k x.1 (Nat.le_of_lt x.isLt)), decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_ySet_iff] at ha
      rcases ha with ⟨i, j, rfl⟩
      change yBase ≤ (e (yPieceEmb ts.length tsFun t i j)).1 ∧
        (e (yPieceEmb ts.length tsFun t i j)).1 < numElems
      rw [subsetSumCarrierEquiv_yPieceEmb]
      have hlt := take_sum_add_lt_sum i.isLt j.isLt
      dsimp only [yStart, yBase, numElems, n]
      omega
    · rintro ⟨hx1, _⟩
      have hxlt : x.1 < yBase + ts.sum := x.isLt
      obtain ⟨⟨si, sj⟩, hs⟩ := (sigmaFinEquiv ts).surjective ⟨x.1 - yBase, by omega⟩
      have hsval : (sigmaFinEquiv ts ⟨si, sj⟩).1 = x.1 - yBase := congrArg Fin.val hs
      refine ⟨yPieceEmb ts.length tsFun t si sj, by simp, ?_⟩
      apply Fin.ext
      have hyStart_eq : yStart ts t si.1 = yBase + (ts.take si.1).sum := by
        dsimp only [yStart, yBase, n]
      have hval : (sigmaFinEquiv ts ⟨si, sj⟩).1 = (ts.take si.1).sum + sj.1 :=
        sigmaFinEquiv_val ts ⟨si, sj⟩
      rw [Equiv.coe_toEmbedding, subsetSumCarrierEquiv_yPieceEmb, hyStart_eq, add_assoc, ← hval,
        hsval, Nat.add_sub_cancel' hx1]
  have hyvReg : ((ySet ts.length tsFun t ∪ vSet ts.length tsFun t).map e.toEmbedding) =
      regionFinset g.numElems ⟨k, unionIntervalCircuit k yBase numElems 0 n⟩ := by
    ext x
    rw [Finset.map_union, Finset.mem_union, hvReg, hyReg, mem_regionFinset_iff,
      mem_regionFinset_iff, mem_regionFinset_iff,
      evalCircuitOnNat_unionIntervalCircuit k yBase numElems 0 n x.1 (hlt2k yBase (by omega))
        (hlt2k numElems le_rfl) (hlt2k 0 (by omega)) (hlt2k n (by omega))
        (hlt2k x.1 (Nat.le_of_lt x.isLt)),
      evalCircuitOnNat_intervalCircuit k yBase numElems x.1 (hlt2k yBase (by omega))
        (hlt2k numElems le_rfl) (hlt2k x.1 (Nat.le_of_lt x.isLt)),
      evalCircuitOnNat_intervalCircuit k 0 n x.1 (hlt2k 0 (by omega))
        (hlt2k n (by omega)) (hlt2k x.1 (Nat.le_of_lt x.isLt))]
    simp
  have hyiReg : ∀ i : Fin ts.length, (yPiece ts.length tsFun t i).map e.toEmbedding =
      regionFinset g.numElems
        ⟨k, intervalCircuit k (yStart ts t i.1) (yStart ts t i.1 + ts.getD i.1 0)⟩ := by
    intro i
    have hle1 : yStart ts t i.1 ≤ numElems := by
      have := take_sum_le_take_sum (ts := ts) (i := i.1) (j := ts.length) (by omega)
      rw [List.take_length] at this
      dsimp only [yStart, yBase, numElems, n]
      omega
    have hle2 : yStart ts t i.1 + ts.getD i.1 0 ≤ numElems := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      have := take_sum_le_take_sum (ts := ts) (i := i.1 + 1) (j := ts.length) (by omega)
      rw [List.take_length, ← take_sum_add_getElem_eq i.isLt] at this
      dsimp only [yStart, yBase, numElems, n]
      omega
    ext x
    rw [Finset.mem_map, mem_regionFinset_iff,
      evalCircuitOnNat_intervalCircuit k _ _ x.1 (hlt2k _ hle1) (hlt2k _ hle2)
        (hlt2k x.1 (Nat.le_of_lt x.isLt)), decide_eq_true_eq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_yPiece_iff] at ha
      rcases ha with ⟨j, rfl⟩
      change yStart ts t i.1 ≤ (e (yPieceEmb ts.length tsFun t i j)).1 ∧
        (e (yPieceEmb ts.length tsFun t i j)).1 < yStart ts t i.1 + ts[i.1]
      rw [subsetSumCarrierEquiv_yPieceEmb]
      have hji : j.1 < ts[i.1] := j.isLt
      exact ⟨Nat.le_add_right _ _, by omega⟩
    · rintro ⟨hx1, hx2⟩
      have hx2' : x.1 < yStart ts t i.1 + ts[i] := hx2
      refine ⟨yPieceEmb ts.length tsFun t i ⟨x.1 - yStart ts t i.1,
        by dsimp only [tsFun]; omega⟩, by simp, ?_⟩
      apply Fin.ext
      rw [Equiv.coe_toEmbedding, subsetSumCarrierEquiv_yPieceEmb]
      dsimp only
      omega
  have hemptyReg : regionFinset g.numElems ⟨k, constCircuit k false⟩ = ∅ := by
    ext x
    simp [evalCircuitOnNat_constCircuit]
  have hS : ∀ A : Finset (SubsetSumCarrier ts.length tsFun t),
      A ∈ (subsetSumGame ts.length tsFun t).states ↔
        A.map e.toEmbedding ∈ g.toOccupationGame.states := by
    intro A
    rw [subsetSumGame_states, mem_subsetSumStates_iff,
      SuccinctOccupationGame.mem_toOccupationGame_states_iff, SuccinctSetFamily.eval_def,
      hg_states]
    rw [evalCircuit_statesFormula]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
      ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one,
      Bool.and_eq_true, CardAtom.eval_eq_true_iff, add_zero]
    rw [← hvReg, ← hwReg, ← Finset.map_inter, ← Finset.map_inter, Finset.card_map,
      Finset.card_map]
  have hO : ∀ σ : Finset (SubsetSumCarrier ts.length tsFun t),
      σ ∈ (subsetSumGame ts.length tsFun t).moves ↔
        σ.map e.toEmbedding ∈ g.toOccupationGame.moves := by
    intro σ
    rw [SuccinctOccupationGame.mem_toOccupationGame_moves_iff, SuccinctSetFamily.eval_def]
    let atoms : List CardAtom :=
      [⟨⟨k, intervalCircuit k n (2 * n)⟩, ⟨k, constCircuit k false⟩, 0, 0⟩,
       ⟨⟨k, intervalCircuit k 0 n⟩, ⟨k, constCircuit k false⟩, 0, 1⟩,
       ⟨⟨k, constCircuit k false⟩, ⟨k, intervalCircuit k 0 n⟩, 1, 0⟩,
       ⟨⟨k, intervalCircuit k (2 * n) yBase⟩, ⟨k, constCircuit k false⟩, 0, 0⟩,
       ⟨⟨k, unionIntervalCircuit k yBase numElems 0 n⟩, ⟨k, constCircuit k false⟩, 0, 0⟩,
       ⟨⟨k, intervalCircuit k n (2 * n)⟩, ⟨k, constCircuit k false⟩, 0, 1⟩,
       ⟨⟨k, constCircuit k false⟩, ⟨k, intervalCircuit k n (2 * n)⟩, 1, 0⟩,
       ⟨⟨k, intervalCircuit k (2 * n) yBase⟩, ⟨k, constCircuit k false⟩, 0, 1⟩,
       ⟨⟨k, constCircuit k false⟩, ⟨k, intervalCircuit k (2 * n) yBase⟩, 1, 0⟩] ++
      (List.range n).flatMap fun i ↦
        let d := ts.getD i 0
        let ys := yStart ts t i
        [⟨⟨k, intervalCircuit k yBase numElems⟩, ⟨k, constCircuit k false⟩, 0, d⟩,
         ⟨⟨k, constCircuit k false⟩, ⟨k, intervalCircuit k ys (ys + d)⟩, d, 0⟩,
         ⟨⟨k, intervalCircuit k (2 * n) yBase⟩, ⟨k, constCircuit k false⟩, 0, 2 * n * d⟩,
         ⟨⟨k, constCircuit k false⟩, ⟨k, intervalCircuit k (2 * n) yBase⟩, 2 * n * d, 0⟩]
    have hg_moves : g.moves = ⟨atoms, ⟨9 + 4 * n, movesFormulaCircuit n⟩⟩ := rfl
    rw [hg_moves, evalCircuit_movesFormulaCircuit]
    have hatoms_len : atoms.length = 9 + 4 * n := by
      dsimp only [atoms]
      rw [List.length_append, length_flatMap_quad _ _ (fun _ ↦ rfl), List.length_range]
      simp only [List.length_cons, List.length_nil]
    have hcard_inter : ∀ R : Finset (SubsetSumCarrier ts.length tsFun t),
        ((σ.map e.toEmbedding) ∩ (R.map e.toEmbedding)).card = (σ ∩ R).card := fun R ↦ by
      rw [← Finset.map_inter, Finset.card_map]
    have h_base (j : ℕ) (hj : j < 9) :
        (if h : j < atoms.length then (atoms[j]'h).eval g.numElems (σ.map e.toEmbedding)
          else false) = true ↔
          match j with
          | 0 => σ ∩ wSet ts.length tsFun t = ∅
          | 1 => (σ ∩ vSet ts.length tsFun t).card ≤ 1
          | 2 => 1 ≤ (σ ∩ vSet ts.length tsFun t).card
          | 3 => (σ ∩ lSet ts.length tsFun t).card = 0
          | 4 => σ ∩ (ySet ts.length tsFun t ∪ vSet ts.length tsFun t) = ∅
          | 5 => (σ ∩ wSet ts.length tsFun t).card ≤ 1
          | 6 => 1 ≤ (σ ∩ wSet ts.length tsFun t).card
          | 7 => (σ ∩ lSet ts.length tsFun t).card ≤ 1
          | _ => 1 ≤ (σ ∩ lSet ts.length tsFun t).card := by
      have hj' : j < atoms.length := by rw [hatoms_len]; omega
      simp only [hj', ↓reduceDIte]
      rw [List.getElem_append_left (by simp; omega), CardAtom.eval_eq_true_iff]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
          omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hemptyReg, ← hvReg, ← hwReg, ← hlReg, ← hyvReg, hcard_inter,
          Finset.card_eq_zero]
    have h_block (i : Fin ts.length) (r : ℕ) (hr : r < 4) :
        (if h : 9 + 4 * i.1 + r < atoms.length then
            (atoms[9 + 4 * i.1 + r]'h).eval g.numElems (σ.map e.toEmbedding)
          else false) = true ↔
          match r with
          | 0 => (σ ∩ ySet ts.length tsFun t).card ≤ ts[i]
          | 1 => ts[i] ≤ (σ ∩ yPiece ts.length tsFun t i).card
          | 2 => (σ ∩ lSet ts.length tsFun t).card ≤ 2 * n * ts[i]
          | _ => 2 * n * ts[i] ≤ (σ ∩ lSet ts.length tsFun t).card := by
      have hj' : 9 + 4 * i.1 + r < atoms.length := by
        rw [hatoms_len]
        have hi := i.isLt
        dsimp only [n]
        omega
      simp only [hj', ↓reduceDIte]
      have hge : 9 ≤ 9 + 4 * i.1 + r := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      have hoff : 9 + 4 * i.1 + r - 9 = 4 * i.1 + r := by omega
      simp_rw [hoff]
      have hlt_fm : 4 * i.1 + r < ((List.range n).flatMap fun j ↦
          let d := ts.getD j 0
          let ys := yStart ts t j
          [CardAtom.mk ⟨k, intervalCircuit k yBase numElems⟩ ⟨k, constCircuit k false⟩ 0 d,
           CardAtom.mk ⟨k, constCircuit k false⟩ ⟨k, intervalCircuit k ys (ys + d)⟩ d 0,
           CardAtom.mk ⟨k, intervalCircuit k (2 * n) yBase⟩ ⟨k, constCircuit k false⟩ 0
             (2 * n * d),
           CardAtom.mk ⟨k, constCircuit k false⟩ ⟨k, intervalCircuit k (2 * n) yBase⟩
             (2 * n * d) 0]).length := by
        rw [length_flatMap_quad _ _ (fun _ ↦ rfl), List.length_range]
        have hi := i.isLt
        dsimp only [n]
        omega
      have hget : (((List.range n).flatMap fun j ↦
          let d := ts.getD j 0
          let ys := yStart ts t j
          [CardAtom.mk ⟨k, intervalCircuit k yBase numElems⟩ ⟨k, constCircuit k false⟩ 0 d,
           CardAtom.mk ⟨k, constCircuit k false⟩ ⟨k, intervalCircuit k ys (ys + d)⟩ d 0,
           CardAtom.mk ⟨k, intervalCircuit k (2 * n) yBase⟩ ⟨k, constCircuit k false⟩ 0
             (2 * n * d),
           CardAtom.mk ⟨k, constCircuit k false⟩ ⟨k, intervalCircuit k (2 * n) yBase⟩
             (2 * n * d) 0])[4 * i.1 + r]'hlt_fm) =
          ([CardAtom.mk ⟨k, intervalCircuit k yBase numElems⟩ ⟨k, constCircuit k false⟩ 0
              (ts.getD i.1 0),
            CardAtom.mk ⟨k, constCircuit k false⟩
              ⟨k, intervalCircuit k (yStart ts t i.1) (yStart ts t i.1 + ts.getD i.1 0)⟩
              (ts.getD i.1 0) 0,
            CardAtom.mk ⟨k, intervalCircuit k (2 * n) yBase⟩ ⟨k, constCircuit k false⟩ 0
              (2 * n * ts.getD i.1 0),
            CardAtom.mk ⟨k, constCircuit k false⟩ ⟨k, intervalCircuit k (2 * n) yBase⟩
              (2 * n * ts.getD i.1 0) 0][r]'hr) := by
        have h1 := getD_flatMap_const (m := 4)
          (f := fun j ↦
            let d := ts.getD j 0
            let ys := yStart ts t j
            [CardAtom.mk ⟨k, intervalCircuit k yBase numElems⟩ ⟨k, constCircuit k false⟩ 0 d,
             CardAtom.mk ⟨k, constCircuit k false⟩ ⟨k, intervalCircuit k ys (ys + d)⟩ d 0,
             CardAtom.mk ⟨k, intervalCircuit k (2 * n) yBase⟩ ⟨k, constCircuit k false⟩ 0
               (2 * n * d),
             CardAtom.mk ⟨k, constCircuit k false⟩ ⟨k, intervalCircuit k (2 * n) yBase⟩
               (2 * n * d) 0])
          (fun _ ↦ rfl) (List.range n)
          (CardAtom.mk ⟨k, constCircuit k false⟩ ⟨k, constCircuit k false⟩ 0 0)
          (k := i.1) (j := r) (by simp only [List.length_range]; exact i.isLt) hr
        rw [show i.1 * 4 + r = 4 * i.1 + r from by omega] at h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_fm, Option.getD_some] at h1
        rw [List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
          Option.getD_some] at h1
        exact h1
      rw [hget, CardAtom.eval_eq_true_iff]
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
      · simp [hemptyReg, ← hyReg, hcard_inter]
      · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hemptyReg, ← hyiReg i, hcard_inter]
        simp [List.getD_eq_getElem?_getD, i.isLt]
      · simp [hemptyReg, ← hlReg, hcard_inter]
      · simp [hemptyReg, ← hlReg, hcard_inter]
    have h_block0 (i : Fin ts.length) :
        (if h : 9 + 4 * i.1 < atoms.length then
            (atoms[9 + 4 * i.1]'h).eval g.numElems (σ.map e.toEmbedding)
          else false) = true ↔ (σ ∩ ySet ts.length tsFun t).card ≤ ts[i] :=
      h_block i 0 (by omega)
    have hpiece_iff : ∀ i : Fin ts.length,
        ((σ ∩ ySet ts.length tsFun t).card ≤ ts[i] ∧
          ts[i] ≤ (σ ∩ yPiece ts.length tsFun t i).card) ↔
          σ ∩ ySet ts.length tsFun t = yPiece ts.length tsFun t i := by
      intro i
      constructor
      · rintro ⟨h1, h2⟩
        have hsub : σ ∩ yPiece ts.length tsFun t i ⊆ σ ∩ ySet ts.length tsFun t :=
          Finset.inter_subset_inter_left (yPiece_subset_ySet ts.length tsFun t i)
        have hsub2 : σ ∩ yPiece ts.length tsFun t i ⊆ yPiece ts.length tsFun t i :=
          Finset.inter_subset_right
        have hcard_p : (yPiece ts.length tsFun t i).card = ts[i] :=
          card_yPiece ts.length tsFun t i
        have heq1 : σ ∩ yPiece ts.length tsFun t i = σ ∩ ySet ts.length tsFun t :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have heq2 : σ ∩ yPiece ts.length tsFun t i = yPiece ts.length tsFun t i :=
          Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_p]; exact h2)
        exact heq1.symm.trans heq2
      · intro heq
        rw [heq, card_yPiece]
        refine ⟨le_rfl, ?_⟩
        have hinter : σ ∩ yPiece ts.length tsFun t i = yPiece ts.length tsFun t i := by
          calc σ ∩ yPiece ts.length tsFun t i
            _ = σ ∩ (yPiece ts.length tsFun t i ∩ ySet ts.length tsFun t) := by
                rw [yPiece_inter_ySet]
            _ = (σ ∩ ySet ts.length tsFun t) ∩ yPiece ts.length tsFun t i := by
                rw [Finset.inter_left_comm, Finset.inter_comm (yPiece _ _ _ _)]
            _ = yPiece ts.length tsFun t i := by rw [heq, Finset.inter_self]
        rw [hinter, card_yPiece]
    have hformula :
        (((σ.map e.toEmbedding).Nonempty) ∧
          (((if h : 0 < atoms.length then
              (atoms[0]'h).eval g.numElems (σ.map e.toEmbedding) else false) &&
            (if h : 1 < atoms.length then
              (atoms[1]'h).eval g.numElems (σ.map e.toEmbedding) else false) &&
            (if h : 2 < atoms.length then
              (atoms[2]'h).eval g.numElems (σ.map e.toEmbedding) else false)) &&
            decide (∃ i : Fin ts.length,
              (if h : 9 + 4 * i.1 < atoms.length then
                (atoms[9 + 4 * i.1]'h).eval g.numElems (σ.map e.toEmbedding) else false) = true ∧
              (if h : 9 + 4 * i.1 + 1 < atoms.length then
                (atoms[9 + 4 * i.1 + 1]'h).eval g.numElems (σ.map e.toEmbedding)
                else false) = true ∧
              (((if h : 9 + 4 * i.1 + 2 < atoms.length then
                  (atoms[9 + 4 * i.1 + 2]'h).eval g.numElems (σ.map e.toEmbedding)
                  else false) = true ∧
                (if h : 9 + 4 * i.1 + 3 < atoms.length then
                  (atoms[9 + 4 * i.1 + 3]'h).eval g.numElems (σ.map e.toEmbedding)
                  else false) = true) ∨
                (if h : 3 < atoms.length then
                  (atoms[3]'h).eval g.numElems (σ.map e.toEmbedding) else false) = true)) ||
          ((if h : 4 < atoms.length then
              (atoms[4]'h).eval g.numElems (σ.map e.toEmbedding) else false) &&
            (if h : 5 < atoms.length then
              (atoms[5]'h).eval g.numElems (σ.map e.toEmbedding) else false) &&
            (if h : 6 < atoms.length then
              (atoms[6]'h).eval g.numElems (σ.map e.toEmbedding) else false) &&
            (if h : 7 < atoms.length then
              (atoms[7]'h).eval g.numElems (σ.map e.toEmbedding) else false) &&
            (if h : 8 < atoms.length then
              (atoms[8]'h).eval g.numElems (σ.map e.toEmbedding) else false))) = true) ↔
          σ ∈ subsetSumMoves ts.length tsFun t := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      simp_rw [h_base 0 (by omega), h_base 1 (by omega), h_base 2 (by omega), h_base 3 (by omega),
        h_base 4 (by omega), h_base 5 (by omega), h_base 6 (by omega), h_base 7 (by omega),
        h_base 8 (by omega)]
      simp_rw [h_block0, h_block _ 1 (by omega), h_block _ 2 (by omega),
        h_block _ 3 (by omega)]
      rw [mem_subsetSumMoves_iff, mem_subsetSumMovesO1_iff, mem_subsetSumMovesO2_iff]
      constructor
      · rintro ⟨_, hmove⟩
        rcases hmove with ⟨⟨⟨hw, hv1⟩, hv2⟩, ⟨i, hi1, hi2, hl⟩⟩ |
            ⟨⟨⟨⟨hyv, hw1⟩, hw2⟩, hl1⟩, hl2⟩
        · refine Or.inl ⟨hw, by omega, ⟨i, (hpiece_iff i).mp ⟨hi1, hi2⟩⟩, ?_⟩
          rw [(hpiece_iff i).mp ⟨hi1, hi2⟩, card_yPiece]
          rcases hl with ⟨hl1, hl2⟩ | hl0
          · exact Or.inl (by dsimp only [tsFun, n] at *; omega)
          · exact Or.inr hl0
        · exact Or.inr ⟨hyv, by omega, by omega⟩
      · intro hmove
        have hne : (σ.map e.toEmbedding).Nonempty := by
          rw [Finset.map_nonempty]
          exact (subsetSumGame ts.length tsFun t).nonempty_of_mem_moves hmove
        refine ⟨hne, ?_⟩
        rcases hmove with ⟨hw, hv, ⟨i, hi⟩, hl⟩ | ⟨hyv, hw, hl⟩
        · left
          refine ⟨⟨⟨hw, by omega⟩, by omega⟩,
            ⟨i, ((hpiece_iff i).mpr hi).1, ((hpiece_iff i).mpr hi).2, ?_⟩⟩
          rw [hi, card_yPiece] at hl
          rcases hl with hl | hl
          · exact Or.inl ⟨by dsimp only [tsFun, n] at *; omega,
              by dsimp only [tsFun, n] at *; omega⟩
          · exact Or.inr hl
        · right
          exact ⟨⟨⟨⟨hyv, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    exact hformula.symm
  have hmemPos : g.positionSet ∈ g.toOccupationGame.states := by
    rw [hposSet, show (Finset.univ : Finset (Fin g.numElems)) =
      (Finset.univ : Finset (SubsetSumCarrier ts.length tsFun t)).map e.toEmbedding by
      ext x
      simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, true_iff]
      exact ⟨e.symm x, e.apply_symm_apply x⟩]
    exact (hS Finset.univ).mp (univ_mem_subsetSumStates ts.length tsFun t)
  have htruth : g.toOccupationGame.truth g.positionSet =
      (subsetSumGame ts.length tsFun t).truth Finset.univ := by
    rw [hposSet, show (Finset.univ : Finset (Fin g.numElems)) =
      (Finset.univ : Finset (SubsetSumCarrier ts.length tsFun t)).map e.toEmbedding by
      ext x
      simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, true_iff]
      exact ⟨e.symm x, e.apply_symm_apply x⟩]
    exact OccupationGame.truth_map_equiv e (subsetSumGame ts.length tsFun t)
      g.toOccupationGame hS hO Finset.univ
  exact ⟨hposSet, hmemPos, htruth⟩

end RawSuccinctGame

end Papers.arxiv_2408_13834
