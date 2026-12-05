module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05481.HardnessXDetDef

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `#P`-Hardness of 2AMC under `X`-Determinism (Theorem 10)

This module completes the proof of **Theorem 10 (`main.tex:1483-1496`)** of *"A Compositional
Atlas for Algebraic Circuits"* (`arXiv:2412.05481`), reducing counting positive Number Partition
(`sharpPosNumberPartition_sharpPMetricHard`, from `HardnessXDetDef`) to exact 2AMC over valid
reachable, smooth, decomposable, univariate, deterministic, node-deterministic,
`X`-deterministic circuits (`ValidTwoAMCXDetInstance.eval`).

## Main definitions

* `xnorBlock`, `xnorChain`, `xnorGates`: concrete DAG gadget for `φ_n = ⋀_{i=1}^n (X_i ↔ Y_i)`.
* `partToTwoAMCXDet`, `partToValidTwoAMCXDet`: polynomial-time reduction of `main.tex:1488-1495`.

## Main results

* `partToTwoAMCXDet_valid`: validity of the constructed `X`-deterministic circuit instances.
* `partToValidTwoAMCXDet_eval`, `partToTwoAMCXDet_eval_eq_nnreal`: parsimonious correctness and
  bridge to the `ℝ≥0` outer probability semiring.
* `computableInPolyTime_partToValidTwoAMCXDet`: polynomial-time computability of the reduction.
* `twoAMC_xDet_sharpPMetricHard`: **Theorem 10** (`main.tex:1483-1496`).
* `witness_twoAMC_xDet_valid`: non-vacuity witness on `ks = [1, 2, 3]` (`eval = 2`).
-/

public section

namespace Papers.arxiv_2412_05481

open scoped NNReal
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### 4. Stage C: `#PosNumberPartition ≤_p 2AMC` on `X`-Deterministic Circuits -/

/-- 7-gate gadget computing `(X_i ∧ Y_i) ∨ (¬X_i ∧ ¬Y_i)` at base index `7 * i`. -/
@[expose] def xnorBlock (n i : ℕ) : List BoolGate :=
  [.lit i true, .lit (n + i) true, .prod (7 * i) (7 * i + 1),
   .lit i false, .lit (n + i) false, .prod (7 * i + 3) (7 * i + 4),
   .sum [7 * i + 2, 7 * i + 5]]

/-- Product chain combining the `n` XNOR blocks `0, ..., n - 1` into `φ_n = ⋀_i (X_i ↔ Y_i)`. -/
@[expose] def xnorChain (n : ℕ) : List BoolGate :=
  (List.range (n - 1)).map fun k ↦
    .prod (if k = 0 then 6 else 7 * n + k - 1) (7 * (k + 1) + 6)

/-- Complete topologically ordered gate list for `φ_n = ⋀_{i=0}^{n-1} (X_i ↔ Y_i)` (`n ≥ 1`). -/
@[expose] def xnorGates (n : ℕ) : List BoolGate :=
  ((List.range n).flatMap (xnorBlock n)) ++ xnorChain n

private theorem xnorBlock_length (n i : ℕ) : (xnorBlock n i).length = 7 := rfl

private theorem xnorGates_length (n : ℕ) : (xnorGates n).length = 7 * n + (n - 1) := by
  unfold xnorGates xnorChain
  rw [List.length_append, length_flatMap_const _ _ 7 (fun _ _ ↦ rfl), List.length_range,
    List.length_map, List.length_range, Nat.mul_comm]

private theorem xnorGates_getElem_block (n i rem : ℕ) (hi : i < n) (hrem : rem < 7) :
    (xnorGates n)[7 * i + rem]'(by rw [xnorGates_length]; omega) =
      (xnorBlock n i)[rem]'(by rw [xnorBlock_length]; exact hrem) := by
  unfold xnorGates
  have hblen : ((List.range n).flatMap (xnorBlock n)).length = n * 7 := by
    rw [length_flatMap_const _ _ 7 (fun _ _ ↦ rfl), List.length_range]
  rw [List.getElem_append_left (by omega)]
  rw [getElem_flatMap_const _ _ 7 (by omega) (fun _ _ ↦ rfl)]
  have hd : (7 * i + rem) / 7 = i := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, add_zero]
  have hm : (7 * i + rem) % 7 = rem := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  simp only [hd, hm, List.getElem_range]

private theorem xnorGates_getElem_chain (n k : ℕ) (hk : k < n - 1) :
    (xnorGates n)[7 * n + k]'(by rw [xnorGates_length]; omega) =
      .prod (if k = 0 then 6 else 7 * n + k - 1) (7 * (k + 1) + 6) := by
  unfold xnorGates xnorChain
  have hblen : ((List.range n).flatMap (xnorBlock n)).length = 7 * n := by
    rw [length_flatMap_const _ _ 7 (fun _ _ ↦ rfl), List.length_range, Nat.mul_comm]
  rw [List.getElem_append_right (by omega)]
  simp only [hblen, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]

private theorem xnorGates_wf (n : ℕ) (hn : 0 < n) :
    BoolCircuitDAG.IsWellFormed (n + n) (xnorGates n) := by
  have hne_g : xnorGates n ≠ [] := fun he ↦ by
    have := congrArg List.length he; rw [xnorGates_length, List.length_nil] at this; omega
  refine ⟨hne_g, fun u ↦ ?_⟩
  rw [List.get_eq_getElem]
  by_cases hlt : u.1 < 7 * n
  · set i := u.1 / 7
    have hi : i < n := by omega
    have hrem : u.1 % 7 < 7 := Nat.mod_lt u.1 (by omega)
    have hu : 7 * i + u.1 % 7 = u.1 := by omega
    have hgu : (xnorGates n)[u.1] =
        (xnorBlock n i)[u.1 % 7]'(by rw [xnorBlock_length]; exact hrem) := by
      have h0 := xnorGates_getElem_block n i (u.1 % 7) hi hrem
      simp only [hu] at h0; exact h0
    rw [hgu]
    generalize hrem_eq : u.1 % 7 = rem at hrem hu ⊢
    rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [xnorBlock, List.getElem_cons_zero, List.getElem_cons_succ,
        BoolGate.isWellFormed_lit_iff, BoolGate.isWellFormed_prod_iff,
        BoolGate.isWellFormed_sum_iff]
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · refine ⟨by simp, fun c hc ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> omega
  · set k := u.1 - 7 * n
    have hk : k < n - 1 := by have := xnorGates_length n; have := u.2; omega
    have hu : u.1 = 7 * n + k := by omega
    have hgu : (xnorGates n)[u.1] =
        .prod (if k = 0 then 6 else 7 * n + k - 1) (7 * (k + 1) + 6) := by
      simpa [hu] using xnorGates_getElem_chain n k hk
    rw [hgu, BoolGate.isWellFormed_prod_iff]
    split_ifs <;> omega

private theorem xnorGates_block_props (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : i < n) :
    let C := BoolCircuitDAG.toAlgCircuit (n + n) (xnorGates n) (xnorGates_wf n hn)
    have hlt6 : 7 * i + 6 < (xnorGates n).length := by rw [xnorGates_length]; omega
    C.scope ⟨7 * i + 2, by omega⟩ = ({⟨i, by omega⟩, ⟨n + i, by omega⟩} : Finset (Fin (n + n))) ∧
    C.scope ⟨7 * i + 5, by omega⟩ = ({⟨i, by omega⟩, ⟨n + i, by omega⟩} : Finset (Fin (n + n))) ∧
    C.scope ⟨7 * i + 6, hlt6⟩ = ({⟨i, by omega⟩, ⟨n + i, by omega⟩} : Finset (Fin (n + n))) ∧
    (∀ x, C.eval ⟨7 * i + 2, by omega⟩ x =
      if x ⟨i, by omega⟩ = true ∧ x ⟨n + i, by omega⟩ = true then 1 else 0) ∧
    (∀ x, C.eval ⟨7 * i + 5, by omega⟩ x =
      if x ⟨i, by omega⟩ = false ∧ x ⟨n + i, by omega⟩ = false then 1 else 0) ∧
    (∀ x, C.eval ⟨7 * i + 6, hlt6⟩ x =
      if x ⟨i, by omega⟩ = x ⟨n + i, by omega⟩ then 1 else 0) := by
  classical
  have hwf := xnorGates_wf n hn
  set C := BoolCircuitDAG.toAlgCircuit (n + n) (xnorGates n) hwf
  have hlen := xnorGates_length n
  have hg0 : (xnorGates n).get ⟨7 * i + 0, by omega⟩ = .lit i true := by
    rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 0 hi (by omega)
  have hg1 : (xnorGates n).get ⟨7 * i + 1, by omega⟩ = .lit (n + i) true := by
    rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 1 hi (by omega)
  have hg2 : (xnorGates n).get ⟨7 * i + 2, by omega⟩ = .prod (7 * i) (7 * i + 1) := by
    rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 2 hi (by omega)
  have hg3 : (xnorGates n).get ⟨7 * i + 3, by omega⟩ = .lit i false := by
    rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 3 hi (by omega)
  have hg4 : (xnorGates n).get ⟨7 * i + 4, by omega⟩ = .lit (n + i) false := by
    rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 4 hi (by omega)
  have hg5 : (xnorGates n).get ⟨7 * i + 5, by omega⟩ = .prod (7 * i + 3) (7 * i + 4) := by
    rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 5 hi (by omega)
  have hg6 : (xnorGates n).get ⟨7 * i + 6, by omega⟩ = .sum [7 * i + 2, 7 * i + 5] := by
    rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 6 hi (by omega)
  have hs0 : C.scope ⟨7 * i, by omega⟩ = {⟨i, by omega⟩} :=
    BoolCircuitDAG.toAlgCircuit_scope_lit hwf (by simpa using hg0) (by omega)
  have hs1 : C.scope ⟨7 * i + 1, by omega⟩ = {⟨n + i, by omega⟩} :=
    BoolCircuitDAG.toAlgCircuit_scope_lit hwf hg1 (by omega)
  have hs2 : C.scope ⟨7 * i + 2, by omega⟩ = {⟨i, by omega⟩, ⟨n + i, by omega⟩} := by
    rw [BoolCircuitDAG.toAlgCircuit_scope_prod hwf hg2 (by omega) (by omega), hs0, hs1]; rfl
  have hs3 : C.scope ⟨7 * i + 3, by omega⟩ = {⟨i, by omega⟩} :=
    BoolCircuitDAG.toAlgCircuit_scope_lit hwf hg3 (by omega)
  have hs4 : C.scope ⟨7 * i + 4, by omega⟩ = {⟨n + i, by omega⟩} :=
    BoolCircuitDAG.toAlgCircuit_scope_lit hwf hg4 (by omega)
  have hs5 : C.scope ⟨7 * i + 5, by omega⟩ = {⟨i, by omega⟩, ⟨n + i, by omega⟩} := by
    rw [BoolCircuitDAG.toAlgCircuit_scope_prod hwf hg5 (by omega) (by omega), hs3, hs4]; rfl
  obtain ⟨cs6, hne6, hmap6, hk6⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hg6
  have hcs6 : cs6 = [⟨7 * i + 2, by omega⟩, ⟨7 * i + 5, by omega⟩] := by
    match cs6 with
    | [] | [_] | _ :: _ :: _ :: _ => simp at hmap6
    | [a, b] =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap6
      simp only [List.cons.injEq, Fin.ext_iff, and_true]; exact ⟨by omega, by omega⟩
  subst hcs6
  have hs6 : C.scope ⟨7 * i + 6, by omega⟩ = {⟨i, by omega⟩, ⟨n + i, by omega⟩} := by
    rw [C.scope_sum hk6]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty,
      hs2, hs5, Finset.union_idempotent]
  have he2 : ∀ x, C.eval ⟨7 * i + 2, by omega⟩ x =
      if x ⟨i, by omega⟩ = true ∧ x ⟨n + i, by omega⟩ = true then 1 else 0 := fun x ↦ by
    rw [BoolCircuitDAG.toAlgCircuit_eval_prod hwf hg2 (by omega) (by omega) x,
      BoolCircuitDAG.toAlgCircuit_eval_lit hwf (by simpa using hg0) (by omega) x,
      BoolCircuitDAG.toAlgCircuit_eval_lit hwf hg1 (by omega) x]
    cases x ⟨i, by omega⟩ <;> cases x ⟨n + i, by omega⟩ <;> simp
  have he5 : ∀ x, C.eval ⟨7 * i + 5, by omega⟩ x =
      if x ⟨i, by omega⟩ = false ∧ x ⟨n + i, by omega⟩ = false then 1 else 0 := fun x ↦ by
    rw [BoolCircuitDAG.toAlgCircuit_eval_prod hwf hg5 (by omega) (by omega) x,
      BoolCircuitDAG.toAlgCircuit_eval_lit hwf hg3 (by omega) x,
      BoolCircuitDAG.toAlgCircuit_eval_lit hwf hg4 (by omega) x]
    cases x ⟨i, by omega⟩ <;> cases x ⟨n + i, by omega⟩ <;> simp
  have he6 : ∀ x, C.eval ⟨7 * i + 6, by omega⟩ x =
      if x ⟨i, by omega⟩ = x ⟨n + i, by omega⟩ then 1 else 0 := fun x ↦ by
    rw [C.eval_sum hk6]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, he2 x, he5 x]
    cases x ⟨i, by omega⟩ <;> cases x ⟨n + i, by omega⟩ <;> simp
  exact ⟨hs2, hs5, hs6, he2, he5, he6⟩

private theorem xnorGates_chain_props (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n - 1) :
    let C := BoolCircuitDAG.toAlgCircuit (n + n) (xnorGates n) (xnorGates_wf n hn)
    have hlt : 7 * n + k < (xnorGates n).length := by rw [xnorGates_length]; omega
    C.scope ⟨7 * n + k, hlt⟩ =
      (Finset.univ.filter fun v : Fin (n + n) ↦ v.1 ≤ k + 1 ∨ (n ≤ v.1 ∧ v.1 ≤ n + k + 1)) ∧
    ∀ x, C.eval ⟨7 * n + k, hlt⟩ x =
      if ∀ i ≤ k + 1, ∀ (hi : i < n + n) (hni : n + i < n + n), x ⟨i, hi⟩ = x ⟨n + i, hni⟩
      then 1 else 0 := by
  classical
  have hwf := xnorGates_wf n hn
  set C := BoolCircuitDAG.toAlgCircuit (n + n) (xnorGates n) hwf
  have hlen := xnorGates_length n
  induction k with
  | zero =>
    have hg : (xnorGates n).get ⟨7 * n + 0, by omega⟩ = .prod 6 (7 * 1 + 6) := by
      rw [List.get_eq_getElem]; simpa using xnorGates_getElem_chain n 0 hk
    have hb0 := xnorGates_block_props n hn 0 (by omega)
    have hb1 := xnorGates_block_props n hn 1 (by omega)
    constructor
    · rw [BoolCircuitDAG.toAlgCircuit_scope_prod hwf hg (by omega) (by omega), hb0.2.2.1,
        hb1.2.2.1]
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    · intro x
      rw [BoolCircuitDAG.toAlgCircuit_eval_prod hwf hg (by omega) (by omega) x, hb0.2.2.2.2.2 x,
        hb1.2.2.2.2.2 x]
      have hiff : (x ⟨0, by omega⟩ = x ⟨n + 0, by omega⟩ ∧
            x ⟨1, by omega⟩ = x ⟨n + 1, by omega⟩) ↔
          ∀ i ≤ 0 + 1, ∀ (hi : i < n + n) (hni : n + i < n + n), x ⟨i, hi⟩ = x ⟨n + i, hni⟩ := by
        constructor
        · rintro ⟨h0, h1⟩ i hi _ _
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact h0
          · exact h1
        · intro h
          exact ⟨h 0 (by omega) (by omega) (by omega), h 1 (by omega) (by omega) (by omega)⟩
      by_cases h0 : x ⟨0, by omega⟩ = x ⟨n + 0, by omega⟩
      · by_cases h1 : x ⟨1, by omega⟩ = x ⟨n + 1, by omega⟩
        · rw [ite_eq_left h0, ite_eq_left h1, mul_one, ite_eq_left (hiff.mp ⟨h0, h1⟩)]
        · rw [ite_eq_left h0, ite_eq_right h1, mul_zero,
            ite_eq_right (fun h ↦ h1 (hiff.mpr h).2)]
      · rw [ite_eq_right h0, zero_mul, ite_eq_right (fun h ↦ h0 (hiff.mpr h).1)]
  | succ k ih =>
    have hih := ih (by omega)
    have hg : (xnorGates n).get ⟨7 * n + (k + 1), by omega⟩ =
        .prod (7 * n + k) (7 * (k + 2) + 6) := by
      rw [List.get_eq_getElem]
      have h1 := xnorGates_getElem_chain n (k + 1) hk
      simpa only [Nat.succ_ne_zero, ↓reduceIte,
        show 7 * n + (k + 1) - 1 = 7 * n + k by omega,
        show k + 1 + 1 = k + 2 by omega] using h1
    have hbk := xnorGates_block_props n hn (k + 2) (by omega)
    constructor
    · rw [BoolCircuitDAG.toAlgCircuit_scope_prod hwf hg (by omega) (by omega), hih.1, hbk.2.2.1]
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    · intro x
      rw [BoolCircuitDAG.toAlgCircuit_eval_prod hwf hg (by omega) (by omega) x, hih.2 x,
        hbk.2.2.2.2.2 x]
      have hiff :
          ((∀ i ≤ k + 1, ∀ (hi : i < n + n) (hni : n + i < n + n), x ⟨i, hi⟩ = x ⟨n + i, hni⟩) ∧
            x ⟨k + 2, by omega⟩ = x ⟨n + (k + 2), by omega⟩) ↔
          ∀ i ≤ k + 1 + 1, ∀ (hi : i < n + n) (hni : n + i < n + n),
            x ⟨i, hi⟩ = x ⟨n + i, hni⟩ := by
        constructor
        · rintro ⟨h1, h2⟩ i hi _ _
          rcases Nat.eq_or_lt_of_le hi with rfl | hlt
          · exact h2
          · exact h1 i (by omega) (by omega) (by omega)
        · intro h
          exact ⟨fun i hi _ _ ↦ h i (by omega) (by omega) (by omega),
            h (k + 2) (by omega) (by omega) (by omega)⟩
      by_cases h1 : ∀ i ≤ k + 1, ∀ (hi : i < n + n) (hni : n + i < n + n),
          x ⟨i, hi⟩ = x ⟨n + i, hni⟩
      · by_cases h2 : x ⟨k + 2, by omega⟩ = x ⟨n + (k + 2), by omega⟩
        · rw [ite_eq_left h1, ite_eq_left h2, mul_one, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
        · rw [ite_eq_left h1, ite_eq_right h2, mul_zero,
            ite_eq_right (fun h ↦ h2 (hiff.mpr h).2)]
      · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 (hiff.mpr h).1)]

private theorem xnorGates_root_eval (n : ℕ) (hn : 0 < n) (x : Fin (n + n) → Bool) :
    (BoolCircuitDAG.toAlgCircuit (n + n) (xnorGates n) (xnorGates_wf n hn)).evalRoot x =
      if ∀ i : Fin n, x ⟨i.1, by omega⟩ = x ⟨n + i.1, by omega⟩ then 1 else 0 := by
  classical
  have hwf := xnorGates_wf n hn
  set C := BoolCircuitDAG.toAlgCircuit (n + n) (xnorGates n) hwf
  rw [AlgCircuit.evalRoot_eq]
  have hlen := xnorGates_length n
  by_cases hn1 : n = 1
  · subst hn1
    have hroot : C.root = ⟨7 * 0 + 6, by omega⟩ := Fin.ext (by
      dsimp only; rw [BoolCircuitDAG.toAlgCircuit_root_val, hlen])
    rw [hroot, (xnorGates_block_props 1 (by omega) 0 (by omega)).2.2.2.2.2 x]
    have hiff : (x ⟨0, by omega⟩ = x ⟨1 + 0, by omega⟩) ↔
        ∀ i : Fin 1, x ⟨i.1, by omega⟩ = x ⟨1 + i.1, by omega⟩ :=
      ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
    by_cases h0 : x ⟨0, by omega⟩ = x ⟨1 + 0, by omega⟩
    · rw [ite_eq_left h0, ite_eq_left (hiff.mp h0)]
    · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 (hiff.mpr h))]
  · have hk : n - 2 < n - 1 := by omega
    have hroot : C.root = ⟨7 * n + (n - 2), by omega⟩ := Fin.ext (by
      dsimp only; rw [BoolCircuitDAG.toAlgCircuit_root_val, hlen]; omega)
    rw [hroot, (xnorGates_chain_props n hn (n - 2) hk).2 x]
    have hiff :
        (∀ i ≤ n - 2 + 1, ∀ (hi : i < n + n) (hni : n + i < n + n), x ⟨i, hi⟩ = x ⟨n + i, hni⟩) ↔
        ∀ i : Fin n, x ⟨i.1, by omega⟩ = x ⟨n + i.1, by omega⟩ :=
      ⟨fun h i ↦ h i.1 (by omega) (by omega) (by omega),
       fun h i hi _ _ ↦ h ⟨i, by omega⟩⟩
    by_cases h0 : ∀ i : Fin n, x ⟨i.1, by omega⟩ = x ⟨n + i.1, by omega⟩
    · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0]
    · rw [ite_eq_right (fun h ↦ h0 (hiff.mp h)), ite_eq_right h0]

/-- Polynomial-time reduction from a Number Partition list `ks` to a `TwoAMCXDetInstance`
following `main.tex:1488-1495`. -/
@[expose] def partToTwoAMCXDet (ks : List ℕ) : TwoAMCXDetInstance :=
  if ks.length = 0 then
    { numX := 0, numY := 1, gates := [.lit 0 true], weightsX := [], weightsY := [((0, 1), (1, 1))] }
  else if 2 * (ks.sum >>> 1) ≠ ks.sum then
    { numX := 0, numY := 1, gates := [.lit 0 true], weightsX := [], weightsY := [((0, 1), (0, 1))] }
  else
    { numX := ks.length
      numY := ks.length
      gates := xnorGates ks.length
      weightsX := List.replicate ks.length (1, 1)
      weightsY := ks.map fun k ↦ ((0, 1), (k, ks.sum >>> 1)) }

private theorem lit_unit_valid (wy : (ℕ × ℕ) × (ℕ × ℕ)) :
    (TwoAMCXDetInstance.mk 0 1 [.lit 0 true] [] [wy]).Valid := by
  have hwf : BoolCircuitDAG.IsWellFormed (0 + 1) [.lit 0 true] :=
    ⟨by simp, fun u ↦ by
      have : u = ⟨0, by simp⟩ := Fin.ext (by have hu : u.1 < 1 := u.2; dsimp only; omega)
      subst this; exact BoolGate.isWellFormed_lit_iff.mpr (by omega)⟩
  set C := BoolCircuitDAG.toAlgCircuit (0 + 1) [.lit 0 true] hwf
  have hgu : ([BoolGate.lit 0 true] : List BoolGate).get ⟨0, by simp⟩ = .lit 0 true := rfl
  obtain ⟨s0, d0, hk0⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu
  have honly : ∀ u : Fin ([BoolGate.lit 0 true] : List BoolGate).length, u = ⟨0, by simp⟩ :=
    fun u ↦ Fin.ext (by have hu : u.1 < 1 := u.2; dsimp only; omega)
  refine
    { wf := hwf
      weightsX_len := rfl
      weightsY_len := rfl
      reachable := by
        rw [AlgCircuit.isReachable_iff]; intro u
        rw [honly u]
        have hroot : (⟨0, by simp⟩ : Fin ([BoolGate.lit 0 true] : List BoolGate).length) = C.root :=
          Fin.ext (by rw [BoolCircuitDAG.toAlgCircuit_root_val]; simp)
        rw [hroot]; exact AlgCircuit.Reachable.root
      smooth := by
        rw [AlgCircuit.isSmooth_iff]; intro u cs hne hku
        rw [honly u, hk0] at hku; cases hku
      decomposable := by
        rw [AlgCircuit.isDecomposable_iff]; intro u a b hku
        rw [honly u, hk0] at hku; cases hku
      univariate := BoolCircuitDAG.toAlgCircuit_isUnivariate _ _ hwf
      deterministic := by
        rw [AlgCircuit.isDeterministic_iff, AlgCircuit.isXDeterministic_iff]
        intro u cs hne hku; rw [honly u, hk0] at hku; cases hku
      nodeDeterministic := by
        rw [AlgCircuit.isNodeDeterministic_iff]; intro u cs hne hku
        rw [honly u, hk0] at hku; cases hku
      xDeterministic := by
        rw [AlgCircuit.isXDeterministic_iff]; intro u cs hne hku
        rw [honly u, hk0] at hku; cases hku
      vars_eq := by
        rw [AlgCircuit.vars_eq]
        have hroot : C.root = ⟨0, by simp⟩ :=
          Fin.ext (by rw [BoolCircuitDAG.toAlgCircuit_root_val]; simp)
        rw [hroot, BoolCircuitDAG.toAlgCircuit_scope_lit hwf hgu (by omega)]
        ext v; simp [Fin.ext_iff] }

/-- Every instance produced by `partToTwoAMCXDet` satisfies `TwoAMCXDetInstance.Valid`
(well-formed, reachable, smooth, decomposable, univariate, deterministic, node-deterministic,
`X`-deterministic, spanning `Finset.univ`). -/
theorem partToTwoAMCXDet_valid (ks : List ℕ) : (partToTwoAMCXDet ks).Valid := by
  unfold partToTwoAMCXDet
  by_cases h0 : ks.length = 0
  · simp only [h0, ↓reduceIte]; exact lit_unit_valid _
  · by_cases hodd : 2 * (ks.sum >>> 1) ≠ ks.sum
    · rw [ite_eq_right h0, ite_eq_left hodd]; exact lit_unit_valid _
    · rw [ite_eq_right h0, ite_eq_right hodd]
      set n := ks.length
      have hn : 0 < n := Nat.pos_of_ne_zero h0
      have hwf := xnorGates_wf n hn
      set C := BoolCircuitDAG.toAlgCircuit (n + n) (xnorGates n) hwf
      have hlen := xnorGates_length n
      have hreach_chain : ∀ k (hk : k < n - 1), C.Reachable ⟨7 * n + k, by omega⟩ := by
        intro k hk
        have hdown : ∀ d, k + d < n - 1 → C.Reachable ⟨7 * n + (n - 2 - d), by omega⟩ := by
          intro d
          induction d with
          | zero =>
            intro _
            have hroot : (⟨7 * n + (n - 2 - 0), by omega⟩ : Fin (xnorGates n).length) = C.root :=
              Fin.ext (by dsimp only; rw [BoolCircuitDAG.toAlgCircuit_root_val, hlen]; omega)
            rw [hroot]; exact AlgCircuit.Reachable.root
          | succ d ih =>
            intro hkd
            have hprev := ih (by omega)
            have hidx : 0 < n - 2 - d := by omega
            have hg : (xnorGates n).get ⟨7 * n + (n - 2 - d), by omega⟩ =
                .prod (7 * n + (n - 2 - d) - 1) (7 * ((n - 2 - d) + 1) + 6) := by
              rw [List.get_eq_getElem]
              have h1 := xnorGates_getElem_chain n (n - 2 - d) (by omega)
              simpa only [show n - 2 - d ≠ 0 by omega, ↓reduceIte] using h1
            obtain ⟨hl', _, hkp⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hg
            have hL := AlgCircuit.Reachable.prod_left hprev hkp
            have heq : (⟨7 * n + (n - 2 - d) - 1, hl'⟩ : Fin (xnorGates n).length) =
                ⟨7 * n + (n - 2 - (d + 1)), by omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [heq] at hL
        have hr := hdown (n - 2 - k) (by omega)
        have heq : (⟨7 * n + (n - 2 - (n - 2 - k)), by omega⟩ : Fin (xnorGates n).length) =
            ⟨7 * n + k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [heq] at hr
      have hreach_top : ∀ i (hi : i < n), C.Reachable ⟨7 * i + 6, by omega⟩ := by
        intro i hi
        by_cases hn1 : n = 1
        · have hi0 : i = 0 := by omega
          subst hi0
          have hroot : (⟨7 * 0 + 6, by omega⟩ : Fin (xnorGates n).length) = C.root :=
            Fin.ext (by dsimp only; rw [BoolCircuitDAG.toAlgCircuit_root_val, hlen]; omega)
          rw [hroot]; exact AlgCircuit.Reachable.root
        · by_cases hi0 : i = 0
          · subst hi0
            have hch := hreach_chain 0 (by omega)
            have hg : (xnorGates n).get ⟨7 * n + 0, by omega⟩ = .prod 6 (7 * 1 + 6) := by
              rw [List.get_eq_getElem]; simpa using xnorGates_getElem_chain n 0 (by omega)
            obtain ⟨hl', _, hkp⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hg
            exact AlgCircuit.Reachable.prod_left hch hkp
          · have hch := hreach_chain (i - 1) (by omega)
            have hg : (xnorGates n).get ⟨7 * n + (i - 1), by omega⟩ =
                .prod (if i - 1 = 0 then 6 else 7 * n + (i - 1) - 1) (7 * i + 6) := by
              rw [List.get_eq_getElem]
              have h1 := xnorGates_getElem_chain n (i - 1) (by omega)
              have hi1 : i - 1 + 1 = i := by omega
              simpa only [hi1] using h1
            obtain ⟨_, hr', hkp⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hg
            exact AlgCircuit.Reachable.prod_right hch hkp
      have hC_reach : C.IsReachable := by
        rw [AlgCircuit.isReachable_iff]; intro u
        by_cases hlt : u.1 < 7 * n
        · set i := u.1 / 7
          set rem := u.1 % 7
          have hi : i < n := by omega
          have hr6 := hreach_top i hi
          have hg6 : (xnorGates n).get ⟨7 * i + 6, by omega⟩ = .sum [7 * i + 2, 7 * i + 5] := by
            rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 6 hi (by omega)
          obtain ⟨cs6, _, hmap6, hk6⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hg6
          have hcs6 : cs6 = [⟨7 * i + 2, by omega⟩, ⟨7 * i + 5, by omega⟩] := by
            match cs6 with
            | [] | [_] | _ :: _ :: _ :: _ => simp at hmap6
            | [a, b] =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap6
              simp only [List.cons.injEq, Fin.ext_iff, and_true]; exact ⟨by omega, by omega⟩
          subst hcs6
          have hr2 : C.Reachable ⟨7 * i + 2, by omega⟩ :=
            AlgCircuit.Reachable.sum hr6 hk6 (by simp)
          have hr5 : C.Reachable ⟨7 * i + 5, by omega⟩ :=
            AlgCircuit.Reachable.sum hr6 hk6 (by simp)
          have hg2 : (xnorGates n).get ⟨7 * i + 2, by omega⟩ = .prod (7 * i) (7 * i + 1) := by
            rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 2 hi (by omega)
          have hg5 : (xnorGates n).get ⟨7 * i + 5, by omega⟩ = .prod (7 * i + 3) (7 * i + 4) := by
            rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 5 hi (by omega)
          obtain ⟨_, _, hk2⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hg2
          obtain ⟨_, _, hk5⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hg5
          rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6
              by omega) with h0 | h1 | h2 | h3 | h4 | h5 | h6
          · have hu : u = ⟨7 * i, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hu]; exact AlgCircuit.Reachable.prod_left hr2 hk2
          · have hu : u = ⟨7 * i + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hu]; exact AlgCircuit.Reachable.prod_right hr2 hk2
          · have hu : u = ⟨7 * i + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [hu]
          · have hu : u = ⟨7 * i + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hu]; exact AlgCircuit.Reachable.prod_left hr5 hk5
          · have hu : u = ⟨7 * i + 4, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hu]; exact AlgCircuit.Reachable.prod_right hr5 hk5
          · have hu : u = ⟨7 * i + 5, by omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [hu]
          · have hu : u = ⟨7 * i + 6, by omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [hu]
        · have hu : u = ⟨7 * n + (u.1 - 7 * n), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hu]; exact hreach_chain (u.1 - 7 * n) (by omega)
      have hsum_only : ∀ u cs hne, C.kind u = .sum cs hne →
          ∃ (i : ℕ) (hi : i < n),
            u.1 = 7 * i + 6 ∧ cs = [⟨7 * i + 2, by omega⟩, ⟨7 * i + 5, by omega⟩] := by
        intro u cs hne hku
        by_cases hlt : u.1 < 7 * n
        · set i := u.1 / 7
          have hi : i < n := by omega
          have hrem : u.1 % 7 < 7 := Nat.mod_lt u.1 (by omega)
          have hu_eq : 7 * i + u.1 % 7 = u.1 := by omega
          have hgu : (xnorGates n).get u =
              (xnorBlock n i)[u.1 % 7]'(by rw [xnorBlock_length]; exact hrem) := by
            rw [List.get_eq_getElem]
            have h0 := xnorGates_getElem_block n i (u.1 % 7) hi hrem
            simp only [hu_eq] at h0; exact h0
          generalize hrem_def : u.1 % 7 = rem at hrem hu_eq hgu
          rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6
              by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu
            rw [hk] at hku; cases hku
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu
            rw [hk] at hku; cases hku
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu
            rw [hk] at hku; cases hku
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu
            rw [hk] at hku; cases hku
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu
            rw [hk] at hku; cases hku
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu
            rw [hk] at hku; cases hku
          · obtain ⟨cs', _, hmap, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hgu
            rw [hk] at hku; cases hku
            have hcs : cs = [⟨7 * i + 2, by omega⟩, ⟨7 * i + 5, by omega⟩] := by
              match cs with
              | [] | [_] | _ :: _ :: _ :: _ => simp at hmap
              | [a, b] =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                simp only [List.cons.injEq, Fin.ext_iff, and_true]; exact ⟨by omega, by omega⟩
            exact ⟨i, hi, by omega, hcs⟩
        · set k := u.1 - 7 * n
          have hk : k < n - 1 := by have := u.2; omega
          have hu_eq : 7 * n + k = u.1 := by omega
          have hgu : (xnorGates n).get u =
              .prod (if k = 0 then 6 else 7 * n + k - 1) (7 * (k + 1) + 6) := by
            rw [List.get_eq_getElem]
            have hch := xnorGates_getElem_chain n k hk
            simpa only [hu_eq] using hch
          obtain ⟨_, _, hkp⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu
          rw [hkp] at hku; cases hku
      have hC_sm : C.IsSmooth := by
        rw [AlgCircuit.isSmooth_iff]; intro u cs hne hku v hv w hw
        obtain ⟨i, hi, _, rfl⟩ := hsum_only u cs hne hku
        have hb := xnorGates_block_props n hn i hi
        dsimp only at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · rfl
        · rw [hb.1, hb.2.1]
        · rw [hb.1, hb.2.1]
        · rfl
      have hC_dec : C.IsDecomposable := by
        rw [AlgCircuit.isDecomposable_iff]; intro u a b hku
        by_cases hlt : u.1 < 7 * n
        · set i := u.1 / 7
          have hi : i < n := by omega
          have hrem : u.1 % 7 < 7 := Nat.mod_lt u.1 (by omega)
          have hu_eq : 7 * i + u.1 % 7 = u.1 := by omega
          have hgu : (xnorGates n).get u =
              (xnorBlock n i)[u.1 % 7]'(by rw [xnorBlock_length]; exact hrem) := by
            rw [List.get_eq_getElem]
            have h0 := xnorGates_getElem_block n i (u.1 % 7) hi hrem
            simp only [hu_eq] at h0; exact h0
          generalize hrem_def : u.1 % 7 = rem at hrem hu_eq hgu
          rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6
              by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu
            rw [hk] at hku; cases hku
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu
            rw [hk] at hku; cases hku
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu
            rw [hk] at hku; cases hku
            have hg0 : (xnorGates n).get ⟨7 * i, by omega⟩ = .lit i true := by
              rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 0 hi (by omega)
            have hg1 : (xnorGates n).get ⟨7 * i + 1, by omega⟩ = .lit (n + i) true := by
              rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 1 hi (by omega)
            rw [BoolCircuitDAG.toAlgCircuit_scope_lit hwf hg0 (by omega),
              BoolCircuitDAG.toAlgCircuit_scope_lit hwf hg1 (by omega), Finset.disjoint_singleton]
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu
            rw [hk] at hku; cases hku
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu
            rw [hk] at hku; cases hku
          · obtain ⟨_, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu
            rw [hk] at hku; cases hku
            have hg3 : (xnorGates n).get ⟨7 * i + 3, by omega⟩ = .lit i false := by
              rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 3 hi (by omega)
            have hg4 : (xnorGates n).get ⟨7 * i + 4, by omega⟩ = .lit (n + i) false := by
              rw [List.get_eq_getElem]; exact xnorGates_getElem_block n i 4 hi (by omega)
            rw [BoolCircuitDAG.toAlgCircuit_scope_lit hwf hg3 (by omega),
              BoolCircuitDAG.toAlgCircuit_scope_lit hwf hg4 (by omega), Finset.disjoint_singleton]
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          · obtain ⟨_, _, _, hk⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hgu
            rw [hk] at hku; cases hku
        · set k := u.1 - 7 * n
          have hk : k < n - 1 := by have := u.2; omega
          have hgu : (xnorGates n).get u =
              .prod (if k = 0 then 6 else 7 * n + k - 1) (7 * (k + 1) + 6) := by
            rw [List.get_eq_getElem]
            simpa [show u.1 = 7 * n + k by omega] using xnorGates_getElem_chain n k hk
          obtain ⟨hl', hr', hkp⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu
          rw [hkp] at hku; cases hku
          have hR := (xnorGates_block_props n hn (k + 1) (by omega)).2.2.1
          rw [hR]
          by_cases hk0 : k = 0
          · have hL : C.scope ⟨if k = 0 then 6 else 7 * n + k - 1, hl'⟩ =
                {⟨0, by omega⟩, ⟨n + 0, by omega⟩} := by
              have heq : (⟨if k = 0 then 6 else 7 * n + k - 1, hl'⟩ : Fin (xnorGates n).length) =
                  ⟨7 * 0 + 6, by omega⟩ := Fin.ext (by dsimp only; simp [hk0])
              rw [heq]; exact (xnorGates_block_props n hn 0 (by omega)).2.2.1
            rw [hL, Finset.disjoint_left]
            intro v hv1 hv2
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv1 hv2
            omega
          · have hL : C.scope ⟨if k = 0 then 6 else 7 * n + k - 1, hl'⟩ =
                Finset.univ.filter fun v : Fin (n + n) ↦
                  v.1 ≤ (k - 1) + 1 ∨ (n ≤ v.1 ∧ v.1 ≤ n + (k - 1) + 1) := by
              have heq : (⟨if k = 0 then 6 else 7 * n + k - 1, hl'⟩ : Fin (xnorGates n).length) =
                  ⟨7 * n + (k - 1), by omega⟩ :=
                Fin.ext (by dsimp only; simp only [hk0, ↓reduceIte]; omega)
              rw [heq]; exact (xnorGates_chain_props n hn (k - 1) (by omega)).1
            rw [hL, Finset.disjoint_left]
            intro v hv1 hv2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv2
            omega
      have hC_xdet : C.IsXDeterministic (Finset.univ.filter fun v : Fin (n + n) ↦ v.1 < n) := by
        rw [AlgCircuit.isXDeterministic_iff]
        intro u cs hne hku
        obtain ⟨i, hi, _, rfl⟩ := hsum_only u cs hne hku
        right
        have hb := xnorGates_block_props n hn i hi
        dsimp only at hb
        intro p q hpq y₁ y₂ hagree hp1
        have hp_cases : p.1 = 0 ∨ p.1 = 1 := by have := p.2; simp at this; omega
        have hq_cases : q.1 = 0 ∨ q.1 = 1 := by have := q.2; simp at this; omega
        have hi_mem : (⟨i, by omega⟩ : Fin (n + n)) ∈
            C.scope ([⟨7 * i + 2, by omega⟩, ⟨7 * i + 5, by omega⟩].get p) ∩
              (Finset.univ.filter fun v : Fin (n + n) ↦ v.1 < n) := by
          refine Finset.mem_inter.mpr ⟨?_, by simp [hi]⟩
          rw [List.get_eq_getElem]
          dsimp only [C]
          rcases hp_cases with hp0 | hp1'
          · simp only [hp0, List.getElem_cons_zero, hb.1, Finset.mem_insert, true_or]
          · simp only [hp1', List.getElem_cons_succ, List.getElem_cons_zero, hb.2.1,
              Finset.mem_insert, true_or]
        have hy_eq : y₁ ⟨i, by omega⟩ = y₂ ⟨i, by omega⟩ := hagree _ hi_mem
        rw [List.get_eq_getElem] at hp1 ⊢
        rcases hp_cases with hp0 | hp1' <;> rcases hq_cases with hq0 | hq1
        · exact (hpq (Fin.ext (by omega))).elim
        · simp only [hp0, hq1, List.getElem_cons_zero, List.getElem_cons_succ] at hp1 ⊢
          rw [hb.2.2.2.1 y₁] at hp1; rw [hb.2.2.2.2.1 y₂]
          by_cases h1 : y₁ ⟨i, by omega⟩ = true ∧ y₁ ⟨n + i, by omega⟩ = true
          · rw [← hy_eq, h1.1]; simp
          · rw [ite_eq_right h1] at hp1; exact (hp1 rfl).elim
        · simp only [hp1', hq0, List.getElem_cons_zero, List.getElem_cons_succ] at hp1 ⊢
          rw [hb.2.2.2.2.1 y₁] at hp1; rw [hb.2.2.2.1 y₂]
          by_cases h1 : y₁ ⟨i, by omega⟩ = false ∧ y₁ ⟨n + i, by omega⟩ = false
          · rw [← hy_eq, h1.1]; simp
          · rw [ite_eq_right h1] at hp1; exact (hp1 rfl).elim
        · exact (hpq (Fin.ext (by omega))).elim
      have hC_ndet : C.IsNodeDeterministic := by
        rw [AlgCircuit.isNodeDeterministic_iff]
        intro u cs hne hku p q hpq x hpx
        obtain ⟨i, hi, _, rfl⟩ := hsum_only u cs hne hku
        have hxdet := (AlgCircuit.isXDeterministic_iff C _).mp hC_xdet u _ hne hku
        rcases hxdet with hdisj | hdet
        · exfalso
          have hsc : C.scope u = {⟨i, by omega⟩, ⟨n + i, by omega⟩} := by
            rw [C.scope_sum hku]
            have hb := xnorGates_block_props n hn i hi
            dsimp only at hb
            dsimp only [C]
            simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
              Finset.union_empty, hb.1, hb.2.1, Finset.union_idempotent]
          have hmem : (⟨i, by omega⟩ : Fin (n + n)) ∈ C.scope u := by rw [hsc]; simp
          exact Finset.disjoint_left.mp hdisj hmem (by simp [hi])
        · exact hdet p q hpq x x (fun _ _ ↦ rfl) hpx
      have hC_vars : C.vars = Finset.univ := by
        rw [AlgCircuit.vars_eq]
        by_cases hn1 : n = 1
        · have hroot : C.root = ⟨7 * 0 + 6, by omega⟩ := Fin.ext (by
            dsimp only; rw [BoolCircuitDAG.toAlgCircuit_root_val, hlen]; omega)
          rw [hroot, (xnorGates_block_props n hn 0 (by omega)).2.2.1]
          ext v; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true,
            Fin.ext_iff]; omega
        · have hroot : C.root = ⟨7 * n + (n - 2), by omega⟩ := Fin.ext (by
            dsimp only; rw [BoolCircuitDAG.toAlgCircuit_root_val, hlen]; omega)
          rw [hroot, (xnorGates_chain_props n hn (n - 2) (by omega)).1]
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have hC_det : C.IsDeterministic := by
        rw [AlgCircuit.isDeterministic_iff, AlgCircuit.isXDeterministic_iff]
        intro u cs hne hku; right
        intro p q hpq y₁ y₂ hagree hp1
        have hsc : C.scope (cs.get q) = C.scope (cs.get p) :=
          (AlgCircuit.isSmooth_iff C).mp hC_sm u cs hne hku _ (List.get_mem _ _) _
            (List.get_mem _ _)
        have heq : C.eval (cs.get q) y₂ = C.eval (cs.get q) y₁ :=
          C.eval_congr _ fun v hv ↦ (hagree v (Finset.mem_inter.mpr
            ⟨hsc ▸ hv, hC_vars ▸ Finset.mem_univ v⟩)).symm
        rw [heq]
        exact (AlgCircuit.isNodeDeterministic_iff C).mp hC_ndet u cs hne hku p q hpq y₁ hp1
      exact
        { wf := hwf
          weightsX_len := List.length_replicate
          weightsY_len := List.length_map _
          reachable := hC_reach
          smooth := hC_sm
          decomposable := hC_dec
          univariate := BoolCircuitDAG.toAlgCircuit_isUnivariate _ _ hwf
          deterministic := hC_det
          nodeDeterministic := hC_ndet
          xDeterministic := hC_xdet
          vars_eq := hC_vars }

/-- Bundled valid `X`-deterministic 2AMC instance produced from a Number Partition list. -/
@[expose] def partToValidTwoAMCXDet (ks : List ℕ) : ValidTwoAMCXDetInstance :=
  ⟨partToTwoAMCXDet ks, partToTwoAMCXDet_valid ks⟩

private theorem lit_unit_eval (p : ℕ × ℕ)
    (hvalid : (TwoAMCXDetInstance.mk 0 1 [.lit 0 true] [] [((0, 1), p)]).Valid) :
    ValidTwoAMCXDetInstance.eval ⟨_, hvalid⟩ =
      xDetEqOneMap (MaxTropRat.ofRat ((p.1 : ℚ) / (p.2 : ℚ))) := by
  classical
  set inst : TwoAMCXDetInstance := TwoAMCXDetInstance.mk 0 1 [.lit 0 true] [] [((0, 1), p)]
  change ValidTwoAMCXDetInstance.eval ⟨inst, hvalid⟩ = _
  rw [ValidTwoAMCXDetInstance.eval_eq_sum]
  have hx_empty : inst.xVars = ∅ := by
    ext v; rw [inst.mem_xVars_iff]; simp [inst]
  have hy_univ : inst.yVars = {⟨0, by dsimp only [inst]; omega⟩} := by
    ext v; rw [inst.mem_yVars_iff]; simp [inst, Fin.ext_iff]
  have huniqX : Unique (Assign (fun _ : Fin (inst.numX + inst.numY) ↦ Bool) inst.xVars) := by
    refine ⟨⟨fun q ↦ (Finset.notMem_empty q.1 (hx_empty ▸ q.2)).elim⟩, fun f ↦ ?_⟩
    funext q; exact (Finset.notMem_empty q.1 (hx_empty ▸ q.2)).elim
  rw [Fintype.sum_unique]
  simp only [hx_empty, Finset.prod_empty, mul_one]
  congr 1
  let eY : Assign (fun _ : Fin (inst.numX + inst.numY) ↦ Bool) inst.yVars ≃ Bool :=
    { toFun := fun wY ↦ wY ⟨⟨0, by dsimp only [inst]; omega⟩, by rw [hy_univ]; simp⟩
      invFun := fun b _ ↦ b
      left_inv := fun wY ↦ by
        funext q
        have hq : q.1 = ⟨0, by dsimp only [inst]; omega⟩ := Fin.ext (by
          have := q.1.2; dsimp only [inst] at this ⊢; omega)
        have hq' : q = ⟨⟨0, by dsimp only [inst]; omega⟩, by rw [hy_univ]; simp⟩ := Subtype.ext hq
        rw [hq']
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv eY _ (fun b : Bool ↦
      supportMap (S := BoolSemiring) (S' := MaxTropRat) (if b = true then 1 else 0) *
        (if b then MaxTropRat.ofRat ((p.1 : ℚ) / (p.2 : ℚ))
         else MaxTropRat.ofRat ((0 : ℚ) / (1 : ℚ))))]
  · simp [supportMap_zero, supportMap_of_ne_zero BoolSemiring.one_ne_zero]
  · intro wY
    have hgu : ([BoolGate.lit 0 true] : List BoolGate).get ⟨0, by simp⟩ = .lit 0 true := rfl
    have hroot : (BoolCircuitDAG.toAlgCircuit (inst.numX + inst.numY) inst.gates hvalid.wf).root =
        ⟨0, by simp [inst]⟩ := Fin.ext (by rw [BoolCircuitDAG.toAlgCircuit_root_val]; simp [inst])
    have hprod_eq (wX : Assign (fun _ : Fin (inst.numX + inst.numY) ↦ Bool) inst.xVars) :
        (∏ x ∈ inst.yVars, inst.omegaY x (override (override (fun _ ↦ false) wX) wY x)) =
          inst.omegaY ⟨0, by dsimp only [inst]; omega⟩
            (override (override (fun _ ↦ false) wX) wY ⟨0, by dsimp only [inst]; omega⟩) := by
      calc
        _ = ∏ x ∈ ({⟨0, by dsimp only [inst]; omega⟩} : Finset (Fin (inst.numX + inst.numY))),
              inst.omegaY x (override (override (fun _ ↦ false) wX) wY x) :=
          Finset.prod_congr hy_univ fun _ _ ↦ rfl
        _ = _ := Finset.prod_singleton _ _
    rw [AlgCircuit.evalRoot_eq, hroot,
      BoolCircuitDAG.toAlgCircuit_eval_lit hvalid.wf hgu (by dsimp only [inst]; omega), hprod_eq]
    have hmem : (⟨0, by dsimp only [inst]; omega⟩ : Fin (inst.numX + inst.numY)) ∈ inst.yVars := by
      rw [hy_univ]; simp
    rw [override_mem _ _ hmem]
    rw [inst.omegaY_of_lt (by simp [inst])]
    have heqY : wY ⟨⟨0, by dsimp only [inst]; omega⟩, hmem⟩ = eY wY := rfl
    rw [heqY]
    cases eY wY <;> simp [inst]

/-- **Parsimonious correctness of `#PosNumberPartition → 2AMC` (`main.tex:1491-1495`)**:
for every list `ks` of positive integers, `(partToValidTwoAMCXDet ks.1).eval` equals
`sharpNumberPartition ks.1`. -/
theorem partToValidTwoAMCXDet_eval (ks : PosNumberPartition) :
    (partToValidTwoAMCXDet ks.1).eval = sharpNumberPartition ks.1 := by
  classical
  rcases ks with ⟨ks, hpos⟩
  by_cases h0 : ks.length = 0
  · have hnil : ks = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    have hinst : partToTwoAMCXDet [] =
        { numX := 0, numY := 1, gates := [.lit 0 true], weightsX := [],
          weightsY := [((0, 1), (1, 1))] } := rfl
    have hev : (partToValidTwoAMCXDet []).eval =
        xDetEqOneMap (MaxTropRat.ofRat ((1 : ℚ) / (1 : ℚ))) := lit_unit_eval (1, 1) _
    rw [hev, xDetEqOneMap_ofRat, sharpNumberPartition_nil]
    norm_num
  · by_cases hodd : 2 * (ks.sum >>> 1) ≠ ks.sum
    · have hinst : partToTwoAMCXDet ks =
          TwoAMCXDetInstance.mk 0 1 [.lit 0 true] [] [((0, 1), (0, 1))] := by
        unfold partToTwoAMCXDet; rw [ite_eq_right h0, ite_eq_left hodd]
      have hev : (partToValidTwoAMCXDet ks).eval =
          xDetEqOneMap (MaxTropRat.ofRat ((0 : ℚ) / (1 : ℚ))) := by
        have heq : partToValidTwoAMCXDet ks =
            ⟨TwoAMCXDetInstance.mk 0 1 [.lit 0 true] [] [((0, 1), (0, 1))],
              hinst ▸ partToTwoAMCXDet_valid ks⟩ := Subtype.ext hinst
        rw [heq]
        exact lit_unit_eval (0, 1) _
      rw [hev, xDetEqOneMap_ofRat, sharpNumberPartition_eq_zero_of_odd hodd]
      norm_num
    · push Not at hodd
      set n := ks.length
      have hn : 0 < n := Nat.pos_of_ne_zero h0
      set c := ks.sum >>> 1
      have hsum_pos : 0 < ks.sum := by
        have hmem : ks[0]'(hn) ∈ ks := List.getElem_mem hn
        have := hpos _ hmem
        have := List.le_sum_of_mem hmem
        omega
      have hc_pos : 0 < c := by omega
      have hinst : partToTwoAMCXDet ks =
          { numX := n, numY := n, gates := xnorGates n,
            weightsX := List.replicate n (1, 1),
            weightsY := ks.map fun k ↦ ((0, 1), (k, c)) } := by
        unfold partToTwoAMCXDet
        rw [ite_eq_right h0, ite_eq_right (not_not.mpr hodd)]
      have hsub : partToValidTwoAMCXDet ks =
          ⟨{ numX := n, numY := n, gates := xnorGates n,
             weightsX := List.replicate n (1, 1),
             weightsY := ks.map fun k ↦ ((0, 1), (k, c)) }, hinst ▸ partToTwoAMCXDet_valid ks⟩ :=
        Subtype.ext hinst
      rw [hsub, ValidTwoAMCXDetInstance.eval_eq_sum]
      set inst : TwoAMCXDetInstance :=
        { numX := n, numY := n, gates := xnorGates n,
          weightsX := List.replicate n (1, 1),
          weightsY := ks.map fun k ↦ ((0, 1), (k, c)) }
      set C := BoolCircuitDAG.toAlgCircuit (n + n) (xnorGates n)
        (hinst ▸ partToTwoAMCXDet_valid ks).wf
      have hwx_one : ∀ wX : Assign (fun _ : Fin (inst.numX + inst.numY) ↦ Bool) inst.xVars,
          (∏ i ∈ inst.xVars, inst.omegaX i (override (fun _ ↦ false) wX i)) = 1 := fun wX ↦ by
        refine Finset.prod_eq_one fun q hq ↦ ?_
        have hq_lt : q.1 < n := (inst.mem_xVars_iff q).mp hq
        rw [inst.omegaX_of_lt (by simp [inst, hq_lt])]
        dsimp only [inst]
        rw [List.getElem_replicate]
        cases override (fun _ ↦ false) wX q <;> rfl
      let eX : Assign (fun _ : Fin (inst.numX + inst.numY) ↦ Bool) inst.xVars ≃ Finset (Fin n) :=
        { toFun := fun wX ↦ Finset.univ.filter fun i : Fin n ↦
            wX ⟨⟨i.1, by dsimp only [inst]; omega⟩,
              (inst.mem_xVars_iff _).mpr (by dsimp only [inst]; exact i.2)⟩ = true
          invFun := fun S q ↦ decide ((⟨q.1.1, (inst.mem_xVars_iff q.1).mp q.2⟩ : Fin n) ∈ S)
          left_inv := fun wX ↦ by
            funext q
            dsimp only
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases wX q <;> decide
          right_inv := fun S ↦ by
            ext i; dsimp only; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq] }
      rw [sharpNumberPartition_eq_sum]
      refine Fintype.sum_equiv eX _ _ fun wX ↦ ?_
      rw [hwx_one wX, mul_one]
      let wY0 : Assign (fun _ : Fin (inst.numX + inst.numY) ↦ Bool) inst.yVars := fun q ↦
        wX ⟨⟨q.1.1 - n, by dsimp only [inst]; omega⟩,
          (inst.mem_xVars_iff _).mpr (by
            have hq2 := (inst.mem_yVars_iff q.1).mp q.2
            have hqlt := q.1.2
            dsimp only [inst] at hq2 hqlt ⊢; omega)⟩
      have hinner :
          (∑ wY : Assign (fun _ : Fin (inst.numX + inst.numY) ↦ Bool) inst.yVars,
            supportMap (S := BoolSemiring) (S' := MaxTropRat)
              (C.evalRoot (override (override (fun _ ↦ false) wX) wY)) *
              ∏ j ∈ inst.yVars, inst.omegaY j (override (override (fun _ ↦ false) wX) wY j)) =
          MaxTropRat.ofRat (((∑ i ∈ eX wX, ks.get i : ℕ) : ℚ) / (c : ℚ)) := by
        rw [Finset.sum_eq_single wY0]
        · have hev1 : C.evalRoot (override (override (fun _ ↦ false) wX) wY0) = 1 := by
            rw [xnorGates_root_eval n hn]
            refine ite_eq_left fun i ↦ ?_
            have hxi : (⟨i.1, by dsimp only [inst]; omega⟩ : Fin (inst.numX + inst.numY)) ∈
                inst.xVars := (inst.mem_xVars_iff _).mpr (by dsimp only [inst]; exact i.2)
            have hyi : (⟨n + i.1, by dsimp only [inst]; omega⟩ : Fin (inst.numX + inst.numY)) ∈
                inst.yVars := (inst.mem_yVars_iff _).mpr (by dsimp only [inst]; omega)
            have hnoty : (⟨i.1, by dsimp only [inst]; omega⟩ : Fin (inst.numX + inst.numY)) ∉
                inst.yVars := by
              rw [inst.mem_yVars_iff]; dsimp only [inst]; omega
            rw [override_not_mem _ _ hnoty, override_mem _ _ hxi, override_mem _ _ hyi]
            simp only [wY0]
            congr 1; exact Subtype.ext (Fin.ext (by dsimp only; omega))
          rw [hev1, supportMap_of_ne_zero BoolSemiring.one_ne_zero, one_mul]
          let eY : Fin n ↪ Fin (inst.numX + inst.numY) :=
            ⟨fun i ↦ ⟨n + i.1, by dsimp only [inst]; omega⟩, fun a b h ↦ Fin.ext (by
              have := congrArg Fin.val h; dsimp only at this; omega)⟩
          have hy_eq : inst.yVars = Finset.univ.map eY := by
            ext v
            rw [inst.mem_yVars_iff, Finset.mem_map]
            simp only [Finset.mem_univ, true_and]
            constructor
            · intro hv
              have hv2 := v.2; dsimp only [inst] at hv hv2
              exact ⟨⟨v.1 - n, by omega⟩, Fin.ext (by change n + (v.1 - n) = v.1; omega)⟩
            · rintro ⟨i, rfl⟩; change n ≤ n + i.1; omega
          have hprod_eq : (∏ j ∈ inst.yVars,
                inst.omegaY j (override (override (fun _ ↦ false) wX) wY0 j)) =
              ∏ i : Fin n,
                inst.omegaY (eY i) (override (override (fun _ ↦ false) wX) wY0 (eY i)) := by
            calc
              _ = ∏ j ∈ Finset.univ.map eY,
                    inst.omegaY j (override (override (fun _ ↦ false) wX) wY0 j) :=
                Finset.prod_congr hy_eq fun _ _ ↦ rfl
              _ = _ := Finset.prod_map _ eY _
          rw [hprod_eq]
          have hterm : ∀ i : Fin n,
              inst.omegaY (eY i) (override (override (fun _ ↦ false) wX) wY0 (eY i)) =
                MaxTropRat.ofRat (if i ∈ eX wX then (ks.get i : ℚ) / (c : ℚ) else 0) := fun i ↦ by
            have hyi : eY i ∈ inst.yVars := by
              rw [hy_eq]; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
            rw [override_mem _ _ hyi]
            have hval : (eY i).1 - n = i.1 := by change n + i.1 - n = i.1; omega
            have hxi : (⟨i.1, by dsimp only [inst]; omega⟩ : Fin (inst.numX + inst.numY)) ∈
                inst.xVars := (inst.mem_xVars_iff _).mpr (by dsimp only [inst]; exact i.2)
            have hmem : i ∈ eX wX ↔
                wX ⟨⟨i.1, by dsimp only [inst]; omega⟩, hxi⟩ = true := by
              simp [eX]
            have hwY0_eq : wY0 ⟨eY i, hyi⟩ =
                wX ⟨⟨i.1, by dsimp only [inst]; omega⟩, hxi⟩ := by
              dsimp only [wY0]
              congr 1; exact Subtype.ext (Fin.ext (by dsimp only; exact hval))
            rw [hwY0_eq, inst.omegaY_of_lt (by simp [inst, hval, n])]
            have hget : inst.weightsY[(eY i).1 - inst.numX]'(by simp [inst, hval, n]) =
                ((0, 1), (ks.get i, c)) := by
              dsimp only [inst]
              simp only [hval, List.getElem_map, List.get_eq_getElem]
            rw [hget]
            cases hb : wX ⟨⟨i.1, by dsimp only [inst]; omega⟩, hxi⟩
            · have hnmem : i ∉ eX wX := by rw [hmem, hb]; simp
              simp only [Bool.false_eq_true, ↓reduceIte, hnmem, Nat.cast_zero, zero_div]
            · have hmem' : i ∈ eX wX := hmem.mpr hb
              simp only [↓reduceIte, hmem']
          simp_rw [hterm]
          rw [MaxTropRat.finset_prod_ofRat, ← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun i : Fin n ↦ i ∈ eX wX) = eX wX := by
            ext i; simp
          rw [hfilt, ← Finset.sum_div, Nat.cast_sum]
        · intro wY _ hne
          have hev0 : C.evalRoot (override (override (fun _ ↦ false) wX) wY) = 0 := by
            rw [xnorGates_root_eval n hn]
            refine ite_eq_right fun hall ↦ hne ?_
            funext q
            have hq : n ≤ q.1.1 := (inst.mem_yVars_iff q.1).mp q.2
            set i : Fin n := ⟨q.1.1 - n, by
              have hq2 := q.1.2; dsimp only [inst] at hq2; omega⟩
            have hi_eq := hall i
            have hxi : (⟨i.1, by omega⟩ : Fin (n + n)) ∈ inst.xVars :=
              (inst.mem_xVars_iff _).mpr (by dsimp only [inst]; exact i.2)
            have hnoty : (⟨i.1, by omega⟩ : Fin (n + n)) ∉ inst.yVars := by
              rw [inst.mem_yVars_iff]; dsimp only [inst]; omega
            have hyi : (⟨n + i.1, by omega⟩ : Fin (n + n)) ∈ inst.yVars :=
              (inst.mem_yVars_iff _).mpr (by dsimp only [inst]; omega)
            rw [override_not_mem _ _ hnoty, override_mem _ _ hxi, override_mem _ _ hyi] at hi_eq
            have hq_eq : (⟨⟨n + i.1, by dsimp only [inst]; omega⟩, hyi⟩ : ↥inst.yVars) = q :=
              Subtype.ext (Fin.ext (by dsimp [i]; omega))
            rw [hq_eq] at hi_eq
            exact hi_eq.symm
          rw [hev0, supportMap_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ wY0)).elim
      rw [hinner, xDetEqOneMap_ofRat]
      have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc_pos)
      have hiff : (((∑ i ∈ eX wX, ks.get i : ℕ) : ℚ) / (c : ℚ) = 1) ↔
          2 * (∑ i ∈ eX wX, ks.get i) = ks.sum := by
        rw [div_eq_one_iff_eq hc_ne, Nat.cast_inj]
        omega
      by_cases hp : 2 * (∑ i ∈ eX wX, ks.get i) = ks.sum
      · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h ↦ hp (hiff.mp h)), ite_eq_right hp]

/-- **Bridge to the `ℝ≥0` probability-semiring formulation (`main.tex:1495`)**: on every
instance constructed by `partToValidTwoAMCXDet`, the `ℕ`-valued 2AMC value cast to `ℝ≥0` equals
the exact `ℝ≥0` 2AMC value with outer weights `ω ≡ 1` and `s ↦ (xDetEqOneMap s : ℝ≥0)`. -/
theorem partToTwoAMCXDet_eval_eq_nnreal (ks : List ℕ) :
    let inst := partToValidTwoAMCXDet ks
    let C := BoolCircuitDAG.toAlgCircuit (inst.1.numX + inst.1.numY) inst.1.gates inst.2.wf
    ((inst.eval : ℕ) : ℝ≥0) =
      twoAMCValue inst.1.xVars inst.1.yVars C.evalRoot inst.1.omegaY (fun _ _ ↦ (1 : ℝ≥0))
        (fun s ↦ (xDetEqOneMap s : ℝ≥0)) (fun _ ↦ false) := by
  classical
  set inst := partToValidTwoAMCXDet ks
  set C := BoolCircuitDAG.toAlgCircuit (inst.1.numX + inst.1.numY) inst.1.gates inst.2.wf
  dsimp only
  rw [ValidTwoAMCXDetInstance.eval_eq_sum, twoAMCValue_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun wX _ ↦ ?_
  have hwx_one : (∏ i ∈ inst.1.xVars, inst.1.omegaX i (override (fun _ ↦ false) wX i)) = 1 := by
    refine Finset.prod_eq_one fun q hq ↦ ?_
    have hq_lt : q.1 < inst.1.numX := (inst.1.mem_xVars_iff q).mp hq
    have hwx_list : inst.1.weightsX = List.replicate inst.1.numX (1, 1) := by
      unfold inst partToValidTwoAMCXDet partToTwoAMCXDet; split_ifs <;> rfl
    rw [inst.1.omegaX_of_lt (by rw [hwx_list, List.length_replicate]; exact hq_lt)]
    simp only [hwx_list, List.getElem_replicate]
    cases override (fun _ ↦ false) wX q <;> rfl
  rw [hwx_one, mul_one, Finset.prod_const_one, mul_one]

/-! ### 5. Polynomial-Time Computability, Theorem 10 & Non-Vacuity Witness -/

private theorem computableInPolyTime_xnorGates :
    ComputableInPolyTime xnorGates encUnary (encList encBoolGate) := by
  have hblock : ComputableInPolyTime (fun p : ℕ × ℕ ↦ xnorBlock p.1 p.2)
      (encPair encUnary encUnary) (encList encBoolGate) := by
    unfold xnorBlock
    have hp1 := ComputableInPolyTime.fst encUnary encUnary
    have hp2 := ComputableInPolyTime.snd encUnary encUnary
    have h7i := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 7) hp2
    have h7iB := ComputableInPolyTime.unary_to_binary.comp h7i
    have h7i1B := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' h7i (ComputableInPolyTime.const 1))
    have h7i2B := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' h7i (ComputableInPolyTime.const 2))
    have h7i3B := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' h7i (ComputableInPolyTime.const 3))
    have h7i4B := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' h7i (ComputableInPolyTime.const 4))
    have h7i5B := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' h7i (ComputableInPolyTime.const 5))
    have hiB := ComputableInPolyTime.unary_to_binary.comp hp2
    have hniB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hp1 hp2)
    have hg0 := computableInPolyTime_boolGate_lit.comp (hiB.prod (ComputableInPolyTime.const true))
    have hg1 := computableInPolyTime_boolGate_lit.comp (hniB.prod (ComputableInPolyTime.const true))
    have hg2 := computableInPolyTime_boolGate_prod.comp (h7iB.prod h7i1B)
    have hg3 := computableInPolyTime_boolGate_lit.comp (hiB.prod (ComputableInPolyTime.const false))
    have hg4 := computableInPolyTime_boolGate_lit.comp
      (hniB.prod (ComputableInPolyTime.const false))
    have hg5 := computableInPolyTime_boolGate_prod.comp (h7i3B.prod h7i4B)
    have hcs : ComputableInPolyTime (fun p : ℕ × ℕ ↦ [7 * p.2 + 2, 7 * p.2 + 5])
        (encPair encUnary encUnary) (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp (h7i2B.prod
        ((ComputableInPolyTime.cons encNat).comp (h7i5B.prod (ComputableInPolyTime.const []))))
    have hg6 := computableInPolyTime_boolGate_sum.comp hcs
    exact (ComputableInPolyTime.cons encBoolGate).comp (hg0.prod
      ((ComputableInPolyTime.cons encBoolGate).comp (hg1.prod
        ((ComputableInPolyTime.cons encBoolGate).comp (hg2.prod
          ((ComputableInPolyTime.cons encBoolGate).comp (hg3.prod
            ((ComputableInPolyTime.cons encBoolGate).comp (hg4.prod
              ((ComputableInPolyTime.cons encBoolGate).comp (hg5.prod
                ((ComputableInPolyTime.cons encBoolGate).comp
                  (hg6.prod (ComputableInPolyTime.const
                    (encOut := encList encBoolGate) []))))))))))))))
  have hblocks : ComputableInPolyTime (fun n : ℕ ↦ (List.range n).flatMap (xnorBlock n))
      encUnary (encList encBoolGate) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.unary_range' ComputableInPolyTime.id') hblock
  have hchain : ComputableInPolyTime xnorChain encUnary (encList encBoolGate) := by
    unfold xnorChain
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.unary_range'
        (ComputableInPolyTime.unary_sub' ComputableInPolyTime.id'
          (ComputableInPolyTime.const 1))) ?_
    have hp1 := ComputableInPolyTime.fst encUnary encUnary
    have hp2 := ComputableInPolyTime.snd encUnary encUnary
    have hk0 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.2 = 0))
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.decide_eq' hp2 (ComputableInPolyTime.const 0)
    have h7n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 7) hp1
    have hL1 := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' h7n hp2) (ComputableInPolyTime.const 1)
    have hLu : ComputableInPolyTime (fun p : ℕ × ℕ ↦ if p.2 = 0 then 6 else 7 * p.1 + p.2 - 1)
        (encPair encUnary encUnary) encUnary :=
      (hk0.ite' (ComputableInPolyTime.const (encOut := encUnary) 6) hL1).of_enc_eq fun p ↦
        congrArg encUnary (by by_cases h : p.2 = 0 <;> simp [h])
    have hL : ComputableInPolyTime (fun p : ℕ × ℕ ↦ if p.2 = 0 then 6 else 7 * p.1 + p.2 - 1)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hLu
    have hR : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 7 * (p.2 + 1) + 6)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 7)
            (ComputableInPolyTime.unary_add' hp2 (ComputableInPolyTime.const 1)))
          (ComputableInPolyTime.const 6))
    exact computableInPolyTime_boolGate_prod.comp (hL.prod hR)
  exact (ComputableInPolyTime.listAppend encBoolGate).comp (hblocks.prod hchain)

/-- The `#PosNumberPartition → 2AMC` reduction `partToValidTwoAMCXDet` runs in polynomial time. -/
theorem computableInPolyTime_partToValidTwoAMCXDet :
    ComputableInPolyTime (fun ks : PosNumberPartition ↦ partToValidTwoAMCXDet ks.1)
      encPosNumberPartition encValidTwoAMCXDetInstance := by
  have hlen : ComputableInPolyTime (fun ks : List ℕ ↦ ks.length) (encList encNat) encUnary :=
    ComputableInPolyTime.length_list encNat
  have hlenBin : ComputableInPolyTime (fun ks : List ℕ ↦ ks.length) (encList encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlen
  have hsum : ComputableInPolyTime (fun ks : List ℕ ↦ ks.sum) (encList encNat) encNat :=
    ComputableInPolyTime.binary_sum
  have hhalf : ComputableInPolyTime (fun ks : List ℕ ↦ ks.sum >>> 1) (encList encNat) encNat :=
    ComputableInPolyTime.binary_shiftRight' hsum (ComputableInPolyTime.const 1)
  have h0 : ComputableInPolyTime (fun ks : List ℕ ↦ decide (ks.length = 0))
      (encList encNat) encBool :=
    ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 0)
  have heven : ComputableInPolyTime (fun ks : List ℕ ↦ decide (2 * (ks.sum >>> 1) = ks.sum))
      (encList encNat) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hhalf) hsum
  have hgates := computableInPolyTime_xnorGates.comp hlen
  have hwx := ComputableInPolyTime.replicate hlen
    (ComputableInPolyTime.const (encOut := encPair encNat encNat) (1, 1))
  have hwy : ComputableInPolyTime (fun ks : List ℕ ↦ ks.map fun k ↦ ((0, 1), (k, ks.sum >>> 1)))
      (encList encNat) (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.mapWithInput ComputableInPolyTime.id' ?_
    have hp1 := ComputableInPolyTime.fst (encList encNat) encNat
    have hp2 := ComputableInPolyTime.snd (encList encNat) encNat
    exact (ComputableInPolyTime.const (0, 1)).prod (hp2.prod (hhalf.comp hp1))
  let encT := encPair (encPair encNat encNat)
    (encPair (encList encBoolGate)
      (encPair (encList (encPair encNat encNat))
        (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))))
  have hb0 : ComputableInPolyTime (fun _ : List ℕ ↦
      ((0, 1), ([BoolGate.lit 0 true], ([], [((0, 1), (1, 1))]))))
      (encList encNat) encT := ComputableInPolyTime.const _
  have hb1 : ComputableInPolyTime (fun _ : List ℕ ↦
      ((0, 1), ([BoolGate.lit 0 true], ([], [((0, 1), (0, 1))]))))
      (encList encNat) encT := ComputableInPolyTime.const _
  have hb2 : ComputableInPolyTime (fun ks : List ℕ ↦
      ((ks.length, ks.length), (xnorGates ks.length,
        (List.replicate ks.length (1, 1), ks.map fun k ↦ ((0, 1), (k, ks.sum >>> 1))))))
      (encList encNat) encT :=
    (hlenBin.prod hlenBin).prod (hgates.prod (hwx.prod hwy))
  have hinner := heven.ite' hb2 hb1
  have htuple := h0.ite' hb0 hinner
  have hval : ComputableInPolyTime (fun ks : PosNumberPartition ↦ ks.1)
      encPosNumberPartition (encList encNat) :=
    (ComputableInPolyTime.id' (encIn := encPosNumberPartition)).of_enc_eq fun _ ↦ rfl
  refine (htuple.comp hval).of_enc_eq fun ks ↦ ?_
  rw [show encValidTwoAMCXDetInstance (partToValidTwoAMCXDet ks.1) =
      encT (partToTwoAMCXDet ks.1).toTuple from rfl]
  congr 1
  unfold partToTwoAMCXDet
  dsimp only [Function.comp_apply]
  by_cases hc0 : ks.1.length = 0
  · simp only [hc0, decide_true, ↓reduceIte, TwoAMCXDetInstance.toTuple_mk]
  · by_cases hco : 2 * (ks.1.sum >>> 1) = ks.1.sum
    · simp only [hc0, hco, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, ne_eq,
        not_true_eq_false, TwoAMCXDetInstance.toTuple_mk]
    · simp only [hc0, hco, decide_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true,
        TwoAMCXDetInstance.toTuple_mk]

/-- **Theorem 10 (`main.tex:1483-1496`) — `#P`-Hardness of 2AMC with `X`-Determinism**:
Computing the exact 2AMC value is `#P`-hard (under polynomial-time metric reductions,
`Cslib.Complexity.SharpPMetricHard`), even when restricted to univariate Boolean circuits that are
reachable, smooth, decomposable, deterministic, node-deterministic, and `X`-deterministic, paired
with the fixed constant-time elementwise transformation `xDetEqOneMap (s ↦ ⟦s = 1⟧)` from the
rational max-tropical semiring `MaxTropRat` to `ℕ`. -/
theorem twoAMC_xDet_sharpPMetricHard :
    SharpPMetricHard encValidTwoAMCXDetInstance encNat ValidTwoAMCXDetInstance.eval := by
  have hred : ParsimoniousReducible encPosNumberPartition encValidTwoAMCXDetInstance
      (fun ks ↦ sharpNumberPartition ks.1) ValidTwoAMCXDetInstance.eval :=
    ⟨fun ks ↦ partToValidTwoAMCXDet ks.1, computableInPolyTime_partToValidTwoAMCXDet,
      fun ks ↦ (partToValidTwoAMCXDet_eval ks).symm⟩
  exact sharpPosNumberPartition_sharpPMetricHard.trans hred.metricReducible

/-- Non-vacuity witness for Theorem 10: on the positive integer list `ks = [1, 2, 3]` (whose
partitions are `{1, 2}` and `{3}`, giving count `2`), `partToValidTwoAMCXDet [1, 2, 3]` produces
a valid reachable, smooth, decomposable, univariate, deterministic, node-deterministic,
`X`-deterministic circuit with `numX = 3`, `numY = 3`, and exact 2AMC value `2`. -/
theorem witness_twoAMC_xDet_valid :
    let ks : PosNumberPartition := ⟨[1, 2, 3], by simp⟩
    let inst := partToValidTwoAMCXDet ks.1
    inst.1.numX = 3 ∧ inst.1.numY = 3 ∧ inst.eval = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · rw [partToValidTwoAMCXDet_eval ⟨[1, 2, 3], by simp⟩]
    decide

end Papers.arxiv_2412_05481
