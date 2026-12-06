module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19152.QuantumGates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barenco Linear-Depth Multi-Controlled Gates

This module constructs Barenco's linear-depth elementary 1-qubit and 2-qubit gate decompositions
for multi-controlled `X` (`mcxGates`) using dirty ancillas and multi-controlled `1`-parameter
unitaries `C^n(U θ)` (`mcRotGates`) using one clean ancilla qubit (`≤ 40 n + 46` gates),
built on `QuantumGates.lean`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix
open Complex

namespace Papers.arxiv_2411_19152

/-! ### Barenco Linear-Depth Multi-Controlled `X` and `R_y` / `R_z` Gates -/

private noncomputable def halfLadderGates {q : ℕ} : (k : ℕ) → (ctrls : Fin (k + 2) → Fin q) →
    (ancs : Fin k → Fin q) → (out : Fin q) →
    Function.Injective ctrls → Function.Injective ancs →
    (∀ i j, ctrls i ≠ ancs j) → (∀ i, ctrls i ≠ out) → (∀ j, ancs j ≠ out) →
    List (ElemGate q)
  | 0, ctrls, _, out, hc, _, _, hco, _ =>
      toffoliGates (ctrls 0) (ctrls 1) out (hc.ne (by decide)) (hco 0) (hco 1)
  | k + 1, ctrls, ancs, out, hc, ha, hca, hco, hao =>
      let c_last := ctrls (Fin.last (k + 2))
      let a_last := ancs (Fin.last k)
      let T := toffoliGates c_last a_last out (hca _ _) (hco _) (hao _)
      let H := halfLadderGates k (Fin.init ctrls) (Fin.init ancs) a_last
        (show Function.Injective (Fin.init ctrls) from
          hc.comp (Fin.castSucc_injective (n := k + 2)))
        (show Function.Injective (Fin.init ancs) from
          ha.comp (Fin.castSucc_injective (n := k)))
        (show ∀ i j, Fin.init ctrls i ≠ Fin.init ancs j from fun i j ↦ hca _ _)
        (show ∀ i, Fin.init ctrls i ≠ a_last from fun i h ↦ hca i.castSucc (Fin.last k) h)
        (show ∀ j, Fin.init ancs j ≠ a_last from fun j h ↦ (Fin.castSucc_ne_last j) (ha h))
      T ++ H ++ T

private lemma halfLadderGates_length {q : ℕ} (k : ℕ) (ctrls : Fin (k + 2) → Fin q)
    (ancs : Fin k → Fin q) (out : Fin q)
    (hc : Function.Injective ctrls) (ha : Function.Injective ancs)
    (hca : ∀ i j, ctrls i ≠ ancs j) (hco : ∀ i, ctrls i ≠ out) (hao : ∀ j, ancs j ≠ out) :
    (halfLadderGates k ctrls ancs out hc ha hca hco hao).length = 10 * k + 5 := by
  induction k generalizing out with
  | zero => simp [halfLadderGates, toffoliGates_length]
  | succ k ih =>
    simp only [halfLadderGates, List.length_append, toffoliGates_length]
    rw [ih (Fin.init ctrls) (Fin.init ancs) (ancs (Fin.last k))]
    omega

private def halfLadderFun {q : ℕ} : (k : ℕ) → (ctrls : Fin (k + 2) → Fin q) →
    (ancs : Fin k → Fin q) → (out : Fin q) → Fin (2 ^ q) → Fin (2 ^ q)
  | 0, ctrls, _, out, s =>
      if bitsEquiv q s (ctrls 0) = 1 ∧ bitsEquiv q s (ctrls 1) = 1 then flipBit s out else s
  | k + 1, ctrls, ancs, out, s =>
      let c_last := ctrls (Fin.last (k + 2))
      let a_last := ancs (Fin.last k)
      let t1 := if bitsEquiv q s c_last = 1 ∧ bitsEquiv q s a_last = 1 then
        flipBit s out else s
      let t2 := halfLadderFun k (Fin.init ctrls) (Fin.init ancs) a_last t1
      if bitsEquiv q t2 c_last = 1 ∧ bitsEquiv q t2 a_last = 1 then flipBit t2 out else t2

private lemma halfLadderGates_mulVec {q : ℕ} (k : ℕ) (ctrls : Fin (k + 2) → Fin q)
    (ancs : Fin k → Fin q) (out : Fin q)
    (hc : Function.Injective ctrls) (ha : Function.Injective ancs)
    (hca : ∀ i j, ctrls i ≠ ancs j) (hco : ∀ i, ctrls i ≠ out) (hao : ∀ j, ancs j ≠ out)
    (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((evalGateList (halfLadderGates k ctrls ancs out hc ha hca hco hao)).mulVec v) r =
      v (halfLadderFun k ctrls ancs out r) := by
  induction k generalizing out v r with
  | zero => exact toffoliGates_mulVec _ _ _ _ _ _ v r
  | succ k ih =>
    simp only [halfLadderGates, evalGateList_append, ← Matrix.mulVec_mulVec]
    rw [toffoliGates_mulVec]
    split_ifs with h1
    · rw [ih (Fin.init ctrls) (Fin.init ancs) (ancs (Fin.last k)), toffoliGates_mulVec]
      dsimp only [halfLadderFun]
      simp [h1]
    · rw [ih (Fin.init ctrls) (Fin.init ancs) (ancs (Fin.last k)), toffoliGates_mulVec]
      dsimp only [halfLadderFun]
      simp [h1]

private lemma halfLadderFun_invol {q : ℕ} (k : ℕ) (ctrls : Fin (k + 2) → Fin q)
    (ancs : Fin k → Fin q) (out : Fin q)
    (hc : Function.Injective ctrls) (ha : Function.Injective ancs)
    (hca : ∀ i j, ctrls i ≠ ancs j) (hco : ∀ i, ctrls i ≠ out) (hao : ∀ j, ancs j ≠ out)
    (s : Fin (2 ^ q)) :
    halfLadderFun k ctrls ancs out (halfLadderFun k ctrls ancs out s) = s := by
  induction k generalizing out s with
  | zero =>
    dsimp only [halfLadderFun]
    by_cases h1 : bitsEquiv q s (ctrls 0) = 1 ∧ bitsEquiv q s (ctrls 1) = 1
    · simp only [eq_true h1, ↓reduceIte]
      have h1' : bitsEquiv q (flipBit s out) (ctrls 0) = 1 ∧
          bitsEquiv q (flipBit s out) (ctrls 1) = 1 := by
        rw [bitsEquiv_flipBit_of_ne s (hco 0), bitsEquiv_flipBit_of_ne s (hco 1)]; exact h1
      simp only [eq_true h1', ↓reduceIte, flipBit_flipBit]
    · simp only [eq_false h1, ↓reduceIte]
  | succ k ih =>
    dsimp only [halfLadderFun]
    let c_last := ctrls (Fin.last (k + 2))
    let a_last := ancs (Fin.last k)
    let T (x : Fin (2 ^ q)) : Fin (2 ^ q) :=
      if bitsEquiv q x c_last = 1 ∧ bitsEquiv q x a_last = 1 then flipBit x out else x
    have hT_invol : ∀ x, T (T x) = x := fun x ↦ by
      dsimp only [T]
      by_cases h1 : bitsEquiv q x c_last = 1 ∧ bitsEquiv q x a_last = 1
      · simp only [eq_true h1, ↓reduceIte]
        have h1' : bitsEquiv q (flipBit x out) c_last = 1 ∧
            bitsEquiv q (flipBit x out) a_last = 1 := by
          rw [bitsEquiv_flipBit_of_ne x (hco _), bitsEquiv_flipBit_of_ne x (hao _)]; exact h1
        simp only [eq_true h1', ↓reduceIte, flipBit_flipBit]
      · simp only [eq_false h1, ↓reduceIte]
    change T (halfLadderFun k (Fin.init ctrls) (Fin.init ancs) a_last
      (T (T (halfLadderFun k (Fin.init ctrls) (Fin.init ancs) a_last (T s))))) = s
    rw [hT_invol, ih (Fin.init ctrls) (Fin.init ancs) a_last
      (hc.comp (Fin.castSucc_injective (n := k + 2)))
      (ha.comp (Fin.castSucc_injective (n := k)))
      (fun i j ↦ hca _ _) (fun i h ↦ hca i.castSucc (Fin.last k) h)
      (fun j h ↦ (Fin.castSucc_ne_last j) (ha h)), hT_invol]

private lemma halfLadderFun_bit_other {q : ℕ} (k : ℕ) (ctrls : Fin (k + 2) → Fin q)
    (ancs : Fin k → Fin q) (out : Fin q) (s : Fin (2 ^ q))
    {x : Fin q} (hx_a : ∀ j, x ≠ ancs j) (hx_o : x ≠ out) :
    bitsEquiv q (halfLadderFun k ctrls ancs out s) x = bitsEquiv q s x := by
  induction k generalizing out s with
  | zero =>
    dsimp only [halfLadderFun]
    split_ifs
    · exact bitsEquiv_flipBit_of_ne s hx_o
    · rfl
  | succ k ih =>
    dsimp only [halfLadderFun]
    let t1 := if bitsEquiv q s (ctrls (Fin.last (k + 2))) = 1 ∧
        bitsEquiv q s (ancs (Fin.last k)) = 1 then flipBit s out else s
    have h1 : bitsEquiv q t1 x = bitsEquiv q s x := by
      dsimp only [t1]
      split_ifs
      · exact bitsEquiv_flipBit_of_ne s hx_o
      · rfl
    have h2 : bitsEquiv q (halfLadderFun k (Fin.init ctrls) (Fin.init ancs)
        (ancs (Fin.last k)) t1) x = bitsEquiv q s x := by
      rw [ih (Fin.init ctrls) (Fin.init ancs) (ancs (Fin.last k)) t1
        (fun j ↦ hx_a j.castSucc) (hx_a (Fin.last k)), h1]
    change bitsEquiv q (if bitsEquiv q (halfLadderFun k (Fin.init ctrls) (Fin.init ancs)
        (ancs (Fin.last k)) t1) (ctrls (Fin.last (k + 2))) = 1 ∧
        bitsEquiv q (halfLadderFun k (Fin.init ctrls) (Fin.init ancs)
        (ancs (Fin.last k)) t1) (ancs (Fin.last k)) = 1 then
      flipBit (halfLadderFun k (Fin.init ctrls) (Fin.init ancs) (ancs (Fin.last k)) t1) out
      else halfLadderFun k (Fin.init ctrls) (Fin.init ancs) (ancs (Fin.last k)) t1) x = _
    split_ifs
    · rw [bitsEquiv_flipBit_of_ne _ hx_o, h2]
    · exact h2

private lemma halfLadderFun_flipBit_other {q : ℕ} (k : ℕ) (ctrls : Fin (k + 2) → Fin q)
    (ancs : Fin k → Fin q) (out : Fin q) (s : Fin (2 ^ q))
    {x : Fin q} (hx_c : ∀ i, x ≠ ctrls i) (hx_a : ∀ j, x ≠ ancs j) (hx_o : x ≠ out) :
    halfLadderFun k ctrls ancs out (flipBit s x) =
      flipBit (halfLadderFun k ctrls ancs out s) x := by
  induction k generalizing out s with
  | zero =>
    dsimp only [halfLadderFun]
    have h0 : bitsEquiv q (flipBit s x) (ctrls 0) = bitsEquiv q s (ctrls 0) :=
      bitsEquiv_flipBit_of_ne s (hx_c 0).symm
    have h1 : bitsEquiv q (flipBit s x) (ctrls 1) = bitsEquiv q s (ctrls 1) :=
      bitsEquiv_flipBit_of_ne s (hx_c 1).symm
    rw [h0, h1]
    split_ifs
    · exact flipBit_comm s hx_o.symm
    · rfl
  | succ k ih =>
    dsimp only [halfLadderFun]
    let c_last := ctrls (Fin.last (k + 2))
    let a_last := ancs (Fin.last k)
    let T (z : Fin (2 ^ q)) : Fin (2 ^ q) :=
      if bitsEquiv q z c_last = 1 ∧ bitsEquiv q z a_last = 1 then flipBit z out else z
    have hT_flip : ∀ z, T (flipBit z x) = flipBit (T z) x := fun z ↦ by
      dsimp only [T]
      rw [bitsEquiv_flipBit_of_ne z (hx_c _).symm, bitsEquiv_flipBit_of_ne z (hx_a _).symm]
      split_ifs
      · exact flipBit_comm z hx_o.symm
      · rfl
    change T (halfLadderFun k (Fin.init ctrls) (Fin.init ancs) a_last (T (flipBit s x))) =
      flipBit (T (halfLadderFun k (Fin.init ctrls) (Fin.init ancs) a_last (T s))) x
    rw [hT_flip, ih (Fin.init ctrls) (Fin.init ancs) a_last (T s)
      (fun i ↦ hx_c _) (fun j ↦ hx_a _) (hx_a (Fin.last k)), hT_flip]

private lemma halfLadderFun_bit_out {q : ℕ} (k : ℕ) (ctrls : Fin (k + 2) → Fin q)
    (ancs : Fin k → Fin q) (out : Fin q)
    (hc : Function.Injective ctrls) (ha : Function.Injective ancs)
    (hca : ∀ i j, ctrls i ≠ ancs j) (hco : ∀ i, ctrls i ≠ out) (hao : ∀ j, ancs j ≠ out)
    (s : Fin (2 ^ q)) :
    bitsEquiv q (halfLadderFun k ctrls ancs out s) out =
      if ∀ i : Fin (k + 2), bitsEquiv q s (ctrls i) = 1 then
        1 - bitsEquiv q s out
      else bitsEquiv q s out := by
  induction k generalizing out s with
  | zero =>
    dsimp only [halfLadderFun]
    have hiff : (bitsEquiv q s (ctrls 0) = 1 ∧ bitsEquiv q s (ctrls 1) = 1) ↔
        ∀ i : Fin 2, bitsEquiv q s (ctrls i) = 1 := by
      constructor
      · intro ⟨h0, h1⟩ i; fin_cases i <;> assumption
      · intro h; exact ⟨h 0, h 1⟩
    simp only [hiff]
    split_ifs <;> simp
  | succ k ih =>
    dsimp only [halfLadderFun]
    let c_last := ctrls (Fin.last (k + 2))
    let a_last := ancs (Fin.last k)
    let t1 := if bitsEquiv q s c_last = 1 ∧ bitsEquiv q s a_last = 1 then flipBit s out else s
    let t2 := halfLadderFun k (Fin.init ctrls) (Fin.init ancs) a_last t1
    have h_out_t2 : bitsEquiv q t2 out = bitsEquiv q t1 out :=
      halfLadderFun_bit_other k (Fin.init ctrls) (Fin.init ancs) a_last t1
        (fun j ↦ (hao j.castSucc).symm) (hao (Fin.last k)).symm
    have h_cl_t2 : bitsEquiv q t2 c_last = bitsEquiv q s c_last := by
      have h1 : bitsEquiv q t1 c_last = bitsEquiv q s c_last := by
        dsimp only [t1]; split_ifs
        · exact bitsEquiv_flipBit_of_ne s (hco _)
        · rfl
      rw [← h1]
      exact halfLadderFun_bit_other k (Fin.init ctrls) (Fin.init ancs) a_last t1
        (fun j ↦ hca _ _) (hca _ _)
    have h_al_t2 : bitsEquiv q t2 a_last =
        if ∀ i : Fin (k + 2), bitsEquiv q s (Fin.init ctrls i) = 1 then
          1 - bitsEquiv q s a_last
        else bitsEquiv q s a_last := by
      have h1 : bitsEquiv q t1 a_last = bitsEquiv q s a_last := by
        dsimp only [t1]; split_ifs
        · exact bitsEquiv_flipBit_of_ne s (hao _)
        · rfl
      have h_init : ∀ i : Fin (k + 2),
          bitsEquiv q t1 (Fin.init ctrls i) = bitsEquiv q s (Fin.init ctrls i) := fun i ↦ by
        dsimp only [t1]; split_ifs
        · exact bitsEquiv_flipBit_of_ne s (hco _)
        · rfl
      rw [ih (Fin.init ctrls) (Fin.init ancs) a_last
        (hc.comp (Fin.castSucc_injective (n := k + 2)))
        (ha.comp (Fin.castSucc_injective (n := k)))
        (fun i j ↦ hca _ _) (fun i h ↦ hca i.castSucc (Fin.last k) h)
        (fun j h ↦ (Fin.castSucc_ne_last j) (ha h)) t1]
      simp_rw [h1, h_init]
    have hall_iff : (∀ i : Fin (k + 3), bitsEquiv q s (ctrls i) = 1) ↔
        (bitsEquiv q s c_last = 1 ∧ ∀ i : Fin (k + 2), bitsEquiv q s (Fin.init ctrls i) = 1) := by
      constructor
      · intro h; exact ⟨h (Fin.last (k + 2)), fun i ↦ h i.castSucc⟩
      · rintro ⟨hl, hi⟩ i
        refine Fin.lastCases hl hi i
    change bitsEquiv q (if bitsEquiv q t2 c_last = 1 ∧ bitsEquiv q t2 a_last = 1 then
      flipBit t2 out else t2) out = _
    simp only [hall_iff]
    rw [h_cl_t2, h_al_t2]
    by_cases hcl : bitsEquiv q s c_last = 1
    · simp only [hcl, true_and]
      by_cases hinit : ∀ i : Fin (k + 2), bitsEquiv q s (Fin.init ctrls i) = 1
      · simp only [eq_true hinit, ↓reduceIte]
        rcases fin2_cases (bitsEquiv q s a_last) with hal | hal
        · simp [t1, hcl, hal, h_out_t2]
        · simp [t1, hcl, hal, h_out_t2]
      · simp only [eq_false hinit, ↓reduceIte]
        by_cases hal : bitsEquiv q s a_last = 1
        · simp [t1, hcl, hal, h_out_t2]
        · simp [t1, hcl, hal, h_out_t2]
    · simp [t1, hcl, h_out_t2]

/-- Barenco linear-depth multi-controlled `X` gate on `k` controls using `k - 2` dirty
ancilla qubits (`≤ 20 * k + 1` elementary gates). -/
noncomputable def mcxGates {q : ℕ} : (k : ℕ) → (ctrls : Fin k → Fin q) →
    (ancs : Fin (k - 2) → Fin q) → (tgt : Fin q) →
    Function.Injective ctrls → Function.Injective ancs →
    (∀ i j, ctrls i ≠ ancs j) → (∀ i, ctrls i ≠ tgt) → (∀ j, ancs j ≠ tgt) →
    List (ElemGate q)
  | 0, _, _, tgt, _, _, _, _, _ => [ElemGate.single tgt pauliXU]
  | 1, ctrls, _, tgt, _, _, _, hct, _ => [cnotGate (ctrls 0) tgt (hct 0)]
  | 2, ctrls, _, tgt, hc, _, _, hct, _ =>
      toffoliGates (ctrls 0) (ctrls 1) tgt (hc.ne (by decide)) (hct 0) (hct 1)
  | k + 3, ctrls, ancs, tgt, hc, ha, hca, hct, hat =>
      let c_last := ctrls (Fin.last (k + 2))
      let a_last := ancs (Fin.last k)
      let T := toffoliGates c_last a_last tgt (hca _ _) (hct _) (hat _)
      let H := halfLadderGates k (Fin.init ctrls) (Fin.init ancs) a_last
        (show Function.Injective (Fin.init ctrls) from
          hc.comp (Fin.castSucc_injective (n := k + 2)))
        (show Function.Injective (Fin.init ancs) from ha.comp (Fin.castSucc_injective (n := k)))
        (show ∀ i j, Fin.init ctrls i ≠ Fin.init ancs j from fun i j ↦ hca _ _)
        (show ∀ i, Fin.init ctrls i ≠ a_last from fun i h ↦ hca i.castSucc (Fin.last k) h)
        (show ∀ j, Fin.init ancs j ≠ a_last from fun j h ↦ (Fin.castSucc_ne_last j) (ha h))
      T ++ H ++ T ++ H

theorem mcxGates_length {q : ℕ} (k : ℕ) (ctrls : Fin k → Fin q)
    (ancs : Fin (k - 2) → Fin q) (tgt : Fin q)
    (hc : Function.Injective ctrls) (ha : Function.Injective ancs)
    (hca : ∀ i j, ctrls i ≠ ancs j) (hct : ∀ i, ctrls i ≠ tgt) (hat : ∀ j, ancs j ≠ tgt) :
    (mcxGates k ctrls ancs tgt hc ha hca hct hat).length ≤ 20 * k + 1 := by
  rcases k with _ | _ | _ | k
  · simp [mcxGates]
  · simp [mcxGates]
  · simp [mcxGates, toffoliGates_length]
  · simp only [mcxGates, List.length_append, toffoliGates_length, halfLadderGates_length]
    omega

theorem mcxGates_mulVec {q : ℕ} (k : ℕ) (ctrls : Fin k → Fin q)
    (ancs : Fin (k - 2) → Fin q) (tgt : Fin q)
    (hc : Function.Injective ctrls) (ha : Function.Injective ancs)
    (hca : ∀ i j, ctrls i ≠ ancs j) (hct : ∀ i, ctrls i ≠ tgt) (hat : ∀ j, ancs j ≠ tgt)
    (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((evalGateList (mcxGates k ctrls ancs tgt hc ha hca hct hat)).mulVec v) r =
      v (if ∀ i : Fin k, bitsEquiv q r (ctrls i) = 1 then flipBit r tgt else r) := by
  rcases k with _ | _ | _ | k
  · simp [mcxGates, pauliX_mulVec]
  · simp only [mcxGates, evalGateList_cons, evalGateList_nil, Matrix.mul_one, cnotGate_mulVec]
    congr 1; simp [Fin.forall_fin_one]
  · simp only [mcxGates, toffoliGates_mulVec]
    congr 1; simp [Fin.forall_fin_two]
  · simp only [mcxGates, evalGateList_append, ← Matrix.mulVec_mulVec]
    let c_last := ctrls (Fin.last (k + 2))
    let a_last := ancs (Fin.last k)
    let hc_init : Function.Injective (Fin.init ctrls) :=
      hc.comp (Fin.castSucc_injective (n := k + 2))
    let ha_init : Function.Injective (Fin.init ancs) :=
      ha.comp (Fin.castSucc_injective (n := k))
    let hca_init : ∀ i j, Fin.init ctrls i ≠ Fin.init ancs j := fun i j ↦ hca _ _
    let hco_init : ∀ i, Fin.init ctrls i ≠ a_last := fun i h ↦ hca i.castSucc (Fin.last k) h
    let hao_init : ∀ j, Fin.init ancs j ≠ a_last := fun j h ↦ (Fin.castSucc_ne_last j) (ha h)
    let hFun := halfLadderFun k (Fin.init ctrls) (Fin.init ancs) a_last
    have hFun_invol : ∀ s, hFun (hFun s) = s :=
      halfLadderFun_invol k (Fin.init ctrls) (Fin.init ancs) a_last hc_init ha_init hca_init
        hco_init hao_init
    have hFun_flip : ∀ s, hFun (flipBit s tgt) = flipBit (hFun s) tgt := fun s ↦
      halfLadderFun_flipBit_other k (Fin.init ctrls) (Fin.init ancs) a_last s
        (fun i ↦ (hct _).symm) (fun j ↦ (hat _).symm) (hat (Fin.last k)).symm
    have hFun_cl : ∀ s, bitsEquiv q (hFun s) c_last = bitsEquiv q s c_last := fun s ↦
      halfLadderFun_bit_other k (Fin.init ctrls) (Fin.init ancs) a_last s
        (fun j ↦ hca (Fin.last (k + 2)) j.castSucc) (hca (Fin.last (k + 2)) (Fin.last k))
    have hFun_al : ∀ s, bitsEquiv q (hFun s) a_last =
        if ∀ i : Fin (k + 2), bitsEquiv q s (Fin.init ctrls i) = 1 then
          1 - bitsEquiv q s a_last
        else bitsEquiv q s a_last :=
      halfLadderFun_bit_out k (Fin.init ctrls) (Fin.init ancs) a_last hc_init ha_init hca_init
        hco_init hao_init
    rw [toffoliGates_mulVec]
    by_cases h1 : bitsEquiv q r (ctrls (Fin.last (k + 2))) = 1 ∧
        bitsEquiv q r (ancs (Fin.last k)) = 1
    · simp only [eq_true h1, ↓reduceIte]
      rw [halfLadderGates_mulVec, toffoliGates_mulVec, halfLadderGates_mulVec]
      change v (hFun (if bitsEquiv q (hFun (flipBit r tgt)) c_last = 1 ∧
          bitsEquiv q (hFun (flipBit r tgt)) a_last = 1 then
          flipBit (hFun (flipBit r tgt)) tgt else hFun (flipBit r tgt))) = _
      have h1' : bitsEquiv q (hFun (flipBit r tgt)) c_last = 1 := by
        rw [hFun_cl, bitsEquiv_flipBit_of_ne r (hct _)]; exact h1.1
      have h_al' : bitsEquiv q (hFun (flipBit r tgt)) a_last =
          if ∀ i : Fin (k + 2), bitsEquiv q r (Fin.init ctrls i) = 1 then
            1 - bitsEquiv q r a_last
          else bitsEquiv q r a_last := by
        rw [hFun_al, bitsEquiv_flipBit_of_ne r (hat _)]
        have h_eq : (∀ i : Fin (k + 2), bitsEquiv q (flipBit r tgt) (Fin.init ctrls i) = 1) ↔
            ∀ i : Fin (k + 2), bitsEquiv q r (Fin.init ctrls i) = 1 :=
          forall_congr' fun i ↦ by
            dsimp only [Fin.init]; rw [bitsEquiv_flipBit_of_ne r (hct _)]
        simp only [h_eq]
        dsimp only [a_last]
      by_cases hinit : ∀ i : Fin (k + 2), bitsEquiv q r (Fin.init ctrls i) = 1
      · have hal0 : bitsEquiv q (hFun (flipBit r tgt)) a_last = 0 := by
          rw [h_al']; simp only [eq_true hinit, ↓reduceIte]; rw [h1.2]; rfl
        have hall : ∀ i : Fin (k + 3), bitsEquiv q r (ctrls i) = 1 :=
          Fin.lastCases h1.1 hinit
        rw [hal0]
        simp only [zero_ne_one, and_false, ↓reduceIte, hFun_flip, hFun_invol, eq_true hall]
      · have hal1 : bitsEquiv q (hFun (flipBit r tgt)) a_last = 1 := by
          rw [h_al']; simp only [eq_false hinit, ↓reduceIte]; exact h1.2
        have hnot : ¬ ∀ i : Fin (k + 3), bitsEquiv q r (ctrls i) = 1 :=
          fun hall ↦ hinit fun i ↦ hall i.castSucc
        rw [h1', hal1]
        simp only [and_self, ↓reduceIte, hFun_flip, flipBit_flipBit, hFun_invol, eq_false hnot]
    · simp only [eq_false h1, ↓reduceIte]
      rw [halfLadderGates_mulVec, toffoliGates_mulVec, halfLadderGates_mulVec]
      change v (hFun (if bitsEquiv q (hFun r) c_last = 1 ∧ bitsEquiv q (hFun r) a_last = 1 then
          flipBit (hFun r) tgt else hFun r)) = _
      rw [hFun_cl, hFun_al]
      by_cases hcl : bitsEquiv q r c_last = 1
      · have hal_ne : bitsEquiv q r a_last ≠ 1 := fun ha1 ↦ h1 ⟨hcl, ha1⟩
        have hal0 : bitsEquiv q r a_last = 0 := by
          rcases fin2_cases (bitsEquiv q r a_last) with h | h <;> simp_all
        by_cases hinit : ∀ i : Fin (k + 2), bitsEquiv q r (Fin.init ctrls i) = 1
        · have hall : ∀ i : Fin (k + 3), bitsEquiv q r (ctrls i) = 1 :=
            Fin.lastCases hcl hinit
          have h10 : (1 : Fin 2) - 0 = 1 := rfl
          simp only [hcl, eq_true hinit, ↓reduceIte, hal0, h10, and_self, ← hFun_flip,
            hFun_invol, eq_true hall]
        · have hnot : ¬ ∀ i : Fin (k + 3), bitsEquiv q r (ctrls i) = 1 :=
            fun hall ↦ hinit fun i ↦ hall i.castSucc
          simp only [hcl, eq_false hinit, ↓reduceIte, hal0, zero_ne_one, and_false, hFun_invol,
            eq_false hnot]
      · have hnot : ¬ ∀ i : Fin (k + 3), bitsEquiv q r (ctrls i) = 1 :=
          fun hall ↦ hcl (hall (Fin.last (k + 2)))
        simp only [hcl, false_and, ↓reduceIte, hFun_invol, eq_false hnot]

private def mcRotC1 {q : ℕ} (n : ℕ) (ctrls : Fin (n + 3) → Fin q) :
    Fin ((n + 3) / 2) → Fin q :=
  fun i ↦ ctrls ⟨i.1, by omega⟩

private def mcRotC2 {q : ℕ} (n : ℕ) (ctrls : Fin (n + 3) → Fin q) :
    Fin (n + 3 - (n + 3) / 2) → Fin q :=
  fun i ↦ ctrls ⟨(n + 3) / 2 + i.1, by omega⟩

private def mcRotC2Anc {q : ℕ} (n : ℕ) (ctrls : Fin (n + 3) → Fin q) (anc : Fin q) :
    Fin (n + 3 - (n + 3) / 2 + 1) → Fin q :=
  Fin.snoc (mcRotC2 n ctrls) anc

private noncomputable def mcRotG1 {q : ℕ} (n : ℕ) (ctrls : Fin (n + 3) → Fin q) (anc : Fin q)
    (hc : Function.Injective ctrls) (hca : ∀ i, ctrls i ≠ anc) : List (ElemGate q) :=
  let m₁ := (n + 3) / 2
  let dirty₁ : Fin (m₁ - 2) → Fin q := fun i ↦ mcRotC2 n ctrls ⟨i.1, by omega⟩
  have hc₁ : Function.Injective (mcRotC1 n ctrls) := fun _ _ h ↦ Fin.ext (Fin.mk.inj (hc h))
  have hc₂ : Function.Injective (mcRotC2 n ctrls) :=
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj (hc h)))
  have hd₁ : Function.Injective dirty₁ := fun _ _ h ↦ Fin.ext (Fin.mk.inj (hc₂ h))
  mcxGates m₁ (mcRotC1 n ctrls) dirty₁ anc hc₁ hd₁
    (fun i j h ↦ by have h' := Fin.mk.inj (hc h); dsimp only [mcRotC1, mcRotC2] at h'; omega)
    (fun _ ↦ hca _) (fun _ ↦ hca _)

private noncomputable def mcRotG2 {q : ℕ} (n : ℕ) (ctrls : Fin (n + 3) → Fin q) (tgt anc : Fin q)
    (hc : Function.Injective ctrls) (hct : ∀ i, ctrls i ≠ tgt) (hca : ∀ i, ctrls i ≠ anc)
    (hta : tgt ≠ anc) : List (ElemGate q) :=
  let dirty₂ : Fin (n + 3 - (n + 3) / 2 + 1 - 2) → Fin q :=
    fun i ↦ mcRotC1 n ctrls ⟨i.1, by omega⟩
  have hc₁ : Function.Injective (mcRotC1 n ctrls) := fun _ _ h ↦ Fin.ext (Fin.mk.inj (hc h))
  have hc₂ : Function.Injective (mcRotC2 n ctrls) :=
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj (hc h)))
  have hd₂ : Function.Injective dirty₂ := fun _ _ h ↦ Fin.ext (Fin.mk.inj (hc₁ h))
  have hc₂_anc : Function.Injective (mcRotC2Anc n ctrls anc) := by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · rfl
    · simp only [mcRotC2Anc, Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd hij.symm (hca _)
    · simp only [mcRotC2Anc, Fin.snoc_castSucc, Fin.snoc_last] at hij
      exact absurd hij (hca _)
    · simp only [mcRotC2Anc, Fin.snoc_castSucc] at hij
      rw [hc₂ hij]
  mcxGates (n + 3 - (n + 3) / 2 + 1) (mcRotC2Anc n ctrls anc) dirty₂ tgt hc₂_anc hd₂
    (fun i j h ↦ by
      revert h
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> intro h
      · simp only [mcRotC2Anc, Fin.snoc_last] at h; exact absurd h.symm (hca _)
      · simp only [mcRotC2Anc, Fin.snoc_castSucc] at h
        have h' := Fin.mk.inj (hc h); dsimp only [mcRotC2, mcRotC1] at h'; omega)
    (fun i ↦ Fin.lastCases (by simpa [mcRotC2Anc] using hta.symm)
      (fun i' ↦ by simpa [mcRotC2Anc, mcRotC2] using hct ⟨(n + 3) / 2 + i'.1, by omega⟩) i)
    (fun _ ↦ hct _)

private lemma mcRotG1_length {q : ℕ} (n : ℕ) (ctrls : Fin (n + 3) → Fin q) (anc : Fin q)
    (hc : Function.Injective ctrls) (hca : ∀ i, ctrls i ≠ anc) :
    (mcRotG1 n ctrls anc hc hca).length ≤ 20 * ((n + 3) / 2) + 1 :=
  mcxGates_length _ _ _ _ _ _ _ _ _

private lemma mcRotG2_length {q : ℕ} (n : ℕ) (ctrls : Fin (n + 3) → Fin q) (tgt anc : Fin q)
    (hc : Function.Injective ctrls) (hct : ∀ i, ctrls i ≠ tgt) (hca : ∀ i, ctrls i ≠ anc)
    (hta : tgt ≠ anc) :
    (mcRotG2 n ctrls tgt anc hc hct hca hta).length ≤
      20 * (n + 3 - (n + 3) / 2 + 1) + 1 :=
  mcxGates_length _ _ _ _ _ _ _ _ _

private lemma mcRotG1_mulVec {q : ℕ} (n : ℕ) (ctrls : Fin (n + 3) → Fin q) (anc : Fin q)
    (hc : Function.Injective ctrls) (hca : ∀ i, ctrls i ≠ anc)
    (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((evalGateList (mcRotG1 n ctrls anc hc hca)).mulVec v) r =
      v (if ∀ i : Fin ((n + 3) / 2), bitsEquiv q r (mcRotC1 n ctrls i) = 1 then
        flipBit r anc else r) :=
  mcxGates_mulVec _ _ _ _ _ _ _ _ _ v r

private lemma mcRotG2_mulVec {q : ℕ} (n : ℕ) (ctrls : Fin (n + 3) → Fin q) (tgt anc : Fin q)
    (hc : Function.Injective ctrls) (hct : ∀ i, ctrls i ≠ tgt) (hca : ∀ i, ctrls i ≠ anc)
    (hta : tgt ≠ anc) (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((evalGateList (mcRotG2 n ctrls tgt anc hc hct hca hta)).mulVec v) r =
      v (if ∀ i : Fin (n + 3 - (n + 3) / 2 + 1),
          bitsEquiv q r (mcRotC2Anc n ctrls anc i) = 1 then
        flipBit r tgt else r) :=
  mcxGates_mulVec _ _ _ _ _ _ _ _ _ v r

/-- Linear-depth ancilla-assisted multi-controlled rotation `C^n(U θ)` on `n` controls `ctrls`,
target `tgt`, and clean ancilla `anc` (`≤ 40 * n + 46` elementary gates). -/
noncomputable def mcRotGates (U : ℝ → Matrix.unitaryGroup (Fin 2) ℂ)
    {q : ℕ} : (n : ℕ) → (ctrls : Fin n → Fin q) → (tgt anc : Fin q) →
    Function.Injective ctrls → (∀ i, ctrls i ≠ tgt) → (∀ i, ctrls i ≠ anc) →
    tgt ≠ anc → ℝ → List (ElemGate q)
  | 0, _, tgt, _, _, _, _, _, θ => [ElemGate.single tgt (U θ)]
  | 1, ctrls, tgt, _, _, hct, _, _, θ => [ctrlGate (ctrls 0) tgt (hct 0) (U θ)]
  | 2, ctrls, tgt, _, hc, hct, _, _, θ =>
      let G := mcxGates 2 ctrls Fin.elim0 tgt hc
        (show Function.Injective (Fin.elim0 : Fin (2 - 2) → Fin q) from fun i ↦ Fin.elim0 i)
        (fun _ j ↦ Fin.elim0 j) hct (fun j ↦ Fin.elim0 j)
      [ElemGate.single tgt (U (θ / 2))] ++ G ++ [ElemGate.single tgt (U (-θ / 2))] ++ G
  | n + 3, ctrls, tgt, anc, hc, hct, hca, hta, θ =>
      let G₁ := mcRotG1 n ctrls anc hc hca
      let G₂ := mcRotG2 n ctrls tgt anc hc hct hca hta
      G₁ ++ [ElemGate.single tgt (U (θ / 2))] ++ G₂ ++ [ElemGate.single tgt (U (-θ / 2))] ++
        G₂ ++ G₁

theorem mcRotGates_length (U : ℝ → Matrix.unitaryGroup (Fin 2) ℂ)
    {q : ℕ} (n : ℕ) (ctrls : Fin n → Fin q) (tgt anc : Fin q)
    (hc : Function.Injective ctrls) (hct : ∀ i, ctrls i ≠ tgt) (hca : ∀ i, ctrls i ≠ anc)
    (hta : tgt ≠ anc) (θ : ℝ) :
    (mcRotGates U n ctrls tgt anc hc hct hca hta θ).length ≤ 40 * n + 46 := by
  rcases n with _ | _ | _ | n
  · dsimp only [mcRotGates]; simp
  · dsimp only [mcRotGates]; simp
  · dsimp only [mcRotGates]
    simp only [List.length_append, List.length_singleton]
    have h := mcxGates_length 2 ctrls Fin.elim0 tgt hc
      (show Function.Injective (Fin.elim0 : Fin (2 - 2) → Fin q) from fun i ↦ Fin.elim0 i)
      (fun _ j ↦ Fin.elim0 j) hct (fun j ↦ Fin.elim0 j)
    omega
  · dsimp only [mcRotGates]
    simp only [List.length_append, List.length_singleton]
    have h1 := mcRotG1_length n ctrls anc hc hca
    have h2 := mcRotG2_length n ctrls tgt anc hc hct hca hta
    omega

theorem mcRotGates_mulVec (U : ℝ → Matrix.unitaryGroup (Fin 2) ℂ)
    (hU_add : ∀ a b : ℝ, (U (a + b) : Matrix (Fin 2) (Fin 2) ℂ) =
      (U a : Matrix (Fin 2) (Fin 2) ℂ) * (U b : Matrix (Fin 2) (Fin 2) ℂ))
    (hU_conj : ∀ a : ℝ, pauliX * (U a : Matrix (Fin 2) (Fin 2) ℂ) * pauliX =
      (U (-a) : Matrix (Fin 2) (Fin 2) ℂ))
    (hU_zero : (U 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1)
    {q : ℕ} (n : ℕ) (ctrls : Fin n → Fin q) (tgt anc : Fin q)
    (hc : Function.Injective ctrls) (hct : ∀ i, ctrls i ≠ tgt) (hca : ∀ i, ctrls i ≠ anc)
    (hta : tgt ≠ anc) (θ : ℝ) (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    (bitsEquiv q r anc = 0 →
      ((evalGateList (mcRotGates U n ctrls tgt anc hc hct hca hta θ)).mulVec v) r =
        if ∀ i : Fin n, bitsEquiv q r (ctrls i) = 1 then
          ∑ t : Fin 2, (U θ : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q r tgt) t *
            v (setBit r tgt t)
        else v r) ∧
    ((∀ s, bitsEquiv q s anc ≠ 0 → v s = 0) → bitsEquiv q r anc ≠ 0 →
      ((evalGateList (mcRotGates U n ctrls tgt anc hc hct hca hta θ)).mulVec v) r = 0) := by
  have hsingle : ∀ (a : ℝ) (u : Fin (2 ^ q) → ℂ) (s : Fin (2 ^ q)),
      ((elemGateMatrix (ElemGate.single tgt (U a))).mulVec u) s =
        ∑ t : Fin 2, (U a : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) t *
          u (setBit s tgt t) :=
    fun a u s ↦ singleGate_mulVec tgt (U a) u s
  have hconj_eval : ∀ (a : ℝ) (u : Fin (2 ^ q) → ℂ) (s : Fin (2 ^ q)),
      ∑ t : Fin 2, (U a : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) t *
        (∑ t' : Fin 2, (U (-a) : Matrix (Fin 2) (Fin 2) ℂ) t t' * u (setBit s tgt t')) =
        u s := by
    intro a u s
    have hprod : (U a : Matrix (Fin 2) (Fin 2) ℂ) * (U (-a) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← hU_add]; simp [hU_zero]
    have hmat : ∑ t : Fin 2, (U a : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) t *
        (∑ t' : Fin 2, (U (-a) : Matrix (Fin 2) (Fin 2) ℂ) t t' * u (setBit s tgt t')) =
        ∑ t' : Fin 2, ((U a : Matrix (Fin 2) (Fin 2) ℂ) * (U (-a) : Matrix (Fin 2) (Fin 2) ℂ))
          (bitsEquiv q s tgt) t' * u (setBit s tgt t') := by
      simp only [Fin.sum_univ_two, Matrix.mul_apply]; ring
    rw [hmat, hprod, Fin.sum_univ_two]
    rcases fin2_cases (bitsEquiv q s tgt) with ht | ht
    · rw [ht]
      simp only [Matrix.one_apply_eq, Fin.isValue, one_mul, ne_eq, zero_ne_one,
        not_false_eq_true, Matrix.one_apply_ne, zero_mul, add_zero]
      rw [← ht, setBit_self]
    · rw [ht]
      simp only [Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne,
        zero_mul, Matrix.one_apply_eq, one_mul, zero_add]
      rw [← ht, setBit_self]
  have hflip_eval : ∀ (a : ℝ) (u : Fin (2 ^ q) → ℂ) (s : Fin (2 ^ q)),
      ∑ t : Fin 2, (U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) t *
        (∑ t' : Fin 2, (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (1 - t) t' *
          u (setBit s tgt (1 - t'))) =
        ∑ col : Fin 2, (U a : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) col *
          u (setBit s tgt col) := by
    intro a u s
    have hneg : (-a / 2 : ℝ) = -(a / 2) := by ring
    have hconj' : ∀ t t' : Fin 2,
        (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (1 - t) t' =
          ((pauliX * (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) * pauliX) t (1 - t')) := by
      intro t t'
      fin_cases t <;> fin_cases t' <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX_apply]
    have hmul : (U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (pauliX * (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) * pauliX) =
        (U a : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hneg, hU_conj, neg_neg, ← hU_add, add_halves]
    have hmat : ∀ col : Fin 2,
        ∑ t : Fin 2, (U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) t *
          (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (1 - t) col =
          (U a : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) (1 - col) := by
      intro col
      simp_rw [hconj']
      have h0 : ∑ t : Fin 2, (U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) t *
          (pauliX * (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) * pauliX) t (1 - col) =
          ((U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) *
            (pauliX * (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) * pauliX))
            (bitsEquiv q s tgt) (1 - col) := by
        rw [Matrix.mul_apply]
      rw [h0, hmul]
    have h0 := hmat 0
    have h1 := hmat 1
    have h10 : (1 : Fin 2) - 0 = 1 := rfl
    have h11 : (1 : Fin 2) - 1 = 0 := rfl
    simp only [Fin.sum_univ_two, h10, h11] at h0 h1 ⊢
    calc
      (U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) 0 *
          ((U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * u (setBit s tgt 1) +
            (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * u (setBit s tgt 0)) +
        (U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) 1 *
          ((U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * u (setBit s tgt 1) +
            (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * u (setBit s tgt 0))
          = ((U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) 0 *
                (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 +
              (U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) 1 *
                (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * u (setBit s tgt 1) +
            ((U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) 0 *
                (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 +
              (U (a / 2) : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) 1 *
                (U (-a / 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * u (setBit s tgt 0) := by ring
      _ = (U a : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) 1 * u (setBit s tgt 1) +
            (U a : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) 0 * u (setBit s tgt 0) := by
          rw [h0, h1]
      _ = (U a : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) 0 * u (setBit s tgt 0) +
            (U a : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) 1 * u (setBit s tgt 1) := by ring
  rcases n with _ | _ | _ | n
  · constructor
    · intro _; dsimp only [mcRotGates]; simp [hsingle]
    · intro hv hr
      dsimp only [mcRotGates]
      simp only [evalGateList_cons, evalGateList_nil, Matrix.mul_one, hsingle]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have ht_ne : bitsEquiv q (setBit r tgt t) anc ≠ 0 := by
        simpa [bitsEquiv_setBit_of_ne r hta.symm t] using hr
      simp [hv _ ht_ne]
  · constructor
    · intro _
      dsimp only [mcRotGates]
      simp only [evalGateList_cons, evalGateList_nil, Matrix.mul_one, ctrlGate_mulVec]
      congr 1
      simp [Fin.forall_fin_one]
    · intro hv hr
      dsimp only [mcRotGates]
      simp only [evalGateList_cons, evalGateList_nil, Matrix.mul_one, ctrlGate_mulVec]
      split_ifs
      · refine Finset.sum_eq_zero fun t _ ↦ ?_
        have ht_ne : bitsEquiv q (setBit r tgt t) anc ≠ 0 := by
          simpa [bitsEquiv_setBit_of_ne r hta.symm t] using hr
        simp [hv _ ht_ne]
      · exact hv r hr
  · have hstep : ∀ s : Fin (2 ^ q),
        ((evalGateList (mcRotGates U 2 ctrls tgt anc hc hct hca hta θ)).mulVec v) s =
          if ∀ i : Fin 2, bitsEquiv q s (ctrls i) = 1 then
            ∑ t : Fin 2, (U θ : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) t *
              v (setBit s tgt t)
          else v s := by
      intro s
      dsimp only [mcRotGates]
      simp only [evalGateList_append, evalGateList_cons, evalGateList_nil,
        Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [hsingle]
      have hset_set : ∀ a b : Fin 2, setBit (setBit s tgt a) tgt b = setBit s tgt b :=
        fun a b ↦ by
          apply (bitsEquiv q).injective; ext i
          by_cases hi : i = tgt
          · subst hi; simp
          · simp [hi]
      have hset_idem : ∀ t t' : Fin 2,
          setBit (flipBit (setBit s tgt t) tgt) tgt t' = setBit s tgt t' := fun t t' ↦ by
        apply (bitsEquiv q).injective; ext i
        by_cases hi : i = tgt
        · subst hi; simp
        · simp [hi]
      have hflip_set : ∀ t' : Fin 2,
          flipBit (setBit s tgt t') tgt = setBit s tgt (1 - t') := fun t' ↦ by
        apply (bitsEquiv q).injective; ext i
        by_cases hi : i = tgt
        · subst hi; simp
        · simp [hi]
      let ha0 : Function.Injective (Fin.elim0 : Fin (2 - 2) → Fin q) := fun i ↦ Fin.elim0 i
      by_cases hall : ∀ i : Fin 2, bitsEquiv q s (ctrls i) = 1
      · simp only [eq_true hall, ↓reduceIte]
        have hhall : ∀ t : Fin 2, ∀ i : Fin 2, bitsEquiv q (setBit s tgt t) (ctrls i) = 1 :=
          fun t i ↦ by rw [bitsEquiv_setBit_of_ne s (hct i) t]; exact hall i
        have h_inner : ∀ t : Fin 2,
            ((elemGateMatrix (ElemGate.single tgt (U (-θ / 2)))).mulVec
              ((evalGateList (mcxGates 2 ctrls Fin.elim0 tgt hc ha0
                (fun _ j ↦ Fin.elim0 j) hct (fun j ↦ Fin.elim0 j))).mulVec v))
              (flipBit (setBit s tgt t) tgt) =
              ∑ t' : Fin 2, (U (-θ / 2) : Matrix (Fin 2) (Fin 2) ℂ) (1 - t) t' *
                v (setBit s tgt (1 - t')) := fun t ↦ by
          rw [hsingle]
          have hbit : bitsEquiv q (flipBit (setBit s tgt t) tgt) tgt = 1 - t := by simp
          rw [hbit]
          refine Finset.sum_congr rfl fun t' _ ↦ ?_
          rw [mcxGates_mulVec, hset_idem, hflip_set]
          simp only [eq_true (hhall t'), ↓reduceIte]
        have h_eq : ∀ t : Fin 2,
            ((evalGateList (mcxGates 2 ctrls Fin.elim0 tgt hc ha0
                (fun _ j ↦ Fin.elim0 j) hct (fun j ↦ Fin.elim0 j))).mulVec
              ((elemGateMatrix (ElemGate.single tgt (U (-θ / 2)))).mulVec
                ((evalGateList (mcxGates 2 ctrls Fin.elim0 tgt hc ha0
                  (fun _ j ↦ Fin.elim0 j) hct (fun j ↦ Fin.elim0 j))).mulVec v)))
              (setBit s tgt t) =
              ∑ t' : Fin 2, (U (-θ / 2) : Matrix (Fin 2) (Fin 2) ℂ) (1 - t) t' *
                v (setBit s tgt (1 - t')) := fun t ↦ by
          rw [mcxGates_mulVec]
          simp only [eq_true (hhall t), ↓reduceIte, h_inner t]
        simp_rw [h_eq]
        exact hflip_eval θ v s
      · simp only [eq_false hall, ↓reduceIte]
        have hnot : ∀ t : Fin 2, ¬ ∀ i : Fin 2, bitsEquiv q (setBit s tgt t) (ctrls i) = 1 :=
          fun t h ↦ hall fun i ↦ by simpa [bitsEquiv_setBit_of_ne s (hct i) t] using h i
        have h_eq : ∀ t : Fin 2,
            ((evalGateList (mcxGates 2 ctrls Fin.elim0 tgt hc ha0
                (fun _ j ↦ Fin.elim0 j) hct (fun j ↦ Fin.elim0 j))).mulVec
              ((elemGateMatrix (ElemGate.single tgt (U (-θ / 2)))).mulVec
                ((evalGateList (mcxGates 2 ctrls Fin.elim0 tgt hc ha0
                  (fun _ j ↦ Fin.elim0 j) hct (fun j ↦ Fin.elim0 j))).mulVec v)))
              (setBit s tgt t) =
              ∑ t' : Fin 2, (U (-θ / 2) : Matrix (Fin 2) (Fin 2) ℂ) t t' *
                v (setBit s tgt t') := fun t ↦ by
          rw [mcxGates_mulVec]
          simp only [eq_false (hnot t), ↓reduceIte, hsingle, bitsEquiv_setBit_self]
          refine Finset.sum_congr rfl fun t' _ ↦ ?_
          rw [mcxGates_mulVec, hset_set t t']
          simp only [eq_false (hnot t'), ↓reduceIte]
        simp_rw [h_eq]
        simpa [show (-θ / 2 : ℝ) = -(θ / 2) by ring] using hconj_eval (θ / 2) v s
    refine ⟨fun _ ↦ hstep r, fun hv hr ↦ ?_⟩
    rw [hstep r]
    split_ifs
    · refine Finset.sum_eq_zero fun t _ ↦ ?_
      have ht_ne : bitsEquiv q (setBit r tgt t) anc ≠ 0 := by
        simpa [bitsEquiv_setBit_of_ne r hta.symm t] using hr
      simp [hv _ ht_ne]
    · exact hv r hr
  · let m₁ := (n + 3) / 2
    let m₂ := (n + 3) - m₁
    let c₁ := mcRotC1 n ctrls
    let c₂ := mcRotC2 n ctrls
    let c₂_anc := mcRotC2Anc n ctrls anc
    have hsplit : ∀ s : Fin (2 ^ q),
        (∀ i : Fin (n + 3), bitsEquiv q s (ctrls i) = 1) ↔
          (∀ i : Fin m₁, bitsEquiv q s (c₁ i) = 1) ∧
            (∀ i : Fin m₂, bitsEquiv q s (c₂ i) = 1) := fun s ↦ by
      constructor
      · intro h; exact ⟨fun i ↦ h _, fun i ↦ h _⟩
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i.1 < m₁
        · exact h1 ⟨i.1, hi⟩
        · have h2i := h2 ⟨i.1 - m₁, by omega⟩
          dsimp only [c₂, mcRotC2] at h2i
          rwa [show (⟨(n + 3) / 2 + (i.1 - m₁), _⟩ : Fin (n + 3)) = i from
            Fin.ext (by dsimp [m₁]; omega)] at h2i
    have hc₁_tgt : ∀ t : Fin 2, ∀ s : Fin (2 ^ q),
        (∀ i : Fin m₁, bitsEquiv q (setBit s tgt t) (c₁ i) = 1) ↔
          (∀ i : Fin m₁, bitsEquiv q s (c₁ i) = 1) := fun t s ↦
      forall_congr' fun i ↦ by dsimp only [c₁, mcRotC1]; rw [bitsEquiv_setBit_of_ne s (hct _) t]
    have hc₂anc_iff : ∀ s : Fin (2 ^ q),
        (∀ i : Fin (m₂ + 1), bitsEquiv q s (c₂_anc i) = 1) ↔
          ((∀ i : Fin m₂, bitsEquiv q s (c₂ i) = 1) ∧ bitsEquiv q s anc = 1) := fun s ↦ by
      constructor
      · intro h
        exact ⟨fun i ↦ by simpa [c₂_anc, mcRotC2Anc] using h i.castSucc,
          by simpa [c₂_anc, mcRotC2Anc, m₂, m₁] using h (Fin.last m₂)⟩
      · rintro ⟨h2, ha⟩ i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa [c₂_anc, mcRotC2Anc, m₂, m₁] using ha
        · simpa [c₂_anc, mcRotC2Anc] using h2 i'
    have hbody : ∀ s : Fin (2 ^ q),
        ((evalGateList (mcRotGates U (n + 3) ctrls tgt anc hc hct hca hta θ)).mulVec v) s =
          let P₁ := ∀ i : Fin m₁, bitsEquiv q s (c₁ i) = 1
          let P₂ := ∀ i : Fin m₂, bitsEquiv q s (c₂ i) = 1
          let s1 := if P₁ then flipBit s anc else s
          if P₂ ∧ bitsEquiv q s1 anc = 1 then
            ∑ t : Fin 2, (U θ : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q s tgt) t *
              v (setBit s tgt t)
          else v s := by
      intro s
      dsimp only [mcRotGates]
      simp only [evalGateList_append, evalGateList_cons, evalGateList_nil,
        Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [mcRotG1_mulVec]
      set P₁ : Prop := ∀ i : Fin m₁, bitsEquiv q s (c₁ i) = 1
      set s1 : Fin (2 ^ q) := if P₁ then flipBit s anc else s
      have hs1_c1 : ∀ i : Fin m₁, bitsEquiv q s1 (c₁ i) = bitsEquiv q s (c₁ i) := fun i ↦ by
        dsimp only [s1, c₁, mcRotC1]; split_ifs
        · exact bitsEquiv_flipBit_of_ne s (hca _)
        · rfl
      have hs1_c2 : ∀ i : Fin m₂, bitsEquiv q s1 (c₂ i) = bitsEquiv q s (c₂ i) := fun i ↦ by
        dsimp only [s1, c₂, mcRotC2]; split_ifs
        · exact bitsEquiv_flipBit_of_ne s (hca _)
        · rfl
      have hs1_tgt : bitsEquiv q s1 tgt = bitsEquiv q s tgt := by
        dsimp only [s1]; split_ifs
        · exact bitsEquiv_flipBit_of_ne s hta
        · rfl
      have hset_back : ∀ t' : Fin 2,
          (if P₁ then flipBit (setBit s1 tgt t') anc else setBit s1 tgt t') =
            setBit s tgt t' := fun t' ↦ by
        dsimp only [s1]
        split_ifs with hP1
        · rw [setBit_flipBit_comm s hta t', flipBit_flipBit]
        · rfl
      have hset_set : ∀ a b : Fin 2, setBit (setBit s1 tgt a) tgt b = setBit s1 tgt b :=
        fun a b ↦ by
          apply (bitsEquiv q).injective; ext i
          by_cases hi : i = tgt
          · subst hi; simp
          · simp [hi]
      have hset_idem : ∀ t t' : Fin 2,
          setBit (flipBit (setBit s1 tgt t) tgt) tgt t' = setBit s1 tgt t' := fun t t' ↦ by
        apply (bitsEquiv q).injective; ext i
        by_cases hi : i = tgt
        · subst hi; simp
        · simp [hi]
      have hflip_set : ∀ t' : Fin 2,
          flipBit (setBit s1 tgt t') tgt = setBit s1 tgt (1 - t') := fun t' ↦ by
        apply (bitsEquiv q).injective; ext i
        by_cases hi : i = tgt
        · subst hi; simp
        · simp [hi]
      rw [hsingle, hs1_tgt]
      by_cases hcond : (∀ i : Fin m₂, bitsEquiv q s (c₂ i) = 1) ∧ bitsEquiv q s1 anc = 1
      · simp only [eq_true hcond, ↓reduceIte]
        have hcond_t : ∀ t : Fin 2,
            ∀ i : Fin (n + 3 - (n + 3) / 2 + 1),
              bitsEquiv q (setBit s1 tgt t) (mcRotC2Anc n ctrls anc i) = 1 := fun t ↦ by
          change ∀ i : Fin (m₂ + 1), bitsEquiv q (setBit s1 tgt t) (c₂_anc i) = 1
          rw [hc₂anc_iff]
          refine ⟨fun i ↦ ?_, ?_⟩
          · rw [show bitsEquiv q (setBit s1 tgt t) (c₂ i) = bitsEquiv q s1 (c₂ i) from by
                dsimp only [c₂, mcRotC2]; exact bitsEquiv_setBit_of_ne s1 (hct _) t,
              hs1_c2]
            exact hcond.1 i
          · rw [bitsEquiv_setBit_of_ne _ hta.symm]; exact hcond.2
        have h_eq : ∀ t : Fin 2,
            ((evalGateList (mcRotG2 n ctrls tgt anc hc hct hca hta)).mulVec
              ((elemGateMatrix (ElemGate.single tgt (U (-θ / 2)))).mulVec
                ((evalGateList (mcRotG2 n ctrls tgt anc hc hct hca hta)).mulVec
                  ((evalGateList (mcRotG1 n ctrls anc hc hca)).mulVec v))))
              (setBit s1 tgt t) =
              ∑ t' : Fin 2, (U (-θ / 2) : Matrix (Fin 2) (Fin 2) ℂ) (1 - t) t' *
                v (setBit s tgt (1 - t')) := fun t ↦ by
          rw [mcRotG2_mulVec]
          simp only [eq_true (hcond_t t), ↓reduceIte]
          rw [hsingle]
          have hbit : bitsEquiv q (flipBit (setBit s1 tgt t) tgt) tgt = 1 - t := by simp
          rw [hbit]
          refine Finset.sum_congr rfl fun t' _ ↦ ?_
          rw [mcRotG2_mulVec, hset_idem, hflip_set]
          simp only [eq_true (hcond_t t'), ↓reduceIte]
          rw [mcRotG1_mulVec]
          have hP1_t' : (∀ i : Fin ((n + 3) / 2),
              bitsEquiv q (setBit s1 tgt (1 - t')) (mcRotC1 n ctrls i) = 1) ↔ P₁ := by
            change (∀ i : Fin m₁, bitsEquiv q (setBit s1 tgt (1 - t')) (c₁ i) = 1) ↔ P₁
            rw [hc₁_tgt]
            exact forall_congr' fun i ↦ by rw [hs1_c1 i]
          simp only [hP1_t', hset_back (1 - t')]
        simp_rw [h_eq]
        exact hflip_eval θ v s
      · simp only [eq_false hcond, ↓reduceIte]
        have hnot_t : ∀ t : Fin 2,
            ¬ ∀ i : Fin (n + 3 - (n + 3) / 2 + 1),
              bitsEquiv q (setBit s1 tgt t) (mcRotC2Anc n ctrls anc i) = 1 := by
          intro t ht
          change ∀ i : Fin (m₂ + 1), bitsEquiv q (setBit s1 tgt t) (c₂_anc i) = 1 at ht
          rw [hc₂anc_iff] at ht
          apply hcond
          refine ⟨fun i ↦ ?_, ?_⟩
          · rw [← hs1_c2 i]
            have hct_i : bitsEquiv q (setBit s1 tgt t) (c₂ i) = bitsEquiv q s1 (c₂ i) := by
              dsimp only [c₂, mcRotC2]; exact bitsEquiv_setBit_of_ne s1 (hct _) t
            rw [← hct_i]; exact ht.1 i
          · rw [← bitsEquiv_setBit_of_ne s1 hta.symm t]; exact ht.2
        have h_eq : ∀ t : Fin 2,
            ((evalGateList (mcRotG2 n ctrls tgt anc hc hct hca hta)).mulVec
              ((elemGateMatrix (ElemGate.single tgt (U (-θ / 2)))).mulVec
                ((evalGateList (mcRotG2 n ctrls tgt anc hc hct hca hta)).mulVec
                  ((evalGateList (mcRotG1 n ctrls anc hc hca)).mulVec v))))
              (setBit s1 tgt t) =
              ∑ t' : Fin 2, (U (-θ / 2) : Matrix (Fin 2) (Fin 2) ℂ) t t' *
                v (setBit s tgt t') := fun t ↦ by
          rw [mcRotG2_mulVec]
          simp only [eq_false (hnot_t t), ↓reduceIte]
          rw [hsingle, bitsEquiv_setBit_self]
          refine Finset.sum_congr rfl fun t' _ ↦ ?_
          rw [mcRotG2_mulVec, hset_set t t']
          simp only [eq_false (hnot_t t'), ↓reduceIte]
          rw [mcRotG1_mulVec]
          have hP1_t' : (∀ i : Fin ((n + 3) / 2),
              bitsEquiv q (setBit s1 tgt t') (mcRotC1 n ctrls i) = 1) ↔ P₁ := by
            change (∀ i : Fin m₁, bitsEquiv q (setBit s1 tgt t') (c₁ i) = 1) ↔ P₁
            rw [hc₁_tgt]
            exact forall_congr' fun i ↦ by rw [hs1_c1 i]
          simp only [hP1_t', hset_back t']
        simp_rw [h_eq]
        simpa [show (-θ / 2 : ℝ) = -(θ / 2) by ring] using hconj_eval (θ / 2) v s
    refine ⟨fun hr0 ↦ ?_, fun hv hr1 ↦ ?_⟩
    · rw [hbody r]
      dsimp only
      have hanc1 : bitsEquiv q (if ∀ i : Fin m₁, bitsEquiv q r (c₁ i) = 1 then
          flipBit r anc else r) anc = 1 ↔ ∀ i : Fin m₁, bitsEquiv q r (c₁ i) = 1 := by
        by_cases h1 : ∀ i : Fin m₁, bitsEquiv q r (c₁ i) = 1
        · simp [h1, hr0]
        · simp [h1, hr0]
      simp only [hsplit r, hanc1, and_comm]
    · rw [hbody r]
      dsimp only
      split_ifs
      all_goals first
        | exact hv r hr1
        | (refine Finset.sum_eq_zero fun t _ ↦ ?_
           have ht_ne : bitsEquiv q (setBit r tgt t) anc ≠ 0 := by
             simpa [bitsEquiv_setBit_of_ne r hta.symm t] using hr1
           simp [hv _ ht_ne])

end Papers.arxiv_2411_19152
