module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. Glaudell, Neil J. Ross, John van
   de Wetering, Lia Yeh, "Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits",
   arXiv:2405.08136, https://arxiv.org/abs/2405.08136, DOI: https://doi.org/10.4204/EPTCS.406.2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08136.GateEquivalences

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Size Multi-Controlled `X` Gate (arXiv:2405.08136)

This module constructs the multi-controlled `|2…2⟩`-`X` gate underlying Appendix A.2
(`prop:circuits`) and Section 6 (`thm:complexitystep`):

* `permMultiCtrlX` / `gateMultiCtrlX`: the `|2…2⟩`-controlled `X` gate `C^m_{|2⟩} X` on `m + 1`
  qutrits (`sign = 1`), with ancilla-free representations over `{X, C_{|0⟩} X}` and `G_k` (`k ≥ 2`).
* `multiCtrlX_linear_G1`: linear-size `O(m + 1)` representation of `C^m_{|2⟩} X` over `G_1` using
  1 borrowed ancilla (via a unified borrowed-ancilla staircase and split-half conjugation).
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

private theorem ite_of_true {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem ite_of_false {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ### Multi-Controlled `|2…2⟩`-`X` Gate (`C^m_{|2⟩} X`) -/

/-- Underlying permutation of `C^m_{|2⟩} X` on `m + 1` qutrits: increments the last qutrit
iff all `m` control qutrits are in state `|2⟩`. -/
@[expose] def permMultiCtrlX (m : ℕ) : Equiv.Perm (Fin (m + 1) → ZMod 3) where
  toFun x i :=
    if i = Fin.last m then x i + if ∀ j : Fin m, x (Fin.castSucc j) = 2 then 1 else 0 else x i
  invFun x i :=
    if i = Fin.last m then x i - if ∀ j : Fin m, x (Fin.castSucc j) = 2 then 1 else 0 else x i
  left_inv x := by
    ext i
    have hctrl : (∀ j : Fin m, (if Fin.castSucc j = Fin.last m then
        x (Fin.castSucc j) + (if ∀ r : Fin m, x (Fin.castSucc r) = 2 then 1 else 0)
        else x (Fin.castSucc j)) = 2) ↔ ∀ j : Fin m, x (Fin.castSucc j) = 2 := by
      refine forall_congr' fun j ↦ ?_
      have hne : Fin.castSucc j ≠ Fin.last m := Fin.castSucc_ne_last j
      simp [hne]
    by_cases hi : i = Fin.last m
    · subst hi; simp only [↓reduceIte, hctrl]; ring
    · simp only [hi, ↓reduceIte]
  right_inv x := by
    ext i
    have hctrl : (∀ j : Fin m, (if Fin.castSucc j = Fin.last m then
        x (Fin.castSucc j) - (if ∀ r : Fin m, x (Fin.castSucc r) = 2 then 1 else 0)
        else x (Fin.castSucc j)) = 2) ↔ ∀ j : Fin m, x (Fin.castSucc j) = 2 := by
      refine forall_congr' fun j ↦ ?_
      have hne : Fin.castSucc j ≠ Fin.last m := Fin.castSucc_ne_last j
      simp [hne]
    by_cases hi : i = Fin.last m
    · subst hi; simp only [↓reduceIte, hctrl]; ring
    · simp only [hi, ↓reduceIte]

/-- The `(m + 1)`-qutrit `|2…2⟩`-controlled `X` gate `C^m_{|2⟩} X`. -/
@[expose] def gateMultiCtrlX (m : ℕ) : QutritGate (m + 1) :=
  permGate (permMultiCtrlX m)

/-- Evaluation of `permMultiCtrlX m`. -/
theorem permMultiCtrlX_apply (m : ℕ) (x : Fin (m + 1) → ZMod 3) (i : Fin (m + 1)) :
    permMultiCtrlX m x i =
      if i = Fin.last m then x i + if ∀ j : Fin m, x (Fin.castSucc j) = 2 then 1 else 0
      else x i := rfl

/-- `(permMultiCtrlX m)^3 = 1`. -/
theorem permMultiCtrlX_pow_three (m : ℕ) : permMultiCtrlX m ^ 3 = 1 := by
  ext x i
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hstep : ∀ (y : Fin (m + 1) → ZMod 3) (j : Fin m),
      permMultiCtrlX m y (Fin.castSucc j) = y (Fin.castSucc j) := fun y j ↦ by
    simp [permMultiCtrlX, Fin.castSucc_ne_last j]
  have hlast : ∀ y : Fin (m + 1) → ZMod 3,
      permMultiCtrlX m y (Fin.last m) =
        y (Fin.last m) + if ∀ j : Fin m, y (Fin.castSucc j) = 2 then 1 else 0 := fun y ↦ by
    simp [permMultiCtrlX]
  by_cases hi : i = Fin.last m
  · subst hi
    simp only [pow_succ', pow_zero, mul_one, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      hlast, hstep]
    split_ifs
    · linear_combination h3
    · ring
  · have hne : ∀ y : Fin (m + 1) → ZMod 3, permMultiCtrlX m y i = y i := fun y ↦ by
      simp [permMultiCtrlX, hi]
    simp [pow_succ', hne]

/-- `permMultiCtrlX m` is a single 3-cycle, hence has permutation sign `1`. -/
theorem sign_permMultiCtrlX (m : ℕ) : Equiv.Perm.sign (permMultiCtrlX m) = 1 := by
  let p (t : ZMod 3) : Fin (m + 1) → ZMod 3 := fun i ↦ if i = Fin.last m then t else 2
  have h01 : p 0 ≠ p 1 := fun h ↦ by
    have := congrFun h (Fin.last m); simp [p] at this
  have h12 : p 1 ≠ p 2 := fun h ↦ by
    have := congrFun h (Fin.last m); simp only [p, ↓reduceIte] at this
    exact absurd this (by decide)
  have h02 : p 0 ≠ p 2 := fun h ↦ by
    have := congrFun h (Fin.last m); simp only [p, ↓reduceIte] at this
    exact absurd this (by decide)
  have hcyc : permMultiCtrlX m = Equiv.swap (p 0) (p 1) * Equiv.swap (p 1) (p 2) := by
    apply Equiv.ext; intro x
    by_cases hall : ∀ j : Fin m, x (Fin.castSucc j) = 2
    · have hx : x = p (x (Fin.last m)) := by
        ext i; by_cases hi : i = Fin.last m
        · subst hi; simp [p]
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          simp [p, Fin.castSucc_ne_last j, hall j]
      have hact : ∀ t : ZMod 3, permMultiCtrlX m (p t) = p (t + 1) := fun t ↦ by
        ext i; by_cases hi : i = Fin.last m
        · subst hi; simp [permMultiCtrlX, p, Fin.castSucc_ne_last]
        · simp [permMultiCtrlX, p, hi]
      rw [hx, hact]
      rcases zmod3_cases (x (Fin.last m)) with ht | ht | ht <;> rw [ht]
      · simp [Equiv.swap_apply_of_ne_of_ne h01 h02]
      · rw [show (1 + 1 : ZMod 3) = 2 by decide]
        simp [Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
      · rw [show (2 + 1 : ZMod 3) = 0 by decide]; simp
    · have hne : ∀ t : ZMod 3, x ≠ p t := fun t h ↦ hall fun j ↦ by
        rw [h]; simp [p, Fin.castSucc_ne_last j]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne 1) (hne 2),
        Equiv.swap_apply_of_ne_of_ne (hne 0) (hne 1)]
      ext i; by_cases hi : i = Fin.last m
      · subst hi; simp [permMultiCtrlX, hall]
      · simp [permMultiCtrlX, hi]
  rw [hcyc, map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]; decide

/-- Ancilla-free representation of `C^m_{|2⟩} X` over `classicalRevGateSet = {X, C_{|0⟩} X}`. -/
theorem multiCtrlX_ancilla_free_classicalRev (m : ℕ) :
    RepresentsBorrowed classicalRevGateSet (m + 1) 0
      (ofTritMatrix (gateMultiCtrlX m :
        Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ)) :=
  thm_daryrev_even (permMultiCtrlX m) (sign_permMultiCtrlX m)

/-- Ancilla-free simulation of `classicalRevGateSet` over `cliffordCyclotomicGateSet k`
(`k ≥ 2`). -/
theorem classicalRev_sim_Gk_zero {k : ℕ} (hk : 2 ≤ k) :
    GateSetSimBorrowed 0 classicalRevGateSet (cliffordCyclotomicGateSet k) := by
  have hCT2_Gk : GateSetSimBorrowed 0 (cliffordTGateSet 2) (cliffordCyclotomicGateSet k) := by
    intro p hp
    have hCT2_CTk : RepresentsBorrowed (cliffordTGateSet k) p.1 0
        (ofTritMatrix (p.2 : Matrix (Fin p.1 → ZMod 3) (Fin p.1 → ZMod 3) ℂ)) := by
      rw [mem_cliffordTGateSet_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
      · exact representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
      · exact representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
      · refine representsBorrowed_iff.mpr
          ⟨List.replicate (3 ^ (k - 2)) ⟨1, gateT k, Fin.castAddEmb 0⟩,
            QutritCircuit.isOver_iff.mpr fun g hg ↦ by
              rw [List.eq_of_mem_replicate hg, PlacedQutritGate.isOver_iff]
              simp [mem_cliffordTGateSet_iff],
            circuitRepresentsBorrowed_iff.mpr ?_⟩
        rw [toTritMatrix_ofTritMatrix]
        have hrep : ∀ r : ℕ,
            QutritCircuit.matrix (List.replicate r ⟨1, gateT k, Fin.castAddEmb 0⟩) =
              placeQutrit ((gateT k ^ r : QutritGate 1) : Matrix _ _ ℂ) (Fin.castAddEmb 0) := by
          intro r; induction r with
          | zero => simp
          | succ r ih =>
            rw [List.replicate_succ, QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq, ih,
              ← placeQutrit_mul, pow_succ']; rfl
        rw [hrep, gateT_pow_eq_gateT_two hk]
    obtain ⟨C, hCo, hCr⟩ := representsBorrowed_iff.mp hCT2_CTk
    have hcomp := compile_circuit_borrowed (prop_kgeq2equiv_zero hk).2 C hCo
    have hm := circuitRepresentsBorrowed_iff.mp hCr
    rw [toTritMatrix_ofTritMatrix] at hm
    have hid : ∀ (U : Matrix (Fin p.1 → ZMod 3) (Fin p.1 → ZMod 3) ℂ),
        placeQutrit U (Fin.castAddEmb 0) = U := fun U ↦ by
      ext x y; rw [placeQutrit_apply]
      split_ifs with h
      · rfl
      · exact absurd (fun i hi ↦ absurd rfl (hi i)) h
    rw [hid] at hm
    rwa [hm] at hcomp
  intro p hp
  rw [mem_classicalRevGateSet_iff] at hp
  rcases hp with rfl | rfl
  · exact representsBorrowed_of_mem (by simp [mem_cliffordCyclotomicGateSet_iff]) 0
  · obtain ⟨C, hCo, hCr⟩ := representsBorrowed_iff.mp lem_ZCX_CliffT
    have hcomp := compile_circuit_borrowed hCT2_Gk C hCo
    have hm := circuitRepresentsBorrowed_iff.mp hCr
    rw [toTritMatrix_ofTritMatrix, gateC0X_eq_permGate, placeQutrit_permGate] at hm
    have h1 : liftPerm permC0X (Fin.castAddEmb 0) = permC0X := by
      ext x i; exact congrFun (liftPerm_comp permC0X (Fin.castAddEmb 0) x) i
    rw [h1] at hm
    rwa [hm] at hcomp

/-- Ancilla-free representation of `C^m_{|2⟩} X` over `cliffordCyclotomicGateSet k` for `k ≥ 2`. -/
theorem multiCtrlX_ancilla_free_Gk {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    RepresentsBorrowed (cliffordCyclotomicGateSet k) (m + 1) 0
      (ofTritMatrix (gateMultiCtrlX m :
        Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ)) := by
  obtain ⟨C, hCo, hCr⟩ := representsBorrowed_iff.mp (multiCtrlX_ancilla_free_classicalRev m)
  have hcomp := compile_circuit_borrowed (classicalRev_sim_Gk_zero hk) C hCo
  have hm := circuitRepresentsBorrowed_iff.mp hCr
  rw [toTritMatrix_ofTritMatrix, gateMultiCtrlX, placeQutrit_permGate] at hm
  have h1 : liftPerm (permMultiCtrlX m) (Fin.castAddEmb 0) = permMultiCtrlX m := by
    ext x i; exact congrFun (liftPerm_comp (permMultiCtrlX m) (Fin.castAddEmb 0) x) i
  rw [h1] at hm
  rwa [hm] at hcomp

/-! ### Linear `O(m)` Construction of `C^m_{|2⟩} X` over `G_1` with 1 Borrowed Ancilla -/

/-- Three-qutrit `|2,2⟩`-controlled `X`: `(a, b, t) ↦ (a, b, t + [a=2 ∧ b=2])`. -/
private def permCC2X : Equiv.Perm (Fin 3 → ZMod 3) := permMultiCtrlX 2

/-- Three-qutrit controlled-add `M₂`: `(b, c, t) ↦ (b, c, t + [c=2] * b)`. -/
private def permM2 : Equiv.Perm (Fin 3 → ZMod 3) where
  toFun x := ![x 0, x 1, x 2 + if x 1 = 2 then x 0 else 0]
  invFun x := ![x 0, x 1, x 2 - if x 1 = 2 then x 0 else 0]
  left_inv x := funext fun i ↦ by
    fin_cases i
    · rfl
    · rfl
    · change x 2 + (if x 1 = 2 then x 0 else 0) - (if x 1 = 2 then x 0 else 0) = x 2; ring
  right_inv x := funext fun i ↦ by
    fin_cases i
    · rfl
    · rfl
    · change x 2 - (if x 1 = 2 then x 0 else 0) + (if x 1 = 2 then x 0 else 0) = x 2; ring

private theorem sign_permM2 : Equiv.Perm.sign permM2 = 1 := by decide

private def rev3GateSet : GateSet :=
  {⟨3, permGate permCC2X⟩, ⟨3, permGate permCC2X⁻¹⟩,
   ⟨3, permGate permM2⟩, ⟨3, permGate permM2⁻¹⟩}

private theorem exists_rev3_sim_G1 :
    ∃ K : ℕ, ∀ p ∈ rev3GateSet,
      ∃ C : QutritCircuit (p.1 + 1),
        QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C ∧
        CircuitRepresentsBorrowed C
          (ofTritMatrix (p.2 : Matrix (Fin p.1 → ZMod 3) (Fin p.1 → ZMod 3) ℂ)) ∧
        C.length ≤ K := by
  have heven : ∀ σ : Equiv.Perm (Fin 3 → ZMod 3), Equiv.Perm.sign σ = 1 →
      ∃ C : QutritCircuit (3 + 1),
        QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C ∧
        CircuitRepresentsBorrowed C
          (ofTritMatrix (permGate σ : Matrix (Fin 3 → ZMod 3) (Fin 3 → ZMod 3) ℂ)) := by
    intro σ hσ
    obtain ⟨C0, hC0o, hC0r⟩ := representsBorrowed_iff.mp (thm_daryrev_even σ hσ)
    obtain ⟨C1, hC1o, hC1r, _⟩ :=
      compile_circuit_borrowed_bound (classicalRev_sim_cliffordCyclotomic_bound 1) C0 hC0o
    have hm := circuitRepresentsBorrowed_iff.mp hC0r
    rw [toTritMatrix_ofTritMatrix, placeQutrit_permGate] at hm
    have h1 : liftPerm σ (Fin.castAddEmb 0) = σ := by
      ext x i; exact congrFun (liftPerm_comp σ (Fin.castAddEmb 0) x) i
    rw [h1] at hm; rw [hm] at hC1r
    exact ⟨C1, hC1o, hC1r⟩
  obtain ⟨C1, h1o, h1r⟩ := heven permCC2X (sign_permMultiCtrlX 2)
  obtain ⟨C2, h2o, h2r⟩ := heven permCC2X⁻¹ (by rw [map_inv, permCC2X, sign_permMultiCtrlX 2]; rfl)
  obtain ⟨C3, h3o, h3r⟩ := heven permM2 sign_permM2
  obtain ⟨C4, h4o, h4r⟩ := heven permM2⁻¹ (by rw [map_inv, sign_permM2]; rfl)
  refine ⟨max (max C1.length C2.length) (max C3.length C4.length), fun p hp ↦ ?_⟩
  simp only [rev3GateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨C1, h1o, h1r, le_trans (le_max_left _ _) (le_max_left _ _)⟩
  · exact ⟨C2, h2o, h2r, le_trans (le_max_right _ _) (le_max_left _ _)⟩
  · exact ⟨C3, h3o, h3r, le_trans (le_max_left _ _) (le_max_right _ _)⟩
  · exact ⟨C4, h4o, h4r, le_trans (le_max_right _ _) (le_max_right _ _)⟩

private theorem compile_in_place_rev3 {K N : ℕ} (hN : 4 ≤ N)
    (hsim : ∀ p ∈ rev3GateSet,
      ∃ C : QutritCircuit (p.1 + 1),
        QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C ∧
        CircuitRepresentsBorrowed C
          (ofTritMatrix (p.2 : Matrix (Fin p.1 → ZMod 3) (Fin p.1 → ZMod 3) ℂ)) ∧
        C.length ≤ K)
    (C : QutritCircuit N) (hC : QutritCircuit.IsOver rev3GateSet C) :
    ∃ C' : QutritCircuit N, QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C' ∧
      QutritCircuit.matrix C' = QutritCircuit.matrix C ∧ C'.length ≤ K * C.length := by
  induction C with
  | nil =>
    exact ⟨[], QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil, rfl, by simp⟩
  | cons g gs ih =>
    have hC' := QutritCircuit.isOver_iff.mp hC
    have hg : (⟨g.arity, g.gate⟩ : Σ k, QutritGate k) ∈ rev3GateSet :=
      PlacedQutritGate.isOver_iff.mp (hC' g (by simp))
    have hgs : QutritCircuit.IsOver rev3GateSet gs :=
      QutritCircuit.isOver_iff.mpr fun g' hg' ↦ hC' g' (by simp [hg'])
    have har : g.arity = 3 := by
      simp only [rev3GateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with h | h | h | h <;> exact (Sigma.mk.inj_iff.mp h).1
    obtain ⟨Cg, hCgo, hCgr, hCgl⟩ := hsim ⟨g.arity, g.gate⟩ hg
    obtain ⟨Cgs, hCgso, hCgsm, hCgsl⟩ := ih hgs
    have hlt : (Finset.univ.image g.wires).card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_image_of_injective _ g.wires.injective, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]; omega
    obtain ⟨wfree, _, hwfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hwfree' : ∀ a : Fin g.arity, g.wires a ≠ wfree := fun a ha ↦
      hwfree (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    let emb : Fin (g.arity + 1) ↪ Fin N :=
      { toFun := fun i ↦ if h : i.1 < g.arity then g.wires ⟨i.1, h⟩ else wfree
        inj' := fun i j hij ↦ by
          dsimp at hij
          split_ifs at hij with hi hj hj
          · exact Fin.ext (Fin.mk.inj (g.wires.injective hij))
          · exact absurd hij (hwfree' _)
          · exact absurd hij.symm (hwfree' _)
          · exact Fin.ext (by omega) }
    have hemb_cast : (Fin.castAddEmb 1).trans emb = g.wires := by
      ext a
      change (if h : a.1 < g.arity then g.wires ⟨a.1, h⟩ else wfree).1 = (g.wires a).1
      split_ifs with h
      · rfl
      · exact absurd a.isLt h
    refine ⟨QutritCircuit.mapWires emb Cg ++ Cgs, (hCgo.mapWires emb).append hCgso, ?_, ?_⟩
    · rw [QutritCircuit.matrix_append, hCgr.matrix_mapWires emb, hemb_cast,
        toTritMatrix_ofTritMatrix, hCgsm, QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq]
    · simp only [List.length_append, QutritCircuit.length_mapWires, List.length_cons]
      have : K * (gs.length + 1) = K * gs.length + K := by ring
      omega

private def embStaircasePrev (r : ℕ) : Fin (2 * r + 3) ↪ Fin (2 * (r + 1) + 3) :=
  { toFun := fun i ↦ if h : i.1 < r + 2 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    inj' := fun i j hij ↦ by
      dsimp at hij
      split_ifs at hij with hi hj hj <;> (have := Fin.mk.inj hij; exact Fin.ext (by omega)) }

private theorem embStaircasePrev_val (r : ℕ) (i : Fin (2 * r + 3)) :
    (embStaircasePrev r i).1 = if i.1 < r + 2 then i.1 else i.1 + 1 := by
  by_cases h : i.1 < r + 2 <;> simp [embStaircasePrev, h]

private def genStaircaseDirty (base : QutritGate 3) : (r : ℕ) → QutritCircuit (2 * r + 3)
  | 0 => [⟨3, base, wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)⟩]
  | r + 1 =>
    let N := 2 * (r + 1) + 3
    let wStep : Fin 3 ↪ Fin N :=
      wire3 ⟨2 * r + 3, by omega⟩ ⟨r + 2, by omega⟩ ⟨2 * r + 4, by omega⟩
        (by intro h; have := Fin.mk.inj h; omega)
        (by intro h; have := Fin.mk.inj h; omega)
        (by intro h; have := Fin.mk.inj h; omega)
    [⟨3, permGate permM2, wStep⟩] ++
      QutritCircuit.mapWires (embStaircasePrev r) (genStaircaseDirty base r) ++
      [⟨3, permGate permM2⁻¹, wStep⟩]

private theorem genStaircaseDirty_length (base : QutritGate 3) (r : ℕ) :
    (genStaircaseDirty base r).length = 2 * r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [genStaircaseDirty, List.length_append, List.length_singleton,
      QutritCircuit.length_mapWires, ih]
    omega

private theorem genStaircaseDirty_isOver {base : QutritGate 3}
    (hbase : (⟨3, base⟩ : Σ k, QutritGate k) ∈ rev3GateSet) (r : ℕ) :
    QutritCircuit.IsOver rev3GateSet (genStaircaseDirty base r) := by
  induction r with
  | zero =>
    exact QutritCircuit.isOver_iff.mpr fun g hg ↦ by
      rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]; exact hbase
  | succ r ih =>
    dsimp only [genStaircaseDirty]
    refine ((QutritCircuit.isOver_iff.mpr fun g hg ↦ by
        rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]; simp [rev3GateSet]).append
      (ih.mapWires _)).append (QutritCircuit.isOver_iff.mpr fun g hg ↦ by
        rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]; simp [rev3GateSet])

private def invertRev3Gate {N : ℕ} (g : PlacedQutritGate N) : PlacedQutritGate N :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

private def invertRev3Circuit {N : ℕ} (C : QutritCircuit N) : QutritCircuit N :=
  C.reverse.map invertRev3Gate

private theorem invertRev3Circuit_length {N : ℕ} (C : QutritCircuit N) :
    (invertRev3Circuit C).length = C.length := by
  simp [invertRev3Circuit]

private theorem invertRev3Circuit_matrix_perm {N : ℕ} {C : QutritCircuit N}
    {σ : Equiv.Perm (Fin N → ZMod 3)}
    (hC : QutritCircuit.matrix C = (permGate σ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ)) :
    QutritCircuit.matrix (invertRev3Circuit C) =
      (permGate σ⁻¹ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) := by
  have hmul : QutritCircuit.matrix (invertRev3Circuit C) * QutritCircuit.matrix C = 1 := by
    clear hC σ
    induction C with
    | nil => simp [invertRev3Circuit]
    | cons g gs ih =>
      simp only [invertRev3Circuit, List.reverse_cons, List.map_append, List.map_singleton,
        QutritCircuit.matrix_append, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
        Matrix.mul_one]
      have hginv : (invertRev3Gate g).matrix * g.matrix = 1 := by
        rw [PlacedQutritGate.matrix_eq, PlacedQutritGate.matrix_eq]
        dsimp only [invertRev3Gate]
        rw [← placeQutrit_mul]
        have h1 : ((g.gate⁻¹ : QutritGate g.arity) :
              Matrix (Fin g.arity → ZMod 3) (Fin g.arity → ZMod 3) ℂ) *
            (g.gate : Matrix (Fin g.arity → ZMod 3) (Fin g.arity → ZMod 3) ℂ) = 1 := by
          change ((g.gate⁻¹ * g.gate : QutritGate g.arity) :
            Matrix (Fin g.arity → ZMod 3) (Fin g.arity → ZMod 3) ℂ) = 1
          rw [inv_mul_cancel]; rfl
        rw [h1, placeQutrit_one]
      change QutritCircuit.matrix (invertRev3Circuit gs) * (invertRev3Gate g).matrix *
          (g.matrix * QutritCircuit.matrix gs) = 1
      calc QutritCircuit.matrix (invertRev3Circuit gs) * (invertRev3Gate g).matrix *
            (g.matrix * QutritCircuit.matrix gs)
          = QutritCircuit.matrix (invertRev3Circuit gs) *
              ((invertRev3Gate g).matrix * g.matrix) * QutritCircuit.matrix gs := by
            simp only [Matrix.mul_assoc]
        _ = QutritCircuit.matrix (invertRev3Circuit gs) * QutritCircuit.matrix gs := by
            rw [hginv, Matrix.mul_one]
        _ = 1 := ih
  have hinv : (permGate σ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
      (permGate σ⁻¹ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) = 1 := by
    change ((permGate σ * permGate σ⁻¹ : QutritGate N) :
      Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) = 1
    rw [← permGate_mul, mul_inv_cancel, permGate_one]; rfl
  calc QutritCircuit.matrix (invertRev3Circuit C)
      = QutritCircuit.matrix (invertRev3Circuit C) * 1 := (Matrix.mul_one _).symm
    _ = QutritCircuit.matrix (invertRev3Circuit C) *
          ((permGate σ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
            (permGate σ⁻¹ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ)) := by rw [hinv]
    _ = (QutritCircuit.matrix (invertRev3Circuit C) * QutritCircuit.matrix C) *
          (permGate σ⁻¹ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) := by
        rw [← hC, Matrix.mul_assoc]
    _ = (permGate σ⁻¹ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) := by rw [hmul, Matrix.one_mul]

private theorem invertRev3Circuit_isOver {N : ℕ} {C : QutritCircuit N}
    (hC : QutritCircuit.IsOver rev3GateSet C) :
    QutritCircuit.IsOver rev3GateSet (invertRev3Circuit C) := by
  rw [QutritCircuit.isOver_iff] at hC ⊢
  intro g hg
  simp only [invertRev3Circuit, List.mem_map, List.mem_reverse] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have hp := PlacedQutritGate.isOver_iff.mp (hC g₀ hg₀)
  rw [PlacedQutritGate.isOver_iff]
  simp only [rev3GateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
  cases g₀ with
  | mk ar gt w =>
    simp only [Sigma.mk.inj_iff] at hp
    rcases hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have h' : gt = permGate permCC2X := eq_of_heq h; subst h'
      right; left
      have hinv : (permGate permCC2X)⁻¹ = permGate permCC2X⁻¹ := by
        apply inv_eq_of_mul_eq_one_right; rw [← permGate_mul, mul_inv_cancel, permGate_one]
      simp [invertRev3Gate, hinv]
    · have h' : gt = permGate permCC2X⁻¹ := eq_of_heq h; subst h'
      left
      have hinv : (permGate permCC2X⁻¹)⁻¹ = permGate permCC2X := by
        apply inv_eq_of_mul_eq_one_right; rw [← permGate_mul, inv_mul_cancel, permGate_one]
      simp [invertRev3Gate, hinv]
    · have h' : gt = permGate permM2 := eq_of_heq h; subst h'
      right; right; right
      have hinv : (permGate permM2)⁻¹ = permGate permM2⁻¹ := by
        apply inv_eq_of_mul_eq_one_right; rw [← permGate_mul, mul_inv_cancel, permGate_one]
      simp [invertRev3Gate, hinv]
    · have h' : gt = permGate permM2⁻¹ := eq_of_heq h; subst h'
      right; right; left
      have hinv : (permGate permM2⁻¹)⁻¹ = permGate permM2 := by
        apply inv_eq_of_mul_eq_one_right; rw [← permGate_mul, inv_mul_cancel, permGate_one]
      simp [invertRev3Gate, hinv]

/-- Explicit permutation implemented by `genStaircaseDirty` on `2r + 3` wires. -/
private def staircaseDirtyPerm (Q : ZMod 3 → ZMod 3 → ZMod 3) (r : ℕ) :
    Equiv.Perm (Fin (2 * r + 3) → ZMod 3) where
  toFun x i :=
    if i.1 < r + 2 then x i
    else x i + if ∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < i.1 - r → x c = 2
      then Q (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) else 0
  invFun x i :=
    if i.1 < r + 2 then x i
    else x i - if ∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < i.1 - r → x c = 2
      then Q (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) else 0
  left_inv x := by
    ext i
    dsimp only
    by_cases hi : i.1 < r + 2
    · simp only [hi, ↓reduceIte]
    · have h0 : (⟨0, by omega⟩ : Fin (2 * r + 3)).1 < r + 2 := Nat.zero_lt_succ _
      have h1 : (⟨1, by omega⟩ : Fin (2 * r + 3)).1 < r + 2 :=
        Nat.succ_lt_succ (Nat.zero_lt_succ _)
      simp only [hi, h0, h1, ↓reduceIte]
      have hc : (∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < i.1 - r →
          (if c.1 < r + 2 then x c else
            x c + if ∀ d : Fin (2 * r + 3), 2 ≤ d.1 → d.1 < c.1 - r → x d = 2
              then Q (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) else 0) = 2) ↔
          ∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < i.1 - r → x c = 2 := by
        refine forall_congr' fun c ↦ imp_congr_right fun _ ↦ imp_congr_right fun hc2 ↦ ?_
        have hlt : c.1 < r + 2 := by omega
        simp only [hlt, ↓reduceIte]
      simp only [hc]; ring
  right_inv x := by
    ext i
    dsimp only
    by_cases hi : i.1 < r + 2
    · simp only [hi, ↓reduceIte]
    · have h0 : (⟨0, by omega⟩ : Fin (2 * r + 3)).1 < r + 2 := Nat.zero_lt_succ _
      have h1 : (⟨1, by omega⟩ : Fin (2 * r + 3)).1 < r + 2 :=
        Nat.succ_lt_succ (Nat.zero_lt_succ _)
      simp only [hi, h0, h1, ↓reduceIte]
      have hc : (∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < i.1 - r →
          (if c.1 < r + 2 then x c else
            x c - if ∀ d : Fin (2 * r + 3), 2 ≤ d.1 → d.1 < c.1 - r → x d = 2
              then Q (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) else 0) = 2) ↔
          ∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < i.1 - r → x c = 2 := by
        refine forall_congr' fun c ↦ imp_congr_right fun _ ↦ imp_congr_right fun hc2 ↦ ?_
        have hlt : c.1 < r + 2 := by omega
        simp only [hlt, ↓reduceIte]
      simp only [hc]; ring

private theorem genStaircaseDirty_matrix (Q : ZMod 3 → ZMod 3 → ZMod 3)
    (σ_base : Equiv.Perm (Fin 3 → ZMod 3))
    (hσ_base : ∀ v : Fin 3 → ZMod 3, σ_base v = ![v 0, v 1, v 2 + Q (v 0) (v 1)])
    (r : ℕ) :
    QutritCircuit.matrix (genStaircaseDirty (permGate σ_base) r) =
      (permGate (staircaseDirtyPerm Q r) :
        Matrix (Fin (2 * r + 3) → ZMod 3) (Fin (2 * r + 3) → ZMod 3) ℂ) := by
  induction r with
  | zero =>
    simp only [genStaircaseDirty, QutritCircuit.matrix_singleton, PlacedQutritGate.matrix_eq,
      placeQutrit_permGate]
    congr 1; apply congrArg permGate; ext x i
    have h0 : liftPerm σ_base (wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) x =
        ![x 0, x 1, x 2 + Q (x 0) (x 1)] := by
      ext j
      have hc := congrFun (liftPerm_comp σ_base
        (wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) x) j
      rw [hσ_base] at hc
      fin_cases j <;> simpa [wire3_apply] using hc
    rw [h0]
    fin_cases i
    · rfl
    · rfl
    · change x 2 + Q (x 0) (x 1) =
        if (2 : ℕ) < 2 then x 2
        else x 2 + if ∀ c : Fin 3, 2 ≤ c.1 → c.1 < 2 → x c = 2 then Q (x 0) (x 1) else 0
      have hvac : ∀ c : Fin 3, 2 ≤ c.1 → c.1 < 2 → x c = 2 := fun _ h1 h2 ↦ by omega
      rw [ite_of_false (show ¬ (2 : ℕ) < 2 by omega), ite_of_true hvac]
  | succ r ih =>
    simp only [genStaircaseDirty, QutritCircuit.matrix_append, QutritCircuit.matrix_singleton,
      PlacedQutritGate.matrix_eq, QutritCircuit.matrix_mapWires, ih, placeQutrit_permGate]
    let N := 2 * (r + 1) + 3
    let wStep : Fin 3 ↪ Fin N :=
      wire3 ⟨2 * r + 3, by omega⟩ ⟨r + 2, by omega⟩ ⟨2 * r + 4, by omega⟩
        (by intro h; have := Fin.mk.inj h; omega)
        (by intro h; have := Fin.mk.inj h; omega)
        (by intro h; have := Fin.mk.inj h; omega)
    let pM := liftPerm permM2 wStep
    let pMi := liftPerm permM2⁻¹ wStep
    let pPrev := liftPerm (staircaseDirtyPerm Q r) (embStaircasePrev r)
    have hprod : (permGate pM : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
        (permGate pPrev : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
        (permGate pMi : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) =
        (permGate (pM * pPrev * pMi) : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) := by
      simp only [permGate_mul]; rfl
    change (permGate pM : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
        (permGate pPrev : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
        (permGate pMi : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) = _
    rw [hprod]; congr 1; apply congrArg permGate
    ext x i
    -- Evaluate pMi x, pPrev (pMi x), and pM (pPrev (pMi x)) coordinate-wise
    have hpMi_ne : ∀ (u : Fin N → ZMod 3) (k : Fin N), k.1 ≠ 2 * r + 4 → pMi u k = u k := by
      intro u k hk
      by_cases h0 : k = ⟨2 * r + 3, by omega⟩
      · subst h0; exact congrFun (liftPerm_comp permM2⁻¹ wStep u) 0
      · by_cases h1 : k = ⟨r + 2, by omega⟩
        · subst h1; exact congrFun (liftPerm_comp permM2⁻¹ wStep u) 1
        · exact liftPerm_not_mem permM2⁻¹ wStep u fun a ha ↦ by
            fin_cases a
            · exact h0 ha.symm
            · exact h1 ha.symm
            · exact hk (congrArg Fin.val ha.symm)
    have hpMi_last : ∀ u : Fin N → ZMod 3,
        pMi u ⟨2 * r + 4, by omega⟩ =
          u ⟨2 * r + 4, by omega⟩ -
            if u ⟨r + 2, by omega⟩ = 2 then u ⟨2 * r + 3, by omega⟩ else 0 := fun u ↦
      congrFun (liftPerm_comp permM2⁻¹ wStep u) 2
    have hpM_ne : ∀ (u : Fin N → ZMod 3) (k : Fin N), k.1 ≠ 2 * r + 4 → pM u k = u k := by
      intro u k hk
      by_cases h0 : k = ⟨2 * r + 3, by omega⟩
      · subst h0; exact congrFun (liftPerm_comp permM2 wStep u) 0
      · by_cases h1 : k = ⟨r + 2, by omega⟩
        · subst h1; exact congrFun (liftPerm_comp permM2 wStep u) 1
        · exact liftPerm_not_mem permM2 wStep u fun a ha ↦ by
            fin_cases a
            · exact h0 ha.symm
            · exact h1 ha.symm
            · exact hk (congrArg Fin.val ha.symm)
    have hpM_last : ∀ u : Fin N → ZMod 3,
        pM u ⟨2 * r + 4, by omega⟩ =
          u ⟨2 * r + 4, by omega⟩ +
            if u ⟨r + 2, by omega⟩ = 2 then u ⟨2 * r + 3, by omega⟩ else 0 := fun u ↦
      congrFun (liftPerm_comp permM2 wStep u) 2
    have hpPrev_not_last : ∀ u : Fin N → ZMod 3,
        pPrev u ⟨2 * r + 4, by omega⟩ = u ⟨2 * r + 4, by omega⟩ := fun u ↦
      liftPerm_not_mem _ (embStaircasePrev r) u fun a ha ↦ by
        have hv := congrArg Fin.val ha; rw [embStaircasePrev_val] at hv
        have ha_lt : a.1 < 2 * r + 3 := a.isLt
        dsimp at hv; split_ifs at hv <;> omega
    have hpPrev_not_ctrl : ∀ u : Fin N → ZMod 3,
        pPrev u ⟨r + 2, by omega⟩ = u ⟨r + 2, by omega⟩ := fun u ↦
      liftPerm_not_mem _ (embStaircasePrev r) u fun a ha ↦ by
        have hv := congrArg Fin.val ha; rw [embStaircasePrev_val] at hv
        have ha_lt : a.1 < 2 * r + 3 := a.isLt
        dsimp at hv; split_ifs at hv <;> omega
    have hpPrev_lt : ∀ (u : Fin N → ZMod 3) (k : Fin N) (hk : k.1 < r + 2),
        pPrev u k = u k := fun u k hk ↦ by
      have hidx : embStaircasePrev r ⟨k.1, by omega⟩ = k := by
        apply Fin.ext; rw [embStaircasePrev_val]; simp [hk]
      have hc := congrFun (liftPerm_comp (staircaseDirtyPerm Q r) (embStaircasePrev r) u)
        ⟨k.1, by omega⟩
      rw [Function.comp_apply, hidx] at hc
      rw [hc]; simp [staircaseDirtyPerm, hk, hidx]
    have hpPrev_mid : ∀ (u : Fin N → ZMod 3) (k : Fin N) (hk1 : r + 3 ≤ k.1)
        (hk2 : k.1 ≤ 2 * r + 3),
        pPrev u k = u k +
          if ∀ c : Fin N, 2 ≤ c.1 → c.1 < k.1 - (r + 1) → u c = 2
          then Q (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) else 0 := fun u k hk1 hk2 ↦ by
      have hidx : embStaircasePrev r ⟨k.1 - 1, by omega⟩ = k := by
        apply Fin.ext; rw [embStaircasePrev_val]
        have hnot : ¬ (⟨k.1 - 1, by omega⟩ : Fin (2 * r + 3)).1 < r + 2 := by
          change ¬ k.1 - 1 < r + 2; omega
        simp only [hnot, ↓reduceIte]; change k.1 - 1 + 1 = k.1; omega
      have hc := congrFun (liftPerm_comp (staircaseDirtyPerm Q r) (embStaircasePrev r) u)
        ⟨k.1 - 1, by omega⟩
      rw [Function.comp_apply, hidx] at hc
      rw [hc]; dsimp only [staircaseDirtyPerm, Equiv.coe_fn_mk]
      have hnot : ¬ k.1 - 1 < r + 2 := by omega
      simp only [hnot, ↓reduceIte, Function.comp_apply, hidx]
      have h0 : embStaircasePrev r ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [embStaircasePrev_val]; simp
      have h1 : embStaircasePrev r ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
        apply Fin.ext; rw [embStaircasePrev_val]; simp
      rw [h0, h1]
      have hcond : (∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < k.1 - 1 - r →
            u (embStaircasePrev r c) = 2) ↔
          ∀ c : Fin N, 2 ≤ c.1 → c.1 < k.1 - (r + 1) → u c = 2 := by
        constructor
        · intro h c hc1 hc2
          have hc' := h ⟨c.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hce : embStaircasePrev r ⟨c.1, by omega⟩ = c := by
            apply Fin.ext; rw [embStaircasePrev_val]
            have hlt : (⟨c.1, by omega⟩ : Fin (2 * r + 3)).1 < r + 2 := by dsimp; omega
            simp only [hlt, ↓reduceIte]
          rwa [hce] at hc'
        · intro h c hc1 hc2
          have hce : embStaircasePrev r c = ⟨c.1, by omega⟩ := by
            apply Fin.ext; rw [embStaircasePrev_val]
            have hlt : c.1 < r + 2 := by omega
            simp only [hlt, ↓reduceIte]
          rw [hce]; exact h ⟨c.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      simp only [hcond]
    simp only [Equiv.Perm.mul_apply]
    by_cases hi1 : i.1 < r + 2
    · rw [hpM_ne _ i (by omega), hpPrev_lt _ i hi1, hpMi_ne _ i (by omega)]
      simp [staircaseDirtyPerm, show i.1 < r + 1 + 2 by omega]
    · by_cases hi2 : i.1 = r + 2
      · have hi' : i = ⟨r + 2, by omega⟩ := Fin.ext hi2
        rw [hi', hpM_ne _ _ (by dsimp; omega), hpPrev_not_ctrl,
          hpMi_ne _ _ (by dsimp; omega)]
        simp [staircaseDirtyPerm]
      · by_cases hi3 : i.1 ≤ 2 * r + 3
        · rw [hpM_ne _ i (by omega), hpPrev_mid _ i (by omega) hi3, hpMi_ne _ i (by omega)]
          have h0 : pMi x ⟨0, by omega⟩ = x ⟨0, by omega⟩ :=
            hpMi_ne x _ (by change 0 ≠ 2 * r + 4; omega)
          have h1 : pMi x ⟨1, by omega⟩ = x ⟨1, by omega⟩ :=
            hpMi_ne x _ (by change 1 ≠ 2 * r + 4; omega)
          have hc : (∀ c : Fin N, 2 ≤ c.1 → c.1 < i.1 - (r + 1) → pMi x c = 2) ↔
              ∀ c : Fin N, 2 ≤ c.1 → c.1 < i.1 - (r + 1) → x c = 2 :=
            forall_congr' fun c ↦ imp_congr_right fun _ ↦ imp_congr_right fun hlt ↦ by
              rw [hpMi_ne x c (by omega)]
          rw [h0, h1]
          simp only [hc, staircaseDirtyPerm, Equiv.coe_fn_mk,
            show ¬ i.1 < r + 1 + 2 by omega, ↓reduceIte]
          rfl
        · have hi_lt : i.1 < 2 * (r + 1) + 3 := i.isLt
          have hi4 : i = ⟨2 * r + 4, by omega⟩ := Fin.ext (by change i.1 = 2 * r + 4; omega)
          rw [hi4, hpM_last, hpPrev_not_last, hpPrev_not_ctrl, hpMi_last,
            hpPrev_mid _ ⟨2 * r + 3, by omega⟩ (by change r + 3 ≤ 2 * r + 3; omega) le_rfl]
          have h0 : pMi x ⟨0, by omega⟩ = x ⟨0, by omega⟩ :=
            hpMi_ne x _ (by change 0 ≠ 2 * r + 4; omega)
          have h1 : pMi x ⟨1, by omega⟩ = x ⟨1, by omega⟩ :=
            hpMi_ne x _ (by change 1 ≠ 2 * r + 4; omega)
          have h2 : pMi x ⟨r + 2, by omega⟩ = x ⟨r + 2, by omega⟩ :=
            hpMi_ne x _ (by change r + 2 ≠ 2 * r + 4; omega)
          have h3 : pMi x ⟨2 * r + 3, by omega⟩ = x ⟨2 * r + 3, by omega⟩ :=
            hpMi_ne x _ (by change 2 * r + 3 ≠ 2 * r + 4; omega)
          have hsub1 : 2 * r + 3 - (r + 1) = r + 2 := by omega
          have hc : (∀ c : Fin N, 2 ≤ c.1 → c.1 < 2 * r + 3 - (r + 1) → pMi x c = 2) ↔
              ∀ c : Fin N, 2 ≤ c.1 → c.1 < r + 2 → x c = 2 := by
            rw [hsub1]
            exact forall_congr' fun c ↦ imp_congr_right fun _ ↦ imp_congr_right fun hlt ↦ by
              rw [hpMi_ne x c (by omega)]
          rw [h0, h1, h2, h3]
          simp only [hc, staircaseDirtyPerm, Equiv.coe_fn_mk,
            show ¬ (⟨2 * r + 4, by omega⟩ : Fin N).1 < r + 1 + 2 by
              change ¬ 2 * r + 4 < r + 1 + 2; omega, ↓reduceIte]
          have hall_iff : (x ⟨r + 2, by omega⟩ = 2 ∧
                ∀ c : Fin N, 2 ≤ c.1 → c.1 < r + 2 → x c = 2) ↔
              ∀ c : Fin N, 2 ≤ c.1 → c.1 < 2 * r + 4 - (r + 1) → x c = 2 := by
            constructor
            · rintro ⟨hr2, hlt⟩ c hc1 hc2
              by_cases hcr : c.1 < r + 2
              · exact hlt c hc1 hcr
              · have : c = ⟨r + 2, by omega⟩ := Fin.ext (by change c.1 = r + 2; omega)
                rwa [this]
            · intro h
              exact ⟨h ⟨r + 2, by omega⟩ (by change 2 ≤ r + 2; omega)
                  (by change r + 2 < 2 * r + 4 - (r + 1); omega),
                fun c hc1 hc2 ↦ h c hc1 (by omega)⟩
          by_cases hr2 : x ⟨r + 2, by omega⟩ = 2
          · by_cases hlt : ∀ c : Fin N, 2 ≤ c.1 → c.1 < r + 2 → x c = 2
            · have hall : ∀ c : Fin N, 2 ≤ c.1 → c.1 < 2 * r + 4 - (r + 1) → x c = 2 :=
                hall_iff.mp ⟨hr2, hlt⟩
              rw [ite_of_true hr2, ite_of_true hr2, ite_of_true hlt, ite_of_true hall]
              ring
            · have hnot : ¬ ∀ c : Fin N, 2 ≤ c.1 → c.1 < 2 * r + 4 - (r + 1) → x c = 2 :=
                fun h ↦ hlt (hall_iff.mpr h).2
              rw [ite_of_true hr2, ite_of_true hr2, ite_of_false hlt, ite_of_false hnot]
              ring
          · have hnot : ¬ ∀ c : Fin N, 2 ≤ c.1 → c.1 < 2 * r + 4 - (r + 1) → x c = 2 :=
              fun h ↦ hr2 (hall_iff.mpr h).1
            rw [ite_of_false hr2, ite_of_false hr2, ite_of_false hnot]
            ring

/-- Clean staircase circuit on `2r + 3` wires: restores ALL `r` borrowed ancillae and adds
`Q (x 0) (x 1) * [∀ c ∈ [2, r+1], x c = 2]` to target wire `2r + 2`. Length `≤ 4r + 2`. -/
private def genStaircaseClean (base : QutritGate 3) : (r : ℕ) → QutritCircuit (2 * r + 3)
  | 0 => genStaircaseDirty base 0
  | r + 1 =>
    QutritCircuit.mapWires (embStaircasePrev r) (invertRev3Circuit (genStaircaseDirty base r)) ++
      genStaircaseDirty base (r + 1)

private theorem genStaircaseClean_length (base : QutritGate 3) (r : ℕ) :
    (genStaircaseClean base r).length ≤ 4 * r + 2 := by
  cases r with
  | zero => simp [genStaircaseClean, genStaircaseDirty_length]
  | succ r =>
    simp only [genStaircaseClean, List.length_append, QutritCircuit.length_mapWires,
      invertRev3Circuit_length, genStaircaseDirty_length]
    omega

private theorem genStaircaseClean_isOver {base : QutritGate 3}
    (hbase : (⟨3, base⟩ : Σ k, QutritGate k) ∈ rev3GateSet) (r : ℕ) :
    QutritCircuit.IsOver rev3GateSet (genStaircaseClean base r) := by
  cases r with
  | zero => exact genStaircaseDirty_isOver hbase 0
  | succ r =>
    exact ((invertRev3Circuit_isOver (genStaircaseDirty_isOver hbase r)).mapWires _).append
      (genStaircaseDirty_isOver hbase (r + 1))

/-- Explicit clean permutation implemented by `genStaircaseClean` on `2r + 3` wires. -/
private def staircaseCleanPerm (Q : ZMod 3 → ZMod 3 → ZMod 3) (r : ℕ) :
    Equiv.Perm (Fin (2 * r + 3) → ZMod 3) where
  toFun x i :=
    if i.1 = 2 * r + 2 then
      x i + if ∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < r + 2 → x c = 2
        then Q (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) else 0
    else x i
  invFun x i :=
    if i.1 = 2 * r + 2 then
      x i - if ∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < r + 2 → x c = 2
        then Q (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) else 0
    else x i
  left_inv x := by
    ext i
    dsimp only
    by_cases hi : i.1 = 2 * r + 2
    · have h0 : (⟨0, by omega⟩ : Fin (2 * r + 3)).1 ≠ 2 * r + 2 := by change 0 ≠ 2 * r + 2; omega
      have h1 : (⟨1, by omega⟩ : Fin (2 * r + 3)).1 ≠ 2 * r + 2 := by change 1 ≠ 2 * r + 2; omega
      simp only [hi, h0, h1, ↓reduceIte]
      have hc : (∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < r + 2 →
          (if c.1 = 2 * r + 2 then
            x c + if ∀ d : Fin (2 * r + 3), 2 ≤ d.1 → d.1 < r + 2 → x d = 2
              then Q (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) else 0
            else x c) = 2) ↔
          ∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < r + 2 → x c = 2 :=
        forall_congr' fun c ↦ imp_congr_right fun _ ↦ imp_congr_right fun hlt ↦ by
          have hne : c.1 ≠ 2 * r + 2 := by omega
          simp only [hne, ↓reduceIte]
      simp only [hc]; ring
    · simp only [hi, ↓reduceIte]
  right_inv x := by
    ext i
    dsimp only
    by_cases hi : i.1 = 2 * r + 2
    · have h0 : (⟨0, by omega⟩ : Fin (2 * r + 3)).1 ≠ 2 * r + 2 := by change 0 ≠ 2 * r + 2; omega
      have h1 : (⟨1, by omega⟩ : Fin (2 * r + 3)).1 ≠ 2 * r + 2 := by change 1 ≠ 2 * r + 2; omega
      simp only [hi, h0, h1, ↓reduceIte]
      have hc : (∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < r + 2 →
          (if c.1 = 2 * r + 2 then
            x c - if ∀ d : Fin (2 * r + 3), 2 ≤ d.1 → d.1 < r + 2 → x d = 2
              then Q (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) else 0
            else x c) = 2) ↔
          ∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < r + 2 → x c = 2 :=
        forall_congr' fun c ↦ imp_congr_right fun _ ↦ imp_congr_right fun hlt ↦ by
          have hne : c.1 ≠ 2 * r + 2 := by omega
          simp only [hne, ↓reduceIte]
      simp only [hc]; ring
    · simp only [hi, ↓reduceIte]

private theorem genStaircaseClean_matrix (Q : ZMod 3 → ZMod 3 → ZMod 3)
    (σ_base : Equiv.Perm (Fin 3 → ZMod 3))
    (hσ_base : ∀ v : Fin 3 → ZMod 3, σ_base v = ![v 0, v 1, v 2 + Q (v 0) (v 1)])
    (r : ℕ) :
    QutritCircuit.matrix (genStaircaseClean (permGate σ_base) r) =
      (permGate (staircaseCleanPerm Q r) :
        Matrix (Fin (2 * r + 3) → ZMod 3) (Fin (2 * r + 3) → ZMod 3) ℂ) := by
  cases r with
  | zero =>
    rw [genStaircaseClean, genStaircaseDirty_matrix Q σ_base hσ_base 0]
    congr 1; apply congrArg permGate; ext x i
    fin_cases i
    · rfl
    · rfl
    · change (if (2 : ℕ) < 2 then x 2 else
          x 2 + if ∀ c : Fin 3, 2 ≤ c.1 → c.1 < 2 → x c = 2 then Q (x 0) (x 1) else 0) =
        if (2 : ℕ) = 2 then
          x 2 + if ∀ c : Fin 3, 2 ≤ c.1 → c.1 < 2 → x c = 2 then Q (x 0) (x 1) else 0
        else x 2
      simp only [show ¬ (2 : ℕ) < 2 by omega, ↓reduceIte]
  | succ r =>
    simp only [genStaircaseClean, QutritCircuit.matrix_append, QutritCircuit.matrix_mapWires,
      invertRev3Circuit_matrix_perm (genStaircaseDirty_matrix Q σ_base hσ_base r),
      genStaircaseDirty_matrix Q σ_base hσ_base (r + 1), placeQutrit_permGate]
    let N := 2 * (r + 1) + 3
    have hprod : (permGate (liftPerm (staircaseDirtyPerm Q r)⁻¹ (embStaircasePrev r)) :
          Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
        (permGate (staircaseDirtyPerm Q (r + 1)) :
          Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) =
        (permGate (liftPerm (staircaseDirtyPerm Q r)⁻¹ (embStaircasePrev r) *
          staircaseDirtyPerm Q (r + 1)) :
          Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) := by
      change ((permGate (liftPerm (staircaseDirtyPerm Q r)⁻¹ (embStaircasePrev r)) *
        permGate (staircaseDirtyPerm Q (r + 1)) : QutritGate N) :
        Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) = _
      rw [← permGate_mul]
    change (permGate (liftPerm (staircaseDirtyPerm Q r)⁻¹ (embStaircasePrev r)) :
        Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
      (permGate (staircaseDirtyPerm Q (r + 1)) :
        Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) = _
    rw [hprod]
    congr 1; apply congrArg permGate
    ext x i
    rw [Equiv.Perm.mul_apply]
    by_cases hi1 : i.1 < r + 2
    · have hidx : embStaircasePrev r ⟨i.1, by omega⟩ = i := by
        apply Fin.ext; rw [embStaircasePrev_val]; simp [hi1]
      have hc := congrFun (liftPerm_comp (staircaseDirtyPerm Q r)⁻¹ (embStaircasePrev r)
        (staircaseDirtyPerm Q (r + 1) x)) ⟨i.1, by omega⟩
      rw [Function.comp_apply, hidx] at hc
      rw [hc]
      change (staircaseDirtyPerm Q r).symm _ ⟨i.1, by omega⟩ = _
      simp [staircaseDirtyPerm, staircaseCleanPerm, hi1, show i.1 < r + 1 + 2 by omega,
        show i.1 ≠ 2 * (r + 1) + 2 by omega, hidx]
    · by_cases hi2 : i.1 = r + 2
      · have hnot : ∀ a : Fin (2 * r + 3), embStaircasePrev r a ≠ i := fun a ha ↦ by
          have hv := congrArg Fin.val ha; rw [embStaircasePrev_val] at hv
          have ha_lt : a.1 < 2 * r + 3 := a.isLt
          split_ifs at hv <;> omega
        rw [liftPerm_not_mem _ _ _ hnot]
        simp [staircaseDirtyPerm, staircaseCleanPerm, hi2]; omega
      · by_cases hi3 : i.1 ≤ 2 * r + 3
        · have hidx : embStaircasePrev r ⟨i.1 - 1, by omega⟩ = i := by
            apply Fin.ext; rw [embStaircasePrev_val]
            have hnot : ¬ (⟨i.1 - 1, by omega⟩ : Fin (2 * r + 3)).1 < r + 2 := by
              change ¬ i.1 - 1 < r + 2; omega
            simp only [hnot, ↓reduceIte]; change i.1 - 1 + 1 = i.1; omega
          have hc := congrFun (liftPerm_comp (staircaseDirtyPerm Q r)⁻¹ (embStaircasePrev r)
            (staircaseDirtyPerm Q (r + 1) x)) ⟨i.1 - 1, by omega⟩
          rw [Function.comp_apply, hidx] at hc
          rw [hc]
          change (staircaseDirtyPerm Q r).symm _ ⟨i.1 - 1, by omega⟩ = _
          simp only [staircaseDirtyPerm, staircaseCleanPerm, Equiv.coe_fn_symm_mk,
            Equiv.coe_fn_mk, Function.comp_apply, hidx, show ¬ i.1 - 1 < r + 2 by omega,
            show ¬ i.1 < r + 1 + 2 by omega, show i.1 ≠ 2 * (r + 1) + 2 by omega, ↓reduceIte]
          have h0 : embStaircasePrev r ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            apply Fin.ext; rw [embStaircasePrev_val]; simp
          have h1 : embStaircasePrev r ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
            apply Fin.ext; rw [embStaircasePrev_val]; simp
          rw [h0, h1]
          have h0lt : (⟨0, by omega⟩ : Fin N).1 < r + 1 + 2 := Nat.zero_lt_succ _
          have h1lt : (⟨1, by omega⟩ : Fin N).1 < r + 1 + 2 :=
            Nat.succ_lt_succ (Nat.zero_lt_succ _)
          simp only [h0lt, h1lt, ↓reduceIte]
          have hcond : (∀ c : Fin (2 * r + 3), 2 ≤ c.1 → c.1 < i.1 - 1 - r →
                (if (embStaircasePrev r c).1 < r + 1 + 2 then x (embStaircasePrev r c) else
                  x (embStaircasePrev r c) +
                    if ∀ d : Fin N, 2 ≤ d.1 → d.1 < (embStaircasePrev r c).1 - (r + 1) → x d = 2
                    then Q (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
                    else 0) = 2) ↔
              ∀ c : Fin N, 2 ≤ c.1 → c.1 < i.1 - (r + 1) → x c = 2 := by
            constructor
            · intro h c hc1 hc2
              have hce : embStaircasePrev r ⟨c.1, by omega⟩ = c := by
                apply Fin.ext; rw [embStaircasePrev_val]
                have hlt : (⟨c.1, by omega⟩ : Fin (2 * r + 3)).1 < r + 2 := by
                  change c.1 < r + 2; omega
                simp only [hlt, ↓reduceIte]
              have hc' := h ⟨c.1, by omega⟩ (by change 2 ≤ c.1; omega)
                (by change c.1 < i.1 - 1 - r; omega)
              rw [hce] at hc'
              have hlt2 : c.1 < r + 1 + 2 := by omega
              simp only [hlt2, ↓reduceIte] at hc'
              exact hc'
            · intro h c hc1 hc2
              have hce : embStaircasePrev r c = ⟨c.1, by omega⟩ := by
                apply Fin.ext; rw [embStaircasePrev_val]
                have hlt : c.1 < r + 2 := by omega
                simp only [hlt, ↓reduceIte]
              rw [hce]
              have hlt2 : (⟨c.1, by omega⟩ : Fin N).1 < r + 1 + 2 := by
                change c.1 < r + 1 + 2; omega
              simp only [hlt2, ↓reduceIte]
              exact h ⟨c.1, by omega⟩ (by change 2 ≤ c.1; omega)
                (by change c.1 < i.1 - (r + 1); omega)
          dsimp only [N] at hcond
          rw [ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)]; ring
        · have hnot : ∀ a : Fin (2 * r + 3), embStaircasePrev r a ≠ i := fun a ha ↦ by
            have hv := congrArg Fin.val ha; rw [embStaircasePrev_val] at hv
            have ha_lt : a.1 < 2 * r + 3 := a.isLt
            split_ifs at hv <;> omega
          rw [liftPerm_not_mem _ _ _ hnot]
          have hi_lt : i.1 < 2 * (r + 1) + 3 := i.isLt
          have hi4 : i.1 = 2 * (r + 1) + 2 := by omega
          have hsub : 2 * (r + 1) + 2 - (r + 1) = r + 1 + 2 := by omega
          simp only [staircaseDirtyPerm, staircaseCleanPerm, Equiv.coe_fn_mk, hi4, ↓reduceIte,
            show ¬ 2 * (r + 1) + 2 < r + 1 + 2 by omega, hsub]

/-- Linear-size `O(m + 1)` representation of `C^m_{|2⟩} X` over `G_1` using 1 borrowed ancilla. -/
theorem multiCtrlX_linear_G1 :
    ∃ C_mcx : ℕ, ∀ m : ℕ,
      ∃ C : QutritCircuit ((m + 1) + 1),
        QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C ∧
        CircuitRepresentsBorrowed C
          (ofTritMatrix (gateMultiCtrlX m :
            Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ)) ∧
        C.length ≤ C_mcx * (m + 1) := by
  obtain ⟨K3, hK3⟩ := exists_rev3_sim_G1
  -- Fixed constant circuits for m = 0, 1, 2, 3
  have hsmall : ∀ m : ℕ,
      ∃ C : QutritCircuit ((m + 1) + 1),
        QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C ∧
        CircuitRepresentsBorrowed C
          (ofTritMatrix (gateMultiCtrlX m :
            Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ)) := fun m ↦ by
    obtain ⟨C0, hC0o, hC0r⟩ := representsBorrowed_iff.mp (multiCtrlX_ancilla_free_classicalRev m)
    obtain ⟨C1, hC1o, hC1r, _⟩ :=
      compile_circuit_borrowed_bound (classicalRev_sim_cliffordCyclotomic_bound 1) C0 hC0o
    have hm := circuitRepresentsBorrowed_iff.mp hC0r
    rw [toTritMatrix_ofTritMatrix, gateMultiCtrlX, placeQutrit_permGate] at hm
    have h1 : liftPerm (permMultiCtrlX m) (Fin.castAddEmb 0) = permMultiCtrlX m := by
      ext x i; exact congrFun (liftPerm_comp (permMultiCtrlX m) (Fin.castAddEmb 0) x) i
    rw [h1] at hm; rw [hm] at hC1r
    exact ⟨C1, hC1o, hC1r⟩
  obtain ⟨C0, h0o, h0r⟩ := hsmall 0
  obtain ⟨C1, h1o, h1r⟩ := hsmall 1
  obtain ⟨C2, h2o, h2r⟩ := hsmall 2
  obtain ⟨C3, h3o, h3r⟩ := hsmall 3
  let Ksmall := max (max C0.length C1.length) (max C2.length C3.length)
  refine ⟨max Ksmall (10 * K3), fun m ↦ ?_⟩
  by_cases hm4 : m < 4
  · interval_cases m
    · exact ⟨C0, h0o, h0r, by omega⟩
    · exact ⟨C1, h1o, h1r, by omega⟩
    · exact ⟨C2, h2o, h2r, by omega⟩
    · exact ⟨C3, h3o, h3r, by omega⟩
  · -- Split-half for m ≥ 4 on N = m + 2 wires:
    -- controls 0..m1-1 (m1 = m / 2 ≥ 2), controls m1..m-1 (m2 = m - m1 ≥ 2), target m, ancilla m+1
    let N := (m + 1) + 1
    let m1 := m / 2
    let m2 := m - m1
    have hm1 : 2 ≤ m1 := by omega
    have hm2 : 2 ≤ m2 := by omega
    have hm12 : m1 + m2 = m := by omega
    have hle1 : m1 - 2 ≤ m2 := by omega
    have hle2 : m2 - 1 ≤ m1 := by omega
    let r1 := m1 - 2
    let r2 := m2 - 1
    -- Embedding for staircaseClean (permGate permCC2X) r1:
    -- controls 0..m1-1 -> 0..m1-1; ancillae r1 -> m1..m1+r1-1; target -> m + 1
    let embA : Fin (2 * r1 + 3) ↪ Fin N :=
      { toFun := fun i ↦
          if h1 : i.1 < r1 + 2 then ⟨i.1, by omega⟩
          else if h2 : i.1 < 2 * r1 + 2 then ⟨m1 + (i.1 - (r1 + 2)), by omega⟩
          else ⟨m + 1, by omega⟩
        inj' := fun i j hij ↦ by
          dsimp at hij
          split_ifs at hij <;> (have := Fin.mk.inj hij; exact Fin.ext (by omega)) }
    -- Embedding for staircaseClean (permGate permM2) r2:
    -- input 0 -> m + 1; controls 1..r2+1 -> m1..m-1; ancillae r2 -> 0..r2-1; target -> m
    let embB : Fin (2 * r2 + 3) ↪ Fin N :=
      { toFun := fun i ↦
          if h0 : i.1 = 0 then ⟨m + 1, by omega⟩
          else if h1 : i.1 < r2 + 2 then ⟨m1 + (i.1 - 1), by omega⟩
          else if h2 : i.1 < 2 * r2 + 2 then ⟨i.1 - (r2 + 2), by omega⟩
          else ⟨m, by omega⟩
        inj' := fun i j hij ↦ by
          dsimp at hij
          split_ifs at hij <;> (have := Fin.mk.inj hij; exact Fin.ext (by omega)) }
    let circA := QutritCircuit.mapWires embA (genStaircaseClean (permGate permCC2X) r1)
    let circAi := QutritCircuit.mapWires embA
      (invertRev3Circuit (genStaircaseClean (permGate permCC2X) r1))
    let circB := QutritCircuit.mapWires embB (genStaircaseClean (permGate permM2) r2)
    let circBi := QutritCircuit.mapWires embB
      (invertRev3Circuit (genStaircaseClean (permGate permM2) r2))
    let C3 : QutritCircuit N := circAi ++ circB ++ circA ++ circBi
    have hC3_over : QutritCircuit.IsOver rev3GateSet C3 := by
      have hA : QutritCircuit.IsOver rev3GateSet (genStaircaseClean (permGate permCC2X) r1) :=
        genStaircaseClean_isOver (by simp [rev3GateSet]) r1
      have hB : QutritCircuit.IsOver rev3GateSet (genStaircaseClean (permGate permM2) r2) :=
        genStaircaseClean_isOver (by simp [rev3GateSet]) r2
      exact (((invertRev3Circuit_isOver hA).mapWires embA).append (hB.mapWires embB)).append
        (hA.mapWires embA) |>.append ((invertRev3Circuit_isOver hB).mapWires embB)
    have hC3_len : C3.length ≤ 10 * (m + 1) := by
      simp only [C3, circA, circAi, circB, circBi, List.length_append,
        QutritCircuit.length_mapWires, invertRev3Circuit_length]
      have h1 := genStaircaseClean_length (permGate permCC2X) r1
      have h2 := genStaircaseClean_length (permGate permM2) r2
      omega
    -- Verify the permutation of C3 equals liftPerm (permMultiCtrlX m) (Fin.castAddEmb 1)
    let QA : ZMod 3 → ZMod 3 → ZMod 3 := fun u v ↦ if u = 2 ∧ v = 2 then 1 else 0
    let QB : ZMod 3 → ZMod 3 → ZMod 3 := fun u v ↦ if v = 2 then u else 0
    have hCC2X_eval : ∀ v : Fin 3 → ZMod 3, permCC2X v = ![v 0, v 1, v 2 + QA (v 0) (v 1)] := by
      intro v; ext i; fin_cases i
      · rfl
      · rfl
      · change v 2 + (if ∀ j : Fin 2, v (Fin.castSucc j) = 2 then 1 else 0) =
          v 2 + if v 0 = 2 ∧ v 1 = 2 then 1 else 0
        have hiff : (∀ j : Fin 2, v (Fin.castSucc j) = 2) ↔ v 0 = 2 ∧ v 1 = 2 :=
          ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ j ↦ by fin_cases j <;> assumption⟩
        simp only [hiff]
    have hM2_eval : ∀ v : Fin 3 → ZMod 3, permM2 v = ![v 0, v 1, v 2 + QB (v 0) (v 1)] :=
      fun _ ↦ rfl
    let pA := liftPerm (staircaseCleanPerm QA r1) embA
    let pB := liftPerm (staircaseCleanPerm QB r2) embB
    have hC3_mat : QutritCircuit.matrix C3 =
        (permGate (pA⁻¹ * pB * pA * pB⁻¹) : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) := by
      simp only [C3, circA, circAi, circB, circBi, QutritCircuit.matrix_append,
        QutritCircuit.matrix_mapWires,
        genStaircaseClean_matrix QA permCC2X hCC2X_eval r1,
        genStaircaseClean_matrix QB permM2 hM2_eval r2,
        invertRev3Circuit_matrix_perm (genStaircaseClean_matrix QA permCC2X hCC2X_eval r1),
        invertRev3Circuit_matrix_perm (genStaircaseClean_matrix QB permM2 hM2_eval r2),
        placeQutrit_permGate, liftPerm_inv]
      change (permGate pA⁻¹ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
          (permGate pB : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
          (permGate pA : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) *
          (permGate pB⁻¹ : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) = _
      change ((permGate pA⁻¹ * permGate pB * permGate pA * permGate pB⁻¹ : QutritGate N) :
          Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) = _
      simp only [permGate_mul]
    have hembA_val : ∀ a : Fin (2 * r1 + 3), (embA a).1 =
        if a.1 < r1 + 2 then a.1 else if a.1 < 2 * r1 + 2 then m1 + (a.1 - (r1 + 2)) else m + 1 :=
      fun a ↦ by
        change (if h1 : a.1 < r1 + 2 then (⟨a.1, _⟩ : Fin N)
          else if h2 : a.1 < 2 * r1 + 2 then ⟨m1 + (a.1 - (r1 + 2)), _⟩ else ⟨m + 1, _⟩).1 = _
        split_ifs <;> rfl
    have hembB_val : ∀ a : Fin (2 * r2 + 3), (embB a).1 =
        if a.1 = 0 then m + 1 else if a.1 < r2 + 2 then m1 + (a.1 - 1)
          else if a.1 < 2 * r2 + 2 then a.1 - (r2 + 2) else m :=
      fun a ↦ by
        change (if h0 : a.1 = 0 then (⟨m + 1, _⟩ : Fin N)
          else if h1 : a.1 < r2 + 2 then ⟨m1 + (a.1 - 1), _⟩
          else if h2 : a.1 < 2 * r2 + 2 then ⟨a.1 - (r2 + 2), _⟩ else ⟨m, _⟩).1 = _
        split_ifs <;> rfl
    have hperm_eq : pA⁻¹ * pB * pA * pB⁻¹ = liftPerm (permMultiCtrlX m) (Fin.castAddEmb 1) := by
      let PA (x : Fin N → ZMod 3) : ZMod 3 :=
        if ∀ j : Fin m, j.1 < m1 → x ⟨j.1, by omega⟩ = 2 then 1 else 0
      let PB (x : Fin N → ZMod 3) : ZMod 3 :=
        if ∀ j : Fin m, m1 ≤ j.1 → x ⟨j.1, by omega⟩ = 2 then 1 else 0
      have hpA_eval : ∀ (u : Fin N → ZMod 3) (k : Fin N),
          pA u k = if k.1 = m + 1 then u k + PA u else u k := by
        intro u k
        by_cases hk : k.1 = m + 1
        · have hidx : embA ⟨2 * r1 + 2, by omega⟩ = k := by
            apply Fin.ext; rw [hembA_val]
            have h1 : ¬ (⟨2 * r1 + 2, by omega⟩ : Fin (2 * r1 + 3)).1 < r1 + 2 := by
              change ¬ 2 * r1 + 2 < r1 + 2; omega
            have h2 : ¬ (⟨2 * r1 + 2, by omega⟩ : Fin (2 * r1 + 3)).1 < 2 * r1 + 2 := by
              change ¬ 2 * r1 + 2 < 2 * r1 + 2; omega
            simp only [h1, h2, ↓reduceIte]; omega
          have hc := congrFun (liftPerm_comp (staircaseCleanPerm QA r1) embA u)
            ⟨2 * r1 + 2, by omega⟩
          rw [Function.comp_apply, hidx] at hc
          rw [hc]; simp only [hk, ↓reduceIte, staircaseCleanPerm, Equiv.coe_fn_mk,
            Function.comp_apply, hidx]
          have he0 : embA ⟨0, by omega⟩ = ⟨0, by omega⟩ := by apply Fin.ext; rw [hembA_val]; simp
          have he1 : embA ⟨1, by omega⟩ = ⟨1, by omega⟩ := by apply Fin.ext; rw [hembA_val]; simp
          rw [he0, he1]
          have hiff : ((∀ c : Fin (2 * r1 + 3), 2 ≤ c.1 → c.1 < r1 + 2 → u (embA c) = 2) ∧
                u ⟨0, by omega⟩ = 2 ∧ u ⟨1, by omega⟩ = 2) ↔
              ∀ j : Fin m, j.1 < m1 → u ⟨j.1, by omega⟩ = 2 := by
            constructor
            · rintro ⟨hge, h0, h1⟩ j hj
              by_cases hj0 : j.1 = 0
              · convert h0
              · by_cases hj1 : j.1 = 1
                · convert h1
                · have hce : embA ⟨j.1, by omega⟩ = ⟨j.1, by omega⟩ := by
                    apply Fin.ext; rw [hembA_val]
                    have hlt : (⟨j.1, by omega⟩ : Fin (2 * r1 + 3)).1 < r1 + 2 := by
                      change j.1 < r1 + 2; omega
                    simp only [hlt, ↓reduceIte]
                  have hge' := hge ⟨j.1, by omega⟩ (by change 2 ≤ j.1; omega)
                    (by change j.1 < r1 + 2; omega)
                  rwa [hce] at hge'
            · intro h
              refine ⟨fun c hc1 hc2 ↦ ?_, h ⟨0, by omega⟩ (by change 0 < m1; omega),
                h ⟨1, by omega⟩ (by change 1 < m1; omega)⟩
              have hce : embA c = ⟨c.1, by omega⟩ := by
                apply Fin.ext; rw [hembA_val]; simp only [hc2, ↓reduceIte]
              rw [hce]; exact h ⟨c.1, by omega⟩ (by change c.1 < m1; omega)
          dsimp only [QA, PA]
          by_cases hpa : ∀ j : Fin m, j.1 < m1 → u ⟨j.1, by omega⟩ = 2
          · obtain ⟨hge, h0, h1⟩ := hiff.mpr hpa
            rw [ite_of_true hge, ite_of_true ⟨h0, h1⟩, ite_of_true hpa]
          · rw [ite_of_false hpa]
            split_ifs with hge h01
            · exact absurd (hiff.mp ⟨hge, h01⟩) hpa
            · rfl
            · rfl
        · simp only [hk, ↓reduceIte]
          by_cases hex : ∃ a : Fin (2 * r1 + 3), embA a = k
          · obtain ⟨a, rfl⟩ := hex
            have hc := congrFun (liftPerm_comp (staircaseCleanPerm QA r1) embA u) a
            rw [Function.comp_apply] at hc
            rw [hc]; simp only [staircaseCleanPerm, Equiv.coe_fn_mk, Function.comp_apply]
            have ha_ne : a.1 ≠ 2 * r1 + 2 := fun heq ↦ hk (by
              rw [hembA_val, heq]
              have h1 : ¬ 2 * r1 + 2 < r1 + 2 := by omega
              have h2 : ¬ 2 * r1 + 2 < 2 * r1 + 2 := by omega
              simp only [h1, h2, ↓reduceIte])
            simp only [ha_ne, ↓reduceIte]
          · push Not at hex; exact liftPerm_not_mem _ embA u hex
      have hpAi_eval : ∀ (u : Fin N → ZMod 3) (k : Fin N),
          pA⁻¹ u k = if k.1 = m + 1 then u k - PA u else u k := fun u k ↦ by
        have h : pA (fun j ↦ if j.1 = m + 1 then u j - PA u else u j) = u := by
          ext j; rw [hpA_eval]
          have hPA : PA (fun i ↦ if i.1 = m + 1 then u i - PA u else u i) = PA u := by
            dsimp only [PA]
            congr 1; exact propext (forall_congr' fun r ↦ imp_congr_right fun _ ↦ by
              have hne : (⟨r.1, by omega⟩ : Fin N).1 ≠ m + 1 := by dsimp; omega
              simp only [hne, ↓reduceIte])
          rw [hPA]
          by_cases hj : j.1 = m + 1 <;> simp [hj]
        exact congrFun (Equiv.Perm.inv_eq_iff_eq.mpr h.symm) k
      have hpB_eval : ∀ (u : Fin N → ZMod 3) (k : Fin N),
          pB u k = if k.1 = m then u k + u ⟨m + 1, by omega⟩ * PB u else u k := by
        intro u k
        by_cases hk : k.1 = m
        · have hidx : embB ⟨2 * r2 + 2, by omega⟩ = k := by
            apply Fin.ext; rw [hembB_val]
            have h0 : (⟨2 * r2 + 2, by omega⟩ : Fin (2 * r2 + 3)).1 ≠ 0 := by dsimp; omega
            have h1 : ¬ (⟨2 * r2 + 2, by omega⟩ : Fin (2 * r2 + 3)).1 < r2 + 2 := by dsimp; omega
            have h2 : ¬ (⟨2 * r2 + 2, by omega⟩ : Fin (2 * r2 + 3)).1 < 2 * r2 + 2 := by
              change ¬ 2 * r2 + 2 < 2 * r2 + 2; omega
            simp only [h0, h1, h2, ↓reduceIte]; omega
          have hc := congrFun (liftPerm_comp (staircaseCleanPerm QB r2) embB u)
            ⟨2 * r2 + 2, by omega⟩
          rw [Function.comp_apply, hidx] at hc
          rw [hc]; simp only [hk, ↓reduceIte, staircaseCleanPerm, Equiv.coe_fn_mk,
            Function.comp_apply, hidx]
          have he0 : embB ⟨0, by omega⟩ = ⟨m + 1, by omega⟩ := by
            apply Fin.ext; rw [hembB_val]; simp
          have he1 : embB ⟨1, by omega⟩ = ⟨m1, by omega⟩ := by
            apply Fin.ext; rw [hembB_val]
            have h0 : (⟨1, by omega⟩ : Fin (2 * r2 + 3)).1 ≠ 0 := by change 1 ≠ 0; omega
            have h1 : (⟨1, by omega⟩ : Fin (2 * r2 + 3)).1 < r2 + 2 := by change 1 < r2 + 2; omega
            simp only [h0, h1, ↓reduceIte]; change m1 + (1 - 1) = m1; omega
          rw [he0, he1]
          have hiff : ((∀ c : Fin (2 * r2 + 3), 2 ≤ c.1 → c.1 < r2 + 2 → u (embB c) = 2) ∧
                u ⟨m1, by omega⟩ = 2) ↔
              ∀ j : Fin m, m1 ≤ j.1 → u ⟨j.1, by omega⟩ = 2 := by
            constructor
            · rintro ⟨hge, hm1v⟩ j hj
              by_cases hjm1 : j.1 = m1
              · convert hm1v
              · have hce : embB ⟨j.1 - m1 + 1, by omega⟩ = ⟨j.1, by omega⟩ := by
                  apply Fin.ext; rw [hembB_val]
                  have h0 : (⟨j.1 - m1 + 1, by omega⟩ : Fin (2 * r2 + 3)).1 ≠ 0 := by
                    change j.1 - m1 + 1 ≠ 0; omega
                  have h1 : (⟨j.1 - m1 + 1, by omega⟩ : Fin (2 * r2 + 3)).1 < r2 + 2 := by
                    change j.1 - m1 + 1 < r2 + 2; omega
                  simp only [h0, h1, ↓reduceIte]; change m1 + (j.1 - m1 + 1 - 1) = j.1; omega
                have hge' := hge ⟨j.1 - m1 + 1, by omega⟩ (by change 2 ≤ j.1 - m1 + 1; omega)
                  (by change j.1 - m1 + 1 < r2 + 2; omega)
                rwa [hce] at hge'
            · intro h
              refine ⟨fun c hc1 hc2 ↦ ?_, h ⟨m1, by omega⟩ (by change m1 ≤ m1; omega)⟩
              have hce : embB c = ⟨m1 + (c.1 - 1), by omega⟩ := by
                apply Fin.ext; rw [hembB_val]
                have h0 : c.1 ≠ 0 := by omega
                simp only [h0, hc2, ↓reduceIte]
              rw [hce]; exact h ⟨m1 + (c.1 - 1), by omega⟩ (by change m1 ≤ m1 + (c.1 - 1); omega)
          dsimp only [QB, PB]
          by_cases hpb : ∀ j : Fin m, m1 ≤ j.1 → u ⟨j.1, by omega⟩ = 2
          · obtain ⟨hge, hm1v⟩ := hiff.mpr hpb
            rw [ite_of_true hge, ite_of_true hm1v, ite_of_true hpb, mul_one]
          · rw [ite_of_false hpb, mul_zero]
            split_ifs with hge hm1v
            · exact absurd (hiff.mp ⟨hge, hm1v⟩) hpb
            · rfl
            · rfl
        · simp only [hk, ↓reduceIte]
          by_cases hex : ∃ a : Fin (2 * r2 + 3), embB a = k
          · obtain ⟨a, rfl⟩ := hex
            have hc := congrFun (liftPerm_comp (staircaseCleanPerm QB r2) embB u) a
            rw [Function.comp_apply] at hc
            rw [hc]; simp only [staircaseCleanPerm, Equiv.coe_fn_mk, Function.comp_apply]
            have ha_ne : a.1 ≠ 2 * r2 + 2 := fun heq ↦ hk (by
              rw [hembB_val, heq]
              have h0 : 2 * r2 + 2 ≠ 0 := by omega
              have h1 : ¬ 2 * r2 + 2 < r2 + 2 := by omega
              have h2 : ¬ 2 * r2 + 2 < 2 * r2 + 2 := by omega
              simp only [h0, h1, h2, ↓reduceIte])
            simp only [ha_ne, ↓reduceIte]
          · push Not at hex; exact liftPerm_not_mem _ embB u hex
      have hpBi_eval : ∀ (u : Fin N → ZMod 3) (k : Fin N),
          pB⁻¹ u k = if k.1 = m then u k - u ⟨m + 1, by omega⟩ * PB u else u k := fun u k ↦ by
        have h : pB (fun j ↦ if j.1 = m then u j - u ⟨m + 1, by omega⟩ * PB u else u j) = u := by
          ext j; rw [hpB_eval]
          have hPB : PB (fun i ↦ if i.1 = m then u i - u ⟨m + 1, by omega⟩ * PB u else u i) =
              PB u := by
            dsimp only [PB]
            congr 1; exact propext (forall_congr' fun r ↦ imp_congr_right fun _ ↦ by
              have hne : (⟨r.1, by omega⟩ : Fin N).1 ≠ m := by dsimp; omega
              simp only [hne, ↓reduceIte])
          rw [hPB]
          have hne_m1 : (⟨m + 1, by omega⟩ : Fin N).1 ≠ m := by dsimp; omega
          simp only [hne_m1, ↓reduceIte]
          by_cases hj : j.1 = m <;> simp [hj]
        exact congrFun (Equiv.Perm.inv_eq_iff_eq.mpr h.symm) k
      -- Now evaluate (pA⁻¹ * pB * pA * pB⁻¹) x at every coordinate i!
      ext x i
      have hPA_step : ∀ u : Fin N → ZMod 3,
          (∀ j : Fin m, u ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩) → PA u = PA x := fun u hu ↦ by
        dsimp only [PA]; congr 1
        exact propext (forall_congr' fun j ↦ imp_congr_right fun _ ↦ by rw [hu j])
      have hPB_step : ∀ u : Fin N → ZMod 3,
          (∀ j : Fin m, u ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩) → PB u = PB x := fun u hu ↦ by
        dsimp only [PB]; congr 1
        exact propext (forall_congr' fun j ↦ imp_congr_right fun _ ↦ by rw [hu j])
      have hPA1 : PA (pB⁻¹ x) = PA x := hPA_step _ fun j ↦ by
        rw [hpBi_eval]
        have hne : (⟨j.1, by omega⟩ : Fin N).1 ≠ m := by dsimp; omega
        simp only [hne, ↓reduceIte]
      have hPB1 : PB (pA (pB⁻¹ x)) = PB x := hPB_step _ fun j ↦ by
        rw [hpA_eval]
        have hne1 : (⟨j.1, by omega⟩ : Fin N).1 ≠ m + 1 := by dsimp; omega
        have hne2 : (⟨j.1, by omega⟩ : Fin N).1 ≠ m := by dsimp; omega
        simp only [hne1, ↓reduceIte]; rw [hpBi_eval]; simp only [hne2, ↓reduceIte]
      have hPA2 : PA (pB (pA (pB⁻¹ x))) = PA x := hPA_step _ fun j ↦ by
        rw [hpB_eval]
        have hne1 : (⟨j.1, by omega⟩ : Fin N).1 ≠ m + 1 := by dsimp; omega
        have hne2 : (⟨j.1, by omega⟩ : Fin N).1 ≠ m := by dsimp; omega
        simp only [hne2, ↓reduceIte]; rw [hpA_eval]; simp only [hne1, ↓reduceIte]
        rw [hpBi_eval]; simp only [hne2, ↓reduceIte]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        hpAi_eval, hPA2, hpB_eval, hPB1]
      by_cases him : i.1 = m
      · have hi' : i = Fin.castAddEmb 1 (Fin.last m) := Fin.ext (by simp [him])
        rw [hi']
        have hR := congrFun (liftPerm_comp (permMultiCtrlX m) (Fin.castAddEmb 1) x) (Fin.last m)
        rw [Function.comp_apply] at hR; rw [hR]
        have hPA_PB : PA x * PB x = if ∀ j : Fin m, x (Fin.castAddEmb 1 (Fin.castSucc j)) = 2
            then 1 else 0 := by
          dsimp only [PA, PB]
          have hall : ((∀ j : Fin m, j.1 < m1 → x ⟨j.1, by omega⟩ = 2) ∧
                ∀ j : Fin m, m1 ≤ j.1 → x ⟨j.1, by omega⟩ = 2) ↔
              ∀ j : Fin m, x (Fin.castAddEmb 1 (Fin.castSucc j)) = 2 := by
            constructor
            · rintro ⟨h1, h2⟩ j
              by_cases hj : j.1 < m1
              · exact h1 j hj
              · exact h2 j (by omega)
            · intro h; exact ⟨fun j _ ↦ h j, fun j _ ↦ h j⟩
          by_cases h : ∀ j : Fin m, x (Fin.castAddEmb 1 (Fin.castSucc j)) = 2
          · obtain ⟨h1, h2⟩ := hall.mpr h
            rw [ite_of_true h1, ite_of_true h2, ite_of_true h, mul_one]
          · rw [ite_of_false h]
            split_ifs with h1 h2
            · exact absurd (hall.mp ⟨h1, h2⟩) h
            · simp
            · simp
            · simp
        have hval_m : (Fin.castAddEmb 1 (Fin.last m)).1 = m := by simp
        have hne_mm1 : m ≠ m + 1 := by omega
        have hne_m1m : (⟨m + 1, by omega⟩ : Fin N).1 ≠ m := by change m + 1 ≠ m; omega
        simp only [hval_m, hne_mm1, ↓reduceIte]
        rw [hpA_eval, hpBi_eval, hpA_eval, hpBi_eval]
        simp only [hval_m, hne_mm1, hne_m1m, ↓reduceIte, hPA1,
          permMultiCtrlX, Equiv.coe_fn_mk, Function.comp_apply]
        rw [← hPA_PB]; ring
      · by_cases hi1 : i.1 = m + 1
        · have hnot : ∀ a : Fin (m + 1), Fin.castAddEmb 1 a ≠ i := fun a ha ↦ by
            have := congrArg Fin.val ha; simp at this; omega
          rw [liftPerm_not_mem _ _ _ hnot]
          have hne_m1m : m + 1 ≠ m := by omega
          simp only [hi1, hne_m1m, ↓reduceIte]
          rw [hpA_eval, hpBi_eval]
          simp only [hi1, hne_m1m, ↓reduceIte, hPA1]
          ring
        · have hi_lt : i.1 < m := by omega
          have hidx : Fin.castAddEmb 1 ⟨i.1, by omega⟩ = i := Fin.ext rfl
          have hR := congrFun (liftPerm_comp (permMultiCtrlX m) (Fin.castAddEmb 1) x)
            ⟨i.1, by omega⟩
          rw [Function.comp_apply, hidx] at hR; rw [hR]
          simp only [hi1, him, ↓reduceIte]
          rw [hpA_eval, hpBi_eval]
          simp only [hi1, him, ↓reduceIte, permMultiCtrlX, Equiv.coe_fn_mk, Function.comp_apply,
            hidx, show (⟨i.1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m by
              intro h; have := congrArg Fin.val h; simp at this; omega]
    obtain ⟨C_G1, hG1_o, hG1_m, hG1_l⟩ := compile_in_place_rev3 (by omega : 4 ≤ N) hK3 C3 hC3_over
    refine ⟨C_G1, hG1_o, circuitRepresentsBorrowed_iff.mpr ?_, ?_⟩
    · rw [hG1_m, hC3_mat, hperm_eq, toTritMatrix_ofTritMatrix, gateMultiCtrlX, placeQutrit_permGate]
    · calc C_G1.length ≤ K3 * C3.length := hG1_l
        _ ≤ K3 * (10 * (m + 1)) := Nat.mul_le_mul_left K3 hC3_len
        _ = (10 * K3) * (m + 1) := by ring
        _ ≤ max Ksmall (10 * K3) * (m + 1) := Nat.mul_le_mul_right _ (le_max_right _ _)

end

end Papers.arxiv_2405_08136
