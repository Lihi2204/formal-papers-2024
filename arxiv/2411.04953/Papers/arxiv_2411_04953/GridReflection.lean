module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.NekomataParity
public import Papers.arxiv_2411_04953.UnitaryDecomp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact-Weight Phase Gates and Column Reflections for the Grid Construction

This module formalizes the single-column primitives for Section 3 (`PMAJ`, `main.tex:311-374`) of
Daniel Grier and Jackson Morris, *"Quantum Threshold is Powerful"* (`arXiv:2411.04953`):

1. **Exact-weight phase gates over `QTC`**: for `k < n`, the Hamming-slice phase gate
   `U_{exactWeightSet n k}` is implemented exactly with depth `2`, size `2`, and `1` clean ancilla
   using two `thresholdGate`s (`thresholdGate n k` and `thresholdGate n (k + 1)`).
2. **Reflection `R_{ψ_S}`**: for any parity-restricted `S ⊆ {0, 1}^n` (`n ≥ 1`),
   `reflectPsiCircuit hn S` is a depth-`≤ 3`, size-`≤ 3` `QAC_S` circuit whose output
   `φ = R_{ψ_S} |1^n⟩` satisfies `|⟨0^n | φ⟩|^2 = 4 γ_0 γ_1` and `|⟨1^n | φ⟩|^2 = (1 - 2 γ_1)^2`.

## Main definitions

* `exactWeightSet`, `notAll`, `exactWeightPhaseCircuit`: Hamming slice `{x | |x| = k}` and its
  depth-2 `QTC` phase-kickback circuit.
* `reflectZeroCircuit`, `preparePsiCircuit`, `reflectPsiCircuit`: reflection primitives.

## Main results

* `exactImplements_exactWeightPhaseCircuit`: exactness of the depth-2 `QTC` slice phase gate.
* `eval_preparePsiCircuit_zero_one`, `reflectPsiCircuit_probs`: exact amplitudes and column
  outcome probabilities of `R_{ψ_S} |1^n⟩`.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Exact-Weight Sets and Depth-2 `QTC` Phase-Kickback Circuit -/

/-- The Hamming slice `{x ∈ {0, 1}^n | |x| = k}`. -/
def exactWeightSet (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => hammingWeight x = k

theorem mem_exactWeightSet_iff {n k : ℕ} {x : Fin n → Bool} :
    x ∈ exactWeightSet n k ↔ hammingWeight x = k := by
  simp [exactWeightSet]

theorem isParityRestricted_exactWeightSet (n k : ℕ) :
    IsParityRestricted (exactWeightSet n k) := by
  rw [isParityRestricted_iff]
  intro s₁ hs₁ s₂ hs₂
  rw [mem_exactWeightSet_iff] at hs₁ hs₂
  rw [hs₁, hs₂]

theorem card_exactWeightSet (n k : ℕ) : (exactWeightSet n k).card = n.choose k := by
  have hbij : (exactWeightSet n k).card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun i => x i = true) ?_ ?_ ?_
    · intro x hx
      rw [mem_exactWeightSet_iff, hammingWeight_eq] at hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx⟩
    · intro x₁ _ x₂ _ h
      funext i
      have hi : i ∈ Finset.univ.filter (fun j => x₁ j = true) ↔
          i ∈ Finset.univ.filter (fun j => x₂ j = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · rw [mem_exactWeightSet_iff, hammingWeight_eq]
        convert hs.2 using 2
        ext i; simp
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- Single-qubit `X` layer on all `n` qubits (`depth = 0`, `size = 0`). -/
noncomputable def notAll (n : ℕ) : LayeredCircuit n :=
  LayeredCircuit.seq ((List.finRange n).map fun q => LayeredCircuit.singleQubitGate Gate.not q)

theorem depth_notAll (n : ℕ) : (notAll n).depth = 0 := by
  simp [notAll, LayeredCircuit.depth_seq, Function.comp_def]

theorem size_notAll (n : ℕ) : (notAll n).size = 0 := by
  simp [notAll, LayeredCircuit.size_seq, Function.comp_def]

theorem isOver_notAll (B : Set (Σ k, Gate k)) (n : ℕ) : (notAll n).IsOver B := by
  refine LayeredCircuit.isOver_seq fun E hE => ?_
  rcases List.mem_map.mp hE with ⟨q, _, rfl⟩
  exact LayeredCircuit.isOver_singleQubitGate B Gate.not q

private theorem eval_singleNot_ket {N : ℕ} (q : Fin N) (x : Fin N → Bool) :
    (LayeredCircuit.singleQubitGate Gate.not q).eval (ket x) =
      ket (Function.update x q (!x q)) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, singleQubitGate_matrix, ket_apply]
  by_cases hy : y = Function.update x q (!x q)
  · subst hy
    have hrest : ∀ j : Fin N, j ≠ q → Function.update x q (!x q) j = x j :=
      fun j hj => Function.update_of_ne hj _ _
    rw [ite_eq_left hrest, ite_eq_left rfl, Gate.not_apply]
    have hq : Function.update x q (!x q) q = !x q := Function.update_self q _ _
    rw [hq]
    exact ite_eq_left rfl
  · rw [ite_eq_right hy]
    by_cases hrest : ∀ j : Fin N, j ≠ q → y j = x j
    · rw [ite_eq_left hrest, Gate.not_apply]
      have hne : (fun _ : Fin 1 => y q) ≠ fun _ => !x q := fun h => by
        have hq : y q = !x q := congrFun h 0
        exact hy (funext fun j => by
          by_cases hj : j = q
          · subst hj; rw [hq, Function.update_self]
          · rw [hrest j hj, Function.update_of_ne hj])
      exact ite_eq_right hne
    · exact ite_eq_right hrest

theorem eval_notAll_ket (n : ℕ) (x : Fin n → Bool) :
    (notAll n).eval (ket x) = ket (fun i => !x i) := by
  have hgen : ∀ (l : List (Fin n)) (hl : l.Nodup) (y : Fin n → Bool),
      (LayeredCircuit.seq (l.map fun q => LayeredCircuit.singleQubitGate Gate.not q)).eval
        (ket y) = ket (fun i => if i ∈ l then !y i else y i) := by
    intro l
    induction l with
    | nil =>
      intro _ y; simp [LayeredCircuit.eval_seq_nil]
    | cons a t ih =>
      intro hl y
      rw [List.nodup_cons] at hl
      rw [List.map_cons, LayeredCircuit.eval_seq_cons, eval_singleNot_ket, ih hl.2]
      congr 1; funext i
      by_cases hi : i = a
      · subst hi
        simp [hl.1]
      · simp [hi]
  rw [notAll, hgen (List.finRange n) (List.nodup_finRange n) x]
  congr 1; funext i; simp [List.mem_finRange]

private def exactWeightEmb (n : ℕ) : Fin (n + 1) ↪ Fin (n + 1) :=
  ⟨fun i => if h : i.1 = 0 then Fin.last n else ⟨i.1 - 1, by omega⟩,
    fun i j hij => by
      dsimp only at hij
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left hi, dite_eq_right hj] at hij
        have hv := congrArg Fin.val hij; simp at hv; omega
      · rw [dite_eq_right hi, dite_eq_left hj] at hij
        have hv := congrArg Fin.val hij; simp at hv; omega
      · rw [dite_eq_right hi, dite_eq_right hj] at hij
        have hv := congrArg Fin.val hij; dsimp only at hv; exact Fin.ext (by omega)⟩

private theorem exactWeightEmb_zero (n : ℕ) : exactWeightEmb n 0 = Fin.last n :=
  Fin.ext (by simp [exactWeightEmb])

private theorem exactWeightEmb_succ (n : ℕ) (i : Fin n) :
    exactWeightEmb n i.succ = i.castSucc :=
  Fin.ext (by simp [exactWeightEmb])

private theorem placedGate_eval_embedState {k N : ℕ} (U : Gate k) (e : Fin k ↪ Fin N)
    (u : Fin N → Bool) (ψ : Qubits k) :
    PlacedGate.eval ⟨k, U, e⟩ (embedState e u ψ) = embedState e u (unitaryEquiv U ψ) := by
  have h1 : PlacedGate.eval ⟨k, U, e⟩ (embedState e u ψ) =
      ((LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩).mapWires e).eval
        (embedState e u ψ) := by
    simp [LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_mapWires, Circuit.mapWires,
      PlacedGate.mapWires, Function.Embedding.refl_trans]
  rw [h1, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_eq_unitaryEquiv,
    LayeredCircuit.matrix_singleGate]
  have hmat : (⟨k, U, Function.Embedding.refl _⟩ : PlacedGate k).matrix = U := by
    apply Subtype.ext; ext a b
    rw [PlacedGate.matrix_apply, ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]; rfl
  rw [hmat]

/-- Depth-`2`, size-`2`, `1`-ancilla `QTC` circuit implementing `U_{exactWeightSet n k}`
(`main.tex:404`) via phase kickback on `thresholdGate n k` and `thresholdGate n (k + 1)`. -/
noncomputable def exactWeightPhaseCircuit (n k : ℕ) : LayeredCircuit (n + 1) :=
  let Xanc := LayeredCircuit.singleQubitGate (n := n + 1) Gate.not (Fin.last n)
  let Hanc := LayeredCircuit.singleQubitGate (n := n + 1) Gate.hadamard (Fin.last n)
  let th1 := LayeredCircuit.singleGate ⟨n + 1, thresholdGate n k, exactWeightEmb n⟩
  let th2 := LayeredCircuit.singleGate ⟨n + 1, thresholdGate n (k + 1), exactWeightEmb n⟩
  LayeredCircuit.seq [Xanc, Hanc, th1, th2, Hanc, Xanc]

theorem depth_exactWeightPhaseCircuit (n k : ℕ) :
    (exactWeightPhaseCircuit n k).depth = 2 := by
  simp [exactWeightPhaseCircuit, LayeredCircuit.depth_seq]

theorem size_exactWeightPhaseCircuit (n k : ℕ) :
    (exactWeightPhaseCircuit n k).size = 2 := by
  simp [exactWeightPhaseCircuit, LayeredCircuit.size_seq]

theorem isOver_exactWeightPhaseCircuit {n k : ℕ} (hk : k < n) :
    (exactWeightPhaseCircuit n k).IsOver qtcGates := by
  refine LayeredCircuit.isOver_seq fun E hE => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl
  · exact LayeredCircuit.isOver_singleQubitGate _ _ _
  · exact LayeredCircuit.isOver_singleQubitGate _ _ _
  · exact LayeredCircuit.isOver_singleGate (thresholdGate_mem_qtcGates (by omega))
  · exact LayeredCircuit.isOver_singleGate (thresholdGate_mem_qtcGates (by omega))
  · exact LayeredCircuit.isOver_singleQubitGate _ _ _
  · exact LayeredCircuit.isOver_singleQubitGate _ _ _

private theorem eval_singleH_ket {N : ℕ} (q : Fin N) (x : Fin N → Bool) :
    (LayeredCircuit.singleQubitGate Gate.hadamard q).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x q false) +
          (if x q then (-1 : ℂ) else 1) • ket (Function.update x q true)) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, singleQubitGate_matrix]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    ket_apply]
  have hFT : Function.update x q false ≠ Function.update x q true := fun h => by
    have := congrFun h q; simp at this
  by_cases hrest : ∀ j : Fin N, j ≠ q → y j = x j
  · rw [ite_eq_left hrest]
    have hH : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ => y q) (fun _ => x q) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y q && x q then (-1 : ℂ) else 1) := by
      rw [Gate.hadamard_apply]
      cases y q <;> cases x q <;> simp
    rw [hH]
    cases hyq : y q
    · have hF : y = Function.update x q false := funext fun j => by
        by_cases hj : j = q
        · subst hj; rw [hyq, Function.update_self]
        · rw [hrest j hj, Function.update_of_ne hj]
      have hT : y ≠ Function.update x q true := fun h => hFT (hF.symm.trans h)
      rw [ite_eq_left hF, ite_eq_right hT]; simp
    · have hT : y = Function.update x q true := funext fun j => by
        by_cases hj : j = q
        · subst hj; rw [hyq, Function.update_self]
        · rw [hrest j hj, Function.update_of_ne hj]
      have hF : y ≠ Function.update x q false := fun h => hFT (h.symm.trans hT)
      rw [ite_eq_right hF, ite_eq_left hT]; simp
  · rw [ite_eq_right hrest]
    have hF : y ≠ Function.update x q false := fun h => hrest fun j hj => by
      rw [h, Function.update_of_ne hj]
    have hT : y ≠ Function.update x q true := fun h => hrest fun j hj => by
      rw [h, Function.update_of_ne hj]
    rw [ite_eq_right hF, ite_eq_right hT]; simp

theorem exactImplements_exactWeightPhaseCircuit (n k : ℕ) :
    ExactImplements (parityRestrictedGate (exactWeightSet n k))
      (exactWeightPhaseCircuit n k) := by
  rw [exactImplements_iff]
  intro ψ
  rw [← sum_smul_ket ψ, embedZero_eq_embedState, embedZero_eq_embedState]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ => congrArg (ψ.ofLp x • ·) ?_
  rw [← embedZero_eq_embedState, ← embedZero_eq_embedState, embedZero_ket,
    eval_parityRestrictedGate_ket, embedZero_smul, embedZero_ket]
  have hinp : inputPad n 1 x = snocBit x false := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [inputPad_apply]
    · simp [inputPad_apply, snocBit_apply, j.isLt]
  rw [hinp]
  have hupd (b c : Bool) : Function.update (snocBit x b) (Fin.last n) c = snocBit x c := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · rw [Function.update_of_ne (Fin.castSucc_ne_last j)]; simp [snocBit_apply]
  have hth (t : ℕ) (b : Bool) :
      (LayeredCircuit.singleGate ⟨n + 1, thresholdGate n t, exactWeightEmb n⟩).eval
        (ket (snocBit x b)) =
        ket (snocBit x (b ^^ decide (t ≤ hammingWeight x))) := by
    have hst : ket (snocBit x b) =
        embedState (exactWeightEmb n) (snocBit x b) (ket (consBit b x)) := by
      rw [embedState_ket]; congr 1; funext q
      refine Fin.lastCases ?_ (fun j => ?_) q
      · conv_rhs => rw [← exactWeightEmb_zero, glue_apply_emb]
        simp
      · conv_rhs => rw [← exactWeightEmb_succ, glue_apply_emb]
        simp [snocBit_apply, consBit_apply]
    rw [hst, LayeredCircuit.eval_singleGate, placedGate_eval_embedState, eval_thresholdGate_ket,
      embedState_ket]
    congr 1; funext q
    refine Fin.lastCases ?_ (fun j => ?_) q
    · conv_lhs => rw [← exactWeightEmb_zero, glue_apply_emb]
      simp
    · conv_lhs => rw [← exactWeightEmb_succ, glue_apply_emb]
      simp [snocBit_apply, consBit_apply]
  have hth_minus (t : ℕ) :
      (LayeredCircuit.singleGate ⟨n + 1, thresholdGate n t, exactWeightEmb n⟩).eval
        (ket (snocBit x false) + (-1 : ℂ) • ket (snocBit x true)) =
        (if t ≤ hammingWeight x then (-1 : ℂ) else 1) •
          (ket (snocBit x false) + (-1 : ℂ) • ket (snocBit x true)) := by
    rw [map_add, map_smul, hth, hth]
    by_cases ht : t ≤ hammingWeight x
    · simp only [ht, decide_true, Bool.false_xor, Bool.true_xor, Bool.not_true, ↓reduceIte]
      module
    · simp only [ht, decide_false, Bool.false_xor, Bool.true_xor, Bool.not_false, ↓reduceIte]
      module
  simp only [exactWeightPhaseCircuit, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
  rw [eval_singleNot_ket, snocBit_last, hupd, Bool.not_false, eval_singleH_ket, snocBit_last,
    hupd, hupd]
  simp only [↓reduceIte, map_smul, hth_minus, smul_smul]
  have hH2 :
      (LayeredCircuit.singleQubitGate Gate.hadamard (Fin.last n)).eval
        (ket (snocBit x false) + (-1 : ℂ) • ket (snocBit x true)) =
      ((2 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (snocBit x true) := by
    rw [map_add, map_smul, eval_singleH_ket, eval_singleH_ket, snocBit_last, snocBit_last,
      hupd, hupd, hupd, hupd]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    push_cast; module
  rw [hH2, map_smul, eval_singleNot_ket, snocBit_last, hupd, Bool.not_true, smul_smul]
  congr 1
  have hnorm2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((2 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have h2 : (Real.sqrt 2)⁻¹ * (2 * (Real.sqrt 2)⁻¹) = 1 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]; linarith
    exact_mod_cast h2
  have hsign :
      (if k + 1 ≤ hammingWeight x then (-1 : ℂ) else 1) *
        (if k ≤ hammingWeight x then (-1 : ℂ) else 1) =
      if x ∈ exactWeightSet n k then (-1 : ℂ) else 1 := by
    simp only [mem_exactWeightSet_iff]
    by_cases h1 : k + 1 ≤ hammingWeight x
    · have h2 : k ≤ hammingWeight x := by omega
      have hne : hammingWeight x ≠ k := by omega
      simp [h1, h2, hne]
    · by_cases h2 : k ≤ hammingWeight x
      · have heq : hammingWeight x = k := by omega
        simp [heq]
      · have hne : hammingWeight x ≠ k := by omega
        simp [h1, h2, hne]
  calc
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if k ≤ hammingWeight x then (-1 : ℂ) else 1)) *
        (if k + 1 ≤ hammingWeight x then (-1 : ℂ) else 1) * ((2 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        = ((if k + 1 ≤ hammingWeight x then (-1 : ℂ) else 1) *
            (if k ≤ hammingWeight x then (-1 : ℂ) else 1)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((2 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
    _ = if x ∈ exactWeightSet n k then (-1 : ℂ) else 1 := by rw [hsign, hnorm2, mul_one]

/-! ### Reflection Circuits `R_{0^n}` and `R_{ψ_S}` (`main.tex:347-374`) -/

/-- Single-qubit reflection `I - 2 |0⟩⟨0| = diag(-1, 1)`. -/
private noncomputable def negZGate : Gate 1 :=
  mkGate1 (-1) 0 0 1 (by simp) (by simp) (by simp) (by simp)

/-- Circuit implementing `I - 2 |0^n⟩⟨0^n|` on `n ≥ 1` qubits with `depth ≤ 1`, `size ≤ 1`,
and `IsOver qacGates`. -/
noncomputable def reflectZeroCircuit (n : ℕ) (hn : 0 < n) : LayeredCircuit n :=
  match n, hn with
  | 1, _ => LayeredCircuit.singleQubitGate negZGate 0
  | m + 2, _ =>
    let Xall := notAll (m + 2)
    let Hlast := LayeredCircuit.singleQubitGate (n := m + 2) Gate.hadamard (Fin.last (m + 1))
    let tof := LayeredCircuit.singleGate ⟨m + 2, genToffoli (m + 1), Function.Embedding.refl _⟩
    LayeredCircuit.seq [Xall, Hlast, tof, Hlast, Xall]

theorem depth_reflectZeroCircuit_le (n : ℕ) (hn : 0 < n) :
    (reflectZeroCircuit n hn).depth ≤ 1 := by
  match n, hn with
  | 1, _ => simp [reflectZeroCircuit]
  | m + 2, _ => simp [reflectZeroCircuit, LayeredCircuit.depth_seq, depth_notAll]

theorem size_reflectZeroCircuit_le (n : ℕ) (hn : 0 < n) :
    (reflectZeroCircuit n hn).size ≤ 1 := by
  match n, hn with
  | 1, _ => simp [reflectZeroCircuit]
  | m + 2, _ => simp [reflectZeroCircuit, LayeredCircuit.size_seq, size_notAll]

theorem isOver_reflectZeroCircuit {n : ℕ} (hn : 0 < n) :
    (reflectZeroCircuit n hn).IsOver qacGates := by
  match n, hn with
  | 1, _ => exact LayeredCircuit.isOver_singleQubitGate _ _ _
  | m + 2, _ =>
    refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl
    · exact isOver_notAll _ _
    · exact LayeredCircuit.isOver_singleQubitGate _ _ _
    · exact LayeredCircuit.isOver_singleGate (genToffoli_mem_qacGates (m + 1))
    · exact LayeredCircuit.isOver_singleQubitGate _ _ _
    · exact isOver_notAll _ _

theorem eval_reflectZeroCircuit_ket {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    (reflectZeroCircuit n hn).eval (ket x) =
      (if x = (fun _ => false) then (-1 : ℂ) else 1) • ket x := by
  match n, hn with
  | 1, _ =>
    ext y
    rw [reflectZeroCircuit, LayeredCircuit.eval_ket_apply, singleQubitGate_matrix,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    have hrest : ∀ j : Fin 1, j ≠ 0 → y j = x j := fun j hj => absurd (Subsingleton.elim j 0) hj
    rw [ite_eq_left hrest, negZGate, mkGate1_apply]
    have hiff : (x = fun _ : Fin 1 => false) ↔ x 0 = false :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩
    have hyx : y = x ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩
    rw [if_congr hiff rfl rfl, if_congr hyx rfl rfl]
    cases y 0 <;> cases x 0 <;> simp
  | m + 2, _ =>
    let nx : Fin (m + 2) → Bool := fun i => !x i
    have hnnx : (fun i => !nx i) = x := funext fun i => Bool.not_not (x i)
    have htof (w : Fin (m + 2) → Bool) :
        (LayeredCircuit.singleGate ⟨m + 2, genToffoli (m + 1), Function.Embedding.refl _⟩).eval
          (ket w) =
          ket (Function.update w (Fin.last (m + 1))
            (w (Fin.last (m + 1)) ^^ decide (∀ i : Fin (m + 1), w i.castSucc = true))) := by
      have hw : ket w =
          embedState (Function.Embedding.refl _) w
            (ket (snocBit (initBits w) (w (Fin.last (m + 1))))) := by
        rw [embedState_ket]; congr 1; funext k
        have hk : k = (Function.Embedding.refl (Fin (m + 2))) k := rfl
        conv_rhs => rw [hk, glue_apply_emb]
        rw [snocBit_initBits_last]
      rw [hw, LayeredCircuit.eval_singleGate, placedGate_eval_embedState, eval_genToffoli_ket,
        embedState_ket]
      congr 1; funext k
      have hk : k = (Function.Embedding.refl (Fin (m + 2))) k := rfl
      conv_lhs => rw [hk, glue_apply_emb]
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [initBits_apply]
      · rw [Function.update_of_ne (Fin.castSucc_ne_last i)]; simp [snocBit_apply, initBits_apply]
    simp only [reflectZeroCircuit, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
    rw [eval_notAll_ket]
    change (notAll (m + 2)).eval ((LayeredCircuit.singleQubitGate Gate.hadamard (Fin.last (m +
      1))).eval
      ((LayeredCircuit.singleGate ⟨m + 2, genToffoli (m + 1), Function.Embedding.refl _⟩).eval
        ((LayeredCircuit.singleQubitGate Gate.hadamard (Fin.last (m + 1))).eval (ket nx)))) = _
    have hstep1 :
        (LayeredCircuit.singleGate ⟨m + 2, genToffoli (m + 1), Function.Embedding.refl _⟩).eval
          ((LayeredCircuit.singleQubitGate Gate.hadamard (Fin.last (m + 1))).eval (ket nx)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket (Function.update nx (Fin.last (m + 1))
              (false ^^ decide (∀ i : Fin (m + 1), nx i.castSucc = true))) +
            (if nx (Fin.last (m + 1)) then (-1 : ℂ) else 1) •
              ket (Function.update nx (Fin.last (m + 1))
                (true ^^ decide (∀ i : Fin (m + 1), nx i.castSucc = true)))) := by
      rw [eval_singleH_ket, map_smul, map_add, map_smul, htof, htof]
      have hupd_init (b : Bool) (i : Fin (m + 1)) :
          Function.update nx (Fin.last (m + 1)) b i.castSucc = nx i.castSucc :=
        Function.update_of_ne (Fin.castSucc_ne_last i) b nx
      have hupd_upd (b c : Bool) :
          Function.update (Function.update nx (Fin.last (m + 1)) b) (Fin.last (m + 1)) c =
            Function.update nx (Fin.last (m + 1)) c :=
        Function.update_idem ..
      simp only [hupd_init, Function.update_self, hupd_upd]
    rw [hstep1]
    have hsign_inner :
        ket (Function.update nx (Fin.last (m + 1))
            (false ^^ decide (∀ i : Fin (m + 1), nx i.castSucc = true))) +
          (if nx (Fin.last (m + 1)) then (-1 : ℂ) else 1) •
            ket (Function.update nx (Fin.last (m + 1))
              (true ^^ decide (∀ i : Fin (m + 1), nx i.castSucc = true))) =
        (if nx (Fin.last (m + 1)) = true ∧
          ∀ i : Fin (m + 1), nx i.castSucc = true then (-1 : ℂ) else 1) •
          (ket (Function.update nx (Fin.last (m + 1)) false) +
            (if nx (Fin.last (m + 1)) then (-1 : ℂ) else 1) •
              ket (Function.update nx (Fin.last (m + 1)) true)) := by
      by_cases hall : ∀ i : Fin (m + 1), nx i.castSucc = true
      · cases hlast : nx (Fin.last (m + 1)) <;> simp [hall] <;> module
      · simp [hall]
    have hstep2 :
        (LayeredCircuit.singleQubitGate Gate.hadamard (Fin.last (m + 1))).eval
          (ket (Function.update nx (Fin.last (m + 1)) false) +
            (if nx (Fin.last (m + 1)) then (-1 : ℂ) else 1) •
              ket (Function.update nx (Fin.last (m + 1)) true)) =
        ((2 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket nx := by
      have hupd_upd (b c : Bool) :
          Function.update (Function.update nx (Fin.last (m + 1)) b) (Fin.last (m + 1)) c =
            Function.update nx (Fin.last (m + 1)) c :=
        Function.update_idem ..
      rw [map_add, map_smul, eval_singleH_ket, eval_singleH_ket]
      simp only [Function.update_self, hupd_upd, Bool.false_eq_true, ↓reduceIte, one_smul]
      cases hlast : nx (Fin.last (m + 1))
      · have heq : Function.update nx (Fin.last (m + 1)) false = nx := by
          rw [← hlast, Function.update_eq_self]
        rw [heq]; simp only [Bool.false_eq_true, ↓reduceIte, one_smul]; push_cast; module
      · have heq : Function.update nx (Fin.last (m + 1)) true = nx := by
          rw [← hlast, Function.update_eq_self]
        rw [heq]; simp only [↓reduceIte]; push_cast; module
    rw [hsign_inner, smul_smul, map_smul, map_smul, hstep2, map_smul, eval_notAll_ket, hnnx,
      smul_smul]
    congr 1
    have hnorm2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((2 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have h2 : (Real.sqrt 2)⁻¹ * (2 * (Real.sqrt 2)⁻¹) = 1 := by
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hne]; linarith
      exact_mod_cast h2
    have hall_iff : (nx (Fin.last (m + 1)) = true ∧ ∀ i : Fin (m + 1), nx i.castSucc = true) ↔
        x = fun _ => false := by
      constructor
      · rintro ⟨hl, hi⟩; funext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simpa [nx] using hl
        · simpa [nx] using hi i
      · intro hx; subst hx; simp [nx]
    rw [if_congr hall_iff rfl rfl]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if x = fun _ => false then (-1 : ℂ) else 1) *
          ((2 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          = (if x = fun _ => false then (-1 : ℂ) else 1) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((2 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
      _ = if x = fun _ => false then (-1 : ℂ) else 1 := by rw [hnorm2, mul_one]

theorem eval_reflectZeroCircuit {n : ℕ} (hn : 0 < n) (v : Qubits n) :
    (reflectZeroCircuit n hn).eval v =
      v - (2 * v.ofLp (fun _ => false)) • ket (fun _ => false) := by
  conv_lhs => rw [← sum_smul_ket v]
  conv_rhs => rw [show v - (2 * v.ofLp (fun _ => false)) • ket (fun _ => false) =
      (∑ x : Fin n → Bool, v.ofLp x • ket x) -
        (2 * v.ofLp (fun _ => false)) • ket (fun _ => false) by rw [sum_smul_ket v]]
  rw [map_sum]
  have hrhs : (∑ x : Fin n → Bool, v.ofLp x • ket x) -
      (2 * v.ofLp (fun _ => false)) • ket (fun _ => false) =
      ∑ x : Fin n → Bool,
        v.ofLp x • ((if x = fun _ => false then (-1 : ℂ) else 1) • ket x) := by
    have hsplit : ∑ x : Fin n → Bool,
        v.ofLp x • ((if x = fun _ => false then (-1 : ℂ) else 1) • ket x) =
        (∑ x : Fin n → Bool, v.ofLp x • ket x) +
          ∑ x : Fin n → Bool,
            if x = fun _ => false then -(2 * v.ofLp x) • ket x else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = fun _ => false
      · subst hx; simp only [↓reduceIte]; module
      · simp only [hx, ↓reduceIte, one_smul, add_zero]
    rw [hsplit, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), neg_smul, sub_eq_add_neg]
  rw [hrhs]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, eval_reflectZeroCircuit_ket]

/-- The depth-`1` circuit `A_S = H^{⊗ n} U_S H^{⊗ n}` preparing `|ψ_S⟩ = A_S |0^n⟩`. -/
noncomputable def preparePsiCircuit {n : ℕ} (S : Finset (Fin n → Bool)) : LayeredCircuit n :=
  let US := LayeredCircuit.singleGate ⟨n, parityRestrictedGate S, Function.Embedding.refl _⟩
  LayeredCircuit.seq [hadamardAll n, US, hadamardAll n]

/-- Depth-`3` reflection circuit `R_{ψ_S} = A_S (I - 2 |0^n⟩⟨0^n|) A_S` (`main.tex:347-358`). -/
noncomputable def reflectPsiCircuit {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) :
    LayeredCircuit n :=
  LayeredCircuit.seq [preparePsiCircuit S, reflectZeroCircuit n hn, preparePsiCircuit S]

theorem depth_reflectPsiCircuit_le {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) :
    (reflectPsiCircuit hn S).depth ≤ 3 := by
  have hd := depth_reflectZeroCircuit_le n hn
  simp only [reflectPsiCircuit, preparePsiCircuit, LayeredCircuit.depth_seq, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, depth_hadamardAll,
    LayeredCircuit.depth_singleGate]
  omega

theorem size_reflectPsiCircuit_le {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) :
    (reflectPsiCircuit hn S).size ≤ 3 := by
  have hs := size_reflectZeroCircuit_le n hn
  simp only [reflectPsiCircuit, preparePsiCircuit, LayeredCircuit.size_seq, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, size_hadamardAll,
    LayeredCircuit.size_singleGate]
  omega

theorem isOver_reflectPsiCircuit {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) :
    (reflectPsiCircuit hn S).IsOver (qacParityRestrictedGates S) := by
  have hprep : (preparePsiCircuit S).IsOver (qacParityRestrictedGates S) := by
    refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    · exact isOver_hadamardAll _ _
    · exact LayeredCircuit.isOver_singleGate (parityRestrictedGate_mem_qac S)
    · exact isOver_hadamardAll _ _
  refine LayeredCircuit.isOver_seq fun E hE => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl
  · exact hprep
  · exact (isOver_reflectZeroCircuit hn).mono (qacGates_subset_qacParityRestrictedGates S)
  · exact hprep

private theorem matrix_preparePsiCircuit_sq {n : ℕ} (S : Finset (Fin n → Bool)) :
    (preparePsiCircuit S).matrix * (preparePsiCircuit S).matrix = 1 := by
  have hUS_sq : (LayeredCircuit.singleGate
      ⟨n, parityRestrictedGate S, Function.Embedding.refl _⟩).matrix *
      (LayeredCircuit.singleGate
        ⟨n, parityRestrictedGate S, Function.Embedding.refl _⟩).matrix = 1 := by
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply,
      LayeredCircuit.matrix_singleGate]
    have hdiag (a b : Fin n → Bool) :
        ((⟨n, parityRestrictedGate S, Function.Embedding.refl _⟩ : PlacedGate n).matrix :
          Matrix _ _ ℂ) a b = if a = b then (if b ∈ S then (-1 : ℂ) else 1) else 0 := by
      rw [PlacedGate.matrix_apply]
      have hA : ∀ j : Fin n, (¬∃ i : Fin n, Function.Embedding.refl (Fin n) i = j) → a j = b j :=
        fun j hj => absurd ⟨j, rfl⟩ hj
      rw [ite_eq_left hA, parityRestrictedGate_apply]
      rfl
    rw [Finset.sum_congr rfl fun z _ => by rw [hdiag y z, hdiag z x]]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      by_cases hyx : y = x
      · subst hyx; by_cases hx : y ∈ S <;> simp [hx]
      · simp [hyx]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH := hadamardAll_mul_self n
  have hm : (preparePsiCircuit S).matrix =
      (hadamardAll n).matrix *
        ((LayeredCircuit.singleGate ⟨n, parityRestrictedGate S, Function.Embedding.refl _⟩).matrix *
          (hadamardAll n).matrix) := by
    dsimp only [preparePsiCircuit]
    rw [LayeredCircuit.matrix_eq, LayeredCircuit.toCircuit_seq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Circuit.matrix_append,
      ← LayeredCircuit.matrix_eq, mul_assoc]
  rw [hm]
  calc
    (hadamardAll n).matrix *
        ((LayeredCircuit.singleGate ⟨n, parityRestrictedGate S, Function.Embedding.refl _⟩).matrix *
          (hadamardAll n).matrix) *
        ((hadamardAll n).matrix *
          ((LayeredCircuit.singleGate ⟨n, parityRestrictedGate S,
            Function.Embedding.refl _⟩).matrix *
            (hadamardAll n).matrix))
        = (hadamardAll n).matrix *
            ((LayeredCircuit.singleGate ⟨n, parityRestrictedGate S,
              Function.Embedding.refl _⟩).matrix *
              (((hadamardAll n).matrix * (hadamardAll n).matrix) *
                ((LayeredCircuit.singleGate ⟨n, parityRestrictedGate S,
                  Function.Embedding.refl _⟩).matrix *
                  (hadamardAll n).matrix))) := by simp [mul_assoc]
    _ = (hadamardAll n).matrix *
          (((LayeredCircuit.singleGate ⟨n, parityRestrictedGate S,
            Function.Embedding.refl _⟩).matrix *
            (LayeredCircuit.singleGate ⟨n, parityRestrictedGate S,
              Function.Embedding.refl _⟩).matrix) *
            (hadamardAll n).matrix) := by rw [hH, one_mul]; simp [mul_assoc]
    _ = 1 := by rw [hUS_sq, one_mul, hH]

private theorem eval_preparePsiCircuit_apply {n : ℕ} (S : Finset (Fin n → Bool))
    (y x : Fin n → Bool) :
    ((preparePsiCircuit S).eval (ket x)).ofLp y =
      ((2 ^ n : ℝ)⁻¹ : ℂ) *
        ∑ z : Fin n → Bool,
          (if z ∈ S then (-1 : ℂ) else 1) *
            ((-1 : ℂ) ^ (Finset.univ.filter fun i : Fin n => y i && z i).card) *
            ((-1 : ℂ) ^ (Finset.univ.filter fun i : Fin n => z i && x i).card) := by
  have hm : ((preparePsiCircuit S).matrix : Matrix _ _ ℂ) y x =
      ((2 ^ n : ℝ)⁻¹ : ℂ) *
        ∑ z : Fin n → Bool,
          (if z ∈ S then (-1 : ℂ) else 1) *
            ((-1 : ℂ) ^ (Finset.univ.filter fun i : Fin n => y i && z i).card) *
            ((-1 : ℂ) ^ (Finset.univ.filter fun i : Fin n => z i && x i).card) := by
    have hseq : (preparePsiCircuit S).matrix =
        (hadamardAll n).matrix *
          ((LayeredCircuit.singleGate ⟨n, parityRestrictedGate S,
            Function.Embedding.refl _⟩).matrix *
            (hadamardAll n).matrix) := by
      dsimp only [preparePsiCircuit]
      rw [LayeredCircuit.matrix_eq, LayeredCircuit.toCircuit_seq]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Circuit.matrix_append,
        ← LayeredCircuit.matrix_eq, mul_assoc]
    rw [hseq, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
    have hdiag (a b : Fin n → Bool) :
        ((LayeredCircuit.singleGate ⟨n, parityRestrictedGate S, Function.Embedding.refl _⟩).matrix :
          Matrix _ _ ℂ) a b = if a = b then (if b ∈ S then (-1 : ℂ) else 1) else 0 := by
      rw [LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply]
      have hA : ∀ j : Fin n, (¬∃ i : Fin n, Function.Embedding.refl (Fin n) i = j) → a j = b j :=
        fun j hj => absurd ⟨j, rfl⟩ hj
      rw [ite_eq_left hA, parityRestrictedGate_apply]; rfl
    have hsqrt2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) =
        ((2 ^ n : ℝ)⁻¹ : ℂ) := by
      rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
        ← Complex.ofReal_pow, ← Complex.ofReal_inv, inv_pow]
    have hprod_card (p : Fin n → Bool) :
        (∏ i : Fin n, if p i = true then (-1 : ℂ) else 1) =
          (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin n => p i = true).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [hdiag z z, ite_eq_left rfl, matrix_hadamardAll, matrix_hadamardAll,
        hprod_card (fun i => y i && z i), hprod_card (fun i => z i && x i)]
      have hre : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          (-1 : ℂ) ^ (Finset.univ.filter fun i => y i && z i).card) *
          ((if z ∈ S then (-1 : ℂ) else 1) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
              (-1 : ℂ) ^ (Finset.univ.filter fun i => z i && x i).card)) =
          (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n)) *
            ((if z ∈ S then (-1 : ℂ) else 1) *
              (-1 : ℂ) ^ (Finset.univ.filter fun i => y i && z i).card *
              (-1 : ℂ) ^ (Finset.univ.filter fun i => z i && x i).card) := by ring
      rw [hre, hsqrt2]
    · intro w _ hw; rw [hdiag z w, ite_eq_right (Ne.symm hw), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [LayeredCircuit.eval_ket_apply, hm]

private theorem sum_neg_one_pow_hammingWeight {n : ℕ} (hn : 0 < n) :
    (∑ z : Fin n → Bool, (-1 : ℂ) ^ hammingWeight z) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hbij : (∑ z : Fin (m + 1) → Bool, (-1 : ℂ) ^ hammingWeight z) =
      ∑ p : Bool × (Fin m → Bool), (-1 : ℂ) ^ hammingWeight (consBit p.1 p.2) := by
    refine Fintype.sum_equiv
      { toFun := fun z => (z 0, tailBits z)
        invFun := fun p => consBit p.1 p.2
        left_inv := fun z => consBit_zero_tailBits z
        right_inv := fun p => Prod.ext (consBit_zero p.1 p.2) (tailBits_consBit p.1 p.2) }
      _ _ fun z => by simp [consBit_zero_tailBits]
  rw [hbij, Fintype.sum_prod_type]
  have hwt (b : Bool) (w : Fin m → Bool) :
      hammingWeight (consBit b w) = (if b then 1 else 0) + hammingWeight w := by
    rw [hammingWeight_eq, hammingWeight_eq]
    have hsplit : (Finset.univ.filter fun i : Fin (m + 1) => consBit b w i = true) =
        (if b then {0} else ∅) ∪
          (Finset.univ.filter fun j : Fin m => w j = true).map
            ⟨Fin.succ, Fin.succ_injective m⟩ := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · cases b <;> simp [consBit_zero]
      · cases b <;> simp [consBit_apply]
    rw [hsplit, Finset.card_union_of_disjoint]
    · cases b <;> simp [Finset.card_map]
    · cases b <;> simp [Finset.disjoint_left]
  simp only [hwt, pow_add]
  rw [Fintype.sum_bool]
  simp [Finset.sum_neg_distrib]

/-- Exact amplitudes of `|ψ_S⟩ = H^{⊗ n} U_S H^{⊗ n} |0^n⟩` on `0^n` and `1^n`
(`main.tex:361-369`). -/
theorem eval_preparePsiCircuit_zero_one {n : ℕ} (hn : 0 < n) {S : Finset (Fin n → Bool)}
    (hS : IsParityRestricted S) :
    ((preparePsiCircuit S).eval (ket fun _ => false)).ofLp (fun _ => false) =
      ((1 - 2 * (S.card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) ∧
    ∃ sgn : ℝ, sgn ^ 2 = 1 ∧
      ((preparePsiCircuit S).eval (ket fun _ => false)).ofLp (fun _ => true) =
        ((sgn * (2 * (S.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) := by
  have hcard_univ : (Fintype.card (Fin n → Bool) : ℂ) = (2 ^ n : ℂ) := by
    simp [Fintype.card_pi]
  have h2n_ne : ((2 ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  constructor
  · rw [eval_preparePsiCircuit_apply]
    have h0 : ∀ z : Fin n → Bool,
        (Finset.univ.filter fun i : Fin n => false && z i).card = 0 := by simp
    have h0' : ∀ z : Fin n → Bool,
        (Finset.univ.filter fun i : Fin n => z i && false).card = 0 := by simp
    simp only [h0, h0', pow_zero, mul_one]
    have hsum : (∑ z : Fin n → Bool, if z ∈ S then (-1 : ℂ) else 1) =
        (2 ^ n : ℂ) - 2 * (S.card : ℂ) := by
      have hrewrite : ∀ z : Fin n → Bool,
          (if z ∈ S then (-1 : ℂ) else 1) = 1 + if z ∈ S then (-2 : ℂ) else 0 := by
        intro z; by_cases hz : z ∈ S <;> simp [hz]; norm_num
      rw [Finset.sum_congr rfl fun z _ => hrewrite z, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, hcard_univ, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum]
    push_cast
    field_simp [h2n_ne]
  · by_cases hne : S.Nonempty
    · obtain ⟨s₀, hs₀⟩ := hne
      let sgn : ℝ := if hammingWeight s₀ % 2 = 1 then 1 else -1
      refine ⟨sgn, by dsimp only [sgn]; split_ifs <;> norm_num, ?_⟩
      rw [eval_preparePsiCircuit_apply]
      have h1 : ∀ z : Fin n → Bool,
          (Finset.univ.filter fun i : Fin n => true && z i).card = hammingWeight z := by
        intro z; simp [hammingWeight_eq]
      have h0' : ∀ z : Fin n → Bool,
          (Finset.univ.filter fun i : Fin n => z i && false).card = 0 := by simp
      simp only [h1, h0', pow_zero, mul_one]
      have hsum : (∑ z : Fin n → Bool,
          (if z ∈ S then (-1 : ℂ) else 1) * (-1 : ℂ) ^ hammingWeight z) =
          (sgn : ℂ) * (2 * (S.card : ℂ)) := by
        have hrewrite : ∀ z : Fin n → Bool,
            (if z ∈ S then (-1 : ℂ) else 1) * (-1 : ℂ) ^ hammingWeight z =
              (-1 : ℂ) ^ hammingWeight z +
                if z ∈ S then (-2 : ℂ) * (-1 : ℂ) ^ hammingWeight z else 0 := by
          intro z; by_cases hz : z ∈ S <;> simp [hz]; ring
        rw [Finset.sum_congr rfl fun z _ => hrewrite z, Finset.sum_add_distrib,
          sum_neg_one_pow_hammingWeight hn, zero_add, Finset.sum_ite_mem, Finset.univ_inter]
        have hconst : ∀ z ∈ S, (-2 : ℂ) * (-1 : ℂ) ^ hammingWeight z = (sgn : ℂ) * 2 := by
          intro z hz
          have hpar := isParityRestricted_iff.mp hS z hz s₀ hs₀
          have hpow : (-1 : ℂ) ^ hammingWeight z = if hammingWeight s₀ % 2 = 1 then -1 else 1 := by
            rcases Nat.even_or_odd (hammingWeight z) with ⟨k, hk⟩ | ⟨k, hk⟩
            · have h0 : hammingWeight s₀ % 2 = 0 := by omega
              simp [hk, h0, ← two_mul, pow_mul]
            · have h1' : hammingWeight s₀ % 2 = 1 := by omega
              simp [hk, h1', pow_add, pow_mul]
          rw [hpow]
          dsimp only [sgn]
          split_ifs <;> norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum]
      push_cast
      field_simp [h2n_ne]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨1, by norm_num, ?_⟩
      rw [eval_preparePsiCircuit_apply]
      have h1 : ∀ z : Fin n → Bool,
          (Finset.univ.filter fun i : Fin n => true && z i).card = hammingWeight z := by
        intro z; simp [hammingWeight_eq]
      have h0' : ∀ z : Fin n → Bool,
          (Finset.univ.filter fun i : Fin n => z i && false).card = 0 := by simp
      simp only [h1, h0', Finset.notMem_empty, ↓reduceIte, one_mul, pow_zero, mul_one,
        sum_neg_one_pow_hammingWeight hn, mul_zero, Finset.card_empty, Nat.cast_zero, zero_div,
        Complex.ofReal_zero]

/-- Exact column outcome probabilities `p_0 = 4 γ_0 γ_1` and `p_1 = (1 - 2 γ_1)^2` for
`φ = R_{ψ_S} |1^n⟩` (`main.tex:370-374`). -/
theorem reflectPsiCircuit_probs {n : ℕ} (hn : 0 < n) {S : Finset (Fin n → Bool)}
    (hS : IsParityRestricted S) :
    let φ := (reflectPsiCircuit hn S).eval (ket fun _ => true)
    let r : ℝ := (S.card : ℝ) / (2 ^ n : ℝ)
    let γ₀ : ℝ := (1 - 2 * r) ^ 2
    let γ₁ : ℝ := (2 * r) ^ 2
    ‖φ.ofLp (fun _ => false)‖ ^ 2 = 4 * γ₀ * γ₁ ∧
    ‖φ.ofLp (fun _ => true)‖ ^ 2 = (1 - 2 * γ₁) ^ 2 := by
  intro φ r γ₀ γ₁
  obtain ⟨hψ0, sgn, hsgn2, hψ1⟩ := eval_preparePsiCircuit_zero_one hn hS
  have hsym : ((preparePsiCircuit S).eval (ket fun _ => true)).ofLp (fun _ => false) =
      ((preparePsiCircuit S).eval (ket fun _ => false)).ofLp (fun _ => true) := by
    rw [eval_preparePsiCircuit_apply, eval_preparePsiCircuit_apply]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have hcomm (a b : Fin n → Bool) :
        (Finset.univ.filter fun i : Fin n => a i && b i).card =
          (Finset.univ.filter fun i : Fin n => b i && a i).card := by
      congr 1; ext i; simp [Bool.and_comm]
    rw [hcomm (fun _ => false) z, hcomm z (fun _ => true)]; ring
  have hA2 (v : Qubits n) : (preparePsiCircuit S).eval ((preparePsiCircuit S).eval v) = v := by
    rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv,
      ← unitaryEquiv_mul, matrix_preparePsiCircuit_sq, unitaryEquiv_one]
  have hφ_eq : φ = ket (fun _ => true) -
      (2 * ((preparePsiCircuit S).eval (ket fun _ => false)).ofLp (fun _ => true)) •
        (preparePsiCircuit S).eval (ket fun _ => false) := by
    dsimp only [φ, reflectPsiCircuit]
    simp only [LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
    rw [eval_reflectZeroCircuit, map_sub, map_smul, hA2, hsym]
  have h01 : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
    have := congrFun h ⟨0, hn⟩; simp at this
  constructor
  · rw [hφ_eq, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply, ite_eq_right h01, zero_sub, hψ0, hψ1]
    have hreal : -(2 * ((sgn * (2 * (S.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
        ((1 - 2 * (S.card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ)) =
        ((-(2 * sgn * (2 * r) * (1 - 2 * r)) : ℝ) : ℂ) := by
      dsimp only [r]; push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only [γ₀, γ₁]
    linear_combination (4 * (1 - 2 * r) ^ 2 * (2 * r) ^ 2) * hsgn2
  · rw [hφ_eq, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply, ite_eq_left rfl, hψ1]
    have hreal : (1 : ℂ) - 2 * ((sgn * (2 * (S.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
        ((sgn * (2 * (S.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) =
        ((1 - 2 * γ₁ : ℝ) : ℂ) := by
      dsimp only [γ₁, r]
      have hr : 1 - 2 * (sgn * (2 * (S.card : ℝ) / (2 ^ n : ℝ))) *
          (sgn * (2 * (S.card : ℝ) / (2 ^ n : ℝ))) =
          1 - 2 * (2 * ((S.card : ℝ) / (2 ^ n : ℝ))) ^ 2 := by
        linear_combination -(2 * (2 * ((S.card : ℝ) / (2 ^ n : ℝ))) ^ 2) * hsgn2
      exact_mod_cast hr
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs]


end Papers.arxiv_2411_04953
