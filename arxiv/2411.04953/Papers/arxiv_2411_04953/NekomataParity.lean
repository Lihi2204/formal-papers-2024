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

public import Papers.arxiv_2411_04953.CatParity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nekomata-to-Parity Reduction, Repaired Approximate Equivalence, and Sharpness

This module formalizes Figure 2 (`fig:nekomata_to_parity`) of Daniel Grier and Jackson Morris,
*"Quantum Threshold is Powerful"* (`arXiv:2411.04953`, Section 2 & Appendix A,
`main.tex:260-297, 585-622`), proving exact Proposition `EQUIV` (GHMP Prop 3.1), repaired
Lemma `approx-NEK-PAR-FAN` (Rosenthal Thm 3.1), and an exact `4 √(ε (1 - ε))` sharpness witness.

## Main definitions

* `orGateCircuit`: depth-`1`, size-`1` `QAC` realization of `n`-ary `OR`.
* `nekomataToParityCircuit`: Figure 2 `QAC` reduction from an (approximate) `n`-nekomata preparer
  to `Parity_n`.
* `targetPhaseOp`: diagonal target-qubit phase operator `Z_x`.

## Main results

* `eval_nekomataToParityCircuit_ket`, `norm_nekomataToParityCircuit_sub`: exact closed-form action
  and `ℓ₂` error decomposition of Figure 2.
* `approxImplements_nekomataToParityCircuit`, `exactImplements_nekomataToParityCircuit`:
  `6 √ε` operator-norm error under squared-fidelity `ε`, and exact `0`-error specialization.
* `approxNekomata_of_approxFanout`, `lemma_approx_nek_par_fan`,
  `lemma_approx_nek_par_fan_sqrt_fidelity`: repaired Lemma `approx-NEK-PAR-FAN` in both
  `ε`-fidelity (`6 √ε`) and `ε^2`-fidelity (`6 ε`) parameterizations.
* `proposition_equiv`: exact Proposition `EQUIV` (`main.tex:260-268, 278`).
* `nekomataToParity_sharpness_counterexample`: exact `4 √(ε (1 - ε))` sharpness witness.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix Finset

/-! ### Figure 2 (`nekomataToParityCircuit`): Exact `EQUIV` and Repaired `approx-NEK-PAR-FAN` -/

/-- Depth-`1`, size-`1` `QAC` circuit computing `OR_k`:
`|x_1, ..., x_k, b⟩ ↦ |x_1, ..., x_k, b ⊕ (x_1 ∨ ... ∨ x_k)⟩`. -/
noncomputable def orGateCircuit (k : ℕ) : LayeredCircuit (k + 1) :=
  let xOnControls : LayeredCircuit (k + 1) :=
    LayeredCircuit.ofSingles
      ((List.finRange k).map fun i : Fin k =>
        ⟨1, Gate.not, ⟨fun _ => i.castSucc, fun a b _ => Subsingleton.elim a b⟩⟩)
      (fun g hg => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl)
  let xOnAll : LayeredCircuit (k + 1) :=
    LayeredCircuit.ofSingles
      ((List.finRange (k + 1)).map fun i : Fin (k + 1) =>
        ⟨1, Gate.not, ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩⟩)
      (fun g hg => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl)
  LayeredCircuit.seq [xOnControls,
    LayeredCircuit.singleGate ⟨k + 1, genToffoli k, Function.Embedding.refl _⟩, xOnAll]

@[simp]
theorem depth_orGateCircuit (k : ℕ) : (orGateCircuit k).depth = 1 := by
  simp [orGateCircuit]

@[simp]
theorem size_orGateCircuit (k : ℕ) : (orGateCircuit k).size = 1 := by
  simp [orGateCircuit]

theorem isOver_orGateCircuit {B : Set (Σ m, Gate m)} (hB : qacGates ⊆ B) (k : ℕ) :
    (orGateCircuit k).IsOver B := by
  refine LayeredCircuit.isOver_seq fun D hD => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact LayeredCircuit.isOver_ofSingles B _ _
  · exact LayeredCircuit.isOver_singleGate (hB (genToffoli_mem_qacGates k))
  · exact LayeredCircuit.isOver_ofSingles B _ _

private theorem eval_not_list_ket {n : ℕ} (qs : List (Fin n)) (hnd : qs.Nodup) (x : Fin n → Bool) :
    Circuit.eval (qs.map fun q : Fin n =>
        (⟨1, Gate.not, ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate n)) (ket x) =
      ket (fun i => if i ∈ qs then !x i else x i) := by
  induction qs generalizing x with
  | nil => simp
  | cons q rest ih =>
    obtain ⟨hqnot, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, Circuit.eval_cons]
    have hhead : (⟨1, Gate.not, ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩⟩ :
        PlacedGate n).eval (ket x) = ket (Function.update x q (!x q)) := by
      let e : Fin 1 ↪ Fin n := ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩
      have he (i : Fin 1) : e i = q := rfl
      change (⟨1, Gate.not, e⟩ : PlacedGate n).eval (ket x) = _
      ext y
      rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
      rw [Finset.sum_eq_single x]
      · rw [ket_apply, ite_eq_left rfl, mul_one, PlacedGate.matrix_apply, ket_apply,
          Gate.not_apply]
        dsimp only
        by_cases hy : y = Function.update x q (!x q)
        · subst hy
          have hoff : ∀ j, (¬∃ i : Fin 1, e i = j) → Function.update x q (!x q) j = x j :=
            fun j hj => by
              have hjq : j ≠ q := fun hEq => hj ⟨0, hEq.symm⟩
              simp [hjq]
          have hon : Function.update x q (!x q) ∘ e = fun _ => !(x ∘ e) 0 :=
            funext fun i => by simp [he]
          rw [ite_eq_left rfl, ite_eq_left hoff, ite_eq_left hon]
        · rw [ite_eq_right hy]
          by_cases h1 : ∀ j, (¬∃ i : Fin 1, e i = j) → y j = x j
          · rw [ite_eq_left h1]
            by_cases h2 : y ∘ e = fun _ => !(x ∘ e) 0
            · exfalso; apply hy; funext j
              by_cases hjq : j = q
              · subst hjq; have := congrFun h2 0; simpa [he] using this
              · simp [hjq, h1 j fun ⟨i, hEq⟩ => hjq ((he i).symm.trans hEq).symm]
            · rw [ite_eq_right h2]
          · rw [ite_eq_right h1]
      · intro z _ hz; simp [ket_apply, hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hhead, ih hnd']
    congr 1; funext i
    by_cases hi : i = q
    · subst hi; simp [hqnot]
    · simp [hi]

theorem eval_orGateCircuit_ket (k : ℕ) (x : Fin k → Bool) (b : Bool) :
    (orGateCircuit k).eval (ket (snocBit x b)) =
      ket (snocBit x (b ^^ decide (x ≠ fun _ => false))) := by
  dsimp only [orGateCircuit]
  simp only [LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil,
    LayeredCircuit.eval_singleGate]
  have h1 : (LayeredCircuit.ofSingles ((List.finRange k).map fun i : Fin k =>
      (⟨1, Gate.not, ⟨fun _ => i.castSucc, fun a b _ => Subsingleton.elim a b⟩⟩ :
        PlacedGate (k + 1)))
      (fun g hg => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl)).eval (ket (snocBit x b)) =
      ket (snocBit (fun i => !x i) b) := by
    rw [LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_ofSingles]
    have hmap : ((List.finRange k).map fun i : Fin k =>
        (⟨1, Gate.not, ⟨fun _ => i.castSucc, fun a b _ => Subsingleton.elim a b⟩⟩ :
          PlacedGate (k + 1))) =
        ((List.finRange k).map Fin.castSucc).map fun q : Fin (k + 1) =>
          (⟨1, Gate.not, ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩⟩ :
            PlacedGate (k + 1)) := by
      rw [List.map_map]; rfl
    rw [hmap, eval_not_list_ket _ ((List.nodup_finRange k).map (Fin.castSucc_injective k))]
    congr 1; funext i
    refine Fin.lastCases ?_ ?_ i
    · have hnot : Fin.last k ∉ (List.finRange k).map Fin.castSucc := by
        simp [Fin.castSucc_ne_last]
      simp [hnot]
    · intro j
      have hmem : j.castSucc ∈ (List.finRange k).map Fin.castSucc :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      simp [hmem, snocBit_apply]
  have h2 : (⟨k + 1, genToffoli k, Function.Embedding.refl _⟩ : PlacedGate (k + 1)).eval
        (ket (snocBit (fun i => !x i) b)) =
      ket (snocBit (fun i => !x i) (b ^^ decide (∀ i : Fin k, (!x i) = true))) := by
    have hpg : (⟨k + 1, genToffoli k, Function.Embedding.refl _⟩ : PlacedGate (k + 1)).matrix =
        genToffoli k := by
      apply Subtype.ext; ext y z
      rw [PlacedGate.matrix_apply]; dsimp only [Function.Embedding.refl_apply]
      rw [ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]; rfl
    rw [PlacedGate.eval, hpg, eval_genToffoli_ket]
  have h3 : (LayeredCircuit.ofSingles ((List.finRange (k + 1)).map fun i : Fin (k + 1) =>
      (⟨1, Gate.not, ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate (k + 1)))
      (fun g hg => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl)).eval
        (ket (snocBit (fun i => !x i) (b ^^ decide (∀ i : Fin k, (!x i) = true)))) =
      ket (snocBit x (b ^^ decide (x ≠ fun _ => false))) := by
    rw [LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_ofSingles,
      eval_not_list_ket _ (List.nodup_finRange (k + 1))]
    congr 1; funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [List.mem_finRange, ↓reduceIte, snocBit_last]
      have hiff : (∀ j : Fin k, (!x j) = true) ↔ x = fun _ => false := by
        simp [funext_iff]
      by_cases hx : x = fun _ => false
      · subst hx; simp
      · have hnot : ¬∀ j : Fin k, (!x j) = true := fun h => hx (hiff.mp h)
        rw [decide_eq_false hnot, decide_eq_true hx]
        cases b <;> rfl
    · intro j
      simp [snocBit_apply]
  rw [h1, h2, h3]

/-- Embedding of the `n + m` ancilla qubits into `(n + 1) + (n + m)` wires in Figure 2. -/
def nekAncEmb (n m : ℕ) : Fin (n + m) ↪ Fin ((n + 1) + (n + m)) :=
  ⟨fun t => Fin.natAdd (n + 1) t, fun _ _ h => Fin.natAdd_injective (n + m) (n + 1) h⟩

theorem nekAncEmb_val (n m : ℕ) (t : Fin (n + m)) :
    (nekAncEmb n m t).1 = (n + 1) + t.1 := by
  unfold nekAncEmb; exact Fin.val_natAdd (n + 1) t

private def nekXs (n m : ℕ) : Fin n ↪ Fin ((n + 1) + (n + m)) :=
  ⟨fun i => Fin.castAdd (n + m) i.succ, fun _ _ h =>
    Fin.succ_injective _ (Fin.castAdd_injective (n + 1) (n + m) h)⟩

private theorem nekXs_val (n m : ℕ) (i : Fin n) : (nekXs n m i).1 = i.1 + 1 := rfl

private def nekTs (n m : ℕ) : Fin n ↪ Fin ((n + 1) + (n + m)) :=
  ⟨fun i => nekAncEmb n m (Fin.castAdd m i), fun _ _ h =>
    Fin.castAdd_injective n m ((nekAncEmb n m).injective h)⟩

private theorem nekTs_apply (n m : ℕ) (i : Fin n) :
    nekTs n m i = nekAncEmb n m (Fin.castAdd m i) := rfl

private theorem nekTs_val (n m : ℕ) (i : Fin n) : (nekTs n m i).1 = (n + 1) + i.1 := rfl

private theorem nekDisj (n m : ℕ) (i j : Fin n) : nekXs n m i ≠ nekTs n m j := fun h => by
  have hv := congrArg Fin.val h
  rw [nekXs_val, nekTs_val] at hv
  omega

private def nekOrEmb (n m : ℕ) : Fin ((n + m) + 1) ↪ Fin ((n + 1) + (n + m)) :=
  ⟨fun t => if h : t.1 < n + m then nekAncEmb n m ⟨t.1, h⟩ else ⟨0, by omega⟩,
    fun t₁ t₂ h => by
      dsimp only at h
      by_cases h1 : t₁.1 < n + m <;> by_cases h2 : t₂.1 < n + m
      · rw [dite_eq_left h1, dite_eq_left h2] at h
        exact Fin.ext (by simpa using congrArg Fin.val ((nekAncEmb n m).injective h))
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h; rw [nekAncEmb_val] at hv; dsimp only at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val h; rw [nekAncEmb_val] at hv; dsimp only at hv; omega
      · exact Fin.ext (by omega)⟩

private theorem nekOrEmb_apply (n m : ℕ) (t : Fin ((n + m) + 1)) :
    nekOrEmb n m t = if h : t.1 < n + m then nekAncEmb n m ⟨t.1, h⟩ else ⟨0, by omega⟩ := rfl

/-- The Figure 2 (`fig:nekomata_to_parity`) `QAC` reduction from an (approximate) `n`-nekomata
preparer `C` on `n + m` qubits (with target qubits placed via `σ`) to `Parity_n` on
`(n + 1) + (n + m)` qubits (wires `0` = target `b`, `1..n` = input `x`,
`n+1..2n+m` = ancillas for `C`). -/
noncomputable def nekomataToParityCircuit {n m : ℕ} (C : LayeredCircuit (n + m))
    (σ : Equiv.Perm (Fin (n + m))) : LayeredCircuit ((n + 1) + (n + m)) :=
  let C' : LayeredCircuit (n + m) := C.mapWires σ.toEmbedding
  let Ccnot : LayeredCircuit 2 :=
    LayeredCircuit.singleGate ⟨2, genToffoli 1, Function.Embedding.refl _⟩
  let czL := parallelCZ Ccnot (nekXs n m) (nekTs n m) (nekDisj n m)
  let orL := (orGateCircuit (n + m)).mapWires (nekOrEmb n m)
  LayeredCircuit.seq [C'.mapWires (nekAncEmb n m), czL, C'.dagger.mapWires (nekAncEmb n m), orL,
    C'.mapWires (nekAncEmb n m), czL, C'.dagger.mapWires (nekAncEmb n m)]

theorem nekomataToParityCircuit_resources {n m : ℕ} {B : Set (Σ k, Gate k)}
    (hStar : StarClosed B) (hQAC : qacGates ⊆ B)
    {C : LayeredCircuit (n + m)} (hCB : C.IsOver B) (σ : Equiv.Perm (Fin (n + m))) :
    let D := nekomataToParityCircuit C σ
    D.depth ≤ 4 * C.depth + 3 ∧ D.size = 4 * C.size + 2 * n + 1 ∧ D.IsOver B := by
  intro D
  have hdepth : D.depth ≤ 4 * C.depth + 3 := by
    simp only [D, nekomataToParityCircuit, LayeredCircuit.depth_seq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.depth_mapWires,
      LayeredCircuit.depth_dagger, depth_orGateCircuit]
    have hcz := depth_parallelCZ_le
      (LayeredCircuit.singleGate ⟨2, genToffoli 1, Function.Embedding.refl _⟩)
      (nekXs n m) (nekTs n m) (nekDisj n m)
    simp only [LayeredCircuit.depth_singleGate] at hcz
    omega
  have hsize : D.size = 4 * C.size + 2 * n + 1 := by
    simp only [D, nekomataToParityCircuit, LayeredCircuit.size_seq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.size_mapWires,
      LayeredCircuit.size_dagger, size_orGateCircuit, size_parallelCZ,
      LayeredCircuit.size_singleGate, mul_one]
    ring
  have hover : D.IsOver B := by
    have hC' : (C.mapWires σ.toEmbedding).IsOver B := LayeredCircuit.isOver_mapWires _ hCB
    have hCcnot :
        (LayeredCircuit.singleGate ⟨2, genToffoli 1, Function.Embedding.refl _⟩).IsOver B :=
      LayeredCircuit.isOver_singleGate (hQAC (genToffoli_mem_qacGates 1))
    dsimp only [D, nekomataToParityCircuit]
    refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact LayeredCircuit.isOver_mapWires _ hC'
    · exact isOver_parallelCZ hCcnot _ _ _
    · exact LayeredCircuit.isOver_mapWires _ (LayeredCircuit.isOver_dagger hStar hC')
    · exact LayeredCircuit.isOver_mapWires _ (isOver_orGateCircuit hQAC (n + m))
    · exact LayeredCircuit.isOver_mapWires _ hC'
    · exact isOver_parallelCZ hCcnot _ _ _
    · exact LayeredCircuit.isOver_mapWires _ (LayeredCircuit.isOver_dagger hStar hC')
  exact ⟨hdepth, hsize, hover⟩

/-- Diagonal phase unitary `Z_x` acting on `Qubits (n + m)` by multiplying `|z, w⟩` by
`(-1)^{∑_i x_i z_i}`. -/
noncomputable def targetPhaseOp {n m : ℕ} (x : Fin n → Bool) :
    Qubits (n + m) ≃ₗᵢ[ℂ] Qubits (n + m) :=
  unitaryEquiv (phaseGate fun y : Fin (n + m) → Bool =>
    decide (hammingWeight (fun i : Fin n => x i && y (Fin.castAdd m i)) % 2 = 1))

private theorem targetPhaseOp_ket {n m : ℕ} (x : Fin n → Bool) (y : Fin (n + m) → Bool) :
    targetPhaseOp (m := m) x (ket y) =
      (∏ i : Fin n, (if x i && y (Fin.castAdd m i) then (-1 : ℂ) else 1)) • ket y := by
  rw [targetPhaseOp, eval_phaseGate_ket, prod_neg_one_pow_hammingWeight]
  simp

private theorem targetPhaseOp_inv {n m : ℕ} (x : Fin n → Bool) (φ : Qubits (n + m)) :
    targetPhaseOp (m := m) x (targetPhaseOp (m := m) x φ) = φ := by
  rw [targetPhaseOp, ← unitaryEquiv_mul]
  have hsq : phaseGate (fun y : Fin (n + m) → Bool =>
      decide (hammingWeight (fun i : Fin n => x i && y (Fin.castAdd m i)) % 2 = 1)) *
      phaseGate (fun y : Fin (n + m) → Bool =>
        decide (hammingWeight (fun i : Fin n => x i && y (Fin.castAdd m i)) % 2 = 1)) = 1 := by
    have hst := star_phaseGate (fun y : Fin (n + m) → Bool =>
      decide (hammingWeight (fun i : Fin n => x i && y (Fin.castAdd m i)) % 2 = 1))
    conv_lhs => arg 1; rw [← hst]
    exact Subtype.ext (Unitary.coe_star_mul_self _)
  rw [hsq, unitaryEquiv_one]

private theorem inner_targetPhaseOp_self_real {n m : ℕ} (x : Fin n → Bool) (φ : Qubits (n + m)) :
    ∃ r : ℝ, inner ℂ φ (targetPhaseOp (m := m) x φ) = (r : ℂ) := by
  refine ⟨∑ y : Fin (n + m) → Bool,
      (if hammingWeight (fun i : Fin n => x i && y (Fin.castAdd m i)) % 2 = 1
        then (-1 : ℝ) else 1) * ‖φ.ofLp y‖ ^ 2, ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hval : (targetPhaseOp (m := m) x φ).ofLp y =
      (if hammingWeight (fun i : Fin n => x i && y (Fin.castAdd m i)) % 2 = 1
        then (-1 : ℂ) else 1) * φ.ofLp y := by
    rw [targetPhaseOp, unitaryEquiv_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single y]
    · rw [phaseGate_apply, ite_eq_left rfl]; simp
    · intro z _ hz; rw [phaseGate_apply, ite_eq_right hz.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hval, Pi.star_apply, mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  split_ifs <;> simp

/-- Exact closed-form evaluation of Figure 2 (`nekomataToParityCircuit`) on any basis input
`|b, x, 0^{n+m}⟩`:
`V |b, x, 0^{n+m}⟩ = |b, x⟩ ⊗ (α_x v_x) + |!b, x⟩ ⊗ (|0^{n+m}⟩ - α_x v_x)`,
where `φ = permuteQubits σ (C |0⟩)`, `v_x = C'† Z_x φ`, and `α_x = ⟨φ | Z_x | φ⟩`. -/
theorem eval_nekomataToParityCircuit_ket {n m : ℕ} (C : LayeredCircuit (n + m))
    (σ : Equiv.Perm (Fin (n + m))) (b : Bool) (x : Fin n → Bool) :
    let N := (n + 1) + (n + m)
    let C' := C.mapWires σ.toEmbedding
    let ancEmb : Fin (n + m) ↪ Fin N := nekAncEmb n m
    let φ := C'.eval (ket fun _ => false)
    let v_x := C'.dagger.eval (targetPhaseOp (m := m) x φ)
    let α_x := inner ℂ φ (targetPhaseOp (m := m) x φ)
    (nekomataToParityCircuit C σ).eval (embedZero (a := n + m) (ket (consBit b x))) =
      embedState ancEmb (inputPad (n + 1) (n + m) (consBit b x)) (α_x • v_x) +
      embedState ancEmb (inputPad (n + 1) (n + m) (consBit (!b) x))
        (ket (fun _ => false) - α_x • v_x) := by
  intro N C' ancEmb φ v_x α_x
  have hCcnotM : (LayeredCircuit.singleGate ⟨2, genToffoli 1, Function.Embedding.refl _⟩).matrix =
      Gate.cnot := by
    rw [LayeredCircuit.matrix_singleGate]
    apply Subtype.ext; ext y z
    rw [PlacedGate.matrix_apply]; dsimp only [Function.Embedding.refl_apply]
    rw [ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]
    change (genToffoli 1 : Matrix _ _ ℂ) y z = (Gate.cnot : Matrix _ _ ℂ) y z
    rw [genToffoli_apply, Gate.cnot_apply]
    congr 1; congr 1; funext i; fin_cases i
    · simp
    · simp [initBits_apply, Fin.last]
  let Ccnot : LayeredCircuit 2 :=
    LayeredCircuit.singleGate ⟨2, genToffoli 1, Function.Embedding.refl _⟩
  let czL : LayeredCircuit N := parallelCZ Ccnot (nekXs n m) (nekTs n m) (nekDisj n m)
  let orL : LayeredCircuit N := (orGateCircuit (n + m)).mapWires (nekOrEmb n m)
  have hcz_emb (c : Bool) (u : Qubits (n + m)) :
      czL.eval (embedState ancEmb (inputPad (n + 1) (n + m) (consBit c x)) u) =
        embedState ancEmb (inputPad (n + 1) (n + m) (consBit c x))
          (targetPhaseOp (m := m) x u) := by
    rw [← sum_smul_ket u]
    simp only [map_sum, map_smul, embedState_ket, targetPhaseOp_ket]
    refine Finset.sum_congr rfl fun y _ => congrArg (u.ofLp y • ·) ?_
    rw [eval_parallelCZ_ket hCcnotM]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hts : glue ancEmb y (inputPad (n + 1) (n + m) (consBit c x)) (nekTs n m i) =
        y (Fin.castAdd m i) := by
      rw [nekTs_apply]; exact glue_apply_emb ancEmb y _ (Fin.castAdd m i)
    have hxs : glue ancEmb y (inputPad (n + 1) (n + m) (consBit c x)) (nekXs n m i) = x i := by
      have hnot : ∀ t : Fin (n + m), ancEmb t ≠ nekXs n m i := fun t h => by
        have hv := congrArg Fin.val h; rw [nekAncEmb_val, nekXs_val] at hv; omega
      rw [glue_of_not _ _ _ hnot, inputPad_apply, dite_eq_left (by rw [nekXs_val]; omega)]
      have hfin : (⟨(nekXs n m i).1, by rw [nekXs_val]; omega⟩ : Fin (n + 1)) = i.succ :=
        Fin.ext (by rw [nekXs_val]; rfl)
      rw [hfin, consBit_apply, Fin.cons_succ]
    rw [hts, hxs]
  have hor_emb (u : Qubits (n + m)) :
      orL.eval (embedState ancEmb (inputPad (n + 1) (n + m) (consBit b x)) u) =
        embedState ancEmb (inputPad (n + 1) (n + m) (consBit b x))
          ((u.ofLp fun _ => false) • ket (fun _ => false)) +
        embedState ancEmb (inputPad (n + 1) (n + m) (consBit (!b) x))
          (u - (u.ofLp fun _ => false) • ket (fun _ => false)) := by
    have hbase (y : Fin (n + m) → Bool) :
        orL.eval (ket (glue ancEmb y (inputPad (n + 1) (n + m) (consBit b x)))) =
          ket (glue ancEmb y (inputPad (n + 1) (n + m)
            (consBit (b ^^ decide (y ≠ fun _ => false)) x))) := by
      have hglue_eq (c : Bool) :
          glue ancEmb y (inputPad (n + 1) (n + m) (consBit c x)) =
            glue (nekOrEmb n m) (snocBit y c) (inputPad (n + 1) (n + m) (consBit false x)) := by
        funext q
        by_cases hq : q.1 < n + 1
        · by_cases hq0 : q.1 = 0
          · have hnotA : ∀ t, ancEmb t ≠ q := fun t h => by
              have hv := congrArg Fin.val h; rw [nekAncEmb_val] at hv; omega
            have hqeq : q = nekOrEmb n m (Fin.last (n + m)) := Fin.ext (by
              rw [nekOrEmb_apply, dite_eq_right (by simp [Fin.last])]; exact hq0)
            rw [glue_of_not _ _ _ hnotA, inputPad_apply, dite_eq_left hq]
            conv_rhs => rw [hqeq, glue_apply_emb, snocBit_last]
            have hf0 : (⟨q.1, hq⟩ : Fin (n + 1)) = 0 := Fin.ext hq0
            rw [hf0, consBit_zero]
          · have hnotA : ∀ t, ancEmb t ≠ q := fun t h => by
              have hv := congrArg Fin.val h; rw [nekAncEmb_val] at hv; omega
            have hnotO : ∀ t, nekOrEmb n m t ≠ q := fun t h => by
              have hv := congrArg Fin.val h
              rw [nekOrEmb_apply] at hv
              by_cases ht : t.1 < n + m
              · rw [dite_eq_left ht, nekAncEmb_val] at hv; omega
              · rw [dite_eq_right ht] at hv; dsimp only at hv; omega
            rw [glue_of_not _ _ _ hnotA, glue_of_not _ _ _ hnotO, inputPad_apply, inputPad_apply,
              dite_eq_left hq, dite_eq_left hq]
            have hsucc : (⟨q.1, hq⟩ : Fin (n + 1)) = Fin.succ ⟨q.1 - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hsucc, consBit_apply, consBit_apply, Fin.cons_succ, Fin.cons_succ]
        · have ht : q.1 - (n + 1) < n + m := by omega
          have hqA : q = ancEmb ⟨q.1 - (n + 1), ht⟩ :=
            Fin.ext (by rw [nekAncEmb_val]; dsimp only; omega)
          have hqO : q = nekOrEmb n m (Fin.castSucc ⟨q.1 - (n + 1), ht⟩) := Fin.ext (by
            rw [nekOrEmb_apply, dite_eq_left (by simp [ht]), nekAncEmb_val]
            simp only [Fin.val_castSucc]; omega)
          conv_lhs => rw [hqA, glue_apply_emb]
          conv_rhs => rw [hqO, glue_apply_emb, snocBit_apply, Fin.snoc_castSucc]
      rw [hglue_eq b, ← embedState_ket, LayeredCircuit.eval_mapWires_embedState,
        eval_orGateCircuit_ket, embedState_ket, ← hglue_eq]
    have hsplit : u = (u.ofLp fun _ => false) • ket (fun _ => false) +
        (u - (u.ofLp fun _ => false) • ket (fun _ => false)) := by abel
    conv_lhs => rw [hsplit]
    rw [map_add, map_add]
    congr 1
    · rw [map_smul, map_smul, embedState_ket, hbase]
      simp
    · set u' := u - (u.ofLp fun _ => false) • ket (fun _ => false)
      have hu'0 : u'.ofLp (fun _ => false) = 0 := by simp [u']
      rw [← sum_smul_ket u']
      simp only [map_sum, map_smul, embedState_ket]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y = fun _ => false
      · subst hy; simp [hu'0]
      · rw [hbase y, decide_eq_true hy, Bool.xor_true]
  have hzero_start : embedZero (a := n + m) (ket (consBit b x)) =
      embedState ancEmb (inputPad (n + 1) (n + m) (consBit b x)) (ket fun _ => false) := by
    rw [embedZero_ket, embedState_ket]
    congr 1; funext q
    by_cases hq : q.1 < n + 1
    · have hnot : ∀ t, ancEmb t ≠ q := fun t h => by
        have hv := congrArg Fin.val h; rw [nekAncEmb_val] at hv; omega
      rw [glue_of_not _ _ _ hnot]
    · have hqA : q = ancEmb ⟨q.1 - (n + 1), by omega⟩ :=
        Fin.ext (by rw [nekAncEmb_val]; dsimp only; omega)
      conv_rhs => rw [hqA, glue_apply_emb]
      rw [inputPad_apply, dite_eq_right hq]
  have hv_zero : v_x.ofLp (fun _ => false) = α_x := by
    have h1 : inner ℂ (ket (fun _ : Fin (n + m) => false)) v_x = v_x.ofLp (fun _ => false) := by
      simp [ket, EuclideanSpace.inner_single_left]
    rw [← h1]
    have h2 := C'.eval.inner_map_map (ket (fun _ : Fin (n + m) => false)) v_x
    rw [← h2]
    dsimp only [v_x, φ]
    rw [LayeredCircuit.eval_eval_dagger]
  -- Trace all 7 steps of `nekomataToParityCircuit`!
  simp only [nekomataToParityCircuit, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
  rw [hzero_start]
  change (C'.dagger.mapWires ancEmb).eval (czL.eval ((C'.mapWires ancEmb).eval
    (orL.eval ((C'.dagger.mapWires ancEmb).eval (czL.eval ((C'.mapWires ancEmb).eval
      (embedState ancEmb (inputPad (n + 1) (n + m) (consBit b x)) (ket fun _ => false)))))))) = _
  rw [LayeredCircuit.eval_mapWires_embedState, hcz_emb, LayeredCircuit.eval_mapWires_embedState]
  change (C'.dagger.mapWires ancEmb).eval (czL.eval ((C'.mapWires ancEmb).eval
    (orL.eval (embedState ancEmb (inputPad (n + 1) (n + m) (consBit b x)) v_x)))) = _
  rw [hor_emb, hv_zero, map_add, map_add, map_add,
    LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_mapWires_embedState,
    hcz_emb, hcz_emb,
    LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_mapWires_embedState]
  congr 1
  · congr 1
    simp only [map_smul]; rfl
  · congr 1
    rw [map_sub, map_sub, map_sub, map_smul, map_smul, map_smul]
    have hinv : C'.dagger.eval (targetPhaseOp (m := m) x (C'.eval v_x)) = ket (fun _ => false) := by
      dsimp only [v_x, φ]
      rw [LayeredCircuit.eval_eval_dagger, targetPhaseOp_inv, LayeredCircuit.eval_dagger_eval]
    rw [hinv]

/-- Exact error norm of Figure 2 on a superposition `ψ : Qubits (n + 1)` in terms of
`α_x = ⟨φ | Z_x | φ⟩`. -/
theorem norm_nekomataToParityCircuit_sub {n m : ℕ} (C : LayeredCircuit (n + m))
    (σ : Equiv.Perm (Fin (n + m))) (ψ : Qubits (n + 1)) :
    let φ := (C.mapWires σ.toEmbedding).eval (ket fun _ => false)
    let δ (x : Fin n → Bool) : ℝ :=
      if hammingWeight x % 2 = 1 then
        2 * ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖
      else
        2 * Real.sqrt (1 - ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ ^ 2)
    ‖(nekomataToParityCircuit C σ).eval (embedZero (a := n + m) ψ) -
        embedZero (a := n + m) (unitaryEquiv (parityGate n) ψ)‖ ^ 2 ≤
      ∑ x : Fin n → Bool, (δ x) ^ 2 *
        (‖ψ.ofLp (consBit false x)‖ ^ 2 + ‖ψ.ofLp (consBit true x)‖ ^ 2) := by
  intro φ δ
  let N := (n + 1) + (n + m)
  let C' := C.mapWires σ.toEmbedding
  let ancEmb : Fin (n + m) ↪ Fin N := nekAncEmb n m
  let v_x (x : Fin n → Bool) : Qubits (n + m) := C'.dagger.eval (targetPhaseOp (m := m) x φ)
  let α_x (x : Fin n → Bool) : ℂ := inner ℂ φ (targetPhaseOp (m := m) x φ)
  have hnorm_v (x : Fin n → Bool) : ‖v_x x‖ = 1 := by
    dsimp only [v_x, φ]
    rw [C'.dagger.norm_eval, (targetPhaseOp (m := m) x).norm_map, C'.norm_eval, norm_ket]
  have hinner0v (x : Fin n →
    Bool) : inner ℂ (ket (fun _ : Fin (n + m) => false)) (v_x x) = α_x x := by
    have h2 := C'.eval.inner_map_map (ket (fun _ : Fin (n + m) => false)) (v_x x)
    rw [← h2]; dsimp only [v_x, φ, α_x]; rw [LayeredCircuit.eval_eval_dagger]
  have hα_real (x : Fin n → Bool) : ∃ r : ℝ, α_x x = (r : ℂ) := inner_targetPhaseOp_self_real x φ
  have hα_le_one (x : Fin n → Bool) : ‖α_x x‖ ≤ 1 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) φ (targetPhaseOp (m := m) x φ)
    have hφ : ‖φ‖ = 1 := by dsimp [φ]; rw [C'.norm_eval, norm_ket]
    rw [(targetPhaseOp (m := m) x).norm_map, hφ, mul_one] at hcs
    exact hcs
  -- Group the difference vector by `x : Fin n → Bool` (orthogonal across distinct `x`!)
  let errAt (x : Fin n → Bool) : Qubits N :=
    let u : Qubits (n + m) :=
      if hammingWeight x % 2 = 1 then α_x x • v_x x
      else α_x x • v_x x - ket (fun _ => false)
    (ψ.ofLp (consBit false x) - ψ.ofLp (consBit true x)) •
      (embedState ancEmb (inputPad (n + 1) (n + m) (consBit false x)) u -
        embedState ancEmb (inputPad (n + 1) (n + m) (consBit true x)) u)
  have hzero_emb (c : Bool) (x : Fin n → Bool) :
      embedZero (a := n + m) (ket (consBit c x)) =
        embedState ancEmb (inputPad (n + 1) (n + m) (consBit c x)) (ket fun _ => false) := by
    rw [embedZero_ket, embedState_ket]; congr 1; funext q
    by_cases hq : q.1 < n + 1
    · exact (glue_of_not _ _ _ fun t h => by
        have hv := congrArg Fin.val h; rw [nekAncEmb_val] at hv; omega).symm
    · have hqA : q = ancEmb ⟨q.1 - (n + 1), by omega⟩ :=
        Fin.ext (by rw [nekAncEmb_val]; dsimp only; omega)
      conv_rhs => rw [hqA, glue_apply_emb]
      rw [inputPad_apply, dite_eq_right hq]
  have hdiff_eq :
      (nekomataToParityCircuit C σ).eval (embedZero (a := n + m) ψ) -
          embedZero (a := n + m) (unitaryEquiv (parityGate n) ψ) =
        ∑ x : Fin n → Bool, errAt x := by
    have hsplit_ψ : ψ = ∑ x : Fin n → Bool,
        (ψ.ofLp (consBit false x) • ket (consBit false x) +
          ψ.ofLp (consBit true x) • ket (consBit true x)) := by
      conv_lhs => rw [← sum_smul_ket ψ]
      let eqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
        ⟨fun w => (w 0, tailBits w), fun p => consBit p.1 p.2,
          consBit_zero_tailBits, fun p => by
            ext
            · simp
            · simp [consBit_apply]⟩
      rw [Fintype.sum_equiv eqv _ (fun p => ψ.ofLp (consBit p.1 p.2) • ket (consBit p.1 p.2))
        (fun w => by simp [eqv, consBit_zero_tailBits]), Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_bool]; exact add_comm _ _
    conv_lhs => rw [hsplit_ψ, embedZero_eq_embedState, embedZero_eq_embedState]
    simp only [map_sum, map_add, map_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← embedZero_eq_embedState, ← embedZero_eq_embedState, ← embedZero_eq_embedState,
      ← embedZero_eq_embedState, eval_nekomataToParityCircuit_ket, eval_nekomataToParityCircuit_ket,
      eval_parityGate_ket, eval_parityGate_ket, hzero_emb, hzero_emb]
    set fA := embedState ancEmb (inputPad (n + 1) (n + m) (consBit false x)) (α_x x • v_x x)
    set tA := embedState ancEmb (inputPad (n + 1) (n + m) (consBit true x)) (α_x x • v_x x)
    set fZ := embedState ancEmb (inputPad (n + 1) (n + m) (consBit false x)) (ket fun _ => false)
    set tZ := embedState ancEmb (inputPad (n + 1) (n + m) (consBit true x)) (ket fun _ => false)
    set c0 := ψ.ofLp (consBit false x)
    set c1 := ψ.ofLp (consBit true x)
    by_cases hp : hammingWeight x % 2 = 1
    · simp only [hp, decide_true, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        errAt, ↓reduceIte, map_sub]
      change c0 • (fA + (tZ - tA)) + c1 • (tA + (fZ - fA)) - (c0 • tZ + c1 • fZ) =
        (c0 - c1) • (fA - tA)
      module
    · simp only [hp, decide_false, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        errAt, ↓reduceIte, map_sub]
      change c0 • (fA + (tZ - tA)) + c1 • (tA + (fZ - fA)) - (c0 • fZ + c1 • tZ) =
        (c0 - c1) • ((fA - fZ) - (tA - tZ))
      module
  have horth_anc (c₁ c₂ : Bool) (x₁ x₂ : Fin n → Bool) (hne : (c₁, x₁) ≠ (c₂, x₂))
      (u₁ u₂ : Qubits (n + m)) :
      inner ℂ (embedState ancEmb (inputPad (n + 1) (n + m) (consBit c₁ x₁)) u₁)
        (embedState ancEmb (inputPad (n + 1) (n + m) (consBit c₂ x₂)) u₂) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [Pi.star_apply, embedState_apply]
    by_cases h1 : AgreeOff ancEmb y (inputPad (n + 1) (n + m) (consBit c₁ x₁))
    · by_cases h2 : AgreeOff ancEmb y (inputPad (n + 1) (n + m) (consBit c₂ x₂))
      · exfalso; apply hne
        have heq : consBit c₁ x₁ = consBit c₂ x₂ := funext fun j => by
          have hnot : ∀ t, ancEmb t ≠ Fin.castAdd (n + m) j := fun t h => by
            have hv := congrArg Fin.val h; rw [nekAncEmb_val, Fin.val_castAdd] at hv; omega
          have hA := (h1 _ hnot).symm.trans (h2 _ hnot)
          simpa [inputPad_apply, j.isLt] using hA
        exact Prod.ext (by simpa using congrFun heq 0)
          (funext fun i => by simpa [consBit_apply] using congrFun heq i.succ)
      · simp [h1, h2]
    · simp [h1]
  have horth_err : ∀ x₁ x₂ : Fin n → Bool, x₁ ≠ x₂ → inner ℂ (errAt x₁) (errAt x₂) = 0 := by
    intro x₁ x₂ hne
    dsimp only [errAt]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
    rw [horth_anc false false x₁ x₂ (by simp [hne]),
      horth_anc false true x₁ x₂ (by simp [hne]),
      horth_anc true false x₁ x₂ (by simp [hne]),
      horth_anc true true x₁ x₂ (by simp [hne])]
    simp
  -- Pythagoras over `x : Fin n → Bool`
  have hpyth : ∀ s : Finset (Fin n → Bool),
      ‖∑ x ∈ s, errAt x‖ ^ 2 = ∑ x ∈ s, ‖errAt x‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ)]
      have hi : inner ℂ (errAt a) (∑ x ∈ s, errAt x) = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun x hx => horth_err a x fun h => ha (h ▸ hx)
      rw [hi, map_zero, mul_zero, add_zero, ih]
  rw [hdiff_eq, hpyth Finset.univ]
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only [errAt]
  set u : Qubits (n + m) :=
    if hammingWeight x % 2 = 1 then α_x x • v_x x else α_x x • v_x x - ket (fun _ => false)
  have hnorm_sub : ‖embedState ancEmb (inputPad (n + 1) (n + m) (consBit false x)) u -
      embedState ancEmb (inputPad (n + 1) (n + m) (consBit true x)) u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), horth_anc false true x x (fun h => by cases h), map_zero, mul_zero,
      sub_zero, (embedState ancEmb _).norm_map, (embedState ancEmb _).norm_map]
    ring
  have hnorm_u : ‖u‖ ^ 2 = (δ x) ^ 2 / 4 := by
    dsimp only [u, δ]
    by_cases hp : hammingWeight x % 2 = 1
    · rw [ite_eq_left hp, ite_eq_left hp, norm_smul, hnorm_v x, mul_one]; ring
    · rw [ite_eq_right hp, ite_eq_right hp, norm_sub_sq (𝕜 := ℂ), norm_smul, hnorm_v x, mul_one,
        norm_ket, one_pow, inner_smul_left]
      have hconj : inner ℂ (v_x x) (ket (fun _ : Fin (n + m) => false)) =
        starRingEnd ℂ (α_x x) := by
        rw [← inner_conj_symm, hinner0v x]
      rw [hconj]
      change ‖α_x x‖ ^ 2 - 2 * RCLike.re (starRingEnd ℂ (α_x x) * starRingEnd ℂ (α_x x)) + 1 =
        (2 * Real.sqrt (1 - ‖α_x x‖ ^ 2)) ^ 2 / 4
      obtain ⟨r, hr⟩ := hα_real x
      rw [hr]
      have hmul : ((starRingEnd ℂ) (r : ℂ) * (starRingEnd ℂ) (r : ℂ)) = ((r ^ 2 : ℝ) : ℂ) := by
        simp [sq]
      rw [hmul, show RCLike.re ((r ^ 2 : ℝ) : ℂ) = r ^ 2 from Complex.ofReal_re _,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hnn : 0 ≤ 1 - r ^ 2 := by
        have hle := hα_le_one x
        rw [hr, Complex.norm_real, Real.norm_eq_abs] at hle
        nlinarith [sq_abs r, abs_nonneg r]
      rw [mul_pow, Real.sq_sqrt hnn]; ring
  rw [norm_smul, mul_pow, hnorm_sub, hnorm_u]
  have hcs : ‖ψ.ofLp (consBit false x) - ψ.ofLp (consBit true x)‖ ^ 2 ≤
      2 * (‖ψ.ofLp (consBit false x)‖ ^ 2 + ‖ψ.ofLp (consBit true x)‖ ^ 2) := by
    have htri := norm_sub_le (ψ.ofLp (consBit false x)) (ψ.ofLp (consBit true x))
    have hsq1 : ‖ψ.ofLp (consBit false x) - ψ.ofLp (consBit true x)‖ ^ 2 ≤
        (‖ψ.ofLp (consBit false x)‖ + ‖ψ.ofLp (consBit true x)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖ψ.ofLp (consBit false x)‖ - ‖ψ.ofLp (consBit true x)‖)]
  have hδnn : 0 ≤ (δ x) ^ 2 := sq_nonneg _
  nlinarith

/-- **Repaired `(1) → (3)` of Lemma `approx-NEK-PAR-FAN` (`main.tex:290-297, 601-606`)**:
if `C |0^{n+m}⟩` is an `ε`-approximate `n`-nekomata (`|⟨ν | φ⟩|^2 ≥ 1 - ε`, `0 ≤ ε ≤ 1`), then
Figure 2 (`nekomataToParityCircuit`) implements `Parity_n` with operator-norm error at most
`6 √ε` (and exact error `0` when `ε = 0`). -/
theorem approxImplements_nekomataToParityCircuit {n m : ℕ} (hn : 0 < n)
    (C : LayeredCircuit (n + m)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {ν : Qubits (n + m)} {σ : Equiv.Perm (Fin (n + m))} {ψ₀ ψ₁ : Qubits m}
    (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1)
    (hν : permuteQubits σ ν = mkNekomata (n := n) ψ₀ ψ₁)
    (hfid : 1 - ε ≤ ‖inner ℂ ν (C.eval (ket fun _ => false))‖ ^ 2) :
    ApproxImplements (parityGate n) (nekomataToParityCircuit C σ) (6 * Real.sqrt ε) := by
  let C' := C.mapWires σ.toEmbedding
  let φ : Qubits (n + m) := C'.eval (ket fun _ => false)
  let ν₀ : Qubits (n + m) := mkNekomata (n := n) ψ₀ ψ₁
  have hφ_eq : φ = permuteQubits σ (C.eval (ket fun _ => false)) := by
    ext y
    dsimp only [φ, C']
    rw [permuteQubits_apply, LayeredCircuit.eval_ket_apply, LayeredCircuit.eval_ket_apply,
      LayeredCircuit.matrix_mapWires]
    have hA : AgreeOff σ.toEmbedding y (fun _ => false) :=
      fun q hq => absurd (hq (σ.symm q)) (by simp)
    rw [ite_eq_left hA]
    rfl
  have hfid' : 1 - ε ≤ ‖inner ℂ ν₀ φ‖ ^ 2 := by
    dsimp only [ν₀]
    rw [hφ_eq, ← hν, (permuteQubits σ).inner_map_map]
    exact hfid
  have hnorm_ν₀ : ‖ν₀‖ = 1 := norm_mkNekomata hn hψ₀ hψ₁
  have hnorm_φ : ‖φ‖ = 1 := by dsimp only [φ]; rw [C'.norm_eval, norm_ket]
  -- Phase-rotate `ν₀` so `inner ℂ ν₁ φ` is real and nonnegative, then decompose `φ = r ν₁ + w`
  have hbound_x (x : Fin n → Bool) :
      (if hammingWeight x % 2 = 1 then
        2 * ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖
      else
        2 * Real.sqrt (1 - ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ ^ 2)) ≤ 6 * Real.sqrt ε := by
    have hZ_ν₀ : targetPhaseOp (m := m) x ν₀ =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (tensorQubits (ket (fun _ : Fin n => false)) ψ₀ +
            (if hammingWeight x % 2 = 1 then (-1 : ℂ) else 1) •
              tensorQubits (ket (fun _ : Fin n => true)) ψ₁) := by
      have hterm (b : Bool) (ψb : Qubits m) :
          targetPhaseOp (m := m) x (tensorQubits (ket (fun _ : Fin n => b)) ψb) =
            (if b then (if hammingWeight x % 2 = 1 then (-1 : ℂ) else 1) else 1) •
              tensorQubits (ket (fun _ : Fin n => b)) ψb := by
        ext y
        have hval : (targetPhaseOp (m := m) x (tensorQubits (ket (fun _ : Fin n => b)) ψb)).ofLp y =
            (if hammingWeight (fun i : Fin n => x i && y (Fin.castAdd m i)) % 2 = 1
              then (-1 : ℂ) else 1) * (tensorQubits (ket (fun _ : Fin n => b)) ψb).ofLp y := by
          rw [targetPhaseOp, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single y]
          · rw [phaseGate_apply, ite_eq_left rfl]; simp
          · intro z _ hz; rw [phaseGate_apply, ite_eq_right hz.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hval, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, tensorQubits_apply, ket_apply]
        by_cases hy : (fun i : Fin n => y (Fin.castAdd m i)) = fun _ => b
        · have hyi (i : Fin n) : y (Fin.castAdd m i) = b := congrFun hy i
          have hfun : (fun i : Fin n => x i && y (Fin.castAdd m i)) =
              if b then x else fun _ => false := by
            funext i; rw [hyi i]; cases b <;> simp
          rw [hfun]
          cases b <;> simp [hammingWeight_false]
        · simp [hy]
      dsimp only [ν₀]
      rw [mkNekomata_eq, map_smul, map_add, hterm false ψ₀, hterm true ψ₁]
      simp
    -- Orthogonal decomposition `φ = c • ν₀ + w` with `c = inner ℂ ν₀ φ` and `inner ℂ ν₀ w = 0`
    let c : ℂ := inner ℂ ν₀ φ
    let w : Qubits (n + m) := φ - c • ν₀
    have hw_orth : inner ℂ ν₀ w = 0 := by
      dsimp only [w, c]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm_ν₀]
      simp
    have hnorm_w_sq : ‖w‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
      have hφ_dec : φ = c • ν₀ + w := by dsimp [w]; abel
      have h1 : ‖φ‖ ^ 2 = ‖c • ν₀‖ ^ 2 + ‖w‖ ^ 2 := by
        conv_lhs => rw [hφ_dec]
        rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, hw_orth, mul_zero, map_zero, mul_zero, add_zero]
      rw [hnorm_φ, norm_smul, hnorm_ν₀, mul_one, one_pow] at h1
      linarith
    have hnorm_w_le : ‖w‖ ≤ Real.sqrt ε := by
      have hle : ‖w‖ ^ 2 ≤ ε := by linarith
      exact (Real.le_sqrt (norm_nonneg w) hε0).mpr hle
    have hnorm_c_le : ‖c‖ ≤ 1 := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) ν₀ φ
      rw [hnorm_ν₀, hnorm_φ, mul_one] at hcs
      exact hcs
    have hZ_selfadj (u v : Qubits (n + m)) :
        inner ℂ (targetPhaseOp (m := m) x u) v = inner ℂ u (targetPhaseOp (m := m) x v) := by
      have := (targetPhaseOp (m := m) x).inner_map_map u (targetPhaseOp (m := m) x v)
      rwa [targetPhaseOp_inv] at this
    have hφ_dec : φ = c • ν₀ + w := by dsimp [w]; abel
    by_cases hp : hammingWeight x % 2 = 1
    · rw [ite_eq_left hp]
      have hZ_orth : inner ℂ ν₀ (targetPhaseOp (m := m) x ν₀) = 0 := by
        rw [hZ_ν₀]
        have h01 : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
          have := congrFun h ⟨0, hn⟩; simp at this
        have hket01 : inner ℂ (ket (fun _ : Fin n => false)) (ket (fun _ : Fin n => true)) = 0 := by
          simp [ket, EuclideanSpace.inner_single_left, h01]
        have hket10 : inner ℂ (ket (fun _ : Fin n => true)) (ket (fun _ : Fin n => false)) = 0 := by
          simp [ket, EuclideanSpace.inner_single_left, h01.symm]
        dsimp only [ν₀]
        rw [mkNekomata_eq]
        simp only [hp, ↓reduceIte, neg_one_smul, inner_smul_left, inner_smul_right,
          inner_add_left, inner_add_right, inner_neg_right, inner_tensorQubits, hket01, hket10,
          zero_mul, add_zero, zero_add]
        simp only [inner_self_eq_norm_sq_to_K, norm_ket, hψ₀, hψ₁]
        ring
      have hexp : inner ℂ φ (targetPhaseOp (m := m) x φ) =
          starRingEnd ℂ c * inner ℂ ν₀ (targetPhaseOp (m := m) x w) +
          c * inner ℂ w (targetPhaseOp (m := m) x ν₀) +
          inner ℂ w (targetPhaseOp (m := m) x w) := by
        conv_lhs => rw [hφ_dec]
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, hZ_orth, mul_zero, zero_add]
        ring
      have htri : ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ ≤ 3 * Real.sqrt ε := by
        rw [hexp]
        have h1 : ‖starRingEnd ℂ c * inner ℂ ν₀ (targetPhaseOp (m := m) x w)‖ ≤ Real.sqrt ε := by
          rw [norm_mul, RCLike.norm_conj]
          have hcs := norm_inner_le_norm (𝕜 := ℂ) ν₀ (targetPhaseOp (m := m) x w)
          rw [(targetPhaseOp (m := m) x).norm_map, hnorm_ν₀, one_mul] at hcs
          exact (mul_le_mul hnorm_c_le (hcs.trans hnorm_w_le) (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul])
        have h2 : ‖c * inner ℂ w (targetPhaseOp (m := m) x ν₀)‖ ≤ Real.sqrt ε := by
          rw [norm_mul]
          have hcs := norm_inner_le_norm (𝕜 := ℂ) w (targetPhaseOp (m := m) x ν₀)
          rw [(targetPhaseOp (m := m) x).norm_map, hnorm_ν₀, mul_one] at hcs
          exact (mul_le_mul hnorm_c_le (hcs.trans hnorm_w_le) (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul])
        have h3 : ‖inner ℂ w (targetPhaseOp (m := m) x w)‖ ≤ Real.sqrt ε := by
          have hcs := norm_inner_le_norm (𝕜 := ℂ) w (targetPhaseOp (m := m) x w)
          rw [(targetPhaseOp (m := m) x).norm_map] at hcs
          have hsq : ‖w‖ * ‖w‖ ≤ Real.sqrt ε := by
            have hle1 : ‖w‖ ≤ 1 := hnorm_w_le.trans (Real.sqrt_le_one.mpr hε1)
            nlinarith [norm_nonneg w]
          exact hcs.trans hsq
        have hna1 := norm_add_le
          (starRingEnd ℂ c * inner ℂ ν₀ (targetPhaseOp (m := m) x w) +
            c * inner ℂ w (targetPhaseOp (m := m) x ν₀))
          (inner ℂ w (targetPhaseOp (m := m) x w))
        have hna2 := norm_add_le
          (starRingEnd ℂ c * inner ℂ ν₀ (targetPhaseOp (m := m) x w))
          (c * inner ℂ w (targetPhaseOp (m := m) x ν₀))
        linarith
      linarith
    · rw [ite_eq_right hp]
      have hZ_fix : targetPhaseOp (m := m) x ν₀ = ν₀ := by
        rw [hZ_ν₀, ite_eq_right hp, one_smul, ← mkNekomata_eq]
      have hexp : inner ℂ φ (targetPhaseOp (m := m) x φ) =
          ((‖c‖ ^ 2 : ℝ) : ℂ) + inner ℂ w (targetPhaseOp (m := m) x w) := by
        conv_lhs => rw [hφ_dec]
        simp only [map_add, map_smul, hZ_fix, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm_ν₀]
        have hcross1 : inner ℂ ν₀ (targetPhaseOp (m := m) x w) = 0 := by
          rw [← hZ_selfadj, hZ_fix, hw_orth]
        have hcross2 : inner ℂ w ν₀ = 0 := by rw [← inner_conj_symm, hw_orth, map_zero]
        rw [hcross1, hcross2]
        have hc2 : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [hc2]
      have hsq_bound : 1 - ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ ^ 2 ≤ 4 * ε := by
        by_cases hε4 : 1 / 4 ≤ ε
        · have : 0 ≤ ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ ^ 2 := sq_nonneg _
          linarith
        · push Not at hε4
          have hnorm_ww : ‖inner ℂ w (targetPhaseOp (m := m) x w)‖ ≤ ε := by
            have hcs := norm_inner_le_norm (𝕜 := ℂ) w (targetPhaseOp (m := m) x w)
            rw [(targetPhaseOp (m := m) x).norm_map, ← sq] at hcs
            linarith
          have hlb : 1 - 2 * ε ≤ ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ := by
            rw [hexp]
            have hrev := norm_sub_norm_le ((‖c‖ ^ 2 : ℝ) : ℂ)
              (-(inner ℂ w (targetPhaseOp (m := m) x w)))
            rw [sub_neg_eq_add, norm_neg, Complex.norm_real,
              Real.norm_of_nonneg (sq_nonneg _)] at hrev
            linarith
          have hlb_nn : 0 ≤ 1 - 2 * ε := by linarith
          have hsq1 : (1 - 2 * ε) ^ 2 ≤ ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ ^ 2 :=
            pow_le_pow_left₀ hlb_nn hlb 2
          nlinarith
      have hsqrt_le : Real.sqrt (1 - ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ ^ 2) ≤
          2 * Real.sqrt ε := by
        calc
          Real.sqrt (1 - ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ ^ 2)
              ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt hsq_bound
          _ = Real.sqrt 4 * Real.sqrt ε := Real.sqrt_mul (by norm_num) ε
          _ = 2 * Real.sqrt ε := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith [Real.sqrt_nonneg ε]
  -- Apply `norm_nekomataToParityCircuit_sub`
  rw [approxImplements_iff]
  intro ψ
  have hsq := norm_nekomataToParityCircuit_sub C σ ψ
  have hle : ‖(nekomataToParityCircuit C σ).eval (embedZero (a := n + m) ψ) -
      embedZero (a := n + m) (unitaryEquiv (parityGate n) ψ)‖ ^ 2 ≤
      (6 * Real.sqrt ε * ‖ψ‖) ^ 2 := by
    refine hsq.trans ?_
    calc
      ∑ x : Fin n → Bool,
          (if hammingWeight x % 2 = 1 then 2 * ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖
            else 2 * Real.sqrt (1 - ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ ^ 2)) ^ 2 *
          (‖ψ.ofLp (consBit false x)‖ ^ 2 + ‖ψ.ofLp (consBit true x)‖ ^ 2)
          ≤ ∑ x : Fin n → Bool, (6 * Real.sqrt ε) ^ 2 *
              (‖ψ.ofLp (consBit false x)‖ ^ 2 + ‖ψ.ofLp (consBit true x)‖ ^ 2) := by
            refine Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hnn : 0 ≤ (if hammingWeight x % 2 = 1 then
                2 * ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖
              else 2 * Real.sqrt (1 - ‖inner ℂ φ (targetPhaseOp (m := m) x φ)‖ ^ 2)) := by
              split_ifs <;> positivity
            exact pow_le_pow_left₀ hnn (hbound_x x) 2
      _ = (6 * Real.sqrt ε) ^ 2 * ∑ x : Fin n → Bool,
            (‖ψ.ofLp (consBit false x)‖ ^ 2 + ‖ψ.ofLp (consBit true x)‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ = (6 * Real.sqrt ε * ‖ψ‖) ^ 2 := by
          conv_rhs => rw [mul_pow, EuclideanSpace.norm_sq_eq]
          congr 1
          let eqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
            ⟨fun w => (w 0, tailBits w), fun p => consBit p.1 p.2,
              consBit_zero_tailBits, fun p => by
                ext
                · simp
                · simp [consBit_apply]⟩
          rw [Fintype.sum_equiv eqv _ (fun p => ‖ψ.ofLp (consBit p.1 p.2)‖ ^ 2)
            (fun w => by simp [eqv, consBit_zero_tailBits]), Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_bool]; exact add_comm _ _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle

/-- Exact specialization (`ε = 0`): an exact `n`-nekomata preparer `C` gives an exact
`QAC` circuit for `Parity_n` (**Proposition `EQUIV`**, `main.tex:260-268, 589-598`). -/
theorem exactImplements_nekomataToParityCircuit {n m : ℕ} (hn : 0 < n)
    (C : LayeredCircuit (n + m)) {σ : Equiv.Perm (Fin (n + m))} {ψ₀ ψ₁ : Qubits m}
    (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1)
    (hν : permuteQubits σ (C.eval (ket fun _ => false)) = mkNekomata (n := n) ψ₀ ψ₁) :
    ExactImplements (parityGate n) (nekomataToParityCircuit C σ) := by
  have h := approxImplements_nekomataToParityCircuit hn C le_rfl zero_le_one hψ₀ hψ₁ hν (by
    rw [inner_self_eq_norm_sq_to_K, C.norm_eval, norm_ket]; norm_num)
  rw [Real.sqrt_zero, mul_zero] at h
  refine exactImplements_iff.mpr fun ψ => ?_
  have h1 := (approxImplements_iff.mp h) ψ
  rw [zero_mul] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

/-- `(2) → (1)` in Lemma `approx-NEK-PAR-FAN` (`main.tex:613-621`): an `ε`-approximate
implementation of `Fanout_n` yields an `ε^2`-approximate `(n + 1)`-nekomata (hence also
`ε`-approximate when `ε ≤ 1`, and exact when `ε =
  0`) by applying `H` to wire `0` and running `C`. -/
theorem approxNekomata_of_approxFanout {n a : ℕ} {C : LayeredCircuit ((n + 1) + a)} {ε : ℝ}
    (_hε : 0 ≤ ε) (hC : ApproxImplements (fanoutGate n) C ε) :
    let D := (LayeredCircuit.singleQubitGate Gate.hadamard ⟨0, by omega⟩).append C
    D.depth = C.depth ∧ D.size = C.size ∧ (∀ B, C.IsOver B → D.IsOver B) ∧
      IsApproxNekomata (n + 1) a (ε ^ 2) (D.eval (ket fun _ => false)) := by
  intro D
  refine ⟨by simp [D], by simp [D],
    fun B hB => LayeredCircuit.isOver_append (LayeredCircuit.isOver_singleQubitGate B _ _) hB, ?_⟩
  let plus0 : Qubits (n + 1) :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (consBit false (fun _ : Fin n => false)) + ket (consBit true (fun _ : Fin n => false)))
  have hnorm_plus0 : ‖plus0‖ = 1 := by
    have h01 : consBit false (fun _ : Fin n => false) ≠ consBit true (fun _ : Fin n => false) :=
      fun h => by have := congrFun h 0; simp at this
    have horth : inner ℂ (ket (consBit false (fun _ : Fin n => false)))
        (ket (consBit true (fun _ : Fin n => false))) = 0 := by
      simp [ket, EuclideanSpace.inner_single_left, h01]
    have hsq : ‖plus0‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by norm_num), norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero,
        norm_ket, norm_ket]
      norm_num
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by simpa using hsq)
  have hH0 : (LayeredCircuit.singleQubitGate Gate.hadamard ⟨0, by omega⟩).eval
        (ket fun _ : Fin ((n + 1) + a) => false) = embedZero (a := a) plus0 := by
    ext y
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_eq,
      LayeredCircuit.toCircuit_singleQubitGate, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      placed_hadamard_matrix, embedZero_apply]
    simp only [plus0, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ket_apply]
    by_cases hrest : ∀ j : Fin ((n + 1) + a), j ≠ ⟨0, by omega⟩ → y j = false
    · have hA : AgreeOff (firstEmb (n + 1) a) y (fun _ => false) := fun j hj =>
        hrest j fun h0 => hj 0 (Fin.ext (by simp [firstEmb_apply, h0]))
      have h0eq : firstEmb (n + 1) a 0 = ⟨0, by omega⟩ := Fin.ext (by simp [firstEmb_apply])
      rw [ite_eq_left hrest, ite_eq_left hA]
      cases hy0 : y ⟨0, by omega⟩
      · have h1 : y ∘ firstEmb (n + 1) a = consBit false (fun _ => false) := funext fun i => by
          refine Fin.cases ?_ ?_ i
          · simp only [Function.comp_apply, h0eq, consBit_zero]; exact hy0
          · intro j; simpa [consBit_apply] using
              hrest (firstEmb (n + 1) a j.succ) (fun h => by
                have := congrArg Fin.val h; simp [firstEmb_apply] at this)
        have h2 : y ∘ firstEmb (n + 1) a ≠ consBit true (fun _ => false) := fun h => by
          have := congrFun h 0; rw [h1] at this; simp at this
        rw [ite_eq_left h1, ite_eq_right h2]; simp
      · have h1 : y ∘ firstEmb (n + 1) a = consBit true (fun _ => false) := funext fun i => by
          refine Fin.cases ?_ ?_ i
          · simp only [Function.comp_apply, h0eq, consBit_zero]; exact hy0
          · intro j; simpa [consBit_apply] using
              hrest (firstEmb (n + 1) a j.succ) (fun h => by
                have := congrArg Fin.val h; simp [firstEmb_apply] at this)
        have h2 : y ∘ firstEmb (n + 1) a ≠ consBit false (fun _ => false) := fun h => by
          have := congrFun h 0; rw [h1] at this; simp at this
        rw [ite_eq_right h2, ite_eq_left h1]; simp
    · rw [ite_eq_right hrest]
      by_cases hA : AgreeOff (firstEmb (n + 1) a) y (fun _ => false)
      · rw [ite_eq_left hA]
        have hnot (b : Bool) : y ∘ firstEmb (n + 1) a ≠ consBit b (fun _ => false) := fun h => by
          apply hrest; intro j hj
          by_cases hlt : j.1 < n + 1
          · have hje : j = firstEmb (n + 1) a ⟨j.1, hlt⟩ := Fin.ext (by simp [firstEmb_apply])
            have h1 := congrFun h ⟨j.1, hlt⟩
            dsimp only [Function.comp_apply] at h1
            rw [← hje] at h1; rw [h1]
            have hne0 : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
            have hsucc : (⟨j.1, hlt⟩ : Fin (n + 1)) = Fin.succ ⟨j.1 - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hsucc, consBit_apply, Fin.cons_succ]
          · exact hA j fun i hi => hlt (by
              have := congrArg Fin.val hi; simp [firstEmb_apply] at this; omega)
        rw [ite_eq_right (hnot false), ite_eq_right (hnot true)]; simp
      · rw [ite_eq_right hA]
  have hideal : embedZero (a := a) (unitaryEquiv (fanoutGate n) plus0) =
      mkNekomata (n := n + 1) (ket fun _ : Fin a => false) (ket fun _ : Fin a => false) := by
    dsimp only [plus0]
    rw [mkNekomata_eq, map_smul, map_add, eval_fanoutGate_ket, eval_fanoutGate_ket,
      embedZero_smul, embedZero_add, embedZero_ket, embedZero_ket]
    congr 1; congr 1
    · ext y; rw [ket_apply, tensorQubits_apply, ket_apply, ket_apply]
      have hiff : y = inputPad (n + 1) a (consBit false fun _ => false ^^ false) ↔
          (fun i : Fin (n + 1) => y (Fin.castAdd a i)) = (fun _ => false) ∧
          (fun j : Fin a => y (Fin.natAdd (n + 1) j)) = (fun _ => false) := by
        constructor
        · rintro rfl; refine ⟨funext fun i => ?_, funext fun j => ?_⟩
          · rw [inputPad_apply, dite_eq_left (by simp [Fin.val_castAdd]; omega)]
            have hi : (⟨(Fin.castAdd a i).1, by simp [Fin.val_castAdd]; omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (by simp [Fin.val_castAdd])
            rw [hi]
            refine Fin.cases (by simp [consBit_zero]) (fun k => by simp [consBit_apply]) i
          · rw [inputPad_apply, dite_eq_right (by simp [Fin.val_natAdd]; omega)]
        · rintro ⟨h1, h2⟩; funext k
          by_cases hk : k.1 < n + 1
          · have hke : k = Fin.castAdd a ⟨k.1, hk⟩ := Fin.ext rfl
            rw [hke, congrFun h1 _, inputPad_apply, dite_eq_left (by simp [hk])]
            have hk' : (⟨(Fin.castAdd a ⟨k.1, hk⟩).1, by simp [hk]⟩ : Fin (n + 1)) = ⟨k.1, hk⟩ :=
              Fin.ext rfl
            rw [hk']
            refine Fin.cases (by simp [consBit_zero]) (fun r => by simp [consBit_apply])
              (⟨k.1, hk⟩ : Fin (n + 1))
          · have hke : k = Fin.natAdd (n + 1) ⟨k.1 - (n + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hke, congrFun h2 _, inputPad_apply, dite_eq_right (by simp; omega)]
      by_cases h : y = inputPad (n + 1) a (consBit false fun _ => false ^^ false)
      · obtain ⟨h1, h2⟩ := hiff.mp h; rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, mul_one]
      · rw [ite_eq_right h]
        split_ifs with h1 h2
        · exact absurd (hiff.mpr ⟨h1, h2⟩) h
        all_goals simp
    · ext y; rw [ket_apply, tensorQubits_apply, ket_apply, ket_apply]
      have hiff : y = inputPad (n + 1) a (consBit true fun _ => false ^^ true) ↔
          (fun i : Fin (n + 1) => y (Fin.castAdd a i)) = (fun _ => true) ∧
          (fun j : Fin a => y (Fin.natAdd (n + 1) j)) = (fun _ => false) := by
        constructor
        · rintro rfl; refine ⟨funext fun i => ?_, funext fun j => ?_⟩
          · rw [inputPad_apply, dite_eq_left (by simp [Fin.val_castAdd]; omega)]
            have hi : (⟨(Fin.castAdd a i).1, by simp [Fin.val_castAdd]; omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (by simp [Fin.val_castAdd])
            rw [hi]
            refine Fin.cases (by simp [consBit_zero]) (fun k => by simp [consBit_apply]) i
          · rw [inputPad_apply, dite_eq_right (by simp [Fin.val_natAdd]; omega)]
        · rintro ⟨h1, h2⟩; funext k
          by_cases hk : k.1 < n + 1
          · have hke : k = Fin.castAdd a ⟨k.1, hk⟩ := Fin.ext rfl
            rw [hke, congrFun h1 _, inputPad_apply, dite_eq_left (by simp [hk])]
            have hk' : (⟨(Fin.castAdd a ⟨k.1, hk⟩).1, by simp [hk]⟩ : Fin (n + 1)) = ⟨k.1, hk⟩ :=
              Fin.ext rfl
            rw [hk']
            refine Fin.cases (by simp [consBit_zero]) (fun r => by simp [consBit_apply])
              (⟨k.1, hk⟩ : Fin (n + 1))
          · have hke : k = Fin.natAdd (n + 1) ⟨k.1 - (n + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hke, congrFun h2 _, inputPad_apply, dite_eq_right (by simp; omega)]
      by_cases h : y = inputPad (n + 1) a (consBit true fun _ => false ^^ true)
      · obtain ⟨h1, h2⟩ := hiff.mp h; rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, mul_one]
      · rw [ite_eq_right h]
        split_ifs with h1 h2
        · exact absurd (hiff.mpr ⟨h1, h2⟩) h
        all_goals simp
  let ν := mkNekomata (n := n + 1) (ket fun _ : Fin a => false) (ket fun _ : Fin a => false)
  refine isApproxNekomata_iff.mpr ⟨ν, isNekomata_iff.mpr ⟨Equiv.refl _,
    ket fun _ : Fin a => false, ket fun _ : Fin a => false, norm_ket _, norm_ket _,
    by ext x; rw [permuteQubits_apply]; exact congrArg ν.ofLp (funext fun _ => rfl)⟩, ?_⟩
  have hdist : ‖D.eval (ket fun _ => false) - ν‖ ≤ ε := by
    simp only [D, LayeredCircuit.eval_append, hH0, ν, ← hideal]
    simpa [hnorm_plus0] using (approxImplements_iff.mp hC) plus0
  have hnormD : ‖D.eval (ket fun _ => false)‖ = 1 := by rw [D.norm_eval, norm_ket]
  have hnormν : ‖ν‖ = 1 := norm_mkNekomata (Nat.succ_pos n) (norm_ket _) (norm_ket _)
  have hsq : ‖D.eval (ket fun _ => false) - ν‖ ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [norm_sub_sq (𝕜 := ℂ), hnormD, hnormν, one_pow] at hsq
  have hre : 1 - ε ^ 2 / 2 ≤ RCLike.re (inner ℂ ν (D.eval (ket fun _ => false))) := by
    have hsym : RCLike.re (inner ℂ (D.eval (ket fun _ => false)) ν) =
        RCLike.re (inner ℂ ν (D.eval (ket fun _ => false))) := by
      rw [← inner_conj_symm]
      exact RCLike.conj_re _
    linarith
  by_cases hε2 : 1 - ε ^ 2 ≤ 0
  · exact hε2.trans (sq_nonneg _)
  · have hre_nn : 0 ≤ 1 - ε ^ 2 / 2 := by nlinarith
    have hre_le : RCLike.re (inner ℂ ν (D.eval (ket fun _ => false))) ≤
        ‖inner ℂ ν (D.eval (ket fun _ => false))‖ := Complex.re_le_norm _
    have hsq2 : (1 - ε ^ 2 / 2) ^ 2 ≤ ‖inner ℂ ν (D.eval (ket fun _ => false))‖ ^ 2 :=
      pow_le_pow_left₀ hre_nn (hre.trans hre_le) 2
    nlinarith [sq_nonneg (ε ^ 2)]

/-- **Exact `O(ε)` equivalence in `ε^2`-fidelity / `ℓ₂`-distance parameterization**
(Rosenthal ITCS 2021, Theorem 3.1; `main.tex:290-297`):
`(1)` preparing an `ε^2`-approximate nekomata (`|⟨ν | φ⟩|^2 ≥ 1 - ε^2`), `(2)` `O(ε)`-approximating
`Parity_n`, and `(3)` `O(ε)`-approximating `Fanout_n` are equivalent under constant-depth `QAC`
reductions with linear multiplicative constant. -/
theorem lemma_approx_nek_par_fan_sqrt_fidelity {B : Set (Σ k, Gate k)} (hStar : StarClosed B)
    (hQAC : qacGates ⊆ B) (n : ℕ) (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∀ {m : ℕ} {C : LayeredCircuit (n + m)}, C.IsOver B →
      IsApproxNekomata n m (ε ^ 2) (C.eval (ket fun _ => false)) →
      ∃ D : LayeredCircuit ((n + 1) + (n + m)),
        D.depth ≤ 4 * C.depth + 3 ∧ D.size = 4 * C.size + 2 * n + 1 ∧ D.IsOver B ∧
        ApproxImplements (parityGate n) D (6 * ε)) ∧
    (∀ {a : ℕ} {C : LayeredCircuit ((n + 1) + a)}, C.IsOver B →
      ApproxImplements (parityGate n) C ε →
      ∃ D : LayeredCircuit ((n + 1) + a),
        D.depth = C.depth ∧ D.size = C.size ∧ D.IsOver B ∧
        ApproxImplements (fanoutGate n) D ε) ∧
    (∀ {a : ℕ} {C : LayeredCircuit ((n + 1) + a)}, C.IsOver B →
      ApproxImplements (fanoutGate n) C ε →
      ∃ D : LayeredCircuit ((n + 1) + a),
        D.depth = C.depth ∧ D.size = C.size ∧ D.IsOver B ∧
        IsApproxNekomata (n + 1) a (ε ^ 2) (D.eval (ket fun _ => false))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m C hCB hNek
    obtain ⟨ν, hν, hfid⟩ := isApproxNekomata_iff.mp hNek
    obtain ⟨σ, ψ₀, ψ₁, hψ₀, hψ₁, hνeq⟩ := isNekomata_iff.mp hν
    obtain ⟨hd, hs, ho⟩ := nekomataToParityCircuit_resources hStar hQAC hCB σ
    have hε2_1 : ε ^ 2 ≤ 1 := by nlinarith
    have hap := approxImplements_nekomataToParityCircuit hn C (sq_nonneg ε) hε2_1
      hψ₀ hψ₁ hνeq hfid
    rw [Real.sqrt_sq hε0] at hap
    exact ⟨nekomataToParityCircuit C σ, hd, hs, ho, hap⟩
  · intro a C hCB hP
    obtain ⟨hd, hs, ho, hap⟩ := approxImplements_fanout_of_parity hP
    exact ⟨_, hd, hs, ho B hCB, hap⟩
  · intro a C hCB hF
    obtain ⟨hd, hs, ho, hNek⟩ := approxNekomata_of_approxFanout hε0 hF
    exact ⟨_, hd, hs, ho B hCB, hNek⟩

/-- **Repaired Lemma `approx-NEK-PAR-FAN` (`main.tex:290-297`, Rosenthal Thm 3.1)** in `ε`-fidelity
parameterization: `(1)` preparing an `ε`-approximate `n`-nekomata yields `Parity_n` with
operator-norm error `≤ 6 √ε`, `(2)` `ε`-approximate `Parity_n` yields `ε`-approximate `Fanout_n`,
and `(3)` `ε`-approximate `Fanout_n` yields an `ε^2`-approximate `(n + 1)`-nekomata. -/
theorem lemma_approx_nek_par_fan {B : Set (Σ k, Gate k)} (hStar : StarClosed B)
    (hQAC : qacGates ⊆ B) (n : ℕ) (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∀ {m : ℕ} {C : LayeredCircuit (n + m)}, C.IsOver B →
      IsApproxNekomata n m ε (C.eval (ket fun _ => false)) →
      ∃ D : LayeredCircuit ((n + 1) + (n + m)),
        D.depth ≤ 4 * C.depth + 3 ∧ D.size = 4 * C.size + 2 * n + 1 ∧ D.IsOver B ∧
        ApproxImplements (parityGate n) D (6 * Real.sqrt ε)) ∧
    (∀ {a : ℕ} {C : LayeredCircuit ((n + 1) + a)}, C.IsOver B →
      ApproxImplements (parityGate n) C ε →
      ∃ D : LayeredCircuit ((n + 1) + a),
        D.depth = C.depth ∧ D.size = C.size ∧ D.IsOver B ∧
        ApproxImplements (fanoutGate n) D ε) ∧
    (∀ {a : ℕ} {C : LayeredCircuit ((n + 1) + a)}, C.IsOver B →
      ApproxImplements (fanoutGate n) C ε →
      ∃ D : LayeredCircuit ((n + 1) + a),
        D.depth = C.depth ∧ D.size = C.size ∧ D.IsOver B ∧
        IsApproxNekomata (n + 1) a (ε ^ 2) (D.eval (ket fun _ => false))) := by
  obtain ⟨h1, _, _⟩ := lemma_approx_nek_par_fan_sqrt_fidelity hStar hQAC n hn
    (Real.sqrt_nonneg ε) (Real.sqrt_le_one.mpr hε1)
  obtain ⟨_, h2, h3⟩ := lemma_approx_nek_par_fan_sqrt_fidelity hStar hQAC n hn hε0 hε1
  exact ⟨fun hCB hNek => h1 hCB (by rwa [Real.sq_sqrt hε0]), h2, h3⟩

private theorem isNekomata_of_isApproxNekomata_zero {n m : ℕ} (hn : 0 < n)
    {φ : Qubits (n + m)} (hnorm : ‖φ‖ = 1) (hNek : IsApproxNekomata n m 0 φ) :
    IsNekomata n m φ := by
  obtain ⟨ν, hν, hfid⟩ := isApproxNekomata_iff.mp hNek
  obtain ⟨σ, ψ₀, ψ₁, hψ₀, hψ₁, hνeq⟩ := isNekomata_iff.mp hν
  have hnormν : ‖ν‖ = 1 := by
    rw [← (permuteQubits σ).norm_map ν, hνeq]; exact norm_mkNekomata hn hψ₀ hψ₁
  let α : ℂ := inner ℂ ν φ
  have hα_le : ‖α‖ ≤ 1 := by simpa [hnormν, hnorm] using norm_inner_le_norm (𝕜 := ℂ) ν φ
  have hα_norm : ‖α‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
    (le_antisymm (by nlinarith [norm_nonneg α]) (by simpa [α] using hfid))
  have hre : RCLike.re (inner ℂ φ (α • ν)) = ‖α‖ ^ 2 := by
    rw [inner_smul_right, show inner ℂ φ ν = starRingEnd ℂ α by simp [α, inner_conj_symm],
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hdiff : ‖φ - α • ν‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hnorm, hnormν, mul_one, hre]; nlinarith
  have hφ_eq : φ = α • ν := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  refine isNekomata_iff.mpr ⟨σ, α • ψ₀, α • ψ₁, by simp [norm_smul, hα_norm, hψ₀],
    by simp [norm_smul, hα_norm, hψ₁], ?_⟩
  rw [hφ_eq, map_smul, hνeq, mkNekomata_eq, mkNekomata_eq, smul_comm, smul_add]
  congr 2 <;> ext y <;> simp [tensorQubits_apply]

/-- **Proposition `EQUIV` (`main.tex:260-268, 278`, Proposition 13 / GHMP Prop 3.1)**:
exact `n`-nekomata preparation (in particular cat-state preparation), exact `Parity_n`, and exact
`Fanout_n` are equivalent under constant-depth `QAC` reductions over any adjoint-closed gate set
`B` containing `qacGates`. -/
theorem proposition_equiv {B : Set (Σ k, Gate k)} (hStar : StarClosed B)
    (hQAC : qacGates ⊆ B) (n : ℕ) (hn : 0 < n) :
    (∀ {m : ℕ} {C : LayeredCircuit (n + m)}, C.IsOver B →
      IsNekomata n m (C.eval (ket fun _ => false)) →
      ∃ D : LayeredCircuit ((n + 1) + (n + m)),
        D.depth ≤ 4 * C.depth + 3 ∧ D.size = 4 * C.size + 2 * n + 1 ∧ D.IsOver B ∧
        ExactImplements (parityGate n) D) ∧
    (∀ {a : ℕ} {C : LayeredCircuit ((n + 1) + a)}, C.IsOver B →
      ExactImplements (parityGate n) C →
      ∃ D : LayeredCircuit ((n + 1) + a),
        D.depth = C.depth ∧ D.size = C.size ∧ D.IsOver B ∧
        ExactImplements (fanoutGate n) D) ∧
    (∀ {a : ℕ} {C : LayeredCircuit ((n + 1) + a)}, C.IsOver B →
      ExactImplements (fanoutGate n) C →
      ∃ D : LayeredCircuit ((n + 1) + a),
        D.depth = C.depth ∧ D.size = C.size ∧ D.IsOver B ∧
        ExactImplements (parityGate n) D) ∧
    (∀ {a : ℕ} {C : LayeredCircuit ((n + 1) + a)}, C.IsOver B →
      ExactImplements (fanoutGate n) C →
      ∃ D : LayeredCircuit ((n + 1) + a),
        D.depth = C.depth ∧ D.size = C.size ∧ D.IsOver B ∧
        IsNekomata (n + 1) a (D.eval (ket fun _ => false))) := by
  refine ⟨fun hCB hNek => ?_, fun hCB hP => ?_, fun hCB hF => ?_, fun hCB hF => ?_⟩
  · obtain ⟨σ, ψ₀, ψ₁, hψ₀, hψ₁, hνeq⟩ := isNekomata_iff.mp hNek
    obtain ⟨hd, hs, ho⟩ := nekomataToParityCircuit_resources hStar hQAC hCB σ
    exact ⟨nekomataToParityCircuit _ σ, hd, hs, ho,
      exactImplements_nekomataToParityCircuit hn _ hψ₀ hψ₁ hνeq⟩
  · obtain ⟨hd, hs, ho, hF⟩ := exactImplements_fanout_of_parity hP
    exact ⟨_, hd, hs, ho B hCB, hF⟩
  · obtain ⟨hd, hs, ho, hP⟩ := exactImplements_parity_of_fanout hF
    exact ⟨_, hd, hs, ho B hCB, hP⟩
  · obtain ⟨hd, hs, ho, hNek⟩ := approxNekomata_of_approxFanout le_rfl (hF.toApprox le_rfl)
    rw [zero_pow two_ne_zero] at hNek
    exact ⟨_, hd, hs, ho B hCB, isNekomata_of_isApproxNekomata_zero (Nat.succ_pos n)
      (by rw [LayeredCircuit.norm_eval, norm_ket]) hNek⟩


/-- **Sharpness witness for Figure 2 (`main.tex:601-606`)**: for every `n ≥ 1` and every
`ε ∈ (0, 1)`, there exists a circuit `C` preparing `φ = √(1 - ε) |ν_+⟩ + √ε |ν_-⟩` satisfying
`IsApproxNekomata n 0 ε (C |0^n⟩)` whose Figure-2 parity circuit incurs operator-norm error at
least `4 √(ε (1 - ε)) = Θ(√ε)`, disproving the `2 ε` bound claimed at `main.tex:606`. -/
theorem nekomataToParity_sharpness_counterexample (n : ℕ) (hn : 0 < n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (C : LayeredCircuit (n + 0)) (ψ : Qubits (n + 1)),
      IsApproxNekomata n 0 ε (C.eval (ket fun _ => false)) ∧
      ‖ψ‖ = 1 ∧
      ‖(nekomataToParityCircuit C (Equiv.refl _)).eval (embedZero (a := n + 0) ψ) -
          embedZero (a := n + 0) (unitaryEquiv (parityGate n) ψ)‖ =
        4 * Real.sqrt (ε * (1 - ε)) := by
  let a : ℝ := (Real.sqrt (1 - ε) + Real.sqrt ε) / Real.sqrt 2
  let b : ℝ := (Real.sqrt (1 - ε) - Real.sqrt ε) / Real.sqrt 2
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    have h1 : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
    nlinarith
  -- Construct a unitary `U` on `Fin (n + 0) → Bool` sending `|0^n⟩` to `a |0^n⟩ + b |1^n⟩`
  let z0 : Fin (n + 0) → Bool := fun _ => false
  let z1 : Fin (n + 0) → Bool := fun _ => true
  have h01 : z0 ≠ z1 := fun h => by have := congrFun h ⟨0, hn⟩; simp [z0, z1] at this
  let Umat : Matrix (Fin (n + 0) → Bool) (Fin (n + 0) → Bool) ℂ :=
    Matrix.of fun y x =>
      if x = z0 then (if y = z0 then (a : ℂ) else if y = z1 then (b : ℂ) else 0)
      else if x = z1 then (if y = z0 then (b : ℂ) else if y = z1 then (-a : ℂ) else 0)
      else if y = x then 1 else 0
  have hUmem : Umat ∈ unitaryGroup (Fin (n + 0) → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y₁ y₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply]
    by_cases hy10 : y₁ = z0
    · subst hy10
      have hterm (x : Fin (n + 0) → Bool) :
          Umat z0 x * star (Umat y₂ x) =
          if x = z0 then (a : ℂ) * (if y₂ = z0 then (a : ℂ) else if y₂ = z1 then (b : ℂ) else 0)
          else if x = z1 then (b : ℂ) * (if y₂ = z0 then (b : ℂ) else if y₂ =
            z1 then (-a : ℂ) else 0)
          else 0 := by
        dsimp only [Umat, Matrix.of_apply]
        by_cases hx0 : x = z0
        · subst hx0; simp only [↓reduceIte]; split_ifs <;> simp
        · by_cases hx1 : x = z1
          · subst hx1; simp only [h01.symm, ↓reduceIte]; split_ifs <;> simp
          · simp [hx0, hx1, Ne.symm hx0]
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_eq_add z0 z1 h01]
      · simp only [↓reduceIte, h01.symm]
        by_cases hy20 : y₂ = z0
        · subst hy20; simp only [↓reduceIte]
          have : (a : ℂ) * (a : ℂ) + (b : ℂ) * (b : ℂ) = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, hab]; simp
        · by_cases hy21 : y₂ = z1
          · subst hy21
            rw [ite_eq_right h01, ite_eq_right h01.symm, ite_eq_left rfl, ite_eq_right h01.symm,
              ite_eq_left rfl]
            ring
          · simp [hy20, hy21, Ne.symm hy20]
      · intro x _ ⟨hx0, hx1⟩; simp [hx0, hx1]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hy11 : y₁ = z1
      · subst hy11
        have hterm (x : Fin (n + 0) → Bool) :
            Umat z1 x * star (Umat y₂ x) =
            if x = z0 then (b : ℂ) * (if y₂ = z0 then (a : ℂ) else if y₂ = z1 then (b : ℂ) else 0)
            else if x = z1 then (-a : ℂ) * (if y₂ = z0 then (b : ℂ) else if y₂ =
              z1 then (-a : ℂ) else 0)
            else 0 := by
          dsimp only [Umat, Matrix.of_apply]
          by_cases hx0 : x = z0
          · subst hx0; simp only [↓reduceIte, h01.symm]; split_ifs <;> simp
          · by_cases hx1 : x = z1
            · subst hx1; simp only [h01.symm, ↓reduceIte]; split_ifs <;> simp
            · simp [hx0, hx1, Ne.symm hx1]
        rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_eq_add z0 z1 h01]
        · simp only [↓reduceIte, h01.symm]
          by_cases hy20 : y₂ = z0
          · subst hy20; simp [h01.symm]; ring
          · by_cases hy21 : y₂ = z1
            · subst hy21; simp only [h01.symm, ↓reduceIte]
              have : (b : ℂ) * (b : ℂ) + -(a : ℂ) * -(a : ℂ) = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
                push_cast; ring
              rw [this, hab]; simp
            · simp [hy20, hy21, Ne.symm hy21]
        · intro x _ ⟨hx0, hx1⟩; simp [hx0, hx1]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single y₁]
        · simp only [Umat, Matrix.of_apply, hy10, hy11, ↓reduceIte, one_mul]
          by_cases hy12 : y₁ = y₂
          · subst hy12; simp
          · simp [hy12, Ne.symm hy12]
        · intro x _ hx; simp [Umat, Matrix.of_apply, hy10, hy11, Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
  let U : Gate (n + 0) := ⟨Umat, hUmem⟩
  let C : LayeredCircuit (n + 0) :=
    LayeredCircuit.singleGate ⟨n + 0, U, Function.Embedding.refl _⟩
  have hC0 : C.eval (ket fun _ => false) = (a : ℂ) • ket z0 + (b : ℂ) • ket z1 := by
    ext y
    dsimp only [C]
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply]
    dsimp only [Function.Embedding.refl_apply]
    rw [ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]
    change Umat y z0 = _
    simp only [Umat, Matrix.of_apply, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hy0 : y = z0
    · subst hy0; simp [h01]
    · by_cases hy1 : y = z1
      · subst hy1; simp [h01.symm]
      · simp [hy0, hy1]
  -- Pick `x₀` of Hamming weight `1` and `ψ = (|false, x₀⟩ - |true, x₀⟩) / √2`
  let x₀ : Fin n → Bool := fun i => decide (i.1 = 0)
  have hwx₀ : hammingWeight x₀ = 1 := by
    rw [hammingWeight_eq]
    have hfilt : (Finset.univ.filter fun i : Fin n => x₀ i = true) = {⟨0, hn⟩} := by
      ext i; simp [x₀, Fin.ext_iff]
    rw [hfilt, Finset.card_singleton]
  let ψ : Qubits (n + 1) :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (consBit false x₀) - ket (consBit true x₀))
  have hψ_norm : ‖ψ‖ = 1 := by
    have hne : consBit false x₀ ≠ consBit true x₀ := fun h => by
      have := congrFun h 0; simp at this
    have horth : inner ℂ (ket (consBit false x₀)) (ket (consBit true x₀)) = 0 := by
      simp [ket, EuclideanSpace.inner_single_left, hne]
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by norm_num), norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero,
        norm_ket, norm_ket]
      norm_num
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by simpa using hsq)
  refine ⟨C, ψ, ?_, hψ_norm, ?_⟩
  · -- Verify `IsApproxNekomata n 0 ε (C |0^n⟩)` with `ν = (|0^n⟩ + |1^n⟩) / √2`
    let ν := mkNekomata (n := n) (ket fun _ : Fin 0 => false) (ket fun _ : Fin 0 => false)
    refine isApproxNekomata_iff.mpr ⟨ν, isNekomata_iff.mpr ⟨Equiv.refl _, _, _, norm_ket _,
      norm_ket _, by ext x; rw [permuteQubits_apply]; rfl⟩, ?_⟩
    have hν_eq : ν = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket z0 + ket z1) := by
      ext y; dsimp only [ν]; rw [mkNekomata_eq]
      simp only [tensorQubits_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply]
      have h0 : (fun j : Fin 0 => y (Fin.natAdd n j)) = fun _ => false :=
        funext fun j => Fin.elim0 j
      have hcast (c : Bool) : ((fun i : Fin n => y (Fin.castAdd 0 i)) = fun _ => c) ↔
          y = fun _ => c := by
        constructor
        · intro h; funext i; exact congrFun h ⟨i.1, i.isLt⟩
        · intro h; funext i; exact congrFun h (Fin.castAdd 0 i)
      rw [h0, ite_eq_left rfl, mul_one, mul_one,
        if_congr (hcast false) rfl rfl, if_congr (hcast true) rfl rfl]
    rw [hν_eq, hC0]
    have h01' : inner ℂ (ket z0) (ket z1) = 0 := by
      simp [ket, EuclideanSpace.inner_single_left, h01]
    have h10' : inner ℂ (ket z1) (ket z0) = 0 := by
      simp [ket, EuclideanSpace.inner_single_left, h01.symm]
    have hinner : inner ℂ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket z0 + ket z1))
        ((a : ℂ) • ket z0 + (b : ℂ) • ket z1) = ((Real.sqrt (1 - ε) : ℝ) : ℂ) := by
      simp only [inner_smul_left, inner_add_left, inner_add_right, inner_smul_right, h01', h10',
        inner_self_eq_norm_sq_to_K, norm_ket, Complex.conj_ofReal]
      have hreal : (Real.sqrt 2)⁻¹ * (a + b) = Real.sqrt (1 - ε) := by
        dsimp only [a, b]
        have h2 : Real.sqrt 2 ≠ 0 := by positivity
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [h2]
        rw [hsq2]; ring
      rw [← hreal]
      push_cast
      ring
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
  · -- Compute exact error norm = `4 √(ε (1 - ε))`
    let N := (n + 1) + (n + 0)
    let ancEmb : Fin (n + 0) ↪ Fin N := nekAncEmb n 0
    have hC'_eq : (C.mapWires (Equiv.refl (Fin (n + 0))).toEmbedding).eval (ket fun _ => false) =
        (a : ℂ) • ket z0 + (b : ℂ) • ket z1 := by
      rw [← hC0]; ext y
      rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.eval_ket_apply,
        LayeredCircuit.matrix_mapWires]
      have hA : AgreeOff (Equiv.refl (Fin (n + 0))).toEmbedding y (fun _ => false) :=
        fun q hq => absurd (hq q) (by simp)
      rw [ite_eq_left hA]; rfl
    have hα : inner ℂ ((C.mapWires (Equiv.refl (Fin (n +
      0))).toEmbedding).eval (ket fun _ => false))
        (targetPhaseOp (m := 0) x₀
          ((C.mapWires (Equiv.refl (Fin (n + 0))).toEmbedding).eval (ket fun _ => false))) =
        ((2 * Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) := by
      rw [hC'_eq, map_add, map_smul, map_smul, targetPhaseOp_ket, targetPhaseOp_ket]
      have hp0 : (∏ i : Fin n, (if x₀ i && z0 (Fin.castAdd 0 i) then (-1 : ℂ) else 1)) = 1 := by
        simp [z0]
      have hp1 : (∏ i : Fin n, (if x₀ i && z1 (Fin.castAdd 0 i) then (-1 : ℂ) else 1)) = -1 := by
        have h1 : (∏ i : Fin n, (if x₀ i && z1 (Fin.castAdd 0 i) then (-1 : ℂ) else 1)) =
            ∏ i : Fin n, (if x₀ i then (-1 : ℂ) else 1) := by simp [z1]
        rw [h1, prod_neg_one_pow_hammingWeight, hwx₀]; simp
      rw [hp0, hp1, one_smul, neg_one_smul, smul_neg]
      have h01' : inner ℂ (ket z0) (ket z1) = 0 := by
        simp [ket, EuclideanSpace.inner_single_left, h01]
      have h10' : inner ℂ (ket z1) (ket z0) = 0 := by
        simp [ket, EuclideanSpace.inner_single_left, h01.symm]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_neg_right, h01', h10', inner_self_eq_norm_sq_to_K, norm_ket, Complex.conj_ofReal]
      have hreal : a * a - b * b = 2 * Real.sqrt (ε * (1 - ε)) := by
        dsimp only [a, b]
        rw [Real.sqrt_mul hε0.le]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [show Real.sqrt 2 ≠ 0 by positivity]
        nlinarith
      have hcast : (a : ℂ) * (a : ℂ) + -((b : ℂ) * (b : ℂ)) = ((a * a - b * b : ℝ) : ℂ) := by
        push_cast; ring
      simpa [hreal] using hcast
    let C' := C.mapWires (Equiv.refl (Fin (n + 0))).toEmbedding
    let v₀ := C'.dagger.eval (targetPhaseOp (m := 0) x₀ (C'.eval (ket fun _ => false)))
    have hnorm_v₀ : ‖v₀‖ = 1 := by
      dsimp only [v₀]; rw [C'.dagger.norm_eval, (targetPhaseOp (m := 0) x₀).norm_map,
        C'.norm_eval, norm_ket]
    have hzero_emb (c : Bool) :
        embedZero (a := n + 0) (ket (consBit c x₀)) =
          embedState ancEmb (inputPad (n + 1) (n + 0) (consBit c x₀)) (ket fun _ => false) := by
      rw [embedZero_ket, embedState_ket]; congr 1; funext q
      by_cases hq : q.1 < n + 1
      · exact (glue_of_not _ _ _ fun t h => by
          have hv := congrArg Fin.val h; rw [nekAncEmb_val] at hv; omega).symm
      · have hqA : q = ancEmb ⟨q.1 - (n + 1), by omega⟩ :=
          Fin.ext (by rw [nekAncEmb_val]; dsimp only; omega)
        conv_rhs => rw [hqA, glue_apply_emb]
        rw [inputPad_apply, dite_eq_right hq]
    have hdiff :
        (nekomataToParityCircuit C (Equiv.refl _)).eval (embedZero (a := n + 0) ψ) -
            embedZero (a := n + 0) (unitaryEquiv (parityGate n) ψ) =
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 * ((2 * Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ)) •
            (embedState ancEmb (inputPad (n + 1) (n + 0) (consBit false x₀)) v₀ -
              embedState ancEmb (inputPad (n + 1) (n + 0) (consBit true x₀)) v₀) := by
      dsimp only [ψ]
      rw [map_smul, embedZero_smul, embedZero_smul, map_smul, map_sub, embedZero_eq_embedState,
        embedZero_eq_embedState, map_sub, map_sub, map_sub,
        ← embedZero_eq_embedState, ← embedZero_eq_embedState,
        ← embedZero_eq_embedState, ← embedZero_eq_embedState,
        eval_nekomataToParityCircuit_ket, eval_nekomataToParityCircuit_ket,
        eval_parityGate_ket, eval_parityGate_ket, hwx₀, hzero_emb, hzero_emb]
      simp only [show (1 : ℕ) % 2 = 1 by decide, decide_true, Bool.false_xor, Bool.true_xor,
        Bool.not_false, Bool.not_true, map_sub, map_smul]
      rw [hα]
      set fV := embedState ancEmb (inputPad (n + 1) (n + 0) (consBit false x₀)) v₀
      set tV := embedState ancEmb (inputPad (n + 1) (n + 0) (consBit true x₀)) v₀
      set fZ := embedState ancEmb (inputPad (n + 1) (n + 0) (consBit false x₀)) (ket fun _ => false)
      set tZ := embedState ancEmb (inputPad (n + 1) (n + 0) (consBit true x₀)) (ket fun _ => false)
      set r2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      set α : ℂ := ((2 * Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ)
      change r2 • ((α • fV + (tZ - α • tV)) - (α • tV + (fZ - α • fV))) - r2 • (tZ - fZ) =
        (r2 * 2 * α) • (fV - tV)
      module
    have horth : inner ℂ (embedState ancEmb (inputPad (n + 1) (n + 0) (consBit false x₀)) v₀)
        (embedState ancEmb (inputPad (n + 1) (n + 0) (consBit true x₀)) v₀) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [Pi.star_apply, embedState_apply]
      by_cases h1 : AgreeOff ancEmb y (inputPad (n + 1) (n + 0) (consBit false x₀))
      · by_cases h2 : AgreeOff ancEmb y (inputPad (n + 1) (n + 0) (consBit true x₀))
        · exfalso
          have hnot : ∀ t, ancEmb t ≠ ⟨0, by omega⟩ := fun t h => by
            have hv := congrArg Fin.val h; rw [nekAncEmb_val] at hv; dsimp only at hv; omega
          have heq := (h1 ⟨0, by omega⟩ hnot).symm.trans (h2 ⟨0, by omega⟩ hnot)
          simp [inputPad_apply, consBit_zero] at heq
        · rw [ite_eq_right h2, zero_mul]
      · rw [ite_eq_right h1, star_zero, mul_zero]
    have hnorm_pair : ‖embedState ancEmb (inputPad (n + 1) (n + 0) (consBit false x₀)) v₀ -
        embedState ancEmb (inputPad (n + 1) (n + 0) (consBit true x₀)) v₀‖ = Real.sqrt 2 := by
      have hsq : ‖embedState ancEmb (inputPad (n + 1) (n + 0) (consBit false x₀)) v₀ -
          embedState ancEmb (inputPad (n + 1) (n + 0) (consBit true x₀)) v₀‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero,
          (embedState ancEmb _).norm_map, (embedState ancEmb _).norm_map, hnorm_v₀]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hdiff, norm_smul, hnorm_pair, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have h2pos : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2pos]
    ring

end Papers.arxiv_2411_04953
