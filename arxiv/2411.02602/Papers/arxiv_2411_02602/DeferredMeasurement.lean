module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02602.Defs
public import Papers.arxiv_2411_02602.AvgAcceptAndHardness
public import CslibFrontier.Computability.Circuit.Quantum.Code

import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Deferred-Measurement Lemmas for Layered Quantum-Classical Circuits

This module provides the deferred-measurement decomposition lemmas used in the reverse direction
`BPP^A ⊆ BQP` of Theorem 1 of Rhodes, Slezak, Chowdhury, and Subaşı (`arXiv:2411.02602`, Section 2,
`main.tex:202-204`, `304-334`):

1. `measureProb_prefix_preserved`: any quantum circuit whose gates all have target `≥ P` preserves
   the `0 .. P - 1` computational basis prefix, so measurement probabilities split orthogonally with
   zero cross-terms.
2. `measureProb_eval_eq_of_agree_on_wires`: if a circuit and measurement event depend only on a
   wire set `S`, then flipping initial qubits outside `S` preserves acceptance probability.
3. `measureProb_hadamard_step`: applying `H` to a fresh zero qubit `P` followed by a suffix with
   targets `≥ P + 1` averages acceptance probability equally over `false` and `true`.
4. `measureProb_quantum_block_step`: copying `m` input qubits into a fresh `W`-qubit block, running
   a shifted well-formed quantum circuit `G`, and passing only its output qubit to a suffix with
   targets `≥ off + W` splits acceptance probability as
   `p · Pr[out = true] + (1 - p) · Pr[out = false]`.
5. `measureProb_swapCodes_accepting`: appending `swapCodes ans` transfers the acceptance predicate
   from qubit `ans` to qubit `0`.

## Main definitions

* `Papers.arxiv_2411_02602.extendPrefix`

## Main results

* `Papers.arxiv_2411_02602.measureProb_prefix_preserved`
* `Papers.arxiv_2411_02602.measureProb_eval_eq_of_agree_on_wires`
* `Papers.arxiv_2411_02602.measureProb_hadamard_step`
* `Papers.arxiv_2411_02602.measureProb_quantum_block_step`
* `Papers.arxiv_2411_02602.measureProb_swapCodes_accepting`
* `Papers.arxiv_2411_02602.measureProb_classical_step`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum GateCode Finset

section DeferredMeasurement

/-- Extend a `P`-qubit basis assignment `w` to `N` qubits by padding zeros on `i ≥ P`. -/
@[expose] def extendPrefix {N : ℕ} (P : ℕ) (w : Fin P → Bool) : Fin N → Bool :=
  fun i => if h : (i : ℕ) < P then w ⟨i.1, h⟩ else false

/-- Single Hadamard gate action on any computational basis vector `ket y`. -/
private theorem eval_hadamard_code_ket {N tgt : ℕ} (htgt : tgt < N) (y : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N [(true, tgt, [])]) (ket y) =
      (1 / Real.sqrt 2 : ℂ) • ((if y ⟨tgt, htgt⟩ then (-1 : ℂ) else 1) • ket y +
        ket (Function.update y ⟨tgt, htgt⟩ (!y ⟨tgt, htgt⟩))) := by
  let pg : PlacedGate N :=
    ⟨1, Gate.hadamard, ⟨![⟨tgt, htgt⟩], fun i j _ => Subsingleton.elim i j⟩⟩
  have hto : GateCode.toPlacedGate? N (true, tgt, []) = some pg := by
    simp [pg, GateCode.toPlacedGate?, htgt]
  have hcode : Circuit.ofCodes N [(true, tgt, [])] = [pg] := by
    simp [Circuit.ofCodes, hto]
  rw [hcode, Circuit.eval_cons, Circuit.eval_nil]
  rw [GateCode.eval_toPlacedGate_hadamard_ket hto htgt y, Fintype.sum_bool]
  cases hy : y ⟨tgt, htgt⟩
  · have hupd : Function.update y ⟨tgt, htgt⟩ false = y := by
      rw [← hy, Function.update_eq_self]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul, hupd,
      one_smul, smul_add, add_comm, one_div, Complex.ofReal_inv]
  · have hupd : Function.update y ⟨tgt, htgt⟩ true = y := by
      rw [← hy, Function.update_eq_self]
    simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, hupd,
      one_mul, neg_one_mul, one_smul, smul_add, smul_neg, neg_smul, one_div,
      Complex.ofReal_inv, add_comm]

/-- Any single gate whose target is `≥ P` preserves all basis amplitudes' `0 .. P - 1` prefix. -/
theorem eval_gate_support_prefix {N P : ℕ} (g : GateCode) (hg : P ≤ g.2.1)
    (y y' : Fin N → Bool)
    (hne : (Circuit.eval (Circuit.ofCodes N [g]) (ket y)).ofLp y' ≠ 0) :
    ∀ i : Fin N, (i : ℕ) < P → y' i = y i := by
  rcases g with ⟨isH, tgt, ctrls⟩
  dsimp only at hg
  intro i hi
  by_cases hvalid : GateCode.WellFormed N (isH, tgt, ctrls)
  · cases isH with
    | false =>
      have hcl : IsClassical N [(false, tgt, ctrls)] := fun g' hg' => by
        simp only [List.mem_singleton] at hg'; subst hg'; exact ⟨rfl, hvalid⟩
      rw [Circuit.eval_ofCodes_ket hcl] at hne
      have hy : y' = classicalRun [(false, tgt, ctrls)] y := by
        by_contra hne'
        apply hne
        rw [ket_apply]
        exact ite_eq_right hne'
      subst hy
      rw [← readBit_fin (classicalRun [(false, tgt, ctrls)] y) i, ← readBit_fin y i]
      exact readBit_classicalRun_of_forall_ne (fun g' hg' => by
        simp only [List.mem_singleton] at hg'; subst hg'; simp only [GateCode.target_mk]; omega) y
    | true =>
      obtain ⟨htgtN, hct⟩ := hvalid
      subst hct
      rw [eval_hadamard_code_ket htgtN y] at hne
      by_cases h1 : y' = y
      · rw [h1]
      · by_cases h2 : y' = Function.update y ⟨tgt, htgtN⟩ (!y ⟨tgt, htgtN⟩)
        · rw [h2, Function.update_of_ne (by
            intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega)]
        · exfalso
          apply hne
          simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
            ite_eq_right h1, ite_eq_right h2, smul_zero, add_zero]
  · have hnone : GateCode.toPlacedGate? N (isH, tgt, ctrls) = none := by
      have hns := mt GateCode.isSome_toPlacedGate?_iff.mp hvalid
      cases h : GateCode.toPlacedGate? N (isH, tgt, ctrls) with
      | none => rfl
      | some _ => simp [h] at hns
    have hid : Circuit.ofCodes N [(isH, tgt, ctrls)] = [] := by
      simp [Circuit.ofCodes, hnone]
    rw [hid, Circuit.eval_nil] at hne
    have hy : y' = y := by
      by_contra hne'; apply hne; rw [ket_apply]; exact ite_eq_right hne'
    rw [hy]

/-- By induction on the gate list, if every gate in `G` has target `≥ P`, then `Circuit.eval`
preserves the `0 .. P - 1` prefix of every computational basis vector. -/
theorem eval_ofCodes_support_prefix {N P : ℕ} (G : List GateCode) (hG : ∀ g ∈ G, P ≤ g.2.1)
    (y y' : Fin N → Bool)
    (hne : (Circuit.eval (Circuit.ofCodes N G) (ket y)).ofLp y' ≠ 0) :
    ∀ i : Fin N, (i : ℕ) < P → y' i = y i := by
  induction G generalizing y with
  | nil =>
    rw [Circuit.ofCodes_nil, Circuit.eval_nil] at hne
    have hy : y' = y := by
      by_contra hne'; apply hne; rw [ket_apply]; exact ite_eq_right hne'
    intro i _; rw [hy]
  | cons g gs ih =>
    have hsplit : Circuit.ofCodes N (g :: gs) = Circuit.ofCodes N [g] ++ Circuit.ofCodes N gs :=
      Circuit.ofCodes_append [g] gs
    rw [hsplit, Circuit.eval_append] at hne
    set φ := Circuit.eval (Circuit.ofCodes N [g]) (ket y)
    have hsum : (Circuit.eval (Circuit.ofCodes N gs) φ).ofLp y' =
        ∑ z : Fin N → Bool, φ.ofLp z * (Circuit.eval (Circuit.ofCodes N gs) (ket z)).ofLp y' := by
      conv_lhs => rw [← sum_smul_ket φ, map_sum]
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hsum] at hne
    have hex : ∃ z : Fin N → Bool,
        φ.ofLp z * (Circuit.eval (Circuit.ofCodes N gs) (ket z)).ofLp y' ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.sum_eq_zero fun z _ => hall z)
    obtain ⟨z, hz⟩ := hex
    have h1 := eval_gate_support_prefix g (hG g (by simp)) y z (left_ne_zero_of_mul hz)
    have h2 := ih (fun g' hg' => hG g' (by simp [hg'])) z (right_ne_zero_of_mul hz)
    intro i hi
    exact (h2 i hi).trans (h1 i hi)

/-- **Pythagorean deferred-measurement lemma**: if every gate in `G` has target `≥ P`, then for
any superposition over basis states on `0 .. P - 1` (padded with `0`s on `≥ P`), the measurement
probability of any subset `Acc` splits orthogonally with zero cross-terms. -/
theorem measureProb_prefix_preserved {N P : ℕ} (hPN : P ≤ N) (G : List GateCode)
    (hG : ∀ g ∈ G, P ≤ g.2.1) (c : (Fin P → Bool) → ℂ) (Acc : Finset (Fin N → Bool)) :
    measureProb (Circuit.eval (Circuit.ofCodes N G)
        (∑ w : Fin P → Bool, c w • ket (extendPrefix P w))) Acc =
      ∑ w : Fin P → Bool, ‖c w‖ ^ 2 *
        measureProb (Circuit.eval (Circuit.ofCodes N G) (ket (extendPrefix P w))) Acc := by
  rw [← norm_restrictOutcomes_sq, map_sum, map_sum]
  set v : (Fin P → Bool) → EuclideanSpace ℂ Acc := fun w =>
    restrictOutcomes Acc (Circuit.eval (Circuit.ofCodes N G) (ket (extendPrefix P w)))
  have horth : ∀ w₁ w₂ : Fin P → Bool, w₁ ≠ w₂ → inner ℂ (v w₁) (v w₂) = 0 := by
    intro w₁ w₂ hne
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : (v w₁).ofLp y = 0
    · simp [h1]
    · by_cases h2 : (v w₂).ofLp y = 0
      · simp [h2]
      · exfalso
        have h1' : (Circuit.eval (Circuit.ofCodes N G) (ket (extendPrefix P w₁))).ofLp y.1 ≠ 0 := h1
        have h2' : (Circuit.eval (Circuit.ofCodes N G) (ket (extendPrefix P w₂))).ofLp y.1 ≠ 0 := h2
        have hp1 := eval_ofCodes_support_prefix G hG (extendPrefix P w₁) y.1 h1'
        have hp2 := eval_ofCodes_support_prefix G hG (extendPrefix P w₂) y.1 h2'
        apply hne
        funext j
        have hEq := (hp1 ⟨j.1, by omega⟩ j.2).symm.trans (hp2 ⟨j.1, by omega⟩ j.2)
        simpa [extendPrefix, j.2] using hEq
  have hnorm_sum : ‖∑ w : Fin P → Bool, c w • v w‖ ^ 2 =
      ∑ w : Fin P → Bool, ‖c w • v w‖ ^ 2 := by
    have hre : ((‖∑ w : Fin P → Bool, c w • v w‖ ^ 2 : ℝ) : ℂ) =
        ((∑ w : Fin P → Bool, ‖c w • v w‖ ^ 2 : ℝ) : ℂ) := by
      have hl : ((‖∑ w : Fin P → Bool, c w • v w‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (∑ w : Fin P → Bool, c w • v w) (∑ w : Fin P → Bool, c w • v w) := by
        simp
      rw [hl, sum_inner]
      push_cast
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [inner_sum, Finset.sum_eq_single w₁]
      · simp
      · intro w₂ _ hne
        rw [inner_smul_left, inner_smul_right, horth w₁ w₂ hne.symm, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ w₁) h
    exact Complex.ofReal_injective hre
  have hsimp : ∑ w : Fin P → Bool, restrictOutcomes Acc
      (Circuit.eval (Circuit.ofCodes N G) (c w • ket (extendPrefix P w))) =
      ∑ w : Fin P → Bool, c w • v w := by
    refine Finset.sum_congr rfl fun w _ => by rw [map_smul, map_smul]
  rw [hsimp, hnorm_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [norm_smul, mul_pow, norm_restrictOutcomes_sq]

/-- Bitwise XOR permutation with `mask : Fin N → Bool` as a unitary equivalence on `Qubits N`. -/
private noncomputable def xorMaskEquiv {N : ℕ} (mask : Fin N → Bool) :
    Qubits N ≃ₗᵢ[ℂ] Qubits N where
  toLinearEquiv :=
    { toFun := fun ψ => WithLp.toLp 2 fun y => ψ.ofLp (fun i => y i ^^ mask i)
      invFun := fun ψ => WithLp.toLp 2 fun y => ψ.ofLp (fun i => y i ^^ mask i)
      map_add' := fun _ _ => by ext y; rfl
      map_smul' := fun _ _ => by ext y; rfl
      left_inv := fun ψ => by ext y; simp
      right_inv := fun ψ => by ext y; simp }
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Fintype.sum_equiv
      { toFun := fun y i => y i ^^ mask i
        invFun := fun y i => y i ^^ mask i
        left_inv := fun y => by funext i; simp
        right_inv := fun y => by funext i; simp }
      _ _ fun y => rfl

private theorem xorMaskEquiv_ket {N : ℕ} (mask y : Fin N → Bool) :
    xorMaskEquiv mask (ket y) = ket (fun i => y i ^^ mask i) := by
  ext z
  change (ket y).ofLp (fun i => z i ^^ mask i) = (ket (fun i => y i ^^ mask i)).ofLp z
  simp only [ket_apply]
  have hiff : (fun i => z i ^^ mask i) = y ↔ z = (fun i => y i ^^ mask i) := by
    constructor
    · intro h; funext i; have := congrFun h i
      cases h1 : z i <;> cases h2 : mask i <;> cases h3 : y i <;> simp_all
    · intro h; subst h; funext i; dsimp only
      cases y i <;> cases mask i <;> rfl
  simp [hiff]

private theorem xorMaskEquiv_comm_gate {N : ℕ} (mask : Fin N → Bool) (g : GateCode)
    (hmask_t : ∀ h : g.2.1 < N, mask ⟨g.2.1, h⟩ = false)
    (hmask_c : ∀ u ∈ g.2.2, ∀ h : u < N, mask ⟨u, h⟩ = false) (ψ : Qubits N) :
    Circuit.eval (Circuit.ofCodes N [g]) (xorMaskEquiv mask ψ) =
      xorMaskEquiv mask (Circuit.eval (Circuit.ofCodes N [g]) ψ) := by
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [xorMaskEquiv_ket]
  rcases g with ⟨isH, tgt, ctrls⟩
  dsimp only at hmask_t hmask_c
  by_cases hvalid : GateCode.WellFormed N (isH, tgt, ctrls)
  · cases isH with
    | false =>
      have hcl : IsClassical N [(false, tgt, ctrls)] := fun g' hg' => by
        simp only [List.mem_singleton] at hg'; subst hg'; exact ⟨rfl, hvalid⟩
      rw [Circuit.eval_ofCodes_ket hcl, Circuit.eval_ofCodes_ket hcl, xorMaskEquiv_ket]
      congr 1
      refine funext_readBit fun c => ?_
      by_cases hcN : c < N
      · rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep,
          readBit_of_lt (fun i => classicalRun [(false, tgt, ctrls)] y i ^^ mask i) hcN,
          ← readBit_fin (classicalRun [(false, tgt, ctrls)] y) ⟨c, hcN⟩,
          classicalRun_cons, classicalRun_nil, readBit_classicalStep]
        simp only [GateCode.target_mk, GateCode.controls_mk]
        have hall : ctrls.all (readBit fun i => y i ^^ mask i) = ctrls.all (readBit y) := by
          have hall_gen : ∀ (cs : List ℕ), (∀ u ∈ cs, ∀ h : u < N, mask ⟨u, h⟩ = false) →
              (∀ u ∈ cs, u < N) → cs.all (readBit fun i => y i ^^ mask i) = cs.all (readBit y) := by
            intro cs hmc hlt
            induction cs with
            | nil => rfl
            | cons u us ih =>
              simp only [List.all_cons]
              have huN : u < N := hlt u (by simp)
              rw [readBit_of_lt _ huN, readBit_of_lt _ huN, hmc u (by simp) huN, Bool.xor_false,
                ih (fun v hv => hmc v (by simp [hv])) (fun v hv => hlt v (by simp [hv]))]
          exact hall_gen ctrls hmask_c (fun u hu => hvalid.2.2 u (by simp [hu]))
        rw [hall]
        by_cases hct : c = tgt
        · subst hct
          rw [readBit_of_lt _ hcN, readBit_of_lt _ hcN, hmask_t hcN, Bool.xor_false,
            Bool.xor_false]
        · simp [hct, readBit_of_lt _ hcN]
      · rw [readBit_of_le _ (not_lt.mp hcN), readBit_of_le _ (not_lt.mp hcN)]
    | true =>
      obtain ⟨htgtN, hct⟩ := hvalid
      subst hct
      have hmt : mask ⟨tgt, htgtN⟩ = false := hmask_t htgtN
      rw [eval_hadamard_code_ket htgtN, eval_hadamard_code_ket htgtN,
        map_smul, map_add, map_smul, xorMaskEquiv_ket, xorMaskEquiv_ket, hmt, Bool.xor_false]
      congr 2; congr 1
      funext i
      by_cases hi : i = ⟨tgt, htgtN⟩
      · subst hi; simp [hmt]
      · simp [hi]
  · have hnone : GateCode.toPlacedGate? N (isH, tgt, ctrls) = none := by
      have hns := mt GateCode.isSome_toPlacedGate?_iff.mp hvalid
      cases h : GateCode.toPlacedGate? N (isH, tgt, ctrls) with
      | none => rfl
      | some _ => simp [h] at hns
    have hid : Circuit.ofCodes N [(isH, tgt, ctrls)] = [] := by
      simp [Circuit.ofCodes, hnone]
    rw [hid, Circuit.eval_nil, Circuit.eval_nil, xorMaskEquiv_ket]

/-- **Irrelevant-wire invariance**: if every gate in `G` uses only wires in `S`, and `Acc` depends
only on wires in `S`, then `measureProb (eval G |x⟩) Acc` depends only on `x` restricted to `S`. -/
theorem measureProb_eval_eq_of_agree_on_wires {N : ℕ} (S : Set ℕ) (G : List GateCode)
    (hG : ∀ g ∈ G, g.2.1 ∈ S ∧ ∀ u ∈ g.2.2, u ∈ S)
    (Acc : Finset (Fin N → Bool))
    (hAcc : ∀ y₁ y₂ : Fin N → Bool, (∀ i : Fin N, (i : ℕ) ∈ S → y₁ i = y₂ i) →
      (y₁ ∈ Acc ↔ y₂ ∈ Acc))
    {x₁ x₂ : Fin N → Bool} (hx : ∀ i : Fin N, (i : ℕ) ∈ S → x₁ i = x₂ i) :
    measureProb (Circuit.eval (Circuit.ofCodes N G) (ket x₁)) Acc =
      measureProb (Circuit.eval (Circuit.ofCodes N G) (ket x₂)) Acc := by
  let mask : Fin N → Bool := fun i => x₁ i ^^ x₂ i
  have hmaskS : ∀ i : Fin N, (i : ℕ) ∈ S → mask i = false := fun i hi => by
    simp [mask, hx i hi]
  have hx2 : x₂ = fun i => x₁ i ^^ mask i := by
    funext i; dsimp only [mask]; cases x₁ i <;> cases x₂ i <;> rfl
  have hcomm : ∀ (gs : List GateCode), (∀ g ∈ gs, g.2.1 ∈ S ∧ ∀ u ∈ g.2.2, u ∈ S) →
      ∀ ψ : Qubits N,
        Circuit.eval (Circuit.ofCodes N gs) (xorMaskEquiv mask ψ) =
          xorMaskEquiv mask (Circuit.eval (Circuit.ofCodes N gs) ψ) := by
    intro gs hgs
    induction gs with
    | nil => intro ψ; simp [Circuit.ofCodes_nil, Circuit.eval_nil]
    | cons g gs ih =>
      intro ψ
      have hsplit : Circuit.ofCodes N (g :: gs) =
          Circuit.ofCodes N [g] ++ Circuit.ofCodes N gs := Circuit.ofCodes_append [g] gs
      rw [hsplit, Circuit.eval_append, Circuit.eval_append,
        xorMaskEquiv_comm_gate mask g (fun h => hmaskS ⟨g.2.1, h⟩ (hgs g (by simp)).1)
          (fun u hu h => hmaskS ⟨u, h⟩ ((hgs g (by simp)).2 u hu)),
        ih (fun g' hg' => hgs g' (by simp [hg']))]
  rw [hx2, ← xorMaskEquiv_ket mask x₁, hcomm G hG]
  set φ := Circuit.eval (Circuit.ofCodes N G) (ket x₁)
  change ∑ y ∈ Acc, ‖φ.ofLp y‖ ^ 2 = ∑ y ∈ Acc, ‖(xorMaskEquiv mask φ).ofLp y‖ ^ 2
  refine Finset.sum_bij (fun y _ => fun i => y i ^^ mask i)
    (fun y hy => (hAcc y _ fun i hi => by simp [hmaskS i hi]).mp hy)
    (fun y₁ _ y₂ _ heq => by
      funext i; have := congrFun heq i
      cases h1 : y₁ i <;> cases h2 : y₂ i <;> cases h3 : mask i <;> simp_all)
    (fun y hy => ⟨fun i => y i ^^ mask i,
      (hAcc y _ fun i hi => by simp [hmaskS i hi]).mp hy,
      by funext i; dsimp only; cases y i <;> cases mask i <;> rfl⟩)
    (fun y _ => by
      change ‖φ.ofLp y‖ ^ 2 = ‖φ.ofLp (fun i => (y i ^^ mask i) ^^ mask i)‖ ^ 2
      have hinv : (fun i => (y i ^^ mask i) ^^ mask i) = y := by
        funext i; cases y i <;> cases mask i <;> rfl
      rw [hinv])

/-- **Fresh Hadamard coin step**: applying `H` to a fresh zero qubit `P` followed by `Rest` (all
targets `≥ P + 1`) averages the acceptance probability over `x_P = false` and `x_P = true`. -/
theorem measureProb_hadamard_step {N P : ℕ} (hPN : P < N) (Rest : List GateCode)
    (hRest : ∀ g ∈ Rest, P + 1 ≤ g.2.1) (Acc : Finset (Fin N → Bool))
    (x : Fin N → Bool) (hx : ∀ i : Fin N, P ≤ (i : ℕ) → x i = false) :
    measureProb (Circuit.eval (Circuit.ofCodes N ((true, P, []) :: Rest)) (ket x)) Acc =
      (1 / 2 : ℝ) * measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket x)) Acc +
      (1 / 2 : ℝ) * measureProb (Circuit.eval (Circuit.ofCodes N Rest)
        (ket (Function.update x ⟨P, hPN⟩ true))) Acc := by
  have hsplit : Circuit.ofCodes N ((true, P, []) :: Rest) =
      Circuit.ofCodes N [(true, P, [])] ++ Circuit.ofCodes N Rest :=
    Circuit.ofCodes_append [(true, P, [])] Rest
  rw [hsplit, Circuit.eval_append]
  have hxP : x ⟨P, hPN⟩ = false := hx ⟨P, hPN⟩ le_rfl
  have hH : Circuit.eval (Circuit.ofCodes N [(true, P, [])]) (ket x) =
      (1 / Real.sqrt 2 : ℂ) • ket x +
        (1 / Real.sqrt 2 : ℂ) • ket (Function.update x ⟨P, hPN⟩ true) := by
    rw [eval_hadamard_code_ket hPN x, hxP]
    simp [smul_add]
  let w0 : Fin (P + 1) → Bool := fun i => x ⟨i.1, by omega⟩
  let w1 : Fin (P + 1) → Bool := fun i => Function.update x ⟨P, hPN⟩ true ⟨i.1, by omega⟩
  have hwne : w0 ≠ w1 := by
    intro heq
    have := congrFun heq ⟨P, by omega⟩
    simp [w0, w1, hxP] at this
  have hext0 : extendPrefix (P + 1) w0 = x := by
    funext i
    by_cases hi : (i : ℕ) < P + 1
    · simp [extendPrefix, hi, w0]
    · simp [extendPrefix, hi, hx i (by omega)]
  have hext1 : extendPrefix (P + 1) w1 = Function.update x ⟨P, hPN⟩ true := by
    funext i
    by_cases hi : (i : ℕ) < P + 1
    · simp [extendPrefix, hi, w1]
    · simp only [extendPrefix, hi, ↓reduceDIte]
      have hne : i ≠ ⟨P, hPN⟩ := by intro h; subst h; dsimp only at hi; omega
      rw [Function.update_of_ne hne, hx i (by omega)]
  let c : (Fin (P + 1) → Bool) → ℂ := fun w =>
    if w = w0 ∨ w = w1 then (1 / Real.sqrt 2 : ℂ) else 0
  have hsum_eq : Circuit.eval (Circuit.ofCodes N [(true, P, [])]) (ket x) =
      ∑ w : Fin (P + 1) → Bool, c w • ket (extendPrefix (P + 1) w) := by
    rw [hH]
    symm
    calc ∑ w : Fin (P + 1) → Bool, c w • ket (extendPrefix (P + 1) w)
        = ∑ w ∈ ({w0, w1} : Finset (Fin (P + 1) → Bool)),
            c w • ket (extendPrefix (P + 1) w) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          simp [c, hw.1, hw.2]
      _ = c w0 • ket (extendPrefix (P + 1) w0) +
          c w1 • ket (extendPrefix (P + 1) w1) := by
          rw [Finset.sum_pair hwne]
      _ = _ := by simp [c, hext0, hext1]
  rw [hsum_eq, measureProb_prefix_preserved (by omega) Rest hRest c Acc]
  have hnorm_half : ‖(1 / Real.sqrt 2 : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num), one_div]
  calc ∑ w : Fin (P + 1) → Bool, ‖c w‖ ^ 2 *
        measureProb (Circuit.eval (Circuit.ofCodes N Rest)
          (ket (extendPrefix (P + 1) w))) Acc
      = ∑ w ∈ ({w0, w1} : Finset (Fin (P + 1) → Bool)), ‖c w‖ ^ 2 *
          measureProb (Circuit.eval (Circuit.ofCodes N Rest)
            (ket (extendPrefix (P + 1) w))) Acc := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [c, hw.1, hw.2]
    _ = _ := by
        rw [Finset.sum_pair hwne]
        simp only [c, true_or, or_true, ↓reduceIte, hext0, hext1, hnorm_half]

/-- **Fresh quantum oracle sampling block step**: copies `m` input bits from `[src, src + m)` into
fresh zero block `[off, off + W)`, runs shifted well-formed quantum circuit `G` on `[off, off + W)`,
and then runs `Rest` whose targets are all `≥ off + W` and which ignores internal block wires
`off + 1 .. off + W - 1`. The acceptance probability splits as
`p · Pr[Rest | out = true] + (1 - p) · Pr[Rest | out = false]`, where `p = acceptProb W G x_in`. -/
theorem measureProb_quantum_block_step {N src m off W : ℕ}
    (hsrc : src + m ≤ off) (hmW : m ≤ W) (hW0 : 0 < W) (hoffW : off + W ≤ N)
    (G : List GateCode) (hG : ∀ g ∈ G, GateCode.WellFormed W g)
    (Rest : List GateCode)
    (hRest_tgt : ∀ g ∈ Rest, off + W ≤ g.2.1)
    (hRest_ign : ∀ g ∈ Rest, ∀ u, off + 1 ≤ u → u < off + W → g.2.1 ≠ u ∧ u ∉ g.2.2)
    (Acc : Finset (Fin N → Bool))
    (hAcc_ign : ∀ y₁ y₂ : Fin N → Bool,
      (∀ i : Fin N, ¬ (off + 1 ≤ (i : ℕ) ∧ (i : ℕ) < off + W) → y₁ i = y₂ i) →
      (y₁ ∈ Acc ↔ y₂ ∈ Acc))
    (x : Fin N → Bool) (hx : ∀ i : Fin N, off ≤ (i : ℕ) → x i = false) :
    let copyM : List GateCode := (List.range m).map fun j => (false, off + j, [src + j])
    let xIn : List Bool := List.ofFn fun j : Fin m => x ⟨src + j.1, by omega⟩
    let p := acceptProb W G xIn
    measureProb (Circuit.eval (Circuit.ofCodes N
        (copyM ++ G.map (GateCode.shift off) ++ Rest)) (ket x)) Acc =
      p * measureProb (Circuit.eval (Circuit.ofCodes N Rest)
            (ket (Function.update x ⟨off, by omega⟩ true))) Acc +
      (1 - p) * measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket x)) Acc := by
  dsimp only
  set copyM : List GateCode := (List.range m).map fun j => (false, off + j, [src + j])
  set xIn : List Bool := List.ofFn fun j : Fin m => x ⟨src + j.1, by omega⟩
  set p := acceptProb W G xIn
  have hcl_copy : IsClassical N copyM := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj := List.mem_range.mp hj
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
  have hcopy_eq : classicalRun copyM x =
      glue (blockEmb off hoffW) (inputState W xIn) x := by
    have hnodup : (copyM.map fun g => g.2.1).Nodup := by
      simp only [copyM, List.map_map, Function.comp_def]
      exact List.nodup_range.map fun i j h => by omega
    have hdisj : ∀ g ∈ copyM, ∀ g' ∈ copyM, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
      have hi := List.mem_range.mp hi; have hj := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    refine funext_readBit fun c => ?_
    by_cases hc : c < N
    · by_cases hcm : off ≤ c ∧ c < off + m
      · have hmem : ((false, off + (c - off), [src + (c - off)]) : GateCode) ∈ copyM :=
          List.mem_map.mpr ⟨c - off, List.mem_range.mpr (by omega), rfl⟩
        have hrun := readBit_classicalRun_of_mem (fun g hg => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hj
          simp only [GateCode.target_mk]; omega) hnodup hdisj x hmem
        rw [show off + (c - off) = c by omega] at hrun
        rw [hrun, readBit_of_lt _ hc]
        simp only [GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
        rw [readBit_of_lt _ hc, hx ⟨c, hc⟩ hcm.1, Bool.false_xor, readBit_of_lt _ (by omega)]
        rw [glue_blockEmb_apply, dite_eq_left (by omega : off ≤ c ∧ c < off + W)]
        simp [inputState, xIn, show c - off < m by omega]
      · have hne : ∀ g ∈ copyM, g.2.1 ≠ c := by
          intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          have := List.mem_range.mp hj; dsimp only; omega
        rw [readBit_classicalRun_of_forall_ne hne, readBit_of_lt _ hc, readBit_of_lt _ hc]
        by_cases hblk : off ≤ c ∧ c < off + W
        · rw [glue_blockEmb_apply, dite_eq_left hblk, hx ⟨c, hc⟩ hblk.1]
          simp only [inputState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show xIn.length ≤ c - off by simp [xIn]; omega)]
          rfl
        · rw [glue_blockEmb_apply, dite_eq_right hblk]
    · rw [readBit_of_le _ (not_lt.mp hc), readBit_of_le _ (not_lt.mp hc)]
  set φ : Qubits W := Circuit.eval (Circuit.ofCodes W G) (ket (inputState W xIn))
  have hstate : Circuit.eval (Circuit.ofCodes N (copyM ++ G.map (GateCode.shift off))) (ket x) =
      embedState (blockEmb off hoffW) x φ := by
    rw [Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_ofCodes_ket hcl_copy, hcopy_eq,
      ← embedState_ket, Circuit.ofCodes_map_shift hoffW hG, Circuit.eval_mapWires_embedState]
  rw [Circuit.ofCodes_append, Circuit.eval_append, hstate]
  let c : (Fin (off + W) → Bool) → ℂ := fun w =>
    if ∀ j : Fin off, w ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩ then
      φ.ofLp (fun j : Fin W => w ⟨off + j.1, by omega⟩)
    else 0
  let embedY : (Fin W → Bool) → (Fin (off + W) → Bool) := fun y i =>
    if h : (i : ℕ) < off then x ⟨i.1, by omega⟩ else y ⟨i.1 - off, by omega⟩
  have hembedY_mem (y : Fin W → Bool) :
      embedY y ∈ Finset.univ.filter (fun w : Fin (off + W) → Bool =>
        ∀ j : Fin off, w ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j; simp [embedY, j.2]
  have hembedY_inj : ∀ y₁ : Fin W → Bool, ∀ y₂ : Fin W → Bool,
      embedY y₁ = embedY y₂ → y₁ = y₂ := by
    intro y₁ y₂ heq
    funext j
    have := congrFun heq ⟨off + j.1, by omega⟩
    simp only [embedY, show ¬ off + j.1 < off by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left] at this
    exact this
  have hembedY_surj : ∀ w ∈ Finset.univ.filter (fun w : Fin (off + W) → Bool =>
      ∀ j : Fin off, w ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩),
      ∃ y, ∃ (_ : y ∈ (Finset.univ : Finset (Fin W → Bool))), embedY y = w := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    refine ⟨fun j : Fin W => w ⟨off + j.1, by omega⟩, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : (i : ℕ) < off
    · simp [embedY, hi, hw' ⟨i.1, hi⟩]
    · simp only [embedY, hi, ↓reduceDIte]; congr 1; ext; dsimp only; omega
  have hsum_eq : embedState (blockEmb off hoffW) x φ =
      ∑ w : Fin (off + W) → Bool, c w • ket (extendPrefix (off + W) w) := by
    rw [← sum_smul_ket φ, map_sum]
    have hbij :
        ∑ y : Fin W → Bool, embedState (blockEmb off hoffW) x (φ.ofLp y • ket y) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin (off + W) → Bool =>
            ∀ j : Fin off, w ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩),
          c w • ket (extendPrefix (off + W) w) := by
      refine Finset.sum_bij (fun y _ => embedY y) (fun y _ => hembedY_mem y)
        (fun y₁ _ y₂ _ h => hembedY_inj y₁ y₂ h) hembedY_surj fun y _ => ?_
      rw [map_smul, embedState_ket]
      have hcond : ∀ j : Fin off, embedY y ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩ :=
        fun j => by simp [embedY, j.2]
      have hproj : (fun j : Fin W => embedY y ⟨off + j.1, by omega⟩) = y := by
        funext j; simp [embedY, show ¬ off + j.1 < off by omega]
      have hket : glue (blockEmb off hoffW) y x = extendPrefix (off + W) (embedY y) := by
        funext i
        by_cases hi1 : (i : ℕ) < off
        · rw [glue_blockEmb_apply, dite_eq_right (by omega)]
          simp [extendPrefix, embedY, show (i : ℕ) < off + W by omega, hi1]
        · by_cases hi2 : (i : ℕ) < off + W
          · rw [glue_blockEmb_apply, dite_eq_left (by omega)]
            simp [extendPrefix, embedY, hi1, hi2]
          · rw [glue_blockEmb_apply, dite_eq_right (by omega), hx i (by omega)]
            simp [extendPrefix, hi2]
      simp only [c, ite_eq_left hcond, hproj, hket]
    rw [hbij]
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp [c, hw]
  rw [hsum_eq, measureProb_prefix_preserved hoffW Rest hRest_tgt c Acc]
  let S_wires : Set ℕ := {u | ¬ (off + 1 ≤ u ∧ u < off + W)}
  have hRest_S : ∀ g ∈ Rest, g.2.1 ∈ S_wires ∧ ∀ u ∈ g.2.2, u ∈ S_wires := by
    intro g hg
    refine ⟨fun h => (hRest_ign g hg g.2.1 h.1 h.2).1 rfl,
      fun u hu h => (hRest_ign g hg u h.1 h.2).2 hu⟩
  have hcollapse :
      ∑ w : Fin (off + W) → Bool, ‖c w‖ ^ 2 *
        measureProb (Circuit.eval (Circuit.ofCodes N Rest)
          (ket (extendPrefix (off + W) w))) Acc =
      ∑ y : Fin W → Bool, ‖φ.ofLp y‖ ^ 2 *
        (if y ⟨0, hW0⟩ = true then
          measureProb (Circuit.eval (Circuit.ofCodes N Rest)
            (ket (Function.update x ⟨off, by omega⟩ true))) Acc
        else
          measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket x)) Acc) := by
    calc _ = ∑ w ∈ Finset.univ.filter (fun w : Fin (off + W) → Bool =>
            ∀ j : Fin off, w ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩),
          ‖c w‖ ^ 2 * measureProb (Circuit.eval (Circuit.ofCodes N Rest)
            (ket (extendPrefix (off + W) w))) Acc := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp [c, hw]
      _ = ∑ y : Fin W → Bool, ‖φ.ofLp y‖ ^ 2 *
          (if y ⟨0, hW0⟩ = true then
            measureProb (Circuit.eval (Circuit.ofCodes N Rest)
              (ket (Function.update x ⟨off, by omega⟩ true))) Acc
          else
            measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket x)) Acc) := by
          symm
          refine Finset.sum_bij (fun y _ => embedY y) (fun y _ => hembedY_mem y)
            (fun y₁ _ y₂ _ h => hembedY_inj y₁ y₂ h) hembedY_surj fun y _ => ?_
          have hcond : ∀ j : Fin off, embedY y ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩ :=
            fun j => by simp [embedY, j.2]
          have hproj : (fun j : Fin W => embedY y ⟨off + j.1, by omega⟩) = y := by
            funext j; simp [embedY, show ¬ off + j.1 < off by omega]
          simp only [c, ite_eq_left hcond, hproj]
          congr 1
          have hoffN : off < N := by omega
          cases hy0 : y ⟨0, hW0⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine measureProb_eval_eq_of_agree_on_wires S_wires Rest hRest_S Acc hAcc_ign ?_
            intro i hi
            simp only [S_wires, Set.mem_ofPred_eq] at hi
            by_cases hlt : (i : ℕ) < off
            · simp [extendPrefix, embedY, show (i : ℕ) < off + W by omega, hlt]
            · by_cases heq : (i : ℕ) = off
              · have hi_eq : i = ⟨off, hoffN⟩ := Fin.ext heq
                rw [hi_eq]
                simp [extendPrefix, embedY, show off < off + W by omega,
                  hx ⟨off, hoffN⟩ le_rfl, hy0]
              · have hge : off + W ≤ (i : ℕ) := by omega
                simp [extendPrefix, show ¬ (i : ℕ) < off + W by omega, hx i (by omega)]
          · simp only [↓reduceIte]
            refine measureProb_eval_eq_of_agree_on_wires S_wires Rest hRest_S Acc hAcc_ign ?_
            intro i hi
            simp only [S_wires, Set.mem_ofPred_eq] at hi
            by_cases hlt : (i : ℕ) < off
            · have hne : i ≠ ⟨off, hoffN⟩ := fun h => by
                have hv := congrArg Fin.val h; dsimp only at hv; omega
              rw [Function.update_of_ne hne]
              simp [extendPrefix, embedY, show (i : ℕ) < off + W by omega, hlt]
            · by_cases heq : (i : ℕ) = off
              · have hi_eq : i = ⟨off, hoffN⟩ := Fin.ext heq
                rw [hi_eq]
                simp [extendPrefix, embedY, show off < off + W by omega, hy0]
              · have hge : off + W ≤ (i : ℕ) := by omega
                have hne : i ≠ ⟨off, hoffN⟩ := fun h => by
                  have hv := congrArg Fin.val h; dsimp only at hv; omega
                rw [Function.update_of_ne hne]
                simp [extendPrefix, show ¬ (i : ℕ) < off + W by omega, hx i (by omega)]
  rw [hcollapse]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun y : Fin W → Bool => y ⟨0, hW0⟩ = true)]
  have htrue : ∑ y ∈ Finset.univ.filter (fun y : Fin W → Bool => y ⟨0, hW0⟩ = true),
      ‖φ.ofLp y‖ ^ 2 *
        (if y ⟨0, hW0⟩ = true then
          measureProb (Circuit.eval (Circuit.ofCodes N Rest)
            (ket (Function.update x ⟨off, by omega⟩ true))) Acc
        else
          measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket x)) Acc) =
      p * measureProb (Circuit.eval (Circuit.ofCodes N Rest)
        (ket (Function.update x ⟨off, by omega⟩ true))) Acc := by
    calc _ = ∑ y ∈ Finset.univ.filter (fun y : Fin W → Bool => y ⟨0, hW0⟩ = true),
            ‖φ.ofLp y‖ ^ 2 * measureProb (Circuit.eval (Circuit.ofCodes N Rest)
              (ket (Function.update x ⟨off, by omega⟩ true))) Acc := by
          refine Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_filter.mp hy).2]
      _ = (∑ y ∈ Finset.univ.filter (fun y : Fin W → Bool => y ⟨0, hW0⟩ = true),
            ‖φ.ofLp y‖ ^ 2) * _ := (Finset.sum_mul _ _ _).symm
      _ = p * _ := by
          congr 1
          have hfilt_eq : Finset.univ.filter (fun y : Fin W → Bool => y ⟨0, hW0⟩ = true) =
              accepting W := by
            ext y; simp [mem_accepting hW0]
          rw [hfilt_eq]
          rfl
  have hfalse : ∑ y ∈ Finset.univ.filter (fun y : Fin W → Bool => ¬ y ⟨0, hW0⟩ = true),
      ‖φ.ofLp y‖ ^ 2 *
        (if y ⟨0, hW0⟩ = true then
          measureProb (Circuit.eval (Circuit.ofCodes N Rest)
            (ket (Function.update x ⟨off, by omega⟩ true))) Acc
        else
          measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket x)) Acc) =
      (1 - p) * measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket x)) Acc := by
    calc _ = ∑ y ∈ Finset.univ.filter (fun y : Fin W → Bool => ¬ y ⟨0, hW0⟩ = true),
            ‖φ.ofLp y‖ ^ 2 * measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket x)) Acc := by
          refine Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_filter.mp hy).2]
      _ = (∑ y ∈ Finset.univ.filter (fun y : Fin W → Bool => ¬ y ⟨0, hW0⟩ = true),
            ‖φ.ofLp y‖ ^ 2) * _ := (Finset.sum_mul _ _ _).symm
      _ = (1 - p) * _ := by
          congr 1
          have htot := Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset (Fin W → Bool)))
            (p := fun y : Fin W → Bool => y ⟨0, hW0⟩ = true) (f := fun y => ‖φ.ofLp y‖ ^ 2)
          have hnorm1 : ∑ y : Fin W → Bool, ‖φ.ofLp y‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq φ]
            dsimp only [φ]
            rw [(Circuit.eval _).norm_map, norm_ket, one_pow]
          have hp_eq : ∑ y ∈ Finset.univ.filter (fun y : Fin W → Bool => y ⟨0, hW0⟩ = true),
              ‖φ.ofLp y‖ ^ 2 = p := by
            have hfilt_eq : Finset.univ.filter (fun y : Fin W → Bool => y ⟨0, hW0⟩ = true) =
                accepting W := by ext y; simp [mem_accepting hW0]
            rw [hfilt_eq]; rfl
          linarith
  rw [htrue, hfalse]

/-- Appending `swapCodes ans` moves the acceptance predicate from qubit `ans` to qubit `0`. -/
theorem measureProb_swapCodes_accepting {N ans : ℕ} (hans0 : 0 < ans) (hansN : ans < N)
    (G : List GateCode) (ψ : Qubits N) :
    measureProb (Circuit.eval (Circuit.ofCodes N (G ++ swapCodes ans)) ψ) (accepting N) =
      measureProb (Circuit.eval (Circuit.ofCodes N G) ψ)
        (Finset.univ.filter fun y : Fin N → Bool => y ⟨ans, hansN⟩ = true) := by
  rw [Circuit.ofCodes_append, Circuit.eval_append]
  set φ := Circuit.eval (Circuit.ofCodes N G) ψ
  have hcl : IsClassical N (swapCodes ans) := isClassical_swapCodes hans0 hansN
  have hinv : ∀ y : Fin N → Bool,
      classicalRun (swapCodes ans) (classicalRun (swapCodes ans) y) = y := by
    intro y
    have hstep (z : Fin N → Bool) (c : ℕ) :
        readBit (classicalRun (swapCodes ans) z) c =
          if c = 0 then readBit z ans else if c = ans then readBit z 0 else readBit z c := by
      have h0N : 0 < N := by omega
      have hne0 : ans ≠ 0 := by omega
      have hne1 : (0 : ℕ) ≠ ans := by omega
      simp only [swapCodes, swapWireCodes, classicalRun_cons, classicalRun_nil,
        readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
        List.all_nil, Bool.and_true]
      by_cases h0 : c = 0
      · subst h0
        simp only [h0N, hansN, hne0, hne1, and_true, decide_true, decide_false, Bool.true_and,
          Bool.false_and, Bool.xor_false, ↓reduceIte]
        cases readBit z 0 <;> cases readBit z ans <;> rfl
      · by_cases ha : c = ans
        · rw [ha]
          simp only [h0N, hansN, hne0, and_true, decide_true, decide_false, Bool.true_and,
            Bool.false_and, Bool.xor_false, ↓reduceIte]
          cases readBit z 0 <;> cases readBit z ans <;> rfl
        · simp [h0, ha]
    refine funext_readBit fun c => ?_
    rw [hstep]
    by_cases h0 : c = 0
    · rw [h0, ite_eq_left rfl, hstep]
      simp [show ans ≠ 0 by omega]
    · by_cases ha : c = ans
      · rw [ha, ite_eq_right (show ans ≠ 0 by omega), ite_eq_left rfl, hstep]
        simp
      · rw [ite_eq_right h0, ite_eq_right ha, hstep, ite_eq_right h0, ite_eq_right ha]
  have hbij_fn : Function.Bijective
      (classicalRun (swapCodes ans) : (Fin N → Bool) → Fin N → Bool) :=
    Function.bijective_iff_has_inverse.mpr ⟨classicalRun (swapCodes ans), hinv, hinv⟩
  have hcoord (z : Fin N → Bool) :
      (Circuit.eval (Circuit.ofCodes N (swapCodes ans)) φ).ofLp (classicalRun (swapCodes ans) z) =
        φ.ofLp z := by
    rw [← sum_smul_ket φ, map_sum]
    simp only [map_smul, Circuit.eval_ofCodes_ket hcl, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hy
      have hne : classicalRun (swapCodes ans) z ≠ classicalRun (swapCodes ans) y :=
        fun h => hy (hbij_fn.1 h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ z) h
  have hmem_iff (z : Fin N → Bool) :
      classicalRun (swapCodes ans) z ∈ accepting N ↔ z ⟨ans, hansN⟩ = true := by
    rw [mem_accepting (by omega : 0 < N),
      ← readBit_fin (classicalRun (swapCodes ans) z) ⟨0, by omega⟩,
      readBit_classicalRun_swapCodes hans0 hansN, readBit_of_lt _ hansN]
  change ∑ y ∈ accepting N, ‖(Circuit.eval (Circuit.ofCodes N (swapCodes ans)) φ).ofLp y‖ ^ 2 =
      ∑ z ∈ Finset.univ.filter (fun z : Fin N → Bool => z ⟨ans, hansN⟩ = true), ‖φ.ofLp z‖ ^ 2
  symm
  refine Finset.sum_bij (fun z _ => classicalRun (swapCodes ans) z)
    (fun z hz => (hmem_iff z).mpr (Finset.mem_filter.mp hz).2)
    (fun z₁ _ z₂ _ h => hbij_fn.1 h)
    (fun y hy => by
      obtain ⟨z, rfl⟩ := hbij_fn.2 y
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff z).mp hy⟩, rfl⟩)
    (fun z _ => by rw [hcoord z])

/-- Prepending a classical circuit `C` to `Rest` evaluates `Rest` on `classicalRun C x`. -/
theorem measureProb_classical_step {N : ℕ} (C Rest : List GateCode) (hC : IsClassical N C)
    (Acc : Finset (Fin N → Bool)) (x : Fin N → Bool) :
    measureProb (Circuit.eval (Circuit.ofCodes N (C ++ Rest)) (ket x)) Acc =
      measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket (classicalRun C x))) Acc := by
  rw [Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_ofCodes_ket hC]

/-- **Unused quantum block elimination**: if `Rest` and `Acc` ignore the entire block
`[off, off + W)` (including its output qubit `off`), then inserting `copyM ++ G.map (shift off)`
does not change the acceptance probability at all. -/
theorem measureProb_quantum_block_step_unused {N src m off W : ℕ}
    (hsrc : src + m ≤ off) (hmW : m ≤ W) (hW0 : 0 < W) (hoffW : off + W ≤ N)
    (G : List GateCode) (hG : ∀ g ∈ G, GateCode.WellFormed W g)
    (Rest : List GateCode)
    (hRest_tgt : ∀ g ∈ Rest, off + W ≤ g.2.1)
    (hRest_ign : ∀ g ∈ Rest, ∀ u, off ≤ u → u < off + W → g.2.1 ≠ u ∧ u ∉ g.2.2)
    (Acc : Finset (Fin N → Bool))
    (hAcc_ign : ∀ y₁ y₂ : Fin N → Bool,
      (∀ i : Fin N, ¬ (off ≤ (i : ℕ) ∧ (i : ℕ) < off + W) → y₁ i = y₂ i) →
      (y₁ ∈ Acc ↔ y₂ ∈ Acc))
    (x : Fin N → Bool) (hx : ∀ i : Fin N, off ≤ (i : ℕ) → x i = false) :
    let copyM : List GateCode := (List.range m).map fun j => (false, off + j, [src + j])
    measureProb (Circuit.eval (Circuit.ofCodes N
        (copyM ++ G.map (GateCode.shift off) ++ Rest)) (ket x)) Acc =
      measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket x)) Acc := by
  dsimp only
  rw [measureProb_quantum_block_step hsrc hmW hW0 hoffW G hG Rest hRest_tgt
    (fun g hg u hu1 hu2 => hRest_ign g hg u (by omega) hu2) Acc
    (fun y₁ y₂ h => hAcc_ign y₁ y₂ fun i hi => h i (by omega)) x hx]
  have hsame : measureProb (Circuit.eval (Circuit.ofCodes N Rest)
      (ket (Function.update x ⟨off, by omega⟩ true))) Acc =
      measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket x)) Acc := by
    refine measureProb_eval_eq_of_agree_on_wires {u : ℕ | ¬ (off ≤ u ∧ u < off + W)} Rest
      (fun g hg => ⟨fun h => (hRest_ign g hg g.2.1 h.1 h.2).1 rfl,
        fun u hu h => (hRest_ign g hg u h.1 h.2).2 hu⟩)
      Acc (fun y₁ y₂ h => hAcc_ign y₁ y₂ fun i hi => h i hi) fun i hi => ?_
    have hne : i ≠ ⟨off, by omega⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      exact hi ⟨by omega, by omega⟩
    exact Function.update_of_ne hne true x
  rw [hsame]
  ring

end DeferredMeasurement

end Papers.arxiv_2411_02602
