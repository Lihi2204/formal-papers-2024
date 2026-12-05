module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.ClassContainments
public import Papers.arxiv_2411_00946.Multilinear
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multilinear Polynomial Degree Bound for `QCPCP_Q` Verifiers

Formalization of `lem:QCPCP_polynomial` (`main.tex:489-504`) from `arXiv:2411.00946`: for any
`UniformDualOracleCircuit` `V` making at most `q |x|` coherent proof queries (relativized to any
external oracle `O`), the acceptance probability `y ↦ V.acceptProb O (List.ofFn y) x` on
`y : Fin N → Bool` is a real multilinear polynomial of degree at most `2 * q |x|`, whose unique
Möbius coefficients satisfy `|β S| ≤ 2 ^ #S`.

## Main results

* `Papers.arxiv_2411_00946.eval_toCircuit_mem_lowDegree_aux`: complex basis amplitude degree
  grows by at most `1` per `.proofQuery` instruction.
* `Papers.arxiv_2411_00946.acceptProb_mem_lowDegree`: acceptance probability lies in
  `lowDegree ℝ (Fin N) (2 * q |x|)`.
* `Papers.arxiv_2411_00946.acceptProb_eq_multilinearEval`: exact degree-`2 * q |x|` multilinear
  representation with Möbius coefficient bound `|β S| ≤ 2 ^ #S`.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-- Computational basis decomposition of any `m`-qubit state vector. -/
theorem qubits_eq_sum_ket {m : ℕ} (ψ : Qubits m) :
    ψ = ∑ w : Fin m → Bool, ψ.ofLp w • ket w := by
  ext z
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single z (fun _ _ h => ite_eq_right (Ne.symm h)) (fun h => absurd (mem_univ z) h),
    ite_eq_left rfl]

/-- Applying a single well-formed `DualOracleGateCode` instruction increases complex amplitude
degree by at most `1` for `.proofQuery` and by `0` for `.elem` and `.extQuery`. -/
private theorem eval_singleton_mem_lowDegree {N m d : ℕ} (O : Set (List Bool))
    (c : DualOracleGateCode) (hc_wf : c.WellFormed m) (ψ : (Fin N → Bool) → Qubits m)
    (hψ : ∀ z, (fun y => (ψ y).ofLp z) ∈ lowDegree ℂ (Fin N) d) :
    ∀ z, (fun y => (Circuit.eval (DualOracleGateCode.toCircuit m O (List.ofFn y) [c])
        (ψ y)).ofLp z) ∈
      lowDegree ℂ (Fin N) (d + if c.isProofQuery then 1 else 0) := by
  cases c with
  | elem g =>
    intro z
    simp only [DualOracleGateCode.isProofQuery_elem, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hC (y : Fin N → Bool) :
        DualOracleGateCode.toCircuit m O (List.ofFn y) [.elem g] =
          DualOracleGateCode.toCircuit m O [] [.elem g] :=
      DualOracleGateCode.toCircuit_congr_of_proofQueryCount_eq_zero _ O (List.ofFn y) []
        (by simp)
    simp_rw [hC]
    let C := DualOracleGateCode.toCircuit m O [] [.elem g]
    have hexp : (fun y : Fin N → Bool => (Circuit.eval C (ψ y)).ofLp z) =
        ∑ w : Fin m → Bool, (Circuit.eval C (ket w)).ofLp z • fun y => (ψ y).ofLp w := by
      funext y
      conv_lhs => rw [qubits_eq_sum_ket (ψ y), map_sum]
      simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    rw [hexp]
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (hψ w)
  | extQuery as t =>
    intro z
    simp only [DualOracleGateCode.isProofQuery_extQuery, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero]
    have hC (y : Fin N → Bool) :
        DualOracleGateCode.toCircuit m O (List.ofFn y) [.extQuery as t] =
          DualOracleGateCode.toCircuit m O [] [.extQuery as t] :=
      DualOracleGateCode.toCircuit_congr_of_proofQueryCount_eq_zero _ O (List.ofFn y) []
        (by simp)
    simp_rw [hC]
    let C := DualOracleGateCode.toCircuit m O [] [.extQuery as t]
    have hexp : (fun y : Fin N → Bool => (Circuit.eval C (ψ y)).ofLp z) =
        ∑ w : Fin m → Bool, (Circuit.eval C (ket w)).ofLp z • fun y => (ψ y).ofLp w := by
      funext y
      conv_lhs => rw [qubits_eq_sum_ket (ψ y), map_sum]
      simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    rw [hexp]
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (hψ w)
  | proofQuery as t =>
    intro z
    simp only [DualOracleGateCode.isProofQuery_proofQuery, ↓reduceIte]
    have hwf : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m := hc_wf
    let tFin : Fin m := ⟨t, hwf.2 t (List.mem_cons_self ..)⟩
    let flip (w : Fin m → Bool) : Fin m → Bool := Function.update w tFin (!w tFin)
    have hflip_invol (w : Fin m → Bool) : flip (flip w) = w := by
      funext j
      by_cases hj : j = tFin
      · subst hj; simp [flip]
      · simp [flip, hj]
    have haddr_flip (w : Fin m → Bool) : as.map (readBit (flip w)) = as.map (readBit w) := by
      refine List.map_congr_left fun a ha => ?_
      have hne : a ≠ t := fun h => (List.nodup_cons.mp hwf.1).1 (h ▸ ha)
      have ha_lt : a < m := hwf.2 a (List.mem_cons_of_mem _ ha)
      rw [readBit_of_lt _ ha_lt, readBit_of_lt _ ha_lt]
      exact Function.update_of_ne (by simp [Fin.ext_iff, tFin, hne]) _ _
    let idx (w : Fin m → Bool) : ℕ := binaryValue (as.map (readBit w))
    have hidx_flip (w : Fin m → Bool) : idx (flip w) = idx w := by
      simp only [idx, haddr_flip]
    have hamp (y : Fin N → Bool) :
        (Circuit.eval (DualOracleGateCode.toCircuit m O (List.ofFn y) [.proofQuery as t])
          (ψ y)).ofLp z =
        if (List.ofFn y).getD (idx z) false then (ψ y).ofLp (flip z) else (ψ y).ofLp z := by
      rw [DualOracleGateCode.toCircuit_singleton_proofQuery O (List.ofFn y) as t hwf,
        Circuit.eval_cons, Circuit.eval_nil]
      conv_lhs => rw [qubits_eq_sum_ket (ψ y), map_sum]
      simp_rw [map_smul,
        DualOracleGateCode.eval_xorQuery_wireEmb_ket as t hwf
          (fun l => (List.ofFn y).getD (binaryValue l) false)]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hupd (w : Fin m → Bool) :
          Function.update w tFin (w tFin ^^ (List.ofFn y).getD (idx w) false) =
            if (List.ofFn y).getD (idx w) false then flip w else w := by
        cases hb : (List.ofFn y).getD (idx w) false
        · simp [Function.update_eq_self]
        · simp [flip]
      cases hy : (List.ofFn y).getD (idx z) false
      · rw [ite_eq_right (by simp)]
        rw [sum_eq_single z]
        · have h1 := hupd z
          change (if z = Function.update z tFin
              (z tFin ^^ (List.ofFn y).getD (idx z) false) then (ψ y).ofLp z else 0) = _
          rw [h1]
          simp only [hy, Bool.false_eq_true, ↓reduceIte]
        · intro w _ hne
          have h1 := hupd w
          change (if z = Function.update w tFin
              (w tFin ^^ (List.ofFn y).getD (idx w) false) then (ψ y).ofLp w else 0) = 0
          rw [h1]
          split_ifs with hbit heq heq'
          · exfalso
            have hfl : w = flip z := by rw [← hflip_invol w, ← heq]
            have hidx_eq : idx w = idx z := by rw [hfl, hidx_flip]
            rw [hidx_eq, hy] at hbit; exact Bool.false_ne_true hbit
          · rfl
          · exact absurd heq'.symm hne
          · rfl
        · exact fun h => absurd (mem_univ z) h
      · rw [ite_eq_left rfl]
        rw [sum_eq_single (flip z)]
        · have h1 := hupd (flip z)
          change (if z = Function.update (flip z) tFin
              (flip z tFin ^^ (List.ofFn y).getD (idx (flip z)) false) then
              (ψ y).ofLp (flip z) else 0) = _
          rw [h1]
          simp only [hidx_flip, hy, ↓reduceIte, hflip_invol]
        · intro w _ hne
          have h1 := hupd w
          change (if z = Function.update w tFin
              (w tFin ^^ (List.ofFn y).getD (idx w) false) then (ψ y).ofLp w else 0) = 0
          rw [h1]
          split_ifs with hbit heq heq'
          · exfalso; apply hne; rw [← hflip_invol w, ← heq]
          · rfl
          · exfalso; subst heq'; rw [hy] at hbit; exact hbit rfl
          · rfl
        · exact fun h => absurd (mem_univ _) h
    have hfun_eq : (fun y : Fin N → Bool =>
          (Circuit.eval (DualOracleGateCode.toCircuit m O (List.ofFn y) [.proofQuery as t])
            (ψ y)).ofLp z) =
        if hlt : idx z < N then
          (1 - fun y : Fin N → Bool => bitVal ℂ (y ⟨idx z, hlt⟩)) * (fun y => (ψ y).ofLp z) +
            (fun y : Fin N → Bool => bitVal ℂ (y ⟨idx z, hlt⟩)) * (fun y => (ψ y).ofLp (flip z))
        else fun y => (ψ y).ofLp z := by
      split_ifs with hlt
      · funext y
        rw [hamp y, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_ofFn]
        simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
        cases y ⟨idx z, hlt⟩ <;> simp [bitVal]
      · funext y
        rw [hamp y, List.getD_eq_default _ _ (by simp; omega)]
        rfl
    rw [hfun_eq]
    split_ifs with hlt
    · rw [Nat.add_comm d 1]
      let iFin : Fin N := ⟨idx z, hlt⟩
      exact Submodule.add_mem _
        (mul_mem_lowDegree (one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℂ) iFin)) (hψ z))
        (mul_mem_lowDegree (bitVal_mem_lowDegree (R := ℂ) iFin) (hψ (flip z)))
    · exact lowDegree_mono (Nat.le_succ d) (hψ z)

/-- Amplitude degree growth lemma: executing a well-formed list `cs` of dual-oracle instructions
increases the complex multilinear degree of every basis amplitude by at most
`proofQueryCount cs`. -/
theorem eval_toCircuit_mem_lowDegree_aux {N m : ℕ} (O : Set (List Bool))
    (cs : List DualOracleGateCode) (hwf : ∀ c ∈ cs, c.WellFormed m) :
    ∀ (d : ℕ) (ψ : (Fin N → Bool) → Qubits m),
      (∀ z, (fun y => (ψ y).ofLp z) ∈ lowDegree ℂ (Fin N) d) →
      ∀ z, (fun y => (Circuit.eval (DualOracleGateCode.toCircuit m O (List.ofFn y) cs)
          (ψ y)).ofLp z) ∈
        lowDegree ℂ (Fin N) (d + DualOracleGateCode.proofQueryCount cs) := by
  induction cs with
  | nil =>
    intro d ψ hψ z
    simp only [DualOracleGateCode.toCircuit_nil, Circuit.eval_nil,
      DualOracleGateCode.proofQueryCount_eq_countP, List.countP_nil, Nat.add_zero]
    exact hψ z
  | cons c cs ih =>
    intro d ψ hψ z
    have hstep := eval_singleton_mem_lowDegree O c (hwf c (List.mem_cons_self ..)) ψ hψ
    have hnext := ih (fun c' hc' => hwf c' (List.mem_cons_of_mem _ hc'))
      (d + if c.isProofQuery then 1 else 0)
      (fun y => Circuit.eval (DualOracleGateCode.toCircuit m O (List.ofFn y) [c]) (ψ y)) hstep z
    have hdeg : d + (if c.isProofQuery then 1 else 0) + DualOracleGateCode.proofQueryCount cs =
        d + DualOracleGateCode.proofQueryCount (c :: cs) := by
      simp only [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_cons]
      split_ifs <;> omega
    rw [hdeg] at hnext
    have hfun : (fun y : Fin N → Bool =>
        (Circuit.eval (DualOracleGateCode.toCircuit m O (List.ofFn y) (c :: cs)) (ψ y)).ofLp z) =
        fun y => (Circuit.eval (DualOracleGateCode.toCircuit m O (List.ofFn y) cs)
          (Circuit.eval (DualOracleGateCode.toCircuit m O (List.ofFn y) [c]) (ψ y))).ofLp z := by
      funext y
      rw [DualOracleGateCode.toCircuit_cons, Circuit.eval_append]
    rw [hfun]
    exact hnext

/-- Taking real and imaginary parts jointly preserves membership in `lowDegree`. -/
private theorem re_and_im_mem_lowDegree {N d : ℕ} {f : (Fin N → Bool) → ℂ}
    (hf : f ∈ lowDegree ℂ (Fin N) d) :
    (fun y => (f y).re) ∈ lowDegree ℝ (Fin N) d ∧ (fun y => (f y).im) ∈ lowDegree ℝ (Fin N) d := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    refine ⟨?_, ?_⟩
    · have heq : (fun y : Fin N → Bool => (monomial ℂ S y).re) = monomial ℝ S := by
        funext y; simp only [monomial_apply]; split_ifs <;> simp
      rw [heq]; exact monomial_mem_lowDegree hS
    · have heq : (fun y : Fin N → Bool => (monomial ℂ S y).im) = 0 := by
        funext y; simp only [monomial_apply, Pi.zero_apply]; split_ifs <;> simp
      rw [heq]; exact Submodule.zero_mem _
  | zero => exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add g₁ g₂ _ _ hg₁ hg₂ =>
    exact ⟨Submodule.add_mem _ hg₁.1 hg₂.1, Submodule.add_mem _ hg₁.2 hg₂.2⟩
  | smul c g _ hg =>
    refine ⟨?_, ?_⟩
    · have heq : (fun y : Fin N → Bool => ((c • g) y).re) =
          c.re • (fun y => (g y).re) + (-c.im) • (fun y => (g y).im) := by
        funext y; simp [Complex.mul_re]; ring
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hg.1) (Submodule.smul_mem _ _ hg.2)
    · have heq : (fun y : Fin N → Bool => ((c • g) y).im) =
          c.re • (fun y => (g y).im) + c.im • (fun y => (g y).re) := by
        funext y; simp [Complex.mul_im]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hg.2) (Submodule.smul_mem _ _ hg.1)

/-- **`lem:QCPCP_polynomial` (degree membership, relativized)**: the acceptance probability of any
`q`-query `UniformDualOracleCircuit` as a function of an `N`-bit proof `y : Fin N → Bool` lies in
`lowDegree ℝ (Fin N) (2 * q |x|)`. -/
theorem acceptProb_mem_lowDegree (V : UniformDualOracleCircuit) {q : ℕ → ℕ}
    (hq : V.ProofQueryBound q) (O : Set (List Bool)) (N : ℕ) (x : List Bool) :
    (fun y : Fin N → Bool => V.acceptProb O (List.ofFn y) x) ∈
      lowDegree ℝ (Fin N) (2 * q x.length) := by
  have hinit : ∀ z : Fin (V.width x.length) → Bool,
      (fun _ : Fin N → Bool => (ket (inputState (V.width x.length) x)).ofLp z) ∈
        lowDegree ℂ (Fin N) 0 := fun z => const_mem_lowDegree 0 _
  have hrun := eval_toCircuit_mem_lowDegree_aux O (V.gates x.length) (V.wellFormed x.length) 0
    (fun _ => ket (inputState (V.width x.length) x)) hinit
  have hamp (z : Fin (V.width x.length) → Bool) :
      (fun y : Fin N → Bool => (V.runState O (List.ofFn y) x).ofLp z) ∈
        lowDegree ℂ (Fin N) (q x.length) := by
    have h1 := hrun z
    rw [Nat.zero_add] at h1
    exact lowDegree_mono (hq x.length) h1
  have hsq (z : Fin (V.width x.length) → Bool) :
      (fun y : Fin N → Bool => ‖(V.runState O (List.ofFn y) x).ofLp z‖ ^ 2) ∈
        lowDegree ℝ (Fin N) (2 * q x.length) := by
    have hri := re_and_im_mem_lowDegree (hamp z)
    have heq : (fun y : Fin N → Bool => ‖(V.runState O (List.ofFn y) x).ofLp z‖ ^ 2) =
        (fun y => ((V.runState O (List.ofFn y) x).ofLp z).re) *
          (fun y => ((V.runState O (List.ofFn y) x).ofLp z).re) +
        (fun y => ((V.runState O (List.ofFn y) x).ofLp z).im) *
          (fun y => ((V.runState O (List.ofFn y) x).ofLp z).im) := by
      funext y
      rw [Complex.sq_norm, Complex.normSq_apply]
      rfl
    rw [heq, two_mul]
    exact Submodule.add_mem _ (mul_mem_lowDegree hri.1 hri.1) (mul_mem_lowDegree hri.2 hri.2)
  have hprob : (fun y : Fin N → Bool => V.acceptProb O (List.ofFn y) x) =
      ∑ z ∈ onesAt (V.width x.length) [V.outStart x.length],
        fun y : Fin N → Bool => ‖(V.runState O (List.ofFn y) x).ofLp z‖ ^ 2 := by
    funext y
    simp only [UniformDualOracleCircuit.acceptProb_eq_measureProb, measureProb, Finset.sum_apply]
  rw [hprob]
  exact sum_mem_lowDegree _ fun z _ => hsq z

/-- **`lem:QCPCP_polynomial`** (`main.tex:489-504`, relativized): the acceptance probability of any
`q`-query `UniformDualOracleCircuit` equals `multilinearEval (2 * q |x|) β y`, where `β` is the
subset Möbius transform of its acceptance probabilities on indicator proofs `1_T`, satisfying
`|β S| ≤ 2 ^ #S` for every `S`. -/
theorem acceptProb_eq_multilinearEval (V : UniformDualOracleCircuit) {q : ℕ → ℕ}
    (hq : V.ProofQueryBound q) (O : Set (List Bool)) (N : ℕ) (x : List Bool) :
    let β : Finset (Fin N) → ℝ :=
      subsetMobius fun T : Finset (Fin N) =>
        V.acceptProb O (List.ofFn fun i => decide (i ∈ T)) x
    (∀ y : Fin N → Bool, V.acceptProb O (List.ofFn y) x = multilinearEval (2 * q x.length) β y) ∧
    (∀ S : Finset (Fin N), |β S| ≤ (2 : ℝ) ^ #S) := by
  intro β
  have hdeg := acceptProb_mem_lowDegree V hq O N x
  have heval : ∀ y : Fin N → Bool,
      V.acceptProb O (List.ofFn y) x = multilinearEval (2 * q x.length) β y := by
    intro y
    have hexp := congrFun (eq_sum_subsetMobius_smul_monomial
      (fun y : Fin N → Bool => V.acceptProb O (List.ofFn y) x)) y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp
    rw [hexp, multilinearEval_eq_sum,
      ← sum_filter_add_sum_filter_not Finset.univ (fun S => #S ≤ 2 * q x.length)]
    have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ #S ≤ 2 * q x.length),
        β S * monomial ℝ S y = 0 := by
      refine sum_eq_zero fun S hS => ?_
      have hgt : 2 * q x.length < #S := Nat.lt_of_not_ge (mem_filter.mp hS).2
      dsimp only [β]
      rw [subsetMobius_eq_zero_of_mem_lowDegree hdeg hgt, zero_mul]
    rw [hzero, add_zero]
  refine ⟨heval, fun S => ?_⟩
  by_cases hS : #S ≤ 2 * q x.length
  · have hsup : supNorm (multilinearEval (2 * q x.length) β) ≤ 1 := by
      rw [supNorm_le_iff]
      intro y
      rw [← heval y, abs_of_nonneg (V.acceptProb_nonneg O _ x)]
      exact V.acceptProb_le_one O _ x
    calc |β S| ≤ (2 : ℝ) ^ #S * supNorm (multilinearEval (2 * q x.length) β) :=
          abs_coeff_le_two_pow_card_mul_supNorm β hS
      _ ≤ (2 : ℝ) ^ #S * 1 := mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = (2 : ℝ) ^ #S := mul_one _
  · dsimp only [β]
    rw [subsetMobius_eq_zero_of_mem_lowDegree hdeg (Nat.lt_of_not_ge hS), abs_zero]
    positivity

end Papers.arxiv_2411_00946
