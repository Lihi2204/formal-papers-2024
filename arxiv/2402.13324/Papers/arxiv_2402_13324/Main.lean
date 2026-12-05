module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13324.KretschmerOracle
public import Papers.arxiv_2402_13324.PDOWFToSeparation
public import Papers.arxiv_2402_13324.ShortPRSToPDOWF

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Analysis.Complex.Norm
import Papers.arxiv_2402_13324.PDOWFLanguage

/-!
# Main Theorems (`thm:main` and `thm:maininformal`) and Non-Vacuity Witnesses

Assembles the main oracle separation of Samuel Bouaziz--Ermann and Garazi Muguruza, *"Quantum
Pseudorandomness Cannot Be Shrunk In a Black-Box Way"* (`arXiv:2402.13324`):

* `main_theorem`: **Theorem `thm:main`** (`main.tex:359-363`), establishing that there exists a
  quantum oracle `O` relative to which `λ`-qubit PRSs exist (`ExistsPRS O id`), whereas
  `(c log λ)`-short PRSs do not exist for any `c > 12` (`∀ c : ℝ, 12 < c → ¬ ExistsShortPRS O c`).
* `main_theorem_informal`: **Theorem `thm:maininformal`** (`main.tex:216-221`), stating the same
  oracle separation together with the non-existence of quantum pseudo-deterministic one-way
  functions (`¬ ExistsPDOWF O`).
* Non-degenerate intended-domain non-vacuity witnesses (`nonvacuity_isLogOutput`,
  `nonvacuity_kretschmerPRSGen_bell`, `nonvacuity_promiseBQP_and_promiseQMA`,
  `nonvacuity_existsPRS`).
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Quantum Turing.MultiTapeTM

/-! ### Main oracle separation theorems (`thm:main`, `thm:maininformal`) -/

/-- **Theorem `thm:main` (`main.tex:359-363`)**: there exists a quantum oracle `O` relative to
which `λ`-PRSs exist, but `(c log λ)`-PRSs with `c > 12` do not exist. -/
theorem main_theorem :
    ∃ O : QuantumOracle, ExistsPRS O id ∧ ∀ c : ℝ, 12 < c → ¬ ExistsShortPRS O c := by
  obtain ⟨O, hEq, hPRS⟩ := exists_kretschmer_oracle
  refine ⟨O, hPRS, fun c hc hShort => ?_⟩
  exact promiseBQPOracle_ne_promiseQMAOracle_of_existsPDOWF O
    (existsPDOWF_of_existsShortPRS O hc hShort) (hEq encBits)

/-- **Theorem `thm:maininformal` (`main.tex:216-221`)**: there exists a quantum oracle `O` relative
to which `λ`-PRSs exist, `(c log λ)`-short PRSs (for any `c > 12`) do not exist, and quantum
pseudo-deterministic one-way functions do not exist. -/
theorem main_theorem_informal :
    ∃ O : QuantumOracle,
      ExistsPRS O id ∧ (∀ c : ℝ, 12 < c → ¬ ExistsShortPRS O c) ∧ ¬ ExistsPDOWF O := by
  obtain ⟨O, hEq, hPRS⟩ := exists_kretschmer_oracle
  refine ⟨O, hPRS, fun c hc hShort => ?_, fun hPDOWF => ?_⟩
  · exact promiseBQPOracle_ne_promiseQMAOracle_of_existsPDOWF O
      (existsPDOWF_of_existsShortPRS O hc hShort) (hEq encBits)
  · exact promiseBQPOracle_ne_promiseQMAOracle_of_existsPDOWF O hPDOWF (hEq encBits)

/-! ### Non-degenerate intended-domain non-vacuity witnesses -/

/-- Concrete two-qubit Bell state `(|00⟩ + |11⟩) / √2 : Qubits 2`. -/
private noncomputable def bellState : Qubits 2 :=
  WithLp.toLp 2 fun b =>
    if b 0 = b 1 then ((Real.sqrt 2)⁻¹ : ℂ) else 0

private theorem norm_bellState : ‖bellState‖ = 1 := by
  have hsq : ‖bellState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let b00 : Fin 2 → Bool := fun _ => false
    let b10 : Fin 2 → Bool := fun i => decide (i = 0)
    let b01 : Fin 2 → Bool := fun i => decide (i = 1)
    let b11 : Fin 2 → Bool := fun _ => true
    have heq : (Finset.univ : Finset (Fin 2 → Bool)) = {b00, b10, b01, b11} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : f 0 <;> cases h1 : f 1
      · left; funext i; fin_cases i <;> simp [b00, h0, h1]
      · right; right; left; funext i; fin_cases i <;> simp [b01, h0, h1]
      · right; left; funext i; fin_cases i <;> simp [b10, h0, h1]
      · right; right; right; funext i; fin_cases i <;> simp [b11, h0, h1]
    have hcard : ∑ b : Fin 2 → Bool, ‖bellState.ofLp b‖ ^ 2 =
        ‖bellState.ofLp b00‖ ^ 2 + ‖bellState.ofLp b10‖ ^ 2 +
        ‖bellState.ofLp b01‖ ^ 2 + ‖bellState.ofLp b11‖ ^ 2 := by
      rw [heq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp [b01, b11, funext_iff]
      · simp [b10, b01, b11, funext_iff]
      · simp [b00, b10, b01, b11, funext_iff]
    rw [hcard]
    simp only [bellState, WithLp.ofLp_toLp, b00, b10, b01, b11, ↓reduceIte, Fin.isValue,
      decide_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, decide_false, Bool.true_eq_false,
      Fin.zero_eq_one_iff, Bool.false_eq_true, norm_zero, zero_pow two_ne_zero, add_zero]
    have hsqrt : ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℂ))‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [hsqrt]
    norm_num
  nlinarith [norm_nonneg bellState]

private theorem bellState_ne_ket (b : Fin 2 → Bool) : bellState ≠ ket b := by
  intro h
  have h00 := congrArg (fun v : Qubits 2 => v.ofLp (fun _ => false)) h
  have h11 := congrArg (fun v : Qubits 2 => v.ofLp (fun _ => true)) h
  simp only [bellState, WithLp.ofLp_toLp, ↓reduceIte, ket_apply] at h00 h11
  have hne : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 := by
    have : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact_mod_cast inv_ne_zero this
  by_cases hb : b = fun _ => false
  · subst hb
    have hne1 : (fun _ : Fin 2 => true) ≠ (fun _ => false) := by decide
    rw [ite_eq_right hne1] at h11
    exact hne h11
  · rw [ite_eq_right (Ne.symm hb)] at h00
    exact hne h00

private def nonTrivialPromise : PromiseProblem (List Bool) where
  yes := {s | 2 ≤ s.length ∧ s.headD false = true}
  no := {s | 2 ≤ s.length ∧ s.headD false = false}
  disjoint := by
    rw [Set.disjoint_left]
    rintro s ⟨_, ht⟩ ⟨_, hf⟩
    rw [ht] at hf
    exact Bool.noConfusion hf

private def headBitQPT : QPTAlgorithm where
  width _ := 0
  qWidth _ := 0
  steps _ := 0
  stepOp _ := .noop
  finish p := [p.1.headD false]
  qWidth_le_width _ := le_rfl
  computableInPolyTime_width := ComputableInPolyTime.const 0
  computableInPolyTime_qWidth := ComputableInPolyTime.const 0
  computableInPolyTime_steps := ComputableInPolyTime.const 0
  computableInPolyTime_stepOp := ComputableInPolyTime.const QOp.noop
  computableInPolyTime_finish := by
    have hbit : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.headD false)
        (encPair encBits encBits) encBool :=
      (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.const 0) false).of_enc_eq fun p => by
        cases p.1 <;> rfl
    exact (ComputableInPolyTime.of_finite fun b : Bool => [b]).comp hbit

/-- Non-vacuity of `IsLogOutput`: for `c = 13 > 12`, `n(λ) = ⌊13 log₂ λ⌋` satisfies
`IsLogOutput 13`. -/
theorem nonvacuity_isLogOutput :
    IsLogOutput 13 (fun lam => Nat.floor (13 * Real.logb 2 lam)) :=
  isLogOutput_floor_logb (by norm_num)

/-- Non-vacuity of `QPTStateGenerator.Prepares` on a genuine 2-qubit entangled state: there exists
a unit-norm state family `Ψ` whose `(λ = 2, k = 10)` entry is the entangled Bell state
`(|00⟩ + |11⟩)/√2` (not equal to any computational basis state `|b⟩`) and is cleanly prepared by
`kretschmerPRSGen` relative to `kretschmerOracle kretschmerClassicalOracle Ψ`. -/
theorem nonvacuity_kretschmerPRSGen_bell :
    ∃ (Ψ : StateSpace) (k : Fin 2 → Bool),
      (∀ p : StateIdx, ‖Ψ p‖ = 1) ∧
      (∀ b : Fin 2 → Bool, Ψ ⟨2, k⟩ ≠ ket b) ∧
      kretschmerPRSGen.Prepares (kretschmerOracle kretschmerClassicalOracle Ψ) fun lam k' =>
        castQubits (congrFun kretschmerPRSGen_outQubits lam).symm (Ψ ⟨lam, k'⟩) := by
  let k₀ : Fin 2 → Bool := fun i => i = 0
  let Ψ : StateSpace := fun p =>
    if h : p.1 = 2 then castQubits h.symm bellState else ket fun _ => false
  have hΨ : ∀ p : StateIdx, ‖Ψ p‖ = 1 := fun p => by
    dsimp only [Ψ]
    split_ifs with h
    · rw [LinearIsometryEquiv.norm_map]; exact norm_bellState
    · exact norm_ket _
  refine ⟨Ψ, k₀, hΨ, fun b => ?_, prepares_kretschmerPRSGen kretschmerClassicalOracle Ψ hΨ⟩
  dsimp only [Ψ]
  rw [dite_eq_left rfl, castQubits_refl]
  exact bellState_ne_ket b

/-- Non-vacuity of `PromiseBQP` and `PromiseQMA`: there exists a non-trivial binary promise problem
with nonempty `yes`, nonempty `no`, and nonempty off-promise sets belonging to both
`PromiseBQP encBits` and `PromiseQMA encBits`. -/
theorem nonvacuity_promiseBQP_and_promiseQMA :
    ∃ Q : PromiseProblem (List Bool),
      Q.yes.Nonempty ∧ Q.no.Nonempty ∧ (∃ s, s ∉ Q.yes ∧ s ∉ Q.no) ∧
      Q ∈ PromiseBQP encBits ∧ Q ∈ PromiseQMA encBits := by
  have hbqp : nonTrivialPromise ∈ PromiseBQP encBits := by
    rw [mem_promiseBQPOracle_iff]
    refine ⟨headBitQPT, fun _ => by dsimp [headBitQPT], fun s => ?_⟩
    have hacc : headBitQPT.classicalAcceptProb trivialOracle s =
        if s.headD false = true then 1 else 0 := by
      rw [QPTAlgorithm.classicalAcceptProb_eq, QPTAlgorithm.acceptProb_eq_sum]
      have h0 : headBitQPT.steps s.length = 0 := by dsimp [headBitQPT]
      have hfin : (Finset.univ : Finset (Fin (headBitQPT.steps s.length) → Bool)) =
          {fun i => (h0 ▸ i).elim0} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i
        exact (h0 ▸ i).elim0
      rw [hfin, Finset.sum_singleton]
      have hnorm : ‖headBitQPT.evalBranch trivialOracle s (ket fun _ => false)
          (headBitQPT.steps s.length) (fun i => (h0 ▸ i).elim0)‖ ^ 2 = 1 := by
        have hsum := headBitQPT.sum_norm_sq_evalBranch trivialOracle s
          (ket fun _ => false) (headBitQPT.steps s.length)
        rw [hfin, Finset.sum_singleton, norm_ket, one_pow] at hsum
        exact hsum
      have hhead : (headBitQPT.finish
          (s, List.ofFn (fun i : Fin (headBitQPT.steps s.length) => (h0 ▸ i).elim0))).headD false =
          s.headD false := by
        dsimp [headBitQPT]
      rw [hhead, hnorm]
    constructor
    · rintro ⟨_, ht⟩; rw [encBits_apply, hacc, ht]; norm_num
    · rintro ⟨_, hf⟩; rw [encBits_apply, hacc, hf]; norm_num
  refine ⟨nonTrivialPromise, ⟨[true, false], by simp [nonTrivialPromise]⟩,
    ⟨[false, true], by simp [nonTrivialPromise]⟩, ⟨[true], by simp [nonTrivialPromise]⟩,
    hbqp, promiseBQPOracle_subset_promiseQMAOracle trivialOracle encBits hbqp⟩

/-- Non-vacuity of `ExistsPRS`: there exists a quantum oracle relative to which `λ`-PRSs exist. -/
theorem nonvacuity_existsPRS : ∃ O : QuantumOracle, ExistsPRS O id :=
  let ⟨O, _, hPRS⟩ := exists_kretschmer_oracle
  ⟨O, hPRS⟩

end Papers.arxiv_2402_13324
