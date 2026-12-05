module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Tułowiecki, Łukasz Czerwiński, Konrad
   Deka, Jan Gwinner, Witold Jarnicki, Adam Szady, "Diagonal operator decomposition on
   restricted topologies via enumeration of quantum state subsets", arXiv:2403.02109v1,
   https://arxiv.org/abs/2403.02109v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02109.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Case, Phase-Gate Simplification, and Walsh–Hadamard Inversion

This module formalizes Section 2, Section 5, and Appendix A of arXiv:2403.02109:

- **Wire-signature upper bound** (Lemma `lem:vkt-upper-bound`, `main.tex:149-162`):
  the number of distinct wire signatures achieved in a circuit `Q` is at most `n + #CX(Q)`.
- **Quantum semantics of `{Phase, CX}` circuits** (`main.tex:147`, `main.tex:193`):
  on computational basis state `|b⟩`, `Q` outputs `exp(i α(b)) |f(b)⟩` where `f` is the
  `𝔽₂`-linear isomorphism determined by the final wire signatures and `α(b)` is the sum of
  phase angles at gates with `⟨v_k(t), b⟩ = 1`.
- **Appendix A: Walsh–Hadamard inversion** (`sec:hat-theta`, `main.tex:847-859`):
  the exact matrix identities `M = (1/2)(J - H)`, `(-2^(-n+1) H) M = I - U`, and recovery
  of phase angles `θ_v = -2^(1-n) ∑_b (-1)^(v · b) α_b`.
- **Phase-gate simplification** (Proposition `thm:simplify-phase-gates`, `main.tex:178-197`)
  and **phase-gate count** (Corollary `cor:phase-gate-count`, `main.tex:199-202`).
- **CX-count equivalence and lower bound** (Corollary `cor:cx-lower-bound`, `main.tex:204-212`).
- **Adaptive optimization observations** (Section 5.1, `main.tex:826`).
-/

public section

namespace Papers.arxiv_2403_02109

open Cslib.Quantum Matrix

/-! ### Lemma `lem:vkt-upper-bound`: Counting Achieved Wire Signatures (`main.tex:149-162`) -/

/-- **Lemma `lem:vkt-upper-bound` (`main.tex:149-162`)**:
The number of distinct wire signatures achieved in a `CX`-only circuit `Q` on `n` wires is at
most `n + len(Q)`. -/
theorem achievedSignatures_card_le {n : ℕ} (Q : CXCircuit n) :
    (achievedSignatures Q).card ≤ n + Q.length := by
  induction Q using List.reverseRecOn with
  | nil =>
    have hsub : achievedSignatures ([] : CXCircuit n) ⊆
        Finset.univ.image (stdBasis n) := by
      intro v hv
      rcases mem_achievedSignatures_iff.mp hv with ⟨t, ht, k, rfl⟩
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (wireSignature_zero [] k).symm⟩
    calc (achievedSignatures ([] : CXCircuit n)).card
        ≤ (Finset.univ.image (stdBasis n)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n + ([] : CXCircuit n).length := by simp
  | append_singleton Q g ih =>
    let vNew := wireSignature (Q ++ [g]) (Q.length + 1) g.targ
    have hsub : achievedSignatures (Q ++ [g]) ⊆ insert vNew (achievedSignatures Q) := by
      intro v hv
      rcases mem_achievedSignatures_iff.mp hv with ⟨t, ht, k, rfl⟩
      simp only [List.length_append, List.length_singleton] at ht
      by_cases hle : t ≤ Q.length
      · refine Finset.mem_insert_of_mem (mem_achievedSignatures_iff.mpr ⟨t, hle, k, ?_⟩)
        exact (congrFun (wireSignature_append_left Q [g] hle) k).symm
      · have htEq : t = Q.length + 1 := by omega
        subst htEq
        by_cases hk : k = g.targ
        · subst hk
          exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (mem_achievedSignatures_iff.mpr ⟨Q.length, le_rfl, k, ?_⟩)
          have hstep := congrFun (wireSignature_append_singleton Q g) k
          rw [hstep, applyCXGate_of_ne g _ hk]
    calc (achievedSignatures (Q ++ [g])).card
        ≤ (insert vNew (achievedSignatures Q)).card := Finset.card_le_card hsub
      _ ≤ (achievedSignatures Q).card + 1 := Finset.card_insert_le _ _
      _ ≤ (n + Q.length) + 1 := Nat.add_le_add_right ih 1
      _ = n + (Q ++ [g]).length := by simp [Nat.add_assoc]

/-- **Lemma `lem:vkt-upper-bound` (`{Phase, CX}` form, `main.tex:149-162`)**:
The number of distinct wire signatures achieved in a `{Phase, CX}` circuit `Q` on `n` wires is
at most `n + phaseCXCount Q`. -/
theorem phaseCXAchievedSignatures_card_le {n : ℕ} (Q : PhaseCXCircuit n) :
    (phaseCXAchievedSignatures Q).card ≤ n + phaseCXCount Q := by
  rw [phaseCXAchievedSignatures_eq_toCX, ← phaseCXToCX_length]
  exact achievedSignatures_card_le (phaseCXToCX Q)

/-! ### Quantum Semantics of `{Phase, CX}` Circuits (`main.tex:147`, `main.tex:193`) -/

/-- Accumulated phase angle produced by `Q` on input vector `b ∈ 𝔽₂ⁿ`, starting from wire
signatures `state`. -/
def phaseCXAngleFrom {n : ℕ} (state : Fin n → Fin n → ZMod 2) :
    PhaseCXCircuit n → (Fin n → ZMod 2) → ℝ
  | [], _ => 0
  | .cx g :: rest, b => phaseCXAngleFrom (applyCXGate g state) rest b
  | .phase k θ :: rest, b => (if state k ⬝ᵥ b = 1 then θ else 0) + phaseCXAngleFrom state rest b

/-- Total phase angle applied by `{Phase, CX}` circuit `Q` to computational basis state `b`. -/
def phaseCXTotalAngle {n : ℕ} (Q : PhaseCXCircuit n) (b : Fin n → ZMod 2) : ℝ :=
  phaseCXAngleFrom (stdBasis n) Q b

/-- The computational-basis bitstring obtained by evaluating wire signatures `state` on `b`. -/
def evalStateBitstring {n : ℕ} (state : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) :
    Fin n → Bool :=
  (bitVecEquiv n).symm fun k => state k ⬝ᵥ b

/-- Final computational basis permutation induced by the `CX` skeleton of `Q`. -/
def cxFinalPerm {n : ℕ} (Q : CXCircuit n) : Equiv.Perm (Fin n → Bool) where
  toFun b := evalStateBitstring (wireSignature Q Q.length) (bitVecEquiv n b)
  invFun y := evalStateBitstring (cxCircuitMatrix Q.reverse) (bitVecEquiv n y)
  left_inv b := by
    funext k
    simp only [evalStateBitstring, bitVecEquiv_symm_apply, Equiv.apply_symm_apply]
    have hmat : ∀ i j, wireSignature Q Q.length i j = cxCircuitMatrix Q i j := by
      intro i j
      have h := wireSignature_eq_cxCircuitMatrix Q Q.length
      rw [List.take_length] at h
      exact congrFun (congrFun h i) j
    have heq : (fun i => wireSignature Q Q.length i ⬝ᵥ bitVecEquiv n b) =
        cxCircuitMatrix Q *ᵥ bitVecEquiv n b := by
      funext i
      simp only [Matrix.mulVec, dotProduct, hmat]
    have hval : cxCircuitMatrix Q.reverse k ⬝ᵥ
        (fun i => wireSignature Q Q.length i ⬝ᵥ bitVecEquiv n b) = bitVecEquiv n b k := by
      rw [heq]
      change (cxCircuitMatrix Q.reverse *ᵥ (cxCircuitMatrix Q *ᵥ bitVecEquiv n b)) k = _
      rw [Matrix.mulVec_mulVec, cxCircuitMatrix_reverse_mul, Matrix.one_mulVec]
    rw [hval, bitVecEquiv_apply, Equiv.symm_apply_apply]
  right_inv y := by
    funext k
    simp only [evalStateBitstring, bitVecEquiv_symm_apply, Equiv.apply_symm_apply]
    have hmat : ∀ i j, wireSignature Q Q.length i j = cxCircuitMatrix Q i j := by
      intro i j
      have h := wireSignature_eq_cxCircuitMatrix Q Q.length
      rw [List.take_length] at h
      exact congrFun (congrFun h i) j
    have heq : (fun i => cxCircuitMatrix Q.reverse i ⬝ᵥ bitVecEquiv n y) =
        cxCircuitMatrix Q.reverse *ᵥ bitVecEquiv n y := rfl
    have hval : wireSignature Q Q.length k ⬝ᵥ
        (fun i => cxCircuitMatrix Q.reverse i ⬝ᵥ bitVecEquiv n y) = bitVecEquiv n y k := by
      rw [heq]
      have hrow : wireSignature Q Q.length k = cxCircuitMatrix Q k := funext (hmat k)
      rw [hrow]
      change (cxCircuitMatrix Q *ᵥ (cxCircuitMatrix Q.reverse *ᵥ bitVecEquiv n y)) k = _
      rw [Matrix.mulVec_mulVec, cxCircuitMatrix_mul_reverse, Matrix.one_mulVec]
    rw [hval, bitVecEquiv_apply, Equiv.symm_apply_apply]

theorem evalStateBitstring_stdBasis {n : ℕ} (b : Fin n → Bool) :
    evalStateBitstring (stdBasis n) (bitVecEquiv n b) = b := by
  funext k
  simp [evalStateBitstring, stdBasis_dotProduct]

theorem evalStateBitstring_applyCXGate {n : ℕ} (g : CXGate n)
    (state : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) :
    Function.update (evalStateBitstring state b) g.targ
      (evalStateBitstring state b g.targ ^^ evalStateBitstring state b g.ctrl) =
    evalStateBitstring (applyCXGate g state) b := by
  funext k
  by_cases hk : k = g.targ
  · subst hk
    simp only [Function.update_self, evalStateBitstring, bitVecEquiv_symm_apply, applyCXGate_targ,
      add_dotProduct]
    apply boolEquivZMod2.injective
    rw [boolEquivZMod2_xor, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · simp [Function.update_of_ne hk, evalStateBitstring, applyCXGate_of_ne g state hk]

theorem phaseCXToQuantum_eval_ket_from {n : ℕ} (state : Fin n → Fin n → ZMod 2)
    (Q : PhaseCXCircuit n) (b : Fin n → ZMod 2) :
    (phaseCXToQuantum Q).eval (ket (evalStateBitstring state b)) =
      Complex.exp (Complex.I * phaseCXAngleFrom state Q b) •
        ket (evalStateBitstring (applyCXCircuitFinal state (phaseCXToCX Q)) b) := by
  induction Q generalizing state with
  | nil =>
    simp [phaseCXAngleFrom]
  | cons gate rest ih =>
    cases gate with
    | cx g =>
      simp only [phaseCXToQuantum_cons, Circuit.eval_cons, PhaseCXGate.toPlacedGate_cx,
        placedCX_eval_ket, evalStateBitstring_applyCXGate, phaseCXAngleFrom, phaseCXToCX_cons_cx,
        applyCXCircuitFinal_cons]
      exact ih (applyCXGate g state)
    | phase k θ =>
      simp only [phaseCXToQuantum_cons, Circuit.eval_cons, PhaseCXGate.toPlacedGate_phase,
        placedPhase_eval_ket, map_smul, phaseCXAngleFrom, phaseCXToCX_cons_phase]
      rw [ih state, smul_smul]
      congr 1
      have hbit : evalStateBitstring state b k = true ↔ state k ⬝ᵥ b = 1 := by
        simp only [evalStateBitstring, bitVecEquiv_symm_apply]
        constructor
        · intro h
          have := congrArg boolEquivZMod2 h
          simpa using this
        · intro h
          rw [h]
          exact boolEquivZMod2_symm_one
      by_cases hv : state k ⬝ᵥ b = 1
      · have hbt : evalStateBitstring state b k = true := hbit.mpr hv
        simp only [hv, hbt, ↓reduceIte, Complex.ofReal_add, mul_add, Complex.exp_add]
      · have hbf : evalStateBitstring state b k = false := by
          cases hval : evalStateBitstring state b k
          · rfl
          · exact absurd (hbit.mp hval) hv
        simp [hv, hbf]

/-- **Exact computational-basis semantics (`main.tex:147`, `main.tex:193`)**:
Running a `{Phase, CX}` circuit `Q` on computational basis state `|b⟩` yields
`exp(i · phaseCXTotalAngle Q (bitVecEquiv n b)) • |cxFinalPerm (phaseCXToCX Q) b⟩`. -/
theorem phaseCXToQuantum_run {n : ℕ} (Q : PhaseCXCircuit n) (b : Fin n → Bool) :
    (phaseCXToQuantum Q).run b =
      Complex.exp (Complex.I * phaseCXTotalAngle Q (bitVecEquiv n b)) •
        ket (cxFinalPerm (phaseCXToCX Q) b) := by
  unfold Circuit.run
  have h0 := phaseCXToQuantum_eval_ket_from (stdBasis n) Q (bitVecEquiv n b)
  rw [evalStateBitstring_stdBasis] at h0
  rw [h0]
  simp only [phaseCXTotalAngle, cxFinalPerm, Equiv.coe_fn_mk, wireSignature_length]

theorem circuit_matrix_eq_of_run_eq {n : ℕ} {C₁ C₂ : Circuit n}
    (h : ∀ b : Fin n → Bool, C₁.run b = C₂.run b) : C₁.matrix = C₂.matrix := by
  apply Subtype.ext
  ext y x
  have hrun := congrArg (fun ψ : Qubits n => ψ.ofLp y) (h x)
  simpa [Circuit.run, Circuit.eval, Matrix.mulVec, dotProduct] using hrun

/-! ### Appendix A: Walsh–Hadamard Transform and Angle Computation (`main.tex:847-859`) -/

/-- The Walsh character `χ_v(b) = (-1)^{⟨v, b⟩} ∈ ℝ` on `𝔽₂ⁿ`. -/
def walshChar {n : ℕ} (v b : Fin n → ZMod 2) : ℝ :=
  if v ⬝ᵥ b = 1 then -1 else 1

/-- The integer-valued Walsh character `(-1)^{⟨v, b⟩} ∈ ℤ` on `𝔽₂ⁿ`. -/
def walshSign {n : ℕ} (v b : Fin n → ZMod 2) : ℤ :=
  if v ⬝ᵥ b = 1 then -1 else 1

theorem walshChar_eq_cast {n : ℕ} (v b : Fin n → ZMod 2) :
    walshChar v b = (walshSign v b : ℝ) := by
  unfold walshChar walshSign
  split_ifs <;> norm_num

theorem walshChar_comm {n : ℕ} (v b : Fin n → ZMod 2) : walshChar v b = walshChar b v := by
  simp [walshChar, dotProduct_comm]

theorem walshChar_mul {n : ℕ} (u v b : Fin n → ZMod 2) :
    walshChar u b * walshChar v b = walshChar (u + v) b := by
  simp only [walshChar, add_dotProduct]
  rcases zmod2_eq_zero_or_one (u ⬝ᵥ b) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (v ⬝ᵥ b) with hv | hv <;>
    simp [hu, hv, zmod2_add_self]

theorem walshSign_add_dot {n : ℕ} (v b₁ b₂ : Fin n → ZMod 2) :
    walshSign v (b₁ + b₂) = walshSign v b₁ * walshSign v b₂ := by
  simp only [walshSign, dotProduct_add]
  rcases zmod2_eq_zero_or_one (v ⬝ᵥ b₁) with h₁ | h₁ <;>
    rcases zmod2_eq_zero_or_one (v ⬝ᵥ b₂) with h₂ | h₂ <;>
    simp [h₁, h₂, zmod2_add_self]

theorem sum_walshSign {n : ℕ} (v : Fin n → ZMod 2) :
    ∑ b : Fin n → ZMod 2, walshSign v b = if v = 0 then (2 : ℤ) ^ n else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [walshSign]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ j : Fin n, v j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨j, hj⟩
    have hj1 : v j = 1 := by
      rcases zmod2_eq_zero_or_one (v j) with h0 | h1
      · exact absurd h0 hj
      · exact h1
    have hneg : ∀ b : Fin n → ZMod 2, walshSign v (b + stdBasis n j) = -walshSign v b := by
      intro b
      rw [walshSign_add_dot]
      have hdot : v ⬝ᵥ stdBasis n j = 1 := by rw [dotProduct_stdBasis, hj1]
      simp [walshSign, hdot]
    let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.addRight (stdBasis n j)
    have hsum : ∑ b : Fin n → ZMod 2, walshSign v b =
        ∑ b : Fin n → ZMod 2, walshSign v (e b) :=
      (Equiv.sum_comp e (fun b => walshSign v b)).symm
    have hsum2 : ∑ b : Fin n → ZMod 2, walshSign v (e b) =
        -(∑ b : Fin n → ZMod 2, walshSign v b) := by
      have he : ∀ b, walshSign v (e b) = -walshSign v b := fun b => hneg b
      simp_rw [he, Finset.sum_neg_distrib]
    linarith

theorem sum_walshChar {n : ℕ} (v : Fin n → ZMod 2) :
    ∑ b : Fin n → ZMod 2, walshChar v b = if v = 0 then (2 : ℝ) ^ n else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (sum_walshSign v)
  simp only [Int.cast_sum, ← walshChar_eq_cast] at h
  rw [h]
  split_ifs <;> norm_num

/-- The `2ⁿ × 2ⁿ` Hadamard matrix `H_{v, b} = (-1)^{⟨v, b⟩}` (Appendix A, `main.tex:857`). -/
def hadamardMatrix (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  Matrix.of fun v b => walshChar v b

/-- The `2ⁿ × 2ⁿ` all-ones matrix `J` (Appendix A, `main.tex:857`). -/
def onesMatrix (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  Matrix.of fun _ _ => 1

/-- The `2ⁿ × 2ⁿ` matrix `U` with `U_{i, j} = 1` if `i = 0` and `0` otherwise
(Appendix A, `main.tex:858`). -/
def zeroRowMatrix (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  Matrix.of fun i _ => if i = 0 then 1 else 0

/-- The `2ⁿ × 2ⁿ` parity matrix `M̄_{b, v} = 1` if `⟨b, v⟩ = 1` and `0` otherwise
(Appendix A, `main.tex:855-857`). -/
def parityMatrix (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  Matrix.of fun b v => if b ⬝ᵥ v = 1 then 1 else 0

theorem parityMatrix_eq_half_sub (n : ℕ) :
    parityMatrix n = (1 / 2 : ℝ) • (onesMatrix n - hadamardMatrix n) := by
  ext b v
  simp only [parityMatrix, onesMatrix, hadamardMatrix, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.of_apply, walshChar, smul_eq_mul]
  split_ifs <;> norm_num

theorem hadamardMatrix_mul_self (n : ℕ) :
    hadamardMatrix n * hadamardMatrix n = ((2 : ℝ) ^ n) • (1 : Matrix _ _ ℝ) := by
  ext u v
  simp only [Matrix.mul_apply, hadamardMatrix, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hprod : ∀ b, walshChar u b * walshChar b v = walshChar (u + v) b := fun b => by
    rw [walshChar_comm b v, walshChar_mul]
  simp_rw [hprod]
  rw [sum_walshChar]
  have huv : u + v = 0 ↔ u = v := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
        rcases zmod2_eq_zero_or_one (v i) with hv | hv <;> simp_all
    · rintro rfl
      funext i
      exact zmod2_add_self (u i)
  by_cases h : u = v
  · subst h
    simp [huv.mpr rfl]
  · have hv0 : u + v ≠ 0 := mt huv.mp h
    simp [h, hv0]

theorem hadamardMatrix_mul_ones (n : ℕ) :
    hadamardMatrix n * onesMatrix n = ((2 : ℝ) ^ n) • zeroRowMatrix n := by
  ext u v
  simp only [Matrix.mul_apply, hadamardMatrix, onesMatrix, zeroRowMatrix, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, mul_one]
  rw [sum_walshChar]
  split_ifs <;> ring

/-- **Appendix A matrix identity (`main.tex:857-858`)**:
`-2^{-(n-1)} H · ((1/2)(J - H)) = -U + I`. -/
theorem hadamard_mul_parityMatrix (n : ℕ) :
    (-(2 : ℝ) ^ (-(n : ℤ) + 1)) • (hadamardMatrix n * parityMatrix n) =
      (1 : Matrix _ _ ℝ) - zeroRowMatrix n := by
  rw [parityMatrix_eq_half_sub, Matrix.mul_smul, Matrix.mul_sub, hadamardMatrix_mul_ones,
    hadamardMatrix_mul_self, smul_smul]
  have hcoeff : (-(2 : ℝ) ^ (-(n : ℤ) + 1)) * (1 / 2 : ℝ) * (2 : ℝ) ^ n = -1 := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    rw [zpow_add₀ h2, _root_.zpow_neg, zpow_natCast, zpow_one]
    field_simp [h2]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  calc (-(2 : ℝ) ^ (-(n : ℤ) + 1)) * (1 / 2) *
        ((2 : ℝ) ^ n * zeroRowMatrix n i j - (2 : ℝ) ^ n * (1 : Matrix _ _ ℝ) i j)
      = ((-(2 : ℝ) ^ (-(n : ℤ) + 1)) * (1 / 2) * (2 : ℝ) ^ n) *
        (zeroRowMatrix n i j - (1 : Matrix _ _ ℝ) i j) := by ring
    _ = -1 * (zeroRowMatrix n i j - (1 : Matrix _ _ ℝ) i j) := by rw [hcoeff]
    _ = (1 : Matrix _ _ ℝ) i j - zeroRowMatrix n i j := by ring

/-- The Walsh–Hadamard formula for phase angles `θ_v = -2^{-(n-1)} (H α)_v`
(Appendix A, `main.tex:858`). -/
noncomputable def walshHadamardTheta {n : ℕ} (α : (Fin n → ZMod 2) → ℝ)
    (v : Fin n → ZMod 2) : ℝ :=
  (-(2 : ℝ) ^ (-(n : ℤ) + 1)) * ∑ b : Fin n → ZMod 2, walshChar v b * α b

/-- **Appendix A inversion theorem (`main.tex:851-859`)**:
Given target phases `α` with `α 0 = 0`, setting `θ_v = walshHadamardTheta α v` satisfies
`∑_{v ≠ 0, ⟨v, b⟩ = 1} θ_v = α b` for every `b ∈ 𝔽₂ⁿ`. -/
theorem sum_walshHadamardTheta {n : ℕ} (α : (Fin n → ZMod 2) → ℝ) (h0 : α 0 = 0)
    (b : Fin n → ZMod 2) :
    ∑ v ∈ Finset.univ.filter (· ≠ 0),
        (if v ⬝ᵥ b = 1 then walshHadamardTheta α v else 0) = α b := by
  have hzero : (if (0 : Fin n → ZMod 2) ⬝ᵥ b = 1 then walshHadamardTheta α 0 else 0) = 0 := by
    simp
  have hsumAll : ∑ v ∈ Finset.univ.filter (· ≠ 0),
        (if v ⬝ᵥ b = 1 then walshHadamardTheta α v else 0) =
      ∑ v : Fin n → ZMod 2, (if v ⬝ᵥ b = 1 then walshHadamardTheta α v else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ 0)]
    have hrest : ∑ v ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => ¬x ≠ 0),
        (if v ⬝ᵥ b = 1 then walshHadamardTheta α v else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hv
      subst hv
      exact hzero
    linarith
  rw [hsumAll]
  have hmul : ∑ v : Fin n → ZMod 2, (if v ⬝ᵥ b = 1 then walshHadamardTheta α v else 0) =
      ((parityMatrix n * ((-(2 : ℝ) ^ (-(n : ℤ) + 1)) • hadamardMatrix n)) *ᵥ α) b := by
    change _ = ∑ c : Fin n → ZMod 2,
      (∑ v : Fin n → ZMod 2, parityMatrix n b v *
        ((-(2 : ℝ) ^ (-(n : ℤ) + 1)) * hadamardMatrix n v c)) * α c
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [walshHadamardTheta, parityMatrix, hadamardMatrix, Matrix.of_apply,
      dotProduct_comm b v]
    by_cases hvb : v ⬝ᵥ b = 1
    · simp only [hvb, ↓reduceIte, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    · simp [hvb]
  rw [hmul]
  have hid : parityMatrix n * ((-(2 : ℝ) ^ (-(n : ℤ) + 1)) • hadamardMatrix n) =
      (1 : Matrix _ _ ℝ) - (zeroRowMatrix n)ᵀ := by
    have hT := congrArg Matrix.transpose (hadamard_mul_parityMatrix n)
    have hH : (hadamardMatrix n)ᵀ = hadamardMatrix n := by
      ext i j; simp [hadamardMatrix, walshChar_comm]
    have hP : (parityMatrix n)ᵀ = parityMatrix n := by
      ext i j; simp [parityMatrix, dotProduct_comm]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, hP, hH, Matrix.transpose_sub,
      Matrix.transpose_one] at hT
    rw [Matrix.mul_smul, hT]
  rw [hid, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, zeroRowMatrix,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    h0, sub_zero]

/-! ### Proposition `thm:simplify-phase-gates` & Corollary `cor:phase-gate-count` -/

/-- Total angle accumulated on a given wire signature `v ∈ 𝔽₂ⁿ` across all phase gates of `Q`,
starting from wire signatures `state`. -/
def angleSumForSigFrom {n : ℕ} (state : Fin n → Fin n → ZMod 2) :
    PhaseCXCircuit n → (Fin n → ZMod 2) → ℝ
  | [], _ => 0
  | .cx g :: rest, v => angleSumForSigFrom (applyCXGate g state) rest v
  | .phase k θ :: rest, v =>
    (if state k = v then θ else 0) + angleSumForSigFrom state rest v

/-- Total angle accumulated on signature `v` across all phase gates of `Q`. -/
def angleSumForSig {n : ℕ} (Q : PhaseCXCircuit n) (v : Fin n → ZMod 2) : ℝ :=
  angleSumForSigFrom (stdBasis n) Q v

theorem phaseCXAngleFrom_eq_sum_angleSumForSigFrom {n : ℕ} (state : Fin n → Fin n → ZMod 2)
    (Q : PhaseCXCircuit n) (b : Fin n → ZMod 2) :
    phaseCXAngleFrom state Q b =
      ∑ v : Fin n → ZMod 2, if v ⬝ᵥ b = 1 then angleSumForSigFrom state Q v else 0 := by
  induction Q generalizing state with
  | nil => simp [phaseCXAngleFrom, angleSumForSigFrom]
  | cons gate rest ih =>
    cases gate with
    | cx g =>
      simp only [phaseCXAngleFrom, angleSumForSigFrom]
      exact ih (applyCXGate g state)
    | phase k θ =>
      simp only [phaseCXAngleFrom, angleSumForSigFrom]
      rw [ih state]
      have hterm : (if state k ⬝ᵥ b = 1 then θ else 0) =
          ∑ v : Fin n → ZMod 2, if v ⬝ᵥ b = 1 then (if state k = v then θ else 0) else 0 := by
        have h1 : ∀ v : Fin n → ZMod 2,
            (if v ⬝ᵥ b = 1 then (if state k = v then θ else 0) else 0) =
            if state k = v then (if state k ⬝ᵥ b = 1 then θ else 0) else 0 := by
          intro v
          by_cases hv : state k = v
          · subst hv; simp
          · simp [hv]
        simp_rw [h1]
        simp
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring

/-- Deduplicate phase gates with identical wire signature, summing their angles into the first
occurrence (Proposition `thm:simplify-phase-gates`, `main.tex:178-197`). -/
def simplifyPhaseCXAux {n : ℕ} (total : (Fin n → ZMod 2) → ℝ)
    (state : Fin n → Fin n → ZMod 2) (seen : Finset (Fin n → ZMod 2)) :
    PhaseCXCircuit n → PhaseCXCircuit n
  | [] => []
  | .cx g :: rest => .cx g :: simplifyPhaseCXAux total (applyCXGate g state) seen rest
  | .phase k _ :: rest =>
    let v := state k
    if v ∈ seen then
      simplifyPhaseCXAux total state seen rest
    else
      .phase k (total v) :: simplifyPhaseCXAux total state (insert v seen) rest

/-- Simplified `{Phase, CX}` circuit having at most one phase gate per wire signature. -/
def simplifyPhaseCX {n : ℕ} (Q : PhaseCXCircuit n) : PhaseCXCircuit n :=
  simplifyPhaseCXAux (angleSumForSig Q) (stdBasis n) ∅ Q

/-- The set of wire signatures at which `Q` applies at least one phase gate (from `state`). -/
def phaseSigsFrom {n : ℕ} (state : Fin n → Fin n → ZMod 2) :
    PhaseCXCircuit n → Finset (Fin n → ZMod 2)
  | [] => ∅
  | .cx g :: rest => phaseSigsFrom (applyCXGate g state) rest
  | .phase k _ :: rest => insert (state k) (phaseSigsFrom state rest)

theorem angleSumForSigFrom_eq_zero_of_not_mem {n : ℕ} (state : Fin n → Fin n → ZMod 2)
    (Q : PhaseCXCircuit n) {v : Fin n → ZMod 2} (hv : v ∉ phaseSigsFrom state Q) :
    angleSumForSigFrom state Q v = 0 := by
  induction Q generalizing state with
  | nil => rfl
  | cons gate rest ih =>
    cases gate with
    | cx g => exact ih (applyCXGate g state) hv
    | phase k θ =>
      simp only [phaseSigsFrom, Finset.mem_insert, not_or] at hv
      have hne : state k ≠ v := fun h => hv.1 h.symm
      simp [angleSumForSigFrom, hne, ih state hv.2]

private theorem simplifyPhaseCXAux_toCX {n : ℕ} (total : (Fin n → ZMod 2) → ℝ)
    (state : Fin n → Fin n → ZMod 2) (seen : Finset (Fin n → ZMod 2)) (Q : PhaseCXCircuit n) :
    phaseCXToCX (simplifyPhaseCXAux total state seen Q) = phaseCXToCX Q := by
  induction Q generalizing state seen with
  | nil => rfl
  | cons gate rest ih =>
    cases gate with
    | cx g =>
      simp only [simplifyPhaseCXAux, phaseCXToCX_cons_cx]
      exact congrArg (g :: ·) (ih (applyCXGate g state) seen)
    | phase k θ =>
      simp only [simplifyPhaseCXAux, phaseCXToCX_cons_phase]
      split_ifs
      · exact ih state seen
      · simp [ih state (insert (state k) seen)]

private theorem simplifyPhaseCXAux_angleSum {n : ℕ} (total : (Fin n → ZMod 2) → ℝ)
    (state : Fin n → Fin n → ZMod 2) (seen : Finset (Fin n → ZMod 2)) (Q : PhaseCXCircuit n)
    (v : Fin n → ZMod 2) :
    angleSumForSigFrom state (simplifyPhaseCXAux total state seen Q) v =
      if v ∈ phaseSigsFrom state Q \ seen then total v else 0 := by
  induction Q generalizing state seen with
  | nil => simp [simplifyPhaseCXAux, angleSumForSigFrom, phaseSigsFrom]
  | cons gate rest ih =>
    cases gate with
    | cx g =>
      simp only [simplifyPhaseCXAux, angleSumForSigFrom, phaseSigsFrom]
      exact ih (applyCXGate g state) seen
    | phase k θ =>
      simp only [simplifyPhaseCXAux, phaseSigsFrom]
      by_cases hmem : state k ∈ seen
      · simp only [hmem, ↓reduceIte]
        rw [ih state seen]
        by_cases hv : v = state k
        · subst hv
          simp [Finset.mem_sdiff, hmem]
        · have hs : (v ∈ insert (state k) (phaseSigsFrom state rest) \ seen) ↔
              (v ∈ phaseSigsFrom state rest \ seen) := by
            simp [Finset.mem_sdiff, Finset.mem_insert, hv]
          simp [hs]
      · simp only [hmem, ↓reduceIte, angleSumForSigFrom]
        rw [ih state (insert (state k) seen)]
        by_cases hv : state k = v
        · subst hv
          simp [Finset.mem_sdiff, hmem]
        · have hv' : v ≠ state k := Ne.symm hv
          have hs : (v ∈ insert (state k) (phaseSigsFrom state rest) \ seen) ↔
              (v ∈ phaseSigsFrom state rest \ insert (state k) seen) := by
            simp [Finset.mem_sdiff, Finset.mem_insert, hv']
          simp [hv, hs]

/-- Count of phase gates in `Q` with wire signature `v`, starting from `state`. -/
def phaseCountAtSigFrom {n : ℕ} (state : Fin n → Fin n → ZMod 2) :
    PhaseCXCircuit n → (Fin n → ZMod 2) → ℕ
  | [], _ => 0
  | .cx g :: rest, v => phaseCountAtSigFrom (applyCXGate g state) rest v
  | .phase k _ :: rest, v =>
    (if state k = v then 1 else 0) + phaseCountAtSigFrom state rest v

/-- Count of phase gates in `Q` applied at wire signature `v`. -/
def phaseCountAtSig {n : ℕ} (Q : PhaseCXCircuit n) (v : Fin n → ZMod 2) : ℕ :=
  phaseCountAtSigFrom (stdBasis n) Q v

private theorem simplifyPhaseCXAux_countAtSig {n : ℕ} (total : (Fin n → ZMod 2) → ℝ)
    (state : Fin n → Fin n → ZMod 2) (seen : Finset (Fin n → ZMod 2)) (Q : PhaseCXCircuit n)
    (v : Fin n → ZMod 2) :
    phaseCountAtSigFrom state (simplifyPhaseCXAux total state seen Q) v =
      if v ∈ phaseSigsFrom state Q \ seen then 1 else 0 := by
  induction Q generalizing state seen with
  | nil => simp [simplifyPhaseCXAux, phaseCountAtSigFrom, phaseSigsFrom]
  | cons gate rest ih =>
    cases gate with
    | cx g =>
      simp only [simplifyPhaseCXAux, phaseCountAtSigFrom, phaseSigsFrom]
      exact ih (applyCXGate g state) seen
    | phase k θ =>
      simp only [simplifyPhaseCXAux, phaseSigsFrom]
      by_cases hmem : state k ∈ seen
      · simp only [hmem, ↓reduceIte]
        rw [ih state seen]
        by_cases hv : v = state k
        · subst hv
          simp [Finset.mem_sdiff, hmem]
        · have hs : (v ∈ insert (state k) (phaseSigsFrom state rest) \ seen) ↔
              (v ∈ phaseSigsFrom state rest \ seen) := by
            simp [Finset.mem_sdiff, Finset.mem_insert, hv]
          simp [hs]
      · simp only [hmem, ↓reduceIte, phaseCountAtSigFrom]
        rw [ih state (insert (state k) seen)]
        by_cases hv : state k = v
        · subst hv
          simp [Finset.mem_sdiff, hmem]
        · have hv' : v ≠ state k := Ne.symm hv
          have hs : (v ∈ insert (state k) (phaseSigsFrom state rest) \ seen) ↔
              (v ∈ phaseSigsFrom state rest \ insert (state k) seen) := by
            simp [Finset.mem_sdiff, Finset.mem_insert, hv']
          simp [hv, hs]

theorem phaseGateCount_eq_sum_phaseCountAtSigFrom {n : ℕ} (state : Fin n → Fin n → ZMod 2)
    (Q : PhaseCXCircuit n) :
    phaseGateCount Q = ∑ v : Fin n → ZMod 2, phaseCountAtSigFrom state Q v := by
  induction Q generalizing state with
  | nil => simp [phaseCountAtSigFrom]
  | cons gate rest ih =>
    cases gate with
    | cx g =>
      simp only [phaseGateCount_cons_cx, phaseCountAtSigFrom]
      exact ih (applyCXGate g state)
    | phase k θ =>
      simp only [phaseGateCount_cons_phase, phaseCountAtSigFrom, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [ih state, Nat.add_comm]

theorem phaseCountAtSig_zero {n : ℕ} (Q : PhaseCXCircuit n) :
    phaseCountAtSig Q 0 = 0 := by
  have hgen : ∀ (L : PhaseCXCircuit n) (state : Fin n → Fin n → ZMod 2),
      (∀ k, state k ≠ 0) →
      (∃ P : CXCircuit n, state = wireSignature P P.length) →
      phaseCountAtSigFrom state L 0 = 0 := by
    intro L
    induction L with
    | nil => intros; rfl
    | cons gate rest ih =>
      intro state hne hreach
      cases gate with
      | cx g =>
        rcases hreach with ⟨P, rfl⟩
        have hstep : applyCXGate g (wireSignature P P.length) =
            wireSignature (P ++ [g]) (P ++ [g]).length := by
          rw [List.length_append, List.length_singleton, wireSignature_append_singleton]
        apply ih (applyCXGate g (wireSignature P P.length))
        · intro k
          rw [hstep]
          exact wireSignature_ne_zero _ _ _
        · exact ⟨P ++ [g], hstep⟩
      | phase k θ =>
        simp only [phaseCountAtSigFrom, hne k, ↓reduceIte, zero_add]
        exact ih state hne hreach
  exact hgen Q (stdBasis n) (fun k => stdBasis_ne_zero k)
    ⟨[], (wireSignature_zero_fun []).symm⟩

/-- **Proposition `thm:simplify-phase-gates` (`main.tex:178-197`)**:
For any `{Phase, CX}` circuit `Q`, `simplifyPhaseCX Q` implements the exact same unitary matrix,
has the exact same `CX` gate sequence (hence same `CX` count and topology), and applies at most
one phase gate for each nonzero wire signature `v ∈ 𝔽₂ⁿ \ {0}`. -/
theorem simplify_phase_gates {n : ℕ} (Q : PhaseCXCircuit n) :
    (phaseCXToQuantum (simplifyPhaseCX Q)).matrix = (phaseCXToQuantum Q).matrix ∧
    phaseCXToCX (simplifyPhaseCX Q) = phaseCXToCX Q ∧
    phaseCXCount (simplifyPhaseCX Q) = phaseCXCount Q ∧
    ∀ v : Fin n → ZMod 2, phaseCountAtSig (simplifyPhaseCX Q) v ≤ 1 := by
  have hcx : phaseCXToCX (simplifyPhaseCX Q) = phaseCXToCX Q :=
    simplifyPhaseCXAux_toCX (angleSumForSig Q) (stdBasis n) ∅ Q
  have hcnt : phaseCXCount (simplifyPhaseCX Q) = phaseCXCount Q := by
    rw [← phaseCXToCX_length, ← phaseCXToCX_length, hcx]
  have hangle : ∀ b, phaseCXTotalAngle (simplifyPhaseCX Q) b = phaseCXTotalAngle Q b := by
    intro b
    unfold phaseCXTotalAngle
    rw [phaseCXAngleFrom_eq_sum_angleSumForSigFrom, phaseCXAngleFrom_eq_sum_angleSumForSigFrom]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold simplifyPhaseCX
    rw [simplifyPhaseCXAux_angleSum]
    simp only [Finset.sdiff_empty]
    by_cases hv : v ∈ phaseSigsFrom (stdBasis n) Q
    · simp [hv, angleSumForSig]
    · simp [hv, angleSumForSigFrom_eq_zero_of_not_mem (stdBasis n) Q hv]
  refine ⟨?_, hcx, hcnt, ?_⟩
  · apply circuit_matrix_eq_of_run_eq
    intro b
    rw [phaseCXToQuantum_run, phaseCXToQuantum_run, hcx, hangle]
  · intro v
    unfold phaseCountAtSig simplifyPhaseCX
    rw [simplifyPhaseCXAux_countAtSig]
    split_ifs <;> omega

/-- **Corollary `cor:phase-gate-count` (Part 1, `main.tex:199-200`)**:
Any circuit constructed by Proposition `thm:simplify-phase-gates` uses at most `2ⁿ - 1` phase
gates. -/
theorem phaseGateCount_simplifyPhaseCX_le {n : ℕ} (Q : PhaseCXCircuit n) :
    phaseGateCount (simplifyPhaseCX Q) ≤ 2 ^ n - 1 := by
  rw [phaseGateCount_eq_sum_phaseCountAtSigFrom (stdBasis n)]
  have hzero : phaseCountAtSigFrom (stdBasis n) (simplifyPhaseCX Q) 0 = 0 :=
    phaseCountAtSig_zero (simplifyPhaseCX Q)
  have hsplit : ∑ v : Fin n → ZMod 2, phaseCountAtSigFrom (stdBasis n) (simplifyPhaseCX Q) v =
      ∑ v ∈ Finset.univ.filter (· ≠ 0),
        phaseCountAtSigFrom (stdBasis n) (simplifyPhaseCX Q) v := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ 0)]
    have hr : ∑ v ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => ¬x ≠ 0),
        phaseCountAtSigFrom (stdBasis n) (simplifyPhaseCX Q) v = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hv
      subst hv
      exact hzero
    omega
  rw [hsplit]
  have hle : ∑ v ∈ Finset.univ.filter (· ≠ 0),
      phaseCountAtSigFrom (stdBasis n) (simplifyPhaseCX Q) v ≤
      ∑ _v ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => x ≠ 0), 1 :=
    Finset.sum_le_sum fun v _ => (simplify_phase_gates Q).2.2.2 v
  calc ∑ v ∈ Finset.univ.filter (· ≠ 0),
        phaseCountAtSigFrom (stdBasis n) (simplifyPhaseCX Q) v
      ≤ (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ≠ 0)).card := by simpa using hle
    _ = 2 ^ n - 1 := by
      have hcard : (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ≠ 0)).card =
          (Finset.univ.erase (0 : Fin n → ZMod 2)).card := by
        congr 1; ext x; simp [Finset.mem_erase]
      rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp

/-! ### Simplifying Generic Parameterized Circuits & Necessity of All `2ⁿ - 1` Signatures -/

/-- Deduplicate phase slots in a generic circuit skeleton, keeping at most one slot per
wire signature. -/
def simplifyGenericAux {n : ℕ} (state : Fin n → Fin n → ZMod 2)
    (seen : Finset (Fin n → ZMod 2)) : GenericCircuit n → GenericCircuit n
  | [] => []
  | .cx g :: rest => .cx g :: simplifyGenericAux (applyCXGate g state) seen rest
  | .phase k :: rest =>
    let v := state k
    if v ∈ seen then
      simplifyGenericAux state seen rest
    else
      .phase k :: simplifyGenericAux state (insert v seen) rest

/-- Simplified generic circuit skeleton with at most one phase slot per wire signature. -/
def simplifyGeneric {n : ℕ} (Q : GenericCircuit n) : GenericCircuit n :=
  simplifyGenericAux (stdBasis n) ∅ Q

/-- The wire signatures at which a generic circuit skeleton `Q` places phase slots. -/
def genericPhaseSigsFrom {n : ℕ} (state : Fin n → Fin n → ZMod 2) :
    GenericCircuit n → Finset (Fin n → ZMod 2)
  | [] => ∅
  | .cx g :: rest => genericPhaseSigsFrom (applyCXGate g state) rest
  | .phase k :: rest => insert (state k) (genericPhaseSigsFrom state rest)

/-- The set of wire signatures carrying at least one phase slot in `Q`. -/
def genericPhaseSigs {n : ℕ} (Q : GenericCircuit n) : Finset (Fin n → ZMod 2) :=
  genericPhaseSigsFrom (stdBasis n) Q

private theorem phaseSigsFrom_instantiate {n : ℕ} (state : Fin n → Fin n → ZMod 2)
    (Q : GenericCircuit n) (θ : Fin (genericPhaseCount Q) → ℝ) :
    phaseSigsFrom state (instantiateGeneric Q θ) = genericPhaseSigsFrom state Q := by
  induction Q generalizing state with
  | nil => simp [phaseSigsFrom, genericPhaseSigsFrom]
  | cons gate rest ih =>
    cases gate with
    | cx g =>
      simp only [instantiateGeneric_cons_cx, phaseSigsFrom, genericPhaseSigsFrom]
      exact ih (applyCXGate g state) θ
    | phase k =>
      simp only [instantiateGeneric_cons_phase, phaseSigsFrom, genericPhaseSigsFrom, ih]

/-- Every wire signature carrying a phase slot in `Q` belongs to
`achievedSignatures (genericToCX Q)`. -/
theorem genericPhaseSigs_subset_achieved {n : ℕ} (Q : GenericCircuit n) :
    genericPhaseSigs Q ⊆ achievedSignatures (genericToCX Q) := by
  have hgen : ∀ (P : CXCircuit n) (L : GenericCircuit n),
      genericPhaseSigsFrom (wireSignature P P.length) L ⊆
        achievedSignatures (P ++ genericToCX L) := by
    intro P L
    induction L generalizing P with
    | nil => simp [genericPhaseSigsFrom]
    | cons gate rest ih =>
      cases gate with
      | cx g =>
        simp only [genericPhaseSigsFrom, genericToCX_cons_cx]
        have hstep : applyCXGate g (wireSignature P P.length) =
            wireSignature (P ++ [g]) (P ++ [g]).length := by
          rw [List.length_append, List.length_singleton, wireSignature_append_singleton]
        have happ : P ++ g :: genericToCX rest = (P ++ [g]) ++ genericToCX rest := by simp
        rw [hstep, happ]
        exact ih (P ++ [g])
      | phase k =>
        simp only [genericPhaseSigsFrom, genericToCX_cons_phase]
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · refine mem_achievedSignatures_iff.mpr ⟨P.length, ?_, k, ?_⟩
          · simp
          · exact congrFun (wireSignature_append_left P (genericToCX rest) le_rfl) k
        · exact ih P hv
  have h0 := hgen [] Q
  rw [List.length_nil, wireSignature_zero_fun, List.nil_append] at h0
  exact h0

/-- **Key Walsh–Hadamard obstruction**: If a nonzero signature `w ∈ 𝔽₂ⁿ \ {0}` has no phase gate
in `Q`, then `Q` cannot realize all diagonal operators (even up to arbitrary global phase and
arbitrary computational-basis permutation). -/
theorem mem_genericPhaseSigs_of_upToPerm {n : ℕ} {Q : GenericCircuit n}
    (hQ : IsGenericDiagonalUpToPerm Q) {w : Fin n → ZMod 2} (hw : w ≠ 0) :
    w ∈ genericPhaseSigs Q := by
  by_contra hwNot
  rcases isGenericDiagonalUpToPerm_iff.mp hQ with ⟨f, hf⟩
  have hex : ∃ j : Fin n, w j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (funext hall)
  rcases hex with ⟨j, hj⟩
  have hj1 : w j = 1 := by
    rcases zmod2_eq_zero_or_one (w j) with h0 | h1
    · exact absurd h0 hj
    · exact h1
  let b₀ : Fin n → Bool := (bitVecEquiv n).symm (stdBasis n j)
  let α : (Fin n → Bool) → ℝ := fun b => if b = b₀ then Real.pi / 2 else 0
  rcases hf α with ⟨θ, φ, hrun⟩
  have hphaseEq : ∀ b : Fin n → Bool,
      Complex.exp (Complex.I * (φ + α b)) =
        Complex.exp (Complex.I * phaseCXTotalAngle (instantiateGeneric Q θ) (bitVecEquiv n b)) := by
    intro b
    have h1 := hrun b
    rw [phaseCXToQuantum_run] at h1
    have hperm : cxFinalPerm (phaseCXToCX (instantiateGeneric Q θ)) b = f b := by
      by_contra hne
      have hcoord := congrArg (fun ψ : Qubits n => ψ.ofLp (f b)) h1
      have hne' : f b ≠ cxFinalPerm (phaseCXToCX (instantiateGeneric Q θ)) b := Ne.symm hne
      simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one,
        hne', mul_zero] at hcoord
      exact Complex.exp_ne_zero _ hcoord.symm
    rw [hperm] at h1
    have hcoord := congrArg (fun ψ : Qubits n => ψ.ofLp (f b)) h1
    simpa [PiLp.smul_apply, smul_eq_mul, ket_apply] using hcoord.symm
  have hprodEq : ∏ b : Fin n → ZMod 2,
      (Complex.exp (Complex.I * (φ + α ((bitVecEquiv n).symm b)))) ^ (walshSign w b) =
      ∏ b : Fin n → ZMod 2,
        (Complex.exp (Complex.I * phaseCXTotalAngle (instantiateGeneric Q θ) b)) ^
          (walshSign w b) := by
    refine Finset.prod_congr rfl fun b _ => ?_
    have hb := hphaseEq ((bitVecEquiv n).symm b)
    simp only [Equiv.apply_symm_apply] at hb
    rw [hb]
  have hLHS : ∏ b : Fin n → ZMod 2,
      (Complex.exp (Complex.I * (φ + α ((bitVecEquiv n).symm b)))) ^ (walshSign w b) =
      Complex.exp (-(Complex.I * (Real.pi / 2))) := by
    have hexp : ∀ b : Fin n → ZMod 2,
        (Complex.exp (Complex.I * (φ + α ((bitVecEquiv n).symm b)))) ^ (walshSign w b) =
          Complex.exp (Complex.I * (((walshChar w b * φ +
            walshChar w b * α ((bitVecEquiv n).symm b)) : ℝ) : ℂ)) := by
      intro b
      rw [← Complex.exp_int_mul, walshChar_eq_cast]
      congr 1
      push_cast
      ring
    simp_rw [hexp, ← Complex.exp_sum]
    congr 1
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_walshChar]
    simp only [hw, ↓reduceIte, zero_mul, zero_add]
    have hsumα : ∑ b : Fin n → ZMod 2, walshChar w b * α ((bitVecEquiv n).symm b) =
        -(Real.pi / 2) := by
      have hterm : ∀ b : Fin n → ZMod 2,
          walshChar w b * α ((bitVecEquiv n).symm b) =
            if b = stdBasis n j then walshChar w (stdBasis n j) * (Real.pi / 2) else 0 := by
        intro b
        by_cases hb : b = stdBasis n j
        · subst hb
          simp [α, b₀]
        · have hb' : (bitVecEquiv n).symm b ≠ b₀ := fun h => hb ((bitVecEquiv n).symm.injective h)
          simp [α, hb, hb']
      simp_rw [hterm]
      simp [walshChar, dotProduct_stdBasis, hj1]
    rw [hsumα]
    push_cast
    ring
  have hRHS : ∏ b : Fin n → ZMod 2,
      (Complex.exp (Complex.I * phaseCXTotalAngle (instantiateGeneric Q θ) b)) ^
        (walshSign w b) = 1 := by
    have hexp : ∀ b : Fin n → ZMod 2,
        (Complex.exp (Complex.I * phaseCXTotalAngle (instantiateGeneric Q θ) b)) ^
          (walshSign w b) =
        Complex.exp (Complex.I *
          (((walshChar w b * phaseCXTotalAngle (instantiateGeneric Q θ) b) : ℝ) : ℂ)) := by
      intro b
      rw [← Complex.exp_int_mul, walshChar_eq_cast]
      congr 1
      push_cast
      ring
    simp_rw [hexp, ← Complex.exp_sum]
    suffices h0 : ∑ b : Fin n → ZMod 2,
        Complex.I * (((walshChar w b * phaseCXTotalAngle (instantiateGeneric Q θ) b) : ℝ) : ℂ) =
          0 by
      rw [h0, Complex.exp_zero]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    suffices hR : ∑ b : Fin n → ZMod 2,
        walshChar w b * phaseCXTotalAngle (instantiateGeneric Q θ) b = 0 by
      simp [hR]
    simp only [phaseCXTotalAngle, phaseCXAngleFrom_eq_sum_angleSumForSigFrom, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hvw : v = w
    · subst hvw
      have hnot : v ∉ phaseSigsFrom (stdBasis n) (instantiateGeneric Q θ) := by
        rwa [phaseSigsFrom_instantiate]
      have hz := angleSumForSigFrom_eq_zero_of_not_mem (stdBasis n) (instantiateGeneric Q θ) hnot
      simp [hz]
    · have hinner : ∀ b : Fin n → ZMod 2,
          walshChar w b *
            (if v ⬝ᵥ b = 1 then angleSumForSigFrom (stdBasis n) (instantiateGeneric Q θ) v else 0) =
          ((1 / 2 : ℝ) * angleSumForSigFrom (stdBasis n) (instantiateGeneric Q θ) v) *
            (walshChar w b - walshChar (w + v) b) := by
        intro b
        rw [← walshChar_mul]
        unfold walshChar
        split_ifs <;> ring
      simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_walshChar]
      have hadd : w + v ≠ 0 := by
        intro h0
        apply hvw
        funext i
        have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        rcases zmod2_eq_zero_or_one (w i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (v i) with h2 | h2 <;> simp_all
      simp [hw, hadd]
  rw [hLHS, hRHS] at hprodEq
  have hne : Complex.exp (-(Complex.I * (Real.pi / 2))) ≠ 1 := by
    rw [Complex.exp_neg, mul_comm Complex.I, Complex.exp_mul_I,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  exact hne hprodEq

/-- Every generic diagonal circuit (exact or up to basis permutation) has at least `2ⁿ - 1`
phase gates. -/
theorem genericPhaseCount_ge_of_upToPerm {n : ℕ} {Q : GenericCircuit n}
    (hQ : IsGenericDiagonalUpToPerm Q) : 2 ^ n - 1 ≤ genericPhaseCount Q := by
  have hcard : (genericPhaseSigs Q).card ≤ genericPhaseCount Q := by
    have hgen : ∀ (state : Fin n → Fin n → ZMod 2) (L : GenericCircuit n),
        (genericPhaseSigsFrom state L).card ≤ genericPhaseCount L := by
      intro state L
      induction L generalizing state with
      | nil => simp [genericPhaseSigsFrom]
      | cons gate rest ih =>
        cases gate with
        | cx g => exact ih (applyCXGate g state)
        | phase k =>
          simp only [genericPhaseSigsFrom, genericPhaseCount_cons_phase]
          exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (ih state) 1)
    exact hgen (stdBasis n) Q
  have hsub : Finset.univ.filter (fun v : Fin n → ZMod 2 => v ≠ 0) ⊆ genericPhaseSigs Q := by
    intro v hv
    exact mem_genericPhaseSigs_of_upToPerm hQ (Finset.mem_filter.mp hv).2
  have hnz : (Finset.univ.filter (fun v : Fin n → ZMod 2 => v ≠ 0)).card = 2 ^ n - 1 := by
    have h1 : Finset.univ.filter (fun v : Fin n → ZMod 2 => v ≠ 0) =
        Finset.univ.erase (0 : Fin n → ZMod 2) := by
      ext x; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  exact hnz ▸ le_trans (Finset.card_le_card hsub) hcard

private theorem simplifyGenericAux_instantiate {n : ℕ} (total : (Fin n → ZMod 2) → ℝ)
    (state : Fin n → Fin n → ZMod 2) (seen : Finset (Fin n → ZMod 2)) (Q : GenericCircuit n)
    (θ : Fin (genericPhaseCount Q) → ℝ) :
    ∃ ψ : Fin (genericPhaseCount (simplifyGenericAux state seen Q)) → ℝ,
      instantiateGeneric (simplifyGenericAux state seen Q) ψ =
        simplifyPhaseCXAux total state seen (instantiateGeneric Q θ) := by
  induction Q generalizing state seen with
  | nil =>
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    simp only [simplifyGenericAux, instantiateGeneric_nil, simplifyPhaseCXAux]
  | cons gate rest ih =>
    cases gate with
    | cx g =>
      have hsimp : simplifyGenericAux state seen (.cx g :: rest) =
          .cx g :: simplifyGenericAux (applyCXGate g state) seen rest := rfl
      rw [hsimp]
      rcases ih (applyCXGate g state) seen θ with ⟨ψ, hψ⟩
      refine ⟨ψ, ?_⟩
      trans (.cx g :: instantiateGeneric (simplifyGenericAux (applyCXGate g state) seen rest) ψ)
      · exact instantiateGeneric_cons_cx g _ ψ
      · rw [instantiateGeneric_cons_cx g rest θ, simplifyPhaseCXAux, hψ]
    | phase k =>
      by_cases hmem : state k ∈ seen
      · have hsimp : simplifyGenericAux state seen (.phase k :: rest) =
            simplifyGenericAux state seen rest := by
          simp [simplifyGenericAux, hmem]
        rw [hsimp]
        simp only [instantiateGeneric_cons_phase, simplifyPhaseCXAux, hmem, ↓reduceIte]
        exact ih state seen (fun i => θ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      · have hsimp : simplifyGenericAux state seen (.phase k :: rest) =
            .phase k :: simplifyGenericAux state (insert (state k) seen) rest := by
          simp [simplifyGenericAux, hmem]
        rw [hsimp]
        simp only [instantiateGeneric_cons_phase, simplifyPhaseCXAux, hmem, ↓reduceIte]
        rcases ih state (insert (state k) seen)
            (fun i => θ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) with ⟨ψ, hψ⟩
        let ψ' : Fin (genericPhaseCount
            (.phase k :: simplifyGenericAux state (insert (state k) seen) rest)) → ℝ :=
          fun i => if h0 : i.1 = 0 then total (state k) else ψ ⟨i.1 - 1, by
            have hi := i.2
            simp only [genericPhaseCount_cons_phase] at hi
            omega⟩
        refine ⟨ψ', ?_⟩
        have hhead : ψ' ⟨0, Nat.succ_pos _⟩ = total (state k) := by
          dsimp only [ψ']
          simp only [↓reduceDIte]
        have hfun : (fun i : Fin (genericPhaseCount
              (simplifyGenericAux state (insert (state k) seen) rest)) =>
              ψ' ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) = ψ := by
          funext i
          dsimp only [ψ']
          have hne : i.1 + 1 ≠ 0 := Nat.succ_ne_zero i.1
          simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
        rw [hhead, hfun, hψ]

/-- **Corollary `cor:phase-gate-count` (Part 2, `main.tex:201-202`)**:
Applying Proposition `thm:simplify-phase-gates` to a generic diagonal circuit `Q` yields an
equivalent generic diagonal circuit `simplifyGeneric Q` with the same `CX` gates and
**exactly** `2ⁿ - 1` phase gates. -/
theorem simplifyGeneric_isGenericDiagonal_and_phaseCount {n : ℕ} {Q : GenericCircuit n}
    (hQ : IsGenericDiagonalCircuit Q) :
    IsGenericDiagonalCircuit (simplifyGeneric Q) ∧
    genericToCX (simplifyGeneric Q) = genericToCX Q ∧
    genericPhaseCount (simplifyGeneric Q) = 2 ^ n - 1 := by
  have hdiag : IsGenericDiagonalCircuit (simplifyGeneric Q) := by
    rw [isGenericDiagonalCircuit_iff]
    intro α
    rcases isGenericDiagonalCircuit_iff.mp hQ α with ⟨θ, φ, hM⟩
    rcases simplifyGenericAux_instantiate (angleSumForSig (instantiateGeneric Q θ))
        (stdBasis n) ∅ Q θ with ⟨ψ, hψ⟩
    refine ⟨ψ, φ, ?_⟩
    have hEq : instantiateGeneric (simplifyGeneric Q) ψ =
        simplifyPhaseCX (instantiateGeneric Q θ) := hψ
    rw [hEq, (simplify_phase_gates (instantiateGeneric Q θ)).1, hM]
  have hcx : genericToCX (simplifyGeneric Q) = genericToCX Q := by
    have h0 : Fin (genericPhaseCount Q) → ℝ := fun _ => 0
    rcases simplifyGenericAux_instantiate (angleSumForSig (instantiateGeneric Q h0))
        (stdBasis n) ∅ Q h0 with ⟨ψ, hψ⟩
    have h1 := (simplify_phase_gates (instantiateGeneric Q h0)).2.1
    change genericToCX (simplifyGenericAux (stdBasis n) ∅ Q) = genericToCX Q
    rw [← instantiateGeneric_toCX (simplifyGenericAux (stdBasis n) ∅ Q) ψ, hψ]
    simpa [simplifyPhaseCX] using h1
  have hle : genericPhaseCount (simplifyGeneric Q) ≤ 2 ^ n - 1 := by
    have h0 : Fin (genericPhaseCount Q) → ℝ := fun _ => 0
    rcases simplifyGenericAux_instantiate (angleSumForSig (instantiateGeneric Q h0))
        (stdBasis n) ∅ Q h0 with ⟨ψ, hψ⟩
    change genericPhaseCount (simplifyGenericAux (stdBasis n) ∅ Q) ≤ 2 ^ n - 1
    rw [← instantiateGeneric_phaseCount (simplifyGenericAux (stdBasis n) ∅ Q) ψ, hψ]
    exact phaseGateCount_simplifyPhaseCX_le (instantiateGeneric Q h0)
  have hge : 2 ^ n - 1 ≤ genericPhaseCount (simplifyGeneric Q) :=
    genericPhaseCount_ge_of_upToPerm hdiag.upToPerm
  exact ⟨hdiag, hcx, le_antisymm hle hge⟩

/-! ### Corollary `cor:cx-lower-bound`: Enumeration Equivalence & `2ⁿ - n - 1` Lower Bound -/

/-- Every generic diagonal circuit (exact or up to basis permutation) enumerates all nonzero
vectors in `𝔽₂ⁿ` via its `CX` skeleton. -/
theorem enumeratesNonzero_of_upToPerm {n : ℕ} {Q : GenericCircuit n}
    (hQ : IsGenericDiagonalUpToPerm Q) : EnumeratesNonzero (genericToCX Q) := by
  rw [enumeratesNonzero_iff]
  intro v hv
  exact genericPhaseSigs_subset_achieved Q (mem_genericPhaseSigs_of_upToPerm hQ hv)

/-- **Corollary `cor:cx-lower-bound` (lower bound, `main.tex:204-212`)**:
Any `CX` circuit enumerating `𝔽₂ⁿ \ {0}` has at least `2ⁿ - n - 1` `CX` gates. -/
theorem cxCount_ge_of_enumeratesNonzero {n : ℕ} {Q : CXCircuit n}
    (hQ : EnumeratesNonzero Q) : 2 ^ n - n - 1 ≤ Q.length := by
  have hsub : Finset.univ.filter (fun v : Fin n → ZMod 2 => v ≠ 0) ⊆ achievedSignatures Q := by
    intro v hv
    exact enumeratesNonzero_iff.mp hQ v (Finset.mem_filter.mp hv).2
  have hnz : (Finset.univ.filter (fun v : Fin n → ZMod 2 => v ≠ 0)).card = 2 ^ n - 1 := by
    have h1 : Finset.univ.filter (fun v : Fin n → ZMod 2 => v ≠ 0) =
        Finset.univ.erase (0 : Fin n → ZMod 2) := by
      ext x; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  have hle1 : 2 ^ n - 1 ≤ (achievedSignatures Q).card := hnz ▸ Finset.card_le_card hsub
  have hle2 : (achievedSignatures Q).card ≤ n + Q.length := achievedSignatures_card_le Q
  omega

/-- Every generic diagonal circuit (exact or up to basis permutation) has at least `2ⁿ - n - 1`
`CX` gates. -/
theorem cxCount_ge_of_isGenericDiagonalUpToPerm {n : ℕ} {Q : GenericCircuit n}
    (hQ : IsGenericDiagonalUpToPerm Q) : 2 ^ n - n - 1 ≤ genericCXCount Q := by
  rw [← genericToCX_length]
  exact cxCount_ge_of_enumeratesNonzero (enumeratesNonzero_of_upToPerm hQ)

/-- Insert one phase-gate slot for every wire at every time step of a `CX` circuit `Q`,
then deduplicate so each achieved wire signature gets exactly one phase slot. -/
def genericFromCXAux {n : ℕ} : CXCircuit n → GenericCircuit n
  | [] => (List.finRange n).map GenericGate.phase
  | g :: rest => ((List.finRange n).map GenericGate.phase) ++ (.cx g :: genericFromCXAux rest)

/-- Given any `CX` circuit `Q`, build a generic circuit with the same `CX` gates and one phase
slot at the first occurrence of every achieved wire signature. -/
def genericOfCX {n : ℕ} (Q : CXCircuit n) : GenericCircuit n :=
  simplifyGeneric (genericFromCXAux Q)

private theorem genericFromCXAux_toCX {n : ℕ} (Q : CXCircuit n) :
    genericToCX (genericFromCXAux Q) = Q := by
  have hmap : ∀ (l : List (Fin n)) (R : GenericCircuit n),
      genericToCX (l.map GenericGate.phase ++ R) = genericToCX R := by
    intro l R
    induction l with
    | nil => rfl
    | cons k rest ih => simp [ih]
  induction Q with
  | nil => simpa [genericFromCXAux] using hmap (List.finRange n) []
  | cons g rest ih =>
    simp only [genericFromCXAux, hmap, genericToCX_cons_cx, ih]

private theorem genericPhaseSigsFrom_map_phase {n : ℕ} (state : Fin n → Fin n → ZMod 2)
    (l : List (Fin n)) (R : GenericCircuit n) :
    genericPhaseSigsFrom state (l.map GenericGate.phase ++ R) =
      (l.map state).toFinset ∪ genericPhaseSigsFrom state R := by
  induction l with
  | nil => simp
  | cons k rest ih =>
    simp only [List.map_cons, List.cons_append, genericPhaseSigsFrom, ih, List.toFinset_cons]
    ext v; simp

private theorem genericPhaseSigsFrom_genericFromCXAux {n : ℕ} (Q : CXCircuit n) :
    achievedSignatures Q ⊆ genericPhaseSigs (genericFromCXAux Q) := by
  have hgen : ∀ (P R : CXCircuit n),
      ∀ t ≤ R.length, ∀ k : Fin n,
        applyCXCircuit R (wireSignature P P.length) t k ∈
          genericPhaseSigsFrom (wireSignature P P.length) (genericFromCXAux R) := by
    intro P R
    induction R generalizing P with
    | nil =>
      intro t ht k
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      have h := genericPhaseSigsFrom_map_phase (wireSignature P P.length) (List.finRange n) []
      simp only [List.append_nil] at h
      simp only [genericFromCXAux, h, applyCXCircuit_zero, Finset.mem_union, List.mem_toFinset,
        List.mem_map, List.mem_finRange, true_and]
      exact Or.inl ⟨k, rfl⟩
    | cons g rest ih =>
      intro t ht k
      simp only [genericFromCXAux, genericPhaseSigsFrom_map_phase, genericPhaseSigsFrom,
        Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
      cases t with
      | zero =>
        rw [applyCXCircuit_zero]
        exact Or.inl ⟨k, rfl⟩
      | succ t =>
        right
        have hstep : applyCXGate g (wireSignature P P.length) =
            wireSignature (P ++ [g]) (P ++ [g]).length := by
          rw [List.length_append, List.length_singleton, wireSignature_append_singleton]
        rw [hstep, applyCXCircuit_cons_succ, hstep]
        exact ih (P ++ [g]) t (Nat.le_of_succ_le_succ ht) k
  intro v hv
  rcases mem_achievedSignatures_iff.mp hv with ⟨t, ht, k, rfl⟩
  have h0 := hgen [] Q t ht k
  rw [List.length_nil, wireSignature_zero_fun] at h0
  rw [wireSignature_eq_applyCXCircuit]
  exact h0

/-- Every `CX` circuit `Q` enumerating `𝔽₂ⁿ \ {0}` lifts to a generic diagonal circuit up to
state permutation with the exact same `CX` gates and `2ⁿ - 1` phase gates. -/
theorem genericOfCX_isGenericDiagonalUpToPerm {n : ℕ} {Q : CXCircuit n}
    (hQ : EnumeratesNonzero Q) :
    IsGenericDiagonalUpToPerm (genericOfCX Q) ∧
    genericToCX (genericOfCX Q) = Q ∧
    genericCXCount (genericOfCX Q) = Q.length := by
  have hcx0 : genericToCX (genericFromCXAux Q) = Q := genericFromCXAux_toCX Q
  have hcx : genericToCX (genericOfCX Q) = Q := by
    have h0 : Fin (genericPhaseCount (genericFromCXAux Q)) → ℝ := fun _ => 0
    rcases simplifyGenericAux_instantiate
        (angleSumForSig (instantiateGeneric (genericFromCXAux Q) h0))
        (stdBasis n) ∅ (genericFromCXAux Q) h0 with ⟨ψ, hψ⟩
    have h1 := (simplify_phase_gates (instantiateGeneric (genericFromCXAux Q) h0)).2.1
    change genericToCX (simplifyGenericAux (stdBasis n) ∅ (genericFromCXAux Q)) = Q
    rw [← instantiateGeneric_toCX (simplifyGenericAux (stdBasis n) ∅ (genericFromCXAux Q)) ψ, hψ]
    simpa [simplifyPhaseCX, hcx0] using h1
  refine ⟨?_, hcx, by rw [← genericToCX_length, hcx]⟩
  rw [isGenericDiagonalUpToPerm_iff]
  refine ⟨cxFinalPerm Q, fun α => ?_⟩
  let α₀ : (Fin n → ZMod 2) → ℝ := fun b => α ((bitVecEquiv n).symm b) - α ((bitVecEquiv n).symm 0)
  have hα0 : α₀ 0 = 0 := sub_self _
  let total : (Fin n → ZMod 2) → ℝ := fun v => if v = 0 then 0 else walshHadamardTheta α₀ v
  have hzero : Fin (genericPhaseCount (genericFromCXAux Q)) → ℝ := fun _ => 0
  rcases simplifyGenericAux_instantiate total (stdBasis n) ∅ (genericFromCXAux Q) hzero with
    ⟨ψ, hψ⟩
  refine ⟨ψ, -α ((bitVecEquiv n).symm 0), fun b => ?_⟩
  have hinst : instantiateGeneric (genericOfCX Q) ψ =
      simplifyPhaseCXAux total (stdBasis n) ∅ (instantiateGeneric (genericFromCXAux Q) hzero) :=
    hψ
  rw [phaseCXToQuantum_run, hinst, simplifyPhaseCXAux_toCX, instantiateGeneric_toCX, hcx0]
  congr 1
  have hangle : phaseCXTotalAngle
      (simplifyPhaseCXAux total (stdBasis n) ∅ (instantiateGeneric (genericFromCXAux Q) hzero))
      (bitVecEquiv n b) = α₀ (bitVecEquiv n b) := by
    unfold phaseCXTotalAngle
    rw [phaseCXAngleFrom_eq_sum_angleSumForSigFrom]
    have hsimpAngle : ∀ v, angleSumForSigFrom (stdBasis n)
        (simplifyPhaseCXAux total (stdBasis n) ∅ (instantiateGeneric (genericFromCXAux Q) hzero))
        v = if v ∈ genericPhaseSigs (genericFromCXAux Q) then total v else 0 := by
      intro v
      rw [simplifyPhaseCXAux_angleSum, Finset.sdiff_empty, phaseSigsFrom_instantiate]
      rfl
    simp_rw [hsimpAngle]
    have hfilter : ∑ v : Fin n → ZMod 2,
        (if v ⬝ᵥ bitVecEquiv n b = 1 then
          if v ∈ genericPhaseSigs (genericFromCXAux Q) then total v else 0
        else 0) =
        ∑ v ∈ Finset.univ.filter (· ≠ 0),
          if v ⬝ᵥ bitVecEquiv n b = 1 then walshHadamardTheta α₀ v else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ 0)]
      have h0sum : ∑ v ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => ¬x ≠ 0),
          (if v ⬝ᵥ bitVecEquiv n b = 1 then
            if v ∈ genericPhaseSigs (genericFromCXAux Q) then total v else 0
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hv
        subst hv
        simp
      rw [h0sum, add_zero]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvnz : v ≠ 0 := (Finset.mem_filter.mp hv).2
      have hmem : v ∈ genericPhaseSigs (genericFromCXAux Q) :=
        genericPhaseSigsFrom_genericFromCXAux Q (enumeratesNonzero_iff.mp hQ v hvnz)
      simp [hmem, total, hvnz]
    rw [hfilter, sum_walshHadamardTheta α₀ hα0]
  rw [hangle]
  congr 1
  simp only [α₀, Equiv.symm_apply_apply]
  push_cast
  ring

/-- If in addition `Q` solves NPA (final signatures equal the standard basis), then `genericOfCX Q`
is an **exact** generic diagonal circuit (`IsGenericDiagonalCircuit`). -/
theorem genericOfCX_isGenericDiagonal {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n}
    (hQ : IsNPASolution G Q) :
    IsGenericDiagonalCircuit (genericOfCX Q) ∧
    genericToCX (genericOfCX Q) = Q ∧
    genericCXCount (genericOfCX Q) = Q.length := by
  rcases isNPASolution_iff.mp hQ with ⟨hSPA, hFinal⟩
  rcases isSPASolution_iff.mp hSPA with ⟨_, hEnum⟩
  rcases genericOfCX_isGenericDiagonalUpToPerm hEnum with ⟨hUp, hcx, hcnt⟩
  rcases isGenericDiagonalUpToPerm_iff.mp hUp with ⟨f, hf⟩
  refine ⟨?_, hcx, hcnt⟩
  rw [isGenericDiagonalCircuit_iff]
  intro α
  rcases hf α with ⟨θ, φ, hrun⟩
  refine ⟨θ, φ, ?_⟩
  have hpermId : ∀ b : Fin n → Bool,
      cxFinalPerm (phaseCXToCX (instantiateGeneric (genericOfCX Q) θ)) b = b := by
    intro b
    rw [instantiateGeneric_toCX, hcx]
    funext k
    change (bitVecEquiv n).symm (fun i => wireSignature Q Q.length i ⬝ᵥ bitVecEquiv n b) k = b k
    simp [hFinal, stdBasis_dotProduct]
  have hfId : f = Equiv.refl _ := by
    ext b k
    have h1 := hrun b
    rw [phaseCXToQuantum_run, hpermId b] at h1
    by_contra hne
    have hfb : f b ≠ b := fun h => hne (congrFun h k)
    have hcoord := congrArg (fun ψ : Qubits n => ψ.ofLp (f b)) h1
    simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one, hfb,
      mul_zero] at hcoord
    exact Complex.exp_ne_zero _ hcoord.symm
  ext y x
  have h1 := congrArg (fun ψ : Qubits n => ψ.ofLp y) (hrun x)
  rw [hfId] at h1
  have hlhs : ((phaseCXToQuantum (instantiateGeneric (genericOfCX Q) θ)).run x).ofLp y =
      ((phaseCXToQuantum (instantiateGeneric (genericOfCX Q) θ)).matrix : Matrix _ _ ℂ) y x := by
    simp [Circuit.run, Circuit.eval, Matrix.mulVec, dotProduct]
  rw [hlhs] at h1
  rw [h1]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, Equiv.refl_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hxy
  · subst hxy
    rw [← Complex.exp_add]
    congr 1
    ring
  · rfl

/-- Exact generic diagonal circuits must have final wire signatures equal to the standard basis
(i.e. their `CX` skeleton solves NPA). -/
theorem isNPASolution_of_isGenericDiagonal {n : ℕ} {G : SimpleGraph (Fin n)}
    {Q : GenericCircuit n} (hG : RespectsTopology G (genericToCX Q))
    (hQ : IsGenericDiagonalCircuit Q) :
    IsNPASolution G (genericToCX Q) := by
  rw [isNPASolution_iff, isSPASolution_iff]
  refine ⟨⟨hG, enumeratesNonzero_of_upToPerm hQ.upToPerm⟩, fun k => ?_⟩
  rcases isGenericDiagonalCircuit_iff.mp hQ (fun _ => 0) with ⟨θ, φ, hM⟩
  have hperm : ∀ b : Fin n → Bool, cxFinalPerm (genericToCX Q) b = b := by
    intro b
    have hrun := phaseCXToQuantum_run (instantiateGeneric Q θ) b
    rw [instantiateGeneric_toCX] at hrun
    have hmat : ((phaseCXToQuantum (instantiateGeneric Q θ)).run b).ofLp b =
        Complex.exp (Complex.I * φ) := by
      change (((phaseCXToQuantum (instantiateGeneric Q θ)).matrix : Matrix _ _ ℂ) *ᵥ
          (ket b).ofLp) b = _
      rw [hM]
      simp [Matrix.smul_mulVec]
    have hrunb := congrArg (fun ψ : Qubits n => ψ.ofLp b) hrun
    rw [hmat] at hrunb
    by_contra hne
    have hne' : b ≠ cxFinalPerm (genericToCX Q) b := Ne.symm hne
    simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, hne', ↓reduceIte, mul_zero] at hrunb
    exact Complex.exp_ne_zero _ hrunb
  funext j
  have hb := congrFun (hperm ((bitVecEquiv n).symm (stdBasis n j))) k
  have hbk : evalStateBitstring (wireSignature (genericToCX Q) (genericToCX Q).length)
      (stdBasis n j) k = boolEquivZMod2.symm (stdBasis n j k) := by
    simpa [cxFinalPerm] using hb
  have hdot : wireSignature (genericToCX Q) (genericToCX Q).length k ⬝ᵥ stdBasis n j =
      stdBasis n j k := by
    apply boolEquivZMod2.symm.injective
    simpa [evalStateBitstring] using hbk
  rw [dotProduct_stdBasis] at hdot
  rw [hdot, stdBasis_apply, stdBasis_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

/-- Minimal number of `CX` gates in an exact generic diagonal circuit on topology `G`. -/
noncomputable def minCXGenericDiagonal {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf { m : ℕ | ∃ Q : GenericCircuit n,
    RespectsTopology G (genericToCX Q) ∧ IsGenericDiagonalCircuit Q ∧ genericCXCount Q = m }

/-- Minimal number of `CX` gates in a generic diagonal circuit up to basis permutation on `G`. -/
noncomputable def minCXGenericDiagonalUpToPerm {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf { m : ℕ | ∃ Q : GenericCircuit n,
    RespectsTopology G (genericToCX Q) ∧ IsGenericDiagonalUpToPerm Q ∧ genericCXCount Q = m }

/-- **Corollary `cor:cx-lower-bound` (SPA / basis-permutation equivalence, `main.tex:204-212`)**:
On any topology `G`, the minimal number of `CX` gates for a generic diagonal circuit up to state
permutation equals `minSPA G` (and is at least `2ⁿ - n - 1` whenever a solution exists). -/
theorem minCXGenericDiagonalUpToPerm_eq_minSPA {n : ℕ} (G : SimpleGraph (Fin n)) :
    minCXGenericDiagonalUpToPerm G = minSPA G := by
  rw [minSPA_eq_sInf]
  unfold minCXGenericDiagonalUpToPerm
  congr 1
  ext m
  constructor
  · rintro ⟨Q, hG, hQ, rfl⟩
    exact ⟨genericToCX Q, isSPASolution_iff.mpr ⟨hG, enumeratesNonzero_of_upToPerm hQ⟩,
      genericToCX_length Q⟩
  · rintro ⟨Q, hSPA, rfl⟩
    rcases isSPASolution_iff.mp hSPA with ⟨hG, hE⟩
    rcases genericOfCX_isGenericDiagonalUpToPerm hE with ⟨hD, hcx, hcnt⟩
    exact ⟨genericOfCX Q, hcx.symm ▸ hG, hD, hcnt⟩

/-- **Corollary `cor:cx-lower-bound` (exact / NPA equivalence, `main.tex:204-212`)**:
On any topology `G`, the minimal number of `CX` gates for an exact generic diagonal circuit
equals `minNPA G` (and is at least `2ⁿ - n - 1` whenever a solution exists). -/
theorem minCXGenericDiagonal_eq_minNPA {n : ℕ} (G : SimpleGraph (Fin n)) :
    minCXGenericDiagonal G = minNPA G := by
  rw [minNPA_eq_sInf]
  unfold minCXGenericDiagonal
  congr 1
  ext m
  constructor
  · rintro ⟨Q, hG, hQ, rfl⟩
    exact ⟨genericToCX Q, isNPASolution_of_isGenericDiagonal hG hQ, genericToCX_length Q⟩
  · rintro ⟨Q, hNPA, rfl⟩
    have hG : RespectsTopology G Q := (isSPASolution_iff.mp (isNPASolution_iff.mp hNPA).1).1
    rcases genericOfCX_isGenericDiagonal hNPA with ⟨hD, hcx, hcnt⟩
    exact ⟨genericOfCX Q, hcx.symm ▸ hG, hD, hcnt⟩

/-! ### Section 5: Adaptive Optimization Observation (`main.tex:826`) -/

/-- **Section 5.1 observation (`main.tex:826`)**:
On `n = 3` wires, any `CX` circuit that visits the all-ones signature `111` must also visit at
least one weight-2 signature (`011`, `101`, or `110`). -/
theorem visit_allOnes_three_requires_weight_two (Q : CXCircuit 3)
    (h111 : (fun _ : Fin 3 => (1 : ZMod 2)) ∈ achievedSignatures Q) :
    ∃ v ∈ achievedSignatures Q,
      v = stdBasis 3 0 + stdBasis 3 1 ∨
      v = stdBasis 3 0 + stdBasis 3 2 ∨
      v = stdBasis 3 1 + stdBasis 3 2 := by
  have hwt : ∀ t ≤ Q.length,
      (∃ k : Fin 3, wireSignature Q t k = fun _ => 1) →
      ∃ s ≤ t, ∃ k : Fin 3,
        wireSignature Q s k = stdBasis 3 0 + stdBasis 3 1 ∨
        wireSignature Q s k = stdBasis 3 0 + stdBasis 3 2 ∨
        wireSignature Q s k = stdBasis 3 1 + stdBasis 3 2 := by
    intro t
    induction t with
    | zero =>
      rintro _ ⟨k, hk⟩
      rw [wireSignature_zero] at hk
      fin_cases k
      · have h := congrFun hk 1; simp at h
      · have h := congrFun hk 0; simp at h
      · have h := congrFun hk 0; simp at h
    | succ t ih =>
      rintro ht ⟨k, hk⟩
      by_cases hprev : ∃ j : Fin 3, wireSignature Q t j = fun _ => 1
      · rcases ih (Nat.le_of_succ_le ht) hprev with ⟨s, hs, j, hj⟩
        exact ⟨s, Nat.le_succ_of_le hs, j, hj⟩
      · have htlt : t < Q.length := Nat.lt_of_succ_le ht
        rw [wireSignature_succ] at hk
        simp only [htlt, ↓reduceDIte] at hk
        by_cases hkt : k = Q[t].targ
        · simp only [hkt, ↓reduceIte] at hk
          have hwt2 : ∀ u w : Fin 3 → ZMod 2, u + w = (fun _ => 1) →
              u ≠ 0 → w ≠ 0 → u ≠ (fun _ => 1) → w ≠ (fun _ => 1) →
              (u = stdBasis 3 0 + stdBasis 3 1 ∨ u = stdBasis 3 0 + stdBasis 3 2 ∨
                u = stdBasis 3 1 + stdBasis 3 2) ∨
              (w = stdBasis 3 0 + stdBasis 3 1 ∨ w = stdBasis 3 0 + stdBasis 3 2 ∨
                w = stdBasis 3 1 + stdBasis 3 2) := by
            intro u w huw hu0 _ hu1 _
            have hu0v := zmod2_eq_zero_or_one (u 0)
            have hu1v := zmod2_eq_zero_or_one (u 1)
            have hu2v := zmod2_eq_zero_or_one (u 2)
            have hwf : ∀ i, w i = 1 + u i := by
              intro i
              have hi := congrFun huw i
              simp only [Pi.add_apply] at hi
              rcases zmod2_eq_zero_or_one (u i) with h | h <;>
                rcases zmod2_eq_zero_or_one (w i) with h' | h'
              · exfalso; rw [h, h'] at hi; exact absurd hi (by decide)
              · rw [h, h']; decide
              · rw [h, h']; decide
              · exfalso; rw [h, h'] at hi; exact absurd hi (by decide)
            rcases hu0v with h0 | h0 <;> rcases hu1v with h1 | h1 <;> rcases hu2v with h2 | h2
            · exfalso; apply hu0; funext i; fin_cases i <;> assumption
            · right; left; funext i; fin_cases i <;> simp [hwf, h0, h1, h2, zmod2_add_self]
            · right; right; left; funext i; fin_cases i <;> simp [hwf, h0, h1, h2, zmod2_add_self]
            · left; right; right; funext i; fin_cases i <;> simp [h0, h1, h2]
            · right; right; right; funext i; fin_cases i <;> simp [hwf, h0, h1, h2, zmod2_add_self]
            · left; right; left; funext i; fin_cases i <;> simp [h0, h1, h2]
            · left; left; funext i; fin_cases i <;> simp [h0, h1, h2]
            · exfalso; apply hu1; funext i; fin_cases i <;> assumption
          have h1 : wireSignature Q t k ≠ fun _ => 1 := fun h => hprev ⟨k, h⟩
          have h2 : wireSignature Q t Q[t].ctrl ≠ fun _ => 1 := fun h => hprev ⟨Q[t].ctrl, h⟩
          rcases hwt2 _ _ (by simpa [hkt] using hk) (wireSignature_ne_zero Q t k)
              (wireSignature_ne_zero Q t Q[t].ctrl) h1 h2 with hu | hw
          · exact ⟨t, Nat.le_succ t, k, hu⟩
          · exact ⟨t, Nat.le_succ t, Q[t].ctrl, hw⟩
        · simp only [hkt, ↓reduceIte] at hk
          exact absurd ⟨k, hk⟩ hprev
  rcases mem_achievedSignatures_iff.mp h111 with ⟨t, ht, k, hk⟩
  rcases hwt t ht ⟨k, hk⟩ with ⟨s, hs, j, hj⟩
  exact ⟨wireSignature Q s j, mem_achievedSignatures_iff.mpr ⟨s, le_trans hs ht, j, rfl⟩, hj⟩

end Papers.arxiv_2403_02109
