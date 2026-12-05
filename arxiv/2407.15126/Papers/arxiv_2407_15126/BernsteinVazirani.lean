module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Li Yang, "Quantum Truncated
   Differential and Boomerang Attack", arXiv:2407.15126, https://arxiv.org/abs/2407.15126.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2407_15126.Defs

import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Oracles, Bernstein–Vazirani Algorithm, Algorithm 1, and Theorems 1–2

This module formalizes Sections 2.2–2.3 of Huiqin Xie and Li Yang,
*Quantum Truncated Differential and Boomerang Attack* (`arXiv:2407.15126`):

* The coherent quantum oracle unitaries `U_f` (`main.tex:156`) and `U_{Enc^r}` (`main.tex:161`)
  built on `Cslib.Quantum.xorQuery`.
* The step-by-step Bernstein–Vazirani quantum state evolution `|ψ₀⟩ → |ψ₁⟩ → |ψ₂⟩ → |ψ₃⟩`
  (`main.tex:178-193`, Eq. (1)) built on `Cslib.Quantum.hadamardTransform`, and its marginal
  measurement distribution `bvMeasurePMF` with exact probabilities `S_f(y)^2` (`main.tex:203`).
* The explicit `(n + 1)`-qubit quantum circuit `bvCircuit` (using `2n + 1` single-qubit Hadamard
  gates plus the oracle gate, `main.tex:205`) and a proof that it realizes `bvStep3`.
* The autocorrelation–Walsh identity equating `Pr_{u ~ S_f^2}[Δx · u = i]` to
  `boolDiffProb f Δx i`.
* Algorithm 1 (`main.tex:215-237`), Theorem 1 (`main.tex:245-249`, Li–Yang 2018), and
  Theorem 2 (`main.tex:251-255`, Xie–Yang 2019), all proved unconditionally under standard Lean
  axioms.

## Main definitions

* `Papers.arxiv_2407_15126.oracleUnitary`, `Papers.arxiv_2407_15126.boolOracleUnitary`,
  `Papers.arxiv_2407_15126.cipherOracleUnitary`: quantum oracle unitaries `U_f` and `U_{Enc^r}`.
* `Papers.arxiv_2407_15126.bvInitState`, `Papers.arxiv_2407_15126.bvStep1`,
  `Papers.arxiv_2407_15126.bvStep2`, `Papers.arxiv_2407_15126.bvStep3`: quantum states of BV.
* `Papers.arxiv_2407_15126.bvCircuit`, `Papers.arxiv_2407_15126.bvGateCount`,
  `Papers.arxiv_2407_15126.bvQubitCount`: concrete BV circuit and gate/qubit counts.
* `Papers.arxiv_2407_15126.bvMeasurePMF`: marginal measurement distribution of BV on `f`.
* `Papers.arxiv_2407_15126.alg1SamplesPMF`, `Papers.arxiv_2407_15126.alg1SolSet`,
  `Papers.arxiv_2407_15126.alg1Outputs`: Algorithm 1 sampling and solution sets `Z^0`, `Z^1`.

## Main results

* `Papers.arxiv_2407_15126.bvStep3_apply`: Eq. (1), amplitudes of `|ψ₃⟩` give the Walsh transform.
* `Papers.arxiv_2407_15126.bvCircuit_eval`: the concrete `(2n + 1)`-Hadamard BV circuit computes
  `bvStep3`.
* `Papers.arxiv_2407_15126.bvMeasurePMF_apply_toReal`: measuring `|ψ₃⟩` outputs `y` with
  probability `S_f(y)^2`.
* `Papers.arxiv_2407_15126.bvMeasurePMF_dotProduct_eq_boolDiffProb`:
  `Pr_{u ~ bvMeasurePMF f}[Δx · u = i] = boolDiffProb f Δx i`.
* `Papers.arxiv_2407_15126.theorem_1`: Theorem 1 (`main.tex:245-249`).
* `Papers.arxiv_2407_15126.theorem_2`: Theorem 2 (`main.tex:251-255`).
-/

public section

namespace Papers.arxiv_2407_15126

open Cslib Cslib.BitString Cslib.Quantum Cslib.Probability Finset

/-! ### Quantum Oracle Unitaries (`main.tex:153-164`) -/

/-- The coherent XOR oracle unitary `U_f : |x⟩|y⟩ ↦ |x⟩|y ⊕ f(x)⟩` for `f ∈ 𝒞_{u, v}`
(`main.tex:156`), built directly from `Cslib.Quantum.xorQuery`. -/
noncomputable def oracleUnitary {u v : ℕ} (f : BooleanMap u v) :
    Qubits (u + v) ≃ₗᵢ[ℂ] Qubits (u + v) :=
  (xorQuery f (Function.Embedding.refl (Fin (u + v)))).eval

/-- Action of `U_f` on computational basis states `|x⟩|y⟩` (`main.tex:156`). -/
theorem oracleUnitary_ket {u v : ℕ} (f : BooleanMap u v) (x : BitString u) (y : BitString v) :
    oracleUnitary f (ket (Fin.append x y)) = ket (Fin.append x (y + f x)) := by
  let A : Fin (u + v) ↪ Fin (u + v) := Function.Embedding.refl _
  let w : {j // ¬∃ i, A i = j} → Bool := fun j ↦ False.elim (j.2 ⟨j.1, rfl⟩)
  have hreg (a : BitString u) (b : BitString v) :
      (queryRegisters A).symm (a, b, w) = Fin.append a b := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simpa [A, Fin.append_left] using queryRegisters_symm_query A a b w i
    · simpa [A, Fin.append_right] using queryRegisters_symm_response A a b w i
  simpa [oracleUnitary, hreg] using xorQuery_eval_ket f A x y w

/-- Action of `U_f` on amplitudes of an arbitrary quantum state. -/
theorem oracleUnitary_apply {u v : ℕ} (f : BooleanMap u v) (ψ : Qubits (u + v))
    (x : BitString u) (y : BitString v) :
    (oracleUnitary f ψ).ofLp (Fin.append x y) = ψ.ofLp (Fin.append x (y + f x)) := by
  let A : Fin (u + v) ↪ Fin (u + v) := Function.Embedding.refl _
  let w : {j // ¬∃ i, A i = j} → Bool := fun j ↦ False.elim (j.2 ⟨j.1, rfl⟩)
  have hreg (a : BitString u) (b : BitString v) :
      (queryRegisters A).symm (a, b, w) = Fin.append a b := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simpa [A, Fin.append_left] using queryRegisters_symm_query A a b w i
    · simpa [A, Fin.append_right] using queryRegisters_symm_response A a b w i
  simpa [oracleUnitary, hreg] using xorQuery_eval_apply f A ψ x y w

/-- Single-bit oracle unitary `U_f : |x⟩|b⟩ ↦ |x⟩|b ⊕ f(x)⟩` for `f ∈ 𝒞_{n, 1}`. -/
noncomputable def boolOracleUnitary {n : ℕ} (f : BooleanFunction n) :
    Qubits (n + 1) ≃ₗᵢ[ℂ] Qubits (n + 1) :=
  oracleUnitary (fun x (_ : Fin 1) ↦ f x)

/-- Action of `boolOracleUnitary f` on amplitudes. -/
theorem boolOracleUnitary_apply {n : ℕ} (f : BooleanFunction n) (ψ : Qubits (n + 1))
    (x : BitString n) (b : Bool) :
    (boolOracleUnitary f ψ).ofLp (Fin.append x (fun _ : Fin 1 ↦ b)) =
      ψ.ofLp (Fin.append x (fun _ : Fin 1 ↦ b ^^ f x)) := by
  have hadd : (fun _ : Fin 1 ↦ b) + (fun _ : Fin 1 ↦ f x) = (fun _ : Fin 1 ↦ b ^^ f x) := rfl
  rw [← hadd]
  exact oracleUnitary_apply (fun x (_ : Fin 1) ↦ f x) ψ x (fun _ ↦ b)

/-- The block-cipher quantum oracle unitary
`U_{Enc^r} : |k⟩|x⟩|y⟩ ↦ |k⟩|x⟩|y ⊕ Enc_k^r(x)⟩` (`main.tex:161`). -/
noncomputable def cipherOracleUnitary {n m : ℕ} (E : BitString m → BitString n → BitString n) :
    Qubits ((m + n) + n) ≃ₗᵢ[ℂ] Qubits ((m + n) + n) :=
  oracleUnitary (fun kx ↦ E (fstBits kx) (sndBits kx))

/-- Action of `U_{Enc^r}` on basis states `|k⟩|x⟩|y⟩` (`main.tex:161`). -/
theorem cipherOracleUnitary_ket {n m : ℕ} (E : BitString m → BitString n → BitString n)
    (k : BitString m) (x y : BitString n) :
    cipherOracleUnitary E (ket (Fin.append (Fin.append k x) y)) =
      ket (Fin.append (Fin.append k x) (y + E k x)) := by
  simpa [cipherOracleUnitary] using
    oracleUnitary_ket (fun kx ↦ E (fstBits kx) (sndBits kx)) (Fin.append k x) y

/-! ### Bernstein–Vazirani Quantum State Evolution (`main.tex:175-205`, Eq. (1)) -/

/-- Equivalence viewing all `k` qubits as a single Hadamard register. -/
def allHadamardEquiv (k : ℕ) : (Fin k → Bool) ≃ (Fin k → Bool) × Unit :=
  (Equiv.prodPUnit (Fin k → Bool)).symm

/-- Equivalence splitting `(n + 1)` qubits into the `n`-qubit input register and `1`-qubit
ancilla register. -/
def prefixHadamardEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × (Fin 1 → Bool) :=
  (Fin.appendEquiv n 1).symm

/-- The initial state `|ψ₀⟩ = |0⟩^{⊗ n} |1⟩` of the Bernstein–Vazirani algorithm
(`main.tex:178`). -/
noncomputable def bvInitState (n : ℕ) : Qubits (n + 1) :=
  ket (Fin.append (0 : BitString n) (fun _ : Fin 1 ↦ true))

/-- Step 1 of BV: `|ψ₁⟩ = H^{⊗ (n+1)} |ψ₀⟩` (`main.tex:178-180`). -/
noncomputable def bvStep1 (n : ℕ) : Qubits (n + 1) :=
  hadamardTransform (allHadamardEquiv (n + 1)) (bvInitState n)

/-- Step 2 of BV: `|ψ₂⟩ = U_f |ψ₁⟩` (`main.tex:182-184`). -/
noncomputable def bvStep2 {n : ℕ} (f : BooleanFunction n) : Qubits (n + 1) :=
  boolOracleUnitary f (bvStep1 n)

/-- Step 3 of BV: `|ψ₃⟩ = (H^{⊗ n} ⊗ I) |ψ₂⟩` (`main.tex:185-188`). -/
noncomputable def bvStep3 {n : ℕ} (f : BooleanFunction n) : Qubits (n + 1) :=
  hadamardTransform (prefixHadamardEquiv n) (bvStep2 f)

private theorem dotProduct_append_zero_true {n : ℕ} (x : BitString n) (b : Bool) :
    (Fin.append (0 : BitString n) (fun _ : Fin 1 ↦ true)) ⬝ᵥ
      (Fin.append x (fun _ : Fin 1 ↦ b)) = b := by
  rw [dotProduct, Fin.sum_univ_add]
  have hzero : ∑ i : Fin n, (Fin.append (0 : BitString n) (fun _ : Fin 1 ↦ true))
      (Fin.castAdd 1 i) * (Fin.append x (fun _ : Fin 1 ↦ b)) (Fin.castAdd 1 i) = false := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Fin.append_left]
  rw [hzero, Fin.sum_univ_one]
  simp only [Fin.append_right]
  cases b <;> rfl

/-- Amplitudes of `|ψ₁⟩` (`main.tex:179`): uniform superposition on the first `n` qubits
tensored with `(|0⟩ - |1⟩) / √2`. -/
theorem bvStep1_apply (n : ℕ) (x : BitString n) (b : Bool) :
    (bvStep1 n).ofLp (Fin.append x (fun _ : Fin 1 ↦ b)) =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal b : ℝ) : ℂ)) := by
  rw [bvStep1, bvInitState, hadamardTransform_ket]
  simp only [allHadamardEquiv, Equiv.prodPUnit_symm_apply, ↓reduceIte, Fintype.card_fin,
    dotProduct_append_zero_true]
  have hsqrt : Real.sqrt (2 ^ (n + 1)) = Real.sqrt (2 ^ n) * Real.sqrt 2 := by
    rw [pow_succ, Real.sqrt_mul (by positivity)]
  rw [hsqrt, mul_inv, Complex.ofReal_mul, mul_assoc]

/-- Amplitudes of `|ψ₂⟩` (`main.tex:183`): phase kickback multiplies `|x⟩` by `(-1)^{f(x)}`. -/
theorem bvStep2_apply {n : ℕ} (f : BooleanFunction n) (x : BitString n) (b : Bool) :
    (bvStep2 f).ofLp (Fin.append x (fun _ : Fin 1 ↦ b)) =
      ((signVal (f x) : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal b : ℝ) : ℂ)) := by
  rw [bvStep2, boolOracleUnitary_apply, bvStep1_apply, signVal_xor, Complex.ofReal_mul]
  ring

/-- Amplitudes of `|ψ₃⟩` (Eq. (1), `main.tex:187`): `(∑_y S_f(y) |y⟩) ⊗ (|0⟩ - |1⟩) / √2`. -/
theorem bvStep3_apply {n : ℕ} (f : BooleanFunction n) (y : BitString n) (b : Bool) :
    (bvStep3 f).ofLp (Fin.append y (fun _ : Fin 1 ↦ b)) =
      ((walshTransform f y : ℝ) : ℂ) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal b : ℝ) : ℂ)) := by
  rw [bvStep3, hadamardTransform_apply]
  have hinv : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hpre : prefixHadamardEquiv n (Fin.append y (fun _ : Fin 1 ↦ b)) =
      (y, fun _ : Fin 1 ↦ b) := by
    simp [prefixHadamardEquiv]
  have hsymm (a : BitString n) :
      (prefixHadamardEquiv n).symm (a, fun _ : Fin 1 ↦ b) = Fin.append a (fun _ : Fin 1 ↦ b) := rfl
  simp only [hpre, hsymm, Fintype.card_fin]
  have hterm :
      (∑ a : BitString n, ((signVal (a ⬝ᵥ y) : ℝ) : ℂ) *
        (bvStep2 f).ofLp (Fin.append a (fun _ : Fin 1 ↦ b))) =
      (∑ a : BitString n, ((signVal (f a) * signVal (y ⬝ᵥ a) : ℝ) : ℂ)) *
        (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal b : ℝ) : ℂ)) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [bvStep2_apply, dotProduct_comm a y, Complex.ofReal_mul]
    ring
  rw [hterm, walshTransform_eq_sum_signVal, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_sum]
  calc (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ((∑ a : BitString n, ((signVal (f a) * signVal (y ⬝ᵥ a) : ℝ) : ℂ)) *
          (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal b : ℝ) : ℂ)))
      = ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ)) *
          (∑ a : BitString n, ((signVal (f a) * signVal (y ⬝ᵥ a) : ℝ) : ℂ)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal b : ℝ) : ℂ)) := by ring
    _ = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) *
          (∑ a : BitString n, ((signVal (f a) * signVal (y ⬝ᵥ a) : ℝ) : ℂ)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal b : ℝ) : ℂ)) := by rw [hinv]

/-- The final BV state `|ψ₃⟩` is a unit vector. -/
theorem norm_bvStep3 {n : ℕ} (f : BooleanFunction n) : ‖bvStep3 f‖ = 1 := by
  rw [bvStep3, LinearIsometry.norm_map, bvStep2, LinearIsometryEquiv.norm_map, bvStep1,
    LinearIsometry.norm_map, bvInitState, norm_ket]

/-- For a linear function `f(x) = s · x`, the final BV state concentrates all amplitude on `|s⟩`
(`main.tex:189-193`). -/
theorem bvStep3_linear {n : ℕ} (s y : BitString n) (b : Bool) :
    (bvStep3 (fun x ↦ s ⬝ᵥ x)).ofLp (Fin.append y (fun _ : Fin 1 ↦ b)) =
      if y = s then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal b : ℝ) : ℂ) else 0 := by
  rw [bvStep3_apply, walshTransform_linear]
  split_ifs <;> simp

/-! ### Concrete Quantum Circuit Realizing Bernstein–Vazirani (`main.tex:205`) -/

/-- A single Hadamard gate placed on wire `i` of an `m`-qubit circuit. -/
noncomputable def placedHadamard {m : ℕ} (i : Fin m) : PlacedGate m :=
  ⟨1, Gate.hadamard, ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

private theorem placedHadamard_eval_apply {m : ℕ} (i : Fin m) (ψ : Qubits m)
    (z : BitString m) :
    ((placedHadamard i).eval ψ).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update z i false) +
          ((signVal (z i) : ℝ) : ℂ) * ψ.ofLp (Function.update z i true)) := by
  have hket (x : BitString m) :
      ((placedHadamard i).eval (ket x)).ofLp z =
        if ∀ j, j ≠ i → z j = x j then
          (if z i && x i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    simp only [placedHadamard, Gate.hadamard_apply, Function.comp_apply]
    have hiff :
        (∀ j, (¬∃ _ : Fin 1, i = j) → z j = x j) ↔ (∀ j, j ≠ i → z j = x j) := by
      constructor
      · intro h j hj
        exact h j (by simpa [eq_comm] using hj)
      · intro h j hj
        exact h j (by simpa [eq_comm] using hj)
    change (if ∀ j, (¬∃ _ : Fin 1, i = j) → z j = x j then _ else 0) = _
    simp only [hiff]
    rfl
  have hsum : ψ = ∑ x : BitString m, ψ.ofLp x • ket x := (sum_smul_ket ψ).symm
  conv_lhs => rw [hsum]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm :
      (∑ x : BitString m, ((placedHadamard i).eval (ψ.ofLp x • ket x)).ofLp z) =
        ∑ x : BitString m, if ∀ j, j ≠ i → z j = x j then
          ψ.ofLp x * ((if z i && x i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hket]
    split_ifs <;> ring
  rw [hterm]
  have hpair :
      (Finset.univ.filter fun x : BitString m ↦ ∀ j, j ≠ i → z j = x j) =
        {Function.update z i false, Function.update z i true} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      cases hxi : x i
      · left
        funext j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [Function.update_of_ne hj, hx j hj]
      · right
        funext j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [Function.update_of_ne hj, hx j hj]
    · rintro (rfl | rfl) j hj <;> simp [Function.update_of_ne hj]
  rw [← Finset.sum_filter, hpair]
  have hne : Function.update z i false ≠ Function.update z i true := by
    intro h
    have := congrFun h i
    simp at this
  rw [Finset.sum_pair hne]
  cases hzi : z i <;> simp [Function.update_self] <;> ring

/-- A layer of single-qubit Hadamard gates placed on the first `k` wires of an `m`-qubit
circuit (`k ≤ m`). -/
noncomputable def hadamardPrefixCircuit {m : ℕ} : (k : ℕ) → (hk : k ≤ m) → Circuit m
  | 0, _ => []
  | k + 1, hk =>
    placedHadamard ⟨k, hk⟩ :: hadamardPrefixCircuit k (Nat.le_of_succ_le hk)

/-- The number of gates in `hadamardPrefixCircuit k hk` is exactly `k`. -/
@[simp] theorem length_hadamardPrefixCircuit {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    (hadamardPrefixCircuit k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [hadamardPrefixCircuit, ih]

private theorem eval_hadamardPrefixCircuit_apply {m : ℕ} (k : ℕ) (hk : k ≤ m) (ψ : Qubits m)
    (z : BitString m) :
    (Circuit.eval (hadamardPrefixCircuit k hk) ψ).ofLp z =
      (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
        ∑ a : BitString k,
          ((signVal (a ⬝ᵥ fun i : Fin k ↦ z ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) : ℝ) : ℂ) *
            ψ.ofLp (fun j ↦ if hj : j.1 < k then a ⟨j.1, hj⟩ else z j) := by
  induction k generalizing ψ z with
  | zero =>
    simp [hadamardPrefixCircuit, Circuit.eval_nil, Bool.zero_eq_false]
  | succ k ih =>
    rw [hadamardPrefixCircuit, Circuit.eval_cons, ih]
    have hsqrt : Real.sqrt (2 ^ (k + 1)) = Real.sqrt (2 ^ k) * Real.sqrt 2 := by
      rw [pow_succ, Real.sqrt_mul (by positivity)]
    have hstep :
        (∑ a : BitString k,
          ((signVal (a ⬝ᵥ fun i : Fin k ↦
              z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) : ℝ) : ℂ) *
          ((placedHadamard ⟨k, hk⟩).eval ψ).ofLp
            (fun j ↦ if hj : j.1 < k then a ⟨j.1, hj⟩ else z j)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ∑ a : BitString (k + 1),
            ((signVal (a ⬝ᵥ fun i : Fin (k + 1) ↦
                z ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) : ℝ) : ℂ) *
              ψ.ofLp (fun j ↦ if hj : j.1 < k + 1 then a ⟨j.1, hj⟩ else z j) := by
      let e : BitString (k + 1) ≃ BitString k × Bool :=
        ⟨fun a ↦ (Fin.init a, a (Fin.last k)),
         fun p ↦ Fin.snoc p.1 p.2,
         fun a ↦ Fin.snoc_init_self a,
         fun p ↦ by ext i; · simp [Fin.init, Fin.snoc_castSucc]
                    · simp [Fin.snoc_last]⟩
      rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [placedHadamard_eval_apply]
      have hnk : ¬ (⟨k, hk⟩ : Fin m).1 < k := Nat.lt_irrefl k
      rw [dite_eq_right hnk, Fintype.sum_bool]
      have hupd (b : Bool) :
          Function.update (fun j : Fin m ↦ if hj : j.1 < k then a ⟨j.1, hj⟩ else z j)
            ⟨k, hk⟩ b =
          fun j : Fin m ↦
            if hj : j.1 < k + 1 then (Fin.snoc (α := fun _ ↦ Bool) a b) ⟨j.1, hj⟩ else z j := by
        funext j
        by_cases hjk : j.1 < k
        · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hjk
          have hj1 : j.1 < k + 1 := Nat.lt_succ_of_lt hjk
          rw [Function.update_of_ne hne, dite_eq_left hjk, dite_eq_left hj1]
          have hcast : (⟨j.1, hj1⟩ : Fin (k + 1)) = Fin.castSucc ⟨j.1, hjk⟩ := rfl
          rw [hcast, Fin.snoc_castSucc]
        · by_cases hjeq : j = ⟨k, hk⟩
          · subst hjeq
            have hj1 : k < k + 1 := Nat.lt_succ_self k
            rw [Function.update_self, dite_eq_left hj1]
            have hlast : (⟨k, hj1⟩ : Fin (k + 1)) = Fin.last k := rfl
            rw [hlast, Fin.snoc_last]
          · have hnot1 : ¬ j.1 < k + 1 := by
              intro h1
              apply hjeq
              apply Fin.ext
              change j.1 = k
              omega
            rw [Function.update_of_ne hjeq, dite_eq_right hjk, dite_eq_right hnot1]
      have hdot (b : Bool) :
          (Fin.snoc (α := fun _ ↦ Bool) a b ⬝ᵥ
              fun i : Fin (k + 1) ↦ z ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) =
            ((a ⬝ᵥ fun i : Fin k ↦ z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) ^^
              (b && z ⟨k, hk⟩)) := by
        rw [dotProduct, Fin.sum_univ_castSucc, dotProduct]
        have hleft :
            ∑ i : Fin k, Fin.snoc (α := fun _ ↦ Bool) a b i.castSucc *
                z ⟨i.castSucc.1, Nat.lt_of_lt_of_le i.castSucc.2 hk⟩ =
              ∑ i : Fin k, a i * z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.snoc_castSucc]
          rfl
        rw [hleft, Fin.snoc_last]
        rfl
      simp only [e, Equiv.coe_fn_symm_mk, hdot, ← hupd]
      simp only [Bool.false_and, Bool.true_and, Bool.xor_false, signVal_xor, Complex.ofReal_mul]
      ring
    rw [hstep, hsqrt, mul_inv, Complex.ofReal_mul, mul_assoc]

/-- The concrete `(n + 1)`-qubit Bernstein–Vazirani quantum circuit (`main.tex:205`):
`H^{⊗ (n+1)}`, followed by the oracle gate `U_f`, followed by `H^{⊗ n} ⊗ I`. -/
noncomputable def bvCircuit {n : ℕ} (f : BooleanFunction n) : Circuit (n + 1) :=
  hadamardPrefixCircuit (n + 1) (le_refl _) ++
    [xorQuery (fun x (_ : Fin 1) ↦ f x) (Function.Embedding.refl (Fin (n + 1)))] ++
    hadamardPrefixCircuit n (Nat.le_succ n)

/-- The concrete BV circuit contains `2n + 1` Hadamard gates plus `1` oracle gate
(`2n + 2` placed gates, corresponding to `2n + 1 + |f|_Q` universal gates when `U_f` is
expanded into `|f|_Q` universal gates, `main.tex:205`). -/
theorem length_bvCircuit {n : ℕ} (f : BooleanFunction n) :
    (bvCircuit f).length = 2 * n + 2 := by
  simp [bvCircuit]
  omega

/-- The concrete BV circuit `bvCircuit f` evaluates `|ψ₀⟩` to `|ψ₃⟩ = bvStep3 f`. -/
theorem bvCircuit_eval {n : ℕ} (f : BooleanFunction n) :
    Circuit.eval (bvCircuit f) (bvInitState n) = bvStep3 f := by
  have hall (ψ : Qubits (n + 1)) :
      Circuit.eval (hadamardPrefixCircuit (n + 1) (le_refl _)) ψ =
        hadamardTransform (allHadamardEquiv (n + 1)) ψ := by
    ext z
    rw [eval_hadamardPrefixCircuit_apply, hadamardTransform_apply]
    simp only [Fintype.card_fin, allHadamardEquiv, Equiv.prodPUnit_symm_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : (fun i : Fin (n + 1) ↦ z ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_refl _)⟩) = z := by
      funext i; rfl
    have h2 : (fun j : Fin (n + 1) ↦ if hj : j.1 < n + 1 then a ⟨j.1, hj⟩ else z j) = a := by
      funext j; simp [j.isLt]
    rw [h1, h2]
    rfl
  have hpre (ψ : Qubits (n + 1)) :
      Circuit.eval (hadamardPrefixCircuit n (Nat.le_succ n)) ψ =
        hadamardTransform (prefixHadamardEquiv n) ψ := by
    ext z
    rw [eval_hadamardPrefixCircuit_apply, hadamardTransform_apply]
    simp only [Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : (fun i : Fin n ↦ z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ n)⟩) =
        (prefixHadamardEquiv n z).1 := by
      funext i; rfl
    have h2 : (fun j : Fin (n + 1) ↦ if hj : j.1 < n then a ⟨j.1, hj⟩ else z j) =
        (prefixHadamardEquiv n).symm (a, (prefixHadamardEquiv n z).2) := by
      funext j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · have hi : (Fin.castAdd 1 i).1 < n := i.isLt
        rw [dite_eq_left hi]
        change a i = Fin.append a (sndBits z) (Fin.castAdd 1 i)
        rw [Fin.append_left]
      · have hi : ¬ (Fin.natAdd n i).1 < n := by simp
        rw [dite_eq_right hi]
        change z (Fin.natAdd n i) = Fin.append a (sndBits z) (Fin.natAdd n i)
        rw [Fin.append_right]
        rfl
    rw [h1, h2]
  rw [bvCircuit, Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    hall, hpre]
  rfl

/-- Total universal quantum gate count of the Bernstein–Vazirani algorithm on `f ∈ 𝒞_{n, 1}`
given `oracleGates = |f|_Q` (`main.tex:205`): `2n + 1 + |f|_Q`. -/
def bvGateCount (n oracleGates : ℕ) : ℕ :=
  2 * n + 1 + oracleGates

/-- Formula for `bvGateCount`. -/
theorem bvGateCount_eq (n oracleGates : ℕ) :
    bvGateCount n oracleGates = 2 * n + 1 + oracleGates := by
  rfl

/-- Total qubit count of the Bernstein–Vazirani algorithm on `f ∈ 𝒞_{n, 1}`
(`main.tex:205`): `n + 1`. -/
def bvQubitCount (n : ℕ) : ℕ :=
  n + 1

/-- Formula for `bvQubitCount`. -/
theorem bvQubitCount_eq (n : ℕ) : bvQubitCount n = n + 1 := by
  rfl

/-! ### Measurement Distribution of Bernstein–Vazirani (`main.tex:201-203`) -/

/-- The output probability distribution on `𝔽₂^n` obtained by measuring the first `n` qubits
of the final Bernstein–Vazirani state `|ψ₃⟩` (`main.tex:203`). -/
noncomputable def bvMeasurePMF {n : ℕ} (f : BooleanFunction n) : PMF (BitString n) :=
  (Cslib.Quantum.measure (bvStep3 f) (norm_bvStep3 f)).map fstBits

/-- Measuring `|ψ₃⟩` outputs `y ∈ 𝔽₂^n` with exact probability `S_f(y)^2` (`main.tex:203`). -/
theorem bvMeasurePMF_apply_toReal {n : ℕ} (f : BooleanFunction n) (y : BitString n) :
    (bvMeasurePMF f y).toReal = walshTransform f y ^ 2 := by
  rw [bvMeasurePMF, PMF.map_apply]
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by
    split_ifs <;> simp [Cslib.Quantum.measure_apply])]
  have hsum :
      (∑ a : BitString (n + 1),
        (if y = fstBits a
          then Cslib.Quantum.measure (bvStep3 f) (norm_bvStep3 f) a else 0).toReal) =
      ∑ b : Bool,
        ‖(bvStep3 f).ofLp (Fin.append y (fun _ : Fin 1 ↦ b))‖ ^ 2 := by
    let e : BitString (n + 1) ≃ BitString n × Bool :=
      (Fin.appendEquiv n 1).symm.trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) Bool))
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hfst (p : BitString n × Bool) : fstBits (e.symm p) = p.1 := by
      funext i
      change Fin.append p.1 (fun _ : Fin 1 ↦ p.2) (Fin.castAdd 1 i) = p.1 i
      rw [Fin.append_left]
    simp only [hfst]
    rw [Finset.sum_eq_single y (fun x _ hxy ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [Ne.symm hxy]) (by simp)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [↓reduceIte, Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  trans (∑ b : Bool, ‖(bvStep3 f).ofLp (Fin.append y (fun _ : Fin 1 ↦ b))‖ ^ 2)
  · refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) hsum
    by_cases h : y = fstBits a <;> simp [h]
  · rw [Fintype.sum_bool]
    have hnorm (b : Bool) :
        ‖(bvStep3 f).ofLp (Fin.append y (fun _ : Fin 1 ↦ b))‖ ^ 2 =
          walshTransform f y ^ 2 / 2 := by
      rw [bvStep3_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, abs_signVal, one_pow, mul_one, inv_pow, Real.sq_sqrt (by positivity),
        div_eq_mul_inv]
    rw [hnorm true, hnorm false]
    ring

/-- The BV algorithm outputs `y` with nonzero probability if and only if `S_f(y) ≠ 0`
(`main.tex:203`). -/
theorem mem_support_bvMeasurePMF_iff {n : ℕ} (f : BooleanFunction n) (y : BitString n) :
    y ∈ (bvMeasurePMF f).support ↔ walshTransform f y ≠ 0 := by
  rw [PMF.mem_support_iff]
  have hne : bvMeasurePMF f y ≠ ⊤ := PMF.apply_ne_top _ _
  constructor
  · intro h hy
    apply h
    have htr : (bvMeasurePMF f y).toReal = 0 := by
      rw [bvMeasurePMF_apply_toReal, hy]
      norm_num
    exact (ENNReal.toReal_eq_zero_iff (bvMeasurePMF f y)).mp htr |>.resolve_right hne
  · intro hy hzero
    have htr : (bvMeasurePMF f y).toReal = 0 := by rw [hzero, ENNReal.toReal_zero]
    rw [bvMeasurePMF_apply_toReal, sq_eq_zero_iff] at htr
    exact hy htr

/-- For a linear function `f(x) = s · x`, BV outputs `s` with probability `1` (`main.tex:193`). -/
theorem bvMeasurePMF_linear {n : ℕ} (s : BitString n) :
    bvMeasurePMF (fun x ↦ s ⬝ᵥ x) = PMF.pure s := by
  ext y
  have hne : bvMeasurePMF (fun x ↦ s ⬝ᵥ x) y ≠ ⊤ := PMF.apply_ne_top _ _
  have hne' : (PMF.pure s) y ≠ ⊤ := PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_eq_toReal_iff' hne hne', bvMeasurePMF_apply_toReal, walshTransform_linear,
    PMF.pure_apply]
  split_ifs <;> simp

/-! ### Autocorrelation–Walsh Bridge -/

/-- Fundamental identity connecting BV sampling to differential probability:
for any `f ∈ 𝒞_{n, 1}`, `Δx ∈ 𝔽₂^n`, and `i ∈ 𝔽₂`,
`Pr_{u ~ bvMeasurePMF f}[Δx · u = i] = boolDiffProb f Δx i`. -/
theorem bvMeasurePMF_dotProduct_eq_boolDiffProb {n : ℕ} (f : BooleanFunction n)
    (Δx : BitString n) (i : Bool) :
    ((bvMeasurePMF f).toOuterMeasure {u | Δx ⬝ᵥ u = i}).toReal = boolDiffProb f Δx i := by
  have hfalse :
      ((bvMeasurePMF f).toOuterMeasure {u | Δx ⬝ᵥ u = false}).toReal =
        boolDiffProb f Δx false := by
    have hbridge := expect_signVal_diff_eq_sum_walshTransform_sq f Δx
    have hlhs := expect_signVal_diff_eq_two_mul_boolDiffProb_sub_one f Δx
    have hrhs :
        (∑ u : BitString n, signVal (Δx ⬝ᵥ u) * walshTransform f u ^ 2) =
          2 * ((bvMeasurePMF f).toOuterMeasure {u | Δx ⬝ᵥ u = false}).toReal - 1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : BitString n ↦ Δx ⬝ᵥ u = false)]
      have hp0 :
          ((bvMeasurePMF f).toOuterMeasure {u | Δx ⬝ᵥ u = false}).toReal =
            ∑ u ∈ Finset.univ.filter (fun u : BitString n ↦ Δx ⬝ᵥ u = false),
              walshTransform f u ^ 2 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [Set.mem_ofPred_eq, bvMeasurePMF_apply_toReal]
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : BitString n ↦ Δx ⬝ᵥ u = false),
          signVal (Δx ⬝ᵥ u) * walshTransform f u ^ 2 =
          ∑ u ∈ Finset.univ.filter (fun u : BitString n ↦ Δx ⬝ᵥ u = false),
            walshTransform f u ^ 2 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp [(Finset.mem_filter.mp hu).2]
      have h1 : ∑ u ∈ Finset.univ.filter (fun u : BitString n ↦ ¬Δx ⬝ᵥ u = false),
          signVal (Δx ⬝ᵥ u) * walshTransform f u ^ 2 =
          -(∑ u ∈ Finset.univ.filter (fun u : BitString n ↦ ¬Δx ⬝ᵥ u = false),
            walshTransform f u ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have htrue : Δx ⬝ᵥ u = true := by
          have hne := (Finset.mem_filter.mp hu).2
          cases hdot : Δx ⬝ᵥ u <;> simp [hdot] at hne ⊢
        simp [htrue]
      have hsum1 := sum_walshTransform_sq f
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : BitString n ↦ Δx ⬝ᵥ u = false)] at hsum1
      rw [h0, h1, hp0]
      linarith
    linarith
  cases i
  · exact hfalse
  · have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (bvMeasurePMF f) {u | Δx ⬝ᵥ u = false}
    have hset : ({u : BitString n | Δx ⬝ᵥ u = false})ᶜ = {u : BitString n | Δx ⬝ᵥ u = true} := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      cases Δx ⬝ᵥ u <;> simp
    rw [hset, hfalse] at hcompl
    have htot := boolDiffProb_add_compl f Δx
    linarith

/-! ### Algorithm 1, Theorem 1, and Theorem 2 (`main.tex:215-258`) -/

/-- The joint distribution of `q` independent runs of the Bernstein–Vazirani algorithm on
`f ∈ 𝒞_{n, 1}` (Steps 1–5 of Algorithm 1, `main.tex:226-231`). -/
noncomputable def alg1SamplesPMF {n : ℕ} (f : BooleanFunction n) (q : ℕ) :
    PMF (Fin q → BitString n) :=
  Cslib.Probability.PMF.pi fun _ : Fin q ↦ bvMeasurePMF f

/-- The solution set `Z^i = {x ∈ 𝔽₂^n | ∀ l, x · u_l = i}` computed in Step 6 of Algorithm 1
(`main.tex:232`). -/
def alg1SolSet {n q : ℕ} (W : Fin q → BitString n) (i : Bool) : Finset (BitString n) :=
  Finset.univ.filter fun x ↦ ∀ l : Fin q, x ⬝ᵥ W l = i

/-- Membership in `alg1SolSet W i`. -/
theorem mem_alg1SolSet {n q : ℕ} {W : Fin q → BitString n} {i : Bool} {x : BitString n} :
    x ∈ alg1SolSet W i ↔ ∀ l : Fin q, x ⬝ᵥ W l = i := by
  simp [alg1SolSet]

/-- The output condition of Algorithm 1 (Steps 7–11, `main.tex:233-235`): Algorithm 1 outputs
`(Z^0, Z^1)` rather than `"No"` iff `Z^0 ∪ Z^1 ⊈ {0}`. -/
def alg1Outputs {n q : ℕ} (W : Fin q → BitString n) : Prop :=
  ¬ (alg1SolSet W false ∪ alg1SolSet W true ⊆ {0})

/-- Exact probability that a vector `Δx` lies in `Z^i` after `q` independent BV runs:
`Pr[Δx ∈ Z^i] = boolDiffProb f Δx i ^ q`. -/
theorem alg1_mem_solSet_prob {n q : ℕ} (f : BooleanFunction n) (Δx : BitString n) (i : Bool) :
    ((alg1SamplesPMF f q).toOuterMeasure {W | Δx ∈ alg1SolSet W i}).toReal =
      boolDiffProb f Δx i ^ q := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsingle :
      (∑ u : BitString n, if Δx ⬝ᵥ u = i then (bvMeasurePMF f u).toReal else 0) =
        boolDiffProb f Δx i := by
    rw [← bvMeasurePMF_dotProduct_eq_boolDiffProb f Δx i,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : Δx ⬝ᵥ u = i <;> simp [h]
  trans (∏ _l : Fin q, ∑ u : BitString n,
      if Δx ⬝ᵥ u = i then (bvMeasurePMF f u).toReal else 0)
  · rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    simp only [Set.mem_ofPred_eq, mem_alg1SolSet, alg1SamplesPMF, Cslib.Probability.PMF.pi_apply,
      ENNReal.toReal_prod]
    by_cases h : ∀ l : Fin q, Δx ⬝ᵥ W l = i
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun l _ ↦ (ite_eq_left (h l)).symm
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨l₀, hl₀⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right hl₀)
  · simp [hsingle]

/-- When `1 ≤ q ≤ n`, the linear systems `Z^0` and `Z^1` in Algorithm 1 can never both collapse
to `{0}`: either `x ↦ (x · W l)_l` has a nontrivial kernel element in `Z^0`, or it is injective
and hence bijective by cardinality, yielding a nonzero preimage of the all-ones vector in `Z^1`. -/
theorem alg1Outputs_of_card_le {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (W : Fin q → BitString n) :
    alg1Outputs W := by
  let T : BitString n → BitString q := fun x l ↦ x ⬝ᵥ W l
  have hT_add (x y : BitString n) : T (x + y) = T x + T y := by
    funext l
    exact add_dotProduct x y (W l)
  by_cases hinj : Function.Injective T
  · have hcard_le : Fintype.card (BitString n) ≤ Fintype.card (BitString q) :=
      Fintype.card_le_of_injective T hinj
    have hpow_le : 2 ^ n ≤ 2 ^ q := by
      simpa only [BitString.card] using hcard_le
    have hpow_ge : 2 ^ q ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hqn
    have hcard_eq : Fintype.card (BitString n) = Fintype.card (BitString q) := by
      simp only [BitString.card]
      exact le_antisymm hpow_le hpow_ge
    have hbij : Function.Bijective T :=
      (Fintype.bijective_iff_injective_and_card T).mpr ⟨hinj, hcard_eq⟩
    obtain ⟨x, hx⟩ := hbij.2 (fun _ : Fin q ↦ true)
    have hxmem : x ∈ alg1SolSet W true := by
      rw [mem_alg1SolSet]
      intro l
      exact congrFun hx l
    have hxne : x ≠ 0 := by
      intro hx0
      have h0 : x ⬝ᵥ W ⟨0, hq1⟩ = true := (mem_alg1SolSet.mp hxmem) ⟨0, hq1⟩
      rw [hx0, zero_dotProduct] at h0
      exact Bool.false_ne_true h0
    intro hsub
    have := hsub (Finset.mem_union_right _ hxmem)
    simp [hxne] at this
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨x, y, hxy, hne⟩ := hinj
    let z : BitString n := x + y
    have hzne : z ≠ 0 := by
      intro hz0
      apply hne
      have : x + (x + y) = x + 0 := congrArg (x + ·) hz0
      simpa only [BitString.add_cancel_left, add_zero] using this.symm
    have hzmem : z ∈ alg1SolSet W false := by
      rw [mem_alg1SolSet]
      intro l
      have hTl : T z l = false := by
        rw [hT_add, hxy, BitString.add_self]
        rfl
      exact hTl
    intro hsub
    have := hsub (Finset.mem_union_left _ hzmem)
    simp [hzne] at this

/-- Elementary sharp Hoeffding bound: for all `0 < ε`, `1 - ε < exp (-2 ε^2)`. -/
theorem one_sub_lt_exp_neg_two_sq {ε : ℝ} (hε0 : 0 < ε) :
    1 - ε < Real.exp (-2 * ε ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (2 * t ^ 2)
  have hderiv (t : ℝ) :
      HasDerivAt g (-(2 * t - 1) ^ 2 * Real.exp (2 * t ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hp.const_mul 2 using 1
      ring
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s ^ 2))
        (Real.exp (2 * t ^ 2) * (4 * t)) t := h2.exp
    convert h1.mul h3 using 1
    ring
  have hcont : Continuous g := by fun_prop
  have hg_lt_one : g ε < 1 := by
    have hg0 : g 0 = 1 := by simp [g]
    by_cases hhalf : ε ≤ 1 / 2
    · have hanti : StrictAntiOn g (Set.Icc 0 ε) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 ε) hcont.continuousOn fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        have hsq : 0 < (2 * t - 1) ^ 2 := sq_pos_of_ne_zero (by linarith [ht.2])
        have hexp : 0 < Real.exp (2 * t ^ 2) := Real.exp_pos _
        nlinarith
      rw [← hg0]
      exact hanti ⟨le_refl 0, hε0.le⟩ ⟨hε0.le, le_refl ε⟩ hε0
    · push Not at hhalf
      have hanti1 : StrictAntiOn g (Set.Icc 0 (1 / 2)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2)) hcont.continuousOn fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        have hsq : 0 < (2 * t - 1) ^ 2 := sq_pos_of_ne_zero (by linarith [ht.2])
        have hexp : 0 < Real.exp (2 * t ^ 2) := Real.exp_pos _
        nlinarith
      have hanti2 : StrictAntiOn g (Set.Icc (1 / 2) ε) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) ε) hcont.continuousOn fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        have hsq : 0 < (2 * t - 1) ^ 2 := sq_pos_of_ne_zero (by linarith [ht.1])
        have hexp : 0 < Real.exp (2 * t ^ 2) := Real.exp_pos _
        nlinarith
      have h1 : g (1 / 2) < g 0 :=
        hanti1 ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num)
      have h2 : g ε < g (1 / 2) :=
        hanti2 ⟨le_refl _, hhalf.le⟩ ⟨hhalf.le, le_refl _⟩ hhalf
      linarith
  have hexp_pos : 0 < Real.exp (2 * ε ^ 2) := Real.exp_pos _
  have hmul : (1 - ε) * Real.exp (2 * ε ^ 2) < 1 := hg_lt_one
  have hneg : Real.exp (-2 * ε ^ 2) = 1 / Real.exp (2 * ε ^ 2) := by
    rw [one_div, ← Real.exp_neg]
    ring_nf
  rw [hneg, lt_div_iff₀ hexp_pos]
  linarith

/-- **Theorem 1** (`main.tex:245-249`, citing Li & Yang 2018): when Algorithm 1 is run `q ≥ 1`
times on `f ∈ 𝒞_{n, 1}`, for any vector `Δx ∈ 𝔽₂^n`, bit `i ∈ 𝔽₂`, and `0 < ε < 1`, the event
`Δx ∈ Z^i → 1 - boolDiffProb f Δx i < ε` holds with probability strictly greater than
`1 - exp (-2 q ε^2)`. -/
theorem theorem_1 {n q : ℕ} (hq : 1 ≤ q) (f : BooleanFunction n) (Δx : BitString n)
    (i : Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((alg1SamplesPMF f q).toOuterMeasure
      {W | Δx ∈ alg1SolSet W i → 1 - boolDiffProb f Δx i < ε}).toReal >
      1 - Real.exp (-2 * (q : ℝ) * ε ^ 2) := by
  by_cases hgood : 1 - boolDiffProb f Δx i < ε
  · have huniv : {W : Fin q → BitString n |
        Δx ∈ alg1SolSet W i → 1 - boolDiffProb f Δx i < ε} = Set.univ := by
      ext W
      simp [hgood]
    have hone : ((alg1SamplesPMF f q).toOuterMeasure Set.univ).toReal = 1 := by
      have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (alg1SamplesPMF f q) Set.univ
      have hemp : (alg1SamplesPMF f q).toOuterMeasure ∅ = 0 := by simp
      rw [Set.compl_univ, hemp, ENNReal.toReal_zero, add_zero] at h
      exact h
    rw [huniv, hone]
    have hexp : 0 < Real.exp (-2 * (q : ℝ) * ε ^ 2) := Real.exp_pos _
    linarith
  · have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (alg1SamplesPMF f q) {W | Δx ∈ alg1SolSet W i}
    have heq : {W : Fin q → BitString n |
        Δx ∈ alg1SolSet W i → 1 - boolDiffProb f Δx i < ε} =
        ({W : Fin q → BitString n | Δx ∈ alg1SolSet W i})ᶜ := by
      ext W
      simp [hgood]
    rw [heq]
    have hprob : ((alg1SamplesPMF f q).toOuterMeasure {W | Δx ∈ alg1SolSet W i}).toReal =
        boolDiffProb f Δx i ^ q := alg1_mem_solSet_prob f Δx i
    have hle : boolDiffProb f Δx i ≤ 1 - ε := by linarith
    have hpow_le : boolDiffProb f Δx i ^ q ≤ (1 - ε) ^ q :=
      pow_le_pow_left₀ (boolDiffProb_nonneg f Δx i) hle q
    have hbase : 1 - ε < Real.exp (-2 * ε ^ 2) := one_sub_lt_exp_neg_two_sq hε0
    have hpow_lt : (1 - ε) ^ q < Real.exp (-2 * ε ^ 2) ^ q :=
      pow_lt_pow_left₀ hbase (by linarith) (Nat.ne_of_gt hq)
    have hexp_pow : Real.exp (-2 * ε ^ 2) ^ q = Real.exp (-2 * (q : ℝ) * ε ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    linarith

/-- Corollary of Theorem 1 incorporating the Algorithm 1 output guard `alg1Outputs W`. -/
theorem theorem_1_of_alg1Outputs {n q : ℕ} (hq : 1 ≤ q) (f : BooleanFunction n)
    (Δx : BitString n) (i : Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((alg1SamplesPMF f q).toOuterMeasure
      {W | alg1Outputs W → Δx ∈ alg1SolSet W i → 1 - boolDiffProb f Δx i < ε}).toReal >
      1 - Real.exp (-2 * (q : ℝ) * ε ^ 2) := by
  refine lt_of_lt_of_le (theorem_1 hq f Δx i hε0 hε1) ?_
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  exact (alg1SamplesPMF f q).toOuterMeasure.mono fun W hW _ hmem ↦ hW hmem

/-- **Theorem 2** (`main.tex:251-255`, citing Xie & Yang 2019): if `γ_f ≤ a₀` and Algorithm 1
is run with `q(n) = n`, then for any `Δx ∉ D_f^i`, `Pr[Δx ∈ Z^i] ≤ a₀^n`.
(Holds without restricting to `a₀ < 1` or `1 ≤ n`.) -/
theorem theorem_2 {n : ℕ} (f : BooleanFunction n) {a₀ : ℝ}
    (hγ : maxNonCompleteDiffProb f ≤ a₀) {i : Bool} {Δx : BitString n}
    (hΔx : Δx ∉ completeDiffSet f i) :
    ((alg1SamplesPMF f n).toOuterMeasure {W | Δx ∈ alg1SolSet W i}).toReal ≤ a₀ ^ n := by
  rw [alg1_mem_solSet_prob]
  have hle : boolDiffProb f Δx i ≤ a₀ :=
    le_trans (boolDiffProb_le_maxNonCompleteDiffProb_of_notMem f hΔx) hγ
  exact pow_le_pow_left₀ (boolDiffProb_nonneg f Δx i) hle n

/-- Conditional form of Theorem 2: since `alg1Outputs W` holds with probability `1` for `q = n ≥ 1`,
`Pr[alg1Outputs W ∧ Δx ∈ Z^i] ≤ a₀^n` holds identically. -/
theorem theorem_2_and_alg1Outputs {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) {a₀ : ℝ}
    (hγ : maxNonCompleteDiffProb f ≤ a₀) {i : Bool} {Δx : BitString n}
    (hΔx : Δx ∉ completeDiffSet f i) :
    ((alg1SamplesPMF f n).toOuterMeasure
      {W | alg1Outputs W ∧ Δx ∈ alg1SolSet W i}).toReal ≤ a₀ ^ n := by
  have heq : {W : Fin n → BitString n | alg1Outputs W ∧ Δx ∈ alg1SolSet W i} =
      {W : Fin n → BitString n | Δx ∈ alg1SolSet W i} := by
    ext W
    simp [alg1Outputs_of_card_le hn (le_refl n) W]
  rw [heq]
  exact theorem_2 f hγ hΔx

end Papers.arxiv_2407_15126
