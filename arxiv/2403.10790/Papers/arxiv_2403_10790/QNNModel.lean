module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenxiao Fu, Min Yang, Cheng Chu, Yilun Xu,
   Gang Huang, Fan Chen, "QuantumLeak: Stealing Quantum Neural Networks from Cloud-based NISQ
   Machines", arXiv:2403.10790, https://arxiv.org/abs/2403.10790. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.GameTheory.PredictionMarket.LMSR
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Quantum Neural Networks, NISQ Noise Models, and Entanglement

Formalization of the QNN architecture, variational circuit ansatz, softmax/NLL post-processing,
SPAM and depolarizing NISQ noise models, and the Meyer–Wallach entanglement metric from Sections
II-A, IV-C, and VI (`main.tex:115-175, 295, 342-356, 422-424`) of `arXiv:2403.10790`
("QuantumLeak: Stealing Quantum Neural Networks from Cloud-based NISQ Machines").

Upstream carriers reused directly:
- `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`
  (`CslibFrontier.Computability.Circuit.Quantum.Basic`)
- `Cslib.Quantum.Gate.controlled` (`CslibFrontier.Computability.Circuit.Quantum.PhaseGates`)
- `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb` (`CslibFrontier.Foundations.Quantum.Measurement`)
- `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceRight`
  (`CslibFrontier.Foundations.Quantum.DensityMatrix`)
- `Cslib.GameTheory.PredictionMarket.lmsrPrice`, `lmsrCost`
  (`CslibFrontier.GameTheory.PredictionMarket.LMSR`)

## Main definitions

- `QubitState`, `QuantumGate`, `QuantumCircuit`: aliases for `Cslib.Quantum.{Qubits,Gate,Circuit}`.
- `mkQubit`, `rzGate`, `ryGate`, `rxGate`, `crxGate`, `vqcBlock`, `vqcAnsatz`: parameterized
  single- and two-qubit unitary gates and the `L`-layer `RZ`–`RY`–`RZ`–ring-`CRX` VQC ansatz
  (`main.tex:342`).
- `QNN`, `QNN.rawProb`, `softmax`, `logSoftmax`, `nllLoss`: QNN composition
  `Q = M ∘ U(θ) ∘ E(x)` (`main.tex:123-124`) and `LogSoftmax`-based NLL loss (`main.tex:295`).
- `IsColumnStochastic`, `spamMatrix`, `spamMitigateMatrix`, `depolarizingChannel`: 2×2 SPAM readout
  confusion/mitigation matrices (`main.tex:157`) and depolarizing noise channel (`main.tex:159`).
- `reducedQubitDensity`, `meyerWallach`, `bell2Qubit`: single-qubit reduced state and the
  Meyer–Wallach entanglement metric (`main.tex:351`).

## Main results

- `norm_mkQubit_sq`, `rzGate_add`, `vqcAnsatz_norm_eval`, `vqcBlock_length`, `vqcAnsatz_length`:
  qubit normalization, rotation group law, unit-norm preservation, and exact gate counts.
- `QNN.rawProb_nonneg`, `QNN.sum_rawProb_eq_one`, `softmax_pos`, `sum_softmax_eq_one`,
  `softmax_strictMono_iff`, `nllLoss_nonneg`, `nllLoss_eq_lmsrCost_sub`: validity of raw and
  softmax class probabilities, order/argmax preservation, and nonnegativity of NLL loss.
- `isColumnStochastic_spamMatrix`, `spam_preserves_simplex`, `spamMitigate_mulVec_spam`,
  `spam_l1_distortion_le`: SPAM probability preservation, exact inverse unfolding, and `L¹` bound.
- `isDensityMatrix_depolarizingChannel`, `depolarizingChannel_comp`, `depolarizingChannel_iter`:
  CPTP density preservation and exponential noise accumulation across `L` noisy layers.
- `purity_mem_Icc_of_isDensityMatrix_bool`, `meyerWallach_mem_Icc`, `meyerWallach_ket_eq_zero`,
  `meyerWallach_bell_eq_one`, `meyerWallach_invariant_singleQubitGate`: Meyer–Wallach bounds
  `[0, 1]`, vanishing on basis states, maximality `1` on Bell states, and invariance under local
  single-qubit unitaries.
-/

public section

namespace Papers.arxiv_2403_10790

open Matrix Finset Real
open scoped ComplexOrder

/-! ### 1. Qubits, parameterized rotation gates, and the VQC ansatz (`main.tex:119-124, 342`) -/

/-- An `n`-qubit quantum state space `ℂ^(2^n)` (`main.tex:119`). -/
abbrev QubitState (n : ℕ) := Cslib.Quantum.Qubits n

/-- A `k`-qubit unitary quantum gate (`main.tex:120`). -/
abbrev QuantumGate (k : ℕ) := Cslib.Quantum.Gate k

/-- An `n`-qubit quantum circuit (`main.tex:122`). -/
abbrev QuantumCircuit (n : ℕ) := Cslib.Quantum.Circuit n

/-- Construct a single-qubit state `α|0⟩ + β|1⟩` (`main.tex:119`). -/
noncomputable def mkQubit (α β : ℂ) : QubitState 1 :=
  WithLp.toLp 2 fun b : Fin 1 → Bool => if b 0 then β else α

/-- Coordinate evaluation of `mkQubit α β`. -/
theorem mkQubit_apply (α β : ℂ) (b : Fin 1 → Bool) :
    (mkQubit α β).ofLp b = if b 0 then β else α := by rfl

/-- Normalization identity `‖α|0⟩ + β|1⟩‖² = |α|² + |β|²` (`main.tex:119`). -/
theorem norm_mkQubit_sq (α β : ℂ) : ‖mkQubit α β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun c _ => c
      invFun := fun b => b 0
      left_inv := fun _ => rfl
      right_inv := fun b => funext fun i => by fin_cases i; rfl }
  rw [← Fintype.sum_equiv e (fun c => ‖(mkQubit α β).ofLp (e c)‖ ^ 2)
    (fun b => ‖(mkQubit α β).ofLp b‖ ^ 2) (fun _ => rfl), Fintype.sum_bool]
  simp only [e, mkQubit_apply, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ b : Fin 1 → Bool, f b = f (fun _ => false) + f (fun _ => true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun c _ => c
      invFun := fun b => b 0
      left_inv := fun _ => rfl
      right_inv := fun b => funext fun i => by fin_cases i; rfl }
  rw [← Fintype.sum_equiv e (fun c => f (e c)) f (fun _ => rfl), Fintype.sum_bool, add_comm]
  rfl

private lemma fin1_bool_eq_iff (y x : Fin 1 → Bool) : y = x ↔ y 0 = x 0 :=
  ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩

/-- Single-qubit `RZ(θ)` rotation gate `diag(e^{-iθ/2}, e^{iθ/2})` (`main.tex:342`). -/
noncomputable def rzGate (θ : ℝ) : QuantumGate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        Complex.exp (Complex.I * ((if x 0 then θ / 2 else -(θ / 2) : ℝ) : ℂ))
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_bool_eq_iff y x) rfl rfl]
    simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def]
    cases hy : y 0 <;> cases hx : x 0
    · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, add_zero, Complex.ofReal_neg,
        mul_neg, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, neg_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    · simp
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, zero_add,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩

/-- Matrix entry formula for `rzGate θ`. -/
theorem rzGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rzGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        Complex.exp (Complex.I * ((if x 0 then θ / 2 else -(θ / 2) : ℝ) : ℂ))
      else 0 := by rfl

/-- `RZ(0)` is the identity gate. -/
theorem rzGate_zero : rzGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  change (rzGate 0 : Matrix _ _ ℂ) y x = (1 : Matrix _ _ ℂ) y x
  rw [rzGate_apply, Matrix.one_apply, if_congr (fin1_bool_eq_iff y x) rfl rfl]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

/-- Group homomorphism law `RZ(θ₁ + θ₂) = RZ(θ₁) * RZ(θ₂)`. -/
theorem rzGate_add (θ₁ θ₂ : ℝ) : rzGate (θ₁ + θ₂) = rzGate θ₁ * rzGate θ₂ := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]
  simp only [rzGate_apply]
  cases hy : y 0 <;> cases hx : x 0 <;> simp only [↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false, mul_zero, zero_mul, add_zero, zero_add, ← Complex.exp_add]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Single-qubit `RY(θ)` rotation gate (`main.tex:342`). -/
noncomputable def ryGate (θ : ℝ) : QuantumGate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_bool_eq_iff y x) rfl rfl]
    simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def]
    cases hy : y 0 <;> cases hx : x 0
    · simp only [↓reduceIte, Bool.false_eq_true, map_neg, Complex.conj_ofReal]
      have hsc : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
          (-(Real.sin (θ / 2) : ℂ)) * (-(Real.sin (θ / 2) : ℂ)) =
          ((Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsc, Real.cos_sq_add_sin_sq]; norm_num
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Complex.conj_ofReal]
      ring
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, map_neg, Complex.conj_ofReal]
      ring
    · simp only [↓reduceIte, Bool.true_eq_false, Complex.conj_ofReal]
      have hsc : (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) +
          (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) =
          ((Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsc, Real.sin_sq_add_cos_sq]; norm_num⟩

/-- Matrix entry formula for `ryGate θ`. -/
theorem ryGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by rfl

/-- `RY(0)` is the identity gate. -/
theorem ryGate_zero : ryGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  change (ryGate 0 : Matrix _ _ ℂ) y x = (1 : Matrix _ _ ℂ) y x
  rw [ryGate_apply, Matrix.one_apply, if_congr (fin1_bool_eq_iff y x) rfl rfl]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

/-- Single-qubit `RX(θ)` rotation gate (`main.tex:342`). -/
noncomputable def rxGate (θ : ℝ) : QuantumGate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else -Complex.I * (Real.sin (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_bool_eq_iff y x) rfl rfl]
    simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def]
    have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    cases hy : y 0 <;> cases hx : x 0
    · simp only [↓reduceIte, Bool.false_eq_true, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, neg_neg]
      linear_combination htrig - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, neg_neg]
      ring
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, neg_neg]
      ring
    · simp only [↓reduceIte, Bool.true_eq_false, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, neg_neg]
      linear_combination htrig - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq⟩

/-- Matrix entry formula for `rxGate θ`. -/
theorem rxGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rxGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else -Complex.I * (Real.sin (θ / 2) : ℂ) := by rfl

/-- `RX(0)` is the identity gate. -/
theorem rxGate_zero : rxGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  change (rxGate 0 : Matrix _ _ ℂ) y x = (1 : Matrix _ _ ℂ) y x
  rw [rxGate_apply, Matrix.one_apply, if_congr (fin1_bool_eq_iff y x) rfl rfl]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

/-- Controlled-`RX(θ)` two-qubit entangling gate (`main.tex:342`), built via
`Cslib.Quantum.Gate.controlled`. -/
noncomputable def crxGate (θ : ℝ) : QuantumGate 2 :=
  Cslib.Quantum.Gate.controlled (rxGate θ)

/-- Single-wire embedding sending wire `0` to qubit `i : Fin n`. -/
def wireEmbed1 {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Adjacent ring wire embedding sending `0 ↦ i` and `1 ↦ (i + 1) mod n` for `2 ≤ n`
(`main.tex:342`). -/
def ringWireEmbed2 {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin 2 ↪ Fin n :=
  ⟨fun k => if k = 0 then i else ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff] at hab
      have hval : i.1 = (i.1 + 1) % n := congrArg Fin.val hab
      have hi : i.1 < n := i.2
      by_cases hlast : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have heq : i.1 + 1 = n := by omega
        rw [heq, Nat.mod_self] at hval; omega
    · exfalso
      simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff] at hab
      have hval : (i.1 + 1) % n = i.1 := congrArg Fin.val hab
      have hi : i.1 < n := i.2
      by_cases hlast : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have heq : i.1 + 1 = n := by omega
        rw [heq, Nat.mod_self] at hval; omega
    · rfl⟩

/-- Parameter bundle for one VQC block (`RZ`, `RY`, `RZ`, ring-`CRX` angles across `n` qubits;
`main.tex:342`). -/
@[ext]
structure VQCBlockParams (n : ℕ) where
  /-- First `RZ` layer angles. -/
  rz1 : Fin n → ℝ
  /-- `RY` layer angles. -/
  ry : Fin n → ℝ
  /-- Second `RZ` layer angles. -/
  rz2 : Fin n → ℝ
  /-- Ring `CRX` entanglement layer angles. -/
  crx : Fin n → ℝ

/-- One parameterized VQC block consisting of `RZ`, `RY`, `RZ`, and ring-`CRX` layers
(`main.tex:342`). -/
noncomputable def vqcBlock {n : ℕ} (hn : 2 ≤ n) (p : VQCBlockParams n) : QuantumCircuit n :=
  (List.finRange n).map (fun i => ⟨1, rzGate (p.rz1 i), wireEmbed1 i⟩) ++
  (List.finRange n).map (fun i => ⟨1, ryGate (p.ry i), wireEmbed1 i⟩) ++
  (List.finRange n).map (fun i => ⟨1, rzGate (p.rz2 i), wireEmbed1 i⟩) ++
  (List.finRange n).map (fun i => ⟨2, crxGate (p.crx i), ringWireEmbed2 hn i⟩)

/-- An `L`-layer repeated VQC ansatz (`L1`/`L2`/`L3` in `main.tex:342, 350`). -/
noncomputable def vqcAnsatz {n L : ℕ} (hn : 2 ≤ n) (params : Fin L → VQCBlockParams n) :
    QuantumCircuit n :=
  ((List.finRange L).map (fun l => vqcBlock hn (params l))).flatten

/-- Exact gate count of one `n`-qubit VQC block: `4 * n` gates (`3n` single-qubit + `n` `CRX`). -/
theorem vqcBlock_length {n : ℕ} (hn : 2 ≤ n) (p : VQCBlockParams n) :
    (vqcBlock hn p).length = 4 * n := by
  simp only [vqcBlock, List.length_append, List.length_map, List.length_finRange]
  ring

/-- Exact gate count of an `L`-layer `n`-qubit VQC ansatz: `L * (4 * n)`. -/
theorem vqcAnsatz_length {n L : ℕ} (hn : 2 ≤ n) (params : Fin L → VQCBlockParams n) :
    (vqcAnsatz hn params).length = L * (4 * n) := by
  simp only [vqcAnsatz, List.length_flatten, List.map_map, Function.comp_def,
    vqcBlock_length, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]

/-- Every `L`-layer VQC ansatz acts as a unitary isometry preserving quantum state norm
(`main.tex:120, 123`). -/
theorem vqcAnsatz_norm_eval {n L : ℕ} (hn : 2 ≤ n) (params : Fin L → VQCBlockParams n)
    (ψ : QubitState n) :
    ‖(vqcAnsatz hn params).eval ψ‖ = ‖ψ‖ :=
  Cslib.Quantum.Circuit.norm_eval (vqcAnsatz hn params) ψ

/-! ### 2. QNN pipeline `Q = M ∘ U(θ) ∘ E(x)`, Softmax, and NLL Loss (`main.tex:123-124, 295`) -/

/-- A Quantum Neural Network `Q = M ∘ U(θ) ∘ E(x)` (`main.tex:123-124`) mapping inputs in `X`
through an `n`-qubit data encoder, a unitary VQC ansatz, and a `K`-class computational-basis
measurement readout. -/
@[ext]
structure QNN (X : Type*) (n K : ℕ) where
  /-- Data encoder `E : X → QubitState n`. -/
  encoder : X → QubitState n
  /-- The data encoder prepares unit-norm quantum states. -/
  encoder_norm : ∀ x, ‖encoder x‖ = 1
  /-- Trainable unitary circuit `U(θ)`. -/
  ansatz : QuantumCircuit n
  /-- Measurement readout partitioning computational basis states into `K` classes. -/
  readout : (Fin n → Bool) → Fin K

/-- Evolved `n`-qubit state `(U(θ) ∘ E)(x)` before measurement. -/
noncomputable def QNN.evolvedState {X : Type*} {n K : ℕ} (Q : QNN X n K) (x : X) :
    QubitState n :=
  Q.ansatz.eval (Q.encoder x)

/-- Unitary circuit evolution preserves unit norm of encoded inputs. -/
theorem QNN.norm_evolvedState {X : Type*} {n K : ℕ} (Q : QNN X n K) (x : X) :
    ‖Q.evolvedState x‖ = 1 := by
  rw [QNN.evolvedState, Cslib.Quantum.Circuit.norm_eval, Q.encoder_norm]

/-- Raw probability output vector `Q(x) : Fin K → ℝ` produced by the quantum measurement layer
`M` (`main.tex:123-124, 174`). -/
noncomputable def QNN.rawProb {X : Type*} {n K : ℕ} (Q : QNN X n K) (x : X) (k : Fin K) : ℝ :=
  Cslib.Quantum.measureProb (Q.evolvedState x) (univ.filter fun b => Q.readout b = k)

/-- Every raw QNN class probability is nonnegative. -/
theorem QNN.rawProb_nonneg {X : Type*} {n K : ℕ} (Q : QNN X n K) (x : X) (k : Fin K) :
    0 ≤ Q.rawProb x k :=
  Cslib.Quantum.measureProb_nonneg _ _

/-- Raw QNN class probabilities sum to `1` across all `K` classes (`main.tex:123-124`). -/
theorem QNN.sum_rawProb_eq_one {X : Type*} {n K : ℕ} (Q : QNN X n K) (x : X) :
    ∑ k : Fin K, Q.rawProb x k = 1 := by
  simp only [QNN.rawProb, Cslib.Quantum.measureProb]
  rw [Finset.sum_fiberwise_of_maps_to (g := Q.readout)
    (f := fun b => ‖(Q.evolvedState x).ofLp b‖ ^ 2)
    (s := (univ : Finset (Fin n → Bool))) (t := (univ : Finset (Fin K)))
    (fun _ _ => mem_univ _)]
  have huniv := Cslib.Quantum.measureProb_univ (Q.evolvedState x)
  rw [Q.norm_evolvedState, one_pow] at huniv
  simpa [Cslib.Quantum.measureProb] using huniv

/-- Every raw QNN class probability lies in `[0, 1]`. -/
theorem QNN.rawProb_le_one {X : Type*} {n K : ℕ} (Q : QNN X n K) (x : X) (k : Fin K) :
    Q.rawProb x k ≤ 1 := by
  have hle : Q.rawProb x k ≤ ∑ j : Fin K, Q.rawProb x j :=
    single_le_sum (fun j _ => Q.rawProb_nonneg x j) (mem_univ k)
  linarith [Q.sum_rawProb_eq_one x]

/-- Classical softmax post-processing on a `K`-class raw output vector (`main.tex:124, 174`),
reusing `Cslib.GameTheory.PredictionMarket.lmsrPrice 1`. -/
noncomputable abbrev softmax {K : ℕ} (z : Fin K → ℝ) : Fin K → ℝ :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice 1 z

/-- `LogSoftmax` post-processing (`main.tex:295`). -/
noncomputable def logSoftmax {K : ℕ} (z : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.log (softmax z k)

/-- Negative log-likelihood (NLL) loss via `LogSoftmax` (`main.tex:295`). -/
noncomputable def nllLoss {K : ℕ} (z : Fin K → ℝ) (y : Fin K) : ℝ :=
  -logSoftmax z y

/-- Every softmax probability is strictly positive for `0 < K`. -/
theorem softmax_pos {K : ℕ} [NeZero K] (z : Fin K → ℝ) (k : Fin K) : 0 < softmax z k :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice_pos 1 z k

/-- Softmax outputs sum to `1` for `0 < K`. -/
theorem sum_softmax_eq_one {K : ℕ} [NeZero K] (z : Fin K → ℝ) : ∑ k : Fin K, softmax z k = 1 :=
  Cslib.GameTheory.PredictionMarket.sum_lmsrPrice 1 z

/-- Adding a constant shift to all logits leaves `softmax` unchanged. -/
theorem softmax_add_const {K : ℕ} (z : Fin K → ℝ) (c : ℝ) :
    softmax (fun k => z k + c) = softmax z :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice_add_const z c

/-- Softmax strictly preserves coordinate ordering (and thus predicted `argmax` labels;
`main.tex:124`). -/
theorem softmax_strictMono_iff {K : ℕ} [NeZero K] (z : Fin K → ℝ) (j k : Fin K) :
    softmax z j < softmax z k ↔ z j < z k := by
  simp only [softmax, Cslib.GameTheory.PredictionMarket.lmsrPrice_apply, div_one]
  have hden : 0 < ∑ i : Fin K, Real.exp (z i) :=
    sum_pos (fun i _ => Real.exp_pos (z i)) univ_nonempty
  rw [div_lt_div_iff_of_pos_right hden, Real.exp_lt_exp]

/-- Exact LogSumExp identity for NLL loss: `nllLoss z y = lmsrCost 1 z - z y` (`main.tex:295`). -/
theorem nllLoss_eq_lmsrCost_sub {K : ℕ} [NeZero K] (z : Fin K → ℝ) (y : Fin K) :
    nllLoss z y = Cslib.GameTheory.PredictionMarket.lmsrCost 1 z - z y := by
  have h := Cslib.GameTheory.PredictionMarket.sub_lmsrCost_eq_mul_log_lmsrPrice
    (b := 1) one_pos z y
  simp only [one_mul] at h
  rw [nllLoss, logSoftmax]
  linarith

/-- Nonnegativity of `nllLoss z y` for all logits `z` and target labels `y`. -/
theorem nllLoss_nonneg {K : ℕ} [NeZero K] (z : Fin K → ℝ) (y : Fin K) : 0 ≤ nllLoss z y := by
  rw [nllLoss, logSoftmax, neg_nonneg]
  have hpos := softmax_pos z y
  have hle : softmax z y ≤ 1 := by
    have h1 : softmax z y ≤ ∑ k : Fin K, softmax z k :=
      single_le_sum (fun k _ => (softmax_pos z k).le) (mem_univ y)
    linarith [sum_softmax_eq_one z]
  exact Real.log_nonpos hpos.le hle

/-- Shift invariance of `nllLoss`: adding a constant `c` to every logit preserves NLL loss. -/
theorem nllLoss_add_const {K : ℕ} (z : Fin K → ℝ) (c : ℝ) (y : Fin K) :
    nllLoss (fun k => z k + c) y = nllLoss z y := by
  simp only [nllLoss, logSoftmax, softmax_add_const]

/-! ### 3. NISQ Noise Models: 2×2 SPAM matrix and depolarizing channel (`main.tex:157-159`) -/

/-- A square real matrix is column-stochastic when all entries are nonnegative and every column
sums to `1`. -/
def IsColumnStochastic {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 1

/-- Two-by-two single-qubit SPAM readout confusion matrix with `|0⟩ → |1⟩` flip probability `e₀`
and `|1⟩ → |0⟩` flip probability `e₁` (`main.tex:157`). -/
def spamMatrix (e₀ e₁ : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | false, false => 1 - e₀
    | true, false => e₀
    | false, true => e₁
    | true, true => 1 - e₁

/-- Explicit readout-error mitigation (unfolding) inverse matrix for `spamMatrix e₀ e₁`
(`main.tex:157`). -/
noncomputable def spamMitigateMatrix (e₀ e₁ : ℝ) : Matrix Bool Bool ℝ :=
  (1 - e₀ - e₁)⁻¹ • Matrix.of fun i j =>
    match i, j with
    | false, false => 1 - e₁
    | true, false => -e₀
    | false, true => -e₁
    | true, true => 1 - e₀

/-- For error rates `e₀, e₁ ∈ [0, 1]`, `spamMatrix e₀ e₁` is column-stochastic (`main.tex:157`). -/
theorem isColumnStochastic_spamMatrix {e₀ e₁ : ℝ} (he₀ : e₀ ∈ Set.Icc 0 1)
    (he₁ : e₁ ∈ Set.Icc 0 1) :
    IsColumnStochastic (spamMatrix e₀ e₁) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · cases i <;> cases j <;> simp only [spamMatrix, Matrix.of_apply] <;> linarith [he₀.1, he₀.2,
      he₁.1, he₁.2]
  · cases j <;> simp [spamMatrix]

/-- Any column-stochastic readout matrix maps probability vectors into probability vectors. -/
theorem spam_preserves_simplex {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsColumnStochastic M) {p : ι → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) :
    (∀ i, 0 ≤ (M *ᵥ p) i) ∧ ∑ i, (M *ᵥ p) i = 1 := by
  constructor
  · intro i
    rw [Matrix.mulVec, dotProduct]
    exact sum_nonneg fun j _ => mul_nonneg (hM.1 i j) (hp0 j)
  · simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hM.2, one_mul]
    exact hp1

/-- Exact readout-error unfolding/mitigation (`main.tex:157`): whenever `e₀ + e₁ ≠ 1`,
`spamMitigateMatrix e₀ e₁` is a left inverse to `spamMatrix e₀ e₁`. -/
theorem spamMitigate_mul_spam {e₀ e₁ : ℝ} (hdet : e₀ + e₁ ≠ 1) :
    spamMitigateMatrix e₀ e₁ * spamMatrix e₀ e₁ = 1 := by
  have hne : 1 - e₀ - e₁ ≠ 0 := by intro h; exact hdet (by linarith)
  ext i j
  simp only [spamMitigateMatrix, spamMatrix, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.one_apply, Fintype.sum_bool, smul_eq_mul]
  cases i <;> cases j <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
    field_simp [hne] <;> ring

/-- Applying `spamMitigateMatrix` to noisy SPAM readout probabilities exactly recovers the ideal
probability vector (`main.tex:157`). -/
theorem spamMitigate_mulVec_spam {e₀ e₁ : ℝ} (hdet : e₀ + e₁ ≠ 1) (p : Bool → ℝ) :
    spamMitigateMatrix e₀ e₁ *ᵥ (spamMatrix e₀ e₁ *ᵥ p) = p := by
  rw [Matrix.mulVec_mulVec, spamMitigate_mul_spam hdet, Matrix.one_mulVec]

/-- Exact `L¹` distortion bound induced by SPAM readout error rates `e₀, e₁ ∈ [0, 1]`. -/
theorem spam_l1_distortion_le {e₀ e₁ : ℝ} (he₀ : e₀ ∈ Set.Icc 0 1) (he₁ : e₁ ∈ Set.Icc 0 1)
    {p : Bool → ℝ} (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) :
    ∑ b : Bool, |(spamMatrix e₀ e₁ *ᵥ p) b - p b| ≤ 2 * max e₀ e₁ := by
  rw [Fintype.sum_bool] at hp1 ⊢
  have hfalse : (spamMatrix e₀ e₁ *ᵥ p) false - p false = e₁ * p true - e₀ * p false := by
    simp only [spamMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_bool]
    ring
  have htrue : (spamMatrix e₀ e₁ *ᵥ p) true - p true = e₀ * p false - e₁ * p true := by
    simp only [spamMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_bool]
    ring
  rw [hfalse, htrue]
  have h1 : |e₁ * p true - e₀ * p false| ≤ max e₀ e₁ := by
    calc
      |e₁ * p true - e₀ * p false| ≤ |e₁ * p true| + |e₀ * p false| := abs_sub _ _
      _ = e₁ * p true + e₀ * p false := by
        rw [abs_of_nonneg (mul_nonneg he₁.1 (hp0 true)),
          abs_of_nonneg (mul_nonneg he₀.1 (hp0 false))]
      _ ≤ max e₀ e₁ * p true + max e₀ e₁ * p false :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_right e₀ e₁) (hp0 true))
          (mul_le_mul_of_nonneg_right (le_max_left e₀ e₁) (hp0 false))
      _ = max e₀ e₁ * (p true + p false) := by ring
      _ = max e₀ e₁ := by rw [hp1, mul_one]
  have h2 : |e₀ * p false - e₁ * p true| = |e₁ * p true - e₀ * p false| := abs_sub_comm _ _
  linarith

/-- Depolarizing quantum noise channel `E_p(ρ) = (1 - p) ρ + (p / d) I` on `d = |ι|`-dimensional
density matrices (`main.tex:159`). -/
noncomputable def depolarizingChannel {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + ((p / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

/-- The depolarizing channel maps valid density matrices to valid density matrices for
`p ∈ [0, 1]` (`main.tex:159`). -/
theorem isDensityMatrix_depolarizingChannel {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (depolarizingChannel p ρ) := by
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h1p : (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast (sub_nonneg.mpr hp.2 : 0 ≤ 1 - p)
  have hpd : (0 : ℂ) ≤ ((p / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast div_nonneg hp.1 hd_pos.le
  constructor
  · exact (hρ.posSemidef.smul h1p).add (Matrix.PosSemidef.one.smul hpd)
  · simp only [depolarizingChannel, Matrix.trace_add, Matrix.trace_smul, hρ.trace_eq_one,
      Matrix.trace_one, smul_eq_mul, mul_one]
    have hd_ne : ((Fintype.card ι : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    push_cast
    field_simp [hd_ne]
    ring

/-- Composition law of depolarizing noise: applying depolarizing channels with rates `p₁` then `p₂`
equals a single depolarizing channel with rate `1 - (1 - p₁)(1 - p₂)`. -/
theorem depolarizingChannel_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₁ p₂ : ℝ) {ρ : Matrix ι ι ℂ} :
    depolarizingChannel p₂ (depolarizingChannel p₁ ρ) =
      depolarizingChannel (1 - (1 - p₁) * (1 - p₂)) ρ := by
  simp only [depolarizingChannel, smul_add, smul_smul, add_assoc, ← add_smul]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Iterating `L` depolarizing noise layers of rate `p` produces effective depolarization rate
`1 - (1 - p)^L` (`main.tex:159, 455`). -/
theorem depolarizingChannel_iter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (L : ℕ) (ρ : Matrix ι ι ℂ) :
    (depolarizingChannel p)^[L] ρ = depolarizingChannel (1 - (1 - p) ^ L) ρ := by
  induction L generalizing ρ with
  | zero =>
    simp [depolarizingChannel]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, depolarizingChannel_comp]
    congr 1
    ring

/-! ### 4. Meyer–Wallach Entanglement Metric (`main.tex:351, 423`) -/

/-- Reindexing equivalence splitting qubit `j : Fin n` off from the remaining `n - 1` qubits. -/
def splitQubitEquiv {n : ℕ} (j : Fin n) :
    (Fin n → Bool) ≃ Bool × ({i : Fin n // i ≠ j} → Bool) where
  toFun b := (b j, fun i => b i.1)
  invFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  left_inv b := by
    ext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i i
      simp [i.2]

/-- Single-qubit reduced density matrix `ρ_j = Tr_{-j}(|ψ⟩⟨ψ|)` of an `n`-qubit state `ψ`
(`main.tex:351`). -/
noncomputable def reducedQubitDensity {n : ℕ} (ψ : QubitState n) (j : Fin n) :
    Matrix Bool Bool ℂ :=
  Cslib.Quantum.partialTraceRight
    ((Cslib.Quantum.pureState ψ).submatrix (splitQubitEquiv j).symm (splitQubitEquiv j).symm)

/-- Entrywise formula for `reducedQubitDensity ψ j`. -/
theorem reducedQubitDensity_apply {n : ℕ} (ψ : QubitState n) (j : Fin n) (a b : Bool) :
    reducedQubitDensity ψ j a b =
      ∑ r : {i : Fin n // i ≠ j} → Bool,
        ψ.ofLp ((splitQubitEquiv j).symm (a, r)) *
          star (ψ.ofLp ((splitQubitEquiv j).symm (b, r))) := by
  simp only [reducedQubitDensity, Cslib.Quantum.partialTraceRight_apply, Matrix.submatrix_apply,
    Cslib.Quantum.pureState_apply]

/-- For every unit `n`-qubit state `ψ`, the single-qubit reduced state `reducedQubitDensity ψ j`
is a valid `2 × 2` density matrix. -/
theorem isDensityMatrix_reducedQubitDensity {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1)
    (j : Fin n) :
    Cslib.Quantum.IsDensityMatrix (reducedQubitDensity ψ j) := by
  have hpure : Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.pureState ψ) :=
    Cslib.Quantum.isDensityMatrix_pureState hψ
  have hsub : Cslib.Quantum.IsDensityMatrix
      ((Cslib.Quantum.pureState ψ).submatrix (splitQubitEquiv j).symm (splitQubitEquiv j).symm) :=
    by
      constructor
      · exact hpure.posSemidef.submatrix _
      · rw [Matrix.trace]
        have htr := hpure.trace_eq_one
        rw [Matrix.trace] at htr
        rw [← htr]
        exact Fintype.sum_equiv (splitQubitEquiv j).symm _ _ fun p => rfl
  exact hsub.partialTraceRight

private lemma complex_star_mul_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma complex_mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, complex_star_mul_re]

private lemma norm_sq_offdiag_le_mul_diag {ρ : Matrix Bool Bool ℂ} (hρ : ρ.PosSemidef) :
    ‖ρ false true‖ ^ 2 ≤ (ρ false false).re * (ρ true true).re := by
  have hH : ρ.IsHermitian := hρ.isHermitian
  have hff_im : (ρ false false).im = 0 := by
    have h := congrFun (congrFun hH false) false
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have htt_im : (ρ true true).im = 0 := by
    have h := congrFun (congrFun hH true) true
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have htf : ρ true false = star (ρ false true) := by
    have h := congrFun (congrFun hH true) false
    simpa [Matrix.conjTranspose_apply] using h.symm
  set a : ℝ := (ρ false false).re
  set d : ℝ := (ρ true true).re
  set z : ℂ := ρ false true
  have hft : ρ false true = z := rfl
  have hff : ρ false false = (a : ℂ) := Complex.ext rfl (by simp [hff_im])
  have htt : ρ true true = (d : ℂ) := Complex.ext rfl (by simp [htt_im])
  have ha0 : 0 ≤ a := by
    have := hρ.diag_nonneg (i := false)
    rw [hff] at this
    exact_mod_cast this
  have hd0 : 0 ≤ d := by
    have := hρ.diag_nonneg (i := true)
    rw [htt] at this
    exact_mod_cast this
  have hform : ∀ v : Bool → ℂ, 0 ≤ (star v ⬝ᵥ (ρ *ᵥ v)).re := by
    intro v
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 v
    exact (Complex.le_def.mp h0).1
  by_cases ha : a = 0
  · rw [ha, zero_mul]
    by_contra hpos
    push Not at hpos
    set t : ℝ := (d + 1) / (2 * ‖z‖ ^ 2)
    let v : Bool → ℂ := fun b => if b then (-1 : ℂ) else (t : ℂ) * z
    have hv := hform v
    have hcalc : (star v ⬝ᵥ (ρ *ᵥ v)).re = d - 2 * t * ‖z‖ ^ 2 := by
      simp only [v, dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply, ↓reduceIte,
        Bool.false_eq_true, hff, ha, Complex.ofReal_zero, zero_mul, htt, htf, hft]
      have hrew :
          star (-1 : ℂ) * ((d : ℂ) * -1 + star z * ((t : ℂ) * z)) +
              star ((t : ℂ) * z) * (z * -1 + 0) =
            (d : ℂ) - (t : ℂ) * (star z * z) - (t : ℂ) * (z * star z) := by
        simp only [map_neg, map_one, map_mul, Complex.star_def, Complex.conj_ofReal]
        ring
      rw [hrew, Complex.sub_re, Complex.sub_re, Complex.ofReal_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, complex_star_mul_re, complex_mul_star_re]
      ring
    rw [hcalc] at hv
    have hzne : ‖z‖ ≠ 0 := by intro hz; simp [hz] at hpos
    have htval : 2 * t * ‖z‖ ^ 2 = d + 1 := by
      dsimp [t]
      field_simp [hzne]
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    let v : Bool → ℂ := fun b => if b then (a : ℂ) else -z
    have hv := hform v
    have hcalc : (star v ⬝ᵥ (ρ *ᵥ v)).re = a * (a * d - ‖z‖ ^ 2) := by
      simp only [v, dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply, ↓reduceIte,
        Bool.false_eq_true, hff, htt, htf, hft]
      have hrew :
          star (a : ℂ) * ((d : ℂ) * (a : ℂ) + star z * -z) +
              star (-z) * (z * (a : ℂ) + (a : ℂ) * -z) =
            (a : ℂ) * ((a : ℂ) * (d : ℂ) - star z * z) := by
        simp only [Complex.star_def, Complex.conj_ofReal]
        ring
      rw [hrew, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
        complex_star_mul_re]
    rw [hcalc] at hv
    have hnonneg : 0 ≤ a * d - ‖z‖ ^ 2 := nonneg_of_mul_nonneg_right hv ha_pos
    linarith

/-- Universal purity bounds for any single-qubit density matrix `ρ`:
`1 / 2 ≤ Re(Tr(ρ²)) ≤ 1`. -/
theorem purity_mem_Icc_of_isDensityMatrix_bool {ρ : Matrix Bool Bool ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (ρ * ρ).trace.re ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hff_im : (ρ false false).im = 0 := by
    have h := congrFun (congrFun hH false) false
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have htt_im : (ρ true true).im = 0 := by
    have h := congrFun (congrFun hH true) true
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have htf : ρ true false = star (ρ false true) := by
    have h := congrFun (congrFun hH true) false
    simpa [Matrix.conjTranspose_apply] using h.symm
  set a : ℝ := (ρ false false).re
  set d : ℝ := (ρ true true).re
  set z : ℂ := ρ false true
  have hft : ρ false true = z := rfl
  have hff : ρ false false = (a : ℂ) := Complex.ext rfl (by simp [hff_im])
  have htt : ρ true true = (d : ℂ) := Complex.ext rfl (by simp [htt_im])
  have htr : a + d = 1 := by
    have h := congrArg Complex.re hρ.trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, Complex.add_re,
      Complex.one_re] at h
    linarith
  have hpurity : (ρ * ρ).trace.re = a ^ 2 + d ^ 2 + 2 * ‖z‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, hff, htt, htf,
      hft, Complex.add_re]
    have h3 : ((a : ℂ) * (a : ℂ)).re = a ^ 2 := by simp [sq]
    have h4 : ((d : ℂ) * (d : ℂ)).re = d ^ 2 := by simp [sq]
    rw [complex_mul_star_re, complex_star_mul_re, h3, h4]
    ring
  have hdet := norm_sq_offdiag_le_mul_diag hρ.posSemidef
  rw [hpurity]
  constructor
  · nlinarith [sq_nonneg (a - d), sq_nonneg ‖z‖]
  · nlinarith [htr, hdet]

/-- Meyer–Wallach global entanglement measure
`Q(|ψ⟩) = 2 * (1 - (1 / n) * ∑ j, Re(Tr(ρ_j²)))` (`main.tex:351`). -/
noncomputable def meyerWallach {n : ℕ} (ψ : QubitState n) : ℝ :=
  2 * (1 - (∑ j : Fin n, (reducedQubitDensity ψ j * reducedQubitDensity ψ j).trace.re) / n)

/-- For every `n ≥ 1` and unit `n`-qubit state `ψ`, `meyerWallach ψ ∈ [0, 1]` (`main.tex:351`). -/
theorem meyerWallach_mem_Icc {n : ℕ} (hn : 0 < n) {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    meyerWallach ψ ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlo : (n : ℝ) * (1 / 2) ≤
      ∑ j : Fin n, (reducedQubitDensity ψ j * reducedQubitDensity ψ j).trace.re := by
    have h1 : ∑ _j : Fin n, (1 / 2 : ℝ) ≤
        ∑ j : Fin n, (reducedQubitDensity ψ j * reducedQubitDensity ψ j).trace.re :=
      sum_le_sum fun j _ =>
        (purity_mem_Icc_of_isDensityMatrix_bool (isDensityMatrix_reducedQubitDensity hψ j)).1
    simpa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hhi : ∑ j : Fin n, (reducedQubitDensity ψ j * reducedQubitDensity ψ j).trace.re ≤ n := by
    have h1 : ∑ j : Fin n, (reducedQubitDensity ψ j * reducedQubitDensity ψ j).trace.re ≤
        ∑ _j : Fin n, (1 : ℝ) :=
      sum_le_sum fun j _ =>
        (purity_mem_Icc_of_isDensityMatrix_bool (isDensityMatrix_reducedQubitDensity hψ j)).2
    simpa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have havg_lo : 1 / 2 ≤
      (∑ j : Fin n, (reducedQubitDensity ψ j * reducedQubitDensity ψ j).trace.re) / n := by
    rw [le_div_iff₀ hn_pos]; linarith
  have havg_hi :
      (∑ j : Fin n, (reducedQubitDensity ψ j * reducedQubitDensity ψ j).trace.re) / n ≤ 1 := by
    rw [div_le_iff₀ hn_pos]; linarith
  rw [meyerWallach]
  constructor <;> linarith

/-- Every computational basis state `|x⟩` is completely unentangled (`meyerWallach (ket x) = 0`). -/
theorem meyerWallach_ket_eq_zero {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    meyerWallach (Cslib.Quantum.ket x) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm : ∀ j : Fin n,
      (reducedQubitDensity (Cslib.Quantum.ket x) j *
        reducedQubitDensity (Cslib.Quantum.ket x) j).trace.re = 1 := by
    intro j
    have hentry : ∀ a b : Bool,
        reducedQubitDensity (Cslib.Quantum.ket x) j a b =
          if a = x j ∧ b = x j then 1 else 0 := by
      intro a b
      rw [reducedQubitDensity_apply]
      let r₀ : {i : Fin n // i ≠ j} → Bool := fun i => x i.1
      rw [Finset.sum_eq_single r₀]
      · simp only [Cslib.Quantum.ket_apply]
        have ha : (splitQubitEquiv j).symm (a, r₀) = x ↔ a = x j := by
          constructor
          · intro h
            have := congrFun h j
            simpa [splitQubitEquiv] using this
          · intro h
            ext i
            by_cases hi : i = j
            · subst hi; simp [splitQubitEquiv, h]
            · simp [splitQubitEquiv, hi, r₀]
        have hb : (splitQubitEquiv j).symm (b, r₀) = x ↔ b = x j := by
          constructor
          · intro h
            have := congrFun h j
            simpa [splitQubitEquiv] using this
          · intro h
            ext i
            by_cases hi : i = j
            · subst hi; simp [splitQubitEquiv, h]
            · simp [splitQubitEquiv, hi, r₀]
        simp only [ha, hb]
        by_cases h1 : a = x j <;> by_cases h2 : b = x j <;> simp [h1, h2]
      · intro r _ hr
        have hne : (splitQubitEquiv j).symm (a, r) ≠ x := by
          intro h
          apply hr
          ext i
          have := congrFun h i.1
          simpa [splitQubitEquiv, i.2, r₀] using this
        simp [Cslib.Quantum.ket_apply, hne]
      · intro h; exact absurd (mem_univ r₀) h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, hentry]
    cases x j <;> simp
  simp only [meyerWallach, hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_self hn_ne, sub_self, mul_zero]

/-- Two-qubit maximally entangled Bell state `(|00⟩ + |11⟩) / √2`. -/
noncomputable def bell2Qubit : QubitState 2 :=
  WithLp.toLp 2 fun b : Fin 2 → Bool =>
    if b 0 = b 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- `bell2Qubit` has unit norm. -/
theorem norm_bell2Qubit : ‖bell2Qubit‖ = 1 := by
  have hval : ∀ b : Fin 2 → Bool,
      bell2Qubit.ofLp b = if b 0 = b 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := fun _ => rfl
  have hsq : ‖bell2Qubit‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let e : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun b => (b 0, b 1)
        left_inv := fun _ => rfl
        right_inv := fun b => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e (fun p => ‖bell2Qubit.ofLp (e p)‖ ^ 2)
      (fun b => ‖bell2Qubit.ofLp b‖ ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [hval]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool, ↓reduceIte]
    norm_num
  nlinarith [norm_nonneg bell2Qubit]

/-- The 2-qubit Bell state achieves maximum Meyer–Wallach entanglement `1` (`main.tex:351`). -/
theorem meyerWallach_bell_eq_one : meyerWallach bell2Qubit = 1 := by
  have hval : ∀ b : Fin 2 → Bool,
      bell2Qubit.ofLp b = if b 0 = b 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := fun _ => rfl
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hred : ∀ j : Fin 2, ∀ a b : Bool,
      reducedQubitDensity bell2Qubit j a b = if a = b then ((1 / 2 : ℝ) : ℂ) else 0 := by
    intro j a b
    rw [reducedQubitDensity_apply]
    fin_cases j
    · change ∑ r, bell2Qubit.ofLp ((splitQubitEquiv 0).symm (a, r)) *
          star (bell2Qubit.ofLp ((splitQubitEquiv 0).symm (b, r))) = _
      let e : Bool ≃ ({i : Fin 2 // i ≠ (0 : Fin 2)} → Bool) :=
        { toFun := fun c _ => c
          invFun := fun r => r ⟨1, by decide⟩
          left_inv := fun _ => rfl
          right_inv := fun r => by
            ext ⟨i, hi⟩
            fin_cases i
            · exact absurd rfl hi
            · rfl }
      rw [← Fintype.sum_equiv e
        (fun c => bell2Qubit.ofLp ((splitQubitEquiv 0).symm (a, e c)) *
          star (bell2Qubit.ofLp ((splitQubitEquiv 0).symm (b, e c))))
        (fun r => bell2Qubit.ofLp ((splitQubitEquiv 0).symm (a, r)) *
          star (bell2Qubit.ofLp ((splitQubitEquiv 0).symm (b, r))))
        (fun _ => rfl), Fintype.sum_bool]
      simp_rw [hval]
      simp only [e, splitQubitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      cases a <;> cases b <;> simp [hsq2]
    · change ∑ r, bell2Qubit.ofLp ((splitQubitEquiv 1).symm (a, r)) *
          star (bell2Qubit.ofLp ((splitQubitEquiv 1).symm (b, r))) = _
      let e : Bool ≃ ({i : Fin 2 // i ≠ (1 : Fin 2)} → Bool) :=
        { toFun := fun c _ => c
          invFun := fun r => r ⟨0, by decide⟩
          left_inv := fun _ => rfl
          right_inv := fun r => by
            ext ⟨i, hi⟩
            fin_cases i
            · rfl
            · exact absurd rfl hi }
      rw [← Fintype.sum_equiv e
        (fun c => bell2Qubit.ofLp ((splitQubitEquiv 1).symm (a, e c)) *
          star (bell2Qubit.ofLp ((splitQubitEquiv 1).symm (b, e c))))
        (fun r => bell2Qubit.ofLp ((splitQubitEquiv 1).symm (a, r)) *
          star (bell2Qubit.ofLp ((splitQubitEquiv 1).symm (b, r))))
        (fun _ => rfl), Fintype.sum_bool]
      simp_rw [hval]
      simp only [e, splitQubitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      cases a <;> cases b <;> simp [hsq2]
  have hpurity : ∀ j : Fin 2,
      (reducedQubitDensity bell2Qubit j * reducedQubitDensity bell2Qubit j).trace.re = 1 / 2 := by
    intro j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, hred]
    norm_num
  simp only [meyerWallach, hpurity, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **Local unitary invariance of Meyer–Wallach entanglement (`main.tex:351, 423`)**: applying any
single-qubit unitary gate `U` to wire `k : Fin n` leaves the Meyer–Wallach entanglement unchanged
(demonstrating that single-qubit rotations alone cannot generate entanglement without 2-qubit
entangling gates such as `CRX` or `CNOT`). -/
theorem meyerWallach_invariant_singleQubitGate {n : ℕ} (k : Fin n) (U : QuantumGate 1)
    (ψ : QubitState n) :
    meyerWallach (Cslib.Quantum.PlacedGate.eval ⟨1, U, wireEmbed1 k⟩ ψ) = meyerWallach ψ := by
  let U2 : Matrix Bool Bool ℂ :=
    Matrix.of fun a b => (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b)
  have hU2_unit : U2 ∈ Matrix.unitaryGroup Bool ℂ := by
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    have heq : U2 = (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).submatrix e e := rfl
    rw [heq]
    exact Matrix.submatrix_equiv_mem_unitary.mpr U.2
  have hU2_mul_star : U2 * U2ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU2_unit
  have hU2_star_mul : U2ᴴ * U2 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU2_unit
  set φ := Cslib.Quantum.PlacedGate.eval ⟨1, U, wireEmbed1 k⟩ ψ
  have hφ_apply : ∀ b : Fin n → Bool,
      φ.ofLp b = ∑ c : Bool, U2 (b k) c * ψ.ofLp (Function.update b k c) := by
    intro b
    change ((Cslib.Quantum.PlacedGate.matrix ⟨1, U, wireEmbed1 k⟩ : Matrix _ _ ℂ) *ᵥ ψ.ofLp) b = _
    rw [Matrix.mulVec, dotProduct]
    have hfilt : ∀ x : Fin n → Bool,
        (Cslib.Quantum.PlacedGate.matrix ⟨1, U, wireEmbed1 k⟩ : Matrix _ _ ℂ) b x * ψ.ofLp x =
          if ∀ i, i ≠ k → b i = x i then U2 (b k) (x k) * ψ.ofLp x else 0 := by
      intro x
      rw [Cslib.Quantum.PlacedGate.matrix_apply]
      have hcond : (∀ j, (¬∃ i : Fin 1, wireEmbed1 k i = j) → b j = x j) ↔ ∀ j, j ≠ k → b j = x j :=
        by
          constructor
          · intro h j hj
            exact h j (fun ⟨_, hi⟩ => hj hi.symm)
          · intro h j hj
            exact h j (fun hjk => hj ⟨0, hjk.symm⟩)
      rw [if_congr hcond rfl rfl]
      split_ifs with hc
      · congr 1
      · simp
    simp_rw [hfilt]
    rw [← Finset.sum_filter]
    let f : Bool → (Fin n → Bool) := fun c => Function.update b k c
    have hbij : Finset.univ.filter (fun x : Fin n → Bool => ∀ i, i ≠ k → b i = x i) =
        Finset.univ.image f := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hx
        refine ⟨x k, ?_⟩
        ext i
        by_cases hik : i = k
        · subst hik; simp [f]
        · simp [f, hik, (hx i hik).symm]
      · rintro ⟨c, rfl⟩ i hi
        simp [f, hi]
    rw [hbij, Finset.sum_image]
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp [f]
    · intro c₁ _ c₂ _ heq
      have := congrFun heq k
      simpa [f] using this
  suffices hpurity_eq : ∀ j : Fin n,
      (reducedQubitDensity φ j * reducedQubitDensity φ j).trace =
        (reducedQubitDensity ψ j * reducedQubitDensity ψ j).trace by
    simp only [meyerWallach]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpurity_eq j]
  intro j
  by_cases hjk : j = k
  · subst hjk
    have hconj : reducedQubitDensity φ j = U2 * reducedQubitDensity ψ j * U2ᴴ := by
      ext a b
      rw [reducedQubitDensity_apply]
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, hφ_apply, reducedQubitDensity_apply]
      have hupd : ∀ (x c : Bool) (r : {i : Fin n // i ≠ j} → Bool),
          Function.update ((splitQubitEquiv j).symm (x, r)) j c =
            (splitQubitEquiv j).symm (c, r) := by
        intro x c r
        ext i
        by_cases hij : i = j
        · subst hij; simp [splitQubitEquiv]
        · simp [splitQubitEquiv, hij]
      have hcoord : ∀ (x : Bool) (r : {i : Fin n // i ≠ j} → Bool),
          (splitQubitEquiv j).symm (x, r) j = x := fun _ _ => by simp [splitQubitEquiv]
      simp_rw [hcoord, hupd, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hconj]
    calc
      (U2 * reducedQubitDensity ψ j * U2ᴴ * (U2 * reducedQubitDensity ψ j * U2ᴴ)).trace
          = (U2 * reducedQubitDensity ψ j * (U2ᴴ * U2) * reducedQubitDensity ψ j * U2ᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (U2 * ((reducedQubitDensity ψ j * reducedQubitDensity ψ j) * U2ᴴ)).trace := by
            rw [hU2_star_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((reducedQubitDensity ψ j * reducedQubitDensity ψ j) * (U2ᴴ * U2)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (reducedQubitDensity ψ j * reducedQubitDensity ψ j).trace := by
            rw [hU2_star_mul, Matrix.mul_one]
  · have hsame : reducedQubitDensity φ j = reducedQubitDensity ψ j := by
      ext a b
      rw [reducedQubitDensity_apply, reducedQubitDensity_apply]
      let k' : {i : Fin n // i ≠ j} := ⟨k, Ne.symm hjk⟩
      let eR : ({i : Fin n // i ≠ j} → Bool) ≃
          Bool × ({i : {i : Fin n // i ≠ j} // i ≠ k'} → Bool) :=
        { toFun := fun r => (r k', fun s => r s.1)
          invFun := fun p s => if h : s = k' then p.1 else p.2 ⟨s, h⟩
          left_inv := fun r => by
            ext s
            by_cases hs : s = k'
            · subst hs; simp
            · simp [hs]
          right_inv := fun p => by
            ext
            · simp
            · rename_i s
              simp [s.2] }
      rw [← Fintype.sum_equiv eR.symm
        (fun p => φ.ofLp ((splitQubitEquiv j).symm (a, eR.symm p)) *
          star (φ.ofLp ((splitQubitEquiv j).symm (b, eR.symm p))))
        (fun r => φ.ofLp ((splitQubitEquiv j).symm (a, r)) *
          star (φ.ofLp ((splitQubitEquiv j).symm (b, r))))
        (fun _ => rfl),
        ← Fintype.sum_equiv eR.symm
        (fun p => ψ.ofLp ((splitQubitEquiv j).symm (a, eR.symm p)) *
          star (ψ.ofLp ((splitQubitEquiv j).symm (b, eR.symm p))))
        (fun r => ψ.ofLp ((splitQubitEquiv j).symm (a, r)) *
          star (ψ.ofLp ((splitQubitEquiv j).symm (b, r))))
        (fun _ => rfl),
        Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hcoord : ∀ (x d : Bool),
          (splitQubitEquiv j).symm (x, eR.symm (d, t)) k = d := by
        intro x d
        simp [splitQubitEquiv, Ne.symm hjk, eR, k']
      have hupd : ∀ (x d c : Bool),
          Function.update ((splitQubitEquiv j).symm (x, eR.symm (d, t))) k c =
            (splitQubitEquiv j).symm (x, eR.symm (c, t)) := by
        intro x d c
        ext i
        by_cases hik : i = k
        · subst hik
          simp [splitQubitEquiv, Ne.symm hjk, eR, k']
        · by_cases hij : i = j
          · subst hij; simp [splitQubitEquiv, hik]
          · have hne' : (⟨i, hij⟩ : {i : Fin n // i ≠ j}) ≠ k' := by
              intro h; exact hik (congrArg Subtype.val h)
            simp [splitQubitEquiv, hik, hij, eR, hne']
      simp_rw [hφ_apply, hcoord, hupd, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ d : Bool, ∑ c₁ : Bool, ∑ c₂ : Bool,
            U2 d c₁ * ψ.ofLp ((splitQubitEquiv j).symm (a, eR.symm (c₁, t))) *
              (star (ψ.ofLp ((splitQubitEquiv j).symm (b, eR.symm (c₂, t)))) * star (U2 d c₂))
            = ∑ c₁ : Bool, ∑ c₂ : Bool,
                (∑ d : Bool, star (U2 d c₂) * U2 d c₁) *
                  (ψ.ofLp ((splitQubitEquiv j).symm (a, eR.symm (c₁, t))) *
                    star (ψ.ofLp ((splitQubitEquiv j).symm (b, eR.symm (c₂, t))))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun d _ => ?_
              ring
        _ = ∑ c₁ : Bool, ∑ c₂ : Bool,
              (if c₂ = c₁ then (1 : ℂ) else 0) *
                (ψ.ofLp ((splitQubitEquiv j).symm (a, eR.symm (c₁, t))) *
                  star (ψ.ofLp ((splitQubitEquiv j).symm (b, eR.symm (c₂, t))))) := by
              refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
              congr 1
              have h := congrFun (congrFun hU2_star_mul c₂) c₁
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
        _ = ∑ c₁ : Bool,
              ψ.ofLp ((splitQubitEquiv j).symm (a, eR.symm (c₁, t))) *
                star (ψ.ofLp ((splitQubitEquiv j).symm (b, eR.symm (c₁, t)))) := by
              refine Finset.sum_congr rfl fun c₁ _ => ?_
              simp
    rw [hsame]

end Papers.arxiv_2403_10790

end
