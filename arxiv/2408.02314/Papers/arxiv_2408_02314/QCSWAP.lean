module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid El Maouaki, Nouhaila Innan, Alberto
   Marchisio, Taoufik Said, Mohamed Bennai, Muhammad Shafique, "Quantum Clustering for
   Cybersecurity", arXiv:2408.02314, https://arxiv.org/abs/2408.02314, DOI:
   https://doi.org/10.1109/QCE60285.2024.10243. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Quantum.Bipartite
public import Papers.arxiv_2408_02314.QuantumEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QCSWAPK-Means and the Controlled-SWAP (CSWAP) Test (`arXiv:2408.02314`, §II-C-1)

Formalizes the Controlled SWAP (CSWAP / Fredkin) test used by **QCSWAPK-means** in Section II-C-1
(`main.tex:144–153`) and its `2 N + 1`-qubit (`5`-qubit for `N = 2`) circuit implementation
(`main.tex:171`) of El Maouaki et al., *"Quantum Clustering for Cybersecurity"*
(`arXiv:2408.02314`), built directly on `Cslib.Quantum` circuits, gates, product states, and
measurements.

## Main definitions

* `Papers.arxiv_2408_02314.triState`, `hadamardAncillaUnitary`, `cswapUnitary`,
  `swapTestUnitary`: general finite-dimensional CSWAP test unitaries on
  `EuclideanSpace ℂ (Bool × ι × ι)`.
* `Papers.arxiv_2408_02314.regEquiv`, `hadamardAncillaGate`, `fredkinGate`,
  `cswapRegisterCircuit`, `cswapTestCircuit`, `qcswapCircuit`, `qcswapAngleCircuit`:
  gate-level `(2 * N + 1)`-qubit `Cslib.Quantum.Circuit` realization using
  `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.ofInvolutive`, and
  `Cslib.Quantum.Circuit.mapWires`.
* `Papers.arxiv_2408_02314.ancillaZeroEvent`, `qubitAncillaZeroEvent`: computational-basis
  measurement events for finding the ancilla qubit in state `|0⟩`.

## Main results

* `eval_hadamardAncillaUnitary_triState`, `eval_cswapUnitary_superposition`,
  `eval_swapTestUnitary_triState`: exact 3-stage state evolution matching `main.tex:146–152`.
* `swapTest_ancillaZeroProb_eq`, `swapTest_ancillaOneProb_eq`,
  `swapTest_ancillaZeroProb_mem_Icc`, `swapTest_ancillaZeroProb_eq_half_iff`,
  `swapTest_ancillaZeroProb_eq_one_iff`: exact SWAP-test acceptance probability
  `P(|0⟩) = (1 + |⟨ψ | φ⟩|^2) / 2` (`main.tex:152`) and its boundary characterizations.
* `qcswapCircuit_ancillaZeroProb`: exact gate-level circuit theorem proving that running
  `qcswapCircuit Cx Cc` on `2 * N + 1` qubits measures ancilla `0` in `|0⟩` with probability
  `(1 + |⟨ψ_x | ψ_c⟩|^2) / 2`.
* `qcswapAngleCircuit_ancillaZeroProb`: specialization to `N`-qubit angle encoding giving
  `P(|0⟩) = (1 + ∏_i cos(x_i - c_i)^2) / 2`, using `5` qubits for `N = 2` (`main.tex:171`).
-/

public section

namespace Papers.arxiv_2408_02314

open Cslib.Quantum Finset Matrix
open scoped Kronecker

/-! ### General Finite-Dimensional CSWAP Test (`EuclideanSpace ℂ (Bool × ι × ι)`) -/

section AbstractCSWAPBase

variable {ι : Type*}

/-- Tripartite product state `|a⟩ ⊗ |ψ⟩ ⊗ |φ⟩ ∈ ℂ^{Bool × ι × ι}`. -/
noncomputable def triState (a : EuclideanSpace ℂ Bool) (ψ φ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Bool × ι × ι) :=
  prodState a (prodState ψ φ)

/-- Coordinate formula for `triState`. -/
@[simp] theorem triState_apply (a : EuclideanSpace ℂ Bool) (ψ φ : EuclideanSpace ℂ ι)
    (p : Bool × ι × ι) :
    (triState a ψ φ).ofLp p = a.ofLp p.1 * (ψ.ofLp p.2.1 * φ.ofLp p.2.2) := by
  simp [triState, prodState_apply]

/-- The controlled-SWAP involution `(a, u, v) ↦ if a then (a, v, u) else (a, u, v)`. -/
def cswapPermFun (p : Bool × ι × ι) : Bool × ι × ι :=
  if p.1 then (p.1, p.2.2, p.2.1) else p

/-- `cswapPermFun` is an involution. -/
theorem cswapPermFun_involutive : Function.Involutive (@cswapPermFun ι) := by
  intro ⟨a, u, v⟩
  cases a <;> rfl

end AbstractCSWAPBase

section AbstractCSWAP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary `H ⊗ I ⊗ I` applying the Hadamard gate to the ancilla qubit of `Bool × ι × ι`. -/
noncomputable def hadamardAncillaUnitary : unitaryGroup (Bool × ι × ι) ℂ :=
  ⟨Gate.hadamardMatrix ⊗ₖ (1 : Matrix (ι × ι) (ι × ι) ℂ),
    kronecker_mem_unitary Gate.hadamardMatrix_mem_unitaryGroup (one_mem _)⟩

/-- The controlled-SWAP unitary `CSWAP` on `Bool × ι × ι`. -/
noncomputable def cswapUnitary : unitaryGroup (Bool × ι × ι) ℂ :=
  let σ : Equiv.Perm (Bool × ι × ι) := (@cswapPermFun_involutive ι).toPerm cswapPermFun
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]⟩

/-- Full CSWAP-test unitary `(H ⊗ I ⊗ I) · CSWAP · (H ⊗ I ⊗ I)` (`main.tex:145–152`). -/
noncomputable def swapTestUnitary : unitaryGroup (Bool × ι × ι) ℂ :=
  hadamardAncillaUnitary * cswapUnitary * hadamardAncillaUnitary

/-- Action of `hadamardAncillaUnitary` on a general vector in `ℂ^{Bool × ι × ι}`. -/
theorem unitaryEquiv_hadamardAncillaUnitary_apply (Ψ : EuclideanSpace ℂ (Bool × ι × ι))
    (p : Bool × ι × ι) :
    (unitaryEquiv hadamardAncillaUnitary Ψ).ofLp p =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (Ψ.ofLp (false, p.2) + (if p.1 then -1 else 1) * Ψ.ofLp (true, p.2)) := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  change ∑ q : Bool × ι × ι,
    (Gate.hadamardMatrix p.1 q.1 * (1 : Matrix (ι × ι) (ι × ι) ℂ) p.2 q.2) * Ψ.ofLp q = _
  rw [Fintype.sum_prod_type]
  have hinner : ∀ b : Bool,
      ∑ r : ι × ι,
        (Gate.hadamardMatrix p.1 b * (1 : Matrix (ι × ι) (ι × ι) ℂ) p.2 r) * Ψ.ofLp (b, r) =
        Gate.hadamardMatrix p.1 b * Ψ.ofLp (b, p.2) := fun b ↦ by
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  rw [Fintype.sum_bool]
  cases p.1 <;> simp [Gate.hadamardMatrix] <;> ring

/-- Action of `cswapUnitary` on a general vector in `ℂ^{Bool × ι × ι}`. -/
theorem unitaryEquiv_cswapUnitary_apply (Ψ : EuclideanSpace ℂ (Bool × ι × ι))
    (p : Bool × ι × ι) :
    (unitaryEquiv cswapUnitary Ψ).ofLp p = Ψ.ofLp (cswapPermFun p) := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  let σ : Equiv.Perm (Bool × ι × ι) := (@cswapPermFun_involutive ι).toPerm cswapPermFun
  have hrow : ∀ q : Bool × ι × ι,
      ((cswapUnitary (ι := ι)) : Matrix (Bool × ι × ι) (Bool × ι × ι) ℂ) p q =
        if q = cswapPermFun p then 1 else 0 := fun q ↦ by
    change (σ⁻¹.permMatrix ℂ) p q = _
    have hinv : σ.symm p = cswapPermFun p := rfl
    by_cases h : q = cswapPermFun p
    · subst h
      simp [Equiv.Perm.permMatrix, hinv]
    · have hne : σ.symm p ≠ q := fun hq ↦ h (hinv ▸ hq.symm)
      simp [Equiv.Perm.permMatrix, h, hne]
  simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Step 1 (`main.tex:146–147`)**: applying Hadamard to the ancilla of `|0⟩ ⊗ |ψ⟩ ⊗ |φ⟩` yields
`(1 / √2) (|0⟩ ⊗ |ψ⟩ ⊗ |φ⟩ + |1⟩ ⊗ |ψ⟩ ⊗ |φ⟩)`. -/
theorem eval_hadamardAncillaUnitary_triState (ψ φ : EuclideanSpace ℂ ι) :
    unitaryEquiv hadamardAncillaUnitary (triState (ket false) ψ φ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (triState (ket false) ψ φ + triState (ket true) ψ φ) := by
  ext ⟨a, u, v⟩
  rw [unitaryEquiv_hadamardAncillaUnitary_apply]
  cases a <;> simp [triState_apply, ket_apply]

/-- **Step 2 (`main.tex:147–149`)**: applying CSWAP transforms the superposition into
`(1 / √2) (|0⟩ ⊗ |ψ⟩ ⊗ |φ⟩ + |1⟩ ⊗ |φ⟩ ⊗ |ψ⟩)`. -/
theorem eval_cswapUnitary_superposition (ψ φ : EuclideanSpace ℂ ι) :
    unitaryEquiv cswapUnitary
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (triState (ket false) ψ φ + triState (ket true) ψ φ)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (triState (ket false) ψ φ + triState (ket true) φ ψ) := by
  ext ⟨a, u, v⟩
  rw [unitaryEquiv_cswapUnitary_apply]
  cases a <;> simp [cswapPermFun, triState_apply, ket_apply, mul_comm]

/-- **Step 3 (`main.tex:149–152`)**: applying the second Hadamard to the ancilla yields
`(1 / 2) (|0⟩ ⊗ (|ψ⟩⊗|φ⟩ + |φ⟩⊗|ψ⟩) + |1⟩ ⊗ (|ψ⟩⊗|φ⟩ - |φ⟩⊗|ψ⟩))`. -/
theorem eval_swapTestUnitary_triState (ψ φ : EuclideanSpace ℂ ι) :
    unitaryEquiv swapTestUnitary (triState (ket false) ψ φ) =
      (2⁻¹ : ℂ) • (prodState (ket false) (prodState ψ φ + prodState φ ψ) +
        prodState (ket true) (prodState ψ φ - prodState φ ψ)) := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [swapTestUnitary, unitaryEquiv_mul, unitaryEquiv_mul, eval_hadamardAncillaUnitary_triState,
    eval_cswapUnitary_superposition]
  ext ⟨a, u, v⟩
  rw [unitaryEquiv_hadamardAncillaUnitary_apply]
  cases a
  · simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      triState_apply, prodState_apply, ket_apply, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, one_mul]
    linear_combination (ψ.ofLp u * φ.ofLp v + φ.ofLp u * ψ.ofLp v) * h2
  · simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul, triState_apply, prodState_apply, ket_apply, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, neg_one_mul]
    linear_combination (ψ.ofLp u * φ.ofLp v - φ.ofLp u * ψ.ofLp v) * h2

/-- Ancilla outcome `|0⟩` measurement event `{p | p.1 = false}` on `Bool × ι × ι`. -/
def ancillaZeroEvent : Finset (Bool × ι × ι) :=
  Finset.univ.filter fun p ↦ p.1 = false

/-- Ancilla outcome `|1⟩` measurement event `{p | p.1 = true}` on `Bool × ι × ι`. -/
def ancillaOneEvent : Finset (Bool × ι × ι) :=
  Finset.univ.filter fun p ↦ p.1 = true

/-- Exact conditional state on the data registers when the ancilla is measured in `|0⟩`. -/
theorem condState_false_swapTest (ψ φ : EuclideanSpace ℂ ι) :
    condState false (unitaryEquiv swapTestUnitary (triState (ket false) ψ φ)) =
      (2⁻¹ : ℂ) • (prodState ψ φ + prodState φ ψ) := by
  ext ⟨u, v⟩
  rw [eval_swapTestUnitary_triState]
  simp only [condState_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, prodState_apply, ket_apply, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul,
    add_zero]

/-- Exact conditional state on the data registers when the ancilla is measured in `|1⟩`. -/
theorem condState_true_swapTest (ψ φ : EuclideanSpace ℂ ι) :
    condState true (unitaryEquiv swapTestUnitary (triState (ket false) ψ φ)) =
      (2⁻¹ : ℂ) • (prodState ψ φ - prodState φ ψ) := by
  ext ⟨u, v⟩
  rw [eval_swapTestUnitary_triState]
  simp only [condState_apply, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul, prodState_apply, ket_apply, Bool.true_eq_false,
    ↓reduceIte, one_mul, zero_mul, zero_add]

/-- Unnormalized SWAP-test ancilla-`|0⟩` measurement probability:
`P(|0⟩) = (‖ψ‖^2 ‖φ‖^2 + |⟨ψ | φ⟩|^2) / 2`. -/
theorem swapTest_ancillaZeroProb_unnormalized (ψ φ : EuclideanSpace ℂ ι) :
    measureProb (unitaryEquiv swapTestUnitary (triState (ket false) ψ φ)) ancillaZeroEvent =
      (‖ψ‖ ^ 2 * ‖φ‖ ^ 2 + ‖inner ℂ ψ φ‖ ^ 2) / 2 := by
  rw [ancillaZeroEvent, ← norm_condState_sq, condState_false_swapTest, norm_smul, mul_pow]
  have hhalf : ‖(2⁻¹ : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
    norm_num
  rw [hhalf, norm_add_sq (𝕜 := ℂ), norm_prodState, norm_prodState, mul_pow, mul_pow,
    inner_prodState, ← inner_conj_symm φ ψ]
  have hmul : (inner ℂ ψ φ * (starRingEnd ℂ) (inner ℂ ψ φ)).re = ‖inner ℂ ψ φ‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change (1 / 4 : ℝ) *
    (‖ψ‖ ^ 2 * ‖φ‖ ^ 2 + 2 * (inner ℂ ψ φ * (starRingEnd ℂ) (inner ℂ ψ φ)).re +
      ‖φ‖ ^ 2 * ‖ψ‖ ^ 2) = _
  rw [hmul]
  ring

/-- **Step 4 (`main.tex:152`)**: for normalized states `‖ψ‖ = ‖φ‖ = 1`, the probability of
measuring the CSWAP ancilla in state `|0⟩` is `P(|0⟩) = (1 + |⟨ψ | φ⟩|^2) / 2`. -/
theorem swapTest_ancillaZeroProb_eq {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    measureProb (unitaryEquiv swapTestUnitary (triState (ket false) ψ φ)) ancillaZeroEvent =
      (1 + ‖inner ℂ ψ φ‖ ^ 2) / 2 := by
  rw [swapTest_ancillaZeroProb_unnormalized, hψ, hφ]
  ring

/-- For normalized states `‖ψ‖ = ‖φ‖ = 1`, the probability of measuring the CSWAP ancilla in
state `|1⟩` is `P(|1⟩) = (1 - |⟨ψ | φ⟩|^2) / 2`. -/
theorem swapTest_ancillaOneProb_eq {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    measureProb (unitaryEquiv swapTestUnitary (triState (ket false) ψ φ)) ancillaOneEvent =
      (1 - ‖inner ℂ ψ φ‖ ^ 2) / 2 := by
  have hcompl : (ancillaOneEvent (ι := ι)) = (ancillaZeroEvent (ι := ι))ᶜ := by
    ext ⟨a, u, v⟩
    cases a <;> simp [ancillaOneEvent, ancillaZeroEvent]
  rw [hcompl, measureProb_compl, swapTest_ancillaZeroProb_eq hψ hφ,
    (unitaryEquiv swapTestUnitary).norm_map, triState, norm_prodState, norm_prodState, norm_ket,
    hψ, hφ]
  ring

/-- Range bounds for the CSWAP acceptance probability: `1 / 2 ≤ P(|0⟩) ≤ 1`. -/
theorem swapTest_ancillaZeroProb_mem_Icc {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (1 / 2 : ℝ) ≤
        measureProb (unitaryEquiv swapTestUnitary (triState (ket false) ψ φ)) ancillaZeroEvent ∧
      measureProb (unitaryEquiv swapTestUnitary (triState (ket false) ψ φ)) ancillaZeroEvent ≤
        1 := by
  rw [swapTest_ancillaZeroProb_eq hψ hφ]
  have hcs : ‖inner ℂ ψ φ‖ ≤ 1 := by
    calc
      ‖inner ℂ ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  have hsq : ‖inner ℂ ψ φ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (inner ℂ ψ φ)]
  constructor <;> nlinarith [sq_nonneg ‖inner ℂ ψ φ‖]

/-- Minimum CSWAP probability `P(|0⟩) = 1 / 2` occurs iff `ψ` and `φ` are orthogonal. -/
theorem swapTest_ancillaZeroProb_eq_half_iff {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    measureProb (unitaryEquiv swapTestUnitary (triState (ket false) ψ φ)) ancillaZeroEvent =
        1 / 2 ↔
      inner ℂ ψ φ = 0 := by
  rw [swapTest_ancillaZeroProb_eq hψ hφ]
  constructor
  · intro h
    have hsq : ‖inner ℂ ψ φ‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h, norm_zero]
    norm_num

/-- Maximum CSWAP probability `P(|0⟩) = 1` occurs iff `|⟨ψ | φ⟩| = 1`. -/
theorem swapTest_ancillaZeroProb_eq_one_iff {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    measureProb (unitaryEquiv swapTestUnitary (triState (ket false) ψ φ)) ancillaZeroEvent = 1 ↔
      ‖inner ℂ ψ φ‖ = 1 := by
  rw [swapTest_ancillaZeroProb_eq hψ hφ]
  constructor
  · intro h
    have hsq : ‖inner ℂ ψ φ‖ ^ 2 = 1 ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · intro h
    rw [h]
    norm_num

end AbstractCSWAP

/-! ### Gate-Level `(2 * N + 1)`-Qubit QCSWAPK-Means Circuit (`Cslib.Quantum.Circuit`) -/

section CircuitCSWAP

variable {N : ℕ}

/-- Wire embedding of the single ancilla qubit onto wire `0` of `Fin (2 * N + 1)`. -/
def ancillaWire (N : ℕ) : Fin 1 ↪ Fin (2 * N + 1) :=
  ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Wire embedding of the `N`-qubit datapoint register onto wires `1, …, N`. -/
def dataRegEmb (N : ℕ) : Fin N ↪ Fin (2 * N + 1) :=
  ⟨fun i ↦ ⟨i.val + 1, by omega⟩, fun i j h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp at hv; omega)⟩

/-- Wire embedding of the `N`-qubit centroid register onto wires `N + 1, …, 2 * N`. -/
def centroidRegEmb (N : ℕ) : Fin N ↪ Fin (2 * N + 1) :=
  ⟨fun i ↦ ⟨i.val + N + 1, by omega⟩, fun i j h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp at hv; omega)⟩

/-- `ancillaWire N` maps wire `0` to wire `0`. -/
@[simp] theorem ancillaWire_apply (N : ℕ) (k : Fin 1) : ancillaWire N k = 0 := by
  rfl

/-- `dataRegEmb N i` has index `i + 1`. -/
@[simp] theorem dataRegEmb_val (N : ℕ) (i : Fin N) : (dataRegEmb N i).val = i.val + 1 := by
  rfl

/-- `centroidRegEmb N i` has index `i + N + 1`. -/
@[simp] theorem centroidRegEmb_val (N : ℕ) (i : Fin N) :
    (centroidRegEmb N i).val = i.val + N + 1 := by
  rfl

private theorem zero_ne_dataRegEmb (N : ℕ) (i : Fin N) :
    (0 : Fin (2 * N + 1)) ≠ dataRegEmb N i := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_zero, dataRegEmb_val] at hv
  omega

private theorem zero_ne_centroidRegEmb (N : ℕ) (i : Fin N) :
    (0 : Fin (2 * N + 1)) ≠ centroidRegEmb N i := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_zero, centroidRegEmb_val] at hv
  omega

private theorem dataRegEmb_ne_centroidRegEmb (N : ℕ) (i j : Fin N) :
    dataRegEmb N i ≠ centroidRegEmb N j := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [dataRegEmb_val, centroidRegEmb_val] at hv
  omega

/-- Equivalence decomposing a `(2 * N + 1)`-qubit basis string into
`(ancilla, dataRegister, centroidRegister)`. -/
def regEquiv (N : ℕ) : (Fin (2 * N + 1) → Bool) ≃ Bool × (Fin N → Bool) × (Fin N → Bool) where
  toFun y := (y 0, y ∘ dataRegEmb N, y ∘ centroidRegEmb N)
  invFun p j :=
    if h0 : j.val = 0 then p.1
    else if h1 : j.val ≤ N then p.2.1 ⟨j.val - 1, by omega⟩
    else p.2.2 ⟨j.val - N - 1, by omega⟩
  left_inv y := by
    funext j
    dsimp only
    by_cases h0 : j.val = 0
    · have hj : j = 0 := Fin.ext h0
      rw [dite_eq_left h0, hj]
    · by_cases h1 : j.val ≤ N
      · rw [dite_eq_right h0, dite_eq_left h1]
        change y (dataRegEmb N ⟨j.val - 1, _⟩) = y j
        congr 1
        apply Fin.ext
        rw [dataRegEmb_val]
        dsimp only
        omega
      · rw [dite_eq_right h0, dite_eq_right h1]
        change y (centroidRegEmb N ⟨j.val - N - 1, _⟩) = y j
        congr 1
        apply Fin.ext
        rw [centroidRegEmb_val]
        dsimp only
        omega
  right_inv p := by
    rcases p with ⟨a, u, v⟩
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · funext i
      dsimp only [Function.comp_apply]
      have hne : (dataRegEmb N i).val ≠ 0 := by rw [dataRegEmb_val]; omega
      have hle : (dataRegEmb N i).val ≤ N := by rw [dataRegEmb_val]; omega
      rw [dite_eq_right hne, dite_eq_left hle]
      exact congrArg u (Fin.ext (by dsimp only; rw [dataRegEmb_val]; omega))
    · funext i
      dsimp only [Function.comp_apply]
      have hne : (centroidRegEmb N i).val ≠ 0 := by rw [centroidRegEmb_val]; omega
      have hgt : ¬((centroidRegEmb N i).val ≤ N) := by rw [centroidRegEmb_val]; omega
      rw [dite_eq_right hne, dite_eq_right hgt]
      exact congrArg v (Fin.ext (by dsimp only; rw [centroidRegEmb_val]; omega))

/-- Placed Hadamard gate acting on ancilla wire `0` of `Fin (2 * N + 1)`. -/
noncomputable def hadamardAncillaGate (N : ℕ) : PlacedGate (2 * N + 1) :=
  ⟨1, Gate.hadamard, ancillaWire N⟩

private def fredkinPermFun (b : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i ↦
    if b 0 then
      match i.val with
      | 1 => b 2
      | 2 => b 1
      | _ => b 0
    else b i

private theorem fredkinPermFun_involutive : Function.Involutive fredkinPermFun := by
  intro b
  funext i
  cases h0 : b 0
  · simp [fredkinPermFun, h0]
  · fin_cases i <;> simp [fredkinPermFun, h0]

/-- The 3-qubit Controlled-SWAP (Fredkin) gate `|a, b, c⟩ ↦ |a, c, b⟩` when `a = 1`
(Section II-C-1, `main.tex:147`). -/
noncomputable def fredkinGate : Gate 3 :=
  Gate.ofInvolutive fredkinPermFun fredkinPermFun_involutive

/-- Wire embedding `(0, i + 1, i + N + 1)` for the `i`-th Fredkin gate in the `N`-qubit CSWAP. -/
def fredkinWires (N : ℕ) (i : Fin N) : Fin 3 ↪ Fin (2 * N + 1) where
  toFun k :=
    match k.val with
    | 0 => 0
    | 1 => dataRegEmb N i
    | _ => centroidRegEmb N i
  inj' k₁ k₂ hk := by
    fin_cases k₁ <;> fin_cases k₂
    · rfl
    · exact absurd hk (zero_ne_dataRegEmb N i)
    · exact absurd hk (zero_ne_centroidRegEmb N i)
    · exact absurd hk.symm (zero_ne_dataRegEmb N i)
    · rfl
    · exact absurd hk (dataRegEmb_ne_centroidRegEmb N i i)
    · exact absurd hk.symm (zero_ne_centroidRegEmb N i)
    · exact absurd hk.symm (dataRegEmb_ne_centroidRegEmb N i i)
    · rfl

private theorem fredkinWires_zero (N : ℕ) (i : Fin N) : fredkinWires N i 0 = 0 := rfl
private theorem fredkinWires_one (N : ℕ) (i : Fin N) : fredkinWires N i 1 = dataRegEmb N i := rfl
private theorem fredkinWires_two (N : ℕ) (i : Fin N) :
    fredkinWires N i 2 = centroidRegEmb N i := rfl

/-- The `i`-th placed Fredkin gate swapping datapoint qubit `i` and centroid qubit `i`
controlled on ancilla wire `0`. -/
noncomputable def fredkinPlacedGate (N : ℕ) (i : Fin N) : PlacedGate (2 * N + 1) :=
  ⟨3, fredkinGate, fredkinWires N i⟩

/-- Register-wide Controlled-SWAP circuit on `2 * N + 1` qubits, consisting of `N` Fredkin gates
controlled on wire `0`. -/
noncomputable def cswapRegisterCircuit (N : ℕ) : Circuit (2 * N + 1) :=
  (List.finRange N).map (fredkinPlacedGate N)

/-- Complete `(2 * N + 1)`-qubit CSWAP test circuit: `H_0`, register-CSWAP, `H_0`
(Section II-C-1, `main.tex:145–152`). -/
noncomputable def cswapTestCircuit (N : ℕ) : Circuit (2 * N + 1) :=
  [hadamardAncillaGate N] ++ cswapRegisterCircuit N ++ [hadamardAncillaGate N]

/-- End-to-end QCSWAPK-means circuit on `2 * N + 1` qubits: prepares `|ψ_x⟩` on wires `1..N`,
`|ψ_c⟩` on wires `N+1..2N`, and runs `cswapTestCircuit N` (`main.tex:145–153`). -/
noncomputable def qcswapCircuit (Cx Cc : Circuit N) : Circuit (2 * N + 1) :=
  Circuit.mapWires (dataRegEmb N) Cx ++ Circuit.mapWires (centroidRegEmb N) Cc ++ cswapTestCircuit N

/-- End-to-end angle-encoded QCSWAPK-means circuit on `2 * N + 1` qubits (`5` qubits for `N = 2`,
`main.tex:142, 145–153, 171`). -/
noncomputable def qcswapAngleCircuit (x c : Fin N → ℝ) : Circuit (2 * N + 1) :=
  qcswapCircuit (angleEncodeCircuit x) (angleEncodeCircuit c)

/-- Ancilla outcome `|0⟩` event `{y | y 0 = false}` on a `(2 * N + 1)`-qubit register. -/
def qubitAncillaZeroEvent (N : ℕ) : Finset (Fin (2 * N + 1) → Bool) :=
  Finset.univ.filter fun y ↦ y 0 = false

/-- Lift a state in `ℂ^{Bool × (Fin N → Bool) × (Fin N → Bool)}` to `Qubits (2 * N + 1)` along
`regEquiv N`. -/
noncomputable def ofTriQubits (Ψ : EuclideanSpace ℂ (Bool × (Fin N → Bool) × (Fin N → Bool))) :
    Qubits (2 * N + 1) :=
  WithLp.toLp 2 fun y ↦ Ψ.ofLp (regEquiv N y)

/-- Amplitude formula for `ofTriQubits`. -/
@[simp] theorem ofTriQubits_apply
    (Ψ : EuclideanSpace ℂ (Bool × (Fin N → Bool) × (Fin N → Bool)))
    (y : Fin (2 * N + 1) → Bool) :
    (ofTriQubits Ψ).ofLp y = Ψ.ofLp (regEquiv N y) := by
  rfl

private theorem regEquiv_glue_ancilla (d : Bool) (y : Fin (2 * N + 1) → Bool) :
    regEquiv N (glue (ancillaWire N) (fun _ ↦ d) y) = (d, (regEquiv N y).2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change glue (ancillaWire N) (fun _ ↦ d) y (ancillaWire N 0) = d
    exact glue_apply_emb (ancillaWire N) (fun _ ↦ d) y 0
  · funext i
    simp only [regEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    refine glue_of_not (ancillaWire N) (fun _ ↦ d) y fun _ h ↦ ?_
    exact zero_ne_dataRegEmb N i h
  · funext i
    simp only [regEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    refine glue_of_not (ancillaWire N) (fun _ ↦ d) y fun _ h ↦ ?_
    exact zero_ne_centroidRegEmb N i h

private theorem hadamardAncillaGate_eval_ofTriQubits
    (Ψ : EuclideanSpace ℂ (Bool × (Fin N → Bool) × (Fin N → Bool))) :
    (hadamardAncillaGate N).eval (ofTriQubits Ψ) =
      ofTriQubits (unitaryEquiv hadamardAncillaUnitary Ψ) := by
  ext y
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, ofTriQubits_apply,
    unitaryEquiv_hadamardAncillaUnitary_apply]
  have hgate : ∀ z : Fin (2 * N + 1) → Bool,
      ((hadamardAncillaGate N).matrix : Matrix _ _ ℂ) y z =
        if AgreeOff (ancillaWire N) z y then
          Gate.hadamardMatrix (y 0) (z 0)
        else 0 := fun z ↦ by
    rw [PlacedGate.matrix_apply]
    have hcond :
        (∀ j, (¬∃ i : Fin 1, (hadamardAncillaGate N).wires i = j) → y j = z j) ↔
          AgreeOff (ancillaWire N) z y := by
      constructor
      · intro h j hj
        exact (h j fun ⟨i, hi⟩ ↦ hj i hi).symm
      · intro h j hj
        exact (h j fun i hi ↦ hj ⟨i, hi⟩).symm
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h3) h1
    · rfl
  simp_rw [hgate, ite_mul, zero_mul]
  rw [sum_agreeOff (ancillaWire N) y
    (fun z ↦ Gate.hadamardMatrix (y 0) (z 0) * (ofTriQubits Ψ).ofLp z)]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
    (fun d : Bool ↦ Gate.hadamardMatrix (y 0) d *
      Ψ.ofLp (d, (regEquiv N y).2)) (fun b ↦ by
    have hb : b = (fun _ ↦ b 0) := funext fun i ↦ by fin_cases i; rfl
    rw [ofTriQubits_apply, hb]
    have h0 : glue (ancillaWire N) (fun _ ↦ b 0) y 0 = b 0 :=
      glue_apply_emb (ancillaWire N) (fun _ ↦ b 0) y 0
    rw [h0, regEquiv_glue_ancilla]
    rfl)]
  rw [Fintype.sum_bool]
  have hf : (regEquiv N y).1 = y 0 := rfl
  rw [hf]
  cases y 0 <;> simp [Gate.hadamardMatrix] <;> ring

private def swapAt (N : ℕ) (i : Fin N) (y : Fin (2 * N + 1) → Bool) : Fin (2 * N + 1) → Bool :=
  fun j ↦
    if y 0 then
      if j = dataRegEmb N i then y (centroidRegEmb N i)
      else if j = centroidRegEmb N i then y (dataRegEmb N i)
      else y j
    else y j

private theorem swapAt_involutive (N : ℕ) (i : Fin N) : Function.Involutive (swapAt N i) := by
  intro y
  have h0d := zero_ne_dataRegEmb N i
  have h0c := zero_ne_centroidRegEmb N i
  have hdc := dataRegEmb_ne_centroidRegEmb N i i
  have ha : swapAt N i y 0 = y 0 := by
    simp [swapAt, h0d, h0c]
  funext j
  rw [swapAt, ha]
  cases h0 : y 0
  · simp [swapAt, h0]
  · by_cases hjd : j = dataRegEmb N i
    · subst hjd
      simp [swapAt, h0, hdc.symm]
    · by_cases hjc : j = centroidRegEmb N i
      · subst hjc
        simp [swapAt, h0, hdc.symm]
      · simp [swapAt, h0, hjd, hjc]

private theorem fredkinPlacedGate_eval_ket (i : Fin N) (y : Fin (2 * N + 1) → Bool) :
    (fredkinPlacedGate N i).eval (ket y) = ket (swapAt N i y) := by
  rw [fredkinPlacedGate, fredkinGate, Gate.ofInvolutive, PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : ∃ k : Fin 3, fredkinWires N i k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    have h0d := zero_ne_dataRegEmb N i
    have h0c := zero_ne_centroidRegEmb N i
    have hdc := dataRegEmb_ne_centroidRegEmb N i i
    fin_cases k
    · change fredkinPermFun (y ∘ fredkinWires N i) 0 = swapAt N i y (fredkinWires N i 0)
      cases h0 : y 0 <;>
        simp [fredkinPermFun, fredkinWires_zero, swapAt, h0, h0d, h0c]
    · change fredkinPermFun (y ∘ fredkinWires N i) 1 = swapAt N i y (fredkinWires N i 1)
      cases h0 : y 0 <;>
        simp [fredkinPermFun, fredkinWires_zero, fredkinWires_one, fredkinWires_two, swapAt, h0]
    · change fredkinPermFun (y ∘ fredkinWires N i) 2 = swapAt N i y (fredkinWires N i 2)
      cases h0 : y 0 <;>
        simp [fredkinPermFun, fredkinWires_zero, fredkinWires_one, fredkinWires_two, swapAt, h0,
          hdc.symm]
  · rw [splitEquiv_symm_apply_of_not _ _ _ j hj]
    have hjd : j ≠ dataRegEmb N i := fun h ↦ hj ⟨1, h.symm⟩
    have hjc : j ≠ centroidRegEmb N i := fun h ↦ hj ⟨2, h.symm⟩
    simp [swapAt, hjd, hjc]

private def swapSubset (N : ℕ) (S : Finset (Fin N)) (y : Fin (2 * N + 1) → Bool) :
    Fin (2 * N + 1) → Bool :=
  (regEquiv N).symm
    (y 0,
      fun i ↦ if y 0 && decide (i ∈ S) then y (centroidRegEmb N i)
        else y (dataRegEmb N i),
      fun i ↦ if y 0 && decide (i ∈ S) then y (dataRegEmb N i)
        else y (centroidRegEmb N i))

private theorem swapSubset_apply_zero (S : Finset (Fin N)) (y : Fin (2 * N + 1) → Bool) :
    swapSubset N S y 0 = y 0 := by
  simp [swapSubset, regEquiv]

private theorem swapSubset_apply_data (S : Finset (Fin N)) (y : Fin (2 * N + 1) → Bool)
    (i : Fin N) :
    swapSubset N S y (dataRegEmb N i) =
      if y 0 && decide (i ∈ S) then y (centroidRegEmb N i)
      else y (dataRegEmb N i) := by
  have h := congrFun (congrArg (fun p ↦ p.2.1) ((regEquiv N).apply_symm_apply
    (y 0,
      fun i ↦ if y 0 && decide (i ∈ S) then y (centroidRegEmb N i)
        else y (dataRegEmb N i),
      fun i ↦ if y 0 && decide (i ∈ S) then y (dataRegEmb N i)
        else y (centroidRegEmb N i)))) i
  simpa [swapSubset, regEquiv] using h

private theorem swapSubset_apply_centroid (S : Finset (Fin N)) (y : Fin (2 * N + 1) → Bool)
    (i : Fin N) :
    swapSubset N S y (centroidRegEmb N i) =
      if y 0 && decide (i ∈ S) then y (dataRegEmb N i)
      else y (centroidRegEmb N i) := by
  have h := congrFun (congrArg (fun p ↦ p.2.2) ((regEquiv N).apply_symm_apply
    (y 0,
      fun i ↦ if y 0 && decide (i ∈ S) then y (centroidRegEmb N i)
        else y (dataRegEmb N i),
      fun i ↦ if y 0 && decide (i ∈ S) then y (dataRegEmb N i)
        else y (centroidRegEmb N i)))) i
  simpa [swapSubset, regEquiv] using h

private theorem swapAt_swapSubset (i : Fin N) (S : Finset (Fin N)) (hi : i ∉ S)
    (y : Fin (2 * N + 1) → Bool) :
    swapAt N i (swapSubset N S y) = swapSubset N (insert i S) y := by
  apply (regEquiv N).injective
  have h0d := zero_ne_dataRegEmb N i
  have h0c := zero_ne_centroidRegEmb N i
  have hdc : ∀ k : Fin N, dataRegEmb N k ≠ centroidRegEmb N i :=
    fun k ↦ dataRegEmb_ne_centroidRegEmb N k i
  have hcd : ∀ k : Fin N, centroidRegEmb N k ≠ dataRegEmb N i :=
    fun k ↦ (dataRegEmb_ne_centroidRegEmb N i k).symm
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [regEquiv, swapAt, swapSubset_apply_zero, h0d, h0c]
  · funext k
    simp only [regEquiv, Equiv.coe_fn_mk, Function.comp_apply, swapAt, swapSubset_apply_zero,
      swapSubset_apply_data, swapSubset_apply_centroid]
    by_cases hki : k = i
    · subst hki
      cases y 0 <;> simp [hi]
    · have hkd : dataRegEmb N k ≠ dataRegEmb N i := fun h ↦ hki ((dataRegEmb N).injective h)
      cases y 0 <;> simp [hki, hkd, hdc k]
  · funext k
    simp only [regEquiv, Equiv.coe_fn_mk, Function.comp_apply, swapAt, swapSubset_apply_zero,
      swapSubset_apply_data, swapSubset_apply_centroid]
    by_cases hki : k = i
    · subst hki
      cases y 0 <;> simp [hi, (hdc k).symm]
    · have hkc : centroidRegEmb N k ≠ centroidRegEmb N i :=
        fun h ↦ hki ((centroidRegEmb N).injective h)
      cases y 0 <;> simp [hki, hkc, hcd k]

private theorem eval_cswapList_apply :
    ∀ (l : List (Fin N)), l.Nodup → ∀ (ψ : Qubits (2 * N + 1)) (y : Fin (2 * N + 1) → Bool),
      (Circuit.eval (l.map (fredkinPlacedGate N)) ψ).ofLp y =
        ψ.ofLp (swapSubset N l.toFinset y)
  | [], _, ψ, y => by
    simp only [List.map_nil, Circuit.eval_nil, List.toFinset_nil]
    have heq : y = swapSubset N ∅ y := by
      apply (regEquiv N).injective
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [regEquiv, swapSubset_apply_zero]
      · funext i; simp [regEquiv, swapSubset_apply_data]
      · funext i; simp [regEquiv, swapSubset_apply_centroid]
    exact congrArg ψ.ofLp heq
  | i :: l, hnd, ψ, y => by
    obtain ⟨hi, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, Circuit.eval_cons, eval_cswapList_apply l hnd',
      PlacedGate.eval_apply_of_involutive (fredkinPlacedGate N i) (swapAt_involutive N i)
        (fredkinPlacedGate_eval_ket i)]
    rw [swapAt_swapSubset i l.toFinset (by simpa using hi), List.toFinset_cons]

private theorem cswapRegisterCircuit_eval_ofTriQubits
    (Ψ : EuclideanSpace ℂ (Bool × (Fin N → Bool) × (Fin N → Bool))) :
    Circuit.eval (cswapRegisterCircuit N) (ofTriQubits Ψ) =
      ofTriQubits (unitaryEquiv cswapUnitary Ψ) := by
  ext y
  rw [cswapRegisterCircuit, eval_cswapList_apply (List.finRange N) (List.nodup_finRange N),
    ofTriQubits_apply, ofTriQubits_apply, unitaryEquiv_cswapUnitary_apply]
  have hfin : (List.finRange N).toFinset = Finset.univ := by ext i; simp
  rw [hfin]
  have harg : regEquiv N (swapSubset N Finset.univ y) = cswapPermFun (regEquiv N y) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases h0 : y 0 <;> simp [regEquiv, swapSubset_apply_zero, cswapPermFun, h0]
    · funext i
      cases h0 : y 0 <;>
        simp [regEquiv, swapSubset_apply_data, cswapPermFun, h0]
    · funext i
      cases h0 : y 0 <;>
        simp [regEquiv, swapSubset_apply_centroid, cswapPermFun, h0]
  exact congrArg Ψ.ofLp harg

/-- Executing `cswapTestCircuit N` on `ofTriQubits Ψ` equals the abstract `swapTestUnitary`. -/
theorem eval_cswapTestCircuit_ofTriQubits
    (Ψ : EuclideanSpace ℂ (Bool × (Fin N → Bool) × (Fin N → Bool))) :
    Circuit.eval (cswapTestCircuit N) (ofTriQubits Ψ) =
      ofTriQubits (unitaryEquiv swapTestUnitary Ψ) := by
  rw [cswapTestCircuit, Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons,
    Circuit.eval_nil, Circuit.eval_cons, Circuit.eval_nil,
    hadamardAncillaGate_eval_ofTriQubits, cswapRegisterCircuit_eval_ofTriQubits,
    hadamardAncillaGate_eval_ofTriQubits, swapTestUnitary, unitaryEquiv_mul, unitaryEquiv_mul]

private theorem regEquiv_glue_data (z : Fin N → Bool) (y : Fin (2 * N + 1) → Bool) :
    regEquiv N (glue (dataRegEmb N) z y) = (y 0, z, y ∘ centroidRegEmb N) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [regEquiv, Equiv.coe_fn_mk]
    exact glue_of_not (dataRegEmb N) z y fun i h ↦ zero_ne_dataRegEmb N i h.symm
  · funext i
    simp [regEquiv]
  · funext i
    simp only [regEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    exact glue_of_not (dataRegEmb N) z y fun j h ↦ dataRegEmb_ne_centroidRegEmb N j i h

private theorem regEquiv_glue_centroid (z : Fin N → Bool) (y : Fin (2 * N + 1) → Bool) :
    regEquiv N (glue (centroidRegEmb N) z y) = (y 0, y ∘ dataRegEmb N, z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [regEquiv, Equiv.coe_fn_mk]
    exact glue_of_not (centroidRegEmb N) z y fun i h ↦ zero_ne_centroidRegEmb N i h.symm
  · funext i
    simp only [regEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    exact glue_of_not (centroidRegEmb N) z y fun j h ↦ dataRegEmb_ne_centroidRegEmb N i j h.symm
  · funext i
    simp [regEquiv]

private theorem eval_mapWires_data (Cx : Circuit N) (a : EuclideanSpace ℂ Bool) (ψ φ : Qubits N) :
    Circuit.eval (Circuit.mapWires (dataRegEmb N) Cx) (ofTriQubits (triState a ψ φ)) =
      ofTriQubits (triState a (Circuit.eval Cx ψ) φ) := by
  ext y
  rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, ofTriQubits_apply,
    triState_apply, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hmat : ∀ z : Fin (2 * N + 1) → Bool,
      (Circuit.matrix (Circuit.mapWires (dataRegEmb N) Cx) : Matrix _ _ ℂ) y z =
        if AgreeOff (dataRegEmb N) z y then
          (Circuit.matrix Cx : Matrix _ _ ℂ) (y ∘ dataRegEmb N) (z ∘ dataRegEmb N)
        else 0 := fun z ↦ by
    rw [Circuit.matrix_mapWires]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  simp_rw [hmat, ite_mul, zero_mul]
  rw [sum_agreeOff (dataRegEmb N) y (fun z ↦
    (Circuit.matrix Cx : Matrix _ _ ℂ) (y ∘ dataRegEmb N) (z ∘ dataRegEmb N) *
      (ofTriQubits (triState a ψ φ)).ofLp z)]
  simp only [glue_comp, ofTriQubits_apply, regEquiv_glue_data, triState_apply]
  change ∑ u : Fin N → Bool,
      (Circuit.matrix Cx : Matrix _ _ ℂ) (y ∘ dataRegEmb N) u *
        (a.ofLp (y 0) * (ψ.ofLp u * φ.ofLp (y ∘ centroidRegEmb N))) =
      a.ofLp (y 0) *
        ((∑ u : Fin N → Bool, (Circuit.matrix Cx : Matrix _ _ ℂ) (y ∘ dataRegEmb N) u * ψ.ofLp u) *
          φ.ofLp (y ∘ centroidRegEmb N))
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

private theorem eval_mapWires_centroid (Cc : Circuit N) (a : EuclideanSpace ℂ Bool)
    (ψ φ : Qubits N) :
    Circuit.eval (Circuit.mapWires (centroidRegEmb N) Cc) (ofTriQubits (triState a ψ φ)) =
      ofTriQubits (triState a ψ (Circuit.eval Cc φ)) := by
  ext y
  rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, ofTriQubits_apply,
    triState_apply, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hmat : ∀ z : Fin (2 * N + 1) → Bool,
      (Circuit.matrix (Circuit.mapWires (centroidRegEmb N) Cc) : Matrix _ _ ℂ) y z =
        if AgreeOff (centroidRegEmb N) z y then
          (Circuit.matrix Cc : Matrix _ _ ℂ) (y ∘ centroidRegEmb N) (z ∘ centroidRegEmb N)
        else 0 := fun z ↦ by
    rw [Circuit.matrix_mapWires]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  simp_rw [hmat, ite_mul, zero_mul]
  rw [sum_agreeOff (centroidRegEmb N) y (fun z ↦
    (Circuit.matrix Cc : Matrix _ _ ℂ) (y ∘ centroidRegEmb N) (z ∘ centroidRegEmb N) *
      (ofTriQubits (triState a ψ φ)).ofLp z)]
  simp only [glue_comp, ofTriQubits_apply, regEquiv_glue_centroid, triState_apply]
  change ∑ v : Fin N → Bool,
      (Circuit.matrix Cc : Matrix _ _ ℂ) (y ∘ centroidRegEmb N) v *
        (a.ofLp (y 0) * (ψ.ofLp (y ∘ dataRegEmb N) * φ.ofLp v)) =
      a.ofLp (y 0) * (ψ.ofLp (y ∘ dataRegEmb N) *
        ∑ v : Fin N → Bool, (Circuit.matrix Cc : Matrix _ _ ℂ) (y ∘ centroidRegEmb N) v * φ.ofLp v)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

private theorem ket_zeroBits_eq_ofTriQubits (N : ℕ) :
    ket (zeroBits (2 * N + 1)) =
      ofTriQubits (triState (ket false) (ket (zeroBits N)) (ket (zeroBits N))) := by
  ext y
  rw [ket_apply, ofTriQubits_apply, triState_apply, ket_apply, ket_apply, ket_apply]
  have hz : regEquiv N (zeroBits (2 * N + 1)) = (false, zeroBits N, zeroBits N) := by
    refine Prod.ext (by simp [regEquiv]) (Prod.ext ?_ ?_)
    · funext i; simp [regEquiv]
    · funext i; simp [regEquiv]
  have hiff : y = zeroBits (2 * N + 1) ↔
      regEquiv N y = (false, zeroBits N, zeroBits N) := by
    rw [← hz]
    exact (regEquiv N).apply_eq_iff_eq.symm
  by_cases hy : y = zeroBits (2 * N + 1)
  · have hreg := hiff.mp hy
    rw [hreg]
    simp [hy]
  · have hreg : regEquiv N y ≠ (false, zeroBits N, zeroBits N) := mt hiff.mpr hy
    rw [ite_eq_right hy]
    rcases hpair : regEquiv N y with ⟨a, u, v⟩
    rw [hpair] at hreg
    by_cases ha : a = false <;> by_cases hu : u = zeroBits N <;> by_cases hv : v = zeroBits N
    · exact absurd (by simp [ha, hu, hv]) hreg
    · simp [hv]
    · simp [hu]
    · simp [hu]
    · simp [ha]
    · simp [ha]
    · simp [ha]
    · simp [ha]

/-- Exact final quantum state of the `(2 * N + 1)`-qubit `qcswapCircuit Cx Cc` started in
`|0…0⟩`. -/
theorem run_qcswapCircuit (Cx Cc : Circuit N) :
    Circuit.run (qcswapCircuit Cx Cc) (zeroBits (2 * N + 1)) =
      ofTriQubits (unitaryEquiv swapTestUnitary
        (triState (ket false) (Circuit.run Cx (zeroBits N)) (Circuit.run Cc (zeroBits N)))) := by
  rw [Circuit.run, qcswapCircuit, Circuit.eval_append, Circuit.eval_append,
    ket_zeroBits_eq_ofTriQubits, eval_mapWires_data, eval_mapWires_centroid,
    eval_cswapTestCircuit_ofTriQubits]
  rfl

private theorem measureProb_ofTriQubits_ancillaZero
    (Ψ : EuclideanSpace ℂ (Bool × (Fin N → Bool) × (Fin N → Bool))) :
    measureProb (ofTriQubits Ψ) (qubitAncillaZeroEvent N) = measureProb Ψ ancillaZeroEvent := by
  rw [measureProb, measureProb]
  refine Finset.sum_bij (fun y _ ↦ regEquiv N y) (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ (regEquiv N).injective h)
    (fun p hp ↦ ⟨(regEquiv N).symm p, ?_, (regEquiv N).apply_symm_apply p⟩) (fun _ _ ↦ rfl)
  · simp only [qubitAncillaZeroEvent, ancillaZeroEvent, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy ⊢
    exact hy
  · simp only [qubitAncillaZeroEvent, ancillaZeroEvent, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    have h0 := congrArg Prod.fst ((regEquiv N).apply_symm_apply p)
    simpa [regEquiv] using h0.trans hp

/-- **Gate-level QCSWAPK-means measurement theorem (`main.tex:145–153`)**:
running the `(2 * N + 1)`-qubit circuit `qcswapCircuit Cx Cc` from `|0…0⟩` and measuring ancilla
qubit `0` gives outcome `|0⟩` with probability `(1 + |⟨ψ_x | ψ_c⟩|^2) / 2`. -/
theorem qcswapCircuit_ancillaZeroProb (Cx Cc : Circuit N) :
    measureProb (Circuit.run (qcswapCircuit Cx Cc) (zeroBits (2 * N + 1)))
      (qubitAncillaZeroEvent N) =
      (1 + ‖inner ℂ (Circuit.run Cx (zeroBits N)) (Circuit.run Cc (zeroBits N))‖ ^ 2) / 2 := by
  rw [run_qcswapCircuit, measureProb_ofTriQubits_ancillaZero,
    swapTest_ancillaZeroProb_eq (Circuit.norm_run Cx _) (Circuit.norm_run Cc _)]

/-- **End-to-end angle-encoded QCSWAPK-means theorem (`main.tex:142, 145–153, 171`)**:
for any `N`-feature data point `x` and centroid `c`, running the `(2 * N + 1)`-qubit circuit
`qcswapAngleCircuit x c` yields ancilla-`|0⟩` probability `(1 + ∏_i cos(x_i - c_i)^2) / 2`. -/
theorem qcswapAngleCircuit_ancillaZeroProb (x c : Fin N → ℝ) :
    measureProb (Circuit.run (qcswapAngleCircuit x c) (zeroBits (2 * N + 1)))
      (qubitAncillaZeroEvent N) =
      (1 + ∏ i : Fin N, Real.cos (x i - c i) ^ 2) / 2 := by
  rw [qcswapAngleCircuit, qcswapCircuit_ancillaZeroProb, run_angleEncodeCircuit,
    run_angleEncodeCircuit, norm_inner_angleEncodeState_sq]

end CircuitCSWAP

end Papers.arxiv_2408_02314
