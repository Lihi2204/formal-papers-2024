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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Data Encodings (`arXiv:2408.02314`, §II-C)

Formalizes the quantum data encoding schemes from Section II-C (`main.tex:141–143, 169–171, 187`)
of El Maouaki et al., *"Quantum Clustering for Cybersecurity"* (`arXiv:2408.02314`), directly on
canonical `Cslib.Quantum` state and circuit carriers (`Qubits`, `Gate`, `PlacedGate`, `Circuit`,
`ket`, `pureState`).

## Main definitions

* `Papers.arxiv_2408_02314.amplitudeEncode`: quantum amplitude encoding
  `|ψ⟩ = ∑_i x_i |i⟩` (`main.tex:142`).
* `Papers.arxiv_2408_02314.singleAngleState`, `angleMatrix`, `angleGate`: single-qubit angle
  encoding `|ψ(x)⟩ = cos(x)|0⟩ + sin(x)|1⟩` and its `R_y(2x)` unitary gate (`main.tex:142`).
* `Papers.arxiv_2408_02314.angleEncodeState`, `angleEncodeCircuit`: `N`-qubit product angle
  encoding state and its `N`-qubit circuit preparation (`main.tex:142, 169`).

## Main results

* `amplitudeEncode_eq_sum_ket`, `norm_amplitudeEncode`, `inner_amplitudeEncode`,
  `dist_sq_eq_of_amplitudeEncode`: exact basis expansion, isometry, and unit-sphere Euclidean
  distance identity for amplitude encoding.
* `unitaryEquiv_angleGate_ket_zero`, `angleGate_mul`, `star_angleGate`: exact unitary group
  properties and state preparation for the single-qubit angle gate.
* `angleEncodeCircuit_matrix_apply`, `run_angleEncodeCircuit`, `norm_angleEncodeState`:
  exact matrix entries, circuit realization `Circuit.run (angleEncodeCircuit x) |0…0⟩ = |ψ(x)⟩`,
  and normalization of `N`-qubit angle encoding.
* `angleEncodeCircuit_adjoint_mul`, `inner_angleEncodeState`, `norm_inner_angleEncodeState_sq`:
  `U(c)† U(x) = U(x - c)` and exact factored overlap `⟨ψ(x) | ψ(c)⟩ = ∏_i cos(x_i - c_i)`.
* `singleAngleState_pi`, `pureState_singleAngleState_pi`, `angleEncode_antipodal_overlap`,
  `cos_sq_strictAnti_Icc`: antipodal phase collision between `0` and `π` on `[0, π]` versus strict
  monotonicity on `[0, π / 2]` (and for half-angle encoding `x / 2` on `[0, π]`).
-/

public section

namespace Papers.arxiv_2408_02314

open Cslib.Quantum Finset Matrix
open scoped RealInnerProductSpace

/-! ### Quantum Amplitude Encoding -/

section AmplitudeEncoding

variable {ι : Type*}

/-- Quantum amplitude encoding mapping a real data vector `x ∈ ℝ^ι` into the complex quantum
state space `ℂ^ι` (Section II-C, `main.tex:142`). -/
noncomputable def amplitudeEncode (x : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ (x.ofLp i : ℂ)

/-- Coordinate formula for `amplitudeEncode`. -/
@[simp] theorem amplitudeEncode_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    (amplitudeEncode x).ofLp i = (x.ofLp i : ℂ) := by
  rfl

/-- Basis expansion `|ψ(x)⟩ = ∑_i x_i |i⟩` (`main.tex:142`). -/
theorem amplitudeEncode_eq_sum_ket [Fintype ι] [DecidableEq ι] (x : EuclideanSpace ℝ ι) :
    amplitudeEncode x = ∑ i : ι, (x.ofLp i : ℂ) • ket i := by
  ext i
  simp [Finset.sum_apply, ket_apply]

/-- Amplitude encoding preserves the Euclidean norm: `‖|ψ(x)⟩‖ = ‖x‖`. -/
theorem norm_amplitudeEncode [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖amplitudeEncode x‖ = ‖x‖ := by
  have hsq : ‖amplitudeEncode x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Any unit real vector amplitude-encodes to a unit quantum state. -/
theorem norm_amplitudeEncode_of_unit [Fintype ι] {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) :
    ‖amplitudeEncode x‖ = 1 := by
  rw [norm_amplitudeEncode, hx]

/-- Amplitude encoding preserves inner products: `⟨ψ(x) | ψ(c)⟩ = ⟨x, c⟩`. -/
theorem inner_amplitudeEncode [Fintype ι] (x c : EuclideanSpace ℝ ι) :
    inner ℂ (amplitudeEncode x) (amplitudeEncode c) = (inner ℝ x c : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, amplitudeEncode_apply, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]

/-- For unit vectors `x, c`, squared Euclidean distance is determined by the amplitude-encoded
quantum state inner product: `‖x - c‖^2 = 2 - 2 Re⟨ψ(x) | ψ(c)⟩`. -/
theorem dist_sq_eq_of_amplitudeEncode [Fintype ι] {x c : EuclideanSpace ℝ ι}
    (hx : ‖x‖ = 1) (hc : ‖c‖ = 1) :
    ‖x - c‖ ^ 2 = 2 - 2 * (inner ℂ (amplitudeEncode x) (amplitudeEncode c)).re := by
  rw [norm_sub_sq_real, hx, hc, inner_amplitudeEncode, Complex.ofReal_re]
  ring

end AmplitudeEncoding

/-! ### Single-Qubit Angle Encoding and Rotation Gate -/

section SingleAngleEncoding

/-- Single-qubit angle-encoded state `|ψ(x)⟩ = cos(x)|0⟩ + sin(x)|1⟩` (`main.tex:142`). -/
noncomputable def singleAngleState (x : ℝ) : Qubits 1 :=
  (Real.cos x : ℂ) • ket (fun _ : Fin 1 ↦ false) + (Real.sin x : ℂ) • ket (fun _ : Fin 1 ↦ true)

/-- Computational-basis amplitudes of `singleAngleState x`. -/
@[simp] theorem singleAngleState_apply (x : ℝ) (b : Fin 1 → Bool) :
    (singleAngleState x).ofLp b = if b 0 then (Real.sin x : ℂ) else (Real.cos x : ℂ) := by
  have hb : b = (fun _ ↦ b 0) := funext fun i ↦ by fin_cases i; rfl
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have := congrFun h 0
    simp at this
  cases h : b 0
  · have hb0 : b = (fun _ ↦ false) := by simpa [h] using hb
    subst hb0
    simp [singleAngleState, ket_apply, hne]
  · have hb1 : b = (fun _ ↦ true) := by simpa [h] using hb
    subst hb1
    simp [singleAngleState, ket_apply, hne.symm]

/-- Every single-qubit angle-encoded state is a unit vector. -/
theorem norm_singleAngleState (x : ℝ) : ‖singleAngleState x‖ = 1 := by
  have hsq : ‖singleAngleState x‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ ↦ false, fun _ ↦ true} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hb : b = (fun _ ↦ b 0) := funext fun i ↦ by fin_cases i; rfl
      cases h : b 0
      · left; simpa [h] using hb
      · right; simpa [h] using hb
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
      have := congrFun h 0
      simp at this
    rw [huniv, Finset.sum_pair hne]
    simp only [singleAngleState_apply, Bool.false_eq_true, ↓reduceIte, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Exact inner product of two single-qubit angle-encoded states: `⟨ψ(x) | ψ(c)⟩ = cos(x - c)`. -/
theorem inner_singleAngleState (x c : ℝ) :
    inner ℂ (singleAngleState x) (singleAngleState c) = (Real.cos (x - c) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
      {fun _ ↦ false, fun _ ↦ true} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hb : b = (fun _ ↦ b 0) := funext fun i ↦ by fin_cases i; rfl
    cases h : b 0
    · left; simpa [h] using hb
    · right; simpa [h] using hb
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have := congrFun h 0
    simp at this
  rw [huniv, Finset.sum_pair hne]
  simp only [singleAngleState_apply, Bool.false_eq_true, ↓reduceIte, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- The `2 × 2` real orthogonal rotation matrix `R_y(2x) = [[cos x, -sin x], [sin x, cos x]]`
indexed by `Bool`. -/
noncomputable def angleMatrix (x : ℝ) : Matrix Bool Bool ℂ :=
  fun y b ↦
    match y, b with
    | false, false => (Real.cos x : ℂ)
    | false, true => -(Real.sin x : ℂ)
    | true, false => (Real.sin x : ℂ)
    | true, true => (Real.cos x : ℂ)

/-- Multiplication law `R_y(2x) R_y(2y) = R_y(2(x + y))`. -/
theorem angleMatrix_mul (x y : ℝ) :
    angleMatrix x * angleMatrix y = angleMatrix (x + y) := by
  ext a b
  cases a <;> cases b <;>
    simp [angleMatrix, Matrix.mul_apply, Real.cos_add, Real.sin_add] <;> ring

/-- Identity law `R_y(0) = I`. -/
@[simp] theorem angleMatrix_zero : angleMatrix 0 = 1 := by
  ext a b
  cases a <;> cases b <;> simp [angleMatrix]

/-- Adjoint law `R_y(2x)† = R_y(-2x)`. -/
theorem star_angleMatrix (x : ℝ) : star (angleMatrix x) = angleMatrix (-x) := by
  ext a b
  rw [star_eq_conjTranspose, conjTranspose_apply, Complex.star_def]
  cases a <;> cases b <;>
    simp only [angleMatrix, map_neg, Complex.conj_ofReal, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, neg_neg]

/-- `angleMatrix x` is a unitary `2 × 2` matrix. -/
theorem angleMatrix_mem_unitaryGroup (x : ℝ) : angleMatrix x ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  rw [star_angleMatrix, angleMatrix_mul, add_neg_cancel, angleMatrix_zero]

/-- Single-qubit angle-encoding unitary gate `R_y(2x) : Cslib.Quantum.Gate 1`. -/
noncomputable def angleGate (x : ℝ) : Gate 1 :=
  ⟨(angleMatrix x).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (angleMatrix_mem_unitaryGroup x)⟩

/-- Entry formula for `angleGate x`. -/
theorem angleGate_apply (x : ℝ) (y b : Fin 1 → Bool) :
    (angleGate x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y b = angleMatrix x (y 0) (b 0) := by
  rfl

/-- `angleGate 0 = 1`. -/
@[simp] theorem angleGate_zero : angleGate 0 = 1 := by
  apply Subtype.ext
  change (angleMatrix 0).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) = 1
  rw [angleMatrix_zero, submatrix_one_equiv]

/-- Composition law `angleGate x * angleGate y = angleGate (x + y)`. -/
theorem angleGate_mul (x y : ℝ) : angleGate x * angleGate y = angleGate (x + y) := by
  apply Subtype.ext
  change (angleMatrix x).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) *
    (angleMatrix y).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) =
    (angleMatrix (x + y)).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)
  rw [submatrix_mul_equiv, angleMatrix_mul]

/-- Adjoint law `star (angleGate x) = angleGate (-x)`. -/
theorem star_angleGate (x : ℝ) : star (angleGate x) = angleGate (-x) := by
  apply Subtype.ext
  ext y b
  rw [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_apply, angleGate_apply,
    angleGate_apply]
  have h := congrFun (congrFun (star_angleMatrix x) (y 0)) (b 0)
  simpa [star_eq_conjTranspose, conjTranspose_apply] using h

/-- Applying `angleGate x` to `|0⟩` prepares `singleAngleState x = cos(x)|0⟩ + sin(x)|1⟩`. -/
theorem unitaryEquiv_angleGate_ket_zero (x : ℝ) :
    unitaryEquiv (angleGate x) (ket (fun _ : Fin 1 ↦ false)) = singleAngleState x := by
  ext b
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, angleGate_apply, singleAngleState_apply]
  cases b 0 <;> simp [angleMatrix]

end SingleAngleEncoding

/-! ### Multi-Qubit Angle Encoding Circuit and Exact Factored Overlap -/

section MultiAngleEncoding

variable {N : ℕ}

/-- All-zero computational basis string `|0…0⟩` on `N` qubits. -/
def zeroBits (N : ℕ) : Fin N → Bool :=
  fun _ ↦ false

/-- Every coordinate of `zeroBits N` is `false`. -/
@[simp] theorem zeroBits_apply (N : ℕ) (i : Fin N) : zeroBits N i = false := by
  rfl

/-- `N`-qubit product angle-encoded quantum state
`|ψ(x)⟩ = ⨂_{i=1}^N (cos(x_i)|0⟩ + sin(x_i)|1⟩)` (`main.tex:142, 169`). -/
noncomputable def angleEncodeState (x : Fin N → ℝ) : Qubits N :=
  WithLp.toLp 2 fun b ↦
    ∏ i : Fin N, if b i then (Real.sin (x i) : ℂ) else (Real.cos (x i) : ℂ)

/-- Amplitude formula for `angleEncodeState`. -/
@[simp] theorem angleEncodeState_apply (x : Fin N → ℝ) (b : Fin N → Bool) :
    (angleEncodeState x).ofLp b =
      ∏ i : Fin N, if b i then (Real.sin (x i) : ℂ) else (Real.cos (x i) : ℂ) := by
  rfl

/-- Single-wire embedding `Fin 1 ↪ Fin N` targeting qubit `i`. -/
def singleWireEmb (i : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Placed single-qubit angle-encoding gate `R_y(2θ)` on wire `i` of an `N`-qubit register. -/
noncomputable def anglePlacedGate (i : Fin N) (θ : ℝ) : PlacedGate N :=
  ⟨1, angleGate θ, singleWireEmb i⟩

/-- `N`-qubit quantum circuit preparing the angle-encoded state `|ψ(x)⟩` using one qubit per
feature (`main.tex:142, 169`). -/
noncomputable def angleEncodeCircuit (x : Fin N → ℝ) : Circuit N :=
  (List.finRange N).map fun i ↦ anglePlacedGate i (x i)

private theorem angleEncodeCircuit_list_matrix_apply (x : Fin N → ℝ) :
    ∀ (l : List (Fin N)), l.Nodup → ∀ (y b : Fin N → Bool),
      (Circuit.matrix (l.map fun i ↦ anglePlacedGate i (x i)) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y b =
        if ∀ j, j ∉ l → y j = b j then
          ∏ i ∈ l.toFinset, angleMatrix (x i) (y i) (b i)
        else 0
  | [], _, y, b => by
    simp only [List.map_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply,
      List.not_mem_nil, not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty]
    by_cases hyb : y = b
    · subst hyb
      simp
    · rw [ite_eq_right hyb, ite_eq_right]
      intro h
      exact hyb (funext h)
  | i :: l, hnd, y, b => by
    classical
    obtain ⟨hi, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    let z₀ : Fin N → Bool := Function.update b i (y i)
    have hgate : ∀ z : Fin N → Bool,
        ((anglePlacedGate i (x i)).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z b =
          if ∀ j, j ≠ i → z j = b j then angleMatrix (x i) (z i) (b i) else 0 := fun z ↦ by
      rw [PlacedGate.matrix_apply]
      have hcond : (∀ j, (¬∃ k : Fin 1, (anglePlacedGate i (x i)).wires k = j) → z j = b j) ↔
          ∀ j, j ≠ i → z j = b j := by
        constructor
        · intro h j hj
          exact h j fun ⟨_, hk⟩ ↦ hj hk.symm
        · intro h j hj
          exact h j fun hji ↦ hj ⟨0, hji.symm⟩
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hcond.mp h1) h2
      · exact absurd (hcond.mpr h3) h1
      · rfl
    have hterm : ∀ z : Fin N → Bool, z ≠ z₀ →
        (Circuit.matrix (l.map fun k ↦ anglePlacedGate k (x k)) : Matrix _ _ ℂ) y z *
          ((anglePlacedGate i (x i)).matrix : Matrix _ _ ℂ) z b = 0 := fun z hz ↦ by
      rw [angleEncodeCircuit_list_matrix_apply x l hnd' y z, hgate z]
      split_ifs with h1 h2
      · exfalso
        apply hz
        funext j
        by_cases hji : j = i
        · subst hji
          simpa [z₀] using (h1 j hi).symm
        · simpa [z₀, hji] using h2 j hji
      · simp
      · simp
      · simp
    rw [Finset.sum_eq_single z₀ (fun z _ hz ↦ hterm z hz) (fun h ↦ absurd (Finset.mem_univ z₀) h)]
    rw [angleEncodeCircuit_list_matrix_apply x l hnd' y z₀, hgate z₀]
    have hz₀_off : ∀ j, j ≠ i → z₀ j = b j := fun j hj ↦ Function.update_of_ne hj (y i) b
    have hz₀_i : z₀ i = y i := Function.update_self i (y i) b
    rw [ite_eq_left hz₀_off, hz₀_i]
    have hcond : (∀ j, j ∉ l → y j = z₀ j) ↔ ∀ j, j ∉ i :: l → y j = b j := by
      constructor
      · intro h j hj
        have hji : j ≠ i := fun heq ↦ hj (by simp [heq])
        have hjl : j ∉ l := fun hmem ↦ hj (List.mem_cons_of_mem i hmem)
        simpa [z₀, hji] using h j hjl
      · intro h j hjl
        by_cases hji : j = i
        · subst hji
          simp [z₀]
        · have hjil : j ∉ i :: l := by simp [hji, hjl]
          simpa [z₀, hji] using h j hjil
    rw [if_congr hcond rfl rfl]
    split_ifs with hok
    · rw [List.toFinset_cons, Finset.prod_insert (by simpa using hi)]
      have hprod : ∏ k ∈ l.toFinset, angleMatrix (x k) (y k) (z₀ k) =
          ∏ k ∈ l.toFinset, angleMatrix (x k) (y k) (b k) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := fun heq ↦ hi (heq ▸ List.mem_toFinset.mp hk)
        rw [hz₀_off k hki]
      rw [hprod, mul_comm]
    · simp

/-- Exact matrix entries of the `N`-qubit angle-encoding circuit: tensor product of single-qubit
rotations `∏_i R_y(2 x_i)`. -/
theorem angleEncodeCircuit_matrix_apply (x : Fin N → ℝ) (y b : Fin N → Bool) :
    (Circuit.matrix (angleEncodeCircuit x) :
      Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y b =
      ∏ i : Fin N, angleMatrix (x i) (y i) (b i) := by
  have h := angleEncodeCircuit_list_matrix_apply x (List.finRange N) (List.nodup_finRange N) y b
  have hcond : ∀ j : Fin N, j ∉ List.finRange N → y j = b j :=
    fun j hj ↦ absurd (List.mem_finRange j) hj
  have hfin : (List.finRange N).toFinset = Finset.univ := by
    ext j
    simp
  simpa [angleEncodeCircuit, hcond, hfin] using h

/-- Running `angleEncodeCircuit x` from `|0…0⟩` prepares `angleEncodeState x`. -/
theorem run_angleEncodeCircuit (x : Fin N → ℝ) :
    Circuit.run (angleEncodeCircuit x) (zeroBits N) = angleEncodeState x := by
  ext b
  rw [Circuit.run, Circuit.eval, unitaryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, angleEncodeCircuit_matrix_apply,
    angleEncodeState_apply, zeroBits]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases b i <;> simp [angleMatrix]

/-- Every `N`-qubit angle-encoded state is a unit vector. -/
theorem norm_angleEncodeState (x : Fin N → ℝ) : ‖angleEncodeState x‖ = 1 := by
  rw [← run_angleEncodeCircuit]
  exact Circuit.norm_run (angleEncodeCircuit x) (zeroBits N)

/-- Product law for `N`-qubit angle-encoding unitaries: `U(x) U(y) = U(x + y)`. -/
theorem angleEncodeCircuit_matrix_mul (x y : Fin N → ℝ) :
    Circuit.matrix (angleEncodeCircuit x) * Circuit.matrix (angleEncodeCircuit y) =
      Circuit.matrix (angleEncodeCircuit (x + y)) := by
  apply Subtype.ext
  ext a b
  simp only [Submonoid.coe_mul, Matrix.mul_apply, angleEncodeCircuit_matrix_apply]
  have hprod :
      (∑ z : Fin N → Bool, (∏ i : Fin N, angleMatrix (x i) (a i) (z i)) *
        (∏ i : Fin N, angleMatrix (y i) (z i) (b i))) =
      ∏ i : Fin N, ∑ d : Bool, angleMatrix (x i) (a i) d * angleMatrix (y i) d (b i) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun i d ↦ angleMatrix (x i) (a i) d * angleMatrix (y i) d (b i)).symm
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmul := congrFun (congrFun (angleMatrix_mul (x i) (y i)) (a i)) (b i)
  simpa [Matrix.mul_apply, Pi.add_apply] using hmul

/-- Adjoint law for `N`-qubit angle-encoding unitaries: `U(x)† = U(-x)`. -/
theorem star_angleEncodeCircuit_matrix (x : Fin N → ℝ) :
    star (Circuit.matrix (angleEncodeCircuit x)) = Circuit.matrix (angleEncodeCircuit (-x)) := by
  apply Subtype.ext
  ext a b
  rw [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_apply,
    angleEncodeCircuit_matrix_apply, angleEncodeCircuit_matrix_apply, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hs := congrFun (congrFun (star_angleMatrix (x i)) (a i)) (b i)
  simpa [star_eq_conjTranspose, conjTranspose_apply, Pi.neg_apply] using hs

/-- Adjoint-composition law `U(c)† U(x) = U(x - c)` used by QkernelK-means. -/
theorem angleEncodeCircuit_adjoint_mul (x c : Fin N → ℝ) :
    star (Circuit.matrix (angleEncodeCircuit c)) * Circuit.matrix (angleEncodeCircuit x) =
      Circuit.matrix (angleEncodeCircuit (x - c)) := by
  rw [star_angleEncodeCircuit_matrix, angleEncodeCircuit_matrix_mul]
  congr 2
  funext i
  simp [sub_eq_neg_add]

/-- Exact factored inner product of `N`-qubit angle-encoded states:
`⟨ψ(x) | ψ(c)⟩ = ∏_{i=1}^N cos(x_i - c_i)`. -/
theorem inner_angleEncodeState (x c : Fin N → ℝ) :
    inner ℂ (angleEncodeState x) (angleEncodeState c) =
      ((∏ i : Fin N, Real.cos (x i - c i) : ℝ) : ℂ) := by
  have h1 : angleEncodeState x =
      unitaryEquiv (Circuit.matrix (angleEncodeCircuit x)) (ket (zeroBits N)) :=
    (run_angleEncodeCircuit x).symm
  have h2 : angleEncodeState c =
      unitaryEquiv (Circuit.matrix (angleEncodeCircuit c)) (ket (zeroBits N)) :=
    (run_angleEncodeCircuit c).symm
  rw [h1, h2]
  have hiso := (unitaryEquiv (star (Circuit.matrix (angleEncodeCircuit x)))).inner_map_map
    (unitaryEquiv (Circuit.matrix (angleEncodeCircuit x)) (ket (zeroBits N)))
    (unitaryEquiv (Circuit.matrix (angleEncodeCircuit c)) (ket (zeroBits N)))
  rw [← hiso, ← unitaryEquiv_mul, ← unitaryEquiv_mul,
    Unitary.star_mul_self (Circuit.matrix (angleEncodeCircuit x)),
    unitaryEquiv_one, angleEncodeCircuit_adjoint_mul]
  change inner ℂ (ket (zeroBits N)) (Circuit.run (angleEncodeCircuit (c - x)) (zeroBits N)) = _
  rw [run_angleEncodeCircuit, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, ket_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, angleEncodeState_apply, zeroBits,
    Bool.false_eq_true, Pi.sub_apply, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.cos_neg (c i - x i), neg_sub]

/-- Exact squared overlap (fidelity) of `N`-qubit angle-encoded states:
`|⟨ψ(x) | ψ(c)⟩|^2 = ∏_{i=1}^N cos(x_i - c_i)^2`. -/
theorem norm_inner_angleEncodeState_sq (x c : Fin N → ℝ) :
    ‖inner ℂ (angleEncodeState x) (angleEncodeState c)‖ ^ 2 =
      ∏ i : Fin N, Real.cos (x i - c i) ^ 2 := by
  rw [inner_angleEncodeState, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.prod_pow]

end MultiAngleEncoding

/-! ### Domain `[0, π]` Antipodal Phase Collision vs. `[0, π / 2]` Monotonicity -/

section AngleDomainAnalysis

/-- At the endpoints `0` and `π` of `[0, π]` (`main.tex:142, 187`), angle encoding maps `π` to
`-1` times the state at `0` (global phase `-1`). -/
theorem singleAngleState_pi : singleAngleState Real.pi = -singleAngleState 0 := by
  ext b
  cases h : b 0 <;> simp [singleAngleState_apply, h]

/-- Consequently `0` and `π` define the exact same pure-state density matrix under
`singleAngleState`. -/
theorem pureState_singleAngleState_pi :
    pureState (singleAngleState Real.pi) = pureState (singleAngleState 0) := by
  rw [singleAngleState_pi, pureState_neg]

/-- On `N` qubits, the extreme corners `(0, …, 0)` and `(π, …, π)` of `[0, π]^N` have unit
squared overlap `|⟨ψ(0) | ψ(π)⟩|^2 = 1` under `cos(x)|0⟩ + sin(x)|1⟩` (`main.tex:142, 187`). -/
theorem angleEncode_antipodal_overlap (N : ℕ) :
    ‖inner ℂ (angleEncodeState (fun _ : Fin N ↦ (0 : ℝ)))
      (angleEncodeState (fun _ : Fin N ↦ Real.pi))‖ ^ 2 = 1 := by
  rw [norm_inner_angleEncodeState_sq]
  simp

/-- On `[0, π / 2]`, `cos(d)^2` is strictly decreasing in `d`, so angle-encoded overlap separates
all distinct points in `[0, π / 2]` (and half-angle encoding `x ↦ x / 2` separates all distinct
points in `[0, π]`). -/
theorem cos_sq_strictAnti_Icc {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : d₂ ≤ Real.pi / 2)
    (hlt : d₁ < d₂) : Real.cos d₂ ^ 2 < Real.cos d₁ ^ 2 := by
  have hcos_lt : Real.cos d₂ < Real.cos d₁ :=
    Real.strictAntiOn_cos ⟨hd₁, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ hlt
  have hcos2_nonneg : 0 ≤ Real.cos d₂ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hd₂⟩
  nlinarith

end AngleDomainAnalysis

end Papers.arxiv_2408_02314
