module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshun Yao, Yingjian Liu, Tengxiang Lin,
   Xin Wang, "Sample-Efficient Estimation of Nonlinear Quantum State Functions",
   arXiv:2412.01696, https://arxiv.org/abs/2412.01696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core Definitions for Quantum State Functions (QSF)

Core quantum-state, multi-copy tensor-power, cyclic-permutation, circuit, measurement, and
spectral definitions for the formalization of Yao, Liu, Lin, and Wang,
*Sample-Efficient Estimation of Nonlinear Quantum State Functions* (`arXiv:2412.01696`).

All quantum states use `Cslib.Quantum.IsDensityMatrix`, Pauli observables use
`Cslib.Quantum.pauliX` / `Cslib.Quantum.pauliZ`, measurements use `Cslib.Quantum.POVM`,
and root fidelity uses `Cslib.Quantum.rootFidelity`.

## Main definitions

* `tensorProd`, `tensorPower`, `altTensorPower`: multi-copy tensor products of matrices on
  `Fin n → ι` (and alternating products $(\rho \otimes \sigma)^{\otimes n}$ on `Fin (2 * n) → ι`).
* `cyclicPerm`, `cyclicPermMatrix`: cyclic shift permutation on the first `k` subsystems.
* `ryGate`, `ctrlPermUnitary`, `qsfBranchUnitary`, `qsfBlockDiagUnitary`,
  `qsfSingleCtrlUnitary`: elementary building blocks of the QSF quantum circuit (`main.tex` §2.1).
* `qsfStatePrepVec`, `qsfStatePrepUnitary`, `qsfCircuitUnitary`: exact LCU state-preparation
  unitary $V$ and full QSF circuit $U$ (`main.tex:548`).
* `pauliXPOVM`, `outcomeSign`, `qsfSampleMean`: Pauli-$X$ projective measurement and empirical
  mean estimator (`main.tex:564`, Algorithm 1).
* `polyStateFn`, `polyStateOp`, `polyBivariateFn`, `coeffL1Norm`, `coeffL1NormTail`,
  `coeffLInfNorm`: polynomial state functions
  $f_n(\rho) = \sum_{j=1}^n \alpha_j \mathrm{Tr}(\rho^j)$ and coefficient norms.
* `quantumFidelity`, `HasMinNonzeroEigenvalue`, `HasMinNonzeroEigenvalueGE`: squared Uhlmann
  fidelity and minimal-nonzero-eigenvalue predicates (`main.tex` §3.1–3.2).
-/

public section

namespace Papers.arxiv_2412_01696

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

section TensorProducts

variable {ι : Type*}

/-- Multi-copy tensor product $\bigotimes_{i=0}^{n-1} \rho_i$ acting on product indices
`Fin n → ι`. -/
noncomputable def tensorProd {n : ℕ} (ρs : Fin n → Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun f g ↦ ∏ i : Fin n, ρs i (f i) (g i)

theorem tensorProd_apply {n : ℕ} (ρs : Fin n → Matrix ι ι ℂ) (f g : Fin n → ι) :
    tensorProd ρs f g = ∏ i : Fin n, ρs i (f i) (g i) := by
  rfl

/-- The `n`-fold tensor power $\rho^{\otimes n}$ on `Fin n → ι`. -/
noncomputable def tensorPower (n : ℕ) (ρ : Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  tensorProd (fun _ : Fin n ↦ ρ)

theorem tensorPower_apply (n : ℕ) (ρ : Matrix ι ι ℂ) (f g : Fin n → ι) :
    tensorPower n ρ f g = ∏ i : Fin n, ρ (f i) (g i) := by
  rfl

theorem tensorPower_eq_tensorProd (n : ℕ) (ρ : Matrix ι ι ℂ) :
    tensorPower n ρ = tensorProd (fun _ : Fin n ↦ ρ) := by
  rfl

/-- The alternating `2 * n`-fold tensor product $(\rho \otimes \sigma)^{\otimes n}$ on
`Fin (2 * n) → ι`, placing `ρ` on even slots and `σ` on odd slots (`main.tex:708-710`). -/
noncomputable def altTensorPower (n : ℕ) (ρ σ : Matrix ι ι ℂ) :
    Matrix (Fin (2 * n) → ι) (Fin (2 * n) → ι) ℂ :=
  tensorProd (fun i : Fin (2 * n) ↦ if i.1 % 2 = 0 then ρ else σ)

theorem altTensorPower_apply (n : ℕ) (ρ σ : Matrix ι ι ℂ) (f g : Fin (2 * n) → ι) :
    altTensorPower n ρ σ f g =
      ∏ i : Fin (2 * n), (if i.1 % 2 = 0 then ρ else σ) (f i) (g i) := by
  rfl

theorem altTensorPower_eq_tensorProd (n : ℕ) (ρ σ : Matrix ι ι ℂ) :
    altTensorPower n ρ σ = tensorProd (fun i : Fin (2 * n) ↦ if i.1 % 2 = 0 then ρ else σ) := by
  rfl

theorem tensorProd_conjTranspose {n : ℕ} (ρs : Fin n → Matrix ι ι ℂ) :
    (tensorProd ρs)ᴴ = tensorProd (fun i ↦ (ρs i)ᴴ) := by
  ext f g
  simp only [conjTranspose_apply, tensorProd_apply, Complex.star_def, map_prod]

theorem tensorPower_conjTranspose (n : ℕ) (ρ : Matrix ι ι ℂ) :
    (tensorPower n ρ)ᴴ = tensorPower n ρᴴ :=
  tensorProd_conjTranspose _

theorem tensorProd_mul [Fintype ι] {n : ℕ} (As Bs : Fin n → Matrix ι ι ℂ) :
    tensorProd As * tensorProd Bs = tensorProd (fun i ↦ As i * Bs i) := by
  ext f g
  simp only [Matrix.mul_apply, tensorProd_apply]
  have h := (Fintype.prod_sum fun (i : Fin n) (x : ι) ↦ As i (f i) x * Bs i x (g i)).symm
  simpa only [Finset.prod_mul_distrib] using h

theorem tensorPower_mul [Fintype ι] (n : ℕ) (A B : Matrix ι ι ℂ) :
    tensorPower n A * tensorPower n B = tensorPower n (A * B) :=
  tensorProd_mul _ _

theorem tensorProd_one [DecidableEq ι] {n : ℕ} :
    tensorProd (fun _ : Fin n ↦ (1 : Matrix ι ι ℂ)) = 1 := by
  ext f g
  by_cases hfg : f = g
  · subst hfg
    simp only [tensorProd_apply, Matrix.one_apply_eq, Finset.prod_const_one]
  · rw [Matrix.one_apply_ne hfg, tensorProd_apply]
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra h
      push Not at h
      exact hfg (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem tensorProd_trace [Fintype ι] {n : ℕ} (ρs : Fin n → Matrix ι ι ℂ) :
    (tensorProd ρs).trace = ∏ i : Fin n, (ρs i).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorProd_apply]
  exact (Fintype.prod_sum fun (i : Fin n) (x : ι) ↦ ρs i x x).symm

theorem tensorPower_trace [Fintype ι] (n : ℕ) (ρ : Matrix ι ι ℂ) :
    (tensorPower n ρ).trace = ρ.trace ^ n := by
  rw [tensorPower, tensorProd_trace, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tensorProd_posSemidef [Finite ι] {n : ℕ} {ρs : Fin n → Matrix ι ι ℂ}
    (hρ : ∀ i, (ρs i).PosSemidef) : (tensorProd ρs).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  have hsplit : ∀ i : Fin n, ∃ B : Matrix ι ι ℂ, ρs i = Bᴴ * B := by
    intro i
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hρ i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hsplit
  have heq : tensorProd ρs = (tensorProd B)ᴴ * tensorProd B := by
    rw [tensorProd_conjTranspose, tensorProd_mul]
    congr 1
    ext i x y
    exact congrFun (congrFun (hB i) x) y
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem tensorPower_posSemidef [Finite ι] (n : ℕ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (tensorPower n ρ).PosSemidef :=
  tensorProd_posSemidef fun _ ↦ hρ

theorem isDensityMatrix_tensorProd [Fintype ι] {n : ℕ} {ρs : Fin n → Matrix ι ι ℂ}
    (hρ : ∀ i, Cslib.Quantum.IsDensityMatrix (ρs i)) :
    Cslib.Quantum.IsDensityMatrix (tensorProd ρs) where
  posSemidef := tensorProd_posSemidef fun i ↦ (hρ i).posSemidef
  trace_eq_one := by
    rw [tensorProd_trace]
    exact Finset.prod_eq_one fun i _ ↦ (hρ i).trace_eq_one

theorem isDensityMatrix_tensorPower [Fintype ι] (n : ℕ) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (tensorPower n ρ) :=
  isDensityMatrix_tensorProd fun _ ↦ hρ

theorem isDensityMatrix_altTensorPower [Fintype ι] (n : ℕ) {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    Cslib.Quantum.IsDensityMatrix (altTensorPower n ρ σ) :=
  isDensityMatrix_tensorProd fun i ↦ by
    split_ifs
    · exact hρ
    · exact hσ

end TensorProducts

section CyclicPermutation

/-- Cyclic permutation on `Fin n` shifting the first `k` coordinates backward by `1` modulo `k`
(`0 ↦ k - 1`, `i ↦ i - 1` for `1 ≤ i < k`) and fixing coordinates `i ≥ k`. For `k ≤ 1` or
`k > n`, this is the identity permutation. -/
def cyclicPerm (n k : ℕ) : Equiv.Perm (Fin n) :=
  if hk : 1 < k ∧ k ≤ n then
    { toFun := fun i ↦
        if hi : i.1 < k then
          if h0 : i.1 = 0 then ⟨k - 1, by omega⟩
          else ⟨i.1 - 1, by have := i.2; omega⟩
        else i
      invFun := fun i ↦
        if hi : i.1 < k then
          if hlast : i.1 + 1 = k then ⟨0, by omega⟩
          else ⟨i.1 + 1, by omega⟩
        else i
      left_inv := fun i ↦ by
        ext
        dsimp only
        by_cases hi : i.1 < k
        · by_cases h0 : i.1 = 0
          · simp only [hi, ↓reduceDIte]
            simp only [h0, ↓reduceDIte, show k - 1 < k by omega, show k - 1 + 1 = k by omega]
          · simp only [hi, ↓reduceDIte, h0, show i.1 - 1 < k by omega,
              show i.1 - 1 + 1 ≠ k by omega]
            omega
        · simp only [hi, ↓reduceDIte]
      right_inv := fun i ↦ by
        ext
        dsimp only
        by_cases hi : i.1 < k
        · by_cases hlast : i.1 + 1 = k
          · simp only [hi, ↓reduceDIte]
            simp only [hlast, ↓reduceDIte, show (0 : ℕ) < k by omega]
            omega
          · simp only [hi, ↓reduceDIte, hlast, show i.1 + 1 < k by omega,
              show i.1 + 1 ≠ 0 by omega]
            omega
        · simp only [hi, ↓reduceDIte] }
  else Equiv.refl (Fin n)

theorem cyclicPerm_apply_of_ge {n k : ℕ} (i : Fin n) (hi : k ≤ i.1) :
    cyclicPerm n k i = i := by
  unfold cyclicPerm
  by_cases hk : 1 < k ∧ k ≤ n
  · rw [dite_eq_left hk]
    simp only [Equiv.coe_fn_mk, show ¬ i.1 < k by omega, ↓reduceDIte]
  · rw [dite_eq_right hk]
    rfl

theorem cyclicPerm_apply_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (cyclicPerm n k ⟨0, by omega⟩).1 = k - 1 := by
  unfold cyclicPerm
  by_cases hk : 1 < k ∧ k ≤ n
  · rw [dite_eq_left hk]
    simp only [Equiv.coe_fn_mk, show (0 : ℕ) < k by omega, ↓reduceDIte]
  · rw [dite_eq_right hk]
    have hk_eq : k = 1 := by omega
    simp [hk_eq]

theorem cyclicPerm_apply_succ {n k : ℕ} (i : ℕ) (hi : i + 1 < k) (hkn : k ≤ n) :
    (cyclicPerm n k ⟨i + 1, by omega⟩).1 = i := by
  unfold cyclicPerm
  have hk : 1 < k ∧ k ≤ n := ⟨by omega, hkn⟩
  rw [dite_eq_left hk]
  simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    add_tsub_cancel_right]

/-- The permutation unitary matrix $P_k$ acting on `n` quantum registers (`Fin n → ι`) via
`cyclicPerm n k`. -/
def cyclicPermMatrix (n k : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun f g ↦ if f ∘ cyclicPerm n k = g then 1 else 0

theorem cyclicPermMatrix_apply (n k : ℕ) (ι : Type*) [DecidableEq ι] (f g : Fin n → ι) :
    cyclicPermMatrix n k ι f g = if f ∘ cyclicPerm n k = g then 1 else 0 := by
  rfl

theorem cyclicPermMatrix_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n k : ℕ) (A : Matrix (Fin n → ι) (Fin n → ι) ℂ) (f g : Fin n → ι) :
    (cyclicPermMatrix n k ι * A) f g = A (f ∘ cyclicPerm n k) g := by
  simp only [Matrix.mul_apply, cyclicPermMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem mul_cyclicPermMatrix_conjTranspose_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n k : ℕ) (A : Matrix (Fin n → ι) (Fin n → ι) ℂ) (f g : Fin n → ι) :
    (A * (cyclicPermMatrix n k ι)ᴴ) f g = A f (g ∘ cyclicPerm n k) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, cyclicPermMatrix_apply, apply_ite star,
    star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem cyclicPermMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (n k : ℕ) :
    cyclicPermMatrix n k ι ∈ Matrix.unitaryGroup (Fin n → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext f g
  rw [Matrix.star_eq_conjTranspose, mul_cyclicPermMatrix_conjTranspose_apply,
    cyclicPermMatrix_apply, Matrix.one_apply]
  have hiff : (f ∘ cyclicPerm n k = g ∘ cyclicPerm n k) ↔ f = g := by
    constructor
    · intro h
      ext i
      have hi := congrFun h ((cyclicPerm n k).symm i)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
    · rintro rfl
      rfl
  simp only [hiff]

theorem cyclicPermMatrix_conj_tensorPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n k : ℕ) (ρ : Matrix ι ι ℂ) :
    cyclicPermMatrix n k ι * tensorPower n ρ * (cyclicPermMatrix n k ι)ᴴ = tensorPower n ρ := by
  ext f g
  rw [mul_cyclicPermMatrix_conjTranspose_apply, cyclicPermMatrix_mul_apply,
    tensorPower_apply, tensorPower_apply]
  exact Equiv.prod_comp (cyclicPerm n k) fun i ↦ ρ (f i) (g i)

/-- Operator acting as `M` on the first subsystem `0 : Fin n` and as the identity on all other
subsystems (`main.tex:568-569`, Remark 1). -/
noncomputable def localFirstOp {ι : Type*} [DecidableEq ι] (n : ℕ) (hn : 0 < n)
    (M : Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  tensorProd (fun i : Fin n ↦ if i = ⟨0, hn⟩ then M else 1)

theorem localFirstOp_apply {ι : Type*} [DecidableEq ι] (n : ℕ) (hn : 0 < n)
    (M : Matrix ι ι ℂ) (f g : Fin n → ι) :
    localFirstOp n hn M f g =
      ∏ i : Fin n, (if i = ⟨0, hn⟩ then M else 1) (f i) (g i) := by
  rfl

theorem localFirstOp_eq_tensorProd {ι : Type*} [DecidableEq ι] (n : ℕ) (hn : 0 < n)
    (M : Matrix ι ι ℂ) :
    localFirstOp n hn M = tensorProd (fun i : Fin n ↦ if i = ⟨0, hn⟩ then M else 1) := by
  rfl

end CyclicPermutation

section QuantumGates

/-- Single-qubit $Y$-rotation gate $R_y(\theta) = \exp(-i \frac{\theta}{2} Y)$ on `Bool`
(`false` = $\ket{0}$, `true` = $\ket{1}$), matching `Cslib.Quantum.pauliX` and `pauliZ`. -/
noncomputable def ryGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

theorem ryGate_false_false (θ : ℝ) : ryGate θ false false = (Real.cos (θ / 2) : ℂ) := by rfl

theorem ryGate_false_true (θ : ℝ) : ryGate θ false true = -(Real.sin (θ / 2) : ℂ) := by rfl

theorem ryGate_true_false (θ : ℝ) : ryGate θ true false = (Real.sin (θ / 2) : ℂ) := by rfl

theorem ryGate_true_true (θ : ℝ) : ryGate θ true true = (Real.cos (θ / 2) : ℂ) := by rfl

theorem ryGate_mem_unitaryGroup (θ : ℝ) : ryGate θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  rw [Matrix.star_eq_conjTranspose]
  have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, ryGate_false_false,
      ryGate_false_true, ryGate_true_false, ryGate_true_true, Complex.star_def, map_neg,
      Complex.conj_ofReal, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination hsc
  · ring
  · ring
  · linear_combination hsc

/-- Single-qubit Pauli-$X$ projective measurement POVM on `Bool` (`false` = `+1` outcome
$\ket{+}\bra{+}$, `true` = `-1` outcome $\ket{-}\bra{-}$). -/
noncomputable def pauliXPOVM : Cslib.Quantum.POVM Bool Bool :=
  Cslib.Quantum.POVM.ofObservable Cslib.Quantum.pauliX
    Cslib.Quantum.pauliX_isHermitian Cslib.Quantum.pauliX_mul_self

theorem pauliXPOVM_effect (b : Bool) :
    pauliXPOVM.effect b =
      bif b then (2⁻¹ : ℂ) • (1 - Cslib.Quantum.pauliX)
      else (2⁻¹ : ℂ) • (1 + Cslib.Quantum.pauliX) :=
  Cslib.Quantum.POVM.ofObservable_effect _ _ _ b

/-- Signed numerical value of a Pauli-$X$ measurement outcome (`false ↦ +1`, `true ↦ -1`). -/
def outcomeSign (b : Bool) : ℝ :=
  if b then -1 else 1

theorem outcomeSign_false : outcomeSign false = 1 := by rfl

theorem outcomeSign_true : outcomeSign true = -1 := by rfl

theorem abs_outcomeSign (b : Bool) : |outcomeSign b| = 1 := by
  cases b <;> simp [outcomeSign]

theorem outcomeSign_abs_le_one (b : Bool) : |outcomeSign b| ≤ 1 := by
  rw [abs_outcomeSign]

/-- Exact Pauli-$X$ expectation value equals the expected value of `outcomeSign` under
`pauliXPOVM.measureDensity`. -/
theorem sum_pauliXPOVM_mul_outcomeSign {σ : Matrix Bool Bool ℂ}
    (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    ∑ b : Bool, (pauliXPOVM.measureDensity σ hσ b).toReal * outcomeSign b =
      (Cslib.Quantum.pauliX * σ).trace.re := by
  simp only [Fintype.sum_bool, Cslib.Quantum.POVM.measureDensity_apply, outcomeSign_false,
    outcomeSign_true, mul_one, mul_neg, ENNReal.toReal_ofReal
      (pauliXPOVM.densityProb_nonneg hσ.posSemidef _)]
  simp only [Cslib.Quantum.POVM.densityProb, pauliXPOVM,
    Cslib.Quantum.POVM.ofObservable_effect, Bool.cond_true, Bool.cond_false]
  have h1 : (((2⁻¹ : ℂ) • (1 + Cslib.Quantum.pauliX)) * σ).trace =
      (2⁻¹ : ℂ) * (σ.trace + (Cslib.Quantum.pauliX * σ).trace) := by
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul]
  have h2 : (((2⁻¹ : ℂ) • (1 - Cslib.Quantum.pauliX)) * σ).trace =
      (2⁻¹ : ℂ) * (σ.trace - (Cslib.Quantum.pauliX * σ).trace) := by
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
      smul_eq_mul]
  rw [h1, h2]
  have hre : ∀ z : ℂ, ((2⁻¹ : ℂ) * z).re = (2⁻¹ : ℝ) * z.re := fun z ↦ by
    simp [Complex.mul_re]
  rw [hre, hre, Complex.add_re, Complex.sub_re]
  ring

/-- Single-qubit computational-basis projector $\ket{0}\bra{0}$ on `Bool` (`false` = $\ket{0}$). -/
def ket0Proj : Matrix Bool Bool ℂ :=
  Matrix.single false false 1

theorem ket0Proj_apply (b c : Bool) :
    ket0Proj b c = if b = false ∧ c = false then 1 else 0 := by
  simp [ket0Proj, Matrix.single_apply, eq_comm]

theorem isDensityMatrix_ket0Proj : Cslib.Quantum.IsDensityMatrix ket0Proj := by
  have h : ket0Proj = Cslib.Quantum.pureState (Cslib.Quantum.ket false) := by
    ext b c
    cases b <;> cases c <;>
      simp [ket0Proj, Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
  rw [h]
  exact Cslib.Quantum.isDensityMatrix_pureState (Cslib.Quantum.norm_ket false)

/-- Computational-basis projector $\ket{j}\bra{j}$ on `Fin n`. -/
def basisProj {n : ℕ} (j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single j j 1

theorem basisProj_apply {n : ℕ} (j a b : Fin n) :
    basisProj j a b = if a = j ∧ b = j then 1 else 0 := by
  simp [basisProj, Matrix.single_apply, eq_comm]

theorem isDensityMatrix_basisProj {n : ℕ} (j : Fin n) :
    Cslib.Quantum.IsDensityMatrix (basisProj j) := by
  have h : basisProj j = Cslib.Quantum.pureState (Cslib.Quantum.ket j) := by
    ext a b
    simp only [basisProj, Matrix.single_apply, Cslib.Quantum.pureState_apply,
      Cslib.Quantum.ket_apply]
    split_ifs <;> simp_all
  rw [h]
  exact Cslib.Quantum.isDensityMatrix_pureState (Cslib.Quantum.norm_ket j)

/-- Controlled cyclic-permutation unitary $\ket{0}\bra{0}_{A'} \otimes I_B +
\ket{1}\bra{1}_{A'} \otimes P_k$ on `Bool × (Fin n → ι)`. -/
def ctrlPermUnitary (n k : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix (Bool × (Fin n → ι)) (Bool × (Fin n → ι)) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      if p.1 then cyclicPermMatrix n k ι p.2 q.2
      else (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) p.2 q.2
    else 0

theorem ctrlPermUnitary_apply (n k : ℕ) (ι : Type*) [DecidableEq ι]
    (p q : Bool × (Fin n → ι)) :
    ctrlPermUnitary n k ι p q =
      if p.1 = q.1 then
        if p.1 then cyclicPermMatrix n k ι p.2 q.2
        else (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) p.2 q.2
      else 0 := by
  rfl

/-- Branch unitary $U_k = (C_{A'}\text{-}P_k) (R_y(\theta_k) \otimes I_B)$ on
`Bool × (Fin n → ι)` (`main.tex:548`). -/
noncomputable def qsfBranchUnitary (n k : ℕ) (θ : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (Bool × (Fin n → ι)) (Bool × (Fin n → ι)) ℂ :=
  ctrlPermUnitary n k ι * (ryGate θ ⊗ₖ (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ))

theorem qsfBranchUnitary_eq_mul (n k : ℕ) (θ : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    qsfBranchUnitary n k θ ι =
      ctrlPermUnitary n k ι * (ryGate θ ⊗ₖ (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ)) := by
  rfl

/-- Single-branch controlled unitary $C^k\text{-}U$ applying `U` on control state `k : Fin n`
and the identity on all other control states `j ≠ k` (`main.tex:548`). -/
def qsfSingleCtrlUnitary {n : ℕ} {κ : Type*} [DecidableEq κ] (k : Fin n) (U : Matrix κ κ ℂ) :
    Matrix (Fin n × κ) (Fin n × κ) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      if p.1 = k then U p.2 q.2 else (1 : Matrix κ κ ℂ) p.2 q.2
    else 0

theorem qsfSingleCtrlUnitary_apply {n : ℕ} {κ : Type*} [DecidableEq κ]
    (k : Fin n) (U : Matrix κ κ ℂ) (p q : Fin n × κ) :
    qsfSingleCtrlUnitary k U p q =
      if p.1 = q.1 then
        if p.1 = k then U p.2 q.2 else (1 : Matrix κ κ ℂ) p.2 q.2
      else 0 := by
  rfl

/-- Block-diagonal controlled unitary $\bigoplus_{j=0}^{n-1} U_j$ on `Fin n × κ`. -/
def qsfBlockDiagUnitary {n : ℕ} {κ : Type*} (Us : Fin n → Matrix κ κ ℂ) :
    Matrix (Fin n × κ) (Fin n × κ) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Us p.1 p.2 q.2 else 0

theorem qsfBlockDiagUnitary_apply {n : ℕ} {κ : Type*} (Us : Fin n → Matrix κ κ ℂ)
    (p q : Fin n × κ) :
    qsfBlockDiagUnitary Us p q = if p.1 = q.1 then Us p.1 p.2 q.2 else 0 := by
  rfl

end QuantumGates

section PolynomialAndSpectral

/-- $\ell_1$-norm $\gamma = \sum_{j=1}^n |\alpha_j|$ of the polynomial coefficients
(`main.tex:547`). -/
def coeffL1Norm {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, |α j|

theorem coeffL1Norm_eq_sum {n : ℕ} (α : Fin n → ℝ) :
    coeffL1Norm α = ∑ j : Fin n, |α j| := by
  rfl

/-- Higher-degree $\ell_1$-norm $\gamma_{\ge 2} = \sum_{j=2}^n |\alpha_j|$ (omitting the
degree-1 term $\alpha_1 \mathrm{Tr}(\rho) = \alpha_1$). -/
def coeffL1NormTail {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, if 0 < j.1 then |α j| else 0

theorem coeffL1NormTail_eq_sum {n : ℕ} (α : Fin n → ℝ) :
    coeffL1NormTail α = ∑ j : Fin n, if 0 < j.1 then |α j| else 0 := by
  rfl

/-- $\ell_\infty$-norm $\max_{1 \le j \le n} |\alpha_j|$ of the polynomial coefficients
(`main.tex:820`, `840`). -/
def coeffLInfNorm {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h fun j ↦ |α j|
  else 0

theorem coeffL1Norm_nonneg {n : ℕ} (α : Fin n → ℝ) : 0 ≤ coeffL1Norm α :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem coeffL1NormTail_nonneg {n : ℕ} (α : Fin n → ℝ) : 0 ≤ coeffL1NormTail α :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

theorem coeffL1NormTail_le_coeffL1Norm {n : ℕ} (α : Fin n → ℝ) :
    coeffL1NormTail α ≤ coeffL1Norm α := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

theorem coeffLInfNorm_nonneg {n : ℕ} (α : Fin n → ℝ) : 0 ≤ coeffLInfNorm α := by
  unfold coeffLInfNorm
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact le_trans (abs_nonneg (α j)) (Finset.le_sup' (fun k : Fin n ↦ |α k|) hj)
  · exact le_rfl

theorem abs_le_coeffLInfNorm {n : ℕ} (α : Fin n → ℝ) (j : Fin n) :
    |α j| ≤ coeffLInfNorm α := by
  unfold coeffLInfNorm
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ j⟩
  simp only [h, ↓reduceDIte]
  exact Finset.le_sup' (fun k : Fin n ↦ |α k|) (Finset.mem_univ j)

/-- Degree-$n$ polynomial state function $f_n(\rho) = \sum_{j=1}^n \alpha_j \mathrm{Tr}(\rho^j)$
(real part of trace, which equals the trace for Hermitian $\rho$, `main.tex:533`). -/
noncomputable def polyStateFn {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (α : Fin n → ℝ) (ρ : Matrix ι ι ℂ) : ℝ :=
  ∑ j : Fin n, α j * (ρ ^ (j.1 + 1)).trace.re

theorem polyStateFn_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (α : Fin n → ℝ) (ρ : Matrix ι ι ℂ) :
    polyStateFn α ρ = ∑ j : Fin n, α j * (ρ ^ (j.1 + 1)).trace.re := by
  rfl

/-- Degree-$n$ matrix polynomial transformation $F_n(\rho) = \sum_{j=1}^n \alpha_j \rho^j$
(`main.tex:568`, Remark 1). -/
noncomputable def polyStateOp {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (α : Fin n → ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ j : Fin n, (α j : ℂ) • ρ ^ (j.1 + 1)

theorem polyStateOp_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (α : Fin n → ℝ) (ρ : Matrix ι ι ℂ) :
    polyStateOp α ρ = ∑ j : Fin n, (α j : ℂ) • ρ ^ (j.1 + 1) := by
  rfl

/-- Bivariate polynomial function $f_n(\rho, \sigma) = \alpha_0 + \sum_{j=1}^n \alpha_j
\mathrm{Tr}((\rho\sigma)^j)$ used for quantum state fidelity estimation (`main.tex:710-721`,
Fig. S4). -/
noncomputable def polyBivariateFn {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (α₀ : ℝ) (α : Fin n → ℝ) (ρ σ : Matrix ι ι ℂ) : ℝ :=
  α₀ + ∑ j : Fin n, α j * ((ρ * σ) ^ (j.1 + 1)).trace.re

theorem polyBivariateFn_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (α₀ : ℝ) (α : Fin n → ℝ) (ρ σ : Matrix ι ι ℂ) :
    polyBivariateFn α₀ α ρ σ = α₀ + ∑ j : Fin n, α j * ((ρ * σ) ^ (j.1 + 1)).trace.re := by
  rfl

/-- Rotation angle $\theta_j = \mathrm{sign}(\alpha_j)\pi/2$ in Theorem 1 (`main.tex:560`). -/
noncomputable def qsfAngle (x : ℝ) : ℝ :=
  if x < 0 then -(Real.pi / 2) else if 0 < x then Real.pi / 2 else 0

theorem cos_sq_qsfAngle_div_two {x : ℝ} (hx : x ≠ 0) :
    Real.cos (qsfAngle x / 2) ^ 2 = 1 / 2 := by
  unfold qsfAngle
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [ite_eq_left hlt]
    have harg : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
    rw [harg, Real.cos_neg, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]
    have harg : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

theorem abs_mul_sin_qsfAngle (x : ℝ) : |x| * Real.sin (qsfAngle x) = x := by
  unfold qsfAngle
  split_ifs with hlt hgt
  · rw [Real.sin_neg, Real.sin_pi_div_two, abs_of_neg hlt]
    ring
  · rw [Real.sin_pi_div_two, abs_of_pos hgt, mul_one]
  · have hx : x = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    simp [hx]

/-- LCU target state vector $\ket{\phi} = \sum_{j=1}^n \sqrt{|\alpha_j|/\gamma} \ket{j-1}$ on
`Fin n` (`main.tex:547`, `849`). -/
noncomputable def qsfStatePrepVec {n : ℕ} (α : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ ((Real.sqrt (|α j| / coeffL1Norm α) : ℝ) : ℂ)

theorem norm_qsfStatePrepVec {n : ℕ} {α : Fin n → ℝ} (hγ : 0 < coeffL1Norm α) :
    ‖qsfStatePrepVec α‖ = 1 := by
  have hsq : ‖qsfStatePrepVec α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin n, ‖(qsfStatePrepVec α).ofLp j‖ ^ 2 = |α j| / coeffL1Norm α := by
      intro j
      change ‖((Real.sqrt (|α j| / coeffL1Norm α) : ℝ) : ℂ)‖ ^ 2 = |α j| / coeffL1Norm α
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (abs_nonneg _) hγ.le)]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hγ.ne'
  nlinarith [norm_nonneg (qsfStatePrepVec α)]

/-- Explicit Householder unitary sending $\ket{0}$ to any real-entry unit vector `v` on `Fin n`:
`H = 1 - 2 u uᴴ / ‖u‖²` where `u = e_0 - v` (or `1` when `v = e_0`). -/
noncomputable def householderFromZero {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let e0 : Fin n → ℝ := fun j ↦ if j = ⟨0, hn⟩ then 1 else 0
  let u : Fin n → ℝ := fun j ↦ e0 j - v j
  let nu : ℝ := ∑ j : Fin n, u j ^ 2
  if nu = 0 then 1
  else Matrix.of fun i j ↦
    (1 : Matrix (Fin n) (Fin n) ℂ) i j - (((2 / nu) * u i * u j : ℝ) : ℂ)

theorem householderFromZero_mem_unitaryGroup {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    householderFromZero hn v ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  unfold householderFromZero
  dsimp only
  split_ifs with hnu
  · exact one_mem _
  · set u : Fin n → ℝ := fun j ↦ (if j = ⟨0, hn⟩ then (1 : ℝ) else 0) - v j
    set nu : ℝ := ∑ j : Fin n, u j ^ 2
    have hnu_ne : nu ≠ 0 := hnu
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, star_sub,
      Complex.star_def, Complex.conj_ofReal]
    have hconj : ∀ k : Fin n,
        (starRingEnd ℂ) ((1 : Matrix (Fin n) (Fin n) ℂ) j k) =
          (1 : Matrix (Fin n) (Fin n) ℂ) k j := by
      intro k
      by_cases hjk : j = k
      · subst hjk
        rw [Matrix.one_apply_eq, map_one]
      · rw [Matrix.one_apply_ne hjk, Matrix.one_apply_ne (Ne.symm hjk), map_zero]
    have hterm : ∀ k : Fin n,
        ((1 : Matrix (Fin n) (Fin n) ℂ) i k - (((2 / nu) * u i * u k : ℝ) : ℂ)) *
          ((starRingEnd ℂ) ((1 : Matrix (Fin n) (Fin n) ℂ) j k) -
            (((2 / nu) * u j * u k : ℝ) : ℂ)) =
        (1 : Matrix (Fin n) (Fin n) ℂ) i k * (1 : Matrix (Fin n) (Fin n) ℂ) k j -
          (1 : Matrix (Fin n) (Fin n) ℂ) i k * (((2 / nu) * u j * u k : ℝ) : ℂ) -
          (((2 / nu) * u i * u k : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) k j +
          ((((4 / nu ^ 2) * u i * u j) * u k ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [hconj k]
      push_cast
      ring
    calc
      ∑ k : Fin n,
          ((1 : Matrix (Fin n) (Fin n) ℂ) i k - (((2 / nu) * u i * u k : ℝ) : ℂ)) *
            ((starRingEnd ℂ) ((1 : Matrix (Fin n) (Fin n) ℂ) j k) -
              (((2 / nu) * u j * u k : ℝ) : ℂ))
        = ∑ k : Fin n,
            ((1 : Matrix (Fin n) (Fin n) ℂ) i k * (1 : Matrix (Fin n) (Fin n) ℂ) k j -
              (1 : Matrix (Fin n) (Fin n) ℂ) i k * (((2 / nu) * u j * u k : ℝ) : ℂ) -
              (((2 / nu) * u i * u k : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) k j +
              ((((4 / nu ^ 2) * u i * u j) * u k ^ 2 : ℝ) : ℂ)) :=
          Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          have hs1 : ∑ k : Fin n,
              (1 : Matrix (Fin n) (Fin n) ℂ) i k * (1 : Matrix (Fin n) (Fin n) ℂ) k j =
              (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
            simpa only [Matrix.mul_one] using
              (Matrix.mul_apply (M := (1 : Matrix (Fin n) (Fin n) ℂ))
                (N := (1 : Matrix (Fin n) (Fin n) ℂ)) (i := i) (k := j)).symm
          have hs2 : ∑ k : Fin n,
              (1 : Matrix (Fin n) (Fin n) ℂ) i k * (((2 / nu) * u j * u k : ℝ) : ℂ) =
              (((2 / nu) * u j * u i : ℝ) : ℂ) := by
            simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]
          have hs3 : ∑ k : Fin n,
              (((2 / nu) * u i * u k : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) k j =
              (((2 / nu) * u i * u j : ℝ) : ℂ) := by
            simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
          have hs4 : ∑ k : Fin n, ((((4 / nu ^ 2) * u i * u j) * u k ^ 2 : ℝ) : ℂ) =
              (((4 / nu) * u i * u j : ℝ) : ℂ) := by
            rw [← Complex.ofReal_sum, ← Finset.mul_sum]
            congr 1
            change (4 / nu ^ 2) * u i * u j * nu = (4 / nu) * u i * u j
            field_simp [hnu_ne]
          rw [hs1, hs2, hs3, hs4]
          push_cast
          ring

theorem householderFromZero_col_zero {n : ℕ} (hn : 0 < n) {v : Fin n → ℝ}
    (hv : ∑ j : Fin n, v j ^ 2 = 1) (i : Fin n) :
    householderFromZero hn v i ⟨0, hn⟩ = (v i : ℂ) := by
  unfold householderFromZero
  dsimp only
  set e0 : Fin n → ℝ := fun j ↦ if j = ⟨0, hn⟩ then 1 else 0
  set u : Fin n → ℝ := fun j ↦ e0 j - v j
  set nu : ℝ := ∑ j : Fin n, u j ^ 2
  split_ifs with hnu
  · have hu_zero : ∀ j : Fin n, u j = 0 := by
      intro j
      have hle : u j ^ 2 ≤ nu :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k)) (Finset.mem_univ j)
      have hsq0 : u j ^ 2 = 0 := le_antisymm (hnu ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hvi : v i = e0 i := by linarith [hu_zero i]
    rw [hvi]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp [e0]
    · simp [e0, hi, Matrix.one_apply_ne hi]
  · have hnu_eq : nu = 2 * (1 - v ⟨0, hn⟩) := by
      have hexp : ∀ j : Fin n, u j ^ 2 = e0 j ^ 2 - 2 * e0 j * v j + v j ^ 2 := fun j ↦ by
        simp only [u]; ring
      simp_rw [nu, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hv]
      have h1 : ∑ j : Fin n, e0 j ^ 2 = 1 := by simp [e0]
      have h2 : ∑ j : Fin n, 2 * e0 j * v j = 2 * v ⟨0, hn⟩ := by simp [e0]
      rw [h1, h2]
      ring
    have h1v_ne : 1 - v ⟨0, hn⟩ ≠ 0 := by
      intro h0
      exact hnu (by rw [hnu_eq, h0, mul_zero])
    simp only [Matrix.of_apply]
    have h1c : (1 : Matrix (Fin n) (Fin n) ℂ) i ⟨0, hn⟩ = (e0 i : ℂ) := by
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp [e0]
      · simp [e0, hi, Matrix.one_apply_ne hi]
    rw [h1c, ← Complex.ofReal_sub]
    congr 1
    change e0 i - (2 / nu) * u i * u ⟨0, hn⟩ = v i
    have hu0 : u ⟨0, hn⟩ = 1 - v ⟨0, hn⟩ := by simp [u, e0]
    rw [hnu_eq, hu0]
    have hfrac : 2 / (2 * (1 - v ⟨0, hn⟩)) * u i * (1 - v ⟨0, hn⟩) = u i := by
      field_simp [h1v_ne]
    rw [hfrac]
    simp only [u]
    ring

/-- Explicit state-preparation unitary $V$ on `Fin n` satisfying
$V \ket{0} = \sum_{j=0}^{n-1} \sqrt{|\alpha_j|/\gamma} \ket{j}$ whenever $\gamma > 0$
(`main.tex:547`). -/
noncomputable def qsfStatePrepUnitary {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  householderFromZero hn fun j ↦ Real.sqrt (|α j| / coeffL1Norm α)

theorem qsfStatePrepUnitary_eq_householder {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) :
    qsfStatePrepUnitary hn α =
      householderFromZero hn fun j ↦ Real.sqrt (|α j| / coeffL1Norm α) := by
  rfl

/-- Full QSF quantum circuit unitary $U = (\bigoplus_{j=0}^{n-1} U_j)(V_A \otimes I_{A'B})$
acting on `Fin n × (Bool × (Fin n → ι))` (`main.tex:548`, with systems ordered `(A, A', B)`
as noted at `main.tex:550`). -/
noncomputable def qsfCircuitUnitary {n : ℕ} (hn : 0 < n) (α θ : Fin n → ℝ)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (Fin n × (Bool × (Fin n → ι))) (Fin n × (Bool × (Fin n → ι))) ℂ :=
  qsfBlockDiagUnitary (fun j : Fin n ↦ qsfBranchUnitary n (j.1 + 1) (θ j) ι) *
    (qsfStatePrepUnitary hn α ⊗ₖ (1 : Matrix (Bool × (Fin n → ι)) (Bool × (Fin n → ι)) ℂ))

theorem qsfCircuitUnitary_eq_mul {n : ℕ} (hn : 0 < n) (α θ : Fin n → ℝ)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    qsfCircuitUnitary hn α θ ι =
      qsfBlockDiagUnitary (fun j : Fin n ↦ qsfBranchUnitary n (j.1 + 1) (θ j) ι) *
        (qsfStatePrepUnitary hn α ⊗ₖ
          (1 : Matrix (Bool × (Fin n → ι)) (Bool × (Fin n → ι)) ℂ)) := by
  rfl

/-- Rescaled empirical mean estimator $\hat{f} = s \cdot \frac{1}{M}\sum_{t=1}^M \xi_t$ from
`M` independent Pauli-$X$ measurement outcomes (`main.tex:608`, `840`). -/
noncomputable def qsfSampleMean {M : ℕ} (s : ℝ) (ω : Fin M → Bool) : ℝ :=
  s * ((∑ t : Fin M, outcomeSign (ω t)) / M)

theorem qsfSampleMean_eq_mul {M : ℕ} (s : ℝ) (ω : Fin M → Bool) :
    qsfSampleMean s ω = s * ((∑ t : Fin M, outcomeSign (ω t)) / M) := by
  rfl

/-- Squared Uhlmann quantum state fidelity $F(\rho, \sigma) = (\mathrm{Tr}\sqrt{\sqrt{\rho}\sigma
\sqrt{\rho}})^2 = (\mathrm{rootFidelity}(\rho, \sigma))^2$ (`main.tex:706`). -/
noncomputable def quantumFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Cslib.Quantum.rootFidelity ρ σ ^ 2

theorem quantumFidelity_eq_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) :
    quantumFidelity ρ σ = Cslib.Quantum.rootFidelity ρ σ ^ 2 := by
  rfl

/-- Positive semidefinite matrix `A` whose nonzero eigenvalues are all at least `κ > 0`. -/
def HasMinNonzeroEigenvalueGE {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (κ : ℝ) : Prop :=
  ∃ hA : A.PosSemidef, 0 < κ ∧
    ∀ i : ι, hA.isHermitian.eigenvalues i = 0 ∨ κ ≤ hA.isHermitian.eigenvalues i

/-- Positive semidefinite matrix `A` whose exact minimal nonzero eigenvalue is `κ > 0`. -/
def HasMinNonzeroEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (κ : ℝ) : Prop :=
  ∃ hA : A.PosSemidef, 0 < κ ∧
    (∀ i : ι, hA.isHermitian.eigenvalues i = 0 ∨ κ ≤ hA.isHermitian.eigenvalues i) ∧
    (∃ i : ι, hA.isHermitian.eigenvalues i = κ)

theorem hasMinNonzeroEigenvalueGE_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {κ : ℝ} :
    HasMinNonzeroEigenvalueGE A κ ↔
      ∃ hA : A.PosSemidef, 0 < κ ∧
        ∀ i : ι, hA.isHermitian.eigenvalues i = 0 ∨ κ ≤ hA.isHermitian.eigenvalues i := by
  rfl

theorem hasMinNonzeroEigenvalue_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {κ : ℝ} :
    HasMinNonzeroEigenvalue A κ ↔
      ∃ hA : A.PosSemidef, 0 < κ ∧
        (∀ i : ι, hA.isHermitian.eigenvalues i = 0 ∨ κ ≤ hA.isHermitian.eigenvalues i) ∧
        (∃ i : ι, hA.isHermitian.eigenvalues i = κ) := by
  rfl

theorem HasMinNonzeroEigenvalue.toGE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {κ : ℝ} (h : HasMinNonzeroEigenvalue A κ) :
    HasMinNonzeroEigenvalueGE A κ := by
  rcases h with ⟨hA, hκ, hge, _⟩
  exact ⟨hA, hκ, hge⟩

end PolynomialAndSpectral

end Papers.arxiv_2412_01696
