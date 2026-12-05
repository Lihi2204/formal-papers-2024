module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Bin Xu, Zhu-Jun Zheng, Zheng Zheng,
   "Quantum Krylov-Subspace Method Based Linear Solver", arXiv:2405.06359,
   https://arxiv.org/abs/2405.06359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2405_06359.LCUReconstruction

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Papers.arxiv_2405_06359.KrylovMethod

/-!
# Benchmark Sparse Ising Hamiltonian and Joint Non-Vacuity Witnesses for `arXiv:2405.06359`

This module formalizes the $n$-qubit sparse benchmark Hamiltonian and initial state from
Section 4 (`\label{Numercial}`, Eqs. (20)–(21), `main.tex:287-297`) of Rui-Bin Xu, Zhu-Jun
Zheng, and Zheng Zheng, *Quantum Krylov-Subspace Method Based Linear Solver* (`arXiv:2405.06359`),
and uses it to construct unconditional, non-degenerate joint-hypothesis witnesses for the
full QLSP/QKLS framework (including the 10-qubit $2^{10} \times 2^{10}$ benchmark dimension
discussed in the abstract and Section 4).

## Main definitions

* `Papers.arxiv_2405_06359.pauliXOn`, `Papers.arxiv_2405_06359.pauliZOn`, and
  `Papers.arxiv_2405_06359.pauliZZOn`: single-qubit Pauli $X_j$, $Z_j$ and nearest-neighbor
  $Z_j Z_{j+1}$ operators on `Qubits n` built from `Cslib.Quantum.pauliX` and `pauliZ`.
* `Papers.arxiv_2405_06359.benchmarkHamiltonian`: the sparse transverse-field Ising matrix
  $\mathcal{H} = \frac{1}{\zeta}(\sum_{j=1}^n X_j + J \sum_{j=1}^{n-1} Z_j Z_{j+1} + \eta I)$
  (Eq. (20), `main.tex:290-292`).
* `Papers.arxiv_2405_06359.hadamardAllCircuit` and
  `Papers.arxiv_2405_06359.hadamardAllState`: the $n$-qubit Hadamard state-preparation circuit
  and output state $\ket{\bm{b}} = H^{\otimes n}\ket{\bm{0}}$ (`main.tex:294`).

## Main results

* `Papers.arxiv_2405_06359.benchmarkHamiltonian_isHermitian`: $\mathcal{H}$ is Hermitian.
* `Papers.arxiv_2405_06359.benchmarkHamiltonian_isDSparse`: $\mathcal{H}$ is $(n+1)$-sparse.
* `Papers.arxiv_2405_06359.benchmarkHamiltonian_l2OpNorm_le`: operator norm bound
  $\|\mathcal{H}\| \le (n + |J|(n-1) + |\eta|) / \zeta$.
* `Papers.arxiv_2405_06359.benchmarkHamiltonian_hasQLSPEigenvalues`: exact QLSP spectral
  inclusion $\lambda_i \in [1/\kappa, 1]$ with $\kappa = (\eta + R)/(\eta - R)$ whenever
  $\eta > R = n + |J|(n-1)$ and $\zeta = \eta + R$.
* `Papers.arxiv_2405_06359.hadamardAllState_apply`,
  `Papers.arxiv_2405_06359.norm_hadamardAllState`, and
  `Papers.arxiv_2405_06359.hadamardAllState_not_eigenvector`: $\ket{\bm{b}} = H^{\otimes n}
  \ket{\bm{0}}$ is a unit uniform superposition that is not an eigenvector of $\mathcal{H}$ for
  any $n \ge 2$, $J \neq 0$, $\zeta \neq 0$ (`main.tex:297`).
* `Papers.arxiv_2405_06359.qlsp_joint_nonvacuity_witness`: unconditional joint non-vacuity
  witness instantiating all standing QLSP, Krylov, and LCU hypotheses simultaneously on the
  $n$-qubit benchmark model for every $n \ge 2$ (including $n = 10$).
-/

public section

namespace Papers.arxiv_2405_06359

open scoped Matrix
open Cslib.Quantum

section PauliOperators

/-- Single-qubit Pauli `X_j` acting on qubit `j` of an `n`-qubit register (`main.tex:291,296`). -/
noncomputable def pauliXOn (n : ℕ) (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ if ∀ k, k ≠ j → y k = x k then pauliX (y j) (x j) else 0

/-- Single-qubit Pauli `Z_j` acting on qubit `j` of an `n`-qubit register (`main.tex:291,296`). -/
noncomputable def pauliZOn (n : ℕ) (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ if ∀ k, k ≠ j → y k = x k then pauliZ (y j) (x j) else 0

/-- Nearest-neighbor Ising interaction `Z_j Z_{j+1}` on an `n`-qubit register
(`main.tex:291`). -/
noncomputable def pauliZZOn (n : ℕ) (j : Fin (n - 1)) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZOn n ⟨j.1, by omega⟩ * pauliZOn n ⟨j.1 + 1, by omega⟩

/-- Entrywise characterization of `pauliXOn n j`: `1` iff `y` flips only bit `j` of `x`. -/
theorem pauliXOn_apply (n : ℕ) (j : Fin n) (y x : Fin n → Bool) :
    pauliXOn n j y x = if y = Function.update x j (!x j) then 1 else 0 := by
  simp only [pauliXOn, Matrix.of_apply, pauliX_apply]
  by_cases h : y = Function.update x j (!x j)
  · subst h
    have hneq : ∀ k, k ≠ j → Function.update x j (!x j) k = x k := fun k hk ↦
      Function.update_of_ne hk _ _
    simp only [eq_true hneq, ↓reduceIte, Function.update_self]
  · simp only [h, ↓reduceIte]
    split_ifs with hoff hj
    · exfalso
      apply h
      ext k
      by_cases hkj : k = j
      · subst hkj; simpa using hj
      · rw [Function.update_of_ne hkj]; exact hoff k hkj
    · rfl
    · rfl

/-- `pauliZOn n j` is the diagonal matrix with `(-1)^{x_j}` on the diagonal. -/
theorem pauliZOn_eq_diagonal (n : ℕ) (j : Fin n) :
    pauliZOn n j = Matrix.diagonal fun x : Fin n → Bool ↦ if x j then (-1 : ℂ) else 1 := by
  ext y x
  simp only [pauliZOn, Matrix.of_apply, pauliZ_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    by_cases hoff : ∀ k, k ≠ j → y k = x k
    · simp only [eq_true hoff, ↓reduceIte]
      have hj : y j ≠ x j := by
        intro heq
        apply h
        ext k
        by_cases hkj : k = j
        · subst hkj; exact heq
        · exact hoff k hkj
      simp [hj]
    · simp only [eq_false hoff, ↓reduceIte]

/-- `pauliZZOn n j` is diagonal with entry `+1` if bits `j` and `j+1` agree and `-1` otherwise. -/
theorem pauliZZOn_eq_diagonal (n : ℕ) (j : Fin (n - 1)) :
    pauliZZOn n j =
      Matrix.diagonal fun x : Fin n → Bool ↦
        (if x ⟨j.1, by omega⟩ then (-1 : ℂ) else 1) *
          (if x ⟨j.1 + 1, by omega⟩ then (-1 : ℂ) else 1) := by
  unfold pauliZZOn
  rw [pauliZOn_eq_diagonal, pauliZOn_eq_diagonal, Matrix.diagonal_mul_diagonal]

/-- `pauliXOn n j` is Hermitian. -/
theorem pauliXOn_isHermitian (n : ℕ) (j : Fin n) : (pauliXOn n j).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliXOn_apply]
  have hsymm : (x = Function.update y j (!y j)) ↔ (y = Function.update x j (!x j)) := by
    constructor <;> intro h <;> subst h <;> ext k <;> by_cases hkj : k = j <;> simp [hkj]
  by_cases h : y = Function.update x j (!x j)
  · simp only [eq_true h, eq_true (hsymm.mpr h), ↓reduceIte, star_one]
  · have h' : ¬ x = Function.update y j (!y j) := fun hc ↦ h (hsymm.mp hc)
    simp only [eq_false h, eq_false h', ↓reduceIte, star_zero]

/-- `pauliXOn n j` is involutive: `X_j^2 = I`. -/
theorem pauliXOn_mul_self (n : ℕ) (j : Fin n) : pauliXOn n j * pauliXOn n j = 1 := by
  ext y x
  simp only [Matrix.mul_apply, pauliXOn_apply, Matrix.one_apply]
  have hsum :
      ∑ z : Fin n → Bool,
          (if y = Function.update z j (!z j) then (1 : ℂ) else 0) *
            (if z = Function.update x j (!x j) then 1 else 0) =
        if y = Function.update (Function.update x j (!x j)) j (!(Function.update x j (!x j) j))
        then 1 else 0 := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  have hinv : Function.update (Function.update x j (!x j)) j (!(Function.update x j (!x j) j)) =
    x := by
    ext k
    by_cases hkj : k = j <;> simp [hkj]
  rw [hinv]

/-- `pauliXOn n j` is unitary, hence has operator norm at most `1`. -/
theorem norm_toEuclideanCLM_pauliXOn_le_one (n : ℕ) (j : Fin n) :
    ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (pauliXOn n j)‖ ≤ 1 := by
  have hU : pauliXOn n j ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    (pauliXOn_isHermitian n j).mem_unitaryGroup_of_mul_self (pauliXOn_mul_self n j)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU v]

/-- `pauliZZOn n j` is Hermitian. -/
theorem pauliZZOn_isHermitian (n : ℕ) (j : Fin (n - 1)) : (pauliZZOn n j).IsHermitian := by
  rw [pauliZZOn_eq_diagonal, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  ext x
  cases h1 : x ⟨j.1, by omega⟩ <;> cases h2 : x ⟨j.1 + 1, by omega⟩ <;> simp [h1, h2]

/-- `pauliZZOn n j` is involutive: `(Z_j Z_{j+1})^2 = I`. -/
theorem pauliZZOn_mul_self (n : ℕ) (j : Fin (n - 1)) : pauliZZOn n j * pauliZZOn n j = 1 := by
  rw [pauliZZOn_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext x
  cases x ⟨j.1, by omega⟩ <;> cases x ⟨j.1 + 1, by omega⟩ <;> simp

/-- `pauliZZOn n j` is unitary, hence has operator norm at most `1`. -/
theorem norm_toEuclideanCLM_pauliZZOn_le_one (n : ℕ) (j : Fin (n - 1)) :
    ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (pauliZZOn n j)‖ ≤ 1 := by
  have hU : pauliZZOn n j ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    (pauliZZOn_isHermitian n j).mem_unitaryGroup_of_mul_self (pauliZZOn_mul_self n j)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU v]

end PauliOperators

section BenchmarkHamiltonian

/-- Sparse `n`-qubit transverse-field Ising benchmark Hamiltonian from Eq. (20)
(`main.tex:290-292`):
`H = (1 / ζ) (∑_{j=0}^{n-1} X_j + J ∑_{j=0}^{n-2} Z_j Z_{j+1} + η I)`. -/
noncomputable def benchmarkHamiltonian (n : ℕ) (J η ζ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((ζ⁻¹ : ℝ) : ℂ) •
    ((∑ j : Fin n, pauliXOn n j) +
      (J : ℂ) • (∑ j : Fin (n - 1), pauliZZOn n j) +
      (η : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))

/-- Matrix-vector action of `benchmarkHamiltonian n J η ζ` on any amplitude vector `v`. -/
theorem benchmarkHamiltonian_mulVec (n : ℕ) (J η ζ : ℝ) (v : (Fin n → Bool) → ℂ)
    (x : Fin n → Bool) :
    (benchmarkHamiltonian n J η ζ *ᵥ v) x =
      ((ζ⁻¹ : ℝ) : ℂ) *
        ((∑ j : Fin n, (pauliXOn n j *ᵥ v) x) +
          (J : ℂ) * (∑ j : Fin (n - 1), (pauliZZOn n j *ᵥ v) x) +
          (η : ℂ) * v x) := by
  unfold benchmarkHamiltonian
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]

/-- The benchmark Hamiltonian is Hermitian for all real parameters `J, η, ζ`. -/
theorem benchmarkHamiltonian_isHermitian (n : ℕ) (J η ζ : ℝ) :
    (benchmarkHamiltonian n J η ζ).IsHermitian := by
  unfold benchmarkHamiltonian
  have hX : (∑ j : Fin n, pauliXOn n j).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (pauliXOn_isHermitian n j).eq
  have hZZ : (∑ j : Fin (n - 1), pauliZZOn n j).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (pauliZZOn_isHermitian n j).eq
  have hJZZ : ((J : ℂ) • ∑ j : Fin (n - 1), pauliZZOn n j).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hZZ.eq]
  have hη : ((η : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  have hsum : ((∑ j : Fin n, pauliXOn n j) +
      (J : ℂ) • (∑ j : Fin (n - 1), pauliZZOn n j) +
      (η : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).IsHermitian :=
    (hX.add hJZZ).add hη
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hsum.eq]

/-- Sparsity of the benchmark Hamiltonian (`main.tex:289-292`): `benchmarkHamiltonian n J η ζ`
is `(n + 1)`-sparse (each row and column has at most `1` diagonal and `n` single-bit-flip
nonzero entries). -/
theorem benchmarkHamiltonian_isDSparse (n : ℕ) (J η ζ : ℝ) :
    IsDSparse (n + 1) (benchmarkHamiltonian n J η ζ) := by
  have hrow : ∀ y : Fin n → Bool,
      ∃ S : Finset (Fin n → Bool),
        S.card ≤ n + 1 ∧ ∀ x, benchmarkHamiltonian n J η ζ y x ≠ 0 → x ∈ S := by
    intro y
    let S : Finset (Fin n → Bool) :=
      insert y (Finset.univ.image fun j : Fin n ↦ Function.update y j (!y j))
    refine ⟨S, ?_, ?_⟩
    · calc
        S.card ≤ (Finset.univ.image fun j : Fin n ↦ Function.update y j (!y j)).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin n)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
        _ = n + 1 := by simp
    · intro x hx
      by_contra hnot
      apply hx
      have hxy : y ≠ x := fun h ↦ hnot (by subst h; exact Finset.mem_insert_self y _)
      have hflip : ∀ j : Fin n, y ≠ Function.update x j (!x j) := by
        intro j h
        apply hnot
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
        subst h
        ext k
        by_cases hkj : k = j <;> simp [hkj]
      unfold benchmarkHamiltonian
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul,
        Matrix.one_apply, hxy, ↓reduceIte, mul_zero, add_zero]
      have hX0 : ∑ j : Fin n, pauliXOn n j y x = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [pauliXOn_apply, hflip j, ↓reduceIte]
      have hZZ0 : ∑ j : Fin (n - 1), pauliZZOn n j y x = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [pauliZZOn_eq_diagonal, Matrix.diagonal_apply_ne _ hxy]
      rw [hX0, hZZ0]
      ring
  rw [isDSparse_iff]
  refine ⟨hrow, fun x ↦ ?_⟩
  obtain ⟨S, hScard, hS⟩ := hrow x
  refine ⟨S, hScard, fun y hy ↦ hS y ?_⟩
  have hherm := congr_fun (congr_fun (benchmarkHamiltonian_isHermitian n J η ζ).eq x) y
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hherm
  intro h0
  rw [h0] at hherm
  exact hy ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp hherm)

/-- Operator norm bound for the non-scalar part `∑ X_j + J ∑ Z_j Z_{j+1}`. -/
private lemma norm_toEuclideanCLM_isingPerturb_le (n : ℕ) (J : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
        ((∑ j : Fin n, pauliXOn n j) + (J : ℂ) • (∑ j : Fin (n - 1), pauliZZOn n j))‖ ≤
      (n : ℝ) + |J| * ((n - 1 : ℕ) : ℝ) := by
  rw [map_add, map_smul]
  have h1 : ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (∑ j : Fin n, pauliXOn n j)‖ ≤
      (n : ℝ) := by
    rw [map_sum]
    calc
      ‖∑ j : Fin n, Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (pauliXOn n j)‖
        ≤ ∑ j : Fin n, ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (pauliXOn n j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ norm_toEuclideanCLM_pauliXOn_le_one n j
      _ = (n : ℝ) := by simp
  have h2 : ‖(J : ℂ) • Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
        (∑ j : Fin (n - 1), pauliZZOn n j)‖ ≤ |J| * ((n - 1 : ℕ) : ℝ) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, map_sum]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg J)
    calc
      ‖∑ j : Fin (n - 1), Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (pauliZZOn n j)‖
        ≤ ∑ j : Fin (n - 1),
            ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (pauliZZOn n j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin (n - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ norm_toEuclideanCLM_pauliZZOn_le_one n j
      _ = ((n - 1 : ℕ) : ℝ) := by simp
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Spectral norm upper bound on `benchmarkHamiltonian n J η ζ` for `ζ > 0`. -/
theorem benchmarkHamiltonian_l2OpNorm_le (n : ℕ) (J η : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (benchmarkHamiltonian n J η ζ)‖ ≤
      ((n : ℝ) + |J| * ((n - 1 : ℕ) : ℝ) + |η|) / ζ := by
  unfold benchmarkHamiltonian
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hζ),
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hζ.le
  rw [map_add, map_smul, map_one]
  have h1 := norm_toEuclideanCLM_isingPerturb_le n J
  have h2 : ‖(η : ℂ) • (1 : Qubits n →L[ℂ] Qubits n)‖ ≤ |η| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hone : ‖(1 : Qubits n →L[ℂ] Qubits n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [abs_nonneg η]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- QLSP spectral inclusion for `benchmarkHamiltonian n J η ζ` (`main.tex:290-297`):
whenever `η > R := n + |J| * (n - 1)` and `ζ = η + R`, every eigenvalue lies in
`[1/κ, 1]` with `κ = (η + R) / (η - R) ≥ 1`. -/
theorem benchmarkHamiltonian_hasQLSPEigenvalues (n : ℕ) (J η : ℝ)
    (hη : (n : ℝ) + |J| * ((n - 1 : ℕ) : ℝ) < η) :
    let R : ℝ := (n : ℝ) + |J| * ((n - 1 : ℕ) : ℝ)
    let ζ : ℝ := η + R
    HasQLSPEigenvalues (benchmarkHamiltonian_isHermitian n J η ζ) ((η + R) / (η - R)) := by
  intro R ζ
  have hR_nonneg : 0 ≤ R := by positivity
  have hsub_pos : 0 < η - R := by linarith
  have hζ_pos : 0 < ζ := by linarith
  have hκ_ge1 : 1 ≤ (η + R) / (η - R) := (one_le_div hsub_pos).mpr (by linarith)
  rw [hasQLSPEigenvalues_iff]
  refine ⟨hκ_ge1, fun i ↦ ?_⟩
  set hH := benchmarkHamiltonian_isHermitian n J η ζ
  set v : Qubits n := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  let A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    (∑ j : Fin n, pauliXOn n j) + (J : ℂ) • (∑ j : Fin (n - 1), pauliZZOn n j)
  have hHv : Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (benchmarkHamiltonian n J η ζ) v =
      (hH.eigenvalues i : ℂ) • v := toEuclideanCLM_eigenvectorBasis hH i
  have hinner_H :
      inner ℂ v (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (benchmarkHamiltonian n J η ζ) v) = (hH.eigenvalues i : ℂ) := by
    rw [hHv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  have hinner_split :
      inner ℂ v (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (benchmarkHamiltonian n J η ζ) v) =
        ((ζ⁻¹ : ℝ) : ℂ) *
          (inner ℂ v (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A v) + (η : ℂ)) := by
    have hdef : benchmarkHamiltonian n J η ζ =
        ((ζ⁻¹ : ℝ) : ℂ) • (A + (η : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := rfl
    rw [hdef, map_smul, map_add, map_smul, map_one, smul_apply, add_apply, smul_apply,
      one_apply_eq_self, inner_smul_right, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  have hre : hH.eigenvalues i =
      ζ⁻¹ * ((inner ℂ v (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A v)).re + η) := by
    have heq := hinner_H.symm.trans hinner_split
    have hre' := congr_arg Complex.re heq
    simpa [Complex.mul_re] using hre'
  have hA_bound : |(inner ℂ v (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 :=
    ℂ) A v)).re| ≤ R := by
    calc
      |(inner ℂ v (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A v)).re|
        ≤ ‖inner ℂ v (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A v)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A v‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A‖ * ‖v‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ v
      _ = ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A‖ := by rw [hv_norm]; ring
      _ ≤ R := norm_toEuclideanCLM_isingPerturb_le n J
  have habs_le := abs_le.mp hA_bound
  have hlo : (η - R) / ζ ≤ hH.eigenvalues i := by
    rw [hre, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hζ_pos.le)
  have hhi : hH.eigenvalues i ≤ 1 := by
    rw [hre]
    have h1 : ζ⁻¹ * ((inner ℂ v (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A v)).re + η) ≤
        ζ⁻¹ * (R + η) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hζ_pos.le)
    have h2 : ζ⁻¹ * (R + η) = 1 := by
      rw [add_comm R η]
      exact inv_mul_cancel₀ hζ_pos.ne'
    linarith
  have hpos : 0 ≤ hH.eigenvalues i := le_trans (by positivity) hlo
  rw [abs_of_nonneg hpos]
  have hinv_eq : 1 / ((η + R) / (η - R)) = (η - R) / ζ := by
    simp only [ζ]
    rw [one_div_div]
  rw [hinv_eq]
  exact ⟨hlo, hhi⟩

end BenchmarkHamiltonian

section HadamardInitialState

/-- Single-qubit Hadamard gate placed on wire `j` of an `n`-qubit register. -/
noncomputable def hadamardOn (n : ℕ) (j : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩⟩

/-- Quantum circuit applying Hadamard gates `H^{⊗ n}` to all `n` qubits (`main.tex:294,297`). -/
noncomputable def hadamardAllCircuit (n : ℕ) : Circuit n :=
  (List.finRange n).map (hadamardOn n)

/-- Initial QLSP state `|b⟩ = H^{⊗ n} |0^n⟩` (`main.tex:294`). -/
noncomputable def hadamardAllState (n : ℕ) : Qubits n :=
  Circuit.run (hadamardAllCircuit n) (fun _ ↦ false)

/-- The benchmark initial state `|b⟩ = H^{⊗ n} |0^n⟩` is normalized: `‖|b⟩‖ = 1`. -/
theorem norm_hadamardAllState (n : ℕ) : ‖hadamardAllState n‖ = 1 :=
  Circuit.norm_run (hadamardAllCircuit n) (fun _ ↦ false)

private lemma hadamardOn_eval_apply (n : ℕ) (j : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((hadamardOn n j).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y j false) +
          (if y j then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y j true)) := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply, hadamardOn, Gate.hadamard_apply, Function.comp_apply]
  have hwire : ∀ i : Fin 1,
      (⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩ : Fin 1 ↪ Fin n) i = j := fun _ ↦ rfl
  simp only [hwire, exists_const]
  let xf : Fin n → Bool := Function.update y j false
  let xt : Fin n → Bool := Function.update y j true
  have hne : xf ≠ xt := by
    intro h
    have := congr_fun h j
    simp [xf, xt] at this
  have hsub :
      ∑ x : Fin n → Bool,
          (if ∀ k, j ≠ k → y k = x k then
              (if y j && x j then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
            else 0) * ψ.ofLp x =
        ∑ x ∈ ({xf, xt} : Finset (Fin n → Bool)),
          (if ∀ k, j ≠ k → y k = x k then
              (if y j && x j then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
            else 0) * ψ.ofLp x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    have hnot : ¬ ∀ k, j ≠ k → y k = x k := by
      intro hall
      apply hx
      rcases Bool.eq_false_or_eq_true (x j) with hxt | hxf
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [xt, hxt]
        · simp only [xt, Function.update_of_ne hkj]
          exact (hall k (Ne.symm hkj)).symm
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [xf, hxf]
        · simp only [xf, Function.update_of_ne hkj]
          exact (hall k (Ne.symm hkj)).symm
    simp only [eq_false hnot, ↓reduceIte, zero_mul]
  rw [hsub, Finset.sum_pair hne]
  have hcond_f : ∀ k, j ≠ k → y k = xf k := fun k hk ↦ by
    simp [xf, Function.update_of_ne (Ne.symm hk)]
  have hcond_t : ∀ k, j ≠ k → y k = xt k := fun k hk ↦ by
    simp [xt, Function.update_of_ne (Ne.symm hk)]
  simp only [eq_true hcond_f, eq_true hcond_t, ↓reduceIte, xf, xt, Function.update_self,
    Bool.and_false, Bool.and_true, Bool.false_eq_true]
  ring

private lemma eval_hadamard_list (n : ℕ) (L : List (Fin n)) (hL : L.Nodup) (y : Fin n → Bool) :
    (Circuit.run (L.map (hadamardOn n)) (fun _ ↦ false)).ofLp y =
      if ∀ k, k ∉ L → y k = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.length else 0 := by
  induction L using List.reverseRecOn generalizing y with
  | nil =>
    simp only [List.map_nil, Circuit.run, Circuit.eval_nil, ket_apply, List.not_mem_nil,
      not_false_eq_true, forall_const, List.length_nil, pow_zero]
    congr 1
    exact propext funext_iff
  | append_singleton L j ih =>
    have hL_nodup : L.Nodup := by
      have := hL
      rw [List.nodup_append] at this
      exact this.1
    have hj_not_mem : j ∉ L := by
      have := hL
      rw [List.nodup_append] at this
      intro hm
      exact this.2.2 j hm j (List.mem_singleton_self j) rfl
    rw [List.map_append, List.map_singleton, Circuit.run, Circuit.eval_append,
      Circuit.eval_cons, Circuit.eval_nil]
    change ((hadamardOn n j).eval (Circuit.run (L.map (hadamardOn n)) (fun _ ↦ false))).ofLp y = _
    rw [hadamardOn_eval_apply, ih hL_nodup, ih hL_nodup]
    have htrue_zero : ¬ ∀ k, k ∉ L → Function.update y j true k = false := by
      intro hall
      have := hall j hj_not_mem
      simp at this
    simp only [eq_false htrue_zero, ↓reduceIte, mul_zero, add_zero]
    have hiff : (∀ k, k ∉ L → Function.update y j false k = false) ↔
        (∀ k, k ∉ L ++ [j] → y k = false) := by
      constructor
      · intro h k hk
        simp only [List.mem_append, List.mem_singleton, not_or] at hk
        have := h k hk.1
        rwa [Function.update_of_ne hk.2] at this
      · intro h k hk
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj]
          exact h k (by simp [hk, hkj])
    by_cases hc : ∀ k, k ∉ L ++ [j] → y k = false
    · have hc' : ∀ k, k ∉ L → Function.update y j false k = false := hiff.mpr hc
      simp only [eq_true hc', eq_true hc, ↓reduceIte, List.length_append, List.length_singleton,
        pow_succ']
    · have hc' : ¬ ∀ k, k ∉ L → Function.update y j false k = false := fun h ↦ hc (hiff.mp h)
      simp only [eq_false hc', eq_false hc, ↓reduceIte, mul_zero]

/-- Uniform superposition amplitude of `|b⟩ = H^{⊗ n} |0^n⟩` (`main.tex:294`):
every computational basis amplitude equals `2^{-n/2}`. -/
theorem hadamardAllState_apply (n : ℕ) (y : Fin n → Bool) :
    (hadamardAllState n).ofLp y = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  unfold hadamardAllState hadamardAllCircuit
  rw [eval_hadamard_list n (List.finRange n) (List.nodup_finRange n) y]
  simp

/-- Non-triviality of `|b⟩ = H^{⊗ n} |0^n⟩` for the benchmark QLSP (`main.tex:297`):
whenever `n ≥ 2`, `J ≠ 0`, and `ζ ≠ 0`, `|b⟩` is NOT an eigenvector of
`benchmarkHamiltonian n J η ζ`. -/
theorem hadamardAllState_not_eigenvector {n : ℕ} (hn : 2 ≤ n) {J η ζ : ℝ}
    (hJ : J ≠ 0) (hζ : ζ ≠ 0) :
    ¬ ∃ lam : ℂ,
      Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (benchmarkHamiltonian n J η ζ)
        (hadamardAllState n) = lam • hadamardAllState n := by
  rintro ⟨lam, hlam⟩
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun k ↦ k.1 == 0
  have hval_eval : ∀ x : Fin n → Bool,
      (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (benchmarkHamiltonian n J η ζ)
          (hadamardAllState n)).ofLp x =
        ((ζ⁻¹ : ℝ) : ℂ) *
          ((n : ℂ) + (J : ℂ) *
              (∑ j : Fin (n - 1),
                (if x ⟨j.1, by omega⟩ then (-1 : ℂ) else 1) *
                  (if x ⟨j.1 + 1, by omega⟩ then (-1 : ℂ) else 1)) +
            (η : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
    intro x
    rw [Matrix.ofLp_toEuclideanCLM]
    unfold benchmarkHamiltonian
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, hadamardAllState_apply]
    have hX : ∑ j : Fin n, (pauliXOn n j *ᵥ (hadamardAllState n).ofLp) x =
        (n : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
      have hterm : ∀ j : Fin n,
          (pauliXOn n j *ᵥ (hadamardAllState n).ofLp) x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
        intro j
        simp only [Matrix.mulVec, dotProduct, pauliXOn_apply, hadamardAllState_apply]
        have hsymm : ∀ z : Fin n → Bool,
            (x = Function.update z j (!z j)) ↔ (z = Function.update x j (!x j)) := by
          intro z
          constructor <;> intro h <;> subst h <;> ext k <;> by_cases hkj : k = j <;> simp [hkj]
        simp_rw [hsymm]
        simp [Finset.sum_ite_eq']
      simp [hterm]
    have hZZ : ∑ j : Fin (n - 1), (pauliZZOn n j *ᵥ (hadamardAllState n).ofLp) x =
        (∑ j : Fin (n - 1),
          (if x ⟨j.1, by omega⟩ then (-1 : ℂ) else 1) *
            (if x ⟨j.1 + 1, by omega⟩ then (-1 : ℂ) else 1)) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pauliZZOn_eq_diagonal, Matrix.mulVec_diagonal, hadamardAllState_apply]
    rw [hX, hZZ]
    ring
  have h0 := congr_arg (fun v : Qubits n ↦ v.ofLp x₀) hlam
  have h1 := congr_arg (fun v : Qubits n ↦ v.ofLp x₁) hlam
  rw [hval_eval x₀, PiLp.smul_apply, hadamardAllState_apply, smul_eq_mul] at h0
  rw [hval_eval x₁, PiLp.smul_apply, hadamardAllState_apply, smul_eq_mul] at h1
  have hamp_ne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))))
  have hζ_ne : ((ζ⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hζ)
  have heq_sum :
      (∑ j : Fin (n - 1),
          (if x₀ ⟨j.1, by omega⟩ then (-1 : ℂ) else 1) *
            (if x₀ ⟨j.1 + 1, by omega⟩ then (-1 : ℂ) else 1)) =
        (∑ j : Fin (n - 1),
          (if x₁ ⟨j.1, by omega⟩ then (-1 : ℂ) else 1) *
            (if x₁ ⟨j.1 + 1, by omega⟩ then (-1 : ℂ) else 1)) := by
    have hdiff := h0.trans h1.symm
    have hc1 := mul_right_cancel₀ hamp_ne hdiff
    have hc2 := mul_left_cancel₀ hζ_ne hc1
    have hJ_ne : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ
    apply mul_left_cancel₀ hJ_ne
    linear_combination hc2
  have hs0 :
      (∑ j : Fin (n - 1),
          (if x₀ ⟨j.1, by omega⟩ then (-1 : ℂ) else 1) *
            (if x₀ ⟨j.1 + 1, by omega⟩ then (-1 : ℂ) else 1)) = ((n - 1 : ℕ) : ℂ) := by
    simp [x₀]
  have hs1 :
      (∑ j : Fin (n - 1),
          (if x₁ ⟨j.1, by omega⟩ then (-1 : ℂ) else 1) *
            (if x₁ ⟨j.1 + 1, by omega⟩ then (-1 : ℂ) else 1)) = ((n - 1 : ℕ) : ℂ) - 2 := by
    let j0 : Fin (n - 1) := ⟨0, by omega⟩
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin (n - 1) ↦
        (if x₁ ⟨j.1, by omega⟩ then (-1 : ℂ) else 1) *
          (if x₁ ⟨j.1 + 1, by omega⟩ then (-1 : ℂ) else 1)) (Finset.mem_univ j0)
    rw [← hsplit]
    have hj0 : (if x₁ ⟨j0.1, by omega⟩ then (-1 : ℂ) else 1) *
        (if x₁ ⟨j0.1 + 1, by omega⟩ then (-1 : ℂ) else 1) = -1 := by
      simp [x₁, j0]
    have hrest : ∑ j ∈ Finset.univ.erase j0,
        (if x₁ ⟨j.1, by omega⟩ then (-1 : ℂ) else 1) *
          (if x₁ ⟨j.1 + 1, by omega⟩ then (-1 : ℂ) else 1) = ((n - 1 - 1 : ℕ) : ℂ) := by
      have hterm : ∀ j ∈ Finset.univ.erase j0,
          (if x₁ ⟨j.1, by omega⟩ then (-1 : ℂ) else 1) *
            (if x₁ ⟨j.1 + 1, by omega⟩ then (-1 : ℂ) else 1) = 1 := by
        intro j hj
        have hne0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [x₁, hne0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hj0, hrest]
    have hnat : ((n - 1 - 1 : ℕ) : ℂ) = ((n - 1 : ℕ) : ℂ) - 1 := by
      have : (n - 1 - 1) + 1 = n - 1 := by omega
      have hcast : (((n - 1 - 1) + 1 : ℕ) : ℂ) = ((n - 1 : ℕ) : ℂ) := by rw [this]
      push_cast at hcast
      linear_combination hcast
    rw [hnat]
    ring
  rw [hs0, hs1] at heq_sum
  have : (0 : ℂ) = -2 := by linear_combination heq_sum
  norm_num at this

end HadamardInitialState

section JointNonVacuityWitness

/-- Unconditional, non-degenerate joint non-vacuity witness for the entire QLSP/QKLS framework:
for every qubit count `n ≥ 2` (in particular the 10-qubit $2^{10} \times 2^{10}$ benchmark
system of Section 4, `main.tex:44,289-297`) and Krylov order `M ≥ 1` with nonzero step `τ ≠ 0`,
the sparse Ising Hamiltonian `benchmarkHamiltonian` and Hadamard state `hadamardAllState n`
simultaneously inhabit every standing QLSP, Krylov-projection, and LCU hypothesis. -/
theorem qlsp_joint_nonvacuity_witness {n : ℕ} (hn : 2 ≤ n) (M : ℕ) (hM : 1 ≤ M)
    {τ : ℝ} (hτ : τ ≠ 0) :
    let J : ℝ := (1 : ℝ) / 10
    let R : ℝ := (n : ℝ) + |J| * ((n - 1 : ℕ) : ℝ)
    let η : ℝ := R + 1
    let ζ : ℝ := η + R
    let κ : ℝ := (η + R) / (η - R)
    let H := benchmarkHamiltonian n J η ζ
    let b := hadamardAllState n
    ∃ (hH : H.IsHermitian),
      IsDSparse (n + 1) H ∧
      HasQLSPEigenvalues hH κ ∧
      1 < κ ∧
      ‖b‖ = 1 ∧
      (¬ ∃ lam : ℂ, Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) H b = lam • b) ∧
      IsUnit H ∧
      1 ≤ ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) H⁻¹ b‖ ∧
      ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) H⁻¹ b‖ ≤ κ ∧
      IsUnit (vandermondeBridgeMatrix M τ) ∧
      (projectedMatrix H b τ M).IsHermitian ∧
      ∃ V : Matrix (Fin M) (Fin M) ℂ,
        V ∈ Matrix.unitaryGroup (Fin M) ℂ ∧
        Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) V (ket ⟨0, hM⟩) =
          lcuPrepState (fun _ : Fin M ↦ (1 : ℝ)) := by
  intro J R η ζ κ H b
  have hR_pos : 0 < R := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnonneg : 0 ≤ |J| * ((n - 1 : ℕ) : ℝ) := by positivity
    linarith
  have hη : R < η := by simp only [η]; linarith
  have hζ_ne : ζ ≠ 0 := by
    have : 0 < ζ := by simp only [ζ, η]; linarith
    exact this.ne'
  have hJ_ne : J ≠ 0 := by norm_num [J]
  have hH : H.IsHermitian := benchmarkHamiltonian_isHermitian n J η ζ
  have hspec : HasQLSPEigenvalues hH κ := benchmarkHamiltonian_hasQLSPEigenvalues n J η hη
  have hκ_gt1 : 1 < κ := by
    have hsub : η - R = 1 := by simp only [η]; ring
    simp only [κ, hsub, div_one, η]
    linarith
  have hb : ‖b‖ = 1 := norm_hadamardAllState n
  have hc_pos : 0 < ∑ _k : Fin M, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hM
  obtain ⟨V, hV_unit, hV_prep⟩ :=
    exists_lcuStatePrep_unitary (⟨0, hM⟩ : Fin M) (c :=
      fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hc_pos
  exact ⟨hH, benchmarkHamiltonian_isDSparse n J η ζ, hspec, hκ_gt1, hb,
    hadamardAllState_not_eigenvector hn hJ_ne hζ_ne,
    isUnit_of_hasQLSPEigenvalues hspec,
    one_le_norm_inv_mul_of_hasQLSPEigenvalues hspec hb,
    norm_inv_mul_le_kappa_of_hasQLSPEigenvalues hspec hb,
    isUnit_vandermondeBridgeMatrix_of_ne_zero M hτ,
    projectedMatrix_isHermitian hH b τ M,
    V, hV_unit, hV_prep⟩

end JointNonVacuityWitness

end Papers.arxiv_2405_06359
