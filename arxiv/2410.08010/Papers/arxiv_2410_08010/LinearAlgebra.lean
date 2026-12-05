module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuo Tan, Hrvoje Kukina, Jakub Szefer,
   "Securing HHL Quantum Algorithm against Quantum Computer Attacks", arXiv:2410.08010,
   https://arxiv.org/abs/2410.08010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# HHL Linear-Algebraic Foundations and $2 \times 2$ Benchmark System

This module formalizes the linear-algebraic foundations of the HHL quantum linear system algorithm
and the $2 \times 2$ benchmark instance from Tan, Kukina, and Szefer (`arXiv:2410.08010`,
Section 2.1 Eqs. (1)–(4) and Section 5 Eqs. (5)–(6)).

## Main definitions

* `Papers.arxiv_2410_08010.spectralSolution`: the spectral inverse
  $\sum_i \psi_i^{-1} b_i |u_i\rangle$ of a Hermitian matrix (Section 2.1, Eq. (3)).
* `Papers.arxiv_2410_08010.hermitianDilation`: the block Hermitian dilation
  $\begin{bmatrix} 0 & A \\ A^* & 0 \end{bmatrix}$ for a general matrix $A$ (Section 2.1, Eq. (4)).
* `Papers.arxiv_2410_08010.qftUnitary`, `exactQPEUnitary`, `ctrlRotUnitary`,
  and `exactHHLPostSelect`: exact $M$-point QFT, phase-estimation, controlled-rotation, and
  post-selected uncomputed HHL state on `ZMod M × ι × Bool`.
* `Papers.arxiv_2410_08010.benchmarkA`, `benchmarkB`, `benchmarkX`: the $2 \times 2$ test system
  $A = \begin{bmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{bmatrix}$,
  $b = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$,
  and exact solution $x = \begin{bmatrix} -1/2 \\ 3/2 \end{bmatrix}$ (Section 5, Eqs. (5)–(6)).

## Main results

* `Papers.arxiv_2410_08010.hermitian_spectral_decomp`, `eigenbasis_expansion`,
  `mulVec_spectralSolution`, `spectralSolution_unique`, `spectralSolution_eq_inv_mulVec`:
  spectral decomposition and unique solution of $A x = b$ for nonsingular Hermitian $A$.
* `Papers.arxiv_2410_08010.hermitianDilation_isHermitian`, `hermitianDilation_mulVec_iff`,
  `hermitianDilation_isUnit_iff`: Hermitian dilation equivalence.
* `Papers.arxiv_2410_08010.general_hhl_postselect_and_uncompute`: exact HHL evolution prepares
  $C \cdot A^{-1} b$ conditioned on ancilla $|1\rangle$ and uncomputes the clock to $|0\rangle$.
* `Papers.arxiv_2410_08010.benchmarkA_posDef`, `benchmarkA_mulVec_benchmarkX`,
  `benchmarkX_ratio_one_to_nine`: properties and exact $1 : 9$ amplitude-squared ratio of the
  $2 \times 2$ benchmark instance.
-/

public section

namespace Papers.arxiv_2410_08010

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder Kronecker

/-! ### Section 2.1: Spectral Decomposition and Linear System Solution (Eqs. 1–3) -/

section SpectralHHL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral expansion of a Hermitian matrix $A = \sum_i \psi_i |u_i\rangle\langle u_i|$
(Section 2.1, Eq. (1), `main.tex:130`). -/
theorem hermitian_spectral_decomp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = ∑ i : ι, (hA.eigenvalues i : ℂ) • Cslib.Quantum.pureState (hA.eigenvectorBasis i) := by
  have hspec := hA.spectral_theorem
  ext r c
  conv_lhs => rw [hspec]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.pureState_apply,
    Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    star_eq_conjTranspose, Matrix.conjTranspose_apply,
    hA.eigenvectorUnitary_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = (hA.eigenvalues i : ℂ) * ((hA.eigenvectorBasis i).ofLp r *
    star ((hA.eigenvectorBasis i).ofLp c))
  ring

/-- Expansion of any target vector $b = \sum_j b_j |u_j\rangle$ in the eigenbasis of a Hermitian
matrix $A$ (Section 2.1, Eq. (2), `main.tex:135`). -/
theorem eigenbasis_expansion {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (b : EuclideanSpace ℂ ι) :
    b = ∑ j : ι, (hA.eigenvectorBasis.repr b j) • hA.eigenvectorBasis j :=
  (hA.eigenvectorBasis.sum_repr b).symm

/-- Spectral inverse vector $x = \sum_i \psi_i^{-1} b_i |u_i\rangle$ for a Hermitian matrix $A$
and right-hand side $b$ (Section 2.1, Eq. (3), `main.tex:140`). -/
noncomputable def spectralSolution {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (b : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ∑ i : ι, ((hA.eigenvalues i : ℂ)⁻¹ * hA.eigenvectorBasis.repr b i) • hA.eigenvectorBasis i

/-- The spectral inverse satisfies $A x = b$ whenever all eigenvalues of $A$ are nonzero
(Section 2.1, Eqs. (1)–(3), `main.tex:128-145`). -/
theorem mulVec_spectralSolution {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hns : ∀ i, hA.eigenvalues i ≠ 0) (b : EuclideanSpace ℂ ι) :
    A *ᵥ (spectralSolution hA b).ofLp = b.ofLp := by
  have hsum : (spectralSolution hA b).ofLp =
      ∑ i : ι, ((hA.eigenvalues i : ℂ)⁻¹ * hA.eigenvectorBasis.repr b i) •
        (hA.eigenvectorBasis i).ofLp := by
    simp [spectralSolution]
  rw [hsum, Matrix.mulVec_sum]
  have hterm : ∀ i : ι,
      A *ᵥ (((hA.eigenvalues i : ℂ)⁻¹ * hA.eigenvectorBasis.repr b i) •
        (hA.eigenvectorBasis i).ofLp) =
      (hA.eigenvectorBasis.repr b i) • (hA.eigenvectorBasis i).ofLp := by
    intro i
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i]
    have hne : (hA.eigenvalues i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hns i)
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    calc ((hA.eigenvalues i : ℂ)⁻¹ * hA.eigenvectorBasis.repr b i) *
            ((hA.eigenvalues i : ℂ) * (hA.eigenvectorBasis i).ofLp j)
        = ((hA.eigenvalues i : ℂ)⁻¹ * (hA.eigenvalues i : ℂ)) *
            (hA.eigenvectorBasis.repr b i * (hA.eigenvectorBasis i).ofLp j) := by ring
      _ = hA.eigenvectorBasis.repr b i * (hA.eigenvectorBasis i).ofLp j := by
            rw [inv_mul_cancel₀ hne, one_mul]
  simp_rw [hterm]
  have hexp := congrArg WithLp.ofLp (eigenbasis_expansion hA b)
  simpa using hexp.symm

/-- A Hermitian matrix with all nonzero eigenvalues is invertible. -/
theorem isUnit_of_eigenvalues_ne_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hns : ∀ i, hA.eigenvalues i ≠ 0) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, hA.det_eq_prod_eigenvalues, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hns i)

/-- Uniqueness of the spectral solution: any $x$ solving $A x = b$ equals
`spectralSolution hA b`. -/
theorem spectralSolution_unique {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hns : ∀ i, hA.eigenvalues i ≠ 0) {b x : EuclideanSpace ℂ ι}
    (hx : A *ᵥ x.ofLp = b.ofLp) : x = spectralSolution hA b := by
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_eigenvalues_ne_zero hA hns)
  have heq : A *ᵥ x.ofLp = A *ᵥ (spectralSolution hA b).ofLp := by
    rw [hx, mulVec_spectralSolution hA hns b]
  have hmul : A⁻¹ *ᵥ (A *ᵥ x.ofLp) = A⁻¹ *ᵥ (A *ᵥ (spectralSolution hA b).ofLp) :=
    congrArg (A⁻¹ *ᵥ ·) heq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet,
    Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  exact WithLp.ofLp_injective 2 hmul

/-- Agreement between the spectral inverse and matrix inversion `A⁻¹ *ᵥ b`. -/
theorem spectralSolution_eq_inv_mulVec {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hns : ∀ i, hA.eigenvalues i ≠ 0) (b : EuclideanSpace ℂ ι) :
    (spectralSolution hA b).ofLp = A⁻¹ *ᵥ b.ofLp := by
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_eigenvalues_ne_zero hA hns)
  rw [← mulVec_spectralSolution hA hns b, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

end SpectralHHL

/-! ### Section 2.1: Hermitian Dilation of a Non-Hermitian Matrix (Eq. 4) -/

section HermitianDilation

variable {m n : Type*}

/-- Block Hermitian dilation $\tilde{A} = \begin{bmatrix} 0 & A \\ A^* & 0 \end{bmatrix}$
used to reduce a non-Hermitian linear system to a Hermitian one
(Section 2.1, Eq. (4), `main.tex:148-152`). -/
def hermitianDilation (A : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks 0 A Aᴴ 0

/-- The Hermitian dilation $\begin{bmatrix} 0 & A \\ A^* & 0 \end{bmatrix}$ is always Hermitian
(Section 2.1, Eq. (4), `main.tex:145-153`). -/
theorem hermitianDilation_isHermitian (A : Matrix m n ℂ) :
    (hermitianDilation A).IsHermitian := by
  simp [Matrix.IsHermitian, hermitianDilation, Matrix.fromBlocks_conjTranspose]

/-- Solving $\tilde{A} \begin{bmatrix} 0 \\ x \end{bmatrix} = \begin{bmatrix} b \\ 0 \end{bmatrix}$
is equivalent to solving $A x = b$ (Section 2.1, Eq. (4)). -/
theorem hermitianDilation_mulVec_iff [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) (b : m → ℂ) :
    hermitianDilation A *ᵥ Sum.elim 0 x = Sum.elim b 0 ↔ A *ᵥ x = b := by
  have h1 : Sum.elim (0 : m → ℂ) x ∘ Sum.inl = 0 := rfl
  have h2 : Sum.elim (0 : m → ℂ) x ∘ Sum.inr = x := rfl
  simp only [hermitianDilation, Matrix.fromBlocks_mulVec, h1, h2, Matrix.zero_mulVec,
    Matrix.mulVec_zero, zero_add, add_zero]
  constructor
  · intro h
    funext i
    exact congrFun h (Sum.inl i)
  · intro h
    rw [h]

/-- For a square matrix $A$, its Hermitian dilation is invertible if and only if $A$ is
invertible (Section 2.1, Eq. (4)). -/
theorem hermitianDilation_isUnit_iff [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    IsUnit (hermitianDilation A) ↔ IsUnit A := by
  constructor
  · intro hU
    obtain ⟨U, hU⟩ := hU
    let B : Matrix n n ℂ := (↑U⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℂ).toBlocks₂₁
    have hmul : (U : Matrix (n ⊕ n) (n ⊕ n) ℂ) * (↑U⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℂ) = 1 :=
      U.mul_inv
    have hmul' : (↑U⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℂ) * (U : Matrix (n ⊕ n) (n ⊕ n) ℂ) = 1 :=
      U.inv_mul
    rw [hU] at hmul hmul'
    have hBA : A * B = 1 := by
      ext i j
      have h1 := congrFun (congrFun hmul (Sum.inl i)) (Sum.inl j)
      simpa [hermitianDilation, B, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply] using h1
    have hAB : B * A = 1 := by
      ext i j
      have h1 := congrFun (congrFun hmul' (Sum.inr i)) (Sum.inr j)
      simpa [hermitianDilation, B, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.one_apply] using h1
    exact ⟨⟨A, B, hBA, hAB⟩, rfl⟩
  · intro hU
    obtain ⟨U, hU⟩ := hU
    have hAB : A * (↑U⁻¹ : Matrix n n ℂ) = 1 := by rw [← hU]; exact U.mul_inv
    have hBA : (↑U⁻¹ : Matrix n n ℂ) * A = 1 := by rw [← hU]; exact U.inv_mul
    let B : Matrix n n ℂ := ↑U⁻¹
    refine ⟨⟨hermitianDilation A, Matrix.fromBlocks 0 Bᴴ B 0, ?_, ?_⟩, rfl⟩
    · simp only [hermitianDilation, B, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, zero_add, add_zero, ← Matrix.conjTranspose_mul, hAB, hBA,
        Matrix.conjTranspose_one, Matrix.fromBlocks_one]
    · simp only [hermitianDilation, B, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, zero_add, add_zero, ← Matrix.conjTranspose_mul, hAB, hBA,
        Matrix.conjTranspose_one, Matrix.fromBlocks_one]

end HermitianDilation

/-! ### Section 2.1 & 6.5: General Exact-$M$ HHL State Evolution and Clock Uncomputation -/

section GeneralExactHHL

/-- The $M$-dimensional Quantum Fourier Transform unitary matrix
$(F_M)_{j, k} = M^{-1/2} e^{2 \pi i j k / M}$ on `ZMod M` (Section 2.1, `main.tex:157`). -/
noncomputable def qftUnitary (M : ℕ) [NeZero M] : unitaryGroup (ZMod M) ℂ :=
  ⟨Matrix.of fun j k : ZMod M ↦
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (M : ℂ)) /
      (Real.sqrt M : ℂ), by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hMpos)
    have hsqrt_sq : (Real.sqrt M : ℂ) * (Real.sqrt M : ℂ) = (M : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hMpos), Complex.ofReal_natCast]
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    set d : ℤ := (a.val : ℤ) - (b.val : ℤ)
    have hterm : ∀ k : ZMod M,
        (Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (k.val : ℂ) / (M : ℂ)) /
          (Real.sqrt M : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) * (k.val : ℂ) / (M : ℂ)) /
          (Real.sqrt M : ℂ)) =
        (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ))) ^ k.val / (M : ℂ) := by
      intro k
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
        map_div₀, map_mul, map_mul, map_mul, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.conj_natCast, Complex.conj_natCast, Complex.conj_natCast,
        map_ofNat]
      rw [div_mul_div_comm, hsqrt_sq, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 2
      have hd : (d : ℂ) = (a.val : ℂ) - (b.val : ℂ) := by
        simp [d]
      rw [hd]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ))
    have hsum_range : ∑ k : ZMod M, ω ^ k.val = ∑ n ∈ Finset.range M, ω ^ n := by
      refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
      · intro k₁ _ k₂ _ h; exact ZMod.val_injective M h
      · intro n hn
        refine ⟨(n : ZMod M), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
      · intro _ _; rfl
    rw [hsum_range]
    by_cases hab : a = b
    · subst hab
      have hω1 : ω = 1 := by simp [ω, d]
      simp [hω1, hMne]
    · simp only [hab, ↓reduceIte]
      have hω_pow : ω ^ M = 1 := by
        rw [← Complex.exp_nat_mul]
        have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ)) =
            (d : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hMne]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hω_ne : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiv : (d : ℂ) / (M : ℂ) = (n : ℂ) := by
          apply mul_right_cancel₀ hpi
          calc (d : ℂ) / (M : ℂ) * (2 * Real.pi * Complex.I)
              = 2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        have hint : d = n * (M : ℤ) := by
          have hc : (d : ℂ) = ((n * (M : ℤ) : ℤ) : ℂ) := by
            rw [Int.cast_mul, Int.cast_natCast]
            exact (div_eq_iff hMne).mp hdiv
          exact Int.cast_injective hc
        have hlt1 : a.val < M := ZMod.val_lt a
        have hlt2 : b.val < M := ZMod.val_lt b
        have hne_val : (a.val : ℤ) ≠ (b.val : ℤ) := fun h ↦
          hab (ZMod.val_injective M (Int.ofNat.inj h))
        have hbound : |d| < (M : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
        have hn0 : n = 0 := by
          by_contra hn0
          have habs : (M : ℤ) ≤ |n * (M : ℤ)| := by
            rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (M : ℤ))]
            have h1n : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
            nlinarith
          rw [← hint] at habs
          omega
        rw [hn0, zero_mul] at hint
        exact hne_val (by omega)
      have hgeom : (∑ n ∈ Finset.range M, ω ^ n) * (ω - 1) = ω ^ M - 1 := geom_sum_mul ω M
      have hzero : ∑ n ∈ Finset.range M, ω ^ n = 0 := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr hω_ne)
        rw [hgeom, hω_pow, sub_self, zero_mul]
      rw [hzero, zero_div]⟩

/-- Entry formula for `qftUnitary M`. -/
theorem qftUnitary_apply (M : ℕ) [NeZero M] (j k : ZMod M) :
    (qftUnitary M : Matrix (ZMod M) (ZMod M) ℂ) j k =
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (M : ℂ)) /
        (Real.sqrt M : ℂ) := by
  simp [qftUnitary]

variable {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact quantum phase estimation unitary on `ZMod M × ι` for a Hermitian matrix `A` with time
step `t`: applies `qftUnitary M` on the clock register, controlled-$e^{i A t k}$ in the eigenbasis
of `A`, and inverse QFT `star (qftUnitary M)` on the clock register. -/
noncomputable def exactQPEUnitary {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    unitaryGroup (ZMod M × ι) ℂ :=
  let U := hA.eigenvectorUnitary
  let F := qftUnitary M
  let Fkron : unitaryGroup (ZMod M × ι) ℂ :=
    ⟨(F : Matrix (ZMod M) (ZMod M) ℂ) ⊗ₖ (1 : Matrix ι ι ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.star_eq_conjTranspose, F.2.2, mul_one, Matrix.one_kronecker_one]⟩
  let Ukron : unitaryGroup (ZMod M × ι) ℂ :=
    ⟨(1 : Matrix (ZMod M) (ZMod M) ℂ) ⊗ₖ (U : Matrix ι ι ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.star_eq_conjTranspose, U.2.2, mul_one, Matrix.one_kronecker_one]⟩
  let D : unitaryGroup (ZMod M × ι) ℂ :=
    ⟨Matrix.diagonal fun p : ZMod M × ι ↦
      Complex.exp (Complex.I * ((hA.eigenvalues p.2 * t * (p.1.val : ℝ) : ℝ) : ℂ)), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext p q
      simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, Complex.star_def]
      split_ifs with h
      · subst h
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
        have hzero : Complex.I * ((hA.eigenvalues p.2 * t * (p.1.val : ℝ) : ℝ) : ℂ) +
            -Complex.I * ((hA.eigenvalues p.2 * t * (p.1.val : ℝ) : ℝ) : ℂ) = 0 := by ring
        rw [hzero, Complex.exp_zero]
      · rfl⟩
  star Fkron * (Ukron * D * star Ukron) * Fkron

/-- Exact QPE maps `|0⟩_clock ⊗ |u_j⟩` to `|phaseIdx j⟩_clock ⊗ |u_j⟩` whenever `e^{i λ_j t}` is
an exact $M$-th root of unity $e^{2 \pi i \cdot \mathrm{phaseIdx}(j) / M}$. -/
theorem exactQPEUnitary_apply_eigenstate {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ)
    (phaseIdx : ι → ZMod M)
    (hphase : ∀ j, Complex.exp (Complex.I * ((hA.eigenvalues j * t : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((phaseIdx j).val : ℂ) / (M : ℂ)))
    (j : ι) :
    ((exactQPEUnitary (M := M) hA t : Matrix (ZMod M × ι) (ZMod M × ι) ℂ) *ᵥ
      (fun p : ZMod M × ι ↦ (Cslib.Quantum.ket (0 : ZMod M)).ofLp p.1 *
        (hA.eigenvectorBasis j).ofLp p.2)) =
      fun p : ZMod M × ι ↦ (Cslib.Quantum.ket (phaseIdx j)).ofLp p.1 *
        (hA.eigenvectorBasis j).ofLp p.2 := by
  set F : Matrix (ZMod M) (ZMod M) ℂ := (qftUnitary M).1
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.1
  set d : ZMod M × ι → ℂ := fun p ↦
    Complex.exp (Complex.I * ((hA.eigenvalues p.2 * t * (p.1.val : ℝ) : ℝ) : ℂ))
  -- Step 1: `(F ⊗ I) (|0⟩ ⊗ |u_j⟩) = (F *ᵥ |0⟩) ⊗ |u_j⟩`.
  have hstep1 :
      ((F ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ
        (fun p : ZMod M × ι ↦ (Cslib.Quantum.ket (0 : ZMod M)).ofLp p.1 *
          (hA.eigenvectorBasis j).ofLp p.2)) =
      fun p : ZMod M × ι ↦ (F *ᵥ (Cslib.Quantum.ket (0 : ZMod M)).ofLp) p.1 *
        (hA.eigenvectorBasis j).ofLp p.2 := by
    ext ⟨k, r⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    trans ∑ a : ZMod M, F k a * (Cslib.Quantum.ket (0 : ZMod M)).ofLp a *
        (hA.eigenvectorBasis j).ofLp r
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [mul_comm]
    · rw [← Finset.sum_mul]
  -- Step 2: `U * D * Uᴴ` acts diagonally on eigenstate `|u_j⟩` with phase `d (k, j)`.
  have hUstar : (star U) *ᵥ (hA.eigenvectorBasis j).ofLp = Pi.single j 1 :=
    hA.star_eigenvectorUnitary_mulVec j
  have hUvec : U *ᵥ Pi.single j (1 : ℂ) = (hA.eigenvectorBasis j).ofLp :=
    hA.eigenvectorUnitary_mulVec j
  have hstep2 : ∀ (v : ZMod M → ℂ),
      (((1 : Matrix (ZMod M) (ZMod M) ℂ) ⊗ₖ U) * Matrix.diagonal d *
        star ((1 : Matrix (ZMod M) (ZMod M) ℂ) ⊗ₖ U)) *ᵥ
        (fun p : ZMod M × ι ↦ v p.1 * (hA.eigenvectorBasis j).ofLp p.2) =
      fun p : ZMod M × ι ↦ (d (p.1, j) * v p.1) * (hA.eigenvectorBasis j).ofLp p.2 := by
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hs1 : (star ((1 : Matrix (ZMod M) (ZMod M) ℂ) ⊗ₖ U)) *ᵥ
        (fun p : ZMod M × ι ↦ v p.1 * (hA.eigenvectorBasis j).ofLp p.2) =
        fun p : ZMod M × ι ↦ v p.1 * (Pi.single j (1 : ℂ) : ι → ℂ) p.2 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.star_eq_conjTranspose]
      ext ⟨k, r⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      have hinner : ∑ x : ι, star U r x * (v k * (hA.eigenvectorBasis j).ofLp x) =
          v k * ((star U) *ᵥ (hA.eigenvectorBasis j).ofLp) r := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      simpa [hUstar] using hinner
    rw [hs1]
    have hs2 : Matrix.diagonal d *ᵥ
        (fun p : ZMod M × ι ↦ v p.1 * (Pi.single j (1 : ℂ) : ι → ℂ) p.2) =
        fun p : ZMod M × ι ↦ (d (p.1, j) * v p.1) * (Pi.single j (1 : ℂ) : ι → ℂ) p.2 := by
      ext ⟨k, r⟩
      simp only [Matrix.mulVec_diagonal]
      by_cases hr : r = j
      · subst hr; simp [mul_left_comm, mul_comm]
      · simp [Pi.single_eq_of_ne hr]
    rw [hs2]
    ext ⟨k, r⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hinner : ∑ x : ι, U r x * (d (k, j) * v k * (Pi.single j (1 : ℂ) : ι → ℂ) x) =
        d (k, j) * v k * (U *ᵥ Pi.single j (1 : ℂ)) r := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simpa [hUvec] using hinner
  -- Step 3: Evaluate `d (k, j) * (F *ᵥ |0⟩) k = F k (phaseIdx j)`.
  have hcol : ∀ k : ZMod M,
      d (k, j) * (F *ᵥ (Cslib.Quantum.ket (0 : ZMod M)).ofLp) k = F k (phaseIdx j) := by
    intro k
    have hF0 : (F *ᵥ (Cslib.Quantum.ket (0 : ZMod M)).ofLp) k = F k 0 := by
      simp [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
    rw [hF0]
    simp only [F, qftUnitary_apply, ZMod.val_zero, Nat.cast_zero, mul_zero,
      zero_div, Complex.exp_zero, one_div]
    have hpow : d (k, j) =
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((phaseIdx j).val : ℂ) / (M : ℂ)) := by
      have harg : Complex.I * ((hA.eigenvalues j * t * (k.val : ℝ) : ℝ) : ℂ) =
          (k.val : ℕ) * (Complex.I * ((hA.eigenvalues j * t : ℝ) : ℂ)) := by
        push_cast; ring
      rw [show d (k, j) = Complex.exp (Complex.I *
            ((hA.eigenvalues j * t * (k.val : ℝ) : ℝ) : ℂ)) from rfl,
        harg, Complex.exp_nat_mul, hphase j, ← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hpow, ← div_eq_mul_inv]
  -- Step 4: `(Fᴴ ⊗ I) (col_{phaseIdx j}(F) ⊗ |u_j⟩) = |phaseIdx j⟩ ⊗ |u_j⟩`.
  have hFunit : (star F) * F = 1 := (qftUnitary M).2.1
  have hstep3 : ∀ (w : ZMod M → ℂ),
      (star (F ⊗ₖ (1 : Matrix ι ι ℂ))) *ᵥ
        (fun p : ZMod M × ι ↦ w p.1 * (hA.eigenvectorBasis j).ofLp p.2) =
      fun p : ZMod M × ι ↦ ((star F) *ᵥ w) p.1 * (hA.eigenvectorBasis j).ofLp p.2 := by
    intro w
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.star_eq_conjTranspose]
    ext ⟨k, r⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    trans ∑ a : ZMod M, star F k a * w a * (hA.eigenvectorBasis j).ofLp r
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single r (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
      simp only [↓reduceIte, mul_one]
      ring
    · rw [← Finset.sum_mul]
  change ((star (F ⊗ₖ (1 : Matrix ι ι ℂ))) *
      (((1 : Matrix (ZMod M) (ZMod M) ℂ) ⊗ₖ U) * Matrix.diagonal d *
        star ((1 : Matrix (ZMod M) (ZMod M) ℂ) ⊗ₖ U)) *
      (F ⊗ₖ (1 : Matrix ι ι ℂ))) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep1, hstep2,
    hstep3 (fun a ↦ d (a, j) * (F *ᵥ (Cslib.Quantum.ket (0 : ZMod M)).ofLp) a)]
  ext ⟨k, r⟩
  have hw : (fun a : ZMod M ↦ d (a, j) * (F *ᵥ (Cslib.Quantum.ket (0 : ZMod M)).ofLp) a) =
      fun a : ZMod M ↦ F a (phaseIdx j) := funext hcol
  rw [hw]
  have hFmul : ((star F) *ᵥ fun a : ZMod M ↦ F a (phaseIdx j)) k =
      (Cslib.Quantum.ket (phaseIdx j)).ofLp k := by
    have hEntry := congrFun (congrFun hFunit k) (phaseIdx j)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Cslib.Quantum.ket_apply] using hEntry
  rw [hFmul]

/-- Controlled $R_y(\theta_k)$ rotation unitary on `(ZMod M × ι) × Bool`, controlled on the clock
register `k : ZMod M` and acting on the ancilla qubit `Bool` (Section 2.1). -/
noncomputable def ctrlRotUnitary (θ : ZMod M → ℝ) : unitaryGroup ((ZMod M × ι) × Bool) ℂ :=
  ⟨Matrix.of fun p q : (ZMod M × ι) × Bool ↦
    if p.1 = q.1 then
      match p.2, q.2 with
      | false, false => (Real.cos (θ p.1.1 / 2) : ℂ)
      | false, true  => -(Real.sin (θ p.1.1 / 2) : ℂ)
      | true, false  => (Real.sin (θ p.1.1 / 2) : ℂ)
      | true, true   => (Real.cos (θ p.1.1 / 2) : ℂ)
    else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨p1, pb⟩ ⟨q1, qb⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    by_cases hpq : p1 = q1
    · subst hpq
      rw [Finset.sum_eq_single p1 (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
      have hsq : (Real.cos (θ p1.1 / 2) : ℂ) * (Real.cos (θ p1.1 / 2) : ℂ) +
          (Real.sin (θ p1.1 / 2) : ℂ) * (Real.sin (θ p1.1 / 2) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
          ← sq, ← sq, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
      cases pb <;> cases qb
      · simp only [Fintype.sum_bool, ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal]
        linear_combination hsq
      · simp only [Fintype.sum_bool, ↓reduceIte, Prod.mk.injEq, true_and, Bool.false_eq_true,
          Complex.star_def, Complex.conj_ofReal]
        ring
      · simp only [Fintype.sum_bool, ↓reduceIte, Prod.mk.injEq, true_and, Bool.true_eq_false,
          Complex.star_def, map_neg, Complex.conj_ofReal]
        ring
      · simp only [Fintype.sum_bool, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        linear_combination hsq
    · simp only [Prod.mk.injEq, hpq, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hr : r = p1
      · subst hr; simp [Ne.symm hpq]
      · simp [Ne.symm hr]⟩

/-- Post-selected and uncomputed exact-$M$ HHL state on `ZMod M × ι`:
applies `exactQPEUnitary hA t`, controlled rotation `ctrlRotUnitary θ`, projects ancilla onto
`|1⟩`, and applies inverse QPE `star (exactQPEUnitary hA t)`. -/
noncomputable def exactHHLPostSelect {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ)
    (θ : ZMod M → ℝ) (b : EuclideanSpace ℂ ι) : (ZMod M × ι) → ℂ :=
  let Q := exactQPEUnitary (M := M) hA t
  let Qfull : Matrix ((ZMod M × ι) × Bool) ((ZMod M × ι) × Bool) ℂ :=
    (Q : Matrix (ZMod M × ι) (ZMod M × ι) ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)
  let init : ((ZMod M × ι) × Bool) → ℂ := fun p ↦
    (Cslib.Quantum.ket (0 : ZMod M)).ofLp p.1.1 * b.ofLp p.1.2 *
      (Cslib.Quantum.ket false).ofLp p.2
  let mid : ((ZMod M × ι) × Bool) → ℂ :=
    (ctrlRotUnitary (ι := ι) θ : Matrix _ _ ℂ) *ᵥ (Qfull *ᵥ init)
  (star (Q : Matrix (ZMod M × ι) (ZMod M × ι) ℂ)) *ᵥ fun p ↦ mid (p, true)

/-- General exact-$M$ HHL state evolution and clock uncomputation theorem (Sections 2.1 & 6.5):
starting from `|0⟩_clock ⊗ |b⟩ ⊗ |0⟩_anc`, applying exact QPE, controlled rotation with
`sin (θ (phaseIdx i) / 2) = C / λ_i`, post-selecting on ancilla `|1⟩`, and applying inverse QPE
prepares the unnormalized solution state `|0⟩_clock ⊗ (C • A⁻¹ b)` with the clock register
cleanly uncomputed back to `|0⟩` (Section 2.1, `main.tex:122-145`; Section 6.5, `main.tex:389`). -/
theorem general_hhl_postselect_and_uncompute {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (t C : ℝ) (phaseIdx : ι → ZMod M)
    (hphase : ∀ j, Complex.exp (Complex.I * ((hA.eigenvalues j * t : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((phaseIdx j).val : ℂ) / (M : ℂ)))
    (θ : ZMod M → ℝ)
    (hrot : ∀ j, Real.sin (θ (phaseIdx j) / 2) = C / hA.eigenvalues j)
    (b : EuclideanSpace ℂ ι) :
    exactHHLPostSelect (M := M) hA t θ b =
      fun p : ZMod M × ι ↦ (Cslib.Quantum.ket (0 : ZMod M)).ofLp p.1 *
        ((C : ℂ) * (spectralSolution hA b).ofLp p.2) := by
  unfold exactHHLPostSelect
  set Q := exactQPEUnitary (M := M) hA t
  set Qfull : Matrix ((ZMod M × ι) × Bool) ((ZMod M × ι) × Bool) ℂ :=
    (Q : Matrix (ZMod M × ι) (ZMod M × ι) ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)
  set init : ((ZMod M × ι) × Bool) → ℂ := fun p ↦
    (Cslib.Quantum.ket (0 : ZMod M)).ofLp p.1.1 * b.ofLp p.1.2 *
      (Cslib.Quantum.ket false).ofLp p.2
  set mid : ((ZMod M × ι) × Bool) → ℂ :=
    (ctrlRotUnitary (ι := ι) θ : Matrix _ _ ℂ) *ᵥ (Qfull *ᵥ init)
  -- Expand `b` in the eigenbasis `hA.eigenvectorBasis`.
  have hb : b.ofLp = ∑ j : ι, hA.eigenvectorBasis.repr b j • (hA.eigenvectorBasis j).ofLp := by
    have h := congrArg WithLp.ofLp (eigenbasis_expansion hA b)
    simpa using h
  -- Compute `Qfull *ᵥ init` by linearity over the eigenbasis.
  have hQinit : Qfull *ᵥ init = fun p : (ZMod M × ι) × Bool ↦
      (∑ j : ι, hA.eigenvectorBasis.repr b j *
        ((Cslib.Quantum.ket (phaseIdx j)).ofLp p.1.1 * (hA.eigenvectorBasis j).ofLp p.1.2)) *
        (Cslib.Quantum.ket false).ofLp p.2 := by
    have hinit_sum : init = ∑ j : ι, hA.eigenvectorBasis.repr b j •
        fun p : (ZMod M × ι) × Bool ↦
          ((Cslib.Quantum.ket (0 : ZMod M)).ofLp p.1.1 * (hA.eigenvectorBasis j).ofLp p.1.2) *
            (Cslib.Quantum.ket false).ofLp p.2 := by
      ext ⟨⟨k, r⟩, a⟩
      simp only [init, hb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinit_sum, Matrix.mulVec_sum]
    have hterm : ∀ j : ι, Qfull *ᵥ (hA.eigenvectorBasis.repr b j •
        fun p : (ZMod M × ι) × Bool ↦
          ((Cslib.Quantum.ket (0 : ZMod M)).ofLp p.1.1 * (hA.eigenvectorBasis j).ofLp p.1.2) *
            (Cslib.Quantum.ket false).ofLp p.2) =
        hA.eigenvectorBasis.repr b j • fun p : (ZMod M × ι) × Bool ↦
          ((Cslib.Quantum.ket (phaseIdx j)).ofLp p.1.1 * (hA.eigenvectorBasis j).ofLp p.1.2) *
            (Cslib.Quantum.ket false).ofLp p.2 := by
      intro j
      rw [Matrix.mulVec_smul]
      congr 1
      ext ⟨p1, a⟩
      have hkron : (Qfull *ᵥ fun p : (ZMod M × ι) × Bool ↦
          ((Cslib.Quantum.ket (0 : ZMod M)).ofLp p.1.1 * (hA.eigenvectorBasis j).ofLp p.1.2) *
            (Cslib.Quantum.ket false).ofLp p.2) (p1, a) =
          (((Q : Matrix (ZMod M × ι) (ZMod M × ι) ℂ) *ᵥ fun q : ZMod M × ι ↦
            (Cslib.Quantum.ket (0 : ZMod M)).ofLp q.1 * (hA.eigenvectorBasis j).ofLp q.2) p1) *
            (Cslib.Quantum.ket false).ofLp a := by
        simp only [Qfull, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        trans ∑ q : ZMod M × ι,
            (Q : Matrix (ZMod M × ι) (ZMod M × ι) ℂ) p1 q *
              ((Cslib.Quantum.ket (0 : ZMod M)).ofLp q.1 * (hA.eigenvectorBasis j).ofLp q.2) *
              (Cslib.Quantum.ket false).ofLp a
        · refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [mul_comm]
        · rw [← Finset.sum_mul]
      rw [hkron, exactQPEUnitary_apply_eigenstate (M := M) hA t phaseIdx hphase j]
    simp_rw [hterm]
    ext ⟨p1, a⟩
    simp
  -- Compute the post-selected ancilla-|1⟩ projection.
  have hproj : (fun p : ZMod M × ι ↦ mid (p, true)) = ∑ j : ι,
      ((C : ℂ) * (hA.eigenvalues j : ℂ)⁻¹ * hA.eigenvectorBasis.repr b j) •
        fun p : ZMod M × ι ↦
          (Cslib.Quantum.ket (phaseIdx j)).ofLp p.1 * (hA.eigenvectorBasis j).ofLp p.2 := by
    ext ⟨k, r⟩
    have hmid : mid ((k, r), true) =
        (Real.sin (θ k / 2) : ℂ) * (Qfull *ᵥ init) ((k, r), false) +
          (Real.cos (θ k / 2) : ℂ) * (Qfull *ᵥ init) ((k, r), true) := by
      simp only [mid, ctrlRotUnitary, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (k, r)
        (fun q _ hq ↦ by simp [Ne.symm hq]) (by simp)]
      simp [add_comm]
    simp only [hmid, hQinit, Cslib.Quantum.ket_apply, ↓reduceIte, Bool.true_eq_false,
      mul_one, mul_zero, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hk : k = phaseIdx j
    · subst hk
      rw [hrot j, Complex.ofReal_div, div_eq_mul_inv]
      ring
    · simp [hk]
  -- Apply `star Q` to the projected state and use `star Q * Q = 1` on each eigenstate.
  change (star (Q : Matrix (ZMod M × ι) (ZMod M × ι) ℂ)) *ᵥ (fun p ↦ mid (p, true)) = _
  rw [hproj, Matrix.mulVec_sum]
  have hinv : ∀ j : ι,
      (star (Q : Matrix (ZMod M × ι) (ZMod M × ι) ℂ)) *ᵥ
        (fun p : ZMod M × ι ↦
          (Cslib.Quantum.ket (phaseIdx j)).ofLp p.1 * (hA.eigenvectorBasis j).ofLp p.2) =
      fun p : ZMod M × ι ↦
        (Cslib.Quantum.ket (0 : ZMod M)).ofLp p.1 * (hA.eigenvectorBasis j).ofLp p.2 := by
    intro j
    rw [← exactQPEUnitary_apply_eigenstate (M := M) hA t phaseIdx hphase j,
      Matrix.mulVec_mulVec, Q.2.1, Matrix.one_mulVec]
  have hterm : ∀ j : ι,
      (star (Q : Matrix (ZMod M × ι) (ZMod M × ι) ℂ)) *ᵥ
        (((C : ℂ) * (hA.eigenvalues j : ℂ)⁻¹ * hA.eigenvectorBasis.repr b j) •
          fun p : ZMod M × ι ↦
            (Cslib.Quantum.ket (phaseIdx j)).ofLp p.1 * (hA.eigenvectorBasis j).ofLp p.2) =
      ((C : ℂ) * (hA.eigenvalues j : ℂ)⁻¹ * hA.eigenvectorBasis.repr b j) •
        fun p : ZMod M × ι ↦
          (Cslib.Quantum.ket (0 : ZMod M)).ofLp p.1 * (hA.eigenvectorBasis j).ofLp p.2 := by
    intro j
    rw [Matrix.mulVec_smul, hinv j]
  simp_rw [hterm]
  ext ⟨k, r⟩
  simp only [spectralSolution, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end GeneralExactHHL

/-! ### Section 5: The $2 \times 2$ Benchmark System (Eqs. 5–6) -/

section Benchmark2x2

/-- The $2 \times 2$ benchmark matrix
$A = \begin{bmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{bmatrix}$
(Section 5, Eq. (5), `main.tex:242-247`), indexed by `Bool` (`false = 0`, `true = 1`). -/
noncomputable def benchmarkA : Matrix Bool Bool ℂ :=
  Matrix.of fun i j ↦ if i = j then (3 / 4 : ℂ) else (1 / 4 : ℂ)

/-- The $2$-dimensional right-hand side vector $b = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$
(Section 5, Eq. (6), `main.tex:253-258`). -/
noncomputable def benchmarkB : EuclideanSpace ℂ Bool :=
  Cslib.Quantum.ket true

/-- The exact solution vector $x = \begin{bmatrix} -1/2 \\ 3/2 \end{bmatrix}$ of $A x = b$. -/
noncomputable def benchmarkX : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun i ↦ if i then (3 / 2 : ℂ) else (-1 / 2 : ℂ)

/-- Normalized eigenvector $|u_0\rangle = \frac{1}{\sqrt{2}} (|0\rangle - |1\rangle)$ of
`benchmarkA` for eigenvalue $\lambda_0 = 1/2$. -/
noncomputable def eigenU0 : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun i ↦ (if i then -1 else 1) * ((Real.sqrt 2 : ℂ)⁻¹)

/-- Normalized eigenvector $|u_1\rangle = \frac{1}{\sqrt{2}} (|0\rangle + |1\rangle)$ of
`benchmarkA` for eigenvalue $\lambda_1 = 1$. -/
noncomputable def eigenU1 : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ ↦ ((Real.sqrt 2 : ℂ)⁻¹)

/-- Entry formula for `benchmarkA`. -/
@[simp] theorem benchmarkA_apply (i j : Bool) :
    benchmarkA i j = if i = j then (3 / 4 : ℂ) else (1 / 4 : ℂ) := by
  simp [benchmarkA]

/-- Entry formula for `benchmarkB`. -/
@[simp] theorem benchmarkB_apply (i : Bool) :
    benchmarkB.ofLp i = if i = true then 1 else 0 := by
  simp [benchmarkB, Cslib.Quantum.ket_apply]

/-- Entry formula for `benchmarkX`. -/
@[simp] theorem benchmarkX_apply (i : Bool) :
    benchmarkX.ofLp i = if i then (3 / 2 : ℂ) else (-1 / 2 : ℂ) := by
  simp [benchmarkX]

/-- Entry formula for `eigenU0`. -/
@[simp] theorem eigenU0_apply (i : Bool) :
    eigenU0.ofLp i = (if i then -1 else 1) * ((Real.sqrt 2 : ℂ)⁻¹) := by
  simp [eigenU0]

/-- Entry formula for `eigenU1`. -/
@[simp] theorem eigenU1_apply (i : Bool) :
    eigenU1.ofLp i = ((Real.sqrt 2 : ℂ)⁻¹) := by
  simp [eigenU1]

/-- `benchmarkA` is Hermitian (`Aᴴ = A`). -/
theorem benchmarkA_isHermitian : benchmarkA.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [benchmarkA]

/-- `benchmarkA` is positive definite (eigenvalues $1/2 > 0$ and $1 > 0$). -/
theorem benchmarkA_posDef : benchmarkA.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨benchmarkA_isHermitian, fun x hx ↦ ?_⟩
  have hne : x false ≠ 0 ∨ x true ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext b; cases b <;> [exact h.1; exact h.2]
  have hquad : star x ⬝ᵥ (benchmarkA *ᵥ x) =
      (((1 / 2 : ℝ) * (‖x false‖ ^ 2 + ‖x true‖ ^ 2) +
        (1 / 4 : ℝ) * ‖x false + x true‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, benchmarkA, Matrix.of_apply, Fintype.sum_bool,
      Pi.star_apply, Complex.star_def]
    have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = starRingEnd ℂ z * z := fun z ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    push_cast
    rw [hsq (x false), hsq (x true), hsq (x false + x true), map_add]
    ring
  rw [hquad]
  have hnorm_pos : 0 < ‖x false‖ ^ 2 + ‖x true‖ ^ 2 := by
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))
  have hrpos : (0 : ℝ) < (1 / 2 : ℝ) * (‖x false‖ ^ 2 + ‖x true‖ ^ 2) +
      (1 / 4 : ℝ) * ‖x false + x true‖ ^ 2 := by positivity
  rw [Complex.lt_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hrpos, rfl⟩

/-- `eigenU0` is an eigenvector of `benchmarkA` with eigenvalue $1/2$. -/
theorem benchmarkA_mulVec_eigenU0 :
    benchmarkA *ᵥ eigenU0.ofLp = ((1 / 2 : ℂ)) • eigenU0.ofLp := by
  ext i
  cases i <;> simp [benchmarkA, eigenU0, Matrix.mulVec, dotProduct] <;> ring

/-- `eigenU1` is an eigenvector of `benchmarkA` with eigenvalue $1$. -/
theorem benchmarkA_mulVec_eigenU1 :
    benchmarkA *ᵥ eigenU1.ofLp = (1 : ℂ) • eigenU1.ofLp := by
  ext i
  cases i <;> simp [benchmarkA, eigenU1, Matrix.mulVec, dotProduct] <;> ring

/-- `eigenU0` and `eigenU1` form an orthonormal eigenbasis of `ℂ²`. -/
theorem orthonormal_eigenU :
    Orthonormal ℂ (fun b : Bool ↦ if b then eigenU1 else eigenU0) := by
  rw [orthonormal_iff_ite]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  intro i j
  cases i <;> cases j
  · simp only [Bool.false_eq_true, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fintype.sum_bool, Pi.star_apply, Complex.star_def, eigenU0,
      Complex.conj_ofReal, map_neg, map_mul, map_inv₀, map_one, one_mul, neg_mul]
    calc -((Real.sqrt 2 : ℂ)⁻¹ * -((Real.sqrt 2 : ℂ)⁻¹)) +
            (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹
        = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [mul_neg, neg_neg, h2]
      _ = 1 := by norm_num
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, eigenU0, eigenU1,
      Complex.conj_ofReal]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, eigenU0, eigenU1,
      Complex.conj_ofReal]
  · simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fintype.sum_bool, Pi.star_apply, Complex.star_def, eigenU1, Complex.conj_ofReal, map_inv₀]
    calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
            (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹
        = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [h2]
      _ = 1 := by norm_num

/-- `benchmarkX` is the exact solution of `benchmarkA *ᵥ x = benchmarkB` (Section 5, Eqs. 5–6). -/
theorem benchmarkA_mulVec_benchmarkX :
    benchmarkA *ᵥ benchmarkX.ofLp = benchmarkB.ofLp := by
  ext i
  cases i <;>
    simp [benchmarkA, benchmarkX, benchmarkB, Cslib.Quantum.ket_apply, Matrix.mulVec,
      dotProduct] <;> norm_num

/-- The exact solution `benchmarkX` has squared-amplitude ratio $|x_0|^2 : |x_1|^2 = 1 : 9$
(Section 5, `main.tex:263-264`). -/
theorem benchmarkX_ratio_one_to_nine :
    ‖benchmarkX.ofLp true‖ ^ 2 = 9 * ‖benchmarkX.ofLp false‖ ^ 2 ∧
      ‖benchmarkX.ofLp false‖ ^ 2 / ‖benchmarkX.ofLp true‖ ^ 2 = 1 / 9 := by
  have h0 : ‖benchmarkX.ofLp false‖ ^ 2 = 1 / 4 := by
    simp [benchmarkX]; norm_num
  have h1 : ‖benchmarkX.ofLp true‖ ^ 2 = 9 / 4 := by
    simp [benchmarkX]; norm_num
  rw [h0, h1]
  constructor <;> norm_num

end Benchmark2x2

end Papers.arxiv_2410_08010
