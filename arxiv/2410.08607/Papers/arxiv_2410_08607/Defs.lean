module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Xiang, Haifeng Wang, Jiayi Lv, Yujie
   Wang, Yuxue Wang, Yuxuan Ma, Jinchi Chen, "Riemannian Gradient Descent Method to Joint Blind
   Super-Resolution and Demixing in ISAC", arXiv:2410.08607 (v1),
   https://arxiv.org/abs/2410.08607. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Joint Blind Super-Resolution and Demixing: Observation Model and Vectorized Hankel Lift

This module formalizes Section II (*Problem Formulation*) and the vectorized Hankel lifting
operators of Section III (*Algorithms*) of Xiang et al., *"Riemannian Gradient Descent Method to
Joint Blind Super-Resolution and Demixing in ISAC"* (`arXiv:2410.08607v1`):

1. **Steering vectors, subspace waveforms, and sampled Fourier observations (Section II)**:
   - `steeringVec`: the complex exponential steering vector
     $\bm{a}_\tau = [1, e^{-\imath 2\pi \tau}, \dots, e^{-\imath 2\pi \tau (n-1)}]^{\mathsf{T}}
     \in \mathbb{C}^n$.
   - `subspaceWaveform`: the subspace-constrained waveform $\bm{g}_k = \bm{B}_k \bm{h}_k$.
   - `fourierObservation`: the sampled superposition model `\eqref{eq: observation}`.
   - `groundTruthMatrix`: the target rank-$\le r$ matrix
     $\bm{X}_{k,\natural} = \sum_{p=1}^r d_{k,p} \bm{h}_k \bm{a}_{\tau_{k,p}}^{\mathsf{T}}$.
2. **Frobenius inner product and linear measurement operators (Section II)**:
   - `frobInner`: the matrix inner product $\langle \bm{A}, \bm{B} \rangle =
     \mathrm{trace}(\bm{A}^{\mathsf{H}} \bm{B})$ and its identity with the squared
     Frobenius norm `(frobInner A A).re = ‖A‖ ^ 2`.
   - `codebookVec`, `measAtom`, `measOp`, `measAdjoint`, `jointMeasOp`, `jointMeasAdjoint`:
     the measurement operators $\mathcal{A}_k$, their adjoints $\mathcal{A}_k^*$, the multi-user
     superposed operator $\mathcal{A}$, and the equivalence between `\eqref{eq: observation}`,
     `\eqref{eq sampling model}`, and `\eqref{eq: sample}`.
3. **Vectorized Hankel lift, diagonal weight scaling, and normalized lift isometry (Section III)**:
   - `hankelAntiDiag`, `hankelWeight`, `hankelWeight_pos`: anti-diagonal multiplicity counts
     $w_i = \#\{(j, k) \in \{0,\dots,n_1-1\} \times \{0,\dots,n_2-1\} : j + k = i\} \ge 1$ for
     $n_1 + n_2 = n + 1$.
   - `weightScaleOp`, `weightScaleInvOp`, `weightDiagMatrix`: the column-scaling operator
     $\mathcal{D}$, its inverse $\mathcal{D}^{-1}$, and $\bm{D} = \mathcal{D}(\bm{I}_n)$.
   - `vecHankelLift`, `rank_vecHankelLift_groundTruthMatrix_le`: the vectorized Hankel lift
     $\mathcal{H} : \mathbb{C}^{s \times n} \to \mathbb{C}^{s n_1 \times n_2}$ and the low-rank
     bound $\mathrm{rank}(\mathcal{H}(\bm{X}_{k,\natural})) \le r$.
   - `normHankelLift`, `normHankelAdjoint`, `normHankelProj`, `normHankelComplProj`:
     the normalized Hankel lift $\mathcal{G} = \mathcal{H}\mathcal{D}^{-1}$, its adjoint
     $\mathcal{G}^*$, the isometry identity $\mathcal{G}^* \mathcal{G} = \mathcal{I}$, and the
     orthogonal projection $\mathcal{G}\mathcal{G}^*$ onto the vectorized Hankel subspace.

## Main declarations

- `Papers.arxiv_2410_08607.steeringVec`, `Papers.arxiv_2410_08607.subspaceWaveform`,
  `Papers.arxiv_2410_08607.fourierObservation`, `Papers.arxiv_2410_08607.groundTruthMatrix`
- `Papers.arxiv_2410_08607.frobInner`, `Papers.arxiv_2410_08607.measOp`,
  `Papers.arxiv_2410_08607.measAdjoint`, `Papers.arxiv_2410_08607.jointMeasOp`,
  `Papers.arxiv_2410_08607.jointMeasAdjoint`,
  `Papers.arxiv_2410_08607.jointMeasOp_groundTruthMatrix_eq_fourierObservation`
- `Papers.arxiv_2410_08607.hankelWeight`, `Papers.arxiv_2410_08607.weightScaleOp`,
  `Papers.arxiv_2410_08607.vecHankelLift`,
  `Papers.arxiv_2410_08607.rank_vecHankelLift_groundTruthMatrix_le`,
  `Papers.arxiv_2410_08607.rank_vecHankelLift_groundTruthMatrix_eq`,
  `Papers.arxiv_2410_08607.normHankelLift`, `Papers.arxiv_2410_08607.normHankelAdjoint`,
  `Papers.arxiv_2410_08607.normHankelProj`, `Papers.arxiv_2410_08607.normHankelComplProj`
-/

@[expose] public section

namespace Papers.arxiv_2410_08607

open Complex Matrix
open scoped BigOperators Matrix

/-! ### Section II: Steering Vectors, Subspace Model, and Linear Measurement Operators -/

section ProblemFormulation

/-- The steering vector $\bm{a}_\tau \in \mathbb{C}^n$ with $j$-th entry
$e^{-\imath 2\pi \tau j}$ for $j \in \{0, \dots, n-1\}$ (`iccFIHT.tex`, lines 371–376). -/
noncomputable def steeringVec (n : ℕ) (τ : ℝ) : Fin n → ℂ :=
  fun j ↦ Complex.exp (-Complex.I * (2 * Real.pi * τ * (j.1 : ℝ)))

theorem steeringVec_def (n : ℕ) (τ : ℝ) :
    steeringVec n τ = fun j ↦ Complex.exp (-Complex.I * (2 * Real.pi * τ * (j.1 : ℝ))) := rfl

@[simp, grind =]
theorem steeringVec_apply (n : ℕ) (τ : ℝ) (j : Fin n) :
    steeringVec n τ j = Complex.exp (-Complex.I * (2 * Real.pi * τ * (j.1 : ℝ))) := rfl

/-- The initial entry $j = 0$ of $\bm{a}_\tau$ is $1$. -/
@[grind =]
theorem steeringVec_zero_index (n : ℕ) (τ : ℝ) :
    steeringVec (n + 1) τ 0 = 1 := by
  simp [steeringVec]

/-- At zero delay $\tau = 0$, every entry of $\bm{a}_0$ is $1$. -/
@[grind =]
theorem steeringVec_zero_delay (n : ℕ) (j : Fin n) :
    steeringVec n 0 j = 1 := by
  simp [steeringVec]

/-- Every entry of the steering vector $\bm{a}_\tau$ has unit complex modulus. -/
@[grind =]
theorem norm_steeringVec (n : ℕ) (τ : ℝ) (j : Fin n) :
    ‖steeringVec n τ j‖ = 1 := by
  have h : -Complex.I * (2 * Real.pi * τ * (j.1 : ℝ)) =
      (-(2 * Real.pi * τ * (j.1 : ℝ)) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [steeringVec_apply, h, Complex.norm_exp_ofReal_mul_I]

/-- Shift factorization of the steering vector: $(\bm{a}_\tau)_{j_1 + j_2} =
(\bm{a}_\tau)_{j_1} (\bm{a}_\tau)_{j_2}$. -/
theorem steeringVec_add_index {n n₁ n₂ : ℕ} (τ : ℝ) (j₁ : Fin n₁) (j₂ : Fin n₂)
    (h : j₁.1 + j₂.1 < n) :
    steeringVec n τ ⟨j₁.1 + j₂.1, h⟩ = steeringVec n₁ τ j₁ * steeringVec n₂ τ j₂ := by
  simp only [steeringVec_apply, Nat.cast_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Subspace-constrained waveform $\bm{g}_k = \bm{B}_k \bm{h}_k \in \mathbb{C}^n$, where
$\bm{B}_k \in \mathbb{C}^{n \times s}$ is the subspace codebook matrix and
$\bm{h}_k \in \mathbb{C}^s$ is the coefficient vector (`iccFIHT.tex`, lines 360–364). -/
def subspaceWaveform {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (h : Fin s → ℂ) : Fin n → ℂ :=
  B *ᵥ h

theorem subspaceWaveform_def {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (h : Fin s → ℂ) :
    subspaceWaveform B h = B *ᵥ h := rfl

@[simp, grind =]
theorem subspaceWaveform_apply {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (h : Fin s → ℂ)
    (j : Fin n) :
    subspaceWaveform B h j = ∑ p : Fin s, B j p * h p := rfl

/-- Sampled Fourier observation model `\eqref{eq: observation}` (`iccFIHT.tex`, lines 353–355):
$y[j] = \sum_{k=1}^K \sum_{p=1}^r d_{k,p} e^{-\imath 2\pi j \tau_{k,p}} \hat{g}_k[j]$. -/
noncomputable def fourierObservation {K r n : ℕ} (d : Fin K → Fin r → ℂ)
    (τ : Fin K → Fin r → ℝ) (g_hat : Fin K → Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ ∑ k : Fin K, ∑ p : Fin r, d k p * steeringVec n (τ k p) j * g_hat k j

theorem fourierObservation_def {K r n : ℕ} (d : Fin K → Fin r → ℂ)
    (τ : Fin K → Fin r → ℝ) (g_hat : Fin K → Fin n → ℂ) :
    fourierObservation d τ g_hat =
      fun j ↦ ∑ k : Fin K, ∑ p : Fin r, d k p * steeringVec n (τ k p) j * g_hat k j := rfl

@[simp, grind =]
theorem fourierObservation_apply {K r n : ℕ} (d : Fin K → Fin r → ℂ)
    (τ : Fin K → Fin r → ℝ) (g_hat : Fin K → Fin n → ℂ) (j : Fin n) :
    fourierObservation d τ g_hat j =
      ∑ k : Fin K, ∑ p : Fin r, d k p * steeringVec n (τ k p) j * g_hat k j := rfl

/-- Target data matrix $\bm{X}_{k,\natural} = \sum_{p=1}^r d_{k,p} \bm{h}_k
\bm{a}_{\tau_{k,p}}^{\mathsf{T}} \in \mathbb{C}^{s \times n}$ (`iccFIHT.tex`, line 371). -/
noncomputable def groundTruthMatrix {s n r : ℕ} (d : Fin r → ℂ) (h : Fin s → ℂ)
    (τ : Fin r → ℝ) : Matrix (Fin s) (Fin n) ℂ :=
  ∑ p : Fin r, d p • Matrix.vecMulVec h (steeringVec n (τ p))

theorem groundTruthMatrix_def {s n r : ℕ} (d : Fin r → ℂ) (h : Fin s → ℂ) (τ : Fin r → ℝ) :
    groundTruthMatrix d h τ = ∑ p : Fin r, d p • Matrix.vecMulVec h (steeringVec n (τ p)) := rfl

@[simp, grind =]
theorem groundTruthMatrix_apply {s n r : ℕ} (d : Fin r → ℂ) (h : Fin s → ℂ) (τ : Fin r → ℝ)
    (q : Fin s) (j : Fin n) :
    groundTruthMatrix d h τ q j = ∑ p : Fin r, d p * (h q * steeringVec n (τ p) j) := by
  simp [groundTruthMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Matrix Frobenius inner product $\langle \bm{A}, \bm{B} \rangle =
\mathrm{trace}(\bm{A}^{\mathsf{H}} \bm{B})$ (`iccFIHT.tex`, line 377). -/
def frobInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) : ℂ :=
  (Aᴴ * B).trace

theorem frobInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobInner A B = (Aᴴ * B).trace := rfl

theorem frobInner_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobInner A B = ∑ i : m, ∑ j : n, star (A i j) * B i j := by
  rw [frobInner, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

@[simp, grind =]
theorem frobInner_zero_left {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℂ) :
    frobInner 0 B = 0 := by
  simp [frobInner]

@[simp, grind =]
theorem frobInner_zero_right {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobInner A 0 = 0 := by
  simp [frobInner]

theorem frobInner_add_left {m n : Type*} [Fintype m] [Fintype n] (A₁ A₂ B : Matrix m n ℂ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp [frobInner, Matrix.add_mul]

theorem frobInner_add_right {m n : Type*} [Fintype m] [Fintype n] (A B₁ B₂ : Matrix m n ℂ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp [frobInner, Matrix.mul_add]

theorem frobInner_sub_left {m n : Type*} [Fintype m] [Fintype n] (A₁ A₂ B : Matrix m n ℂ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp [frobInner, Matrix.sub_mul]

theorem frobInner_sub_right {m n : Type*} [Fintype m] [Fintype n] (A B₁ B₂ : Matrix m n ℂ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp [frobInner, Matrix.mul_sub]

theorem frobInner_smul_left {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A B : Matrix m n ℂ) :
    frobInner (c • A) B = star c * frobInner A B := by
  simp [frobInner, Matrix.smul_mul]

theorem frobInner_smul_right {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A B : Matrix m n ℂ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner, Matrix.mul_smul]

theorem star_frobInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    star (frobInner A B) = frobInner B A := by
  simp only [frobInner_eq_sum, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

open scoped Matrix.Norms.Frobenius in
/-- The self inner product $\langle \bm{A}, \bm{A} \rangle =
\mathrm{trace}(\bm{A}^{\mathsf{H}} \bm{A})$ equals $\|\bm{A}\|_{\mathsf{F}}^2$ as a complex
number. -/
theorem frobInner_self_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobInner A A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_two,
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
    norm_num
  rw [frobInner_eq_sum, hsq]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul']

open scoped Matrix.Norms.Frobenius in
/-- The real part of $\langle \bm{A}, \bm{A} \rangle$ equals $\|\bm{A}\|_{\mathsf{F}}^2$. -/
@[simp, grind =]
theorem frobInner_self_re {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    (frobInner A A).re = ‖A‖ ^ 2 := by
  rw [frobInner_self_eq_frobenius_norm_sq, Complex.ofReal_re]

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean identity for the Frobenius norm: if $\mathrm{Re}\langle \bm{A}, \bm{B}
\rangle = 0$, then $\|\bm{A} + \bm{B}\|_{\mathsf{F}}^2 = \|\bm{A}\|_{\mathsf{F}}^2 +
\|\bm{B}\|_{\mathsf{F}}^2$. -/
theorem frobenius_norm_add_sq_of_re_frobInner_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℂ} (h : (frobInner A B).re = 0) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  have h1 : (frobInner (A + B) (A + B)).re = ‖A + B‖ ^ 2 := frobInner_self_re (A + B)
  have h2 : (frobInner B A).re = 0 := by
    rw [← star_frobInner, Complex.star_def, Complex.conj_re, h]
  rw [← h1, frobInner_add_left, frobInner_add_right, frobInner_add_right]
  simp only [Complex.add_re, frobInner_self_re, h, h2, add_zero, zero_add]

open scoped Matrix.Norms.Frobenius in
/-- Cauchy–Schwarz inequality for `frobInner`: $|\langle \bm{A}, \bm{B} \rangle| \le
\|\bm{A}\|_{\mathsf{F}} \|\bm{B}\|_{\mathsf{F}}$. -/
theorem norm_frobInner_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    ‖frobInner A B‖ ≤ ‖A‖ * ‖B‖ := by
  by_cases hB : ‖B‖ = 0
  · have hB0 : B = 0 := norm_eq_zero.mp hB
    simp [hB0]
  · have hBpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB)
    let c : ℂ := frobInner B A / ((‖B‖ ^ 2 : ℝ) : ℂ)
    have hnn : 0 ≤ ‖A - c • B‖ ^ 2 := sq_nonneg _
    rw [← frobInner_self_re (A - c • B)] at hnn
    have hexp : frobInner (A - c • B) (A - c • B) =
        ((‖A‖ ^ 2 : ℝ) : ℂ) - ((‖frobInner A B‖ ^ 2 : ℝ) : ℂ) / ((‖B‖ ^ 2 : ℝ) : ℂ) := by
      have hBA : frobInner B A = star (frobInner A B) := (star_frobInner A B).symm
      have hBB : ((‖B‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos hBpos).ne'
      rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
        frobInner_smul_left, frobInner_smul_right, frobInner_smul_left, frobInner_smul_right,
        frobInner_self_eq_frobenius_norm_sq A, frobInner_self_eq_frobenius_norm_sq B]
      dsimp only [c]
      rw [hBA, star_div₀, star_star,
        show star ((‖B‖ ^ 2 : ℝ) : ℂ) = ((‖B‖ ^ 2 : ℝ) : ℂ) by simp]
      have hnorm : star (frobInner A B) * frobInner A B = ((‖frobInner A B‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      field_simp [hBB]
      rw [hnorm]
      ring
    have hre := congrArg Complex.re hexp
    simp only [Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_div] at hre
    rw [hre] at hnn
    have hsq : ‖frobInner A B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
      rw [mul_pow]
      exact (div_le_iff₀ (sq_pos_of_pos hBpos)).mp (sub_nonneg.mp hnn)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The $j$-th column $\bm{b}_{k,j} \in \mathbb{C}^s$ of $\bm{B}_k^{\mathsf{H}}$
(`iccFIHT.tex`, lines 369, 488). -/
def codebookVec {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (j : Fin n) : Fin s → ℂ :=
  fun p ↦ Bᴴ p j

theorem codebookVec_def {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (j : Fin n) :
    codebookVec B j = fun p ↦ Bᴴ p j := rfl

@[simp, grind =]
theorem codebookVec_apply {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (j : Fin n) (p : Fin s) :
    codebookVec B j p = star (B j p) := rfl

/-- The rank-one measurement atom $\bm{b}_{k,j} \bm{e}_j^{\mathsf{T}} \in \mathbb{C}^{s \times n}$
at sample index $j$ (`iccFIHT.tex`, lines 369, 380). -/
def measAtom {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (j : Fin n) : Matrix (Fin s) (Fin n) ℂ :=
  Matrix.vecMulVec (codebookVec B j) (Pi.single j 1)

theorem measAtom_def {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (j : Fin n) :
    measAtom B j = Matrix.vecMulVec (codebookVec B j) (Pi.single j 1) := rfl

@[simp, grind =]
theorem measAtom_apply {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (j : Fin n) (p : Fin s)
    (l : Fin n) :
    measAtom B j p l = star (B j p) * (Pi.single j (1 : ℂ) : Fin n → ℂ) l := rfl

/-- Single-user linear measurement operator $\mathcal{A}_k : \mathbb{C}^{s \times n} \to
\mathbb{C}^n$ defined by $\mathcal{A}_k(\bm{X})[j] = \langle \bm{b}_{k,j} \bm{e}_j^{\mathsf{T}},
\bm{X} \rangle$ (`iccFIHT.tex`, lines 378–381). -/
def measOp {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (X : Matrix (Fin s) (Fin n) ℂ) : Fin n → ℂ :=
  fun j ↦ frobInner (measAtom B j) X

theorem measOp_def {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (X : Matrix (Fin s) (Fin n) ℂ) :
    measOp B X = fun j ↦ frobInner (measAtom B j) X := rfl

@[simp, grind =]
theorem measOp_apply {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (X : Matrix (Fin s) (Fin n) ℂ)
    (j : Fin n) :
    measOp B X j = ∑ p : Fin s, B j p * X p j := by
  simp only [measOp, frobInner_eq_sum, measAtom_apply, star_mul', star_star]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [Pi.single_eq_of_ne hlj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

@[simp, grind =]
theorem measOp_zero {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) :
    measOp B 0 = 0 := by
  ext j; simp

theorem measOp_add {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (X Y : Matrix (Fin s) (Fin n) ℂ) :
    measOp B (X + Y) = measOp B X + measOp B Y := by
  ext j; simp [mul_add, Finset.sum_add_distrib]

theorem measOp_sub {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (X Y : Matrix (Fin s) (Fin n) ℂ) :
    measOp B (X - Y) = measOp B X - measOp B Y := by
  ext j; simp [mul_sub, Finset.sum_sub_distrib]

theorem measOp_smul {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (c : ℂ)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    measOp B (c • X) = c • measOp B X := by
  ext j
  simp only [measOp_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Adjoint measurement operator $\mathcal{A}_k^* : \mathbb{C}^n \to \mathbb{C}^{s \times n}$
given by $\mathcal{A}_k^*(\bm{y}) = \sum_{j=0}^{n-1} y[j] \bm{b}_{k,j} \bm{e}_j^{\mathsf{T}}$
(`iccFIHT.tex`, line 382). -/
def measAdjoint {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (y : Fin n → ℂ) :
    Matrix (Fin s) (Fin n) ℂ :=
  ∑ j : Fin n, y j • measAtom B j

theorem measAdjoint_def {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (y : Fin n → ℂ) :
    measAdjoint B y = ∑ j : Fin n, y j • measAtom B j := rfl

@[simp, grind =]
theorem measAdjoint_apply {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (y : Fin n → ℂ)
    (p : Fin s) (j : Fin n) :
    measAdjoint B y p j = y j * star (B j p) := by
  simp only [measAdjoint, Matrix.sum_apply, Matrix.smul_apply, measAtom_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [Pi.single_eq_of_ne (Ne.symm hlj)]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

@[simp, grind =]
theorem measAdjoint_zero {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) :
    measAdjoint B 0 = 0 := by
  ext p j; simp

theorem measAdjoint_add {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (y₁ y₂ : Fin n → ℂ) :
    measAdjoint B (y₁ + y₂) = measAdjoint B y₁ + measAdjoint B y₂ := by
  ext p j; simp [add_mul]

theorem measAdjoint_sub {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (y₁ y₂ : Fin n → ℂ) :
    measAdjoint B (y₁ - y₂) = measAdjoint B y₁ - measAdjoint B y₂ := by
  ext p j; simp [sub_mul]

theorem measAdjoint_smul {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (c : ℂ) (y : Fin n → ℂ) :
    measAdjoint B (c • y) = c • measAdjoint B y := by
  ext p j; simp [mul_assoc]

/-- Exact adjointness identity between $\mathcal{A}_k$ and $\mathcal{A}_k^*$:
$\langle \bm{X}, \mathcal{A}_k^*(\bm{y}) \rangle_{\mathsf{F}} = \sum_{j=0}^{n-1}
\overline{\mathcal{A}_k(\bm{X})[j]} y[j]$. -/
theorem frobInner_measAdjoint_right {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ)
    (X : Matrix (Fin s) (Fin n) ℂ) (y : Fin n → ℂ) :
    frobInner X (measAdjoint B y) = ∑ j : Fin n, star (measOp B X j) * y j := by
  rw [frobInner_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [measAdjoint_apply, measOp_apply, star_sum, star_mul', Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Multi-user superposed linear measurement operator $\mathcal{A}(\bm{X}) = \sum_{k=1}^K
\mathcal{A}_k(\bm{X}_k)$ (`\eqref{eq: sample}`, `iccFIHT.tex`, lines 384–387). -/
def jointMeasOp {K n s : ℕ} (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (X : Fin K → Matrix (Fin s) (Fin n) ℂ) : Fin n → ℂ :=
  fun j ↦ ∑ k : Fin K, measOp (B k) (X k) j

theorem jointMeasOp_def {K n s : ℕ} (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (X : Fin K → Matrix (Fin s) (Fin n) ℂ) :
    jointMeasOp B X = fun j ↦ ∑ k : Fin K, measOp (B k) (X k) j := rfl

@[simp, grind =]
theorem jointMeasOp_apply {K n s : ℕ} (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (X : Fin K → Matrix (Fin s) (Fin n) ℂ) (j : Fin n) :
    jointMeasOp B X j = ∑ k : Fin K, measOp (B k) (X k) j := rfl

/-- Multi-user adjoint operator $\mathcal{A}^*(\bm{y}) = (\mathcal{A}_1^*(\bm{y}), \dots,
\mathcal{A}_K^*(\bm{y}))$. -/
def jointMeasAdjoint {K n s : ℕ} (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (y : Fin n → ℂ) : Fin K → Matrix (Fin s) (Fin n) ℂ :=
  fun k ↦ measAdjoint (B k) y

theorem jointMeasAdjoint_def {K n s : ℕ} (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (y : Fin n → ℂ) :
    jointMeasAdjoint B y = fun k ↦ measAdjoint (B k) y := rfl

@[simp, grind =]
theorem jointMeasAdjoint_apply {K n s : ℕ} (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (y : Fin n → ℂ) (k : Fin K) :
    jointMeasAdjoint B y k = measAdjoint (B k) y := rfl

/-- Exact adjointness identity for the multi-user measurement operator $\mathcal{A}$ and
$\mathcal{A}^*$. -/
theorem sum_frobInner_jointMeasAdjoint_right {K n s : ℕ} (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (X : Fin K → Matrix (Fin s) (Fin n) ℂ) (y : Fin n → ℂ) :
    ∑ k : Fin K, frobInner (X k) (jointMeasAdjoint B y k) =
      ∑ j : Fin n, star (jointMeasOp B X j) * y j := by
  simp only [jointMeasAdjoint_apply, frobInner_measAdjoint_right, jointMeasOp_apply, star_sum,
    Finset.sum_mul]
  exact Finset.sum_comm

/-- Equivalence between the lifted matrix measurement equations `\eqref{eq sampling model}` /
`\eqref{eq: sample}` and the sampled Fourier observation equation `\eqref{eq: observation}` under
the subspace assumption $\hat{\bm{g}}_k = \bm{B}_k \bm{h}_k$ (`iccFIHT.tex`, lines 354–387). -/
theorem jointMeasOp_groundTruthMatrix_eq_fourierObservation {K r n s : ℕ}
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (d : Fin K → Fin r → ℂ)
    (h : Fin K → Fin s → ℂ) (τ : Fin K → Fin r → ℝ) :
    jointMeasOp B (fun k ↦ groundTruthMatrix (d k) (h k) (τ k)) =
      fourierObservation d τ (fun k ↦ subspaceWaveform (B k) (h k)) := by
  ext j
  simp only [jointMeasOp_apply, measOp_apply, groundTruthMatrix_apply, fourierObservation_apply,
    subspaceWaveform_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

end ProblemFormulation

/-! ### Section III: Vectorized Hankel Lift, Weight Scaling, and Normalized Lift Isometry -/

section VectorizedHankelLift

/-- The anti-diagonal index fiber $\{(j_1, j_2) \in \mathrm{Fin} n_1 \times
\mathrm{Fin} n_2 \mid j_1 + j_2 = i\}$ contributing to column $i$ in the vectorized Hankel
lift (`iccFIHT.tex`, line 420). -/
def hankelAntiDiag (n₁ n₂ : ℕ) {n : ℕ} (i : Fin n) : Finset (Fin n₁ × Fin n₂) :=
  Finset.univ.filter (fun jk : Fin n₁ × Fin n₂ ↦ jk.1.1 + jk.2.1 = i.1)

theorem hankelAntiDiag_def (n₁ n₂ : ℕ) {n : ℕ} (i : Fin n) :
    hankelAntiDiag n₁ n₂ i =
      Finset.univ.filter (fun jk : Fin n₁ × Fin n₂ ↦ jk.1.1 + jk.2.1 = i.1) := rfl

@[simp, grind =]
theorem mem_hankelAntiDiag_iff {n₁ n₂ n : ℕ} {i : Fin n} {jk : Fin n₁ × Fin n₂} :
    jk ∈ hankelAntiDiag n₁ n₂ i ↔ jk.1.1 + jk.2.1 = i.1 := by
  simp [hankelAntiDiag]

/-- The anti-diagonal multiplicity weight $w_i = \#\{(j, k) : 0 \le j \le n_1 - 1,\ 0 \le k \le
n_2 - 1,\ j + k = i\}$ (`iccFIHT.tex`, line 420). -/
def hankelWeight (n₁ n₂ : ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  (hankelAntiDiag n₁ n₂ i).card

theorem hankelWeight_def (n₁ n₂ : ℕ) {n : ℕ} (i : Fin n) :
    hankelWeight n₁ n₂ i = (hankelAntiDiag n₁ n₂ i).card := rfl

/-- When $n_1 \ge 1$, $n_2 \ge 1$, and $n_1 + n_2 = n + 1$, every weight $w_i$ ($0 \le i < n$) is
strictly positive. -/
theorem hankelWeight_pos {n₁ n₂ n : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    (i : Fin n) :
    0 < hankelWeight n₁ n₂ i := by
  rw [hankelWeight, Finset.card_pos]
  let j₁ : ℕ := min i.1 (n₁ - 1)
  let j₂ : ℕ := i.1 - j₁
  have hj₁ : j₁ < n₁ := by omega
  have hj₂ : j₂ < n₂ := by omega
  refine ⟨(⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩), ?_⟩
  rw [mem_hankelAntiDiag_iff]
  dsimp [j₁, j₂]
  omega

theorem sqrt_hankelWeight_pos {n₁ n₂ n : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    (i : Fin n) :
    0 < Real.sqrt (hankelWeight n₁ n₂ i) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hankelWeight_pos hn₁ hn₂ hn i))

theorem sqrt_hankelWeight_ne_zero {n₁ n₂ n : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (i : Fin n) :
    (Real.sqrt (hankelWeight n₁ n₂ i) : ℂ) ≠ 0 := by
  exact_mod_cast (sqrt_hankelWeight_pos hn₁ hn₂ hn i).ne'

/-- The column-weight scaling operator $\mathcal{D} : \mathbb{C}^{s \times n} \to
\mathbb{C}^{s \times n}$ multiplying the $i$-th column of $\bm{X}$ by $\sqrt{w_i}$
(`iccFIHT.tex`, lines 414–419). -/
noncomputable def weightScaleOp (n₁ n₂ : ℕ) {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℂ) :
    Matrix (Fin s) (Fin n) ℂ :=
  fun p i ↦ (Real.sqrt (hankelWeight n₁ n₂ i) : ℂ) * X p i

theorem weightScaleOp_def (n₁ n₂ : ℕ) {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℂ) :
    weightScaleOp n₁ n₂ X = fun p i ↦ (Real.sqrt (hankelWeight n₁ n₂ i) : ℂ) * X p i := rfl

@[simp, grind =]
theorem weightScaleOp_apply (n₁ n₂ : ℕ) {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℂ)
    (p : Fin s) (i : Fin n) :
    weightScaleOp n₁ n₂ X p i = (Real.sqrt (hankelWeight n₁ n₂ i) : ℂ) * X p i := rfl

/-- The inverse column-weight scaling operator $\mathcal{D}^{-1} : \mathbb{C}^{s \times n} \to
\mathbb{C}^{s \times n}$ dividing the $i$-th column of $\bm{X}$ by $\sqrt{w_i}$
(`iccFIHT.tex`, line 420). -/
noncomputable def weightScaleInvOp (n₁ n₂ : ℕ) {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℂ) :
    Matrix (Fin s) (Fin n) ℂ :=
  fun p i ↦ ((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) * X p i

theorem weightScaleInvOp_def (n₁ n₂ : ℕ) {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℂ) :
    weightScaleInvOp n₁ n₂ X = fun p i ↦ ((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) * X p i := rfl

@[simp, grind =]
theorem weightScaleInvOp_apply (n₁ n₂ : ℕ) {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℂ)
    (p : Fin s) (i : Fin n) :
    weightScaleInvOp n₁ n₂ X p i = ((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) * X p i := rfl

/-- The diagonal weight matrix $\bm{D} = \mathcal{D}(\bm{I}_n) \in \mathbb{C}^{n \times n}$
(`iccFIHT.tex`, line 420). -/
noncomputable def weightDiagMatrix (n₁ n₂ n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  weightScaleOp n₁ n₂ (1 : Matrix (Fin n) (Fin n) ℂ)

theorem weightDiagMatrix_def (n₁ n₂ n : ℕ) :
    weightDiagMatrix n₁ n₂ n = weightScaleOp n₁ n₂ (1 : Matrix (Fin n) (Fin n) ℂ) := rfl

theorem weightDiagMatrix_eq_diagonal (n₁ n₂ n : ℕ) :
    weightDiagMatrix n₁ n₂ n =
      Matrix.diagonal (fun i : Fin n ↦ (Real.sqrt (hankelWeight n₁ n₂ i) : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [weightDiagMatrix]
  · simp [weightDiagMatrix, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

/-- Right multiplication by $\bm{D} = \mathcal{D}(\bm{I}_n)$ equals $\mathcal{D}(\bm{X})$. -/
theorem mul_weightDiagMatrix (n₁ n₂ : ℕ) {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℂ) :
    X * weightDiagMatrix n₁ n₂ n = weightScaleOp n₁ n₂ X := by
  rw [weightDiagMatrix_eq_diagonal]
  ext p i
  simp [Matrix.mul_diagonal, mul_comm]

theorem weightScaleOp_weightScaleInvOp {n₁ n₂ s n : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    weightScaleOp n₁ n₂ (weightScaleInvOp n₁ n₂ X) = X := by
  ext p i
  simp only [weightScaleOp_apply, weightScaleInvOp_apply, ← mul_assoc]
  rw [mul_inv_cancel₀ (sqrt_hankelWeight_ne_zero hn₁ hn₂ hn i), one_mul]

theorem weightScaleInvOp_weightScaleOp {n₁ n₂ s n : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    weightScaleInvOp n₁ n₂ (weightScaleOp n₁ n₂ X) = X := by
  ext p i
  simp only [weightScaleOp_apply, weightScaleInvOp_apply, ← mul_assoc]
  rw [inv_mul_cancel₀ (sqrt_hankelWeight_ne_zero hn₁ hn₂ hn i), one_mul]

/-- Vectorized Hankel lift operator $\mathcal{H} : \mathbb{C}^{s \times n} \to
\mathbb{C}^{(n_1 \times s) \times n_2}$ placing column $\bm{x}_{j_1 + j_2}$ in block $(j_1, j_2)$
for $n_1 + n_2 = n + 1$ (`iccFIHT.tex`, lines 400–409). -/
def vecHankelLift {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  fun jp j₂ ↦ X jp.2 ⟨jp.1.1 + j₂.1, by omega⟩

theorem vecHankelLift_def {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    vecHankelLift hn X = fun jp j₂ ↦ X jp.2 ⟨jp.1.1 + j₂.1, by omega⟩ := rfl

@[simp, grind =]
theorem vecHankelLift_apply {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ)
    (jp : Fin n₁ × Fin s) (j₂ : Fin n₂) :
    vecHankelLift hn X jp j₂ = X jp.2 ⟨jp.1.1 + j₂.1, by omega⟩ := rfl

@[simp, grind =]
theorem vecHankelLift_zero {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) :
    vecHankelLift hn (0 : Matrix (Fin s) (Fin n) ℂ) = 0 := rfl

theorem vecHankelLift_add {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (X Y : Matrix (Fin s) (Fin n) ℂ) :
    vecHankelLift hn (X + Y) = vecHankelLift hn X + vecHankelLift hn Y := rfl

theorem vecHankelLift_sub {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (X Y : Matrix (Fin s) (Fin n) ℂ) :
    vecHankelLift hn (X - Y) = vecHankelLift hn X - vecHankelLift hn Y := rfl

theorem vecHankelLift_smul {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) (c : ℂ)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    vecHankelLift hn (c • X) = c • vecHankelLift hn X := rfl

/-- The vectorized Hankel lift of a single steering outer product $\bm{h} \bm{a}_\tau^{\mathsf{T}}$
factorizes as the rank-one outer product $(\bm{a}_{\tau, n_1} \otimes \bm{h})
\bm{a}_{\tau, n_2}^{\mathsf{T}}$. -/
theorem vecHankelLift_vecMulVec_steeringVec {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (h : Fin s → ℂ) (τ : ℝ) :
    vecHankelLift hn (Matrix.vecMulVec h (steeringVec n τ)) =
      Matrix.vecMulVec (fun jp : Fin n₁ × Fin s ↦ h jp.2 * steeringVec n₁ τ jp.1)
        (steeringVec n₂ τ) := by
  ext jp j₂
  simp only [vecHankelLift_apply, Matrix.vecMulVec_apply, steeringVec_add_index]
  ring

/-- The lifted ground-truth matrix $\mathcal{H}(\bm{X}_{k,\natural})$ factors as $\bm{L} \bm{R}$,
where $\bm{L} \in \mathbb{C}^{(n_1 \times s) \times r}$ and $\bm{R} \in \mathbb{C}^{r \times n_2}$.
Consequently, $\mathrm{rank}(\mathcal{H}(\bm{X}_{k,\natural})) \le r$
(`iccFIHT.tex`, line 409). -/
theorem rank_vecHankelLift_groundTruthMatrix_le {s n n₁ n₂ r : ℕ} (hn : n₁ + n₂ = n + 1)
    (d : Fin r → ℂ) (h : Fin s → ℂ) (τ : Fin r → ℝ) :
    (vecHankelLift hn (groundTruthMatrix d h τ)).rank ≤ r := by
  let L : Matrix (Fin n₁ × Fin s) (Fin r) ℂ :=
    fun jp p ↦ d p * (h jp.2 * steeringVec n₁ (τ p) jp.1)
  let R : Matrix (Fin r) (Fin n₂) ℂ :=
    fun p j₂ ↦ steeringVec n₂ (τ p) j₂
  have hfac : vecHankelLift hn (groundTruthMatrix d h τ) = L * R := by
    ext jp j₂
    rw [Matrix.mul_apply]
    simp only [vecHankelLift_apply, groundTruthMatrix_apply, L, R, steeringVec_add_index]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hfac]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

/-- When $r \le n_1$, $r \le n_2$, all amplitudes $d_p$ are nonzero, $\bm{h} \neq \bm{0}$, and
the unit-circle nodes $e^{-\imath 2\pi \tau_p}$ are pairwise distinct, the vectorized Hankel lift
$\mathcal{H}(\bm{X}_{k,\natural})$ has exact rank $r$ (`iccFIHT.tex`, line 409). -/
theorem rank_vecHankelLift_groundTruthMatrix_eq {s n n₁ n₂ r : ℕ} (hn : n₁ + n₂ = n + 1)
    (hr₁ : r ≤ n₁) (hr₂ : r ≤ n₂) {d : Fin r → ℂ} {h : Fin s → ℂ} {τ : Fin r → ℝ}
    (hd : ∀ p : Fin r, d p ≠ 0) (hh : h ≠ 0)
    (hτ : ∀ p q : Fin r, p ≠ q →
      Complex.exp (-Complex.I * (2 * Real.pi * τ p)) ≠
        Complex.exp (-Complex.I * (2 * Real.pi * τ q))) :
    (vecHankelLift hn (groundTruthMatrix d h τ)).rank = r := by
  refine le_antisymm (rank_vecHankelLift_groundTruthMatrix_le hn d h τ) ?_
  have hq_exists : ∃ q₀ : Fin s, h q₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hh (funext hzero)
  obtain ⟨q₀, hq₀⟩ := hq_exists
  let A := vecHankelLift hn (groundTruthMatrix d h τ)
  let P : Matrix (Fin r) (Fin n₁ × Fin s) ℂ :=
    fun i jp ↦ if jp = (⟨i.1, by omega⟩, q₀) then 1 else 0
  let Q : Matrix (Fin n₂) (Fin r) ℂ :=
    fun j₂ j ↦ if j₂ = ⟨j.1, by omega⟩ then 1 else 0
  let ω : Fin r → ℂ := fun p ↦ Complex.exp (-Complex.I * (2 * Real.pi * τ p))
  have hsteer : ∀ (p : Fin r) (k : Fin n), steeringVec n (τ p) k = ω p ^ k.1 := by
    intro p k
    rw [steeringVec_apply, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hPAQ : P * A * Q =
      (Matrix.vandermonde ω)ᵀ * Matrix.diagonal (fun p ↦ d p * h q₀) * Matrix.vandermonde ω := by
    ext i j
    have hPA : (P * A) i ⟨j.1, by omega⟩ = A (⟨i.1, by omega⟩, q₀) ⟨j.1, by omega⟩ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ((⟨i.1, by omega⟩, q₀) : Fin n₁ × Fin s)]
      · simp [P]
      · intro jp _ hne
        simp [P, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hPAQ_ij : (P * A * Q) i j = A (⟨i.1, by omega⟩, q₀) ⟨j.1, by omega⟩ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j.1, by omega⟩ : Fin n₂)]
      · simp [Q, hPA]
      · intro j₂ _ hne
        simp [Q, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hPAQ_ij, Matrix.mul_apply]
    simp only [A, vecHankelLift_apply, groundTruthMatrix_apply, hsteer, Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.vandermonde_apply, pow_add]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hω_inj : Function.Injective ω := by
    intro p q hpq
    by_contra hne
    exact hτ p q hne hpq
  have hvand_ne : (Matrix.vandermonde ω).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hω_inj
  have hdiag_ne : (Matrix.diagonal (fun p : Fin r ↦ d p * h q₀)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ mul_ne_zero (hd p) hq₀
  have hdet_ne : (P * A * Q).det ≠ 0 := by
    rw [hPAQ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hvand_ne hdiag_ne) hvand_ne
  have hrank_ge : r ≤ (P * A * Q).rank := by
    calc r = (1 : Matrix (Fin r) (Fin r) ℂ).rank := by simp
      _ = ((P * A * Q) * (P * A * Q)⁻¹).rank := by
        rw [Matrix.mul_nonsing_inv (P * A * Q) (isUnit_iff_ne_zero.mpr hdet_ne)]
      _ ≤ (P * A * Q).rank := Matrix.rank_mul_le_left (P * A * Q) (P * A * Q)⁻¹
  calc r ≤ (P * A * Q).rank := hrank_ge
    _ ≤ (P * A).rank := Matrix.rank_mul_le_left (P * A) Q
    _ ≤ A.rank := Matrix.rank_mul_le_right P A

/-- Normalized Hankel lift operator $\mathcal{G} = \mathcal{H} \mathcal{D}^{-1} :
\mathbb{C}^{s \times n} \to \mathbb{C}^{(n_1 \times s) \times n_2}$ (`iccFIHT.tex`, line 420). -/
noncomputable def normHankelLift {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  vecHankelLift hn (weightScaleInvOp n₁ n₂ X)

theorem normHankelLift_def {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    normHankelLift hn X = vecHankelLift hn (weightScaleInvOp n₁ n₂ X) := rfl

@[simp, grind =]
theorem normHankelLift_apply {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) (jp : Fin n₁ × Fin s) (j₂ : Fin n₂) :
    normHankelLift hn X jp j₂ =
      ((Real.sqrt (hankelWeight n₁ n₂ (⟨jp.1.1 + j₂.1, by omega⟩ : Fin n)))⁻¹ : ℂ) *
        X jp.2 ⟨jp.1.1 + j₂.1, by omega⟩ := rfl

@[simp, grind =]
theorem normHankelLift_zero {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) :
    normHankelLift hn (0 : Matrix (Fin s) (Fin n) ℂ) = 0 := by
  ext jp j₂; simp

theorem normHankelLift_add {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (X Y : Matrix (Fin s) (Fin n) ℂ) :
    normHankelLift hn (X + Y) = normHankelLift hn X + normHankelLift hn Y := by
  ext jp j₂; simp [mul_add]

theorem normHankelLift_sub {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (X Y : Matrix (Fin s) (Fin n) ℂ) :
    normHankelLift hn (X - Y) = normHankelLift hn X - normHankelLift hn Y := by
  ext jp j₂; simp [mul_sub]

theorem normHankelLift_smul {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) (c : ℂ)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    normHankelLift hn (c • X) = c • normHankelLift hn X := by
  ext jp j₂; simp [mul_left_comm]

/-- Applying $\mathcal{G} = \mathcal{H}\mathcal{D}^{-1}$ to $\mathcal{D}(\bm{X})$ recovers
$\mathcal{H}(\bm{X})$ (`iccFIHT.tex`, line 420: $\bm{Z}_k = \mathcal{G}\mathcal{D}(\bm{X}_k)$). -/
@[simp, grind =]
theorem normHankelLift_weightScaleOp {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    normHankelLift hn (weightScaleOp n₁ n₂ X) = vecHankelLift hn X := by
  rw [normHankelLift, weightScaleInvOp_weightScaleOp hn₁ hn₂ hn]

/-- Adjoint operator $\mathcal{G}^* : \mathbb{C}^{(n_1 \times s) \times n_2} \to
\mathbb{C}^{s \times n}$ summing anti-diagonals scaled by $w_i^{-1/2}$
(`iccFIHT.tex`, line 422). -/
noncomputable def normHankelAdjoint {s n₁ n₂ : ℕ} (n : ℕ)
    (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) : Matrix (Fin s) (Fin n) ℂ :=
  fun p i ↦ ((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) *
    ∑ jk ∈ hankelAntiDiag n₁ n₂ i, Z (jk.1, p) jk.2

theorem normHankelAdjoint_def {s n₁ n₂ : ℕ} (n : ℕ)
    (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    normHankelAdjoint n Z = fun p i ↦ ((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) *
      ∑ jk ∈ hankelAntiDiag n₁ n₂ i, Z (jk.1, p) jk.2 := rfl

@[simp, grind =]
theorem normHankelAdjoint_apply {s n₁ n₂ n : ℕ}
    (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (p : Fin s) (i : Fin n) :
    normHankelAdjoint n Z p i = ((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) *
      ∑ jk ∈ hankelAntiDiag n₁ n₂ i, Z (jk.1, p) jk.2 := rfl

@[simp, grind =]
theorem normHankelAdjoint_zero {s n₁ n₂ n : ℕ} :
    normHankelAdjoint n (0 : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) = 0 := by
  ext p i; simp

theorem normHankelAdjoint_add {s n₁ n₂ n : ℕ}
    (Z W : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    normHankelAdjoint n (Z + W) = normHankelAdjoint n Z + normHankelAdjoint n W := by
  ext p i; simp [Finset.sum_add_distrib, mul_add]

theorem normHankelAdjoint_sub {s n₁ n₂ n : ℕ}
    (Z W : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    normHankelAdjoint n (Z - W) = normHankelAdjoint n Z - normHankelAdjoint n W := by
  ext p i; simp [Finset.sum_sub_distrib, mul_sub]

theorem normHankelAdjoint_smul {s n₁ n₂ n : ℕ} (c : ℂ)
    (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    normHankelAdjoint n (c • Z) = c • normHankelAdjoint n Z := by
  ext p i; simp [← Finset.mul_sum, mul_left_comm]

private lemma sum_prod_eq_sum_hankelAntiDiag {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n + 1)
    {α : Type*} [AddCommMonoid α] (f : Fin n₁ × Fin n₂ → α) :
    ∑ jk : Fin n₁ × Fin n₂, f jk = ∑ i : Fin n, ∑ jk ∈ hankelAntiDiag n₁ n₂ i, f jk := by
  symm
  convert Finset.sum_fiberwise_of_maps_to
    (g := fun jk : Fin n₁ × Fin n₂ ↦ (⟨jk.1.1 + jk.2.1, by omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _) f using 3 with i _ jk
  simp [hankelAntiDiag, Fin.ext_iff]

/-- Exact Frobenius adjointness between $\mathcal{G}$ and $\mathcal{G}^*$:
$\langle \mathcal{G}(\bm{X}), \bm{Z} \rangle_{\mathsf{F}} =
\langle \bm{X}, \mathcal{G}^*(\bm{Z}) \rangle_{\mathsf{F}}$. -/
theorem frobInner_normHankelLift_left {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    frobInner (normHankelLift hn X) Z = frobInner X (normHankelAdjoint n Z) := by
  rw [frobInner_eq_sum, frobInner_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hprod := (Fintype.sum_prod_type
    (fun jk : Fin n₁ × Fin n₂ ↦ star (normHankelLift hn X (jk.1, p) jk.2) * Z (jk.1, p) jk.2)).symm
  rw [hprod, sum_prod_eq_sum_hankelAntiDiag hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [normHankelAdjoint_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jk hjk ↦ ?_
  have hi : (⟨jk.1.1 + jk.2.1, by omega⟩ : Fin n) = i := Fin.ext (mem_hankelAntiDiag_iff.mp hjk)
  simp only [normHankelLift_apply, hi, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ring

theorem frobInner_normHankelAdjoint_left {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (X : Matrix (Fin s) (Fin n) ℂ) :
    frobInner (normHankelAdjoint n Z) X = frobInner Z (normHankelLift hn X) := by
  rw [← star_frobInner, ← frobInner_normHankelLift_left hn, star_frobInner]

/-- $\mathcal{G}^* \mathcal{G} = \mathcal{I}$: the normalized Hankel lift $\mathcal{G}$ is a
left-invertible isometry (`iccFIHT.tex`, line 420). -/
@[simp, grind =]
theorem normHankelAdjoint_normHankelLift {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    normHankelAdjoint n (normHankelLift hn X) = X := by
  ext p i
  simp only [normHankelAdjoint_apply]
  have hsum : ∑ jk ∈ hankelAntiDiag n₁ n₂ i, normHankelLift hn X (jk.1, p) jk.2 =
      (hankelWeight n₁ n₂ i : ℂ) *
        (((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) * X p i) := by
    calc ∑ jk ∈ hankelAntiDiag n₁ n₂ i, normHankelLift hn X (jk.1, p) jk.2
        = ∑ _jk ∈ hankelAntiDiag n₁ n₂ i,
            (((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) * X p i) := by
            refine Finset.sum_congr rfl fun jk hjk ↦ ?_
            have hi : (⟨jk.1.1 + jk.2.1, by omega⟩ : Fin n) = i :=
              Fin.ext (mem_hankelAntiDiag_iff.mp hjk)
            simp [normHankelLift_apply, hi]
      _ = (hankelWeight n₁ n₂ i : ℂ) *
            (((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) * X p i) := by
            rw [Finset.sum_const, nsmul_eq_mul, hankelWeight_def]
  rw [hsum]
  have hw := sqrt_hankelWeight_ne_zero hn₁ hn₂ hn i
  have hsq : (Real.sqrt (hankelWeight n₁ n₂ i) : ℂ) * (Real.sqrt (hankelWeight n₁ n₂ i) : ℂ) =
      (hankelWeight n₁ n₂ i : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (hankelWeight n₁ n₂ i))
  rw [← hsq]
  calc ((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) *
        (((Real.sqrt (hankelWeight n₁ n₂ i) : ℂ) * (Real.sqrt (hankelWeight n₁ n₂ i) : ℂ)) *
          (((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) * X p i))
      = (((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ) * (Real.sqrt (hankelWeight n₁ n₂ i) : ℂ)) *
          ((Real.sqrt (hankelWeight n₁ n₂ i) : ℂ) * ((Real.sqrt (hankelWeight n₁ n₂ i))⁻¹ : ℂ)) *
          X p i := by ring
    _ = X p i := by rw [inv_mul_cancel₀ hw, mul_inv_cancel₀ hw, one_mul, one_mul]

/-- The normalized Hankel lift $\mathcal{G}$ preserves the Frobenius inner product. -/
@[simp, grind =]
theorem frobInner_normHankelLift_self {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (X Y : Matrix (Fin s) (Fin n) ℂ) :
    frobInner (normHankelLift hn X) (normHankelLift hn Y) = frobInner X Y := by
  rw [frobInner_normHankelLift_left hn, normHankelAdjoint_normHankelLift hn₁ hn₂ hn]

open scoped Matrix.Norms.Frobenius in
/-- The normalized Hankel lift $\mathcal{G}$ is a Frobenius-norm isometry:
$\|\mathcal{G}(\bm{X})\|_{\mathsf{F}} = \|\bm{X}\|_{\mathsf{F}}$. -/
@[simp, grind =]
theorem frobenius_norm_normHankelLift {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    ‖normHankelLift hn X‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← frobInner_self_re (normHankelLift hn X), ← frobInner_self_re X,
    frobInner_normHankelLift_self hn₁ hn₂ hn]

/-- The orthogonal projection $\mathcal{G}\mathcal{G}^* : \mathbb{C}^{(n_1 \times s) \times n_2}
\to \mathbb{C}^{(n_1 \times s) \times n_2}$ onto the vectorized Hankel subspace
(`iccFIHT.tex`, lines 423, 433). -/
noncomputable def normHankelProj {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  normHankelLift hn (normHankelAdjoint n Z)

theorem normHankelProj_def {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    normHankelProj hn Z = normHankelLift hn (normHankelAdjoint n Z) := rfl

/-- The complementary projection $(\mathcal{I} - \mathcal{G}\mathcal{G}^*) :
\mathbb{C}^{(n_1 \times s) \times n_2} \to \mathbb{C}^{(n_1 \times s) \times n_2}$ measuring
deviation from the vectorized Hankel structure (`iccFIHT.tex`, lines 423, 433, 450). -/
noncomputable def normHankelComplProj {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  Z - normHankelProj hn Z

theorem normHankelComplProj_def {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    normHankelComplProj hn Z = Z - normHankelProj hn Z := rfl

@[simp, grind =]
theorem normHankelProj_normHankelLift {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    normHankelProj hn (normHankelLift hn X) = normHankelLift hn X := by
  rw [normHankelProj, normHankelAdjoint_normHankelLift hn₁ hn₂ hn]

@[simp, grind =]
theorem normHankelComplProj_normHankelLift {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    normHankelComplProj hn (normHankelLift hn X) = 0 := by
  rw [normHankelComplProj, normHankelProj_normHankelLift hn₁ hn₂ hn, sub_self]

/-- Every lifted matrix $\mathcal{H}(\bm{X}) = \mathcal{G}\mathcal{D}(\bm{X})$ satisfies the
vectorized Hankel structural constraint $(\mathcal{I} - \mathcal{G}\mathcal{G}^*)(\mathcal{H}
(\bm{X})) = \bm{0}$ (`iccFIHT.tex`, line 423). -/
@[simp, grind =]
theorem normHankelComplProj_vecHankelLift {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    normHankelComplProj hn (vecHankelLift hn X) = 0 := by
  rw [← normHankelLift_weightScaleOp hn₁ hn₂ hn, normHankelComplProj_normHankelLift hn₁ hn₂ hn]

@[simp, grind =]
theorem normHankelProj_idem {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    normHankelProj hn (normHankelProj hn Z) = normHankelProj hn Z :=
  normHankelProj_normHankelLift hn₁ hn₂ hn (normHankelAdjoint n Z)

@[simp, grind =]
theorem normHankelComplProj_idem {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    normHankelComplProj hn (normHankelComplProj hn Z) = normHankelComplProj hn Z := by
  simp [normHankelComplProj, normHankelProj, normHankelAdjoint_sub,
    normHankelAdjoint_normHankelLift hn₁ hn₂ hn]

theorem frobInner_normHankelProj_left {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z W : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    frobInner (normHankelProj hn Z) W = frobInner (normHankelAdjoint n Z) (normHankelAdjoint n W) :=
  frobInner_normHankelLift_left hn (normHankelAdjoint n Z) W

theorem frobInner_normHankelProj_selfAdj {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z W : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    frobInner (normHankelProj hn Z) W = frobInner Z (normHankelProj hn W) := by
  rw [frobInner_normHankelProj_left hn, frobInner_normHankelAdjoint_left hn, normHankelProj]

theorem frobInner_normHankelProj_normHankelComplProj {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (Z W : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    frobInner (normHankelProj hn Z) (normHankelComplProj hn W) = 0 := by
  rw [normHankelComplProj, frobInner_sub_right, ← frobInner_normHankelProj_selfAdj hn,
    normHankelProj_idem hn₁ hn₂ hn, sub_self]

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean decomposition of the Frobenius norm across $\mathcal{G}\mathcal{G}^*$ and
$\mathcal{I} - \mathcal{G}\mathcal{G}^*$. -/
theorem frobenius_norm_sq_eq_normHankelProj_add_compl {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    ‖Z‖ ^ 2 = ‖normHankelProj hn Z‖ ^ 2 + ‖normHankelComplProj hn Z‖ ^ 2 := by
  have hsplit : Z = normHankelProj hn Z + normHankelComplProj hn Z := by
    simp [normHankelComplProj]
  conv_lhs => rw [hsplit]
  exact frobenius_norm_add_sq_of_re_frobInner_eq_zero
    (by simp [frobInner_normHankelProj_normHankelComplProj hn₁ hn₂ hn])

open scoped Matrix.Norms.Frobenius in
/-- $\mathcal{G}\mathcal{G}^*$ is non-expansive in the Frobenius norm:
$\|\mathcal{G}\mathcal{G}^*(\bm{Z})\|_{\mathsf{F}} \le \|\bm{Z}\|_{\mathsf{F}}$. -/
theorem frobenius_norm_normHankelProj_le {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    ‖normHankelProj hn Z‖ ≤ ‖Z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_normHankelProj_add_compl hn₁ hn₂ hn Z]
  exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- $\mathcal{I} - \mathcal{G}\mathcal{G}^*$ is non-expansive in the Frobenius norm:
$\|(\mathcal{I} - \mathcal{G}\mathcal{G}^*)(\bm{Z})\|_{\mathsf{F}} \le \|\bm{Z}\|_{\mathsf{F}}$. -/
theorem frobenius_norm_normHankelComplProj_le {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    ‖normHankelComplProj hn Z‖ ≤ ‖Z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_normHankelProj_add_compl hn₁ hn₂ hn Z]
  exact le_add_of_nonneg_left (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- $\mathcal{G}^*$ is non-expansive in the Frobenius norm:
$\|\mathcal{G}^*(\bm{Z})\|_{\mathsf{F}} = \|\mathcal{G}\mathcal{G}^*(\bm{Z})\|_{\mathsf{F}}
\le \|\bm{Z}\|_{\mathsf{F}}$. -/
theorem frobenius_norm_normHankelAdjoint_le {s n n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (Z : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    ‖normHankelAdjoint n Z‖ ≤ ‖Z‖ := by
  rw [← frobenius_norm_normHankelLift hn₁ hn₂ hn (normHankelAdjoint n Z)]
  exact frobenius_norm_normHankelProj_le hn₁ hn₂ hn Z

end VectorizedHankelLift

end Papers.arxiv_2410_08607
