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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Core Definitions and Spectral Foundations for `arXiv:2405.06359`

This module defines the standing Quantum Linear Systems Problem (QLSP) setup and core operators
used in Rui-Bin Xu, Zhu-Jun Zheng, and Zheng Zheng, *Quantum Krylov-Subspace Method Based Linear
Solver* (`arXiv:2405.06359`), Sections 1 and 2.1 (`main.tex:49-128`).

## Main definitions

* `Papers.arxiv_2405_06359.IsDSparse`: row- and column-sparsity condition for a matrix.
* `Papers.arxiv_2405_06359.HasQLSPEigenvalues`: standing QLSP spectral condition
  $\lambda_i \in [-1, -1/\kappa] \cup [1/\kappa, 1]$ for a Hermitian matrix (`main.tex:50`).
* `Papers.arxiv_2405_06359.timeEvol`: real-time unitary evolution $e^{-i \mathcal{H} t}$.
* `Papers.arxiv_2405_06359.matrixSin`: matrix sine
  $\sin(A) = \frac{1}{2i}(e^{i A} - e^{-i A})$ used in Eq. (2) (`main.tex:77-78`).
* `Papers.arxiv_2405_06359.classicalKrylovSubspace` and
  `Papers.arxiv_2405_06359.quantumKrylovSubspace`: classical and quantum Krylov subspaces
  $\mathcal{K}_M(\ket{\bm{b}}, \mathcal{H})$ and
  $\mathcal{K}_M(\ket{\bm{b}}, e^{-i \mathcal{H}\tau})$ (`main.tex:98-105`).
* `Papers.arxiv_2405_06359.vandermondeBridgeMatrix`: scaled Vandermonde matrix
  $[\bm{M}]_{kl} = (-i l \tau)^k / k!$ (`main.tex:114`).
* `Papers.arxiv_2405_06359.projectedMatrix` and `Papers.arxiv_2405_06359.projectedRhs`:
  reduced linear-system matrix $\mathcal{F}(\mathcal{H})$ and vector $\bm{s}$ (`main.tex:123-128`).

## Main results

* `Papers.arxiv_2405_06359.timeEvol_mem_unitaryGroup`: $e^{-i\mathcal{H}t}$ is unitary for
  Hermitian $\mathcal{H}$.
* `Papers.arxiv_2405_06359.isUnit_of_hasQLSPEigenvalues`: QLSP-admissible Hermitian matrices
  are invertible.
* `Papers.arxiv_2405_06359.l2OpNorm_le_one_of_hasQLSPEigenvalues` and
  `Papers.arxiv_2405_06359.norm_apply_le_one_of_hasQLSPEigenvalues`:
  $\|\mathcal{H}\|_{\max} \le \|\mathcal{H}\| \le 1$ (`main.tex:214,231`).
* `Papers.arxiv_2405_06359.one_le_norm_inv_mul_of_hasQLSPEigenvalues` and
  `Papers.arxiv_2405_06359.norm_inv_mul_le_kappa_of_hasQLSPEigenvalues`:
  $1 \le \|\mathcal{H}^{-1}\ket{\bm{b}}\| \le \kappa$ for any unit state $\ket{\bm{b}}$
  (`main.tex:202`, Childs–Kothari–Somma Corollary 10).
-/

public section

namespace Papers.arxiv_2405_06359

open scoped Matrix ComplexConjugate

section StandingDefinitions

variable {ι : Type*}

/-- A matrix `H` is `d`-sparse if every row and every column has at most `d` nonzero entries
(`main.tex:50`). -/
def IsDSparse (d : ℕ) (H : Matrix ι ι ℂ) : Prop :=
  (∀ i : ι, ∃ S : Finset ι, S.card ≤ d ∧ ∀ j, H i j ≠ 0 → j ∈ S) ∧
  (∀ j : ι, ∃ S : Finset ι, S.card ≤ d ∧ ∀ i, H i j ≠ 0 → i ∈ S)

/-- Characterization of `IsDSparse` via row and column filter cardinalities on a finite
index set. -/
theorem isDSparse_iff_card_filter [Fintype ι] (d : ℕ) (H : Matrix ι ι ℂ) :
    IsDSparse d H ↔
      (∀ i : ι, (Finset.univ.filter fun j ↦ H i j ≠ 0).card ≤ d) ∧
      (∀ j : ι, (Finset.univ.filter fun i ↦ H i j ≠ 0).card ≤ d) := by
  classical
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨S, hScard, hS⟩ := hrow i
      exact (Finset.card_le_card fun j hj ↦ hS j (Finset.mem_filter.mp hj).2).trans hScard
    · obtain ⟨S, hScard, hS⟩ := hcol j
      exact (Finset.card_le_card fun i hi ↦ hS i (Finset.mem_filter.mp hi).2).trans hScard
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun i ↦ ⟨Finset.univ.filter (fun j ↦ H i j ≠ 0), hrow i, ?_⟩,
      fun j ↦ ⟨Finset.univ.filter (fun i ↦ H i j ≠ 0), hcol j, ?_⟩⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩

/-- Standing QLSP spectral assumption (`main.tex:50`): every eigenvalue of the Hermitian matrix `H`
lies in `[-1, -1/κ] ∪ [1/κ, 1]`, i.e., `1 / κ ≤ |λ_i| ≤ 1`. -/
def HasQLSPEigenvalues [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (κ : ℝ) : Prop :=
  1 ≤ κ ∧ ∀ i : ι, 1 / κ ≤ |hH.eigenvalues i| ∧ |hH.eigenvalues i| ≤ 1

/-- Equivalent interval form of `HasQLSPEigenvalues`: every eigenvalue lies in
`[-1, -1/κ] ∪ [1/κ, 1]`. -/
theorem hasQLSPEigenvalues_iff_mem_union [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (κ : ℝ) :
    HasQLSPEigenvalues hH κ ↔
      1 ≤ κ ∧ ∀ i : ι, hH.eigenvalues i ∈ Set.Icc (-1) (-(1 / κ)) ∪ Set.Icc (1 / κ) 1 := by
  refine and_congr_right fun hκ1 ↦ forall_congr' fun i ↦ ?_
  have hκpos : 0 < 1 / κ := by
    have : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
    positivity
  constructor
  · rintro ⟨hlo, hhi⟩
    rw [abs_le] at hhi
    rcases le_or_gt 0 (hH.eigenvalues i) with hpos | hneg
    · right
      rw [abs_of_nonneg hpos] at hlo
      exact ⟨hlo, hhi.2⟩
    · left
      rw [abs_of_neg hneg] at hlo
      exact ⟨hhi.1, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hneg : hH.eigenvalues i < 0 := by linarith
      rw [abs_of_neg hneg]
      exact ⟨by linarith, by linarith⟩
    · have hpos : 0 ≤ hH.eigenvalues i := by linarith
      rw [abs_of_nonneg hpos]
      exact ⟨h1, h2⟩

/-- Real-time quantum evolution operator `exp (-i * t • H)` with `ℏ = 1` (`main.tex:105`). -/
noncomputable def timeEvol [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- Matrix sine `sin(A) = (e^{i A} - e^{-i A}) / (2i)` (`main.tex:77-78`). -/
noncomputable def matrixSin [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((2 * Complex.I)⁻¹ : ℂ) • (NormedSpace.exp (Complex.I • A) - NormedSpace.exp (-Complex.I • A))

/-- Classical Krylov basis vector `H ^ k |b⟩` (`main.tex:98-101`). -/
noncomputable def krylovVec [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (k : ℕ) : EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H ^ k) b

/-- Classical `M`-order Krylov subspace `K_M(|b⟩, H) = span {H^k |b⟩ : k < M}`
(`main.tex:98-99`). -/
noncomputable def classicalKrylovSubspace [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (M : ℕ) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  Submodule.span ℂ (Set.range fun k : Fin M ↦ krylovVec H b k.1)

/-- Quantum Krylov basis state `|φ_n⟩ = e^{-i H n τ} |b⟩` (`main.tex:118`). -/
noncomputable def quantumKrylovBasis [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) (n : ℕ) : EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (timeEvol H ((n : ℝ) * τ)) b

/-- Quantum `M`-order Krylov subspace `K_M(|b⟩, e^{-i H τ}) = span {|φ_n⟩ : n < M}`
(`main.tex:105,118`). -/
noncomputable def quantumKrylovSubspace [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) (M : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  Submodule.span ℂ (Set.range fun n : Fin M ↦ quantumKrylovBasis H b τ n.1)

/-- Linear combination `∑_{n=0}^{M-1} c_n |φ_n⟩` in the quantum Krylov subspace
(`main.tex:105,118`). -/
noncomputable def krylovState [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) {M : ℕ}
    (c : Fin M → ℂ) : EuclideanSpace ℂ ι :=
  ∑ n : Fin M, c n • quantumKrylovBasis H b τ n.1

/-- Linear combination `∑_{k=0}^{M-1} ĉ_k H^k |b⟩` in the classical Krylov subspace
(`main.tex:101`). -/
noncomputable def classicalKrylovState [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) {M : ℕ}
    (cHat : Fin M → ℂ) : EuclideanSpace ℂ ι :=
  ∑ k : Fin M, cHat k • krylovVec H b k.1

/-- Scaled Vandermonde bridge matrix `[M]_{k l} = (-i l τ)^k / k!` relating quantum and classical
Krylov expansion coefficients (`main.tex:114`). -/
noncomputable def vandermondeBridgeMatrix (M : ℕ) (τ : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun k l ↦ (-Complex.I * (l.1 : ℂ) * (τ : ℂ)) ^ k.1 / (k.1.factorial : ℂ)

/-- Projected Krylov-subspace matrix `[F(H)]_{n' n} = ⟨φ_{n'} | H | φ_n⟩`
(`main.tex:123,127`). -/
noncomputable def projectedMatrix [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun n' n ↦
    inner ℂ (quantumKrylovBasis H b τ n'.1)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (quantumKrylovBasis H b τ n.1))

/-- Projected right-hand side vector `[s]_{n'} = ⟨φ_{n'} | φ_0⟩` (`main.tex:123,127`). -/
noncomputable def projectedRhs [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) (M : ℕ) : Fin M → ℂ :=
  fun n' ↦ inner ℂ (quantumKrylovBasis H b τ n'.1) (quantumKrylovBasis H b τ 0)

/-- Characterization of `IsDSparse` by row and column support finsets. -/
theorem isDSparse_iff (d : ℕ) (H : Matrix ι ι ℂ) :
    IsDSparse d H ↔
      (∀ i : ι, ∃ S : Finset ι, S.card ≤ d ∧ ∀ j, H i j ≠ 0 → j ∈ S) ∧
      (∀ j : ι, ∃ S : Finset ι, S.card ≤ d ∧ ∀ i, H i j ≠ 0 → i ∈ S) := by rfl

/-- Characterization of `HasQLSPEigenvalues` by `1 ≤ κ` and eigenvalue bounds. -/
theorem hasQLSPEigenvalues_iff [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (κ : ℝ) :
    HasQLSPEigenvalues hH κ ↔
      1 ≤ κ ∧ ∀ i : ι, 1 / κ ≤ |hH.eigenvalues i| ∧ |hH.eigenvalues i| ≤ 1 := by rfl

end StandingDefinitions

section BasicAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit matrix-exponential expression for `timeEvol`. -/
theorem timeEvol_eq (H : Matrix ι ι ℂ) (t : ℝ) :
    timeEvol H t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by rfl

/-- Explicit exponential expression for `matrixSin`. -/
theorem matrixSin_eq (A : Matrix ι ι ℂ) :
    matrixSin A =
      ((2 * Complex.I)⁻¹ : ℂ) •
        (NormedSpace.exp (Complex.I • A) - NormedSpace.exp (-Complex.I • A)) := by rfl

/-- Explicit action formula for `krylovVec`. -/
theorem krylovVec_eq (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (k : ℕ) :
    krylovVec H b k = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H ^ k) b := by rfl

/-- Explicit action formula for `quantumKrylovBasis`. -/
theorem quantumKrylovBasis_eq (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) (n : ℕ) :
    quantumKrylovBasis H b τ n =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (timeEvol H ((n : ℝ) * τ)) b := by rfl

/-- Span formula for `classicalKrylovSubspace`. -/
theorem classicalKrylovSubspace_eq (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (M : ℕ) :
    classicalKrylovSubspace H b M =
      Submodule.span ℂ (Set.range fun k : Fin M ↦ krylovVec H b k.1) := by rfl

/-- Span formula for `quantumKrylovSubspace`. -/
theorem quantumKrylovSubspace_eq (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) (M : ℕ) :
    quantumKrylovSubspace H b τ M =
      Submodule.span ℂ (Set.range fun n : Fin M ↦ quantumKrylovBasis H b τ n.1) := by rfl

/-- Sum formula for `krylovState`. -/
theorem krylovState_eq (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) {M : ℕ}
    (c : Fin M → ℂ) :
    krylovState H b τ c = ∑ n : Fin M, c n • quantumKrylovBasis H b τ n.1 := by rfl

/-- Sum formula for `classicalKrylovState`. -/
theorem classicalKrylovState_eq (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) {M : ℕ}
    (cHat : Fin M → ℂ) :
    classicalKrylovState H b cHat = ∑ k : Fin M, cHat k • krylovVec H b k.1 := by rfl

/-- Entrywise formula for `vandermondeBridgeMatrix`. -/
theorem vandermondeBridgeMatrix_apply (M : ℕ) (τ : ℝ) (k l : Fin M) :
    vandermondeBridgeMatrix M τ k l =
      (-Complex.I * (l.1 : ℂ) * (τ : ℂ)) ^ k.1 / (k.1.factorial : ℂ) := by rfl

/-- Entrywise formula for `projectedMatrix`. -/
theorem projectedMatrix_apply (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) (M : ℕ)
    (n' n : Fin M) :
    projectedMatrix H b τ M n' n =
      inner ℂ (quantumKrylovBasis H b τ n'.1)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (quantumKrylovBasis H b τ n.1)) := by rfl

/-- Entrywise formula for `projectedRhs`. -/
theorem projectedRhs_apply (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) (M : ℕ)
    (n' : Fin M) :
    projectedRhs H b τ M n' =
      inner ℂ (quantumKrylovBasis H b τ n'.1) (quantumKrylovBasis H b τ 0) := by rfl

/-- `timeEvol H 0 = 1`. -/
@[simp]
theorem timeEvol_zero (H : Matrix ι ι ℂ) : timeEvol H 0 = 1 := by
  simp [timeEvol]

/-- `quantumKrylovBasis H b τ 0 = b`. -/
@[simp]
theorem quantumKrylovBasis_zero (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (τ : ℝ) :
    quantumKrylovBasis H b τ 0 = b := by
  simp [quantumKrylovBasis]

/-- `krylovVec H b 0 = b`. -/
@[simp]
theorem krylovVec_zero (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    krylovVec H b 0 = b := by
  simp [krylovVec]

/-- Semigroup law `e^{-i H (s + t)} = e^{-i H s} e^{-i H t}` (`main.tex:161`). -/
theorem timeEvol_add (H : Matrix ι ι ℂ) (s t : ℝ) :
    timeEvol H (s + t) = timeEvol H s * timeEvol H t := by
  open scoped Matrix.Norms.L2Operator in
  unfold timeEvol
  have hscalar : (-Complex.I * ((s + t : ℝ) : ℂ)) =
      (-Complex.I * (s : ℂ)) + (-Complex.I * (t : ℂ)) := by
    push_cast
    ring
  rw [hscalar, NormedSpace.exp_add_smul]

/-- Time-evolution operators at any two times commute (`main.tex:161`). -/
theorem timeEvol_commute (H : Matrix ι ι ℂ) (s t : ℝ) :
    Commute (timeEvol H s) (timeEvol H t) := by
  rw [Commute, SemiconjBy, ← timeEvol_add, ← timeEvol_add, add_comm]

/-- `e^{-i H n τ} = (e^{-i H τ})^n` for natural multiples of `τ` (`main.tex:105`). -/
theorem timeEvol_nat_mul (H : Matrix ι ι ℂ) (τ : ℝ) (n : ℕ) :
    timeEvol H ((n : ℝ) * τ) = (timeEvol H τ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, timeEvol_add, ih, pow_succ]

/-- `timeEvol H (-t) * timeEvol H t = 1`. -/
theorem timeEvol_neg_mul (H : Matrix ι ι ℂ) (t : ℝ) :
    timeEvol H (-t) * timeEvol H t = 1 := by
  rw [← timeEvol_add, neg_add_cancel, timeEvol_zero]

/-- `timeEvol H t * timeEvol H (-t) = 1`. -/
theorem timeEvol_mul_neg (H : Matrix ι ι ℂ) (t : ℝ) :
    timeEvol H t * timeEvol H (-t) = 1 := by
  rw [← timeEvol_add, add_neg_cancel, timeEvol_zero]

/-- `H` commutes with `e^{-i H t}` (`main.tex:161`). -/
theorem commute_timeEvol (H : Matrix ι ι ℂ) (t : ℝ) :
    Commute H (timeEvol H t) := by
  unfold timeEvol
  exact (Commute.smul_right (Commute.refl H) _).exp_right

/-- Conjugate transpose of `timeEvol H t` for Hermitian `H` is `timeEvol H (-t)`. -/
theorem conjTranspose_timeEvol {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (timeEvol H t)ᴴ = timeEvol H (-t) := by
  unfold timeEvol
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp [mul_comm]

/-- Real-time evolution `e^{-i H t}` is unitary whenever `H` is Hermitian. -/
theorem timeEvol_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    timeEvol H t ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (timeEvol H t)ᴴ * timeEvol H t = 1
  rw [conjTranspose_timeEvol hH t, timeEvol_neg_mul]

/-- Unitary evolution preserves Euclidean norm on `EuclideanSpace ℂ ι`. -/
theorem norm_timeEvol_mulVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (timeEvol H t) v‖ = ‖v‖ :=
  (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (timeEvol H t)).mp
    (timeEvol_mem_unitaryGroup hH t) v

/-- The Euclidean operator norm of `e^{-i H t}` is at most `1` for Hermitian `H`. -/
theorem norm_toEuclideanCLM_timeEvol_le_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (timeEvol H t)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, norm_timeEvol_mulVec hH t v]

/-- Each quantum Krylov basis state `|φ_n⟩` has the same norm as `|b⟩`. -/
theorem norm_quantumKrylovBasis {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (b : EuclideanSpace ℂ ι) (τ : ℝ) (n : ℕ) :
    ‖quantumKrylovBasis H b τ n‖ = ‖b‖ :=
  norm_timeEvol_mulVec hH ((n : ℝ) * τ) b

/-- Matrix sine is an odd function: `sin(-A) = -sin(A)`. -/
theorem matrixSin_neg (A : Matrix ι ι ℂ) : matrixSin (-A) = -matrixSin A := by
  unfold matrixSin
  have h1 : Complex.I • (-A) = -Complex.I • A := by rw [smul_neg, neg_smul]
  have h2 : (-Complex.I) • (-A) = Complex.I • A := by rw [smul_neg, neg_smul, neg_neg]
  rw [h1, h2, ← neg_sub, smul_neg]

/-- Matrix sine formula `e^{-i A} - e^{i A} = -2 i sin(A)` (`main.tex:75-77`). -/
theorem exp_neg_I_sub_exp_I_eq (A : Matrix ι ι ℂ) :
    NormedSpace.exp (-Complex.I • A) - NormedSpace.exp (Complex.I • A) =
      (-2 * Complex.I) • matrixSin A := by
  unfold matrixSin
  rw [smul_smul]
  have h : (-2 * Complex.I) * (2 * Complex.I)⁻¹ = (-1 : ℂ) := by
    have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    calc
      (-2 * Complex.I) * (2 * Complex.I)⁻¹ = -(2 * Complex.I * (2 * Complex.I)⁻¹) := by ring
      _ = -1 := by rw [mul_inv_cancel₀ hne]
  rw [h, neg_one_smul, neg_sub]

end BasicAPI

section SpectralProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplicative action of `Matrix.toEuclideanCLM`: `(A * B) v = A (B v)`. -/
theorem toEuclideanCLM_mul_apply (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A * B) v =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B v) := by
  rw [map_mul]
  rfl

/-- Inner-product action of `Matrix.toEuclideanCLM A` equals `inner` with `Aᴴ` on the left. -/
theorem inner_toEuclideanCLM_right (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ x (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A y) =
      inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Aᴴ x) y := by
  have hadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Aᴴ := by
    change star (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (star A)
    exact (map_star (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) A).symm
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj]

omit [Fintype ι] in
/-- A real diagonal matrix `diag(d_i)` is Hermitian. -/
theorem isHermitian_diagonal_ofReal (d : ι → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  simp

/-- Eigenvalue bounds for a real diagonal matrix `diag(d_i)`. -/
theorem hasQLSPEigenvalues_diagonal_ofReal {d : ι → ℝ} {κ : ℝ}
    (hκ : 1 ≤ κ) (hd : ∀ i, 1 / κ ≤ |d i| ∧ |d i| ≤ 1) :
    HasQLSPEigenvalues (isHermitian_diagonal_ofReal d) κ := by
  rw [hasQLSPEigenvalues_iff]
  refine ⟨hκ, fun i ↦ ?_⟩
  set hH := isHermitian_diagonal_ofReal d
  have hroot : (hH.eigenvalues i : ℂ) ∈ (Matrix.diagonal (fun j ↦ (d j : ℂ))).charpoly.roots := by
    rw [hH.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [Matrix.charpoly_diagonal] at hroot
  have hne : (∏ j : ι, (Polynomial.X - Polynomial.C (d j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
  have heval : Polynomial.eval (hH.eigenvalues i : ℂ)
      (∏ j : ι, (Polynomial.X - Polynomial.C (d j : ℂ))) = 0 :=
    (Polynomial.mem_roots hne).mp hroot
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
  obtain ⟨j, _, hj⟩ := heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
  have hEq : hH.eigenvalues i = d j := Complex.ofReal_injective hj
  rw [hEq]
  exact hd j

/-- Action of `Matrix.toEuclideanCLM H` on an eigenvector basis element. -/
theorem toEuclideanCLM_eigenvectorBasis {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (hH.eigenvectorBasis i) =
      (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
  ext j
  have hmul := congr_fun (hH.mulVec_eigenvectorBasis i) j
  simpa [Matrix.ofLp_toEuclideanCLM, Complex.real_smul] using hmul

/-- Squared Euclidean norm of `H v` in terms of the eigenbasis coordinates. -/
theorem norm_sq_toEuclideanCLM_eq_sum_eigenvalues {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v‖ ^ 2 =
      ∑ i : ι, (hH.eigenvalues i) ^ 2 * ‖hH.eigenvectorBasis.repr v i‖ ^ 2 := by
  have hrepr :
      hH.eigenvectorBasis.repr (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v) =
        WithLp.toLp 2 (fun i ↦ (hH.eigenvalues i : ℂ) * hH.eigenvectorBasis.repr v i) := by
    ext i
    rw [OrthonormalBasis.repr_apply_apply, inner_toEuclideanCLM_right, hH.eq,
      toEuclideanCLM_eigenvectorBasis, inner_smul_left]
    simp [OrthonormalBasis.repr_apply_apply]
  rw [← hH.eigenvectorBasis.repr.norm_map, hrepr, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Any QLSP-admissible Hermitian matrix has all eigenvalues nonzero, hence is invertible
(`main.tex:50,70`). -/
theorem isUnit_of_hasQLSPEigenvalues {H : Matrix ι ι ℂ} {hH : H.IsHermitian} {κ : ℝ}
    (hspec : HasQLSPEigenvalues hH κ) : IsUnit H := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hH.det_eq_prod_eigenvalues]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  have hκpos : 0 < 1 / κ := by
    have : 0 < κ := lt_of_lt_of_le zero_lt_one hspec.1
    positivity
  have habs : 0 < |hH.eigenvalues i| := lt_of_lt_of_le hκpos (hspec.2 i).1
  exact Complex.ofReal_ne_zero.mpr (abs_pos.mp habs)

/-- Action of `H⁻¹` on an eigenvector basis element of an invertible Hermitian matrix. -/
theorem toEuclideanCLM_inv_eigenvectorBasis {H : Matrix ι ι ℂ} {hH : H.IsHermitian} {κ : ℝ}
    (hspec : HasQLSPEigenvalues hH κ) (i : ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ (hH.eigenvectorBasis i) =
      ((hH.eigenvalues i)⁻¹ : ℂ) • hH.eigenvectorBasis i := by
  have hunit : IsUnit H := isUnit_of_hasQLSPEigenvalues hspec
  have hne : (hH.eigenvalues i : ℂ) ≠ 0 := by
    have hκpos : 0 < 1 / κ := by
      have : 0 < κ := lt_of_lt_of_le zero_lt_one hspec.1
      positivity
    exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (lt_of_lt_of_le hκpos (hspec.2 i).1))
  have hmul :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (hH.eigenvectorBasis i)) =
      hH.eigenvectorBasis i := by
    rw [← toEuclideanCLM_mul_apply,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det H).mp hunit), map_one]
    rfl
  rw [toEuclideanCLM_eigenvectorBasis, map_smul] at hmul
  calc
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ (hH.eigenvectorBasis i)
      = ((hH.eigenvalues i : ℂ)⁻¹ * (hH.eigenvalues i : ℂ)) •
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ (hH.eigenvectorBasis i) := by
            rw [inv_mul_cancel₀ hne, one_smul]
    _ = (hH.eigenvalues i : ℂ)⁻¹ •
          ((hH.eigenvalues i : ℂ) •
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ (hH.eigenvectorBasis i)) := by
            rw [smul_smul]
    _ = ((hH.eigenvalues i)⁻¹ : ℂ) • hH.eigenvectorBasis i := by
            rw [hmul]

/-- A QLSP-admissible Hermitian matrix satisfies `‖H v‖ ≤ ‖v‖` (`main.tex:50`). -/
theorem norm_toEuclideanCLM_le_of_hasQLSPEigenvalues {H : Matrix ι ι ℂ} {hH : H.IsHermitian}
    {κ : ℝ} (hspec : HasQLSPEigenvalues hH κ) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v‖ ≤ ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_toEuclideanCLM_eq_sum_eigenvalues hH v]
    have hv : ‖v‖ ^ 2 = ∑ i : ι, ‖hH.eigenvectorBasis.repr v i‖ ^ 2 := by
      rw [← hH.eigenvectorBasis.repr.norm_map, EuclideanSpace.norm_sq_eq]
    rw [hv]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle1 : (hH.eigenvalues i) ^ 2 ≤ 1 := by
      have habs := (hspec.2 i).2
      nlinarith [sq_abs (hH.eigenvalues i), abs_nonneg (hH.eigenvalues i)]
    nlinarith [sq_nonneg ‖hH.eigenvectorBasis.repr v i‖]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v), norm_nonneg v]

/-- A QLSP-admissible Hermitian matrix satisfies `(1 / κ) * ‖v‖ ≤ ‖H v‖` (`main.tex:50`). -/
theorem inv_kappa_mul_norm_le_of_hasQLSPEigenvalues {H : Matrix ι ι ℂ} {hH : H.IsHermitian}
    {κ : ℝ} (hspec : HasQLSPEigenvalues hH κ) (v : EuclideanSpace ℂ ι) :
    (1 / κ) * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v‖ := by
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hspec.1
  have hsq : ((1 / κ) * ‖v‖) ^ 2 ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v‖ ^ 2 := by
    rw [mul_pow, norm_sq_toEuclideanCLM_eq_sum_eigenvalues hH v]
    have hv : ‖v‖ ^ 2 = ∑ i : ι, ‖hH.eigenvectorBasis.repr v i‖ ^ 2 := by
      rw [← hH.eigenvectorBasis.repr.norm_map, EuclideanSpace.norm_sq_eq]
    rw [hv, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlo := (hspec.2 i).1
    have hge : (1 / κ) ^ 2 ≤ (hH.eigenvalues i) ^ 2 := by
      have h1 : 0 ≤ 1 / κ := by positivity
      nlinarith [sq_abs (hH.eigenvalues i)]
    nlinarith [sq_nonneg ‖hH.eigenvectorBasis.repr v i‖]
  have hnonneg : 0 ≤ (1 / κ) * ‖v‖ := by positivity
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v)]

/-- The spectral operator norm of a QLSP-admissible matrix is at most `1`
(`main.tex:50,214,231`). -/
theorem l2OpNorm_le_one_of_hasQLSPEigenvalues {H : Matrix ι ι ℂ} {hH : H.IsHermitian} {κ : ℝ}
    (hspec : HasQLSPEigenvalues hH κ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact norm_toEuclideanCLM_le_of_hasQLSPEigenvalues hspec v

/-- Entrywise max-norm bound `‖H‖_max ≤ ‖H‖ ≤ 1` used in Sections 3.2 and 3.3
(`main.tex:214,231`). -/
theorem norm_apply_le_one_of_hasQLSPEigenvalues {H : Matrix ι ι ℂ} {hH : H.IsHermitian} {κ : ℝ}
    (hspec : HasQLSPEigenvalues hH κ) (i j : ι) :
    ‖H i j‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  calc
    ‖H i j‖ ≤ ‖H‖ := Matrix.norm_apply_le_l2_opNorm H i j
    _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ :=
        (Matrix.l2_opNorm_toEuclideanCLM H).symm
    _ ≤ 1 := l2OpNorm_le_one_of_hasQLSPEigenvalues hspec

/-- Lower bound `1 ≤ ‖H⁻¹ |b⟩‖` for any unit vector `|b⟩` when `H` has eigenvalues in
`[-1, -1/κ] ∪ [1/κ, 1]` (`main.tex:202`, citing Corollary 10 of Childs–Kothari–Somma). -/
theorem one_le_norm_inv_mul_of_hasQLSPEigenvalues {H : Matrix ι ι ℂ} {hH : H.IsHermitian} {κ : ℝ}
    (hspec : HasQLSPEigenvalues hH κ) {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) :
    1 ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b‖ := by
  have hunit := isUnit_of_hasQLSPEigenvalues hspec
  have hmul :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b) = b := by
    rw [← toEuclideanCLM_mul_apply,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det H).mp hunit), map_one]
    rfl
  calc
    1 = ‖b‖ := hb.symm
    _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b)‖ := by rw [hmul]
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b‖ :=
        norm_toEuclideanCLM_le_of_hasQLSPEigenvalues hspec _

/-- Upper bound `‖H⁻¹ |b⟩‖ ≤ κ` for any unit vector `|b⟩` when `H` has eigenvalues in
`[-1, -1/κ] ∪ [1/κ, 1]` (`main.tex:50`). -/
theorem norm_inv_mul_le_kappa_of_hasQLSPEigenvalues {H : Matrix ι ι ℂ} {hH : H.IsHermitian} {κ : ℝ}
    (hspec : HasQLSPEigenvalues hH κ) {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b‖ ≤ κ := by
  have hunit := isUnit_of_hasQLSPEigenvalues hspec
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hspec.1
  have hmul :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b) = b := by
    rw [← toEuclideanCLM_mul_apply,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det H).mp hunit), map_one]
    rfl
  have hlo := inv_kappa_mul_norm_le_of_hasQLSPEigenvalues hspec
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b)
  rw [hmul, hb, one_div] at hlo
  exact ((inv_mul_le_iff₀ hκpos).mp hlo).trans_eq (mul_one κ)

/-- If an operator `M` approximates `H⁻¹ |b⟩` within error `ε`, then `1 - ε ≤ ‖M |b⟩‖`
(`main.tex:202`). -/
theorem one_sub_eps_le_norm_of_approx_inv {H : Matrix ι ι ℂ} {hH : H.IsHermitian} {κ ε : ℝ}
    (hspec : HasQLSPEigenvalues hH κ) {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1)
    (M : Matrix ι ι ℂ)
    (happrox : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M b -
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b‖ ≤ ε) :
    1 - ε ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M b‖ := by
  have h1 := one_le_norm_inv_mul_of_hasQLSPEigenvalues hspec hb
  have htri : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b‖ -
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M b‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M b -
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M b)
  linarith

end SpectralProperties

end Papers.arxiv_2405_06359
