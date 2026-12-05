module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Deka, Emil Zak, "Simultaneously
   optimizing symmetry shifts and tensor factorizations for cost-efficient Fault-Tolerant
   Quantum Simulations of electronic Hamiltonians", arXiv:2412.01338,
   https://arxiv.org/abs/2412.01338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nuclear-Norm Optimality of Eigenvalue Decomposition (Appendix A, Proposition 2)

This module formalizes Appendix A (`sec:appendixA`, Proposition 2 `thm:eigval_decomp_is_optimal`,
`main.tex` lines 674–712) of `arXiv:2412.01338`, reusing
`Matrix.OrderedSVD.nuclearNorm` and `Matrix.OrderedSVD.exists_svd_factorization` from
`PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`.

## Main definitions

* `Papers.arxiv_2412_01338.IsUnitVec`: Euclidean unit-vector predicate `∑ i, u i ^ 2 = 1`.
* `Papers.arxiv_2412_01338.rankOneSymm`: symmetric rank-1 outer product `u uᵀ`.

## Main results

* `Papers.arxiv_2412_01338.trace_eq_sum_of_rankOneDecomp`: `tr A = ∑ t, λ_t` for any rank-1
  unit-vector decomposition `A = ∑ t, λ_t u_t u_tᵀ` (line 423).
* `Papers.arxiv_2412_01338.nuclearNorm_le_sum_abs_of_rankOneDecomp`: Proposition 2
  (`thm:eigval_decomp_is_optimal`), `‖A‖_nuc ≤ ∑ t, |λ_t|`, proved via SVD and trace.
* `Papers.arxiv_2412_01338.nuclearNorm_eq_sum_abs_eigenvalues`: for real symmetric `A`,
  `‖A‖_nuc = ∑ k, |μ_k|` where `μ_k` are the eigenvalues of `A`.
* `Papers.arxiv_2412_01338.exists_eigvalDecomp_achieving_nuclearNorm`: for real symmetric `A`,
  the eigenvalue decomposition achieves the lower bound `∑ t, |λ_t| = ‖A‖_nuc` (lines 686, 711).
* `Papers.arxiv_2412_01338.lambdaDF_nuclearNorm_le`: optimality of the nuclear-norm double-
  factorization scaling constant `½ ∑ ‖A_r‖_nuc² + ‖h'‖_nuc` over all rank-1 factorizations.
-/

public section

namespace Papers.arxiv_2412_01338

open scoped Matrix

/-- Predicate stating that `u : Fin N → ℝ` is a Euclidean unit vector (`∑ i, u i ^ 2 = 1`). -/
def IsUnitVec {N : ℕ} (u : Fin N → ℝ) : Prop :=
  ∑ i : Fin N, u i ^ 2 = 1

/-- Characterization of `IsUnitVec`. -/
theorem isUnitVec_iff {N : ℕ} {u : Fin N → ℝ} : IsUnitVec u ↔ ∑ i : Fin N, u i ^ 2 = 1 :=
  Iff.rfl

/-- Sum of squared coordinates of a unit vector equals `1`. -/
theorem IsUnitVec.sum_sq_eq_one {N : ℕ} {u : Fin N → ℝ} (hu : IsUnitVec u) :
    ∑ i : Fin N, u i ^ 2 = 1 := hu

/-- The symmetric rank-1 outer product matrix `u uᵀ` (`(u uᵀ)_{ij} = u_i u_j`). -/
def rankOneSymm {N : ℕ} (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.vecMulVec u u

/-- Entry evaluation of `rankOneSymm`. -/
@[simp]
theorem rankOneSymm_apply {N : ℕ} (u : Fin N → ℝ) (i j : Fin N) :
    rankOneSymm u i j = u i * u j := by
  simp [rankOneSymm, Matrix.vecMulVec_apply]

/-- `rankOneSymm u` is symmetric. -/
theorem rankOneSymm_isSymm {N : ℕ} (u : Fin N → ℝ) : (rankOneSymm u).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [rankOneSymm_apply, mul_comm]

private theorem trace_vecMulVec {N : ℕ} (u v : Fin N → ℝ) :
    (Matrix.vecMulVec u v).trace = u ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec, dotProduct]

/-- For unit vectors `u, v ∈ ℝ^N`, `tr(u vᵀ) = ⟨u, v⟩ ∈ [-1, 1]` (line 701). -/
theorem abs_dotProduct_le_one {N : ℕ} {u v : Fin N → ℝ}
    (hu : IsUnitVec u) (hv : IsUnitVec v) : |u ⬝ᵥ v| ≤ 1 := by
  have hplus : 0 ≤ ∑ i : Fin N, (u i - v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hminus : 0 ≤ ∑ i : Fin N, (u i + v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hexp1 : ∑ i : Fin N, (u i - v i) ^ 2 =
      (∑ i : Fin N, u i ^ 2) - 2 * (u ⬝ᵥ v) + ∑ i : Fin N, v i ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
    ring_nf
  have hexp2 : ∑ i : Fin N, (u i + v i) ^ 2 =
      (∑ i : Fin N, u i ^ 2) + 2 * (u ⬝ᵥ v) + ∑ i : Fin N, v i ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
    ring_nf
  rw [hexp1, hu, hv] at hplus
  rw [hexp2, hu, hv] at hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Trace identity (line 423): if `A = ∑ t, λ_t u_t u_tᵀ` with unit vectors `u_t`, then
`tr A = ∑ t, λ_t`. -/
theorem trace_eq_sum_of_rankOneDecomp {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) (Fin N) ℝ) (lam : ι → ℝ) (u : ι → Fin N → ℝ)
    (hu : ∀ t, IsUnitVec (u t))
    (hA : A = ∑ t : ι, lam t • rankOneSymm (u t)) :
    A.trace = ∑ t : ι, lam t := by
  rw [hA, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  have htr : (rankOneSymm (u t)).trace = 1 := by
    simpa [rankOneSymm, trace_vecMulVec, dotProduct, sq, IsUnitVec] using hu t
  rw [htr, mul_one]

private theorem transpose_mem_unitaryGroup_real {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin N) ℝ) :
    Qᵀ ∈ Matrix.unitaryGroup (Fin N) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have h := Matrix.mem_unitaryGroup_iff'.mp hQ
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem isUnitVec_mulVec_of_mem_unitaryGroup {N : ℕ}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin N) ℝ)
    {u : Fin N → ℝ} (hu : IsUnitVec u) : IsUnitVec (Q *ᵥ u) := by
  have hQtQ : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hQ
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdot : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ u := by
    calc (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u)
        = (u ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ u) := by rw [Matrix.vecMul_transpose]
      _ = u ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ u)) := (Matrix.dotProduct_mulVec u Qᵀ (Q *ᵥ u)).symm
      _ = u ⬝ᵥ ((Qᵀ * Q) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ u := by rw [hQtQ, Matrix.one_mulVec]
  have hu' : u ⬝ᵥ u = 1 := by simpa [IsUnitVec, dotProduct, sq] using hu
  simpa [IsUnitVec, dotProduct, sq] using hdot.trans hu'

private theorem mul_rankOneSymm_mul_transpose {N : ℕ}
    (U V : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    U * rankOneSymm u * Vᵀ = Matrix.vecMulVec (U *ᵥ u) (V *ᵥ u) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rankOneSymm_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private theorem trace_rectDiag_self {N : ℕ} (d : Fin (min N N) → ℝ) :
    (Matrix.OrderedSVD.rectDiag N N d).trace = ∑ k : Fin (min N N), d k := by
  have hmin : min N N = N := Nat.min_self N
  rw [Matrix.trace]
  symm
  refine Fintype.sum_equiv (finCongr hmin) _ _ fun k ↦ ?_
  simp only [Matrix.diag_apply, Matrix.OrderedSVD.rectDiag_apply, ↓reduceDIte]
  congr 1

/-- Proposition 2 (`thm:eigval_decomp_is_optimal`, Appendix A, `main.tex` lines 687–709):
if `A = ∑ t, λ_t u_t u_tᵀ` for real numbers `λ_t` and real unit vectors `u_t`, then
`‖A‖_nuc ≤ ∑ t, |λ_t|`. -/
theorem nuclearNorm_le_sum_abs_of_rankOneDecomp {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) (Fin N) ℝ) (lam : ι → ℝ) (u : ι → Fin N → ℝ)
    (hu : ∀ t, IsUnitVec (u t))
    (hA : A = ∑ t : ι, lam t • rankOneSymm (u t)) :
    Matrix.OrderedSVD.nuclearNorm A ≤ ∑ t : ι, |lam t| := by
  obtain ⟨U₀, V₀, hSVD⟩ := Matrix.OrderedSVD.exists_svd_factorization A
  let U : Matrix (Fin N) (Fin N) ℝ := (U₀ : Matrix (Fin N) (Fin N) ℝ)ᵀ
  let V : Matrix (Fin N) (Fin N) ℝ := (V₀ : Matrix (Fin N) (Fin N) ℝ)ᵀ
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin N) ℝ := transpose_mem_unitaryGroup_real U₀.property
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin N) ℝ := transpose_mem_unitaryGroup_real V₀.property
  have hUU₀ : U * (U₀ : Matrix (Fin N) (Fin N) ℝ) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U₀.property
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hV₀Vt : (V₀ : Matrix (Fin N) (Fin N) ℝ)ᴴ * Vᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp V₀.property
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.transpose_transpose] using h
  let D : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.OrderedSVD.rectDiag N N (fun k ↦ Matrix.OrderedSVD.singVal A k)
  -- Equation (eq:D-matrix): D = ∑ t, λ_t (U u_t) (V u_t)ᵀ
  have hD_eq : D = ∑ t : ι, lam t • Matrix.vecMulVec (U *ᵥ u t) (V *ᵥ u t) := by
    have h1 : U * A * Vᵀ = D := by
      calc U * A * Vᵀ
          = (U * (U₀ : Matrix (Fin N) (Fin N) ℝ)) * D *
              ((V₀ : Matrix (Fin N) (Fin N) ℝ)ᴴ * Vᵀ) := by
            rw [hSVD]; simp [D, Matrix.mul_assoc]
        _ = D := by rw [hUU₀, hV₀Vt, Matrix.one_mul, Matrix.mul_one]
    rw [← h1, hA, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_rankOneSymm_mul_transpose]
  have htr_D : D.trace = Matrix.OrderedSVD.nuclearNorm A := by
    rw [Matrix.OrderedSVD.nuclearNorm_def]
    exact trace_rectDiag_self (Matrix.OrderedSVD.singVal A)
  have htr_rhs : D.trace = ∑ t : ι, lam t * ((U *ᵥ u t) ⬝ᵥ (V *ᵥ u t)) := by
    rw [hD_eq, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul, trace_vecMulVec]
  rw [← htr_D, htr_rhs]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hUu : IsUnitVec (U *ᵥ u t) := isUnitVec_mulVec_of_mem_unitaryGroup hU_mem (hu t)
  have hVu : IsUnitVec (V *ᵥ u t) := isUnitVec_mulVec_of_mem_unitaryGroup hV_mem (hu t)
  have hcs : |(U *ᵥ u t) ⬝ᵥ (V *ᵥ u t)| ≤ 1 := abs_dotProduct_le_one hUu hVu
  calc lam t * ((U *ᵥ u t) ⬝ᵥ (V *ᵥ u t))
      ≤ |lam t * ((U *ᵥ u t) ⬝ᵥ (V *ᵥ u t))| := le_abs_self _
    _ = |lam t| * |(U *ᵥ u t) ⬝ᵥ (V *ᵥ u t)| := abs_mul _ _
    _ ≤ |lam t| * 1 := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    _ = |lam t| := mul_one _

private theorem diagonal_sign_mem_unitaryGroup {N : ℕ} (s : Fin N → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) :
    Matrix.diagonal s ∈ Matrix.unitaryGroup (Fin N) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte]
    rcases hs i with h | h <;> simp [h]
  · simp [h]

private theorem permMatrix_mem_unitaryGroup {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Matrix.of (fun i j : Fin N ↦ if σ i = j then (1 : ℝ) else 0) ∈
      Matrix.unitaryGroup (Fin N) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h).symm
      simp [hij, hne]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The nuclear norm of a real diagonal matrix equals the sum of absolute values of its diagonal
entries. -/
theorem nuclearNorm_diagonal {N : ℕ} (d : Fin N → ℝ) :
    Matrix.OrderedSVD.nuclearNorm (Matrix.diagonal d) = ∑ k : Fin N, |d k| := by
  let s : Fin N → ℝ := fun k ↦ if 0 ≤ d k then 1 else -1
  have hs_unit : Matrix.diagonal s ∈ Matrix.unitaryGroup (Fin N) ℝ :=
    diagonal_sign_mem_unitaryGroup s fun k ↦ by dsimp [s]; split_ifs <;> simp
  have habs_eq : Matrix.diagonal s * Matrix.diagonal d = Matrix.diagonal (fun k ↦ |d k|) := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, s]
      split_ifs with h0
      · simp [abs_of_nonneg h0]
      · simp [abs_of_neg (lt_of_not_ge h0)]
    · simp [h]
  have h1 : Matrix.OrderedSVD.nuclearNorm (Matrix.diagonal d) =
      Matrix.OrderedSVD.nuclearNorm (Matrix.diagonal (fun k ↦ |d k|)) := by
    have hunit := Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary
      (Matrix.diagonal d) ⟨Matrix.diagonal s, hs_unit⟩ 1
    simpa [habs_eq] using hunit.symm
  let σ : Equiv.Perm (Fin N) := Tuple.sort (fun k : Fin N ↦ -|d k|)
  have hanti : Antitone (fun k : Fin N ↦ |d (σ k)|) := by
    intro a b hab
    have hmono := Tuple.monotone_sort (fun k : Fin N ↦ -|d k|) hab
    change -|d (σ a)| ≤ -|d (σ b)| at hmono
    linarith
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  have hP_unit : P ∈ Matrix.unitaryGroup (Fin N) ℝ := permMatrix_mem_unitaryGroup σ
  have hPt_unit : Pᵀ ∈ Matrix.unitaryGroup (Fin N) ℝ := transpose_mem_unitaryGroup_real hP_unit
  let dSorted : Fin (min N N) → ℝ := fun k ↦ |d (σ (finCongr (Nat.min_self N) k))|
  have hconj : P * Matrix.diagonal (fun k ↦ |d k|) * Pᵀ =
      Matrix.OrderedSVD.rectDiag N N dSorted := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, P, Matrix.of_apply,
      Matrix.OrderedSVD.rectDiag_apply]
    rw [Finset.sum_eq_single (σ j)]
    · rw [Finset.sum_eq_single (σ i)]
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ↓reduceDIte, mul_one, one_mul, dSorted]
          rfl
        · have hne_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
          have hne_sig : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
          simp [hne_nat, hne_sig]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : Matrix.OrderedSVD.nuclearNorm (Matrix.diagonal (fun k ↦ |d k|)) =
      Matrix.OrderedSVD.nuclearNorm (Matrix.OrderedSVD.rectDiag N N dSorted) := by
    rw [← hconj]
    exact (Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary
      (Matrix.diagonal (fun k ↦ |d k|)) ⟨P, hP_unit⟩ ⟨Pᵀ, hPt_unit⟩).symm
  have hanti_min : Antitone dSorted := fun a b hab ↦ hanti hab
  have hnn_min : ∀ k, 0 ≤ dSorted k := fun k ↦ abs_nonneg _
  have hsing : ∀ k : Fin (min N N),
      Matrix.OrderedSVD.singVal (Matrix.OrderedSVD.rectDiag N N dSorted) k = dSorted k := fun k ↦
    Matrix.OrderedSVD.singVal_rectDiag N N dSorted hnn_min hanti_min k
  rw [h1, h2, Matrix.OrderedSVD.nuclearNorm_def]
  simp_rw [hsing]
  rw [Fintype.sum_equiv (finCongr (Nat.min_self N)) dSorted (fun k : Fin N ↦ |d (σ k)|)
    (fun k ↦ rfl)]
  exact Fintype.sum_equiv σ (fun k ↦ |d (σ k)|) (fun k ↦ |d k|) (fun _ ↦ rfl)

/-- For a real symmetric (`IsHermitian`) matrix `A`, the nuclear norm equals the sum of the
absolute values of its eigenvalues (`main.tex` line 711). -/
theorem nuclearNorm_eq_sum_abs_eigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) :
    Matrix.OrderedSVD.nuclearNorm A = ∑ k : Fin N, |hA.eigenvalues k| := by
  have hspec := hA.spectral_theorem
  have hspec' : A = (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      ((star hA.eigenvectorUnitary : Matrix.unitaryGroup (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hspec
  conv_lhs => rw [hspec']
  rw [Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary, nuclearNorm_diagonal]

/-- Achievement of the Proposition 2 lower bound by eigenvalue decomposition (Appendix A, lines
686 and 711): every real symmetric `N × N` matrix `A` admits an orthonormal eigendecomposition
`A = ∑ t, λ_t u_t u_tᵀ` with `∑ t, |λ_t| = ‖A‖_nuc`. -/
theorem exists_eigvalDecomp_achieving_nuclearNorm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) :
    ∃ (lam : Fin N → ℝ) (u : Fin N → Fin N → ℝ),
      (∀ t, IsUnitVec (u t)) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → u t₁ ⬝ᵥ u t₂ = 0) ∧
      A = ∑ t : Fin N, lam t • rankOneSymm (u t) ∧
      ∑ t : Fin N, |lam t| = Matrix.OrderedSVD.nuclearNorm A := by
  have hH : A.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let Q : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hQtQ : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  refine ⟨hH.eigenvalues, fun t i ↦ Q i t, ?_, ?_, ?_, ?_⟩
  · intro t
    have hdiag := congrFun (congrFun hQtQ t) t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hdiag
    simpa [IsUnitVec, sq] using hdiag
  · intro t₁ t₂ hne
    have hoff := congrFun (congrFun hQtQ t₁) t₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hne] at hoff
    simpa [dotProduct] using hoff
  · have hspec : A = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
      simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hH.spectral_theorem
    conv_lhs => rw [hspec]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, rankOneSymm_apply, smul_eq_mul]
    have hinner : ∀ k : Fin N,
        (∑ l : Fin N, Q i l * if l = k then hH.eigenvalues l else 0) * Q j k =
          hH.eigenvalues k * (Q i k * Q j k) := by
      intro k
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]; ring
      · intro l _ hlk; simp [hlk]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
  · exact (nuclearNorm_eq_sum_abs_eigenvalues hH).symm

/-- Global optimality of the nuclear-norm double-factorization scaling constant (`main.tex` lines
488, 558, 711): for any rank-1 unit-vector factorizations of `A_0, ..., A_{R-1}` and `h'`,
`½ ∑_r ‖A_r‖_nuc² + ‖h'‖_nuc ≤ ½ ∑_r (∑_t |λ_{rt}|)² + ∑_t |λ_{-1,t}|`. -/
theorem lambdaDF_nuclearNorm_le {N R : ℕ} {ι : Fin R → Type*} [∀ r, Fintype (ι r)]
    {ιh : Type*} [Fintype ιh]
    (A : Fin R → Matrix (Fin N) (Fin N) ℝ) (h' : Matrix (Fin N) (Fin N) ℝ)
    (lamA : ∀ r, ι r → ℝ) (uA : ∀ r, ι r → Fin N → ℝ)
    (huA : ∀ r t, IsUnitVec (uA r t))
    (hDecompA : ∀ r, A r = ∑ t : ι r, lamA r t • rankOneSymm (uA r t))
    (lamH : ιh → ℝ) (uH : ιh → Fin N → ℝ)
    (huH : ∀ t, IsUnitVec (uH t))
    (hDecompH : h' = ∑ t : ιh, lamH t • rankOneSymm (uH t)) :
    (1 / 2 : ℝ) * ∑ r : Fin R, (Matrix.OrderedSVD.nuclearNorm (A r)) ^ 2 +
        Matrix.OrderedSVD.nuclearNorm h' ≤
      (1 / 2 : ℝ) * ∑ r : Fin R, (∑ t : ι r, |lamA r t|) ^ 2 +
        ∑ t : ιh, |lamH t| := by
  have hH : Matrix.OrderedSVD.nuclearNorm h' ≤ ∑ t : ιh, |lamH t| :=
    nuclearNorm_le_sum_abs_of_rankOneDecomp h' lamH uH huH hDecompH
  have hA : ∑ r : Fin R, (Matrix.OrderedSVD.nuclearNorm (A r)) ^ 2 ≤
      ∑ r : Fin R, (∑ t : ι r, |lamA r t|) ^ 2 := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hr := nuclearNorm_le_sum_abs_of_rankOneDecomp (A r) (lamA r) (uA r) (huA r) (hDecompA r)
    have hnn := Matrix.OrderedSVD.nuclearNorm_nonneg (A r)
    nlinarith
  linarith

end Papers.arxiv_2412_01338
