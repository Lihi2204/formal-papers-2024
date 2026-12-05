module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2407_11744.BlockEncoding
public import Papers.arxiv_2407_11744.SparseBlockEncoding

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_11744.PolyApprox
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Section 2: Quantum Power Method Components (`main.tex:106-270`, Appendix B)

This module formalizes all mathematically valid definitions, constructions, and lemmas of Section 2
and Appendix B of arXiv:2407.11744 unconditionally under standard Lean axioms:

1. **Power-iteration states & spectrum bounds** (`main.tex:109-129`): `powerVec`, `powerState`,
   `rayleighQuotient`, `norm_powerVec_ge` (`‖A^k x₀‖ ≥ 1 / κ^k`), and the exact 1-ancilla
   block encoding of `A^k` (`lemma_kiteration`, `main.tex:117-128`, `eqn: kiteration`).
2. **Lemma `lemma: newmatrixapp`** (`main.tex:135-146`, `eqn: newmatrixapp`): `k`-fold product
   block encoding of `(A / s)^k` to additive accuracy `ε` from `lemma_As` and `lemma_product`.
3. **CNOT-copy density operator & block encodings** (`main.tex:153-209`, `eqn: 3`, `eqn: U`):
   `rhoK`, `zetaK`, `rhoKTilde`, exact and `ε`-approximate block encodings `U_{ρ_k}` (via
   CNOT-copy + `lemma_improveddme`), `U_{|x₀⟩⟨x₀|}`, and `U_{ρ̃_k}` (via `lemma_product`), plus
   the naive post-selection success probability lower bound `1 / (s^{4k} κ^{6k})`.
4. **Lemma `lemma: lowerbound`** (`main.tex:204-207`, Appendix B `main.tex:699-706`):
   `lemma_lowerbound` (`|⟨x₀, x_k⟩| ≥ 1 / κ^k` under Section 2's standing spectrum `[1/κ, 1]`),
   `lemma_lowerbound_even` (even `k` under `|λ_i| ∈ [1/κ, 1]`), and the public compiling
   counterexample `lemma_lowerbound_signed_odd_counterexample` showing that Appendix B's loose
   `main.tex:705` phrasing `|λ_i| > 1/κ` fails for odd `k` when negative eigenvalues are permitted.
5. **Exponential filter bounds** (`main.tex:231-233, 252-262`): `qsvtFilter`, `qsvtFilter_bounds`,
   `qsvtFilter_sub_half_le`, `qsvtFilter_beta_001`, and polynomial approximation via
   `lemma_exponential`.

The refutations of the QSVT boosting step (`main.tex:236-269`) and Theorem 1 (`thm: main`,
`main.tex:283-287`) are in `PowerMethodRefutation.lean`.
-/

public section

namespace Papers.arxiv_2407_11744

open Polynomial Matrix Finset Cslib.Quantum
open scoped ComplexConjugate ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ### Power-Iteration States, Rayleigh Quotient, and Spectral Norm Bounds -/

/-- Unnormalized `k`-th power-method iterate `x_k = A^k x₀` (`main.tex:113`). -/
noncomputable def powerVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  toEuclideanCLM (𝕜 := ℂ) (A ^ k) x₀

theorem powerVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) (i : ι) :
    (powerVec A k x₀).ofLp i = ((A ^ k) *ᵥ x₀.ofLp) i := by
  rw [powerVec, Matrix.ofLp_toEuclideanCLM]

theorem powerVec_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x₀ : EuclideanSpace ℂ ι) :
    powerVec A 1 x₀ = toEuclideanCLM (𝕜 := ℂ) A x₀ := by
  simp [powerVec]

/-- Normalized `k`-th power-method state `|x_k⟩ = x_k / ‖x_k‖` (`main.tex:114`). -/
noncomputable def powerState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ((‖powerVec A k x₀‖⁻¹ : ℝ) : ℂ) • powerVec A k x₀

theorem powerState_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) :
    powerState A k x₀ = ((‖powerVec A k x₀‖⁻¹ : ℝ) : ℂ) • powerVec A k x₀ := by rfl

/-- Rayleigh quotient `⟨v | A | v⟩` (`main.tex:115`). -/
noncomputable def rayleighQuotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : ℂ :=
  inner ℂ v (toEuclideanCLM (𝕜 := ℂ) A v)

theorem rayleighQuotient_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    rayleighQuotient A v = inner ℂ v (toEuclideanCLM (𝕜 := ℂ) A v) := by rfl

/-- Outer product `|u⟩⟨v|` of two vectors in `EuclideanSpace ℂ ι`. -/
def ketBra {ι : Type*} (u v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ u.ofLp i * star (v.ofLp j)

theorem ketBra_apply {ι : Type*} (u v : EuclideanSpace ℂ ι) (i j : ι) :
    ketBra u v i j = u.ofLp i * star (v.ofLp j) := by rfl

theorem ketBra_self {ι : Type*} (u : EuclideanSpace ℂ ι) :
    ketBra u u = pureState u := by
  ext i j
  simp [ketBra, pureState_apply]

theorem ketBra_mulVec {ι : Type*} [Fintype ι]
    (u v w : EuclideanSpace ℂ ι) :
    ketBra u v *ᵥ w.ofLp = (inner ℂ v w) • u.ofLp := by
  ext i
  simp only [mulVec, dotProduct, ketBra, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, Complex.star_def]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem l2_opNorm_le_one_of_abs_eigenvalues_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hspec : ∀ i, |hA.eigenvalues i| ≤ 1) :
    ‖A‖ ≤ 1 := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    simpa [Real.norm_eq_abs] using hspec i

theorem powerVec_eq_sum_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) :
    powerVec A k x₀ =
      ∑ i : ι, (((hA.eigenvalues i) ^ k : ℝ) : ℂ) •
        (inner ℂ (hA.eigenvectorBasis i) x₀ • hA.eigenvectorBasis i) := by
  have heig : ∀ (m : ℕ) (i : ι),
      toEuclideanCLM (𝕜 := ℂ) (A ^ m) (hA.eigenvectorBasis i) =
        (((hA.eigenvalues i) ^ m : ℝ) : ℂ) • hA.eigenvectorBasis i := by
    intro m i
    induction m with
    | zero => simp [pow_zero]
    | succ m ih =>
      have hA_act : toEuclideanCLM (𝕜 := ℂ) A (hA.eigenvectorBasis i) =
          (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
        ext j
        have h := congrFun (hA.mulVec_eigenvectorBasis i) j
        simpa [Matrix.ofLp_toEuclideanCLM, Complex.real_smul] using h
      have hmul : toEuclideanCLM (𝕜 := ℂ) (A ^ (m + 1)) (hA.eigenvectorBasis i) =
          toEuclideanCLM (𝕜 := ℂ) A (toEuclideanCLM (𝕜 := ℂ) (A ^ m) (hA.eigenvectorBasis i)) := by
        ext j
        simp [pow_succ']
      rw [hmul, ih, map_smul, hA_act, smul_smul, pow_succ', Complex.ofReal_mul, mul_comm]
  have hx := (hA.eigenvectorBasis.sum_repr' x₀).symm
  unfold powerVec
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, heig k i, smul_comm]

theorem norm_sq_powerVec_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) :
    ‖powerVec A k x₀‖ ^ 2 =
      ∑ i : ι, (hA.eigenvalues i) ^ (2 * k) * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := by
  rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right (powerVec A k x₀)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [powerVec_eq_sum_eigenbasis hA k x₀, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hA.eigenvectorBasis.orthonormal.1 i]
    have hpow_abs : |hA.eigenvalues i| ^ (2 * k) = hA.eigenvalues i ^ (2 * k) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    simp [mul_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm k 2, hpow_abs]
  · intro j _ hji
    rw [inner_smul_right, inner_smul_right,
      orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j]
    simp [Ne.symm hji]
  · simp

/-- Spectral norm lower bound (`main.tex:129, 190`): if `|λ_i| ≥ 1 / κ` for all eigenvalues of a
Hermitian matrix `A` and `‖x₀‖ = 1`, then `‖A^k x₀‖ ≥ (1 / κ)^k` and `‖A^k x₀‖^2 ≥ 1 / κ^(2k)`. -/
theorem norm_powerVec_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {κ : ℝ} (hκ : 0 < κ)
    (hspec : ∀ i, 1 / κ ≤ |hA.eigenvalues i|)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : ‖x₀‖ = 1) (k : ℕ) :
    (1 / κ) ^ k ≤ ‖powerVec A k x₀‖ := by
  have hsq : ((1 / κ) ^ k) ^ 2 ≤ ‖powerVec A k x₀‖ ^ 2 := by
    rw [norm_sq_powerVec_eq_sum hA k x₀]
    have hparse : ∑ i : ι, ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.sum_sq_norm_inner_right x₀, hx₀, one_pow]
    calc ((1 / κ) ^ k) ^ 2 = ((1 / κ) ^ k) ^ 2 * 1 := (mul_one _).symm
      _ = ((1 / κ) ^ k) ^ 2 * ∑ i : ι, ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := by rw [hparse]
      _ = ∑ i : ι, ((1 / κ) ^ k) ^ 2 * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ i : ι, (hA.eigenvalues i) ^ (2 * k) * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : (1 / κ) ^ k ≤ |hA.eigenvalues i| ^ k :=
          pow_le_pow_left₀ (by positivity) (hspec i) k
        have h2 : ((1 / κ) ^ k) ^ 2 ≤ (|hA.eigenvalues i| ^ k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (|hA.eigenvalues i| ^ k) ^ 2 = (hA.eigenvalues i) ^ (2 * k) := by
          rw [← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
        linarith
  nlinarith [norm_nonneg (powerVec A k x₀), pow_nonneg (show 0 ≤ 1 / κ by positivity) k]

theorem norm_powerVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {κ : ℝ} (hκ : 0 < κ)
    (hspec : ∀ i, 1 / κ ≤ |hA.eigenvalues i|)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : ‖x₀‖ = 1) (k : ℕ) :
    0 < ‖powerVec A k x₀‖ :=
  lt_of_lt_of_le (by positivity) (norm_powerVec_ge hA hκ hspec hx₀ k)

theorem norm_powerState_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {k : ℕ} {x₀ : EuclideanSpace ℂ ι} (hne : powerVec A k x₀ ≠ 0) :
    ‖powerState A k x₀‖ = 1 := by
  have hpos : 0 < ‖powerVec A k x₀‖ := norm_pos_iff.mpr hne
  simp only [powerState, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

theorem norm_powerVec_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hspec : ∀ i, |hA.eigenvalues i| ≤ 1)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : ‖x₀‖ = 1) (k : ℕ) :
    ‖powerVec A k x₀‖ ≤ 1 := by
  have hAn : ‖A‖ ≤ 1 := l2_opNorm_le_one_of_abs_eigenvalues_le_one hA hspec
  have hAk : ‖A ^ k‖ ≤ 1 := by
    induction k with
    | zero =>
      rw [pow_zero, Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    | succ k ih =>
      rw [pow_succ]
      calc ‖A ^ k * A‖ ≤ ‖A ^ k‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul ih hAn (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  calc ‖powerVec A k x₀‖ = ‖toEuclideanCLM (𝕜 := ℂ) (A ^ k) x₀‖ := rfl
    _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (A ^ k)‖ * ‖x₀‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖A ^ k‖ * 1 := by rw [← Matrix.cstar_norm_def, hx₀]
    _ ≤ 1 := by linarith

/-! ### Unnumbered Lemma 1 (`main.tex:117-129`, `eqn: kiteration`) -/

/-- **Unnumbered Lemma 1 (`main.tex:117-129`, `eqn: kiteration`)**:
for any Hermitian matrix `A` with eigenvalues in `[1 / κ, 1]` (hence `‖A‖ ≤ 1`) and any `k : ℕ`,
there exists a 1-ancilla (`Bool`) unitary `U_{A^k}` realizing `A^k` exactly in its `|false⟩` block:
`U_{A^k} (|false⟩ ⊗ |x₀⟩) = |false⟩ ⊗ (A^k |x₀⟩) + |true⟩ ⊗ |Garbage⟩`,
with post-selection probability `‖A^k |x₀⟩‖^2 ≥ 1 / κ^{2k}`, and any `ε`-close unitary `U`
(`‖U - U_{A^k}‖ ≤ ε`) is a `(1, ε)`-block-encoding of `A^k`. -/
theorem lemma_kiteration {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {κ : ℝ} (hκ : 0 < κ)
    (hspec : ∀ i, 1 / κ ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1) (k : ℕ) :
    ∃ U_Ak : Matrix (Bool × ι) (Bool × ι) ℂ,
      IsExactBlockEncoding false (A ^ k) U_Ak ∧
      (∀ x₀ : EuclideanSpace ℂ ι,
        condState false (toEuclideanCLM (𝕜 := ℂ) U_Ak (prodState (ket false) x₀)) =
          powerVec A k x₀) ∧
      (∀ x₀ : EuclideanSpace ℂ ι, ‖x₀‖ = 1 →
        1 / κ ^ (2 * k) ≤
          ‖condState false (toEuclideanCLM (𝕜 := ℂ) U_Ak (prodState (ket false) x₀))‖ ^ 2) ∧
      (∀ (U : Matrix (Bool × ι) (Bool × ι) ℂ) (ε : ℝ),
        U ∈ unitaryGroup (Bool × ι) ℂ → ‖U - U_Ak‖ ≤ ε →
        IsBlockEncoding false 1 ε (A ^ k) U) := by
  have habs : ∀ i, |hA.eigenvalues i| ≤ 1 := fun i ↦
    abs_le.mpr ⟨by linarith [(hspec i).1, one_div_pos.mpr hκ], (hspec i).2⟩
  have hAn : ‖A‖ ≤ 1 := l2_opNorm_le_one_of_abs_eigenvalues_le_one hA habs
  have hAkn : ‖A ^ k‖ ≤ 1 := by
    induction k with
    | zero =>
      rw [pow_zero, Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    | succ m ih =>
      rw [pow_succ]
      calc ‖A ^ m * A‖ ≤ ‖A ^ m‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul ih hAn (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hAk_herm : (A ^ k).IsHermitian := hA.pow k
  have hsz := isExactBlockEncoding_szNagyDilation hAk_herm hAkn
  have hex := (isExactBlockEncoding_iff _ _ _).mp hsz
  refine ⟨szNagyDilation hAk_herm, hsz, ?_, ?_, ?_⟩
  · intro x₀
    rw [condState_toEuclideanCLM_prodState false (szNagyDilation hAk_herm) x₀, hex.2]
    rfl
  · intro x₀ hx₀
    rw [condState_toEuclideanCLM_prodState false (szNagyDilation hAk_herm) x₀, hex.2]
    have hlow := norm_powerVec_ge hA hκ
      (fun i ↦ by rw [abs_of_pos (lt_of_lt_of_le (by positivity) (hspec i).1)]; exact (hspec i).1)
      hx₀ k
    have hsq := pow_le_pow_left₀ (by positivity) hlow 2
    simpa [one_div, inv_pow, ← pow_mul, mul_comm k 2, powerVec] using hsq
  · intro U ε hU hdiff
    rw [isBlockEncoding_iff]
    refine ⟨hU, ?_⟩
    rw [Complex.ofReal_one, one_smul, ← hex.2]
    have hsub : topLeftBlock false (szNagyDilation hAk_herm) - topLeftBlock false U =
        topLeftBlock false (szNagyDilation hAk_herm - U) := by
      ext i j; simp [topLeftBlock_apply]
    rw [hsub]
    calc ‖topLeftBlock false (szNagyDilation hAk_herm - U)‖
        ≤ ‖szNagyDilation hAk_herm - U‖ := l2_opNorm_topLeftBlock_le false _
      _ = ‖U - szNagyDilation hAk_herm‖ := norm_sub_rev _ _
      _ ≤ ε := hdiff

/-! ### Lemma `lemma: newmatrixapp` (`main.tex:135-146`, `eqn: newmatrixapp`) -/

/-- **Lemma `lemma: newmatrixapp`** (`main.tex:135-146`, `eqn: newmatrixapp`):
given `s`-sparse matrix access to `A` and an `(ε / k)`-accurate sparse entry oracle `Ã` sharing
its sparsity pattern (`0 < n`, `0 < s`, `0 < k`, `0 ≤ ε`), the `k`-fold product of the
`lemma_As` unitary constructs a `(1, ε)`-block-encoding of `(A / s)^k`. -/
theorem lemma_newmatrixapp {n s k : ℕ} (hn : 0 < n) (hs : 0 < s) (hk : 0 < k)
    {A Ã : Matrix (Fin n) (Fin n) ℂ}
    (hA : SparseMatrixAccess n s A) (hÃ : SparseMatrixAccess n s Ã)
    (hrow_eq : hÃ.rowIdx = hA.rowIdx) (hcol_eq : hÃ.colIdx = hA.colIdx)
    {ε : ℝ} (hε : 0 ≤ ε) (happrox : ∀ i j, ‖A i j - Ã i j‖ ≤ ε / k) :
    ∃ U : Matrix (IterAnc (Bool × Fin n) k × Fin n) (IterAnc (Bool × Fin n) k × Fin n) ℂ,
      IsBlockEncoding (iterAncZero (false, (⟨0, hn⟩ : Fin n)) k) 1 ε
        ((((s : ℂ)⁻¹) • A) ^ k) U := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hεk : 0 ≤ ε / k := div_nonneg hε hk_pos.le
  obtain ⟨U₁, hU₁⟩ := lemma_As hn hs hA hÃ hrow_eq hcol_eq hεk happrox
  have hnorm_As : ‖((s : ℂ)⁻¹) • A‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hschur := l2_opNorm_le_of_sparse A hA.rowIdx hA.colIdx hA.row_support hA.col_support
      zero_le_one hA.entry_norm_le_one
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    calc (s : ℝ)⁻¹ * ‖A‖ ≤ (s : ℝ)⁻¹ * ((s : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left hschur (inv_nonneg.mpr hs_pos.le)
      _ = 1 := by field_simp [ne_of_gt hs_pos]
  refine ⟨iteratedProductBlockEncoding U₁ k, ?_⟩
  have hprod := isBlockEncoding_iteratedProduct hnorm_As hεk hU₁ k
  refine hprod.mono_eps ?_
  rw [mul_div_cancel₀ _ (ne_of_gt hk_pos)]

/-! ### CNOT-Copy Density Operator `ρ_k`, `U_{ρ_k}`, `ρ̃_k`, and `ζ_k` (`main.tex:153-209`) -/

/-- Projected rank-1 density operator `ρ_k = (‖x_k‖^2 / s^{2k}) |x_k⟩⟨x_k|` (`main.tex:166-167`). -/
noncomputable def rhoK {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  ((‖powerVec A k x₀‖ ^ 2 / s ^ (2 * k) : ℝ) : ℂ) • pureState (powerState A k x₀)

/-- Scalar overlap `ζ_k = (‖x_k‖^2 / s^{2k}) ⟨x_k, x₀⟩` (`main.tex:178`). -/
noncomputable def zetaK {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) : ℂ :=
  ((‖powerVec A k x₀‖ ^ 2 / s ^ (2 * k) : ℝ) : ℂ) * inner ℂ (powerState A k x₀) x₀

/-- Non-Hermitian rank-1 operator `ρ̃_k = ρ_k |x₀⟩⟨x₀| = ζ_k |x_k⟩⟨x₀|` (`main.tex:177`). -/
noncomputable def rhoKTilde {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  rhoK A s k x₀ * pureState x₀

theorem rhoK_eq_pureState_scaled {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {s : ℝ} (hs : s ≠ 0) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) :
    rhoK A s k x₀ = pureState (toEuclideanCLM (𝕜 := ℂ) (((s : ℂ)⁻¹ • A) ^ k) x₀) := by
  have hpow : (((s : ℂ)⁻¹ • A) ^ k) = ((s : ℂ)⁻¹ ^ k) • (A ^ k) := by
    rw [smul_pow]
  have hvec : toEuclideanCLM (𝕜 := ℂ) (((s : ℂ)⁻¹ • A) ^ k) x₀ =
      ((s : ℂ)⁻¹ ^ k) • powerVec A k x₀ := by
    ext i
    simp [powerVec, hpow]
  ext i j
  rw [hvec]
  by_cases h0 : powerVec A k x₀ = 0
  · simp [rhoK, pureState_apply, h0]
  · have hn0 : ‖powerVec A k x₀‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hnc : (‖powerVec A k x₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    simp only [rhoK, powerState, Matrix.smul_apply, smul_eq_mul, pureState_apply,
      WithLp.ofLp_smul, Pi.smul_apply, star_mul', star_pow, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
    have hsk : ((s ^ (2 * k) : ℝ) : ℂ) = (s : ℂ) ^ k * (s : ℂ) ^ k := by
      rw [two_mul, pow_add]; push_cast; rfl
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv, hsk]
    field_simp [hnc, pow_ne_zero k hsc]
    have h1s : ((1 / (s : ℂ)) ^ k) ^ 2 * ((s : ℂ) ^ k) ^ 2 = 1 := by
      rw [one_div, ← mul_pow, ← mul_pow, inv_mul_cancel₀ hsc, one_pow, one_pow]
    linear_combination
      -((powerVec A k x₀).ofLp i * (starRingEnd ℂ) ((powerVec A k x₀).ofLp j)) * h1s

theorem rhoK_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) :
    (rhoK A s k x₀).IsHermitian := by
  ext i j
  simp only [rhoK, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  ring

theorem rhoK_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) :
    (rhoK A s k x₀).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rhoK_isHermitian A s k x₀, fun v ↦ ?_⟩
  have hnn : 0 ≤ ‖powerVec A k x₀‖ ^ 2 / s ^ (2 * k) := by
    have hs2 : 0 ≤ s ^ (2 * k) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg s) k
    exact div_nonneg (sq_nonneg _) hs2
  have hval : star v ⬝ᵥ (rhoK A s k x₀ *ᵥ v) =
      ((‖powerVec A k x₀‖ ^ 2 / s ^ (2 * k) : ℝ) : ℂ) *
        (star (dotProduct (star (powerState A k x₀).ofLp) v) *
          dotProduct (star (powerState A k x₀).ofLp) v) := by
    simp only [rhoK, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply, Complex.star_def,
      map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hval]
  have hsq : 0 ≤ star (dotProduct (star (powerState A k x₀).ofLp) v) *
      dotProduct (star (powerState A k x₀).ofLp) v := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.zero_le_real.mpr (sq_nonneg _)
  exact mul_nonneg (Complex.zero_le_real.mpr hnn) hsq

/-- Equation `eqn: U` (`main.tex:186-187`): action of `ρ_k` on any vector `φ`. -/
theorem rhoK_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) (k : ℕ) (x₀ φ : EuclideanSpace ℂ ι) :
    rhoK A s k x₀ *ᵥ φ.ofLp =
      (((‖powerVec A k x₀‖ ^ 2 / s ^ (2 * k) : ℝ) : ℂ) * inner ℂ (powerState A k x₀) φ) •
        (powerState A k x₀).ofLp := by
  rw [rhoK, smul_mulVec, ← ketBra_self, ketBra_mulVec, smul_smul]

theorem rhoKTilde_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) :
    rhoKTilde A s k x₀ = rhoK A s k x₀ * pureState x₀ := by rfl

/-- Equation `main.tex:177`: `ρ̃_k = ζ_k |x_k⟩⟨x₀|`. -/
theorem rhoKTilde_eq_zetaK_ketBra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℂ ι) :
    rhoKTilde A s k x₀ = zetaK A s k x₀ • ketBra (powerState A k x₀) x₀ := by
  ext i j
  simp only [rhoKTilde, rhoK, zetaK, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, pureState_apply, ketBra, Matrix.of_apply, PiLp.inner_apply,
    RCLike.inner_apply, Complex.star_def]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Action of `ρ̃_k` on `|x₀⟩` (`main.tex:196-201`): when `‖x₀‖ = 1`, `ρ̃_k |x₀⟩ = ζ_k |x_k⟩`. -/
theorem rhoKTilde_mulVec_initial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) (k : ℕ) {x₀ : EuclideanSpace ℂ ι} (hx₀ : ‖x₀‖ = 1) :
    rhoKTilde A s k x₀ *ᵥ x₀.ofLp = zetaK A s k x₀ • (powerState A k x₀).ofLp := by
  rw [rhoKTilde_eq_zetaK_ketBra, smul_mulVec, ketBra_mulVec]
  have h1 : inner ℂ x₀ x₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx₀]; simp
  rw [h1, one_smul]

/-- Generalized CNOT-copy permutation on `κ × κ`: maps `(z₀, j) ↦ (j, j)` for every `j : κ`
(`eqn: 3`, `main.tex:156`). -/
noncomputable def cnotCopyPerm {κ : Type*} [Fintype κ] (z₀ : κ) :
    Equiv.Perm (κ × κ) :=
  have : NeZero (Fintype.card κ) := ⟨Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨z₀⟩)⟩
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  { toFun := fun p ↦ (e.symm (e p.1 - e z₀ + e p.2), p.2)
    invFun := fun p ↦ (e.symm (e p.1 - e p.2 + e z₀), p.2)
    left_inv := fun ⟨a, b⟩ ↦ by simp [sub_add_cancel, add_sub_cancel_right]
    right_inv := fun ⟨a, b⟩ ↦ by simp [sub_add_cancel, add_sub_cancel_right] }

theorem cnotCopyPerm_apply_zero {κ : Type*} [Fintype κ] (z₀ j : κ) :
    cnotCopyPerm z₀ (z₀, j) = (j, j) := by
  let _ : NeZero (Fintype.card κ) := ⟨Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨z₀⟩)⟩
  simp [cnotCopyPerm]

/-- **CNOT-copy + `lemma: improveddme` construction of `U_{ρ_k}`** (`main.tex:153-172`):
given a `(1, ε)`-block-encoding `U_B` of `B` (`‖B‖ ≤ 1`) and a state-preparation unitary `U_x0`
preparing `x₀ = U_x0 |i₀⟩`, applying CNOT-copy (`eqn: 3`), tracing out the copied register, and
invoking `lemma_improveddme` yields a `(1, 2 ε)`-block-encoding of `pureState (B x₀)` (exact when
`ε = 0`, in particular for `B = (A / s)^k` giving `ρ_k`). -/
theorem blockEncoding_of_cnotCopy_dme {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (z₀ : κ) (i₀ : ι) {ε : ℝ} {B : Matrix ι ι ℂ} (hB : ‖B‖ ≤ 1)
    {U_B : Matrix (κ × ι) (κ × ι) ℂ} (hU_B : IsBlockEncoding z₀ 1 ε B U_B)
    {U_x0 : Matrix ι ι ℂ} (hU_x0 : U_x0 ∈ unitaryGroup ι ℂ) :
    ∃ W : Matrix (((κ × (κ × ι)) × κ) × ι) (((κ × (κ × ι)) × κ) × ι) ℂ,
      IsBlockEncoding (((z₀, (z₀, i₀)), z₀)) 1 (2 * ε)
        (pureState (toEuclideanCLM (𝕜 := ℂ) B (toEuclideanCLM (𝕜 := ℂ) U_x0 (ket i₀)))) W := by
  rw [isBlockEncoding_iff] at hU_B
  obtain ⟨hUB_unit, hUB_err⟩ := hU_B
  rw [Complex.ofReal_one, one_smul] at hUB_err
  set B' : Matrix ι ι ℂ := topLeftBlock z₀ U_B
  set x₀ : EuclideanSpace ℂ ι := toEuclideanCLM (𝕜 := ℂ) U_x0 (ket i₀)
  let e_swap : (κ × (κ × ι)) ≃ ((κ × κ) × ι) := (Equiv.prodAssoc κ κ ι).symm
  let U_prep : Matrix (κ × (κ × ι)) (κ × (κ × ι)) ℂ :=
    (((permUnitary (Equiv.prodComm κ κ) * permUnitary (cnotCopyPerm z₀)) ⊗ₖ
        (1 : Matrix ι ι ℂ)).submatrix e_swap e_swap) *
      ((1 : Matrix κ κ ℂ) ⊗ₖ U_B) *
      ((1 : Matrix (κ × κ) (κ × κ) ℂ) ⊗ₖ U_x0).submatrix e_swap e_swap
  have hU_prep_unit : U_prep ∈ unitaryGroup (κ × (κ × ι)) ℂ := by
    have h1 : ((permUnitary (Equiv.prodComm κ κ) * permUnitary (cnotCopyPerm z₀)) ⊗ₖ
        (1 : Matrix ι ι ℂ)).submatrix e_swap e_swap ∈ unitaryGroup (κ × (κ × ι)) ℂ := by
      have hm : (permUnitary (Equiv.prodComm κ κ) * permUnitary (cnotCopyPerm z₀)) ⊗ₖ
          (1 : Matrix ι ι ℂ) ∈ unitaryGroup ((κ × κ) × ι) ℂ :=
        kronecker_mem_unitary
          (mul_mem (permUnitary_mem_unitaryGroup _) (permUnitary_mem_unitaryGroup _)) (one_mem _)
      exact submatrix_equiv_mem_unitary.mpr hm
    have h2 : (1 : Matrix κ κ ℂ) ⊗ₖ U_B ∈ unitaryGroup (κ × (κ × ι)) ℂ :=
      kronecker_mem_unitary (one_mem _) hUB_unit
    have h3 : ((1 : Matrix (κ × κ) (κ × κ) ℂ) ⊗ₖ U_x0).submatrix e_swap e_swap ∈
        unitaryGroup (κ × (κ × ι)) ℂ :=
      submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary (one_mem _) hU_x0)
    exact mul_mem (mul_mem h1 h2) h3
  set Ψ : EuclideanSpace ℂ (κ × (κ × ι)) :=
    toEuclideanCLM (𝕜 := ℂ) U_prep (prodState (ket z₀) (ket (z₀, i₀)))
  have hΨ_eval : ∀ (j a : κ) (i : ι),
      Ψ.ofLp (j, (a, i)) =
        if a = j then ∑ q : ι, U_B (j, i) (z₀, q) * U_x0 q i₀ else 0 := by
    intro j a i
    set M₁ : Matrix (κ × (κ × ι)) (κ × (κ × ι)) ℂ :=
      ((permUnitary (Equiv.prodComm κ κ) * permUnitary (cnotCopyPerm z₀)) ⊗ₖ
        (1 : Matrix ι ι ℂ)).submatrix e_swap e_swap
    set M₂ : Matrix (κ × (κ × ι)) (κ × (κ × ι)) ℂ := (1 : Matrix κ κ ℂ) ⊗ₖ U_B
    set M₃ : Matrix (κ × (κ × ι)) (κ × (κ × ι)) ℂ :=
      ((1 : Matrix (κ × κ) (κ × κ) ℂ) ⊗ₖ U_x0).submatrix e_swap e_swap
    have hstep3 : (M₃ *ᵥ (prodState (ket z₀) (ket (z₀, i₀))).ofLp) =
        fun p ↦ if p.1 = z₀ ∧ p.2.1 = z₀ then U_x0 p.2.2 i₀ else 0 := by
      ext ⟨c, ⟨d, q⟩⟩
      simp only [M₃, mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply, e_swap,
        Equiv.prodAssoc_symm_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
        prodState_apply, ket_apply]
      rw [Finset.sum_eq_single z₀]
      · rw [Finset.sum_eq_single z₀]
        · rw [Finset.sum_eq_single i₀]
          · by_cases hcd : c = z₀ ∧ d = z₀ <;> simp [hcd]
          · intro r _ hr; simp [hr]
          · simp
        · intro b _ hb; exact Finset.sum_eq_zero fun r _ ↦ by simp [hb]
        · simp
      · intro c' _ hc'
        exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun r _ ↦ by simp [hc']
      · simp
    have hstep2 : (M₂ *ᵥ (M₃ *ᵥ (prodState (ket z₀) (ket (z₀, i₀))).ofLp)) =
        fun p ↦ if p.1 = z₀ then ∑ q : ι, U_B (p.2.1, p.2.2) (z₀, q) * U_x0 q i₀ else 0 := by
      rw [hstep3]
      ext ⟨c, ⟨d, r⟩⟩
      simp only [M₂, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single z₀]
      · rw [Finset.sum_eq_single z₀]
        · by_cases hc : c = z₀
          · subst hc; simp
          · simp [hc]
        · intro b _ hb; exact Finset.sum_eq_zero fun q _ ↦ by simp [hb]
        · simp
      · intro c' _ hc'
        exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hc']
      · simp
    have hstep1 : ∀ (v : κ × (κ × ι) → ℂ),
        (M₁ *ᵥ v) (j, (a, i)) =
          v (((cnotCopyPerm z₀).symm (a, j)).1, (((cnotCopyPerm z₀).symm (a, j)).2, i)) := by
      intro v
      have hperm : permUnitary (Equiv.prodComm κ κ) * permUnitary (cnotCopyPerm z₀) =
          permUnitary ((cnotCopyPerm z₀).trans (Equiv.prodComm κ κ)) := by
        ext p q
        simp only [Matrix.mul_apply, permUnitary_apply, Equiv.trans_apply]
        rw [Finset.sum_eq_single ((Equiv.prodComm κ κ).symm p)]
        · simp only [Equiv.prodComm_apply, Equiv.prodComm_symm, Prod.swap_swap, ↓reduceIte,
            one_mul, Prod.swap_eq_iff_eq_swap]
          rfl
        · intro r _ hr
          have hne : p ≠ r.swap := fun h ↦ hr (by rw [h]; simp)
          simp [hne]
        · simp
      simp only [M₁, hperm, mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply, e_swap,
        Equiv.prodAssoc_symm_apply, kroneckerMap_apply, permUnitary_apply, Matrix.one_apply,
        Equiv.trans_apply, Equiv.prodComm_apply]
      set target : κ × κ := (cnotCopyPerm z₀).symm (a, j)
      rw [Finset.sum_eq_single target.1]
      · rw [Finset.sum_eq_single target.2]
        · rw [Finset.sum_eq_single i]
          · have heq : (Prod.swap (cnotCopyPerm z₀ (target.1, target.2))) = (j, a) := by
              simp [target]
            simp [heq]
          · intro q _ hq; simp [Ne.symm hq]
          · simp
        · intro b _ hb
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          have hne : (j, a) ≠ Prod.swap (cnotCopyPerm z₀ (target.1, b)) := by
            intro heq
            have h1 : (a, j) = cnotCopyPerm z₀ (target.1, b) := by
              have := congrArg Prod.swap heq; simpa using this
            have h2 := congrArg (cnotCopyPerm z₀).symm h1
            simp only [Equiv.symm_apply_apply] at h2
            exact hb (congrArg Prod.snd h2).symm
          simp [hne]
        · simp
      · intro c _ hc
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hne : (j, a) ≠ Prod.swap (cnotCopyPerm z₀ (c, b)) := by
          intro heq
          have h1 : (a, j) = cnotCopyPerm z₀ (c, b) := by
            have := congrArg Prod.swap heq; simpa using this
          have h2 := congrArg (cnotCopyPerm z₀).symm h1
          simp only [Equiv.symm_apply_apply] at h2
          exact hc (congrArg Prod.fst h2).symm
        simp [hne]
      · simp
    have hΨ_mul : Ψ.ofLp = M₁ *ᵥ (M₂ *ᵥ (M₃ *ᵥ (prodState (ket z₀) (ket (z₀, i₀))).ofLp)) := by
      simp only [Ψ, U_prep, M₁, M₂, M₃, Matrix.ofLp_toEuclideanCLM, mulVec_mulVec, Matrix.mul_assoc]
    rw [hΨ_mul, hstep1, hstep2]
    have hiff : ((cnotCopyPerm z₀).symm (a, j)).1 = z₀ ↔ a = j := by
      constructor
      · intro h1
        have h2 := cnotCopyPerm_apply_zero z₀ ((cnotCopyPerm z₀).symm (a, j)).2
        have hpair : (z₀, ((cnotCopyPerm z₀).symm (a, j)).2) = (cnotCopyPerm z₀).symm (a, j) :=
          Prod.ext h1.symm rfl
        rw [hpair] at h2
        have h3 : cnotCopyPerm z₀ ((cnotCopyPerm z₀).symm (a, j)) = (a, j) := by simp
        have h4 : (a, j) = (((cnotCopyPerm z₀).symm (a, j)).2, ((cnotCopyPerm z₀).symm (a, j)).2) :=
          h3.symm.trans h2
        exact (congrArg Prod.fst h4).trans (congrArg Prod.snd h4).symm
      · intro h1
        subst h1
        have h2 : (cnotCopyPerm z₀).symm (a, a) = (z₀, a) :=
          (cnotCopyPerm z₀).symm_apply_eq.mpr (cnotCopyPerm_apply_zero z₀ a).symm
        simp [h2]
    by_cases haj : a = j
    · subst haj
      have h2 : (cnotCopyPerm z₀).symm (a, a) = (z₀, a) :=
        (cnotCopyPerm z₀).symm_apply_eq.mpr (cnotCopyPerm_apply_zero z₀ a).symm
      simp [h2]
    · simp [show ((cnotCopyPerm z₀).symm (a, j)).1 ≠ z₀ from mt hiff.mp haj, haj]
  -- Apply lemma_improveddme to U_prep and reassociate the ancilla
  have hdme := lemma_improveddme z₀ (z₀, i₀) hU_prep_unit
  let e_reassoc : ((κ × (κ × ι)) × κ) × ι ≃ (κ × (κ × ι)) × (κ × ι) :=
    Equiv.prodAssoc (κ × (κ × ι)) κ ι
  let W : Matrix (((κ × (κ × ι)) × κ) × ι) (((κ × (κ × ι)) × κ) × ι) ℂ :=
    (densityBlockEncoding U_prep).submatrix e_reassoc e_reassoc
  have hW_unit : W ∈ unitaryGroup (((κ × (κ × ι)) × κ) × ι) ℂ :=
    submatrix_equiv_mem_unitary.mpr ((isExactBlockEncoding_iff _ _ _).mp hdme).1
  have hW_block : topLeftBlock ((z₀, (z₀, i₀)), z₀) W =
      pureState (toEuclideanCLM (𝕜 := ℂ) B' x₀) := by
    have hdme_block := ((isExactBlockEncoding_iff _ _ _).mp hdme).2
    ext y x
    have h1 := congrFun (congrFun hdme_block (z₀, y)) (z₀, x)
    simp only [topLeftBlock_apply, W, submatrix_apply, e_reassoc, Equiv.prodAssoc_apply] at h1 ⊢
    rw [h1]
    simp only [partialTraceLeft_apply, pureState_apply]
    change ∑ j : κ, Ψ.ofLp (j, (z₀, y)) * star (Ψ.ofLp (j, (z₀, x))) =
      (toEuclideanCLM (𝕜 := ℂ) B' x₀).ofLp y * star ((toEuclideanCLM (𝕜 := ℂ) B' x₀).ofLp x)
    rw [Finset.sum_eq_single z₀]
    · simp only [hΨ_eval z₀ z₀ y, hΨ_eval z₀ z₀ x, ↓reduceIte,
        Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, B', topLeftBlock_apply]
      have hx0 : ∀ q : ι, x₀.ofLp q = U_x0 q i₀ := fun q ↦ by
        simp [x₀, mulVec, dotProduct, ket_apply]
      simp_rw [hx0]
    · intro j _ hj; simp [hΨ_eval j z₀ y, Ne.symm hj]
    · simp
  refine ⟨W, (isBlockEncoding_iff _ _ _ _ _).mpr ⟨hW_unit, ?_⟩⟩
  rw [Complex.ofReal_one, one_smul, hW_block]
  -- Bound ‖pureState (B x₀) - pureState (B' x₀)‖ ≤ 2 * ‖B - B'‖ ≤ 2 * ε
  set u : EuclideanSpace ℂ ι := toEuclideanCLM (𝕜 := ℂ) B x₀
  set v : EuclideanSpace ℂ ι := toEuclideanCLM (𝕜 := ℂ) B' x₀
  have hx0_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hUhU : (U_x0ᴴ * U_x0) i₀ i₀ = 1 := by
        rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU_x0, Matrix.one_apply_eq]
      have hre := congrArg Complex.re hUhU
      simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hxq : x₀.ofLp q = U_x0 q i₀ := by
        simp [x₀, mulVec, dotProduct, ket_apply]
      rw [hxq, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    nlinarith [norm_nonneg x₀]
  have hu_le : ‖u‖ ≤ 1 := by
    calc ‖u‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) B‖ * ‖x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖B‖ * 1 := by rw [← Matrix.cstar_norm_def, hx0_norm]
      _ ≤ 1 := by linarith
  have hv_le : ‖v‖ ≤ 1 := by
    have hB'n : ‖B'‖ ≤ 1 := l2_opNorm_topLeftBlock_le_one z₀ hUB_unit
    calc ‖v‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) B'‖ * ‖x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖B'‖ * 1 := by rw [← Matrix.cstar_norm_def, hx0_norm]
      _ ≤ 1 := by linarith
  have huv_le : ‖u - v‖ ≤ ε := by
    have hsub : u - v = toEuclideanCLM (𝕜 := ℂ) (B - B') x₀ := by
      ext i; simp [u, v]
    rw [hsub]
    calc ‖toEuclideanCLM (𝕜 := ℂ) (B - B') x₀‖
        ≤ ‖toEuclideanCLM (𝕜 := ℂ) (B - B')‖ * ‖x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖B - B'‖ * 1 := by rw [← Matrix.cstar_norm_def, hx0_norm]
      _ = ‖B - B'‖ := mul_one _
      _ ≤ ε := hUB_err
  have hketBra_norm : ∀ a b : EuclideanSpace ℂ ι, ‖ketBra a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦ by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hact : toEuclideanCLM (𝕜 := ℂ) (ketBra a b) w = (inner ℂ b w) • a := by
      ext i; simpa [Matrix.ofLp_toEuclideanCLM] using congrFun (ketBra_mulVec a b w) i
    rw [hact, norm_smul]
    calc ‖inner ℂ b w‖ * ‖a‖ ≤ (‖b‖ * ‖w‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm b w) (norm_nonneg _)
      _ = ‖a‖ * ‖b‖ * ‖w‖ := by ring
  have hdiff_pure : pureState u - pureState v = ketBra (u - v) u + ketBra v (u - v) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, pureState_apply, ketBra, Matrix.of_apply,
      WithLp.ofLp_sub, Pi.sub_apply, star_sub, Complex.star_def]
    ring
  rw [hdiff_pure]
  calc ‖ketBra (u - v) u + ketBra v (u - v)‖
      ≤ ‖ketBra (u - v) u‖ + ‖ketBra v (u - v)‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ * ‖u‖ + ‖v‖ * ‖u - v‖ := add_le_add (hketBra_norm _ _) (hketBra_norm _ _)
    _ ≤ ε * 1 + 1 * ε :=
        add_le_add (mul_le_mul huv_le hu_le (norm_nonneg _) (le_trans (norm_nonneg _) huv_le))
          (mul_le_mul hv_le huv_le (norm_nonneg _) zero_le_one)
    _ = 2 * ε := by ring

/-- Block encoding of `ρ̃_k = ρ_k |x₀⟩⟨x₀|` via `lemma_product` (`main.tex:175-180`):
given a `(1, ε)`-block-encoding of `ρ_k` and a state-prep unitary `U_x0` preparing `|x₀⟩`,
`productBlockEncoding` constructs a `(1, ε)`-block-encoding of `ρ̃_k`. -/
theorem blockEncoding_rhoKTilde {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    {z₀ : κ} {i₀ : ι} {ε : ℝ} {A : Matrix ι ι ℂ} {s : ℝ} {k : ℕ}
    {U_x0 : Matrix ι ι ℂ} (hU_x0 : U_x0 ∈ unitaryGroup ι ℂ)
    {U_rk : Matrix (κ × ι) (κ × ι) ℂ}
    (hU_rk : IsBlockEncoding z₀ 1 ε (rhoK A s k (toEuclideanCLM (𝕜 := ℂ) U_x0 (ket i₀))) U_rk) :
    ∃ W : Matrix ((κ × (Unit × ι)) × ι) ((κ × (Unit × ι)) × ι) ℂ,
      IsBlockEncoding (z₀, ((), i₀)) 1 ε
        (rhoKTilde A s k (toEuclideanCLM (𝕜 := ℂ) U_x0 (ket i₀))) W := by
  obtain ⟨U_proj, hU_proj⟩ := lemma_pureState_blockEncoding i₀ hU_x0
  have hU_proj_be : IsBlockEncoding ((), i₀) 1 0
      (pureState (toEuclideanCLM (𝕜 := ℂ) U_x0 (ket i₀))) U_proj := by
    rw [isExactBlockEncoding_iff] at hU_proj
    rw [isBlockEncoding_iff]
    exact ⟨hU_proj.1, by rw [Complex.ofReal_one, one_smul, hU_proj.2, sub_self, norm_zero]⟩
  have hprod := lemma_product (α₁ := 1) (α₂ := 1) zero_le_one hU_rk hU_proj_be
  refine ⟨productBlockEncoding U_rk U_proj, ?_⟩
  simpa [rhoKTilde] using hprod

/-! ### Lemma `lemma: lowerbound` (`main.tex:204-209`, Appendix B `main.tex:699-706`) -/

/-- **Lemma `lemma: lowerbound`** (`main.tex:204-207`, Appendix B `main.tex:699-706`):
under Section 2's standing hypothesis (`A` Hermitian with spectrum in `[1 / κ, 1]`, `κ > 0`,
`‖x₀‖ = 1`), the overlap satisfies `|⟨x₀, x_k⟩| ≥ 1 / κ^k` for every `k : ℕ`. -/
theorem lemma_lowerbound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {κ : ℝ} (hκ : 0 < κ)
    (hspec : ∀ i, 1 / κ ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : ‖x₀‖ = 1) (k : ℕ) :
    (1 / κ) ^ k ≤ ‖inner ℂ x₀ (powerState A k x₀)‖ := by
  have habs : ∀ i, |hA.eigenvalues i| ≤ 1 := fun i ↦
    abs_le.mpr ⟨by linarith [(hspec i).1, one_div_pos.mpr hκ], (hspec i).2⟩
  have habs_ge : ∀ i, 1 / κ ≤ |hA.eigenvalues i| := fun i ↦ by
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) (hspec i).1)]; exact (hspec i).1
  have hnorm_pos : 0 < ‖powerVec A k x₀‖ := norm_powerVec_pos hA hκ habs_ge hx₀ k
  have hnorm_le1 : ‖powerVec A k x₀‖ ≤ 1 := norm_powerVec_le_one hA habs hx₀ k
  -- Compute ⟨x₀, A^k x₀⟩ = ∑_i λ_i^k |c_i|^2
  have hinner_raw : inner ℂ x₀ (powerVec A k x₀) =
      ((∑ i : ι, (hA.eigenvalues i) ^ k * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [powerVec_eq_sum_eigenbasis hA k x₀, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_smul_right, Complex.ofReal_mul, Complex.ofReal_pow]
    have hconj : inner ℂ x₀ (hA.eigenvectorBasis i) =
        (starRingEnd ℂ) (inner ℂ (hA.eigenvectorBasis i) x₀) := by
      rw [inner_conj_symm]
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsum_ge : (1 / κ) ^ k ≤
      ∑ i : ι, (hA.eigenvalues i) ^ k * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := by
    have hparse : ∑ i : ι, ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.sum_sq_norm_inner_right x₀, hx₀, one_pow]
    calc (1 / κ) ^ k = (1 / κ) ^ k * 1 := (mul_one _).symm
      _ = (1 / κ) ^ k * ∑ i : ι, ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := by rw [hparse]
      _ = ∑ i : ι, (1 / κ) ^ k * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ i : ι, (hA.eigenvalues i) ^ k * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hspec i).1 k) (sq_nonneg _)
  have hinner_state : ‖inner ℂ x₀ (powerState A k x₀)‖ =
      ‖powerVec A k x₀‖⁻¹ *
        |∑ i : ι, (hA.eigenvalues i) ^ k * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2| := by
    rw [powerState, inner_smul_right, hinner_raw, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), Real.norm_eq_abs]
  rw [hinner_state, abs_of_nonneg (le_trans (by positivity) hsum_ge)]
  have hinv_ge1 : 1 ≤ ‖powerVec A k x₀‖⁻¹ := (one_le_inv₀ hnorm_pos).mpr hnorm_le1
  calc (1 / κ) ^ k = 1 * (1 / κ) ^ k := (one_mul _).symm
    _ ≤ ‖powerVec A k x₀‖⁻¹ *
        ∑ i : ι, (hA.eigenvalues i) ^ k * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 :=
      mul_le_mul hinv_ge1 hsum_ge (by positivity) (inv_nonneg.mpr hnorm_pos.le)

/-- Even-iteration variant of `lemma: lowerbound`: holds under the weaker magnitude bound
`1 / κ ≤ |λ_i| ≤ 1` whenever `k` is even. -/
theorem lemma_lowerbound_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {κ : ℝ} (hκ : 0 < κ)
    (hspec : ∀ i, 1 / κ ≤ |hA.eigenvalues i| ∧ |hA.eigenvalues i| ≤ 1)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : ‖x₀‖ = 1) {k : ℕ} (hk : Even k) :
    (1 / κ) ^ k ≤ ‖inner ℂ x₀ (powerState A k x₀)‖ := by
  have hnorm_pos : 0 < ‖powerVec A k x₀‖ :=
    norm_powerVec_pos hA hκ (fun i ↦ (hspec i).1) hx₀ k
  have hnorm_le1 : ‖powerVec A k x₀‖ ≤ 1 :=
    norm_powerVec_le_one hA (fun i ↦ (hspec i).2) hx₀ k
  have hinner_raw : inner ℂ x₀ (powerVec A k x₀) =
      ((∑ i : ι, (hA.eigenvalues i) ^ k * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [powerVec_eq_sum_eigenbasis hA k x₀, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_smul_right, Complex.ofReal_mul, Complex.ofReal_pow]
    have hconj : inner ℂ x₀ (hA.eigenvectorBasis i) =
        (starRingEnd ℂ) (inner ℂ (hA.eigenvectorBasis i) x₀) := by
      rw [inner_conj_symm]
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsum_ge : (1 / κ) ^ k ≤
      ∑ i : ι, (hA.eigenvalues i) ^ k * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := by
    have hparse : ∑ i : ι, ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.sum_sq_norm_inner_right x₀, hx₀, one_pow]
    obtain ⟨m, rfl⟩ := hk
    calc (1 / κ) ^ (m + m) = (1 / κ) ^ (m + m) * 1 := (mul_one _).symm
      _ = (1 / κ) ^ (m + m) * ∑ i : ι, ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := by rw [hparse]
      _ = ∑ i : ι, (1 / κ) ^ (m + m) * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ i : ι, (hA.eigenvalues i) ^ (m + m) * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : (1 / κ) ^ (m + m) ≤ |hA.eigenvalues i| ^ (m + m) :=
          pow_le_pow_left₀ (by positivity) (hspec i).1 (m + m)
        simpa [← two_mul, pow_mul, sq_abs] using h1
  have hinner_state : ‖inner ℂ x₀ (powerState A k x₀)‖ =
      ‖powerVec A k x₀‖⁻¹ *
        |∑ i : ι, (hA.eigenvalues i) ^ k * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2| := by
    rw [powerState, inner_smul_right, hinner_raw, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), Real.norm_eq_abs]
  rw [hinner_state, abs_of_nonneg (le_trans (by positivity) hsum_ge)]
  have hinv_ge1 : 1 ≤ ‖powerVec A k x₀‖⁻¹ := (one_le_inv₀ hnorm_pos).mpr hnorm_le1
  calc (1 / κ) ^ k = 1 * (1 / κ) ^ k := (one_mul _).symm
    _ ≤ ‖powerVec A k x₀‖⁻¹ *
        ∑ i : ι, (hA.eigenvalues i) ^ k * ‖inner ℂ (hA.eigenvectorBasis i) x₀‖ ^ 2 :=
      mul_le_mul hinv_ge1 hsum_ge (by positivity) (inv_nonneg.mpr hnorm_pos.le)

/-- **Counterexample to Appendix B's loose `main.tex:705` wording (`|λ_i| > 1 / κ`) for odd `k`**:
for `A = diag(1, -1)` (Hermitian with `|λ_i| = 1 ≥ 1 / 2` for every eigenvalue) and unit vector
`x₀ = (1 / √2, 1 / √2)`, at `k = 1` we have `⟨x₀, x₁⟩ = 0 < (1 / 2)^1`. Under Section 2's
standing hypothesis `λ_i ∈ [1 / κ, 1]` (`main.tex:110`), `lemma_lowerbound` holds unconditionally
for all `k`. -/
theorem lemma_lowerbound_signed_odd_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (x₀ : EuclideanSpace ℂ (Fin 2)),
      ‖x₀‖ = 1 ∧
      (∀ i, 1 / (2 : ℝ) < |hA.eigenvalues i| ∧ |hA.eigenvalues i| ≤ 1) ∧
      inner ℂ x₀ (powerState A 1 x₀) = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  let c : ℝ := (Real.sqrt 2)⁻¹
  let x₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((c : ℝ) : ℂ), ((c : ℝ) : ℂ)]
  have hc2 : c ^ 2 = 1 / 2 := by
    simp only [c, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hx₀ : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, hc2]
      norm_num
    nlinarith [norm_nonneg x₀]
  have hspec : ∀ i : Fin 2, 1 / (2 : ℝ) < |hA.eigenvalues i| ∧ |hA.eigenvalues i| ≤ 1 := by
    intro i
    have hA2 : A * A = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hev := hA.mulVec_eigenvectorBasis i
    have hsq : (hA.eigenvalues i : ℂ) ^ 2 • (hA.eigenvectorBasis i).ofLp =
        (hA.eigenvectorBasis i).ofLp := by
      have h1 : A *ᵥ (A *ᵥ (hA.eigenvectorBasis i).ofLp) =
          (hA.eigenvalues i : ℂ) ^ 2 • (hA.eigenvectorBasis i).ofLp := by
        have hact : A *ᵥ (hA.eigenvectorBasis i).ofLp =
            (hA.eigenvalues i : ℂ) • (hA.eigenvectorBasis i).ofLp := by
          ext j; simpa [Complex.real_smul] using congrFun hev j
        rw [hact, mulVec_smul, hact, smul_smul, sq]
      rw [mulVec_mulVec, hA2, one_mulVec] at h1
      exact h1.symm
    have hne : (hA.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have h1 := hA.eigenvectorBasis.orthonormal.1 i
      have h2 : hA.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
      rw [h2, norm_zero] at h1
      norm_num at h1
    have hlam2 : (hA.eigenvalues i) ^ 2 = 1 := by
      have hsub : ((hA.eigenvalues i : ℂ) ^ 2 - 1) • (hA.eigenvectorBasis i).ofLp = 0 := by
        rw [sub_smul, one_smul, hsq, sub_self]
      rcases smul_eq_zero.mp hsub with hc | hv
      · have hcast : (((hA.eigenvalues i) ^ 2 - 1 : ℝ) : ℂ) = 0 := by
          push_cast; exact hc
        linarith [Complex.ofReal_eq_zero.mp hcast]
      · exact absurd hv hne
    have habs1 : |hA.eigenvalues i| = 1 := by
      rw [← sq_abs] at hlam2
      nlinarith [abs_nonneg (hA.eigenvalues i)]
    rw [habs1]; constructor <;> norm_num
  refine ⟨A, hA, x₀, hx₀, hspec, ?_⟩
  rw [powerState, inner_smul_right]
  have hinner0 : inner ℂ x₀ (powerVec A 1 x₀) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [powerVec, x₀, A, RCLike.inner_apply, pow_one, Matrix.ofLp_toEuclideanCLM,
      mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, zero_add, one_mul, neg_mul, Complex.conj_ofReal]
    ring
  rw [hinner0, mul_zero]

/-- **Naive post-selection success probability lower bound** (`main.tex:199-209`):
under Section 2's standing hypotheses,
`‖ζ_k‖^2 = (‖x_k‖^4 / s^{4k}) |⟨x₀, x_k⟩|^2 ≥ 1 / (s^{4k} κ^{6k})`. -/
theorem naive_postselection_prob_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ)
    (hspec : ∀ i, 1 / κ ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : ‖x₀‖ = 1) (k : ℕ) :
    1 / (s ^ (4 * k) * κ ^ (6 * k)) ≤ ‖zetaK A s k x₀‖ ^ 2 := by
  have habs_ge : ∀ i, 1 / κ ≤ |hA.eigenvalues i| := fun i ↦ by
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) (hspec i).1)]; exact (hspec i).1
  have hxk : (1 / κ) ^ k ≤ ‖powerVec A k x₀‖ := norm_powerVec_ge hA hκ habs_ge hx₀ k
  have hov : (1 / κ) ^ k ≤ ‖inner ℂ (powerState A k x₀) x₀‖ := by
    rw [← inner_conj_symm, RCLike.norm_conj]
    exact lemma_lowerbound hA hκ hspec hx₀ k
  have hzeta_sq : ‖zetaK A s k x₀‖ ^ 2 =
      (‖powerVec A k x₀‖ ^ 4 / s ^ (4 * k)) * ‖inner ℂ (powerState A k x₀) x₀‖ ^ 2 := by
    simp only [zetaK, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg hs.le _)), mul_pow, div_pow,
      ← pow_mul]
    ring_nf
  rw [hzeta_sq]
  have h4 : (1 / κ) ^ (4 * k) ≤ ‖powerVec A k x₀‖ ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hxk 4
    simpa [← pow_mul, mul_comm k 4] using this
  have h2 : (1 / κ) ^ (2 * k) ≤ ‖inner ℂ (powerState A k x₀) x₀‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hov 2
    simpa [← pow_mul, mul_comm k 2] using this
  calc 1 / (s ^ (4 * k) * κ ^ (6 * k))
      = ((1 / κ) ^ (4 * k) / s ^ (4 * k)) * (1 / κ) ^ (2 * k) := by
        have h6 : κ ^ (6 * k) = κ ^ (4 * k) * κ ^ (2 * k) := by
          rw [← pow_add]; congr 1; omega
        rw [h6, one_div, one_div, inv_pow, inv_pow]
        field_simp [pow_ne_zero (4 * k) (ne_of_gt hs), pow_ne_zero (4 * k) (ne_of_gt hκ),
          pow_ne_zero (2 * k) (ne_of_gt hκ)]
    _ ≤ (‖powerVec A k x₀‖ ^ 4 / s ^ (4 * k)) * ‖inner ℂ (powerState A k x₀) x₀‖ ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_right h4 (pow_nonneg hs.le _)) h2
          (by positivity) (by positivity)

/-! ### Exponential Filter Bounds (`main.tex:231-233, 252-262`) -/

/-- The exponential filter `f(x) = (1 / 2) exp(-β (1 - x))` (`main.tex:231`). -/
noncomputable def qsvtFilter (β x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-β * (1 - x))

theorem qsvtFilter_bounds {β x : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 2 : ℝ) * Real.exp (-2 * β) ≤ qsvtFilter β x ∧ qsvtFilter β x ≤ 1 / 2 := by
  unfold qsvtFilter
  constructor
  · have h1 : -2 * β ≤ -β * (1 - x) := by nlinarith [hx.1]
    linarith [Real.exp_le_exp.mpr h1]
  · have h2 : -β * (1 - x) ≤ 0 := by nlinarith [hx.2]
    have he : Real.exp (-β * (1 - x)) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr h2
    linarith

/-- Linear-in-`β` deviation bound `|f(x) - 1/2| ≤ β` on `[-1, 1]` (`main.tex:262`). -/
theorem qsvtFilter_sub_half_le {β x : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |qsvtFilter β x - 1 / 2| ≤ β := by
  have hle : qsvtFilter β x ≤ 1 / 2 := (qsvtFilter_bounds hβ hx).2
  rw [abs_of_nonpos (by linarith)]
  have hexp : 1 - β * (1 - x) ≤ Real.exp (-β * (1 - x)) := by
    have := Real.add_one_le_exp (-β * (1 - x))
    linarith
  have h1x : 1 - x ≤ 2 := by linarith [hx.1]
  unfold qsvtFilter
  nlinarith

/-- Numerical bound at `β = 0.01` (`main.tex:260`): `49/100 ≤ f(x) ≤ 1/2` on `[-1, 1]`. -/
theorem qsvtFilter_beta_001 {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (49 / 100 : ℝ) ≤ qsvtFilter (1 / 100) x ∧ qsvtFilter (1 / 100) x ≤ 1 / 2 := by
  have hdev := qsvtFilter_sub_half_le (by norm_num : (0 : ℝ) ≤ 1 / 100) hx
  have hup := (qsvtFilter_bounds (by norm_num : (0 : ℝ) ≤ 1 / 100) hx).2
  rw [abs_le] at hdev
  exact ⟨by linarith [hdev.1], hup⟩

/-- Polynomial approximation of `qsvtFilter β` bounded by `1 / 2` on `[-1, 1]` (`main.tex:231-233`),
obtained by rescaling `lemma_exponential`. -/
theorem polyApprox_qsvtFilter {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ P : ℝ[X],
      (P.natDegree : ℝ) ≤ 10 * Real.sqrt (max β (Real.log (2 / ε)) * Real.log (2 / ε)) + 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 / 2) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |qsvtFilter β x - P.eval x| ≤ ε) := by
  obtain ⟨Q, hQdeg, hQerr⟩ := lemma_exponential hβ (by linarith : 0 < ε / 2) (by linarith)
  let c : ℝ := 1 / (2 * (1 + ε / 2))
  let P : ℝ[X] := Polynomial.C c * Q
  have hc_pos : 0 < c := by positivity
  refine ⟨P, ?_, ?_, ?_⟩
  · have hdegP : P.natDegree ≤ Q.natDegree := Polynomial.natDegree_C_mul_le c Q
    have hlog2 : (1 : ℝ) / (ε / 2) = 2 / ε := by field_simp
    rw [hlog2] at hQdeg
    set B : ℝ := 10 * Real.sqrt (max β (Real.log (2 / ε)) * Real.log (2 / ε))
    have hceil : ((Nat.ceil B : ℕ) : ℝ) ≤ B + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    exact (Nat.cast_le.mpr (hdegP.trans hQdeg)).trans hceil
  · intro x hx
    have hQx : |Real.exp (-β * (1 - x)) - Q.eval x| ≤ ε / 2 := hQerr x hx
    have hexp_pos : 0 < Real.exp (-β * (1 - x)) := Real.exp_pos _
    have hexp_le1 : Real.exp (-β * (1 - x)) ≤ 1 := by
      have : -β * (1 - x) ≤ 0 := by nlinarith [hx.2]
      simpa using Real.exp_le_exp.mpr this
    have hQabs : |Q.eval x| ≤ 1 + ε / 2 := by
      rw [abs_le] at hQx ⊢
      constructor <;> linarith
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos hc_pos]
    calc c * |Q.eval x| ≤ c * (1 + ε / 2) := mul_le_mul_of_nonneg_left hQabs hc_pos.le
      _ = 1 / 2 := by simp only [c]; field_simp [show (1 : ℝ) + ε / 2 ≠ 0 by linarith]
  · intro x hx
    have hQx : |Real.exp (-β * (1 - x)) - Q.eval x| ≤ ε / 2 := hQerr x hx
    have hexp_pos : 0 < Real.exp (-β * (1 - x)) := Real.exp_pos _
    have hexp_le1 : Real.exp (-β * (1 - x)) ≤ 1 := by
      have : -β * (1 - x) ≤ 0 := by nlinarith [hx.2]
      simpa using Real.exp_le_exp.mpr this
    have hdiff_c : |1 / 2 - c| ≤ ε / 4 := by
      have h1 : 1 / 2 - c = (ε / 4) / (1 + ε / 2) := by
        simp only [c]; field_simp [show (1 : ℝ) + ε / 2 ≠ 0 by linarith]; ring
      rw [h1, abs_of_nonneg (by positivity)]
      exact div_le_self (by positivity) (by linarith)
    have hcle : c ≤ 1 / 2 := by
      simp only [c]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, qsvtFilter]
    have hsplit : (1 / 2 : ℝ) * Real.exp (-β * (1 - x)) - c * Q.eval x =
        (1 / 2 - c) * Real.exp (-β * (1 - x)) + c * (Real.exp (-β * (1 - x)) - Q.eval x) := by
      ring
    rw [hsplit]
    calc |(1 / 2 - c) * Real.exp (-β * (1 - x)) + c * (Real.exp (-β * (1 - x)) - Q.eval x)|
        ≤ |(1 / 2 - c) * Real.exp (-β * (1 - x))| + |c * (Real.exp (-β * (1 - x)) - Q.eval x)| :=
          abs_add_le _ _
      _ = |1 / 2 - c| * Real.exp (-β * (1 - x)) + c * |Real.exp (-β * (1 - x)) - Q.eval x| := by
          rw [abs_mul, abs_mul, abs_of_pos hexp_pos, abs_of_pos hc_pos]
      _ ≤ (ε / 4) * 1 + (1 / 2) * (ε / 2) :=
          add_le_add (mul_le_mul hdiff_c hexp_le1 hexp_pos.le (by positivity))
            (mul_le_mul hcle hQx (abs_nonneg _) (by norm_num))
      _ ≤ ε := by linarith

end Papers.arxiv_2407_11744
