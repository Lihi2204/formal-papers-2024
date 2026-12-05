module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atish Agarwala, Jeffrey Pennington, "High
   dimensional analysis reveals conservative sharpening and a stochastic edge of stability",
   arXiv:2404.19261 (v1), https://arxiv.org/abs/2404.19261. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2404_19261.Defs
public import Papers.arxiv_2404_19261.DefsAPI
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spectral Theory of the Noise Kernel Norm

Formalizes the spectral prerequisites and core results on the noise kernel norm
$\mathcal{K} = \max\lambda[(\mathbf{I} - \mathbf{A})^{-1}\mathbf{B}]$ from Section 2.4,
Appendix A.3 (Lemmas A.2–A.4 and the PSD spectral core of Theorem 2.1), and Appendix A.4 of
Agarwala–Pennington (`arXiv:2404.19261v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_19261.integral_abs_mul_le_sum_sq`,
  `Papers.arxiv_2404_19261.tendsto_integral_mul_zero_of_sq`: $L^2$ cross-moment bound
  (Lemma A.2) and convergence of off-diagonal cross moments to zero.
- `Papers.arxiv_2404_19261.maxEigenvalue_eq_sup'_eigenvalues`,
  `Papers.arxiv_2404_19261.eigenvalue_le_maxEigenvalue`,
  `Papers.arxiv_2404_19261.maxEigenvalue_nonneg_of_posSemidef`,
  `Papers.arxiv_2404_19261.maxEigenvalue_eq_l2_opNorm_of_posSemidef`,
  `Papers.arxiv_2404_19261.dotProduct_mulVec_le_maxEigenvalue`,
  `Papers.arxiv_2404_19261.exists_unit_eigenvector_maxEigenvalue`,
  `Papers.arxiv_2404_19261.maxEigenvalue_diagonal`,
  `Papers.arxiv_2404_19261.maxEigenvalue_posDef_of_lt_one`: spectral API for `maxEigenvalue` on
  real symmetric and positive semidefinite matrices.
- `Papers.arxiv_2404_19261.maxEigenvalue_le_maxEigenvalue_add`: monotonicity of `maxEigenvalue`
  under PSD addition (Lemma A.3).
- `Papers.arxiv_2404_19261.eigenvalue_nonneg_of_posSemidef_mul`,
  `Papers.arxiv_2404_19261.maxEigenvalue_mul_posDef_left`,
  `Papers.arxiv_2404_19261.maxEigenvalue_mul_posDef_left_nonneg`,
  `Papers.arxiv_2404_19261.exists_unit_eigenvector_maxEigenvalue_mul_posDef_left`,
  `Papers.arxiv_2404_19261.exists_eigenvector_maxEigenvalue_mul_posDef_left`,
  `Papers.arxiv_2404_19261.noiseKernelNorm_nonneg`: nonnegativity of real eigenvalues of
  products of PSD matrices (Lemma A.4) and $\mathcal{K} \ge 0$.
- `Papers.arxiv_2404_19261.maxEigenvalue_add_lt_one_iff_noiseKernelNorm`,
  `Papers.arxiv_2404_19261.tendsto_pow_mulVec_zero_iff_maxEigenvalue_lt_one`,
  `Papers.arxiv_2404_19261.psd_linear_system_tendsto_zero_iff`: PSD spectral core of
  Theorem 2.1.
- `Papers.arxiv_2404_19261.modeCouplingMatrix_isHermitian`,
  `Papers.arxiv_2404_19261.modeCouplingMatrix_posSemidef`,
  `Papers.arxiv_2404_19261.modeCouplingMatrix_sub_isotropic_posSemidef`,
  `Papers.arxiv_2404_19261.noiseKernelNorm_isotropic_WR`,
  `Papers.arxiv_2404_19261.noiseKernelNormTrace_le_noiseKernelNormHD`,
  `Papers.arxiv_2404_19261.one_sub_beta_mul_noiseKernelNormHD_le_noiseKernelNorm_WR`,
  `Papers.arxiv_2404_19261.noiseKernelNorm_fullBatch_eq_zero`,
  `Papers.arxiv_2404_19261.detDiagMatrix_fullBatch`,
  `Papers.arxiv_2404_19261.stochDiagMatrix_fullBatch`,
  `Papers.arxiv_2404_19261.noiseKernelNorm_withoutReplacement_fullBatch_eq_zero`,
  `Papers.arxiv_2404_19261.noiseKernelNormHD_gt_noiseKernelNorm_fullBatch`,
  `Papers.arxiv_2404_19261.noiseKernelNormHD_ge_one_of_B_unit_modes`,
  `Papers.arxiv_2404_19261.noiseKernelNorm_WR_lt_one_of_B_unit_modes_sub_fullBatch`:
  mode-coupling PSD inequalities, isotropic evaluation, estimator comparisons, full-batch and
  sub-full-batch counterexamples, and non-vacuity of S-EOS.

## Source correspondence

- Appendix A.3 (`sgd_eos.tex:1342-1548`): Lemmas A.2–A.4 and PSD spectral core of Theorem 2.1.
- Section 2.4 & Appendix A.4 (`sgd_eos.tex:557-616`, `sgd_eos.tex:1550-1568`): isotropic limit,
  trace and high-dimensional estimators, $(1 - \beta)$ comparison, and S-EOS non-vacuity.
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace MatrixOrder

/-! ### Lemma A.2: $L^2$ cross-moment bound -/

/-- Pointwise bound $\mathbb{E}[|ab|] \le \mathbb{E}[a^2] + \mathbb{E}[b^2]$ for random variables
$a, b \in L^2(\mu)$. -/
theorem integral_abs_mul_le_sum_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∫ ω, |a ω * b ω| ∂μ ≤ (∫ ω, (a ω) ^ 2 ∂μ) + (∫ ω, (b ω) ^ 2 ∂μ) := by
  have ha2 : Integrable (fun ω ↦ (a ω) ^ 2) μ := ha.integrable_sq
  have hb2 : Integrable (fun ω ↦ (b ω) ^ 2) μ := hb.integrable_sq
  have hsum : Integrable (fun ω ↦ (a ω) ^ 2 + (b ω) ^ 2) μ := ha2.add hb2
  have hab_meas : AEStronglyMeasurable (fun ω ↦ |a ω * b ω|) μ :=
    continuous_abs.comp_aestronglyMeasurable (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)
  have hle : ∀ ω, |a ω * b ω| ≤ (a ω) ^ 2 + (b ω) ^ 2 := by
    intro ω
    have hsq : 0 ≤ (|a ω| - |b ω|) ^ 2 + (a ω) ^ 2 + (b ω) ^ 2 := by positivity
    rw [abs_mul]
    nlinarith [sq_abs (a ω), sq_abs (b ω)]
  have hab_int : Integrable (fun ω ↦ |a ω * b ω|) μ :=
    hsum.mono' hab_meas (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact hle ω)
  calc
    ∫ ω, |a ω * b ω| ∂μ ≤ ∫ ω, (a ω) ^ 2 + (b ω) ^ 2 ∂μ := integral_mono hab_int hsum hle
    _ = (∫ ω, (a ω) ^ 2 ∂μ) + (∫ ω, (b ω) ^ 2 ∂μ) := integral_add ha2 hb2

/-- If $\mathbb{E}[a_t^2] \to 0$ and $\mathbb{E}[b_t^2] \to 0$, then $\mathbb{E}[a_t b_t] \to 0$.
-/
theorem tendsto_integral_mul_zero_of_sq {ι : Type*} {l : Filter ι} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a b : ι → Ω → ℝ} (ha : ∀ t, MemLp (a t) 2 μ)
    (hb : ∀ t, MemLp (b t) 2 μ) (hta : Tendsto (fun t ↦ ∫ ω, (a t ω) ^ 2 ∂μ) l (𝓝 0))
    (htb : Tendsto (fun t ↦ ∫ ω, (b t ω) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun t ↦ ∫ ω, a t ω * b t ω ∂μ) l (𝓝 0) := by
  have hsum : Tendsto (fun t ↦ (∫ ω, (a t ω) ^ 2 ∂μ) + (∫ ω, (b t ω) ^ 2 ∂μ)) l (𝓝 0) := by
    simpa using hta.add htb
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsum
  calc
    ‖∫ ω, a t ω * b t ω ∂μ‖ ≤ ∫ ω, ‖a t ω * b t ω‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ ω, |a t ω * b t ω| ∂μ := by simp_rw [Real.norm_eq_abs]
    _ ≤ (∫ ω, (a t ω) ^ 2 ∂μ) + (∫ ω, (b t ω) ^ 2 ∂μ) :=
      integral_abs_mul_le_sum_sq (ha t) (hb t)

/-! ### `maxEigenvalue` spectral API for real symmetric and PSD matrices -/

/-- For a nonempty real symmetric matrix, `maxEigenvalue M` equals the supremum of its spectral
eigenvalues. -/
theorem maxEigenvalue_eq_sup'_eigenvalues {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    maxEigenvalue M = Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues := by
  rw [maxEigenvalue_eq_realMaxEigenvalue, Matrix.realMaxEigenvalue_eq_maxEigenvalue hM]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
    exact hi ▸ Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ ↦ hM.eigenvalues_le_maxEigenvalue i

/-- Every spectral eigenvalue of a real symmetric matrix is bounded above by `maxEigenvalue M`. -/
theorem eigenvalue_le_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (i : n) :
    hM.eigenvalues i ≤ maxEigenvalue M :=
  Matrix.eigenvalue_le_realMaxEigenvalue hM i

/-- The maximum eigenvalue of a positive semidefinite matrix is nonnegative. -/
theorem maxEigenvalue_nonneg_of_posSemidef {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) :
    0 ≤ maxEigenvalue M :=
  Matrix.realMaxEigenvalue_nonneg_of_posSemidef hM

/-- For a positive semidefinite matrix, `maxEigenvalue M` equals the $\ell^2$ operator norm
`‖M‖`. -/
theorem maxEigenvalue_eq_l2_opNorm_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    maxEigenvalue M = ‖M‖ :=
  Matrix.realMaxEigenvalue_eq_l2_opNorm_of_posSemidef hM

/-- Rayleigh quotient upper bound $\mathbf{v}^\top \mathbf{M} \mathbf{v} \le
(\max\lambda[\mathbf{M}]) (\mathbf{v}^\top \mathbf{v})$ for any real symmetric matrix
$\mathbf{M}$. -/
theorem dotProduct_mulVec_le_maxEigenvalue {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (v : n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ maxEigenvalue M * (v ⬝ᵥ v) :=
  Matrix.dotProduct_mulVec_le_realMaxEigenvalue hM v

/-- Every nonempty real symmetric matrix admits a unit eigenvector achieving `maxEigenvalue M`.
-/
theorem exists_unit_eigenvector_maxEigenvalue {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    ∃ v : n → ℝ, v ⬝ᵥ v = 1 ∧ M *ᵥ v = maxEigenvalue M • v :=
  Matrix.exists_unit_eigenvector_realMaxEigenvalue hM

/-- The maximum eigenvalue of a diagonal matrix equals the maximum diagonal entry. -/
theorem maxEigenvalue_diagonal {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (d : n → ℝ) :
    maxEigenvalue (Matrix.diagonal d) = Finset.univ.sup' Finset.univ_nonempty d :=
  Matrix.realMaxEigenvalue_diagonal d

/-- If $\mathbf{A} \succeq 0$ and $\|\mathbf{A}\|_{\mathrm{op}} < 1$, then
$\mathbf{I} - \mathbf{A}$ is positive definite. -/
theorem maxEigenvalue_posDef_of_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (hA1 : ‖A‖ < 1) :
    (1 - A).PosDef :=
  Matrix.posDef_one_sub_of_posSemidef_of_l2_opNorm_lt_one hA hA1

/-! ### Lemma A.3: Monotonicity under PSD addition -/

/-- Lemma A.3: for positive semidefinite matrices $\mathbf{A}, \mathbf{B}$,
$\max\lambda[\mathbf{A}] \le \max\lambda[\mathbf{A} + \mathbf{B}]$. -/
theorem maxEigenvalue_le_maxEigenvalue_add {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    maxEigenvalue A ≤ maxEigenvalue (A + B) :=
  Matrix.realMaxEigenvalue_le_realMaxEigenvalue_add hA hB

/-! ### Lemma A.4: Nonnegativity of eigenvalues of PSD products -/

/-- Lemma A.4: every real eigenvalue of the product $\mathbf{A}\mathbf{B}$ of two positive
semidefinite matrices is nonnegative. -/
theorem eigenvalue_nonneg_of_posSemidef_mul {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {v : n → ℝ} (hv : v ≠ 0) {μ : ℝ} (hμ : (A * B) *ᵥ v = μ • v) :
    0 ≤ μ := by
  classical
  have hspec : μ ∈ spectrum ℝ (A * B) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_ne_iff, ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨v, hv, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hμ, sub_self]⟩
  exact Matrix.nonneg_of_mem_spectrum_real_mul hA hB hspec

section
local instance instNonUnitalCFCMatrix {m : Type*} [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m ℝ) IsSelfAdjoint := by
  classical
  infer_instance

/-- Similarity reduction of `maxEigenvalue (P * B)` to the symmetric matrix
`CFC.sqrt P * B * CFC.sqrt P` when `P` is positive definite. -/
theorem maxEigenvalue_mul_posDef_left {n : Type*} [Fintype n]
    {P B : Matrix n n ℝ} (hP : P.PosDef) :
    maxEigenvalue (P * B) = maxEigenvalue (CFC.sqrt P * B * CFC.sqrt P) := by
  classical
  exact (Matrix.realMaxEigenvalue_mul_posDef_left hP).trans
    (congrArg Matrix.realMaxEigenvalue (Matrix.sqrtSandwich_def P B))

end

/-- Nonnegativity of `maxEigenvalue (P * B)` when `P` is positive definite and `B` is positive
semidefinite. -/
theorem maxEigenvalue_mul_posDef_left_nonneg {n : Type*} [Fintype n]
    {P B : Matrix n n ℝ} (hP : P.PosDef) (hB : B.PosSemidef) :
    0 ≤ maxEigenvalue (P * B) :=
  Matrix.realMaxEigenvalue_mul_posDef_left_nonneg hP hB

/-- Existence of a unit eigenvector for `P * B` achieving `maxEigenvalue (P * B)` when `P` is
positive definite and `B` is symmetric. -/
theorem exists_unit_eigenvector_maxEigenvalue_mul_posDef_left {n : Type*} [Fintype n]
    [Nonempty n] {P B : Matrix n n ℝ} (hP : P.PosDef) (hB : B.IsHermitian) :
    ∃ w : n → ℝ, w ⬝ᵥ w = 1 ∧ (P * B) *ᵥ w = maxEigenvalue (P * B) • w :=
  Matrix.exists_unit_eigenvector_realMaxEigenvalue_mul_posDef_left hP hB

/-- Existence of a nonzero eigenvector for `P * B` achieving `maxEigenvalue (P * B)` when `P` is
positive definite and `B` is symmetric. -/
theorem exists_eigenvector_maxEigenvalue_mul_posDef_left {n : Type*} [Fintype n]
    [Nonempty n] {P B : Matrix n n ℝ} (hP : P.PosDef) (hB : B.IsHermitian) :
    ∃ w : n → ℝ, w ≠ 0 ∧ (P * B) *ᵥ w = maxEigenvalue (P * B) • w := by
  obtain ⟨w, hw1, hw⟩ := exists_unit_eigenvector_maxEigenvalue_mul_posDef_left hP hB
  exact ⟨w, fun h0 ↦ by simp [h0] at hw1, hw⟩

/-- Nonnegativity of the noise kernel norm $\mathcal{K} \ge 0$ whenever $\mathbf{A}, \mathbf{B}
\succeq 0$ and $\|\mathbf{A}\|_{\mathrm{op}} < 1$. -/
theorem noiseKernelNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hA1 : ‖A‖ < 1) :
    0 ≤ noiseKernelNorm A B := by
  rw [noiseKernelNorm_def]
  exact maxEigenvalue_mul_posDef_left_nonneg (maxEigenvalue_posDef_of_lt_one hA hA1).inv hB

/-! ### PSD spectral core of Theorem 2.1 -/

/-- Spectral characterization of stability for PSD matrices $\mathbf{A}, \mathbf{B}$:
$\max\lambda[\mathbf{A} + \mathbf{B}] < 1 \iff \|\mathbf{A}\|_{\mathrm{op}} < 1 \land
\mathcal{K}(\mathbf{A}, \mathbf{B}) < 1$. -/
theorem maxEigenvalue_add_lt_one_iff_noiseKernelNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    maxEigenvalue (A + B) < 1 ↔ ‖A‖ < 1 ∧ noiseKernelNorm A B < 1 :=
  Matrix.realMaxEigenvalue_add_lt_one_iff hA hB

/-- Convergence of the matrix power sequence $\mathbf{M}^t \mathbf{v} \to \mathbf{0}$ for all
$\mathbf{v}$ holds if and only if $\max\lambda[\mathbf{M}] < 1$, for positive semidefinite
$\mathbf{M}$. -/
theorem tendsto_pow_mulVec_zero_iff_maxEigenvalue_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (∀ v : n → ℝ, Tendsto (fun t ↦ M ^ t *ᵥ v) atTop (𝓝 0)) ↔ maxEigenvalue M < 1 :=
  Matrix.tendsto_pow_mulVec_zero_iff_realMaxEigenvalue_lt_one hM

/-- Combined PSD spectral core of Theorem 2.1: $(\mathbf{A} + \mathbf{B})^t \mathbf{v} \to 0$
for all $\mathbf{v}$ if and only if $\|\mathbf{A}\|_{\mathrm{op}} < 1$ and
$\mathcal{K}(\mathbf{A}, \mathbf{B}) < 1$. -/
theorem psd_linear_system_tendsto_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∀ v : n → ℝ, Tendsto (fun t ↦ (A + B) ^ t *ᵥ v) atTop (𝓝 0)) ↔
      ‖A‖ < 1 ∧ noiseKernelNorm A B < 1 :=
  Matrix.tendsto_pow_add_mulVec_zero_iff hA hB

/-! ### Section 2.4 & Appendix A.4: Mode coupling, isotropic limit, and trace/HD bounds -/

/-- The eigenmode coupling matrix $\mathbf{C} = \mathbf{W}^\top \mathbf{W}$ with
$W_{\alpha\beta} = V_{\alpha\beta}^2$ is positive semidefinite. -/
theorem modeCouplingMatrix_posSemidef {n : Type*} [Fintype n] (V : Matrix n n ℝ) :
    (modeCouplingMatrix V).PosSemidef := by
  let W : Matrix n n ℝ := Matrix.of fun α β ↦ (V α β) ^ 2
  have hC : modeCouplingMatrix V = Wᴴ * W := by
    ext β μ
    rw [modeCouplingMatrix_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [W]
  rw [hC]
  exact Matrix.posSemidef_conjTranspose_mul_self W

/-- The eigenmode coupling matrix `modeCouplingMatrix V` is symmetric. -/
theorem modeCouplingMatrix_isHermitian {n : Type*} [Fintype n] (V : Matrix n n ℝ) :
    (modeCouplingMatrix V).IsHermitian :=
  (modeCouplingMatrix_posSemidef V).isHermitian

/-- For an orthogonal matrix $\mathbf{V}$ ($\mathbf{V}^\top\mathbf{V} = \mathbf{I}$) and
$1 \le D$, $\mathbf{C} - \frac{1}{D}\mathbf{1}\mathbf{1}^\top \succeq 0$. -/
theorem modeCouplingMatrix_sub_isotropic_posSemidef {D : ℕ} (hD : 1 ≤ D)
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : Vᵀ * V = 1) :
    (modeCouplingMatrix V - (1 / (D : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))).PosSemidef := by
  let J1 : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have h_herm : (modeCouplingMatrix V - (1 / (D : ℝ)) • J1).IsHermitian := by
    ext β μ
    simp [modeCouplingMatrix_apply, J1, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h_herm fun x ↦ ?_
  have hcol : ∀ β : Fin D, ∑ α : Fin D, (V α β) ^ 2 = 1 := by
    intro β
    have h := congrFun (congrFun hV β) β
    simpa [Matrix.mul_apply, sq] using h
  have hC_quad : x ⬝ᵥ (modeCouplingMatrix V *ᵥ x) =
      ∑ α : Fin D, (∑ β : Fin D, (V α β) ^ 2 * x β) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, modeCouplingMatrix_apply, Finset.mul_sum]
    calc
      ∑ β : Fin D, ∑ μ : Fin D, x β * ((∑ α : Fin D, (V α β) ^ 2 * (V α μ) ^ 2) * x μ)
          = ∑ β : Fin D, ∑ μ : Fin D, ∑ α : Fin D,
              ((V α β) ^ 2 * x β) * ((V α μ) ^ 2 * x μ) := by
        refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
      _ = ∑ β : Fin D, ∑ α : Fin D, ∑ μ : Fin D,
            ((V α β) ^ 2 * x β) * ((V α μ) ^ 2 * x μ) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ α : Fin D, ∑ β : Fin D, ∑ μ : Fin D,
            ((V α β) ^ 2 * x β) * ((V α μ) ^ 2 * x μ) :=
        Finset.sum_comm
      _ = ∑ α : Fin D, (∑ β : Fin D, (V α β) ^ 2 * x β) ^ 2 := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [sq, Finset.sum_mul_sum]
  have hJ_quad : x ⬝ᵥ (((1 / (D : ℝ)) • J1) *ᵥ x) = (1 / (D : ℝ)) * (∑ β : Fin D, x β) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, J1, Matrix.of_apply,
      mul_one, Finset.mul_sum, one_div]
    rw [sq, Finset.sum_mul_sum]
    calc
      ∑ β : Fin D, ∑ μ : Fin D, x β * ((D : ℝ)⁻¹ * x μ)
          = ∑ β : Fin D, ∑ μ : Fin D, (D : ℝ)⁻¹ * (x β * x μ) := by
        refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
      _ = (D : ℝ)⁻¹ * ∑ β : Fin D, ∑ μ : Fin D, x β * x μ := by
        simp_rw [← Finset.mul_sum]
  have hsum_eq : ∑ α : Fin D, ∑ β : Fin D, (V α β) ^ 2 * x β = ∑ β : Fin D, x β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_mul, hcol β, one_mul]
  have hcs : (∑ α : Fin D, ∑ β : Fin D, (V α β) ^ 2 * x β) ^ 2 ≤
      (D : ℝ) * ∑ α : Fin D, (∑ β : Fin D, (V α β) ^ 2 * x β) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun α : Fin D ↦ ∑ β : Fin D, (V α β) ^ 2 * x β))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have h_div : (1 / (D : ℝ)) * (∑ β : Fin D, x β) ^ 2 ≤
      ∑ α : Fin D, (∑ β : Fin D, (V α β) ^ 2 * x β) ^ 2 := by
    rw [← hsum_eq, one_div, inv_mul_le_iff₀ hD_pos]
    exact hcs
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hC_quad, hJ_quad]
  linarith

private lemma maxEigenvalue_smul_vecMulVec_of_pos {n : Type*} [Fintype n] [Nonempty n]
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) {u v : n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    maxEigenvalue (α₀ • Matrix.vecMulVec u v) = α₀ * (v ⬝ᵥ u) := by
  let M : Matrix n n ℝ := α₀ • Matrix.vecMulVec u v
  have hM_mulVec : ∀ x : n → ℝ, M *ᵥ x = (α₀ * (v ⬝ᵥ x)) • u := by
    intro x
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hvu_pos : 0 < v ⬝ᵥ u := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    refine Finset.sum_pos' (fun i _ ↦ (mul_pos (hv i) (hu i)).le) ?_
    exact ⟨i₀, Finset.mem_univ i₀, mul_pos (hv i₀) (hu i₀)⟩
  have hval_nonneg : 0 ≤ α₀ * (v ⬝ᵥ u) := mul_nonneg hα₀ hvu_pos.le
  have hu_ne : u ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    intro h0
    have := congrFun h0 i₀
    exact (hu i₀).ne' this
  have hbdd : ∀ μ ∈ {μ : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ M *ᵥ x = μ • x}, μ ≤ α₀ * (v ⬝ᵥ u) := by
    rintro μ ⟨x, hx0, hx⟩
    rw [hM_mulVec x] at hx
    by_cases h0 : α₀ * (v ⬝ᵥ x) = 0
    · rw [h0, zero_smul] at hx
      have hμ0 : μ = 0 := by
        by_contra hμ_ne
        exact hx0 ((smul_eq_zero.mp hx.symm).resolve_left hμ_ne)
      rw [hμ0]
      exact hval_nonneg
    · have hvx_ne : v ⬝ᵥ x ≠ 0 := right_ne_zero_of_mul h0
      have hdot : v ⬝ᵥ ((α₀ * (v ⬝ᵥ x)) • u) = v ⬝ᵥ (μ • x) := congrArg (dotProduct v) hx
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
      have hmul : μ * (v ⬝ᵥ x) = (α₀ * (v ⬝ᵥ u)) * (v ⬝ᵥ x) := by linarith
      exact le_of_eq (mul_right_cancel₀ hvx_ne hmul)
  rw [maxEigenvalue_def]
  exact le_antisymm (Real.sSup_le hbdd hval_nonneg)
    (le_csSup ⟨α₀ * (v ⬝ᵥ u), hbdd⟩ ⟨u, hu_ne, hM_mulVec u⟩)

private lemma one_sub_detDiagMatrixWR_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (η : ℝ) (lam : n → ℝ) :
    1 - detDiagMatrixWR η (Matrix.diagonal lam) =
      Matrix.diagonal fun α ↦ η * lam α * (2 - η * lam α) := by
  have h1 : 1 - η • Matrix.diagonal lam = Matrix.diagonal fun α ↦ 1 - η * lam α := by
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [detDiagMatrixWR_def, h1, sq, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    ring
  · simp [hij]

/-- Exact evaluation of `noiseKernelNorm` in the isotropic with-replacement limit
$\mathbf{C}_{\mathrm{iso}} = \frac{1}{D}\mathbf{1}\mathbf{1}^\top$:
$\mathcal{K}(\mathbf{A}_{\mathrm{wr}}, \mathbf{B}_{\mathrm{wr}}) =
(1 - \beta)\hat{\mathcal{K}}_{\mathrm{HD}}$. -/
theorem noiseKernelNorm_isotropic_WR {B D : ℕ} (hB : 1 ≤ B) (hBD : B ≤ D)
    {η : ℝ} (hη : 0 < η) {lam : Fin D → ℝ} (hlam : ∀ α, 0 < lam α ∧ η * lam α < 2) :
    noiseKernelNorm (detDiagMatrixWR η (Matrix.diagonal lam))
      (stochDiagMatrixWR η B (Matrix.diagonal lam)
        ((1 / (D : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)))) =
      (1 - batchFraction B D) * noiseKernelNormHD η B lam := by
  have : Nonempty (Fin D) := ⟨⟨0, lt_of_lt_of_le hB hBD⟩⟩
  let Ciso : Matrix (Fin D) (Fin D) ℝ := (1 / (D : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
  let d : Fin D → ℝ := fun α ↦ η * lam α * (2 - η * lam α)
  have hd_pos : ∀ α, 0 < d α := fun α ↦
    mul_pos (mul_pos hη (hlam α).1) (sub_pos.mpr (hlam α).2)
  have h1A : 1 - detDiagMatrixWR η (Matrix.diagonal lam) = Matrix.diagonal d :=
    one_sub_detDiagMatrixWR_diagonal η lam
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun α ↦ (d α)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply_eq, mul_inv_cancel₀ (hd_pos i).ne']
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  let α₀ : ℝ := (1 - batchFraction B D) * (η / (B : ℝ))
  let u : Fin D → ℝ := fun α ↦ 1 / (2 - η * lam α)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (le_trans hB hBD)
  have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  have hmat : (1 - detDiagMatrixWR η (Matrix.diagonal lam))⁻¹ *
      stochDiagMatrixWR η B (Matrix.diagonal lam) Ciso = α₀ • Matrix.vecMulVec u lam := by
    rw [h1A, hinv, stochDiagMatrixWR_def, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    ext α γ
    simp only [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul,
      Matrix.vecMulVec_apply, Ciso, Matrix.of_apply, mul_one]
    have hlam_ne : lam α ≠ 0 := (hlam α).1.ne'
    have h2_ne : 2 - η * lam α ≠ 0 := (sub_pos.mpr (hlam α).2).ne'
    dsimp only [d, α₀, u]
    rw [batchFraction_def]
    field_simp [hB_ne, hD_ne, hη.ne', hlam_ne, h2_ne]
  have hα₀_nn : 0 ≤ α₀ := by
    have hβ : batchFraction B D ≤ 1 := by
      rw [batchFraction_def, div_le_one hD_pos]
      exact_mod_cast hBD
    exact mul_nonneg (sub_nonneg.mpr hβ) (div_nonneg hη.le hB_pos.le)
  have hu_pos : ∀ α, 0 < u α := fun α ↦ one_div_pos.mpr (sub_pos.mpr (hlam α).2)
  rw [noiseKernelNorm_def]
  change maxEigenvalue ((1 - detDiagMatrixWR η (Matrix.diagonal lam))⁻¹ *
    stochDiagMatrixWR η B (Matrix.diagonal lam) Ciso) = _
  rw [hmat, maxEigenvalue_smul_vecMulVec_of_pos hα₀_nn hu_pos (fun α ↦ (hlam α).1)]
  rw [noiseKernelNormHD_apply]
  simp only [α₀, u, dotProduct, one_div]
  ring_nf

/-- The NTK trace estimator is bounded above by the high-dimensional estimator:
$\hat{\mathcal{K}}_{\mathrm{tr}} \le \hat{\mathcal{K}}_{\mathrm{HD}}$. -/
theorem noiseKernelNormTrace_le_noiseKernelNormHD {D B : ℕ} {η : ℝ} (hη : 0 < η)
    {lam : Fin D → ℝ} (hlam : ∀ α, 0 ≤ lam α ∧ η * lam α < 2) :
    noiseKernelNormTrace η B (Matrix.diagonal lam) ≤ noiseKernelNormHD η B lam := by
  rw [noiseKernelNormTrace_apply, noiseKernelNormHD_apply, Matrix.trace_diagonal]
  have h1 : (η / (2 * (B : ℝ))) * ∑ α : Fin D, lam α =
      (η / (B : ℝ)) * ∑ α : Fin D, lam α / 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [h1]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_)
    (div_nonneg hη.le (Nat.cast_nonneg B))
  have hdenom_pos : 0 < 2 - η * lam α := sub_pos.mpr (hlam α).2
  have hdenom_le : 2 - η * lam α ≤ 2 := by
    nlinarith [(hlam α).1]
  exact div_le_div_of_nonneg_left (hlam α).1 hdenom_pos hdenom_le

/-- Finite-batch comparison for general orthogonal eigenbasis $\mathbf{V}$:
$(1 - \beta)\hat{\mathcal{K}}_{\mathrm{HD}} \le
\mathcal{K}(\mathbf{A}_{\mathrm{wr}}, \mathbf{B}_{\mathrm{wr}})$. -/
theorem one_sub_beta_mul_noiseKernelNormHD_le_noiseKernelNorm_WR {B D : ℕ} (hB : 1 ≤ B)
    (hBD : B ≤ D) {η : ℝ} (hη : 0 < η) {V : Matrix (Fin D) (Fin D) ℝ} (hV : Vᵀ * V = 1)
    {lam : Fin D → ℝ} (hlam : ∀ α, 0 < lam α ∧ η * lam α < 2) :
    (1 - batchFraction B D) * noiseKernelNormHD η B lam ≤
      noiseKernelNorm (detDiagMatrixWR η (Matrix.diagonal lam))
        (stochDiagMatrixWR η B (Matrix.diagonal lam) (modeCouplingMatrix V)) := by
  let Λ : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal lam
  let A : Matrix (Fin D) (Fin D) ℝ := detDiagMatrixWR η Λ
  let Ciso : Matrix (Fin D) (Fin D) ℝ := (1 / (D : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
  let Biso : Matrix (Fin D) (Fin D) ℝ := stochDiagMatrixWR η B Λ Ciso
  let BC : Matrix (Fin D) (Fin D) ℝ := stochDiagMatrixWR η B Λ (modeCouplingMatrix V)
  have h1A_pd : (1 - A).PosDef := by
    rw [show 1 - A = Matrix.diagonal fun α ↦ η * lam α * (2 - η * lam α) from
      one_sub_detDiagMatrixWR_diagonal η lam]
    exact Matrix.PosDef.diagonal fun α ↦ mul_pos (mul_pos hη (hlam α).1) (sub_pos.mpr (hlam α).2)
  have hP_pd : (1 - A)⁻¹.PosDef := h1A_pd.inv
  let S : Matrix (Fin D) (Fin D) ℝ := CFC.sqrt (1 - A)⁻¹
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - A)⁻¹)
  have hS_symm : Sᵀ = S := hS_psd.isHermitian.eq
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (le_trans hB hBD)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hc : 0 ≤ (((batchFraction B D)⁻¹ - 1) * η ^ 2) := by
    have h1 : 1 ≤ (batchFraction B D)⁻¹ := by
      rw [batchFraction_def, one_le_inv₀ (div_pos hB_pos hD_pos), div_le_one hD_pos]
      exact_mod_cast hBD
    exact mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg η)
  have hΛ_symm : Λᵀ = Λ := Matrix.diagonal_transpose lam
  have hBiso_psd : Biso.PosSemidef := by
    have hCiso_psd : Ciso.PosSemidef := by
      have hJ : Matrix.of (fun _ _ : Fin D ↦ (1 : ℝ)) =
          Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (star fun _ ↦ (1 : ℝ)) := by
        ext i j; simp [Matrix.vecMulVec_apply]
      rw [show Ciso = (1 / (D : ℝ)) • Matrix.of (fun _ _ : Fin D ↦ (1 : ℝ)) from rfl, hJ]
      exact (Matrix.posSemidef_vecMulVec_self_star _).smul (one_div_nonneg.mpr hD_pos.le)
    rw [show Biso = (((batchFraction B D)⁻¹ - 1) * η ^ 2) • (Λ * Ciso * Λ) from
      stochDiagMatrixWR_def η B Λ Ciso]
    refine Matrix.PosSemidef.smul ?_ hc
    simpa [hΛ_symm] using hCiso_psd.conjTranspose_mul_mul_same Λ
  have hdiff_psd : (BC - Biso).PosSemidef := by
    have hCdiff := modeCouplingMatrix_sub_isotropic_posSemidef (le_trans hB hBD) hV
    have h_eq : BC - Biso = (((batchFraction B D)⁻¹ - 1) * η ^ 2) •
        (Λ * (modeCouplingMatrix V - Ciso) * Λ) := by
      simp only [BC, Biso, stochDiagMatrixWR_def, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    rw [h_eq]
    refine Matrix.PosSemidef.smul ?_ hc
    have h1 := hCdiff.conjTranspose_mul_mul_same Λ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hΛ_symm] at h1
    exact h1
  have hSBiso_psd : (S * Biso * S).PosSemidef := by
    simpa [hS_symm] using hBiso_psd.conjTranspose_mul_mul_same S
  have hSdiff_psd : (S * (BC - Biso) * S).PosSemidef := by
    simpa [hS_symm] using hdiff_psd.conjTranspose_mul_mul_same S
  have hsum_eq : S * Biso * S + S * (BC - Biso) * S = S * BC * S := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  calc
    (1 - batchFraction B D) * noiseKernelNormHD η B lam = noiseKernelNorm A Biso :=
      (noiseKernelNorm_isotropic_WR hB hBD hη hlam).symm
    _ = maxEigenvalue (S * Biso * S) := by
      rw [noiseKernelNorm_def, maxEigenvalue_mul_posDef_left hP_pd]
    _ ≤ maxEigenvalue (S * Biso * S + S * (BC - Biso) * S) :=
      maxEigenvalue_le_maxEigenvalue_add hSBiso_psd hSdiff_psd
    _ = noiseKernelNorm A BC := by
      rw [hsum_eq, noiseKernelNorm_def, maxEigenvalue_mul_posDef_left hP_pd]

private lemma maxEigenvalue_zero {n : Type*} [Fintype n] [Nonempty n] :
    maxEigenvalue (0 : Matrix n n ℝ) = 0 := by
  classical
  rw [maxEigenvalue_eq_realMaxEigenvalue,
    Matrix.realMaxEigenvalue_eq_maxEigenvalue Matrix.isHermitian_zero]
  exact Matrix.IsHermitian.maxEigenvalue_zero

/-- At full batch ($B = D \ge 1$), the with-replacement noise kernel norm vanishes identically. -/
theorem noiseKernelNorm_fullBatch_eq_zero {D : ℕ} (hD : 1 ≤ D) (η : ℝ)
    (Λ C : Matrix (Fin D) (Fin D) ℝ) :
    noiseKernelNorm (detDiagMatrixWR η Λ) (stochDiagMatrixWR η D Λ C) = 0 := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  rw [noiseKernelNorm_def, stochDiagMatrixWR_def, batchFraction_self (by omega)]
  simp only [inv_one, sub_self, zero_mul, zero_smul, Matrix.mul_zero]
  exact maxEigenvalue_zero

/-- At full batch ($B = D \ge 2$), the without-replacement deterministic diagonal matrix reduces
to $(\mathbf{I} - \eta\boldsymbol{\Lambda})^2$. -/
theorem detDiagMatrix_fullBatch {D : ℕ} (hD : 2 ≤ D) (η : ℝ) (Λ : Matrix (Fin D) (Fin D) ℝ) :
    detDiagMatrix η D Λ = (1 - η • Λ) ^ 2 := by
  rw [detDiagMatrix_def, pairBatchFraction_self hD, batchFraction_self (by omega)]
  simp

/-- At full batch ($B = D \ge 2$), the without-replacement stochastic diagonal matrix vanishes. -/
theorem stochDiagMatrix_fullBatch {D : ℕ} (hD : 2 ≤ D) (η : ℝ)
    (Λ C : Matrix (Fin D) (Fin D) ℝ) :
    stochDiagMatrix η D Λ C = 0 := by
  rw [stochDiagMatrix_def, pairBatchFraction_self hD, batchFraction_self (by omega)]
  simp

/-- At full batch ($B = D \ge 2$), the without-replacement noise kernel norm vanishes identically.
-/
theorem noiseKernelNorm_withoutReplacement_fullBatch_eq_zero {D : ℕ} (hD : 2 ≤ D) (η : ℝ)
    (Λ C : Matrix (Fin D) (Fin D) ℝ) :
    noiseKernelNorm (detDiagMatrix η D Λ) (stochDiagMatrix η D Λ C) = 0 := by
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  rw [noiseKernelNorm_def, stochDiagMatrix_fullBatch hD, Matrix.mul_zero]
  exact maxEigenvalue_zero

/-- Counterexample showing that $\hat{\mathcal{K}}_{\mathrm{HD}} \le \mathcal{K}$ fails without
the finite-batch factor $(1 - \beta)$ at full batch $B = D = 1$: $\mathcal{K} = 0 < 1 =
\hat{\mathcal{K}}_{\mathrm{HD}}$. -/
theorem noiseKernelNormHD_gt_noiseKernelNorm_fullBatch :
    noiseKernelNorm (detDiagMatrixWR 1 (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))))
      (stochDiagMatrixWR 1 1 (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)))
        (modeCouplingMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ))) <
      noiseKernelNormHD 1 1 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  rw [noiseKernelNorm_fullBatch_eq_zero le_rfl, noiseKernelNormHD_apply]
  norm_num

/-- Non-vacuity of S-EOS: if at least $B$ eigenvalues satisfy $\eta\lambda_\alpha = 1$ (with all
$0 \le \lambda_\alpha$ and $\eta\lambda_\alpha < 2$), then $\hat{\mathcal{K}}_{\mathrm{HD}} \ge
1$. -/
theorem noiseKernelNormHD_ge_one_of_B_unit_modes {D B : ℕ} (hB : 1 ≤ B)
    {η : ℝ} (hη : 0 < η) {lam : Fin D → ℝ} (hlam : ∀ α, 0 ≤ lam α ∧ η * lam α < 2)
    (hS : ∃ S : Finset (Fin D), S.card = B ∧ ∀ α ∈ S, η * lam α = 1) :
    1 ≤ noiseKernelNormHD η B lam := by
  obtain ⟨S, hScard, hSval⟩ := hS
  rw [noiseKernelNormHD_apply]
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have h_sum_nonneg : ∀ α : Fin D, 0 ≤ lam α / (2 - η * lam α) := fun α ↦
    div_nonneg (hlam α).1 (sub_pos.mpr (hlam α).2).le
  have hS_le : ∑ α ∈ S, lam α / (2 - η * lam α) ≤ ∑ α : Fin D, lam α / (2 - η * lam α) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun α _ _ ↦ h_sum_nonneg α
  have hS_val : ∑ α ∈ S, lam α / (2 - η * lam α) = (B : ℝ) / η := by
    have hterm : ∀ α ∈ S, lam α / (2 - η * lam α) = η⁻¹ := by
      intro α hα
      have h1 : η * lam α = 1 := hSval α hα
      have hlam_eq : lam α = η⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [h1, hlam_eq]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hScard, nsmul_eq_mul, div_eq_mul_inv]
  calc
    1 = (η / (B : ℝ)) * ((B : ℝ) / η) := by field_simp [hη.ne', hB_pos.ne']
    _ = (η / (B : ℝ)) * ∑ α ∈ S, lam α / (2 - η * lam α) := by rw [hS_val]
    _ ≤ (η / (B : ℝ)) * ∑ α : Fin D, lam α / (2 - η * lam α) :=
      mul_le_mul_of_nonneg_left hS_le (div_nonneg hη.le hB_pos.le)

/-- Sub-full-batch ($1 \le B < D$) counterexample showing that having the largest $B$ eigenvalues
satisfy $\eta\lambda_\alpha = 1$ with $\eta\lambda_{\max} < 2$ implies
$\hat{\mathcal{K}}_{\mathrm{HD}} \ge 1$ yet does not force $\mathcal{K} \ge 1$ without the
finite-batch factor $(1 - \beta)$: for $D = 3$, $B = 2$, $\eta = 1$,
$\lambda = (1, 1, 1/10)$, and $\mathbf{V} = \mathbf{I}$, one has
$\hat{\mathcal{K}}_{\mathrm{HD}} = 39/38 \ge 1$, while $\mathcal{K} = 1/2 < 1$ for
$\mathbf{C}(\mathbf{I}) = \mathbf{I}$ and $\mathcal{K}_{\mathrm{iso}} = 13/38 < 1$ for the
isotropic coupling $\mathbf{C}_{\mathrm{iso}} = \frac{1}{3}\mathbf{1}\mathbf{1}^\top$. -/
theorem noiseKernelNorm_WR_lt_one_of_B_unit_modes_sub_fullBatch :
    let lam : Fin 3 → ℝ := ![1, 1, 1 / 10]
    let Ciso : Matrix (Fin 3) (Fin 3) ℝ := (1 / (3 : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
    (1 ≤ 2 ∧ 2 < 3) ∧
    (∀ α, 0 < lam α ∧ 1 * lam α < 2) ∧
    (∃ S : Finset (Fin 3), S.card = 2 ∧ (∀ α ∈ S, 1 * lam α = 1) ∧
      ∀ α ∈ S, ∀ γ ∉ S, lam γ ≤ lam α) ∧
    1 * maxEigenvalue (Matrix.diagonal lam) < 2 ∧
    noiseKernelNormHD 1 2 lam = 39 / 38 ∧
    1 ≤ noiseKernelNormHD 1 2 lam ∧
    noiseKernelNorm (detDiagMatrixWR 1 (Matrix.diagonal lam))
      (stochDiagMatrixWR 1 2 (Matrix.diagonal lam)
        (modeCouplingMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ))) = 1 / 2 ∧
    noiseKernelNorm (detDiagMatrixWR 1 (Matrix.diagonal lam))
      (stochDiagMatrixWR 1 2 (Matrix.diagonal lam)
        (modeCouplingMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ))) < 1 ∧
    noiseKernelNorm (detDiagMatrixWR 1 (Matrix.diagonal lam))
      (stochDiagMatrixWR 1 2 (Matrix.diagonal lam) Ciso) = 13 / 38 ∧
    noiseKernelNorm (detDiagMatrixWR 1 (Matrix.diagonal lam))
      (stochDiagMatrixWR 1 2 (Matrix.diagonal lam) Ciso) < 1 := by
  intro lam Ciso
  have hlam : ∀ α : Fin 3, 0 < lam α ∧ 1 * lam α < 2 := by
    intro α
    fin_cases α <;> norm_num [lam]
  have hS : ∃ S : Finset (Fin 3), S.card = 2 ∧ (∀ α ∈ S, 1 * lam α = 1) ∧
      ∀ α ∈ S, ∀ γ ∉ S, lam γ ≤ lam α := by
    refine ⟨{0, 1}, by decide, ?_, ?_⟩
    · intro α hα
      fin_cases α <;> simp_all [lam]
    · intro α hα γ hγ
      fin_cases α <;> fin_cases γ <;> simp_all [lam] <;> norm_num
  have hmax : 1 * maxEigenvalue (Matrix.diagonal lam) < 2 := by
    rw [maxEigenvalue_diagonal]
    have hsup : Finset.univ.sup' Finset.univ_nonempty lam = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun α _ ↦ ?_) ?_
      · fin_cases α <;> norm_num [lam]
      · have h0 := Finset.le_sup' lam (Finset.mem_univ (0 : Fin 3))
        norm_num [lam] at h0
        exact h0
    rw [hsup]
    norm_num
  have hHD_eq : noiseKernelNormHD 1 2 lam = 39 / 38 := by
    rw [noiseKernelNormHD_apply, Fin.sum_univ_three]
    norm_num [lam]
  have hHD_ge : 1 ≤ noiseKernelNormHD 1 2 lam := by linarith
  have hC1 : modeCouplingMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    ext β μ
    rw [modeCouplingMatrix_apply, Fin.sum_univ_three]
    fin_cases β <;> fin_cases μ <;> norm_num [Matrix.one_apply]
  have hWR_eq : noiseKernelNorm (detDiagMatrixWR 1 (Matrix.diagonal lam))
      (stochDiagMatrixWR 1 2 (Matrix.diagonal lam)
        (modeCouplingMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ))) = 1 / 2 := by
    let d : Fin 3 → ℝ := fun α ↦ 1 * lam α * (2 - 1 * lam α)
    have hd_pos : ∀ α, 0 < d α := fun α ↦
      mul_pos (mul_pos one_pos (hlam α).1) (sub_pos.mpr (hlam α).2)
    have h1A : 1 - detDiagMatrixWR 1 (Matrix.diagonal lam) = Matrix.diagonal d :=
      one_sub_detDiagMatrixWR_diagonal 1 lam
    have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun α ↦ (d α)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.one_apply_eq, mul_inv_cancel₀ (hd_pos i).ne']
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hprod : (1 - detDiagMatrixWR 1 (Matrix.diagonal lam))⁻¹ *
        stochDiagMatrixWR 1 2 (Matrix.diagonal lam) 1 =
        Matrix.diagonal fun α ↦ (1 / 2 : ℝ) * lam α / (2 - lam α) := by
      rw [h1A, hinv, stochDiagMatrixWR_def, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, d]
        rw [batchFraction_def]
        fin_cases i <;> norm_num [lam]
      · simp [hij]
    rw [noiseKernelNorm_def, hC1, hprod, maxEigenvalue_diagonal]
    refine le_antisymm (Finset.sup'_le _ _ fun α _ ↦ ?_) ?_
    · fin_cases α <;> norm_num [lam]
    · have h0 := Finset.le_sup' (fun α : Fin 3 ↦ (1 / 2 : ℝ) * lam α / (2 - lam α))
        (Finset.mem_univ (0 : Fin 3))
      norm_num [lam] at h0
      exact h0
  have hIso_eq : noiseKernelNorm (detDiagMatrixWR 1 (Matrix.diagonal lam))
      (stochDiagMatrixWR 1 2 (Matrix.diagonal lam) Ciso) = 13 / 38 := by
    have hIso := noiseKernelNorm_isotropic_WR (B := 2) (D := 3) (by omega) (by omega) one_pos hlam
    have hCiso_eq : Ciso = (1 / ((3 : ℕ) : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ) := by
      dsimp only [Ciso]
      norm_num
    rw [hCiso_eq, hIso, batchFraction_def, hHD_eq]
    norm_num
  exact ⟨⟨by omega, by omega⟩, hlam, hS, hmax, hHD_eq, hHD_ge, hWR_eq, by linarith,
    hIso_eq, by linarith⟩

end Papers.arxiv_2404_19261
