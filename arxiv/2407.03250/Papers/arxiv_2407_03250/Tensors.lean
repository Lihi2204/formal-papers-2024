module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, "When big data
   actually are low-rank, or entrywise approximation of certain function-generated matrices",
   arXiv:2407.03250, https://arxiv.org/abs/2407.03250, DOI: https://doi.org/10.1137/24M1687133.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.CPCompression
public import Papers.arxiv_2407_03250.Defs
import PaperLib.LinearAlgebra.Matrix.CrossApproximation
import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain

/-!
# Entrywise Low-Rank Tensor-Train Approximation of Function-Generated Tensors

This module formalizes the entrywise tensor-train (TT) low-rank approximation theory for
function-generated multiway tensors $h(\langle \mathbf{x}_{i_1}^{(1)}, \dots,
\mathbf{x}_{i_d}^{(d)} \rangle)$ from `arXiv:2407.03250`, proved entirely from standard Lean
axioms:

* `higherOrderInnerProd` and `entrywiseApplyTensor`: the $d$-mode higher-order inner product
  $\sum_{\alpha = 1}^m \prod_{j = 1}^d x^{(j)}(\alpha)$ and entrywise univariate function
  application on tensors.
* `tensorMin` and `tensorMax`: extreme entries of nonempty real tensors and their relation to
  the canonical entrywise $\ell_\infty$ norm `‖·‖`.
* `cpTensor_rowMatrix_apply`, `higherOrderInnerProd_abs_le_prod_norm`, and
  `linfNorm_cpTensor_le_prod_maxRowEuclideanNorm`: the CP bridge for row-point matrices and
  the $\ell_\infty$ upper bound by the product of $(2, \infty)$-row norms for $d \ge 2$.
* `theorem_compression_tensor`, `lemma_compression_hadamard_tensor`, and
  `lemma_compression_hadamard_tensor_pow`: TT compression of CP tensors and their Hadamard
  products and entrywise powers via Khatri–Rao factorizations.
* `admitsTTRankLe_add`, `admitsTTRankLe_const`, and `admitsTTRankLe_const_add_sum`: TT bond-rank
  subadditivity under finite sums and constant shifts.
* `lemma_1d_function_dotp_tensor_of_bound`, `lemma_1d_function_dotp_tensor`,
  `corollary_1d_function_dotp_tensor`, and `theorem_1d_function_tensor`: entrywise TT
  approximation bounds for univariate smooth and analytic functions of CP tensors and
  higher-order inner products.
-/

public section

namespace Papers.arxiv_2407_03250

open scoped Matrix

/-! ### Higher-Order Inner Products, Entrywise Tensor Maps, and Extreme Entries -/

/-- The higher-order inner product $\langle \mathbf{x}^{(1)}, \dots, \mathbf{x}^{(d)} \rangle
= \sum_{\alpha = 1}^m \prod_{j = 1}^d \mathbf{x}^{(j)}(\alpha)$ of $d$ vectors in
$\mathbb{R}^m$. -/
noncomputable def higherOrderInnerProd {d m : ℕ}
    (x : Fin d → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ α : Fin m, ∏ j : Fin d, x j α

/-- Definitional characterization of `higherOrderInnerProd`. -/
theorem higherOrderInnerProd_def {d m : ℕ} :
    (higherOrderInnerProd : (Fin d → EuclideanSpace ℝ (Fin m)) → ℝ) =
      fun x ↦ ∑ α : Fin m, ∏ j : Fin d, x j α := by
  rfl

/-- Pointwise evaluation of `higherOrderInnerProd`. -/
@[simp, grind =]
theorem higherOrderInnerProd_apply {d m : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin m)) :
    higherOrderInnerProd x = ∑ α : Fin m, ∏ j : Fin d, x j α := by
  rfl

/-- Entrywise application $h(\mathcal{A})(i) = h(\mathcal{A}(i))$ of a scalar function
$h : \mathbb{R} \to \mathbb{R}$ to a tensor $\mathcal{A} : \iota \to \mathbb{R}$. -/
def entrywiseApplyTensor {ι : Type*} (h : ℝ → ℝ) (A : ι → ℝ) : ι → ℝ :=
  fun i ↦ h (A i)

/-- Definitional characterization of `entrywiseApplyTensor`. -/
theorem entrywiseApplyTensor_def {ι : Type*} (h : ℝ → ℝ) (A : ι → ℝ) :
    entrywiseApplyTensor h A = fun i ↦ h (A i) := by
  rfl

/-- Entrywise evaluation of `entrywiseApplyTensor`. -/
@[simp, grind =]
theorem entrywiseApplyTensor_apply {ι : Type*} (h : ℝ → ℝ) (A : ι → ℝ) (i : ι) :
    entrywiseApplyTensor h A i = h (A i) := by
  rfl

/-- Minimum entry $\min\{\mathcal{A}\}$ of a nonempty real tensor $\mathcal{A}$ of shape
`n : Fin d → ℕ`. -/
noncomputable def tensorMin {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty A

/-- Definitional characterization of `tensorMin`. -/
theorem tensorMin_def {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) :
    tensorMin A = Finset.univ.inf' Finset.univ_nonempty A := by
  rfl

/-- Maximum entry $\max\{\mathcal{A}\}$ of a nonempty real tensor $\mathcal{A}$ of shape
`n : Fin d → ℕ`. -/
noncomputable def tensorMax {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty A

/-- Definitional characterization of `tensorMax`. -/
theorem tensorMax_def {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) :
    tensorMax A = Finset.univ.sup' Finset.univ_nonempty A := by
  rfl

/-- Every entry of a nonempty tensor $\mathcal{A}$ is at least `tensorMin A`. -/
theorem tensorMin_le {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) (i : (p : Fin d) → Fin (n p)) :
    tensorMin A ≤ A i := by
  rw [tensorMin_def]
  exact Finset.inf'_le A (Finset.mem_univ i)

/-- Every entry of a nonempty tensor $\mathcal{A}$ is at most `tensorMax A`. -/
theorem le_tensorMax {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) (i : (p : Fin d) → Fin (n p)) :
    A i ≤ tensorMax A := by
  rw [tensorMax_def]
  exact Finset.le_sup' A (Finset.mem_univ i)

/-- The minimum entry of a nonempty tensor does not exceed its maximum entry. -/
theorem tensorMin_le_tensorMax {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) :
    tensorMin A ≤ tensorMax A :=
  (tensorMin_le A (fun _ ↦ 0)).trans (le_tensorMax A (fun _ ↦ 0))

/-- Every entry of a nonempty tensor $\mathcal{A}$ lies in the closed interval
`[tensorMin A, tensorMax A]`. -/
theorem mem_Icc_tensorMin_tensorMax {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) (i : (p : Fin d) → Fin (n p)) :
    A i ∈ Set.Icc (tensorMin A) (tensorMax A) :=
  ⟨tensorMin_le A i, le_tensorMax A i⟩

/-- There exists an entry of a nonempty tensor $\mathcal{A}$ attaining `tensorMin A`. -/
theorem exists_eq_tensorMin {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) :
    ∃ i : (p : Fin d) → Fin (n p), A i = tensorMin A := by
  rw [tensorMin_def]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty A
  exact ⟨i, hi.symm⟩

/-- There exists an entry of a nonempty tensor $\mathcal{A}$ attaining `tensorMax A`. -/
theorem exists_eq_tensorMax {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) :
    ∃ i : (p : Fin d) → Fin (n p), A i = tensorMax A := by
  rw [tensorMax_def]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty A
  exact ⟨i, hi.symm⟩

/-- Every scalar in `[tensorMin A, tensorMax A]` has absolute value at most `‖A‖`. -/
theorem abs_le_linfNorm_of_mem_Icc_tensor {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (A : ((p : Fin d) → Fin (n p)) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (tensorMin A) (tensorMax A)) :
    |x| ≤ ‖A‖ := by
  obtain ⟨i₁, hmin⟩ := exists_eq_tensorMin A
  obtain ⟨i₂, hmax⟩ := exists_eq_tensorMax A
  have h1 : |A i₁| ≤ ‖A‖ := Real.norm_eq_abs (A i₁) ▸ norm_le_pi_norm A i₁
  have h2 : |A i₂| ≤ ‖A‖ := Real.norm_eq_abs (A i₂) ▸ norm_le_pi_norm A i₂
  rw [hmin] at h1
  rw [hmax] at h2
  rw [abs_le] at h1 h2 ⊢
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The CP contraction of the row-point matrices `fun j ↦ rowMatrix (x j)` evaluates entrywise
to the higher-order inner product $\langle \mathbf{x}_{i_1}^{(1)}, \dots,
\mathbf{x}_{i_d}^{(d)} \rangle$. -/
theorem cpTensor_rowMatrix_apply {d m : ℕ} {n : Fin d → ℕ}
    (x : (j : Fin d) → Fin (n j) → EuclideanSpace ℝ (Fin m))
    (i : (j : Fin d) → Fin (n j)) :
    TensorTrain.cpTensor (fun j ↦ rowMatrix (x j)) i =
      higherOrderInnerProd (fun j ↦ x j (i j)) := by
  simp [TensorTrain.cpTensor_apply, higherOrderInnerProd_apply, rowMatrix_apply]

/-- Function-level form of `cpTensor_rowMatrix_apply`. -/
theorem cpTensor_rowMatrix {d m : ℕ} {n : Fin d → ℕ}
    (x : (j : Fin d) → Fin (n j) → EuclideanSpace ℝ (Fin m)) :
    TensorTrain.cpTensor (fun j ↦ rowMatrix (x j)) =
      fun i ↦ higherOrderInnerProd (fun j ↦ x j (i j)) :=
  funext (cpTensor_rowMatrix_apply x)

private lemma sum_prod_le_prod_sum {ι κ : Type*} [Fintype κ]
    {s : Finset ι} (hs : s.Nonempty) (a : ι → κ → ℝ) (ha : ∀ j k, 0 ≤ a j k) :
    ∑ k : κ, ∏ j ∈ s, a j k ≤ ∏ j ∈ s, ∑ k : κ, a j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    simp_rw [Finset.prod_insert hj]
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · have hprod_nn : ∀ k : κ, 0 ≤ ∏ i ∈ s, a i k := fun k ↦
        Finset.prod_nonneg fun i _ ↦ ha i k
      calc
        ∑ k : κ, a j k * ∏ i ∈ s, a i k
            ≤ ∑ k : κ, a j k * ∑ k' : κ, ∏ i ∈ s, a i k' := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun k' _ ↦ hprod_nn k') (Finset.mem_univ k))
                (ha j k)
        _ = (∑ k : κ, a j k) * ∑ k' : κ, ∏ i ∈ s, a i k' := by rw [← Finset.sum_mul]
        _ ≤ (∑ k : κ, a j k) * ∏ i ∈ s, ∑ k' : κ, a i k' :=
              mul_le_mul_of_nonneg_left (ih hs_ne) (Finset.sum_nonneg fun k _ ↦ ha j k)

/-- Generalized Cauchy–Schwarz inequality for the higher-order inner product when $d \ge 2$:
$|\langle \mathbf{x}^{(1)}, \dots, \mathbf{x}^{(d)} \rangle| \le \prod_{j=1}^d
\|\mathbf{x}^{(j)}\|_2$. -/
theorem higherOrderInnerProd_abs_le_prod_norm {d m : ℕ} (hd : 2 ≤ d)
    (x : Fin d → EuclideanSpace ℝ (Fin m)) :
    |higherOrderInnerProd x| ≤ ∏ j : Fin d, ‖x j‖ := by
  let j₀ : Fin d := ⟨0, by omega⟩
  let j₁ : Fin d := ⟨1, by omega⟩
  let s : Finset (Fin d) := Finset.univ.erase j₀
  have hs_ne : s.Nonempty := ⟨j₁, Finset.mem_erase.mpr ⟨by simp [j₀, j₁], Finset.mem_univ _⟩⟩
  let v : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun α : Fin m ↦ ∏ j ∈ s, x j α)
  have hinner : higherOrderInnerProd x = @inner ℝ _ _ (x j₀) v := by
    simp only [higherOrderInnerProd_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, v]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x j α) (Finset.mem_univ j₀), mul_comm]
  have hv_sq : ‖v‖ ^ 2 ≤ (∏ j ∈ s, ‖x j‖) ^ 2 := by
    calc
      ‖v‖ ^ 2 = ∑ α : Fin m, ‖v α‖ ^ 2 := EuclideanSpace.norm_sq_eq v
      _ = ∑ α : Fin m, ∏ j ∈ s, (x j α) ^ 2 := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have hvα : v α = ∏ j ∈ s, x j α := rfl
            rw [hvα, Real.norm_eq_abs, sq_abs, Finset.prod_pow]
      _ ≤ ∏ j ∈ s, ∑ α : Fin m, (x j α) ^ 2 :=
            sum_prod_le_prod_sum hs_ne (fun j α ↦ (x j α) ^ 2) (fun _ _ ↦ sq_nonneg _)
      _ = ∏ j ∈ s, ‖x j‖ ^ 2 := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq (x j)).symm
      _ = (∏ j ∈ s, ‖x j‖) ^ 2 := by rw [Finset.prod_pow]
  have hprod_nn : 0 ≤ ∏ j ∈ s, ‖x j‖ := Finset.prod_nonneg fun j _ ↦ norm_nonneg _
  have hv_le : ‖v‖ ≤ ∏ j ∈ s, ‖x j‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq hprod_nn]
    exact Real.sqrt_le_sqrt hv_sq
  calc
    |higherOrderInnerProd x| = |@inner ℝ _ _ (x j₀) v| := by rw [hinner]
    _ ≤ ‖x j₀‖ * ‖v‖ := abs_real_inner_le_norm (x j₀) v
    _ ≤ ‖x j₀‖ * ∏ j ∈ s, ‖x j‖ := mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
    _ = ∏ j : Fin d, ‖x j‖ :=
          Finset.mul_prod_erase Finset.univ (fun j ↦ ‖x j‖) (Finset.mem_univ j₀)

/-- For $d \ge 2$, every CP tensor satisfies $\|\llbracket \mathbf{A}_1, \dots, \mathbf{A}_d
\rrbracket\|_{\max} \le \prod_{j=1}^d \|\mathbf{A}_j\|_{2, \infty}$. -/
theorem linfNorm_cpTensor_le_prod_maxRowEuclideanNorm {d m : ℕ} (hd : 2 ≤ d)
    {n : Fin d → ℕ} (A : (j : Fin d) → Matrix (Fin (n j)) (Fin m) ℝ) :
    ‖TensorTrain.cpTensor A‖ ≤ ∏ j : Fin d, (A j).maxRowEuclideanNorm := by
  have hnonneg : 0 ≤ ∏ j : Fin d, (A j).maxRowEuclideanNorm :=
    Finset.prod_nonneg fun j _ ↦ (A j).maxRowEuclideanNorm_nonneg
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro i
  let x : Fin d → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (A j (i j))
  have hcp : TensorTrain.cpTensor A i = higherOrderInnerProd x := by
    rw [TensorTrain.cpTensor_apply, higherOrderInnerProd_apply]
  rw [Real.norm_eq_abs, hcp]
  calc
    |higherOrderInnerProd x| ≤ ∏ j : Fin d, ‖x j‖ :=
      higherOrderInnerProd_abs_le_prod_norm hd x
    _ ≤ ∏ j : Fin d, (A j).maxRowEuclideanNorm := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
          rw [EuclideanSpace.norm_eq]
          exact (A j).sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm (i j)

/-! ### Entrywise TT Compression of CP Tensors and Hadamard Products -/

/-- Entrywise TT compression of CP tensors: every CP tensor
$\llbracket \mathbf{A}_1, \dots, \mathbf{A}_d \rrbracket$ admits a TT approximation
$\mathcal{G}$ of bond rank at most `TensorTrain.cpCompressionRank n ε` with entrywise error
at most $\varepsilon \prod_{j=1}^d \|\mathbf{A}_j\|_{2, \infty}$. -/
theorem theorem_compression_tensor {d m : ℕ} (hd : 1 ≤ d)
    {n : Fin d → ℕ} [∀ p, NeZero (n p)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (A : (j : Fin d) → Matrix (Fin (n j)) (Fin m) ℝ) :
    ∃ G : ((j : Fin d) → Fin (n j)) → ℝ,
      TensorTrain.AdmitsTTRankLe (TensorTrain.cpCompressionRank n ε) G ∧
      ‖TensorTrain.cpTensor A - G‖ ≤
        ε * ∏ j : Fin d, (A j).maxRowEuclideanNorm :=
  TensorTrain.exists_admitsTTRankLe_norm_cpTensor_sub_le hd hε0 hε1 A

private lemma maxRowEuclideanNorm_submatrix_transpose_piKhatriRao_le
    {n t M : ℕ} {m : Fin t → ℕ}
    (e : ((s : Fin t) → Fin (m s)) ≃ Fin M)
    (A : (s : Fin t) → Matrix (Fin n) (Fin (m s)) ℝ) :
    (((Matrix.piKhatriRao (fun s : Fin t ↦ (A s)ᵀ))ᵀ).submatrix id e.symm).maxRowEuclideanNorm ≤
      ∏ s : Fin t, (A s).maxRowEuclideanNorm := by
  let F : (s : Fin t) → Matrix (Fin (m s)) (Fin n) ℝ := fun s ↦ (A s)ᵀ
  let Atilde : Matrix (Fin n) (Fin M) ℝ := (Matrix.piKhatriRao F)ᵀ.submatrix id e.symm
  have hprod_nonneg : 0 ≤ ∏ s : Fin t, (A s).maxRowEuclideanNorm :=
    Finset.prod_nonneg fun s _ ↦ (A s).maxRowEuclideanNorm_nonneg
  rw [Atilde.maxRowEuclideanNorm_le_iff hprod_nonneg]
  intro i
  have hsum_sq :
      ∑ α : Fin M, ‖Atilde i α‖ ^ 2 =
        ∏ s : Fin t, ∑ k : Fin (m s), ‖A s i k‖ ^ 2 := by
    calc
      ∑ α : Fin M, ‖Atilde i α‖ ^ 2
          = ∑ idx : (s : Fin t) → Fin (m s), ‖Atilde i (e idx)‖ ^ 2 :=
            (Fintype.sum_equiv e (fun idx ↦ ‖Atilde i (e idx)‖ ^ 2)
              (fun α ↦ ‖Atilde i α‖ ^ 2) (fun _ ↦ rfl)).symm
      _ = ∑ idx : (s : Fin t) → Fin (m s), ∏ s : Fin t, (A s i (idx s)) ^ 2 := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
            change (Matrix.piKhatriRao F (e.symm (e idx)) i) ^ 2 =
              ∏ s : Fin t, (A s i (idx s)) ^ 2
            rw [e.symm_apply_apply, Matrix.piKhatriRao_apply, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            simp [F]
      _ = ∏ s : Fin t, ∑ k : Fin (m s), (A s i k) ^ 2 :=
            (Fintype.prod_sum fun s k ↦ (A s i k) ^ 2).symm
      _ = ∏ s : Fin t, ∑ k : Fin (m s), ‖A s i k‖ ^ 2 := by
            refine Finset.prod_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
  have hprod_le :
      (∏ s : Fin t, ∑ k : Fin (m s), ‖A s i k‖ ^ 2) ≤
        (∏ s : Fin t, (A s).maxRowEuclideanNorm) ^ 2 := by
    rw [← Finset.prod_pow]
    gcongr with s _
    exact (A s).sum_norm_sq_row_le_maxRowEuclideanNorm_sq i
  rw [hsum_sq, ← Real.sqrt_sq hprod_nonneg]
  exact Real.sqrt_le_sqrt hprod_le

/-- Entrywise TT compression of a Hadamard product of $t$ CP tensors via iterated Khatri–Rao
factorizations of their mode matrices. -/
theorem lemma_compression_hadamard_tensor {d t : ℕ} (hd : 1 ≤ d)
    {n : Fin d → ℕ} [∀ p, NeZero (n p)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {m : Fin t → ℕ} (A : (s : Fin t) → (j : Fin d) → Matrix (Fin (n j)) (Fin (m s)) ℝ) :
    ∃ G : ((j : Fin d) → Fin (n j)) → ℝ,
      TensorTrain.AdmitsTTRankLe (TensorTrain.cpCompressionRank n ε) G ∧
      ‖(fun i ↦ ∏ s : Fin t, TensorTrain.cpTensor (A s) i) - G‖ ≤
        ε * ∏ s : Fin t, ∏ j : Fin d, (A s j).maxRowEuclideanNorm := by
  let M : ℕ := Fintype.card ((s : Fin t) → Fin (m s))
  let e : ((s : Fin t) → Fin (m s)) ≃ Fin M := Fintype.equivFin _
  let Atilde : (j : Fin d) → Matrix (Fin (n j)) (Fin M) ℝ := fun j ↦
    ((Matrix.piKhatriRao (fun s : Fin t ↦ (A s j)ᵀ))ᵀ).submatrix id e.symm
  have hcp_eq :
      TensorTrain.cpTensor Atilde = fun i ↦ ∏ s : Fin t, TensorTrain.cpTensor (A s) i := by
    ext i
    rw [TensorTrain.cpTensor_apply]
    have hswap :
        (∑ α : Fin M, ∏ j : Fin d, Atilde j (i j) α) =
          ∑ idx : (s : Fin t) → Fin (m s),
            ∏ s : Fin t, ∏ j : Fin d, A s j (i j) (idx s) := by
      calc
        (∑ α : Fin M, ∏ j : Fin d, Atilde j (i j) α)
            = ∑ idx : (s : Fin t) → Fin (m s), ∏ j : Fin d, Atilde j (i j) (e idx) :=
              (Fintype.sum_equiv e (fun idx ↦ ∏ j : Fin d, Atilde j (i j) (e idx))
                (fun α ↦ ∏ j : Fin d, Atilde j (i j) α) (fun _ ↦ rfl)).symm
        _ = ∑ idx : (s : Fin t) → Fin (m s),
              ∏ j : Fin d, ∏ s : Fin t, A s j (i j) (idx s) := by
              refine Finset.sum_congr rfl fun idx _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
              change Matrix.piKhatriRao (fun s : Fin t ↦ (A s j)ᵀ) (e.symm (e idx)) (i j) = _
              rw [e.symm_apply_apply, Matrix.piKhatriRao_apply]
              refine Finset.prod_congr rfl fun s _ ↦ ?_
              simp
        _ = ∑ idx : (s : Fin t) → Fin (m s),
              ∏ s : Fin t, ∏ j : Fin d, A s j (i j) (idx s) := by
              refine Finset.sum_congr rfl fun idx _ ↦ Finset.prod_comm
    rw [hswap, ← Fintype.prod_sum fun s k ↦ ∏ j : Fin d, A s j (i j) k]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [TensorTrain.cpTensor_apply]
  obtain ⟨G, hGrank, hGerr⟩ :=
    TensorTrain.exists_admitsTTRankLe_norm_cpTensor_sub_le hd hε0 hε1 Atilde
  refine ⟨G, hGrank, ?_⟩
  rw [← hcp_eq]
  calc
    ‖TensorTrain.cpTensor Atilde - G‖
        ≤ ε * ∏ j : Fin d, (Atilde j).maxRowEuclideanNorm := hGerr
    _ ≤ ε * ∏ j : Fin d, ∏ s : Fin t, (A s j).maxRowEuclideanNorm := by
          refine mul_le_mul_of_nonneg_left ?_ hε0.le
          exact Finset.prod_le_prod₀ (fun j _ ↦ (Atilde j).maxRowEuclideanNorm_nonneg)
            fun j _ ↦ maxRowEuclideanNorm_submatrix_transpose_piKhatriRao_le e (fun s ↦ A s j)
    _ = ε * ∏ s : Fin t, ∏ j : Fin d, (A s j).maxRowEuclideanNorm := by
          rw [Finset.prod_comm]

/-- Entrywise TT compression bound for an entrywise power $\mathcal{A}^{\ast s}$ of a CP
tensor $\mathcal{A} = \llbracket \mathbf{A}_1, \dots, \mathbf{A}_d \rrbracket$. -/
theorem lemma_compression_hadamard_tensor_pow {d m : ℕ} (hd : 1 ≤ d)
    {n : Fin d → ℕ} [∀ p, NeZero (n p)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (A : (j : Fin d) → Matrix (Fin (n j)) (Fin m) ℝ) (s : ℕ) :
    ∃ G : ((j : Fin d) → Fin (n j)) → ℝ,
      TensorTrain.AdmitsTTRankLe (TensorTrain.cpCompressionRank n ε) G ∧
      ‖(fun i ↦ TensorTrain.cpTensor A i ^ s) - G‖ ≤
        ε * ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s := by
  obtain ⟨G, hGrank, hGerr⟩ :=
    lemma_compression_hadamard_tensor hd hε0 hε1 (fun _ : Fin s ↦ A)
  have hpow :
      (fun i ↦ ∏ _ : Fin s, TensorTrain.cpTensor A i) =
        fun i ↦ TensorTrain.cpTensor A i ^ s := by
    ext i
    simp
  have hprod :
      ∏ _ : Fin s, ∏ j : Fin d, (A j).maxRowEuclideanNorm =
        ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s := by
    simp [Finset.prod_pow]
  rw [hpow, hprod] at hGerr
  exact ⟨G, hGrank, hGerr⟩

/-! ### TT Bond-Rank Subadditivity and Smooth / Analytic Function Approximation -/

/-- TT bond-rank subadditivity under addition when $d > 0$: if $\mathcal{X}_1$ and
$\mathcal{X}_2$ admit TT bond ranks at most $r_1$ and $r_2$, then $\mathcal{X}_1 + \mathcal{X}_2$
admits TT bond ranks at most $r_1 + r_2$. -/
theorem admitsTTRankLe_add {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (hd : 0 < d) {r₁ r₂ : ℕ} {X₁ X₂ : ((p : Fin d) → Fin (n p)) → R}
    (hX₁ : TensorTrain.AdmitsTTRankLe r₁ X₁) (hX₂ : TensorTrain.AdmitsTTRankLe r₂ X₂) :
    TensorTrain.AdmitsTTRankLe (r₁ + r₂) (X₁ + X₂) := by
  obtain ⟨b₁, hb₁, hXb₁⟩ := (TensorTrain.admitsTTRankLe_def r₁ X₁).mp hX₁
  obtain ⟨b₂, hb₂, hXb₂⟩ := (TensorTrain.admitsTTRankLe_def r₂ X₂).mp hX₂
  obtain ⟨hb10, -, -, -⟩ := (TensorTrain.admitsTTWithRanks_def b₁ X₁).mp hXb₁
  have hr1 : 1 ≤ r₁ := hb10 ▸ hb₁ 0
  refine (TensorTrain.admitsTTRankLe_def (r₁ + r₂) (X₁ + X₂)).mpr
    ⟨TensorTrain.sumRank b₁ b₂, fun k ↦ ?_, TensorTrain.admitsTTWithRanks_add hd hXb₁ hXb₂⟩
  rw [TensorTrain.sumRank_def]
  split_ifs
  · omega
  · exact Nat.add_le_add (hb₁ k) (hb₂ k)

/-- Any constant tensor admits TT bond rank at most $1$ when $d > 0$. -/
theorem admitsTTRankLe_const {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (hd : 0 < d) (c : R) :
    TensorTrain.AdmitsTTRankLe 1 (fun _ : (p : Fin d) → Fin (n p) ↦ c) := by
  have hconst : (fun _ : (p : Fin d) → Fin (n p) ↦ c) =
      c • Matrix.outerProd (fun _ _ ↦ (1 : R)) := by
    ext i
    simp [Matrix.outerProd_apply]
  rw [hconst]
  exact TensorTrain.admitsTTRankLe_smul hd c (TensorTrain.admitsTTRankLe_outerProd le_rfl _)

/-- A constant tensor plus a sum of `t - 1` tensors of TT bond rank at most $r$ admits TT bond
rank at most $1 + (t - 1) r$ when $d > 0$. -/
theorem admitsTTRankLe_const_add_sum {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (hd : 0 < d) {t r : ℕ} (c : ℕ → R)
    (G : ℕ → ((p : Fin d) → Fin (n p)) → R)
    (hGrank : ∀ s ∈ Finset.Ico 1 t, TensorTrain.AdmitsTTRankLe r (G s)) :
    TensorTrain.AdmitsTTRankLe (1 + (t - 1) * r)
      ((fun _ ↦ c 0) + ∑ s ∈ Finset.Ico 1 t, c s • G s) := by
  have hgen : ∀ (S : Finset ℕ),
      (∀ s ∈ S, TensorTrain.AdmitsTTRankLe r (c s • G s)) →
      TensorTrain.AdmitsTTRankLe (1 + S.card * r)
        ((fun _ ↦ c 0) + ∑ s ∈ S, c s • G s) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simpa using admitsTTRankLe_const (n := n) hd (c 0)
    | insert a S ha ih =>
      intro hS
      have hSa : TensorTrain.AdmitsTTRankLe r (c a • G a) := hS a (Finset.mem_insert_self a S)
      have hSS : ∀ s ∈ S, TensorTrain.AdmitsTTRankLe r (c s • G s) :=
        fun s hs ↦ hS s (Finset.mem_insert_of_mem hs)
      have heq :
          (fun _ ↦ c 0) + ∑ s ∈ insert a S, c s • G s =
            ((fun _ ↦ c 0) + ∑ s ∈ S, c s • G s) + c a • G a := by
        rw [Finset.sum_insert ha]
        abel
      have hcard : 1 + (insert a S).card * r = (1 + S.card * r) + r := by
        rw [Finset.card_insert_of_notMem ha]
        ring
      rw [heq, hcard]
      exact admitsTTRankLe_add hd (ih hSS) hSa
  have hterms : ∀ s ∈ Finset.Ico 1 t, TensorTrain.AdmitsTTRankLe r (c s • G s) :=
    fun s hs ↦ TensorTrain.admitsTTRankLe_smul hd (c s) (hGrank s hs)
  simpa [Nat.card_Ico] using hgen (Finset.Ico 1 t) hterms

/-- Entrywise TT low-rank approximation of $h(\mathcal{A})$ for a $C^\infty$ scalar function $h$
on a convex interval $\Omega$ containing $0$ and $[\min\{\mathcal{A}\}, \max\{\mathcal{A}\}]$,
given an explicit uniform bound `M_t` on $|h^{(t)}|$ over $\Omega$. -/
theorem lemma_1d_function_dotp_tensor_of_bound {d m t : ℕ} (hd : 1 ≤ d)
    {n : Fin d → ℕ} [∀ p, NeZero (n p)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Ω : Set ℝ} {h : ℝ → ℝ} (hh : IsSmoothOnInterval Ω h) (h0 : (0 : ℝ) ∈ Ω)
    (A : (j : Fin d) → Matrix (Fin (n j)) (Fin m) ℝ)
    (hI : Set.Icc (tensorMin (TensorTrain.cpTensor A))
      (tensorMax (TensorTrain.cpTensor A)) ⊆ Ω)
    {M_t : ℝ} (hMt : ∀ y ∈ Ω, |iteratedDerivWithin t h Ω y| ≤ M_t) :
    ∃ G : ((j : Fin d) → Fin (n j)) → ℝ,
      TensorTrain.AdmitsTTRankLe (1 + (t - 1) * TensorTrain.cpCompressionRank n ε) G ∧
      ‖entrywiseApplyTensor h (TensorTrain.cpTensor A) - G‖ ≤
        ‖TensorTrain.cpTensor A‖ ^ t / (t.factorial : ℝ) * M_t +
          ε * ∑ s ∈ Finset.Ico 1 t,
            |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
              ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s := by
  have hd0 : 0 < d := hd
  have hMt_nonneg : 0 ≤ M_t := (abs_nonneg _).trans (hMt 0 h0)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨0, TensorTrain.admitsTTRankLe_zero hd0 (by simp), ?_⟩
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul,
      Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty, mul_zero, add_zero, sub_zero]
    rw [pi_norm_le_iff_of_nonneg hMt_nonneg]
    intro i
    rw [Real.norm_eq_abs, entrywiseApplyTensor_apply]
    have hiΩ : TensorTrain.cpTensor A i ∈ Ω :=
      hI (mem_Icc_tensorMin_tensorMax (TensorTrain.cpTensor A) i)
    simpa [iteratedDerivWithin_zero] using hMt (TensorTrain.cpTensor A i) hiΩ
  · have hG_exists : ∀ s : ℕ, ∃ G : ((j : Fin d) → Fin (n j)) → ℝ,
        TensorTrain.AdmitsTTRankLe (TensorTrain.cpCompressionRank n ε) G ∧
        ‖(fun i ↦ TensorTrain.cpTensor A i ^ s) - G‖ ≤
          ε * ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s :=
      fun s ↦ lemma_compression_hadamard_tensor_pow hd hε0 hε1 A s
    choose Gs hGs_rank hGs_err using hG_exists
    let c : ℕ → ℝ := fun s ↦ iteratedDerivWithin s h Ω 0 / (s.factorial : ℝ)
    let P : ((j : Fin d) → Fin (n j)) → ℝ :=
      (fun _ ↦ c 0) + ∑ s ∈ Finset.Ico 1 t, c s • (fun i ↦ TensorTrain.cpTensor A i ^ s)
    let G : ((j : Fin d) → Fin (n j)) → ℝ :=
      (fun _ ↦ c 0) + ∑ s ∈ Finset.Ico 1 t, c s • Gs s
    have hh_conv : Convex ℝ Ω := (isSmoothOnInterval_iff Ω h).mp hh |>.1
    have hh_ct : ContDiffOn ℝ t h Ω := hh.contDiffOn t
    have h_taylor_norm :
        ‖entrywiseApplyTensor h (TensorTrain.cpTensor A) - P‖ ≤
          ‖TensorTrain.cpTensor A‖ ^ t / (t.factorial : ℝ) * M_t := by
      have hfac_nonneg :
          0 ≤ ‖TensorTrain.cpTensor A‖ ^ t / (t.factorial : ℝ) * M_t :=
        mul_nonneg
          (div_nonneg (pow_nonneg (norm_nonneg _) t) (Nat.cast_nonneg _))
          hMt_nonneg
      rw [pi_norm_le_iff_of_nonneg hfac_nonneg]
      intro i
      have hiΩ : TensorTrain.cpTensor A i ∈ Ω :=
        hI (mem_Icc_tensorMin_tensorMax (TensorTrain.cpTensor A) i)
      have hPi : P i = ∑ s ∈ Finset.range t,
          iteratedDerivWithin s h Ω 0 / (s.factorial : ℝ) *
            (TensorTrain.cpTensor A i - 0) ^ s := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot ht]
        simp only [P, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_zero,
          pow_zero, mul_one, c]
      have htay := taylor_eval_bound_on_convex hh_conv h0 ht hh_ct hMt hiΩ
      rw [Pi.sub_apply, Real.norm_eq_abs, entrywiseApplyTensor_apply, hPi]
      calc
        |h (TensorTrain.cpTensor A i) -
            ∑ s ∈ Finset.range t,
              iteratedDerivWithin s h Ω 0 / (s.factorial : ℝ) *
                (TensorTrain.cpTensor A i - 0) ^ s|
            ≤ |TensorTrain.cpTensor A i - 0| ^ t / (t.factorial : ℝ) * M_t := htay
        _ ≤ ‖TensorTrain.cpTensor A‖ ^ t / (t.factorial : ℝ) * M_t := by
              rw [sub_zero]
              have hle : |TensorTrain.cpTensor A i| ≤ ‖TensorTrain.cpTensor A‖ :=
                Real.norm_eq_abs (TensorTrain.cpTensor A i) ▸
                  norm_le_pi_norm (TensorTrain.cpTensor A) i
              gcongr
    have h_alg_norm :
        ‖P - G‖ ≤
          ε * ∑ s ∈ Finset.Ico 1 t,
            |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
              ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s := by
      have hdiff : P - G =
          ∑ s ∈ Finset.Ico 1 t, c s • ((fun i ↦ TensorTrain.cpTensor A i ^ s) - Gs s) := by
        simp only [P, G, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, smul_sub]
      rw [hdiff, Finset.mul_sum]
      calc
        ‖∑ s ∈ Finset.Ico 1 t, c s • ((fun i ↦ TensorTrain.cpTensor A i ^ s) - Gs s)‖
            ≤ ∑ s ∈ Finset.Ico 1 t,
                ‖c s • ((fun i ↦ TensorTrain.cpTensor A i ^ s) - Gs s)‖ :=
              norm_sum_le (Finset.Ico 1 t) _
        _ = ∑ s ∈ Finset.Ico 1 t,
              |c s| * ‖(fun i ↦ TensorTrain.cpTensor A i ^ s) - Gs s‖ :=
              Finset.sum_congr rfl fun s _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ s ∈ Finset.Ico 1 t,
              ε * (|iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
                ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s) := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) :=
                Nat.cast_pos.mpr (Nat.factorial_pos s)
              have hc_abs : |c s| = |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) := by
                simp only [c, abs_div, abs_of_pos hfac_pos]
              rw [hc_abs]
              calc
                |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
                    ‖(fun i ↦ TensorTrain.cpTensor A i ^ s) - Gs s‖
                    ≤ |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
                        (ε * ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s) :=
                      mul_le_mul_of_nonneg_left (hGs_err s) (by positivity)
                _ = ε * (|iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
                      ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s) := by ring
    refine ⟨G, admitsTTRankLe_const_add_sum hd0 c Gs (fun s _ ↦ hGs_rank s), ?_⟩
    have hsplit : entrywiseApplyTensor h (TensorTrain.cpTensor A) - G =
        (entrywiseApplyTensor h (TensorTrain.cpTensor A) - P) + (P - G) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h_taylor_norm h_alg_norm)

/-- Entrywise TT low-rank approximation of $h(\mathcal{A})$ for a $C^\infty$ scalar function $h$
on a convex interval $\Omega$ containing $0$ and $[\min\{\mathcal{A}\}, \max\{\mathcal{A}\}]$. -/
theorem lemma_1d_function_dotp_tensor {d m t : ℕ} (hd : 1 ≤ d)
    {n : Fin d → ℕ} [∀ p, NeZero (n p)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Ω : Set ℝ} {h : ℝ → ℝ} (hh : IsSmoothOnInterval Ω h) (h0 : (0 : ℝ) ∈ Ω)
    (A : (j : Fin d) → Matrix (Fin (n j)) (Fin m) ℝ)
    (hI : Set.Icc (tensorMin (TensorTrain.cpTensor A))
      (tensorMax (TensorTrain.cpTensor A)) ⊆ Ω)
    (hBdd : BddAbove ((fun y ↦ |iteratedDerivWithin t h Ω y|) '' Ω)) :
    ∃ G : ((j : Fin d) → Fin (n j)) → ℝ,
      TensorTrain.AdmitsTTRankLe (1 + (t - 1) * TensorTrain.cpCompressionRank n ε) G ∧
      ‖entrywiseApplyTensor h (TensorTrain.cpTensor A) - G‖ ≤
        ‖TensorTrain.cpTensor A‖ ^ t / (t.factorial : ℝ) *
            sSup ((fun y ↦ |iteratedDerivWithin t h Ω y|) '' Ω) +
          ε * ∑ s ∈ Finset.Ico 1 t,
            |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
              ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s :=
  lemma_1d_function_dotp_tensor_of_bound hd hε0 hε1 hh h0 A hI
    (fun _ hy ↦ le_csSup hBdd (Set.mem_image_of_mem _ hy))

/-- Exponential TT error bound for $h(\mathcal{A})$ under `IsAnalyticGrowthOnInterval` when
$d \ge 2$, $\|\mathbf{A}_j\|_{2, \infty} \le R$ for all $j$, and $t \ge e^2 M R^d$. -/
theorem corollary_1d_function_dotp_tensor {d m t : ℕ} (hd : 2 ≤ d)
    {n : Fin d → ℕ} [∀ p, NeZero (n p)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Ω : Set ℝ} {h : ℝ → ℝ} {C M : ℝ} (hh : IsAnalyticGrowthOnInterval Ω h C M)
    (h0 : (0 : ℝ) ∈ Ω) (A : (j : Fin d) → Matrix (Fin (n j)) (Fin m) ℝ)
    (hI : Set.Icc (tensorMin (TensorTrain.cpTensor A))
      (tensorMax (TensorTrain.cpTensor A)) ⊆ Ω)
    {R : ℝ} (hR : ∀ j : Fin d, (A j).maxRowEuclideanNorm ≤ R)
    (ht : Real.exp 1 ^ 2 * M * R ^ d ≤ (t : ℝ)) :
    ∃ G : ((j : Fin d) → Fin (n j)) → ℝ,
      TensorTrain.AdmitsTTRankLe (1 + (t - 1) * TensorTrain.cpCompressionRank n ε) G ∧
      ‖entrywiseApplyTensor h (TensorTrain.cpTensor A) - G‖ ≤
        C * (Real.exp (-(t : ℝ)) + ε * (Real.exp (M * R ^ d) - 1)) := by
  obtain ⟨hh_smooth, hC, hM, hgrowth⟩ := (isAnalyticGrowthOnInterval_iff Ω h C M).mp hh
  have hd1 : 1 ≤ d := by omega
  have hR_nonneg : 0 ≤ R :=
    (A ⟨0, by omega⟩).maxRowEuclideanNorm_nonneg.trans (hR ⟨0, by omega⟩)
  have hMRd_nonneg : 0 ≤ M * R ^ d := mul_nonneg hM.le (pow_nonneg hR_nonneg d)
  obtain ⟨G, hGrank, hGerr⟩ :=
    lemma_1d_function_dotp_tensor_of_bound hd1 hε0 hε1 hh_smooth h0 A hI
      (M_t := C * M ^ t) (hgrowth t)
  refine ⟨G, hGrank, hGerr.trans ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one,
      Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty, mul_zero, add_zero,
      CharP.cast_eq_zero, neg_zero, Real.exp_zero]
    have hexp_ge : 0 ≤ Real.exp (M * R ^ d) - 1 := sub_nonneg.mpr (Real.one_le_exp hMRd_nonneg)
    have hprod : 0 ≤ ε * (Real.exp (M * R ^ d) - 1) := mul_nonneg hε0.le hexp_ge
    nlinarith
  · have hcp_norm : ‖TensorTrain.cpTensor A‖ ≤ R ^ d := by
      calc
        ‖TensorTrain.cpTensor A‖
            ≤ ∏ j : Fin d, (A j).maxRowEuclideanNorm :=
              linfNorm_cpTensor_le_prod_maxRowEuclideanNorm hd A
        _ ≤ ∏ _j : Fin d, R :=
              Finset.prod_le_prod₀ (fun j _ ↦ (A j).maxRowEuclideanNorm_nonneg) fun j _ ↦ hR j
        _ = R ^ d := by simp
    have hterm1 :
        ‖TensorTrain.cpTensor A‖ ^ t / (t.factorial : ℝ) * (C * M ^ t) ≤
          C * Real.exp (-(t : ℝ)) := by
      calc
        ‖TensorTrain.cpTensor A‖ ^ t / (t.factorial : ℝ) * (C * M ^ t)
            ≤ (R ^ d) ^ t / (t.factorial : ℝ) * (C * M ^ t) := by
              have hpow : ‖TensorTrain.cpTensor A‖ ^ t ≤ (R ^ d) ^ t :=
                pow_le_pow_left₀ (norm_nonneg _) hcp_norm t
              gcongr
        _ = C * ((M * R ^ d) ^ t / (t.factorial : ℝ)) := by rw [mul_pow]; ring
        _ ≤ C * Real.exp (-(t : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hC
              exact pow_div_factorial_le_exp_neg hMRd_nonneg ht1
                (by simpa [mul_assoc] using ht)
    have hterm2 :
        ε * ∑ s ∈ Finset.Ico 1 t,
            |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
              ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s ≤
          C * (ε * (Real.exp (M * R ^ d) - 1)) := by
      have hsum :
          ∑ s ∈ Finset.Ico 1 t,
              |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
                ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s ≤
            C * ∑ s ∈ Finset.Ico 1 t, (M * R ^ d) ^ s / (s.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hs0 : |iteratedDerivWithin s h Ω 0| ≤ C * M ^ s := hgrowth s 0 h0
        have hprod_pow : ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s ≤ (R ^ d) ^ s := by
          calc
            ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s
                ≤ ∏ _j : Fin d, R ^ s :=
                  Finset.prod_le_prod₀
                    (fun j _ ↦ pow_nonneg (A j).maxRowEuclideanNorm_nonneg s)
                    fun j _ ↦ pow_le_pow_left₀ (A j).maxRowEuclideanNorm_nonneg (hR j) s
            _ = (R ^ s) ^ d := by simp
            _ = (R ^ d) ^ s := by rw [← pow_mul, mul_comm s d, pow_mul]
        calc
          |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
              ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s
              ≤ (C * M ^ s) / (s.factorial : ℝ) * (R ^ d) ^ s := by
                have hdiv : |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) ≤
                    (C * M ^ s) / (s.factorial : ℝ) := by gcongr
                exact mul_le_mul hdiv hprod_pow
                  (Finset.prod_nonneg fun j _ ↦ pow_nonneg (A j).maxRowEuclideanNorm_nonneg s)
                  (by positivity)
          _ = C * ((M * R ^ d) ^ s / (s.factorial : ℝ)) := by rw [mul_pow]; ring
      calc
        ε * ∑ s ∈ Finset.Ico 1 t,
              |iteratedDerivWithin s h Ω 0| / (s.factorial : ℝ) *
                ∏ j : Fin d, (A j).maxRowEuclideanNorm ^ s
            ≤ ε * (C * ∑ s ∈ Finset.Ico 1 t, (M * R ^ d) ^ s / (s.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum hε0.le
        _ ≤ ε * (C * (Real.exp (M * R ^ d) - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ hε0.le
              exact mul_le_mul_of_nonneg_left
                (sum_pow_div_factorial_le_exp_sub_one hMRd_nonneg t) hC
        _ = C * (ε * (Real.exp (M * R ^ d) - 1)) := by ring
    linarith

/-- Dimension-independent entrywise TT low-rank approximation for $d$-mode tensors ($d \ge 2$)
generated by $f(\mathbf{x}^{(1)}, \dots, \mathbf{x}^{(d)}) =
h(\langle \mathbf{x}^{(1)}, \dots, \mathbf{x}^{(d)} \rangle)$ with sample points in
$\overline{\mathbb{B}}_{m, R}$ and $t \ge e^2 M R^d$. -/
theorem theorem_1d_function_tensor {d m t : ℕ} (hd : 2 ≤ d)
    {n : Fin d → ℕ} [∀ p, NeZero (n p)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Ω : Set ℝ} {h : ℝ → ℝ} {C M R : ℝ} (hh : IsAnalyticGrowthOnInterval Ω h C M)
    (hΩ : Set.Icc (-(R ^ d)) (R ^ d) ⊆ Ω) (hR : 0 < R)
    (x : (j : Fin d) → Fin (n j) → EuclideanSpace ℝ (Fin m))
    (hx : ∀ j : Fin d, ∀ k : Fin (n j), ‖x j k‖ ≤ R)
    (ht : Real.exp 1 ^ 2 * M * R ^ d ≤ (t : ℝ)) :
    ∃ G : ((j : Fin d) → Fin (n j)) → ℝ,
      TensorTrain.AdmitsTTRankLe (1 + (t - 1) * TensorTrain.cpCompressionRank n ε) G ∧
      ‖(fun i ↦ h (higherOrderInnerProd (fun j ↦ x j (i j)))) - G‖ ≤
        C * (Real.exp (-(t : ℝ)) + ε * (Real.exp (M * R ^ d) - 1)) := by
  let A : (j : Fin d) → Matrix (Fin (n j)) (Fin m) ℝ := fun j ↦ rowMatrix (x j)
  have hA_norm : ∀ j : Fin d, (A j).maxRowEuclideanNorm ≤ R :=
    fun j ↦ maxRowEuclideanNorm_rowMatrix_le (x j) hR.le (hx j)
  have h0 : (0 : ℝ) ∈ Ω := by
    have hpow_nn : 0 ≤ R ^ d := pow_nonneg hR.le d
    exact hΩ ⟨neg_nonpos.mpr hpow_nn, hpow_nn⟩
  have hI :
      Set.Icc (tensorMin (TensorTrain.cpTensor A))
        (tensorMax (TensorTrain.cpTensor A)) ⊆ Ω := by
    intro z hz
    have h1 : |z| ≤ ‖TensorTrain.cpTensor A‖ :=
      abs_le_linfNorm_of_mem_Icc_tensor (TensorTrain.cpTensor A) hz
    have h2 : ‖TensorTrain.cpTensor A‖ ≤ R ^ d := by
      calc
        ‖TensorTrain.cpTensor A‖
            ≤ ∏ j : Fin d, (A j).maxRowEuclideanNorm :=
              linfNorm_cpTensor_le_prod_maxRowEuclideanNorm hd A
        _ ≤ ∏ _j : Fin d, R :=
              Finset.prod_le_prod₀ (fun j _ ↦ (A j).maxRowEuclideanNorm_nonneg)
                fun j _ ↦ hA_norm j
        _ = R ^ d := by simp
    exact hΩ (abs_le.mp (h1.trans h2))
  have htensor :
      entrywiseApplyTensor h (TensorTrain.cpTensor A) =
        fun i ↦ h (higherOrderInnerProd (fun j ↦ x j (i j))) := by
    ext i
    rw [entrywiseApplyTensor_apply, cpTensor_rowMatrix_apply]
  obtain ⟨G, hGrank, hGerr⟩ :=
    corollary_1d_function_dotp_tensor hd hε0 hε1 hh h0 A hI hA_norm ht
  rw [htensor] at hGerr
  exact ⟨G, hGrank, hGerr⟩

end Papers.arxiv_2407_03250
