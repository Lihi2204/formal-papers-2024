module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed

/-!
# Problem Setup, Architectures, and Pointwise Model Decompositions

Formalization of the in-context linear estimation prompt matrices, single-layer linear attention
and H3 state-space model (SSM) architectures, one-step preconditioned gradient descent (PGD) and
sample-weighted PGD (WPGD) predictors, pointwise residual decompositions, and exact architectural
embeddings.

## Main declarations

- `Papers.arxiv_2407_10005.linearDemoLabels`, `Papers.arxiv_2407_10005.linearQueryLabel`,
  `Papers.arxiv_2407_10005.demoToken`, `Papers.arxiv_2407_10005.queryToken`,
  `Papers.arxiv_2407_10005.promptMatrix`, `Papers.arxiv_2407_10005.maskedPromptMatrix`:
  in-context token representations and prompt matrices $Z$ and $Z_0$.
- `Papers.arxiv_2407_10005.causalConv`, `Papers.arxiv_2407_10005.matrixCausalConv`,
  `Papers.arxiv_2407_10005.ssmImpulseFilter`, `Papers.arxiv_2407_10005.expSmoothingFilter`,
  `Papers.arxiv_2407_10005.linearAttentionSeq`, `Papers.arxiv_2407_10005.h3SsmSeq`:
  1-D causal convolution, SSM filters, and single-layer linear attention and H3 SSM mappings.
- `Papers.arxiv_2407_10005.pgdPred`, `Papers.arxiv_2407_10005.wpgdPred`,
  `Papers.arxiv_2407_10005.attPred`, `Papers.arxiv_2407_10005.ssmPred`,
  `Papers.arxiv_2407_10005.pgdOneStepParam`,
  `Papers.arxiv_2407_10005.pgdOneStepParam_zero_half`,
  `Papers.arxiv_2407_10005.attEffectiveWeight`, `Papers.arxiv_2407_10005.attResidual`,
  `Papers.arxiv_2407_10005.attPred_eq_pgdPred_add_attResidual`,
  `Papers.arxiv_2407_10005.attPred_ofPgd`, `Papers.arxiv_2407_10005.ssmEffectiveOmega`,
  `Papers.arxiv_2407_10005.ssmEffectiveWeight`, `Papers.arxiv_2407_10005.ssmResidual`,
  `Papers.arxiv_2407_10005.ssmPred_eq_wpgdPred_add_ssmResidual`,
  `Papers.arxiv_2407_10005.ssmPred_ofWpgd`,
  `Papers.arxiv_2407_10005.ssmPred_ofPgd_allOnesFilter`:
  query-token predictors, one-step PGD derivation, pointwise decompositions, and exact embeddings.

## Source correspondence

- `sec/setup.tex`:
  Section 2, Eq. (1), Eq. (2), Eq. (2a), Eq. (2b),
  Eq. (3), Eq. (4).
- `app/simplified.tex`:
  Eq. (15), Eq. (17), Eq. (21).

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2407_10005

variable {n d d_s : ℕ}

/-! ### 1. In-context prompt and tokens -/

/-- Noisy linear demonstration labels $y = X\beta + \xi \in \mathbb{R}^n$. -/
@[expose] def linearDemoLabels (X : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) (ξ : Fin n → ℝ) :
    Fin n → ℝ :=
  X.mulVec β + ξ

theorem linearDemoLabels_def (X : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) (ξ : Fin n → ℝ) :
    linearDemoLabels X β ξ = X.mulVec β + ξ := by rfl

@[simp, grind =] theorem linearDemoLabels_apply (X : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ)
    (ξ : Fin n → ℝ) (i : Fin n) : linearDemoLabels X β ξ i = X i ⬝ᵥ β + ξ i := by rfl

/-- Noisy linear query label $y = x^\top \beta + \xi_{\mathrm{query}} \in \mathbb{R}$. -/
@[expose] def linearQueryLabel (x β : Fin d → ℝ) (ξ_query : ℝ) : ℝ := x ⬝ᵥ β + ξ_query

@[simp, grind =] theorem linearQueryLabel_def (x β : Fin d → ℝ) (ξ_query : ℝ) :
    linearQueryLabel x β ξ_query = x ⬝ᵥ β + ξ_query := by rfl

/-- Demonstration token $z_i = [x_i^\top, y_i]^\top \in \mathbb{R}^{d+1}$. -/
def demoToken (x_i : Fin d → ℝ) (y_i : ℝ) : Fin (d + 1) → ℝ := Fin.snoc x_i y_i

theorem demoToken_def (x_i : Fin d → ℝ) (y_i : ℝ) : demoToken x_i y_i = Fin.snoc x_i y_i := by rfl

@[simp, grind =] theorem demoToken_castSucc (x_i : Fin d → ℝ) (y_i : ℝ) (k : Fin d) :
    demoToken x_i y_i k.castSucc = x_i k := by simp [demoToken]

@[simp, grind =] theorem demoToken_last (x_i : Fin d → ℝ) (y_i : ℝ) :
    demoToken x_i y_i (Fin.last d) = y_i := by simp [demoToken]

/-- Query token $z = z_{n+1} = [x^\top, 0]^\top \in \mathbb{R}^{d+1}$. -/
def queryToken (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.snoc x 0

theorem queryToken_def (x : Fin d → ℝ) : queryToken x = Fin.snoc x 0 := by rfl

@[simp, grind =] theorem queryToken_castSucc (x : Fin d → ℝ) (k : Fin d) :
    queryToken x k.castSucc = x k := by simp [queryToken]

@[simp, grind =] theorem queryToken_last (x : Fin d → ℝ) :
    queryToken x (Fin.last d) = 0 := by simp [queryToken]

/-- In-context prompt matrix $Z = [z_1, \dots, z_n, z_{n+1}]^\top$. -/
def promptMatrix (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun i : Fin n ↦ demoToken (X i) (y i)) (queryToken x))

theorem promptMatrix_def (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    promptMatrix X y x =
      Matrix.of (Fin.snoc (fun i : Fin n ↦ demoToken (X i) (y i)) (queryToken x)) := by rfl

/-- Evaluation of `promptMatrix` on demonstration row `i.castSucc`. -/
theorem promptMatrix_castSucc_row (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) (i : Fin n) :
    promptMatrix X y x i.castSucc = demoToken (X i) (y i) := by
  ext k; simp [promptMatrix]

/-- Evaluation of `promptMatrix` on the query row `Fin.last n`. -/
theorem promptMatrix_last_row (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    promptMatrix X y x (Fin.last n) = queryToken x := by
  ext k; simp [promptMatrix]

@[simp, grind =] theorem promptMatrix_castSucc_castSucc (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (x : Fin d → ℝ) (i : Fin n) (k : Fin d) :
    promptMatrix X y x i.castSucc k.castSucc = X i k := by simp [promptMatrix]

@[simp, grind =] theorem promptMatrix_castSucc_last (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) (i : Fin n) :
    promptMatrix X y x i.castSucc (Fin.last d) = y i := by simp [promptMatrix]

@[simp, grind =] theorem promptMatrix_last_castSucc (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) (k : Fin d) :
    promptMatrix X y x (Fin.last n) k.castSucc = x k := by simp [promptMatrix]

@[simp, grind =] theorem promptMatrix_last_last (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) : promptMatrix X y x (Fin.last n) (Fin.last d) = 0 := by simp [promptMatrix]

/-- Post-causal masked prompt matrix $Z_0 = [z_1, \dots, z_n, 0]^\top$. -/
def maskedPromptMatrix (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun i : Fin n ↦ demoToken (X i) (y i)) 0)

theorem maskedPromptMatrix_def (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    maskedPromptMatrix X y =
      Matrix.of (Fin.snoc (fun i : Fin n ↦ demoToken (X i) (y i)) 0) := by rfl

/-- Evaluation of `maskedPromptMatrix` on demonstration row `i.castSucc`. -/
theorem maskedPromptMatrix_castSucc_row (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) : maskedPromptMatrix X y i.castSucc = demoToken (X i) (y i) := by
  ext k; simp [maskedPromptMatrix]

/-- Evaluation of `maskedPromptMatrix` on the masked query row `Fin.last n`. -/
theorem maskedPromptMatrix_last_row (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    maskedPromptMatrix X y (Fin.last n) = 0 := by
  ext k; simp [maskedPromptMatrix]

@[simp, grind =] theorem maskedPromptMatrix_castSucc_castSucc (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (i : Fin n) (k : Fin d) :
    maskedPromptMatrix X y i.castSucc k.castSucc = X i k := by simp [maskedPromptMatrix]

@[simp, grind =] theorem maskedPromptMatrix_castSucc_last (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (i : Fin n) :
    maskedPromptMatrix X y i.castSucc (Fin.last d) = y i := by simp [maskedPromptMatrix]

@[simp, grind =] theorem maskedPromptMatrix_last_apply (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (k : Fin (d + 1)) :
    maskedPromptMatrix X y (Fin.last n) k = 0 := by simp [maskedPromptMatrix]

/-! ### 2. Model architectures -/

/-- One-dimensional causal convolution $(a \ast f)_i = \sum_{j \le i} f_{i-j} a_j$. -/
def causalConv (a f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j : Fin (n + 1),
    if j.1 ≤ i.1 then f ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.2⟩ * a j else 0

theorem causalConv_def (a f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    causalConv a f i = ∑ j : Fin (n + 1),
      if j.1 ≤ i.1 then f ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.2⟩ * a j
      else 0 := by rfl

/-- At `Fin.last n`, `causalConv a f (Fin.last n)` splits into the first `n` terms plus
`f 0 * a_n`. -/
theorem causalConv_last (a f : Fin (n + 1) → ℝ) :
    causalConv a f (Fin.last n) =
      (∑ j : Fin n, f ⟨n - j.1, by omega⟩ * a j.castSucc) + f 0 * a (Fin.last n) := by
  rw [causalConv, Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.last]) (by simp [Fin.last])

/-- When `a (Fin.last n) = 0`, `causalConv a f (Fin.last n)` sums over the first `n` positions. -/
theorem causalConv_last_of_last_eq_zero {a : Fin (n + 1) → ℝ} (f : Fin (n + 1) → ℝ)
    (ha : a (Fin.last n) = 0) :
    causalConv a f (Fin.last n) = ∑ j : Fin n, f ⟨n - j.1, by omega⟩ * a j.castSucc := by
  rw [causalConv_last, ha, mul_zero, add_zero]

/-- Columnwise causal convolution $A \ast f \in \mathbb{R}^{(n+1) \times (d+1)}$. -/
def matrixCausalConv (A : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ) (f : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i k ↦ causalConv (fun j ↦ A j k) f i

theorem matrixCausalConv_def (A : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ) (f : Fin (n + 1) → ℝ) :
    matrixCausalConv A f = Matrix.of fun i k ↦ causalConv (fun j ↦ A j k) f i := by rfl

@[simp, grind =] theorem matrixCausalConv_apply (A : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ)
    (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (k : Fin (d + 1)) :
    matrixCausalConv A f i k = causalConv (fun j ↦ A j k) f i := by rfl

/-- State-space model impulse response filter $f_i = C A^i B$. -/
def ssmImpulseFilter (A : Matrix (Fin d_s) (Fin d_s) ℝ) (B C : Fin d_s → ℝ)
    (i : Fin (n + 1)) : ℝ := C ⬝ᵥ (A ^ i.1).mulVec B

@[simp, grind =] theorem ssmImpulseFilter_def (A : Matrix (Fin d_s) (Fin d_s) ℝ)
    (B C : Fin d_s → ℝ) (i : Fin (n + 1)) :
    ssmImpulseFilter A B C i = C ⬝ᵥ (A ^ i.1).mulVec B := by rfl

/-- Exponential smoothing filter $f_i = \rho^i$ for decay parameter $\rho \in \mathbb{R}$. -/
def expSmoothingFilter (ρ : ℝ) (i : Fin (n + 1)) : ℝ := ρ ^ i.1

@[simp, grind =] theorem expSmoothingFilter_def (ρ : ℝ) (i : Fin (n + 1)) :
    expSmoothingFilter ρ i = ρ ^ i.1 := by rfl

private lemma one_by_one_matrix_pow (ρ : ℝ) (m : ℕ) :
    (Matrix.of (fun _ _ : Fin 1 ↦ ρ)) ^ m = Matrix.of (fun _ _ : Fin 1 ↦ ρ ^ m) := by
  induction m with
  | zero => ext i j; fin_cases i; fin_cases j; simp
  | succ m ih =>
    rw [pow_succ, ih]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, pow_succ]

/-- For $d_s = 1$ with $A = [\rho]$ and $B = C = [1]$, `ssmImpulseFilter` equals
`expSmoothingFilter ρ`. -/
theorem ssmImpulseFilter_dim_one (ρ : ℝ) :
    ssmImpulseFilter (n := n) (d_s := 1) (Matrix.of fun _ _ ↦ ρ) (fun _ ↦ 1) (fun _ ↦ 1) =
      expSmoothingFilter ρ := by
  ext i; rw [ssmImpulseFilter_def, expSmoothingFilter_def, one_by_one_matrix_pow]
  simp [Matrix.mulVec, dotProduct]

/-- At $\rho = 1$, the exponential smoothing filter reduces to the all-ones filter. -/
@[simp, grind =] theorem expSmoothingFilter_one :
    expSmoothingFilter (n := n) 1 = fun _ ↦ 1 := by ext i; simp [expSmoothingFilter]

/-- At $d_s = 1$, $A = [1]$, and $B = C = [1]$, `ssmImpulseFilter` is the all-ones filter. -/
theorem ssmImpulseFilter_dim_one_at_one :
    ssmImpulseFilter (n := n) (d_s := 1) (Matrix.of fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) =
      fun _ ↦ 1 := by rw [ssmImpulseFilter_dim_one, expSmoothingFilter_one]

/-- Single-layer sequence-to-sequence linear attention
$\mathrm{Att}(Z) = (Z W_Q W_K^\top Z^\top) Z W_V$. -/
def linearAttentionSeq (Z : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ :=
  (Z * Wq * Wkᵀ * Zᵀ) * Z * Wv

theorem linearAttentionSeq_def (Z : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    linearAttentionSeq Z Wk Wq Wv = (Z * Wq * Wkᵀ * Zᵀ) * Z * Wv := by rfl

/-- Single-layer sequence-to-sequence H3 SSM
$\mathrm{SSM}(Z) = (Z W_Q) \odot ((Z W_K \odot Z W_V) \ast f)$. -/
def h3SsmSeq (Z : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (f : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i k ↦
    (Z * Wq) i k * matrixCausalConv (Matrix.of fun j l ↦ (Z * Wk) j l * (Z * Wv) j l) f i k

theorem h3SsmSeq_def (Z : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (f : Fin (n + 1) → ℝ) :
    h3SsmSeq Z Wk Wq Wv f = Matrix.of fun i k ↦
      (Z * Wq) i k * matrixCausalConv (Matrix.of fun j l ↦ (Z * Wk) j l * (Z * Wv) j l) f i k := by
  rfl

@[simp, grind =] theorem h3SsmSeq_apply (Z : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (f : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (k : Fin (d + 1)) :
    h3SsmSeq Z Wk Wq Wv f i k =
      (Z * Wq) i k * matrixCausalConv (Matrix.of fun j l ↦ (Z * Wk) j l * (Z * Wv) j l) f i k := by
  rfl

/-! ### 3. Query-token prediction functions -/

/-- One-step PGD query prediction $g_{\mathrm{gd}}(Z) = x^\top W X^\top y$. -/
@[expose] def pgdPred (W : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (x : Fin d → ℝ) : ℝ := x ⬝ᵥ (W * Xᵀ).mulVec y

@[simp, grind =] theorem pgdPred_def (W : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (x : Fin d → ℝ) : pgdPred W X y x = x ⬝ᵥ (W * Xᵀ).mulVec y := by rfl

/-- Parameter iterate after one step of PGD on $\|y - X\beta\|_2^2$ from $\beta_0$. -/
def pgdOneStepParam (W : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (β₀ : Fin d → ℝ) (η : ℝ) : Fin d → ℝ :=
  β₀ - η • W.mulVec ((-2 : ℝ) • Xᵀ.mulVec (y - X.mulVec β₀))

theorem pgdOneStepParam_def (W : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (β₀ : Fin d → ℝ) (η : ℝ) :
    pgdOneStepParam W X y β₀ η =
      β₀ - η • W.mulVec ((-2 : ℝ) • Xᵀ.mulVec (y - X.mulVec β₀)) := by rfl

/-- Quadratic expansion of $\|y - X\beta\|_2^2$ around $\beta = 0$. -/
theorem empiricalSquaredLoss_eq_at_zero (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) :
    (∑ i : Fin n, (y i - X.mulVec β i) ^ 2) =
      (∑ i : Fin n, (y i) ^ 2) + ((-2 : ℝ) • Xᵀ.mulVec y) ⬝ᵥ β +
        ∑ i : Fin n, (X.mulVec β i) ^ 2 := by
  have hlin : ((-2 : ℝ) • Xᵀ.mulVec y) ⬝ᵥ β = -2 * ∑ i : Fin n, y i * X.mulVec β i := by
    rw [smul_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    simp [dotProduct, Finset.mul_sum]
  rw [hlin]; simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- From $\beta_0 = 0$ with $\eta = 1/2$, one step of PGD produces $\hat{\beta} = W X^\top y$. -/
@[grind =] theorem pgdOneStepParam_zero_half (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    pgdOneStepParam W X y 0 (1 / 2) = (W * Xᵀ).mulVec y := by
  rw [pgdOneStepParam_def]
  simp only [Matrix.mulVec_zero, sub_zero, zero_sub, Matrix.mulVec_smul, smul_smul,
    Matrix.mulVec_mulVec]
  norm_num

/-- Evaluating $x^\top \hat{\beta}$ at `pgdOneStepParam W X y 0 (1 / 2)` yields `pgdPred W X y x`.
-/
theorem dotProduct_pgdOneStepParam_zero_half (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ pgdOneStepParam W X y 0 (1 / 2) = pgdPred W X y x := by
  rw [pgdOneStepParam_zero_half, pgdPred_def]

/-- One-step WPGD query prediction $g_{\mathrm{wpgd}}(Z) = x^\top W X^\top (\omega \odot y)$. -/
@[expose] def wpgdPred (W : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ (W * Xᵀ).mulVec (fun i ↦ ω i * y i)

@[simp, grind =] theorem wpgdPred_def (W : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    wpgdPred W ω X y x = x ⬝ᵥ (W * Xᵀ).mulVec (fun i ↦ ω i * y i) := by rfl

/-- Expanded scalar sum formula for `wpgdPred`. -/
theorem wpgdPred_eq_sum (W : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    wpgdPred W ω X y x =
      ∑ i : Fin n, ω i * y i * ∑ k : Fin d, ∑ l : Fin d, x k * W k l * X i l := by
  simp only [wpgdPred_def, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  trans ∑ k : Fin d, ∑ i : Fin n, ω i * y i * ∑ l : Fin d, x k * W k l * X i l
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]

/-- With unit sample weights $\omega = \mathbf{1}_n$, WPGD reduces to standard 1-step PGD. -/
@[grind =] theorem wpgdPred_ones (W : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (x : Fin d → ℝ) :
    wpgdPred W (fun _ ↦ 1) X y x = pgdPred W X y x := by simp [wpgdPred, pgdPred]

/-- With constant sample weights $\omega = c \mathbf{1}_n$, WPGD equals PGD with $c W$. -/
theorem wpgdPred_const (W : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    wpgdPred W (fun _ ↦ c) X y x = pgdPred (c • W) X y x := by
  have hfn : (fun i : Fin n ↦ c * y i) = c • y := rfl
  rw [wpgdPred_def, pgdPred_def, hfn, Matrix.mulVec_smul, Matrix.smul_mul, Matrix.smul_mulVec]

/-- Single-layer causally masked linear attention query prediction
$g_{\mathrm{att}}(Z) = (z^\top W_Q W_K^\top Z_0^\top) Z_0 W_V v$. -/
def attPred (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  (Matrix.vecMul (queryToken x)
    (Wq * Wkᵀ * (maskedPromptMatrix X y)ᵀ * maskedPromptMatrix X y * Wv)) ⬝ᵥ v

theorem attPred_def (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    attPred Wk Wq Wv v X y x =
      (Matrix.vecMul (queryToken x)
        (Wq * Wkᵀ * (maskedPromptMatrix X y)ᵀ * maskedPromptMatrix X y * Wv)) ⬝ᵥ v := by rfl

/-- Single-layer causally masked H3 SSM query prediction
$g_{\mathrm{ssm}}(Z) = ((z^\top W_Q)^\top \odot ((Z_0 W_K \odot Z_0 W_V) \ast f)_{n+1})^\top v$. -/
def ssmPred (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (f : Fin (n + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  let Z₀ := maskedPromptMatrix X y
  (fun k ↦ Matrix.vecMul (queryToken x) Wq k *
    matrixCausalConv (Matrix.of fun j l ↦ (Z₀ * Wk) j l * (Z₀ * Wv) j l) f (Fin.last n) k) ⬝ᵥ v

theorem ssmPred_def (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (f : Fin (n + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (x : Fin d → ℝ) :
    ssmPred Wk Wq Wv v f X y x =
      (fun k ↦ Matrix.vecMul (queryToken x) Wq k *
        matrixCausalConv
          (Matrix.of fun j l ↦
            (maskedPromptMatrix X y * Wk) j l * (maskedPromptMatrix X y * Wv) j l)
          f (Fin.last n) k) ⬝ᵥ v := by rfl

/-! ### 4. Pointwise algebraic decompositions and embeddings -/

/-- Effective $d \times d$ PGD preconditioner $\tilde{W} = v_s \bar{W} + w_1 v_1^\top$ extracted
from $(W_K, W_Q, W_V, v)$. -/
def attEffectiveWeight (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Wv.mulVec v (Fin.last d)) • (Wq * Wkᵀ).submatrix Fin.castSucc Fin.castSucc +
    Matrix.vecMulVec (fun k ↦ (Wq * Wkᵀ) k.castSucc (Fin.last d))
      (fun k ↦ (Wv.mulVec v) k.castSucc)

theorem attEffectiveWeight_def (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) :
    attEffectiveWeight Wk Wq Wv v =
      (Wv.mulVec v (Fin.last d)) • (Wq * Wkᵀ).submatrix Fin.castSucc Fin.castSucc +
        Matrix.vecMulVec (fun k ↦ (Wq * Wkᵀ) k.castSucc (Fin.last d))
          (fun k ↦ (Wv.mulVec v) k.castSucc) := by rfl

@[simp, grind =] theorem attEffectiveWeight_apply (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (k l : Fin d) :
    attEffectiveWeight Wk Wq Wv v k l =
      Wv.mulVec v (Fin.last d) * (Wq * Wkᵀ) k.castSucc l.castSucc +
        (Wq * Wkᵀ) k.castSucc (Fin.last d) * Wv.mulVec v l.castSucc := by rfl

/-- Residual term $\epsilon = x^\top (\bar{W} X^\top X v_1 + v_s \|y\|_2^2 w_1)$ in
$g_{\mathrm{att}}(Z) = g_{\mathrm{gd}}(Z; \tilde{W}) + \epsilon$. -/
def attResidual (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ ((((Wq * Wkᵀ).submatrix Fin.castSucc Fin.castSucc * Xᵀ * X).mulVec
    (fun k ↦ (Wv.mulVec v) k.castSucc)) +
    ((Wv.mulVec v (Fin.last d)) * (y ⬝ᵥ y)) • (fun k ↦ (Wq * Wkᵀ) k.castSucc (Fin.last d)))

theorem attResidual_def (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    attResidual Wk Wq Wv v X y x =
      x ⬝ᵥ ((((Wq * Wkᵀ).submatrix Fin.castSucc Fin.castSucc * Xᵀ * X).mulVec
        (fun k ↦ (Wv.mulVec v) k.castSucc)) +
        ((Wv.mulVec v (Fin.last d)) * (y ⬝ᵥ y)) •
          (fun k ↦ (Wq * Wkᵀ) k.castSucc (Fin.last d))) := by rfl

private lemma maskedPromptMatrix_mulVec (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (u : Fin (d + 1) → ℝ) :
    (maskedPromptMatrix X y).mulVec u =
      Fin.snoc (X.mulVec (fun l : Fin d ↦ u l.castSucc) + u (Fin.last d) • y) 0 := by
  ext r; refine Fin.lastCases (by simp [Matrix.mulVec, dotProduct]) (fun i ↦ ?_) r
  simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fin.sum_univ_castSucc, maskedPromptMatrix_castSucc_castSucc,
    maskedPromptMatrix_castSucc_last]; ring

private lemma vecMul_queryToken (x : Fin d → ℝ) (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (fun l : Fin d ↦ Matrix.vecMul (queryToken x) M l.castSucc) =
      Matrix.vecMul x (M.submatrix Fin.castSucc Fin.castSucc) ∧
    Matrix.vecMul (queryToken x) M (Fin.last d) =
      x ⬝ᵥ fun k : Fin d ↦ M k.castSucc (Fin.last d) :=
  ⟨by ext l; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc],
    by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc]⟩

/-- Pointwise algebraic decomposition of single-layer linear attention into 1-step PGD plus
`attResidual`: $g_{\mathrm{att}}(Z) = x^\top \tilde{W} X^\top y + \epsilon$. -/
theorem attPred_eq_pgdPred_add_attResidual
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    attPred Wk Wq Wv v X y x =
      pgdPred (attEffectiveWeight Wk Wq Wv v) X y x + attResidual Wk Wq Wv v X y x := by
  let M := Wq * Wkᵀ; let u := Wv.mulVec v; let W_bar := M.submatrix Fin.castSucc Fin.castSucc
  let w₁ : Fin d → ℝ := fun k ↦ M k.castSucc (Fin.last d)
  let v₁ : Fin d → ℝ := fun k ↦ u k.castSucc; let v_s : ℝ := u (Fin.last d)
  let Z₀ := maskedPromptMatrix X y
  have h1 : attPred Wk Wq Wv v X y x =
      (Z₀.mulVec (Matrix.vecMul (queryToken x) M)) ⬝ᵥ (Z₀.mulVec u) := by
    change (Matrix.vecMul (queryToken x) (M * Z₀ᵀ * Z₀ * Wv)) ⬝ᵥ v = _
    rw [← Matrix.vecMul_vecMul (queryToken x) (M * Z₀ᵀ * Z₀) Wv,
      ← Matrix.vecMul_vecMul (queryToken x) (M * Z₀ᵀ) Z₀,
      ← Matrix.vecMul_vecMul (queryToken x) M Z₀ᵀ,
      Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
  rw [h1, maskedPromptMatrix_mulVec, maskedPromptMatrix_mulVec,
    (vecMul_queryToken x M).1, (vecMul_queryToken x M).2]
  change (Fin.snoc (X.mulVec (Matrix.vecMul x W_bar) + (x ⬝ᵥ w₁) • y) 0) ⬝ᵥ
      (Fin.snoc (X.mulVec v₁ + v_s • y) 0) = _
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
  change (X.mulVec (Matrix.vecMul x W_bar) + (x ⬝ᵥ w₁) • y) ⬝ᵥ (X.mulVec v₁ + v_s • y) = _
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  have h_t1 : X.mulVec (Matrix.vecMul x W_bar) ⬝ᵥ X.mulVec v₁ =
      x ⬝ᵥ (W_bar * Xᵀ * X).mulVec v₁ := by
    rw [← Matrix.vecMul_transpose X (Matrix.vecMul x W_bar), Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.dotProduct_mulVec]
  have h_t2 : X.mulVec (Matrix.vecMul x W_bar) ⬝ᵥ (v_s • y) =
      x ⬝ᵥ ((v_s • W_bar) * Xᵀ).mulVec y := by
    rw [dotProduct_smul, ← Matrix.vecMul_transpose X (Matrix.vecMul x W_bar),
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.smul_mul, Matrix.vecMul_smul,
      smul_dotProduct]
  have h_t3 : ((x ⬝ᵥ w₁) • y) ⬝ᵥ X.mulVec v₁ =
      x ⬝ᵥ ((Matrix.vecMulVec w₁ v₁) * Xᵀ).mulVec y := by
    rw [smul_dotProduct, smul_eq_mul]
    have hvv : ((Matrix.vecMulVec w₁ v₁) * Xᵀ).mulVec y = (y ⬝ᵥ X.mulVec v₁) • w₁ := by
      ext k; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hvv, dotProduct_smul, smul_eq_mul, mul_comm]
  have h_t4 : ((x ⬝ᵥ w₁) • y) ⬝ᵥ (v_s • y) = x ⬝ᵥ ((v_s * (y ⬝ᵥ y)) • w₁) := by
    rw [smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have h_pgd : pgdPred (attEffectiveWeight Wk Wq Wv v) X y x =
      x ⬝ᵥ ((v_s • W_bar) * Xᵀ).mulVec y + x ⬝ᵥ ((Matrix.vecMulVec w₁ v₁) * Xᵀ).mulVec y := by
    change x ⬝ᵥ ((v_s • W_bar + Matrix.vecMulVec w₁ v₁) * Xᵀ).mulVec y = _
    rw [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
  have h_res : attResidual Wk Wq Wv v X y x =
      x ⬝ᵥ (W_bar * Xᵀ * X).mulVec v₁ + x ⬝ᵥ ((v_s * (y ⬝ᵥ y)) • w₁) := by
    change x ⬝ᵥ ((W_bar * Xᵀ * X).mulVec v₁ + (v_s * (y ⬝ᵥ y)) • w₁) = _; rw [dotProduct_add]
  rw [h_t1, h_t2, h_t3, h_t4, h_pgd, h_res]; ring

/-- Canonical key matrix $W_K = I_{d+1}$ embedding 1-step PGD into 1-layer linear attention. -/
@[expose] def attWkOfPgd : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := 1

/-- Canonical value matrix $W_V = I_{d+1}$ embedding 1-step PGD into 1-layer linear attention. -/
@[expose] def attWvOfPgd : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := 1

/-- Canonical query matrix $W_Q = \mathrm{diag}(W, 0)$ embedding $W$ into 1-layer linear attention.
-/
@[expose] def attWqOfPgd (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun k : Fin d ↦ Fin.snoc (W k) 0) 0)

/-- Canonical head $v = [0, \dots, 0, 1]^\top$ embedding 1-step PGD into 1-layer linear attention.
-/
@[expose] def attHeadOfPgd : Fin (d + 1) → ℝ := Fin.snoc 0 1

@[simp, grind =] theorem attEffectiveWeight_ofPgd (W : Matrix (Fin d) (Fin d) ℝ) :
    attEffectiveWeight (attWkOfPgd (d := d)) (attWqOfPgd W) (attWvOfPgd (d := d))
      (attHeadOfPgd (d := d)) = W := by
  ext k l
  simp [attEffectiveWeight, attWkOfPgd, attWvOfPgd, attWqOfPgd, attHeadOfPgd, Matrix.vecMulVec]

@[simp, grind =] theorem attResidual_ofPgd (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    attResidual (attWkOfPgd (d := d)) (attWqOfPgd W) (attWvOfPgd (d := d))
      (attHeadOfPgd (d := d)) X y x = 0 := by
  have hv₁ : (fun k : Fin d ↦
      ((attWvOfPgd (d := d)).mulVec (attHeadOfPgd (d := d))) k.castSucc) = 0 := by
    ext k; simp [attWvOfPgd, attHeadOfPgd]
  have hw₁ : (fun k : Fin d ↦
      (attWqOfPgd W * (attWkOfPgd (d := d))ᵀ) k.castSucc (Fin.last d)) = 0 := by
    ext k; simp [attWkOfPgd, attWqOfPgd]
  rw [attResidual_def, hv₁, hw₁, Matrix.mulVec_zero, smul_zero, add_zero, dotProduct_zero]

/-- Any 1-step PGD predictor $g_{\mathrm{gd}}(Z; W)$ is realized identically by 1-layer linear
attention via `(attWkOfPgd, attWqOfPgd W, attWvOfPgd, attHeadOfPgd)`. -/
@[simp, grind =] theorem attPred_ofPgd (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    attPred (attWkOfPgd (d := d)) (attWqOfPgd W) (attWvOfPgd (d := d))
      (attHeadOfPgd (d := d)) X y x = pgdPred W X y x := by
  rw [attPred_eq_pgdPred_add_attResidual, attEffectiveWeight_ofPgd, attResidual_ofPgd, add_zero]

/-- Reversed filter weights $\tilde{f} = [f_n, \dots, f_1]^\top \in \mathbb{R}^n$ acting as
effective sample weights $\omega$ in the H3 SSM query prediction. -/
def ssmEffectiveOmega (f : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i ↦ f ⟨n - i.1, by omega⟩

@[simp, grind =] theorem ssmEffectiveOmega_apply (f : Fin (n + 1) → ℝ) (i : Fin n) :
    ssmEffectiveOmega f i = f ⟨n - i.1, by omega⟩ := by rfl

/-- Per-channel rank-2 matrix $W'_j = \bar{w}_{qj} (w_{vj} \bar{w}_{kj}^\top +
w_{kj} \bar{w}_{vj}^\top) \in \mathbb{R}^{d \times d}$ for channel $j$ of the H3 SSM layer. -/
def ssmChannelMatrix (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (j : Fin (d + 1)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k l ↦
    Wq k.castSucc j * (Wv (Fin.last d) j * Wk l.castSucc j + Wk (Fin.last d) j * Wv l.castSucc j)

@[simp, grind =] theorem ssmChannelMatrix_apply (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (j : Fin (d + 1)) (k l : Fin d) :
    ssmChannelMatrix Wk Wq Wv j k l = Wq k.castSucc j *
      (Wv (Fin.last d) j * Wk l.castSucc j + Wk (Fin.last d) j * Wv l.castSucc j) := by rfl

/-- Effective $d \times d$ WPGD preconditioner $\tilde{W} = \sum_{j=1}^{d+1} v_j W'_j$ extracted
from $(W_K, W_Q, W_V, v)$. -/
def ssmEffectiveWeight (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : Fin (d + 1), v j • ssmChannelMatrix Wk Wq Wv j

theorem ssmEffectiveWeight_def (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) :
    ssmEffectiveWeight Wk Wq Wv v = ∑ j : Fin (d + 1), v j • ssmChannelMatrix Wk Wq Wv j := by rfl

@[simp, grind =] theorem ssmEffectiveWeight_apply (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (k l : Fin d) :
    ssmEffectiveWeight Wk Wq Wv v k l = ∑ j : Fin (d + 1), v j * (Wq k.castSucc j *
      (Wv (Fin.last d) j * Wk l.castSucc j + Wk (Fin.last d) j * Wv l.castSucc j)) := by
  simp [ssmEffectiveWeight, Matrix.sum_apply]

/-- Effective vector $\tilde{w} = \sum_{j=1}^{d+1} v_j w_{kj} w_{vj} \bar{w}_{qj} \in \mathbb{R}^d$
multiplying $x (y^\top \tilde{y})$ in the H3 SSM residual. -/
def ssmQuadWeight (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun k ↦ ∑ j : Fin (d + 1), v j * (Wk (Fin.last d) j * Wv (Fin.last d) j * Wq k.castSucc j)

@[simp, grind =] theorem ssmQuadWeight_apply (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (k : Fin d) :
    ssmQuadWeight Wk Wq Wv v k =
      ∑ j : Fin (d + 1), v j * (Wk (Fin.last d) j * Wv (Fin.last d) j * Wq k.castSucc j) := by rfl

/-- Cubic-feature residual $\epsilon_1 = \tilde{\delta}(x, X, X)$ in the H3 SSM query prediction.
-/
def ssmCubicResidual (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (f : Fin (n + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, ssmEffectiveOmega f i * ∑ j : Fin (d + 1), v j *
    ((∑ k : Fin d, Wq k.castSucc j * x k) *
      (∑ l : Fin d, Wk l.castSucc j * X i l) * (∑ l' : Fin d, Wv l'.castSucc j * X i l'))

theorem ssmCubicResidual_def (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (f : Fin (n + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    ssmCubicResidual Wk Wq Wv v f X x =
      ∑ i : Fin n, ssmEffectiveOmega f i * ∑ j : Fin (d + 1), v j *
        ((∑ k : Fin d, Wq k.castSucc j * x k) *
          (∑ l : Fin d, Wk l.castSucc j * X i l) *
          (∑ l' : Fin d, Wv l'.castSucc j * X i l')) := by rfl

/-- Quadratic-label residual $\epsilon_2 = \tilde{w}^\top x (y^\top \tilde{y})$ in the H3 SSM query
prediction. -/
def ssmQuadResidual (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (f : Fin (n + 1) → ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  (ssmQuadWeight Wk Wq Wv v ⬝ᵥ x) * ∑ i : Fin n, ssmEffectiveOmega f i * (y i) ^ 2

theorem ssmQuadResidual_def (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (f : Fin (n + 1) → ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    ssmQuadResidual Wk Wq Wv v f y x =
      (ssmQuadWeight Wk Wq Wv v ⬝ᵥ x) * ∑ i : Fin n, ssmEffectiveOmega f i * (y i) ^ 2 := by rfl

/-- Total residual $\epsilon_1 + \epsilon_2 = \tilde{\delta}(x, X, X) +
\tilde{w}^\top x (y^\top \tilde{y})$ in $g_{\mathrm{ssm}}(Z) =
g_{\mathrm{wpgd}}(Z; \tilde{W}, \tilde{f}) + \epsilon_1 + \epsilon_2$. -/
def ssmResidual (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (f : Fin (n + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  ssmCubicResidual Wk Wq Wv v f X x + ssmQuadResidual Wk Wq Wv v f y x

theorem ssmResidual_def (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (f : Fin (n + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (x : Fin d → ℝ) :
    ssmResidual Wk Wq Wv v f X y x =
      ssmCubicResidual Wk Wq Wv v f X x + ssmQuadResidual Wk Wq Wv v f y x := by rfl

/-- Pointwise algebraic decomposition of single-layer H3 SSM into 1-step WPGD plus `ssmResidual`:
$g_{\mathrm{ssm}}(Z) = x^\top \tilde{W} X^\top (\tilde{f} \odot y) + \epsilon_1 + \epsilon_2$. -/
theorem ssmPred_eq_wpgdPred_add_ssmResidual
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (f : Fin (n + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    ssmPred Wk Wq Wv v f X y x =
      wpgdPred (ssmEffectiveWeight Wk Wq Wv v) (ssmEffectiveOmega f) X y x +
        ssmResidual Wk Wq Wv v f X y x := by
  let Z₀ := maskedPromptMatrix X y
  let q : Fin (d + 1) → ℝ := fun j ↦ ∑ k : Fin d, Wq k.castSucc j * x k
  let kx : Fin n → Fin (d + 1) → ℝ := fun i j ↦ ∑ l : Fin d, Wk l.castSucc j * X i l
  let vx : Fin n → Fin (d + 1) → ℝ := fun i j ↦ ∑ l' : Fin d, Wv l'.castSucc j * X i l'
  have hconv : ∀ j : Fin (d + 1),
      matrixCausalConv (Matrix.of fun r l ↦ (Z₀ * Wk) r l * (Z₀ * Wv) r l) f (Fin.last n) j =
        ∑ i : Fin n, ssmEffectiveOmega f i *
          ((kx i j + Wk (Fin.last d) j * y i) * (vx i j + Wv (Fin.last d) j * y i)) := by
    intro j; rw [matrixCausalConv_apply, causalConv_last_of_last_eq_zero]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      have hM : ∀ W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, (Z₀ * W) i.castSucc j =
          (∑ l : Fin d, W l.castSucc j * X i l) + W (Fin.last d) j * y i := fun W ↦ by
        simp only [Z₀, Matrix.mul_apply, Fin.sum_univ_castSucc,
          maskedPromptMatrix_castSucc_castSucc, maskedPromptMatrix_castSucc_last]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) (by ring)
      simp [hM Wk, hM Wv, kx, vx]
    · simp [Z₀, Matrix.mul_apply]
  have hQ : ∀ j : Fin (d + 1), Matrix.vecMul (queryToken x) Wq j = q j := fun j ↦ by
    simp only [q, Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, queryToken_castSucc,
      queryToken_last, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hssm : ssmPred Wk Wq Wv v f X y x =
      ∑ i : Fin n, ∑ j : Fin (d + 1), ssmEffectiveOmega f i * v j *
        (q j * (kx i j + Wk (Fin.last d) j * y i) * (vx i j + Wv (Fin.last d) j * y i)) := by
    rw [ssmPred_def, dotProduct]
    trans ∑ j : Fin (d + 1), ∑ i : Fin n, ssmEffectiveOmega f i * v j *
        (q j * (kx i j + Wk (Fin.last d) j * y i) * (vx i j + Wv (Fin.last d) j * y i))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hQ j, hconv j, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_comm
  have hwpgd : wpgdPred (ssmEffectiveWeight Wk Wq Wv v) (ssmEffectiveOmega f) X y x =
      ∑ i : Fin n, ∑ j : Fin (d + 1), ssmEffectiveOmega f i * v j *
        (q j * (Wv (Fin.last d) j * kx i j + Wk (Fin.last d) j * vx i j) * y i) := by
    rw [wpgdPred_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hkl : (∑ k : Fin d, ∑ l : Fin d, x k * ssmEffectiveWeight Wk Wq Wv v k l * X i l) =
        ∑ j : Fin (d + 1), v j *
          (q j * (Wv (Fin.last d) j * kx i j + Wk (Fin.last d) j * vx i j)) := by
      have h_chan : ∀ j : Fin (d + 1),
          v j * (q j * (Wv (Fin.last d) j * kx i j + Wk (Fin.last d) j * vx i j)) =
          ∑ k : Fin d, ∑ l : Fin d, x k * (v j * (Wq k.castSucc j *
            (Wv (Fin.last d) j * Wk l.castSucc j + Wk (Fin.last d) j * Wv l.castSucc j))) *
            X i l := fun j ↦ by
        dsimp [q, kx, vx]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      symm; simp_rw [h_chan]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ssmEffectiveWeight_apply, Finset.mul_sum, Finset.sum_mul]
    rw [hkl, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcubic : ssmCubicResidual Wk Wq Wv v f X x =
      ∑ i : Fin n, ∑ j : Fin (d + 1), ssmEffectiveOmega f i * v j * (q j * kx i j * vx i j) := by
    unfold ssmCubicResidual; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad : ssmQuadResidual Wk Wq Wv v f y x =
      ∑ i : Fin n, ∑ j : Fin (d + 1), ssmEffectiveOmega f i * v j *
        (q j * (Wk (Fin.last d) j * Wv (Fin.last d) j * (y i) ^ 2)) := by
    unfold ssmQuadResidual; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdot : ssmQuadWeight Wk Wq Wv v ⬝ᵥ x =
        ∑ j : Fin (d + 1), v j * (Wk (Fin.last d) j * Wv (Fin.last d) j * q j) := by
      simp only [q, dotProduct, ssmQuadWeight_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdot, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hssm, ssmResidual_def, hwpgd, hcubic, hquad, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Canonical query weight matrix $W_Q = I_{d+1}$ embedding 1-step WPGD into 1-layer H3 SSM. -/
@[expose] def ssmWqOfWpgd : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := 1

/-- Canonical key weight matrix $W_K = \mathrm{diag}(W^\top, 0)$ embedding $W$ into 1-layer H3 SSM.
-/
@[expose] def ssmWkOfWpgd (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun k : Fin d ↦ Fin.snoc (Wᵀ k) 0) 0)

/-- Canonical value matrix $W_V = \begin{bmatrix} 0 & 0 \\ \mathbf{1}_d^\top & 0 \end{bmatrix}$
embedding 1-step WPGD into 1-layer H3 SSM. -/
@[expose] def ssmWvOfWpgd : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun _ : Fin d ↦ (0 : Fin (d + 1) → ℝ))
    (Fin.snoc (fun _ : Fin d ↦ (1 : ℝ)) 0))

/-- Canonical head $v = [\mathbf{1}_d^\top, 0]^\top$ embedding 1-step WPGD into 1-layer H3 SSM. -/
@[expose] def ssmHeadOfWpgd : Fin (d + 1) → ℝ := Fin.snoc (fun _ : Fin d ↦ (1 : ℝ)) 0

/-- Canonical causal filter $f = [0, \omega_n, \dots, \omega_1]^\top$ embedding sample weights
$\omega \in \mathbb{R}^n$ into 1-layer H3 SSM. -/
@[expose] def ssmFilterOfWpgd (ω : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun r ↦ if _ : 0 < r.1 then ω ⟨n - r.1, by omega⟩ else 0

@[simp, grind =] theorem ssmEffectiveOmega_ofWpgd (ω : Fin n → ℝ) :
    ssmEffectiveOmega (ssmFilterOfWpgd ω) = ω := by
  ext i; have hpos : 0 < n - i.1 := Nat.sub_pos_of_lt i.2
  have hsub : (⟨n - (n - i.1), by omega⟩ : Fin n) = i := by ext; dsimp; omega
  simp [ssmEffectiveOmega, ssmFilterOfWpgd, hpos, hsub]

@[simp, grind =] theorem ssmEffectiveOmega_ones :
    ssmEffectiveOmega (fun _ : Fin (n + 1) ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ) := by rfl

@[simp, grind =] theorem ssmEffectiveWeight_ofWpgd (W : Matrix (Fin d) (Fin d) ℝ) :
    ssmEffectiveWeight (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d)) (ssmWvOfWpgd (d := d))
      (ssmHeadOfWpgd (d := d)) = W := by
  ext k l; rw [ssmEffectiveWeight_apply, Fin.sum_univ_castSucc]
  have hlast : ssmHeadOfWpgd (d := d) (Fin.last d) = 0 := by simp [ssmHeadOfWpgd]
  rw [hlast, zero_mul, add_zero]
  simp [ssmHeadOfWpgd, ssmWqOfWpgd, ssmWvOfWpgd, ssmWkOfWpgd, Matrix.one_apply]

@[simp, grind =] theorem ssmResidual_ofWpgd_filter (W : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin (n + 1) → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    ssmResidual (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d)) (ssmWvOfWpgd (d := d))
      (ssmHeadOfWpgd (d := d)) f X y x = 0 := by
  rw [ssmResidual_def]
  have h1 : ssmCubicResidual (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d)) (ssmWvOfWpgd (d := d))
      (ssmHeadOfWpgd (d := d)) f X x = 0 := by
    unfold ssmCubicResidual; refine Finset.sum_eq_zero fun i _ ↦ ?_
    suffices ∑ j : Fin (d + 1), ssmHeadOfWpgd (d := d) j *
        ((∑ k : Fin d, (ssmWqOfWpgd (d := d)) k.castSucc j * x k) *
          (∑ l : Fin d, (ssmWkOfWpgd W) l.castSucc j * X i l) *
          (∑ l' : Fin d, (ssmWvOfWpgd (d := d)) l'.castSucc j * X i l')) = 0 by rw [this, mul_zero]
    rw [Fin.sum_univ_castSucc]; simp [ssmHeadOfWpgd, ssmWvOfWpgd]
  have h2 : ssmQuadResidual (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d)) (ssmWvOfWpgd (d := d))
      (ssmHeadOfWpgd (d := d)) f y x = 0 := by
    unfold ssmQuadResidual
    have hq : ssmQuadWeight (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d)) (ssmWvOfWpgd (d := d))
        (ssmHeadOfWpgd (d := d)) = 0 := by
      ext k; rw [ssmQuadWeight_apply, Fin.sum_univ_castSucc]; simp [ssmHeadOfWpgd, ssmWkOfWpgd]
    rw [hq, zero_dotProduct, zero_mul]
  rw [h1, h2, add_zero]

/-- The SSM residual vanishes identically on the canonical WPGD embedding parameters. -/
@[grind =] theorem ssmResidual_ofWpgd (W : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    ssmResidual (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d)) (ssmWvOfWpgd (d := d))
      (ssmHeadOfWpgd (d := d)) (ssmFilterOfWpgd ω) X y x = 0 :=
  ssmResidual_ofWpgd_filter W (ssmFilterOfWpgd ω) X y x

/-- Any 1-step WPGD predictor $g_{\mathrm{wpgd}}(Z; W, \omega)$ is realized identically by 1-layer
H3 SSM via `(ssmWkOfWpgd W, ssmWqOfWpgd, ssmWvOfWpgd, ssmHeadOfWpgd, ssmFilterOfWpgd ω)`. -/
@[simp, grind =] theorem ssmPred_ofWpgd (W : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    ssmPred (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d)) (ssmWvOfWpgd (d := d))
      (ssmHeadOfWpgd (d := d)) (ssmFilterOfWpgd ω) X y x = wpgdPred W ω X y x := by
  rw [ssmPred_eq_wpgdPred_add_ssmResidual, ssmEffectiveWeight_ofWpgd, ssmEffectiveOmega_ofWpgd,
    ssmResidual_ofWpgd, add_zero]

/-- Using the all-ones filter $f = \mathbf{1}_{n+1}$, the 1-layer H3 SSM embedding realizes the
1-step PGD predictor $g_{\mathrm{gd}}(Z; W)$ identically. -/
@[simp, grind =] theorem ssmPred_ofPgd_allOnesFilter (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    ssmPred (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d)) (ssmWvOfWpgd (d := d))
      (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) X y x = pgdPred W X y x := by
  rw [ssmPred_eq_wpgdPred_add_ssmResidual, ssmEffectiveWeight_ofWpgd, ssmEffectiveOmega_ones,
    ssmResidual_ofWpgd_filter, add_zero, wpgdPred_ones]

end Papers.arxiv_2407_10005
