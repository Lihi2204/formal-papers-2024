module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiliang Wu, Deren Han, Cuixia Li, "A class
   of maximum-based iteration methods for the generalized absolute value equation",
   arXiv:2404.11822, https://arxiv.org/abs/2404.11822v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

/-!
# Maximum-Based Iteration Methods for the Generalized Absolute Value Equation: Core Definitions

Core definitions, iteration operators, fixed-point characterizations, $H$-matrix inverse bounds,
the maximum identity $|x| = 2\max\{0, x\} - x$, and sign-definite linear system reductions for the
generalized absolute value equation (GAVE) $Ax - B|x| = b$.

## Main declarations

* `Papers.arxiv_2404_11822.gaveLHS`, `Papers.arxiv_2404_11822.IsGAVESolution`: left-hand side
  $Ax - B|x|$ and solution predicate $Ax - B|x| = b$ for the GAVE.
* `Papers.arxiv_2404_11822.method1Step`, `Papers.arxiv_2404_11822.method1Seq`,
  `Papers.arxiv_2404_11822.method1Step_fixed_iff_isGAVESolution`: Modified Newton (MN) iteration.
* `Papers.arxiv_2404_11822.method2Step`, `Papers.arxiv_2404_11822.method2Seq`,
  `Papers.arxiv_2404_11822.method2Step_eq_method1Step`,
  `Papers.arxiv_2404_11822.method2Step_fixed_iff_isGAVESolution`: Newton-based matrix splitting
  (NMS) iteration and its reduction to the Modified Newton iteration when $M = A$ and $N = 0$.
* `Papers.arxiv_2404_11822.lemma_2_1`: for any real $H$-matrix $A = D - B$ with diagonal part
  $D = A.\mathrm{diagPart}$, both $A$ and $|D|$ are nonsingular and $|A^{-1}| \leq \langle A
  \rangle^{-1}$ entrywise.
* `Papers.arxiv_2404_11822.vecPosPart`,
  `Papers.arxiv_2404_11822.abs_eq_two_smul_vecPosPart_sub`,
  `Papers.arxiv_2404_11822.abs_vecPosPart_sub_vecPosPart_le`,
  `Papers.arxiv_2404_11822.isGAVESolution_iff_max_eq`: componentwise positive part
  $\max\{0, x\}$, the identity $|x| = 2\max\{0, x\} - x$, its nonexpansiveness, and the equivalent
  reformulation $(A + B + \Omega)x = \Omega x + 2B\max\{0, x\} + b$.
* `Papers.arxiv_2404_11822.method3Step`, `Papers.arxiv_2404_11822.method3Seq`,
  `Papers.arxiv_2404_11822.method3Step_fixed_iff_isGAVESolution`,
  `Papers.arxiv_2404_11822.Method3Convergent`: the maximum-based iteration method and its global
  convergence predicate.
* `Papers.arxiv_2404_11822.isGAVESolution_iff_add_mulVec_eq_of_nonpos`,
  `Papers.arxiv_2404_11822.isGAVESolution_iff_sub_mulVec_eq_of_nonneg`,
  `Papers.arxiv_2404_11822.isGAVESolution_iff_sub_mulVec_eq_of_pos`: reductions of the GAVE to
  the linear systems $(A + B)x = b$ when $x \leq 0$ and $(A - B)x = b$ when $x \geq 0$ (in
  particular when $x > 0$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11822v1`):
* Section 1, Equation `\label{eq:11}` (`main.tex:58-61`): `gaveLHS`, `IsGAVESolution`.
* Section 1, Method 1, Equation `\label{eq:12}` (`main.tex:88-96`): `method1Step`, `method1Seq`,
  `method1Step_fixed_iff_isGAVESolution`.
* Section 1, Method 2, Equation `\label{eq:13}` (`main.tex:103-117`): `method2Step`, `method2Seq`,
  `method2Step_eq_method1Step`, `method2Step_fixed_iff_isGAVESolution`.
* Section 2, Lemma 2.1 (`main.tex:164-168`): `lemma_2_1`.
* Section 2, Equation `\label{eq:21}` (`main.tex:172-178`): `vecPosPart`,
  `abs_eq_two_smul_vecPosPart_sub`, `isGAVESolution_iff_max_eq`.
* Section 2, Method 3, Equation `\label{eq:22}` (`main.tex:182-191`): `method3Step`, `method3Seq`,
  `method3Step_fixed_iff_isGAVESolution`, `Method3Convergent`.
* Section 2, sign-definite linear system reduction (`main.tex:200-218`):
  `eq_21_iff_add_mulVec_eq_of_nonpos`, `isGAVESolution_iff_add_mulVec_eq_of_nonpos`,
  `eq_21_iff_sub_mulVec_eq_of_nonneg`, `isGAVESolution_iff_sub_mulVec_eq_of_nonneg`,
  `isGAVESolution_iff_sub_mulVec_eq_of_pos`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Topology
open Filter Matrix

namespace Papers.arxiv_2404_11822

/-! ### 1. The Generalized Absolute Value Equation (GAVE) -/

section GAVE

variable {n : Type*} [Fintype n]

/-- Left-hand side $Ax - B|x|$ of the generalized absolute value equation. -/
def gaveLHS (A B : Matrix n n ℝ) (x : n → ℝ) : n → ℝ :=
  A *ᵥ x - B *ᵥ |x|

theorem gaveLHS_def (A B : Matrix n n ℝ) (x : n → ℝ) :
    gaveLHS A B x = A *ᵥ x - B *ᵥ |x| := by rfl

@[simp, grind =]
theorem gaveLHS_apply (A B : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    gaveLHS A B x i = (A *ᵥ x) i - (B *ᵥ |x|) i := by rfl

@[simp]
theorem gaveLHS_zero (A B : Matrix n n ℝ) : gaveLHS A B 0 = 0 := by
  simp [gaveLHS_def]

/-- A vector $x \in \mathbb{R}^n$ is a solution of the generalized absolute value equation
$Ax - B|x| = b$. -/
def IsGAVESolution (A B : Matrix n n ℝ) (b x : n → ℝ) : Prop :=
  A *ᵥ x - B *ᵥ |x| = b

theorem isGAVESolution_def (A B : Matrix n n ℝ) (b x : n → ℝ) :
    IsGAVESolution A B b x ↔ A *ᵥ x - B *ᵥ |x| = b := by rfl

@[simp, grind =]
theorem isGAVESolution_iff {A B : Matrix n n ℝ} {b x : n → ℝ} :
    IsGAVESolution A B b x ↔ A *ᵥ x - B *ᵥ |x| = b := by rfl

theorem isGAVESolution_iff_gaveLHS_eq {A B : Matrix n n ℝ} {b x : n → ℝ} :
    IsGAVESolution A B b x ↔ gaveLHS A B x = b := by rfl

end GAVE

/-! ### 2. Modified Newton Method and Newton-Based Matrix Splitting Method -/

section Method1And2

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One iteration step of the Modified Newton (MN) method:
$x^{k+1} = (A + \Omega)^{-1}(\Omega x^k + B|x^k| + b)$. -/
noncomputable def method1Step (A B Ω : Matrix n n ℝ) (b x : n → ℝ) : n → ℝ :=
  (A + Ω)⁻¹ *ᵥ (Ω *ᵥ x + B *ᵥ |x| + b)

theorem method1Step_def (A B Ω : Matrix n n ℝ) (b x : n → ℝ) :
    method1Step A B Ω b x = (A + Ω)⁻¹ *ᵥ (Ω *ᵥ x + B *ᵥ |x| + b) := by rfl

/-- The iteration sequence $\{x^k\}_{k=0}^\infty$ generated by the Modified Newton method from an
initial guess $x^0$. -/
noncomputable def method1Seq (A B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => method1Step A B Ω b (method1Seq A B Ω b x₀ k)

@[simp, grind =]
theorem method1Seq_zero (A B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) :
    method1Seq A B Ω b x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem method1Seq_succ (A B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    method1Seq A B Ω b x₀ (k + 1) = method1Step A B Ω b (method1Seq A B Ω b x₀ k) := by rfl

theorem method1Seq_eq_iterate (A B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    method1Seq A B Ω b x₀ k = (method1Step A B Ω b)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [method1Seq_succ, Function.iterate_succ_apply', ih]

/-- When $A + \Omega$ is invertible, fixed points of `method1Step` coincide with solutions of the
GAVE $Ax - B|x| = b$. -/
theorem method1Step_fixed_iff_isGAVESolution {A B Ω : Matrix n n ℝ} (hAΩ : IsUnit (A + Ω))
    (b x : n → ℝ) : method1Step A B Ω b x = x ↔ IsGAVESolution A B b x := by
  have hdet : IsUnit (A + Ω).det := (A + Ω).isUnit_iff_isUnit_det.mp hAΩ
  rw [method1Step_def, isGAVESolution_iff]
  constructor
  · intro h
    have hmul := congrArg ((A + Ω) *ᵥ ·) h
    rw [mulVec_mulVec, mul_nonsing_inv (A + Ω) hdet, one_mulVec, add_mulVec] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  · intro h
    have hEq : Ω *ᵥ x + B *ᵥ |x| + b = (A + Ω) *ᵥ x := by
      ext i
      have hi := congrFun h i
      simp only [add_mulVec, Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    rw [hEq, mulVec_mulVec, nonsing_inv_mul (A + Ω) hdet, one_mulVec]

/-- One iteration step of the Newton-based matrix splitting (NMS) method associated with a matrix
splitting $A = M - N$: $x^{k+1} = (M + \Omega)^{-1}((N + \Omega)x^k + B|x^k| + b)$. -/
noncomputable def method2Step (M N B Ω : Matrix n n ℝ) (b x : n → ℝ) : n → ℝ :=
  (M + Ω)⁻¹ *ᵥ ((N + Ω) *ᵥ x + B *ᵥ |x| + b)

theorem method2Step_def (M N B Ω : Matrix n n ℝ) (b x : n → ℝ) :
    method2Step M N B Ω b x = (M + Ω)⁻¹ *ᵥ ((N + Ω) *ᵥ x + B *ᵥ |x| + b) := by rfl

/-- The iteration sequence $\{x^k\}_{k=0}^\infty$ generated by the Newton-based matrix splitting
method from an initial guess $x^0$. -/
noncomputable def method2Seq (M N B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => method2Step M N B Ω b (method2Seq M N B Ω b x₀ k)

@[simp, grind =]
theorem method2Seq_zero (M N B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) :
    method2Seq M N B Ω b x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem method2Seq_succ (M N B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    method2Seq M N B Ω b x₀ (k + 1) = method2Step M N B Ω b (method2Seq M N B Ω b x₀ k) := by rfl

theorem method2Seq_eq_iterate (M N B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    method2Seq M N B Ω b x₀ k = (method2Step M N B Ω b)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [method2Seq_succ, Function.iterate_succ_apply', ih]

/-- The Newton-based matrix splitting method covers the Modified Newton method via the trivial
splitting $M = A$ and $N = 0$. -/
@[simp]
theorem method2Step_eq_method1Step (A B Ω : Matrix n n ℝ) (b x : n → ℝ) :
    method2Step A 0 B Ω b x = method1Step A B Ω b x := by
  simp [method2Step_def, method1Step_def]

@[simp]
theorem method2Seq_eq_method1Seq (A B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    method2Seq A 0 B Ω b x₀ k = method1Seq A B Ω b x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [method2Seq_succ, method1Seq_succ, ih, method2Step_eq_method1Step]

/-- When $A = M - N$ and $M + \Omega$ is invertible, fixed points of `method2Step` coincide with
solutions of the GAVE $Ax - B|x| = b$. -/
theorem method2Step_fixed_iff_isGAVESolution {A M N B Ω : Matrix n n ℝ} (hsplit : A = M - N)
    (hMΩ : IsUnit (M + Ω)) (b x : n → ℝ) :
    method2Step M N B Ω b x = x ↔ IsGAVESolution A B b x := by
  have hdet : IsUnit (M + Ω).det := (M + Ω).isUnit_iff_isUnit_det.mp hMΩ
  rw [method2Step_def, isGAVESolution_iff, hsplit]
  constructor
  · intro h
    have hmul := congrArg ((M + Ω) *ᵥ ·) h
    rw [mulVec_mulVec, mul_nonsing_inv (M + Ω) hdet, one_mulVec] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [add_mulVec, sub_mulVec, Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  · intro h
    have hEq : (N + Ω) *ᵥ x + B *ᵥ |x| + b = (M + Ω) *ᵥ x := by
      ext i
      have hi := congrFun h i
      simp only [add_mulVec, sub_mulVec, Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    rw [hEq, mulVec_mulVec, nonsing_inv_mul (M + Ω) hdet, one_mulVec]

end Method1And2

/-! ### 3. Frommer–Mayer $H$-Matrix Inverse Comparison Lemma -/

section Lemma21

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Frommer–Mayer $H$-matrix inverse comparison lemma**: if $A = D - B \in \mathbb{R}^{n\times n}$
is an $H$-matrix and $D = A.\mathrm{diagPart}$ is its diagonal part, then both $A$ and $|D|$ are
nonsingular and $|A^{-1}| \leq \langle A \rangle^{-1}$ entrywise. -/
theorem lemma_2_1 {A D B : Matrix n n ℝ} (hA : A.IsHMatrix) (hD : D = A.diagPart)
    (hsplit : A = D - B) :
    IsUnit A ∧ IsUnit D.entrywiseAbs ∧ B = D - A ∧
      ∀ i j : n, A⁻¹.entrywiseAbs i j ≤ A.comparisonMatrix⁻¹ i j := by
  have hB : B = D - A := by rw [hsplit, sub_sub_cancel]
  have hD_abs : D.entrywiseAbs = diagonal (fun i : n ↦ |A i i|) := by
    rw [hD]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [entrywiseAbs_apply, diagPart_apply_eq, diagonal_apply_eq, Real.norm_eq_abs]
    · rw [entrywiseAbs_apply, diagPart_apply_ne A hij, diagonal_apply_ne _ hij, norm_zero]
  have hD_unit : IsUnit D.entrywiseAbs := by
    rw [hD_abs, isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ abs_ne_zero.mpr (hA.diag_ne_zero i)
  exact ⟨hA.isUnit, hD_unit, hB, hA.entrywiseAbs_inv_le⟩

end Lemma21

/-! ### 4. Maximum Identity, Equivalent Reformulation, and Maximum-Based Iteration -/

section VecPosPart

variable {n : Type*}

/-- The componentwise nonnegative part $\max\{0, x\} \in \mathbb{R}^n$ of a vector
$x \in \mathbb{R}^n$. -/
def vecPosPart (x : n → ℝ) : n → ℝ :=
  fun i ↦ max 0 (x i)

theorem vecPosPart_def (x : n → ℝ) : vecPosPart x = fun i ↦ max 0 (x i) := by rfl

@[simp, grind =]
theorem vecPosPart_apply (x : n → ℝ) (i : n) : vecPosPart x i = max 0 (x i) := by rfl

theorem vecPosPart_eq_sup (x : n → ℝ) : vecPosPart x = 0 ⊔ x := by rfl

@[simp]
theorem vecPosPart_zero : vecPosPart (0 : n → ℝ) = 0 := by
  ext i; simp

theorem vecPosPart_nonneg (x : n → ℝ) (i : n) : 0 ≤ vecPosPart x i :=
  le_max_left 0 (x i)

/-- **Maximum decomposition of the vector absolute value**: $|x| = 2\max\{0, x\} - x$. -/
theorem abs_eq_two_smul_vecPosPart_sub (x : n → ℝ) :
    |x| = (2 : ℝ) • vecPosPart x - x := by
  ext i
  simp only [Pi.abs_apply, Pi.sub_apply, Pi.smul_apply, vecPosPart_apply, smul_eq_mul]
  rcases le_total 0 (x i) with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right hx]; ring
  · rw [abs_of_nonpos hx, max_eq_left hx]; ring

theorem abs_apply_eq_two_mul_vecPosPart_sub (x : n → ℝ) (i : n) :
    |x i| = 2 * vecPosPart x i - x i :=
  congrFun (abs_eq_two_smul_vecPosPart_sub x) i

/-- **Componentwise nonexpansiveness of $\max\{0, \cdot\}$**:
$|\max\{0, x\} - \max\{0, y\}| \leq |x - y|$ entrywise. -/
theorem abs_vecPosPart_sub_vecPosPart_le (x y : n → ℝ) (i : n) :
    |vecPosPart x i - vecPosPart y i| ≤ |x i - y i| := by
  simp only [vecPosPart_apply]
  rcases le_total 0 (x i) with hx | hx <;> rcases le_total 0 (y i) with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _

/-- When $x \leq 0$ entrywise, $\max\{0, x\} = 0$. -/
theorem vecPosPart_eq_zero_of_nonpos {x : n → ℝ} (hx : x ≤ 0) : vecPosPart x = 0 := by
  ext i; exact max_eq_left (hx i)

/-- When $x \geq 0$ entrywise, $\max\{0, x\} = x$. -/
theorem vecPosPart_eq_self_of_nonneg {x : n → ℝ} (hx : 0 ≤ x) : vecPosPart x = x := by
  ext i; exact max_eq_right (hx i)

/-- When $x > 0$ entrywise, $\max\{0, x\} = x$. -/
theorem vecPosPart_eq_self_of_pos {x : n → ℝ} (hx : ∀ i, 0 < x i) : vecPosPart x = x :=
  vecPosPart_eq_self_of_nonneg fun i ↦ (hx i).le

end VecPosPart

section Method3

variable {n : Type*} [Fintype n]

/-- **Equivalent maximum-based reformulation of the GAVE**: using $|x| = 2\max\{0, x\} - x$, the
GAVE $Ax - B|x| = b$ is equivalent to $(A + B + \Omega)x = \Omega x + 2B\max\{0, x\} + b$ for any
matrix $\Omega \in \mathbb{R}^{n\times n}$. -/
theorem isGAVESolution_iff_max_eq (A B Ω : Matrix n n ℝ) (b x : n → ℝ) :
    IsGAVESolution A B b x ↔
      (A + B + Ω) *ᵥ x = Ω *ᵥ x + (2 : ℝ) • (B *ᵥ vecPosPart x) + b := by
  rw [isGAVESolution_iff, abs_eq_two_smul_vecPosPart_sub x, mulVec_sub, mulVec_smul]
  constructor <;> intro h <;> ext i <;>
    have hi := congrFun h i <;>
    simp only [add_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢ <;>
    linarith

variable [DecidableEq n]

/-- One iteration step of the maximum-based iteration method:
$x^{k+1} = (A + B + \Omega)^{-1}(\Omega x^k + 2B\max\{0, x^k\} + b)$. -/
noncomputable def method3Step (A B Ω : Matrix n n ℝ) (b x : n → ℝ) : n → ℝ :=
  (A + B + Ω)⁻¹ *ᵥ (Ω *ᵥ x + (2 : ℝ) • (B *ᵥ vecPosPart x) + b)

theorem method3Step_def (A B Ω : Matrix n n ℝ) (b x : n → ℝ) :
    method3Step A B Ω b x =
      (A + B + Ω)⁻¹ *ᵥ (Ω *ᵥ x + (2 : ℝ) • (B *ᵥ vecPosPart x) + b) := by rfl

theorem continuous_method3Step (A B Ω : Matrix n n ℝ) (b : n → ℝ) :
    Continuous (method3Step A B Ω b) := by
  refine continuous_pi fun i ↦ ?_
  simp only [method3Step_def, vecPosPart_apply, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  fun_prop

/-- The iteration sequence $\{x^k\}_{k=0}^\infty$ generated by the maximum-based iteration method
from an initial guess $x^0 \in \mathbb{R}^n$. -/
noncomputable def method3Seq (A B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => method3Step A B Ω b (method3Seq A B Ω b x₀ k)

@[simp, grind =]
theorem method3Seq_zero (A B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) :
    method3Seq A B Ω b x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem method3Seq_succ (A B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    method3Seq A B Ω b x₀ (k + 1) = method3Step A B Ω b (method3Seq A B Ω b x₀ k) := by rfl

theorem method3Seq_eq_iterate (A B Ω : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    method3Seq A B Ω b x₀ k = (method3Step A B Ω b)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [method3Seq_succ, Function.iterate_succ_apply', ih]

/-- When $A + B + \Omega$ is invertible, fixed points of `method3Step` coincide with solutions of
the GAVE $Ax - B|x| = b$. -/
theorem method3Step_fixed_iff_isGAVESolution {A B Ω : Matrix n n ℝ} (hABΩ : IsUnit (A + B + Ω))
    (b x : n → ℝ) : method3Step A B Ω b x = x ↔ IsGAVESolution A B b x := by
  have hdet : IsUnit (A + B + Ω).det := (A + B + Ω).isUnit_iff_isUnit_det.mp hABΩ
  rw [method3Step_def, isGAVESolution_iff_max_eq A B Ω b x]
  constructor
  · intro h
    have hmul := congrArg ((A + B + Ω) *ᵥ ·) h
    rw [mulVec_mulVec, mul_nonsing_inv (A + B + Ω) hdet, one_mulVec] at hmul
    exact hmul.symm
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul (A + B + Ω) hdet, one_mulVec]

theorem method3Step_eq_self_of_isGAVESolution {A B Ω : Matrix n n ℝ} (hABΩ : IsUnit (A + B + Ω))
    {b x : n → ℝ} (hx : IsGAVESolution A B b x) : method3Step A B Ω b x = x :=
  (method3Step_fixed_iff_isGAVESolution hABΩ b x).mpr hx

/-- **Global convergence of the maximum-based iteration method**: the GAVE $Ax - B|x| = b$ admits
a unique solution $x^* \in \mathbb{R}^n$, and for every initial guess $x^0 \in \mathbb{R}^n$, the
iteration sequence $x^k$ converges to $x^*$ as $k \to \infty$. -/
def Method3Convergent (A B Ω : Matrix n n ℝ) (b : n → ℝ) : Prop :=
  ∃! xStar : n → ℝ, IsGAVESolution A B b xStar ∧
    ∀ x₀ : n → ℝ, Tendsto (method3Seq A B Ω b x₀) atTop (𝓝 xStar)

theorem method3Convergent_def (A B Ω : Matrix n n ℝ) (b : n → ℝ) :
    Method3Convergent A B Ω b ↔
      ∃! xStar : n → ℝ, IsGAVESolution A B b xStar ∧
        ∀ x₀ : n → ℝ, Tendsto (method3Seq A B Ω b x₀) atTop (𝓝 xStar) := by rfl

@[simp, grind =]
theorem method3Convergent_iff {A B Ω : Matrix n n ℝ} {b : n → ℝ} :
    Method3Convergent A B Ω b ↔
      ∃! xStar : n → ℝ, IsGAVESolution A B b xStar ∧
        ∀ x₀ : n → ℝ, Tendsto (method3Seq A B Ω b x₀) atTop (𝓝 xStar) := by rfl

/-- Under `Method3Convergent A B Ω b`, any solution $x^*$ of the GAVE is the limit of the
iteration sequence from every initial vector $x^0$. -/
theorem Method3Convergent.tendsto_of_isGAVESolution {A B Ω : Matrix n n ℝ} {b xStar : n → ℝ}
    (hconv : Method3Convergent A B Ω b) (hABΩ : IsUnit (A + B + Ω))
    (hsol : IsGAVESolution A B b xStar) (x₀ : n → ℝ) :
    Tendsto (method3Seq A B Ω b x₀) atTop (𝓝 xStar) := by
  obtain ⟨yStar, ⟨_, hlim⟩, _⟩ := hconv
  have hconst : method3Seq A B Ω b xStar = fun _ ↦ xStar := funext fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [method3Seq_succ, ih, method3Step_eq_self_of_isGAVESolution hABΩ hsol]
  have hlim_x : Tendsto (method3Seq A B Ω b xStar) atTop (𝓝 xStar) := by
    rw [hconst]; exact tendsto_const_nhds
  have heq : xStar = yStar := tendsto_nhds_unique hlim_x (hlim xStar)
  exact heq ▸ hlim x₀

/-- Under `Method3Convergent A B Ω b` with $A + B + \Omega$ invertible, the GAVE $Ax - B|x| = b$
has a unique solution. -/
theorem Method3Convergent.existsUnique_isGAVESolution {A B Ω : Matrix n n ℝ} {b : n → ℝ}
    (hconv : Method3Convergent A B Ω b) (hABΩ : IsUnit (A + B + Ω)) :
    ∃! xStar : n → ℝ, IsGAVESolution A B b xStar := by
  have htendsto := fun {x : n → ℝ} (hx : IsGAVESolution A B b x) ↦
    hconv.tendsto_of_isGAVESolution hABΩ hx
  obtain ⟨xStar, ⟨hsol, _⟩, _⟩ := hconv
  refine ⟨xStar, hsol, fun y hy ↦ ?_⟩
  exact tendsto_nhds_unique (htendsto hy xStar) (htendsto hsol xStar)

end Method3

/-! ### 5. Sign-Definite Reduction of the GAVE to Linear Systems -/

section SignDefiniteReduction

variable {n : Type*} [Fintype n]

/-- When $x \leq 0$ entrywise, the maximum-based equation reduces to the linear system
$(A + B + \Omega)x = \Omega x + b$, or equivalently $(A + B)x = b$. -/
theorem eq_21_iff_add_mulVec_eq_of_nonpos {A B Ω : Matrix n n ℝ} {b x : n → ℝ} (hx : x ≤ 0) :
    ((A + B + Ω) *ᵥ x = Ω *ᵥ x + (2 : ℝ) • (B *ᵥ vecPosPart x) + b ↔
      (A + B + Ω) *ᵥ x = Ω *ᵥ x + b) ∧
    ((A + B + Ω) *ᵥ x = Ω *ᵥ x + b ↔ (A + B) *ᵥ x = b) := by
  rw [vecPosPart_eq_zero_of_nonpos hx, mulVec_zero, smul_zero, add_zero]
  refine ⟨Iff.rfl, ?_⟩
  constructor <;> intro h <;> ext i <;>
    have hi := congrFun h i <;>
    simp only [add_mulVec, Pi.add_apply] at hi ⊢ <;>
    linarith

/-- When $x \leq 0$ entrywise, solving the GAVE $Ax - B|x| = b$ is equivalent to solving the
linear system $(A + B)x = b$. -/
theorem isGAVESolution_iff_add_mulVec_eq_of_nonpos {A B : Matrix n n ℝ} {b x : n → ℝ}
    (hx : x ≤ 0) : IsGAVESolution A B b x ↔ (A + B) *ᵥ x = b := by
  rw [isGAVESolution_iff_max_eq A B 0 b x]
  have h := eq_21_iff_add_mulVec_eq_of_nonpos (A := A) (B := B) (Ω := 0) (b := b) hx
  exact h.1.trans h.2

/-- When $x \leq 0$ entrywise, the nonlinear term in `method3Step` vanishes and `method3Step`
reduces to $(A + B + \Omega)^{-1}(\Omega x + b)$. -/
theorem method3Step_of_nonpos [DecidableEq n] (A B Ω : Matrix n n ℝ) (b : n → ℝ) {x : n → ℝ}
    (hx : x ≤ 0) : method3Step A B Ω b x = (A + B + Ω)⁻¹ *ᵥ (Ω *ᵥ x + b) := by
  rw [method3Step_def, vecPosPart_eq_zero_of_nonpos hx, mulVec_zero, smul_zero, add_zero]

/-- When $x \geq 0$ entrywise, the maximum-based equation reduces to the linear system
$(A - B + \Omega)x = \Omega x + b$, or equivalently $(A - B)x = b$. -/
theorem eq_21_iff_sub_mulVec_eq_of_nonneg {A B Ω : Matrix n n ℝ} {b x : n → ℝ} (hx : 0 ≤ x) :
    ((A + B + Ω) *ᵥ x = Ω *ᵥ x + (2 : ℝ) • (B *ᵥ vecPosPart x) + b ↔
      (A - B + Ω) *ᵥ x = Ω *ᵥ x + b) ∧
    ((A - B + Ω) *ᵥ x = Ω *ᵥ x + b ↔ (A - B) *ᵥ x = b) := by
  rw [vecPosPart_eq_self_of_nonneg hx]
  constructor
  · constructor <;> intro h <;> ext i <;>
      have hi := congrFun h i <;>
      simp only [add_mulVec, sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢ <;>
      linarith
  · constructor <;> intro h <;> ext i <;>
      have hi := congrFun h i <;>
      simp only [add_mulVec, sub_mulVec, Pi.add_apply, Pi.sub_apply] at hi ⊢ <;>
      linarith

/-- When $x > 0$ entrywise, the maximum-based equation reduces to the linear system
$(A - B + \Omega)x = \Omega x + b$, or equivalently $(A - B)x = b$. -/
theorem eq_21_iff_sub_mulVec_eq_of_pos {A B Ω : Matrix n n ℝ} {b x : n → ℝ}
    (hx : ∀ i, 0 < x i) :
    ((A + B + Ω) *ᵥ x = Ω *ᵥ x + (2 : ℝ) • (B *ᵥ vecPosPart x) + b ↔
      (A - B + Ω) *ᵥ x = Ω *ᵥ x + b) ∧
    ((A - B + Ω) *ᵥ x = Ω *ᵥ x + b ↔ (A - B) *ᵥ x = b) :=
  eq_21_iff_sub_mulVec_eq_of_nonneg fun i ↦ (hx i).le

/-- When $x \geq 0$ entrywise, solving the GAVE $Ax - B|x| = b$ is equivalent to solving the
linear system $(A - B)x = b$. -/
theorem isGAVESolution_iff_sub_mulVec_eq_of_nonneg {A B : Matrix n n ℝ} {b x : n → ℝ}
    (hx : 0 ≤ x) : IsGAVESolution A B b x ↔ (A - B) *ᵥ x = b := by
  rw [isGAVESolution_iff_max_eq A B 0 b x]
  have h := eq_21_iff_sub_mulVec_eq_of_nonneg (A := A) (B := B) (Ω := 0) (b := b) hx
  exact h.1.trans h.2

/-- When $x > 0$ entrywise, solving the GAVE $Ax - B|x| = b$ is equivalent to solving the linear
system $(A - B)x = b$. -/
theorem isGAVESolution_iff_sub_mulVec_eq_of_pos {A B : Matrix n n ℝ} {b x : n → ℝ}
    (hx : ∀ i, 0 < x i) : IsGAVESolution A B b x ↔ (A - B) *ᵥ x = b :=
  isGAVESolution_iff_sub_mulVec_eq_of_nonneg fun i ↦ (hx i).le

/-- When $x \geq 0$ entrywise, `method3Step` simplifies to
$(A + B + \Omega)^{-1}((\Omega + 2B)x + b)$. -/
theorem method3Step_of_nonneg [DecidableEq n] (A B Ω : Matrix n n ℝ) (b : n → ℝ) {x : n → ℝ}
    (hx : 0 ≤ x) :
    method3Step A B Ω b x = (A + B + Ω)⁻¹ *ᵥ ((Ω + (2 : ℝ) • B) *ᵥ x + b) := by
  rw [method3Step_def, vecPosPart_eq_self_of_nonneg hx, add_mulVec, smul_mulVec]

end SignDefiniteReduction

end Papers.arxiv_2404_11822
