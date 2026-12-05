module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "A note on the adjoint method for
   neural ordinary differential equation network", arXiv:2402.15141v1,
   https://arxiv.org/abs/2402.15141v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Int.Interval

/-!
# Discrete Operator Adjoint and Scheme-Mismatch Gap Analysis (Subsections 7.3 & 7.4)

This module formalizes Subsections 7.3 and 7.4 (Remark 1, Equations (73)–(83), and Abstract
Claims 2–3) of Pipi Hu, *"A note on the adjoint method for neural ordinary differential equation
network"* (`arXiv:2402.15141v1`, `main.tex:580-650`):

1. **Subsection 7.3 (`main.tex:580-636`, Remark 1 & Equations (73)–(83))**:
   - Discrete $k$-shift operator $T_k z_n = z_{n+k}$ (`discreteShift`), multi-step difference
     operator $P_n = \sum_{k=1}^K \alpha_k T_k$ (`discreteDiffOp`, Eq. (74)), and formal adjoint
     difference operator $P_n^* = \sum_{k=1}^K \alpha_k T_{-k}$ (`discreteAdjointOp`, Eq. (83)).
   - Discrete summation by parts and explicit boundary residuals formalizing Remark 1
     (`sum_discreteShift_eq_sum_Icc_shift`, `discreteShiftBoundaryResidual`,
     `discreteDiffBoundaryResidual`, `sum_discreteDiffOp_eq_sum_discreteAdjointOp_add_boundary`,
     `discreteDiffBoundaryResidual_eq_zero_of_zero_boundary`).
   - Kronecker-delta multi-label impulse sum (`discreteLabelImpulse`, `sum_discreteLabelImpulse_eq`,
     Eqs. (75)–(77)) and discrete operator-adjoint gradient theorem
     (`subsection7_3_discrete_adjoint_gradient`, Eqs. (78)–(83)), plus non-vacuity instantiation
     (`subsection7_3_matched_scheme_nonvacuous`).
2. **Subsection 7.4 (`main.tex:637-650` & Abstract Claims 2–3)**:
   - Exact gap decomposition between a candidate discrete adjoint scheme `(D)`
     (`discreteAdjointGrad`) and direct backpropagation `(F)` (`directBackpropGrad`) of the
     forward discrete trajectory `(C)` (`subsection7_4_adjoint_backprop_gap`).
   - If-and-only-if equivalence theorem (`subsection7_4_adjoint_eq_backprop_iff`, Abstract Claim 3)
     and its joint non-vacuity witness (`subsection7_4_adjoint_eq_backprop_iff_nonvacuous`).
   - Concrete scheme-mismatch gap witness (`subsection7_4_mismatched_scheme_gap_witness`,
     Abstract Claim 2).

## Main declarations

- `Papers.arxiv_2402_15141.discreteShift`, `Papers.arxiv_2402_15141.discreteDiffOp`,
  `Papers.arxiv_2402_15141.discreteAdjointOp`: discrete shift, difference, and adjoint difference
  operators (Eqs. (74), (83)).
- `Papers.arxiv_2402_15141.discreteDiffBoundaryResidual`: explicit boundary residual (Remark 1).
- `Papers.arxiv_2402_15141.subsection7_3_discrete_adjoint_gradient`: Eqs. (78)–(82) discrete
  operator-adjoint loss gradient.
- `Papers.arxiv_2402_15141.subsection7_4_adjoint_backprop_gap`: Subsection 7.4 exact gap between
  discrete adjoint `(D)` and direct backpropagation `(F)`.
- `Papers.arxiv_2402_15141.subsection7_4_adjoint_eq_backprop_iff`: Subsection 7.4 & Abstract
  Claim 3 iff equivalence between discrete adjoint and direct backpropagation.
- `Papers.arxiv_2402_15141.subsection7_4_mismatched_scheme_gap_witness`: Abstract Claim 2
  mismatched-scheme counterexample witness.

## Source correspondence

- Subsection 7.3 & Remark 1 (`main.tex:580-636`, Eqs. (73)–(83)) ↔ `discreteShift`,
  `discreteDiffOp`, `discreteAdjointOp`, `discreteDiffBoundaryResidual`, `discreteLabelImpulse`,
  `subsection7_3_discrete_adjoint_gradient`, `subsection7_3_matched_scheme_nonvacuous`
- Subsection 7.4 (`main.tex:637-650`) & Abstract Claims 2–3 (`main.tex:50`) ↔
  `subsection7_4_adjoint_backprop_gap`, `subsection7_4_adjoint_eq_backprop_iff`,
  `subsection7_4_mismatched_scheme_gap_witness`

## Formalization Notes

None in Subsections 7.3–7.4 (see `README.md#formalization-notes` for Section 6 and Subsection 7.1).
-/

public section

namespace Papers.arxiv_2402_15141

/-! ## Subsection 7.3: Discrete Shift Operator Adjoint for Neural ODE (`main.tex:580-636`) -/

section Subsection7_3

variable {Z : Type*}

/-- **Equation (74)** (`main.tex:600-601`): Discrete $k$-shift operator $T_k$ acting on a discrete
trajectory $z : \mathbb{Z} \to Z$ by $(T_k z)_n = z_{n+k}$. -/
def discreteShift (k : ℤ) (z : ℤ → Z) (n : ℤ) : Z :=
  z (n + k)

@[simp]
theorem discreteShift_apply (k : ℤ) (z : ℤ → Z) (n : ℤ) :
    discreteShift k z n = z (n + k) := by rfl

theorem discreteShift_def (k : ℤ) (z : ℤ → Z) (n : ℤ) :
    discreteShift k z n = z (n + k) := by rfl

theorem discreteShift_zero (z : ℤ → Z) (n : ℤ) :
    discreteShift 0 z n = z n := by
  simp [discreteShift]

theorem discreteShift_add (k₁ k₂ : ℤ) (z : ℤ → Z) (n : ℤ) :
    discreteShift k₁ (discreteShift k₂ z) n = discreteShift (k₁ + k₂) z n := by
  simp [discreteShift, add_assoc, add_comm k₁ k₂]

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Equation (74)** (`main.tex:598-601`): Multi-step discrete difference operator
$P_n z_n = \sum_{k=1}^K \alpha_k T_k z_n = \sum_{k=1}^K \alpha_k z_{n+k}$. -/
def discreteDiffOp (K : ℕ) (α : ℤ → ℝ) (z : ℤ → Z) (n : ℤ) : Z :=
  ∑ k ∈ Finset.Icc (1 : ℤ) K, α k • discreteShift k z n

@[simp]
theorem discreteDiffOp_apply (K : ℕ) (α : ℤ → ℝ) (z : ℤ → Z) (n : ℤ) :
    discreteDiffOp K α z n = ∑ k ∈ Finset.Icc (1 : ℤ) K, α k • z (n + k) := by rfl

theorem discreteDiffOp_def (K : ℕ) (α : ℤ → ℝ) (z : ℤ → Z) (n : ℤ) :
    discreteDiffOp K α z n = ∑ k ∈ Finset.Icc (1 : ℤ) K, α k • discreteShift k z n := by rfl

/-- **Equation (83)** (`main.tex:628-635`): Formal adjoint difference operator
$P_n^* \lambda_n = \sum_{k=1}^K \alpha_k T_{-k} \lambda_n = \sum_{k=1}^K \alpha_k \lambda_{n-k}$
(denoted $P_n^{-1}$ in Equations (82)–(83) of `main.tex:629-635`). -/
def discreteAdjointOp (K : ℕ) (α : ℤ → ℝ) (lam : ℤ → Z →L[ℝ] ℝ) (n : ℤ) : Z →L[ℝ] ℝ :=
  ∑ k ∈ Finset.Icc (1 : ℤ) K, α k • lam (n - k)

@[simp]
theorem discreteAdjointOp_apply (K : ℕ) (α : ℤ → ℝ) (lam : ℤ → Z →L[ℝ] ℝ) (n : ℤ) (v : Z) :
    discreteAdjointOp K α lam n v =
      ∑ k ∈ Finset.Icc (1 : ℤ) K, α k * lam (n - k) v := by
  simp only [discreteAdjointOp, sum_apply, smul_apply, smul_eq_mul]

theorem discreteAdjointOp_def (K : ℕ) (α : ℤ → ℝ) (lam : ℤ → Z →L[ℝ] ℝ) (n : ℤ) :
    discreteAdjointOp K α lam n = ∑ k ∈ Finset.Icc (1 : ℤ) K, α k • lam (n - k) := by rfl

/-- Exact index-shift summation identity for a single discrete shift operator $T_k$ on the horizon
$\{1, \dots, N\}$ (`main.tex:585-587, 619-620`):
$\sum_{n=1}^N \lambda_n(z_{n+k}) = \sum_{m=1+k}^{N+k} \lambda_{m-k}(z_m)$. -/
theorem sum_discreteShift_eq_sum_Icc_shift (k : ℤ) (lam : ℤ → Z →L[ℝ] ℝ) (w : ℤ → Z) (N : ℤ) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, lam n (discreteShift k w n)) =
      ∑ m ∈ Finset.Icc (1 + k) (N + k), lam (m - k) (w m) := by
  refine Finset.sum_bij (fun n _ ↦ n + k) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ _ n₂ _ h
    omega
  · intro m hm
    refine ⟨m - k, ?_, by omega⟩
    rw [Finset.mem_Icc] at hm ⊢
    omega
  · intro n _
    simp [discreteShift]

/-- Explicit boundary residual for a single shift $T_k$ on $\{1, \dots, N\}$, capturing Remark 1
(*"Be careful with the influence of the boundary"*, `main.tex:585-587`). -/
def discreteShiftBoundaryResidual (k : ℤ) (lam : ℤ → Z →L[ℝ] ℝ) (w : ℤ → Z) (N : ℤ) : ℝ :=
  (∑ n ∈ Finset.Icc (1 : ℤ) N, lam n (discreteShift k w n)) -
    ∑ n ∈ Finset.Icc (1 : ℤ) N, lam (n - k) (w n)

@[simp]
theorem discreteShiftBoundaryResidual_apply (k : ℤ) (lam : ℤ → Z →L[ℝ] ℝ)
    (w : ℤ → Z) (N : ℤ) :
    discreteShiftBoundaryResidual k lam w N =
      (∑ n ∈ Finset.Icc (1 : ℤ) N, lam n (w (n + k))) -
        ∑ n ∈ Finset.Icc (1 : ℤ) N, lam (n - k) (w n) := by rfl

theorem discreteShiftBoundaryResidual_def (k : ℤ) (lam : ℤ → Z →L[ℝ] ℝ)
    (w : ℤ → Z) (N : ℤ) :
    discreteShiftBoundaryResidual k lam w N =
      (∑ n ∈ Finset.Icc (1 : ℤ) N, lam n (discreteShift k w n)) -
        ∑ n ∈ Finset.Icc (1 : ℤ) N, lam (n - k) (w n) := by rfl

/-- Explicit boundary residual for the multi-step difference operator
$P_n = \sum_{k=1}^K \alpha_k T_k$ on $\{1, \dots, N\}$ (`main.tex:585-587, 619-620`). -/
def discreteDiffBoundaryResidual (K : ℕ) (α : ℤ → ℝ) (lam : ℤ → Z →L[ℝ] ℝ)
    (w : ℤ → Z) (N : ℤ) : ℝ :=
  (∑ n ∈ Finset.Icc (1 : ℤ) N, lam n (discreteDiffOp K α w n)) -
    ∑ n ∈ Finset.Icc (1 : ℤ) N, discreteAdjointOp K α lam n (w n)

@[simp]
theorem discreteDiffBoundaryResidual_apply (K : ℕ) (α : ℤ → ℝ) (lam : ℤ → Z →L[ℝ] ℝ)
    (w : ℤ → Z) (N : ℤ) :
    discreteDiffBoundaryResidual K α lam w N =
      (∑ n ∈ Finset.Icc (1 : ℤ) N, lam n (discreteDiffOp K α w n)) -
        ∑ n ∈ Finset.Icc (1 : ℤ) N, discreteAdjointOp K α lam n (w n) := by rfl

theorem discreteDiffBoundaryResidual_def (K : ℕ) (α : ℤ → ℝ) (lam : ℤ → Z →L[ℝ] ℝ)
    (w : ℤ → Z) (N : ℤ) :
    discreteDiffBoundaryResidual K α lam w N =
      (∑ n ∈ Finset.Icc (1 : ℤ) N, lam n (discreteDiffOp K α w n)) -
        ∑ n ∈ Finset.Icc (1 : ℤ) N, discreteAdjointOp K α lam n (w n) := by rfl

/-- Discrete summation by parts with explicit boundary residual (`main.tex:585-587, 619-620`):
$\sum_{n=1}^N \lambda_n(P_n w_n) = \sum_{n=1}^N (P_n^* \lambda_n)(w_n) +
\mathrm{discreteDiffBoundaryResidual}\ K\ \alpha\ \lambda\ w\ N$. -/
theorem sum_discreteDiffOp_eq_sum_discreteAdjointOp_add_boundary (K : ℕ) (α : ℤ → ℝ)
    (lam : ℤ → Z →L[ℝ] ℝ) (w : ℤ → Z) (N : ℤ) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, lam n (discreteDiffOp K α w n)) =
      (∑ n ∈ Finset.Icc (1 : ℤ) N, discreteAdjointOp K α lam n (w n)) +
        discreteDiffBoundaryResidual K α lam w N := by
  simp [discreteDiffBoundaryResidual]

/-- Decomposition of `discreteDiffBoundaryResidual` into the weighted sum of individual shift
boundary residuals `discreteShiftBoundaryResidual`. -/
theorem discreteDiffBoundaryResidual_eq_sum_shift (K : ℕ) (α : ℤ → ℝ)
    (lam : ℤ → Z →L[ℝ] ℝ) (w : ℤ → Z) (N : ℤ) :
    discreteDiffBoundaryResidual K α lam w N =
      ∑ k ∈ Finset.Icc (1 : ℤ) K, α k * discreteShiftBoundaryResidual k lam w N := by
  simp only [discreteDiffBoundaryResidual_def, discreteDiffOp_def, discreteAdjointOp_apply,
    discreteShiftBoundaryResidual_def, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm (s := Finset.Icc (1 : ℤ) N),
    Finset.sum_comm (s := Finset.Icc (1 : ℤ) N), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]

/-- General vanishing criterion for a single shift boundary residual: when out-of-range shifted
pairings at the left and right boundaries vanish, `discreteShiftBoundaryResidual k lam w N = 0`. -/
theorem discreteShiftBoundaryResidual_eq_zero_of_out_of_bounds {k : ℤ}
    {lam : ℤ → Z →L[ℝ] ℝ} {w : ℤ → Z} {N : ℤ}
    (hleft : ∀ m ∈ Finset.Icc (1 : ℤ) N, m - k ∉ Finset.Icc (1 : ℤ) N → lam (m - k) (w m) = 0)
    (hright : ∀ n ∈ Finset.Icc (1 : ℤ) N, n + k ∉ Finset.Icc (1 : ℤ) N →
      lam n (w (n + k)) = 0) :
    discreteShiftBoundaryResidual k lam w N = 0 := by
  rw [discreteShiftBoundaryResidual_def, sub_eq_zero]
  have hlhs : (∑ n ∈ Finset.Icc (1 : ℤ) N, lam n (discreteShift k w n)) =
      ∑ n ∈ Finset.Icc (1 : ℤ) N with n + k ∈ Finset.Icc (1 : ℤ) N, lam n (w (n + k)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [discreteShift_apply]
    by_cases hmem : n + k ∈ Finset.Icc (1 : ℤ) N
    · simp [hmem]
    · simp [hmem, hright n hn hmem]
  have hrhs : (∑ m ∈ Finset.Icc (1 : ℤ) N, lam (m - k) (w m)) =
      ∑ m ∈ Finset.Icc (1 : ℤ) N with m - k ∈ Finset.Icc (1 : ℤ) N, lam (m - k) (w m) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    by_cases hmem : m - k ∈ Finset.Icc (1 : ℤ) N
    · simp [hmem]
    · simp [hmem, hleft m hm hmem]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun n _ ↦ n + k) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ _ n₂ _ h
    omega
  · intro m hm
    refine ⟨m - k, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc] at hm ⊢
    omega
  · intro n _
    simp

/-- For a forward shift $k \ge 0$, if the initial sensitivity values vanish at the left boundary
($w_m = 0$ for $1 \le m \le k$) and the adjoint multipliers vanish at the right boundary
($\lambda_n = 0$ for $N - k < n \le N$, cf. $\lambda(N) = 0$ in `main.tex:634`), then
`discreteShiftBoundaryResidual k lam w N = 0`. -/
theorem discreteShiftBoundaryResidual_eq_zero_of_zero_boundary {k : ℤ}
    {lam : ℤ → Z →L[ℝ] ℝ} {w : ℤ → Z} {N : ℤ}
    (hk : 0 ≤ k)
    (hw_left : ∀ m ∈ Finset.Icc (1 : ℤ) k, w m = 0)
    (hlam_right : ∀ n ∈ Finset.Icc (N + 1 - k) N, lam n = 0) :
    discreteShiftBoundaryResidual k lam w N = 0 := by
  refine discreteShiftBoundaryResidual_eq_zero_of_out_of_bounds (fun m hm hout ↦ ?_)
    (fun n hn hout ↦ ?_)
  · rw [Finset.mem_Icc] at hm hout
    have hmk : m ∈ Finset.Icc (1 : ℤ) k := by
      rw [Finset.mem_Icc]
      omega
    rw [hw_left m hmk, map_zero]
  · rw [Finset.mem_Icc] at hn hout
    have hnk : n ∈ Finset.Icc (N + 1 - k) N := by
      rw [Finset.mem_Icc]
      omega
    rw [hlam_right n hnk, zero_apply]

/-- When the initial sensitivity values vanish on $\{1, \dots, K\}$ ($w_m = 0$ for
$1 \le m \le K$) and the terminal adjoint multipliers vanish on $\{N + 1 - K, \dots, N\}$
($\lambda_n = 0$ for $N - K < n \le N$, `main.tex:585-587, 634`), the multi-step boundary residual
`discreteDiffBoundaryResidual K α lam w N` vanishes identically. -/
theorem discreteDiffBoundaryResidual_eq_zero_of_zero_boundary {K : ℕ} (α : ℤ → ℝ)
    {lam : ℤ → Z →L[ℝ] ℝ} {w : ℤ → Z} {N : ℤ}
    (hw_left : ∀ m ∈ Finset.Icc (1 : ℤ) K, w m = 0)
    (hlam_right : ∀ n ∈ Finset.Icc (N + 1 - K) N, lam n = 0) :
    discreteDiffBoundaryResidual K α lam w N = 0 := by
  rw [discreteDiffBoundaryResidual_eq_sum_shift]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hzero : discreteShiftBoundaryResidual k lam w N = 0 := by
    refine discreteShiftBoundaryResidual_eq_zero_of_zero_boundary (by omega)
      (fun m hm ↦ hw_left m ?_) (fun n hn ↦ hlam_right n ?_)
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hn ⊢; omega
  rw [hzero, mul_zero]

/-- When the adjoint multipliers $\lambda_n$ vanish outside $\{1, \dots, N - K\}$ (i.e., for
$n \le 0$ and for $n > N - K$), the multi-step boundary residual
`discreteDiffBoundaryResidual K α lam w N` vanishes for every trajectory $w : \mathbb{Z} \to Z$. -/
theorem discreteDiffBoundaryResidual_eq_zero_of_adjoint_support {K : ℕ} (α : ℤ → ℝ)
    {lam : ℤ → Z →L[ℝ] ℝ} {N : ℤ}
    (hlam_left : ∀ n : ℤ, n ≤ 0 → lam n = 0)
    (hlam_right : ∀ n ∈ Finset.Icc (N + 1 - K) N, lam n = 0)
    (w : ℤ → Z) :
    discreteDiffBoundaryResidual K α lam w N = 0 := by
  rw [discreteDiffBoundaryResidual_eq_sum_shift]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hzero : discreteShiftBoundaryResidual k lam w N = 0 := by
    refine discreteShiftBoundaryResidual_eq_zero_of_out_of_bounds (fun m hm hout ↦ ?_)
      (fun n hn hout ↦ ?_)
    · rw [Finset.mem_Icc] at hm hout
      rw [hlam_left (m - k) (by omega), zero_apply]
    · rw [Finset.mem_Icc] at hn hout
      have hnk : n ∈ Finset.Icc (N + 1 - K) N := by
        rw [Finset.mem_Icc]; omega
      rw [hlam_right n hnk, zero_apply]
  rw [hzero, mul_zero]

/-- Exact discrete adjoint pairing identity (`main.tex:619-620`) when the boundary residual
vanishes. -/
theorem sum_discreteDiffOp_eq_sum_discreteAdjointOp {K : ℕ} {α : ℤ → ℝ}
    {lam : ℤ → Z →L[ℝ] ℝ} {w : ℤ → Z} {N : ℤ}
    (hboundary : discreteDiffBoundaryResidual K α lam w N = 0) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, lam n (discreteDiffOp K α w n)) =
      ∑ n ∈ Finset.Icc (1 : ℤ) N, discreteAdjointOp K α lam n (w n) := by
  rw [sum_discreteDiffOp_eq_sum_discreteAdjointOp_add_boundary, hboundary, add_zero]

/-- **Equations (75)–(77) & (82)** (`main.tex:604-609, 629`): Discrete Kronecker-delta label
impulse $\sum_{i=1}^M \frac{\partial L}{\partial z_{n_i}} \delta_{n, n_i}$ at time step $n$. -/
def discreteLabelImpulse {M : ℕ} (n_obs : Fin M → ℤ)
    (Lz : Fin M → Z →L[ℝ] ℝ) (n : ℤ) : Z →L[ℝ] ℝ :=
  ∑ i : Fin M, if n = n_obs i then Lz i else 0

@[simp]
theorem discreteLabelImpulse_apply {M : ℕ} (n_obs : Fin M → ℤ)
    (Lz : Fin M → Z →L[ℝ] ℝ) (n : ℤ) (v : Z) :
    discreteLabelImpulse n_obs Lz n v =
      ∑ i : Fin M, if n = n_obs i then Lz i v else 0 := by
  simp only [discreteLabelImpulse, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

theorem discreteLabelImpulse_def {M : ℕ} (n_obs : Fin M → ℤ)
    (Lz : Fin M → Z →L[ℝ] ℝ) (n : ℤ) :
    discreteLabelImpulse n_obs Lz n =
      ∑ i : Fin M, if n = n_obs i then Lz i else 0 := by rfl

/-- Outside the observation indices $n_i$, the discrete label impulse vanishes. -/
theorem discreteLabelImpulse_eq_zero_of_not_obs {M : ℕ} (n_obs : Fin M → ℤ)
    (Lz : Fin M → Z →L[ℝ] ℝ) (n : ℤ) (hnot : ∀ i : Fin M, n ≠ n_obs i) :
    discreteLabelImpulse n_obs Lz n = 0 := by
  rw [discreteLabelImpulse_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [hnot i]

/-- **Equations (75)–(77)** (`main.tex:604-609`): Expanding the multi-label discrete loss gradient
$\sum_{i=1}^M \frac{\partial L}{\partial z_{n_i}} \frac{\partial z_{n_i}}{\partial \theta}$ over
the full discrete grid $\{1, \dots, N\}$ via the Kronecker delta $\delta_{n, n_i}$. -/
theorem sum_discreteLabelImpulse_eq {M : ℕ} {N : ℤ} {n_obs : Fin M → ℤ}
    (Lz : Fin M → Z →L[ℝ] ℝ) (zθ : ℤ → Z)
    (hn_obs : ∀ i : Fin M, n_obs i ∈ Finset.Icc (1 : ℤ) N) :
    (∑ i : Fin M, Lz i (zθ (n_obs i))) =
      ∑ n ∈ Finset.Icc (1 : ℤ) N, discreteLabelImpulse n_obs Lz n (zθ n) := by
  simp only [discreteLabelImpulse_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [hn_obs i]

/-- **Equation (83)** (`main.tex:631-634`): At every non-observation step $n \ne n_i$, the
inhomogeneous discrete adjoint equation (Equation (82)) reduces to the homogeneous backward
difference equation $P_n^* \lambda_n = \Delta t\,(\lambda_n \circ_L f_{z, n})$. -/
theorem discreteAdjoint_homogeneous_of_not_obs {M K : ℕ} {n : ℤ} {α : ℤ → ℝ} {Δt : ℝ}
    {lam : ℤ → Z →L[ℝ] ℝ} {fz : ℤ → Z →L[ℝ] Z} {n_obs : Fin M → ℤ}
    {Lz : Fin M → Z →L[ℝ] ℝ}
    (hadj : discreteAdjointOp K α lam n - Δt • (lam n ∘L fz n) =
      discreteLabelImpulse n_obs Lz n)
    (hnot : ∀ i : Fin M, n ≠ n_obs i) :
    discreteAdjointOp K α lam n = Δt • (lam n ∘L fz n) := by
  rw [discreteLabelImpulse_eq_zero_of_not_obs n_obs Lz n hnot] at hadj
  exact sub_eq_zero.mp hadj

/-- **Equations (78)–(82)** (`main.tex:612-630`): Discrete operator-adjoint gradient theorem.
When the boundary residual vanishes (`discreteDiffBoundaryResidual K α lam zθ N = 0`), the
discrete sensitivity $z_\theta$ satisfies $(P_n - \Delta t\,f_{z, n}) z_{\theta, n} =
\Delta t\,f_{\theta, n}$ (Equation (78)), and the discrete adjoint variable $\lambda_n$ satisfies
$(P_n^* - \Delta t\,f_{z, n}^*) \lambda_n = \sum_{i=1}^M L_{z, i} \delta_{n, n_i}$ (Equation (82)),
the multi-label discrete loss gradient equals
$\sum_{n=1}^N \Delta t\,\lambda_n(f_{\theta, n})$ (Equation (81)). -/
theorem subsection7_3_discrete_adjoint_gradient {M K : ℕ} {N : ℤ} {α : ℤ → ℝ} {Δt : ℝ}
    {n_obs : Fin M → ℤ} {Lz : Fin M → Z →L[ℝ] ℝ} {lam : ℤ → Z →L[ℝ] ℝ}
    {fz : ℤ → Z →L[ℝ] Z} {zθ fθ : ℤ → Z}
    (hn_obs : ∀ i : Fin M, n_obs i ∈ Finset.Icc (1 : ℤ) N)
    (hboundary : discreteDiffBoundaryResidual K α lam zθ N = 0)
    (hsens : ∀ n ∈ Finset.Icc (1 : ℤ) N,
      discreteDiffOp K α zθ n - Δt • fz n (zθ n) = Δt • fθ n)
    (hadj : ∀ n ∈ Finset.Icc (1 : ℤ) N,
      discreteAdjointOp K α lam n - Δt • (lam n ∘L fz n) =
        discreteLabelImpulse n_obs Lz n) :
    (∑ i : Fin M, Lz i (zθ (n_obs i))) =
      ∑ n ∈ Finset.Icc (1 : ℤ) N, Δt * lam n (fθ n) := by
  rw [sum_discreteLabelImpulse_eq Lz zθ hn_obs]
  have hstep1 : (∑ n ∈ Finset.Icc (1 : ℤ) N, discreteLabelImpulse n_obs Lz n (zθ n)) =
      (∑ n ∈ Finset.Icc (1 : ℤ) N, discreteAdjointOp K α lam n (zθ n)) -
        ∑ n ∈ Finset.Icc (1 : ℤ) N, Δt * lam n (fz n (zθ n)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← hadj n hn]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [hstep1, ← sum_discreteDiffOp_eq_sum_discreteAdjointOp hboundary, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hmap : lam n (discreteDiffOp K α zθ n) - Δt * lam n (fz n (zθ n)) =
      lam n (discreteDiffOp K α zθ n - Δt • fz n (zθ n)) := by
    rw [map_sub, map_smul, smul_eq_mul]
  rw [hmap, hsens n hn, map_smul, smul_eq_mul]

/-- Concrete non-vacuity witness for **Subsection 7.3** (`subsection7_3_discrete_adjoint_gradient`)
on a 2-step discrete horizon $N = 2$ with shift order $K = 1$: all boundary, sensitivity, and
adjoint hypotheses hold simultaneously with a nonzero loss gradient ($1 \ne 0$). -/
theorem subsection7_3_matched_scheme_nonvacuous :
    let α : ℤ → ℝ := fun _ ↦ 1
    let n_obs : Fin 1 → ℤ := fun _ ↦ 2
    let Lz : Fin 1 → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let fz : ℤ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
    let zθ : ℤ → ℝ := fun n ↦ if n ≤ 1 then 0 else 1
    let fθ : ℤ → ℝ := fun _ ↦ 1
    let lam : ℤ → ℝ →L[ℝ] ℝ := fun n ↦ if n = 1 then ContinuousLinearMap.id ℝ ℝ else 0
    (∀ i : Fin 1, n_obs i ∈ Finset.Icc (1 : ℤ) 2) ∧
      discreteDiffBoundaryResidual 1 α lam zθ 2 = 0 ∧
      (∀ n ∈ Finset.Icc (1 : ℤ) 2,
        discreteDiffOp 1 α zθ n - (1 : ℝ) • fz n (zθ n) = (1 : ℝ) • fθ n) ∧
      (∀ n ∈ Finset.Icc (1 : ℤ) 2,
        discreteAdjointOp 1 α lam n - (1 : ℝ) • (lam n ∘L fz n) =
          discreteLabelImpulse n_obs Lz n) ∧
      (∑ i : Fin 1, Lz i (zθ (n_obs i))) = 1 ∧
      (∑ n ∈ Finset.Icc (1 : ℤ) 2, (1 : ℝ) * lam n (fθ n)) = 1 := by
  dsimp only
  have hIcc2 : Finset.Icc (1 : ℤ) 2 = {1, 2} := rfl
  refine ⟨fun _ ↦ by decide, ?_, ?_, ?_, ?_, ?_⟩
  · refine discreteDiffBoundaryResidual_eq_zero_of_zero_boundary (fun _ ↦ 1)
      (fun m hm ↦ ?_) (fun n hn ↦ ?_)
    · rw [Finset.mem_Icc] at hm
      have hm1 : m ≤ 1 := by omega
      simp [hm1]
    · rw [Finset.mem_Icc] at hn
      have hn2 : n ≠ 1 := by omega
      simp [hn2]
  · intro n hn
    rw [hIcc2, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;>
      simp [discreteDiffOp, discreteShift]
  · intro n hn
    rw [hIcc2, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · ext
      simp [discreteAdjointOp, discreteLabelImpulse]
    · ext
      simp [discreteAdjointOp, discreteLabelImpulse]
  · simp
  · rw [hIcc2]
    norm_num

end Subsection7_3

/-! ## Subsection 7.4: Gap Analysis & Discrete Adjoint vs. Backpropagation (`main.tex:637-650`) -/

section Subsection7_4

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Direct backpropagation loss derivative `(F)` (`main.tex:639-644`) of the forward discrete
trajectory `(C)` along a parameter perturbation:
$\sum_{n=1}^N g_n(z_{\theta, n})$, where $g_n$ is the terminal/multi-label loss impulse
(such as `discreteLabelImpulse n_obs Lz n`). -/
def directBackpropGrad (N : ℤ) (g : ℤ → Z →L[ℝ] ℝ) (zθ : ℤ → Z) : ℝ :=
  ∑ n ∈ Finset.Icc (1 : ℤ) N, g n (zθ n)

@[simp]
theorem directBackpropGrad_apply (N : ℤ) (g : ℤ → Z →L[ℝ] ℝ) (zθ : ℤ → Z) :
    directBackpropGrad N g zθ = ∑ n ∈ Finset.Icc (1 : ℤ) N, g n (zθ n) := by rfl

theorem directBackpropGrad_def (N : ℤ) (g : ℤ → Z →L[ℝ] ℝ) (zθ : ℤ → Z) :
    directBackpropGrad N g zθ = ∑ n ∈ Finset.Icc (1 : ℤ) N, g n (zθ n) := by rfl

/-- Candidate discrete adjoint gradient `(D)` (`main.tex:625, 639-644`):
$\sum_{n=1}^N \Delta t_D\,\lambda_{D, n}(f_{\theta, D, n})$. -/
def discreteAdjointGrad (N : ℤ) (Δt_D : ℝ) (lam_D : ℤ → Z →L[ℝ] ℝ) (fθ_D : ℤ → Z) : ℝ :=
  ∑ n ∈ Finset.Icc (1 : ℤ) N, Δt_D * lam_D n (fθ_D n)

@[simp]
theorem discreteAdjointGrad_apply (N : ℤ) (Δt_D : ℝ) (lam_D : ℤ → Z →L[ℝ] ℝ)
    (fθ_D : ℤ → Z) :
    discreteAdjointGrad N Δt_D lam_D fθ_D =
      ∑ n ∈ Finset.Icc (1 : ℤ) N, Δt_D * lam_D n (fθ_D n) := by rfl

theorem discreteAdjointGrad_def (N : ℤ) (Δt_D : ℝ) (lam_D : ℤ → Z →L[ℝ] ℝ)
    (fθ_D : ℤ → Z) :
    discreteAdjointGrad N Δt_D lam_D fθ_D =
      ∑ n ∈ Finset.Icc (1 : ℤ) N, Δt_D * lam_D n (fθ_D n) := by rfl

/-- **Subsection 7.4 Exact Scheme-Mismatch Gap Decomposition** (`main.tex:639-644`):
For any forward sensitivity trajectory $z_\theta$ satisfying the discrete forward scheme `(C)`
($(P_{C, n} - \Delta t_C\,f_{z, C, n}) z_{\theta, n} = \Delta t_C\,f_{\theta, C, n}$) and any
candidate discrete adjoint evaluation `(D)` with step size $\Delta t_D$, multiplier $\lambda_D$,
and parameter Jacobian $f_{\theta, D}$, the discrepancy between the discrete adjoint gradient `(D)`
and the direct backpropagation gradient `(F)` decomposes into three explicit sources of gap:
1. the step-size / parameter-Jacobian discretization mismatch
   $\sum_{n=1}^N (\Delta t_D\,\lambda_{D, n}(f_{\theta, D, n}) -
   \Delta t_C\,\lambda_{D, n}(f_{\theta, C, n}))$,
2. the boundary residual `discreteDiffBoundaryResidual K_C α_C lam_D zθ N` (Remark 1), and
3. the adjoint-operator equation residual
   $\sum_{n=1}^N \bigl((P_{C, n}^* - \Delta t_C\,f_{z, C, n}^*)\lambda_{D, n} - g_n\bigr)
   (z_{\theta, n})$ measuring the failure of $\lambda_D$ to solve `(E)`. -/
theorem subsection7_4_adjoint_backprop_gap {K_C : ℕ} {N : ℤ} {α_C : ℤ → ℝ}
    {Δt_C Δt_D : ℝ} {fz_C : ℤ → Z →L[ℝ] Z} {zθ fθ_C fθ_D : ℤ → Z}
    {lam_D g : ℤ → Z →L[ℝ] ℝ}
    (hsens_C : ∀ n ∈ Finset.Icc (1 : ℤ) N,
      discreteDiffOp K_C α_C zθ n - Δt_C • fz_C n (zθ n) = Δt_C • fθ_C n) :
    discreteAdjointGrad N Δt_D lam_D fθ_D - directBackpropGrad N g zθ =
      (∑ n ∈ Finset.Icc (1 : ℤ) N,
          (Δt_D * lam_D n (fθ_D n) - Δt_C * lam_D n (fθ_C n))) +
        discreteDiffBoundaryResidual K_C α_C lam_D zθ N +
        ∑ n ∈ Finset.Icc (1 : ℤ) N,
          (discreteAdjointOp K_C α_C lam_D n - Δt_C • (lam_D n ∘L fz_C n) - g n) (zθ n) := by
  have hC_sum : (∑ n ∈ Finset.Icc (1 : ℤ) N, Δt_C * lam_D n (fθ_C n)) =
      discreteDiffBoundaryResidual K_C α_C lam_D zθ N +
        (∑ n ∈ Finset.Icc (1 : ℤ) N, discreteAdjointOp K_C α_C lam_D n (zθ n)) -
        ∑ n ∈ Finset.Icc (1 : ℤ) N, Δt_C * lam_D n (fz_C n (zθ n)) := by
    have h1 : (∑ n ∈ Finset.Icc (1 : ℤ) N, Δt_C * lam_D n (fθ_C n)) =
        (∑ n ∈ Finset.Icc (1 : ℤ) N, lam_D n (discreteDiffOp K_C α_C zθ n)) -
          ∑ n ∈ Finset.Icc (1 : ℤ) N, Δt_C * lam_D n (fz_C n (zθ n)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have h := congrArg (lam_D n) (hsens_C n hn)
      simp only [map_sub, map_smul, smul_eq_mul] at h
      exact h.symm
    rw [h1, sum_discreteDiffOp_eq_sum_discreteAdjointOp_add_boundary]
    ring
  have hres_sum :
      (∑ n ∈ Finset.Icc (1 : ℤ) N,
          (discreteAdjointOp K_C α_C lam_D n - Δt_C • (lam_D n ∘L fz_C n) - g n) (zθ n)) =
        (∑ n ∈ Finset.Icc (1 : ℤ) N, discreteAdjointOp K_C α_C lam_D n (zθ n)) -
          (∑ n ∈ Finset.Icc (1 : ℤ) N, Δt_C * lam_D n (fz_C n (zθ n))) -
          directBackpropGrad N g zθ := by
    simp only [directBackpropGrad_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  simp only [discreteAdjointGrad_apply, Finset.sum_sub_distrib, hres_sum]
  linarith

/-- **Subsection 7.4 & Abstract Claim 3 (`main.tex:50, 641-644`)**:
*"(D) gives the same result with (F) if and only if (D) and (C) have the same discrete scheme."*
When the forward step size $\Delta t_C \ne 0$ and the boundary residual vanishes, the discrete
adjoint gradient `discreteAdjointGrad N Δt_C lam_D fθ_C` equals the direct backpropagation gradient
`directBackpropGrad N g zθ` for every sensitivity trajectory $(z_\theta, f_{\theta, C})$ satisfying
the forward discrete scheme `(C)` **if and only if** $\lambda_D$ satisfies the exact discrete
adjoint equation `(E)` of the forward discrete scheme `(C)` on $\{1, \dots, N\}$. -/
theorem subsection7_4_adjoint_eq_backprop_iff {K_C : ℕ} {N : ℤ} {α_C : ℤ → ℝ}
    {Δt_C : ℝ} {fz_C : ℤ → Z →L[ℝ] Z} {lam_D g : ℤ → Z →L[ℝ] ℝ}
    (hΔt : Δt_C ≠ 0)
    (hboundary : ∀ zθ : ℤ → Z, discreteDiffBoundaryResidual K_C α_C lam_D zθ N = 0) :
    (∀ zθ fθ_C : ℤ → Z,
        (∀ n ∈ Finset.Icc (1 : ℤ) N,
          discreteDiffOp K_C α_C zθ n - Δt_C • fz_C n (zθ n) = Δt_C • fθ_C n) →
        discreteAdjointGrad N Δt_C lam_D fθ_C = directBackpropGrad N g zθ) ↔
      ∀ n ∈ Finset.Icc (1 : ℤ) N,
        discreteAdjointOp K_C α_C lam_D n - Δt_C • (lam_D n ∘L fz_C n) = g n := by
  constructor
  · intro hAll m hm
    ext v
    let zθ : ℤ → Z := fun n ↦ if n = m then v else 0
    let fθ_C : ℤ → Z := fun n ↦ Δt_C⁻¹ • (discreteDiffOp K_C α_C zθ n - Δt_C • fz_C n (zθ n))
    have hsens : ∀ n ∈ Finset.Icc (1 : ℤ) N,
        discreteDiffOp K_C α_C zθ n - Δt_C • fz_C n (zθ n) = Δt_C • fθ_C n := by
      intro n _
      dsimp only [fθ_C]
      rw [smul_inv_smul₀ hΔt]
    have heq := hAll zθ fθ_C hsens
    have hgap := subsection7_4_adjoint_backprop_gap (Δt_D := Δt_C) (fθ_D := fθ_C)
      (lam_D := lam_D) (g := g) hsens
    rw [heq, sub_self, Finset.sum_eq_zero (fun _ _ ↦ sub_self _), zero_add,
      hboundary zθ, zero_add] at hgap
    have hsingle :
        (∑ n ∈ Finset.Icc (1 : ℤ) N,
            (discreteAdjointOp K_C α_C lam_D n - Δt_C • (lam_D n ∘L fz_C n) - g n) (zθ n)) =
          (discreteAdjointOp K_C α_C lam_D m - Δt_C • (lam_D m ∘L fz_C m) - g m) v := by
      have hite :
          (∑ n ∈ Finset.Icc (1 : ℤ) N,
              (discreteAdjointOp K_C α_C lam_D n - Δt_C • (lam_D n ∘L fz_C n) - g n) (zθ n)) =
            ∑ n ∈ Finset.Icc (1 : ℤ) N,
              if n = m then
                (discreteAdjointOp K_C α_C lam_D n - Δt_C • (lam_D n ∘L fz_C n) - g n) v
              else 0 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [zθ]
        split_ifs <;> simp
      rw [hite]
      simp [hm]
    rw [hsingle, sub_apply] at hgap
    exact sub_eq_zero.mp hgap.symm
  · intro hadj zθ fθ_C hsens
    have hgap := subsection7_4_adjoint_backprop_gap (Δt_D := Δt_C) (fθ_D := fθ_C)
      (lam_D := lam_D) (g := g) hsens
    have hres0 :
        (∑ n ∈ Finset.Icc (1 : ℤ) N,
            (discreteAdjointOp K_C α_C lam_D n - Δt_C • (lam_D n ∘L fz_C n) - g n) (zθ n)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [hadj n hn, sub_self, zero_apply]
    rw [Finset.sum_eq_zero (fun _ _ ↦ sub_self _), zero_add, hboundary zθ, zero_add,
      hres0] at hgap
    exact sub_eq_zero.mp hgap

/-- Concrete non-vacuity witness for **Subsection 7.4** (`subsection7_4_adjoint_eq_backprop_iff`)
showing that the boundary hypothesis `∀ zθ, discreteDiffBoundaryResidual K_C α_C lam_D zθ N = 0`
and `Δt_C ≠ 0` are jointly inhabited by a nontrivial adjoint trajectory (`lam_D 1 = id`, `N = 2`,
`K_C = 1`, `fz_C = 2 • id`, `g = ![-2 • id, id]`). -/
theorem subsection7_4_adjoint_eq_backprop_iff_nonvacuous :
    let α_C : ℤ → ℝ := fun _ ↦ 1
    let fz_C : ℤ → ℝ →L[ℝ] ℝ := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let lam_D : ℤ → ℝ →L[ℝ] ℝ := fun n ↦ if n = 1 then ContinuousLinearMap.id ℝ ℝ else 0
    let g : ℤ → ℝ →L[ℝ] ℝ := fun n ↦
      if n = 1 then (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      else if n = 2 then ContinuousLinearMap.id ℝ ℝ else 0
    (∀ zθ : ℤ → ℝ, discreteDiffBoundaryResidual 1 α_C lam_D zθ 2 = 0) ∧
      (∀ zθ fθ_C : ℤ → ℝ,
        (∀ n ∈ Finset.Icc (1 : ℤ) 2,
          discreteDiffOp 1 α_C zθ n - (1 : ℝ) • fz_C n (zθ n) = (1 : ℝ) • fθ_C n) →
        discreteAdjointGrad 2 1 lam_D fθ_C = directBackpropGrad 2 g zθ) := by
  dsimp only
  have hbdry : ∀ zθ : ℤ → ℝ,
      discreteDiffBoundaryResidual 1 (fun _ ↦ 1)
        (fun n ↦ if n = 1 then ContinuousLinearMap.id ℝ ℝ else 0) zθ 2 = 0 := by
    intro zθ
    refine discreteDiffBoundaryResidual_eq_zero_of_adjoint_support (fun _ ↦ 1)
      (fun n hn ↦ by simp [show n ≠ 1 by omega])
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; simp [show n ≠ 1 by omega]) zθ
  refine ⟨hbdry, (subsection7_4_adjoint_eq_backprop_iff one_ne_zero hbdry).mpr ?_⟩
  intro n hn
  have hIcc2 : Finset.Icc (1 : ℤ) 2 = {1, 2} := rfl
  rw [hIcc2, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · ext; simp [discreteAdjointOp]
  · ext; simp [discreteAdjointOp]

/-- **Abstract Claim 2 & Subsection 7.4 Scheme-Mismatch Witness (`main.tex:50, 641-644`)**:
*"The traditional adjoint form is not equivalent with the back propagation results."*
Exhibits a concrete 3-step ($N = 3$) discrete neural ODE forward trajectory `(C)` with step size
$\Delta t_C = 1$, zero initial sensitivity $z_{\theta, 1} = 0$, terminal loss $g_3 = \mathrm{id}$,
and exact matched discrete adjoint `(E)` ($\lambda_E$ with $\lambda_{E, 3} = 0$) matching direct
backpropagation `(F)` ($2 = 2$), alongside a mismatched discrete adjoint `(D)` solving the
corresponding backward adjoint equation at step size $\Delta t_D = 1/2$ ($\lambda_{D, 3} = 0$)
whose gradient is $3/4 \ne 2$. -/
theorem subsection7_4_mismatched_scheme_gap_witness :
    let α_C : ℤ → ℝ := fun _ ↦ 1
    let fz_C : ℤ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let zθ : ℤ → ℝ := fun n ↦ (n - 1 : ℝ)
    let fθ_C : ℤ → ℝ := fun _ ↦ 1
    let g : ℤ → ℝ →L[ℝ] ℝ := fun n ↦ if n = 3 then ContinuousLinearMap.id ℝ ℝ else 0
    let lam_E : ℤ → ℝ →L[ℝ] ℝ := fun n ↦ if n ≤ 2 then ContinuousLinearMap.id ℝ ℝ else 0
    let lam_D : ℤ → ℝ →L[ℝ] ℝ := fun n ↦
      if n = 2 then ContinuousLinearMap.id ℝ ℝ
      else if n = 1 then (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      else if n = 0 then (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      else 0
    (∀ n ∈ Finset.Icc (1 : ℤ) 3,
        discreteDiffOp 1 α_C zθ n - (1 : ℝ) • fz_C n (zθ n) = (1 : ℝ) • fθ_C n) ∧
      (∀ n ∈ Finset.Icc (1 : ℤ) 3,
        discreteAdjointOp 1 α_C lam_E n - (1 : ℝ) • (lam_E n ∘L fz_C n) = g n) ∧
      (∀ n ∈ Finset.Icc (1 : ℤ) 3,
        discreteAdjointOp 1 α_C lam_D n - (1 / 2 : ℝ) • (lam_D n ∘L fz_C n) = g n) ∧
      discreteAdjointGrad 3 1 lam_E fθ_C = directBackpropGrad 3 g zθ ∧
      discreteAdjointGrad 3 (1 / 2 : ℝ) lam_D fθ_C = 3 / 4 ∧
      directBackpropGrad 3 g zθ = 2 ∧
      discreteAdjointGrad 3 (1 / 2 : ℝ) lam_D fθ_C ≠ directBackpropGrad 3 g zθ := by
  dsimp only
  have hIcc3 : Finset.Icc (1 : ℤ) 3 = {1, 2, 3} := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [hIcc3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;>
      simp [discreteDiffOp, discreteShift]
  · intro n hn
    rw [hIcc3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> (ext; simp [discreteAdjointOp])
  · intro n hn
    rw [hIcc3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · ext; simp [discreteAdjointOp]; norm_num
    · ext; simp [discreteAdjointOp]
    · ext; simp [discreteAdjointOp]
  · simp [discreteAdjointGrad_apply, directBackpropGrad_apply, hIcc3]
    norm_num
  · simp [discreteAdjointGrad_apply, hIcc3]
    norm_num
  · simp [directBackpropGrad_apply, hIcc3]
    norm_num
  · simp [discreteAdjointGrad_apply, directBackpropGrad_apply, hIcc3]
    norm_num

end Subsection7_4

end Papers.arxiv_2402_15141
