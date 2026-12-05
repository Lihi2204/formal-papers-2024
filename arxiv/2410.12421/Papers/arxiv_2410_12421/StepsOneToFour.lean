module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, Kyle A. Gallivan, "The
   eigenvalue decomposition of normal matrices by the skew-symmetric part", arXiv:2410.12421v1,
   https://arxiv.org/abs/2410.12421v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12421.Defs
public import Papers.arxiv_2410_12421.FrobeniusEstimates

import PaperLib.Analysis.Matrix.SubmatrixNorms
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Analysis of Steps 1 to 4 (`§4.1`)

Formalization of Section `§4.1` of Mataigne and Gallivan (`arXiv:2410.12421v1`), proved under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

* Step 1 entrywise and Frobenius error bounds for `Ω = skewPart A` (`eq:skew_computation`,
  `eq:matrix_accuracy`) and Grassmann-geodesic orthogonal matrix exponentials (`eq:matrix_set`).
* Step 2 assembled Householder distance to orthogonality (`distToOrthogonal_tridiag_assembled_le`).
* Steps 3–4 distance-to-orthogonality bounds (`distToOrthogonal_step4_exact_le`,
  `distToOrthogonal_step4_le`) and exact skew-symmetric backward error `step4SkewError`
  (`eq:stable_skew_EVP`).

## Main declarations

* `Papers.arxiv_2410_12421.skewPart_entry_sub_div`,
  `Papers.arxiv_2410_12421.skewPart_entry_relError_le`,
  `Papers.arxiv_2410_12421.trace_abs_sq_le_frobenius_norm_sq`,
  `Papers.arxiv_2410_12421.frobenius_norm_skewPart_sub_le`,
  `Papers.arxiv_2410_12421.frobenius_norm_skewPart_sub_div_le`.
* `Papers.arxiv_2410_12421.exp_skewTransposeBlock_mem_orthogonalGroup`,
  `Papers.arxiv_2410_12421.distToOrthogonal_tridiag_assembled_le`,
  `Papers.arxiv_2410_12421.distToOrthogonal_step4_exact_le`,
  `Papers.arxiv_2410_12421.distToOrthogonal_step4_le`.
* `Papers.arxiv_2410_12421.step4SkewError`, `Papers.arxiv_2410_12421.step4SkewError_def`,
  `Papers.arxiv_2410_12421.step4SkewError_skew`,
  `Papers.arxiv_2410_12421.step4_skew_residual_eq`,
  `Papers.arxiv_2410_12421.step4_skew_residual_norm_le`.

## Source correspondence

- `ELA9957.tex`, Section `§4.1` (lines 911–1009):
  - `\label{eq:skew_computation}`: `skewPart_entry_sub_div`, `skewPart_entry_relError_le`,
    `trace_abs_sq_le_frobenius_norm_sq`.
  - `\label{eq:matrix_accuracy}`: `frobenius_norm_skewPart_sub_le`,
    `frobenius_norm_skewPart_sub_div_le`.
  - `\label{eq:matrix_set}`: `exp_skewTransposeBlock_mem_orthogonalGroup`.
  - `\label{eq:backward_stability}` & Steps 2–4 orthogonality:
    `distToOrthogonal_tridiag_assembled_le`, `distToOrthogonal_step4_exact_le`,
    `distToOrthogonal_step4_le`.
  - `\label{eq:stable_skew_EVP}`: `step4SkewError`, `step4SkewError_def`, `step4SkewError_skew`,
    `step4_skew_residual_eq`, `step4_skew_residual_norm_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Step 1 Entrywise and Frobenius Error Bounds (`eq:skew_computation`,
`eq:matrix_accuracy`, `eq:matrix_set`) -/

section StepOneSkew

/-- Entrywise relative difference identity (`eq:skew_computation`, `ELA9957.tex:913–915`). -/
theorem skewPart_entry_sub_div {n : Type*} (A ΔA : Matrix n n ℝ)
    {i j : n} (hω : skewPart A i j ≠ 0) :
    let Ahat : Matrix n n ℝ := Matrix.of fun p q ↦ A p q * (1 + ΔA p q)
    (skewPart A i j - skewPart Ahat i j) / skewPart A i j =
      -(A i j * ΔA i j - A j i * ΔA j i) / (A i j - A j i) := by
  intro Ahat
  have hsub : A i j - A j i ≠ 0 := fun h ↦ hω (by simp [skewPart_apply, h])
  simp only [skewPart_apply, Ahat, Matrix.of_apply]; field_simp [hω, hsub]; ring

/-- Entrywise relative error bound for Step 1 (`eq:skew_computation`, `ELA9957.tex:913–915`). -/
theorem skewPart_entry_relError_le {n : Type*} (A ΔA : Matrix n n ℝ) {ε_m : ℝ}
    (hΔ : ∀ p q : n, |ΔA p q| ≤ ε_m) {i j : n} (hω : skewPart A i j ≠ 0) :
    let Ahat : Matrix n n ℝ := Matrix.of fun p q ↦ A p q * (1 + ΔA p q)
    |(skewPart A i j - skewPart Ahat i j) / skewPart A i j| ≤
      ε_m * (|A i j| + |A j i|) / |A i j - A j i| := by
  intro Ahat
  rw [skewPart_entry_sub_div A ΔA hω, abs_div, abs_neg]
  have hnum : |A i j * ΔA i j - A j i * ΔA j i| ≤ ε_m * (|A i j| + |A j i|) :=
    (abs_sub _ _).trans <| by
      rw [abs_mul, abs_mul]
      nlinarith [hΔ i j, hΔ j i, abs_nonneg (A i j), abs_nonneg (A j i)]
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hnum (abs_nonneg (A i j - A j i))

/-- Trace-of-square bound `Tr(|A|^2) = ∑_{i, j} |A_{ij}| |A_{ji}| ≤ ‖A‖_F^2`
(`ELA9957.tex:916`). -/
theorem trace_abs_sq_le_frobenius_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    (Matrix.of (fun i j ↦ |A i j|) ^ 2).trace = ∑ i : n, ∑ j : n, |A i j| * |A j i| ∧
      ∑ i : n, ∑ j : n, |A i j| * |A j i| ≤ ‖A‖ ^ 2 := by
  refine ⟨by simp [pow_two, Matrix.trace, Matrix.mul_apply], ?_⟩
  have h2 : 2 * ∑ i : n, ∑ j : n, |A i j| * |A j i| ≤ 2 * ‖A‖ ^ 2 := by
    rw [Finset.mul_sum, frobenius_norm_sq_eq_sum_sq]
    calc ∑ i : n, 2 * ∑ j : n, |A i j| * |A j i|
        = ∑ i : n, ∑ j : n, 2 * |A i j| * |A j i| := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ i : n, ∑ j : n, (A i j ^ 2 + A j i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs (A i j), ← sq_abs (A j i)]
            nlinarith [sq_nonneg (|A i j| - |A j i|)]
      _ = 2 * ∑ i : n, ∑ j : n, A i j ^ 2 := by
          simp only [Finset.sum_add_distrib]
          rw [show (∑ i : n, ∑ j : n, A j i ^ 2) = ∑ i : n, ∑ j : n, A i j ^ 2 from
            Finset.sum_comm]
          ring
  linarith

/-- Frobenius-norm bound for Step 1 (`eq:matrix_accuracy`): `‖Ω - Ωhat‖_F ≤ ε_m * ‖A‖_F` and
`‖Ω - Ωhat‖_F ≤ 2 * ε_m * ‖A‖_F`. -/
theorem frobenius_norm_skewPart_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (A ΔA : Matrix n n ℝ) {ε_m : ℝ} (hΔ : ∀ i j : n, |ΔA i j| ≤ ε_m) :
    let Ahat : Matrix n n ℝ := Matrix.of fun i j ↦ A i j * (1 + ΔA i j)
    ‖skewPart A - skewPart Ahat‖ ≤ ε_m * ‖A‖ ∧
      ‖skewPart A - skewPart Ahat‖ ≤ 2 * ε_m * ‖A‖ := by
  intro Ahat
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    have hε : 0 ≤ ε_m := (abs_nonneg (ΔA i₀ i₀)).trans (hΔ i₀ i₀)
    have h1 : ‖skewPart A - skewPart Ahat‖ ≤ ε_m * ‖A‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp ?_
      rw [mul_pow, frobenius_norm_sq_eq_sum_sq]
      have htr := (trace_abs_sq_le_frobenius_norm_sq A).2
      calc ∑ i : n, ∑ j : n, (skewPart A i j - skewPart Ahat i j) ^ 2
          = (1 / 4 : ℝ) * ∑ i : n, ∑ j : n, (A i j * ΔA i j - A j i * ΔA j i) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [skewPart_apply, Ahat, Matrix.of_apply]; ring
        _ ≤ (1 / 4 : ℝ) * ∑ i : n, ∑ j : n,
              (ε_m ^ 2 * (A i j ^ 2 + A j i ^ 2 + 2 * (|A i j| * |A j i|))) := by
              gcongr with i _ j _
              have hsq : |A i j * ΔA i j - A j i * ΔA j i| ≤
                  |A i j| * ε_m + |A j i| * ε_m :=
                (abs_sub _ _).trans <| by rw [abs_mul, abs_mul]; gcongr <;> exact hΔ _ _
              calc (A i j * ΔA i j - A j i * ΔA j i) ^ 2
                  = |A i j * ΔA i j - A j i * ΔA j i| ^ 2 := (sq_abs _).symm
                _ ≤ (|A i j| * ε_m + |A j i| * ε_m) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) hsq 2
                _ = ε_m ^ 2 * (A i j ^ 2 + A j i ^ 2 + 2 * (|A i j| * |A j i|)) := by
                    rw [← sq_abs (A i j), ← sq_abs (A j i)]; ring
        _ = (1 / 4 : ℝ) *
              (ε_m ^ 2 * (2 * ‖A‖ ^ 2 + 2 * ∑ i : n, ∑ j : n, |A i j| * |A j i|)) := by
              simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← frobenius_norm_sq_eq_sum_sq,
                show (∑ i : n, ∑ j : n, A j i ^ 2) = ∑ i : n, ∑ j : n, A i j ^ 2 from
                  Finset.sum_comm]
              ring
        _ ≤ (1 / 4 : ℝ) * (ε_m ^ 2 * (2 * ‖A‖ ^ 2 + 2 * ‖A‖ ^ 2)) := by gcongr
        _ = ε_m ^ 2 * ‖A‖ ^ 2 := by ring
    exact ⟨h1, h1.trans (by nlinarith [mul_nonneg hε (norm_nonneg A)])⟩
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have h0 : A = 0 := by ext i; exact isEmptyElim i
    have h0' : skewPart Ahat = 0 := by ext i; exact isEmptyElim i
    simp [h0, h0']

/-- Relative Frobenius bound `‖Ω - Ωhat‖_F / ‖Ω‖_F ≤ ε_m * (2 * ‖A‖_F / ‖Ω‖_F)`
(`eq:matrix_accuracy`, `ELA9957.tex:920–921`). -/
theorem frobenius_norm_skewPart_sub_div_le {n : Type*} [Fintype n] [DecidableEq n]
    (A ΔA : Matrix n n ℝ) {ε_m : ℝ} (hΔ : ∀ i j : n, |ΔA i j| ≤ ε_m)
    (_hΩ : skewPart A ≠ 0) :
    let Ahat : Matrix n n ℝ := Matrix.of fun i j ↦ A i j * (1 + ΔA i j)
    ‖skewPart A - skewPart Ahat‖ / ‖skewPart A‖ ≤ ε_m * (2 * ‖A‖ / ‖skewPart A‖) := by
  intro Ahat
  have h2 := (frobenius_norm_skewPart_sub_le A ΔA hΔ).2
  have hdiv := div_le_div_of_nonneg_right h2 (norm_nonneg (skewPart A))
  rwa [show 2 * ε_m * ‖A‖ / ‖skewPart A‖ = ε_m * (2 * ‖A‖ / ‖skewPart A‖) by ring] at hdiv

/-- Grassmann-geodesic orthogonal matrix set (`eq:matrix_set`, `ELA9957.tex:924–929`):
`NormedSpace.exp [[0, -Mᵀ], [M, 0]] ∈ O(2m)` for every `M : Matrix m m ℝ`. -/
theorem exp_skewTransposeBlock_mem_orthogonalGroup {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) :
    NormedSpace.exp (fromBlocks (0 : Matrix m m ℝ) (-Mᵀ) M 0) ∈ orthogonalGroup (m ⊕ m) ℝ := by
  let B : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-Mᵀ) M 0
  have hBT : Bᵀ = -B := by ext (i | i) (j | j) <;> simp [B]
  rw [mem_orthogonalGroup_iff, ← Matrix.exp_transpose, hBT,
    ← Matrix.exp_add_of_commute B (-B) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

end StepOneSkew

/-! ### 2. Steps 2 to 4 Orthogonality Distance and Backward Error (`eq:stable_skew_EVP`) -/

section StepsTwoToFour

/-- Step 2 assembled Householder orthogonality distance (`ELA9957.tex:940–944`). -/
theorem distToOrthogonal_tridiag_assembled_le {n : Type*} [Fintype n] [DecidableEq n]
    {Qtilde Qtilde_asm : Matrix n n ℝ} (hQ : Qtilde ∈ orthogonalGroup n ℝ)
    {δ_asm : ℝ} (hδ : ‖Qtilde_asm - Qtilde‖ ≤ δ_asm) :
    distToOrthogonal Qtilde_asm ≤ δ_asm :=
  (distToOrthogonal_le_norm_sub hQ).trans hδ

private lemma distToOrthogonal_lipschitz {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) : distToOrthogonal A ≤ distToOrthogonal B + ‖A - B‖ := by
  obtain ⟨Q, hQ, hQB⟩ := exists_mem_orthogonalGroup_dist_eq B
  calc distToOrthogonal A ≤ ‖A - Q‖ := distToOrthogonal_le_norm_sub hQ
    _ = ‖(A - B) + (B - Q)‖ := by congr 1; abel
    _ ≤ ‖A - B‖ + ‖B - Q‖ := norm_add_le _ _
    _ = distToOrthogonal B + ‖A - B‖ := by rw [norm_sub_rev B Q, hQB, add_comm]

/-- Step 4 exact-product distance-to-orthogonality bound (`ELA9957.tex:959–983`). -/
theorem distToOrthogonal_step4_exact_le {n : ℕ}
    {Qtilde Qtilde_asm : Matrix (Fin n) (Fin n) ℝ}
    {Vhat : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ}
    {Uhat : Matrix (Fin (n / 2)) (Fin (n / 2)) ℝ}
    (hQtilde : Qtilde ∈ orthogonalGroup (Fin n) ℝ)
    (e_sum : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n) :
    let Qhat_exact : Matrix (Fin n) (Fin n) ℝ :=
      (Qtilde_asm * evenOddPerm n * fromBlocks Vhat 0 0 Uhat).submatrix id e_sum.symm
    distToOrthogonal Qhat_exact ≤ ‖Qtilde_asm - Qtilde‖ +
      (1 + ‖Qtilde_asm - Qtilde‖) *
        Real.sqrt (distToOrthogonal Vhat ^ 2 + distToOrthogonal Uhat ^ 2) := by
  intro Qhat_exact
  obtain ⟨V, hV, hV_dist⟩ := exists_mem_orthogonalGroup_dist_eq Vhat
  obtain ⟨U, hU, hU_dist⟩ := exists_mem_orthogonalGroup_dist_eq Uhat
  let VU : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
    fromBlocks V 0 0 U
  have hVU : VU ∈ orthogonalGroup (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ := by
    rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
    simp [(mem_orthogonalGroup_iff _ _).mp hV, (mem_orthogonalGroup_iff _ _).mp hU, fromBlocks_one]
  let Q_orth : Matrix (Fin n) (Fin n) ℝ := (Qtilde * evenOddPerm n * VU).submatrix id e_sum.symm
  have hQ_orth : Q_orth ∈ orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff]
    have hprod : (Qtilde * evenOddPerm n * VU) * (Qtilde * evenOddPerm n * VU)ᵀ = 1 := by
      rw [transpose_mul, transpose_mul]
      calc Qtilde * evenOddPerm n * VU * (VUᵀ * ((evenOddPerm n)ᵀ * Qtildeᵀ))
          = Qtilde * (evenOddPerm n * (VU * VUᵀ) * (evenOddPerm n)ᵀ) * Qtildeᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [(mem_orthogonalGroup_iff _ _).mp hVU, Matrix.mul_one,
              evenOddPerm_mul_transpose, Matrix.mul_one, (mem_orthogonalGroup_iff _ _).mp hQtilde]
    ext i j
    simpa [Q_orth, Matrix.mul_apply, transpose_apply, ← Equiv.sum_comp e_sum.symm] using
      congrFun (congrFun hprod i) j
  let D := fromBlocks (Vhat - V) 0 0 (Uhat - U)
  have hsplit : Qhat_exact - Q_orth =
      ((Qtilde_asm - Qtilde) * evenOddPerm n * VU +
        Qtilde_asm * evenOddPerm n * D).submatrix id e_sum.symm := by
    ext i j
    have hVU_diff : fromBlocks Vhat 0 0 Uhat - VU = D := by ext (a | a) (b | b) <;> simp [VU, D]
    have hmat : Qtilde_asm * evenOddPerm n * fromBlocks Vhat 0 0 Uhat -
        Qtilde * evenOddPerm n * VU =
        (Qtilde_asm - Qtilde) * evenOddPerm n * VU + Qtilde_asm * evenOddPerm n * D := by
      rw [← hVU_diff, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]; abel
    simpa [Qhat_exact, Q_orth] using congrFun (congrFun hmat i) (e_sum.symm j)
  have hterm1 : ‖(Qtilde_asm - Qtilde) * evenOddPerm n * VU‖ = ‖Qtilde_asm - Qtilde‖ := by
    rw [frobenius_norm_mul_orthogonal _ hVU, frobenius_norm_mul_evenOddPerm]
  have hD_norm : ‖D‖ = Real.sqrt (distToOrthogonal Vhat ^ 2 + distToOrthogonal Uhat ^ 2) := by
    rw [frobenius_norm_fromBlocks_diag, norm_sub_rev Vhat V, hV_dist, norm_sub_rev Uhat U, hU_dist]
  have hterm2 : ‖Qtilde_asm * evenOddPerm n * D‖ ≤ (1 + ‖Qtilde_asm - Qtilde‖) * ‖D‖ := by
    have hdecomp : Qtilde_asm * evenOddPerm n * D =
        Qtilde * evenOddPerm n * D + (Qtilde_asm - Qtilde) * evenOddPerm n * D := by
      simp only [Matrix.sub_mul]; abel
    calc ‖Qtilde_asm * evenOddPerm n * D‖ ≤
          ‖Qtilde * evenOddPerm n * D‖ + ‖(Qtilde_asm - Qtilde) * evenOddPerm n * D‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ ≤ ‖D‖ + ‖Qtilde_asm - Qtilde‖ * ‖D‖ := by
          gcongr
          · rw [Matrix.mul_assoc, frobenius_norm_orthogonal_mul hQtilde,
              frobenius_norm_evenOddPerm_mul]
          · rw [Matrix.mul_assoc]
            exact (frobenius_norm_mul_le _ _).trans (by rw [frobenius_norm_evenOddPerm_mul])
      _ = (1 + ‖Qtilde_asm - Qtilde‖) * ‖D‖ := by ring
  calc distToOrthogonal Qhat_exact ≤ ‖Qhat_exact - Q_orth‖ := distToOrthogonal_le_norm_sub hQ_orth
    _ = ‖(Qtilde_asm - Qtilde) * evenOddPerm n * VU + Qtilde_asm * evenOddPerm n * D‖ := by
        rw [hsplit]
        exact Matrix.frobenius_norm_submatrix_equiv _ (Equiv.refl (Fin n)) e_sum.symm
    _ ≤ ‖(Qtilde_asm - Qtilde) * evenOddPerm n * VU‖ + ‖Qtilde_asm * evenOddPerm n * D‖ :=
        norm_add_le _ _
    _ ≤ ‖Qtilde_asm - Qtilde‖ + (1 + ‖Qtilde_asm - Qtilde‖) * ‖D‖ := by linarith [hterm1, hterm2]
    _ = _ := by rw [hD_norm]

/-- Step 4 final product distance-to-orthogonality bound (`ELA9957.tex:984–987`). -/
theorem distToOrthogonal_step4_le {n : Type*} [Fintype n] [DecidableEq n]
    {Qhat Qhat_exact : Matrix n n ℝ} {δ_exact δ_prod : ℝ}
    (h1 : distToOrthogonal Qhat_exact ≤ δ_exact) (h2 : ‖Qhat - Qhat_exact‖ ≤ δ_prod) :
    distToOrthogonal Qhat ≤ δ_exact + δ_prod :=
  (distToOrthogonal_lipschitz Qhat Qhat_exact).trans (add_le_add h1 h2)

/-- Exact skew-symmetric Step 4 residual matrix `Δ₂Ωhat` (`ELA9957.tex:988–1001`). -/
def step4SkewError {n : ℕ}
    (ΔΩhat Qtilde Qtilde_asm : Matrix (Fin n) (Fin n) ℝ)
    (Btilde ΔBtilde SigmaHat : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ)
    (Qhat Qhat_exact : Matrix (Fin n) (Fin n) ℝ)
    (e_sum : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  let P := evenOddPerm n
  let M : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
    fromBlocks 0 (-Btildeᵀ) Btilde 0
  let ΔM : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
    fromBlocks 0 (-ΔBtildeᵀ) ΔBtilde 0
  let S_sig : Matrix (Fin n) (Fin n) ℝ :=
    (fromBlocks (0 : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ)
      (-SigmaHatᵀ) SigmaHat 0).submatrix e_sum.symm e_sum.symm
  let D₁ := Qtilde_asm - Qtilde
  let D₂ := Qhat - Qhat_exact
  ΔΩhat + (Qtilde * P) * ΔM * (Qtilde * P)ᵀ +
    (D₁ * P) * M * (Qtilde * P)ᵀ + (Qtilde * P) * M * (D₁ * P)ᵀ + (D₁ * P) * M * (D₁ * P)ᵀ +
    (D₁ * P) * ΔM * (Qtilde * P)ᵀ + (Qtilde * P) * ΔM * (D₁ * P)ᵀ + (D₁ * P) * ΔM * (D₁ * P)ᵀ +
    D₂ * S_sig * Qhatᵀ + Qhat * S_sig * D₂ᵀ - D₂ * S_sig * D₂ᵀ

/-- Definitional expansion of `step4SkewError`. -/
theorem step4SkewError_def {n : ℕ}
    (ΔΩhat Qtilde Qtilde_asm : Matrix (Fin n) (Fin n) ℝ)
    (Btilde ΔBtilde SigmaHat : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ)
    (Qhat Qhat_exact : Matrix (Fin n) (Fin n) ℝ)
    (e_sum : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n) :
    step4SkewError ΔΩhat Qtilde Qtilde_asm Btilde ΔBtilde SigmaHat Qhat Qhat_exact e_sum =
      let P := evenOddPerm n
      let M := fromBlocks (0 : Matrix _ _ ℝ) (-Btildeᵀ) Btilde 0
      let ΔM := fromBlocks (0 : Matrix _ _ ℝ) (-ΔBtildeᵀ) ΔBtilde 0
      let S_sig :=
        (fromBlocks (0 : Matrix _ _ ℝ) (-SigmaHatᵀ) SigmaHat 0).submatrix e_sum.symm e_sum.symm
      let D₁ := Qtilde_asm - Qtilde
      let D₂ := Qhat - Qhat_exact
      ΔΩhat + (Qtilde * P) * ΔM * (Qtilde * P)ᵀ +
        (D₁ * P) * M * (Qtilde * P)ᵀ + (Qtilde * P) * M * (D₁ * P)ᵀ +
        (D₁ * P) * M * (D₁ * P)ᵀ +
        (D₁ * P) * ΔM * (Qtilde * P)ᵀ + (Qtilde * P) * ΔM * (D₁ * P)ᵀ +
        (D₁ * P) * ΔM * (D₁ * P)ᵀ +
        D₂ * S_sig * Qhatᵀ + Qhat * S_sig * D₂ᵀ - D₂ * S_sig * D₂ᵀ := by rfl

private lemma fromBlocks_skew_transpose {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) :
    (fromBlocks (0 : Matrix (Fin b) (Fin b) ℝ) (-Xᵀ) X 0)ᵀ =
      -fromBlocks (0 : Matrix (Fin b) (Fin b) ℝ) (-Xᵀ) X 0 := by
  ext (i | i) (j | j) <;> simp

/-- `step4SkewError` is exactly skew-symmetric whenever `ΔΩhat` is skew-symmetric. -/
theorem step4SkewError_skew {n : ℕ}
    {ΔΩhat Qtilde Qtilde_asm : Matrix (Fin n) (Fin n) ℝ} (hΔ : ΔΩhatᵀ = -ΔΩhat)
    (Btilde ΔBtilde SigmaHat : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ)
    (Qhat Qhat_exact : Matrix (Fin n) (Fin n) ℝ)
    (e_sum : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n) :
    (step4SkewError ΔΩhat Qtilde Qtilde_asm Btilde ΔBtilde SigmaHat Qhat Qhat_exact e_sum)ᵀ =
      -step4SkewError ΔΩhat Qtilde Qtilde_asm Btilde ΔBtilde SigmaHat Qhat Qhat_exact e_sum := by
  have hMT := fromBlocks_skew_transpose Btilde
  have hΔMT := fromBlocks_skew_transpose ΔBtilde
  have hST : ((fromBlocks (0 : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ)
      (-SigmaHatᵀ) SigmaHat 0).submatrix e_sum.symm e_sum.symm)ᵀ =
      -(fromBlocks (0 : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ)
        (-SigmaHatᵀ) SigmaHat 0).submatrix e_sum.symm e_sum.symm := by
    rw [transpose_submatrix, fromBlocks_skew_transpose]; rfl
  rw [step4SkewError_def]
  dsimp only
  simp only [transpose_sub, transpose_add, transpose_mul, transpose_transpose, hΔ, hMT, hΔMT, hST,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- Exact algebraic Step 4 residual identity (`eq:stable_skew_EVP`, `ELA9957.tex:989–1008`):
`Ωhat + Δ₂Ωhat = Qhat * S_Σ * Qhatᵀ`. -/
theorem step4_skew_residual_eq {n : ℕ}
    {Ωhat ΔΩhat Qtilde Qtilde_asm : Matrix (Fin n) (Fin n) ℝ}
    {Btilde ΔBtilde : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ}
    {Vhat : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ}
    {Uhat : Matrix (Fin (n / 2)) (Fin (n / 2)) ℝ}
    {SigmaHat : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ}
    (Qhat : Matrix (Fin n) (Fin n) ℝ)
    (e_sum : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n)
    (hstep2 : Ωhat + ΔΩhat =
      Qtilde * evenOddPerm n * fromBlocks 0 (-Btildeᵀ) Btilde 0 *
        (evenOddPerm n)ᵀ * Qtildeᵀ)
    (hstep3 : Btilde + ΔBtilde = Uhat * SigmaHat * Vhatᵀ) :
    let Qhat_exact : Matrix (Fin n) (Fin n) ℝ :=
      (Qtilde_asm * evenOddPerm n * fromBlocks Vhat 0 0 Uhat).submatrix id e_sum.symm
    let S_sig : Matrix (Fin n) (Fin n) ℝ :=
      (fromBlocks (0 : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ)
        (-SigmaHatᵀ) SigmaHat 0).submatrix e_sum.symm e_sum.symm
    Ωhat + step4SkewError ΔΩhat Qtilde Qtilde_asm Btilde ΔBtilde SigmaHat Qhat Qhat_exact e_sum =
      Qhat * S_sig * Qhatᵀ := by
  intro Qhat_exact S_sig
  let P := evenOddPerm n
  let M : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
    fromBlocks 0 (-Btildeᵀ) Btilde 0
  let ΔM : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
    fromBlocks 0 (-ΔBtildeᵀ) ΔBtilde 0
  let S_sig0 : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
    fromBlocks 0 (-SigmaHatᵀ) SigmaHat 0
  have hQtilde_svd : fromBlocks Vhat 0 0 Uhat * S_sig0 * (fromBlocks Vhat 0 0 Uhat)ᵀ = M + ΔM := by
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [M, ΔM, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul]
    ext (i | i) (j | j)
    · simp
    · have hT := congrArg Matrix.transpose hstep3
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose] at hT
      have h1 := congrArg Neg.neg (congrFun (congrFun hT i) j)
      simpa [Matrix.mul_assoc, add_comm] using h1.symm
    · simpa using (congrFun (congrFun hstep3 i) j).symm
    · simp
  have hM_conj : (Qtilde_asm * P) * (M + ΔM) * (Qtilde_asm * P)ᵀ =
      Qhat_exact * S_sig * Qhat_exactᵀ := by
    let QP := Qtilde_asm * P
    let B := QP * fromBlocks Vhat 0 0 Uhat
    have hQ : Qhat_exact = B.submatrix id e_sum.symm := rfl
    have hS : S_sig = S_sig0.submatrix e_sum.symm e_sum.symm := rfl
    have h1 : Qhat_exact * S_sig = (B * S_sig0).submatrix id e_sum.symm := by
      ext i j
      simp only [hQ, hS, Matrix.mul_apply, submatrix_apply, id_eq]
      exact Equiv.sum_comp e_sum.symm (fun x ↦ B i x * S_sig0 x (e_sum.symm j))
    have hreind : Qhat_exact * S_sig * Qhat_exactᵀ = B * S_sig0 * Bᵀ := by
      rw [h1]; ext i j
      simp only [hQ, Matrix.mul_apply, submatrix_apply, id_eq, transpose_apply]
      exact Fintype.sum_equiv e_sum.symm _ _ fun _ ↦ rfl
    rw [hreind, ← hQtilde_svd]; simp only [B, QP, transpose_mul, Matrix.mul_assoc]
  have hsplit_X : ∀ X : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2))
      (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ,
      (Qtilde_asm * P) * X * (Qtilde_asm * P)ᵀ =
      (Qtilde * P) * X * (Qtilde * P)ᵀ + ((Qtilde_asm - Qtilde) * P) * X * (Qtilde * P)ᵀ +
      (Qtilde * P) * X * ((Qtilde_asm - Qtilde) * P)ᵀ +
      ((Qtilde_asm - Qtilde) * P) * X * ((Qtilde_asm - Qtilde) * P)ᵀ := fun X ↦ by
    have hq : Qtilde_asm = Qtilde + (Qtilde_asm - Qtilde) := by abel
    conv_lhs => rw [hq]
    simp only [Matrix.add_mul, Matrix.mul_add, transpose_add]; abel
  have hS_split : Qhat * S_sig * Qhatᵀ - Qhat_exact * S_sig * Qhat_exactᵀ =
      (Qhat - Qhat_exact) * S_sig * Qhatᵀ + Qhat * S_sig * (Qhat - Qhat_exact)ᵀ -
        (Qhat - Qhat_exact) * S_sig * (Qhat - Qhat_exact)ᵀ := by
    have hq : Qhat_exact = Qhat - (Qhat - Qhat_exact) := by abel
    conv_lhs => rhs; rw [hq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, transpose_sub]; abel
  have hstep2' : Ωhat + ΔΩhat = (Qtilde * P) * M * (Qtilde * P)ᵀ := by
    simpa [P, M, transpose_mul, Matrix.mul_assoc] using hstep2
  have htotal : Ωhat + step4SkewError ΔΩhat Qtilde Qtilde_asm Btilde ΔBtilde SigmaHat Qhat
      Qhat_exact e_sum =
      (Qtilde_asm * P) * (M + ΔM) * (Qtilde_asm * P)ᵀ +
        (Qhat * S_sig * Qhatᵀ - Qhat_exact * S_sig * Qhat_exactᵀ) := by
    rw [step4SkewError_def]
    dsimp only
    rw [Matrix.mul_add, Matrix.add_mul, hsplit_X M, hsplit_X ΔM, hS_split, ← hstep2']
    dsimp only [P, M, ΔM, S_sig]
    abel
  rw [htotal, hM_conj]; abel

private lemma norm_step4_perm_quad {n : ℕ} {Qtilde A₁ : Matrix (Fin n) (Fin n) ℝ}
    (hQtilde : Qtilde ∈ orthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ) :
    let P := evenOddPerm n
    ‖(A₁ * P) * X * (Qtilde * P)ᵀ + (Qtilde * P) * X * (A₁ * P)ᵀ +
        (A₁ * P) * X * (A₁ * P)ᵀ‖ ≤ ‖X‖ * (2 * ‖A₁‖ + ‖A₁‖ ^ 2) := by
  intro P
  have hQT : Qtildeᵀ ∈ orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' _ _).mp hQtilde
  have hL : ∀ Y, ‖(A₁ * P) * Y * (Qtilde * P)ᵀ‖ ≤ ‖A₁‖ * ‖Y‖ := fun Y ↦ by
    rw [transpose_mul, ← Matrix.mul_assoc ((A₁ * P) * Y) Pᵀ Qtildeᵀ,
      frobenius_norm_mul_orthogonal _ hQT, frobenius_norm_mul_evenOddPerm_transpose,
      Matrix.mul_assoc]
    exact (frobenius_norm_mul_le _ _).trans (by rw [frobenius_norm_evenOddPerm_mul])
  have hR : ‖(Qtilde * P) * X * (A₁ * P)ᵀ‖ ≤ ‖A₁‖ * ‖X‖ := by
    rw [← frobenius_norm_transpose ((Qtilde * P) * X * (A₁ * P)ᵀ), transpose_mul,
      transpose_transpose, transpose_mul, ← Matrix.mul_assoc (A₁ * P)]
    exact (hL Xᵀ).trans (by rw [frobenius_norm_transpose])
  have hB : ‖(A₁ * P) * X * (A₁ * P)ᵀ‖ ≤ ‖A₁‖ ^ 2 * ‖X‖ := by
    calc ‖(A₁ * P) * X * (A₁ * P)ᵀ‖ ≤ ‖(A₁ * P) * X‖ * ‖(A₁ * P)ᵀ‖ := frobenius_norm_mul_le _ _
      _ = ‖A₁ * (P * X)‖ * ‖A₁ * P‖ := by rw [frobenius_norm_transpose, Matrix.mul_assoc]
      _ ≤ (‖A₁‖ * ‖P * X‖) * ‖A₁ * P‖ := by gcongr; exact frobenius_norm_mul_le _ _
      _ = ‖A₁‖ ^ 2 * ‖X‖ := by
          rw [frobenius_norm_evenOddPerm_mul, frobenius_norm_mul_evenOddPerm]; ring
  calc _ ≤ ‖(A₁ * P) * X * (Qtilde * P)ᵀ + (Qtilde * P) * X * (A₁ * P)ᵀ‖ +
          ‖(A₁ * P) * X * (A₁ * P)ᵀ‖ := norm_add_le _ _
    _ ≤ (‖(A₁ * P) * X * (Qtilde * P)ᵀ‖ + ‖(Qtilde * P) * X * (A₁ * P)ᵀ‖) +
          ‖(A₁ * P) * X * (A₁ * P)ᵀ‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖A₁‖ * ‖X‖ + ‖A₁‖ * ‖X‖ + ‖A₁‖ ^ 2 * ‖X‖ := by gcongr; exact hL X
    _ = ‖X‖ * (2 * ‖A₁‖ + ‖A₁‖ ^ 2) := by ring

/-- Frobenius-norm bound for `step4SkewError` (`eq:stable_skew_EVP`, `ELA9957.tex:1003–1008`). -/
theorem step4_skew_residual_norm_le {n : ℕ}
    {ΔΩhat Qtilde Qtilde_asm : Matrix (Fin n) (Fin n) ℝ}
    (hQtilde : Qtilde ∈ orthogonalGroup (Fin n) ℝ)
    (Btilde ΔBtilde SigmaHat : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ)
    (Qhat Qhat_exact : Matrix (Fin n) (Fin n) ℝ)
    (e_sum : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n) :
    let D₁ := ‖Qtilde_asm - Qtilde‖
    let D₂ := ‖Qhat - Qhat_exact‖
    ‖step4SkewError ΔΩhat Qtilde Qtilde_asm Btilde ΔBtilde SigmaHat Qhat Qhat_exact e_sum‖ ≤
      ‖ΔΩhat‖ + Real.sqrt 2 * ‖ΔBtilde‖ * (1 + D₁) ^ 2 +
      Real.sqrt 2 * ‖Btilde‖ * (2 * D₁ + D₁ ^ 2) +
      Real.sqrt 2 * ‖SigmaHat‖ * (2 * ‖Qhat‖ * D₂ + D₂ ^ 2) := by
  intro D₁ D₂
  let P := evenOddPerm n
  let M : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
    fromBlocks 0 (-Btildeᵀ) Btilde 0
  let ΔM : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
    fromBlocks 0 (-ΔBtildeᵀ) ΔBtilde 0
  let S_sig : Matrix (Fin n) (Fin n) ℝ :=
    (fromBlocks 0 (-SigmaHatᵀ) SigmaHat 0).submatrix e_sum.symm e_sum.symm
  let A₁ := Qtilde_asm - Qtilde
  let A₂ := Qhat - Qhat_exact
  have hQT : Qtildeᵀ ∈ orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' _ _).mp hQtilde
  have hQP_conj : ‖(Qtilde * P) * ΔM * (Qtilde * P)ᵀ‖ = ‖ΔM‖ := by
    rw [transpose_mul, Matrix.mul_assoc Qtilde P ΔM, Matrix.mul_assoc,
      frobenius_norm_orthogonal_mul hQtilde, ← Matrix.mul_assoc (P * ΔM) Pᵀ Qtildeᵀ,
      frobenius_norm_mul_orthogonal _ hQT, frobenius_norm_mul_evenOddPerm_transpose,
      frobenius_norm_evenOddPerm_mul]
  have hS_terms : ‖A₂ * S_sig * Qhatᵀ + Qhat * S_sig * A₂ᵀ - A₂ * S_sig * A₂ᵀ‖ ≤
      ‖S_sig‖ * (2 * ‖Qhat‖ * D₂ + D₂ ^ 2) := by
    have h8 : ‖A₂ * S_sig * Qhatᵀ‖ ≤ D₂ * ‖S_sig‖ * ‖Qhat‖ :=
      (frobenius_norm_mul_le _ _).trans (by
        rw [frobenius_norm_transpose]; gcongr; exact frobenius_norm_mul_le _ _)
    have h9 : ‖Qhat * S_sig * A₂ᵀ‖ ≤ ‖Qhat‖ * ‖S_sig‖ * D₂ :=
      (frobenius_norm_mul_le _ _).trans (by
        rw [frobenius_norm_transpose]; gcongr; exact frobenius_norm_mul_le _ _)
    have h10 : ‖A₂ * S_sig * A₂ᵀ‖ ≤ D₂ ^ 2 * ‖S_sig‖ :=
      (frobenius_norm_mul_le _ _).trans (by
        rw [frobenius_norm_transpose]
        calc ‖A₂ * S_sig‖ * ‖A₂‖ ≤ (D₂ * ‖S_sig‖) * D₂ := by
              gcongr; exact frobenius_norm_mul_le _ _
          _ = D₂ ^ 2 * ‖S_sig‖ := by ring)
    calc _ ≤ ‖A₂ * S_sig * Qhatᵀ + Qhat * S_sig * A₂ᵀ‖ + ‖A₂ * S_sig * A₂ᵀ‖ := norm_sub_le _ _
      _ ≤ ‖A₂ * S_sig * Qhatᵀ‖ + ‖Qhat * S_sig * A₂ᵀ‖ + ‖A₂ * S_sig * A₂ᵀ‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖S_sig‖ * (2 * ‖Qhat‖ * D₂ + D₂ ^ 2) := by linarith
  have hgrp : step4SkewError ΔΩhat Qtilde Qtilde_asm Btilde ΔBtilde SigmaHat Qhat Qhat_exact e_sum =
      (ΔΩhat + (Qtilde * P) * ΔM * (Qtilde * P)ᵀ) +
      ((A₁ * P) * M * (Qtilde * P)ᵀ + (Qtilde * P) * M * (A₁ * P)ᵀ +
        (A₁ * P) * M * (A₁ * P)ᵀ) +
      ((A₁ * P) * ΔM * (Qtilde * P)ᵀ + (Qtilde * P) * ΔM * (A₁ * P)ᵀ +
        (A₁ * P) * ΔM * (A₁ * P)ᵀ) +
      (A₂ * S_sig * Qhatᵀ + Qhat * S_sig * A₂ᵀ - A₂ * S_sig * A₂ᵀ) := by
    rw [step4SkewError_def]; dsimp only [P, M, ΔM, S_sig, A₁, A₂]; abel
  rw [hgrp]
  have h1 := norm_add_le ΔΩhat ((Qtilde * P) * ΔM * (Qtilde * P)ᵀ)
  have h2 := norm_step4_perm_quad hQtilde (A₁ := A₁) M
  have h3 := norm_step4_perm_quad hQtilde (A₁ := A₁) ΔM
  have htri : ∀ a b c d : Matrix (Fin n) (Fin n) ℝ,
      ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦ by
    calc ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ (‖a + b‖ + ‖c‖) + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (‖a‖ + ‖b‖ + ‖c‖) + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by ring
  calc ‖_‖ ≤ _ := htri _ _ _ _
    _ ≤ (‖ΔΩhat‖ + ‖ΔM‖) + ‖M‖ * (2 * D₁ + D₁ ^ 2) + ‖ΔM‖ * (2 * D₁ + D₁ ^ 2) +
        ‖S_sig‖ * (2 * ‖Qhat‖ * D₂ + D₂ ^ 2) := by linarith [h1, h2, h3, hQP_conj, hS_terms]
    _ = _ := by
        rw [Matrix.frobenius_norm_submatrix_equiv _ e_sum.symm e_sum.symm,
          frobenius_norm_fromBlocks_skew Btilde, frobenius_norm_fromBlocks_skew ΔBtilde,
          frobenius_norm_fromBlocks_skew SigmaHat]
        ring

end StepsTwoToFour

end Papers.arxiv_2410_12421
