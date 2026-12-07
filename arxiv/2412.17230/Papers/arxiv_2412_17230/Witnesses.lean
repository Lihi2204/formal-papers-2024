module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Guo, Xiushan Jiang, Weihai Zhang,
   "Model-free stochastic linear quadratic design by semidefinite programming",
   arXiv:2412.17230, https://arxiv.org/abs/2412.17230. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ZeroOrderHold
public import Papers.arxiv_2412_17230.DualSDP
public import Papers.arxiv_2412_17230.StochasticSystem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef

/-!
# Simulation Systems and Counterexample Witnesses for Discounted SLQ SDP

Formalization of the Section 5 benchmark systems and concrete counterexample witnesses on genuine
intended-domain carriers for Guo–Jiang–Zhang (`arXiv:2412.17230`), under standard Lean axioms:

1. **Section 5.2 (Example 2 — 4D unstable system)**: open-loop instability (`ex2A_not_isMSS`,
   `ex2A_not_isSchurStable`), stabilizability, cycle-Laplacian coercivity (`ex2Q_ge_one`,
   `ex2Q_posDef`), detectability, canonical `Assumption1`, and closed-loop admissibility of
   `discountedLStar` (`ex2_isAdmissibleGain_discountedLStar`).
2. **Section 5.1 (Example 1 — 6D turbocharged diesel engine)**: zero-order-hold discretization via
   `Dynamics.zohStateMat` and `Dynamics.zohInputMat` at sampling period $T = 0.1$, cost positivity,
   detectability, and canonical `Assumption1` realization.
3. **Source discrepancy counterexamples (Errata 1–7)**:
   - *Erratum 1 (Lemma 1(iii) necessity & zero division)*: `erratum1_lemma1_necessity_fin_two`
     (nilpotent MSS `A` violating the fixed-$r$ ratio inequality) and `erratum1_lemma1_zero_matrix`
     ($A = 0 \implies \lambda_{\max}(A^\top S A) = 0$).
   - *Erratum 2 (fixed-$r$ DARE gain outside $\mathcal{L}$)*:
     `erratum2_discountedLStar_not_admissible_fin_one`.
   - *Erratum 3 (Problem 2 $S \succ 0$ infeasibility)*: `erratum3_fromRows_conj_not_posDef`,
     `erratum3_problem2_posDef_infeasible`, and `erratum3_problem2_infeasible_fin_one`.
   - *Erratum 4 (Theorem 1 Situation 2 $\bar{F}_{22}$ perturbation)*:
     `erratum4_situation2_perturbation_fails_fin_one` and
     `erratum4_situation2_perturbation_fails_posDef_fin_one`.
   - *Erratum 5 & Erratum 6 (Problem 4 missing $F_{22} \succ 0$ & Theorem 2 non-uniqueness)*:
     `erratum5_problem4_singular_optimal_fin_one` and `erratum6_problem3_nonunique_fin_one`.
   - *Erratum 7 (Section 4 cross-term & Theorem 3 / Problem 5 averaged LMI)*:
     `erratum7_off_diagonal_crossterm_fin_one`,
     `erratum7_off_diagonal_crossterm_assumption1_fin_one`,
     and `erratum7_averaged_l2_counterexample_fin_one`.

## Main declarations

- Example 2: `ex2A`, `ex2B`, `ex2Q`, `ex2R`, `ex2r`, `ex2Mu₀`, `ex2Mu₀_def`, `ex2Sigma₀`,
  `ex2Sigma`, `ex2A_not_isSchurStable`, `ex2A_not_isMSS`, `ex2_isStabilizable`, `ex2Q_ge_one`,
  `ex2Q_posDef`, `ex2_isDetectable`, `ex2_assumption1`, `ex2_isAdmissibleGain_discountedLStar`.
- Example 1: `ex1Ac`, `ex1Bc`, `ex1A`, `ex1B`, `ex1Q`, `ex1R`, `ex1r`, `ex1Mu₀`, `ex1Mu₀_def`,
  `ex1Sigma₀`, `ex1Sigma`, `ex1Q_posDef`, `ex1R_posDef`, `ex1_isDetectable`, `ex1_assumption1`.
- Errata witnesses: `erratum1_lemma1_necessity_fin_two`, `erratum1_lemma1_zero_matrix`,
  `erratum2_discountedLStar_not_admissible_fin_one`, `erratum3_fromRows_conj_not_posDef`,
  `erratum3_problem2_posDef_infeasible`, `erratum3_problem2_infeasible_fin_one`,
  `erratum4_situation2_perturbation_fails_fin_one`,
  `erratum4_situation2_perturbation_fails_posDef_fin_one`,
  `erratum5_problem4_singular_optimal_fin_one`, `erratum6_problem3_nonunique_fin_one`,
  `erratum7_off_diagonal_crossterm_fin_one`, `erratum7_off_diagonal_crossterm_assumption1_fin_one`,
  `witnessBlockDiag`, `witnessProblem5AvgLMI`, `witnessProblem5BlockLMI`,
  `erratum7_averaged_l2_counterexample_fin_one`.

## Source correspondence

Formalizes Section 5.1, Section 5.2, and all seven counterexamples in
`README.md#formalization-notes` for
`arXiv:2412.17230v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder

namespace Papers.arxiv_2412_17230

/-! ### Private matrix, eigenvalue, and quadratic-form helpers -/

section PrivateHelpers

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma posSemidef_of_isSymm_of_forall_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posDef_of_isSymm_of_forall_pos {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) :
    S.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by
    simpa using h x hx

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma smul_transpose_mul_smul {n m : Type*} [Fintype n] (c : ℝ)
    (X : Matrix n m ℝ) (P : Matrix n n ℝ) {k : Type*} (Y : Matrix n k ℝ) :
    (c • X)ᵀ * P * (c • Y) = (c * c) • (Xᵀ * P * Y) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma trace_mul_vecMulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    (M * Matrix.vecMulVec x x).trace = x ⬝ᵥ (M *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_self_pos {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma eigenvalues₀_diagonal_fin_two_of_le {a b : ℝ} (hab : a ≤ b) :
    (Matrix.isHermitian_diagonal ![a, b]).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = b ∧
      (Matrix.isHermitian_diagonal ![a, b]).eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = a := by
  set hH := Matrix.isHermitian_diagonal ![a, b]
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hDe₀ : inner ℝ e₀ ((Matrix.diagonal ![a, b]).toEuclideanLin e₀) = a := by
    rw [real_inner_comm]
    simpa [e₀, Fin.sum_univ_two] using
      Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) ![a, b] e₀
  have hDe₁ : inner ℝ e₁ ((Matrix.diagonal ![a, b]).toEuclideanLin e₁) = b := by
    rw [real_inner_comm]
    simpa [e₁, Fin.sum_univ_two] using
      Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) ![a, b] e₁
  have h0_le : hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ b :=
    Matrix.eigenvalues₀_zero_diagonal_le (fun i ↦ by fin_cases i <;> simp [hab])
  have hb_le : b ≤ hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hup := hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₁
    rw [hDe₁, he₁_norm, one_pow, mul_one] at hup; exact hup
  have ha_le : a ≤ hH.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    Matrix.le_eigenvalues₀_last_diagonal (fun i ↦ by fin_cases i <;> simp [hab])
  have h1_le : hH.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ a := by
    have hlo := hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₀
    rw [hDe₀, he₀_norm, one_pow, mul_one] at hlo; exact hlo
  exact ⟨le_antisymm h0_le hb_le, le_antisymm h1_le ha_le⟩

private lemma conj_fromCols_fromRows_one {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) (L : Matrix m n ℝ) :
    (Matrix.fromRows 1 L)ᵀ * ((Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B) *
        Matrix.fromRows 1 L = (A + B * L)ᵀ * P * (A + B * L) := by
  have h1 : Matrix.fromCols A B * Matrix.fromRows 1 L = A + B * L := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one]
  have h2 : (Matrix.fromRows 1 L)ᵀ * (Matrix.fromCols A B)ᵀ = (A + B * L)ᵀ := by
    rw [← h1, Matrix.transpose_mul]
  calc (Matrix.fromRows 1 L)ᵀ * ((Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B) *
        Matrix.fromRows 1 L
    _ = ((Matrix.fromRows 1 L)ᵀ * (Matrix.fromCols A B)ᵀ) * P *
          (Matrix.fromCols A B * Matrix.fromRows 1 L) := by simp only [Matrix.mul_assoc]
    _ = (A + B * L)ᵀ * P * (A + B * L) := by rw [h1, h2]

private lemma steinLinearMap_discountedPStar_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) :
    let Lstar := discountedLStar A B Q R r
    Matrix.steinLinearMap (√r • (A + B * Lstar)) (discountedPStar A B Q R r) =
      Q + Lstarᵀ * R * Lstar := by
  intro Lstar
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab hr_icc
  have hP_symm : (discountedPStar A B Q R r).IsSymm := hP_psd.isHermitian.isSymm
  have hH_symm := discountedHStar_isSymm A B r hQ.isHermitian.isSymm hR.isHermitian.isSymm hP_symm
  have hH22 := discountedHStar₂₂_posDef A B Q hR hr.1.le hP_psd
  let J := Matrix.fromRows (1 : Matrix n n ℝ) Lstar
  have hJ_H_J : Jᵀ * discountedHStar A B Q R r * J = discountedPStar A B Q R r := by
    rw [show J = Matrix.fromRows 1 (-(discountedHStar A B Q R r).toBlocks₂₂⁻¹ *
        (discountedHStar A B Q R r).toBlocks₁₂ᵀ) from by
      dsimp only [J]; rw [← discountedLStar_eq_neg_inv_mul_transpose A B Q R r hP_symm],
      schurElim_eq_fromRows_one_gain hH_symm hH22, schurElim_def]
    exact discountedHStar_schur_eq_discountedPStar hQ hR hstab hr_icc
  have hbell := congrArg (fun X ↦ Jᵀ * X * J) (discountedHStar_bellman_eq_zero A B Q R r)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_zero,
    Matrix.zero_mul, ← augmentedWeightMatrix_def,
    fromRows_one_transpose_mul_augmentedWeightMatrix Q R Lstar, hJ_H_J,
    Matrix.mul_smul, Matrix.smul_mul, conj_fromCols_fromRows_one,
    ← show (√r • (A + B * Lstar))ᵀ * discountedPStar A B Q R r * (√r • (A + B * Lstar)) =
      r • ((A + B * Lstar)ᵀ * discountedPStar A B Q R r * (A + B * Lstar)) by
      rw [smul_transpose_mul_smul, Real.mul_self_sqrt hr.1.le]] at hbell
  have hneg := congrArg (-·) hbell
  rw [neg_zero] at hneg; rw [Matrix.steinLinearMap_apply]
  exact eq_of_sub_eq_zero (by rw [← hneg]; abel)

private lemma posSemidef_iff_neg_le_zero {ι : Type*} (Z : Matrix ι ι ℝ) :
    Z.PosSemidef ↔ -Z ≤ 0 := by
  rw [Matrix.le_iff, zero_sub, neg_neg]

end PrivateHelpers

/-! ### 1. Four-Dimensional Unstable Benchmark System (Section 5.2, Example 2) -/

section Example2

/-- Open-loop unstable $4 \times 4$ state transition matrix for the four-dimensional numerical
benchmark. -/
@[expose] noncomputable def ex2A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0.3, 0.4, 0.2, 0.2;
     0.2, 0.3, 0.3, 0.2;
     0.2, 0.2, 0.4, 0.4;
     0.4, 0.2, 0.2, 0.4]

/-- Definitional formula for `ex2A`. -/
theorem ex2A_def :
    ex2A = !![0.3, 0.4, 0.2, 0.2; 0.2, 0.3, 0.3, 0.2;
              0.2, 0.2, 0.4, 0.4; 0.4, 0.2, 0.2, 0.4] := rfl

/-- Input matrix $B = I_4$ for the four-dimensional numerical benchmark. -/
@[expose] def ex2B : Matrix (Fin 4) (Fin 4) ℝ := 1

/-- Definitional formula for `ex2B`. -/
theorem ex2B_def : ex2B = (1 : Matrix (Fin 4) (Fin 4) ℝ) := rfl

/-- State cost weight matrix for the four-dimensional numerical benchmark (identity plus the
$C_4$ cycle Laplacian). -/
@[expose] noncomputable def ex2Q : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3, -1, 0, -1; -1, 3, -1, 0; 0, -1, 3, -1; -1, 0, -1, 3]

/-- Definitional formula for `ex2Q`. -/
theorem ex2Q_def :
    ex2Q = !![3, -1, 0, -1; -1, 3, -1, 0; 0, -1, 3, -1; -1, 0, -1, 3] := rfl

/-- Control cost weight matrix $R = I_4$ for the four-dimensional numerical benchmark. -/
@[expose] def ex2R : Matrix (Fin 4) (Fin 4) ℝ := 1

/-- Definitional formula for `ex2R`. -/
theorem ex2R_def : ex2R = (1 : Matrix (Fin 4) (Fin 4) ℝ) := rfl

/-- Discount factor $r = 4 / 5$ for the four-dimensional numerical benchmark. -/
@[expose] noncomputable def ex2r : ℝ := 4 / 5

/-- Definitional formula for `ex2r`. -/
theorem ex2r_def : ex2r = 4 / 5 := rfl

/-- Initial-state mean vector $[1, 2, 3, 4]^\top$ for the four-dimensional numerical benchmark. -/
@[expose] def ex2Mu₀ : Fin 4 → ℝ := ![1, 2, 3, 4]

/-- Definitional formula for `ex2Mu₀`. -/
theorem ex2Mu₀_def : ex2Mu₀ = ![1, 2, 3, 4] := rfl

/-- Initial-state covariance matrix $5 I_4$ for the four-dimensional numerical benchmark. -/
@[expose] def ex2Sigma₀ : Matrix (Fin 4) (Fin 4) ℝ := (5 : ℝ) • 1

/-- Definitional formula for `ex2Sigma₀`. -/
theorem ex2Sigma₀_def : ex2Sigma₀ = (5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := rfl

/-- Additive noise covariance matrix $\frac{1}{100} I_4$ for the four-dimensional numerical
benchmark. -/
@[expose] noncomputable def ex2Sigma : Matrix (Fin 4) (Fin 4) ℝ := (1 / 100 : ℝ) • 1

/-- Definitional formula for `ex2Sigma`. -/
theorem ex2Sigma_def : ex2Sigma = (1 / 100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := rfl

/-- Entrywise evaluation of `ex2A`. -/
@[simp, grind =] lemma ex2A_apply (i j : Fin 4) :
    ex2A i j = !![0.3, 0.4, 0.2, 0.2; 0.2, 0.3, 0.3, 0.2;
      0.2, 0.2, 0.4, 0.4; 0.4, 0.2, 0.2, 0.4] i j := rfl

/-- The open-loop transition matrix `ex2A` is not Schur stable because every row sum is at least
`1`, forcing `((ex2A ^ k) *ᵥ ones) i ≥ 1` for all `k`. -/
theorem ex2A_not_isSchurStable : ¬ ex2A.IsSchurStable := by
  intro hstab
  have hnonneg : ∀ i j : Fin 4, 0 ≤ ex2A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hrow : ∀ i : Fin 4, 1 ≤ ∑ j : Fin 4, ex2A i j := fun i ↦ by
    fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  let ones : Fin 4 → ℝ := fun _ ↦ 1
  have hpow_ge : ∀ (k : ℕ) (i : Fin 4), 1 ≤ ((ex2A ^ k) *ᵥ ones) i := fun k ↦ by
    induction k with
    | zero => intro i; simp [ones]
    | succ k ih =>
      intro i; rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      calc (1 : ℝ) ≤ ∑ j : Fin 4, ex2A i j := hrow i
        _ = ∑ j : Fin 4, ex2A i j * 1 := by simp
        _ ≤ ∑ j : Fin 4, ex2A i j * ((ex2A ^ k) *ᵥ ones) j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hnonneg i j)
  have hcont : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ (M *ᵥ ones) 0) := by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto'
    (by simpa only [Function.comp_def, Matrix.zero_mulVec, Pi.zero_apply] using
      (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hstab)) (fun k ↦ hpow_ge k 0)
  norm_num at hle0

/-- The unforced four-dimensional benchmark system is not mean-square stable. -/
theorem ex2A_not_isMSS : ¬ IsMSS ex2A := by
  rw [isMSS_iff_isSchurStable]; exact ex2A_not_isSchurStable

/-- The four-dimensional benchmark pair `(ex2A, ex2B)` is stabilizable. -/
theorem ex2_isStabilizable : Matrix.IsStabilizable ex2A ex2B :=
  Matrix.isStabilizable_iff.mpr ⟨ex2A, by
    rw [ex2B_def, Matrix.one_mul, sub_self]; exact Matrix.isSchurStable_zero⟩

/-- Coercivity lower bound `(ex2Q - 1).PosSemidef` via the cyclic sum-of-squares identity. -/
theorem ex2Q_ge_one : (ex2Q - 1).PosSemidef := by
  refine posSemidef_of_isSymm_of_forall_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [ex2Q]) fun x ↦ ?_
  rw [show x ⬝ᵥ ((ex2Q - 1) *ᵥ x) =
      (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2 + (x 3 - x 0) ^ 2 from by
    simp [dotProduct, Matrix.mulVec, ex2Q, Fin.sum_univ_four]; ring]
  positivity

/-- Positive definiteness of `ex2Q`. -/
theorem ex2Q_posDef : ex2Q.PosDef :=
  Matrix.posDef_of_posDef_of_posSemidef_sub Matrix.PosDef.one ex2Q_ge_one

/-- Positive definiteness of `ex2R`. -/
theorem ex2R_posDef : ex2R.PosDef := Matrix.PosDef.one

/-- Positive definiteness of `ex2Sigma₀`. -/
theorem ex2Sigma₀_posDef : ex2Sigma₀.PosDef := Matrix.PosDef.one.smul (by norm_num)

/-- Positive semidefiniteness of `ex2Sigma`. -/
theorem ex2Sigma_posSemidef : ex2Sigma.PosSemidef :=
  Matrix.PosDef.one.posSemidef.smul (by norm_num)

/-- Detectability of `(ex2A, CFC.sqrt ex2Q)`. -/
theorem ex2_isDetectable : Matrix.IsDetectable ex2A (CFC.sqrt ex2Q) :=
  isDetectable_cfc_sqrt_of_posDef ex2A ex2Q_posDef

/-- Canonical probability-space realization of the Gaussian assumptions for the four-dimensional
benchmark system. -/
theorem ex2_assumption1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 4 → ℝ) (w : ℕ → Ω → Fin 4 → ℝ),
      Assumption1 P ex2Mu₀ ex2Sigma₀ ex2Sigma x₀ w :=
  ⟨_, _, _, (canonicalAssumption1 ex2Mu₀ ex2Sigma₀_posDef ex2Sigma_posSemidef).1, _, _,
    (canonicalAssumption1 ex2Mu₀ ex2Sigma₀_posDef ex2Sigma_posSemidef).2⟩

/-- Closed-loop stability of the discounted DARE optimal feedback gain `discountedLStar` on the
four-dimensional unstable benchmark system at `r = 4 / 5`. -/
theorem ex2_isAdmissibleGain_discountedLStar :
    IsAdmissibleGain ex2A ex2B (discountedLStar ex2A ex2B ex2Q ex2R ex2r) := by
  have hr : ex2r ∈ Set.Ioc (0 : ℝ) 1 := by rw [ex2r_def]; norm_num
  have hQ_psd : ex2Q.PosSemidef := ex2Q_posDef.posSemidef
  let Pstar := discountedPStar ex2A ex2B ex2Q ex2R ex2r
  let Lstar := discountedLStar ex2A ex2B ex2Q ex2R ex2r
  let Acl := ex2A + ex2B * Lstar
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ_psd ex2R_posDef ex2_isStabilizable
    (Set.Ioc_subset_Icc_self hr)
  have hP_symm : Pstar.IsSymm := hP_psd.isHermitian.isSymm
  have hstein : Matrix.steinLinearMap (√ex2r • Acl) Pstar = ex2Q + Lstarᵀ * ex2R * Lstar :=
    steinLinearMap_discountedPStar_eq hr hQ_psd ex2R_posDef ex2_isStabilizable
  have hstein_eq : Pstar - ex2r • (Aclᵀ * Pstar * Acl) = ex2Q + Lstarᵀ * ex2R * Lstar := by
    rwa [Matrix.steinLinearMap_apply, smul_transpose_mul_smul, Real.mul_self_sqrt hr.1.le] at hstein
  have hP_ge_Q : (Pstar - ex2Q).PosSemidef := by
    rw [show Pstar - ex2Q = Lstarᵀ * ex2R * Lstar + ex2r • (Aclᵀ * Pstar * Acl) from by
      calc Pstar - ex2Q = (Pstar - ex2r • (Aclᵀ * Pstar * Acl) - ex2Q) +
              ex2r • (Aclᵀ * Pstar * Acl) := by abel
        _ = Lstarᵀ * ex2R * Lstar + ex2r • (Aclᵀ * Pstar * Acl) := by rw [hstein_eq]; abel]
    exact (posSemidef_transpose_mul_mul Lstar ex2R_posDef.posSemidef).add
      ((posSemidef_transpose_mul_mul Acl hP_psd).smul hr.1.le)
  have hP_pos : Pstar.PosDef := Matrix.posDef_of_posDef_of_posSemidef_sub ex2Q_posDef hP_ge_Q
  let L₀ : Matrix (Fin 4) (Fin 4) ℝ := -ex2A
  have hL₀_cl : ex2A + ex2B * L₀ = 0 := by simp [L₀, ex2B]
  have hL₀_adm : IsDiscountAdmissibleGain ex2A ex2B ex2r L₀ := by
    rw [isDiscountAdmissibleGain_iff, hL₀_cl, smul_zero]; exact Matrix.isSchurStable_zero
  have hP_quad_ub : ∀ x : Fin 4 → ℝ,
      x ⬝ᵥ (Pstar *ᵥ x) ≤ x ⬝ᵥ ((ex2Q + ex2Aᵀ * ex2A) *ᵥ x) := fun x ↦ by
    let M₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.vecMulVec x x
    have hM₀_psd : M₀.PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
    have hcost := discountedPStar_trace_le_slqCostStein hr hQ_psd ex2R_posDef ex2_isStabilizable
      ex2_isDetectable hM₀_psd hL₀_adm
    have hstein0 : Matrix.steinSeries (√ex2r • (ex2A + ex2B * L₀))ᵀ M₀ = M₀ := by
      rw [hL₀_cl, smul_zero, Matrix.transpose_zero]
      exact (Matrix.isSchurStable_zero.eq_steinSeries_of_steinLinearMap_eq
        (by simp [Matrix.steinLinearMap_apply])).symm
    have hR1 : L₀ᵀ * ex2R * L₀ = ex2Aᵀ * ex2A := by simp [L₀, ex2R_def, Matrix.transpose_neg]
    rw [slqCostStein_def, hstein0, trace_mul_vecMulVec, trace_mul_vecMulVec, hR1] at hcost
    exact hcost
  have hP_ub_psd : (ex2Q + ex2Aᵀ * ex2A - Pstar).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_nonneg ?_ fun x ↦ ?_
    · exact (ex2Q_posDef.isHermitian.isSymm.add
        (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])).sub hP_symm
    · rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]; exact hP_quad_ub x
  have hAcl_ub : (ex2Aᵀ * ex2A - ex2r • (Aclᵀ * Pstar * Acl)).PosSemidef := by
    rw [show ex2Aᵀ * ex2A - ex2r • (Aclᵀ * Pstar * Acl) =
        (ex2Q + ex2Aᵀ * ex2A - Pstar) + Lstarᵀ * ex2R * Lstar from by
      calc ex2Aᵀ * ex2A - ex2r • (Aclᵀ * Pstar * Acl) =
              (ex2Q + ex2Aᵀ * ex2A - Pstar) + (Pstar - ex2r • (Aclᵀ * Pstar * Acl) - ex2Q) := by
            abel
        _ = (ex2Q + ex2Aᵀ * ex2A - Pstar) + Lstarᵀ * ex2R * Lstar := by rw [hstein_eq]; abel]
    exact hP_ub_psd.add (posSemidef_transpose_mul_mul Lstar ex2R_posDef.posSemidef)
  have hnorm_ex2A : ∀ x : Fin 4 → ℝ,
      (ex2A *ᵥ x) ⬝ᵥ (ex2A *ᵥ x) ≤ (139 / 100 : ℝ) * (x ⬝ᵥ x) := fun x ↦ by
    have hsum_rows : (∑ i : Fin 4, ∑ j : Fin 4, ex2A i j ^ 2) = 139 / 100 := by
      simp only [Fin.sum_univ_four, ex2A_apply]; norm_num
    calc (ex2A *ᵥ x) ⬝ᵥ (ex2A *ᵥ x) = ∑ i : Fin 4, ((ex2A *ᵥ x) i) ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ i : Fin 4, (∑ j : Fin 4, ex2A i j ^ 2) * (x ⬝ᵥ x) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa only [Matrix.mulVec, dotProduct, ← sq] using
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ex2A i j) x
      _ = (139 / 100 : ℝ) * (x ⬝ᵥ x) := by rw [← Finset.sum_mul, hsum_rows]
  let Qcl := Matrix.steinLinearMap Acl Pstar
  have hQcl_pos : Qcl.PosDef := by
    refine posDef_of_isSymm_of_forall_pos (Matrix.isSymm_steinLinearMap Acl hP_symm) fun x hx ↦ ?_
    have hx2 : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
    have hQ_ge : x ⬝ᵥ x ≤ x ⬝ᵥ (ex2Q *ᵥ x) := by
      have h := ex2Q_ge_one.dotProduct_mulVec_nonneg x
      rwa [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg] at h
    have hL_nn : 0 ≤ x ⬝ᵥ ((Lstarᵀ * ex2R * Lstar) *ᵥ x) := by
      have hL := posSemidef_transpose_mul_mul Lstar ex2R_posDef.posSemidef
      simpa using hL.dotProduct_mulVec_nonneg x
    have hAcl_quad : (4 / 5 : ℝ) * (x ⬝ᵥ ((Aclᵀ * Pstar * Acl) *ᵥ x)) ≤
        (139 / 100 : ℝ) * (x ⬝ᵥ x) := by
      have h := hAcl_ub.dotProduct_mulVec_nonneg x
      have hAx : x ⬝ᵥ ((ex2Aᵀ * ex2A) *ᵥ x) = (ex2A *ᵥ x) ⬝ᵥ (ex2A *ᵥ x) := by
        simpa using dotProduct_transpose_mul_mul_mulVec ex2A 1 x
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, ex2r_def, sub_nonneg, hAx] at h
      exact h.trans (hnorm_ex2A x)
    have hQcl_eq : Qcl = ex2Q + Lstarᵀ * ex2R * Lstar - (1 / 5 : ℝ) • (Aclᵀ * Pstar * Acl) := by
      dsimp only [Qcl]
      rw [Matrix.steinLinearMap_apply, show ex2Q + Lstarᵀ * ex2R * Lstar =
          Pstar - ex2r • (Aclᵀ * Pstar * Acl) from hstein_eq.symm, ex2r_def]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hQcl_eq, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith
  exact isAdmissibleGain_iff.mpr
    (Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨Pstar, Qcl, hP_pos, hQcl_pos, rfl⟩)

/-- Mean-square stability of the closed-loop system under `discountedLStar` for the
four-dimensional unstable benchmark system. -/
theorem ex2_isMSS_closedLoop_discountedLStar :
    IsMSS (ex2A + ex2B * discountedLStar ex2A ex2B ex2Q ex2R ex2r) :=
  isAdmissibleGain_iff_isMSS.mp ex2_isAdmissibleGain_discountedLStar

end Example2

/-! ### 2. Six-Dimensional Turbocharged Diesel Engine System (Section 5.1, Example 1) -/

section Example1

/-- Continuous-time state matrix $A_c \in \mathbb{R}^{6 \times 6}$ of the turbocharged diesel
engine with exhaust gas recirculation. -/
@[expose] noncomputable def ex1Ac : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-0.4125, -0.0248, 0.0741, 0.0089, 0, 0;
     101.5873, -7.2651, 2.7608, 2.8068, 0, 0;
     0.0704, 0.0085, -0.0741, -0.0089, 0, 0.0200;
     0.0878, 0.2672, 0, -0.3674, 0.0044, 0.3962;
     -1.8414, 0.0990, 0, 0, -0.0343, -0.0330;
     0, 0, 0, -359, 187.5364, -87.0316]

/-- Definitional formula for `ex1Ac`. -/
theorem ex1Ac_def :
    ex1Ac = !![-0.4125, -0.0248, 0.0741, 0.0089, 0, 0;
               101.5873, -7.2651, 2.7608, 2.8068, 0, 0;
               0.0704, 0.0085, -0.0741, -0.0089, 0, 0.0200;
               0.0878, 0.2672, 0, -0.3674, 0.0044, 0.3962;
               -1.8414, 0.0990, 0, 0, -0.0343, -0.0330;
               0, 0, 0, -359, 187.5364, -87.0316] := rfl

/-- Continuous-time input matrix $B_c \in \mathbb{R}^{6 \times 2}$ of the turbocharged diesel
engine. -/
@[expose] noncomputable def ex1Bc : Matrix (Fin 6) (Fin 2) ℝ :=
  !![-0.0042, 0.0064; -1.0360, 1.5849; 0.0042, 0; 0.1261, 0; 0, -0.0168; 0, 0]

/-- Definitional formula for `ex1Bc`. -/
theorem ex1Bc_def :
    ex1Bc = !![-0.0042, 0.0064; -1.0360, 1.5849; 0.0042, 0;
               0.1261, 0; 0, -0.0168; 0, 0] := rfl

/-- Zero-order-hold discretized state matrix `Dynamics.zohStateMat ex1Ac (1 / 10)`. -/
@[expose] noncomputable def ex1A : Matrix (Fin 6) (Fin 6) ℝ := Dynamics.zohStateMat ex1Ac (1 / 10)

/-- Definitional formula for `ex1A`. -/
theorem ex1A_def : ex1A = Dynamics.zohStateMat ex1Ac (1 / 10) := rfl

/-- Zero-order-hold discretized input matrix `Dynamics.zohInputMat ex1Ac ex1Bc (1 / 10)`. -/
@[expose] noncomputable def ex1B : Matrix (Fin 6) (Fin 2) ℝ :=
  Dynamics.zohInputMat ex1Ac ex1Bc (1 / 10)

/-- Definitional formula for `ex1B`. -/
theorem ex1B_def : ex1B = Dynamics.zohInputMat ex1Ac ex1Bc (1 / 10) := rfl

/-- State cost weight matrix `diag(1, 1, 0.1, 0.1, 0.1, 0.1)` for the diesel-engine benchmark. -/
@[expose] noncomputable def ex1Q : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![1, 1, 1 / 10, 1 / 10, 1 / 10, 1 / 10]

/-- Definitional formula for `ex1Q`. -/
theorem ex1Q_def :
    ex1Q = Matrix.diagonal ![1, 1, 1 / 10, 1 / 10, 1 / 10, 1 / 10] := rfl

/-- Control cost weight matrix $R = I_2$ for the diesel-engine benchmark. -/
@[expose] def ex1R : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional formula for `ex1R`. -/
theorem ex1R_def : ex1R = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Discount factor $r = 4 / 5$ for the diesel-engine benchmark. -/
@[expose] noncomputable def ex1r : ℝ := 4 / 5

/-- Definitional formula for `ex1r`. -/
theorem ex1r_def : ex1r = 4 / 5 := rfl

/-- Initial-state mean vector $[1, 2, 3, 4, 5, 6]^\top$ for the diesel-engine benchmark. -/
@[expose] def ex1Mu₀ : Fin 6 → ℝ := ![1, 2, 3, 4, 5, 6]

/-- Definitional formula for `ex1Mu₀`. -/
theorem ex1Mu₀_def : ex1Mu₀ = ![1, 2, 3, 4, 5, 6] := rfl

/-- Initial-state covariance matrix $5 I_6$ for the diesel-engine benchmark. -/
@[expose] def ex1Sigma₀ : Matrix (Fin 6) (Fin 6) ℝ := (5 : ℝ) • 1

/-- Definitional formula for `ex1Sigma₀`. -/
theorem ex1Sigma₀_def : ex1Sigma₀ = (5 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := rfl

/-- Additive noise covariance matrix $\frac{1}{1000} I_6$ for the diesel-engine benchmark. -/
@[expose] noncomputable def ex1Sigma : Matrix (Fin 6) (Fin 6) ℝ := (1 / 1000 : ℝ) • 1

/-- Definitional formula for `ex1Sigma`. -/
theorem ex1Sigma_def : ex1Sigma = (1 / 1000 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := rfl

/-- Positive definiteness of `ex1Q`. -/
theorem ex1Q_posDef : ex1Q.PosDef := by
  rw [ex1Q_def]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Positive definiteness of `ex1R`. -/
theorem ex1R_posDef : ex1R.PosDef := Matrix.PosDef.one

/-- Positive definiteness of `ex1Sigma₀`. -/
theorem ex1Sigma₀_posDef : ex1Sigma₀.PosDef := Matrix.PosDef.one.smul (by norm_num)

/-- Positive semidefiniteness of `ex1Sigma`. -/
theorem ex1Sigma_posSemidef : ex1Sigma.PosSemidef :=
  Matrix.PosDef.one.posSemidef.smul (by norm_num)

/-- Detectability of `(ex1A, CFC.sqrt ex1Q)`. -/
theorem ex1_isDetectable : Matrix.IsDetectable ex1A (CFC.sqrt ex1Q) :=
  isDetectable_cfc_sqrt_of_posDef ex1A ex1Q_posDef

/-- Canonical probability-space realization of the Gaussian assumptions for the diesel-engine
benchmark system. -/
theorem ex1_assumption1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 6 → ℝ) (w : ℕ → Ω → Fin 6 → ℝ),
      Assumption1 P ex1Mu₀ ex1Sigma₀ ex1Sigma x₀ w :=
  ⟨_, _, _, (canonicalAssumption1 ex1Mu₀ ex1Sigma₀_posDef ex1Sigma_posSemidef).1, _, _,
    (canonicalAssumption1 ex1Mu₀ ex1Sigma₀_posDef ex1Sigma_posSemidef).2⟩

end Example1

/-! ### 3. Counterexample Witnesses for Discounted Stein, Admissibility, Problem 2, and Dual LMI -/

section Errata1To4

/-- Two-dimensional nilpotent counterexample to the necessity of the fixed-discount eigenvalue ratio
bound: for `A = !![0, 10; 0, 0]`, `Z = 1`, and `r = 1 / 2`, the unforced system is mean-square
stable and `S = 1 + (1 / 2) • (Aᵀ * A)` is the unique positive-definite solution to
`r • (Aᵀ * S * A) + Z = S`, yet `r < 1 - λ_min(Z) / λ_max(Aᵀ * S * A) = 99 / 100`. -/
theorem erratum1_lemma1_necessity_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 10; 0, 0]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 1
    let r : ℝ := 1 / 2
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 2 : ℝ) • (Aᵀ * A)
    ∃ (hZ : Z.PosDef) (hASA : (Aᵀ * S * A).PosSemidef),
      S.PosDef ∧ IsMSS A ∧ A.IsSchurStable ∧ r • (Aᵀ * S * A) + Z = S ∧
        (∀ S' : Matrix (Fin 2) (Fin 2) ℝ, r • (Aᵀ * S' * A) + Z = S' → S' = S) ∧
        hZ.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 ∧
        hASA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 100 ∧
        r < 1 - hZ.isHermitian.eigenvalues₀
            ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
          hASA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  intro A Z r S
  have hA2 : A ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_stab : A.IsSchurStable := IsNilpotent.isSchurStable ⟨2, hA2⟩
  have hAtA : Aᵀ * A = Matrix.diagonal ![0, 100] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hS_diag : S = Matrix.diagonal ![1, 51] := by
    dsimp only [S]; rw [hAtA]; ext i j; fin_cases i <;> fin_cases j <;> simp
    norm_num
  have hS : S.PosDef := by
    rw [hS_diag]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hZ : Z.PosDef := Matrix.PosDef.one
  have hASA_eq : Aᵀ * S * A = Matrix.diagonal ![0, 100] := by
    rw [hS_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hASA : (Aᵀ * S * A).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS.posSemidef.conjTranspose_mul_mul_same A
  have heq : r • (Aᵀ * S * A) + Z = S := by
    rw [hASA_eq, hS_diag]; ext i j; fin_cases i <;> fin_cases j <;> simp [r, Z]
    norm_num
  have huniq : ∀ S' : Matrix (Fin 2) (Fin 2) ℝ, r • (Aᵀ * S' * A) + Z = S' → S' = S := by
    intro S' hS'
    have hAr_stab : (√r • A).IsSchurStable :=
      isSchurStable_smul_of_isSchurStable hA_stab (by
        rw [abs_of_nonneg (Real.sqrt_nonneg r)]; exact Real.sqrt_le_one.mpr (by norm_num [r]))
    have hL : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        r • (Aᵀ * M * A) + Z = M ↔ Matrix.steinLinearMap (√r • A) M = Z := fun M ↦ by
      rw [Matrix.steinLinearMap_apply, smul_transpose_mul_smul,
        Real.mul_self_sqrt (by norm_num [r])]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext i j <;>
        have hij := congrFun (congrFun h i) j <;>
        simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢ <;> linarith
    rw [(hL S').mp hS' |> hAr_stab.eq_steinSeries_of_steinLinearMap_eq,
      (hL S).mp heq |> hAr_stab.eq_steinSeries_of_steinLinearMap_eq]
  have hZ_diag : Z = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have hZ_min : hZ.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 := by
    simpa only [← hZ_diag] using (eigenvalues₀_diagonal_fin_two_of_le (le_refl (1 : ℝ))).2
  have hASA_max : hASA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 100 := by
    simpa only [← hASA_eq] using
      (eigenvalues₀_diagonal_fin_two_of_le (show (0 : ℝ) ≤ 100 by norm_num)).1
  refine ⟨hZ, hASA, hS, isMSS_iff_isSchurStable.mpr hA_stab, hA_stab, heq, huniq, hZ_min,
    hASA_max, ?_⟩
  rw [hZ_min, hASA_max]; norm_num [r]

/-- Zero-matrix degeneracy for the discounted Stein eigenvalue ratio: when `A = 0` on `Fin 1`,
`Z = 1`, and `r = 1 / 2`, the system is mean-square stable with `S = 1`, while
`Aᵀ * S * A = 0` so `λ_max(Aᵀ * S * A) = 0`. -/
theorem erratum1_lemma1_zero_matrix :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r : ℝ := 1 / 2
    ∃ (hASA : (Aᵀ * S * A).PosSemidef),
      S.PosDef ∧ IsMSS A ∧ A.IsSchurStable ∧ r • (Aᵀ * S * A) + Z = S ∧ Aᵀ * S * A = 0 ∧
        hASA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 := by
  intro A Z S r
  have hA_stab : A.IsSchurStable := Matrix.isSchurStable_zero
  have hASA_zero : Aᵀ * S * A = 0 := by simp [A]
  have hASA : (Aᵀ * S * A).PosSemidef := by rw [hASA_zero]; exact Matrix.PosSemidef.zero
  have hmax_le : hASA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 0 := by
    simpa [hASA_zero] using hASA.eigenvalues₀_zero_le_trace
  exact ⟨hASA, Matrix.PosDef.one, isMSS_iff_isSchurStable.mpr hA_stab, hA_stab, by simp [A, Z, S],
    hASA_zero, le_antisymm hmax_le (hASA.eigenvalues₀_nonneg _)⟩

/-- Scalar counterexample showing that for a fixed discount factor `r = 1 / 2 ∈ (0, 1)`, the
unique stabilizing discounted DARE feedback gain `discountedLStar` is discount-admissible yet fails
to be undiscounted Schur-stabilizing (`¬ IsAdmissibleGain`, `¬ IsMSS`). -/
theorem erratum2_discountedLStar_not_admissible_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (6 / 5 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := (10000 : ℝ) • 1
    let r : ℝ := 1 / 2
    r ∈ Set.Ioo (0 : ℝ) 1 ∧
      Matrix.IsStabilizable A B ∧ Q.PosDef ∧ R.PosDef ∧ Matrix.IsDetectable A (CFC.sqrt Q) ∧
      IsDiscountAdmissibleGain A B r (discountedLStar A B Q R r) ∧
      ¬ IsAdmissibleGain A B (discountedLStar A B Q R r) ∧
      ¬ IsMSS (A + B * discountedLStar A B Q R r) := by
  intro A B Q R r
  have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [r]
  have hr_ioc : r ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self hr_ioo
  have hstab : Matrix.IsStabilizable A B :=
    Matrix.isStabilizable_iff.mpr ⟨(12 : ℝ) • 1, by
      have h0 : A - B * ((12 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
        ext i j; fin_cases i; fin_cases j; simp [A, B]; norm_num
      rw [h0]; exact Matrix.isSchurStable_zero⟩
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hdet : Matrix.IsDetectable A (CFC.sqrt Q) := isDetectable_cfc_sqrt_of_posDef A hQ
  let Pstar := discountedPStar A B Q R r
  let Lstar := discountedLStar A B Q R r
  obtain ⟨hP_psd, _, hLstar_d_raw⟩ := isStabilizingDiscountedDARE_iff.mp
    (isStabilizingDiscountedDARE_discountedPStar hQ.posSemidef hR hstab hdet hr_ioc)
  have hLstar_d : IsDiscountAdmissibleGain A B r Lstar := by
    simpa [Lstar, Pstar, discountedLStar_def] using hLstar_d_raw
  let L₀ : Matrix (Fin 1) (Fin 1) ℝ := (-3 : ℝ) • 1
  let Acl₀ : Matrix (Fin 1) (Fin 1) ℝ := √r • (A + B * L₀)
  have hAcl₀_eq : Acl₀ = (√r * (9 / 10 : ℝ)) • 1 := by ext i j; simp [Acl₀, A, B, L₀]; ring
  have hAcl₀_stab : Acl₀.IsSchurStable := by
    rw [hAcl₀_eq]; apply Matrix.isSchurStable_smul_one
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
    have hsqrt1 : √r ≤ 1 := Real.sqrt_le_one.mpr hr_ioo.2.le
    norm_num at hsqrt1 ⊢; nlinarith
  obtain ⟨S₀, hS₀_eq, hS₀_stein⟩ : ∃ S₀ : Matrix (Fin 1) (Fin 1) ℝ,
      S₀ = Matrix.steinSeries Acl₀ᵀ 1 ∧ Matrix.steinLinearMap Acl₀ᵀ S₀ = 1 :=
    ⟨_, rfl, hAcl₀_stab.transpose.steinLinearMap_steinSeries 1⟩
  have hS₀_val : S₀ 0 0 = 200 / 119 := by
    have h00 := congrFun (congrFun hS₀_stein 0) 0
    rw [Matrix.steinLinearMap_apply, hAcl₀_eq] at h00
    simp only [Matrix.sub_apply, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq] at h00
    have hsq : √r * (9 / 10) * (√r * (9 / 10)) = (1 / 2 : ℝ) * (81 / 100) := by
      calc √r * (9 / 10) * (√r * (9 / 10)) = (√r * √r) * (81 / 100) := by ring
        _ = r * (81 / 100) := by rw [Real.mul_self_sqrt hr_ioo.1.le]
        _ = (1 / 2 : ℝ) * (81 / 100) := by simp [r]
    rw [hsq] at h00; linarith
  have hP_le_cost := discountedPStar_trace_le_slqCostStein hr_ioc hQ.posSemidef hR hstab hdet
    Matrix.PosDef.one.posSemidef hAcl₀_stab
  have hP_ub : Pstar 0 0 < 152000 := by
    have htr_P : (Pstar * 1).trace = Pstar 0 0 := by simp [Matrix.trace]
    have hcost_val : slqCostStein A B r 1 Q R L₀ = 90001 * (200 / 119) := by
      rw [slqCostStein_def, ← hS₀_eq]
      rw [Matrix.trace, Fin.sum_univ_one]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.add_apply,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, Q, R, L₀, Matrix.one_apply_eq, hS₀_val]
      ring
    rw [htr_P, hcost_val] at hP_le_cost; linarith
  have hP_nn : 0 ≤ Pstar 0 0 := hP_psd.diag_nonneg
  have hLstar_rel :
      (10000 + (1 / 200 : ℝ) * Pstar 0 0) * Lstar 0 0 = -(3 / 50 : ℝ) * Pstar 0 0 := by
    have hH22 := discountedHStar₂₂_posDef A B Q hR hr_ioo.1.le hP_psd
    have hmul : (discountedHStar A B Q R r).toBlocks₂₂ * Lstar =
        -(discountedHStar A B Q R r).toBlocks₁₂ᵀ := by
      dsimp only [Lstar]
      rw [discountedLStar_eq_neg_inv_mul_transpose A B Q R r hP_psd.isHermitian.isSymm,
        Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH22.isUnit), Matrix.one_mul]
    have h00 := congrFun (congrFun hmul 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, discountedHStar₂₂, discountedHStar₁₂,
      Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.transpose_smul,
      smul_eq_mul, A, B, R, r, Matrix.one_apply_eq, Matrix.neg_apply] at h00
    linarith
  have hLstar_gt : -(9120 / 10000 : ℝ) < Lstar 0 0 := by nlinarith
  have hAcl_gt : (1 : ℝ) < (A + B * Lstar) 0 0 := by
    have h00 : (A + B * Lstar) 0 0 = 6 / 5 + (1 / 10) * Lstar 0 0 := by simp [A, B]
    linarith
  have hnot_adm : ¬ IsAdmissibleGain A B Lstar := by
    intro hadm
    have hpow : ∀ k : ℕ, 1 ≤ ((A + B * Lstar) ^ k) 0 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one]
        exact one_le_mul_of_one_le_of_one_le ih hAcl_gt.le
    have hle0 : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto' ((tendsto_matrix_iff.mp (Matrix.isSchurStable_iff.mp hadm)) 0 0) hpow
    norm_num at hle0
  refine ⟨hr_ioo, hstab, hQ, hR, hdet, hLstar_d, hnot_adm, ?_⟩
  rwa [isAdmissibleGain_iff_isMSS] at hnot_adm

/-- Structural rank obstruction: for any nonempty control dimension `m`, no congruence of the form
`Matrix.fromRows 1 L * S₁₁ * (Matrix.fromRows 1 L)ᵀ` can be positive definite. -/
theorem erratum3_fromRows_conj_not_posDef {n m : Type*} [Fintype n] [DecidableEq n]
    [Finite m] [Nonempty m] (L : Matrix m n ℝ) (S₁₁ : Matrix n n ℝ) :
    ¬ (Matrix.fromRows (1 : Matrix n n ℝ) L * S₁₁ *
      (Matrix.fromRows (1 : Matrix n n ℝ) L)ᵀ).PosDef := by
  classical
  have := Fintype.ofFinite m
  intro hpos
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let v : n ⊕ m → ℝ := Sum.elim (-(Lᵀ *ᵥ Pi.single i₀ 1)) (Pi.single i₀ 1)
  have hv_ne : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 (Sum.inr i₀)
  have hLTv : (Matrix.fromRows (1 : Matrix n n ℝ) L)ᵀ *ᵥ v = 0 := by
    rw [Matrix.transpose_fromRows, Matrix.transpose_one]; ext i; simp [v, Matrix.one_mulVec]
  have hquad_pos : 0 < v ⬝ᵥ ((Matrix.fromRows (1 : Matrix n n ℝ) L * S₁₁ *
      (Matrix.fromRows (1 : Matrix n n ℝ) L)ᵀ) *ᵥ v) := by
    simpa using hpos.dotProduct_mulVec_pos hv_ne
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLTv, Matrix.mulVec_zero,
    Matrix.mulVec_zero, dotProduct_zero] at hquad_pos
  linarith

/-- General infeasibility of the strict positive-definiteness constraint `S.PosDef` in the lifted
primal Lyapunov equation whenever `m` is nonempty: every solution `S` has a nonzero null vector in
`ker(Lbarᵀ)`. -/
theorem erratum3_problem2_posDef_infeasible {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Nonempty m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ)
    (M₀ : Matrix n n ℝ) (r : ℝ) (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    let A_L : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks A B (L * A) (L * B)
    let Lbar : Matrix (n ⊕ m) n ℝ := Matrix.fromRows 1 L
    ¬ (S.PosDef ∧ r • (A_L * S * A_Lᵀ) + Lbar * M₀ * Lbarᵀ = S) := by
  classical
  intro A_L Lbar ⟨hS_pos, heq⟩; obtain ⟨i₀⟩ := ‹Nonempty m›
  let v : n ⊕ m → ℝ := Sum.elim (-(Lᵀ *ᵥ Pi.single i₀ 1)) (Pi.single i₀ 1)
  have hv_ne : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 (Sum.inr i₀)
  have hLbarTv : Lbarᵀ *ᵥ v = 0 := by
    rw [show Lbar = Matrix.fromRows 1 L from rfl, Matrix.transpose_fromRows, Matrix.transpose_one]
    ext i; simp [v, Matrix.one_mulVec]
  have hALTV : A_Lᵀ *ᵥ v = 0 := by
    rw [show A_L = Lbar * Matrix.fromCols A B from by
      dsimp only [A_L, Lbar]; rw [Matrix.fromRows_mul_fromCols, Matrix.one_mul, Matrix.one_mul],
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hLbarTv, Matrix.mulVec_zero]
  have h0 := congrArg (fun X ↦ v ⬝ᵥ (X *ᵥ v)) heq
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hALTV, Matrix.mulVec_zero, Matrix.mulVec_zero,
    dotProduct_zero, mul_zero, zero_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLbarTv,
    Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero] at h0
  have hpos : 0 < v ⬝ᵥ (S *ᵥ v) := by simpa using hS_pos.dotProduct_mulVec_pos hv_ne
  linarith

/-- Concrete 1D intended-domain witness of lifted primal infeasibility (`A = 1, B = 1, Q = 1,
R = 1, r = 1 / 2, X₀ = 1, Σ = 1`): all standing assumptions and admissibility hold, yet no
positive-definite `S` solves the lifted Lyapunov equation for any `L`. -/
theorem erratum3_problem2_infeasible_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r : ℝ := 1 / 2
    let M₀ : Matrix (Fin 1) (Fin 1) ℝ := 1 + (r / (1 - r)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    Matrix.IsStabilizable A B ∧ Q.PosDef ∧ R.PosDef ∧ Matrix.IsDetectable A (CFC.sqrt Q) ∧
      IsAdmissibleGain A B (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      ∀ (L : Matrix (Fin 1) (Fin 1) ℝ) (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
        ¬ (S.PosDef ∧ r • (Matrix.fromBlocks A B (L * A) (L * B) * S *
            (Matrix.fromBlocks A B (L * A) (L * B))ᵀ) +
          Matrix.fromRows 1 L * M₀ * (Matrix.fromRows 1 L)ᵀ = S) := by
  intro A B Q R r M₀
  refine ⟨Matrix.isStabilizable_iff.mpr ⟨1, by simpa [A, B] using Matrix.isSchurStable_zero⟩,
    Matrix.PosDef.one, Matrix.PosDef.one, isDetectable_cfc_sqrt_of_posDef A Matrix.PosDef.one,
    by simpa [A, B] using Matrix.isSchurStable_zero, fun L S ↦
      erratum3_problem2_posDef_infeasible A B L M₀ r S⟩

/-- One-dimensional counterexample (`A = 1, B = -1, Q = 0, R = 2, r = 1 / 2`) showing that a
singular dual candidate `F` with `F₂₂ = 0` and `range(F₁₂ᵀ) ⊆ range(F₂₂)` satisfies the LMI at
`L = 0`, yet every positive perturbation `Fbar₂₂ = ε • 1` (`ε > 0`) violates the dual LMI. -/
theorem erratum4_situation2_perturbation_fails_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := -1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let r : ℝ := 1 / 2
    let F : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks ((-2 : ℝ) • 1) 0 0 0
    let A₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks A B (0 * A) (0 * B)
    Matrix.IsStabilizable A B ∧ Q.PosSemidef ∧ R.PosDef ∧
      F.IsSymm ∧ F.toBlocks₂₂.PosSemidef ∧
      LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤ LinearMap.range F.toBlocks₂₂.mulVecLin ∧
      (r • (A₀ᵀ * F * A₀) - F + augmentedWeightMatrix Q R).PosSemidef ∧
      ∀ ε : ℝ, 0 < ε →
        let Fbar : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
          Matrix.fromBlocks ((-2 : ℝ) • 1) 0 0 (ε • 1)
        Fbar.toBlocks₂₂.PosDef ∧
          ¬ (r • ((Matrix.fromCols A B)ᵀ * schurElim Fbar * Matrix.fromCols A B) - Fbar +
              augmentedWeightMatrix Q R).PosSemidef := by
  intro A B Q R r F A₀
  have hstab : Matrix.IsStabilizable A B :=
    Matrix.isStabilizable_iff.mpr ⟨-1, by simpa [A, B] using Matrix.isSchurStable_zero⟩
  have hF_symm : F.IsSymm := by ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [F])
  have hrange : LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤
      LinearMap.range F.toBlocks₂₂.mulVecLin := by
    have h12 : F.toBlocks₁₂ = 0 := rfl
    rw [h12, Matrix.transpose_zero, Matrix.mulVecLin_zero, LinearMap.range_zero]; exact bot_le
  have hLMI₀ : (r • (A₀ᵀ * F * A₀) - F + augmentedWeightMatrix Q R).PosSemidef := by
    have hsymm : (r • (A₀ᵀ * F * A₀) - F + augmentedWeightMatrix Q R).IsSymm := by
      ext (i | i) (j | j) <;> {
        fin_cases i; fin_cases j
        simp [A₀, F, augmentedWeightMatrix_def, A, B, Q, R, Matrix.mul_apply]
      }
    refine posSemidef_of_isSymm_of_forall_nonneg hsymm fun x ↦ ?_
    have hquad : x ⬝ᵥ ((r • (A₀ᵀ * F * A₀) - F + augmentedWeightMatrix Q R) *ᵥ x) =
        (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.mul_apply,
        Matrix.transpose_apply, A₀, F, augmentedWeightMatrix_def, A, B, Q, R, r]; ring
    rw [hquad]; exact sq_nonneg _
  refine ⟨hstab, Matrix.PosSemidef.zero, Matrix.PosDef.one.smul (by norm_num),
    hF_symm, Matrix.PosSemidef.zero, hrange, hLMI₀, fun ε hε ↦ ?_⟩
  intro Fbar
  refine ⟨Matrix.PosDef.one.smul hε, fun hpsd ↦ ?_⟩
  let x : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![-1]
  have hnn := hpsd.dotProduct_mulVec_nonneg x
  have hschur : schurElim Fbar = (-2 : ℝ) • 1 := by
    rw [schurElim_def]
    have h12 : Fbar.toBlocks₁₂ = 0 := rfl; have h11 : Fbar.toBlocks₁₁ = (-2 : ℝ) • 1 := rfl
    rw [h11, h12, Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, sub_zero]
  have hquad : star x ⬝ᵥ ((r • ((Matrix.fromCols A B)ᵀ * schurElim Fbar * Matrix.fromCols A B) -
      Fbar + augmentedWeightMatrix Q R) *ᵥ x) = -ε := by
    rw [hschur]
    simp [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.transpose_apply,
      x, Fbar, augmentedWeightMatrix_def, A, B, Q, R, r]; ring
  rw [hquad] at hnn; linarith

/-- Strict positive-definite state/control weight variant (`Q = 1 ≻ 0, R = (3 / 2) • 1 ≻ 0`) of the
singular perturbation counterexample, satisfying every standing assumption including detectability
of `(A, CFC.sqrt Q)`. -/
theorem erratum4_situation2_perturbation_fails_posDef_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := -1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := (3 / 2 : ℝ) • 1
    let r : ℝ := 1 / 2
    let F : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks ((-2 : ℝ) • 1) 0 0 0
    let A₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks A B (0 * A) (0 * B)
    Matrix.IsStabilizable A B ∧ Q.PosDef ∧ R.PosDef ∧ Matrix.IsDetectable A (CFC.sqrt Q) ∧
      F.IsSymm ∧ F.toBlocks₂₂.PosSemidef ∧
      LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤ LinearMap.range F.toBlocks₂₂.mulVecLin ∧
      (r • (A₀ᵀ * F * A₀) - F + augmentedWeightMatrix Q R).PosSemidef ∧
      ∀ Λ : Matrix (Fin 1) (Fin 1) ℝ, Λ.PosDef →
        let Fbar : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
          Matrix.fromBlocks ((-2 : ℝ) • 1) 0 0 Λ
        Fbar.toBlocks₂₂.PosDef ∧
          ¬ (r • ((Matrix.fromCols A B)ᵀ * schurElim Fbar * Matrix.fromCols A B) - Fbar +
              augmentedWeightMatrix Q R).PosSemidef := by
  intro A B Q R r F A₀
  have hstab : Matrix.IsStabilizable A B :=
    Matrix.isStabilizable_iff.mpr ⟨-1, by simpa [A, B] using Matrix.isSchurStable_zero⟩
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hF_symm : F.IsSymm := by ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [F])
  have hrange : LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤
      LinearMap.range F.toBlocks₂₂.mulVecLin := by
    have h12 : F.toBlocks₁₂ = 0 := rfl
    rw [h12, Matrix.transpose_zero, Matrix.mulVecLin_zero, LinearMap.range_zero]; exact bot_le
  have hLMI₀ : (r • (A₀ᵀ * F * A₀) - F + augmentedWeightMatrix Q R).PosSemidef := by
    have hsymm : (r • (A₀ᵀ * F * A₀) - F + augmentedWeightMatrix Q R).IsSymm := by
      ext (i | i) (j | j) <;> {
        fin_cases i; fin_cases j
        simp [A₀, F, augmentedWeightMatrix_def, A, B, Q, R, Matrix.mul_apply]
      }
    refine posSemidef_of_isSymm_of_forall_nonneg hsymm fun x ↦ ?_
    have hquad : x ⬝ᵥ ((r • (A₀ᵀ * F * A₀) - F + augmentedWeightMatrix Q R) *ᵥ x) =
        (1 / 2 : ℝ) * (2 * x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.mul_apply,
        Matrix.transpose_apply, A₀, F, augmentedWeightMatrix_def, A, B, Q, R, r]; ring
    rw [hquad]; positivity
  refine ⟨hstab, hQ, hR, isDetectable_cfc_sqrt_of_posDef A hQ, hF_symm, Matrix.PosSemidef.zero,
    hrange, hLMI₀, fun Λ hΛ ↦ ?_⟩
  intro Fbar
  refine ⟨hΛ, fun hpsd ↦ ?_⟩
  have hΛ00 : 0 < Λ 0 0 := hΛ.diag_pos
  let x : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![-2]
  have hnn := hpsd.dotProduct_mulVec_nonneg x
  have hschur : schurElim Fbar = (-2 : ℝ) • 1 := by
    rw [schurElim_def]
    have h12 : Fbar.toBlocks₁₂ = 0 := rfl; have h11 : Fbar.toBlocks₁₁ = (-2 : ℝ) • 1 := rfl
    rw [h11, h12, Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, sub_zero]
  have hquad : star x ⬝ᵥ ((r • ((Matrix.fromCols A B)ᵀ * schurElim Fbar * Matrix.fromCols A B) -
      Fbar + augmentedWeightMatrix Q R) *ᵥ x) = -4 * Λ 0 0 := by
    rw [hschur]
    simp [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.transpose_apply,
      x, Fbar, augmentedWeightMatrix_def, A, B, Q, R, r]; ring
  rw [hquad] at hnn; linarith

end Errata1To4

/-! ### 4. Singular LMI Optimality and Non-Uniqueness Witnesses (Errata 5 and 6) -/

section Errata5And6

/-- One-dimensional witness of singular LMI feasibility without strict control-block positivity:
on `(A = 1, B = 1, Q = 1, R = 1, r = 1 / 2)`, `F₀ = Matrix.fromBlocks P* 0 0 0` is feasible with
optimal trace `P*.trace`, yet `¬ F₀.toBlocks₂₂.PosDef` and `-F₀₂₂⁻¹ F₀₁₂ᵀ = 0 ≠ L*`. -/
theorem erratum5_problem4_singular_optimal_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r : ℝ := 1 / 2
    let Pstar := discountedPStar A B Q R r
    let Lstar := discountedLStar A B Q R r
    let F₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks Pstar 0 0 0
    Lstar ≠ 0 ∧ Problem4Feasible A B Q R r F₀ Pstar ∧
      (∀ F' M', Problem4Feasible A B Q R r F' M' → M'.trace ≤ Pstar.trace) ∧
      ¬ F₀.toBlocks₂₂.PosDef ∧ -F₀.toBlocks₂₂⁻¹ * F₀.toBlocks₁₂ᵀ ≠ Lstar := by
  intro A B Q R r Pstar Lstar F₀
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [r]
  have hr_ioc : r ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self hr
  have hQ : Q.PosDef := Matrix.PosDef.one; have hR : R.PosDef := Matrix.PosDef.one
  have hstab : Matrix.IsStabilizable A B :=
    Matrix.isStabilizable_iff.mpr ⟨1, by simpa [A, B] using Matrix.isSchurStable_zero⟩
  have hdet : Matrix.IsDetectable A (CFC.sqrt Q) := isDetectable_cfc_sqrt_of_posDef A hQ
  obtain ⟨_, _, hL_ne, _, _, _, _, _, _, _⟩ :=
    exists_problem4_singular_optimal_and_nonunique_fin_one hr
  obtain ⟨hP4_sing, htr_sing, hnot22_sing⟩ :=
    problem4Feasible_singular_zero_optimal hr_ioc hQ.posSemidef hR hstab hdet
  refine ⟨hL_ne, hP4_sing, htr_sing, hnot22_sing ⟨0⟩, ?_⟩
  rw [Matrix.toBlocks_fromBlocks₁₂, Matrix.transpose_zero, Matrix.mul_zero]; exact hL_ne.symm

/-- One-dimensional witness of non-uniqueness of the optimal `F` variable in the Schur-complement
dual SDP: on `(A = 1, B = 1, Q = 1, R = 1, r = 1 / 2)`, there exists an optimal `F₁ ≠ H*`
attaining `dualObjective M₀ P*` for every `M₀.PosSemidef`. -/
theorem erratum6_problem3_nonunique_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r : ℝ := 1 / 2
    let Pstar := discountedPStar A B Q R r
    let Hstar := discountedHStar A B Q R r
    ∃ F₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
      Problem3Feasible A B Q R r F₁ Pstar ∧
      (∀ M₀ : Matrix (Fin 1) (Fin 1) ℝ, M₀.PosSemidef →
        ∀ F' M', Problem3Feasible A B Q R r F' M' →
          dualObjective M₀ M' ≤ dualObjective M₀ Pstar) ∧
      F₁ ≠ Hstar := by
  intro A B Q R r Pstar Hstar
  obtain ⟨_, F₁, _, _, _, _, _, hP3, hmax3, hne⟩ :=
    exists_problem4_singular_optimal_and_nonunique_fin_one (r := 1 / 2) (by norm_num)
  exact ⟨F₁, hP3, hmax3, hne⟩

end Errata5And6

/-! ### 5. Cross-Term and Multi-Trajectory Averaged Data-Driven LMI Counterexamples (Erratum 7) -/

section Erratum7

private lemma integral_mul_eq_zero_of_indep_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} (hfg : f ⟂ᵢ[P] g) (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hmean : ∫ ω, g ω ∂P = 0) : ∫ ω, f ω * g ω ∂P = 0 := by
  rw [IndepFun.integral_fun_mul_eq_mul_integral hfg hf.aestronglyMeasurable
    hg.aestronglyMeasurable, show P[g] = ∫ ω, g ω ∂P from rfl, hmean, mul_zero]

private noncomputable def erratum7Prob : Measure (Option ℕ → EuclideanSpace ℝ (Fin 1)) :=
  Measure.infinitePi fun i : Option ℕ ↦
    Option.elim i (multivariateGaussian (WithLp.toLp 2 (0 : Fin 1 → ℝ)) 1)
      (fun _ ↦ multivariateGaussian 0 1)

private lemma integrable_mul' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg

private lemma integrable_add' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω + g ω) P := hf.add hg

private lemma erratum7_canonical_moments :
    let x₀ : (Option ℕ → EuclideanSpace ℝ (Fin 1)) → Fin 1 → ℝ := fun ω ↦ (ω none).ofLp
    let w : ℕ → (Option ℕ → EuclideanSpace ℝ (Fin 1)) → Fin 1 → ℝ := fun k ω ↦ (ω (some k)).ofLp
    IsProbabilityMeasure erratum7Prob ∧ Assumption1 erratum7Prob 0 1 1 x₀ w ∧
      MemLp (fun ω ↦ (ω none).ofLp 0) 2 erratum7Prob ∧
      MemLp (fun ω ↦ (ω (some 0)).ofLp 0) 2 erratum7Prob ∧
      MemLp (fun ω ↦ (ω (some 1)).ofLp 0) 2 erratum7Prob ∧
      (∫ ω, (ω none).ofLp 0 * (ω none).ofLp 0 ∂erratum7Prob = 1) ∧
      (∫ ω, (ω (some 0)).ofLp 0 * (ω (some 0)).ofLp 0 ∂erratum7Prob = 1) ∧
      (∫ ω, (ω none).ofLp 0 ∂erratum7Prob = 0) ∧ (∫ ω, (ω (some 0)).ofLp 0 ∂erratum7Prob = 0) ∧
      (∫ ω, (ω (some 1)).ofLp 0 ∂erratum7Prob = 0) ∧
      (∫ ω, (ω none).ofLp 0 * (ω (some 0)).ofLp 0 ∂erratum7Prob = 0) ∧
      (∫ ω, (ω none).ofLp 0 * (ω (some 1)).ofLp 0 ∂erratum7Prob = 0) ∧
      (∫ ω, (ω (some 0)).ofLp 0 * (ω (some 1)).ofLp 0 ∂erratum7Prob = 0) ∧
      (∀ᵐ ω ∂erratum7Prob, (ω none).ofLp 0 ≠ 0) := by
  intro x₀ w
  let c := canonicalAssumption1 (0 : Fin 1 → ℝ) (Matrix.PosDef.one (n := Fin 1))
    (Matrix.PosDef.one (n := Fin 1)).posSemidef
  have hProb : IsProbabilityMeasure erratum7Prob := c.1
  have hA1 : Assumption1 erratum7Prob 0 1 1 x₀ w := c.2
  have hx₀ := memLp_two_x₀ hA1 0; have hw0 := memLp_two_w hA1 0 0; have hw1 := memLp_two_w hA1 1 0
  have hx₀m : ∫ ω, x₀ ω 0 ∂erratum7Prob = 0 := by
    simpa [vecMean_apply] using congrFun (vecMean_x₀_eq hA1) 0
  have hw0m : ∫ ω, w 0 ω 0 ∂erratum7Prob = 0 := by
    simpa [vecMean_apply] using congrFun (vecMean_w_eq hA1 0) 0
  have hw1m : ∫ ω, w 1 ω 0 ∂erratum7Prob = 0 := by
    simpa [vecMean_apply] using congrFun (vecMean_w_eq hA1 1) 0
  have hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (x₀ ω))
      (multivariateGaussian (WithLp.toLp 2 (0 : Fin 1 → ℝ)) 1) erratum7Prob :=
    ⟨((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp hA1.measurable_x₀).aemeasurable,
      hA1.law_x₀⟩
  have h0_law : HasLaw (fun ω ↦ x₀ ω 0) (gaussianReal 0 1) erratum7Prob := by
    simpa [Function.comp_def] using (measurePreserving_eval_multivariateGaussian
      (μ := WithLp.toLp 2 (0 : Fin 1 → ℝ)) Matrix.PosDef.one.posSemidef
      (i := (0 : Fin 1))).hasLaw.comp hLaw
  have hnull : erratum7Prob {ω | x₀ ω 0 = 0} = 0 := by
    rw [show {ω | x₀ ω 0 = 0} = ((fun f : Fin 1 → ℝ ↦ f 0) ∘ x₀) ⁻¹' {(0 : ℝ)} from rfl,
      ← Measure.map_apply ((measurable_pi_apply 0).comp hA1.measurable_x₀)
        (MeasurableSet.singleton (0 : ℝ)),
      show Measure.map ((fun f : Fin 1 → ℝ ↦ f 0) ∘ x₀) erratum7Prob = gaussianReal 0 1 from
        h0_law.map_eq]
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero; exact measure_singleton 0
  refine ⟨hProb, hA1, hx₀, hw0, hw1,
    by simpa [vecSecondMoment_apply] using congrFun (congrFun (vecSecondMoment_x₀_eq hA1) 0) 0,
    by simpa [vecSecondMoment_apply] using congrFun (congrFun (vecSecondMoment_w_eq hA1 0) 0) 0,
    hx₀m, hw0m, hw1m,
    integral_mul_eq_zero_of_indep_mean_zero ((hA1.indep.indepFun (i := none) (j := some 0)
      (by simp)).comp (measurable_pi_apply 0) (measurable_pi_apply 0)) hx₀ hw0 hw0m,
    integral_mul_eq_zero_of_indep_mean_zero ((hA1.indep.indepFun (i := none) (j := some 1)
      (by simp)).comp (measurable_pi_apply 0) (measurable_pi_apply 0)) hx₀ hw1 hw1m,
    integral_mul_eq_zero_of_indep_mean_zero ((hA1.indep.indepFun (i := some 0) (j := some 1)
      (by simp)).comp (measurable_pi_apply 0) (measurable_pi_apply 0)) hw0 hw1 hw1m,
    by rw [ae_iff]; simpa only [not_not] using hnull⟩

/-- Off-diagonal second-moment cross-term witness on `N = 2` with `A = 1`, `B = 1`, `Sw = 1`,
`x₀ ~ N(0, 1)`, `u = 0`, and `S = 1`: `Assumption1` and `IsStabilizable A B` hold,
`∫ ω, (Yᵀ * S * Y) 1 0 ∂P = 2`, whereas the decoupled expectation formula evaluates to `1`. -/
theorem erratum7_off_diagonal_crossterm_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sw : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ω := Option ℕ → EuclideanSpace ℝ (Fin 1)
    let P : Measure Ω := Measure.infinitePi fun i : Option ℕ ↦
      Option.elim i (multivariateGaussian (WithLp.toLp 2 (0 : Fin 1 → ℝ)) S₀)
        (fun _ ↦ multivariateGaussian 0 Sw)
    let x₀ : Ω → Fin 1 → ℝ := fun ω ↦ (ω none).ofLp
    let w : ℕ → Ω → Fin 1 → ℝ := fun k ω ↦ (ω (some k)).ofLp
    let x : ℕ → Ω → Fin 1 → ℝ := slqState A B x₀ 0 w
    let Y : Ω → Matrix (Fin 1) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i k ↦ x (k.1 + 1) ω i
    let Z : Ω → Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ := fun ω ↦
      Matrix.of fun row k ↦ Sum.elim (x k.1 ω) ((0 : ℕ → Ω → Fin 1 → ℝ) k.1 ω) row
    IsProbabilityMeasure P ∧ Assumption1 P 0 S₀ Sw x₀ w ∧
      Matrix.IsStabilizable A B ∧ S.PosDef ∧
      (∫ ω, ((Y ω)ᵀ * S * Y ω) 1 0 ∂P = 2) ∧
      (∫ ω, ((Z ω)ᵀ * (Matrix.fromCols A B)ᵀ * S * Matrix.fromCols A B * Z ω) 1 0 ∂P +
        (S * Sw).trace * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1) ∧
      (∫ ω, ((Y ω)ᵀ * S * Y ω) 1 0 ∂P ≠
        ∫ ω, ((Z ω)ᵀ * (Matrix.fromCols A B)ᵀ * S * Matrix.fromCols A B * Z ω) 1 0 ∂P +
          (S * Sw).trace * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
  intro A B S₀ Sw S Ω P x₀ w x Y Z
  obtain ⟨hProb, hA1, hx₀, hw0, hw1, hx₀_sq, hw0_sq, _, _, _, hx₀w0, hx₀w1, hw0w1, _⟩ :=
    erratum7_canonical_moments
  have hstab : Matrix.IsStabilizable A B := ⟨1, by simpa [A, B] using Matrix.isSchurStable_zero⟩
  have hY_pt : ∀ ω, ((Y ω)ᵀ * S * Y ω) 1 0 = x₀ ω 0 * x₀ ω 0 + 2 * (x₀ ω 0 * w 0 ω 0) +
      w 0 ω 0 * w 0 ω 0 + (x₀ ω 0 * w 1 ω 0 + w 0 ω 0 * w 1 ω 0) := fun ω ↦ by
    have hx1 : x 1 ω 0 = x₀ ω 0 + w 0 ω 0 := by simp [x, A, B]
    have hx2 : x 2 ω 0 = x₀ ω 0 + w 0 ω 0 + w 1 ω 0 := by simp [x, A, B]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Y, Matrix.of_apply,
      S, Matrix.one_apply_eq, Fin.val_one, Fin.val_zero, Nat.zero_add,
      show (1 : ℕ) + 1 = 2 from rfl, hx1, hx2]; ring
  have h1 := integrable_mul' hx₀ hx₀; have h2 := (integrable_mul' hx₀ hw0).const_mul 2
  have h3 := integrable_mul' hw0 hw0; have h4 := integrable_mul' hx₀ hw1
  have h5 := integrable_mul' hw0 hw1
  have hY_int : ∫ ω, ((Y ω)ᵀ * S * Y ω) 1 0 ∂P = 2 := by
    simp_rw [hY_pt]; dsimp only [x₀, w]
    rw [show P = erratum7Prob from rfl,
      MeasureTheory.integral_add (integrable_add' (integrable_add' h1 h2) h3)
        (integrable_add' h4 h5),
      MeasureTheory.integral_add (integrable_add' h1 h2) h3,
      MeasureTheory.integral_add h1 h2, MeasureTheory.integral_add h4 h5,
      integral_const_mul, hx₀_sq, hx₀w0, hw0_sq, hx₀w1, hw0w1]; norm_num
  have hZ_pt : ∀ ω, ((Z ω)ᵀ * (Matrix.fromCols A B)ᵀ * S * Matrix.fromCols A B * Z ω) 1 0 =
      x₀ ω 0 * x₀ ω 0 + x₀ ω 0 * w 0 ω 0 := fun ω ↦ by
    have hx0 : x 0 ω 0 = x₀ ω 0 := by simp [x]
    have hx1 : x 1 ω 0 = x₀ ω 0 + w 0 ω 0 := by simp [x, A, B]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Function.swap, Z, A, B, S, hx0, hx1]; ring
  have hZ_int :
      ∫ ω, ((Z ω)ᵀ * (Matrix.fromCols A B)ᵀ * S * Matrix.fromCols A B * Z ω) 1 0 ∂P +
        (S * Sw).trace * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    simp_rw [hZ_pt]; dsimp only [x₀, w]
    rw [show P = erratum7Prob from rfl,
      MeasureTheory.integral_add h1 (integrable_mul' hx₀ hw0), hx₀_sq, hx₀w0]; simp
  exact ⟨hProb, hA1, hstab, Matrix.PosDef.one, hY_int, hZ_int, by rw [hY_int, hZ_int]; norm_num⟩

/-- Full `Assumption1` and stabilizable variant (`A = 1`, `B = 1`, `S = 1`) of the off-diagonal
cross-term witness with almost-surely full-row-rank data matrix `Z(ω)` (`u₀ = 0`, `u₁ = 1`):
`∫ ω, (Yᵀ * S * Y) 1 0 ∂P = 2`, whereas the decoupled formula evaluates to `1`. -/
theorem erratum7_off_diagonal_crossterm_assumption1_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sw : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ω := Option ℕ → EuclideanSpace ℝ (Fin 1)
    let P : Measure Ω := Measure.infinitePi fun i : Option ℕ ↦
      Option.elim i (multivariateGaussian (WithLp.toLp 2 (0 : Fin 1 → ℝ)) S₀)
        (fun _ ↦ multivariateGaussian 0 Sw)
    let x₀ : Ω → Fin 1 → ℝ := fun ω ↦ (ω none).ofLp
    let w : ℕ → Ω → Fin 1 → ℝ := fun k ω ↦ (ω (some k)).ofLp
    let u : ℕ → Ω → Fin 1 → ℝ := fun k _ _ ↦ if k = 1 then 1 else 0
    let x : ℕ → Ω → Fin 1 → ℝ := slqState A B x₀ u w
    let Y : Ω → Matrix (Fin 1) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i k ↦ x (k.1 + 1) ω i
    let Z : Ω → Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ := fun ω ↦
      Matrix.of fun row k ↦ Sum.elim (x k.1 ω) (u k.1 ω) row
    IsProbabilityMeasure P ∧ Assumption1 P 0 S₀ Sw x₀ w ∧
      Matrix.IsStabilizable A B ∧ S.PosDef ∧
      (∀ᵐ ω ∂P, IsUnit ((Z ω).submatrix finSumFinEquiv.symm id)) ∧
      (∫ ω, ((Y ω)ᵀ * S * Y ω) 1 0 ∂P = 2) ∧
      (∫ ω, ((Z ω)ᵀ * (Matrix.fromCols A B)ᵀ * S * Matrix.fromCols A B * Z ω) 1 0 ∂P +
        (S * Sw).trace * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1) ∧
      (∫ ω, ((Y ω)ᵀ * S * Y ω) 1 0 ∂P ≠
        ∫ ω, ((Z ω)ᵀ * (Matrix.fromCols A B)ᵀ * S * Matrix.fromCols A B * Z ω) 1 0 ∂P +
          (S * Sw).trace * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
  intro A B S₀ Sw S Ω P x₀ w u x Y Z
  obtain ⟨hProb, hA1, hx₀, hw0, hw1, hx₀_sq, hw0_sq, hx₀m, hw0m, _, hx₀w0, hx₀w1, hw0w1, hae⟩ :=
    erratum7_canonical_moments
  have hstab : Matrix.IsStabilizable A B := ⟨1, by simpa [A, B] using Matrix.isSchurStable_zero⟩
  have hY_pt : ∀ ω, ((Y ω)ᵀ * S * Y ω) 1 0 = x₀ ω 0 * x₀ ω 0 + 2 * (x₀ ω 0 * w 0 ω 0) +
      w 0 ω 0 * w 0 ω 0 + (x₀ ω 0 + w 0 ω 0) + (x₀ ω 0 * w 1 ω 0 + w 0 ω 0 * w 1 ω 0) :=
    fun ω ↦ by
      have hx1 : x 1 ω 0 = x₀ ω 0 + w 0 ω 0 := by simp [x, u, A, B]
      have hx2 : x 2 ω 0 = x₀ ω 0 + w 0 ω 0 + 1 + w 1 ω 0 := by simp [x, u, A, B]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Y, Matrix.of_apply,
        S, Matrix.one_apply_eq, Fin.val_one, Fin.val_zero, Nat.zero_add,
        show (1 : ℕ) + 1 = 2 from rfl, hx1, hx2]; ring
  have h1 := integrable_mul' hx₀ hx₀; have h2 := (integrable_mul' hx₀ hw0).const_mul 2
  have h3 := integrable_mul' hw0 hw0; have h4 := integrable_mul' hx₀ hw1
  have h5 := integrable_mul' hw0 hw1
  have h3' := integrable_add' (hx₀.integrable one_le_two) (hw0.integrable one_le_two)
  have hY_int : ∫ ω, ((Y ω)ᵀ * S * Y ω) 1 0 ∂P = 2 := by
    simp_rw [hY_pt]; dsimp only [x₀, w]
    rw [show P = erratum7Prob from rfl,
      MeasureTheory.integral_add
        (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h3')
        (integrable_add' h4 h5),
      MeasureTheory.integral_add (integrable_add' (integrable_add' h1 h2) h3) h3',
      MeasureTheory.integral_add (integrable_add' h1 h2) h3, MeasureTheory.integral_add h1 h2,
      MeasureTheory.integral_add (hx₀.integrable one_le_two) (hw0.integrable one_le_two),
      MeasureTheory.integral_add h4 h5, integral_const_mul,
      hx₀_sq, hx₀w0, hw0_sq, hx₀m, hw0m, hx₀w1, hw0w1]; norm_num
  have hZ_pt : ∀ ω, ((Z ω)ᵀ * (Matrix.fromCols A B)ᵀ * S * Matrix.fromCols A B * Z ω) 1 0 =
      x₀ ω 0 * x₀ ω 0 + x₀ ω 0 * w 0 ω 0 + x₀ ω 0 := fun ω ↦ by
    have hx0 : x 0 ω 0 = x₀ ω 0 := by simp [x]
    have hx1 : x 1 ω 0 = x₀ ω 0 + w 0 ω 0 := by simp [x, u, A, B]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Function.swap, Z, A, B, S, u, hx0, hx1]; ring
  have hZ_int :
      ∫ ω, ((Z ω)ᵀ * (Matrix.fromCols A B)ᵀ * S * Matrix.fromCols A B * Z ω) 1 0 ∂P +
        (S * Sw).trace * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    simp_rw [hZ_pt]; dsimp only [x₀, w]
    rw [show P = erratum7Prob from rfl,
      MeasureTheory.integral_add (integrable_add' h1 (integrable_mul' hx₀ hw0))
        (hx₀.integrable one_le_two),
      MeasureTheory.integral_add h1 (integrable_mul' hx₀ hw0), hx₀_sq, hx₀w0, hx₀m]; simp
  have hrank_ae : ∀ᵐ ω ∂P, IsUnit ((Z ω).submatrix finSumFinEquiv.symm id) := by
    filter_upwards [hae] with ω hne
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
    have h1' : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
    simpa [Z, x, u, h0, h1', x₀] using Set.mem_ofPred.mp hne
  exact ⟨hProb, hA1, hstab, Matrix.PosDef.one, hrank_ae, hY_int, hZ_int,
    by rw [hY_int, hZ_int]; norm_num⟩

/-- Averaged Schur-complement data-driven LMI matrix across an ensemble of trajectories. -/
@[expose] noncomputable def witnessProblem5AvgLMI {ι N n m : Type*} [Fintype ι] [DecidableEq N]
    [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sw : Matrix n n ℝ)
    (Y : ι → Matrix n N ℝ) (Z : ι → Matrix (n ⊕ m) N ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Matrix N N ℝ :=
  let l : ℝ := (Fintype.card ι : ℝ)
  (1 / l) • ∑ i : ι, r • ((Y i)ᵀ * schurElim F * Y i) -
    (r * (schurElim F * Sw).trace) • (1 : Matrix N N ℝ) -
    (1 / l) • ∑ i : ι, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i

/-- Definitional formula for `witnessProblem5AvgLMI`. -/
theorem witnessProblem5AvgLMI_def {ι N n m : Type*} [Fintype ι] [DecidableEq N]
    [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sw : Matrix n n ℝ)
    (Y : ι → Matrix n N ℝ) (Z : ι → Matrix (n ⊕ m) N ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    witnessProblem5AvgLMI Q R r Sw Y Z F =
      (1 / (Fintype.card ι : ℝ)) • ∑ i : ι, r • ((Y i)ᵀ * schurElim F * Y i) -
        (r * (schurElim F * Sw).trace) • (1 : Matrix N N ℝ) -
        (1 / (Fintype.card ι : ℝ)) • ∑ i : ι, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i :=
  rfl

/-- Block-diagonal matrix builder assembling an indexed family of matrices along the diagonal. -/
@[expose] def witnessBlockDiag {ι α β : Type*} [DecidableEq ι] (M : ι → Matrix α β ℝ) :
    Matrix (ι × α) (ι × β) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

/-- Definitional formula for `witnessBlockDiag`. -/
theorem witnessBlockDiag_def {ι α β : Type*} [DecidableEq ι] (M : ι → Matrix α β ℝ) :
    witnessBlockDiag M = Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0 := rfl

/-- Block-matrix data-driven LMI matrix across an ensemble of trajectories before Schur
elimination. -/
@[expose] noncomputable def witnessProblem5BlockLMI {ι N n m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype N] [DecidableEq N] [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sw : Matrix n n ℝ)
    (Y : ι → Matrix n N ℝ) (Z : ι → Matrix (n ⊕ m) N ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Matrix (N ⊕ (ι × m)) (N ⊕ (ι × m)) ℝ :=
  let l : ℝ := (Fintype.card ι : ℝ)
  let Dtilde := witnessBlockDiag Y
  let Ftilde11 := witnessBlockDiag (fun _ : ι ↦ F.toBlocks₁₁)
  let Ftilde12 := witnessBlockDiag (fun _ : ι ↦ F.toBlocks₁₂)
  let Ftilde22 := witnessBlockDiag (fun _ : ι ↦ F.toBlocks₂₂)
  let Itilde : Matrix N (ι × N) ℝ := Matrix.of fun t q ↦ if t = q.2 then 1 else 0
  let eMat : Matrix N N ℝ := -(r * l * (schurElim F * Sw).trace) • (1 : Matrix N N ℝ) -
    ∑ i : ι, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i
  Matrix.fromBlocks (r • (Itilde * Dtildeᵀ * Ftilde11 * Dtilde * Itildeᵀ) + eMat)
    (√r • (Itilde * Dtildeᵀ * Ftilde12)) (√r • (Ftilde12ᵀ * Dtilde * Itildeᵀ)) Ftilde22

/-- Definitional formula for `witnessProblem5BlockLMI`. -/
theorem witnessProblem5BlockLMI_def {ι N n m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype N] [DecidableEq N] [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sw : Matrix n n ℝ)
    (Y : ι → Matrix n N ℝ) (Z : ι → Matrix (n ⊕ m) N ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    witnessProblem5BlockLMI Q R r Sw Y Z F =
      let l : ℝ := (Fintype.card ι : ℝ); let Dtilde := witnessBlockDiag Y
      let Ftilde11 := witnessBlockDiag (fun _ : ι ↦ F.toBlocks₁₁)
      let Ftilde12 := witnessBlockDiag (fun _ : ι ↦ F.toBlocks₁₂)
      let Ftilde22 := witnessBlockDiag (fun _ : ι ↦ F.toBlocks₂₂)
      let Itilde : Matrix N (ι × N) ℝ := Matrix.of fun t q ↦ if t = q.2 then 1 else 0
      let eMat : Matrix N N ℝ := -(r * l * (schurElim F * Sw).trace) • (1 : Matrix N N ℝ) -
        ∑ i : ι, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i
      Matrix.fromBlocks (r • (Itilde * Dtildeᵀ * Ftilde11 * Dtilde * Itildeᵀ) + eMat)
        (√r • (Itilde * Dtildeᵀ * Ftilde12)) (√r • (Ftilde12ᵀ * Dtilde * Itildeᵀ)) Ftilde22 := rfl

private lemma itilde_bdiag_mul {ι N n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype N]
    [DecidableEq N] [Fintype n] (Y : ι → Matrix n N ℝ) (M : Matrix n k ℝ) :
    let Itilde : Matrix N (ι × N) ℝ := Matrix.of fun t q ↦ if t = q.2 then 1 else 0
    let Dtilde := witnessBlockDiag Y
    ∀ t i (u : k), (Itilde * Dtildeᵀ * witnessBlockDiag (fun _ : ι ↦ M)) t (i, u) =
      ((Y i)ᵀ * M) t u := by
  intro Itilde Dtilde t i u
  have hleft : ∀ a : n, (Itilde * Dtildeᵀ) t (i, a) = (Y i) a t := fun a ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Itilde, Dtilde, witnessBlockDiag,
      Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i
    (fun j _ hj ↦ by simp [witnessBlockDiag, hj]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [witnessBlockDiag, Matrix.mul_apply, hleft]

private lemma witnessProblem5BlockLMI_posSemidef_iff {ι N n m : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype N] [DecidableEq N] [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} (hr : 0 ≤ r) (Sw : Matrix n n ℝ)
    (Y : ι → Matrix n N ℝ) (Z : ι → Matrix (n ⊕ m) N ℝ)
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hF22 : F.toBlocks₂₂.PosDef) :
    (witnessProblem5BlockLMI Q R r Sw Y Z F).PosSemidef ↔
      (witnessProblem5AvgLMI Q R r Sw Y Z F).PosSemidef := by
  let l : ℝ := (Fintype.card ι : ℝ); have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr Fintype.card_pos
  let Dtilde := witnessBlockDiag Y
  let Ftilde11 := witnessBlockDiag (fun _ : ι ↦ F.toBlocks₁₁)
  let Ftilde12 := witnessBlockDiag (fun _ : ι ↦ F.toBlocks₁₂)
  let Ftilde22 := witnessBlockDiag (fun _ : ι ↦ F.toBlocks₂₂)
  let Ftilde22Inv := witnessBlockDiag (fun _ : ι ↦ F.toBlocks₂₂⁻¹)
  let Itilde : Matrix N (ι × N) ℝ := Matrix.of fun t q ↦ if t = q.2 then 1 else 0
  let eMat : Matrix N N ℝ := -(r * l * (schurElim F * Sw).trace) • (1 : Matrix N N ℝ) -
    ∑ i : ι, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i
  have hF22t_pos : Ftilde22.PosDef := by
    have hsymm : Ftilde22.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by
      ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j
      · subst hij; simp [Ftilde22, witnessBlockDiag, hF22.isHermitian.isSymm.apply u v]
      · simp [Ftilde22, witnessBlockDiag, hij, Ne.symm hij])
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (Ftilde22 *ᵥ x) =
        ∑ i : ι, (fun u ↦ x (i, u)) ⬝ᵥ (F.toBlocks₂₂ *ᵥ fun u ↦ x (i, u)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Ftilde22,
        witnessBlockDiag, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
    rw [hquad]; obtain ⟨⟨i₀, u₀⟩, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos'
      (fun i _ ↦ by simpa using hF22.posSemidef.dotProduct_mulVec_nonneg _)
      ⟨i₀, Finset.mem_univ i₀,
        by simpa using hF22.dotProduct_mulVec_pos (fun h0 ↦ hi₀ (congrFun h0 u₀))⟩
  have hFtilde22_inv : Ftilde22⁻¹ = Ftilde22Inv := by
    refine Matrix.inv_eq_right_inv ?_; ext ⟨i, u⟩ ⟨j, v⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Ftilde22, Ftilde22Inv, witnessBlockDiag,
      Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
        (Matrix.mul_nonsing_inv F.toBlocks₂₂
          ((Matrix.isUnit_iff_isUnit_det _).mp hF22.isUnit)) u) v
    · simp only [Matrix.one_apply, Prod.mk.injEq, hij, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k <;> [subst hik; simp [hik]]
      simp [hij]
  have hright : ∀ i b s, (Dtilde * Itildeᵀ) (i, b) s = (Y i) b s := fun i b s ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Itilde, Dtilde, witnessBlockDiag,
      Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  have hY11 : ∀ t i u, (Itilde * Dtildeᵀ * Ftilde11) t (i, u) = ((Y i)ᵀ * F.toBlocks₁₁) t u :=
    itilde_bdiag_mul Y F.toBlocks₁₁
  have hY12 : ∀ t i u, (Itilde * Dtildeᵀ * Ftilde12) t (i, u) = ((Y i)ᵀ * F.toBlocks₁₂) t u :=
    itilde_bdiag_mul Y F.toBlocks₁₂
  have h1 : Itilde * Dtildeᵀ * Ftilde11 * Dtilde * Itildeᵀ =
      ∑ i : ι, (Y i)ᵀ * F.toBlocks₁₁ * Y i := by
    ext t s; rw [Matrix.mul_assoc (Itilde * Dtildeᵀ * Ftilde11) Dtilde Itildeᵀ,
      Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hY11 t i, hright i]; simp [Matrix.mul_apply, Finset.sum_mul]
  have h2 : (Itilde * Dtildeᵀ * Ftilde12) * Ftilde22⁻¹ * (Itilde * Dtildeᵀ * Ftilde12)ᵀ =
      ∑ i : ι, (Y i)ᵀ * (F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) * Y i := by
    ext t s; rw [hFtilde22_inv, Matrix.mul_apply (M := Itilde * Dtildeᵀ * Ftilde12 * Ftilde22Inv),
      Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∑ v : m, ((Itilde * Dtildeᵀ * Ftilde12) * Ftilde22Inv) t (i, v) *
          (Itilde * Dtildeᵀ * Ftilde12)ᵀ (i, v) s =
        ∑ v : m, ((Y i)ᵀ * F.toBlocks₁₂ * F.toBlocks₂₂⁻¹) t v * ((Y i)ᵀ * F.toBlocks₁₂)ᵀ v s :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [Matrix.mul_apply (M := Itilde * Dtildeᵀ * Ftilde12), Fintype.sum_prod_type,
          Finset.sum_eq_single i
            (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ftilde22Inv, witnessBlockDiag, hj])
            (fun h ↦ (h (Finset.mem_univ _)).elim),
          show (∑ u : m, (Itilde * Dtildeᵀ * Ftilde12) t (i, u) * Ftilde22Inv (i, u) (i, v)) =
              ((Y i)ᵀ * F.toBlocks₁₂ * F.toBlocks₂₂⁻¹) t v from by
            simp [Ftilde22Inv, witnessBlockDiag, hY12, Matrix.mul_apply],
          Matrix.transpose_apply, Matrix.transpose_apply, hY12 s i v]
    rw [hterm, ← Matrix.mul_apply, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hB12 : (√r • (Itilde * Dtildeᵀ * Ftilde12))ᵀ = √r • (Ftilde12ᵀ * Dtilde * Itildeᵀ) := by
    simp [Matrix.mul_assoc]
  have hschur_sum : (r • (Itilde * Dtildeᵀ * Ftilde11 * Dtilde * Itildeᵀ) + eMat) -
      (√r • (Itilde * Dtildeᵀ * Ftilde12)) * Ftilde22⁻¹ *
        (√r • (Itilde * Dtildeᵀ * Ftilde12))ᵀ = l • witnessProblem5AvgLMI Q R r Sw Y Z F := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Real.mul_self_sqrt hr, h2, h1, witnessProblem5AvgLMI_def]
    have hdiff : r • (∑ i : ι, (Y i)ᵀ * F.toBlocks₁₁ * Y i) -
        r • (∑ i : ι, (Y i)ᵀ * (F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) * Y i) =
        ∑ i : ι, r • ((Y i)ᵀ * schurElim F * Y i) := by
      rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [schurElim_def, Matrix.mul_sub, Matrix.sub_mul]
    rw [add_sub_right_comm, hdiff]; dsimp only [eMat]; have hl_ne : l ≠ 0 := hl_pos.ne'
    ext t s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; field_simp [hl_ne]; ring
  rw [witnessProblem5BlockLMI_def]; dsimp only
  rw [posSemidef_iff_neg_le_zero, ← hB12, Matrix.fromBlocks_neg,
    ← Matrix.transpose_neg, Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ _ _ hF22t_pos]
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [show -(r • (Itilde * Dtildeᵀ * Ftilde11 * Dtilde * Itildeᵀ) + eMat) +
      (√r • (Itilde * Dtildeᵀ * Ftilde12)) * Ftilde22⁻¹ *
        (√r • (Itilde * Dtildeᵀ * Ftilde12))ᵀ =
      -(l • witnessProblem5AvgLMI Q R r Sw Y Z F) from by rw [← hschur_sum]; abel,
    ← posSemidef_iff_neg_le_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hl_pos.le⟩
  have hinv := h.smul (inv_pos.mpr hl_pos).le
  rwa [smul_smul, inv_mul_cancel₀ hl_pos.ne', one_smul] at hinv

/-- Two-trajectory (`l = 2, N = 2`) counterexample on `A = 0, B = 1, Q = 1, R = 1, r = 1 / 2,
Σ = 0` showing that averaging across trajectories yields a strictly larger optimal trace
`1392 / 1000 > 1 = tr(P*)` even when every data matrix `Z i` has full row rank and every
trajectory obeys the exact system dynamics `Y i = fromCols A B * Z i`. -/
theorem erratum7_averaged_l2_counterexample_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r : ℝ := 1 / 2
    let Sw : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Z : Fin 2 → Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ := fun i ↦
      if i = 0 then Matrix.fromRows !![1, 0] !![0, 1] else Matrix.fromRows !![0, 2] !![2, 0]
    let Y : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun i ↦ Matrix.fromCols A B * Z i
    let F : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks ((7 / 5 : ℝ) • 1) ((1 / 50 : ℝ) • 1) ((1 / 50 : ℝ) • 1) ((1 / 20 : ℝ) • 1)
    let M : Matrix (Fin 1) (Fin 1) ℝ := (1392 / 1000 : ℝ) • 1
    discountedPStar A B Q R r = 1 ∧ (discountedPStar A B Q R r).trace < M.trace ∧
      (∀ i : Fin 2, IsUnit ((Z i).submatrix finSumFinEquiv.symm id) ∧
        (Z i) (Sum.inl 0) 1 = (Y i) 0 0) ∧
      F.IsSymm ∧ M.IsSymm ∧ F.toBlocks₂₂.PosDef ∧ (problem4Constraint2 F M).PosSemidef ∧
      (witnessProblem5AvgLMI Q R r Sw Y Z F).PosSemidef ∧
      (witnessProblem5BlockLMI Q R r Sw Y Z F).PosSemidef := by
  intro A B Q R r Sw Z Y F M
  have hr : r ∈ Set.Ioc (0 : ℝ) 1 := by norm_num [r]
  have hQ : Q.PosDef := Matrix.PosDef.one; have hR : R.PosDef := Matrix.PosDef.one
  have hstab : Matrix.IsStabilizable A B :=
    Matrix.isStabilizable_iff.mpr ⟨0, by simpa [A] using Matrix.isSchurStable_zero⟩
  have hdet : Matrix.IsDetectable A (CFC.sqrt Q) := isDetectable_cfc_sqrt_of_posDef A hQ
  have hP1 : discountedPStar A B Q R r = 1 := by
    have hDARE : IsStabilizingDiscountedDARE A B Q R r 1 := by
      refine isStabilizingDiscountedDARE_iff.mpr ⟨Matrix.PosDef.one.posSemidef, ?_, ?_⟩
      · simp [discountedRiccatiStep_def, A, Q]
      · rw [isDiscountAdmissibleGain_iff,
          show discountedGain A B R r 1 = 0 from by simp [discountedGain_def, A],
          Matrix.mul_zero, add_zero]
        dsimp only [A]; rw [smul_zero]; exact Matrix.isSchurStable_zero
    exact ((existsUnique_isStabilizingDiscountedDARE hQ.posSemidef hR hstab hdet hr).unique
      (isStabilizingDiscountedDARE_discountedPStar hQ.posSemidef hR hstab hdet hr) hDARE)
  have htr : (discountedPStar A B Q R r).trace < M.trace := by rw [hP1]; simp [M]; norm_num
  have hZ_rank : ∀ i : Fin 2, IsUnit ((Z i).submatrix finSumFinEquiv.symm id) ∧
      (Z i) (Sum.inl 0) 1 = (Y i) 0 0 := fun i ↦ by
    have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
    have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
    fin_cases i <;> exact ⟨by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [Z, h0, h1],
      by simp [Z, Y, A, B, Matrix.mul_apply, Fintype.sum_sum_type]⟩
  have hF_symm : F.IsSymm := by ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [F])
  have hM_symm : M.IsSymm := by ext i j; fin_cases i; fin_cases j; simp [M]
  have hF22 : F.toBlocks₂₂.PosDef := by
    simpa [F] using Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 20)
  have hschur_F : schurElim F = M := by
    rw [schurElim_def, show F.toBlocks₂₂⁻¹ = (20 : ℝ) • 1 from Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i; fin_cases j; simp [F])]
    (ext i j; fin_cases i; fin_cases j; simp [F, M]); norm_num
  have hC2_psd : (problem4Constraint2 F M).PosSemidef := by
    rw [posSemidef_iff_neg_le_zero, problem4Constraint2_def, Matrix.fromBlocks_neg,
      ← Matrix.transpose_neg,
      Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ (-(F.toBlocks₁₁ - M)) (-F.toBlocks₁₂) hF22]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [show -(F.toBlocks₁₁ - M) + F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ =
        -(schurElim F - M) from by rw [schurElim_def]; abel, hschur_F, sub_self, neg_zero]
  have hAvg_psd : (witnessProblem5AvgLMI Q R r Sw Y Z F).PosSemidef := by
    have hval : witnessProblem5AvgLMI Q R r Sw Y Z F =
        !![3092 / 1000, -50 / 1000; -50 / 1000, 23 / 1000] := by
      rw [witnessProblem5AvgLMI_def, hschur_F]
      (ext a b; fin_cases a <;> fin_cases b <;> simp [Y, Z, A, B, Q, R, r, Sw, F, M,
        augmentedWeightMatrix_def, Fin.sum_univ_two, Fintype.sum_sum_type, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.smul_apply]); all_goals norm_num
    rw [hval]; refine posSemidef_of_isSymm_of_forall_nonneg
      (by ext a b; fin_cases a <;> fin_cases b <;> simp) fun v ↦ ?_
    rw [show v ⬝ᵥ (!![3092 / 1000, -50 / 1000; -50 / 1000, (23 / 1000 : ℝ)] *ᵥ v) =
        (10 * (5 * v 0 - v 1) ^ 2 + 2842 * v 0 ^ 2 + 13 * v 1 ^ 2) / 1000 from by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]; positivity
  exact ⟨hP1, htr, hZ_rank, hF_symm, hM_symm, hF22, hC2_psd, hAvg_psd,
    (witnessProblem5BlockLMI_posSemidef_iff (by norm_num [r]) Sw Y Z hF22).mpr hAvg_psd⟩

end Erratum7

end Papers.arxiv_2412_17230
