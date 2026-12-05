module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raman Goyal, Dhrubajit Chowdhury, Shantanu
   Rane, "System Design Approach for Control of Differentially Private Dynamical Systems",
   arXiv:2403.08065 (v1), https://arxiv.org/abs/2403.08065v1, DOI:
   https://doi.org/10.23919/ACC60939.2024.10644971. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TrajectoryGaussianMechanism
public import PaperLib.Optimization.Control.OutputFeedbackLMI
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Papers.arxiv_2403_08065.ProblemFormulation

import PaperLib.LinearAlgebra.Matrix.TraceInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Privacy-Induced Kalman Estimation-Error Lower Bounds and Loewner Counterexample

This module formalizes Lemma 3 of Section `\label{s:prob}` in Raman Goyal, Dhrubajit Chowdhury,
and Shantanu Rane, *"System Design Approach for Control of Differentially Private Dynamical
Systems"* (`arXiv:2403.08065v1`), establishing:

1. **Maximum column squared-norm functional (`colNormSqMax`)**: column-norm upper bounds on the
   diagonal entries of `Cᵀ * C` and strict positivity for matrices with positive largest singular
   value (`colNormSqMax_pos_of_largestSingularValue_pos`).
2. **Repaired Lemma 3 (privacy-induced Kalman estimation-error trace lower bound)**: under
   $\delta \in [10^{-5}, 10^{-1}]$, $\sigma = \bar{S}(C)\,\beta\,\kappa(\delta, \varepsilon)$, and
   the privacy-level bound on $\varepsilon$, both the *a posteriori* Kalman error covariance
   `Sigma_post` and the steady-state *a priori* Kalman error covariance `Sigma_prior` satisfy the
   strict trace lower bounds `tr(E_under) < tr(Sigma_post)` and `tr(E_under) < tr(Sigma_prior)`
   (`kalmanErrorCov_trace_gt_of_privacy_bound`, `kalmanErrorCov_trace_gt_of_colNormSqMax`).
3. **Explicit $2 \times 2$ counterexample to the matrix Loewner claim**:
   `exists_not_posDef_sub_of_paper_lemma3` constructs a 2-state plant satisfying every hypothesis
   of Lemma 3 and the strict trace lower bounds while both matrix Loewner differences
   `Sigma_post - E_under` and `Sigma_prior - E_under` have strictly negative $(1, 1)$ entry and
   therefore fail positive definiteness and positive semidefiniteness.

## Main declarations

- `Papers.arxiv_2403_08065.colNormSqMax`,
  `Papers.arxiv_2403_08065.colNormSqMax_def`,
  `Papers.arxiv_2403_08065.colNormSqMax_of_isEmpty`,
  `Papers.arxiv_2403_08065.colNormSqMax_nonneg`,
  `Papers.arxiv_2403_08065.sum_sq_col_le_colNormSqMax`,
  `Papers.arxiv_2403_08065.diag_transpose_mul_self_le_colNormSqMax`,
  `Papers.arxiv_2403_08065.colNormSqMax_pos_of_largestSingularValue_pos`.
- `Papers.arxiv_2403_08065.kalmanErrorCov_trace_gt_of_privacy_bound`,
  `Papers.arxiv_2403_08065.kalmanErrorCov_trace_gt_of_colNormSqMax`,
  `Papers.arxiv_2403_08065.exists_not_posDef_sub_of_paper_lemma3`.

## Source correspondence

From `main.tex` (`arXiv:2403.08065v1`), Section `\label{s:prob}`:

- Lemma 3 (compiled lines 220–233, Privacy lower bound on estimation error covariance):
  `colNormSqMax`, `kalmanErrorCov_trace_gt_of_privacy_bound`,
  `kalmanErrorCov_trace_gt_of_colNormSqMax`, and `exists_not_posDef_sub_of_paper_lemma3`.

## Formalization Notes

- Section `\label{s:prob}`, Lemma 3 (lines 220–233) of `arXiv:2403.08065v1`:
  1. The lemma states that under the privacy bound on $\varepsilon$, the estimation error covariance
     satisfies the strict matrix Loewner inequality $\mathbb{E}[e_k e_k^\top] > \underbar{E}$ in
     addition to $\mathrm{tr}(\mathbb{E}[e_k e_k^\top]) > \mathrm{tr}(\underbar{E})$.
     While the scalar trace lower bound holds strictly whenever $\delta \in [10^{-5}, 10^{-1}]$
     (since $Q^{-1}(\delta) > 1$ implies $\kappa(\delta, \varepsilon)^{-1} < \varepsilon$), the
     matrix Loewner inequality $\overline{\Sigma} - \underbar{E} \succ 0$ (and likewise
     $\Sigma - \underbar{E} \succ 0$) can fail in two or more state dimensions when process and
     privacy noise are concentrated in one coordinate while $\underbar{E}$ weights another
     (`exists_not_posDef_sub_of_paper_lemma3`).
  2. In the proof (line 230), the *a priori* Riccati recursion prints $B W^p W^\top$ in place of
     the dimensionally consistent input-privacy covariance contribution $B W^p B^\top$ appearing in
     $\Psi = D W D^\top + B W^p B^\top$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_08065

/-! ### Lemma 3: Privacy-Induced Estimation-Error Trace Lower Bound & Loewner Counterexample -/

section Lemma3ErrorLowerBound

/-- Maximum squared Euclidean column norm `max_{j} ∑_{i} C_{i, j}^2 = max_{j} (Cᵀ * C)_{j, j}`
of a measurement matrix `C : Matrix n_y nₓ ℝ` (returning `0` when `nₓ` is empty). -/
def colNormSqMax {n_y nₓ : Type*} [Fintype n_y] [Fintype nₓ] (C : Matrix n_y nₓ ℝ) : ℝ :=
  @dite ℝ (Nonempty nₓ) (Classical.propDecidable _)
    (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty (fun j : nₓ ↦ ∑ i : n_y, (C i j) ^ 2))
    (fun _ ↦ 0)

/-- Unfolding formula for `colNormSqMax` on a nonempty state index type. -/
theorem colNormSqMax_def {n_y nₓ : Type*} [Fintype n_y] [Fintype nₓ] [Nonempty nₓ]
    (C : Matrix n_y nₓ ℝ) :
    colNormSqMax C =
      Finset.univ.sup' Finset.univ_nonempty (fun j : nₓ ↦ ∑ i : n_y, (C i j) ^ 2) :=
  dite_eq_left ‹Nonempty nₓ›

/-- On an empty column index type, `colNormSqMax C` vanishes. -/
@[simp, grind =]
theorem colNormSqMax_of_isEmpty {n_y nₓ : Type*} [Fintype n_y] [Fintype nₓ] [IsEmpty nₓ]
    (C : Matrix n_y nₓ ℝ) :
    colNormSqMax C = 0 :=
  dite_eq_right (not_nonempty_iff.mpr ‹IsEmpty nₓ›)

/-- `colNormSqMax C` is always nonnegative. -/
theorem colNormSqMax_nonneg {n_y nₓ : Type*} [Fintype n_y] [Fintype nₓ]
    (C : Matrix n_y nₓ ℝ) :
    0 ≤ colNormSqMax C := by
  by_cases hne : Nonempty nₓ
  · rw [colNormSqMax_def]
    obtain ⟨j₀⟩ := hne
    exact (Finset.sum_nonneg fun i _ ↦ sq_nonneg (C i j₀)).trans
      (Finset.le_sup' (fun j : nₓ ↦ ∑ i : n_y, (C i j) ^ 2) (Finset.mem_univ j₀))
  · have : IsEmpty nₓ := not_nonempty_iff.mp hne
    simp

/-- Every column squared Euclidean norm is bounded above by `colNormSqMax C`. -/
theorem sum_sq_col_le_colNormSqMax {n_y nₓ : Type*} [Fintype n_y] [Fintype nₓ]
    (C : Matrix n_y nₓ ℝ) (j : nₓ) :
    ∑ i : n_y, (C i j) ^ 2 ≤ colNormSqMax C := by
  have hne : Nonempty nₓ := ⟨j⟩
  rw [colNormSqMax_def]
  exact Finset.le_sup' (fun k : nₓ ↦ ∑ i : n_y, (C i k) ^ 2) (Finset.mem_univ j)

/-- Every diagonal entry of `Cᵀ * C` is bounded above by `colNormSqMax C`. -/
theorem diag_transpose_mul_self_le_colNormSqMax {n_y nₓ : Type*} [Fintype n_y] [Fintype nₓ]
    (C : Matrix n_y nₓ ℝ) (j : nₓ) :
    (Cᵀ * C) j j ≤ colNormSqMax C := by
  have hdiag : (Cᵀ * C) j j = ∑ i : n_y, (C i j) ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [hdiag]
  exact sum_sq_col_le_colNormSqMax C j

/-- If `C` has strictly positive largest singular value, then `0 < colNormSqMax C`. -/
theorem colNormSqMax_pos_of_largestSingularValue_pos {n_y nₓ : Type*}
    [Fintype n_y] [Fintype nₓ] [DecidableEq nₓ] [Nonempty nₓ]
    {C : Matrix n_y nₓ ℝ} (hS : 0 < Matrix.largestSingularValue C) :
    0 < colNormSqMax C := by
  by_contra! hle
  have hC0 : C = 0 := by
    ext i j
    have hsum_le : ∑ i' : n_y, (C i' j) ^ 2 ≤ 0 :=
      (sum_sq_col_le_colNormSqMax C j).trans hle
    have hsq_le : (C i j) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun i' : n_y ↦ (C i' j) ^ 2)
        (fun i' _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum_le
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  have hS0 : Matrix.largestSingularValue C = 0 := by
    rw [hC0, Matrix.largestSingularValue_def]
    set hH := (Matrix.posSemidef_conjTranspose_mul_self (0 : Matrix n_y nₓ ℝ)).1
    have hH0 : (0 : Matrix n_y nₓ ℝ)ᴴ * (0 : Matrix n_y nₓ ℝ) = 0 := by simp
    have hH0_char : ((0 : Matrix n_y nₓ ℝ)ᴴ * (0 : Matrix n_y nₓ ℝ)).charpoly =
        Polynomial.X ^ Fintype.card nₓ := by
      rw [hH0, Matrix.charpoly_zero]
    have hchar := hH0_char.symm.trans hH.charpoly_eq
    have heig0 : ∀ i : nₓ, hH.eigenvalues i = 0 := fun i ↦ by
      have heval := congrArg (Polynomial.eval (hH.eigenvalues i)) hchar
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_pow, RCLike.ofReal_real_eq_id, id_eq] at heval
      have hprod0 : (∏ x : nₓ, (hH.eigenvalues i - hH.eigenvalues x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      rw [hprod0] at heval
      exact eq_zero_of_pow_eq_zero heval
    have hrange0 : Set.range hH.eigenvalues = {0} := by
      ext μ
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ heig0 i, fun h ↦ ⟨Classical.arbitrary nₓ, h ▸ heig0 _⟩⟩
    rw [hrange0, csSup_singleton, Real.sqrt_zero]
  linarith

private lemma posSemidef_trace_nonneg {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) : 0 ≤ M.trace :=
  Finset.sum_nonneg fun _i _ ↦ hM.diag_nonneg

private lemma posDef_trace_pos {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : 0 < M.trace :=
  Finset.sum_pos (fun _i _ ↦ hM.diag_pos) Finset.univ_nonempty

/-- **Repaired Lemma 3 (privacy-induced Kalman estimation-error trace lower bound)**:
when `δ ∈ [10⁻⁵, 10⁻¹]`, `0 < ε`, `0 < β`, `0 < Matrix.largestSingularValue C`, `Ψ ≻ 0`,
`V + V_p = σ² I_{n_y}` with `σ = Matrix.largestSingularValue C * β * κ(δ, ε)`,
`(Cᵀ * C)_{j, j} ≤ C_u²` (`0 < C_u`), `0 < tr(E_under)`, and
`ε ≤ √(Matrix.largestSingularValue C ^ 2 * β ^ 2 * (nₓ - tr(E_under) * leastRealEig Ψ ⁻¹) /
  (tr(E_under) * C_u ^ 2))`,
any positive-definite steady-state Kalman *a priori* error covariance
`Sigma_prior = A * Sigma_post * Aᵀ + Ψ`
(`Sigma_post = (Sigma_prior⁻¹ + Cᵀ * (V + V_p)⁻¹ * C)⁻¹`) satisfies BOTH
`tr(E_under) < tr(Sigma_post)` AND `tr(E_under) < tr(Sigma_prior)`. -/
theorem kalmanErrorCov_trace_gt_of_privacy_bound {nₓ n_y : Type*}
    [Fintype nₓ] [Fintype n_y] [DecidableEq nₓ] [DecidableEq n_y] [Nonempty nₓ]
    (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ)
    (Ψ Sigma_prior E_under : Matrix nₓ nₓ ℝ) (V_y V_yp : Matrix n_y n_y ℝ)
    {β ε δ C_u : ℝ}
    (hβ : 0 < β) (hε : 0 < ε)
    (hδ_lo : (1 / 100000 : ℝ) ≤ δ) (hδ_hi : δ ≤ (1 / 10 : ℝ))
    (hSC : 0 < Matrix.largestSingularValue C)
    (hCu : 0 < C_u) (hCu_diag : ∀ j : nₓ, (Cᵀ * C) j j ≤ C_u ^ 2)
    (hΨ : Ψ.PosDef) (hSigma : Sigma_prior.PosDef)
    (hEtr : 0 < E_under.trace)
    (hVy_sum : V_y + V_yp =
      ((Matrix.largestSingularValue C * β *
        InformationTheory.gaussianMechanismScale δ ε) ^ 2) • (1 : Matrix n_y n_y ℝ))
    (hRic : Sigma_prior = ProbabilityTheory.kalmanCovarianceStep A C Ψ (V_y + V_yp) Sigma_prior)
    (hEps : ε ≤ √((Matrix.largestSingularValue C ^ 2 * β ^ 2 *
        ((Fintype.card nₓ : ℝ) - E_under.trace * (Matrix.leastRealEig Ψ)⁻¹)) /
      (E_under.trace * C_u ^ 2))) :
    let Sigma_post := ProbabilityTheory.kalmanMeasUpdateCov C (V_y + V_yp) Sigma_prior
    E_under.trace < Sigma_post.trace ∧ E_under.trace < Sigma_prior.trace := by
  intro Sigma_post
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) hδ_lo
  have hδ_Ioc : δ ∈ Set.Ioc (0 : ℝ) (1 / 10) := ⟨hδ_pos, hδ_hi⟩
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hδ_pos, by linarith⟩
  set κ : ℝ := InformationTheory.gaussianMechanismScale δ ε
  have hκ_pos : 0 < κ := InformationTheory.gaussianMechanismScale_pos hε hδ_Ioo
  have hκ_inv_lt : κ⁻¹ < ε := InformationTheory.inv_gaussianMechanismScale_lt hδ_Ioc hε
  set σ : ℝ := Matrix.largestSingularValue C * β * κ
  have hσ_pos : 0 < σ := by positivity
  have hR_pos : (V_y + V_yp).PosDef := by
    rw [hVy_sum]
    exact Matrix.PosDef.one.smul (sq_pos_of_pos hσ_pos)
  have hR_inv : (V_y + V_yp)⁻¹ = ((σ ^ 2)⁻¹) • (1 : Matrix n_y n_y ℝ) := by
    rw [hVy_sum]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (sq_pos_of_pos hσ_pos).ne', one_smul]
  have hSigma_post_pos : Sigma_post.PosDef :=
    ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef C hSigma hR_pos
  have hSigma_post_inv : Sigma_post⁻¹ = Sigma_prior⁻¹ + Cᵀ * (V_y + V_yp)⁻¹ * C :=
    ProbabilityTheory.inv_kalmanMeasUpdateCov_eq_precision C hSigma hR_pos
  have htr_post_inv :
      Sigma_post⁻¹.trace = Sigma_prior⁻¹.trace + (Cᵀ * (V_y + V_yp)⁻¹ * C).trace := by
    rw [hSigma_post_inv, Matrix.trace_add]
  have hmeas_tr_le : (Cᵀ * (V_y + V_yp)⁻¹ * C).trace ≤
      (σ ^ 2)⁻¹ * ((Fintype.card nₓ : ℝ) * C_u ^ 2) := by
    rw [hR_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg σ))
    calc (Cᵀ * C).trace
        = ∑ j : nₓ, (Cᵀ * C) j j := rfl
      _ ≤ ∑ _j : nₓ, C_u ^ 2 := Finset.sum_le_sum fun j _ ↦ hCu_diag j
      _ = (Fintype.card nₓ : ℝ) * C_u ^ 2 := by simp
  have hmeas_tr_lt : (Cᵀ * (V_y + V_yp)⁻¹ * C).trace <
      ((Fintype.card nₓ : ℝ) * C_u ^ 2 * ε ^ 2) /
        (Matrix.largestSingularValue C ^ 2 * β ^ 2) := by
    have hκ_sq_lt : (κ⁻¹) ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ hκ_inv_lt (inv_nonneg.mpr hκ_pos.le) (by norm_num)
    have hσ_inv_eq : (σ ^ 2)⁻¹ = (Matrix.largestSingularValue C ^ 2 * β ^ 2)⁻¹ * (κ⁻¹) ^ 2 := by
      simp only [σ]
      ring
    have hfac_pos : 0 < (Fintype.card nₓ : ℝ) * C_u ^ 2 /
        (Matrix.largestSingularValue C ^ 2 * β ^ 2) := by
      positivity
    have hstrict : ((Fintype.card nₓ : ℝ) * C_u ^ 2 /
        (Matrix.largestSingularValue C ^ 2 * β ^ 2)) * (κ⁻¹) ^ 2 <
        ((Fintype.card nₓ : ℝ) * C_u ^ 2 /
        (Matrix.largestSingularValue C ^ 2 * β ^ 2)) * ε ^ 2 :=
      mul_lt_mul_of_pos_left hκ_sq_lt hfac_pos
    have hL : (σ ^ 2)⁻¹ * ((Fintype.card nₓ : ℝ) * C_u ^ 2) =
        ((Fintype.card nₓ : ℝ) * C_u ^ 2 /
          (Matrix.largestSingularValue C ^ 2 * β ^ 2)) * (κ⁻¹) ^ 2 := by
      rw [hσ_inv_eq]
      ring
    have hR : ((Fintype.card nₓ : ℝ) * C_u ^ 2 * ε ^ 2) /
          (Matrix.largestSingularValue C ^ 2 * β ^ 2) =
        ((Fintype.card nₓ : ℝ) * C_u ^ 2 /
          (Matrix.largestSingularValue C ^ 2 * β ^ 2)) * ε ^ 2 := by
      ring
    linarith
  have hEps_sq : ε ^ 2 ≤
      (Matrix.largestSingularValue C ^ 2 * β ^ 2 *
        ((Fintype.card nₓ : ℝ) - E_under.trace * (Matrix.leastRealEig Ψ)⁻¹)) /
      (E_under.trace * C_u ^ 2) := by
    have hpow := pow_le_pow_left₀ hε.le hEps 2
    have hrad_nonneg : 0 ≤
        (Matrix.largestSingularValue C ^ 2 * β ^ 2 *
          ((Fintype.card nₓ : ℝ) - E_under.trace * (Matrix.leastRealEig Ψ)⁻¹)) /
        (E_under.trace * C_u ^ 2) := by
      by_contra! hneg
      have hsq0 : √((Matrix.largestSingularValue C ^ 2 * β ^ 2 *
          ((Fintype.card nₓ : ℝ) - E_under.trace * (Matrix.leastRealEig Ψ)⁻¹)) /
        (E_under.trace * C_u ^ 2)) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
      linarith
    rwa [Real.sq_sqrt hrad_nonneg] at hpow
  have hEps_rearr :
      ((Fintype.card nₓ : ℝ) * C_u ^ 2 * ε ^ 2) /
          (Matrix.largestSingularValue C ^ 2 * β ^ 2) ≤
        (Fintype.card nₓ : ℝ) ^ 2 / E_under.trace -
          (Fintype.card nₓ : ℝ) / Matrix.leastRealEig Ψ := by
    have hfac_pos : 0 < ((Fintype.card nₓ : ℝ) * C_u ^ 2) /
        (Matrix.largestSingularValue C ^ 2 * β ^ 2) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hEps_sq hfac_pos.le
    have hleig_pos : 0 < Matrix.leastRealEig Ψ := hΨ.leastRealEig_pos
    have hsimp_lhs :
        (((Fintype.card nₓ : ℝ) * C_u ^ 2) /
            (Matrix.largestSingularValue C ^ 2 * β ^ 2)) * ε ^ 2 =
          ((Fintype.card nₓ : ℝ) * C_u ^ 2 * ε ^ 2) /
            (Matrix.largestSingularValue C ^ 2 * β ^ 2) := by
      ring
    have hsimp_rhs :
        (((Fintype.card nₓ : ℝ) * C_u ^ 2) /
            (Matrix.largestSingularValue C ^ 2 * β ^ 2)) *
          ((Matrix.largestSingularValue C ^ 2 * β ^ 2 *
            ((Fintype.card nₓ : ℝ) - E_under.trace * (Matrix.leastRealEig Ψ)⁻¹)) /
          (E_under.trace * C_u ^ 2)) =
          (Fintype.card nₓ : ℝ) ^ 2 / E_under.trace -
            (Fintype.card nₓ : ℝ) / Matrix.leastRealEig Ψ := by
      field_simp [hSC.ne', hβ.ne', hCu.ne', hEtr.ne', hleig_pos.ne']
    rwa [hsimp_lhs, hsimp_rhs] at hmul
  have hSigma_ge_Ψ : (Sigma_prior - Ψ).PosSemidef := by
    have hric' : Sigma_prior - Ψ = A * Sigma_post * Aᵀ := by
      rw [hRic, ProbabilityTheory.kalmanCovarianceStep_eq_mul_measUpdateCov]
      abel
    rw [hric']
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigma_post_pos.posSemidef.mul_mul_conjTranspose_same A
  have hSigma_inv_le_Ψ_inv : Sigma_prior⁻¹.trace ≤ Ψ⁻¹.trace := by
    have hdiff := posSemidef_trace_nonneg (Matrix.PosDef.inv_le_inv_of_le hΨ hSigma_ge_Ψ)
    rw [Matrix.trace_sub, sub_nonneg] at hdiff
    exact hdiff
  have hSigma_inv_le_eig : Sigma_prior⁻¹.trace ≤ (Fintype.card nₓ : ℝ) / Matrix.leastRealEig Ψ :=
    hSigma_inv_le_Ψ_inv.trans hΨ.trace_inv_le_card_div_leastRealEig
  have hpost_inv_lt : Sigma_post⁻¹.trace < (Fintype.card nₓ : ℝ) ^ 2 / E_under.trace := by
    linarith [htr_post_inv, hmeas_tr_lt, hEps_rearr, hSigma_inv_le_eig]
  have hcs := hSigma_post_pos.card_sq_le_trace_mul_trace_inv
  have htr_post_pos : 0 < Sigma_post.trace := posDef_trace_pos hSigma_post_pos
  have hcard_lt : (Fintype.card nₓ : ℝ) ^ 2 <
      Sigma_post.trace * ((Fintype.card nₓ : ℝ) ^ 2 / E_under.trace) :=
    lt_of_le_of_lt hcs (mul_lt_mul_of_pos_left hpost_inv_lt htr_post_pos)
  have hpost_gt : E_under.trace < Sigma_post.trace := by
    have hfac_pos : 0 < E_under.trace / (Fintype.card nₓ : ℝ) ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_right hcard_lt hfac_pos
    have hcard_ne : ((Fintype.card nₓ : ℝ) ^ 2) ≠ 0 := by positivity
    have hL : (Fintype.card nₓ : ℝ) ^ 2 * (E_under.trace / (Fintype.card nₓ : ℝ) ^ 2) =
        E_under.trace := by
      field_simp [hcard_ne]
    have hR : Sigma_post.trace * ((Fintype.card nₓ : ℝ) ^ 2 / E_under.trace) *
          (E_under.trace / (Fintype.card nₓ : ℝ) ^ 2) = Sigma_post.trace := by
      field_simp [hcard_ne, hEtr.ne']
    rwa [hL, hR] at hmul
  have hpost_le_prior : Sigma_post.trace ≤ Sigma_prior.trace := by
    have hinv_diff : (Sigma_post⁻¹ - Sigma_prior⁻¹).PosSemidef := by
      rw [hSigma_post_inv, add_sub_cancel_left]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hR_pos.inv.posSemidef.conjTranspose_mul_mul_same C
    have hcov_diff := posSemidef_trace_nonneg (Matrix.PosDef.inv_le_inv_of_le hSigma.inv hinv_diff)
    cases hSigma_post_pos.isUnit.nonempty_invertible
    cases hSigma.isUnit.nonempty_invertible
    rw [Matrix.inv_inv_of_invertible Sigma_post, Matrix.inv_inv_of_invertible Sigma_prior,
      Matrix.trace_sub, sub_nonneg] at hcov_diff
    exact hcov_diff
  exact ⟨hpost_gt, hpost_gt.trans_le hpost_le_prior⟩

/-- **Repaired Lemma 3 (column-norm specialization)**: instantiation of
`kalmanErrorCov_trace_gt_of_privacy_bound` with `C_u = √(colNormSqMax C)`. -/
theorem kalmanErrorCov_trace_gt_of_colNormSqMax {nₓ n_y : Type*}
    [Fintype nₓ] [Fintype n_y] [DecidableEq nₓ] [DecidableEq n_y] [Nonempty nₓ]
    (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ)
    (Ψ Sigma_prior E_under : Matrix nₓ nₓ ℝ) (V_y V_yp : Matrix n_y n_y ℝ)
    {β ε δ : ℝ}
    (hβ : 0 < β) (hε : 0 < ε)
    (hδ_lo : (1 / 100000 : ℝ) ≤ δ) (hδ_hi : δ ≤ (1 / 10 : ℝ))
    (hSC : 0 < Matrix.largestSingularValue C)
    (hΨ : Ψ.PosDef) (hSigma : Sigma_prior.PosDef)
    (hEtr : 0 < E_under.trace)
    (hVy_sum : V_y + V_yp =
      ((Matrix.largestSingularValue C * β *
        InformationTheory.gaussianMechanismScale δ ε) ^ 2) • (1 : Matrix n_y n_y ℝ))
    (hRic : Sigma_prior = ProbabilityTheory.kalmanCovarianceStep A C Ψ (V_y + V_yp) Sigma_prior)
    (hEps : ε ≤ √((Matrix.largestSingularValue C ^ 2 * β ^ 2 *
        ((Fintype.card nₓ : ℝ) - E_under.trace * (Matrix.leastRealEig Ψ)⁻¹)) /
      (E_under.trace * colNormSqMax C))) :
    let Sigma_post := ProbabilityTheory.kalmanMeasUpdateCov C (V_y + V_yp) Sigma_prior
    E_under.trace < Sigma_post.trace ∧ E_under.trace < Sigma_prior.trace := by
  have hcol_pos : 0 < colNormSqMax C := colNormSqMax_pos_of_largestSingularValue_pos hSC
  have hCu_pos : 0 < √(colNormSqMax C) := Real.sqrt_pos.mpr hcol_pos
  have hCu_sq : √(colNormSqMax C) ^ 2 = colNormSqMax C := Real.sq_sqrt hcol_pos.le
  have hCu_diag : ∀ j : nₓ, (Cᵀ * C) j j ≤ √(colNormSqMax C) ^ 2 := fun j ↦ by
    rw [hCu_sq]
    exact diag_transpose_mul_self_le_colNormSqMax C j
  rw [← hCu_sq] at hEps
  exact kalmanErrorCov_trace_gt_of_privacy_bound A C Ψ Sigma_prior E_under V_y V_yp
    hβ hε hδ_lo hδ_hi hSC hCu_pos hCu_diag hΨ hSigma hEtr hVy_sum hRic hEps

/-- **Counterexample to the matrix Loewner inequality in Lemma 3**: on a 2-state system
(`A = (1 / 2) • 1`, `B = C = D = 1`, `Ψ = diag(100, 1 / 100)`, `E_under = diag(1 / 1000, 3 / 200)`,
`β = 1`, `ε = 1`, `δ = 1 / 10`), every hypothesis of Lemma 3 is satisfied and the scalar trace
lower bounds `tr(E_under) < tr(Sigma_post)` and `tr(E_under) < tr(Sigma_prior)` hold, yet BOTH
matrix Loewner differences `Sigma_post - E_under` and `Sigma_prior - E_under` fail positive
definiteness (and positive semidefiniteness) because their `(1, 1)` entries are strictly
negative. -/
theorem exists_not_posDef_sub_of_paper_lemma3 :
    ∃ (A B C D W W_p Sigma_prior E_under : Matrix (Fin 2) (Fin 2) ℝ)
      (V V_p : Matrix (Fin 2) (Fin 2) ℝ) (β ε δ : ℝ),
      let Ψ := D * W * Dᵀ + B * W_p * Bᵀ
      let Sigma_post := ProbabilityTheory.kalmanMeasUpdateCov C (V + V_p) Sigma_prior
      0 < β ∧ 0 < ε ∧ (1 / 100000 : ℝ) ≤ δ ∧ δ ≤ (1 / 10 : ℝ) ∧
      0 < Matrix.largestSingularValue C ∧
      W.PosDef ∧ W_p.PosDef ∧ V.PosDef ∧ V_p.PosDef ∧
      Ψ.PosDef ∧ Sigma_prior.PosDef ∧ E_under.PosDef ∧ 0 < E_under.trace ∧
      V + V_p =
        ((Matrix.largestSingularValue C * β *
          InformationTheory.gaussianMechanismScale δ ε) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      Sigma_prior = ProbabilityTheory.kalmanCovarianceStep A C Ψ (V + V_p) Sigma_prior ∧
      ε ≤ √((Matrix.largestSingularValue C ^ 2 * β ^ 2 *
          ((Fintype.card (Fin 2) : ℝ) - E_under.trace * (Matrix.leastRealEig Ψ)⁻¹)) /
        (E_under.trace * colNormSqMax C)) ∧
      E_under.trace < Sigma_post.trace ∧ E_under.trace < Sigma_prior.trace ∧
      ¬ (Sigma_post - E_under).PosDef ∧ ¬ (Sigma_prior - E_under).PosDef ∧
      ¬ (Sigma_post - E_under).PosSemidef ∧ ¬ (Sigma_prior - E_under).PosSemidef := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • I2
  let Ψ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![100, 1 / 100]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![50, 1 / 200]
  let W_p : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![50, 1 / 200]
  let E_under : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 1000, 3 / 200]
  set β : ℝ := 1
  set ε : ℝ := 1
  set δ : ℝ := 1 / 10
  have hβ : 0 < β := by norm_num
  have hε : 0 < ε := by norm_num
  have hδ_lo : (1 / 100000 : ℝ) ≤ δ := by norm_num
  have hδ_hi : δ ≤ (1 / 10 : ℝ) := by norm_num
  have hδ_Ioc : δ ∈ Set.Ioc (0 : ℝ) (1 / 10) := ⟨by norm_num, hδ_hi⟩
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hz_gt : 1 < InformationTheory.gaussianTailQInv δ :=
    InformationTheory.one_lt_gaussianTailQInv_of_le_one_tenth hδ_Ioc
  set σ : ℝ := InformationTheory.gaussianMechanismScale δ ε
  have hσ_gt : 1 < σ := by
    rw [show σ = (InformationTheory.gaussianTailQInv δ +
        √(InformationTheory.gaussianTailQInv δ ^ 2 + 2)) / 2 by
      simp only [σ]
      rw [InformationTheory.gaussianMechanismScale_def]
      norm_num [ε]]
    have hs : 1 < √(InformationTheory.gaussianTailQInv δ ^ 2 + 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    linarith
  have hσ_sq_gt : 1 < σ ^ 2 := by nlinarith
  have hSC : Matrix.largestSingularValue I2 = 1 := by
    rw [Matrix.largestSingularValue_def]
    set hH := (Matrix.posSemidef_conjTranspose_mul_self I2).1
    have hH1 : I2ᴴ * I2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [I2]
    have hH1_char : (I2ᴴ * I2).charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 := by
      rw [hH1, Matrix.charpoly_one]
      simp
    have hchar := hH1_char.symm.trans hH.charpoly_eq
    have heig1 : ∀ i : Fin 2, hH.eigenvalues i = 1 := fun i ↦ by
      have heval := congrArg (Polynomial.eval (hH.eigenvalues i)) hchar
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_pow, RCLike.ofReal_real_eq_id, id_eq] at heval
      have hprod0 : (∏ x : Fin 2, (hH.eigenvalues i - hH.eigenvalues x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      rw [hprod0] at heval
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero heval)
    have hrange1 : Set.range hH.eigenvalues = {1} := by
      ext μ
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ heig1 i, fun h ↦ ⟨0, h ▸ heig1 0⟩⟩
    rw [hrange1, csSup_singleton, Real.sqrt_one]
  have hSC_pos : 0 < Matrix.largestSingularValue I2 := by rw [hSC]; norm_num
  have hcol_eq : colNormSqMax I2 = 1 := by
    rw [colNormSqMax_def]
    have hfun : (fun j : Fin 2 ↦ ∑ i : Fin 2, (I2 i j) ^ 2) = fun _ : Fin 2 ↦ 1 := by
      ext j
      fin_cases j <;> simp [I2]
    rw [hfun]
    simp
  let V : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • I2
  let V_p : Matrix (Fin 2) (Fin 2) ℝ := (σ ^ 2 - 1 / 2) • I2
  have hV_pos : V.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hVp_pos : V_p.PosDef := Matrix.PosDef.one.smul (by linarith)
  have hV_sum : V + V_p =
      ((Matrix.largestSingularValue I2 * β *
        InformationTheory.gaussianMechanismScale δ ε) ^ 2) • I2 := by
    rw [hSC, mul_one, one_mul]
    change (1 / 2 : ℝ) • I2 + (σ ^ 2 - 1 / 2) • I2 = (σ ^ 2) • I2
    rw [← add_smul, add_sub_cancel]
  have hΨ_eq : I2 * W * I2ᵀ + I2 * W_p * I2ᵀ = Ψ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [I2, W, W_p, Ψ] <;> norm_num
  have hW_pos : W.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hWp_pos : W_p.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hΨ_pos : Ψ.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hE_pos : E_under.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hE_tr : E_under.trace = 2 / 125 := by
    simp [E_under, Matrix.trace]
    norm_num
  have hE_tr_pos : 0 < E_under.trace := by rw [hE_tr]; norm_num
  have hΨ_eig : Matrix.leastRealEig Ψ = 1 / 100 := by
    rw [Matrix.leastRealEig_def hΨ_pos.isHermitian]
    have hrange : Set.range hΨ_pos.isHermitian.eigenvalues = {100, 1 / 100} := by
      have hchar_ev := hΨ_pos.isHermitian.charpoly_eq
      rw [Fin.prod_univ_two] at hchar_ev
      have hchar_diag : Ψ.charpoly = (Polynomial.X - Polynomial.C 100) *
          (Polynomial.X - Polynomial.C (1 / 100)) := by
        rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
        simp
      ext μ
      have hroot1 : μ ∈ Set.range hΨ_pos.isHermitian.eigenvalues ↔
          Polynomial.IsRoot Ψ.charpoly μ := by
        rw [hchar_ev, Polynomial.root_mul]
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero, RCLike.ofReal_real_eq_id, id_eq,
          Set.mem_range, Fin.exists_fin_two]
        tauto
      have hroot2 : Polynomial.IsRoot Ψ.charpoly μ ↔ μ = 100 ∨ μ = 1 / 100 := by
        rw [hchar_diag, Polynomial.root_mul]
        simp [Polynomial.IsRoot.def, sub_eq_zero]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hroot1.trans hroot2
    rw [hrange]
    refine IsLeast.csInf_eq ⟨by simp, fun x hx ↦ ?_⟩
    rcases hx with rfl | rfl <;> norm_num
  have hEps : ε ≤ √((Matrix.largestSingularValue I2 ^ 2 * β ^ 2 *
      ((Fintype.card (Fin 2) : ℝ) - E_under.trace * (Matrix.leastRealEig Ψ)⁻¹)) /
    (E_under.trace * colNormSqMax I2)) := by
    rw [hSC, hcol_eq, hE_tr, hΨ_eig]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hval : ((1 : ℝ) ^ 2 * β ^ 2 * (2 - (2 / 125 : ℝ) * (1 / 100 : ℝ)⁻¹)) /
        ((2 / 125 : ℝ) * 1) = 25 := by
      norm_num [β]
    rw [hval, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [ε]
  let ricRoot : ℝ → ℝ := fun ψ ↦
    (-(3 / 4 * σ ^ 2 - ψ) + √((3 / 4 * σ ^ 2 - ψ) ^ 2 + 4 * σ ^ 2 * ψ)) / 2
  have hricRoot_pos : ∀ {ψ : ℝ}, 0 < ψ → 0 < ricRoot ψ := by
    intro ψ hψ
    dsimp [ricRoot]
    have hlt : |3 / 4 * σ ^ 2 - ψ| < √((3 / 4 * σ ^ 2 - ψ) ^ 2 + 4 * σ ^ 2 * ψ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith [le_abs_self (3 / 4 * σ ^ 2 - ψ)]
  have hricRoot_eq : ∀ {ψ : ℝ}, 0 < ψ →
      ricRoot ψ = (1 / 4 : ℝ) * ((ricRoot ψ)⁻¹ + (σ ^ 2)⁻¹)⁻¹ + ψ := by
    intro ψ hψ
    set y : ℝ := ricRoot ψ
    have hy_pos : 0 < y := hricRoot_pos hψ
    have hy_quad : y ^ 2 + (3 / 4 * σ ^ 2 - ψ) * y - σ ^ 2 * ψ = 0 := by
      set b : ℝ := 3 / 4 * σ ^ 2 - ψ
      set s : ℝ := √(b ^ 2 + 4 * σ ^ 2 * ψ)
      have hs_sq : s ^ 2 = b ^ 2 + 4 * σ ^ 2 * ψ := Real.sq_sqrt (by positivity)
      have hy_def : y = (-b + s) / 2 := rfl
      rw [hy_def]
      linear_combination (1 / 4 : ℝ) * hs_sq
    have hinv_eq : (y⁻¹ + (σ ^ 2)⁻¹)⁻¹ = y * σ ^ 2 / (y + σ ^ 2) := by
      have hden1 : y⁻¹ + (σ ^ 2)⁻¹ ≠ 0 := by positivity
      have hden2 : y + σ ^ 2 ≠ 0 := by positivity
      field_simp [hy_pos.ne', hden1, hden2]
      ring
    rw [hinv_eq]
    have hden2 : y + σ ^ 2 ≠ 0 := by positivity
    have hnum : (y ^ 2 + (3 / 4 * σ ^ 2 - ψ) * y - σ ^ 2 * ψ) / (y + σ ^ 2) = 0 := by
      rw [hy_quad, zero_div]
    calc y
        = (1 / 4 : ℝ) * (y * σ ^ 2 / (y + σ ^ 2)) + ψ +
            (y ^ 2 + (3 / 4 * σ ^ 2 - ψ) * y - σ ^ 2 * ψ) / (y + σ ^ 2) := by
          field_simp [hden2]
          ring
      _ = (1 / 4 : ℝ) * (y * σ ^ 2 / (y + σ ^ 2)) + ψ := by rw [hnum, add_zero]
  have hricRoot_lt : ∀ {ψ : ℝ}, 0 < ψ → ricRoot ψ < (4 / 3 : ℝ) * ψ := by
    intro ψ hψ
    have hs_pos : 0 < ricRoot ψ := hricRoot_pos hψ
    have hupd_lt : ((ricRoot ψ)⁻¹ + (σ ^ 2)⁻¹)⁻¹ < ricRoot ψ := by
      have h1 : (ricRoot ψ)⁻¹ < (ricRoot ψ)⁻¹ + (σ ^ 2)⁻¹ :=
        lt_add_of_pos_right _ (by positivity)
      simpa using inv_strictAnti₀ (inv_pos.mpr hs_pos) h1
    linarith [hricRoot_eq hψ]
  let Sigma_prior : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![ricRoot 100, ricRoot (1 / 100)]
  have hSigma_pos : Sigma_prior.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    · exact hricRoot_pos (by norm_num)
    · exact hricRoot_pos (by norm_num)
  have hV_sum' : V + V_p = (σ ^ 2) • I2 := by
    rw [hV_sum, hSC, mul_one, one_mul]
  have hRic : Sigma_prior =
      ProbabilityTheory.kalmanCovarianceStep A I2 Ψ (V + V_p) Sigma_prior := by
    rw [ProbabilityTheory.kalmanCovarianceStep_def, hV_sum']
    have hSinv : (I2 * Sigma_prior * I2ᵀ + (σ ^ 2) • I2)⁻¹ =
        Matrix.diagonal ![(ricRoot 100 + σ ^ 2)⁻¹, (ricRoot (1 / 100) + σ ^ 2)⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j
      · suffices (ricRoot 100 + σ ^ 2) * (ricRoot 100 + σ ^ 2)⁻¹ = 1 by
          simp [Sigma_prior, I2, Matrix.mul_apply, Fin.sum_univ_two]; linarith
        exact mul_inv_cancel₀ (by linarith [hricRoot_pos (by norm_num : (0 : ℝ) < 100)])
      · simp [Sigma_prior, I2, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Sigma_prior, I2, Matrix.mul_apply, Fin.sum_univ_two]
      · suffices (ricRoot (1 / 100) + σ ^ 2) * (ricRoot (1 / 100) + σ ^ 2)⁻¹ = 1 by
          simp [Sigma_prior, I2, Matrix.mul_apply, Fin.sum_univ_two]; linarith
        exact mul_inv_cancel₀ (by linarith [hricRoot_pos (by norm_num : (0 : ℝ) < 1 / 100)])
    rw [hSinv]
    ext i j
    fin_cases i <;> fin_cases j
    · suffices ricRoot 100 =
          (1 / 4 : ℝ) * ricRoot 100 -
            (1 / 4 : ℝ) * (ricRoot 100 * (ricRoot 100 + σ ^ 2)⁻¹ * ricRoot 100) + 100 by
        simp [Sigma_prior, A, Ψ, I2]; linarith
      have h0 := hricRoot_eq (by norm_num : (0 : ℝ) < 100)
      have hs0 := hricRoot_pos (by norm_num : (0 : ℝ) < 100)
      have hstep :
          (1 / 4 : ℝ) * ricRoot 100 -
            (1 / 4 : ℝ) * (ricRoot 100 * (ricRoot 100 + σ ^ 2)⁻¹ * ricRoot 100) + 100 =
            (1 / 4 : ℝ) * ((ricRoot 100)⁻¹ + (σ ^ 2)⁻¹)⁻¹ + 100 := by
        field_simp [hs0.ne']
        ring
      linarith
    · simp [Sigma_prior, A, Ψ, I2]
    · simp [Sigma_prior, A, Ψ, I2]
    · suffices ricRoot (1 / 100) =
          (1 / 4 : ℝ) * ricRoot (1 / 100) -
            (1 / 4 : ℝ) *
              (ricRoot (1 / 100) * (ricRoot (1 / 100) + σ ^ 2)⁻¹ * ricRoot (1 / 100)) +
            1 / 100 by
        simp [Sigma_prior, A, Ψ, I2]; linarith
      have h1 := hricRoot_eq (by norm_num : (0 : ℝ) < 1 / 100)
      have hs1 := hricRoot_pos (by norm_num : (0 : ℝ) < 1 / 100)
      have hstep :
          (1 / 4 : ℝ) * ricRoot (1 / 100) -
            (1 / 4 : ℝ) *
              (ricRoot (1 / 100) * (ricRoot (1 / 100) + σ ^ 2)⁻¹ * ricRoot (1 / 100)) +
            1 / 100 =
            (1 / 4 : ℝ) * ((ricRoot (1 / 100))⁻¹ + (σ ^ 2)⁻¹)⁻¹ + 1 / 100 := by
        field_simp [hs1.ne']
        ring
      linarith
  have hRic_Ψ : Sigma_prior = ProbabilityTheory.kalmanCovarianceStep A I2
      (I2 * W * I2ᵀ + I2 * W_p * I2ᵀ) (V + V_p) Sigma_prior := by
    simpa [hΨ_eq] using hRic
  obtain ⟨htr_post, htr_prior⟩ := kalmanErrorCov_trace_gt_of_colNormSqMax A I2
    (I2 * W * I2ᵀ + I2 * W_p * I2ᵀ) Sigma_prior E_under V V_p hβ hε hδ_lo hδ_hi hSC_pos
    (hΨ_eq ▸ hΨ_pos) hSigma_pos hE_tr_pos hV_sum hRic_Ψ (by simpa [hΨ_eq] using hEps)
  have hSigma1_lt : Sigma_prior 1 1 < E_under 1 1 := by
    have hlt := hricRoot_lt (by norm_num : (0 : ℝ) < 1 / 100)
    have hval : (4 / 3 : ℝ) * (1 / 100) < 3 / 200 := by norm_num
    simpa [Sigma_prior, E_under] using hlt.trans hval
  set Sigma_post := ProbabilityTheory.kalmanMeasUpdateCov I2 (V + V_p) Sigma_prior
  have hSigmapost_le_Sigma1 : Sigma_post 1 1 ≤ Sigma_prior 1 1 := by
    have hR_pos : (V + V_p).PosDef := hV_pos.add hVp_pos
    have hSigma_post_pos :=
      ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef I2 hSigma_pos hR_pos
    have hinv_diff : (Sigma_post⁻¹ - Sigma_prior⁻¹).PosSemidef := by
      dsimp only [Sigma_post]
      rw [ProbabilityTheory.inv_kalmanMeasUpdateCov_eq_precision I2 hSigma_pos hR_pos,
        add_sub_cancel_left]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hR_pos.inv.posSemidef.conjTranspose_mul_mul_same I2
    have hcov_diff := Matrix.PosDef.inv_le_inv_of_le hSigma_pos.inv hinv_diff
    cases hSigma_post_pos.isUnit.nonempty_invertible
    cases hSigma_pos.isUnit.nonempty_invertible
    rw [Matrix.inv_inv_of_invertible Sigma_post] at hcov_diff
    rw [Matrix.inv_inv_of_invertible Sigma_prior] at hcov_diff
    have hdiag : 0 ≤ (Sigma_prior - Sigma_post) 1 1 := hcov_diff.diag_nonneg
    simpa [Matrix.sub_apply, sub_nonneg] using hdiag
  have hneg_prior : ¬ (Sigma_prior - E_under).PosSemidef := by
    intro hpsd
    have hdiag : 0 ≤ (Sigma_prior - E_under) 1 1 := hpsd.diag_nonneg
    simp only [Matrix.sub_apply, sub_nonneg] at hdiag
    linarith
  have hneg_post :
      ¬ (ProbabilityTheory.kalmanMeasUpdateCov I2 (V + V_p) Sigma_prior - E_under).PosSemidef := by
    intro hpsd
    have hdiag : 0 ≤
        (ProbabilityTheory.kalmanMeasUpdateCov I2 (V + V_p) Sigma_prior - E_under) 1 1 :=
      hpsd.diag_nonneg
    simp only [Matrix.sub_apply, sub_nonneg] at hdiag
    linarith
  exact ⟨A, I2, I2, I2, W, W_p, Sigma_prior, E_under, V, V_p, β, ε, δ,
    hβ, hε, hδ_lo, hδ_hi, hSC_pos, hW_pos, hWp_pos, hV_pos, hVp_pos,
    hΨ_eq ▸ hΨ_pos, hSigma_pos, hE_pos, hE_tr_pos, hV_sum, hRic_Ψ,
    by simpa [hΨ_eq] using hEps, htr_post, htr_prior,
    fun hpd ↦ hneg_post hpd.posSemidef, fun hpd ↦ hneg_prior hpd.posSemidef,
    hneg_post, hneg_prior⟩

end Lemma3ErrorLowerBound

end Papers.arxiv_2403_08065
end
