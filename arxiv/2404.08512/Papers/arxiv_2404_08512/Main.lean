module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliz Akindji, Julia Slipantschuk, Oscar F.
   Bandtlow, Wolfram Just, "Convergence properties of dynamic mode decomposition for analytic
   interval maps", arXiv:2404.08512, https://arxiv.org/abs/2404.08512. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08512.OperatorEDMD
public import Papers.arxiv_2404_08512.SpectralConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Convergence Theorems for Analytic Monomial EDMD

This module formalizes Section 2.4 and the unnumbered main theorem of Section 1 of Akindji,
Slipantschuk, Bandtlow, and Just, *Convergence properties of dynamic mode decomposition for
analytic interval maps* (`arXiv:2404.08512`):

- quantitative operator-norm convergence of similarity-transformed finite-node monomial EDMD
  operators to the transfer operator $L$ on $\ell^2(\mathbb{N}_0)$ at the optimal Hardy radius
  $\rho = \sqrt{r R / \gamma}$ (Theorem `\ref{thrm:1}`),
- exponential operator-norm convergence for $M \ge N^2 R^N$ (Corollary `\ref{coro:1}`),
- exponential convergence of eigenvalue enumerations of finite-node EDMD matrices and lifted
  operators to the eigenvalues of the compact Banach-adjoint Koopman operator $\mathcal{K}$ on
  $(H^2(D_\rho))'$ (Corollary `\ref{coro:2}` and Section 1 unnumbered main theorem), and
- a concrete intended-domain instantiation on the 7-branch uniform expanding map confirming joint
  satisfiability of all hypotheses.

## Main declarations

- `Papers.arxiv_2404_08512.edmd_operator_convergence`: quantitative operator-norm convergence
  bound
  for `V_N (H_N^{(M)})† G_N^{(M)} V_N⁻¹ - L` when `M ≥ C₁ N² γ^N`.
- `Papers.arxiv_2404_08512.edmd_operator_exp_convergence`: exponential operator-norm convergence
  at
  rate `(γ r / R)^{N / 2}` for all `N` and all `M ≥ max 1 (N² R^N)`.
- `Papers.arxiv_2404_08512.edmd_koopman_eigenvalue_convergence`: exponential convergence of
  eigenvalue enumerations of both the lifted operator `(H_N^{(M)})† G_N^{(M)}` and the `N × N`
  EDMD matrix `(\hat H_N^{(M)})⁻¹ \hat G_N^{(M)}` to the eigenvalues of the compact Koopman
  operator `koopmanOp M` on `StrongDual ℂ (HardyDisk ρ)`.
- `Papers.arxiv_2404_08512.main_edmd_spectral_convergence`: existential packaging matching the
  unnumbered main theorem of Section 1.
- `Papers.arxiv_2404_08512.uniformExpandingMap_seven_main_theorem`: non-vacuity instantiation on
  the
  7-branch uniform expanding map (`r = 16`, `R = 100`).

## Source correspondence

- `ms.tex`:
  - Section 2.4, `\label{thrm:1}`: `Papers.arxiv_2404_08512.edmd_operator_convergence`.
  - Section 2.4, `\label{coro:1}`: `Papers.arxiv_2404_08512.edmd_operator_exp_convergence`.
  - Section 2.4, `\label{coro:2}`: `Papers.arxiv_2404_08512.edmd_koopman_eigenvalue_convergence`.
  - Section 1, unnumbered `\begin{theorem*}`:
    `Papers.arxiv_2404_08512.main_edmd_spectral_convergence`.

## Formalization Notes

- `Papers.arxiv_2404_08512.lemma3_unbounded_deriv_counterexample`: counterexample to literal
  Lemma 2.3 (`ms.tex`, lines 385–393) without the bounded-derivative hypothesis `φ_ℓ' ∈ H^∞(D_R)`.
- `Papers.arxiv_2404_08512.edmdGInf_wrong_exponent_counterexample`: counterexample to the unbound
  exponent `m` in Equation `(8)` (`\label{eq:2.2.2}`, `ms.tex`, line 508) of `arXiv:2404.08512`.
- `Papers.arxiv_2404_08512.lemma5_breakpoint_counterexample`: counterexample to literal Lemma 2.5
  (`ms.tex`, lines 520–535) without one-sided breakpoint agreement.
- `Papers.arxiv_2404_08512.edmdInf_missing_inv_counterexample`: counterexample to the omitted
  right inverse on `V_N` in the display of Proposition 2.11 (`ms.tex`, line 818) of
  `arXiv:2404.08512`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2404_08512

/-! ### 1. Quantitative EDMD operator convergence -/

/-- Under the expansion threshold `r / R < 1 / γ`, at the optimal radius `ρ = √(r R / γ)`, there
exist `C₁, C₂ > 0` such that for all `N : ℕ`, `M_nodes > 0`, `0 ≤ δ ≤ 2 / M_nodes`, and
`M_nodes ≥ C₁ N² γ^N`,
`‖V_N (H_N^{(M)})† G_N^{(M)} V_N⁻¹ - L‖ ≤ C₂ ((γ r R)^{N/2} N² / M + (γ r / R)^{N/2})`. -/
theorem edmd_operator_convergence (M : AnalyticFullBranchMap)
    (hgap : M.r / M.R < 1 / gammaConst) :
    let ρ := Real.sqrt (M.r * M.R / gammaConst)
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (N M_nodes : ℕ) (δ : ℝ), 0 < M_nodes → 0 ≤ δ → δ ≤ 2 / (M_nodes : ℝ) →
        C₁ * (N : ℝ) ^ 2 * gammaConst ^ N ≤ (M_nodes : ℝ) →
        ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_nodes δ).comp
              ((edmdGOpFinite M.T N M_nodes δ).comp
                (diagVNInv ρ (one_lt_optRadius M hgap) N))) -
            transferOpEll2 M (r_lt_optRadius M hgap) (optRadius_lt_R M hgap)‖ ≤
          C₂ * (((gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2) / (M_nodes : ℝ) +
            (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2)) := by
  intro ρ
  have hr0 : 0 < M.r := M.hr_pos
  have hR0 : 0 < M.R := M.hR_pos
  have hγpos : 0 < gammaConst := by rw [gammaConst_eq]; positivity
  obtain ⟨C₁, C₂_fin, hC₁_pos, hC₂_fin_pos, hprop13⟩ :=
    exists_norm_edmdFinite_sub_edmdInf_le M hgap (r_lt_optRadius M hgap)
  obtain ⟨C₂_inf, hC₂_inf_pos, hprop11⟩ :=
    exists_norm_edmdInf_sub_transferOpEll2_opt_le M hgap
  have hργ_eq : ρ * gammaConst = Real.sqrt (gammaConst * M.r * M.R) := by
    have hρpos : 0 < ρ := by linarith [one_lt_optRadius M hgap]
    have hρsq : ρ ^ 2 = M.r * M.R / gammaConst := Real.sq_sqrt (by positivity)
    have hsq : (ρ * gammaConst) ^ 2 = gammaConst * M.r * M.R := by
      rw [mul_pow, hρsq]; field_simp [hγpos.ne']
    rw [← hsq, Real.sqrt_sq (mul_nonneg hρpos.le hγpos.le)]
  have hpow_eq (N : ℕ) : (ρ * gammaConst) ^ N = (gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) := by
    rw [hργ_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : 0 ≤ gammaConst * M.r * M.R)]
    congr 1; ring
  refine ⟨C₁, max C₂_fin C₂_inf, hC₁_pos, lt_of_lt_of_le hC₂_fin_pos (le_max_left _ _),
    fun N M_nodes δ hM hδ0 hδ1 hM_ge ↦ ?_⟩
  have htri :
      ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_nodes δ).comp
            ((edmdGOpFinite M.T N M_nodes δ).comp
              (diagVNInv ρ (one_lt_optRadius M hgap) N))) -
          transferOpEll2 M (r_lt_optRadius M hgap) (optRadius_lt_R M hgap)‖ ≤
      ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_nodes δ).comp
            ((edmdGOpFinite M.T N M_nodes δ).comp
              (diagVNInv ρ (one_lt_optRadius M hgap) N))) -
          (diagVN ρ N).comp ((gramOpNPseudoinv N).comp
            ((edmdGOpN M N).comp (diagVNInv ρ (one_lt_optRadius M hgap) N)))‖ +
      ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp
            ((edmdGOpN M N).comp (diagVNInv ρ (one_lt_optRadius M hgap) N))) -
          transferOpEll2 M (r_lt_optRadius M hgap) (optRadius_lt_R M hgap)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h1 := hprop13 N M_nodes δ hM hδ0 hδ1 hM_ge
  have h2 := hprop11 N
  rw [hpow_eq N] at h1
  have hnn1 : 0 ≤ ((gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2) / (M_nodes : ℝ) := by
    positivity
  have hnn2 : 0 ≤ (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) := by positivity
  have h1' : C₂_fin * (gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2 / (M_nodes : ℝ) ≤
      max C₂_fin C₂_inf *
        (((gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2) / (M_nodes : ℝ)) := by
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn1
  have h2' : C₂_inf * (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) ≤
      max C₂_fin C₂_inf * (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hnn2
  calc
    ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_nodes δ).comp
          ((edmdGOpFinite M.T N M_nodes δ).comp
            (diagVNInv ρ (one_lt_optRadius M hgap) N))) -
        transferOpEll2 M (r_lt_optRadius M hgap) (optRadius_lt_R M hgap)‖
      ≤ C₂_fin * (gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2 / (M_nodes : ℝ) +
          C₂_inf * (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) := htri.trans (add_le_add h1 h2)
    _ ≤ max C₂_fin C₂_inf *
          (((gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2) / (M_nodes : ℝ)) +
        max C₂_fin C₂_inf * (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) := add_le_add h1' h2'
    _ = max C₂_fin C₂_inf *
          (((gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2) / (M_nodes : ℝ) +
            (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2)) := by ring

/-! ### 2. Corollary 2.15: Exponential EDMD operator convergence for `M ≥ N² R^N` -/

/-- For fixed `N ≤ M` (`0 < M`), the operator norm of the finite-node Gram pseudoinverse
`(H_N^{(M)})†` is uniformly bounded over all shifts `δ ∈ [0, 2 / M]`. -/
private lemma exists_uniform_bound_edmdHOpFinitePseudoinv {N M : ℕ} (hNM : N ≤ M) (hM : 0 < M) :
    ∃ B : ℝ, ∀ δ ∈ Set.Icc (0 : ℝ) (2 / (M : ℝ)), ‖edmdHOpFinitePseudoinv N M δ‖ ≤ B := by
  have hcont_H : Continuous fun δ : ℝ ↦ edmdHMatFinite N M δ := by
    refine continuous_pi fun k ↦ continuous_pi fun ℓ ↦ ?_
    simp only [edmdHMatFinite_apply, equidistantNode_def]
    fun_prop
  have hdet_ne : ∀ δ : ℝ, (edmdHMatFinite N M δ).det ≠ 0 := fun δ ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_nodeGramMat hNM hM (injective_equidistantNode hM δ)))
  have hcont_inv : Continuous fun δ : ℝ ↦ (edmdHMatFinite N M δ)⁻¹ := by
    have hinv_eq : (fun δ : ℝ ↦ (edmdHMatFinite N M δ)⁻¹) =
        fun δ ↦ ((edmdHMatFinite N M δ).det)⁻¹ • (edmdHMatFinite N M δ).adjugate := by
      ext δ k ℓ
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact ((hcont_H.matrix_det).inv₀ hdet_ne).smul hcont_H.matrix_adjugate
  have hcont_norm : Continuous fun δ : ℝ ↦ ‖edmdHOpFinitePseudoinv N M δ‖ := by
    have heq : (fun δ : ℝ ↦ ‖edmdHOpFinitePseudoinv N M δ‖) =
        fun δ ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (edmdHMatFinite N M δ)⁻¹)‖ := by
      ext δ
      rw [edmdHOpFinitePseudoinv_def, norm_liftMatrix]
      rfl
    rw [heq]
    let L_clm : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
    have hcont_clm : Continuous fun δ : ℝ ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (edmdHMatFinite N M δ)⁻¹ :=
      L_clm.continuous_of_finiteDimensional.comp hcont_inv
    exact hcont_clm.norm
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hcont_norm).bddAbove
  exact ⟨B, fun δ hδ ↦ hB ⟨δ, hδ, rfl⟩⟩

/-- Uniform operator-norm bound `‖G_N^{(M)}‖ ≤ N` for any map preserving `[-1, 1]`. -/
private lemma norm_edmdGOpFinite_le (M : AnalyticFullBranchMap) {N M_nodes : ℕ} {δ : ℝ}
    (hM : 0 < M_nodes) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 / (M_nodes : ℝ)) :
    ‖edmdGOpFinite M.T N M_nodes δ‖ ≤ (N : ℝ) := by
  rw [edmdGOpFinite_def, norm_liftMatrix]
  have hentry : ∀ k ℓ : Fin N, ‖edmdGMatFinite M.T N M_nodes δ k ℓ‖ ≤ 1 := by
    intro k ℓ
    rw [edmdGMatFinite_apply, norm_mul, norm_inv, Complex.norm_natCast]
    have hMpos : (0 : ℝ) < (M_nodes : ℝ) := Nat.cast_pos.mpr hM
    calc
      (M_nodes : ℝ)⁻¹ * ‖∑ m : Fin M_nodes,
          (M.T (equidistantNode M_nodes δ m) : ℂ) ^ (k : ℕ) *
            (equidistantNode M_nodes δ m : ℂ) ^ (ℓ : ℕ)‖
        ≤ (M_nodes : ℝ)⁻¹ * ∑ m : Fin M_nodes,
            ‖(M.T (equidistantNode M_nodes δ m) : ℂ) ^ (k : ℕ) *
              (equidistantNode M_nodes δ m : ℂ) ^ (ℓ : ℕ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (M_nodes : ℝ)⁻¹ * ∑ _m : Fin M_nodes, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
          have hm : equidistantNode M_nodes δ m ∈ Set.Icc (-1 : ℝ) 1 :=
            equidistantNode_mem_Icc hM hδ0 hδ1 m.isLt
          have hxm : |equidistantNode M_nodes δ m| ≤ 1 := abs_le.mpr hm
          have hTm : |M.T (equidistantNode M_nodes δ m)| ≤ 1 := abs_le.mpr (M.mapsTo_Icc hm)
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |M.T (equidistantNode M_nodes δ m)| ^ (k : ℕ) ≤ 1 :=
            (pow_le_pow_left₀ (abs_nonneg _) hTm _).trans_eq (one_pow _)
          have h2 : |equidistantNode M_nodes δ m| ^ (ℓ : ℕ) ≤ 1 :=
            (pow_le_pow_left₀ (abs_nonneg _) hxm _).trans_eq (one_pow _)
          exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (mul_one _)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hMpos.ne']
  have hrow : ∀ k : Fin N, Matrix.rowL1Norm (edmdGMatFinite M.T N M_nodes δ) k ≤ (N : ℝ) := by
    intro k
    rw [Matrix.rowL1Norm_def]
    calc
      ∑ ℓ : Fin N, ‖edmdGMatFinite M.T N M_nodes δ k ℓ‖
        ≤ ∑ _ℓ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ hentry k ℓ
      _ = (N : ℝ) := by simp
  have hcol : ∀ ℓ : Fin N, Matrix.colL1Norm (edmdGMatFinite M.T N M_nodes δ) ℓ ≤ (N : ℝ) := by
    intro ℓ
    rw [Matrix.colL1Norm_def]
    calc
      ∑ k : Fin N, ‖edmdGMatFinite M.T N M_nodes δ k ℓ‖
        ≤ ∑ _k : Fin N, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hentry k ℓ
      _ = (N : ℝ) := by simp
  have hschur := Matrix.l2_opNorm_le_sqrt_mul_of_rowL1_colL1 (edmdGMatFinite M.T N M_nodes δ)
    (Nat.cast_nonneg N) (Nat.cast_nonneg N) hrow hcol
  rwa [Real.sqrt_mul_self (Nat.cast_nonneg N)] at hschur

/-- Under the expansion threshold `r / R < 1 / γ`, there exists `C > 0` such that for all `N : ℕ`,
all `M_nodes > 0` with `M_nodes ≥ N² R^N`, and all `0 ≤ δ ≤ 2 / M_nodes`,
`‖V_N (H_N^{(M)})† G_N^{(M)} V_N⁻¹ - L‖ ≤ C (γ r / R)^{N / 2}`. -/
theorem edmd_operator_exp_convergence (M : AnalyticFullBranchMap)
    (hgap : M.r / M.R < 1 / gammaConst) :
    let ρ := Real.sqrt (M.r * M.R / gammaConst)
    ∃ C > 0, ∀ (N M_nodes : ℕ) (δ : ℝ), 0 < M_nodes → 0 ≤ δ → δ ≤ 2 / (M_nodes : ℝ) →
      (N : ℝ) ^ 2 * M.R ^ N ≤ (M_nodes : ℝ) →
      ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_nodes δ).comp
            ((edmdGOpFinite M.T N M_nodes δ).comp
              (diagVNInv ρ (one_lt_optRadius M hgap) N))) -
          transferOpEll2 M (r_lt_optRadius M hgap) (optRadius_lt_R M hgap)‖ ≤
        C * (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) := by
  intro ρ
  have hr0 : 0 < M.r := M.hr_pos
  have hR0 : 0 < M.R := M.hR_pos
  have hγpos : 0 < gammaConst := by rw [gammaConst_eq]; positivity
  have hρ1 : 1 < ρ := one_lt_optRadius M hgap
  have hρ0 : 0 < ρ := by linarith
  have hratio_pos : 0 < gammaConst * M.r / M.R := by positivity
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hthm1⟩ := edmd_operator_convergence M hgap
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ N ≥ N₀, C₁ ≤ M.r ^ N := by
    have htend : Tendsto (fun N : ℕ ↦ M.r ^ N) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt M.hr_gt_one
    rw [tendsto_atTop_atTop] at htend
    exact htend C₁
  let M_cap : ℕ := ⌈C₁ * (N₀ : ℝ) ^ 2 * gammaConst ^ N₀⌉₊ + 1
  let L_op := transferOpEll2 M (r_lt_optRadius M hgap) (optRadius_lt_R M hgap)
  have hpair_bdd : ∀ p : ℕ × ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) (2 / (p.2 : ℝ)), p.1 ≤ p.2 → 0 < p.2 →
        ‖(diagVN ρ p.1).comp ((edmdHOpFinitePseudoinv p.1 p.2 δ).comp
              ((edmdGOpFinite M.T p.1 p.2 δ).comp (diagVNInv ρ hρ1 p.1))) - L_op‖ /
          (gammaConst * M.r / M.R) ^ ((p.1 : ℝ) / 2) ≤ B := by
    rintro ⟨N, M_n⟩
    by_cases hcond : N ≤ M_n ∧ 0 < M_n
    · obtain ⟨B_inv, hB_inv⟩ := exists_uniform_bound_edmdHOpFinitePseudoinv hcond.1 hcond.2
      let B_num : ℝ := ρ ^ N * max B_inv 0 * (N : ℝ) + ‖L_op‖
      refine ⟨B_num / (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2),
        div_nonneg (by positivity) (Real.rpow_nonneg hratio_pos.le _), fun δ hδ _ _ ↦ ?_⟩
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hratio_pos.le _)
      have htri :
          ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_n δ).comp
                ((edmdGOpFinite M.T N M_n δ).comp (diagVNInv ρ hρ1 N))) - L_op‖ ≤
          ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_n δ).comp
                ((edmdGOpFinite M.T N M_n δ).comp (diagVNInv ρ hρ1 N)))‖ + ‖L_op‖ :=
        norm_sub_le _ _
      have hterm :
          ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_n δ).comp
                ((edmdGOpFinite M.T N M_n δ).comp (diagVNInv ρ hρ1 N)))‖ ≤
            ρ ^ N * max B_inv 0 * (N : ℝ) := by
        have hV : ‖diagVN ρ N‖ ≤ ρ ^ N :=
          (norm_diagVN_le ρ hρ1 N).trans (pow_le_pow_right₀ hρ1.le (Nat.sub_le N 1))
        have hH : ‖edmdHOpFinitePseudoinv N M_n δ‖ ≤ max B_inv 0 :=
          (hB_inv δ hδ).trans (le_max_left _ _)
        have hG : ‖edmdGOpFinite M.T N M_n δ‖ ≤ (N : ℝ) :=
          norm_edmdGOpFinite_le M hcond.2 hδ.1 hδ.2
        have hVinv : ‖diagVNInv ρ hρ1 N‖ ≤ 1 := norm_diagVNInv_le_one ρ hρ1 N
        calc
          ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_n δ).comp
                ((edmdGOpFinite M.T N M_n δ).comp (diagVNInv ρ hρ1 N)))‖
            ≤ ‖diagVN ρ N‖ * (‖edmdHOpFinitePseudoinv N M_n δ‖ *
                (‖edmdGOpFinite M.T N M_n δ‖ * ‖diagVNInv ρ hρ1 N‖)) := by
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              gcongr
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              gcongr
              exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ρ ^ N * (max B_inv 0 * ((N : ℝ) * 1)) := by gcongr
          _ = ρ ^ N * max B_inv 0 * (N : ℝ) := by ring
      linarith
    · exact ⟨0, le_rfl, fun _ _ h1 h2 ↦ absurd ⟨h1, h2⟩ hcond⟩
  choose B_pair hB_nn hB_spec using hpair_bdd
  let S : Finset (ℕ × ℕ) := (Finset.range N₀) ×ˢ (Finset.range M_cap)
  let C₃ : ℝ := ∑ p ∈ S, B_pair p
  have hC₃_nn : 0 ≤ C₃ := Finset.sum_nonneg fun p _ ↦ hB_nn p
  refine ⟨max (max (2 * C₂) C₃) ‖L_op‖,
    lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _)),
    fun N M_nodes δ hM hδ0 hδ1 hM_ge ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hzero : diagVN ρ 0 = 0 := by
      rw [diagVN_def]
      have hA : (Matrix.diagonal fun k : Fin 0 ↦ (ρ : ℂ) ^ (k : ℕ)) = 0 := Subsingleton.elim _ 0
      rw [hA, liftMatrix_zero]
    rw [hzero, ContinuousLinearMap.zero_comp, zero_sub, norm_neg]
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    exact le_max_right _ _
  · by_cases hbig : C₁ * (N : ℝ) ^ 2 * gammaConst ^ N ≤ (M_nodes : ℝ)
    · have hbound := hthm1 N M_nodes δ hM hδ0 hδ1 hbig
      have hfrac :
          ((gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2) / (M_nodes : ℝ) ≤
            (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) := by
        have hMpos : (0 : ℝ) < (M_nodes : ℝ) := Nat.cast_pos.mpr hM
        have hN2R_pos : 0 < (N : ℝ) ^ 2 * M.R ^ N := by positivity
        have h1 :
            ((gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2) / (M_nodes : ℝ) ≤
              ((gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2) /
                ((N : ℝ) ^ 2 * M.R ^ N) :=
          div_le_div_of_nonneg_left (by positivity) hN2R_pos hM_ge
        refine h1.trans_eq ?_
        have hRN : M.R ^ N = M.R ^ ((N : ℝ) / 2) * M.R ^ ((N : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hR0]
          congr 1; ring
        have hsplit1 : (gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) =
            (gammaConst * M.r) ^ ((N : ℝ) / 2) * M.R ^ ((N : ℝ) / 2) :=
          Real.mul_rpow (by positivity) hR0.le
        have hsplit2 : (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) =
            (gammaConst * M.r) ^ ((N : ℝ) / 2) / M.R ^ ((N : ℝ) / 2) :=
          Real.div_rpow (by positivity) hR0.le ((N : ℝ) / 2)
        have hNne : (N : ℝ) ^ 2 ≠ 0 := by positivity
        have hRne : M.R ^ ((N : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hR0 _).ne'
        rw [hsplit1, hsplit2, hRN]
        field_simp [hNne, hRne]
      have h2C₂ : 2 * C₂ ≤ max (max (2 * C₂) C₃) ‖L_op‖ :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hpow_nn : 0 ≤ (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) :=
        Real.rpow_nonneg hratio_pos.le _
      calc
        ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_nodes δ).comp
              ((edmdGOpFinite M.T N M_nodes δ).comp (diagVNInv ρ hρ1 N))) - L_op‖
          ≤ C₂ * (((gammaConst * M.r * M.R) ^ ((N : ℝ) / 2) * (N : ℝ) ^ 2) / (M_nodes : ℝ) +
              (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2)) := hbound
        _ ≤ C₂ * ((gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) +
              (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add_left hfrac _) hC₂_pos.le
        _ = (2 * C₂) * (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) := by ring
        _ ≤ max (max (2 * C₂) C₃) ‖L_op‖ * (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h2C₂ hpow_nn
    · push Not at hbig
      have hN_lt : N < N₀ := by
        by_contra hge
        push Not at hge
        have hr_ge : C₁ ≤ M.r ^ N := hN₀ N hge
        have hγr_lt_R : gammaConst * M.r < M.R := by
          have := (div_lt_div_iff₀ hR0 hγpos).mp hgap
          linarith
        have hpow_le : (gammaConst * M.r) ^ N ≤ M.R ^ N :=
          pow_le_pow_left₀ (by positivity) hγr_lt_R.le N
        rw [mul_pow] at hpow_le
        have hC₁γ : C₁ * gammaConst ^ N ≤ M.R ^ N := by
          have hmul := mul_le_mul_of_nonneg_right hr_ge (pow_nonneg hγpos.le N)
          nlinarith
        have hN2 : C₁ * (N : ℝ) ^ 2 * gammaConst ^ N ≤ (N : ℝ) ^ 2 * M.R ^ N := by
          have hmul := mul_le_mul_of_nonneg_left hC₁γ (sq_nonneg (N : ℝ))
          linarith
        linarith
      have hγ_ge1 : 1 ≤ gammaConst := by
        rw [gammaConst_eq]
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hM_lt : M_nodes < M_cap := by
        have h1 : (M_nodes : ℝ) < C₁ * (N₀ : ℝ) ^ 2 * gammaConst ^ N₀ := by
          have hN_le : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN_lt.le
          have hN2_le : (N : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
          have hγ_le : gammaConst ^ N ≤ gammaConst ^ N₀ :=
            pow_le_pow_right₀ hγ_ge1 hN_lt.le
          have hprod : (N : ℝ) ^ 2 * gammaConst ^ N ≤ (N₀ : ℝ) ^ 2 * gammaConst ^ N₀ :=
            mul_le_mul hN2_le hγ_le (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left hprod hC₁_pos.le
          linarith
        have hceil : (M_nodes : ℝ) < (⌈C₁ * (N₀ : ℝ) ^ 2 * gammaConst ^ N₀⌉₊ : ℝ) + 1 :=
          lt_of_lt_of_le h1 ((Nat.le_ceil _).trans (by linarith))
        change M_nodes < ⌈C₁ * (N₀ : ℝ) ^ 2 * gammaConst ^ N₀⌉₊ + 1
        exact_mod_cast hceil
      have hNM : N ≤ M_nodes := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
        have hRN : (1 : ℝ) ≤ M.R ^ N := one_le_pow₀ M.hR_gt_one.le
        have hle : (N : ℝ) ≤ (M_nodes : ℝ) := by nlinarith
        exact_mod_cast hle
      have hmemS : (N, M_nodes) ∈ S :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hN_lt, Finset.mem_range.mpr hM_lt⟩
      have hB_le : B_pair (N, M_nodes) ≤ C₃ :=
        Finset.single_le_sum (f := B_pair) (fun p _ ↦ hB_nn p) hmemS
      have hdiv_le := hB_spec (N, M_nodes) δ ⟨hδ0, hδ1⟩ hNM hM
      have hpow_pos : 0 < (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) :=
        Real.rpow_pos_of_pos hratio_pos _
      have hnum_le :
          ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_nodes δ).comp
                ((edmdGOpFinite M.T N M_nodes δ).comp (diagVNInv ρ hρ1 N))) - L_op‖ ≤
            B_pair (N, M_nodes) * (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) :=
        (div_le_iff₀ hpow_pos).mp hdiv_le
      have hC₃_le : C₃ ≤ max (max (2 * C₂) C₃) ‖L_op‖ :=
        (le_max_right _ _).trans (le_max_left _ _)
      exact hnum_le.trans (mul_le_mul_of_nonneg_right (hB_le.trans hC₃_le) hpow_pos.le)

/-! ### 3. Eigenvalue convergence to the Banach-adjoint Koopman operator -/

/-- Exponential convergence of eigenvalue enumerations of the finite-node EDMD operator
`(H_N^{(M)})† G_N^{(M)}` (and equivalently of the `N × N` EDMD matrix
`(\hat H_N^{(M)})⁻¹ \hat G_N^{(M)}`) to the eigenvalues of the compact Banach-adjoint Koopman
operator `koopmanOp M` on `StrongDual ℂ (HardyDisk ρ)` at `ρ = √(r R / γ)`. -/
theorem edmd_koopman_eigenvalue_convergence (M : AnalyticFullBranchMap)
    (hgap : M.r / M.R < 1 / gammaConst)
    (M_seq : ℕ → ℕ) (δ_seq : ℕ → ℝ)
    (hM_pos : ∀ N : ℕ, 0 < M_seq N)
    (hδ0 : ∀ N : ℕ, 0 ≤ δ_seq N)
    (hδ1 : ∀ N : ℕ, δ_seq N ≤ 2 / (M_seq N : ℝ))
    (hM_ge : ∀ N : ℕ, (N : ℝ) ^ 2 * M.R ^ N ≤ (M_seq N : ℝ)) :
    let ρ := Real.sqrt (M.r * M.R / gammaConst)
    let K : StrongDual ℂ (HardyDisk ρ) →L[ℂ] StrongDual ℂ (HardyDisk ρ) :=
      koopmanOp M (r_lt_optRadius M hgap) (optRadius_lt_R M hgap)
    let edmdOp : ℕ → Ell2 →L[ℂ] Ell2 := fun N ↦
      (edmdHOpFinitePseudoinv N (M_seq N) (δ_seq N)).comp
        (edmdGOpFinite M.T N (M_seq N) (δ_seq N))
    IsCompactOperator K ∧
      ∃ (lamK : ℕ → ℂ) (lamEDMD : ℕ → ℕ → ℂ),
        IsEigenvalueEnumeration K lamK ∧
        (∀ N : ℕ, IsEigenvalueEnumeration (edmdOp N) (lamEDMD N)) ∧
        (∀ N : ℕ, IsEigenvalueEnumeration
          (Matrix.toEuclideanLin
            ((edmdHMatFinite N (M_seq N) (δ_seq N))⁻¹ *
              edmdGMatFinite M.T N (M_seq N) (δ_seq N))).toContinuousLinearMap
          (lamEDMD N)) ∧
        (∀ k : ℕ, ∃ C > 0, ∃ b : ℝ, 0 < b ∧ b < 1 ∧
          ∀ N : ℕ, ‖lamEDMD N k - lamK k‖ ≤ C * b ^ N) := by
  intro ρ K edmdOp
  have hr0 : 0 < M.r := M.hr_pos
  have hR0 : 0 < M.R := M.hR_pos
  have hρ1 : 1 < ρ := one_lt_optRadius M hgap
  have hρr : M.r < ρ := r_lt_optRadius M hgap
  have hρR : ρ < M.R := optRadius_lt_R M hgap
  refine ⟨isCompactOperator_koopmanOp M hρr hρR, ?_⟩
  obtain ⟨C, hC_pos, hconv⟩ := edmd_operator_exp_convergence M hgap
  let L_ell2 : Ell2 →L[ℂ] Ell2 := transferOpEll2 M hρr hρR
  let F : ℕ → Ell2 →L[ℂ] Ell2 := fun N ↦
    (diagVN ρ N).comp ((edmdOp N).comp (diagVNInv ρ hρ1 N))
  have hF_fin : ∀ N, FiniteDimensional ℂ (LinearMap.range (F N).toLinearMap) := fun N ↦ by
    have hle : LinearMap.range (F N).toLinearMap ≤
        LinearMap.range (diagVN ρ N).toLinearMap := by
      rintro y ⟨x, rfl⟩
      exact ⟨(edmdOp N) (diagVNInv ρ hρ1 N x), rfl⟩
    have _ : FiniteDimensional ℂ (LinearMap.range (diagVN ρ N).toLinearMap) :=
      finiteDimensional_range_liftMatrix N _
    exact Submodule.finiteDimensional_of_le hle
  let b₀ : ℝ := Real.sqrt (gammaConst * M.r / M.R)
  have hγpos : 0 < gammaConst := by rw [gammaConst_eq]; positivity
  have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr (by positivity)
  have hb₀_lt_one : b₀ < 1 := by
    have hlt : gammaConst * M.r / M.R < 1 := by
      rw [div_lt_one hR0]
      have := (div_lt_div_iff₀ hR0 hγpos).mp hgap
      linarith
    have hsq := Real.sqrt_lt_sqrt (by positivity) hlt
    rwa [Real.sqrt_one] at hsq
  have hF_bound : ∀ N, ‖F N - L_ell2‖ ≤ C * b₀ ^ N := fun N ↦ by
    have hb_pow : b₀ ^ N = (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) := by
      dsimp only [b₀]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : 0 ≤ gammaConst * M.r / M.R)]
      congr 1; ring
    rw [hb_pow]
    have hN := hconv N (M_seq N) (δ_seq N) (hM_pos N) (hδ0 N) (hδ1 N) (hM_ge N)
    simpa [F, edmdOp, L_ell2, ContinuousLinearMap.comp_assoc] using hN
  obtain ⟨lamL, lamF, hEnumL, hEnumF, hRate⟩ :=
    exists_eigenvalue_enumeration_geom_convergence F L_ell2 hF_fin hC_pos hb₀_pos hb₀_lt_one
      hF_bound
  have hEnumK : IsEigenvalueEnumeration K lamL := by
    have hK_eq : K = ContinuousLinearMap.precomp ℂ (transferOpH2 M hρr hρR) := by
      ext ℓ f
      exact koopmanOp_apply M hρr hρR ℓ f
    rw [hK_eq, IsEigenvalueEnumeration.precomp_iff (isCompactOperator_transferOpH2 M hρr hρR)]
    rw [show L_ell2 = (hardyDiskRepr ρ).toContinuousLinearEquiv.conjContinuousAlgEquiv
      (transferOpH2 M hρr hρR) from transferOpEll2_eq_conj M hρr hρR] at hEnumL
    exact (IsEigenvalueEnumeration.conj_iff (hardyDiskRepr ρ).toContinuousLinearEquiv
      (transferOpH2 M hρr hρR) lamL).mp hEnumL
  have hEnumOp : ∀ N, IsEigenvalueEnumeration (edmdOp N) (lamF N) := fun N ↦ by
    have hcomm := IsEigenvalueEnumeration.comp_comm_iff (diagVN ρ N)
      ((edmdOp N).comp (diagVNInv ρ hρ1 N)) (lamF N)
    have hF_eq : (diagVN ρ N).comp ((edmdOp N).comp (diagVNInv ρ hρ1 N)) = F N := rfl
    have hback : ((edmdOp N).comp (diagVNInv ρ hρ1 N)).comp (diagVN ρ N) = edmdOp N := by
      rw [ContinuousLinearMap.comp_assoc, diagVNInv_comp_diagVN]
      dsimp only [edmdOp]
      rw [ContinuousLinearMap.comp_assoc, edmdGOpFinite_def, liftMatrix_comp_projN]
    rw [← hback, ← hcomm, hF_eq]
    exact hEnumF N
  have hEnumMat : ∀ N : ℕ,
      IsEigenvalueEnumeration (Matrix.toEuclideanLin
        ((edmdHMatFinite N (M_seq N) (δ_seq N))⁻¹ *
          edmdGMatFinite M.T N (M_seq N) (δ_seq N))).toContinuousLinearMap
        (lamF N) := fun N ↦ by
    let matN : Matrix (Fin N) (Fin N) ℂ :=
      (edmdHMatFinite N (M_seq N) (δ_seq N))⁻¹ * edmdGMatFinite M.T N (M_seq N) (δ_seq N)
    have hlift_eq_comp :
        liftMatrix N matN = (euclidToEll2 N).toContinuousLinearMap.comp
          ((Matrix.toEuclideanLin matN).toContinuousLinearMap.comp (ell2ToEuclid N)) := by
      have hsingle : ∀ ℓ k : ℕ,
          liftMatrix N matN (lp.single 2 ℓ (1 : ℂ)) k =
            ((euclidToEll2 N).toContinuousLinearMap.comp
              ((Matrix.toEuclideanLin matN).toContinuousLinearMap.comp (ell2ToEuclid N)))
              (lp.single 2 ℓ (1 : ℂ)) k := by
        intro ℓ k
        rw [liftMatrix_apply_single]
        change _ = euclidToEll2 N ((Matrix.toEuclideanLin matN)
          (ell2ToEuclid N (lp.single 2 ℓ (1 : ℂ)))) k
        rw [euclidToEll2_apply]
        split_ifs with hk hℓ
        · rw [Matrix.toLpLin_apply]
          change matN ⟨k, hk⟩ ⟨ℓ, hℓ⟩ =
            Matrix.mulVec matN
              (fun j : Fin N ↦ (ell2ToEuclid N (lp.single 2 ℓ (1 : ℂ))) j) ⟨k, hk⟩
          simp only [Matrix.mulVec, dotProduct, ell2ToEuclid_apply, lp.single_apply]
          rw [Finset.sum_eq_single ⟨ℓ, hℓ⟩]
          · simp
          · intro j _ hj; simp [show j.val ≠ ℓ from fun h ↦ hj (Fin.ext h)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [Matrix.toLpLin_apply]
          change 0 =
            Matrix.mulVec matN
              (fun j : Fin N ↦ (ell2ToEuclid N (lp.single 2 ℓ (1 : ℂ))) j) ⟨k, hk⟩
          simp only [Matrix.mulVec, dotProduct, ell2ToEuclid_apply, lp.single_apply]
          exact (Finset.sum_eq_zero fun j _ ↦ by
            simp [show j.val ≠ ℓ from fun h ↦ hℓ (h ▸ j.isLt)]).symm
        · rfl
      have hcomp_single : (liftMatrix N matN).comp (projN N) =
          ((euclidToEll2 N).toContinuousLinearMap.comp
            ((Matrix.toEuclideanLin matN).toContinuousLinearMap.comp (ell2ToEuclid N))).comp
            (projN N) := by
        ext x k
        have hpx : projN N x = ∑ ℓ ∈ Finset.range N, (x ℓ) • lp.single 2 ℓ (1 : ℂ) := by
          ext m; rw [projN_apply, lp.coeFn_sum, Finset.sum_apply]
          by_cases hm : m < N
          · rw [ite_eq_left hm, Finset.sum_eq_single m]
            · simp [lp.single_apply]
            · intro ℓ _ hℓm; simp [lp.single_apply, hℓm.symm]
            · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
          · rw [ite_eq_right hm]
            refine (Finset.sum_eq_zero fun ℓ hℓ ↦ ?_).symm
            simp [lp.single_apply, show m ≠ ℓ from fun h ↦ hm (h ▸ Finset.mem_range.mp hℓ)]
        simp only [ContinuousLinearMap.comp_apply, hpx, map_sum, map_smul, lp.coeFn_sum,
          Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        congr 1
        exact hsingle ℓ k
      have hproj_r : ((euclidToEll2 N).toContinuousLinearMap.comp
            ((Matrix.toEuclideanLin matN).toContinuousLinearMap.comp (ell2ToEuclid N))).comp
            (projN N) =
          (euclidToEll2 N).toContinuousLinearMap.comp
            ((Matrix.toEuclideanLin matN).toContinuousLinearMap.comp (ell2ToEuclid N)) := by
        ext x k
        simp only [ContinuousLinearMap.comp_apply]
        have hell : ell2ToEuclid N (projN N x) = ell2ToEuclid N x := by
          ext j
          simp [ell2ToEuclid_apply, projN_apply, j.isLt]
        rw [hell]
      rw [← liftMatrix_comp_projN N matN, hcomp_single, hproj_r]
    have hlift_eq : edmdOp N = (euclidToEll2 N).toContinuousLinearMap.comp
        ((Matrix.toEuclideanLin matN).toContinuousLinearMap.comp (ell2ToEuclid N)) := by
      dsimp only [edmdOp, matN]
      rw [edmdHOpFinitePseudoinv_def, edmdGOpFinite_def, ← liftMatrix_mul, hlift_eq_comp]
    have hiff := isEigenvalueEnumeration_liftMatrix_iff (ell2ToEuclid_comp_euclidToEll2 N)
      matN (lamF N)
    exact hiff.mp (hlift_eq ▸ hEnumOp N)
  exact ⟨lamL, lamF, hEnumK, hEnumOp, hEnumMat, hRate⟩

/-- Main spectral convergence theorem for monomial EDMD: for any analytic full branch map `M`
with `r / R < 1 / γ` and any equidistant node schedule `M_seq N ≥ N² R^N` (`0 < M_seq N`,
`0 ≤ δ_seq N ≤ 2 / M_seq N`), there exists a radius `ρ` with `r < ρ < R` (giving the Hilbert
space `HardyDisk ρ` of holomorphic functions on `Metric.ball 0 ρ` with Banach dual
`StrongDual ℂ (HardyDisk ρ)`) such that the Koopman operator `koopmanOp M hρr hρR` is compact and
there exist eigenvalue enumerations of `koopmanOp M hρr hρR` and the `N × N` monomial EDMD matrix
`(\hat H_N^{(M)})⁻¹ \hat G_N^{(M)}` converging exponentially for every fixed index `k : ℕ`. -/
theorem main_edmd_spectral_convergence (M : AnalyticFullBranchMap)
    (hgap : M.r / M.R < 1 / gammaConst)
    (M_seq : ℕ → ℕ) (δ_seq : ℕ → ℝ)
    (hM_pos : ∀ N : ℕ, 0 < M_seq N)
    (hδ0 : ∀ N : ℕ, 0 ≤ δ_seq N)
    (hδ1 : ∀ N : ℕ, δ_seq N ≤ 2 / (M_seq N : ℝ))
    (hM_ge : ∀ N : ℕ, (N : ℝ) ^ 2 * M.R ^ N ≤ (M_seq N : ℝ)) :
    ∃ (ρ : ℝ) (hρr : M.r < ρ) (hρR : ρ < M.R),
      IsCompactOperator (koopmanOp M hρr hρR) ∧
      ∃ (lamK : ℕ → ℂ) (lamEDMD : ℕ → ℕ → ℂ),
        IsEigenvalueEnumeration (koopmanOp M hρr hρR) lamK ∧
        (∀ N : ℕ, IsEigenvalueEnumeration
          (Matrix.toEuclideanLin
            ((edmdHMatFinite N (M_seq N) (δ_seq N))⁻¹ *
              edmdGMatFinite M.T N (M_seq N) (δ_seq N))).toContinuousLinearMap
          (lamEDMD N)) ∧
        (∀ k : ℕ, ∃ C > 0, ∃ b : ℝ, 0 < b ∧ b < 1 ∧
          ∀ N : ℕ, ‖lamEDMD N k - lamK k‖ ≤ C * b ^ N) := by
  obtain ⟨hK_cpt, lamK, lamEDMD, hEnumK, _, hEnumMat, hRate⟩ :=
    edmd_koopman_eigenvalue_convergence M hgap M_seq δ_seq hM_pos hδ0 hδ1 hM_ge
  exact ⟨Real.sqrt (M.r * M.R / gammaConst), r_lt_optRadius M hgap, optRadius_lt_R M hgap,
    hK_cpt, lamK, lamEDMD, hEnumK, hEnumMat, hRate⟩

/-! ### 4. Intended-domain joint non-vacuity verification -/

/-- Concrete intended-domain witness: the 7-branch uniform expanding map (`r = 16`, `R = 100`)
simultaneously satisfies all hypotheses of the operator and eigenvalue convergence theorems with
node count `M_seq N = max 1 (N² · 100^N)` and midpoint shift `δ_seq N = 1 / M_seq N`. -/
theorem uniformExpandingMap_seven_main_theorem :
    let M : AnalyticFullBranchMap :=
      uniformExpandingMap 7 (by norm_num) 16 100 (by norm_num) (by norm_num) (by norm_num)
    let M_seq : ℕ → ℕ := fun N ↦ max 1 (N ^ 2 * 100 ^ N)
    let δ_seq : ℕ → ℝ := fun N ↦ 1 / (M_seq N : ℝ)
    ∃ (ρ : ℝ) (hρr : M.r < ρ) (hρR : ρ < M.R),
      IsCompactOperator (koopmanOp M hρr hρR) ∧
      ∃ (lamK : ℕ → ℂ) (lamEDMD : ℕ → ℕ → ℂ),
        IsEigenvalueEnumeration (koopmanOp M hρr hρR) lamK ∧
        (∀ N : ℕ, IsEigenvalueEnumeration
          (Matrix.toEuclideanLin
            ((edmdHMatFinite N (M_seq N) (δ_seq N))⁻¹ *
              edmdGMatFinite M.T N (M_seq N) (δ_seq N))).toContinuousLinearMap
          (lamEDMD N)) ∧
        (∀ k : ℕ, ∃ C > 0, ∃ b : ℝ, 0 < b ∧ b < 1 ∧
          ∀ N : ℕ, ‖lamEDMD N k - lamK k‖ ≤ C * b ^ N) := by
  intro M M_seq δ_seq
  have hgap : M.r / M.R < 1 / gammaConst := by
    dsimp only [M]
    rw [uniformExpandingMap_r, uniformExpandingMap_R, gammaConst_eq]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < (1 + Real.sqrt 2) ^ 2 := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    nlinarith [Real.sqrt_nonneg 2, hsq]
  have hM_pos : ∀ N, 0 < M_seq N := fun N ↦ Nat.lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ0 : ∀ N, 0 ≤ δ_seq N := fun N ↦ by dsimp only [δ_seq]; positivity
  have hδ1 : ∀ N, δ_seq N ≤ 2 / (M_seq N : ℝ) := fun N ↦ by
    dsimp only [δ_seq]
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have hM_ge : ∀ N : ℕ, (N : ℝ) ^ 2 * M.R ^ N ≤ (M_seq N : ℝ) := fun N ↦ by
    dsimp only [M, M_seq]
    rw [uniformExpandingMap_R]
    have hle : N ^ 2 * 100 ^ N ≤ max 1 (N ^ 2 * 100 ^ N) := le_max_right _ _
    exact_mod_cast hle
  exact main_edmd_spectral_convergence M hgap M_seq δ_seq hM_pos hδ0 hδ1 hM_ge

/-- On the 7-branch uniform expanding map `M` (`r = 16`, `R = 100`), changing the exponent `k` on
`T(x)` in the infinite-node cross-correlation integral alters its value: `edmdGInf M.T 1 0 = 0`
whereas `edmdGInf M.T 2 0 = 1 / 3`. -/
theorem edmdGInf_wrong_exponent_counterexample :
    let M : AnalyticFullBranchMap :=
      uniformExpandingMap 7 (by norm_num) 16 100 (by norm_num) (by norm_num) (by norm_num)
    edmdGInf M.T 1 0 ≠ edmdGInf M.T 2 0 := by
  intro M
  have hgi (k : ℕ) (ℓ : Fin M.d) : IntegrableOn (fun x : ℝ ↦
      (x : ℂ) ^ k * ((M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * (1 : ℂ))) (Set.Ioo (-1) 1) := by
    have hcont : ContinuousOn (fun x : ℝ ↦
        (x : ℂ) ^ k * ((M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * (1 : ℂ))) (Set.Icc (-1) 1) :=
      (Complex.continuous_ofReal.pow k).continuousOn.mul
        ((((M.φ_deriv_diff ℓ).continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun _ hx ↦ M.ofReal_mem_ball_R hx).const_mul _).mul continuousOn_const)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hsum_deriv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ∑ ℓ : Fin M.d, (M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * (1 : ℂ) = 1 := fun x _ ↦ by
    have hterm : ∀ ℓ : Fin M.d,
        (M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * (1 : ℂ) = (1 / 7 : ℂ) := fun ℓ ↦ by
      have hσ : M.σ ℓ = 1 := uniformExpandingMap_σ 7 _ 16 100 _ _ _ ℓ
      have hφ : M.φ ℓ = fun w : ℂ ↦
          w / (7 : ℂ) + ((-1 + (2 * (ℓ.val : ℝ) + 1) / (7 : ℝ) : ℝ) : ℂ) := by
        ext w; exact uniformExpandingMap_φ 7 _ 16 100 _ _ _ ℓ w
      have hd : HasDerivAt
          (fun w : ℂ ↦ w / (7 : ℂ) + ((-1 + (2 * (ℓ.val : ℝ) + 1) / (7 : ℝ) : ℝ) : ℂ))
          ((7 : ℂ)⁻¹) (x : ℂ) := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id (x : ℂ)).div_const (7 : ℂ)).add_const
            ((-1 + (2 * (ℓ.val : ℝ) + 1) / (7 : ℝ) : ℝ) : ℂ)
      rw [hσ, hφ, hd.deriv]; push_cast; ring
    have hcard : (Finset.univ : Finset (Fin M.d)).card = 7 := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact uniformExpandingMap_d 7 _ 16 100 _ _ _
    rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_const, hcard]
    norm_num
  have heval (k : ℕ) : edmdGInf M.T k 0 = (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ k : ℝ) : ℂ) := by
    rw [edmdGInf_def]
    push_cast
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal]
    congr 1
    have hlhs : ∫ x in (-1 : ℝ)..1, (((M.T x) ^ k * x ^ 0 : ℝ) : ℂ) =
        ∫ x in (-1 : ℝ)..1, (M.T x : ℂ) ^ k * (1 : ℂ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by push_cast; ring
    rw [hlhs, integral_comp_mul_eq_integral_mul_transferOp M
      (fun x : ℝ ↦ (x : ℂ) ^ k) (fun _ ↦ (1 : ℂ)) (hgi k)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [hsum_deriv x hx, mul_one, Complex.ofReal_pow]
  rw [heval 1, heval 2, integral_pow, integral_pow]
  norm_num

/-- Without the inverse on the rightmost scaling operator `V_N`, on the 7-branch uniform expanding
map `M` (`r = 16`, `R = 100`, satisfying `r / R < 1 / γ`) at the optimal radius `ρ = √(r R / γ)`,
the product `V_N H_N† G_N V_N` does not converge to `L` in operator norm as `N → ∞` (its `(1, 1)`
matrix entry equals `ρ² / 7 > 36` for every `N ≥ 2`, whereas the `(1, 1)` entry of `L` equals
`1 / 7`). -/
theorem edmdInf_missing_inv_counterexample :
    let M : AnalyticFullBranchMap :=
      uniformExpandingMap 7 (by norm_num) 16 100 (by norm_num) (by norm_num) (by norm_num)
    have hgap : M.r / M.R < 1 / gammaConst := by
      dsimp only [M]
      rw [uniformExpandingMap_r, uniformExpandingMap_R, gammaConst_eq]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpos : 0 < (1 + Real.sqrt 2) ^ 2 := by positivity
      rw [div_lt_div_iff₀ (by norm_num) hpos]
      nlinarith [Real.sqrt_nonneg 2, hsq]
    let ρ : ℝ := Real.sqrt (M.r * M.R / gammaConst)
    have hρr : M.r < ρ := r_lt_optRadius M hgap
    have hρR : ρ < M.R := optRadius_lt_R M hgap
    ¬ Tendsto (fun N : ℕ ↦
        ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp
            ((edmdGOpN M N).comp (diagVN ρ N))) -
          transferOpEll2 M hρr hρR‖) atTop (𝓝 0) := by
  intro M hgap ρ hρr hρR htend
  have hρ1 : 1 < ρ := one_lt_optRadius M hgap
  have hρ0 : 0 < ρ := by linarith
  have hρ_gt16 : 16 < ρ := by
    have hr16 : M.r = 16 := uniformExpandingMap_r 7 _ 16 100 _ _ _
    linarith
  have hd_eq : M.d = 7 := uniformExpandingMap_d 7 _ 16 100 _ _ _
  have hbasis_eval : transferOpH2 M hρr hρR (hardyDiskBasis ρ 1) =
      ((1 / 7 : ℂ)) • hardyDiskBasis ρ 1 := by
    refine HardyDisk.ext_on_ball hρ0 fun z hz ↦ ?_
    rw [transferOpH2_apply M hρr hρR _ hz, HardyDisk.smul_apply, hardyDiskBasis_apply 1 hz]
    have hterm : ∀ ℓ : Fin M.d,
        (M.σ ℓ : ℂ) * deriv (M.φ ℓ) z * hardyDiskBasis ρ 1 (M.φ ℓ z) =
          (1 / 7 : ℂ) * (z / (7 * (ρ : ℂ)) +
            ((-1 + (2 * (ℓ.val : ℝ) + 1) / (7 : ℝ) : ℝ) : ℂ) / (ρ : ℂ)) := fun ℓ ↦ by
      have hzR : z ∈ Metric.ball (0 : ℂ) M.R := Metric.ball_subset_ball hρR.le hz
      have hφ_mem : M.φ ℓ z ∈ Metric.ball (0 : ℂ) ρ :=
        Metric.ball_subset_ball hρr.le (M.φ_mapsTo_ball ℓ hzR)
      rw [hardyDiskBasis_apply 1 hφ_mem]
      have hσ : M.σ ℓ = 1 := uniformExpandingMap_σ 7 _ 16 100 _ _ _ ℓ
      have hφ : M.φ ℓ = fun w : ℂ ↦
          w / (7 : ℂ) + ((-1 + (2 * (ℓ.val : ℝ) + 1) / (7 : ℝ) : ℝ) : ℂ) := by
        ext w; exact uniformExpandingMap_φ 7 _ 16 100 _ _ _ ℓ w
      have hd : HasDerivAt
          (fun w : ℂ ↦ w / (7 : ℂ) + ((-1 + (2 * (ℓ.val : ℝ) + 1) / (7 : ℝ) : ℝ) : ℂ))
          ((7 : ℂ)⁻¹) z := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id z).div_const (7 : ℂ)).add_const
            ((-1 + (2 * (ℓ.val : ℝ) + 1) / (7 : ℝ) : ℝ) : ℂ)
      rw [hσ, hφ, hd.deriv, pow_one]
      push_cast; ring
    rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, ← Finset.mul_sum]
    have hsum_const : ∑ ℓ : Fin M.d,
        ((-1 + (2 * (ℓ.val : ℝ) + 1) / (7 : ℝ) : ℝ) : ℂ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ ((-1 + (2 * (k : ℝ) + 1) / (7 : ℝ) : ℝ) : ℂ)) M.d, hd_eq]
      norm_num [Finset.sum_range_succ]
    have hcard : (Finset.univ : Finset (Fin M.d)).card = 7 := by
      rw [Finset.card_univ, Fintype.card_fin, hd_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard, ← Finset.sum_div, hsum_const, zero_div,
      add_zero]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]
    have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    field_simp [hρne]
  let e1 : Ell2 := lp.single 2 1 (1 : ℂ)
  have hLe1 : transferOpEll2 M hρr hρR e1 = ((1 / 7 : ℂ)) • e1 := by
    have hrepr : hardyDiskRepr ρ (hardyDiskBasis ρ 1) = e1 := by
      ext m
      rw [hardyDiskRepr_apply hρ0.ne', ← inner_hardyDiskBasis hρ0.ne']
      by_cases hm : m = 1
      · subst hm
        rw [orthonormal_iff_ite.mp (hardyDiskBasis ρ).orthonormal 1 1, ite_eq_left rfl]
        simp [e1]
      · rw [orthonormal_iff_ite.mp (hardyDiskBasis ρ).orthonormal m 1, ite_eq_right hm]
        simp [e1, lp.single_apply, Pi.single_eq_of_ne hm]
    have hsymm : (hardyDiskRepr ρ).symm e1 = hardyDiskBasis ρ 1 :=
      ((hardyDiskRepr ρ).symm_apply_eq).mpr hrepr.symm
    rw [transferOpEll2_apply, hsymm, hbasis_eval, map_smul, hrepr]
  have hexact : ∀ N : ℕ, 2 ≤ N →
      ((diagVN ρ N).comp ((gramOpNPseudoinv N).comp ((edmdGOpN M N).comp (diagVN ρ N)))) e1 1 =
        ((ρ : ℂ) ^ 2) / 7 := by
    intro N hN
    have h1N : 1 < N := by omega
    have hVe1 : diagVN ρ N e1 = ((ρ : ℂ)) • e1 := by
      ext m
      rw [diagVN_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hm : m = 1
      · subst hm; simp [h1N, e1, lp.single_apply]
      · by_cases hmN : m < N <;> simp [hmN, e1, lp.single_apply, hm]
    have hPe1 : projN N e1 = e1 := by
      ext m
      rw [projN_apply]
      by_cases hm : m = 1
      · subst hm; simp [h1N]
      · simp [e1, lp.single_apply, hm]
    have htail :
        (((1 : Ell2 →L[ℂ] Ell2) - projN N) (transferOpEll2 M hρr hρR (projN N e1))) = 0 := by
      rw [hPe1, hLe1, map_smul, sub_apply, one_apply_eq_self, hPe1, sub_self, smul_zero]
    have hGe1 : edmdGOpN M N (diagVN ρ N e1) =
        gramOpN N
          (diagVNInv ρ hρ1 N (transferOpEll2N M hρr hρR N (diagVN ρ N (diagVN ρ N e1)))) := by
      have hG := congrArg (fun T : Ell2 →L[ℂ] Ell2 ↦ T (diagVN ρ N e1)) (edmdGOpN_eq M hρr hρR N)
      simp only [add_apply, ContinuousLinearMap.comp_apply] at hG
      have hzero_term :
          (projN N) (gramOp (((1 : Ell2 →L[ℂ] Ell2) - projN N)
            ((diagVInv ρ hρ1) (((1 : Ell2 →L[ℂ] Ell2) - projN N)
              ((transferOpEll2 M hρr hρR)
                ((projN N) ((diagVN ρ N) ((diagVN ρ N) e1)))))))) = 0 := by
        have hinner0 :
            (((1 : Ell2 →L[ℂ] Ell2) - projN N)
              ((transferOpEll2 M hρr hρR) ((projN N) ((diagVN ρ N) ((diagVN ρ N) e1))))) = 0 := by
          rw [hVe1, map_smul, hVe1, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
            htail, smul_zero, smul_zero]
        rw [hinner0, map_zero, map_zero, map_zero, map_zero]
      rw [hG, hzero_term, add_zero]
    have hprod : ((diagVN ρ N).comp ((gramOpNPseudoinv N).comp ((edmdGOpN M N).comp (diagVN ρ N))))
        e1 = transferOpEll2N M hρr hρR N (diagVN ρ N (diagVN ρ N e1)) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [hGe1]
      have h1 := congrArg (fun T : Ell2 →L[ℂ] Ell2 ↦ T
        (diagVNInv ρ hρ1 N (transferOpEll2N M hρr hρR N (diagVN ρ N (diagVN ρ N e1)))))
        (gramOpNPseudoinv_comp_gramOpN N)
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [h1]
      have h2 := congrArg (fun T : Ell2 →L[ℂ] Ell2 ↦ T
        (diagVNInv ρ hρ1 N (transferOpEll2N M hρr hρR N (diagVN ρ N (diagVN ρ N e1)))))
        (diagVN_comp_projN ρ N)
      simp only [ContinuousLinearMap.comp_apply] at h2
      rw [h2]
      have h3 := congrArg (fun T : Ell2 →L[ℂ] Ell2 ↦ T
        (transferOpEll2N M hρr hρR N (diagVN ρ N (diagVN ρ N e1))))
        (diagVN_comp_diagVNInv ρ hρ1 N)
      simp only [ContinuousLinearMap.comp_apply] at h3
      rw [h3]
      have hpp := congrArg (fun T : Ell2 →L[ℂ] Ell2 ↦
        T (transferOpEll2 M hρr hρR (projN N (diagVN ρ N (diagVN ρ N e1))))) (projN_comp_projN N)
      simp only [ContinuousLinearMap.comp_apply] at hpp
      exact hpp
    have hvec : transferOpEll2N M hρr hρR N (diagVN ρ N (diagVN ρ N e1)) =
        (((ρ : ℂ) * (ρ : ℂ) * (1 / 7 : ℂ))) • e1 := by
      rw [hVe1, map_smul, hVe1, map_smul, map_smul]
      have hLNe1 : transferOpEll2N M hρr hρR N e1 = ((1 / 7 : ℂ)) • e1 := by
        change projN N (transferOpEll2 M hρr hρR (projN N e1)) = _
        rw [hPe1, hLe1, map_smul, hPe1]
      rw [hLNe1, smul_smul, smul_smul]
    rw [hprod, hvec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have he1_1 : e1 1 = 1 := by simp [e1]
    rw [he1_1]
    ring
  have hlower : ∀ N : ℕ, 2 ≤ N →
      (35 : ℝ) ≤ ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp
          ((edmdGOpN M N).comp (diagVN ρ N))) - transferOpEll2 M hρr hρR‖ := by
    intro N hN
    let T_op := (diagVN ρ N).comp ((gramOpNPseudoinv N).comp ((edmdGOpN M N).comp (diagVN ρ N))) -
      transferOpEll2 M hρr hρR
    have he1_norm : ‖e1‖ = 1 := by simp [e1, lp.norm_single]
    have hcoord : ‖T_op e1 1‖ ≤ ‖T_op‖ := by
      calc ‖T_op e1 1‖ ≤ ‖T_op e1‖ := lp.norm_apply_le_norm (by norm_num) (T_op e1) 1
        _ ≤ ‖T_op‖ * ‖e1‖ := ContinuousLinearMap.le_opNorm T_op e1
        _ = ‖T_op‖ := by rw [he1_norm, mul_one]
    have hval1 : ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp
        ((edmdGOpN M N).comp (diagVN ρ N))) e1 1‖ = ρ ^ 2 / 7 := by
      rw [hexact N hN, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
      norm_num
    have hval2 : ‖transferOpEll2 M hρr hρR e1 1‖ = 1 / 7 := by
      rw [hLe1, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      simp [e1]
    have htri : ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp
          ((edmdGOpN M N).comp (diagVN ρ N))) e1 1‖ -
        ‖transferOpEll2 M hρr hρR e1 1‖ ≤ ‖T_op e1 1‖ := by
      simpa [T_op] using norm_sub_norm_le
        (((diagVN ρ N).comp ((gramOpNPseudoinv N).comp ((edmdGOpN M N).comp (diagVN ρ N)))) e1 1)
        (transferOpEll2 M hρr hρR e1 1)
    have hsq_gt : 256 < ρ ^ 2 := by nlinarith
    linarith
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend 1 zero_lt_one
  have hlt := hN₀ (max 2 N₀) (le_max_right 2 N₀)
  have hge := hlower (max 2 N₀) (le_max_left 2 N₀)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith

/-- Counterexample to literal Lemma 2.3 (`ms.tex`, lines 385–393) under the Section 2.1 standing
assumptions (`φ_ℓ ∈ H^∞(D_R)`, `φ_ℓ(D_R) ⊆ D_r`) without the additional bounded-derivative
hypothesis `φ_ℓ' ∈ H^∞(D_R)`. For `R = 4`, `r = 3`, and `d = 2`, the inverse branches
`φ_ℓ(z) = (z + (-1)^{ℓ + 1}) / 2 + (1 / 20) ((4 - z)^{1/2} - (a₀ + a₁ z))` (with `a₀, a₁` chosen
so the perturbation vanishes at `±1`) are holomorphic on `D_4`, map `D_4` into `D_3`, map
`[-1, 1]` smoothly and strictly monotonically onto `[-1, 0]` and `[0, 1]` with `φ_ℓ' > 0` on
`[-1, 1]`, yet `∑_ℓ φ_ℓ'(z)` is unbounded on `D_4` (diverging like `(4 - x)^{-1/2}` as `x → 4⁻`),
so the formal transfer operator image `L̃ 1` does not belong to `H^∞(D_4)`. -/
theorem lemma3_unbounded_deriv_counterexample :
    let R : ℝ := 4
    let r : ℝ := 3
    let ε : ℝ := 1 / 20
    let a0 : ℝ := (Real.sqrt 5 + Real.sqrt 3) / 2
    let a1 : ℝ := (Real.sqrt 3 - Real.sqrt 5) / 2
    let δfun : ℂ → ℂ := fun z ↦
      ((R : ℂ) - z) ^ ((1 / 2 : ℝ) : ℂ) - ((a0 : ℂ) + (a1 : ℂ) * z)
    let φ : Fin 2 → ℂ → ℂ := fun ℓ z ↦
      (z + (if ℓ.val = 0 then (-1 : ℂ) else (1 : ℂ))) / 2 + (ε : ℂ) * δfun z
    let δReal : ℝ → ℝ := fun x ↦ Real.sqrt (R - x) - (a0 + a1 * x)
    let φReal : Fin 2 → ℝ → ℝ := fun ℓ x ↦
      (x + (if ℓ.val = 0 then (-1 : ℝ) else (1 : ℝ))) / 2 + ε * δReal x
    (1 < r ∧ r < R) ∧
    (∀ ℓ, DifferentiableOn ℂ (φ ℓ) (Metric.ball (0 : ℂ) R)) ∧
    (∀ ℓ, Set.MapsTo (φ ℓ) (Metric.ball (0 : ℂ) R) (Metric.ball (0 : ℂ) r)) ∧
    (∀ ℓ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, (φReal ℓ x : ℂ) = φ ℓ (x : ℂ)) ∧
    (φReal 0 (-1) = -1 ∧ φReal 0 1 = 0 ∧ φReal 1 (-1) = 0 ∧ φReal 1 1 = 1) ∧
    (∀ ℓ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < deriv (φReal ℓ) x) ∧
    (∀ B : ℝ, ∃ z ∈ Metric.ball (0 : ℂ) R, B < ‖∑ ℓ : Fin 2, deriv (φ ℓ) z‖) := by
  intro R r ε a0 a1 δfun φ δReal φReal
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hsqrt3_lt : Real.sqrt 3 < (18 / 10 : ℝ) := by nlinarith [Real.sqrt_nonneg 3]
  have hsqrt5_gt : (22 / 10 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hsqrt5_lt : Real.sqrt 5 < (23 / 10 : ℝ) := by nlinarith [Real.sqrt_nonneg 5]
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) R, (R : ℂ) - z ∈ Complex.slitPlane := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hpos : 0 < ((R : ℂ) - z).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      dsimp only [R] at hz ⊢
      linarith
    exact Or.inl hpos
  have hδ_deriv : ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt δfun (-((1 / 2 : ℂ) * ((R : ℂ) - z) ^ ((-(1 / 2 : ℝ)) : ℂ)) - (a1 : ℂ)) z := by
    intro z hz
    have hlin : HasDerivAt (fun w : ℂ ↦ (R : ℂ) - w) (-1) z := by
      have h := (hasDerivAt_const z (R : ℂ)).sub (hasDerivAt_id z)
      have h0 : (0 : ℂ) - 1 = -1 := by ring
      exact h0 ▸ h
    have hpow : HasDerivAt (fun w : ℂ ↦ ((R : ℂ) - w) ^ ((1 / 2 : ℝ) : ℂ))
        (((1 / 2 : ℝ) : ℂ) * ((R : ℂ) - z) ^ (((1 / 2 : ℝ) : ℂ) - 1) * (-1)) z :=
      hlin.cpow_const (hslit z hz)
    have haff : HasDerivAt (fun w : ℂ ↦ (a0 : ℂ) + (a1 : ℂ) * w) (a1 : ℂ) z := by
      have h : HasDerivAt (fun w : ℂ ↦ (a0 : ℂ) + (a1 : ℂ) * w) ((0 : ℂ) + (a1 : ℂ) * 1) z :=
        (hasDerivAt_const z (a0 : ℂ)).add ((hasDerivAt_id z).const_mul (a1 : ℂ))
      convert h using 1
      ring
    have hsub := hpow.sub haff
    have hexp : ((1 / 2 : ℝ) : ℂ) - 1 = ((-(1 / 2 : ℝ)) : ℂ) := by push_cast; ring
    have hval : ((1 / 2 : ℝ) : ℂ) * ((R : ℂ) - z) ^ (((1 / 2 : ℝ) : ℂ) - 1) * (-1) - (a1 : ℂ) =
        -((1 / 2 : ℂ) * ((R : ℂ) - z) ^ ((-(1 / 2 : ℝ)) : ℂ)) - (a1 : ℂ) := by
      rw [hexp]; push_cast; ring
    exact hval ▸ hsub
  have hφ_deriv : ∀ ℓ, ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt (φ ℓ)
        ((1 / 2 : ℂ) + (ε : ℂ) *
          (-((1 / 2 : ℂ) * ((R : ℂ) - z) ^ ((-(1 / 2 : ℝ)) : ℂ)) - (a1 : ℂ))) z := by
    intro ℓ z hz
    have h1 : HasDerivAt (fun w : ℂ ↦ (w + (if ℓ.val = 0 then (-1 : ℂ) else (1 : ℂ))) / 2)
        (1 / 2 : ℂ) z := by
      simpa using ((hasDerivAt_id z).add_const _).div_const (2 : ℂ)
    exact h1.add ((hδ_deriv z hz).const_mul (ε : ℂ))
  have hdiff : ∀ ℓ, DifferentiableOn ℂ (φ ℓ) (Metric.ball (0 : ℂ) R) := fun ℓ z hz ↦
    (hφ_deriv ℓ z hz).differentiableAt.differentiableWithinAt
  have hmaps : ∀ ℓ, Set.MapsTo (φ ℓ) (Metric.ball (0 : ℂ) R) (Metric.ball (0 : ℂ) r) := by
    intro ℓ z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have h4z_le : ‖(R : ℂ) - z‖ ≤ 8 := by
      calc ‖(R : ℂ) - z‖ ≤ ‖(R : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 4 + 4 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < R)]
          dsimp only [R] at hz ⊢; linarith
        _ = 8 := by norm_num
    have hcpow_le : ‖((R : ℂ) - z) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤ 3 := by
      have hne : (R : ℂ) - z ≠ 0 := Complex.slitPlane_ne_zero (hslit z hz_ball)
      have hsq_eq : (((R : ℂ) - z) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = (R : ℂ) - z := by
        rw [← Complex.cpow_nat_mul]
        norm_num
      have hsq_norm : ‖((R : ℂ) - z) ^ ((1 / 2 : ℝ) : ℂ)‖ ^ 2 ≤ 9 := by
        rw [← norm_pow, hsq_eq]
        linarith
      nlinarith [norm_nonneg (((R : ℂ) - z) ^ ((1 / 2 : ℝ) : ℂ))]
    have ha0_norm : ‖(a0 : ℂ)‖ ≤ 21 / 10 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp only [a0]; linarith)]
      dsimp only [a0]; linarith
    have ha1_norm : ‖(a1 : ℂ)‖ ≤ 3 / 10 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp only [a1]; linarith)]
      dsimp only [a1]; linarith
    have hδ_le : ‖δfun z‖ ≤ 7 := by
      have hadd : ‖(a0 : ℂ) + (a1 : ℂ) * z‖ ≤ ‖(a0 : ℂ)‖ + ‖(a1 : ℂ)‖ * ‖z‖ :=
        (norm_add_le (a0 : ℂ) ((a1 : ℂ) * z)).trans_eq (by rw [norm_mul])
      have hsub := norm_sub_le (((R : ℂ) - z) ^ ((1 / 2 : ℝ) : ℂ)) ((a0 : ℂ) + (a1 : ℂ) * z)
      have hz4 : ‖z‖ < 4 := hz
      have hprod : ‖(a1 : ℂ)‖ * ‖z‖ ≤ (3 / 10) * 4 :=
        mul_le_mul ha1_norm hz4.le (norm_nonneg _) (by norm_num)
      change ‖((R : ℂ) - z) ^ ((1 / 2 : ℝ) : ℂ) - ((a0 : ℂ) + (a1 : ℂ) * z)‖ ≤ 7
      linarith
    have hif_norm : ‖(if ℓ.val = 0 then (-1 : ℂ) else (1 : ℂ))‖ = 1 := by
      split_ifs <;> simp
    have hlin_lt : ‖(z + (if ℓ.val = 0 then (-1 : ℂ) else (1 : ℂ))) / 2‖ < 5 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      have htri : ‖z + (if ℓ.val = 0 then (-1 : ℂ) else (1 : ℂ))‖ ≤ ‖z‖ + 1 := by
        have h := norm_add_le z (if ℓ.val = 0 then (-1 : ℂ) else (1 : ℂ))
        linarith
      have hz4 : ‖z‖ < 4 := hz
      linarith
    have hε_norm : ‖(ε : ℂ)‖ = 1 / 20 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < ε)]
    have htot : ‖φ ℓ z‖ ≤ ‖(z + (if ℓ.val = 0 then (-1 : ℂ) else (1 : ℂ))) / 2‖ +
        ‖(ε : ℂ)‖ * ‖δfun z‖ := by
      simpa [φ, norm_mul] using norm_add_le ((z + (if ℓ.val = 0 then (-1 : ℂ) else (1 : ℂ))) / 2)
        ((ε : ℂ) * δfun z)
    have hεδ : ‖(ε : ℂ)‖ * ‖δfun z‖ ≤ (1 / 20) * 7 := by
      rw [hε_norm]; linarith
    dsimp only [r]; linarith
  have hreal_eq : ∀ ℓ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, (φReal ℓ x : ℂ) = φ ℓ (x : ℂ) := by
    intro ℓ x hx
    have h4x : 0 ≤ R - x := by dsimp only [R]; linarith [hx.2]
    have hsqrt_coe : (Real.sqrt (R - x) : ℂ) = ((R : ℂ) - (x : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h4x (1 / 2 : ℝ)]
      push_cast; rfl
    dsimp only [φReal, φ, δReal, δfun]
    push_cast
    rw [hsqrt_coe]
    split_ifs <;> push_cast <;> ring
  have hend : φReal 0 (-1) = -1 ∧ φReal 0 1 = 0 ∧ φReal 1 (-1) = 0 ∧ φReal 1 1 = 1 := by
    have hδm : δReal (-1) = 0 := by
      dsimp only [δReal, R, a0, a1]
      norm_num; ring
    have hδp : δReal 1 = 0 := by
      dsimp only [δReal, R, a0, a1]
      norm_num; ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [φReal] <;> simp [hδm, hδp]
  have hreal_deriv : ∀ ℓ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < deriv (φReal ℓ) x := by
    intro ℓ x hx
    have h4x : 0 < R - x := by dsimp only [R]; linarith [hx.2]
    have hsqrt_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (R - t)) (-(2 * Real.sqrt (R - x))⁻¹) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ R - t) (-1) x := by
        have h := (hasDerivAt_const x R).sub (hasDerivAt_id x)
        have h0 : (0 : ℝ) - 1 = -1 := by ring
        exact h0 ▸ h
      have hs : HasDerivAt (fun t : ℝ ↦ (R - t) ^ (1 / 2 : ℝ))
          ((-1 : ℝ) * (1 / 2 : ℝ) * (R - x) ^ ((1 / 2 : ℝ) - 1)) x :=
        hlin.rpow_const (Or.inl h4x.ne')
      have hfun : (fun t : ℝ ↦ Real.sqrt (R - t)) = fun t : ℝ ↦ (R - t) ^ (1 / 2 : ℝ) := by
        funext t; exact Real.sqrt_eq_rpow (R - t)
      have hval : (-1 : ℝ) * (1 / 2 : ℝ) * (R - x) ^ ((1 / 2 : ℝ) - 1) =
          -(2 * Real.sqrt (R - x))⁻¹ := by
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg h4x.le, ← Real.sqrt_eq_rpow]
        ring
      rw [hfun]
      exact hval ▸ hs
    have hδr_d : HasDerivAt δReal (-(2 * Real.sqrt (R - x))⁻¹ - a1) x := by
      have haff : HasDerivAt (fun t : ℝ ↦ a0 + a1 * t) a1 x := by
        have h : HasDerivAt (fun t : ℝ ↦ a0 + a1 * t) ((0 : ℝ) + a1 * 1) x :=
          (hasDerivAt_const x a0).add ((hasDerivAt_id x).const_mul a1)
        convert h using 1
        ring
      exact hsqrt_d.sub haff
    have hφr_d : HasDerivAt (φReal ℓ)
        ((1 / 2 : ℝ) + ε * (-(2 * Real.sqrt (R - x))⁻¹ - a1)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t + (if ℓ.val = 0 then (-1 : ℝ) else (1 : ℝ))) / 2)
          (1 / 2 : ℝ) x := by
        simpa using ((hasDerivAt_id x).add_const _).div_const (2 : ℝ)
      exact hlin.add (hδr_d.const_mul ε)
    rw [hφr_d.deriv]
    have h3le : (3 : ℝ) ≤ R - x := by dsimp only [R]; linarith [hx.2]
    have hsqrt_ge : 1 ≤ Real.sqrt (R - x) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (R - x) := Real.sqrt_le_sqrt (by linarith)
    have hinv_le : (2 * Real.sqrt (R - x))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have ha1_le : a1 ≤ 0 := by dsimp only [a1]; linarith
    dsimp only [ε]; linarith
  have hunbdd : ∀ B : ℝ, ∃ z ∈ Metric.ball (0 : ℂ) R, B < ‖∑ ℓ : Fin 2, deriv (φ ℓ) z‖ := by
    intro B
    let K : ℝ := 20 * max (|B| + 2) 1
    have hK_ge : 20 ≤ K := by
      dsimp only [K]; linarith [le_max_right (|B| + 2) (1 : ℝ)]
    have hK_pos : 0 < K := by linarith
    let t : ℝ := 1 / K ^ 2
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have ht_le1 : t ≤ 1 := by
      dsimp only [t]
      have hsq : (1 : ℝ) ≤ K ^ 2 := by nlinarith
      exact div_le_one_of_le₀ hsq (by positivity)
    let x : ℝ := R - t
    let z : ℂ := (x : ℂ)
    have hz : z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by dsimp only [x, R]; linarith)]
      dsimp only [x]; linarith
    refine ⟨z, hz, ?_⟩
    have hsum_eq : ∑ ℓ : Fin 2, deriv (φ ℓ) z =
        (1 : ℂ) + (2 : ℂ) * (ε : ℂ) *
          (-((1 / 2 : ℂ) * ((R : ℂ) - z) ^ ((-(1 / 2 : ℝ)) : ℂ)) - (a1 : ℂ)) := by
      rw [Fin.sum_univ_two, (hφ_deriv 0 z hz).deriv, (hφ_deriv 1 z hz).deriv]
      ring
    have hRz : (R : ℂ) - z = (t : ℂ) := by
      dsimp only [z, x]; push_cast; ring
    have hcpow_t : (t : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ) = (K : ℂ) := by
      have heq : (t : ℂ) ^ (((-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
        (Complex.ofReal_cpow ht_pos.le (-(1 / 2 : ℝ))).symm
      rw [show ((-(1 / 2 : ℝ)) : ℂ) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) by push_cast; rfl, heq]
      congr 1
      dsimp only [t]
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hK_pos.le]
      have hpow_neg1 : K ^ ((2 : ℕ) * -(1 / 2 : ℝ)) = K⁻¹ := by
        rw [show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      rw [hpow_neg1, inv_inv]
    rw [hsum_eq, hRz, hcpow_t]
    have hreal_val :
        (1 : ℂ) + (2 : ℂ) * (ε : ℂ) * (-((1 / 2 : ℂ) * (K : ℂ)) - (a1 : ℂ)) =
        (((1 - ε * K - 2 * ε * a1 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hreal_val, Complex.norm_real, Real.norm_eq_abs]
    have hεK : ε * K = max (|B| + 2) 1 := by dsimp only [ε, K]; ring
    have hm_ge : |B| + 2 ≤ max (|B| + 2) 1 := le_max_left _ _
    have hB_le : B ≤ |B| := le_abs_self B
    have ha1_gt : -(1 / 2 : ℝ) < a1 := by dsimp only [a1]; linarith
    have hneg : 1 - ε * K - 2 * ε * a1 < -B := by
      rw [hεK]; dsimp only [ε]; linarith
    have habs : -(1 - ε * K - 2 * ε * a1) ≤ |1 - ε * K - 2 * ε * a1| := neg_le_abs _
    linarith
  exact ⟨by norm_num, hdiff, hmaps, hreal_eq, hend, hreal_deriv, hunbdd⟩

/-- Counterexample to literal Lemma 2.5 (`ms.tex`, lines 520–535) when the function value at a
break point `s ∈ S` is not required to agree with one of the adjacent `C^1` piece extensions:
for `f(x) = -1` on `[-1, 1] \ {0}` and `f(0) = 1` (`d = 1`, `S = {0}`, `M = 2`, `h = 1`),
`f` has constant `C^1` extensions `-1` on `[-1, 0]` and `[0, 1]` with `‖f'‖ = 0` and `‖f‖ = 1`,
yet choosing `t_1 = t_2 = 0` (the shared boundary node of `[-1, 0]` and `[0, 1]`) gives
`|∫_{-1}^1 f(x) dx - (f(t_1) + f(t_2)) · 1| = 4 > 2 = 2 d ‖f‖ (b - a) / M`. -/
theorem lemma5_breakpoint_counterexample :
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else -1
    let g : ℝ → ℝ := fun _ ↦ -1
    (ContDiffOn ℝ 1 g (Set.Icc (-1 : ℝ) 0) ∧ ContDiffOn ℝ 1 g (Set.Icc (0 : ℝ) 1)) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1 \ {(0 : ℝ)}, f x = g x ∧ deriv f x = 0) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) ∧
    ((0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
    (2 : ℝ) < |(∫ x in (-1 : ℝ)..1, f x) - (f 0 * 1 + f 0 * 1)| := by
  intro f g
  have hae : f =ᵐ[volume] g := by
    have hcompl : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ MeasureTheory.ae volume :=
      MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0 : ℝ))
    filter_upwards [hcompl] with x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    simp [f, g, hx]
  have hint : ∫ x in (-1 : ℝ)..1, f x = -2 := by
    have hcongr : ∫ x in (-1 : ℝ)..1, f x = ∫ x in (-1 : ℝ)..1, g x := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with x hx _
      exact hx
    rw [hcongr]
    dsimp only [g]
    rw [intervalIntegral.integral_const]
    norm_num
  have hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ {(0 : ℝ)}, f x = g x ∧ deriv f x = 0 := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    refine ⟨by simp [f, g, hx0], ?_⟩
    have hev : f =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      simp [f, g, hy]
    rw [hev.deriv_eq]
    simp [g]
  refine ⟨⟨contDiffOn_const, contDiffOn_const⟩, hderiv, ?_, by norm_num, ?_⟩
  · intro x _
    dsimp only [f]
    split_ifs <;> norm_num
  · rw [hint]
    simp only [f, ite_true]
    norm_num

end Papers.arxiv_2404_08512
