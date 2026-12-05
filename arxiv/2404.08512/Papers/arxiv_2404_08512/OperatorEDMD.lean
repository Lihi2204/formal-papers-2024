module

/- Source paper attribution (adapted work):
   Adapted from Elliz Akindji et al. (https://arxiv.org/abs/2404.08512); copyright (c) 2024 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2404_08512/README.md.
-/

public import Papers.arxiv_2404_08512.CollocationError
public import Papers.arxiv_2404_08512.GramBounds
public import Papers.arxiv_2404_08512.TransferOperator
import Mathlib.Analysis.Normed.Algebra.Unitization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Operator-Theoretic Formulation of Monomial EDMD on $\ell^2(\mathbb{N}_0)$

This module formalizes Section 2.3 of Akindji, Slipantschuk, Bandtlow, and Just,
*Convergence properties of dynamic mode decomposition for analytic interval maps*: the
$\ell^2(\mathbb{N}_0)$ matrix representation $L$ of $\mathcal{L}$ on $H^2(D_\rho)$, the diagonal
scaling operators $V^{-1}, V_N, V_N^{-1}$, the factorizations linking $G$ and $L$, Galerkin
error of infinite-node EDMD, the uniform pseudoinverse bound for $(H_N^{(M)})^\dagger$, and the
finite-node versus infinite-node EDMD perturbation estimate.

## Main declarations

- `Papers.arxiv_2404_08512.transferOpEll2`, `Papers.arxiv_2404_08512.transferOpEll2N`,
  `Papers.arxiv_2404_08512.norm_transferOpEll2`,
  `Papers.arxiv_2404_08512.isCompactOperator_transferOpEll2`,
  `Papers.arxiv_2404_08512.transferOpEll2_entry`,
  `Papers.arxiv_2404_08512.projN_comp_hardyDiskRepr`,
  `Papers.arxiv_2404_08512.norm_one_sub_projN_comp_transferOpEll2_le`,
  `Papers.arxiv_2404_08512.norm_transferOpEll2_sub_transferOpEll2N_le`.
- **Diagonal scaling operators**: `Papers.arxiv_2404_08512.diagVInv`,
  `Papers.arxiv_2404_08512.diagVN`, `Papers.arxiv_2404_08512.diagVNInv`,
  `Papers.arxiv_2404_08512.norm_diagVInv_le_one`,
  `Papers.arxiv_2404_08512.norm_one_sub_projN_comp_diagVInv_comp_one_sub_projN_le`,
  `Papers.arxiv_2404_08512.norm_diagVN_le`, `Papers.arxiv_2404_08512.diagVNInv_eq_liftMatrix`,
  `Papers.arxiv_2404_08512.diagVN_comp_diagVNInv`,
  `Papers.arxiv_2404_08512.diagVNInv_comp_diagVN`,
  `Papers.arxiv_2404_08512.norm_diagVNInv_le_one`,
  `Papers.arxiv_2404_08512.norm_diagVN_mul_norm_diagVNInv_le`.
- **Infinite-node EDMD factorization and convergence**: `Papers.arxiv_2404_08512.edmdGOpN`,
  `Papers.arxiv_2404_08512.edmdGInf_eq_tsum`, `Papers.arxiv_2404_08512.edmdGOpN_eq`,
  `Papers.arxiv_2404_08512.exists_norm_edmdInf_sub_transferOpEll2N_le`,
  `Papers.arxiv_2404_08512.exists_norm_edmdInf_sub_transferOpEll2_le`,
  `Papers.arxiv_2404_08512.r_lt_optRadius`, `Papers.arxiv_2404_08512.optRadius_lt_R`,
  `Papers.arxiv_2404_08512.one_lt_optRadius`,
  `Papers.arxiv_2404_08512.exists_norm_edmdInf_sub_transferOpEll2_opt_le`.
- **Finite-node lifted operators, pseudoinverse stability, and perturbation**:
  `Papers.arxiv_2404_08512.edmdHOpFinite`, `Papers.arxiv_2404_08512.edmdGOpFinite`,
  `Papers.arxiv_2404_08512.edmdHOpFinitePseudoinv`,
  `Papers.arxiv_2404_08512.edmdHOpFinite_comp_pseudoinv`,
  `Papers.arxiv_2404_08512.edmdHOpFinitePseudoinv_comp`,
  `Papers.arxiv_2404_08512.exists_norm_edmdHOpFinitePseudoinv_le`,
  `Papers.arxiv_2404_08512.AnalyticFullBranchMap.isPiecewiseC1On`,
  `Papers.arxiv_2404_08512.norm_edmdGOpN_sub_edmdGOpFinite_le`,
  `Papers.arxiv_2404_08512.exists_norm_edmdFinite_sub_edmdInf_le`.

## Source correspondence

- `ms.tex`, Section `\label{sec:2.3}`:
  - `\eqref{eq:2.2.7}`: `transferOpEll2`, `norm_transferOpEll2`,
    `isCompactOperator_transferOpEll2`, `transferOpEll2_entry`.
  - `\eqref{eq:2.2.8}`, `\eqref{eq:2.2.9}`, `\eqref{eq:2.2.11}`: `diagVInv`, `diagVN`, `diagVNInv`.
  - `\label{lem:8}`: `edmdGInf_eq_tsum`, `edmdGOpN_eq`.
  - `\label{lem:10}`: `exists_norm_edmdInf_sub_transferOpEll2N_le`.
  - `\label{lem:11}`: `exists_norm_edmdInf_sub_transferOpEll2_le`,
    `exists_norm_edmdInf_sub_transferOpEll2_opt_le`.
  - `\label{lem:12}`: `exists_norm_edmdHOpFinitePseudoinv_le`.
  - `\label{lem:13}`: `exists_norm_edmdFinite_sub_edmdInf_le`.

## Formalization Notes

- In Proposition `\label{lem:11}` (`ms.tex`, line 818) and the proof of Proposition `\label{lem:13}`
  (`ms.tex`, line 929), the similarity transform `V_N H_N† G_N V_N⁻¹` is misprinted as
  `V_N H_N† G_N V_N` (omitting the inverse exponent on the rightmost `V_N`), whereas the proof of
  Proposition `\label{lem:11}` (`ms.tex`, line 829), the statement of Proposition `\label{lem:13}`
  (`ms.tex`, line 901), Theorem `\label{thrm:1}` (`ms.tex`, line 949), and Corollary
  `\label{coro:1}` (`ms.tex`, line 971) use the true similarity `V_N H_N† G_N V_N⁻¹`. Here we
  formalize the true similarity `V_N H_N† G_N V_N⁻¹`.
- In the proof of Proposition `\label{lem:13}` (`ms.tex`, lines 927–932), the bound on
  `‖V_N H_N† G_N V_N⁻¹‖` invokes the optimal-radius rate `(γ r / R)^{N/2}` for an arbitrary
  `ρ ∈ (r, R)`. The statement of Proposition `\label{lem:13}` holds unconditionally for all
  `ρ ∈ (r, R)`: when `ρ > √(r R / γ)`, inserting `V_N(ρ₀)⁻¹ V_N(ρ₀)` with `ρ₀ = √(r R / γ)` yields
  `‖V_N(ρ₀) V_N(ρ)⁻¹‖ ≤ 1` and gives the same uniform bound.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2404_08512

/-! ### 1. Matrix representation `transferOpEll2` of the transfer operator on `ℓ²(ℕ₀)` -/

section TransferOpEll2

/-- The matrix representation `L : ℓ²(ℕ₀) →L[ℂ] ℓ²(ℕ₀)` of `transferOpH2` in the standard
orthonormal monomial basis `(hardyDiskBasis ρ)` of `HardyDisk ρ`. -/
def transferOpEll2 (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R) :
    Ell2 →L[ℂ] Ell2 :=
  (hardyDiskRepr ρ).toContinuousLinearEquiv.conjContinuousAlgEquiv (transferOpH2 M hρr hρR)

/-- The finite-section truncation `L_N = P_N L P_N` of `transferOpEll2` on `Ell2`. -/
@[expose] def transferOpEll2N (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R)
    (N : ℕ) : Ell2 →L[ℂ] Ell2 :=
  (projN N).comp ((transferOpEll2 M hρr hρR).comp (projN N))

/-- `transferOpEll2` is the conjugation of `transferOpH2` by `hardyDiskRepr ρ`. -/
theorem transferOpEll2_eq_conj (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ)
    (hρR : ρ < M.R) :
    transferOpEll2 M hρr hρR =
      (hardyDiskRepr ρ).toContinuousLinearEquiv.conjContinuousAlgEquiv
        (transferOpH2 M hρr hρR) := by
  unfold transferOpEll2; rfl

/-- Unfolding formula for `transferOpEll2` as a composition with `hardyDiskRepr ρ`. -/
theorem transferOpEll2_def (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R) :
    transferOpEll2 M hρr hρR =
      ((hardyDiskRepr ρ : HardyDisk ρ →L[ℂ] Ell2)).comp
        ((transferOpH2 M hρr hρR).comp ((hardyDiskRepr ρ).symm : Ell2 →L[ℂ] HardyDisk ρ)) := by
  ext x
  rfl

/-- Pointwise evaluation of `transferOpEll2`. -/
@[simp]
theorem transferOpEll2_apply (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R)
    (x : Ell2) :
    transferOpEll2 M hρr hρR x =
      hardyDiskRepr ρ (transferOpH2 M hρr hρR ((hardyDiskRepr ρ).symm x)) := by
  unfold transferOpEll2
  rfl

/-- Conjugation by the isometric isomorphism `hardyDiskRepr ρ` preserves operator norms. -/
private lemma norm_conj_hardyDiskRepr (ρ : ℝ) (T : HardyDisk ρ →L[ℂ] HardyDisk ρ) :
    ‖(hardyDiskRepr ρ).toContinuousLinearEquiv.conjContinuousAlgEquiv T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    change ‖hardyDiskRepr ρ (T ((hardyDiskRepr ρ).symm x))‖ ≤ ‖T‖ * ‖x‖
    rw [LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map (hardyDiskRepr ρ).symm x]
    exact ContinuousLinearMap.le_opNorm T _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    have h1 := ContinuousLinearMap.le_opNorm
      ((hardyDiskRepr ρ).toContinuousLinearEquiv.conjContinuousAlgEquiv T) (hardyDiskRepr ρ f)
    change ‖hardyDiskRepr ρ (T ((hardyDiskRepr ρ).symm (hardyDiskRepr ρ f)))‖ ≤ _ at h1
    rwa [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map] at h1

/-- `transferOpEll2` has the same operator norm as `transferOpH2`. -/
theorem norm_transferOpEll2 (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R) :
    ‖transferOpEll2 M hρr hρR‖ = ‖transferOpH2 M hρr hρR‖ :=
  norm_conj_hardyDiskRepr ρ (transferOpH2 M hρr hρR)

/-- `transferOpEll2` is a compact operator on `Ell2`. -/
theorem isCompactOperator_transferOpEll2 (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) : IsCompactOperator (transferOpEll2 M hρr hρR) := by
  rw [transferOpEll2_def]
  exact ((isCompactOperator_transferOpH2 M hρr hρR).comp_clm
    ((hardyDiskRepr ρ).symm : Ell2 →L[ℂ] HardyDisk ρ)).clm_comp
    (hardyDiskRepr ρ : HardyDisk ρ →L[ℂ] Ell2)

/-- Matrix entries of `transferOpEll2` on standard basis vectors match the inner products
`⟪e_k, L e_ℓ⟫_ℂ`. -/
theorem transferOpEll2_entry (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R)
    (k ℓ : ℕ) :
    transferOpEll2 M hρr hρR (lp.single 2 ℓ (1 : ℂ)) k =
      inner ℂ (hardyDiskBasis ρ k) (transferOpH2 M hρr hρR (hardyDiskBasis ρ ℓ)) := by
  classical
  have hρpos : 0 < ρ := M.hr_pos.trans hρr
  have hsymm : (hardyDiskRepr ρ).symm (lp.single 2 ℓ (1 : ℂ)) = hardyDiskBasis ρ ℓ := by
    have h1 : hardyDiskRepr ρ (hardyDiskBasis ρ ℓ) = lp.single 2 ℓ (1 : ℂ) := by
      ext m
      by_cases hm : m = ℓ
      · subst hm
        rw [hardyDiskRepr_apply hρpos.ne', ← inner_hardyDiskBasis hρpos.ne',
          orthonormal_iff_ite.mp (hardyDiskBasis ρ).orthonormal m m, ite_eq_left rfl,
          lp.single_apply_self]
      · rw [hardyDiskRepr_apply hρpos.ne', ← inner_hardyDiskBasis hρpos.ne',
          orthonormal_iff_ite.mp (hardyDiskBasis ρ).orthonormal m ℓ, ite_eq_right hm,
          lp.single_apply, Pi.single_eq_of_ne hm]
    exact ((hardyDiskRepr ρ).symm_apply_eq).mpr h1.symm
  rw [transferOpEll2_apply, hsymm, hardyDiskRepr_apply hρpos.ne', inner_hardyDiskBasis hρpos.ne']

/-- The coordinate projection `projN N` intertwines `hardyDiskRepr ρ` with the Taylor projection
`taylorProj ρ N`. -/
theorem projN_comp_hardyDiskRepr (ρ : ℝ) (N : ℕ) :
    (projN N).comp (hardyDiskRepr ρ : HardyDisk ρ →L[ℂ] Ell2) =
      (hardyDiskRepr ρ : HardyDisk ρ →L[ℂ] Ell2).comp (taylorProj ρ N) := by
  ext f k
  change projN N (hardyDiskRepr ρ f) k = hardyDiskRepr ρ (taylorProj ρ N f) k
  rw [projN_apply, hardyDiskRepr_taylorProj]

/-- Conjugation of `taylorProj ρ N` by `hardyDiskRepr ρ` equals `projN N`. -/
theorem conj_taylorProj_eq_projN (ρ : ℝ) (N : ℕ) :
    (hardyDiskRepr ρ).toContinuousLinearEquiv.conjContinuousAlgEquiv (taylorProj ρ N) =
      projN N := by
  ext x k
  change hardyDiskRepr ρ (taylorProj ρ N ((hardyDiskRepr ρ).symm x)) k = projN N x k
  rw [hardyDiskRepr_taylorProj, LinearIsometryEquiv.apply_symm_apply, projN_apply]

/-- Left truncation norm identity for `transferOpEll2`. -/
theorem norm_one_sub_projN_comp_transferOpEll2 (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) (N : ℕ) :
    ‖((1 : Ell2 →L[ℂ] Ell2) - projN N).comp (transferOpEll2 M hρr hρR)‖ =
      ‖transferOpH2 M hρr hρR - (taylorProj ρ N).comp (transferOpH2 M hρr hρR)‖ := by
  let e := (hardyDiskRepr ρ).toContinuousLinearEquiv.conjContinuousAlgEquiv
  have heq : ((1 : Ell2 →L[ℂ] Ell2) - projN N).comp (transferOpEll2 M hρr hρR) =
      e (transferOpH2 M hρr hρR - (taylorProj ρ N).comp (transferOpH2 M hρr hρR)) := by
    change ((1 : Ell2 →L[ℂ] Ell2) - projN N) * transferOpEll2 M hρr hρR =
      e (transferOpH2 M hρr hρR - (taylorProj ρ N) * (transferOpH2 M hρr hρR))
    rw [map_sub, map_mul, conj_taylorProj_eq_projN, sub_mul, one_mul]
    rfl
  rw [heq]
  exact norm_conj_hardyDiskRepr ρ _

/-- Left truncation decay bound `‖(1 - P_N) L‖ ≤ C * (ρ / R) ^ N`. -/
theorem norm_one_sub_projN_comp_transferOpEll2_le (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) (N : ℕ) :
    ‖((1 : Ell2 →L[ℂ] Ell2) - projN N).comp (transferOpEll2 M hρr hρR)‖ ≤
      (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup * (ρ / M.R) ^ N := by
  rw [norm_one_sub_projN_comp_transferOpEll2]
  exact norm_transferOpH2_sub_proj_comp_le M hρr hρR N

/-- Two-sided truncation norm identity for `transferOpEll2`. -/
theorem norm_transferOpEll2_sub_transferOpEll2N (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) (N : ℕ) :
    ‖transferOpEll2 M hρr hρR - transferOpEll2N M hρr hρR N‖ =
      ‖transferOpH2 M hρr hρR -
        ((taylorProj ρ N).comp (transferOpH2 M hρr hρR)).comp (taylorProj ρ N)‖ := by
  let e := (hardyDiskRepr ρ).toContinuousLinearEquiv.conjContinuousAlgEquiv
  have heq : transferOpEll2 M hρr hρR - transferOpEll2N M hρr hρR N =
      e (transferOpH2 M hρr hρR -
        ((taylorProj ρ N) * (transferOpH2 M hρr hρR)) * (taylorProj ρ N)) := by
    rw [map_sub, map_mul, map_mul, conj_taylorProj_eq_projN]; rfl
  rw [heq]
  exact norm_conj_hardyDiskRepr ρ _

/-- Two-sided Galerkin truncation bound `‖L - L_N‖ ≤ C * ((ρ / R) ^ N + (r / ρ) ^ N)`. -/
theorem norm_transferOpEll2_sub_transferOpEll2N_le (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) (N : ℕ) :
    ‖transferOpEll2 M hρr hρR - transferOpEll2N M hρr hρR N‖ ≤
      (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup * ((ρ / M.R) ^ N + (M.r / ρ) ^ N) := by
  rw [norm_transferOpEll2_sub_transferOpEll2N]
  exact norm_transferOpH2_sub_proj_comp_proj_le M hρr hρR N

end TransferOpEll2

/-! ### 2. Diagonal scaling operators `diagVInv`, `diagVN`, `diagVNInv` -/

section DiagonalScaling

private lemma lp_norm_sq_eq_tsum (x : Ell2) : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
private lemma lp_summable_norm_sq (x : Ell2) : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
private lemma memℓp_two_of_summable {f : ℕ → ℂ} (hf : Summable (fun n : ℕ ↦ ‖f n‖ ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]; simpa using hf

/-- The underlying sequence of `diagVInv`. -/
private def diagVInvSeq (ρ : ℝ) (hρ : 1 < ρ) (x : Ell2) : Ell2 :=
  ⟨fun n ↦ (((ρ : ℂ) ^ n)⁻¹) * x n,
    memℓp_two_of_summable (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      have hρ0 : 0 < ρ := by linarith
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
        mul_pow]
      have hinv : (ρ ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ.le)
      have hsq : ((ρ ^ n)⁻¹) ^ 2 ≤ 1 := by
        nlinarith [inv_nonneg.mpr (pow_nonneg hρ0.le n)]
      nlinarith [sq_nonneg ‖x n‖]) (lp_summable_norm_sq x))⟩

/-- The bounded diagonal scaling operator `V⁻¹ : (x_n) ↦ (ρ⁻ⁿ x_n)` on `Ell2` for `1 < ρ`. -/
def diagVInv (ρ : ℝ) (hρ : 1 < ρ) : Ell2 →L[ℂ] Ell2 :=
  LinearMap.mkContinuous
    { toFun := diagVInvSeq ρ hρ
      map_add' := fun x y ↦ by
        ext n
        change (((ρ : ℂ) ^ n)⁻¹) * (x n + y n) =
          (((ρ : ℂ) ^ n)⁻¹) * x n + (((ρ : ℂ) ^ n)⁻¹) * y n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change (((ρ : ℂ) ^ n)⁻¹) * (c * x n) = c * ((((ρ : ℂ) ^ n)⁻¹) * x n)
        ring }
    1
    fun x ↦ by
      have hρ0 : 0 < ρ := by linarith
      rw [one_mul]
      have hsq : ‖diagVInvSeq ρ hρ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp_summable_norm_sq _) (lp_summable_norm_sq x)
        change ‖(((ρ : ℂ) ^ n)⁻¹) * x n‖ ^ 2 ≤ ‖x n‖ ^ 2
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hρ0, mul_pow]
        have hinv : (ρ ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ.le)
        have hinv2 : ((ρ ^ n)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (pow_nonneg hρ0.le n)]
        nlinarith [sq_nonneg ‖x n‖]
      change ‖diagVInvSeq ρ hρ x‖ ≤ ‖x‖
      nlinarith [norm_nonneg x, norm_nonneg (diagVInvSeq ρ hρ x)]

@[simp]
theorem diagVInv_apply (ρ : ℝ) (hρ : 1 < ρ) (x : Ell2) (n : ℕ) :
    diagVInv ρ hρ x n = (((ρ : ℂ) ^ n)⁻¹) * x n := by
  change (diagVInvSeq ρ hρ x) n = _
  rfl

/-- `diagVInv ρ hρ` has operator norm at most `1`. -/
theorem norm_diagVInv_le_one (ρ : ℝ) (hρ : 1 < ρ) : ‖diagVInv ρ hρ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Tail operator norm bound `‖(1 - P_N) V⁻¹ (1 - P_N)‖ ≤ (ρ ^ N)⁻¹`. -/
theorem norm_one_sub_projN_comp_diagVInv_comp_one_sub_projN_le (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) :
    ‖((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
        ((diagVInv ρ hρ).comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))‖ ≤ (ρ ^ N)⁻¹ := by
  have hρ0 : 0 < ρ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set y : Ell2 := (((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
    ((diagVInv ρ hρ).comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))) x
  have hsq : ‖y‖ ^ 2 ≤ ((ρ ^ N)⁻¹ * ‖x‖) ^ 2 := by
    rw [lp_norm_sq_eq_tsum, mul_pow, lp_norm_sq_eq_tsum, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp_summable_norm_sq y)
      ((lp_summable_norm_sq x).mul_left _)
    have hyn : y n = if n < N then 0 else (((ρ : ℂ) ^ n)⁻¹) * x n := by
      change (diagVInv ρ hρ (x - projN N x)) n -
        projN N (diagVInv ρ hρ (x - projN N x)) n = _
      rw [projN_apply]
      by_cases hn : n < N <;> simp [hn, diagVInv_apply]
    rw [hyn]
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte, norm_zero, sq, mul_zero]; positivity
    · simp only [hn, ↓reduceIte]
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
        mul_pow]
      have hpow : ρ ^ N ≤ ρ ^ n := pow_le_pow_right₀ hρ.le (not_lt.mp hn)
      have hinv : (ρ ^ n)⁻¹ ≤ (ρ ^ N)⁻¹ := inv_anti₀ (pow_pos hρ0 N) hpow
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv 2) (sq_nonneg _)
  nlinarith [norm_nonneg y, mul_nonneg (inv_nonneg.mpr (pow_nonneg hρ0.le N)) (norm_nonneg x)]

/-- The finite-section diagonal scaling operator `V_N = P_N V P_N` on `Ell2`. -/
@[expose] def diagVN (ρ : ℝ) (N : ℕ) : Ell2 →L[ℂ] Ell2 :=
  liftMatrix N (Matrix.diagonal fun k : Fin N ↦ (ρ : ℂ) ^ (k : ℕ))

/-- The finite-section inverse diagonal scaling operator `V_N⁻¹ = P_N V⁻¹ P_N` on `Ell2`. -/
def diagVNInv (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) : Ell2 →L[ℂ] Ell2 :=
  (projN N).comp ((diagVInv ρ hρ).comp (projN N))

/-- Definitional unfolding lemma for `diagVN`. -/
theorem diagVN_def (ρ : ℝ) (N : ℕ) :
    diagVN ρ N = liftMatrix N (Matrix.diagonal fun k : Fin N ↦ (ρ : ℂ) ^ (k : ℕ)) := rfl

/-- Evaluates `gammaConst` without cross-file unfolding. -/
theorem gammaConst_eq : gammaConst = (1 + Real.sqrt 2) ^ 2 := rfl

private lemma two_le_gammaConst : (2 : ℝ) ≤ gammaConst := by
  rw [gammaConst_eq]; nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma one_lt_gammaConst : 1 < gammaConst := by linarith [two_le_gammaConst]

private lemma gammaConst_pos : 0 < gammaConst := by linarith [two_le_gammaConst]

private lemma projN_eq_sum_single (N : ℕ) (x : Ell2) :
    projN N x = ∑ k ∈ Finset.range N, (x k) • lp.single 2 k (1 : ℂ) := by
  ext m; rw [projN_apply, lp.coeFn_sum, Finset.sum_apply]
  by_cases hm : m < N
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp [lp.single_apply]
    · intro ℓ _ hℓm; simp [lp.single_apply, hℓm.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
  · rw [ite_eq_right hm]
    refine (Finset.sum_eq_zero fun ℓ hℓ ↦ ?_).symm
    simp [lp.single_apply, show m ≠ ℓ from fun h ↦ hm (h ▸ Finset.mem_range.mp hℓ)]

/-- Coordinate action of `diagVN`. -/
@[simp]
theorem diagVN_apply (ρ : ℝ) (N : ℕ) (x : Ell2) (n : ℕ) :
    diagVN ρ N x n = if n < N then (ρ : ℂ) ^ n * x n else 0 := by
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun k : Fin N ↦ (ρ : ℂ) ^ (k : ℕ)
  have hcomp : diagVN ρ N x = liftMatrix N A (projN N x) := by
    change liftMatrix N A x = (liftMatrix N A).comp (projN N) x
    rw [liftMatrix_comp_projN N A]
  rw [hcomp, projN_eq_sum_single, map_sum, lp.coeFn_sum, Finset.sum_apply]
  by_cases hn : n < N
  · rw [ite_eq_left hn, Finset.sum_eq_single n _ fun hmem ↦ absurd (Finset.mem_range.mpr hn) hmem]
    · rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, liftMatrix_apply_single,
        dite_eq_left hn, dite_eq_left hn]
      simp [A, mul_comm]
    · intro k hk hkn
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, liftMatrix_apply_single,
        dite_eq_left hn, dite_eq_left (Finset.mem_range.mp hk)]
      have hne : (⟨n, hn⟩ : Fin N) ≠ ⟨k, Finset.mem_range.mp hk⟩ :=
        fun h ↦ hkn (congrArg Fin.val h).symm
      simp [A, Matrix.diagonal_apply_ne _ hne]
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, liftMatrix_apply_single,
      dite_eq_right hn, mul_zero]

/-- Coordinate action of `diagVNInv`. -/
@[simp]
theorem diagVNInv_apply (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) (x : Ell2) (n : ℕ) :
    diagVNInv ρ hρ N x n = if n < N then (((ρ : ℂ) ^ n)⁻¹) * x n else 0 := by
  change projN N (diagVInv ρ hρ (projN N x)) n = _
  rw [projN_apply, diagVInv_apply, projN_apply]
  split_ifs <;> rfl

/-- `diagVNInv ρ hρ N` is the matrix lift of the diagonal matrix `diag(ρ⁻ᵏ)`. -/
theorem diagVNInv_eq_liftMatrix (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) :
    diagVNInv ρ hρ N =
      liftMatrix N (Matrix.diagonal fun k : Fin N ↦ (((ρ : ℂ) ^ (k : ℕ))⁻¹)) := by
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun k : Fin N ↦ (((ρ : ℂ) ^ (k : ℕ))⁻¹)
  have hsingle : ∀ ℓ n : ℕ,
      diagVNInv ρ hρ N (lp.single 2 ℓ (1 : ℂ)) n = liftMatrix N A (lp.single 2 ℓ (1 : ℂ)) n := by
    intro ℓ n
    rw [diagVNInv_apply, liftMatrix_apply_single]
    by_cases hn : n < N
    · rw [ite_eq_left hn, dite_eq_left hn]
      by_cases hℓ : ℓ < N
      · rw [dite_eq_left hℓ]
        by_cases hnl : n = ℓ
        · subst hnl; simp [A, lp.single_apply]
        · simp [A, lp.single_apply, hnl]
      · rw [dite_eq_right hℓ]
        simp [lp.single_apply, show n ≠ ℓ from fun h ↦ hℓ (h ▸ hn)]
    · rw [ite_eq_right hn, dite_eq_right hn]
  have hcomp1 : (diagVNInv ρ hρ N).comp (projN N) = diagVNInv ρ hρ N := by
    rw [diagVNInv, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, projN_comp_projN]
  have hcomp2 : (liftMatrix N A).comp (projN N) = liftMatrix N A := liftMatrix_comp_projN N A
  rw [← hcomp1, ← hcomp2]
  ext x n
  simp only [ContinuousLinearMap.comp_apply, projN_eq_sum_single, map_sum, map_smul,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hsingle ℓ n]

/-- `V_N ∘ V_N⁻¹ = P_N`. -/
theorem diagVN_comp_diagVNInv (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) :
    (diagVN ρ N).comp (diagVNInv ρ hρ N) = projN N := by
  have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  ext x n
  simp only [ContinuousLinearMap.comp_apply, diagVN_apply, diagVNInv_apply, projN_apply]
  split_ifs with h
  · rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hρne), one_mul]
  · rfl

/-- `V_N⁻¹ ∘ V_N = P_N`. -/
theorem diagVNInv_comp_diagVN (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) :
    (diagVNInv ρ hρ N).comp (diagVN ρ N) = projN N := by
  have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  ext x n
  simp only [ContinuousLinearMap.comp_apply, diagVN_apply, diagVNInv_apply, projN_apply]
  split_ifs with h
  · rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hρne), one_mul]
  · rfl

/-- `P_N ∘ V⁻¹ = V_N⁻¹`. -/
theorem projN_comp_diagVInv (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) :
    (projN N).comp (diagVInv ρ hρ) = diagVNInv ρ hρ N := by
  ext x n; simp only [ContinuousLinearMap.comp_apply, projN_apply, diagVInv_apply, diagVNInv_apply]

/-- `V⁻¹ ∘ P_N = V_N⁻¹`. -/
theorem diagVInv_comp_projN (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) :
    (diagVInv ρ hρ).comp (projN N) = diagVNInv ρ hρ N := by
  ext x n
  simp only [ContinuousLinearMap.comp_apply, projN_apply, diagVInv_apply, diagVNInv_apply]
  split_ifs <;> simp

/-- `diagVN ρ N` commutes with `projN N` on the left. -/
theorem projN_comp_diagVN (ρ : ℝ) (N : ℕ) : (projN N).comp (diagVN ρ N) = diagVN ρ N :=
  projN_comp_liftMatrix N _

/-- `diagVN ρ N` commutes with `projN N` on the right. -/
theorem diagVN_comp_projN (ρ : ℝ) (N : ℕ) : (diagVN ρ N).comp (projN N) = diagVN ρ N :=
  liftMatrix_comp_projN N _

/-- Operator norm bound `‖V_N‖ ≤ ρ ^ (N - 1)` for `1 < ρ`. -/
theorem norm_diagVN_le (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) : ‖diagVN ρ N‖ ≤ ρ ^ (N - 1) := by
  have hρ0 : 0 < ρ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq : ‖diagVN ρ N x‖ ^ 2 ≤ (ρ ^ (N - 1) * ‖x‖) ^ 2 := by
    rw [lp_norm_sq_eq_tsum, mul_pow, lp_norm_sq_eq_tsum, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp_summable_norm_sq _)
      ((lp_summable_norm_sq x).mul_left _)
    rw [diagVN_apply]
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0, mul_pow]
      have hpow : ρ ^ n ≤ ρ ^ (N - 1) := pow_le_pow_right₀ hρ.le (Nat.le_sub_one_of_lt hn)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow 2) (sq_nonneg _)
    · simp only [hn, ↓reduceIte, norm_zero, sq, mul_zero]; positivity
  nlinarith [norm_nonneg (diagVN ρ N x), mul_nonneg (pow_nonneg hρ0.le (N - 1)) (norm_nonneg x)]

/-- Operator norm bound `‖V_N⁻¹‖ ≤ 1` for `1 < ρ`. -/
theorem norm_diagVNInv_le_one (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) : ‖diagVNInv ρ hρ N‖ ≤ 1 := by
  rw [diagVNInv]
  calc
    ‖(projN N).comp ((diagVInv ρ hρ).comp (projN N))‖
      ≤ ‖projN N‖ * (‖diagVInv ρ hρ‖ * ‖projN N‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * 1) := by
        gcongr; exacts [norm_projN_le_one N, norm_diagVInv_le_one ρ hρ, norm_projN_le_one N]
    _ = 1 := by ring

/-- Condition-number product bound `‖V_N‖ * ‖V_N⁻¹‖ ≤ ρ ^ (N - 1)`. -/
theorem norm_diagVN_mul_norm_diagVNInv_le (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) :
    ‖diagVN ρ N‖ * ‖diagVNInv ρ hρ N‖ ≤ ρ ^ (N - 1) :=
  (mul_le_mul (norm_diagVN_le ρ hρ N) (norm_diagVNInv_le_one ρ hρ N)
    (norm_nonneg _) (by linarith [pow_pos (by linarith : 0 < ρ) (N - 1)])).trans_eq (mul_one _)

/-- Norm bound `‖V_N(ρ₀) ∘ V_N(ρ)⁻¹‖ ≤ 1` whenever `1 < ρ₀ ≤ ρ`. -/
theorem norm_diagVN_comp_diagVNInv_le_one {ρ₀ ρ : ℝ} (hρ₀ : 1 < ρ₀) (hρ : 1 < ρ)
    (hle : ρ₀ ≤ ρ) (N : ℕ) :
    ‖(diagVN ρ₀ N).comp (diagVNInv ρ hρ N)‖ ≤ 1 := by
  have hρ₀0 : 0 < ρ₀ := by linarith
  have hρ0 : 0 < ρ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖((diagVN ρ₀ N).comp (diagVNInv ρ hρ N)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp_summable_norm_sq _) (lp_summable_norm_sq x)
    change ‖diagVN ρ₀ N (diagVNInv ρ hρ N x) n‖ ^ 2 ≤ ‖x n‖ ^ 2
    rw [diagVN_apply, diagVNInv_apply]
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte]
      rw [← mul_assoc, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ₀0, abs_of_pos hρ0,
        mul_pow]
      have hratio : ρ₀ ^ n * (ρ ^ n)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (pow_pos hρ0 n)]
        exact pow_le_pow_left₀ hρ₀0.le hle n
      have hsq1 : (ρ₀ ^ n * (ρ ^ n)⁻¹) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (pow_nonneg hρ₀0.le n) (inv_nonneg.mpr (pow_nonneg hρ0.le n))]
      nlinarith [sq_nonneg ‖x n‖]
    · simp only [hn, ↓reduceIte, norm_zero, sq, mul_zero]; positivity
  nlinarith [norm_nonneg (((diagVN ρ₀ N).comp (diagVNInv ρ hρ N)) x), norm_nonneg x]

end DiagonalScaling

/-! ### 3. Lemma 2.8, Lemma 2.10, and Proposition 2.11: Infinite-node EDMD convergence -/

section InfiniteNodeEDMD

/-- The lifted `N × N` infinite-node EDMD cross-correlation operator `G_N = P_N G P_N` on `Ell2`. -/
def edmdGOpN (M : AnalyticFullBranchMap) (N : ℕ) : Ell2 →L[ℂ] Ell2 :=
  liftMatrix N (edmdGMat M.T N)

/-- Entrywise identity linking `gramMat N` from `GramBounds` and `edmdHMat N` from
`CollocationError`. -/
theorem gramMat_eq_edmdHMat (N : ℕ) : gramMat N = edmdHMat N := by
  ext k ℓ
  rw [gramMat_eq_integral, edmdHMat_apply, edmdHInf_def]

/-- Matrix entries of `gramOp` coincide with `edmdHInf`. -/
theorem gramOp_apply_single_eq_edmdHInf (k n : ℕ) :
    gramOp (lp.single 2 n (1 : ℂ)) k = edmdHInf k n := by
  rw [gramOp_apply_single, edmdHInf_eq]

/-- Entrywise cross-correlation factorization: `G_{kℓ} = ∑' n, H_{kn} ρ⁻ⁿ L_{nℓ} ρ^ℓ`. -/
theorem edmdGInf_eq_tsum (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R)
    (k ℓ : ℕ) :
    edmdGInf M.T k ℓ =
      ∑' n : ℕ, edmdHInf k n * (((ρ : ℂ) ^ n)⁻¹) *
        transferOpEll2 M hρr hρR (lp.single 2 ℓ (1 : ℂ)) n * (ρ : ℂ) ^ ℓ := by
  have hρ1 : 1 < ρ := M.hr_gt_one.trans hρr
  have hρ0 : 0 < ρ := by linarith
  have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  let f : HardyDisk ρ := transferOpH2 M hρr hρR (hardyDiskBasis ρ ℓ)
  have hcoeff (n : ℕ) :
      taylorCoeff ρ f n =
        transferOpEll2 M hρr hρR (lp.single 2 ℓ (1 : ℂ)) n * (((ρ : ℂ) ^ n)⁻¹) := by
    have h1 := hardyDiskRepr_apply hρ0.ne' f n
    have h2 : hardyDiskRepr ρ f n = transferOpEll2 M hρr hρR (lp.single 2 ℓ (1 : ℂ)) n := by
      rw [transferOpEll2_entry M hρr hρR n ℓ, hardyDiskRepr_apply hρ0.ne',
        inner_hardyDiskBasis hρ0.ne']
    rw [h2] at h1
    rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hρne), mul_one]
  have hnorm_entry (n : ℕ) :
      ‖transferOpEll2 M hρr hρR (lp.single 2 ℓ (1 : ℂ)) n‖ ≤ ‖f‖ := by
    have h2 : hardyDiskRepr ρ f n = transferOpEll2 M hρr hρR (lp.single 2 ℓ (1 : ℂ)) n := by
      rw [transferOpEll2_entry M hρr hρR n ℓ, hardyDiskRepr_apply hρ0.ne',
        inner_hardyDiskBasis hρ0.ne']
    rw [← h2]
    exact (lp.norm_apply_le_norm (by norm_num) (hardyDiskRepr ρ f) n).trans_eq
      (LinearIsometryEquiv.norm_map _ f)
  have hG_duality :
      edmdGInf M.T k ℓ =
        ((1 / 2 : ℂ) * (ρ : ℂ) ^ ℓ) * ∫ x in (-1 : ℝ)..1, (x : ℂ) ^ k * f (x : ℂ) := by
    rw [edmdGInf_def]; push_cast; rw [← intervalIntegral.integral_ofReal]
    have hgi (j : Fin M.d) : IntegrableOn (fun x : ℝ ↦
        (x : ℂ) ^ k * ((M.σ j : ℂ) * deriv (M.φ j) (x : ℂ) *
          (M.φReal j x : ℂ) ^ ℓ)) (Set.Ioo (-1) 1) := by
      have hcont : ContinuousOn (fun x : ℝ ↦
          (x : ℂ) ^ k * ((M.σ j : ℂ) * deriv (M.φ j) (x : ℂ) *
            (M.φReal j x : ℂ) ^ ℓ)) (Set.Icc (-1) 1) := by
        have h1 : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ k) (Set.Icc (-1) 1) := by fun_prop
        have h2 : ContinuousOn (fun x : ℝ ↦ (M.σ j : ℂ) * deriv (M.φ j) (x : ℂ))
            (Set.Icc (-1) 1) :=
          ((M.φ_deriv_diff j).continuousOn.comp Complex.continuous_ofReal.continuousOn
            fun _ hx ↦ M.ofReal_mem_ball_R hx).const_mul _
        have h3 : ContinuousOn (fun x : ℝ ↦ (M.φReal j x : ℂ) ^ ℓ) (Set.Icc (-1) 1) :=
          (Complex.continuous_ofReal.comp_continuousOn (M.φReal_continuousOn j)).pow ℓ
        exact h1.mul (h2.mul h3)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hdual := integral_comp_mul_eq_integral_mul_transferOp M
      (fun x : ℝ ↦ (x : ℂ) ^ k) (fun x : ℝ ↦ (x : ℂ) ^ ℓ) hgi
    have hlhs : ∫ x in (-1 : ℝ)..1, (((M.T x) ^ k * x ^ ℓ : ℝ) : ℂ) =
        ∫ x in (-1 : ℝ)..1, (M.T x : ℂ) ^ k * (x : ℂ) ^ ℓ :=
      intervalIntegral.integral_congr fun _ _ ↦ by push_cast; rfl
    rw [hlhs, hdual]
    have hcongr : ∫ x in (-1 : ℝ)..1, (x : ℂ) ^ k *
        (∑ j : Fin M.d, (M.σ j : ℂ) * deriv (M.φ j) (x : ℂ) * (M.φReal j x : ℂ) ^ ℓ) =
        (ρ : ℂ) ^ ℓ * ∫ x in (-1 : ℝ)..1, (x : ℂ) ^ k * f (x : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        linarith [abs_le.mpr hx]
      have hf_x : f (x : ℂ) =
          ∑ j : Fin M.d, (M.σ j : ℂ) * deriv (M.φ j) (x : ℂ) *
            ((M.φReal j x : ℂ) / (ρ : ℂ)) ^ ℓ := by
        dsimp only [f]
        rw [transferOpH2_apply M hρr hρR (hardyDiskBasis ρ ℓ) hx_ball]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hφ_ball : M.φ j (x : ℂ) ∈ Metric.ball (0 : ℂ) ρ :=
          Metric.ball_subset_ball hρr.le (M.φ_mapsTo_ball j (M.ofReal_mem_ball_R hx))
        rw [hardyDiskBasis_apply ℓ hφ_ball, M.φReal_eq j x hx]
      rw [hf_x]
      have hpull : (ρ : ℂ) ^ ℓ * ((x : ℂ) ^ k *
          ∑ j : Fin M.d, (M.σ j : ℂ) * deriv (M.φ j) (x : ℂ) *
            ((M.φReal j x : ℂ) / (ρ : ℂ)) ^ ℓ) =
          (x : ℂ) ^ k * ∑ j : Fin M.d, (M.σ j : ℂ) * deriv (M.φ j) (x : ℂ) *
            (M.φReal j x : ℂ) ^ ℓ := by
        rw [mul_left_comm ((ρ : ℂ) ^ ℓ) ((x : ℂ) ^ k), Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_pow, show (ρ : ℂ) ^ ℓ * ((M.σ j : ℂ) * deriv (M.φ j) (x : ℂ) *
            ((M.φReal j x : ℂ) ^ ℓ / (ρ : ℂ) ^ ℓ)) = (M.σ j : ℂ) * deriv (M.φ j) (x : ℂ) *
              ((ρ : ℂ) ^ ℓ * ((M.φReal j x : ℂ) ^ ℓ / (ρ : ℂ) ^ ℓ)) by ring,
          mul_div_cancel₀ _ (pow_ne_zero ℓ hρne)]
      exact hpull.symm
    rw [hcongr]; ring
  rw [hG_duality]
  let F : ℕ → ℝ → ℂ := fun n x ↦ taylorCoeff ρ f n * (x : ℂ) ^ (k + n)
  have hF_sum_pt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (x : ℂ) ^ k * f (x : ℂ) = ∑' n : ℕ, F n x := fun x hx ↦ by
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_le.mpr hx]
    refine ((hasSum_taylorCoeff_mul_pow hρ0 f hx_ball).mul_left
      ((x : ℂ) ^ k)).tsum_eq.symm.trans ?_
    congr 1; ext n; dsimp only [F]; rw [pow_add]; ring
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := fun n ↦
    ((continuous_const.mul
      (Complex.continuous_ofReal.pow (k + n))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ x in Set.Ioc (-1 : ℝ) 1, ‖F n x‖ := by
    have hgeom : Summable fun n : ℕ ↦ (2 * ‖f‖) * (ρ⁻¹) ^ n :=
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ1)).mul_left _
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hgeom
    have hpt : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, ‖F n x‖ ≤ ‖f‖ * (ρ⁻¹) ^ n := fun x hx ↦ by
      have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
      dsimp only [F]
      rw [hcoeff n, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ0]
      have hxpow : |x| ^ (k + n) ≤ 1 := (pow_le_pow_left₀ (abs_nonneg x) hx1 _).trans_eq (one_pow _)
      calc ‖transferOpEll2 M hρr hρR (lp.single 2 ℓ (1 : ℂ)) n‖ * (ρ ^ n)⁻¹ * |x| ^ (k + n)
          ≤ ‖f‖ * (ρ ^ n)⁻¹ * 1 := mul_le_mul
              (mul_le_mul_of_nonneg_right (hnorm_entry n) (by positivity)) hxpow (by positivity)
              (by positivity)
        _ = ‖f‖ * (ρ⁻¹) ^ n := by rw [inv_pow, mul_one]
    calc ∫ x in Set.Ioc (-1 : ℝ) 1, ‖F n x‖
        ≤ ∫ _ in Set.Ioc (-1 : ℝ) 1, ‖f‖ * (ρ⁻¹) ^ n :=
          setIntegral_mono_on (hF_int n).norm (integrableOn_const (by simp)) measurableSet_Ioc hpt
      _ = (2 * ‖f‖) * (ρ⁻¹) ^ n := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; ring
  have hint_eq :
      ∫ x in (-1 : ℝ)..1, (x : ℂ) ^ k * f (x : ℂ) = ∑' n : ℕ, ∫ x in (-1 : ℝ)..1, F n x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcongr : ∫ x in Set.Ioc (-1 : ℝ) 1, (x : ℂ) ^ k * f (x : ℂ) =
        ∫ x in Set.Ioc (-1 : ℝ) 1, ∑' n : ℕ, F n x :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ hF_sum_pt x (Set.Ioc_subset_Icc_self hx)
    rw [hcongr, ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
    exact tsum_congr fun n ↦ (intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)).symm
  rw [hint_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hterm : ∫ x in (-1 : ℝ)..1, F n x =
      taylorCoeff ρ f n * (((∫ x in (-1 : ℝ)..1, x ^ k * x ^ n : ℝ) : ℂ)) := by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_; push_cast; rw [pow_add]
  rw [hterm, hcoeff n, edmdHInf_def]; push_cast; ring

/-- Finite-section cross-correlation operator factorization:
`G_N = H_N V_N⁻¹ L_N V_N + P_N H (1 - P_N) V⁻¹ (1 - P_N) L P_N V_N`. -/
theorem edmdGOpN_eq (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R)
    (N : ℕ) :
    let hρ1 : 1 < ρ := M.hr_gt_one.trans hρr
    edmdGOpN M N =
      (gramOpN N).comp ((diagVNInv ρ hρ1 N).comp
        ((transferOpEll2N M hρr hρR N).comp (diagVN ρ N))) +
      (projN N).comp (gramOp.comp (((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
        ((diagVInv ρ hρ1).comp (((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
          ((transferOpEll2 M hρr hρR).comp ((projN N).comp (diagVN ρ N))))))) := by
  intro hρ1
  have hρ0 : 0 < ρ := by linarith
  let LHS := edmdGOpN M N
  let RHS := (gramOpN N).comp ((diagVNInv ρ hρ1 N).comp
      ((transferOpEll2N M hρr hρR N).comp (diagVN ρ N))) +
    (projN N).comp (gramOp.comp (((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
      ((diagVInv ρ hρ1).comp (((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
        ((transferOpEll2 M hρr hρR).comp ((projN N).comp (diagVN ρ N)))))))
  have hsingle : ∀ ℓ k : ℕ, LHS (lp.single 2 ℓ (1 : ℂ)) k = RHS (lp.single 2 ℓ (1 : ℂ)) k := by
    intro ℓ k
    let eℓ : Ell2 := lp.single 2 ℓ (1 : ℂ)
    have hVe : diagVN ρ N eℓ = if ℓ < N then ((ρ : ℂ) ^ ℓ) • eℓ else 0 := by
      ext m; rw [diagVN_apply]
      by_cases hm : m = ℓ
      · subst hm; by_cases hℓ : m < N <;> simp [hℓ, eℓ, lp.single_apply]
      · by_cases hℓ : ℓ < N <;> simp [hℓ, eℓ, lp.single_apply, hm]
    change edmdGOpN M N eℓ k =
      ((gramOpN N).comp ((diagVNInv ρ hρ1 N).comp
          ((transferOpEll2N M hρr hρR N).comp (diagVN ρ N))) eℓ) k +
        ((projN N).comp (gramOp.comp (((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
          ((diagVInv ρ hρ1).comp (((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
            ((transferOpEll2 M hρr hρR).comp ((projN N).comp (diagVN ρ N))))))) eℓ) k
    by_cases hℓ : ℓ < N
    · by_cases hk : k < N
      · rw [edmdGOpN, liftMatrix_apply_single, dite_eq_left hk, dite_eq_left hℓ, edmdGMat_apply,
          edmdGInf_eq_tsum M hρr hρR k ℓ]
        simp only [ContinuousLinearMap.comp_apply, hVe, ite_eq_left hℓ, map_smul, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul]
        have hP_e : projN N eℓ = eℓ := by
          ext m; rw [projN_apply]
          by_cases hm : m = ℓ
          · subst hm; simp [hℓ]
          · simp [eℓ, lp.single_apply, hm]
        rw [hP_e]
        let y : Ell2 := transferOpEll2 M hρr hρR eℓ
        have hLHS1 : gramOpN N (diagVNInv ρ hρ1 N (transferOpEll2N M hρr hρR N eℓ)) k =
            ∑' n : ℕ, (if n < N then edmdHInf k n * (((ρ : ℂ) ^ n)⁻¹) * y n else 0) := by
          let v : Ell2 := diagVNInv ρ hρ1 N (transferOpEll2N M hρr hρR N eℓ)
          have hvn : ∀ n : ℕ, v n = if n < N then (((ρ : ℂ) ^ n)⁻¹) * y n else 0 := fun n ↦ by
            dsimp only [v]
            rw [diagVNInv_apply]
            by_cases hn : n < N
            · rw [ite_eq_left hn, ite_eq_left hn]
              change (((ρ : ℂ) ^ n)⁻¹) * (projN N (transferOpEll2 M hρr hρR (projN N eℓ))) n = _
              rw [projN_apply, ite_eq_left hn, hP_e]
            · rw [ite_eq_right hn, ite_eq_right hn]
          have hGv : gramOpN N v = liftMatrix N (gramMat N) (projN N v) := by
            rw [gramOpN_eq_liftMatrix]
            change liftMatrix N (gramMat N) v = (liftMatrix N (gramMat N)).comp (projN N) v
            rw [liftMatrix_comp_projN]
          rw [show gramOpN N (diagVNInv ρ hρ1 N (transferOpEll2N M hρr hρR N eℓ)) = gramOpN N v
            from rfl, hGv, projN_eq_sum_single, map_sum, lp.coeFn_sum, Finset.sum_apply,
            tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
              have hnot : ¬ n < N := fun h ↦ hn (Finset.mem_range.mpr h)
              simp [hnot]]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn' : n < N := Finset.mem_range.mp hn
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, liftMatrix_apply_single,
            dite_eq_left hk, dite_eq_left hn', gramMat_eq_edmdHMat, edmdHMat_apply, hvn n,
            ite_eq_left hn', ite_eq_left hn']
          ring
        have hLHS2 : projN N (gramOp (((1 : Ell2 →L[ℂ] Ell2) - projN N)
            (diagVInv ρ hρ1 (((1 : Ell2 →L[ℂ] Ell2) - projN N) y)))) k =
            ∑' n : ℕ, (if n < N then 0 else edmdHInf k n * (((ρ : ℂ) ^ n)⁻¹) * y n) := by
          rw [projN_apply, ite_eq_left hk, gramOp_apply]
          refine tsum_congr fun n ↦ ?_
          change (if Even (k + n) then ((k + n + 1 : ℂ))⁻¹ else 0) *
            (diagVInv ρ hρ1 (y - projN N y) n - projN N (diagVInv ρ hρ1 (y - projN N y)) n) = _
          rw [projN_apply, diagVInv_apply, edmdHInf_eq]
          by_cases hn : n < N
          · simp [hn]
          · simp only [hn, ↓reduceIte, sub_zero]
            change (if Even (k + n) then ((k + n + 1 : ℂ))⁻¹ else 0) *
              (((ρ : ℂ) ^ n)⁻¹ * (y n - projN N y n)) = _
            rw [projN_apply, ite_eq_right hn, sub_zero]; ring
        rw [hLHS1, hLHS2]
        have hsumm_all : Summable fun n : ℕ ↦ edmdHInf k n * (((ρ : ℂ) ^ n)⁻¹) * y n := by
          have hgeom : Summable fun n : ℕ ↦ ‖y‖ * (ρ⁻¹) ^ n :=
            (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ1)).mul_left _
          refine Summable.of_norm_bounded hgeom fun n ↦ ?_
          rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hρ0]
          have hHle : ‖edmdHInf k n‖ ≤ 1 := by
            rw [edmdHInf_eq]; split_ifs
            · rw [norm_inv]
              have hge : (1 : ℝ) ≤ ‖(k + n + 1 : ℂ)‖ := by
                have hcast : (k + n + 1 : ℂ) = (((k + n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
                rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k + n))
              exact inv_le_one_of_one_le₀ hge
            · simp
          have hyn : ‖y n‖ ≤ ‖y‖ := lp.norm_apply_le_norm (by norm_num) y n
          calc
            ‖edmdHInf k n‖ * (ρ ^ n)⁻¹ * ‖y n‖ ≤ 1 * (ρ ^ n)⁻¹ * ‖y‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hHle (by positivity)) hyn
                (norm_nonneg _) (by positivity)
            _ = ‖y‖ * (ρ⁻¹) ^ n := by rw [inv_pow]; ring
        have hsumm1 : Summable fun n : ℕ ↦
            if n < N then edmdHInf k n * (((ρ : ℂ) ^ n)⁻¹) * y n else 0 :=
          summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
            simp [not_lt.mpr (Finset.mem_range.not.mp hn |> not_lt.mp)]
        have hsumm2 : Summable fun n : ℕ ↦
            if n < N then 0 else edmdHInf k n * (((ρ : ℂ) ^ n)⁻¹) * y n :=
          Summable.of_norm_bounded hsumm_all.norm fun n ↦ by
            by_cases hn : n < N
            · rw [ite_eq_left hn, norm_zero]; positivity
            · rw [ite_eq_right hn]
        rw [← mul_add, ← hsumm1.tsum_add hsumm2, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        by_cases hn : n < N <;> simp only [hn, ↓reduceIte, zero_add, add_zero] <;> ring
      · rw [edmdGOpN, liftMatrix_apply_single, dite_eq_right hk]
        have hz1 : (gramOpN N) ((diagVNInv ρ hρ1 N) ((transferOpEll2N M hρr hρR N)
            ((diagVN ρ N) eℓ))) k = 0 := by
          rw [gramOpN_eq_liftMatrix]
          have hcomp : liftMatrix N (gramMat N) = (projN N).comp (liftMatrix N (gramMat N)) :=
            (projN_comp_liftMatrix N _).symm
          rw [hcomp, ContinuousLinearMap.comp_apply, projN_apply, ite_eq_right hk]
        have hz2 : (projN N) (gramOp (((1 : Ell2 →L[ℂ] Ell2) - projN N) ((diagVInv ρ hρ1)
            (((1 : Ell2 →L[ℂ] Ell2) - projN N) ((transferOpEll2 M hρr hρR) ((projN N)
              ((diagVN ρ N) eℓ))))))) k = 0 := by
          rw [projN_apply, ite_eq_right hk]
        simp only [ContinuousLinearMap.comp_apply]
        rw [hz1, hz2, zero_add]
    · rw [edmdGOpN, liftMatrix_apply_single]
      have h0 : (if hk : k < N then if hℓ' : ℓ < N then edmdGMat M.T N ⟨k, hk⟩ ⟨ℓ, hℓ'⟩ else 0
          else 0) = 0 := by split_ifs <;> simp_all
      rw [h0]
      simp only [ContinuousLinearMap.comp_apply, hVe, ite_eq_right hℓ, map_zero, lp.coeFn_zero,
        Pi.zero_apply, add_zero]
  have hcomp_eq : LHS.comp (projN N) = RHS.comp (projN N) := by
    ext x k
    simp only [ContinuousLinearMap.comp_apply, projN_eq_sum_single, map_sum, map_smul,
      lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hsingle ℓ k]
  have hL : LHS.comp (projN N) = LHS := liftMatrix_comp_projN N _
  have hR : RHS.comp (projN N) = RHS := by
    dsimp only [RHS]
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, diagVN_comp_projN,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, diagVN_comp_projN]
  exact hL.symm.trans (hcomp_eq.trans hR)

/-- Algebraic remainder identity factoring `V_N H_N† G_N V_N⁻¹ - L_N` as
`V_N H_N† (P_N H (1 - P_N)) ((1 - P_N) V⁻¹ (1 - P_N)) ((1 - P_N) L P_N)`. -/
private lemma edmdInf_sub_transferOpEll2N_eq (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) (N : ℕ) :
    let hρ1 : 1 < ρ := M.hr_gt_one.trans hρr
    (diagVN ρ N).comp ((gramOpNPseudoinv N).comp ((edmdGOpN M N).comp (diagVNInv ρ hρ1 N))) -
      transferOpEll2N M hρr hρR N =
    (diagVN ρ N).comp ((gramOpNPseudoinv N).comp
      (((projN N).comp (gramOp.comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))).comp
        ((((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
          ((diagVInv ρ hρ1).comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))).comp
          ((((1 : Ell2 →L[ℂ] Ell2) - projN N).comp (transferOpEll2 M hρr hρR)).comp
            (projN N))))) := by
  intro hρ1
  have hG := edmdGOpN_eq M hρr hρR N
  have h1m_idem : ((1 : Ell2 →L[ℂ] Ell2) - projN N).comp ((1 : Ell2 →L[ℂ] Ell2) - projN N) =
      (1 : Ell2 →L[ℂ] Ell2) - projN N := by
    change (1 - projN N) * (1 - projN N) = 1 - projN N
    have h1 : (1 : Ell2 →L[ℂ] Ell2) * (1 - projN N) = 1 - projN N := one_mul _
    have h2 : projN N * (1 : Ell2 →L[ℂ] Ell2) = projN N := mul_one _
    have h3 : projN N * projN N = projN N := projN_comp_projN N
    rw [sub_mul, h1, mul_sub, h2, h3]; abel
  have hL_proj : (projN N).comp (transferOpEll2N M hρr hρR N) = transferOpEll2N M hρr hρR N := by
    rw [transferOpEll2N, ← ContinuousLinearMap.comp_assoc, projN_comp_projN]
  have hL_proj_r : (transferOpEll2N M hρr hρR N).comp (projN N) = transferOpEll2N M hρr hρR N := by
    rw [transferOpEll2N, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      projN_comp_projN]
  have hterm1 :
      (diagVN ρ N).comp ((gramOpNPseudoinv N).comp
        (((gramOpN N).comp ((diagVNInv ρ hρ1 N).comp
          ((transferOpEll2N M hρr hρR N).comp (diagVN ρ N)))).comp (diagVNInv ρ hρ1 N))) =
      transferOpEll2N M hρr hρR N := by
    change diagVN ρ N * (gramOpNPseudoinv N *
      ((gramOpN N * (diagVNInv ρ hρ1 N * (transferOpEll2N M hρr hρR N * diagVN ρ N))) *
        diagVNInv ρ hρ1 N)) = transferOpEll2N M hρr hρR N
    have h1 : gramOpNPseudoinv N * gramOpN N = projN N := gramOpNPseudoinv_comp_gramOpN N
    have h2 : diagVN ρ N * projN N = diagVN ρ N := diagVN_comp_projN ρ N
    have h3 : diagVN ρ N * diagVNInv ρ hρ1 N = projN N := diagVN_comp_diagVNInv ρ hρ1 N
    calc
      diagVN ρ N * (gramOpNPseudoinv N *
          ((gramOpN N * (diagVNInv ρ hρ1 N * (transferOpEll2N M hρr hρR N * diagVN ρ N))) *
            diagVNInv ρ hρ1 N))
        = (diagVN ρ N * (gramOpNPseudoinv N * gramOpN N)) * diagVNInv ρ hρ1 N *
            transferOpEll2N M hρr hρR N * (diagVN ρ N * diagVNInv ρ hρ1 N) := by
            simp only [mul_assoc]
      _ = (diagVN ρ N * diagVNInv ρ hρ1 N) * transferOpEll2N M hρr hρR N * projN N := by
            rw [h1, h2, h3]
      _ = transferOpEll2N M hρr hρR N := by
            rw [h3, show projN N * transferOpEll2N M hρr hρR N = transferOpEll2N M hρr hρR N from
              hL_proj, show transferOpEll2N M hρr hρR N * projN N = transferOpEll2N M hρr hρR N from
              hL_proj_r]
  have hterm2 :
      (diagVN ρ N).comp ((gramOpNPseudoinv N).comp
        (((projN N).comp (gramOp.comp (((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
          ((diagVInv ρ hρ1).comp (((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
            ((transferOpEll2 M hρr hρR).comp ((projN N).comp (diagVN ρ N)))))))).comp
          (diagVNInv ρ hρ1 N))) =
      (diagVN ρ N).comp ((gramOpNPseudoinv N).comp
        (((projN N).comp (gramOp.comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))).comp
          ((((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
            ((diagVInv ρ hρ1).comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))).comp
            ((((1 : Ell2 →L[ℂ] Ell2) - projN N).comp (transferOpEll2 M hρr hρR)).comp
              (projN N))))) := by
    let Q : Ell2 →L[ℂ] Ell2 := (1 : Ell2 →L[ℂ] Ell2) - projN N
    have hQQ : Q * Q = Q := h1m_idem
    have hV : diagVN ρ N * diagVNInv ρ hρ1 N = projN N := diagVN_comp_diagVNInv ρ hρ1 N
    have hPP : projN N * projN N = projN N := projN_comp_projN N
    change diagVN ρ N * (gramOpNPseudoinv N * ((projN N * (gramOp * (Q * (diagVInv ρ hρ1 *
        (Q * (transferOpEll2 M hρr hρR * (projN N * diagVN ρ N))))))) * diagVNInv ρ hρ1 N)) =
      diagVN ρ N * (gramOpNPseudoinv N * ((projN N * (gramOp * Q)) *
        ((Q * (diagVInv ρ hρ1 * Q)) * ((Q * transferOpEll2 M hρr hρR) * projN N))))
    simp only [mul_assoc]
    rw [hV, hPP]; congr 4; rw [← mul_assoc Q Q, hQQ]; congr 2; rw [← mul_assoc Q Q, hQQ]
  rw [hG, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add, hterm1, add_sub_cancel_left, hterm2]

/-- Infinite-node Galerkin remainder bound `‖V_N H_N† G_N V_N⁻¹ - L_N‖ ≤ C * (γ ρ / R) ^ N`. -/
theorem exists_norm_edmdInf_sub_transferOpEll2N_le (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) :
    let hρ1 : 1 < ρ := M.hr_gt_one.trans hρr
    ∃ C > 0, ∀ N : ℕ,
      ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp ((edmdGOpN M N).comp (diagVNInv ρ hρ1 N))) -
          transferOpEll2N M hρr hρR N‖ ≤
        C * (gammaConst * ρ / M.R) ^ N := by
  intro hρ1
  have hρ0 : 0 < ρ := by linarith
  have hR0 : 0 < M.R := M.hR_pos
  have hγpos : 0 < gammaConst := gammaConst_pos
  let C_L : ℝ := (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup
  have hCL_nn : 0 ≤ C_L :=
    mul_nonneg (div_nonneg hρ0.le (Real.sqrt_nonneg _)) M.derivSumSup_nonneg
  refine ⟨Real.pi * (C_L + 1), by positivity, fun N ↦ ?_⟩
  rw [edmdInf_sub_transferOpEll2N_eq M hρr hρR N]
  have hH_off : ‖(projN N).comp (gramOp.comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))‖ ≤ Real.pi := by
    calc ‖(projN N).comp (gramOp.comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))‖
        ≤ ‖projN N‖ * (‖gramOp‖ * ‖(1 : Ell2 →L[ℂ] Ell2) - projN N‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (Real.pi * 1) := by
          gcongr; exacts [norm_projN_le_one N, norm_gramOp_le_pi, norm_one_sub_projN_le_one N]
      _ = Real.pi := by ring
  have hL_off : ‖(((1 : Ell2 →L[ℂ] Ell2) - projN N).comp (transferOpEll2 M hρr hρR)).comp
      (projN N)‖ ≤ C_L * (ρ / M.R) ^ N := by
    calc ‖(((1 : Ell2 →L[ℂ] Ell2) - projN N).comp (transferOpEll2 M hρr hρR)).comp (projN N)‖
        ≤ ‖((1 : Ell2 →L[ℂ] Ell2) - projN N).comp (transferOpEll2 M hρr hρR)‖ * ‖projN N‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C_L * (ρ / M.R) ^ N) * 1 :=
          mul_le_mul (norm_one_sub_projN_comp_transferOpEll2_le M hρr hρR N)
            (norm_projN_le_one N) (norm_nonneg _) (mul_nonneg hCL_nn (pow_nonneg (by positivity) N))
      _ = C_L * (ρ / M.R) ^ N := mul_one _
  have hV_prod : ρ ^ (N - 1) * (ρ ^ N)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos hρ0 N)]
    exact pow_le_pow_right₀ hρ1.le (Nat.sub_le N 1)
  have h1 := norm_diagVN_le ρ hρ1 N; have h2 := norm_gramOpNPseudoinv_le N
  have h3 := norm_one_sub_projN_comp_diagVInv_comp_one_sub_projN_le ρ hρ1 N
  have hpow_nn : 0 ≤ (gammaConst * ρ / M.R) ^ N := by positivity
  calc ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp
        (((projN N).comp (gramOp.comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))).comp
          ((((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
            ((diagVInv ρ hρ1).comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))).comp
            ((((1 : Ell2 →L[ℂ] Ell2) - projN N).comp (transferOpEll2 M hρr hρR)).comp
              (projN N)))))‖
      ≤ ‖diagVN ρ N‖ * (‖gramOpNPseudoinv N‖ *
          (‖(projN N).comp (gramOp.comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))‖ *
            (‖((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
                ((diagVInv ρ hρ1).comp ((1 : Ell2 →L[ℂ] Ell2) - projN N))‖ *
              ‖(((1 : Ell2 →L[ℂ] Ell2) - projN N).comp (transferOpEll2 M hρr hρR)).comp
                (projN N)‖))) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ρ ^ (N - 1) * (gammaConst ^ N * (Real.pi * ((ρ ^ N)⁻¹ * (C_L * (ρ / M.R) ^ N)))) := by
        gcongr
    _ = (ρ ^ (N - 1) * (ρ ^ N)⁻¹) * (Real.pi * C_L * (gammaConst * ρ / M.R) ^ N) := by
        rw [mul_div_assoc, mul_pow]; ring
    _ ≤ 1 * (Real.pi * C_L * (gammaConst * ρ / M.R) ^ N) :=
        mul_le_mul_of_nonneg_right hV_prod (by positivity)
    _ ≤ Real.pi * (C_L + 1) * (gammaConst * ρ / M.R) ^ N := by nlinarith [Real.pi_pos]

/-- Infinite-node EDMD convergence bound for general `ρ ∈ (r, R)`:
`‖V_N H_N† G_N V_N⁻¹ - L‖ ≤ C * ((γ ρ / R) ^ N + (r / ρ) ^ N)`. -/
theorem exists_norm_edmdInf_sub_transferOpEll2_le (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) :
    let hρ1 : 1 < ρ := M.hr_gt_one.trans hρr
    ∃ C > 0, ∀ N : ℕ,
      ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp ((edmdGOpN M N).comp (diagVNInv ρ hρ1 N))) -
          transferOpEll2 M hρr hρR‖ ≤
        C * ((gammaConst * ρ / M.R) ^ N + (M.r / ρ) ^ N) := by
  intro hρ1
  have hr0 : 0 < M.r := M.hr_pos; have hR0 : 0 < M.R := M.hR_pos; have hρ0 : 0 < ρ := by linarith
  have hγpos : 0 < gammaConst := gammaConst_pos
  obtain ⟨C₁, hC₁, hlem10⟩ := exists_norm_edmdInf_sub_transferOpEll2N_le M hρr hρR
  let C₂ : ℝ := (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup
  have hC₂_nn : 0 ≤ C₂ :=
    mul_nonneg (div_nonneg hρ0.le (Real.sqrt_nonneg _)) M.derivSumSup_nonneg
  have hγ_ge_one : 1 ≤ gammaConst := one_lt_gammaConst.le
  refine ⟨C₁ + C₂, by linarith, fun N ↦ ?_⟩
  have htri :
      ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp ((edmdGOpN M N).comp (diagVNInv ρ hρ1 N))) -
          transferOpEll2 M hρr hρR‖ ≤
        ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp ((edmdGOpN M N).comp (diagVNInv ρ hρ1 N))) -
          transferOpEll2N M hρr hρR N‖ +
        ‖transferOpEll2 M hρr hρR - transferOpEll2N M hρr hρR N‖ := by
    rw [norm_sub_rev (transferOpEll2 M hρr hρR) (transferOpEll2N M hρr hρR N)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hρR_le : (ρ / M.R) ^ N ≤ (gammaConst * ρ / M.R) ^ N := by
    refine pow_le_pow_left₀ (by positivity) ?_ N; rw [div_le_div_iff_of_pos_right hR0]; nlinarith
  have h1 := hlem10 N; have h2 := norm_transferOpEll2_sub_transferOpEll2N_le M hρr hρR N
  have hpow_nn1 : 0 ≤ (gammaConst * ρ / M.R) ^ N := by positivity
  have hpow_nn2 : 0 ≤ (M.r / ρ) ^ N := by positivity
  calc ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp ((edmdGOpN M N).comp (diagVNInv ρ hρ1 N))) -
        transferOpEll2 M hρr hρR‖
      ≤ C₁ * (gammaConst * ρ / M.R) ^ N + C₂ * ((ρ / M.R) ^ N + (M.r / ρ) ^ N) :=
        htri.trans (add_le_add h1 h2)
    _ ≤ C₁ * (gammaConst * ρ / M.R) ^ N + C₂ * ((gammaConst * ρ / M.R) ^ N + (M.r / ρ) ^ N) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left hρR_le _) hC₂_nn) _
    _ ≤ (C₁ + C₂) * ((gammaConst * ρ / M.R) ^ N + (M.r / ρ) ^ N) := by nlinarith

/-- Under the expansion threshold `r / R < 1 / γ`, the optimal radius `√(r R / γ)` strictly exceeds
`r`. -/
theorem r_lt_optRadius (M : AnalyticFullBranchMap) (hgap : M.r / M.R < 1 / gammaConst) :
    M.r < Real.sqrt (M.r * M.R / gammaConst) := by
  have hγpos : 0 < gammaConst := gammaConst_pos
  have hrR_gt : M.r * gammaConst < M.R := by rwa [div_lt_div_iff₀ M.hR_pos hγpos, one_mul] at hgap
  have hsq : M.r ^ 2 < M.r * M.R / gammaConst := by rw [lt_div_iff₀ hγpos]; nlinarith [M.hr_pos]
  simpa [Real.sqrt_sq M.hr_pos.le] using Real.sqrt_lt_sqrt (sq_nonneg M.r) hsq

/-- Under the expansion threshold `r / R < 1 / γ`, the optimal radius `√(r R / γ)` is strictly less
than `R / γ` (and hence strictly less than `R`). -/
theorem optRadius_lt_R_div_gamma (M : AnalyticFullBranchMap) (hgap : M.r / M.R < 1 / gammaConst) :
    Real.sqrt (M.r * M.R / gammaConst) < M.R / gammaConst := by
  have hr0 : 0 < M.r := M.hr_pos; have hR0 : 0 < M.R := M.hR_pos
  have hγpos : 0 < gammaConst := gammaConst_pos
  have hrR_gt : M.r * gammaConst < M.R := by rwa [div_lt_div_iff₀ hR0 hγpos, one_mul] at hgap
  have hsq : M.r * M.R / gammaConst < (M.R / gammaConst) ^ 2 := by
    rw [div_pow, div_lt_div_iff₀ hγpos (sq_pos_of_pos hγpos)]
    have hmul : (M.r * gammaConst) * (M.R * gammaConst) < M.R * (M.R * gammaConst) :=
      mul_lt_mul_of_pos_right hrR_gt (mul_pos hR0 hγpos)
    linarith
  simpa [Real.sqrt_sq (div_nonneg hR0.le hγpos.le)] using Real.sqrt_lt_sqrt (by positivity) hsq

/-- Under the expansion threshold `r / R < 1 / γ`, the optimal radius `√(r R / γ)` is strictly less
than `R`. -/
theorem optRadius_lt_R (M : AnalyticFullBranchMap) (hgap : M.r / M.R < 1 / gammaConst) :
    Real.sqrt (M.r * M.R / gammaConst) < M.R := by
  have hγgt1 : 1 < gammaConst := one_lt_gammaConst
  exact (optRadius_lt_R_div_gamma M hgap).trans
    ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [M.hR_pos]))

/-- Under the expansion threshold `r / R < 1 / γ`, the optimal radius `√(r R / γ)` strictly exceeds
`1`. -/
theorem one_lt_optRadius (M : AnalyticFullBranchMap) (hgap : M.r / M.R < 1 / gammaConst) :
    1 < Real.sqrt (M.r * M.R / gammaConst) :=
  M.hr_gt_one.trans (r_lt_optRadius M hgap)

/-- Infinite-node EDMD convergence bound at the optimal radius `ρ = √(r R / γ)`:
`‖V_N H_N† G_N V_N⁻¹ - L‖ ≤ C * (γ r / R) ^ (N / 2)`. -/
theorem exists_norm_edmdInf_sub_transferOpEll2_opt_le (M : AnalyticFullBranchMap)
    (hgap : M.r / M.R < 1 / gammaConst) :
    let ρ := Real.sqrt (M.r * M.R / gammaConst)
    ∃ C > 0, ∀ N : ℕ,
      ‖(diagVN ρ N).comp ((gramOpNPseudoinv N).comp
            ((edmdGOpN M N).comp (diagVNInv ρ (one_lt_optRadius M hgap) N))) -
          transferOpEll2 M (r_lt_optRadius M hgap) (optRadius_lt_R M hgap)‖ ≤
        C * (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) := by
  intro ρ
  have hr0 : 0 < M.r := M.hr_pos; have hR0 : 0 < M.R := M.hR_pos
  have hγpos : 0 < gammaConst := gammaConst_pos
  have hρpos : 0 < ρ := by linarith [one_lt_optRadius M hgap]
  have hρsq : ρ ^ 2 = M.r * M.R / gammaConst := Real.sq_sqrt (by positivity)
  have hratio1 : gammaConst * ρ / M.R = Real.sqrt (gammaConst * M.r / M.R) := by
    have hsq : (gammaConst * ρ / M.R) ^ 2 = gammaConst * M.r / M.R := by
      rw [div_pow, mul_pow, hρsq]; field_simp [hR0.ne', hγpos.ne']
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hratio2 : M.r / ρ = Real.sqrt (gammaConst * M.r / M.R) := by
    have hsq : (M.r / ρ) ^ 2 = gammaConst * M.r / M.R := by
      rw [div_pow, hρsq]; field_simp [hr0.ne', hR0.ne', hγpos.ne']
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hpow (N : ℕ) :
      Real.sqrt (gammaConst * M.r / M.R) ^ N = (gammaConst * M.r / M.R) ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : 0 ≤ gammaConst * M.r / M.R)]
    congr 1; ring
  obtain ⟨C, hC, hbound⟩ :=
    exists_norm_edmdInf_sub_transferOpEll2_le M (r_lt_optRadius M hgap) (optRadius_lt_R M hgap)
  refine ⟨2 * C, by linarith, fun N ↦ ?_⟩
  have hN := hbound N; rw [hratio1, hratio2, hpow N] at hN; linarith

end InfiniteNodeEDMD

/-! ### 4. Finite-node operators, Lemma 2.12, piecewise-`C¹` bridge, and Proposition 2.13 -/

section FiniteNodeEDMD

/-- Lifted finite-node EDMD Gram operator `H_N^{(M)}` on `Ell2`. -/
def edmdHOpFinite (N M : ℕ) (δ : ℝ) : Ell2 →L[ℂ] Ell2 := liftMatrix N (edmdHMatFinite N M δ)

/-- Lifted finite-node EDMD cross-correlation operator `G_N^{(M)}` on `Ell2`. -/
@[expose] def edmdGOpFinite (T : ℝ → ℝ) (N M : ℕ) (δ : ℝ) : Ell2 →L[ℂ] Ell2 :=
  liftMatrix N (edmdGMatFinite T N M δ)

/-- Lifted finite-node EDMD Gram pseudoinverse `(H_N^{(M)})†` on `Ell2`. -/
@[expose] def edmdHOpFinitePseudoinv (N M : ℕ) (δ : ℝ) : Ell2 →L[ℂ] Ell2 :=
  liftMatrix N (edmdHMatFinite N M δ)⁻¹

/-- Definitional unfolding lemma for `edmdGOpFinite`. -/
theorem edmdGOpFinite_def (T : ℝ → ℝ) (N M : ℕ) (δ : ℝ) :
    edmdGOpFinite T N M δ = liftMatrix N (edmdGMatFinite T N M δ) := rfl

/-- Definitional unfolding lemma for `edmdHOpFinitePseudoinv`. -/
theorem edmdHOpFinitePseudoinv_def (N M : ℕ) (δ : ℝ) :
    edmdHOpFinitePseudoinv N M δ = liftMatrix N (edmdHMatFinite N M δ)⁻¹ := rfl

/-- `edmdHMatFinite N M δ` agrees with `nodeGramMat N M` evaluated on `equidistantNode M δ`. -/
theorem edmdHMatFinite_eq_nodeGramMat (N M : ℕ) (δ : ℝ) :
    edmdHMatFinite N M δ = nodeGramMat N M (fun m : Fin M ↦ equidistantNode M δ m) := rfl

/-- Right pseudoinverse identity `H_N^{(M)} ∘ (H_N^{(M)})† = P_N` for `N ≤ M` and `0 < M`. -/
theorem edmdHOpFinite_comp_pseudoinv {N M : ℕ} (hNM : N ≤ M) (hM : 0 < M) (δ : ℝ) :
    (edmdHOpFinite N M δ).comp (edmdHOpFinitePseudoinv N M δ) = projN N :=
  liftMatrix_nodeGramMat_comp_inv hNM hM (injective_equidistantNode hM δ)

/-- Left pseudoinverse identity `(H_N^{(M)})† ∘ H_N^{(M)} = P_N` for `N ≤ M` and `0 < M`. -/
theorem edmdHOpFinitePseudoinv_comp {N M : ℕ} (hNM : N ≤ M) (hM : 0 < M) (δ : ℝ) :
    (edmdHOpFinitePseudoinv N M δ).comp (edmdHOpFinite N M δ) = projN N :=
  liftMatrix_inv_comp_nodeGramMat hNM hM (injective_equidistantNode hM δ)

/-- Lifted operator-norm collocation error bound for `H_N - H_N^{(M)}`. -/
theorem norm_gramOpN_sub_edmdHOpFinite_le {N M : ℕ} {δ : ℝ} (hM : 0 < M) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 2 / (M : ℝ)) :
    ‖gramOpN N - edmdHOpFinite N M δ‖ ≤ (3 / 2 : ℝ) * (N : ℝ) ^ 2 / (M : ℝ) := by
  rw [gramOpN_eq_liftMatrix, gramMat_eq_edmdHMat, edmdHOpFinite, ← liftMatrix_sub, norm_liftMatrix]
  exact edmdHMat_sub_edmdHMatFinite_opNorm_le hM hδ0 hδ1

private lemma liftMatrix_zero_dim (A : Matrix (Fin 0) (Fin 0) ℂ) : liftMatrix 0 A = 0 := by
  rw [Subsingleton.elim A 0, liftMatrix_zero]

/-- Uniform exponential bound on the finite-node Gram pseudoinverse
`‖(H_N^{(M)})†‖ ≤ C₂ * γ ^ N` whenever `M ≥ C₁ N² γ ^ N`. -/
theorem exists_norm_edmdHOpFinitePseudoinv_le :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (N M : ℕ) (δ : ℝ), 0 < M → 0 ≤ δ → δ ≤ 2 / (M : ℝ) →
        C₁ * (N : ℝ) ^ 2 * gammaConst ^ N ≤ (M : ℝ) →
        ‖edmdHOpFinitePseudoinv N M δ‖ ≤ C₂ * gammaConst ^ N := by
  refine ⟨3, 2, by norm_num, by norm_num, fun N M δ hM hδ0 hδ1 hM_ge ↦ ?_⟩
  have hγ_ge2 : (2 : ℝ) ≤ gammaConst := two_le_gammaConst
  have hγpos : 0 < gammaConst := gammaConst_pos
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · rw [edmdHOpFinitePseudoinv, liftMatrix_zero_dim, norm_zero, pow_zero, mul_one]; norm_num
  · have hNM : N ≤ M := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      have hγN : (1 : ℝ) ≤ gammaConst ^ N := one_le_pow₀ (by linarith)
      have hle : (N : ℝ) ≤ (M : ℝ) := by nlinarith
      exact_mod_cast hle
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    let E : Ell2 →L[ℂ] Ell2 := (gramOpNPseudoinv N).comp (gramOpN N - edmdHOpFinite N M δ)
    have hEnorm : ‖E‖ ≤ 1 / 2 := by
      calc ‖E‖ ≤ ‖gramOpNPseudoinv N‖ * ‖gramOpN N - edmdHOpFinite N M δ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ gammaConst ^ N * ((3 / 2 : ℝ) * (N : ℝ) ^ 2 / (M : ℝ)) :=
          mul_le_mul (norm_gramOpNPseudoinv_le N)
            (norm_gramOpN_sub_edmdHOpFinite_le hM hδ0 hδ1) (norm_nonneg _) (by positivity)
        _ ≤ 1 / 2 := by rw [mul_div_assoc', div_le_iff₀ hMpos]; linarith
    obtain ⟨u, hu⟩ : IsUnit ((1 : Ell2 →L[ℂ] Ell2) - E) :=
      isUnit_one_sub_of_norm_lt_one (lt_of_le_of_lt hEnorm (by norm_num))
    let Uinv : Ell2 →L[ℂ] Ell2 := ↑u⁻¹
    have hUinv_mul : Uinv * ((1 : Ell2 →L[ℂ] Ell2) - E) = 1 := by rw [← hu]; exact u.inv_mul
    have h1norm : ‖(1 : Ell2 →L[ℂ] Ell2)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    have hUinv_norm : ‖Uinv‖ ≤ 2 := by
      have hsplit : Uinv = 1 + Uinv * E := by
        simpa [mul_sub, mul_one, sub_add_cancel] using congrArg (fun T ↦ T + Uinv * E) hUinv_mul
      have hle : ‖Uinv‖ ≤ 1 + ‖Uinv‖ * (1 / 2) := by
        calc ‖Uinv‖ = ‖1 + Uinv * E‖ := congrArg norm hsplit
          _ ≤ ‖(1 : Ell2 →L[ℂ] Ell2)‖ + ‖Uinv * E‖ := norm_add_le _ _
          _ ≤ 1 + ‖Uinv‖ * ‖E‖ := add_le_add h1norm (norm_mul_le _ _)
          _ ≤ 1 + ‖Uinv‖ * (1 / 2) := by gcongr
      linarith
    have hpseud_eq : edmdHOpFinitePseudoinv N M δ = Uinv.comp (gramOpNPseudoinv N) := by
      have hleft : ((1 : Ell2 →L[ℂ] Ell2) - E).comp (edmdHOpFinitePseudoinv N M δ) =
          gramOpNPseudoinv N := by
        have h1c : (1 : Ell2 →L[ℂ] Ell2).comp (edmdHOpFinitePseudoinv N M δ) =
            edmdHOpFinitePseudoinv N M δ := one_mul _
        calc ((1 : Ell2 →L[ℂ] Ell2) - E).comp (edmdHOpFinitePseudoinv N M δ)
            = (projN N).comp (edmdHOpFinitePseudoinv N M δ) -
                E.comp (edmdHOpFinitePseudoinv N M δ) := by
              rw [ContinuousLinearMap.sub_comp, h1c, edmdHOpFinitePseudoinv, projN_comp_liftMatrix]
          _ = (gramOpNPseudoinv N).comp ((gramOpN N).comp (edmdHOpFinitePseudoinv N M δ)) -
                (gramOpNPseudoinv N).comp
                  ((gramOpN N - edmdHOpFinite N M δ).comp (edmdHOpFinitePseudoinv N M δ)) := by
              rw [← ContinuousLinearMap.comp_assoc, gramOpNPseudoinv_comp_gramOpN,
                ContinuousLinearMap.comp_assoc]
          _ = (gramOpNPseudoinv N).comp
                ((edmdHOpFinite N M δ).comp (edmdHOpFinitePseudoinv N M δ)) := by
              rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp, sub_sub_cancel]
          _ = (gramOpNPseudoinv N).comp (projN N) := by
              rw [edmdHOpFinite_comp_pseudoinv hNM hM δ]
          _ = gramOpNPseudoinv N := gramOpNPseudoinv_comp_projN N
      calc edmdHOpFinitePseudoinv N M δ
          = (Uinv.comp ((1 : Ell2 →L[ℂ] Ell2) - E)).comp (edmdHOpFinitePseudoinv N M δ) := by
            change _ = (Uinv * (1 - E)) * _; rw [hUinv_mul, one_mul]
        _ = Uinv.comp (((1 : Ell2 →L[ℂ] Ell2) - E).comp (edmdHOpFinitePseudoinv N M δ)) :=
            ContinuousLinearMap.comp_assoc _ _ _
        _ = Uinv.comp (gramOpNPseudoinv N) := by rw [hleft]
    rw [hpseud_eq]
    calc ‖Uinv.comp (gramOpNPseudoinv N)‖
        ≤ ‖Uinv‖ * ‖gramOpNPseudoinv N‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * gammaConst ^ N :=
        mul_le_mul hUinv_norm (norm_gramOpNPseudoinv_le N) (norm_nonneg _) zero_le_two

private lemma branchExt_at_left_endpoint (M : AnalyticFullBranchMap) (ℓ : Fin M.d) :
    (if M.σ ℓ = 1 then (-1 : ℝ) else 1) = M.branchExt ℓ (M.pts ℓ.castSucc) := by
  have hmem : M.pts ℓ.castSucc ∈ Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ) :=
    ⟨le_rfl, M.pts_strictMono.monotone (Fin.castSucc_le_succ ℓ)⟩
  refine M.φReal_injOn ℓ (by split_ifs <;> norm_num) (M.branchExt_mem_Icc ℓ hmem) ?_
  rw [M.φReal_branchExt ℓ hmem]
  rcases M.σ_sq ℓ with hσ | hσ
  · rw [ite_eq_left hσ]; exact ((M.φReal_endpoints ℓ).1 hσ).1
  · rw [ite_eq_right (by linarith : M.σ ℓ ≠ 1)]; exact ((M.φReal_endpoints ℓ).2 hσ).2

private lemma branchExt_at_right_endpoint (M : AnalyticFullBranchMap) (ℓ : Fin M.d) :
    (if M.σ ℓ = 1 then (1 : ℝ) else -1) = M.branchExt ℓ (M.pts ℓ.succ) := by
  have hmem : M.pts ℓ.succ ∈ Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ) :=
    ⟨M.pts_strictMono.monotone (Fin.castSucc_le_succ ℓ), le_rfl⟩
  refine M.φReal_injOn ℓ (by split_ifs <;> norm_num) (M.branchExt_mem_Icc ℓ hmem) ?_
  rw [M.φReal_branchExt ℓ hmem]
  rcases M.σ_sq ℓ with hσ | hσ
  · rw [ite_eq_left hσ]; exact ((M.φReal_endpoints ℓ).1 hσ).2
  · rw [ite_eq_right (by linarith : M.σ ℓ ≠ 1)]; exact ((M.φReal_endpoints ℓ).2 hσ).1

/-- Every `AnalyticFullBranchMap` is piecewise `C¹` on `[-1, 1]` relative to its partition `M.pts`.
-/
theorem AnalyticFullBranchMap.isPiecewiseC1On (M : AnalyticFullBranchMap) :
    IsPiecewiseC1On M.T (d := M.d - 1)
      (fun i : Fin ((M.d - 1) + 2) ↦ M.pts (i.cast (by have := M.hd; omega))) := by
  have hd : 1 ≤ M.d := M.hd
  refine ⟨fun i j hij ↦ M.pts_strictMono (show (i.cast _).val < (j.cast _).val from hij), ?_⟩
  let g : Fin ((M.d - 1) + 1) → ℝ → ℝ := fun ℓ ↦ M.branchExt (ℓ.cast (by omega))
  have hcast_castSucc (ℓ : Fin ((M.d - 1) + 1)) :
      ℓ.castSucc.cast (by omega : (M.d - 1) + 2 = M.d + 1) = (ℓ.cast (by omega)).castSucc :=
    Fin.ext rfl
  have hcast_succ (ℓ : Fin ((M.d - 1) + 1)) :
      ℓ.succ.cast (by omega : (M.d - 1) + 2 = M.d + 1) = (ℓ.cast (by omega)).succ :=
    Fin.ext rfl
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ
    let ℓ' : Fin M.d := ℓ.cast (by omega)
    rw [hcast_castSucc, hcast_succ]
    change ContDiffOn ℝ 1 (M.branchExt ℓ') (Icc (M.pts ℓ'.castSucc) (M.pts ℓ'.succ))
    have hlt : M.pts ℓ'.castSucc < M.pts ℓ'.succ :=
      M.pts_strictMono (Fin.castSucc_lt_succ (i := ℓ'))
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)]
    refine ⟨fun y hy ↦ (M.branchExt_hasDerivWithinAt ℓ' hy).differentiableWithinAt, ?_⟩
    have hcont_rhs : ContinuousOn (fun y ↦ (deriv (M.φReal ℓ') (M.branchExt ℓ' y))⁻¹)
        (Icc (M.pts ℓ'.castSucc) (M.pts ℓ'.succ)) :=
      ((M.continuousOn_deriv_φReal ℓ').comp (M.branchExt_continuousOn ℓ')
        fun _ hy ↦ M.branchExt_mem_Icc ℓ' hy).inv₀
        fun _ hy ↦ M.deriv_φReal_ne_zero ℓ' (M.branchExt_mem_Icc ℓ' hy)
    exact hcont_rhs.congr fun y hy ↦
      (M.branchExt_hasDerivWithinAt ℓ' hy).derivWithin (uniqueDiffOn_Icc hlt y hy)
  · intro ℓ x hx; rw [hcast_castSucc, hcast_succ] at hx
    exact M.T_eq_branchExt_on_Ioo (ℓ.cast (by omega)) hx
  · let ℓ₀ : Fin M.d := ⟨0, M.hd⟩
    change M.T (M.pts 0) = M.branchExt ℓ₀ (M.pts 0)
    rw [M.T_at_zero]; exact branchExt_at_left_endpoint M ℓ₀
  · let ℓlast : Fin M.d := ⟨M.d - 1, Nat.sub_lt M.hd zero_lt_one⟩
    have hlast1 : (Fin.last ((M.d - 1) + 1)).cast (by omega : (M.d - 1) + 2 = M.d + 1) =
        Fin.last M.d := Fin.ext (by simp only [Fin.val_cast, Fin.val_last]; omega)
    have hlast2 : (Fin.last (M.d - 1)).cast (by omega : (M.d - 1) + 1 = M.d) = ℓlast :=
      Fin.ext (by simp [Fin.val_last, ℓlast])
    have hsucc : ℓlast.succ = Fin.last M.d :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_last, ℓlast]; omega)
    dsimp only [g]; rw [hlast1, hlast2, M.T_at_last, ← hsucc]
    exact branchExt_at_right_endpoint M ℓlast
  · intro j
    let j' : Fin (M.d + 1) := j.succ.castSucc.cast (by omega)
    have hj0 : 0 < j'.val := by simp [j']
    have hjd : j'.val < M.d := by simp [j']; omega
    let ℓL : Fin M.d := ⟨j'.val - 1, by omega⟩; let ℓR : Fin M.d := ⟨j'.val, hjd⟩
    have hℓL_eq : j.castSucc.cast (by omega : (M.d - 1) + 1 = M.d) = ℓL :=
      Fin.ext (by simp [ℓL, j'])
    have hℓR_eq : j.succ.cast (by omega : (M.d - 1) + 1 = M.d) = ℓR :=
      Fin.ext (by simp [ℓR, j'])
    dsimp only [g]; rw [hℓL_eq, hℓR_eq]
    change M.T (M.pts j') = M.branchExt ℓL (M.pts j') ∨
      M.T (M.pts j') = M.branchExt ℓR (M.pts j')
    rcases M.T_at_interior j' hj0 hjd with hL | hR
    · left; have hsucc : ℓL.succ = j' := Fin.ext (by simp [ℓL]; omega)
      have hsub1 : (⟨j'.val - 1, by omega⟩ : Fin M.d) = ℓL := rfl
      rw [hL, hsub1, ← hsucc]; exact branchExt_at_right_endpoint M ℓL
    · right; have hcast : ℓR.castSucc = j' := Fin.ext rfl
      have hsub2 : (⟨j'.val, hjd⟩ : Fin M.d) = ℓR := rfl
      rw [hR, hsub2, ← hcast]; exact branchExt_at_left_endpoint M ℓR

/-- Lifted operator-norm collocation error bound for `G_N - G_N^{(M)}` of an
`AnalyticFullBranchMap`. -/
theorem norm_edmdGOpN_sub_edmdGOpFinite_le (M : AnalyticFullBranchMap) {N M_nodes : ℕ} {δ : ℝ}
    (hM : 0 < M_nodes) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 / (M_nodes : ℝ)) :
    ‖edmdGOpN M N - edmdGOpFinite M.T N M_nodes δ‖ ≤
      (3 / 2 : ℝ) * max M.branchDerivSup (2 * ((M.d : ℝ) - 1)) *
        (N : ℝ) ^ 2 / (M_nodes : ℝ) := by
  rw [edmdGOpN, edmdGOpFinite, ← liftMatrix_sub, norm_liftMatrix]
  refine edmdGMat_sub_edmdGMatFinite_opNorm_le M.hd hM hδ0 hδ1 M.pts_zero M.pts_last
    M.isPiecewiseC1On M.mapsTo_Icc M.one_le_branchDerivSup fun x hx ↦ ?_
  have hne : ∀ j : Fin (M.d + 1), x ≠ M.pts j := by
    intro j heq
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0; rw [hj, M.pts_zero] at heq; linarith [hx.1.1]
    · by_cases hjd : j.val = M.d
      · have hj : j = Fin.last M.d := Fin.ext hjd; rw [hj, M.pts_last] at heq; linarith [hx.1.2]
      · refine hx.2 ⟨⟨j.val - 1, by omega⟩, ?_⟩
        dsimp only; rw [heq]; congr 1; exact Fin.ext (by simp; omega)
  obtain ⟨ℓ, hℓ⟩ := M.exists_branch_of_mem_Icc_of_ne_pts (Set.Ioo_subset_Icc_self hx.1) hne
  simpa [Real.norm_eq_abs] using M.norm_deriv_T_le_branchDerivSup ℓ hℓ

/-- Finite-node versus infinite-node EDMD operator perturbation bound
`‖V_N (H_N^{(M)})† G_N^{(M)} V_N⁻¹ - V_N H_N† G_N V_N⁻¹‖ ≤ C₂ (ρ γ) ^ N * N² / M`,
valid for every `ρ > M.r` (in particular for all `ρ ∈ (r, R)`) under `r / R < 1 / γ`. -/
theorem exists_norm_edmdFinite_sub_edmdInf_le (M : AnalyticFullBranchMap)
    (hgap : M.r / M.R < 1 / gammaConst) {ρ : ℝ} (hρr : M.r < ρ) :
    let hρ1 : 1 < ρ := M.hr_gt_one.trans hρr
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (N M_nodes : ℕ) (δ : ℝ), 0 < M_nodes → 0 ≤ δ → δ ≤ 2 / (M_nodes : ℝ) →
        C₁ * (N : ℝ) ^ 2 * gammaConst ^ N ≤ (M_nodes : ℝ) →
        ‖(diagVN ρ N).comp ((edmdHOpFinitePseudoinv N M_nodes δ).comp
              ((edmdGOpFinite M.T N M_nodes δ).comp (diagVNInv ρ hρ1 N))) -
            (diagVN ρ N).comp ((gramOpNPseudoinv N).comp
              ((edmdGOpN M N).comp (diagVNInv ρ hρ1 N)))‖ ≤
          C₂ * (ρ * gammaConst) ^ N * (N : ℝ) ^ 2 / (M_nodes : ℝ) := by
  intro hρ1
  have hr0 : 0 < M.r := M.hr_pos; have hR0 : 0 < M.R := M.hR_pos
  have hρ0 : 0 < ρ := by linarith
  have hγpos : 0 < gammaConst := gammaConst_pos
  obtain ⟨C₁, C_inv, hC₁_pos, hCinv_pos, hlem12⟩ := exists_norm_edmdHOpFinitePseudoinv_le
  let ρ_opt : ℝ := Real.sqrt (M.r * M.R / gammaConst)
  let ρ₀ : ℝ := min ρ ρ_opt
  have hρ₀r : M.r < ρ₀ := lt_min hρr (r_lt_optRadius M hgap)
  have hρ₀R : ρ₀ < M.R := (min_le_right _ _).trans_lt (optRadius_lt_R M hgap)
  have hρ₀1 : 1 < ρ₀ := M.hr_gt_one.trans hρ₀r
  have hρ₀0 : 0 < ρ₀ := by linarith
  have hρ₀_le : ρ₀ ≤ ρ := min_le_left _ _
  have hγρ₀_le : gammaConst * ρ₀ / M.R ≤ 1 := by
    have hlt : ρ₀ < M.R / gammaConst :=
      (min_le_right _ _).trans_lt (optRadius_lt_R_div_gamma M hgap)
    have hmul : ρ₀ * gammaConst < M.R := (lt_div_iff₀ hγpos).mp hlt
    rw [div_le_one hR0]; linarith
  have hrρ₀_le : M.r / ρ₀ ≤ 1 := (div_le_one hρ₀0).mpr hρ₀r.le
  obtain ⟨C_inf, hCinf_pos, hprop11⟩ := exists_norm_edmdInf_sub_transferOpEll2_le M hρ₀r hρ₀R
  let C₄ : ℝ := 2 * C_inf + ‖transferOpEll2 M hρ₀r hρ₀R‖
  have hC₄_nonneg : 0 ≤ C₄ := by positivity
  have hA_bound : ∀ N : ℕ,
      ‖(diagVN ρ₀ N).comp ((gramOpNPseudoinv N).comp
        ((edmdGOpN M N).comp (diagVNInv ρ₀ hρ₀1 N)))‖ ≤ C₄ := fun N ↦ by
    let A := (diagVN ρ₀ N).comp ((gramOpNPseudoinv N).comp
      ((edmdGOpN M N).comp (diagVNInv ρ₀ hρ₀1 N)))
    let L₀ := transferOpEll2 M hρ₀r hρ₀R
    have h1 : ‖A‖ ≤ ‖A - L₀‖ + ‖L₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (A - L₀) L₀
    have h2 := hprop11 N
    have h3 : (gammaConst * ρ₀ / M.R) ^ N ≤ 1 := pow_le_one₀ (by positivity) hγρ₀_le
    have h4 : (M.r / ρ₀) ^ N ≤ 1 := pow_le_one₀ (by positivity) hrρ₀_le
    dsimp only [C₄]; nlinarith
  let C_G : ℝ := (3 / 2 : ℝ) * max M.branchDerivSup (2 * ((M.d : ℝ) - 1))
  have hCG_pos : 0 < C_G := by
    have h1 : 1 ≤ max M.branchDerivSup (2 * ((M.d : ℝ) - 1)) :=
      M.one_le_branchDerivSup.trans (le_max_left _ _)
    dsimp only [C_G]; linarith
  let C₁' : ℝ := max C₁ 1
  have hC₁'_pos : 0 < C₁' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C₂ : ℝ := C_inv * (C_G + (3 / 2 : ℝ) * C₄)
  have hC₂_pos : 0 < C₂ := mul_pos hCinv_pos (by positivity)
  refine ⟨C₁', C₂, hC₁'_pos, hC₂_pos, fun N M_nodes δ hM hδ0 hδ1 hM_ge ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp only [diagVN, liftMatrix_zero_dim, ContinuousLinearMap.zero_comp, sub_self, norm_zero,
      Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, le_refl]
  · have hM_ge_C₁ : C₁ * (N : ℝ) ^ 2 * gammaConst ^ N ≤ (M_nodes : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₁ 1)
        (sq_nonneg _)) (by positivity)) hM_ge
    have hNM : N ≤ M_nodes := by
      have h1 : 1 ≤ C₁' := le_max_right _ _; have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      have hγN : (1 : ℝ) ≤ gammaConst ^ N := one_le_pow₀ one_lt_gammaConst.le
      have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have hprod : (N : ℝ) ≤ C₁' * (N : ℝ) ^ 2 * gammaConst ^ N := by
        nlinarith [mul_le_mul_of_nonneg_left hγN (by positivity : 0 ≤ C₁' * (N : ℝ) ^ 2)]
      exact_mod_cast (hprod.trans hM_ge)
    let HM_inv := edmdHOpFinitePseudoinv N M_nodes δ; let HM := edmdHOpFinite N M_nodes δ
    let GM := edmdGOpFinite M.T N M_nodes δ; let H := gramOpN N
    let H_inv := gramOpNPseudoinv N; let G := edmdGOpN M N
    let V := diagVN ρ N; let V_inv := diagVNInv ρ hρ1 N
    let V₀ := diagVN ρ₀ N; let V₀_inv := diagVNInv ρ₀ hρ₀1 N
    have hHM_inv_H : HM_inv.comp H = projN N + HM_inv.comp (H - HM) := by
      rw [ContinuousLinearMap.comp_sub, edmdHOpFinitePseudoinv_comp hNM hM δ]; abel
    have hsplit : V.comp (HM_inv.comp (GM.comp V_inv)) - V.comp (H_inv.comp (G.comp V_inv)) =
        V.comp (HM_inv.comp ((GM - G).comp V_inv)) + V.comp (HM_inv.comp ((H - HM).comp
          (V₀_inv.comp ((V₀.comp (H_inv.comp (G.comp V₀_inv))).comp (V₀.comp V_inv))))) := by
      have hmiddle : V₀_inv.comp ((V₀.comp (H_inv.comp (G.comp V₀_inv))).comp (V₀.comp V_inv)) =
          H_inv.comp (G.comp V_inv) := by
        have h1 : V₀_inv.comp V₀ = projN N := diagVNInv_comp_diagVN ρ₀ hρ₀1 N
        have hP_Hinv : (projN N).comp H_inv = H_inv := projN_comp_gramOpNPseudoinv N
        have hG_P : G.comp (projN N) = G := liftMatrix_comp_projN N _
        simp only [ContinuousLinearMap.comp_assoc]
        rw [← ContinuousLinearMap.comp_assoc V₀_inv V₀, h1,
          ← ContinuousLinearMap.comp_assoc (projN N) H_inv, hP_Hinv]
        congr 1
        rw [← ContinuousLinearMap.comp_assoc V₀_inv V₀, h1,
          ← ContinuousLinearMap.comp_assoc G (projN N), hG_P]
      rw [hmiddle]
      have hfactor : HM_inv.comp GM - H_inv.comp G =
          HM_inv.comp (GM - G) + HM_inv.comp ((H - HM).comp (H_inv.comp G)) := by
        have hPG : (projN N).comp G = G := projN_comp_liftMatrix N _
        have hHG : H.comp (H_inv.comp G) = G := by
          rw [← ContinuousLinearMap.comp_assoc, gramOpN_comp_gramOpNPseudoinv, hPG]
        have hP_Hinv : (projN N).comp H_inv = H_inv := projN_comp_gramOpNPseudoinv N
        have hHM_HinvG : HM_inv.comp (H.comp (H_inv.comp G)) =
            H_inv.comp G + HM_inv.comp ((H - HM).comp (H_inv.comp G)) := by
          rw [← ContinuousLinearMap.comp_assoc HM_inv H, hHM_inv_H, ContinuousLinearMap.add_comp,
            ← ContinuousLinearMap.comp_assoc (projN N) H_inv G, hP_Hinv,
            ContinuousLinearMap.comp_assoc]
        rw [hHG] at hHM_HinvG
        rw [ContinuousLinearMap.comp_sub, hHM_HinvG]; abel
      have hmain : V.comp (HM_inv.comp (GM.comp V_inv)) - V.comp (H_inv.comp (G.comp V_inv)) =
          V.comp ((HM_inv.comp GM - H_inv.comp G).comp V_inv) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
      rw [hmain, hfactor, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
    change ‖V.comp (HM_inv.comp (GM.comp V_inv)) - V.comp (H_inv.comp (G.comp V_inv))‖ ≤ _
    rw [hsplit]
    have hV_le : ‖V‖ ≤ ρ ^ N :=
      (norm_diagVN_le ρ hρ1 N).trans (pow_le_pow_right₀ hρ1.le (Nat.sub_le N 1))
    have hHM_inv_le : ‖HM_inv‖ ≤ C_inv * gammaConst ^ N := hlem12 N M_nodes δ hM hδ0 hδ1 hM_ge_C₁
    have hG_diff : ‖GM - G‖ ≤ C_G * (N : ℝ) ^ 2 / (M_nodes : ℝ) := by
      rw [norm_sub_rev]; exact norm_edmdGOpN_sub_edmdGOpFinite_le M hM hδ0 hδ1
    have hH_diff : ‖H - HM‖ ≤ (3 / 2 : ℝ) * (N : ℝ) ^ 2 / (M_nodes : ℝ) :=
      norm_gramOpN_sub_edmdHOpFinite_le hM hδ0 hδ1
    have hV_inv_le : ‖V_inv‖ ≤ 1 := norm_diagVNInv_le_one ρ hρ1 N
    have hV₀_inv_le : ‖V₀_inv‖ ≤ 1 := norm_diagVNInv_le_one ρ₀ hρ₀1 N
    have hV₀V_inv_le : ‖V₀.comp V_inv‖ ≤ 1 := norm_diagVN_comp_diagVNInv_le_one hρ₀1 hρ1 hρ₀_le N
    have hA_le : ‖V₀.comp (H_inv.comp (G.comp V₀_inv))‖ ≤ C₄ := hA_bound N
    have hT1 : ‖V.comp (HM_inv.comp ((GM - G).comp V_inv))‖ ≤
        ρ ^ N * (C_inv * gammaConst ^ N) * (C_G * (N : ℝ) ^ 2 / (M_nodes : ℝ)) := by
      calc ‖V.comp (HM_inv.comp ((GM - G).comp V_inv))‖
          ≤ ‖V‖ * (‖HM_inv‖ * (‖GM - G‖ * ‖V_inv‖)) := by
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; gcongr
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ρ ^ N * (C_inv * gammaConst ^ N * (C_G * (N : ℝ) ^ 2 / (M_nodes : ℝ) * 1)) := by
            gcongr
        _ = ρ ^ N * (C_inv * gammaConst ^ N) * (C_G * (N : ℝ) ^ 2 / (M_nodes : ℝ)) := by ring
    have hT2 : ‖V.comp (HM_inv.comp ((H - HM).comp
            (V₀_inv.comp ((V₀.comp (H_inv.comp (G.comp V₀_inv))).comp (V₀.comp V_inv)))))‖ ≤
        ρ ^ N * (C_inv * gammaConst ^ N) *
          ((3 / 2 : ℝ) * (N : ℝ) ^ 2 / (M_nodes : ℝ)) * C₄ := by
      calc ‖V.comp (HM_inv.comp ((H - HM).comp
              (V₀_inv.comp ((V₀.comp (H_inv.comp (G.comp V₀_inv))).comp (V₀.comp V_inv)))))‖
          ≤ ‖V‖ * (‖HM_inv‖ * (‖H - HM‖ *
              (‖V₀_inv‖ * (‖V₀.comp (H_inv.comp (G.comp V₀_inv))‖ * ‖V₀.comp V_inv‖)))) := by
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; gcongr
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; gcongr
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; gcongr
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ρ ^ N * (C_inv * gammaConst ^ N * ((3 / 2 : ℝ) * (N : ℝ) ^ 2 / (M_nodes : ℝ) *
              (1 * (C₄ * 1)))) := by gcongr
        _ = ρ ^ N * (C_inv * gammaConst ^ N) *
              ((3 / 2 : ℝ) * (N : ℝ) ^ 2 / (M_nodes : ℝ)) * C₄ := by ring
    calc ‖V.comp (HM_inv.comp ((GM - G).comp V_inv)) + V.comp (HM_inv.comp ((H - HM).comp
            (V₀_inv.comp ((V₀.comp (H_inv.comp (G.comp V₀_inv))).comp (V₀.comp V_inv)))))‖
        ≤ ‖V.comp (HM_inv.comp ((GM - G).comp V_inv))‖ + ‖V.comp (HM_inv.comp ((H - HM).comp
            (V₀_inv.comp ((V₀.comp (H_inv.comp (G.comp V₀_inv))).comp (V₀.comp V_inv)))))‖ :=
          norm_add_le _ _
      _ ≤ ρ ^ N * (C_inv * gammaConst ^ N) * (C_G * (N : ℝ) ^ 2 / (M_nodes : ℝ)) +
          ρ ^ N * (C_inv * gammaConst ^ N) *
            ((3 / 2 : ℝ) * (N : ℝ) ^ 2 / (M_nodes : ℝ)) * C₄ := add_le_add hT1 hT2
      _ = C₂ * (ρ * gammaConst) ^ N * (N : ℝ) ^ 2 / (M_nodes : ℝ) := by
          dsimp only [C₂]; rw [mul_pow]; ring
end FiniteNodeEDMD
end Papers.arxiv_2404_08512
