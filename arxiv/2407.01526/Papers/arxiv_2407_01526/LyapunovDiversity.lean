module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lorraine, "Scalable Nested
   Optimization for Deep Learning", arXiv:2407.01526 (v1), https://arxiv.org/abs/2407.01526.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.KyFan
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Truncated Lyapunov Exponents and Generalized Ridge Rider for Differentiable Games

Formalization of Chapter 5 (`latex/lyapunovForDiversity/main.tex`) and Appendix C
(`latex/lyapunovForDiversity/appendix.tex`) of Jonathan Lorraine, *Scalable Nested Optimization
for Deep Learning* (`arXiv:2407.01526v1`), under standard Lean axioms.

## Main declarations
- `simGameSGDOp`, `twoPlayerGameHessian`, `sgdFixedPointJacobian`, `mixedGameLoss`, `lyapunovTerm`,
  `truncatedLyapunovExp`, `maxTruncatedLyapunovExp`, `avgGramJacobian`, `grrStartLossOne`,
  `grrStartLossSum`, `grrStartLossMin`.
- `rayleigh_max_avgGramJacobian_eq_top_eigenvalue`, `maxTruncatedLyapunovExp_le_log_top_eigenvalue`,
  `maxTruncatedLyapunovExp_one_eq_log_top_eigenvalue`, `kyFan_rayleigh_sum_avgGramJacobian`,
  `maxTruncatedLyapunovExp_const_eq_log_top_eigenvalue`, `truncatedLyapunovExp_stepwise_bounds`,
  `tendsto_maxTruncatedLyapunovExp_at_fixedPoint`, `ridgeRider_sgd_eigenvector_correspondence`,
  `grrStartLossSum_ge_neg_mul_log_avg_top_eigenvalues`,
  `lyapunov_jac_sum_omitted_log_counterexample`, `lyapunov_jac_sum_jensen_strict_counterexample`.

## Source correspondence
- `\label{lyapunov_eq:nash_equilibrium}`, `\label{lyapunov_eq:multi_objective_gd_long}`,
  `\label{lyapunov_eq:fixed_point_operator}`: `isNashEquilibrium_matchingPennies_barycenter`,
  `simGameSGDOp`, `simGameSGDOp_eq_self_iff`.
- `\label{lyapunov_eq:game_hess}`, `\label{lyapunov_eq:jac)fixed_point_operator}`,
  `\label{eq_app:mixed_obj}`: `twoPlayerGameHessian`, `sgdFixedPointJacobian`, `mixedGameLoss`,
  `hasFDerivAt_simGameSGDOp`, `isSymm_sgdFixedPointJacobian`, `hasFDerivAt_mixedGameLoss`,
  `complex_eigenvalue_im_eq_zero_of_isSymm`, `mixedGameLoss_hessian_endpoints`,
  `exists_purely_imaginary_eigenvalue_twoPlayerGameHessian_zeroSum`.
- `\label{lyapunov_eq:lyap_calc}`, `\label{lyapunov_eq:lyap_calc2}`, `\label{lyapunov_eq:lyap_max}`,
  `\label{lyapunov_eq:jac_sum}`: `lyapunovTerm`, `truncatedLyapunovExp`, `maxTruncatedLyapunovExp`,
  `avgGramJacobian`, `posSemidef_avgGramJacobian`, `rayleigh_max_avgGramJacobian_eq_top_eigenvalue`,
  `maxTruncatedLyapunovExp_one_eq_log_top_eigenvalue`, `truncatedLyapunovExp_stepwise_bounds`,
  `maxTruncatedLyapunovExp_const_eq_log_top_eigenvalue`,
  `maxTruncatedLyapunovExp_le_log_top_eigenvalue`, `tendsto_maxTruncatedLyapunovExp_at_fixedPoint`,
  `lyapunov_jac_sum_omitted_log_counterexample`, `lyapunov_jac_sum_jensen_strict_counterexample`.
- `\label{lyapunov_eq:1d_obj}`, `\label{lyapunov_eq:constraint}`, `\label{lyapunov_sec:grr}`:
  `grrStartLossOne`, `grrStartLossSum`, `grrStartLossMin`, `grrStartLoss_one_direction_eq`,
  `kyFan_rayleigh_sum_avgGramJacobian`, `grrStartLossSum_ge_neg_mul_log_avg_top_eigenvalues`,
  `ridgeRider_sgd_eigenvector_correspondence`.

## Formalization notes
In `arXiv:2407.01526v1`, `lyapunov_eq:jac_sum` (`latex/lyapunovForDiversity/main.tex`, L466–467)
writes $\hat{\lambda}_k^{\max}(\omega_0) = \max_{\lambda \in \mathrm{Sp}(J^\dagger)} |\lambda|$ for
$J^\dagger = \frac{1}{k}\sum_{j=1}^k (J^{j-1})^\top J^{j-1}$, and L589 evaluates
$\mathcal{L}_n^{\mathrm{sum}}$ from the top-$n$ eigenvalues of $J^\dagger$. Two statement
discrepancies arise: (1) $\gamma_j$ includes $\log$, omitted on the RHS of `lyapunov_eq:jac_sum`
(`lyapunov_jac_sum_omitted_log_counterexample`); (2) even with $\log$ restored, for $k \ge 2$
concavity of $\log$ gives a strict Jensen gap whenever $\|J^{j-1} d\|_2$ varies across steps
(`lyapunov_jac_sum_jensen_strict_counterexample`), with exact equality for $k = 1$, constant
Jacobians, and as $k \to \infty$ at nonsingular fixed points.
-/

@[expose] public section
namespace Papers.arxiv_2407_01526
open scoped InnerProductSpace Matrix

section PrivateHelpers
variable {ι : Type*} [Fintype ι]
private lemma dotProduct_self_eq_one_of_norm_eq_one {d : EuclideanSpace ℝ ι} (hd : ‖d‖ = 1) :
    d.ofLp ⬝ᵥ d.ofLp = 1 := by
  have h := EuclideanSpace.norm_sq_eq d; rw [hd, one_pow] at h; simpa [dotProduct, sq] using h.symm
private lemma dotProduct_transpose_mul_self_mulVec (M : Matrix ι ι ℝ) (d : ι → ℝ) :
    d ⬝ᵥ ((Mᵀ * M) *ᵥ d) = (M *ᵥ d) ⬝ᵥ (M *ᵥ d) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
private lemma gram_quad_pos_of_mulVec_ne_zero {M : Matrix ι ι ℝ} {d : ι → ℝ} (hne : M *ᵥ d ≠ 0) :
    0 < d ⬝ᵥ ((Mᵀ * M) *ᵥ d) := by
  rw [dotProduct_transpose_mul_self_mulVec]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  exact (mul_self_pos.mpr hi₀).trans_le
    (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i₀))
private lemma mulVec_ne_zero_of_isUnit_det [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : IsUnit M.det)
    {d : EuclideanSpace ℝ ι} (hd : ‖d‖ = 1) : M *ᵥ d.ofLp ≠ 0 := fun h0 ↦ by
  have hd0 : d.ofLp = 0 := by
    rw [← Matrix.one_mulVec d.ofLp, ← Matrix.nonsing_inv_mul _ hM, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero]
  have hzero : d = 0 := WithLp.ofLp_injective 2 hd0; rw [hzero, norm_zero] at hd; norm_num at hd
private lemma exists_unit_attains_top_eigenvalue [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) : ∃ d : EuclideanSpace ℝ ι, ‖d‖ = 1 ∧
      M *ᵥ d.ofLp = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • d.ofLp ∧
      d.ofLp ⬝ᵥ (M *ᵥ d.ofLp) = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  set idx : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  have heig : M *ᵥ (b idx).ofLp = hM.eigenvalues₀ idx • (b idx).ofLp := by
    change (M.toEuclideanLin (b idx)).ofLp = (hM.eigenvalues₀ idx • b idx).ofLp
    rw [hT.apply_eigenvectorBasis finrank_euclideanSpace idx]; rfl
  exact ⟨b idx, b.orthonormal.1 idx, heig, (hM.dotProduct_mulVec_eq_eigenvalues₀_zero_iff
    (dotProduct_self_eq_one_of_norm_eq_one (b.orthonormal.1 idx))).mpr heig⟩
private lemma sSup_pred_eq {α : Type*} {P : α → Prop} {f : α → ℝ} {M : ℝ}
    (hub : ∀ x, P x → f x ≤ M) (hatt : ∃ x, P x ∧ f x = M) :
    sSup {v : ℝ | ∃ x, P x ∧ v = f x} = M := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hatt
  exact le_antisymm (csSup_le ⟨M, x₀, hx₀, hfx₀.symm⟩ fun _ ⟨x, hx, hv⟩ ↦ hv ▸ hub x hx)
    (le_csSup ⟨M, fun _ ⟨x, hx, hv⟩ ↦ hv ▸ hub x hx⟩ ⟨x₀, hx₀, hfx₀.symm⟩)
private lemma uniform_jensen_log {α : Type*} (s : Finset α) (hs : s.Nonempty) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 < f x) : (1 / (s.card : ℝ)) * ∑ x ∈ s, Real.log (f x) ≤
      Real.log ((1 / (s.card : ℝ)) * ∑ x ∈ s, f x) := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hw : ∑ _x ∈ s, (1 / (s.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard.ne']
  simpa only [smul_eq_mul, ← Finset.mul_sum] using
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun _ _ ↦ by positivity) hw hf
private lemma sum_col_rayleigh_eq_trace {κ : Type*} [Fintype κ] (M : Matrix ι ι ℝ)
    (U : Matrix ι κ ℝ) : (∑ l : κ, (U.col l) ⬝ᵥ (M *ᵥ U.col l)) = (Uᵀ * M * U).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma tendsto_avg_range {a : ℕ → ℝ} {L : ℝ} (h : Filter.Tendsto a Filter.atTop (nhds L)) :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, a j)
      Filter.atTop (nhds L) := h.cesaro.congr fun _ ↦ by rw [one_div]
end PrivateHelpers

/-! ### 1. Differentiable Game Dynamics, Block Game Hessian & Mixed Games -/
section DifferentiableGameDynamics
variable {ι ιA ιB : Type*}
/-- Simultaneous gradient descent operator $F_{\mathrm{SGD}}(\omega) = \omega - \alpha \hat{g}$. -/
def simGameSGDOp (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ)
    (ω : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := ω - α • g ω
theorem simGameSGDOp_def (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) :
    simGameSGDOp g α = fun ω ↦ ω - α • g ω := rfl
@[simp] theorem simGameSGDOp_apply (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ)
    (ω : EuclideanSpace ℝ ι) (i : ι) : (simGameSGDOp g α ω) i = ω i - α * (g ω) i := by
  simp [simGameSGDOp_def]
/-- For $\alpha \ne 0$, fixed points of `simGameSGDOp g α` coincide with zeros of `g`. -/
theorem simGameSGDOp_eq_self_iff {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {α : ℝ}
    (hα : α ≠ 0) (ω : EuclideanSpace ℝ ι) : simGameSGDOp g α ω = ω ↔ g ω = 0 := by
  rw [simGameSGDOp_def, sub_eq_self, smul_eq_zero_iff_right hα]
/-- Two-player $2 \times 2$ block game Hessian assembling $H_{AA}, H_{AB}, H_{BA}, H_{BB}$. -/
def twoPlayerGameHessian (H_AA : Matrix ιA ιA ℝ) (H_AB : Matrix ιA ιB ℝ)
    (H_BA : Matrix ιB ιA ℝ) (H_BB : Matrix ιB ιB ℝ) : Matrix (ιA ⊕ ιB) (ιA ⊕ ιB) ℝ :=
  Matrix.fromBlocks H_AA H_AB H_BA H_BB
theorem twoPlayerGameHessian_def (H_AA : Matrix ιA ιA ℝ) (H_AB : Matrix ιA ιB ℝ)
    (H_BA : Matrix ιB ιA ℝ) (H_BB : Matrix ιB ιB ℝ) :
    twoPlayerGameHessian H_AA H_AB H_BA H_BB = Matrix.fromBlocks H_AA H_AB H_BA H_BB := rfl
/-- Jacobian $I - \alpha \hat{H}$ of the simultaneous-SGD fixed-point operator. -/
def sgdFixedPointJacobian [DecidableEq ι] (H : Matrix ι ι ℝ) (α : ℝ) : Matrix ι ι ℝ := 1 - α • H
theorem sgdFixedPointJacobian_def [DecidableEq ι] (H : Matrix ι ι ℝ) (α : ℝ) :
    sgdFixedPointJacobian H α = 1 - α • H := rfl
/-- Fréchet derivative of `simGameSGDOp g α` equals `sgdFixedPointJacobian H α`. -/
theorem hasFDerivAt_simGameSGDOp [Fintype ι] [DecidableEq ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {H : Matrix ι ι ℝ} {α : ℝ}
    {ω : EuclideanSpace ℝ ι} (hg : HasFDerivAt g H.toEuclideanLin.toContinuousLinearMap ω) :
    HasFDerivAt (simGameSGDOp g α)
      (sgdFixedPointJacobian H α).toEuclideanLin.toContinuousLinearMap ω := by
  refine ((hasFDerivAt_id ω).sub (hg.const_smul α)).congr_fderiv ?_
  ext x i; simp [sgdFixedPointJacobian_def, Matrix.toLpLin_apply]
/-- Symmetry of `H` implies symmetry of `sgdFixedPointJacobian H α`. -/
theorem isSymm_sgdFixedPointJacobian [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.IsSymm) (α : ℝ) :
    (sgdFixedPointJacobian H α).IsSymm := by
  rw [sgdFixedPointJacobian_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, hH.eq]
private lemma conj_eigenvalue_eq_of_transpose_smul [Fintype ι] {M : Matrix ι ι ℝ} {s : ℝ}
    (hM : Mᵀ = s • M) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : (M.map Complex.ofReal) *ᵥ v = μ • v) : (starRingEnd ℂ) μ = (s : ℂ) * μ := by
  set S : ℂ := ∑ i : ι, (starRingEnd ℂ) (v i) * (((M.map Complex.ofReal) *ᵥ v) i)
  have hS_eig : S = μ * ∑ i : ι, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [S, heig, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (v i)) μ, mul_assoc, Complex.conj_mul']
  have hS_conj : (starRingEnd ℂ) S = (s : ℂ) * S := by
    simp only [S, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, map_sum, map_mul,
      Complex.conj_conj, Complex.conj_ofReal]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congr_fun (congr_fun hM i) j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at hij; rw [hij]
    push_cast; ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hpos : 0 < ∑ i : ι, ‖v i‖ ^ 2 := (sq_pos_of_pos (norm_pos_iff.mpr hi₀)).trans_le
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ i₀))
  have hne : (∑ i : ι, ((‖v i‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [hS_eig, map_mul, map_sum, ← mul_assoc] at hS_conj
  simp only [Complex.conj_ofReal] at hS_conj; exact mul_right_cancel₀ hne hS_conj
/-- Every complex eigenvalue of a real symmetric matrix has zero imaginary part. -/
theorem complex_eigenvalue_im_eq_zero_of_isSymm [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (heig : (M.map Complex.ofReal) *ᵥ v = μ • v) : μ.im = 0 := by
  have h := congrArg Complex.im
    (conj_eigenvalue_eq_of_transpose_smul (s := 1) (by simp [hM.eq]) hv heig)
  simp only [Complex.conj_im, Complex.ofReal_one, one_mul] at h; linarith
private lemma complex_eigenvalue_re_eq_zero_of_transpose_eq_neg [Fintype ι] {K : Matrix ι ι ℝ}
    (hK : Kᵀ = -K) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : (K.map Complex.ofReal) *ᵥ v = μ • v) : μ.re = 0 := by
  have h := congrArg Complex.re
    (conj_eigenvalue_eq_of_transpose_smul (s := -1) (by simp [hK]) hv heig)
  simp only [Complex.conj_re, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    Complex.neg_re] at h; linarith
private lemma transpose_twoPlayerGameHessian_zeroSum (H_AB : Matrix ιA ιB ℝ) :
    (twoPlayerGameHessian (0 : Matrix ιA ιA ℝ) H_AB (-H_ABᵀ) (0 : Matrix ιB ιB ℝ))ᵀ =
      -twoPlayerGameHessian (0 : Matrix ιA ιA ℝ) H_AB (-H_ABᵀ) (0 : Matrix ιB ιB ℝ) := by
  ext i j; cases i <;> cases j <;> simp [twoPlayerGameHessian_def]
private lemma not_isSymm_twoPlayerGameHessian_zeroSum {H_AB : Matrix ιA ιB ℝ} (hAB : H_AB ≠ 0) :
    ¬ (twoPlayerGameHessian (0 : Matrix ιA ιA ℝ) H_AB (-H_ABᵀ) (0 : Matrix ιB ιB ℝ)).IsSymm := by
  intro hsymm; apply hAB; ext i j; have hij := congr_fun (congr_fun hsymm (Sum.inl i)) (Sum.inr j)
  simp only [twoPlayerGameHessian_def, Matrix.transpose_apply, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₁₂, Matrix.neg_apply] at hij; rw [Matrix.zero_apply]; linarith
/-- Any two-player zero-sum game Hessian with $H_{AB} \ne 0$ is non-symmetric, has purely imaginary
complex spectrum, and admits a nonzero purely imaginary eigenvalue $\mu = i \sigma$. -/
theorem exists_purely_imaginary_eigenvalue_twoPlayerGameHessian_zeroSum [Fintype ιA] [Fintype ιB]
    {H_AB : Matrix ιA ιB ℝ} (hAB : H_AB ≠ 0) :
    let K := twoPlayerGameHessian (0 : Matrix ιA ιA ℝ) H_AB (-H_ABᵀ) (0 : Matrix ιB ιB ℝ)
    ¬ K.IsSymm ∧
      (∀ μ : ℂ, ∀ v : ιA ⊕ ιB → ℂ, v ≠ 0 → (K.map Complex.ofReal) *ᵥ v = μ • v → μ.re = 0) ∧
      ∃ (μ : ℂ) (v : ιA ⊕ ιB → ℂ),
        v ≠ 0 ∧ μ ≠ 0 ∧ μ.re = 0 ∧ (K.map Complex.ofReal) *ᵥ v = μ • v := by
  classical
  dsimp only; refine ⟨not_isSymm_twoPlayerGameHessian_zeroSum hAB, fun _ _ hv heig ↦
    complex_eigenvalue_re_eq_zero_of_transpose_eq_neg (transpose_twoPlayerGameHessian_zeroSum H_AB)
      hv heig, ?_⟩
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, H_AB i j ≠ 0 := by by_contra! h; exact hAB (Matrix.ext h)
  have _ : Nonempty ιB := ⟨j₀⟩; have hpsd := Matrix.posSemidef_transpose_mul_self H_AB
  set hH := hpsd.isHermitian; set lam := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  obtain ⟨wb, hwb_norm, hwb_eig, -⟩ := exists_unit_attains_top_eigenvalue hH
  have hwb_eig' : (H_ABᵀ * H_AB) *ᵥ wb.ofLp = lam • wb.ofLp := hwb_eig
  have hlam_pos : 0 < lam := by
    let ej : EuclideanSpace ℝ ιB := EuclideanSpace.single j₀ 1
    have hBej : 0 < ‖H_AB.toEuclideanLin ej‖ := norm_pos_iff.mpr fun h0 ↦ hij₀ (by
      simpa [ej, Matrix.toLpLin_apply, EuclideanSpace.single] using
        congrArg (fun x : EuclideanSpace ℝ ιA ↦ x i₀) h0)
    have hup := Matrix.norm_toEuclideanLin_le_sqrt_eigenvalues₀_zero_mul_norm hpsd ej
    rw [show ‖ej‖ = 1 by simp [ej], mul_one] at hup; exact Real.sqrt_pos.mp (hBej.trans_le hup)
  set σ := Real.sqrt lam; have hσ : 0 < σ := Real.sqrt_pos.mpr hlam_pos
  let u : ιA → ℝ := σ⁻¹ • (H_AB *ᵥ wb.ofLp)
  have hu_mul : H_AB *ᵥ wb.ofLp = σ • u := by simp [u, smul_smul, mul_inv_cancel₀ hσ.ne']
  have hwu_mul : (-H_ABᵀ) *ᵥ u = (-σ) • wb.ofLp := by
    rw [show (-H_ABᵀ) *ᵥ u = -(σ⁻¹ • ((H_ABᵀ * H_AB) *ᵥ wb.ofLp)) by
      simp [u, Matrix.neg_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec], hwb_eig',
      ← Real.sq_sqrt hlam_pos.le, sq, smul_smul, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul,
      ← neg_smul]
  let v : ιA ⊕ ιB → ℂ := Sum.elim (fun a ↦ (u a : ℂ)) (fun b' ↦ Complex.I * (wb.ofLp b' : ℂ))
  have hv_ne : v ≠ 0 := by
    have hwb_ne : wb.ofLp ≠ 0 := fun h0 ↦ by
      have hz : wb = 0 := WithLp.ofLp_injective 2 h0; simp [hz] at hwb_norm
    obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hwb_ne
    exact fun hv0 ↦ hb₀ (by simpa [v] using congr_fun hv0 (Sum.inr b₀))
  refine ⟨Complex.I * (σ : ℂ), v, hv_ne,
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne'), by simp, ?_⟩
  ext x; simp only [twoPlayerGameHessian_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.map_apply, v, Pi.smul_apply, smul_eq_mul]
  cases x with
  | inl a =>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inl, Sum.elim_inr]
    rw [show ∑ y : ιB, (H_AB a y : ℂ) * (Complex.I * (wb.ofLp y : ℂ)) =
      Complex.I * (((H_AB *ᵥ wb.ofLp) a : ℝ) : ℂ) by
        simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, congr_fun hu_mul a]
    simp [mul_assoc]
  | inr b_idx =>
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl, Sum.elim_inr]
    calc ∑ y : ιA, ((-H_ABᵀ) b_idx y : ℂ) * (u y : ℂ)
        = ((((-H_ABᵀ) *ᵥ u) b_idx : ℝ) : ℂ) := by simp [Matrix.mulVec, dotProduct]
      _ = (Complex.I * Complex.I) * (σ : ℂ) * (wb.ofLp b_idx : ℂ) := by
          rw [congr_fun hwu_mul b_idx]; simp
      _ = Complex.I * (σ : ℂ) * (Complex.I * (wb.ofLp b_idx : ℂ)) := by ring
/-- Uniform strategy `(barycenter, barycenter)` is a Nash equilibrium of Matching Pennies. -/
theorem isNashEquilibrium_matchingPennies_barycenter : GameTheory.IsNashEquilibrium
    (GameTheory.zeroSumPayoff (GameTheory.matrixBilinearPayoff GameTheory.matchingPenniesMatrix))
    (GameTheory.twoPlayerProfile (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2))
      Convexity.StdSimplex.barycenter) := GameTheory.isNashEquilibrium_zeroSumPayoff_iff.mpr
  GameTheory.isSaddlePointOn_matchingPenniesMatrix_barycenter
/-- Convex-combination game objective $\tau \mathcal{L}_{\mathrm{IPD}} + (1-\tau)\mathcal{L}$. -/
def mixedGameLoss {E : Type*} [AddCommMonoid E] [Module ℝ E] (τ : ℝ) (L_ipd L_mp : E) : E :=
  τ • L_ipd + (1 - τ) • L_mp
theorem mixedGameLoss_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (τ : ℝ) (L_ipd L_mp : E) :
    mixedGameLoss τ L_ipd L_mp = τ • L_ipd + (1 - τ) • L_mp := rfl
@[simp] theorem mixedGameLoss_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (L_ipd L_mp : E) :
    mixedGameLoss 0 L_ipd L_mp = L_mp := by simp [mixedGameLoss_def]
@[simp] theorem mixedGameLoss_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (L_ipd L_mp : E) :
    mixedGameLoss 1 L_ipd L_mp = L_ipd := by simp [mixedGameLoss_def]
/-- Fréchet derivative linearity of `mixedGameLoss`. -/
theorem hasFDerivAt_mixedGameLoss [Fintype ι] [DecidableEq ι] (τ : ℝ)
    {g_ipd g_mp : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {H_ipd H_mp : Matrix ι ι ℝ}
    {ω : EuclideanSpace ℝ ι}
    (h_ipd : HasFDerivAt g_ipd H_ipd.toEuclideanLin.toContinuousLinearMap ω)
    (h_mp : HasFDerivAt g_mp H_mp.toEuclideanLin.toContinuousLinearMap ω) :
    HasFDerivAt (mixedGameLoss τ g_ipd g_mp)
      (mixedGameLoss τ H_ipd H_mp).toEuclideanLin.toContinuousLinearMap ω := by
  refine ((h_ipd.const_smul τ).add (h_mp.const_smul (1 - τ))).congr_fderiv ?_
  ext x i; simp [mixedGameLoss_def, Matrix.toLpLin_apply]
/-- Endpoint spectral dichotomy for `mixedGameLoss` at $\tau = 1$ and $\tau = 0$. -/
theorem mixedGameLoss_hessian_endpoints [Fintype ιA] [Fintype ιB]
    {H_ipd : Matrix (ιA ⊕ ιB) (ιA ⊕ ιB) ℝ} (h_ipd : H_ipd.IsSymm)
    {H_AB : Matrix ιA ιB ℝ} (hAB : H_AB ≠ 0) :
    let H_mp := twoPlayerGameHessian (0 : Matrix ιA ιA ℝ) H_AB (-H_ABᵀ) (0 : Matrix ιB ιB ℝ)
    (mixedGameLoss 1 H_ipd H_mp).IsSymm ∧ (∀ μ : ℂ, ∀ v : ιA ⊕ ιB → ℂ, v ≠ 0 →
        ((mixedGameLoss 1 H_ipd H_mp).map Complex.ofReal) *ᵥ v = μ • v → μ.im = 0) ∧
      (mixedGameLoss 0 H_ipd H_mp)ᵀ = -mixedGameLoss 0 H_ipd H_mp ∧
      ∃ (μ : ℂ) (v : ιA ⊕ ιB → ℂ), v ≠ 0 ∧ μ ≠ 0 ∧ μ.re = 0 ∧
        ((mixedGameLoss 0 H_ipd H_mp).map Complex.ofReal) *ᵥ v = μ • v := by
  dsimp only; simp only [mixedGameLoss_one, mixedGameLoss_zero]
  exact ⟨h_ipd, fun _ _ hv heig ↦ complex_eigenvalue_im_eq_zero_of_isSymm h_ipd hv heig,
    transpose_twoPlayerGameHessian_zeroSum H_AB,
    (exists_purely_imaginary_eigenvalue_twoPlayerGameHessian_zeroSum hAB).2.2⟩
end DifferentiableGameDynamics

/-! ### 2. $k$-Step Truncated Lyapunov Exponents & Multi-Direction GRR Objectives -/
section TruncatedLyapunovAndGRR
variable {ι : Type*} [Fintype ι]
/-- Single-step Lyapunov term $\gamma_j(d) = \log(d^\top J_j^\top J_j d)$. -/
noncomputable def lyapunovTerm (J : ℕ → Matrix ι ι ℝ) (j : ℕ) (d : ι → ℝ) : ℝ :=
  Real.log (d ⬝ᵥ (((J j)ᵀ * J j) *ᵥ d))
theorem lyapunovTerm_def (J : ℕ → Matrix ι ι ℝ) (j : ℕ) (d : ι → ℝ) :
    lyapunovTerm J j d = Real.log (d ⬝ᵥ (((J j)ᵀ * J j) *ᵥ d)) := rfl
/-- On `EuclideanSpace ℝ ι`, `lyapunovTerm J j d.ofLp` equals $\log(\|J_j d\|_2^2)$. -/
theorem lyapunovTerm_eq_log_norm_sq [DecidableEq ι] (J : ℕ → Matrix ι ι ℝ) (j : ℕ)
    (d : EuclideanSpace ℝ ι) : lyapunovTerm J j d.ofLp = Real.log (‖(J j).toEuclideanLin d‖ ^ 2) :=
  by
  rw [lyapunovTerm_def, dotProduct_transpose_mul_self_mulVec, EuclideanSpace.norm_sq_eq]
  simp [Matrix.toLpLin_apply, dotProduct, sq]
/-- Truncated $k$-step Lyapunov exponent $\hat{\lambda}_k(d)$ (`lyapunov_eq:lyap_calc2`). -/
noncomputable def truncatedLyapunovExp (J : ℕ → Matrix ι ι ℝ) (k : ℕ) (d : ι → ℝ) : ℝ :=
  (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, lyapunovTerm J j d
theorem truncatedLyapunovExp_def (J : ℕ → Matrix ι ι ℝ) (k : ℕ) (d : ι → ℝ) :
    truncatedLyapunovExp J k d = (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, lyapunovTerm J j d := rfl
@[simp] theorem truncatedLyapunovExp_one (J : ℕ → Matrix ι ι ℝ) (d : ι → ℝ) :
    truncatedLyapunovExp J 1 d = lyapunovTerm J 0 d := by simp [truncatedLyapunovExp_def]
/-- Maximal $k$-step truncated Lyapunov exponent $\hat{\lambda}_k^{\max}$. -/
noncomputable def maxTruncatedLyapunovExp (J : ℕ → Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ d : EuclideanSpace ℝ ι, ‖d‖ = 1 ∧ v = truncatedLyapunovExp J k d.ofLp}
theorem maxTruncatedLyapunovExp_def (J : ℕ → Matrix ι ι ℝ) (k : ℕ) : maxTruncatedLyapunovExp J k =
    sSup {v : ℝ | ∃ d : EuclideanSpace ℝ ι, ‖d‖ = 1 ∧ v = truncatedLyapunovExp J k d.ofLp} := rfl
/-- Averaged Gram Jacobian $J^\dagger = \frac{1}{k}\sum_{j=0}^{k-1} J_j^\top J_j$. -/
noncomputable def avgGramJacobian (J : ℕ → Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  (1 / (k : ℝ)) • ∑ j ∈ Finset.range k, (J j)ᵀ * J j
theorem avgGramJacobian_def (J : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    avgGramJacobian J k = (1 / (k : ℝ)) • ∑ j ∈ Finset.range k, (J j)ᵀ * J j := rfl
@[simp] theorem avgGramJacobian_one (J : ℕ → Matrix ι ι ℝ) : avgGramJacobian J 1 = (J 0)ᵀ * J 0 :=
  by simp [avgGramJacobian_def]
/-- `avgGramJacobian J k` is positive semidefinite for every $k$. -/
theorem posSemidef_avgGramJacobian (J : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    (avgGramJacobian J k).PosSemidef := by
  rw [avgGramJacobian_def]; refine (?_ : (∑ j ∈ Finset.range k, (J j)ᵀ * J j).PosSemidef).smul
    (by positivity); induction k with
  | zero => simpa using Matrix.PosSemidef.zero
  | succ m ih => rw [Finset.sum_range_succ]; exact ih.add (Matrix.posSemidef_transpose_mul_self _)
/-- `avgGramJacobian J k` is real symmetric (`IsHermitian`) for every $k$. -/
theorem isHermitian_avgGramJacobian (J : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    (avgGramJacobian J k).IsHermitian := (posSemidef_avgGramJacobian J k).isHermitian
/-- Nonnegativity of eigenvalues of `avgGramJacobian J k` implies $|\lambda| = \lambda$. -/
theorem abs_eigenvalues₀_avgGramJacobian [DecidableEq ι] (J : ℕ → Matrix ι ι ℝ) (k : ℕ)
    (i : Fin (Fintype.card ι)) : |(isHermitian_avgGramJacobian J k).eigenvalues₀ i| =
      (isHermitian_avgGramJacobian J k).eigenvalues₀ i :=
  abs_of_nonneg ((posSemidef_avgGramJacobian J k).eigenvalues₀_nonneg i)
/-- Single-direction GRR starting-point loss $-\hat{\lambda}_k^{\max}$ (`lyapunov_eq:1d_obj`). -/
noncomputable def grrStartLossOne (J : ℕ → Matrix ι ι ℝ) (k : ℕ) : ℝ := -maxTruncatedLyapunovExp J k
theorem grrStartLossOne_def (J : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    grrStartLossOne J k = -maxTruncatedLyapunovExp J k := rfl
/-- Multi-direction additive Stiefel GRR starting-point loss (`lyapunov_eq:constraint`). -/
noncomputable def grrStartLossSum (J : ℕ → Matrix ι ι ℝ) (k n : ℕ) : ℝ :=
  -sSup {v : ℝ | ∃ U ∈ Matrix.stiefelMatrixSet ι (Fin n),
    v = ∑ l : Fin n, truncatedLyapunovExp J k (U.col l)}
theorem grrStartLossSum_def (J : ℕ → Matrix ι ι ℝ) (k n : ℕ) : grrStartLossSum J k n =
    -sSup {v : ℝ | ∃ U ∈ Matrix.stiefelMatrixSet ι (Fin n),
      v = ∑ l : Fin n, truncatedLyapunovExp J k (U.col l)} := rfl
/-- Multi-direction worst-direction Stiefel GRR starting-point loss. -/
noncomputable def grrStartLossMin (J : ℕ → Matrix ι ι ℝ) (k n : ℕ) [NeZero n] : ℝ :=
  -sSup {v : ℝ | ∃ U ∈ Matrix.stiefelMatrixSet ι (Fin n),
    v = Finset.univ.inf' Finset.univ_nonempty (fun l : Fin n ↦ truncatedLyapunovExp J k (U.col l))}
theorem grrStartLossMin_def (J : ℕ → Matrix ι ι ℝ) (k n : ℕ) [NeZero n] : grrStartLossMin J k n =
    -sSup {v : ℝ | ∃ U ∈ Matrix.stiefelMatrixSet ι (Fin n),
      v = Finset.univ.inf' Finset.univ_nonempty
        (fun l : Fin n ↦ truncatedLyapunovExp J k (U.col l))} := rfl
private lemma norm_col_eq_one_of_mem_stiefel {κ : Type*} [DecidableEq κ] {U : Matrix ι κ ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet ι κ) (l : κ) :
    ‖(WithLp.toLp 2 (U.col l) : EuclideanSpace ℝ ι)‖ = 1 := by
  have hgram := congr_fun (congr_fun
    (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hU)) l) l
  have hsq : ‖(WithLp.toLp 2 (U.col l) : EuclideanSpace ℝ ι)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simpa [Matrix.mul_apply, Matrix.one_apply, sq] using hgram
  nlinarith [norm_nonneg (WithLp.toLp 2 (U.col l) : EuclideanSpace ℝ ι)]
/-- For $n = 1$, `grrStartLossSum` and `grrStartLossMin` both equal `grrStartLossOne`. -/
theorem grrStartLoss_one_direction_eq (J : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    grrStartLossSum J k 1 = grrStartLossOne J k ∧ grrStartLossMin J k 1 = grrStartLossOne J k := by
  have hset_sum : {v : ℝ | ∃ U ∈ Matrix.stiefelMatrixSet ι (Fin 1),
      v = ∑ l : Fin 1, truncatedLyapunovExp J k (U.col l)} =
      {v : ℝ | ∃ d : EuclideanSpace ℝ ι, ‖d‖ = 1 ∧ v = truncatedLyapunovExp J k d.ofLp} := by
    ext v; simp only [Set.mem_ofPred_eq, Fin.sum_univ_one]
    refine ⟨fun ⟨U, hU, hv⟩ ↦ ⟨WithLp.toLp 2 (U.col 0), norm_col_eq_one_of_mem_stiefel hU 0, hv⟩,
      fun ⟨d, hd, hv⟩ ↦ ⟨Matrix.of fun i _ ↦ d.ofLp i, ?_, hv⟩⟩
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]; ext a b
    fin_cases a; fin_cases b
    simpa [Matrix.mul_apply, dotProduct] using dotProduct_self_eq_one_of_norm_eq_one hd
  have hset_min : {v : ℝ | ∃ U ∈ Matrix.stiefelMatrixSet ι (Fin 1), v = Finset.univ.inf'
      Finset.univ_nonempty (fun l : Fin 1 ↦ truncatedLyapunovExp J k (U.col l))} =
      {v : ℝ | ∃ U ∈ Matrix.stiefelMatrixSet ι (Fin 1),
        v = ∑ l : Fin 1, truncatedLyapunovExp J k (U.col l)} := by ext v; simp
  rw [grrStartLossSum_def, grrStartLossMin_def, grrStartLossOne_def, maxTruncatedLyapunovExp_def,
    hset_min, hset_sum]; exact ⟨rfl, rfl⟩
end TruncatedLyapunovAndGRR

/-! ### 3. Sharp Spectral Theorems, Jensen Bounds & Ridge Rider Correspondence -/
section SharpSpectralBoundsAndRRCorrespondence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- **Rayleigh variational formula**: $\sup_{\|d\|_2 = 1} d^\top J^\dagger d =
\lambda_{\max}(J^\dagger)$. -/
theorem rayleigh_max_avgGramJacobian_eq_top_eigenvalue [Nonempty ι] (J : ℕ → Matrix ι ι ℝ)
    (k : ℕ) : sSup {v : ℝ | ∃ d : EuclideanSpace ℝ ι,
      ‖d‖ = 1 ∧ v = d.ofLp ⬝ᵥ (avgGramJacobian J k *ᵥ d.ofLp)} =
    (isHermitian_avgGramJacobian J k).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  set hM := isHermitian_avgGramJacobian J k
  obtain ⟨d₀, hd₀_norm, _, hd₀_quad⟩ := exists_unit_attains_top_eigenvalue hM
  refine sSup_pred_eq (fun _ hd ↦ ?_) ⟨d₀, hd₀_norm, hd₀_quad⟩
  exact hM.dotProduct_mulVec_le_eigenvalues₀_zero (dotProduct_self_eq_one_of_norm_eq_one hd)
/-- **Exact $k = 1$ formula**: when $J_0$ is nonsingular, $\hat{\lambda}_1^{\max} =
\log \lambda_{\max}(J^\dagger)$. -/
theorem maxTruncatedLyapunovExp_one_eq_log_top_eigenvalue [Nonempty ι] {J : ℕ → Matrix ι ι ℝ}
    (hJ0 : IsUnit (J 0).det) : maxTruncatedLyapunovExp J 1 =
      Real.log ((isHermitian_avgGramJacobian J 1).eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  set hM := isHermitian_avgGramJacobian J 1
  obtain ⟨d₀, hd₀_norm, _, hd₀_quad⟩ := exists_unit_attains_top_eigenvalue hM
  rw [maxTruncatedLyapunovExp_def]; refine sSup_pred_eq (fun d hd ↦ ?_) ⟨d₀, hd₀_norm, ?_⟩
  · rw [truncatedLyapunovExp_one, lyapunovTerm_def, ← avgGramJacobian_one]
    have hpos : 0 < d.ofLp ⬝ᵥ (avgGramJacobian J 1 *ᵥ d.ofLp) := by
      rw [avgGramJacobian_one]
      exact gram_quad_pos_of_mulVec_ne_zero (mulVec_ne_zero_of_isUnit_det hJ0 hd)
    exact Real.log_le_log hpos
      (hM.dotProduct_mulVec_le_eigenvalues₀_zero (dotProduct_self_eq_one_of_norm_eq_one hd))
  · rw [truncatedLyapunovExp_one, lyapunovTerm_def, ← avgGramJacobian_one, hd₀_quad]
private lemma eigenvalues₀_congr_matrix {A B : Matrix ι ι ℝ} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl
/-- **Exact constant-Jacobian formula**: for $k \ge 1$ and constant nonsingular $J_j = J_0$,
$\hat{\lambda}_k^{\max} = \log \lambda_{\max}(J^\dagger) = \log \lambda_{\max}(J_0^\top J_0)$. -/
theorem maxTruncatedLyapunovExp_const_eq_log_top_eigenvalue [Nonempty ι] {J : ℕ → Matrix ι ι ℝ}
    {J₀ : Matrix ι ι ℝ} {k : ℕ} (hk : 1 ≤ k) (hconst : ∀ j < k, J j = J₀) (hJ₀ : IsUnit J₀.det) :
    maxTruncatedLyapunovExp J k =
        Real.log ((isHermitian_avgGramJacobian J k).eigenvalues₀ ⟨0, Fintype.card_pos⟩) ∧
      maxTruncatedLyapunovExp J k = Real.log
        ((Matrix.posSemidef_transpose_mul_self J₀).isHermitian.eigenvalues₀
          ⟨0, Fintype.card_pos⟩) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); let Jc : ℕ → _ := fun _ ↦ J₀
  have htrunc : ∀ d : ι → ℝ, truncatedLyapunovExp J k d = truncatedLyapunovExp Jc 1 d := fun d ↦ by
    have hsum : ∑ j ∈ Finset.range k, lyapunovTerm J j d =
        ∑ _ ∈ Finset.range k, lyapunovTerm Jc 0 d := Finset.sum_congr rfl fun j hj ↦ by
      simp only [lyapunovTerm_def, Jc, hconst j (Finset.mem_range.mp hj)]
    rw [truncatedLyapunovExp_def, truncatedLyapunovExp_one, hsum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hk_ne, one_mul]
  have havg : avgGramJacobian J k = J₀ᵀ * J₀ := by
    have hsum : ∑ j ∈ Finset.range k, (J j)ᵀ * J j = ∑ _ ∈ Finset.range k, J₀ᵀ * J₀ :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hconst j (Finset.mem_range.mp hj)]
    rw [avgGramJacobian_def, hsum, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, one_div_mul_cancel hk_ne, one_smul]
  rw [show maxTruncatedLyapunovExp J k = maxTruncatedLyapunovExp Jc 1 by
      simp only [maxTruncatedLyapunovExp_def, htrunc],
    maxTruncatedLyapunovExp_one_eq_log_top_eigenvalue (J := Jc) hJ₀,
    eigenvalues₀_congr_matrix havg _ (Matrix.posSemidef_transpose_mul_self J₀).isHermitian,
    eigenvalues₀_congr_matrix (avgGramJacobian_one Jc) _
      (Matrix.posSemidef_transpose_mul_self J₀).isHermitian]; exact ⟨rfl, rfl⟩
/-- **Pointwise Jensen upper bound**: for $k \ge 1$ and unit $d$ with $J_j d \ne 0$ ($j < k$),
$\hat{\lambda}_k(d) \le \log(d^\top J^\dagger d) \le \log \lambda_{\max}(J^\dagger)$. -/
theorem truncatedLyapunovExp_le_log_rayleigh [Nonempty ι] {J : ℕ → Matrix ι ι ℝ} {k : ℕ}
    (hk : 1 ≤ k) {d : EuclideanSpace ℝ ι} (hd : ‖d‖ = 1) (hne : ∀ j < k, J j *ᵥ d.ofLp ≠ 0) :
    truncatedLyapunovExp J k d.ofLp ≤ Real.log (d.ofLp ⬝ᵥ (avgGramJacobian J k *ᵥ d.ofLp)) ∧
      Real.log (d.ofLp ⬝ᵥ (avgGramJacobian J k *ᵥ d.ofLp)) ≤
        Real.log ((isHermitian_avgGramJacobian J k).eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  have hne_s : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hp_pos : ∀ j ∈ Finset.range k, 0 < d.ofLp ⬝ᵥ (((J j)ᵀ * J j) *ᵥ d.ofLp) := fun j hj ↦
    gram_quad_pos_of_mulVec_ne_zero (hne j (Finset.mem_range.mp hj))
  have hjensen := uniform_jensen_log (Finset.range k) hne_s hp_pos
  simp only [Finset.card_range] at hjensen
  have hrhs_arg : (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, d.ofLp ⬝ᵥ (((J j)ᵀ * J j) *ᵥ d.ofLp) =
      d.ofLp ⬝ᵥ (avgGramJacobian J k *ᵥ d.ofLp) := by
    simp [avgGramJacobian_def, Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec,
      dotProduct_sum]
  simp_rw [← lyapunovTerm_def, ← truncatedLyapunovExp_def, hrhs_arg] at hjensen
  have havg_pos : 0 < d.ofLp ⬝ᵥ (avgGramJacobian J k *ᵥ d.ofLp) :=
    hrhs_arg ▸ mul_pos (by positivity) (Finset.sum_pos hp_pos hne_s)
  have hray := ((isHermitian_avgGramJacobian J k).rayleigh_sandwich_toEuclideanLin d).2
  rw [show ⟪d, (avgGramJacobian J k).toEuclideanLin d⟫_ℝ =
      d.ofLp ⬝ᵥ (avgGramJacobian J k *ᵥ d.ofLp) by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm], hd, one_pow,
    mul_one] at hray; exact ⟨hjensen, Real.log_le_log havg_pos hray⟩
/-- **Sharp Jensen upper bound**: for $k \ge 1$ and nonsingular $J_0, \dots, J_{k-1}$,
$\hat{\lambda}_k^{\max} \le \log \lambda_{\max}(J^\dagger)$. -/
theorem maxTruncatedLyapunovExp_le_log_top_eigenvalue [Nonempty ι] {J : ℕ → Matrix ι ι ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hdet : ∀ j < k, IsUnit (J j).det) : maxTruncatedLyapunovExp J k ≤
      Real.log ((isHermitian_avgGramJacobian J k).eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rw [maxTruncatedLyapunovExp_def]
  refine csSup_le ⟨_, EuclideanSpace.single i₀ 1, by simp, rfl⟩ fun _ ⟨d, hd, hv⟩ ↦ hv ▸ ?_
  have hbds := truncatedLyapunovExp_le_log_rayleigh hk hd
    (fun j hj ↦ mulVec_ne_zero_of_isUnit_det (hdet j hj) hd); exact hbds.1.trans hbds.2
/-- **Single-direction lower bound and per-step spectral upper bound** (`main.tex`, L477–478). -/
theorem truncatedLyapunovExp_stepwise_bounds [Nonempty ι] {J : ℕ → Matrix ι ι ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hdet : ∀ j < k, IsUnit (J j).det) {d₀ : EuclideanSpace ℝ ι} (hd₀ : ‖d₀‖ = 1) :
    truncatedLyapunovExp J k d₀.ofLp ≤ maxTruncatedLyapunovExp J k ∧
      maxTruncatedLyapunovExp J k ≤ (1 / (k : ℝ)) * ∑ j ∈ Finset.range k,
        Real.log ((Matrix.posSemidef_transpose_mul_self (J j)).isHermitian.eigenvalues₀
          ⟨0, Fintype.card_pos⟩) := by
  set B : ℝ := (1 / (k : ℝ)) * ∑ j ∈ Finset.range k,
    Real.log ((Matrix.posSemidef_transpose_mul_self (J j)).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩)
  have hup_pt : ∀ d : EuclideanSpace ℝ ι, ‖d‖ = 1 → truncatedLyapunovExp J k d.ofLp ≤ B := by
    intro d hd; rw [truncatedLyapunovExp_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
    rw [lyapunovTerm_def]; have hHj := (Matrix.posSemidef_transpose_mul_self (J j)).isHermitian
    exact Real.log_le_log (gram_quad_pos_of_mulVec_ne_zero
        (mulVec_ne_zero_of_isUnit_det (hdet j (Finset.mem_range.mp hj)) hd))
      (hHj.dotProduct_mulVec_le_eigenvalues₀_zero (dotProduct_self_eq_one_of_norm_eq_one hd))
  rw [maxTruncatedLyapunovExp_def]
  exact ⟨le_csSup ⟨B, fun _ ⟨d, hd, hv⟩ ↦ hv ▸ hup_pt d hd⟩ ⟨d₀, hd₀, rfl⟩,
    csSup_le ⟨_, d₀, hd₀, rfl⟩ fun _ ⟨d, hd, hv⟩ ↦ hv ▸ hup_pt d hd⟩
/-- **Asymptotic fixed-point tightness as $k \to \infty$**: if nonsingular step Jacobians $J_j$
converge to a nonsingular $J_*$, $\hat{\lambda}_k^{\max} \to \log \lambda_{\max}(J_*^\top J_*)$. -/
theorem tendsto_maxTruncatedLyapunovExp_at_fixedPoint [Nonempty ι] {J : ℕ → Matrix ι ι ℝ}
    {JStar : Matrix ι ι ℝ} (hdet : ∀ j, IsUnit (J j).det) (hStar : IsUnit JStar.det)
    (hlim : Filter.Tendsto J Filter.atTop (nhds JStar)) :
    Filter.Tendsto (maxTruncatedLyapunovExp J) Filter.atTop (nhds (Real.log
      ((Matrix.posSemidef_transpose_mul_self JStar).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩))) := by
  let hHStar := (Matrix.posSemidef_transpose_mul_self JStar).isHermitian
  set idx : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  set lamStar : ℝ := hHStar.eigenvalues₀ idx
  obtain ⟨dStar, hdStar_norm, _, hdStar_quad⟩ := exists_unit_attains_top_eigenvalue hHStar
  have hdStar_quad' : dStar.ofLp ⬝ᵥ ((JStarᵀ * JStar) *ᵥ dStar.ofLp) = lamStar := hdStar_quad
  have hlamStar_pos : 0 < lamStar := hdStar_quad' ▸
    gram_quad_pos_of_mulVec_ne_zero (mulVec_ne_zero_of_isUnit_det hStar hdStar_norm)
  have hcont_gram : Continuous (fun M : Matrix ι ι ℝ ↦ Mᵀ * M) := by fun_prop
  have hquad_cont : Continuous (fun M : Matrix ι ι ℝ ↦ dStar.ofLp ⬝ᵥ (M *ᵥ dStar.ofLp)) := by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hq_lim : Filter.Tendsto (fun j ↦ dStar.ofLp ⬝ᵥ (((J j)ᵀ * J j) *ᵥ dStar.ofLp))
      Filter.atTop (nhds lamStar) := by
    rw [← hdStar_quad']; exact (hquad_cont.tendsto _).comp ((hcont_gram.tendsto JStar).comp hlim)
  have heig_lim : Filter.Tendsto
      (fun j ↦ (Matrix.posSemidef_transpose_mul_self (J j)).isHermitian.eigenvalues₀ idx)
      Filter.atTop (nhds lamStar) :=
    (((continuous_apply idx).comp Matrix.continuous_eigenvalues₀ |>.comp
      (hcont_gram.subtype_mk fun M ↦ (Matrix.posSemidef_transpose_mul_self M).isHermitian)).tendsto
      JStar).comp hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_avg_range ((Real.continuousAt_log hlamStar_pos.ne').tendsto.comp hq_lim))
    (tendsto_avg_range ((Real.continuousAt_log hlamStar_pos.ne').tendsto.comp heig_lim)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact (truncatedLyapunovExp_stepwise_bounds hk (fun j _ ↦ hdet j) hdStar_norm).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact (truncatedLyapunovExp_stepwise_bounds hk (fun j _ ↦ hdet j) hdStar_norm).2
/-- **Ky Fan variational formula for `avgGramJacobian`** over Stiefel frames ($n \le |\iota|$). -/
theorem kyFan_rayleigh_sum_avgGramJacobian (J : ℕ → Matrix ι ι ℝ) (k : ℕ) {n : ℕ}
    (hn : n ≤ Fintype.card ι) : sSup {v : ℝ | ∃ U ∈ Matrix.stiefelMatrixSet ι (Fin n),
      v = ∑ l : Fin n, (U.col l) ⬝ᵥ (avgGramJacobian J k *ᵥ U.col l)} =
    ∑ l : Fin n, (isHermitian_avgGramJacobian J k).eigenvalues₀ (Fin.castLE hn l) := by
  set hM := isHermitian_avgGramJacobian J k
  obtain ⟨U₀, hU₀, htr₀⟩ := hM.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀ hn
  refine sSup_pred_eq (fun U hU ↦ ?_) ⟨U₀, hU₀, ?_⟩
  · rw [sum_col_rayleigh_eq_trace]; exact hM.trace_transpose_mul_le_sum_eigenvalues₀ hn hU
  · rw [sum_col_rayleigh_eq_trace, htr₀]
/-- **Sharp Ky Fan–Jensen lower bound on `grrStartLossSum`** ($k \ge 1, 1 \le n \le |\iota|$). -/
theorem grrStartLossSum_ge_neg_mul_log_avg_top_eigenvalues {J : ℕ → Matrix ι ι ℝ} {k n : ℕ}
    [NeZero n] (hk : 1 ≤ k) (hn : n ≤ Fintype.card ι) (hdet : ∀ j < k, IsUnit (J j).det) :
    -(n : ℝ) * Real.log ((1 / (n : ℝ)) *
      ∑ l : Fin n, (isHermitian_avgGramJacobian J k).eigenvalues₀ (Fin.castLE hn l)) ≤
      grrStartLossSum J k n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le (NeZero.pos n) hn)
  set hM := isHermitian_avgGramJacobian J k
  set topAvg := (1 / (n : ℝ)) * ∑ l : Fin n, hM.eigenvalues₀ (Fin.castLE hn l)
  obtain ⟨U₀, hU₀, -⟩ := hM.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀ hn
  have hframe_le : ∀ U ∈ Matrix.stiefelMatrixSet ι (Fin n),
      ∑ l : Fin n, truncatedLyapunovExp J k (U.col l) ≤ (n : ℝ) * Real.log topAvg := fun U hU ↦ by
    let q : Fin n → ℝ := fun l ↦ (U.col l) ⬝ᵥ (avgGramJacobian J k *ᵥ U.col l)
    have hcol := norm_col_eq_one_of_mem_stiefel hU
    have hq_pos : ∀ l ∈ (Finset.univ : Finset (Fin n)), 0 < q l := fun l _ ↦ by
      simp only [q, avgGramJacobian_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.sum_mulVec, dotProduct_sum]
      exact mul_pos (by positivity) (Finset.sum_pos (fun j hj ↦ gram_quad_pos_of_mulVec_ne_zero
          (mulVec_ne_zero_of_isUnit_det (hdet j (Finset.mem_range.mp hj)) (hcol l)))
        (Finset.nonempty_range_iff.mpr (by omega)))
    have hstep1 : ∑ l : Fin n, truncatedLyapunovExp J k (U.col l) ≤ ∑ l : Fin n, Real.log (q l) :=
      Finset.sum_le_sum fun l _ ↦ (truncatedLyapunovExp_le_log_rayleigh hk (hcol l)
        (fun j hj ↦ mulVec_ne_zero_of_isUnit_det (hdet j hj) (hcol l))).1
    have hj := uniform_jensen_log (Finset.univ : Finset (Fin n)) Finset.univ_nonempty hq_pos
    simp only [Finset.card_univ, Fintype.card_fin] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hn_pos.le
    rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
    have hky : ∑ l : Fin n, q l ≤ ∑ l : Fin n, hM.eigenvalues₀ (Fin.castLE hn l) := by
      rw [show (∑ l : Fin n, q l) = (Uᵀ * avgGramJacobian J k * U).trace from
        sum_col_rayleigh_eq_trace _ U]; exact hM.trace_transpose_mul_le_sum_eigenvalues₀ hn hU
    exact hstep1.trans (hmul.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
      (mul_pos (by positivity) (Finset.sum_pos hq_pos Finset.univ_nonempty))
      (mul_le_mul_of_nonneg_left hky (by positivity))) hn_pos.le))
  rw [grrStartLossSum_def]
  have hsup := csSup_le (s := {v : ℝ | ∃ U ∈ Matrix.stiefelMatrixSet ι (Fin n),
    v = ∑ l : Fin n, truncatedLyapunovExp J k (U.col l)}) ⟨_, U₀, hU₀, rfl⟩
    fun _ ⟨U, hU, hv⟩ ↦ hv ▸ hframe_le U hU; linarith
/-- **Ridge Rider SGD eigenvector correspondence** (`lyapunov_sec:grr`, line 600). -/
theorem ridgeRider_sgd_eigenvector_correspondence [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) {α : ℝ} (hα : 0 < α)
    (hle : ∀ i : Fin (Fintype.card ι), α * hH.eigenvaluesInc i ≤ 1) :
    let J_sgd := sgdFixedPointJacobian H α
    let hGram := (Matrix.posSemidef_transpose_mul_self J_sgd).isHermitian
    let idx0 : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    (∀ i : Fin (Fintype.card ι), hGram.eigenvalues₀ i = (1 - α * hH.eigenvaluesInc i) ^ 2) ∧
      hGram.eigenvalues₀ idx0 = (1 - α * hH.eigenvaluesInc idx0) ^ 2 ∧
      hH.eigenvaluesInc idx0 =
        Matrix.maxMinFunctional (Matrix.rayleighQuotient H) (Fintype.card ι) ∧
      ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ H *ᵥ u.ofLp = hH.eigenvaluesInc idx0 • u.ofLp ∧
        Matrix.rayleighQuotient H u.ofLp = hH.eigenvaluesInc idx0 ∧
        (J_sgdᵀ * J_sgd) *ᵥ u.ofLp = hGram.eigenvalues₀ idx0 • u.ofLp := by
  dsimp only; let J_sgd := sgdFixedPointJacobian H α
  let hGram := (Matrix.posSemidef_transpose_mul_self J_sgd).isHermitian
  set idx0 : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  have hH_symm : Hᵀ = H := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  have hJ_symm : J_sgdᵀ = J_sgd := by simp [J_sgd, sgdFixedPointJacobian_def, hH_symm]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  let μ : Fin (Fintype.card ι) → ℝ := fun i ↦ (1 - α * hH.eigenvaluesInc i) ^ 2
  have hμ_anti : Antitone μ := fun i j hij ↦
    pow_le_pow_left₀ (by linarith [hle j]) (by nlinarith [hα, hH.eigenvaluesInc_mono hij]) 2
  have hw_H : ∀ i : Fin (Fintype.card ι), H *ᵥ (w i).ofLp = hH.eigenvaluesInc i • (w i).ofLp := by
    intro i
    rw [show w i = (hT.eigenvectorBasis finrank_euclideanSpace) i.rev by simp [w],
      hH.eigenvaluesInc_def]
    change (H.toEuclideanLin ((hT.eigenvectorBasis finrank_euclideanSpace) i.rev)).ofLp =
      (hH.eigenvalues₀ i.rev • (hT.eigenvectorBasis finrank_euclideanSpace) i.rev).ofLp
    rw [hT.apply_eigenvectorBasis finrank_euclideanSpace i.rev]; rfl
  have hw_J : ∀ i : Fin (Fintype.card ι),
      J_sgd.toEuclideanLin (w i) = (1 - α * hH.eigenvaluesInc i) • w i := fun i ↦ by
    ext a; have ha := congr_fun (hw_H i) a
    simp only [J_sgd, sgdFixedPointJacobian_def, Matrix.toLpLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, PiLp.toLp_apply, Pi.sub_apply, Pi.smul_apply,
      PiLp.smul_apply, smul_eq_mul] at ha ⊢; rw [ha]; ring
  have hw_gram : ∀ i : Fin (Fintype.card ι),
      (J_sgdᵀ * J_sgd).toEuclideanLin (w i) = μ i • w i := fun i ↦ by
    rw [show (J_sgdᵀ * J_sgd).toEuclideanLin (w i) =
        J_sgd.toEuclideanLin (J_sgd.toEuclideanLin (w i)) by
      rw [hJ_symm, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply],
      hw_J i, map_smul, hw_J i, smul_smul, ← sq]
  have heig_all : ∀ i : Fin (Fintype.card ι), hGram.eigenvalues₀ i = μ i := fun i ↦
    congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hGram) finrank_euclideanSpace w hμ_anti hw_gram) i
  let u : EuclideanSpace ℝ ι := w idx0; have hu_norm : ‖u‖ = 1 := w.orthonormal.1 idx0
  have hu_ray : Matrix.rayleighQuotient H u.ofLp = hH.eigenvaluesInc idx0 := by
    rw [Matrix.rayleighQuotient_def, hw_H idx0, dotProduct_smul,
      dotProduct_self_eq_one_of_norm_eq_one hu_norm, smul_eq_mul, mul_one, div_one]
  have hu_gram : (J_sgdᵀ * J_sgd) *ᵥ u.ofLp = hGram.eigenvalues₀ idx0 • u.ofLp := by
    change ((J_sgdᵀ * J_sgd).toEuclideanLin u).ofLp = (hGram.eigenvalues₀ idx0 • u).ofLp
    rw [hw_gram idx0, heig_all idx0]
  exact ⟨heig_all, heig_all idx0, by simpa [idx0] using hH.eigenvaluesInc_eq_maxMinFunctional idx0,
    u, hu_norm, hw_H idx0, hu_ray, hu_gram⟩
end SharpSpectralBoundsAndRRCorrespondence

/-! ### 4. Statement Discrepancy Counterexamples for `lyapunov_eq:jac_sum` -/
section StatementDiscrepancyCounterexamples
private lemma eigenvalues₀_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.IsHermitian) :
    hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = M 0 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hbds := hM.rayleigh_sandwich_toEuclideanLin e₀
  simp only [show ‖e₀‖ = 1 by simp [e₀], one_pow, mul_one, show ⟪e₀, M.toEuclideanLin e₀⟫_ℝ = M 0 0
    by simp [e₀, PiLp.inner_apply, Matrix.toLpLin_apply]] at hbds
  have hidx : (⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 1))) = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl
  rw [hidx] at hbds; exact le_antisymm hbds.1 hbds.2
private lemma fin_one_gram_eval (c : ℝ) {d : EuclideanSpace ℝ (Fin 1)} (hd : ‖d‖ = 1) :
    d.ofLp ⬝ᵥ (((Matrix.of fun _ _ : Fin 1 ↦ c)ᵀ * Matrix.of fun _ _ : Fin 1 ↦ c) *ᵥ d.ofLp) =
      c ^ 2 := by
  have hd_sq : d.ofLp 0 * d.ofLp 0 = 1 := by
    simpa [Fin.sum_univ_one, dotProduct] using dotProduct_self_eq_one_of_norm_eq_one hd
  simp only [dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply]; nlinarith [hd_sq]
/-- **Counterexample 1 (`k = 1`, omitted `Real.log` in `lyapunov_eq:jac_sum`)**. -/
theorem lyapunov_jac_sum_omitted_log_counterexample :
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun ω ↦ (1 / 2 : ℝ) • ω
    let H : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let J : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ sgdFixedPointJacobian H 1
    (∀ ω : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (simGameSGDOp g 1) (J 0).toEuclideanLin.toContinuousLinearMap ω) ∧
      IsUnit (J 0).det ∧ maxTruncatedLyapunovExp J 1 = Real.log (1 / 4) ∧ Real.log (1 / 4) < 0 ∧
      (isHermitian_avgGramJacobian J 1).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 / 4 ∧
      maxTruncatedLyapunovExp J 1 ≠
        |(isHermitian_avgGramJacobian J 1).eigenvalues₀ ⟨0, Fintype.card_pos⟩| := by
  intro g H J; have hJ0 : J 0 = (1 / 2 : ℝ) • 1 := by
    ext a b; fin_cases a; fin_cases b; simp [J, H, sgdFixedPointJacobian_def]; norm_num
  have hfderiv : ∀ ω, HasFDerivAt (simGameSGDOp g 1)
      (J 0).toEuclideanLin.toContinuousLinearMap ω := fun ω ↦ by
    refine hasFDerivAt_simGameSGDOp (((hasFDerivAt_id ω).const_smul (1 / 2 : ℝ)).congr_fderiv ?_)
    ext x i; fin_cases i; simp [H]
  have hdet : IsUnit (J 0).det := by
    rw [hJ0, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have heig : (isHermitian_avgGramJacobian J 1).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 / 4 := by
    rw [eigenvalues₀_fin_one, avgGramJacobian_one, hJ0]; simp [Matrix.mul_apply]; norm_num
  have hmax : maxTruncatedLyapunovExp J 1 = Real.log (1 / 4) := by
    rw [maxTruncatedLyapunovExp_one_eq_log_top_eigenvalue hdet, heig]
  refine ⟨hfderiv, hdet, hmax, Real.log_neg (by norm_num) (by norm_num), heig, ?_⟩
  rw [hmax, abs_eigenvalues₀_avgGramJacobian, heig]
  linarith [Real.log_neg (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)]
/-- **Counterexample 2 (`k = 2`, strict Jensen gap even with `Real.log` restored)**. -/
theorem lyapunov_jac_sum_jensen_strict_counterexample :
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ WithLp.toLp 2 (fun i ↦ (ω.ofLp i) ^ 2 / 2)
    let ω₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let F := simGameSGDOp g (1 / 2)
    let H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun ω ↦ Matrix.of (fun _ _ ↦ ω.ofLp 0)
    let J : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ sgdFixedPointJacobian (H (F^[j] ω₀)) (1 / 2)
    (∀ ω : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt F (sgdFixedPointJacobian (H ω) (1 / 2)).toEuclideanLin.toContinuousLinearMap ω) ∧
      IsUnit (J 0).det ∧ IsUnit (J 1).det ∧
      maxTruncatedLyapunovExp J 2 = (1 / 2 : ℝ) * Real.log (25 / 256) ∧
      (isHermitian_avgGramJacobian J 2).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 41 / 128 ∧
      maxTruncatedLyapunovExp J 2 <
        Real.log ((isHermitian_avgGramJacobian J 2).eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  intro g ω₀ F H J; have hfderiv : ∀ ω, HasFDerivAt F
      (sgdFixedPointJacobian (H ω) (1 / 2)).toEuclideanLin.toContinuousLinearMap ω := fun ω ↦ by
    refine hasFDerivAt_simGameSGDOp ?_
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let emb0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
    have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x.ofLp 0) ^ 2 / 2)
        ((ω.ofLp 0) • proj0) ω := by
      refine (((proj0.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [proj0]; ring)).congr_fderiv ?_
      ext x; simp [proj0]; ring
    rw [show g = fun x ↦ emb0 ((x.ofLp 0) ^ 2 / 2) by
      ext x i; fin_cases i; simp [g, emb0, EuclideanSpace.single]]
    refine (emb0.hasFDerivAt.comp ω hsq).congr_fderiv ?_; ext x i; fin_cases i
    simp [emb0, proj0, H, EuclideanSpace.single, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hJ0 : J 0 = Matrix.of (fun _ _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
    ext a b; fin_cases a; fin_cases b; simp [J, H, ω₀, sgdFixedPointJacobian_def]; norm_num
  have hF0 : (F ω₀).ofLp 0 = 3 / 4 := by
    change (simGameSGDOp g (1 / 2) ω₀) 0 = 3 / 4; simp [simGameSGDOp_apply, g, ω₀]; norm_num
  have hJ1 : J 1 = Matrix.of (fun _ _ : Fin 1 ↦ (5 / 8 : ℝ)) := by
    ext a b; fin_cases a; fin_cases b; simp [J, H, hF0, sgdFixedPointJacobian_def]; norm_num
  have hdet0 : IsUnit (J 0).det := by
    rw [hJ0, Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hdet1 : IsUnit (J 1).det := by
    rw [hJ1, Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hunit_eval : ∀ d : EuclideanSpace ℝ (Fin 1), ‖d‖ = 1 →
      truncatedLyapunovExp J 2 d.ofLp = (1 / 2 : ℝ) * Real.log (25 / 256) := fun d hd ↦ by
    rw [truncatedLyapunovExp_def, Finset.sum_range_succ, Finset.sum_range_one, lyapunovTerm_def,
      lyapunovTerm_def, hJ0, hJ1, fin_one_gram_eval _ hd, fin_one_gram_eval _ hd,
      ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hmax : maxTruncatedLyapunovExp J 2 = (1 / 2 : ℝ) * Real.log (25 / 256) := by
    rw [maxTruncatedLyapunovExp_def]; exact sSup_pred_eq (fun d hd ↦ (hunit_eval d hd).le)
      ⟨EuclideanSpace.single 0 1, by simp, hunit_eval _ (by simp)⟩
  have heig : (isHermitian_avgGramJacobian J 2).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 41 / 128 := by
    rw [eigenvalues₀_fin_one, avgGramJacobian_def, Finset.sum_range_succ, Finset.sum_range_one,
      hJ0, hJ1]; simp [Matrix.mul_apply, Function.swap]; norm_num
  refine ⟨hfderiv, hdet0, hdet1, hmax, heig, ?_⟩
  rw [hmax, heig, show Real.log (41 / 128 : ℝ) = (1 / 2 : ℝ) * Real.log ((41 / 128 : ℝ) ^ 2) by
    rw [Real.log_pow]; ring]
  linarith [Real.log_lt_log (show (0 : ℝ) < 25 / 256 by norm_num)
    (show (25 / 256 : ℝ) < (41 / 128 : ℝ) ^ 2 by norm_num)]
end StatementDiscrepancyCounterexamples
end Papers.arxiv_2407_01526
end
