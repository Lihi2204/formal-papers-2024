module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongcun Song, Ziqi Wang, and Enrique Zuazua, "FedADMM-InSa: An Inexact and Self-Adaptive ADMM
for Federated Learning", arXiv:2402.13989 (v1), https://arxiv.org/abs/2402.13989 (Neural Networks,
vol. 181, 106772, 2025, DOI: 10.1016/j.neunet.2024.106772). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2402_13989.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linear Regression Example, Joint Non-IID Witness, and Source Discrepancy Repairs

This module formalizes Section 4 Example 1, constructs a concrete
non-degenerate non-IID federated linear-regression witness satisfying all algorithm and convergence
hypotheses simultaneously, and provides compiling counterexamples together with proved sharp repairs
for three source statement and proof discrepancies in Yongcun Song, Ziqi Wang, and Enrique Zuazua,
*"FedADMM-InSa: An Inexact and Self-Adaptive ADMM for Federated Learning"* (`arXiv:2402.13989v1`):

- **Federated ridge linear regression**: `\ell_2`-regularized linear-regression client
  objectives (`linRegLoss`, `linRegGrad`), exact gradient, strong convexity, gradient Lipschitz
  smoothness, and global convergence (`thm_fedadmmIn_linReg`).
- **Joint intended-domain witness (`nonIID_twoClient_joint_witness`)**: a 2-client, 2-dimensional
  heterogeneous non-IID instance with distinct local optima, heterogeneous weights and penalty
  parameters, and non-equilibrium initialization satisfying all hypotheses of
  `exists_fedADMMInSeq`, `thm_fedadmmIn`, and `exists_fedADMMInSaSeq`.
- **Source discrepancy counterexamples and repairs**:
  1. Cold-start `while`-loop non-termination in `FedADMM-In` (`main.tex` lines 291–294) and
     `FedADMM-InSa` (`main.tex` lines 402–405) when `e_i^k(u_i^k) = 0 ≠ e_i^k(z^k)`
     (`alg2_coldStart_while_nontermination`), repaired by warm-starting at `u_i^k`
     (`exists_warmStart_localGradSteps_le`); and the boundary equality update
     `\sigma_i^{k+1} = \frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i^{k+1} / c_i}}` (`main.tex`
     line 417) failing the strict bound of `\eqref{sigma_adp}` (`alg3_line417_boundary_violation`).
  2. Index-shifted dual residual identity `\|u_i^{k+1} - z^{k+1}\| = \frac{1}{\beta_i}
     \|\lambda_i^{k+1} - \lambda_i^k\|` (`main.tex` line 984, `thm33_line984_counterexample`),
     repaired via `\|u_i^{k+1} - z^k\| = \frac{1}{\beta_i}\|\lambda_i^{k+1} - \lambda_i^k\|` and
     the triangle inequality (`norm_sub_prev_z_eq_inv_beta_mul_norm_sub_lam`,
     `tendsto_norm_sub_curr_z_zero`).
  3. Off-by-`k_0` index shift in the convolution tail sum (`main.tex` lines 992–1004) for
     `k_0 \le k < 2 k_0` (`thm33_line998_counterexample`), repaired on `k \ge 2 k_0`
     (`convolution_tail_bound_of_ge_two_mul`).

## Main declarations

- `linRegLoss`, `linRegGrad`, `hasGradientAt_linRegLoss`, `strongConvexOn_linRegLoss`,
  `hasLipschitzGrad_linRegLoss`, `thm_fedadmmIn_linReg`
- `nonIID_twoClient_joint_witness`
- `alg2_coldStart_while_nontermination`, `exists_warmStart_localGradSteps_le`,
  `alg3_line417_boundary_violation`
- `thm33_line984_counterexample`, `norm_sub_prev_z_eq_inv_beta_mul_norm_sub_lam`,
  `tendsto_norm_sub_curr_z_zero`
- `thm33_line998_counterexample`, `convolution_tail_bound_of_ge_two_mul`

## Source correspondence

Formalizes Section 4 Example 1 (lines 434–440) and documents discrepancies in Algorithm 2
(lines 291–294), Algorithm 3 (lines 402–417), and Appendix A.1 (lines 984 and 992–1004) of
`main.tex` (`arXiv:2402.13989v1`).

## Formalization Notes

See `README.md#formalization-notes` for full details on all discrepancies.
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology
open PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2402_13989

/-! ### Section 4, Example 1: Federated Ridge Linear Regression -/

/-- Client `\ell_2`-regularized linear-regression objective:
`f_i(u_i) = \frac{1}{2 N_i} \sum_{j=1}^{N_i} (\langle u_i, a_i^j \rangle - b_i^j)^2 +
\frac{\gamma_i}{2} \|u_i\|^2`. -/
def linRegLoss {n N_i : ℕ} (a : Fin N_i → EuclideanSpace ℝ (Fin n)) (b : Fin N_i → ℝ)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (2 * (N_i : ℝ))) * ∑ j : Fin N_i, (⟪u, a j⟫_ℝ - b j) ^ 2 + (γ / 2) * ‖u‖ ^ 2

/-- Definitional formula for `linRegLoss`. -/
theorem linRegLoss_def {n N_i : ℕ} (a : Fin N_i → EuclideanSpace ℝ (Fin n)) (b : Fin N_i → ℝ)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linRegLoss a b γ u =
      (1 / (2 * (N_i : ℝ))) * ∑ j : Fin N_i, (⟪u, a j⟫_ℝ - b j) ^ 2 + (γ / 2) * ‖u‖ ^ 2 := rfl

/-- Evaluation lemma for `linRegLoss`. -/
@[simp, grind =]
theorem linRegLoss_eq {n N_i : ℕ} (a : Fin N_i → EuclideanSpace ℝ (Fin n)) (b : Fin N_i → ℝ)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linRegLoss a b γ u =
      (1 / (2 * (N_i : ℝ))) * ∑ j : Fin N_i, (⟪u, a j⟫_ℝ - b j) ^ 2 + (γ / 2) * ‖u‖ ^ 2 := rfl

/-- Gradient `\nabla f_i(u_i) = \frac{1}{N_i} \sum_{j=1}^{N_i}
(\langle u_i, a_i^j \rangle - b_i^j) a_i^j + \gamma_i u_i` of `linRegLoss`. -/
def linRegGrad {n N_i : ℕ} (a : Fin N_i → EuclideanSpace ℝ (Fin n)) (b : Fin N_i → ℝ)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (N_i : ℝ)⁻¹ • (∑ j : Fin N_i, (⟪u, a j⟫_ℝ - b j) • a j) + γ • u

/-- Definitional formula for `linRegGrad`. -/
theorem linRegGrad_def {n N_i : ℕ} (a : Fin N_i → EuclideanSpace ℝ (Fin n)) (b : Fin N_i → ℝ)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linRegGrad a b γ u =
      (N_i : ℝ)⁻¹ • (∑ j : Fin N_i, (⟪u, a j⟫_ℝ - b j) • a j) + γ • u := rfl

/-- Evaluation lemma for `linRegGrad`. -/
@[simp, grind =]
theorem linRegGrad_eq {n N_i : ℕ} (a : Fin N_i → EuclideanSpace ℝ (Fin n)) (b : Fin N_i → ℝ)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linRegGrad a b γ u =
      (N_i : ℝ)⁻¹ • (∑ j : Fin N_i, (⟪u, a j⟫_ℝ - b j) • a j) + γ • u := rfl

/-- Exact gradient of `linRegLoss` when `0 < N_i`. -/
theorem hasGradientAt_linRegLoss {n N_i : ℕ} (hN : 0 < N_i)
    (a : Fin N_i → EuclideanSpace ℝ (Fin n)) (b : Fin N_i → ℝ) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (linRegLoss a b γ) (linRegGrad a b γ u) u := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hterm : ∀ j : Fin N_i,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (⟪x, a j⟫_ℝ - b j) ^ 2)
        ((2 • (⟪u, a j⟫_ℝ - b j) ^ 1) • innerSL ℝ (a j)) u := fun j ↦ by
    have hin :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, a j⟫_ℝ) (innerSL ℝ (a j)) u := by
      refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_const (a j) u)).congr_fderiv ?_
      ext v
      simp [real_inner_comm]
    exact (hin.sub_const (b j)).pow 2
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 / (2 * (N_i : ℝ))) * ∑ j : Fin N_i, (⟪x, a j⟫_ℝ - b j) ^ 2)
      ((1 / (2 * (N_i : ℝ))) •
        ∑ j : Fin N_i, ((2 • (⟪u, a j⟫_ℝ - b j) ^ 1) • innerSL ℝ (a j))) u :=
    (HasFDerivAt.fun_sum fun j _ ↦ hterm j).const_mul (1 / (2 * (N_i : ℝ)))
  have hreg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (γ / 2) * ‖x‖ ^ 2)
      ((γ / 2) • (2 • innerSL ℝ u)) u :=
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (γ / 2)
  refine (hsum.add hreg).congr_fderiv ?_
  ext v
  simp only [linRegGrad_eq, add_apply, smul_apply, sum_apply,
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, pow_one, inner_add_left,
    real_inner_smul_left]
  rw [sum_inner, Finset.mul_sum, Finset.mul_sum]
  have hN_ne : (N_i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (by ring)
  rw [real_inner_smul_left]
  field_simp
  ring

/-- Strong convexity of `linRegLoss` with modulus `γ` when `0 < N_i`. -/
theorem strongConvexOn_linRegLoss {n N_i : ℕ} (hN : 0 < N_i)
    (a : Fin N_i → EuclideanSpace ℝ (Fin n)) (b : Fin N_i → ℝ) (γ : ℝ) :
    StrongConvexOn Set.univ γ (linRegLoss a b γ) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_linRegLoss hN a b γ x)]
  intro x _ y _
  have hdiff : linRegGrad a b γ y - linRegGrad a b γ x =
      (N_i : ℝ)⁻¹ • (∑ j : Fin N_i, ⟪y - x, a j⟫_ℝ • a j) + γ • (y - x) := by
    simp only [linRegGrad_eq]
    rw [show ((N_i : ℝ)⁻¹ • ∑ j : Fin N_i, (⟪y, a j⟫_ℝ - b j) • a j + γ • y) -
        ((N_i : ℝ)⁻¹ • ∑ j : Fin N_i, (⟪x, a j⟫_ℝ - b j) • a j + γ • x) =
        (N_i : ℝ)⁻¹ • ((∑ j : Fin N_i, (⟪y, a j⟫_ℝ - b j) • a j) -
          ∑ j : Fin N_i, (⟪x, a j⟫_ℝ - b j) • a j) + γ • (y - x) by
      simp only [smul_sub]; abel]
    congr 2
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul, inner_sub_left]
    ring_nf
  have hin : ⟪linRegGrad a b γ y - linRegGrad a b γ x, y - x⟫_ℝ =
      (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, ⟪y - x, a j⟫_ℝ ^ 2 + γ * ‖y - x‖ ^ 2 := by
    rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm (a j) (y - x), sq]
  have hnn : 0 ≤ (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, ⟪y - x, a j⟫_ℝ ^ 2 := by positivity
  linarith

/-- Lipschitz gradient bound for `linRegLoss` with constant
`L = N_i⁻¹ \sum_{j=1}^{N_i} \|a_j\|^2 + γ` when `0 < N_i` and `0 ≤ γ`. -/
theorem hasLipschitzGrad_linRegLoss {n N_i : ℕ} (hN : 0 < N_i)
    (a : Fin N_i → EuclideanSpace ℝ (Fin n)) (b : Fin N_i → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    TauCeti.HasLipschitzGrad ((N_i : ℝ)⁻¹ * (∑ j : Fin N_i, ‖a j‖ ^ 2) + γ)
      (linRegLoss a b γ) (linRegGrad a b γ) := by
  refine ⟨by positivity, fun x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_linRegLoss hN a b γ x), fun x y ↦ ?_⟩
  have hdiff : linRegGrad a b γ x - linRegGrad a b γ y =
      (N_i : ℝ)⁻¹ • (∑ j : Fin N_i, ⟪x - y, a j⟫_ℝ • a j) + γ • (x - y) := by
    simp only [linRegGrad_eq]
    rw [show ((N_i : ℝ)⁻¹ • ∑ j : Fin N_i, (⟪x, a j⟫_ℝ - b j) • a j + γ • x) -
        ((N_i : ℝ)⁻¹ • ∑ j : Fin N_i, (⟪y, a j⟫_ℝ - b j) • a j + γ • y) =
        (N_i : ℝ)⁻¹ • ((∑ j : Fin N_i, (⟪x, a j⟫_ℝ - b j) • a j) -
          ∑ j : Fin N_i, (⟪y, a j⟫_ℝ - b j) • a j) + γ • (x - y) by
      simp only [smul_sub]; abel]
    congr 2
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul, inner_sub_left]
    ring_nf
  have hterm : ∀ j : Fin N_i, ‖⟪x - y, a j⟫_ℝ • a j‖ ≤ ‖a j‖ ^ 2 * ‖x - y‖ := fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have hcs := mul_le_mul_of_nonneg_right
      (abs_real_inner_le_norm (x - y) (a j)) (norm_nonneg (a j))
    linarith [show ‖x - y‖ * ‖a j‖ * ‖a j‖ = ‖a j‖ ^ 2 * ‖x - y‖ by ring]
  have hsum : ‖∑ j : Fin N_i, ⟪x - y, a j⟫_ℝ • a j‖ ≤
      (∑ j : Fin N_i, ‖a j‖ ^ 2) * ‖x - y‖ := by
    calc ‖∑ j : Fin N_i, ⟪x - y, a j⟫_ℝ • a j‖
        ≤ ∑ j : Fin N_i, ‖⟪x - y, a j⟫_ℝ • a j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N_i, ‖a j‖ ^ 2 * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j : Fin N_i, ‖a j‖ ^ 2) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
  rw [hdiff]
  calc ‖(N_i : ℝ)⁻¹ • (∑ j : Fin N_i, ⟪x - y, a j⟫_ℝ • a j) + γ • (x - y)‖
      ≤ ‖(N_i : ℝ)⁻¹ • (∑ j : Fin N_i, ⟪x - y, a j⟫_ℝ • a j)‖ + ‖γ • (x - y)‖ :=
        norm_add_le _ _
    _ = (N_i : ℝ)⁻¹ * ‖∑ j : Fin N_i, ⟪x - y, a j⟫_ℝ • a j‖ + γ * ‖x - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hγ]
    _ ≤ (N_i : ℝ)⁻¹ * ((∑ j : Fin N_i, ‖a j‖ ^ 2) * ‖x - y‖) + γ * ‖x - y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) le_rfl
    _ = ((N_i : ℝ)⁻¹ * (∑ j : Fin N_i, ‖a j‖ ^ 2) + γ) * ‖x - y‖ := by ring

/-- Global convergence of `FedADMM-In` on federated ridge linear-regression problems with
proportional client weights `\alpha_i = N_i / \sum_j N_j`: trajectories exist from every
initialization and converge to the unique primal-dual solution `w^*`. -/
theorem thm_fedadmmIn_linReg {m n : ℕ} (hm : 0 < m)
    {N : Fin m → ℕ} (hN : ∀ i : Fin m, 0 < N i)
    (a : ∀ i : Fin m, Fin (N i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin m, Fin (N i) → ℝ)
    {γ β σ η : Fin m → ℝ} {δ : ℝ}
    (hγ : ∀ i : Fin m, 0 < γ i) (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ)
    (hσ_pos : ∀ i : Fin m, 0 < σ i)
    (hσ_lt : ∀ i : Fin m, σ i < Real.sqrt (2 * γ i) / (Real.sqrt (2 * γ i) + Real.sqrt (β i)))
    (hη_pos : ∀ i : Fin m, 0 < η i)
    (hη_le : ∀ i : Fin m,
      η i ≤ 2 / ((γ i + β i) + (((N i : ℝ)⁻¹ * (∑ j : Fin (N i), ‖a i j‖ ^ 2) + γ i) + β i)))
    (u₀ lam₀ : ClientVec m n) (z₀ : EuclideanSpace ℝ (Fin n)) :
    let α : Fin m → ℝ := fun i ↦ (N i : ℝ) / ∑ j : Fin m, (N j : ℝ)
    let g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ linRegGrad (a i) (b i) (γ i)
    (∃ (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n)),
      u 0 = u₀ ∧ lam 0 = lam₀ ∧ z 0 = z₀ ∧ IsFedADMMInSeq α β σ δ g u lam z) ∧
    (∀ (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n)),
      IsFedADMMInSeq α β σ δ g u lam z →
      ∃! w_star : PrimalDualVec m n,
        viOp α g w_star = 0 ∧
        (∀ i : Fin m,
          Tendsto (fun k ↦ ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖)
            atTop (𝓝 0)) ∧
        (∀ i : Fin m, Tendsto (fun k ↦ u k i) atTop (𝓝 (w_star.ofLp.1 i))) ∧
        (∀ i : Fin m, Tendsto (fun k ↦ lam k i) atTop (𝓝 (w_star.ofLp.2.ofLp.1 i))) ∧
        Tendsto z atTop (𝓝 w_star.ofLp.2.ofLp.2)) := by
  intro α g
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hN_sum_pos : 0 < ∑ j : Fin m, (N j : ℝ) :=
    Finset.sum_pos (fun j _ ↦ Nat.cast_pos.mpr (hN j)) Finset.univ_nonempty
  have hα : ∀ i : Fin m, 0 < α i := fun i ↦
    div_pos (Nat.cast_pos.mpr (hN i)) hN_sum_pos
  have hα_sum : ∑ i : Fin m, α i = 1 := by
    dsimp only [α]
    rw [← Finset.sum_div, div_self hN_sum_pos.ne']
  have hsmooth : ∀ i : Fin m,
      TauCeti.HasLipschitzGrad ((N i : ℝ)⁻¹ * (∑ j : Fin (N i), ‖a i j‖ ^ 2) + γ i)
        (linRegLoss (a i) (b i) (γ i)) (g i) :=
    fun i ↦ hasLipschitzGrad_linRegLoss (hN i) (a i) (b i) (hγ i).le
  have hconv : ∀ i : Fin m, StrongConvexOn Set.univ (γ i) (linRegLoss (a i) (b i) (γ i)) :=
    fun i ↦ strongConvexOn_linRegLoss (hN i) (a i) (b i) (γ i)
  exact ⟨(exists_fedADMMInSeq hα hα_sum hγ hβ hδ hσ_pos hη_pos hη_le hsmooth hconv
      u₀ lam₀ z₀).imp fun u hu ↦ hu.imp fun lam hlam ↦ hlam.imp fun z hz ↦
        ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩,
    fun u lam z hseq ↦ thm_fedadmmIn hα hα_sum hβ hδ hγ hσ_pos hσ_lt hsmooth hconv hseq⟩

/-! ### Concrete Non-Degenerate `(m = 2, n = 2)` Non-IID Joint Witness -/

/-- Joint intended-domain non-vacuity witness on a non-IID 2-client, 2-dimensional federated
ridge-regression instance with heterogeneous data sizes `(N_0 = 1, N_1 = 2)`, heterogeneous
penalties `(\beta_0 = 1, \beta_1 = 2)`, distinct local optima `(3/2, 0) ≠ (0, 2)`, and a
non-equilibrium starting state, simultaneously inhabiting `exists_fedADMMInSeq`, `thm_fedadmmIn`,
and `exists_fedADMMInSaSeq`. -/
theorem nonIID_twoClient_joint_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let N : Fin 2 → ℕ := ![1, 2]
    let α : Fin 2 → ℝ := fun i ↦ (N i : ℝ) / ∑ j : Fin 2, (N j : ℝ)
    let a : ∀ i : Fin 2, Fin (N i) → EuclideanSpace ℝ (Fin 2)
      | ⟨0, _⟩ => fun _ ↦ e₀
      | ⟨1, _⟩ => fun _ ↦ e₁
    let b : ∀ i : Fin 2, Fin (N i) → ℝ
      | ⟨0, _⟩ => fun _ ↦ 3
      | ⟨1, _⟩ => fun _ ↦ 4
    let γ : Fin 2 → ℝ := fun _ ↦ 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦ linRegLoss (a i) (b i) (γ i)
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ linRegGrad (a i) (b i) (γ i)
    let β : Fin 2 → ℝ := ![1, 2]
    let σ : Fin 2 → ℝ := fun _ ↦ 1 / 3
    let δ : ℝ := 1
    let μ : ℝ := 20
    let τ : ℝ := 2
    IsMinOn (f 0) Set.univ ((3 / 2 : ℝ) • e₀) ∧
    IsMinOn (f 1) Set.univ ((2 : ℝ) • e₁) ∧
    (3 / 2 : ℝ) • e₀ ≠ (2 : ℝ) • e₁ ∧
    viOp α g (WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0))) ≠ 0 ∧
    (∃ (u lam : ℕ → ClientVec 2 2) (z : ℕ → EuclideanSpace ℝ (Fin 2)),
      u 0 = 0 ∧ lam 0 = 0 ∧ z 0 = 0 ∧ IsFedADMMInSeq α β σ δ g u lam z ∧
      ∃! w_star : PrimalDualVec 2 2,
        viOp α g w_star = 0 ∧
        (∀ i : Fin 2,
          Tendsto (fun k ↦ ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖)
            atTop (𝓝 0)) ∧
        (∀ i : Fin 2, Tendsto (fun k ↦ u k i) atTop (𝓝 (w_star.ofLp.1 i))) ∧
        (∀ i : Fin 2, Tendsto (fun k ↦ lam k i) atTop (𝓝 (w_star.ofLp.2.ofLp.1 i))) ∧
        Tendsto z atTop (𝓝 w_star.ofLp.2.ofLp.2)) ∧
    (∃ (u_sa lam_sa : ℕ → ClientVec 2 2) (z_sa : ℕ → EuclideanSpace ℝ (Fin 2))
      (beta_sa sigma_sa : ℕ → Fin 2 → ℝ),
      u_sa 0 = 0 ∧ lam_sa 0 = 0 ∧ z_sa 0 = 0 ∧ beta_sa 0 = β ∧
        IsFedADMMInSaSeq α γ δ μ τ g u_sa lam_sa z_sa beta_sa sigma_sa) := by
  intro e₀ e₁ N α a b γ f g β σ δ μ τ
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have he₁0 : e₁ 0 = 0 := by simp [e₁]
  have he₁1 : e₁ 1 = 1 := by simp [e₁]
  have hN0 : (N 0 : ℝ) = 1 := by norm_num [N]
  have hN1 : (N 1 : ℝ) = 2 := by norm_num [N]
  have hN : ∀ i : Fin 2, 0 < N i := fun i ↦ by fin_cases i <;> decide
  have hγ : ∀ i : Fin 2, 0 < γ i := fun _ ↦ zero_lt_one
  have hβ : ∀ i : Fin 2, 0 < β i := fun i ↦ by fin_cases i <;> norm_num [β]
  have hg0 : g 0 ((3 / 2 : ℝ) • e₀) = 0 := by
    have hin : ⟪(3 / 2 : ℝ) • e₀, e₀⟫_ℝ = 3 / 2 := by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_right, conj_trivial, he₀0]
      norm_num
    ext j
    simp only [g, linRegGrad_eq, a, b, γ, Finset.sum_const, Finset.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, hN0]
    fin_cases j <;> simp [hin, he₀0, he₀1]; norm_num
  have hg1 : g 1 ((2 : ℝ) • e₁) = 0 := by
    have hin : ⟪(2 : ℝ) • e₁, e₁⟫_ℝ = 2 := by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_right, conj_trivial, he₁1]
      norm_num
    ext j
    simp only [g, linRegGrad_eq, a, b, γ, Finset.sum_const, Finset.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, hN1]
    fin_cases j <;> simp [hin, he₁0, he₁1]; norm_num
  have hmin0 : IsMinOn (f 0) Set.univ ((3 / 2 : ℝ) • e₀) :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn
      ((strongConvexOn_linRegLoss (hN 0) (a 0) (b 0) (γ 0)).convexOn
        (Pi.le_def.mpr fun _ ↦ by positivity))
      (fun x ↦ hasGradientAt_linRegLoss (hN 0) (a 0) (b 0) (γ 0) x) ((3 / 2 : ℝ) • e₀)).mpr hg0
  have hmin1 : IsMinOn (f 1) Set.univ ((2 : ℝ) • e₁) :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn
      ((strongConvexOn_linRegLoss (hN 1) (a 1) (b 1) (γ 1)).convexOn
        (Pi.le_def.mpr fun _ ↦ by positivity))
      (fun x ↦ hasGradientAt_linRegLoss (hN 1) (a 1) (b 1) (γ 1) x) ((2 : ℝ) • e₁)).mpr hg1
  have hneq_opt : (3 / 2 : ℝ) • e₀ ≠ (2 : ℝ) • e₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [PiLp.smul_apply, smul_eq_mul, he₀0, he₁0] at h0
    norm_num at h0
  have hN_sum : ∑ j : Fin 2, (N j : ℝ) = 3 := by
    rw [Fin.sum_univ_two]
    norm_num [N]
  have hα : ∀ i : Fin 2, 0 < α i := fun i ↦
    div_pos (Nat.cast_pos.mpr (hN i)) (by linarith)
  have hα_sum : ∑ i : Fin 2, α i = 1 := by
    dsimp only [α]
    rw [← Finset.sum_div, hN_sum, div_self (by norm_num)]
  have hvi_ne : viOp α g (WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0))) ≠ 0 := by
    intro h
    have hfl := ((viOp_eq_zero_iff (fun i ↦ (hα i).ne') g
      (WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0)))).mp h).2.2
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hfl
    simp only [flGrad_eq, Fin.sum_univ_two, α, hN_sum, g, linRegGrad_eq, a, b, γ,
      Finset.sum_const, Finset.card_fin] at h0
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, hN0, hN1] at h0
    simp [he₀0, he₁0] at h0
  have hσ_pos : ∀ i : Fin 2, 0 < σ i := fun _ ↦ by norm_num [σ]
  have hσ_lt : ∀ i : Fin 2,
      σ i < Real.sqrt (2 * γ i) / (Real.sqrt (2 * γ i) + Real.sqrt (β i)) := fun i ↦ by
    have hβ_le : β i ≤ 2 := by fin_cases i <;> norm_num [β]
    have hsβ_le : Real.sqrt (β i) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hβ_le
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hγi : γ i = 1 := rfl
    have hden_le : Real.sqrt (2 * γ i) + Real.sqrt (β i) ≤ 2 * Real.sqrt 2 := by
      rw [hγi, mul_one]
      linarith
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (2 * γ i) / (Real.sqrt (2 * γ i) + Real.sqrt (β i)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [hγi, mul_one]
      linarith
    have hσi : σ i = 1 / 3 := rfl
    linarith
  let η : Fin 2 → ℝ := fun _ ↦ 1 / 5
  have hη_pos : ∀ i : Fin 2, 0 < η i := fun _ ↦ by norm_num [η]
  have hη_le : ∀ i : Fin 2,
      η i ≤ 2 / ((γ i + β i) + (((N i : ℝ)⁻¹ * (∑ j : Fin (N i), ‖a i j‖ ^ 2) + γ i) + β i)) :=
    fun i ↦ by
      have he0_norm : ‖e₀‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg e₀), PiLp.norm_sq_eq_of_L2]
        simp [e₀]
      have he1_norm : ‖e₁‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg e₁), PiLp.norm_sq_eq_of_L2]
        simp [e₁]
      fin_cases i
      · simp only [Fin.zero_eta, η, γ, β, a, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          he0_norm, hN0]
        norm_num
      · simp only [Fin.mk_one, η, γ, β, a, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          he1_norm, hN1]
        norm_num
  obtain ⟨hex_in, hconv_in⟩ := thm_fedadmmIn_linReg (m := 2) (n := 2) zero_lt_two hN a b hγ hβ
    zero_lt_one hσ_pos hσ_lt hη_pos hη_le 0 0 0
  obtain ⟨u, lam, z, hu0, hlam0, hz0, hseq⟩ := hex_in
  have hsmooth : ∀ i : Fin 2,
      TauCeti.HasLipschitzGrad ((N i : ℝ)⁻¹ * (∑ j : Fin (N i), ‖a i j‖ ^ 2) + γ i)
        (f i) (g i) :=
    fun i ↦ hasLipschitzGrad_linRegLoss (hN i) (a i) (b i) (hγ i).le
  have hconv : ∀ i : Fin 2, StrongConvexOn Set.univ (γ i) (f i) :=
    fun i ↦ strongConvexOn_linRegLoss (hN i) (a i) (b i) (γ i)
  obtain ⟨u_sa, lam_sa, z_sa, beta_sa, sigma_sa, hu_sa0, hlam_sa0, hz_sa0, hbeta_sa0, hseq_sa,
      _, _⟩ := exists_fedADMMInSaSeq (α := α) (δ := δ) (μ := μ) (τ := τ)
    hα hα_sum hγ zero_lt_one (by norm_num [μ]) (by norm_num [τ]) hsmooth hconv 0 0 0 hβ
  exact ⟨hmin0, hmin1, hneq_opt, hvi_ne,
    ⟨u, lam, z, hu0, hlam0, hz0, hseq, hconv_in u lam z hseq⟩,
    ⟨u_sa, lam_sa, z_sa, beta_sa, sigma_sa, hu_sa0, hlam_sa0, hz_sa0, hbeta_sa0, hseq_sa⟩⟩

/-! ### Source Statement and Proof Discrepancy Counterexamples and Repairs -/

/-- Counterexample to cold-start `while`-loop termination when starting from `\hat{u}_i^k = z^k`:
when `f_i(u) = \frac{1}{2}\|u\|^2` (`1`-strongly convex and `1`-smooth), `\beta_i = 1`,
`\sigma_i = \frac{1}{3} < \frac{\sqrt{2}}{\sqrt{2}+1}`, `\eta_i = \frac{1}{4} \le
\frac{2}{(1+1)+(1+1)}`, `\lambda_i^k = 0`, `z^k = e_0`, and `u_i^k = \frac{1}{2} e_0`, the
initial subproblem residual `e_i^k(u_i^k)` vanishes whereas cold-starting from `\hat{u}_i^k = z^k`
produces `\|e_i^k(\hat{u}_i^{k,E})\| = (1/2)^E > 0 = \sigma_i \|e_i^k(u_i^k)\|` for every
`E : \mathbb{N}`, so the `while` loop never terminates. -/
theorem alg2_coldStart_while_nontermination :
    let f_i : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2
    let g_i : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ u
    let β_i : ℝ := 1
    let σ_i : ℝ := 1 / 3
    let η_i : ℝ := 1 / 4
    let z_k : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let lam_k : EuclideanSpace ℝ (Fin 2) := 0
    let u_k : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • z_k
    StrongConvexOn Set.univ 1 f_i ∧
    TauCeti.HasLipschitzGrad 1 f_i g_i ∧
    0 < σ_i ∧ σ_i < Real.sqrt (2 * 1) / (Real.sqrt (2 * 1) + Real.sqrt β_i) ∧
    0 < η_i ∧ η_i ≤ 2 / ((1 + β_i) + (1 + β_i)) ∧
    ∀ E : ℕ,
      σ_i * ‖localResidual g_i β_i lam_k z_k u_k‖ <
        ‖localResidual g_i β_i lam_k z_k ((localGradStep g_i β_i η_i lam_k z_k)^[E] z_k)‖ := by
  intro f_i g_i β_i σ_i η_i z_k lam_k u_k
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt f_i (g_i x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp [g_i, smul_eq_mul]
  have hconv : StrongConvexOn Set.univ 1 f_i := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun x _ ↦ hgrad x)]
    intro x _ y _
    simp [g_i]
  have hsmooth : TauCeti.HasLipschitzGrad 1 f_i g_i :=
    ⟨zero_le_one, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad x),
      fun x y ↦ by simp [g_i]⟩
  have hσ_lt : σ_i < Real.sqrt (2 * 1) / (Real.sqrt (2 * 1) + Real.sqrt β_i) := by
    have hs2 : 1 < Real.sqrt 2 := (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))
    rw [lt_div_iff₀ (by positivity)]
    simp only [σ_i, β_i, mul_one, Real.sqrt_one]
    linarith
  have hres0 : localResidual g_i β_i lam_k z_k u_k = 0 := by
    simp only [localResidual_eq, g_i, β_i, lam_k, u_k, sub_zero, one_smul]
    rw [show (1 / 2 : ℝ) • z_k + ((1 / 2 : ℝ) • z_k - z_k) =
      ((1 / 2 + 1 / 2 - 1 : ℝ)) • z_k by rw [sub_smul, add_smul, one_smul]; abel]
    norm_num
  have hstep_res : ∀ E : ℕ,
      localResidual g_i β_i lam_k z_k ((localGradStep g_i β_i η_i lam_k z_k)^[E] z_k) =
        ((1 / 2 : ℝ) ^ E) • z_k := by
    intro E
    induction E with
    | zero =>
      simp [localResidual_eq, g_i, β_i, lam_k]
    | succ E ih =>
      rw [Function.iterate_succ_apply']
      set uE := (localGradStep g_i β_i η_i lam_k z_k)^[E] z_k
      have hrec : localResidual g_i β_i lam_k z_k (localGradStep g_i β_i η_i lam_k z_k uE) =
          (1 / 2 : ℝ) • localResidual g_i β_i lam_k z_k uE := by
        simp only [localResidual_eq, localGradStep_eq, clientAugLagGrad_eq, g_i, β_i, η_i, lam_k,
          sub_zero, one_smul]
        ext j
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hrec, ih, smul_smul, pow_succ']
  refine ⟨hconv, hsmooth, by norm_num [σ_i], hσ_lt, by norm_num [η_i], by norm_num [η_i, β_i],
    fun E ↦ ?_⟩
  have hzk_norm : ‖z_k‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg z_k), PiLp.norm_sq_eq_of_L2]
    simp [z_k]
  rw [hres0, norm_zero, mul_zero, hstep_res E, norm_smul,
    Real.norm_of_nonneg (by positivity), hzk_norm, mul_one]
  positivity

/-- Warm-start repair for `FedADMM-In` and `FedADMM-InSa` local inner loops:
initializing `\hat{u}_i^{k,0} \coloneqq u_i^k` instead of `z^k` guarantees finite-step
termination `\|e_i^k(\hat{u}_i^{k,E})\| \le \sigma_i \|e_i^k(u_i^k)\|` for some `E : \mathbb{N}`,
including `E = 0` when `e_i^k(u_i^k) = 0`. -/
theorem exists_warmStart_localGradSteps_le {n : ℕ} {f_i : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c_i s_i β_i σ_i η_i : ℝ}
    (hc : 0 < c_i) (hβ : 0 < β_i) (hσ : 0 < σ_i)
    (hη_pos : 0 < η_i) (hη_le : η_i ≤ 2 / ((c_i + β_i) + (s_i + β_i)))
    (hsmooth : TauCeti.HasLipschitzGrad s_i f_i g_i)
    (hconv : StrongConvexOn Set.univ c_i f_i)
    (lam_i z u_k : EuclideanSpace ℝ (Fin n)) :
    ∃ E : ℕ,
      ‖localResidual g_i β_i lam_i z ((localGradStep g_i β_i η_i lam_i z)^[E] u_k)‖ ≤
        σ_i * ‖localResidual g_i β_i lam_i z u_k‖ := by
  by_cases hzero : ‖localResidual g_i β_i lam_i z u_k‖ = 0
  · refine ⟨0, ?_⟩
    rw [Function.iterate_zero, id_eq, hzero, mul_zero]
  · have hpos : 0 < σ_i * ‖localResidual g_i β_i lam_i z u_k‖ :=
      mul_pos hσ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))
    exact exists_localGradSteps_le hc hβ hη_pos hη_le hpos hsmooth hconv lam_i z u_k

/-- Boundary equality violation when updating `\sigma_i^{k+1}` to the exact threshold
`\frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i^{k+1} / c_i}}`: for any `c_i > 0` and `\beta_i > 0`,
setting `\sigma_i = \frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i / c_i}}` violates the strict
adaptive upper bound `0 < \sigma_i < \frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i / c_i}}` and makes
the Fejér-balancing ratio `\frac{\sigma_i^2 \beta_i}{2 c_i (1 - \sigma_i)^2}` equal `1` rather
than `< 1`. -/
theorem alg3_line417_boundary_violation {c_i β_i : ℝ} (hc : 0 < c_i) (hβ : 0 < β_i) :
    let σ_i : ℝ := Real.sqrt 2 / (Real.sqrt 2 + Real.sqrt (β_i / c_i))
    ¬ (σ_i < Real.sqrt 2 / (Real.sqrt 2 + Real.sqrt (β_i / c_i))) ∧
      σ_i ^ 2 * β_i / (2 * c_i * (1 - σ_i) ^ 2) = 1 := by
  intro σ_i
  refine ⟨lt_irrefl _, ?_⟩
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsb : 0 < Real.sqrt (β_i / c_i) := Real.sqrt_pos.mpr (div_pos hβ hc)
  have hden : 0 < Real.sqrt 2 + Real.sqrt (β_i / c_i) := add_pos hs2 hsb
  have h1σ : 1 - σ_i = Real.sqrt (β_i / c_i) / (Real.sqrt 2 + Real.sqrt (β_i / c_i)) := by
    dsimp only [σ_i]
    field_simp [hden.ne']
    ring
  rw [h1σ]
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsb_sq : Real.sqrt (β_i / c_i) ^ 2 = β_i / c_i := Real.sq_sqrt (div_pos hβ hc).le
  dsimp only [σ_i]
  rw [div_pow, div_pow, hs2_sq, hsb_sq]
  field_simp [hc.ne', hβ.ne', hden.ne']

/-- Counterexample showing that `\|u_i^{k+1} - z^{k+1}\|` need not equal
`\frac{1}{\beta_i} \|\lambda_i^{k+1} - \lambda_i^k\|`: on a 1-client `FedADMM-In` sequence
(`m = 1, n = 2`, `f_0(u) = \frac{1}{2}\|u\|^2`, `\alpha_0 = 1`, `\beta_0 = 1`, `\delta = 1`,
`\sigma_0 = 1/3`, `u^0 = 0`, `\lambda^0 = 0`, `z^0 = e_0`), at round `k = 0` one obtains
`u_0^1 = z^1 = \frac{1}{3} e_0` and `\lambda_0^1 = \frac{2}{3} e_0`, so
`\|u_0^1 - z^1\| = 0 \ne \frac{2}{3} = \frac{1}{\beta_0}\|\lambda_0^1 - \lambda_0^0\|`. -/
theorem thm33_line984_counterexample :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let β : Fin 1 → ℝ := fun _ ↦ 1
    let σ : Fin 1 → ℝ := fun _ ↦ 1 / 3
    let δ : ℝ := 1
    let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ u ↦ (1 / 2) * ‖u‖ ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ u ↦ u
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ∃ (u lam : ℕ → ClientVec 1 2) (z : ℕ → EuclideanSpace ℝ (Fin 2)),
      u 0 = 0 ∧ lam 0 = 0 ∧ z 0 = z₀ ∧
      (∀ i : Fin 1, 0 < α i) ∧ (∑ i : Fin 1, α i = 1) ∧
      (∀ i : Fin 1, 0 < β i) ∧ 0 < δ ∧
      (∀ i : Fin 1, 0 < σ i) ∧
      (∀ i : Fin 1, σ i < Real.sqrt (2 * 1) / (Real.sqrt (2 * 1) + Real.sqrt (β i))) ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
      (∀ i : Fin 1, StrongConvexOn Set.univ 1 (f i)) ∧
      IsFedADMMInSeq α β σ δ g u lam z ∧
      ‖u 1 0 - z 1‖ ≠ (β 0)⁻¹ * ‖lam 1 0 - lam 0 0‖ := by
  intro α β σ δ f g z₀
  let nextState :
      ClientVec 1 2 × ClientVec 1 2 × EuclideanSpace ℝ (Fin 2) →
        ClientVec 1 2 × ClientVec 1 2 × EuclideanSpace ℝ (Fin 2)
    | (uk, lamk, zk) =>
      let r := localResidual (g 0) (β 0) (lamk 0) zk (uk 0)
      let u1 : ClientVec 1 2 := WithLp.toLp 2 fun _ ↦
        (1 / 2 : ℝ) • (zk + lamk 0) + (1 / 6 : ℝ) • r
      let lam1 : ClientVec 1 2 := WithLp.toLp 2 fun _ ↦
        lamk 0 - (β 0) • (u1 0 - zk)
      let z1 : EuclideanSpace ℝ (Fin 2) := memoryServerAgg α β δ u1 lam1 zk
      (u1, lam1, z1)
  let state : ℕ → ClientVec 1 2 × ClientVec 1 2 × EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (0, 0, z₀) (fun _ s ↦ nextState s)
  let u : ℕ → ClientVec 1 2 := fun k ↦ (state k).1
  let lam : ℕ → ClientVec 1 2 := fun k ↦ (state k).2.1
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).2.2
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt (f 0) (g 0 x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp [g, smul_eq_mul]
  have hconv : StrongConvexOn Set.univ 1 (f 0) := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun x _ ↦ hgrad x)]
    intro x _ y _
    simp [g]
  have hsmooth : TauCeti.HasLipschitzGrad 1 (f 0) (g 0) :=
    ⟨zero_le_one, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad x),
      fun x y ↦ by simp [g]⟩
  have hσ_lt : σ 0 < Real.sqrt (2 * 1) / (Real.sqrt (2 * 1) + Real.sqrt (β 0)) := by
    have hs2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
    rw [lt_div_iff₀ (by positivity)]
    simp only [σ, β, mul_one, Real.sqrt_one]
    linarith
  have hzk_norm : ‖z₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg z₀), PiLp.norm_sq_eq_of_L2]
    simp [z₀]
  have hseq : IsFedADMMInSeq α β σ δ g u lam z := by
    intro k
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, rfl⟩
    · obtain rfl : i = 0 := Fin.eq_zero i
      have hres : localResidual (g 0) (β 0) (lam k 0) (z k) (u (k + 1) 0) =
          (1 / 3 : ℝ) • localResidual (g 0) (β 0) (lam k 0) (z k) (u k 0) := by
        ext j
        simp only [localResidual_eq, g, β, u, lam, z, state, nextState,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hres, norm_smul, Real.norm_of_nonneg (by norm_num)]
    · obtain rfl : i = 0 := Fin.eq_zero i
      rfl
  refine ⟨u, lam, z, rfl, rfl, rfl, fun _ ↦ zero_lt_one, by simp [α],
    fun i ↦ by fin_cases i; norm_num [β],
    zero_lt_one, fun _ ↦ by norm_num [σ], fun i ↦ by fin_cases i; exact hσ_lt,
    fun i ↦ by fin_cases i; exact hsmooth, fun i ↦ by fin_cases i; exact hconv, hseq, ?_⟩
  have hu1_eq : u 1 0 = (1 / 3 : ℝ) • z₀ := by
    change (nextState (0, 0, z₀)).1 0 = (1 / 3 : ℝ) • z₀
    ext j
    simp only [nextState, localResidual_eq, g, β,
      PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hz1_eq : z 1 = (1 / 3 : ℝ) • z₀ := by
    change (nextState (0, 0, z₀)).2.2 = (1 / 3 : ℝ) • z₀
    ext j
    simp only [nextState, memoryServerAgg_eq, vanillaServerAgg_eq, localResidual_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, g, α, β, δ,
      PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hlam1_eq : lam 1 0 = (2 / 3 : ℝ) • z₀ := by
    change (nextState (0, 0, z₀)).2.1 0 = (2 / 3 : ℝ) • z₀
    ext j
    simp only [nextState, localResidual_eq, g, β,
      PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hlhs : ‖u 1 0 - z 1‖ = 0 := by rw [hu1_eq, hz1_eq, sub_self, norm_zero]
  have hrhs : (β 0)⁻¹ * ‖lam 1 0 - lam 0 0‖ = 2 / 3 := by
    have hlam0_eq : lam 0 0 = 0 := rfl
    rw [hlam1_eq, hlam0_eq, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), hzk_norm]
    norm_num [β]
  linarith

/-- Exact multiplier-difference identity for `FedADMM-In`:
for any `FedADMM-In` sequence (`IsFedADMMInSeq`) with `\beta_i > 0`, the dual update yields
`\|u_i^{k+1} - z^k\| = \frac{1}{\beta_i} \|\lambda_i^{k+1} - \lambda_i^k\|` (with `z^k`, rather
than `z^{k+1}`). -/
theorem norm_sub_prev_z_eq_inv_beta_mul_norm_sub_lam {m n : ℕ} {α β σ : Fin m → ℝ} {δ : ℝ}
    (hβ : ∀ i : Fin m, 0 < β i)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u lam : ℕ → ClientVec m n} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFedADMMInSeq α β σ δ g u lam z) (k : ℕ) (i : Fin m) :
    ‖u (k + 1) i - z k‖ = (β i)⁻¹ * ‖lam (k + 1) i - lam k i‖ := by
  have hlam : lam (k + 1) i = lam k i - β i • (u (k + 1) i - z k) := (hseq k).2.1 i
  have hdiff : lam (k + 1) i - lam k i = -(β i • (u (k + 1) i - z k)) := by
    rw [hlam]
    abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (hβ i).le, ← mul_assoc,
    inv_mul_cancel₀ (hβ i).ne', one_mul]

/-- Triangle-inequality bound for `\|u_i^{k+1} - z^{k+1}\|`:
`\|u_i^{k+1} - z^{k+1}\| \le \frac{1}{\beta_i} \|\lambda_i^{k+1} - \lambda_i^k\| +
\|z^{k+1} - z^k\|`, so `\|\lambda_i^{k+1} - \lambda_i^k\| \to 0` and `\|z^{k+1} - z^k\| \to 0`
together imply `\|u_i^{k+1} - z^{k+1}\| \to 0`. -/
theorem tendsto_norm_sub_curr_z_zero {m n : ℕ} {α β σ : Fin m → ℝ} {δ : ℝ}
    (hβ : ∀ i : Fin m, 0 < β i)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u lam : ℕ → ClientVec m n} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFedADMMInSeq α β σ δ g u lam z) (i : Fin m)
    (hlam_conv : Tendsto (fun k ↦ ‖lam (k + 1) i - lam k i‖) atTop (𝓝 0))
    (hz_conv : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖u (k + 1) i - z (k + 1)‖) atTop (𝓝 0) := by
  have hbound : ∀ k : ℕ,
      ‖u (k + 1) i - z (k + 1)‖ ≤
        (β i)⁻¹ * ‖lam (k + 1) i - lam k i‖ + ‖z (k + 1) - z k‖ := fun k ↦ by
    have hsplit : u (k + 1) i - z (k + 1) = (u (k + 1) i - z k) - (z (k + 1) - z k) := by abel
    have htri := hsplit ▸ norm_sub_le (u (k + 1) i - z k) (z (k + 1) - z k)
    rwa [norm_sub_prev_z_eq_inv_beta_mul_norm_sub_lam hβ hseq k i] at htri
  have hrhs : Tendsto
      (fun k ↦ (β i)⁻¹ * ‖lam (k + 1) i - lam k i‖ + ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hlam_conv).add hz_conv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ norm_nonneg _) hbound

/-- Counterexample showing that factoring `\sigma_i^{k_0}` out of the initial tail sum fails for
`k_0 \le k < 2 k_0`:
for `k_0 = 2`, `k = 2` (`k \ge k_0`), and `\sigma_i = 1 / 2 \in (0, \frac{\sqrt{2}}{\sqrt{2}+1})`,
the `j = 1` summand in `\sum_{j=0}^{k_0 - 1} \sigma_i^{k - k_0 - j}` has strictly negative
exponent `(2 : \mathbb{Z}) - 2 - 1 = -1` and the sum equals `3 > 1 = \sigma_i / (1 - \sigma_i)`
(growing as `(1 - \sigma_i^{k_0}) / ((1 - \sigma_i)\sigma_i^{k_0 - 1}) \to \infty` with `k_0`). -/
theorem thm33_line998_counterexample :
    let σ_i : ℝ := 1 / 2
    let k₀ : ℕ := 2
    let k : ℕ := 2
    0 < σ_i ∧ σ_i < Real.sqrt (2 * 1) / (Real.sqrt (2 * 1) + Real.sqrt 1) ∧
    k₀ ≤ k ∧
    ((k : ℤ) - (k₀ : ℤ) - (1 : ℤ) < 0) ∧
    σ_i / (1 - σ_i) < ∑ j ∈ Finset.range k₀, σ_i ^ ((k : ℤ) - (k₀ : ℤ) - (j : ℤ)) := by
  intro σ_i k₀ k
  have hσ_lt : σ_i < Real.sqrt (2 * 1) / (Real.sqrt (2 * 1) + Real.sqrt 1) := by
    have hs2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
    rw [lt_div_iff₀ (by positivity)]
    simp only [σ_i, mul_one, Real.sqrt_one]
    linarith
  refine ⟨by norm_num [σ_i], hσ_lt, le_rfl, by norm_num [k, k₀], ?_⟩
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  norm_num [σ_i, k, k₀]

/-- Sharp `k \ge 2 k_0` tail bound for geometric residual convolutions:
if `0 < \sigma_i < 1`, `0 \le \varepsilon`, `0 \le q_j` for all `j`, `q_j \le M` for `j < k_0`,
`q_j \le \varepsilon` for `j \ge k_0`, and `\sigma_i^{k_0} \le \varepsilon`, then for all
`k \ge 2 k_0`,
`\sum_{j=0}^{k-1} \sigma_i^{k - j} q_j \le \varepsilon (M + 1) \frac{\sigma_i}{1 - \sigma_i}`,
with a uniform constant independent of `k_0` and `k`. -/
theorem convolution_tail_bound_of_ge_two_mul {σ_i ε M : ℝ} (hσ_pos : 0 < σ_i) (hσ_lt1 : σ_i < 1)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) {q : ℕ → ℝ} (hq_nn : ∀ j : ℕ, 0 ≤ q j)
    {k₀ : ℕ} (hq_head : ∀ j < k₀, q j ≤ M) (hq_tail : ∀ j, k₀ ≤ j → q j ≤ ε)
    (hpow_eps : σ_i ^ k₀ ≤ ε) {k : ℕ} (hk : 2 * k₀ ≤ k) :
    ∑ j ∈ Finset.range k, σ_i ^ (k - j) * q j ≤ ε * ((M + 1) * (σ_i / (1 - σ_i))) := by
  have hk₀_le : k₀ ≤ k := by omega
  have h1σ_pos : 0 < 1 - σ_i := sub_pos.mpr hσ_lt1
  have hgeom_le : ∀ r : ℕ, ∑ t ∈ Finset.range r, σ_i ^ (t + 1) ≤ σ_i / (1 - σ_i) := fun r ↦ by
    have hmul : (1 - σ_i) * ∑ t ∈ Finset.range r, σ_i ^ (t + 1) = σ_i - σ_i ^ (r + 1) := by
      rw [Finset.mul_sum]
      have hterm : ∀ t : ℕ, (1 - σ_i) * σ_i ^ (t + 1) = σ_i ^ (t + 1) - σ_i ^ (t + 2) :=
        fun t ↦ by ring
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_range_sub' (fun t ↦ σ_i ^ (t + 1)) r]
      simp
    have hle : (1 - σ_i) * ∑ t ∈ Finset.range r, σ_i ^ (t + 1) ≤ σ_i := by
      rw [hmul]
      linarith [pow_nonneg hσ_pos.le (r + 1)]
    exact (le_div_iff₀ h1σ_pos).mpr (by simpa [mul_comm] using hle)
  have hsplit : ∑ j ∈ Finset.range k, σ_i ^ (k - j) * q j =
      (∑ j ∈ Finset.range k₀, σ_i ^ (k - j) * q j) +
        ∑ j ∈ Finset.Ico k₀ k, σ_i ^ (k - j) * q j := by
    have hunion : Finset.range k = Finset.range k₀ ∪ Finset.Ico k₀ k := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range k₀) (Finset.Ico k₀ k) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_range] at hj1
      rw [Finset.mem_Ico] at hj2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hhead_le : ∑ j ∈ Finset.range k₀, σ_i ^ (k - j) * q j ≤
      ε * (M * (σ_i / (1 - σ_i))) := by
    have hterm : ∀ j ∈ Finset.range k₀,
        σ_i ^ (k - j) * q j ≤ ε * M * σ_i ^ (k₀ - j) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hexp : σ_i ^ (k - j) = σ_i ^ (k - k₀) * σ_i ^ (k₀ - j) := by
        rw [← pow_add, show (k - k₀) + (k₀ - j) = k - j by omega]
      have hpow_le : σ_i ^ (k - k₀) ≤ ε := by
        have hle_k₀ : σ_i ^ (k - k₀) ≤ σ_i ^ k₀ :=
          pow_le_pow_of_le_one hσ_pos.le hσ_lt1.le (by omega : k₀ ≤ k - k₀)
        exact hle_k₀.trans hpow_eps
      have hq_le : q j ≤ M := hq_head j hj
      have h1 : σ_i ^ (k - k₀) * q j ≤ ε * M :=
        mul_le_mul hpow_le hq_le (hq_nn j) hε
      calc σ_i ^ (k - j) * q j
          = (σ_i ^ (k - k₀) * q j) * σ_i ^ (k₀ - j) := by rw [hexp]; ring
        _ ≤ (ε * M) * σ_i ^ (k₀ - j) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hσ_pos.le (k₀ - j))
    have hsum1 : ∑ j ∈ Finset.range k₀, σ_i ^ (k - j) * q j ≤
        (ε * M) * ∑ j ∈ Finset.range k₀, σ_i ^ (k₀ - j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hsum_eq : ∑ j ∈ Finset.range k₀, σ_i ^ (k₀ - j) =
        ∑ t ∈ Finset.range k₀, σ_i ^ (t + 1) := by
      rw [← Finset.sum_range_reflect (fun t ↦ σ_i ^ (t + 1)) k₀]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      congr 1
      omega
    have hsum2 : ∑ j ∈ Finset.range k₀, σ_i ^ (k₀ - j) ≤ σ_i / (1 - σ_i) :=
      hsum_eq ▸ hgeom_le k₀
    have hmul2 := mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hε hM)
    linarith
  have htail_le : ∑ j ∈ Finset.Ico k₀ k, σ_i ^ (k - j) * q j ≤
      ε * (σ_i / (1 - σ_i)) := by
    have hterm : ∀ j ∈ Finset.Ico k₀ k,
        σ_i ^ (k - j) * q j ≤ ε * σ_i ^ (k - j) := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact (mul_le_mul_of_nonneg_left (hq_tail j hj.1)
        (pow_nonneg hσ_pos.le (k - j))).trans_eq (mul_comm _ _)
    have hsum1 : ∑ j ∈ Finset.Ico k₀ k, σ_i ^ (k - j) * q j ≤
        ε * ∑ j ∈ Finset.Ico k₀ k, σ_i ^ (k - j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hmap : Finset.Ico k₀ k =
        (Finset.range (k - k₀)).map ⟨fun t ↦ k₀ + t, add_right_injective k₀⟩ := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - k₀, by omega, by omega⟩, fun ⟨t, h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩
    have hsum_eq : ∑ j ∈ Finset.Ico k₀ k, σ_i ^ (k - j) =
        ∑ t ∈ Finset.range (k - k₀), σ_i ^ (t + 1) := by
      rw [hmap, Finset.sum_map, ← Finset.sum_range_reflect (fun t ↦ σ_i ^ (t + 1)) (k - k₀)]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      simp only [Function.Embedding.coeFn_mk]
      congr 1
      omega
    have hsum2 : ∑ j ∈ Finset.Ico k₀ k, σ_i ^ (k - j) ≤ σ_i / (1 - σ_i) :=
      hsum_eq ▸ hgeom_le (k - k₀)
    exact hsum1.trans (mul_le_mul_of_nonneg_left hsum2 hε)
  linarith

end Papers.arxiv_2402_13989
