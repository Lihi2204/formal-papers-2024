module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Dirk A. Lorenz, Emanuele
   Naldi, "A general framework for inexact splitting algorithms with relative errors and
   applications to Chambolle-Pock and Davis-Yin methods", arXiv:2407.05893,
   https://arxiv.org/abs/2407.05893. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05893.Prelims

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Degenerate Preconditioned Hybrid Proximal Extragradient (HPE) Method

Formalization of Section 2 of Alves–Lorenz–Naldi (`arXiv:2407.05893`):

- `DegenerateHPEIter`: the degenerate preconditioned HPE iteration `\eqref{eq:HPE-inclusion}`–
  `\eqref{eq:HPE-update}`.
- `remark_exact_sigma_zero`: Remark 2.2 ($\sigma = 0$ exact preconditioned proximal point step).
- `prop_fundamental_estimates_HPE`: Proposition 2.3 (fundamental estimates i–iv).
- `prop_HPE_bounded_and_weak_cluster`: Proposition 2.4 (boundedness of $\tilde{u}^k$ and weak
  cluster points are zeros of $\mathcal{A}$, generalized beyond onto decompositions
  $\mathcal{M} = \mathcal{C}\mathcal{C}^*$ to arbitrary admissible preconditioners).
- `thm_weak_conv_HPE`: Theorem 2.6 (weak convergence of $\tilde{u}^k$ to a zero of $\mathcal{A}$,
  similarly generalized to arbitrary admissible preconditioners).
- `ReducedHPEIter`, `precondInvOp`, `thm_convergence_reduced_HPE`: Algorithm 1
  and Theorem 2.7, repaired by adding the required
  surjectivity hypothesis `Function.Surjective C.adjoint` (see `README.md#formalization-notes` and
  `Witnesses.lean`).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal BigOperators

namespace Papers.arxiv_2407_05893

/-! ### Degenerate Preconditioned HPE Iteration and Fundamental Estimates -/

section DegenerateHPE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The degenerate preconditioned HPE iteration `\eqref{eq:HPE-inclusion}`–`\eqref{eq:HPE-update}`
for a preconditioner `M : H →L[ℝ] H`, operator `A : H → Set H`, iterates `u, uTilde, v : ℕ → H`,
stepsizes `lam : ℕ → ℝ`, and relative tolerance `σ ∈ [0, 1)`. -/
structure DegenerateHPEIter (M : H →L[ℝ] H) (A : H → Set H)
    (u uTilde v : ℕ → H) (lam : ℕ → ℝ) (σ : ℝ) : Prop where
  lam_pos : ∀ k : ℕ, 0 < lam k
  sigma_nonneg : 0 ≤ σ
  sigma_lt_one : σ < 1
  inclusion : ∀ k : ℕ, M (v (k + 1)) ∈ A (uTilde (k + 1))
  error_cond : ∀ k : ℕ,
    MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) ≤
      σ * MonotoneOperator.metricNorm M (uTilde (k + 1) - u k)
  update : ∀ k : ℕ, u (k + 1) = u k - lam (k + 1) • v (k + 1)

/-- **Remark 2.2**: when $\sigma = 0$, the error criterion forces
$\mathcal{M}(\lambda_{k+1} v^{k+1} + \tilde{u}^{k+1} - u^k) = 0$, so
$\mathcal{M}(u^k - \tilde{u}^{k+1}) \in (\lambda_{k+1} \mathcal{A})(\tilde{u}^{k+1})$ and
$\mathcal{M} u^{k+1} = \mathcal{M} \tilde{u}^{k+1}$. -/
theorem remark_exact_sigma_zero {M : H →L[ℝ] H} (hM : M.IsPositive)
    {A : H → Set H} {u uTilde v : ℕ → H} {lam : ℕ → ℝ}
    (hIter : DegenerateHPEIter M A u uTilde v lam 0) (k : ℕ) :
    M (lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) = 0 ∧
      M (u k - uTilde (k + 1)) ∈ MonotoneOperator.opSmul (lam (k + 1)) A (uTilde (k + 1)) ∧
      M (u (k + 1)) = M (uTilde (k + 1)) := by
  have herr := hIter.error_cond k
  rw [zero_mul] at herr
  have hnorm0 :
      MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) = 0 :=
    le_antisymm herr (MonotoneOperator.metricNorm_nonneg _ _)
  have hM0 : M (lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) = 0 :=
    (MonotoneOperator.metricNorm_eq_zero_iff_of_isPositive hM).mp hnorm0
  have hstep : M (u k - uTilde (k + 1)) = lam (k + 1) • M (v (k + 1)) := by
    have hlin : M (u k - uTilde (k + 1)) - lam (k + 1) • M (v (k + 1)) = 0 := by
      rw [← map_smul, ← map_sub, show (u k - uTilde (k + 1)) - lam (k + 1) • v (k + 1) =
          -(lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) by abel, map_neg, hM0, neg_zero]
    exact sub_eq_zero.mp hlin
  have hmem : M (u k - uTilde (k + 1)) ∈
      MonotoneOperator.opSmul (lam (k + 1)) A (uTilde (k + 1)) := by
    rw [hstep, MonotoneOperator.mem_opSmul_iff]
    exact ⟨M (v (k + 1)), hIter.inclusion k, rfl⟩
  have hMu : M (u (k + 1)) = M (uTilde (k + 1)) := by
    rw [hIter.update k, map_sub, map_smul]
    have hlin : M (u k) - lam (k + 1) • M (v (k + 1)) - M (uTilde (k + 1)) = 0 := by
      rw [sub_right_comm, ← map_sub, ← hstep, map_sub, sub_self]
    exact sub_eq_zero.mp hlin
  exact ⟨hM0, hmem, hMu⟩

private lemma metricNorm_smul_step_le {M : H →L[ℝ] H} (hM : M.IsPositive)
    {A : H → Set H} {u uTilde v : ℕ → H} {lam : ℕ → ℝ} {σ : ℝ}
    (hIter : DegenerateHPEIter M A u uTilde v lam σ) (k : ℕ) :
    (1 - σ) * MonotoneOperator.metricNorm M (uTilde (k + 1) - u k) ≤
        MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1)) ∧
      MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1)) ≤
        (1 + σ) * MonotoneOperator.metricNorm M (uTilde (k + 1) - u k) := by
  have herr := hIter.error_cond k
  have htri₁ := MonotoneOperator.metricNorm_add_le_of_isPositive hM
    (lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) (-(uTilde (k + 1) - u k))
  have hid₁ : (lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) + -(uTilde (k + 1) - u k) =
      lam (k + 1) • v (k + 1) := by abel
  rw [hid₁, MonotoneOperator.metricNorm_neg] at htri₁
  have htri₂ := MonotoneOperator.metricNorm_add_le_of_isPositive hM
    (lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) (-(lam (k + 1) • v (k + 1)))
  have hid₂ : (lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) + -(lam (k + 1) • v (k + 1)) =
      uTilde (k + 1) - u k := by abel
  rw [hid₂, MonotoneOperator.metricNorm_neg] at htri₂
  constructor <;> linarith

private lemma metricNorm_step_descent {M : H →L[ℝ] H} (hM : M.IsPositive)
    {A : H → Set H} (hA : MonotoneOperator.IsSetMonotone A)
    {uStar : H} (huStar : uStar ∈ MonotoneOperator.zeroSet A)
    {u uTilde v : ℕ → H} {lam : ℕ → ℝ} {σ : ℝ}
    (hIter : DegenerateHPEIter M A u uTilde v lam σ) (k : ℕ) :
    MonotoneOperator.metricNorm M (u (k + 1) - uStar) ^ 2 +
        (1 - σ ^ 2) * MonotoneOperator.metricNorm M (u k - uTilde (k + 1)) ^ 2 ≤
      MonotoneOperator.metricNorm M (u k - uStar) ^ 2 := by
  have hpol1 := metricNorm_sq_sub_metricNorm_sq hM (u k - uStar) (u (k + 1) - uStar)
  have hpol2 :=
    metricNorm_sq_sub_metricNorm_sq hM (u k - uTilde (k + 1)) (u (k + 1) - uTilde (k + 1))
  have hsub1 : (u k - uStar) - (u (k + 1) - uStar) = u k - u (k + 1) := by abel
  have hsub2 : (u k - uTilde (k + 1)) - (u (k + 1) - uTilde (k + 1)) = u k - u (k + 1) := by abel
  rw [hsub1] at hpol1
  rw [hsub2] at hpol2
  have hdiff : MonotoneOperator.metricNorm M (u k - uStar) ^ 2 -
      MonotoneOperator.metricNorm M (u (k + 1) - uStar) ^ 2 =
      MonotoneOperator.metricNorm M (u k - uTilde (k + 1)) ^ 2 -
        MonotoneOperator.metricNorm M (u (k + 1) - uTilde (k + 1)) ^ 2 +
        2 * ⟪u k - u (k + 1), M (uTilde (k + 1) - uStar)⟫_ℝ := by
    have hinner : ⟪u k - u (k + 1), M (u (k + 1) - uStar)⟫_ℝ -
        ⟪u k - u (k + 1), M (u (k + 1) - uTilde (k + 1))⟫_ℝ =
        ⟪u k - u (k + 1), M (uTilde (k + 1) - uStar)⟫_ℝ := by
      rw [← inner_sub_right, ← map_sub]
      congr 2
      abel
    linarith
  have hupd : u k - u (k + 1) = lam (k + 1) • v (k + 1) := by
    rw [hIter.update k]; abel
  have hmono_ip : 0 ≤ ⟪u k - u (k + 1), M (uTilde (k + 1) - uStar)⟫_ℝ := by
    rw [hupd, real_inner_smul_left, ← MonotoneOperator.inner_symm_of_isPositive hM,
      real_inner_comm]
    have hA_ip : 0 ≤ ⟪uTilde (k + 1) - uStar, M (v (k + 1)) - 0⟫_ℝ :=
      hA (hIter.inclusion k) (MonotoneOperator.mem_zeroSet_iff.mp huStar)
    rw [sub_zero] at hA_ip
    exact mul_nonneg (hIter.lam_pos (k + 1)).le hA_ip
  have hupd2 : u (k + 1) - uTilde (k + 1) = -(lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) := by
    rw [hIter.update k]; abel
  have herr_sq : MonotoneOperator.metricNorm M (u (k + 1) - uTilde (k + 1)) ^ 2 ≤
      σ ^ 2 * MonotoneOperator.metricNorm M (u k - uTilde (k + 1)) ^ 2 := by
    rw [hupd2, MonotoneOperator.metricNorm_neg]
    have herr := hIter.error_cond k
    have hneg : uTilde (k + 1) - u k = -(u k - uTilde (k + 1)) := by abel
    rw [hneg, MonotoneOperator.metricNorm_neg] at herr
    have hsq := pow_le_pow_left₀ (MonotoneOperator.metricNorm_nonneg _ _) herr 2
    simpa [mul_pow] using hsq
  linarith

/-- **Proposition 2.3 (Fundamental estimates)**:
for any maximal monotone `A`, zero `uStar` of `A`, PSD bounded linear `M`, and sequences
satisfying `\eqref{eq:HPE-inclusion}`–`\eqref{eq:HPE-update}`:
1. $(1-\sigma)\|\tilde{u}^{k+1}-u^k\|_M \le \|\lambda_{k+1} v^{k+1}\|_M \le
   (1+\sigma)\|\tilde{u}^{k+1}-u^k\|_M$;
2. $\|u^{k+1}-u^*\|_M^2 + (1-\sigma^2)\|u^k-\tilde{u}^{k+1}\|_M^2 \le \|u^k-u^*\|_M^2$;
3. $\|u^{k+1}-u^*\|_M^2 + (1-\sigma^2)\sum_{i=0}^k \|u^i-\tilde{u}^{i+1}\|_M^2 \le
   \|u^0-u^*\|_M^2$;
4. $\|u^k-\tilde{u}^{k+1}\|_M \to 0$, $\|\lambda_k v^k\|_M \to 0$, and
   $\|u^k-\tilde{u}^k\|_M \to 0$.
-/
theorem prop_fundamental_estimates_HPE {M : H →L[ℝ] H} (hM : M.IsPositive)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {uStar : H} (huStar : uStar ∈ MonotoneOperator.zeroSet A)
    {u uTilde v : ℕ → H} {lam : ℕ → ℝ} {σ : ℝ}
    (hIter : DegenerateHPEIter M A u uTilde v lam σ) :
    (∀ k : ℕ, (1 - σ) * MonotoneOperator.metricNorm M (uTilde (k + 1) - u k) ≤
        MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1)) ∧
      MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1)) ≤
        (1 + σ) * MonotoneOperator.metricNorm M (uTilde (k + 1) - u k)) ∧
    (∀ k : ℕ, MonotoneOperator.metricNorm M (u (k + 1) - uStar) ^ 2 +
        (1 - σ ^ 2) * MonotoneOperator.metricNorm M (u k - uTilde (k + 1)) ^ 2 ≤
      MonotoneOperator.metricNorm M (u k - uStar) ^ 2) ∧
    (∀ k : ℕ, MonotoneOperator.metricNorm M (u (k + 1) - uStar) ^ 2 +
        (1 - σ ^ 2) * ∑ i ∈ Finset.range (k + 1),
          MonotoneOperator.metricNorm M (u i - uTilde (i + 1)) ^ 2 ≤
      MonotoneOperator.metricNorm M (u 0 - uStar) ^ 2) ∧
    (Tendsto (fun k ↦ MonotoneOperator.metricNorm M (u k - uTilde (k + 1))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ MonotoneOperator.metricNorm M (lam k • v k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ MonotoneOperator.metricNorm M (u k - uTilde k)) atTop (𝓝 0)) := by
  have h1 : ∀ k, _ := metricNorm_smul_step_le hM hIter
  have h2 : ∀ k, _ := metricNorm_step_descent hM hA.isSetMonotone huStar hIter
  have h3 : ∀ k : ℕ, MonotoneOperator.metricNorm M (u (k + 1) - uStar) ^ 2 +
      (1 - σ ^ 2) * ∑ i ∈ Finset.range (k + 1),
        MonotoneOperator.metricNorm M (u i - uTilde (i + 1)) ^ 2 ≤
      MonotoneOperator.metricNorm M (u 0 - uStar) ^ 2 := by
    intro k
    induction k with
    | zero =>
      simpa using h2 0
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hk1 := h2 (k + 1)
      linarith
  have h1ms_pos : 0 < 1 - σ ^ 2 := by
    nlinarith [hIter.sigma_nonneg, hIter.sigma_lt_one]
  have hsummable : Summable (fun k ↦ MonotoneOperator.metricNorm M (u k - uTilde (k + 1)) ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (c := MonotoneOperator.metricNorm M (u 0 - uStar) ^ 2 / (1 - σ ^ 2)) fun k ↦ ?_
    rcases k with _ | k
    · simp only [Finset.range_zero, Finset.sum_empty]
      exact div_nonneg (sq_nonneg _) h1ms_pos.le
    · have hk := h3 k
      have hdrop : (1 - σ ^ 2) * ∑ i ∈ Finset.range (k + 1),
          MonotoneOperator.metricNorm M (u i - uTilde (i + 1)) ^ 2 ≤
          MonotoneOperator.metricNorm M (u 0 - uStar) ^ 2 := by
        linarith [sq_nonneg (MonotoneOperator.metricNorm M (u (k + 1) - uStar))]
      exact (le_div_iff₀ h1ms_pos).mpr (by linarith)
  have hsq_lim : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (u k - uTilde (k + 1)) ^ 2)
      atTop (𝓝 0) :=
    hsummable.tendsto_atTop_zero
  have hnorm_lim : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (u k - uTilde (k + 1)))
      atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (MonotoneOperator.metricNorm_nonneg _ _)
  have hv_succ_lim : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ MonotoneOperator.metricNorm_nonneg _ _) (fun k ↦ ?_)
      (by simpa using hnorm_lim.const_mul (1 + σ))
    have hle := (h1 k).2
    have hneg : uTilde (k + 1) - u k = -(u k - uTilde (k + 1)) := by abel
    rwa [hneg, MonotoneOperator.metricNorm_neg] at hle
  have hv_lim : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (lam k • v k)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hv_succ_lim
  have hu_succ_lim : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (u (k + 1) - uTilde (k + 1)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ MonotoneOperator.metricNorm_nonneg _ _) (fun k ↦ ?_)
      (by simpa using hnorm_lim.const_mul σ)
    have hupd : u (k + 1) - uTilde (k + 1) =
        -(lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) := by
      rw [hIter.update k]; abel
    rw [hupd, MonotoneOperator.metricNorm_neg]
    have herr := hIter.error_cond k
    have hneg : uTilde (k + 1) - u k = -(u k - uTilde (k + 1)) := by abel
    rwa [hneg, MonotoneOperator.metricNorm_neg] at herr
  have hu_lim : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (u k - uTilde k)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hu_succ_lim
  exact ⟨h1, h2, h3, hnorm_lim, hv_lim, hu_lim⟩

end DegenerateHPE

/-! ### Boundedness, Weak Cluster Points, and Weak Convergence -/

section WeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma tendsto_metricNorm_apply_zero_of_hpe
    {M : H →L[ℝ] H} (hM : M.IsPositive)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {uStar : H} (huStar : uStar ∈ MonotoneOperator.zeroSet A)
    {u uTilde v : ℕ → H} {lam : ℕ → ℝ} {σ : ℝ}
    (hIter : DegenerateHPEIter M A u uTilde v lam σ)
    (hlam_inf : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ lam k) :
    Tendsto (fun k ↦ MonotoneOperator.metricNorm M (v (k + 1))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ M (v (k + 1))) atTop (𝓝 0) := by
  obtain ⟨c, hc_pos, hc_le⟩ := hlam_inf
  have hprop := prop_fundamental_estimates_HPE hM hA huStar hIter
  have hv_lim : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1)))
      atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hprop.2.2.2.2.1
  have hv_metric : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (v (k + 1))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ MonotoneOperator.metricNorm_nonneg _ _) (fun k ↦ ?_)
      (by simpa using hv_lim.const_mul c⁻¹)
    have hlam_pos : 0 < lam (k + 1) := hIter.lam_pos (k + 1)
    have hsm := MonotoneOperator.metricNorm_smul M (lam (k + 1)) (v (k + 1))
    rw [abs_of_pos hlam_pos] at hsm
    calc MonotoneOperator.metricNorm M (v (k + 1))
        = (lam (k + 1))⁻¹ * MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1)) := by
          rw [hsm, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
      _ ≤ c⁻¹ * MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos (hc_le (k + 1)))
            (MonotoneOperator.metricNorm_nonneg _ _)
  have hMv : Tendsto (fun k ↦ M (v (k + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_apply_le_sqrt_norm_mul_metricNorm hM (v (k + 1)))
      (by simpa using hv_metric.const_mul (Real.sqrt ‖M‖))
  exact ⟨hv_metric, hMv⟩

/-- **Proposition 2.4 (Boundedness and weak subsequential convergence)**, generalized to any
admissible preconditioner `M` without requiring an onto decomposition $M = C C^*$:
the sequence $\tilde{u}^k$ is bounded and every weak cluster point of $\tilde{u}^k$ is a zero of
`A`. -/
theorem prop_HPE_bounded_and_weak_cluster
    {M : H →L[ℝ] H} {A : H → Set H} {L : ℝ≥0}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {uStar : H} (huStar : uStar ∈ MonotoneOperator.zeroSet A)
    (hAdm : IsAdmissiblePreconditioner M A)
    (hLip : IsSingleValuedInvOn M A L)
    {u uTilde v : ℕ → H} {lam : ℕ → ℝ} {σ : ℝ}
    (hIter : DegenerateHPEIter M A u uTilde v lam σ)
    (hlam_inf : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ lam k) :
    Bornology.IsBounded (Set.range uTilde) ∧
      ∀ uBar : H, (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (uTilde (φ k))) atTop (𝓝 (toWeakSpace ℝ H uBar))) →
        uBar ∈ MonotoneOperator.zeroSet A := by
  have hprop := prop_fundamental_estimates_HPE hAdm.isPositive hA huStar hIter
  obtain ⟨hv_metric, hMv⟩ := tendsto_metricNorm_apply_zero_of_hpe
    hAdm.isPositive hA huStar hIter hlam_inf
  have huStar_mem : M uStar ∈ precondMap M A uStar :=
    mem_precondMap_iff.mpr (by simpa using MonotoneOperator.mem_zeroSet_iff.mp huStar)
  have hu_bd : ∀ k : ℕ, MonotoneOperator.metricNorm M (u (k + 1) - uStar) ≤
      MonotoneOperator.metricNorm M (u 0 - uStar) := fun k ↦ by
    have hk := hprop.2.2.1 k
    have hsum_nn : 0 ≤ (1 - σ ^ 2) * ∑ i ∈ Finset.range (k + 1),
        MonotoneOperator.metricNorm M (u i - uTilde (i + 1)) ^ 2 := by
      refine mul_nonneg ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      nlinarith [hIter.sigma_nonneg, hIter.sigma_lt_one]
    have hsq : MonotoneOperator.metricNorm M (u (k + 1) - uStar) ^ 2 ≤
        MonotoneOperator.metricNorm M (u 0 - uStar) ^ 2 := by linarith
    exact le_of_sq_le_sq hsq (MonotoneOperator.metricNorm_nonneg _ _)
  have huTilde_metric_bd : ∀ k : ℕ, MonotoneOperator.metricNorm M (uTilde (k + 1) - uStar) ≤
      MonotoneOperator.metricNorm M (u (k + 1) - uStar) +
        MonotoneOperator.metricNorm M (u (k + 1) - uTilde (k + 1)) := fun k ↦ by
    have htri := MonotoneOperator.metricNorm_add_le_of_isPositive hAdm.isPositive
      (u (k + 1) - uStar) (-(u (k + 1) - uTilde (k + 1)))
    rw [MonotoneOperator.metricNorm_neg] at htri
    simpa [show (u (k + 1) - uStar) + -(u (k + 1) - uTilde (k + 1)) =
      uTilde (k + 1) - uStar by abel] using htri
  obtain ⟨Bv, hBv⟩ := isBounded_iff_forall_norm_le.mp hv_metric.cauchySeq.isBounded_range
  obtain ⟨Bdiff, hBdiff⟩ := isBounded_iff_forall_norm_le.mp
    ((tendsto_add_atTop_iff_nat 1).mpr hprop.2.2.2.2.2).cauchySeq.isBounded_range
  let Cbd : ℝ := (L : ℝ) * Real.sqrt ‖M‖ *
    (max 0 Bv + MonotoneOperator.metricNorm M (u 0 - uStar) + max 0 Bdiff) + ‖uStar‖
  have hbd_succ : ∀ k : ℕ, ‖uTilde (k + 1)‖ ≤ Cbd := fun k ↦ by
    have hmem_k : M (v (k + 1) + uTilde (k + 1)) ∈ precondMap M A (uTilde (k + 1)) := by
      rw [mem_precondMap_iff, map_add, add_sub_cancel_right]
      exact hIter.inclusion k
    have hlip := norm_sub_le_of_isSingleValuedInvOn_mem_precondMap
      hLip hAdm.isPositive hmem_k huStar_mem
    have htri := MonotoneOperator.metricNorm_add_le_of_isPositive hAdm.isPositive
      (v (k + 1)) (uTilde (k + 1) - uStar)
    have hid : v (k + 1) + (uTilde (k + 1) - uStar) = v (k + 1) + uTilde (k + 1) - uStar := by
      abel
    rw [hid] at htri
    have hv_le : MonotoneOperator.metricNorm M (v (k + 1)) ≤ max 0 Bv :=
      (le_abs_self _).trans ((hBv _ (mem_range_self k)).trans (le_max_right 0 Bv))
    have hdiff_le : MonotoneOperator.metricNorm M (u (k + 1) - uTilde (k + 1)) ≤ max 0 Bdiff :=
      (le_abs_self _).trans ((hBdiff _ (mem_range_self k)).trans (le_max_right 0 Bdiff))
    have hut_le : MonotoneOperator.metricNorm M (v (k + 1) + uTilde (k + 1) - uStar) ≤
        max 0 Bv + MonotoneOperator.metricNorm M (u 0 - uStar) + max 0 Bdiff := by
      linarith [huTilde_metric_bd k, hu_bd k]
    have hmul : (L : ℝ) * Real.sqrt ‖M‖ *
        MonotoneOperator.metricNorm M (v (k + 1) + uTilde (k + 1) - uStar) ≤
        (L : ℝ) * Real.sqrt ‖M‖ *
          (max 0 Bv + MonotoneOperator.metricNorm M (u 0 - uStar) + max 0 Bdiff) :=
      mul_le_mul_of_nonneg_left hut_le (mul_nonneg L.coe_nonneg (Real.sqrt_nonneg _))
    have hnorm : ‖uTilde (k + 1)‖ ≤ ‖uTilde (k + 1) - uStar‖ + ‖uStar‖ := by
      simpa using norm_le_norm_sub_add (uTilde (k + 1)) uStar
    dsimp only [Cbd]
    linarith
  have hbd : Bornology.IsBounded (Set.range uTilde) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max ‖uTilde 0‖ Cbd, ?_⟩
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => exact le_max_left _ _
    | succ k => exact (hbd_succ k).trans (le_max_right _ _)
  refine ⟨hbd, fun uBar ⟨φ, hφ, hw⟩ ↦ ?_⟩
  have hMv_sub : Tendsto (fun k ↦ M (v (φ (k + 1)))) atTop (𝓝 0) := by
    have hφ_succ : Tendsto (fun k ↦ φ (k + 1) - 1) atTop atTop :=
      (tendsto_sub_atTop_nat 1).comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
    have hsub := hMv.comp hφ_succ
    refine hsub.congr fun k ↦ ?_
    have hpos : 1 ≤ φ (k + 1) := by
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      exact hk1.trans (hφ.id_le (k + 1))
    simp [Nat.sub_add_cancel hpos]
  have hw_shift : Tendsto (fun k ↦ toWeakSpace ℝ H (uTilde (φ (k + 1)))) atTop
      (𝓝 (toWeakSpace ℝ H uBar)) :=
    hw.comp (tendsto_add_atTop_nat 1)
  have hmem : ∀ k : ℕ, M (v (φ (k + 1))) ∈ A (uTilde (φ (k + 1))) := fun k ↦ by
    have hpos : 1 ≤ φ (k + 1) := (Nat.le_add_left 1 k).trans (hφ.id_le (k + 1))
    simpa [Nat.sub_add_cancel hpos] using hIter.inclusion (φ (k + 1) - 1)
  exact MonotoneOperator.mem_zeroSet_iff.mpr
    (hA.mem_of_tendsto_toWeakSpace_of_tendsto hw_shift hMv_sub hmem)

private lemma tendsto_toWeakSpace_of_bounded_of_unique_cluster
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {x : ℕ → E} {xStar : E}
    (hbd : Bornology.IsBounded (Set.range x))
    (huniq : ∀ xAlt : E, (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ E xAlt))) →
      xAlt = xStar) :
    Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xStar)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ε ≤ |f (x m) - f xStar| := fun n ↦ by
    simpa [Real.dist_eq] using hfreq n
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
    fun _ prev ↦ Classical.choose (hex (prev + 1))
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (Classical.choose_spec (hex (ψ k + 1))).1
  have hψ_far : ∀ k, ε ≤ |f (x (ψ k)) - f xStar| := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k => exact (Classical.choose_spec (hex (ψ k + 1))).2
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbd
  have hbd_sub : Bornology.IsBounded (Set.range (fun k ↦ x (ψ k))) :=
    isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨k, rfl⟩; exact hR _ (mem_range_self _)⟩
  obtain ⟨xAlt, χ, hχ, hχ_weak⟩ := exists_subseq_tendsto_toWeakSpace_of_bounded hbd_sub
  have hxAlt_eq : xAlt = xStar := huniq xAlt ⟨ψ ∘ χ, hψ_strict.comp hχ, hχ_weak⟩
  rw [hxAlt_eq] at hχ_weak
  have hf_lim : Tendsto (fun k ↦ f (x (ψ (χ k)))) atTop (𝓝 (f xStar)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hχ_weak) f
  rw [Metric.tendsto_atTop] at hf_lim
  obtain ⟨N, hN⟩ := hf_lim ε hε
  have hle := hψ_far (χ N)
  have hlt := hN N le_rfl
  rw [Real.dist_eq] at hlt
  linarith

/-- **Theorem 2.6 (Weak convergence of the iterates)**, generalized
to any admissible preconditioner `M` without requiring an onto decomposition $M = C C^*$:
if `A` is maximal monotone with a zero, `M` is admissible for `A`, `(M + A)⁻¹` is single-valued
and `L`-Lipschitz on its domain, and `inf_k lam_k > 0`, then $\tilde{u}^k$ converges weakly to a
zero $u^*$ of `A`. -/
theorem thm_weak_conv_HPE [CompleteSpace H]
    {M : H →L[ℝ] H} {A : H → Set H} {L : ℝ≥0}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hne : (MonotoneOperator.zeroSet A).Nonempty)
    (hAdm : IsAdmissiblePreconditioner M A)
    (hLip : IsSingleValuedInvOn M A L)
    {u uTilde v : ℕ → H} {lam : ℕ → ℝ} {σ : ℝ}
    (hIter : DegenerateHPEIter M A u uTilde v lam σ)
    (hlam_inf : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ lam k) :
    ∃ uStar : H, uStar ∈ MonotoneOperator.zeroSet A ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (uTilde k)) atTop (𝓝 (toWeakSpace ℝ H uStar)) := by
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨hbd, hcluster⟩ := prop_HPE_bounded_and_weak_cluster hA hu₀ hAdm hLip hIter hlam_inf
  obtain ⟨uStar, φ, hφ, hφ_weak⟩ := exists_subseq_tendsto_toWeakSpace_of_bounded hbd
  have huStar_zero : uStar ∈ MonotoneOperator.zeroSet A := hcluster uStar ⟨φ, hφ, hφ_weak⟩
  have hlimit_exists : ∀ x ∈ MonotoneOperator.zeroSet A, ∃ l : ℝ,
      Tendsto (fun k ↦ MonotoneOperator.metricNorm M (uTilde k - x)) atTop (𝓝 l) := by
    intro x hx
    have hprop := prop_fundamental_estimates_HPE hAdm.isPositive hA hx hIter
    have hanti : Antitone (fun k ↦ MonotoneOperator.metricNorm M (u k - x) ^ 2) :=
      antitone_nat_of_succ_le fun k ↦ by
        have hk := hprop.2.1 k
        have hnn : 0 ≤ (1 - σ ^ 2) * MonotoneOperator.metricNorm M (u k - uTilde (k + 1)) ^ 2 :=
          mul_nonneg (by nlinarith [hIter.sigma_nonneg, hIter.sigma_lt_one]) (sq_nonneg _)
        linarith
    have hbdd : BddBelow (Set.range (fun k ↦ MonotoneOperator.metricNorm M (u k - x) ^ 2)) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
    have hl2 := tendsto_atTop_ciInf hanti hbdd
    have hl_norm : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (u k - x)) atTop
        (𝓝 (Real.sqrt (⨅ k, MonotoneOperator.metricNorm M (u k - x) ^ 2))) :=
      (Real.continuous_sqrt.tendsto _ |>.comp hl2).congr fun k ↦
        Real.sqrt_sq (MonotoneOperator.metricNorm_nonneg _ _)
    have hdiff_lim : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (uTilde k - u k)) atTop (𝓝 0) :=
      hprop.2.2.2.2.2.congr fun k ↦ by
        rw [show uTilde k - u k = -(u k - uTilde k) by abel, MonotoneOperator.metricNorm_neg]
    have hcs_lim : Tendsto (fun k ↦ ⟪uTilde k - u k, M (u k - x)⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k ↦
          MonotoneOperator.metricNorm M (uTilde k - u k) *
            MonotoneOperator.metricNorm M (u k - x)) (fun k ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        exact MonotoneOperator.abs_inner_le_metricNorm_of_isPositive hAdm.isPositive _ _
      · simpa using hdiff_lim.mul hl_norm
    have hsq_lim : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (uTilde k - x) ^ 2) atTop
        (𝓝 (Real.sqrt (⨅ k, MonotoneOperator.metricNorm M (u k - x) ^ 2) ^ 2)) := by
      have hid : (fun k ↦ MonotoneOperator.metricNorm M (uTilde k - x) ^ 2) =
          fun k ↦ MonotoneOperator.metricNorm M (uTilde k - u k) ^ 2 +
            MonotoneOperator.metricNorm M (u k - x) ^ 2 +
            2 * ⟪uTilde k - u k, M (u k - x)⟫_ℝ := by
        funext k
        have hsplit : uTilde k - x = (uTilde k - u k) + (u k - x) := by abel
        rw [hsplit, MonotoneOperator.metricNorm_add_sq_of_isPositive hAdm.isPositive]
        ring
      rw [hid]
      have hl_sq : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (u k - x) ^ 2) atTop
          (𝓝 (Real.sqrt (⨅ k, MonotoneOperator.metricNorm M (u k - x) ^ 2) ^ 2)) :=
        ((continuous_pow 2).tendsto _).comp hl_norm
      simpa using (((continuous_pow 2).tendsto 0).comp hdiff_lim).add hl_sq |>.add
        (hcs_lim.const_mul 2)
    refine ⟨Real.sqrt (Real.sqrt (⨅ k, MonotoneOperator.metricNorm M (u k - x) ^ 2) ^ 2), ?_⟩
    exact (Real.continuous_sqrt.tendsto _ |>.comp hsq_lim).congr fun k ↦
      Real.sqrt_sq (MonotoneOperator.metricNorm_nonneg _ _)
  have hunique : ∀ uAlt : H, (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (uTilde (ψ k))) atTop (𝓝 (toWeakSpace ℝ H uAlt))) →
      uAlt = uStar := by
    intro uAlt ⟨ψ, hψ, hψ_weak⟩
    have huAlt_zero : uAlt ∈ MonotoneOperator.zeroSet A := hcluster uAlt ⟨ψ, hψ, hψ_weak⟩
    have hzero_norm : MonotoneOperator.metricNorm M (uStar - uAlt) = 0 := by
      by_contra hne0
      have hpos : 0 < MonotoneOperator.metricNorm M (uStar - uAlt) :=
        lt_of_le_of_ne (MonotoneOperator.metricNorm_nonneg _ _) (Ne.symm hne0)
      obtain ⟨lStar, hlStar⟩ := hlimit_exists uStar huStar_zero
      obtain ⟨lAlt, hlAlt⟩ := hlimit_exists uAlt huAlt_zero
      have h1 := opial_seminorm_liminf_lt hAdm.isPositive hφ_weak hpos
      have hpos' : 0 < MonotoneOperator.metricNorm M (uAlt - uStar) := by
        rwa [show uAlt - uStar = -(uStar - uAlt) by abel, MonotoneOperator.metricNorm_neg]
      have h2 := opial_seminorm_liminf_lt hAdm.isPositive hψ_weak hpos'
      have e1 : Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (uTilde (φ k) - uStar)) atTop =
          lStar := (hlStar.comp hφ.tendsto_atTop).liminf_eq
      have e2 : Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (uTilde (φ k) - uAlt)) atTop =
          lAlt := (hlAlt.comp hφ.tendsto_atTop).liminf_eq
      have e3 : Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (uTilde (ψ k) - uAlt)) atTop =
          lAlt := (hlAlt.comp hψ.tendsto_atTop).liminf_eq
      have e4 : Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (uTilde (ψ k) - uStar)) atTop =
          lStar := (hlStar.comp hψ.tendsto_atTop).liminf_eq
      rw [e1, e2] at h1
      rw [e3, e4] at h2
      linarith
    have hM_eq : M uStar = M uAlt :=
      sub_eq_zero.mp (map_sub M uStar uAlt ▸
        (MonotoneOperator.metricNorm_eq_zero_iff_of_isPositive hAdm.isPositive).mp hzero_norm)
    have hfix1 : precondProxOp M A uStar = uStar :=
      hAdm.precondProxOp_eq_self_of_zero_mem (MonotoneOperator.mem_zeroSet_iff.mp huStar_zero)
    have hfix2 : precondProxOp M A uAlt = uAlt :=
      hAdm.precondProxOp_eq_self_of_zero_mem (MonotoneOperator.mem_zeroSet_iff.mp huAlt_zero)
    have hprox_eq : precondProxOp M A uStar = precondProxOp M A uAlt := by
      rw [hAdm.eq_precondProxOp_iff, ← hM_eq, ← hAdm.eq_precondProxOp_iff]
    rw [← hfix2, ← hprox_eq, hfix1]
  exact ⟨uStar, huStar_zero, tendsto_toWeakSpace_of_bounded_of_unique_cluster hbd hunique⟩

end WeakConvergence

/-! ### Reduced HPE Iteration and Repaired Theorem 2.7 -/

section PrecondInvOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single-valued preconditioned inverse operator $y \mapsto (M + A)^{-1}(y)$, returning `0` when
$y$ admits no preimage (totalized fallback). -/
noncomputable def precondInvOp (M : H →L[ℝ] H) (A : H → Set H) (y : H) : H := by
  classical
  exact if h : ∃ u : H, y ∈ precondMap M A u then Classical.choose h else 0

/-- Totalized-value guard for `precondInvOp`: returns `0` when no solution exists. -/
theorem precondInvOp_eq_zero_of_not_exists {M : H →L[ℝ] H} {A : H → Set H} {y : H}
    (h : ¬ ∃ u : H, y ∈ precondMap M A u) :
    precondInvOp M A y = 0 := by
  classical
  rw [precondInvOp, dite_eq_right_of_eq_false (eq_false h)]

/-- Whenever `M` is an admissible preconditioner of `A`,
`precondInvOp M A (M x) = precondProxOp M A x`. -/
theorem IsAdmissiblePreconditioner.precondInvOp_apply_eq
    {M : H →L[ℝ] H} {A : H → Set H} (hM : IsAdmissiblePreconditioner M A) (x : H) :
    precondInvOp M A (M x) = precondProxOp M A x := by
  classical
  have hex := (hM.unique_sol x).exists
  have hspec : M x ∈ precondMap M A (precondInvOp M A (M x)) := by
    simp only [precondInvOp, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  exact ((hM.eq_precondProxOp_iff).mpr hspec).symm

end PrecondInvOp

section ReducedHPE

variable {H D : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

/-- Reduced preconditioned HPE iteration (`\eqref{eq:reducedHPE-inclusion}`–
`\eqref{eq:reducedHPE-update}`, Algorithm 1 `\label{alg:HPE_r}`). -/
structure ReducedHPEIter (C : D →L[ℝ] H) (A : H → Set H)
    (w z : ℕ → D) (uTilde : ℕ → H) (lam : ℕ → ℝ) (σ : ℝ) : Prop where
  lam_pos : ∀ k : ℕ, 0 < lam k
  sigma_nonneg : 0 ≤ σ
  sigma_lt_one : σ < 1
  inclusion : ∀ k : ℕ, C (z (k + 1)) ∈ A (uTilde (k + 1))
  error_cond : ∀ k : ℕ,
    ‖lam (k + 1) • z (k + 1) + C.adjoint (uTilde (k + 1)) - w k‖ ≤
      σ * ‖C.adjoint (uTilde (k + 1)) - w k‖
  update : ∀ k : ℕ, w (k + 1) = w k - lam (k + 1) • z (k + 1)

/-- **Repaired Theorem 2.7**:
assuming `A` is maximal monotone with a zero, `C : D →L[ℝ] H` is injective with **surjective
adjoint** `Function.Surjective C.adjoint` (omitted in the original paper statement; see
`README.md#formalization-notes` and `Witnesses.lean`), and `C.comp C.adjoint` is an admissible
preconditioner of `A`,
the reduced HPE iterates `w k` converge weakly to some zero `wStar` of
`parallelComp C.adjoint A`. Moreover, $u^* := (C C^* + A)^{-1}(C w^*)$ satisfies
$C w^* \in (C C^* + A)(u^*)$ and $0 \in A(u^*)$, and if $(C C^* + A)^{-1}$ is single-valued and
$L$-Lipschitz on its domain, then $\tilde{u}^k \rightharpoonup u^*$. -/
theorem thm_convergence_reduced_HPE
    {C : D →L[ℝ] H} {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hne : (MonotoneOperator.zeroSet A).Nonempty)
    (_hC_inj : Function.Injective C)
    (hC_surj : Function.Surjective C.adjoint)
    (hAdm : IsAdmissiblePreconditioner (C.comp C.adjoint) A)
    {w z : ℕ → D} {uTilde : ℕ → H} {lam : ℕ → ℝ} {σ : ℝ}
    (hRed : ReducedHPEIter C A w z uTilde lam σ)
    (hlam_inf : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ lam k) :
    ∃ wStar : D, wStar ∈ MonotoneOperator.zeroSet (parallelComp C.adjoint A) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ D (w k)) atTop (𝓝 (toWeakSpace ℝ D wStar)) ∧
      let uStar := precondInvOp (C.comp C.adjoint) A (C wStar)
      C wStar ∈ precondMap (C.comp C.adjoint) A uStar ∧
      uStar ∈ MonotoneOperator.zeroSet A ∧
      (∀ L : ℝ≥0, IsSingleValuedInvOn (C.comp C.adjoint) A L →
        Tendsto (fun k ↦ toWeakSpace ℝ H (uTilde k)) atTop (𝓝 (toWeakSpace ℝ H uStar))) := by
  classical
  let M : H →L[ℝ] H := C.comp C.adjoint
  let u₀ : H := Classical.choose (hC_surj (w 0))
  have hu₀ : C.adjoint u₀ = w 0 := Classical.choose_spec (hC_surj (w 0))
  let v : ℕ → H := fun k ↦ Classical.choose (hC_surj (z k))
  have hv_adj : ∀ k, C.adjoint (v k) = z k := fun k ↦ Classical.choose_spec (hC_surj (z k))
  let u : ℕ → H := Nat.rec u₀ fun k prev ↦ prev - lam (k + 1) • v (k + 1)
  have hu_adj : ∀ k, C.adjoint (u k) = w k := by
    intro k
    induction k with
    | zero => exact hu₀
    | succ k ih =>
      change C.adjoint (u k - lam (k + 1) • v (k + 1)) = w (k + 1)
      rw [map_sub, map_smul, ih, hv_adj, hRed.update k]
  have hIter : DegenerateHPEIter M A u uTilde v lam σ := by
    refine ⟨hRed.lam_pos, hRed.sigma_nonneg, hRed.sigma_lt_one, ?_, ?_, fun _ ↦ rfl⟩
    · intro k
      change C (C.adjoint (v (k + 1))) ∈ A (uTilde (k + 1))
      rw [hv_adj]
      exact hRed.inclusion k
    · intro k
      change MonotoneOperator.metricNorm (C.comp C.adjoint)
          (lam (k + 1) • v (k + 1) + uTilde (k + 1) - u k) ≤
        σ * MonotoneOperator.metricNorm (C.comp C.adjoint) (uTilde (k + 1) - u k)
      rw [metricNorm_comp_adjoint, metricNorm_comp_adjoint, map_sub, map_add, map_smul,
        map_sub, hv_adj, hu_adj]
      exact hRed.error_cond k
  have ⟨u₀_zero, hu₀_zero⟩ := hne
  have hprop := prop_fundamental_estimates_HPE hAdm.isPositive hA hu₀_zero hIter
  let w₀_zero : D := C.adjoint u₀_zero
  have hw₀_zero : w₀_zero ∈ MonotoneOperator.zeroSet (parallelComp C.adjoint A) := by
    rw [MonotoneOperator.mem_zeroSet_iff, mem_parallelComp_adjoint_iff]
    exact ⟨u₀_zero, by simpa using MonotoneOperator.mem_zeroSet_iff.mp hu₀_zero, rfl⟩
  have hanti_w : ∀ x ∈ MonotoneOperator.zeroSet (parallelComp C.adjoint A),
      Antitone (fun k ↦ ‖w k - x‖ ^ 2) := by
    intro x hx
    obtain ⟨ux, hux, rfl⟩ :=
      mem_parallelComp_adjoint_iff.mp (MonotoneOperator.mem_zeroSet_iff.mp hx)
    have hux_zero : ux ∈ MonotoneOperator.zeroSet A := by
      simpa using hux
    have hprop_x := prop_fundamental_estimates_HPE hAdm.isPositive hA hux_zero hIter
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk := hprop_x.2.1 k
    have hnn : 0 ≤ (1 - σ ^ 2) * MonotoneOperator.metricNorm M (u k - uTilde (k + 1)) ^ 2 :=
      mul_nonneg (by nlinarith [hRed.sigma_nonneg, hRed.sigma_lt_one]) (sq_nonneg _)
    have heq1 : MonotoneOperator.metricNorm M (u (k + 1) - ux) = ‖w (k + 1) - C.adjoint ux‖ := by
      dsimp only [M]
      rw [metricNorm_comp_adjoint, map_sub, hu_adj (k + 1)]
    have heq2 : MonotoneOperator.metricNorm M (u k - ux) = ‖w k - C.adjoint ux‖ := by
      dsimp only [M]
      rw [metricNorm_comp_adjoint, map_sub, hu_adj k]
    rw [← heq1, ← heq2]
    linarith
  have hw_bd : Bornology.IsBounded (Set.range w) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖w 0 - w₀_zero‖ + ‖w₀_zero‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hle : ‖w k - w₀_zero‖ ^ 2 ≤ ‖w 0 - w₀_zero‖ ^ 2 := hanti_w w₀_zero hw₀_zero (Nat.zero_le k)
    have hnorm := le_of_sq_le_sq hle (norm_nonneg _)
    exact (norm_le_norm_sub_add (w k) w₀_zero).trans (add_le_add hnorm le_rfl)
  have hPar_max : MonotoneOperator.IsMaximalMonotone (parallelComp C.adjoint A) :=
    isMaximalMonotone_parallelComp_adjoint hA.isSetMonotone hC_surj hAdm
  have ⟨c, hc_pos, hc_le⟩ := hlam_inf
  have hz_lim : Tendsto (fun k ↦ z (k + 1)) atTop (𝓝 0) := by
    have hv_lim : Tendsto (fun k ↦ ‖lam (k + 1) • z (k + 1)‖) atTop (𝓝 0) := by
      have htmp : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (lam (k + 1) • v (k + 1)))
          atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mpr hprop.2.2.2.2.1
      exact htmp.congr fun k ↦ by
        dsimp only [M]
        rw [metricNorm_comp_adjoint, map_smul, hv_adj]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hv_lim.const_mul c⁻¹)
    have hlam_pos : 0 < lam (k + 1) := hRed.lam_pos (k + 1)
    have hsm : ‖lam (k + 1) • z (k + 1)‖ = lam (k + 1) * ‖z (k + 1)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    calc ‖z (k + 1)‖ = (lam (k + 1))⁻¹ * ‖lam (k + 1) • z (k + 1)‖ := by
          rw [hsm, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
      _ ≤ c⁻¹ * ‖lam (k + 1) • z (k + 1)‖ :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos (hc_le (k + 1))) (norm_nonneg _)
  have hCu_diff : Tendsto (fun k ↦ ‖C.adjoint (uTilde (k + 1)) - w k‖) atTop (𝓝 0) := by
    have htmp : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (u k - uTilde (k + 1)))
        atTop (𝓝 0) :=
      hprop.2.2.2.1
    exact htmp.congr fun k ↦ by
      dsimp only [M]
      rw [metricNorm_comp_adjoint, map_sub, hu_adj k, norm_sub_rev]
  have hw_cluster_zero : ∀ wBar : D, (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ D (w (ψ k))) atTop (𝓝 (toWeakSpace ℝ D wBar))) →
      wBar ∈ MonotoneOperator.zeroSet (parallelComp C.adjoint A) := by
    intro wBar ⟨ψ, hψ, hψ_weak⟩
    have hCu_sub : Tendsto (fun k ↦ toWeakSpace ℝ D (C.adjoint (uTilde (ψ k + 1)))) atTop
        (𝓝 (toWeakSpace ℝ D wBar)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      have hf_diff : Tendsto (fun k ↦ f (C.adjoint (uTilde (ψ k + 1)) - w (ψ k))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k ↦ ‖f‖ * ‖C.adjoint (uTilde (ψ k + 1)) - w (ψ k)‖)
          (fun k ↦ by simpa [Real.norm_eq_abs] using
            f.le_opNorm (C.adjoint (uTilde (ψ k + 1)) - w (ψ k))) ?_
        simpa using ((hCu_diff.comp hψ.tendsto_atTop).const_mul ‖f‖)
      have hf_w : Tendsto (fun k ↦ f (w (ψ k))) atTop (𝓝 (f wBar)) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hψ_weak) f
      have hadd := hf_diff.add hf_w
      rw [zero_add] at hadd
      exact hadd.congr fun k ↦ by rw [map_sub, sub_add_cancel]
    have hz_sub : Tendsto (fun k ↦ z (ψ k + 1)) atTop (𝓝 0) := hz_lim.comp hψ.tendsto_atTop
    have hmem : ∀ k : ℕ, z (ψ k + 1) ∈ parallelComp C.adjoint A (C.adjoint (uTilde (ψ k + 1))) :=
      fun k ↦ mem_parallelComp_adjoint_iff.mpr ⟨uTilde (ψ k + 1), hRed.inclusion (ψ k), rfl⟩
    exact MonotoneOperator.mem_zeroSet_iff.mpr
      (hPar_max.mem_of_tendsto_toWeakSpace_of_tendsto hCu_sub hz_sub hmem)
  obtain ⟨wStar, φ, hφ, hφ_weak⟩ := exists_subseq_tendsto_toWeakSpace_of_bounded hw_bd
  have hwStar_zero : wStar ∈ MonotoneOperator.zeroSet (parallelComp C.adjoint A) :=
    hw_cluster_zero wStar ⟨φ, hφ, hφ_weak⟩
  have hw_lim_exists : ∀ x ∈ MonotoneOperator.zeroSet (parallelComp C.adjoint A), ∃ l : ℝ,
      Tendsto (fun k ↦ ‖w k - x‖) atTop (𝓝 l) := by
    intro x hx
    have hl2 := tendsto_atTop_ciInf (hanti_w x hx)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
    exact ⟨Real.sqrt (⨅ k, ‖w k - x‖ ^ 2), (Real.continuous_sqrt.tendsto _ |>.comp hl2).congr
      fun k ↦ Real.sqrt_sq (norm_nonneg _)⟩
  have hId_pos : (ContinuousLinearMap.id ℝ D).IsPositive :=
    ⟨fun _ _ ↦ rfl, fun x ↦ by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
        ContinuousLinearMap.id_apply]
      exact real_inner_self_nonneg⟩
  have hw_unique : ∀ wAlt : D, (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ D (w (ψ k))) atTop (𝓝 (toWeakSpace ℝ D wAlt))) →
      wAlt = wStar := by
    intro wAlt ⟨ψ, hψ, hψ_weak⟩
    have hwAlt_zero : wAlt ∈ MonotoneOperator.zeroSet (parallelComp C.adjoint A) :=
      hw_cluster_zero wAlt ⟨ψ, hψ, hψ_weak⟩
    by_contra hne_w
    have hpos : 0 < MonotoneOperator.metricNorm (ContinuousLinearMap.id ℝ D) (wStar - wAlt) := by
      rw [MonotoneOperator.metricNorm_id]
      exact norm_sub_pos_iff.mpr (Ne.symm (by simpa [eq_comm] using hne_w))
    have hpos' : 0 < MonotoneOperator.metricNorm (ContinuousLinearMap.id ℝ D) (wAlt - wStar) := by
      rw [MonotoneOperator.metricNorm_id]
      exact norm_sub_pos_iff.mpr hne_w
    have h1 := opial_seminorm_liminf_lt hId_pos hφ_weak hpos
    have h2 := opial_seminorm_liminf_lt hId_pos hψ_weak hpos'
    simp_rw [MonotoneOperator.metricNorm_id] at h1 h2
    obtain ⟨lStar, hlStar⟩ := hw_lim_exists wStar hwStar_zero
    obtain ⟨lAlt, hlAlt⟩ := hw_lim_exists wAlt hwAlt_zero
    have e1 : Filter.liminf (fun k ↦ ‖w (φ k) - wStar‖) atTop = lStar :=
      (hlStar.comp hφ.tendsto_atTop).liminf_eq
    have e2 : Filter.liminf (fun k ↦ ‖w (φ k) - wAlt‖) atTop = lAlt :=
      (hlAlt.comp hφ.tendsto_atTop).liminf_eq
    have e3 : Filter.liminf (fun k ↦ ‖w (ψ k) - wAlt‖) atTop = lAlt :=
      (hlAlt.comp hψ.tendsto_atTop).liminf_eq
    have e4 : Filter.liminf (fun k ↦ ‖w (ψ k) - wStar‖) atTop = lStar :=
      (hlStar.comp hψ.tendsto_atTop).liminf_eq
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    linarith
  have hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ D (w k)) atTop (𝓝 (toWeakSpace ℝ D wStar)) :=
    tendsto_toWeakSpace_of_bounded_of_unique_cluster hw_bd hw_unique
  obtain ⟨uLift, huLift_zero, huLift_adj⟩ :=
    mem_parallelComp_adjoint_iff.mp (MonotoneOperator.mem_zeroSet_iff.mp hwStar_zero)
  have huLift_mem : C wStar ∈ precondMap M A uLift := by
    rw [mem_precondMap_iff, ← huLift_adj]
    change C (C.adjoint uLift) - (C.comp C.adjoint) uLift ∈ A uLift
    rw [ContinuousLinearMap.comp_apply, sub_self]
    simpa using huLift_zero
  have huStar_eq : precondInvOp M A (C wStar) = uLift := by
    have hMu : C wStar = M uLift := by
      dsimp only [M]; rw [ContinuousLinearMap.comp_apply, huLift_adj]
    rw [hMu, hAdm.precondInvOp_apply_eq uLift]
    exact hAdm.precondProxOp_eq_self_of_zero_mem (by simpa using huLift_zero)
  refine ⟨wStar, hwStar_zero, hw_weak, ?_, ?_, ?_⟩
  · simpa [M, huStar_eq] using huLift_mem
  · rw [huStar_eq]
    exact MonotoneOperator.mem_zeroSet_iff.mpr (by simpa using huLift_zero)
  · intro L hLip
    obtain ⟨uStar2, huStar2_zero, huTilde_weak⟩ :=
      thm_weak_conv_HPE hA hne hAdm hLip hIter hlam_inf
    have hCu_weak1 : Tendsto (fun k ↦ toWeakSpace ℝ D (C.adjoint (uTilde (k + 1)))) atTop
        (𝓝 (toWeakSpace ℝ D (C.adjoint uStar2))) :=
      (tendsto_toWeakSpace_clm C.adjoint huTilde_weak).comp (tendsto_add_atTop_nat 1)
    have hCu_weak2 : Tendsto (fun k ↦ toWeakSpace ℝ D (C.adjoint (uTilde (k + 1)))) atTop
        (𝓝 (toWeakSpace ℝ D wStar)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      have hf_diff : Tendsto (fun k ↦ f (C.adjoint (uTilde (k + 1)) - w k)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k ↦ ‖f‖ * ‖C.adjoint (uTilde (k + 1)) - w k‖)
          (fun k ↦ by simpa [Real.norm_eq_abs] using
            f.le_opNorm (C.adjoint (uTilde (k + 1)) - w k)) ?_
        simpa using hCu_diff.const_mul ‖f‖
      have hf_w : Tendsto (fun k ↦ f (w k)) atTop (𝓝 (f wStar)) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak) f
      have hadd := hf_diff.add hf_w
      rw [zero_add] at hadd
      exact hadd.congr fun k ↦ by rw [map_sub, sub_add_cancel]
    have hCadjoint_eq : C.adjoint uStar2 = wStar := by
      have hsub : ∀ z : D, ⟪C.adjoint uStar2 - wStar, z⟫_ℝ = 0 := by
        intro z
        let f : StrongDual ℝ D := innerSL ℝ z
        have hl1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hCu_weak1) f
        have hl2 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hCu_weak2) f
        have heq := tendsto_nhds_unique hl1 hl2
        change ⟪z, C.adjoint uStar2⟫_ℝ = ⟪z, wStar⟫_ℝ at heq
        have heq' : ⟪C.adjoint uStar2, z⟫_ℝ = ⟪wStar, z⟫_ℝ := by
          simpa [real_inner_comm] using heq
        rw [inner_sub_left, heq', sub_self]
      have h0 := hsub (C.adjoint uStar2 - wStar)
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
      exact sub_eq_zero.mp h0
    have huStar2_eq : uStar2 = precondInvOp M A (C wStar) := by
      have hM_eq : C wStar = M uStar2 := by
        dsimp only [M]; rw [ContinuousLinearMap.comp_apply, hCadjoint_eq]
      rw [hM_eq, hAdm.precondInvOp_apply_eq uStar2]
      exact (hAdm.precondProxOp_eq_self_of_zero_mem
        (MonotoneOperator.mem_zeroSet_iff.mp huStar2_zero)).symm
    rwa [← huStar2_eq]

end ReducedHPE

end Papers.arxiv_2407_05893

end
