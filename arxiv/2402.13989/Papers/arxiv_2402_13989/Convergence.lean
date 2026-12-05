module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongcun Song, Ziqi Wang, and Enrique Zuazua, "FedADMM-InSa: An Inexact and Self-Adaptive ADMM
for Federated Learning", arXiv:2402.13989 (v1), https://arxiv.org/abs/2402.13989 (Neural Networks,
vol. 181, 106772, 2025, DOI: 10.1016/j.neunet.2024.106772). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2402_13989.MetricOperators

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence Analysis of FedADMM-In

This module formalizes the global convergence theorem (`\label{thm_fedadmmIn}`, Theorem 3.3) and
Appendix A.1.2–A.1.3 of Yongcun Song, Ziqi Wang, and Enrique Zuazua,
*"FedADMM-InSa: An Inexact and Self-Adaptive ADMM for Federated Learning"* (`arXiv:2402.13989v1`,
*Neural Networks*, vol. 181, 106772, 2025):

- Existence of Fejér-balancing multipliers `exists_mu_pos` (`\eqref{mu_positive}`).
- Lemma A.1 (`lemma1_vi_ineq`) bounding `(w^{k+1} - w)^\top F(w^{k+1})` by the
  inexactness cross-term and `H_1`-metric telescoping difference.
- Lemma A.2 (`lemma2_cross_term_sum_le`) bounding the cumulative cross-term over
  `K` rounds by quadratic iterate differences and initial residuals.
- Theorem 3.3 (`thm_fedadmmIn`): convergence of
  `\|e_i^k(u_i^{k+1})\| \to 0`, `u_i^k \to u_i^*`, `\lambda_i^k \to \lambda_i^*`, and
  `z^k \to z^*` for all `i \in [m]`.

## Main declarations

- `exists_mu_pos`
- `lemma1_vi_ineq`
- `lemma2_cross_term_sum_le`
- `thm_fedadmmIn_at`, `thm_fedadmmIn`

## Source correspondence

Formalizes Theorem 3.3 (`\label{thm_fedadmmIn}`, lines 326–334) and Appendix A.1.2–A.1.3
(`lines 664–1022`) of `main.tex` (`arXiv:2402.13989v1`).

## Formalization Notes

See `README.md#formalization-notes` for two proof-step discrepancies repaired here in the
proof of Theorem 3.3:
1. Line 984 (`\|u_i^{k+1} - z^{k+1}\| = \frac{1}{\beta_i}\|\lambda_i^{k+1} - \lambda_i^k\|`),
   where `\eqref{fedadmm_in_l}` yields
   `\|u_i^{k+1} - z^k\| = \frac{1}{\beta_i}\|\lambda_i^{k+1} - \lambda_i^k\|`, combined with
   `\|z^{k+1} - z^k\| \to 0` via the triangle inequality.
2. Lines 992–1004, where splitting the convolution sum at `k_0` requires `k \ge 2 k_0` (rather than
   `k \ge k_0`) to keep the tail exponent nonnegative and uniform in `k_0`.
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology
open PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2402_13989

/-! ### Helper Lemmas on Finite Sums, Sequences, and Metric Inner Products -/

private lemma nonempty_fin_of_sum_eq_one {m : ℕ} {α : Fin m → ℝ}
    (hα_sum : ∑ i : Fin m, α i = 1) : Nonempty (Fin m) := by
  by_cases hm : m = 0
  · subst hm
    simp at hα_sum
  · exact ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩

private lemma inner_metricOp_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : MonotoneOperator.IsMetricOperator M lMin lMax)
    (a b c : H) :
    ⟪c - a, M (b - c)⟫_ℝ =
      (1 / 2) * (MonotoneOperator.metricNorm M (b - a) ^ 2 -
        MonotoneOperator.metricNorm M (c - a) ^ 2 -
        MonotoneOperator.metricNorm M (b - c) ^ 2) := by
  have hsub := MonotoneOperator.metricNorm_sub_sq hM (b - a) (c - a)
  have hdiff : (b - a) - (c - a) = b - c := by abel
  have hin : ⟪b - a, M (c - a)⟫_ℝ =
      ⟪c - a, M (b - c)⟫_ℝ + MonotoneOperator.metricNorm M (c - a) ^ 2 := by
    rw [hM.inner_comm]
    have hba : b - a = (b - c) + (c - a) := by abel
    rw [hba, map_add, inner_add_right, MonotoneOperator.metricNorm_sq hM]
  rw [hdiff, hin] at hsub
  linarith

private lemma Icc_eq_map_add (a b : ℕ) :
    Finset.Icc a b = (Finset.range (b + 1 - a)).map ⟨fun j ↦ a + j, add_right_injective a⟩ := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨hak, hkb⟩ ↦ ⟨k - a, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ ⟨by omega, by omega⟩⟩

private lemma sum_Icc_pow_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, σ ^ (k + 1 - a) ≤ σ / (1 - σ) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (not_le_of_gt hab), Finset.sum_empty]
    exact div_nonneg hσ0 h1σ.le
  · set r : ℕ := b + 1 - a
    have hshift : ∑ k ∈ Finset.Icc a b, σ ^ (k + 1 - a) =
        ∑ j ∈ Finset.range r, σ ^ (j + 1) := by
      rw [Icc_eq_map_add a b, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [show a + j + 1 - a = j + 1 by omega]
    have hmul : (1 - σ) * ∑ j ∈ Finset.range r, σ ^ (j + 1) = σ - σ ^ (r + 1) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j : ℕ, (1 - σ) * σ ^ (j + 1) = σ ^ (j + 1) - σ ^ (j + 2) := fun j ↦ by ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
        Finset.sum_range_sub' (fun j ↦ σ ^ (j + 1)) r]
      simp
    have hbound : (1 - σ) * ∑ k ∈ Finset.Icc a b, σ ^ (k + 1 - a) ≤ σ := by
      rw [hshift, hmul]
      linarith [pow_nonneg hσ0 (r + 1)]
    exact (le_div_iff₀ h1σ).mpr (by simpa [mul_comm] using hbound)

private lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, f (k + 1) = ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [Icc_eq_map_add 1 N, Nat.add_sub_cancel N 1, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg f (Nat.add_comm j 1)

private lemma young_mul_le {μ x y : ℝ} (hμ : 0 < μ) :
    x * y ≤ (μ / 2) * x ^ 2 + (1 / (2 * μ)) * y ^ 2 := by
  have hsq : 0 ≤ (μ * x - y) ^ 2 := sq_nonneg _
  have hmul : 2 * μ * (x * y) ≤ 2 * μ * ((μ / 2) * x ^ 2 + (1 / (2 * μ)) * y ^ 2) := by
    have hrhs : 2 * μ * ((μ / 2) * x ^ 2 + (1 / (2 * μ)) * y ^ 2) = μ ^ 2 * x ^ 2 + y ^ 2 := by
      field_simp
    linarith
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma tendsto_zero_of_le_mul_add {a b : ℕ → ℝ} {σ : ℝ}
    (ha : ∀ k : ℕ, 0 ≤ a k) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hrec : ∀ k : ℕ, a (k + 1) ≤ σ * a k + b k)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb (((1 - σ) / 2) * ε) (by positivity)
  have hb_le : ∀ k : ℕ, N ≤ k → b k ≤ ((1 - σ) / 2) * ε := fun k hk ↦ by
    have hdist := hN k hk
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self (b k)).trans hdist.le
  have hind : ∀ t : ℕ, a (N + t) ≤ σ ^ t * a N + (1 - σ ^ t) * (ε / 2) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := hrec (N + t)
      have hb_nt := hb_le (N + t) (Nat.le_add_right N t)
      have h1 : σ * a (N + t) ≤ σ * (σ ^ t * a N + (1 - σ ^ t) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left ih hσ0
      have hident : σ * (σ ^ t * a N + (1 - σ ^ t) * (ε / 2)) + ((1 - σ) / 2) * ε =
          σ ^ (t + 1) * a N + (1 - σ ^ (t + 1)) * (ε / 2) := by ring
      rw [← add_assoc]
      linarith
  have hpow : Tendsto (fun t : ℕ ↦ σ ^ t * a N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ0 hσ1).mul tendsto_const_nhds
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by positivity)
  refine ⟨N + T, fun k hk ↦ ?_⟩
  have hkN : k = N + (k - N) := (Nat.add_sub_cancel' (le_trans (Nat.le_add_right N T) hk)).symm
  have hpow_lt : σ ^ (k - N) * a N < ε / 2 := by
    have hdist := hT (k - N) (Nat.le_sub_of_add_le' hk)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have h1st : (1 - σ ^ (k - N)) * (ε / 2) ≤ ε / 2 := by nlinarith [pow_nonneg hσ0 (k - N)]
  have hak_lt : a k < ε := by
    rw [hkN]
    linarith [hind (k - N)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha k)]
  exact hak_lt

private lemma tendsto_zero_of_sq_tendsto_zero {a : ℕ → ℝ} (ha : ∀ k : ℕ, 0 ≤ a k)
    (hsq : Tendsto (fun k : ℕ ↦ a k ^ 2) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  simpa [Real.sqrt_sq (ha _)] using hsq.sqrt

/-! ### Fejér-Balancing Multiplier Selection and Core Convergence Lemmas -/

/-- Existence of Fejér-balancing multiplier `\mu_i > 0`:
`c_i - \frac{\mu_i}{2}\frac{\sigma_i}{1 - \sigma_i} > 0` and
`1 - \frac{1}{\mu_i}\frac{\sigma_i \beta_i}{1 - \sigma_i} > 0` whenever `0 < c_i`, `0 < \beta_i`,
and `0 < \sigma_i < \frac{\sqrt{2 c_i}}{\sqrt{2 c_i} + \sqrt{\beta_i}}`. -/
theorem exists_mu_pos {c_i β_i σ_i : ℝ} (hc : 0 < c_i) (hβ : 0 < β_i)
    (hσ_pos : 0 < σ_i)
    (hσ_lt : σ_i < Real.sqrt (2 * c_i) / (Real.sqrt (2 * c_i) + Real.sqrt β_i)) :
    ∃ μ_i : ℝ, 0 < μ_i ∧
      0 < c_i - (μ_i / 2) * (σ_i / (1 - σ_i)) ∧
      0 < 1 - (1 / μ_i) * (σ_i * β_i / (1 - σ_i)) := by
  have hσ_lt1 : σ_i < 1 := hσ_lt.trans (sigmaBound_lt_one hc hβ)
  have h1σ_pos : 0 < 1 - σ_i := sub_pos.mpr hσ_lt1
  have hnum_pos : 0 < Real.sqrt (2 * c_i) := Real.sqrt_pos.mpr (by positivity)
  have hsβ_pos : 0 < Real.sqrt β_i := Real.sqrt_pos.mpr hβ
  have hmul_lt : σ_i * (Real.sqrt (2 * c_i) + Real.sqrt β_i) < Real.sqrt (2 * c_i) :=
    (lt_div_iff₀ (add_pos hnum_pos hsβ_pos)).mp hσ_lt
  have hprod_lt : σ_i * Real.sqrt β_i < (1 - σ_i) * Real.sqrt (2 * c_i) := by linarith
  have hsq_lt : (σ_i * Real.sqrt β_i) ^ 2 < ((1 - σ_i) * Real.sqrt (2 * c_i)) ^ 2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mpr hprod_lt
  have hquad_lt : σ_i ^ 2 * β_i < 2 * c_i * (1 - σ_i) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt (by positivity)] at hsq_lt
    linarith
  set low : ℝ := σ_i * β_i / (1 - σ_i)
  set high : ℝ := 2 * c_i * (1 - σ_i) / σ_i
  have hlow_pos : 0 < low := by positivity
  have hhigh_pos : 0 < high := by positivity
  have hlow_lt_high : low < high := by
    have hmul : low * (σ_i * (1 - σ_i)) < high * (σ_i * (1 - σ_i)) := by
      have hl : low * (σ_i * (1 - σ_i)) = σ_i ^ 2 * β_i := by
        dsimp only [low]
        field_simp
      have hr : high * (σ_i * (1 - σ_i)) = 2 * c_i * (1 - σ_i) ^ 2 := by
        dsimp only [high]
        field_simp
      linarith
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  refine ⟨(low + high) / 2, by positivity, ?_, ?_⟩
  · have hμ_lt : (low + high) / 2 < high := by linarith
    have h1 : ((low + high) / 2) * (σ_i / (1 - σ_i)) < high * (σ_i / (1 - σ_i)) :=
      mul_lt_mul_of_pos_right hμ_lt (by positivity)
    have h2 : high * (σ_i / (1 - σ_i)) = 2 * c_i := by
      dsimp only [high]
      field_simp
    linarith
  · have hlow_lt : low < (low + high) / 2 := by linarith
    have hμ_pos : 0 < (low + high) / 2 := by positivity
    have hdiv_lt : (σ_i * β_i / (1 - σ_i)) / ((low + high) / 2) < 1 :=
      (div_lt_one hμ_pos).mpr hlow_lt
    have heq : (1 / ((low + high) / 2)) * (σ_i * β_i / (1 - σ_i)) =
        (σ_i * β_i / (1 - σ_i)) / ((low + high) / 2) := by ring
    linarith

/-- Variational inequality telescoping estimate for `FedADMM-In`:
for any sequence `{w^k} = {(u^k, \lambda^k, z^k)^\top}` generated by `FedADMM-In`
(`IsFedADMMInSeq`) and any reference point `w = (u, \lambda, z) \in W`,
`\langle w^{k+1} - w, F(w^{k+1}) \rangle \le
\langle u^{k+1} - u, I_\alpha e^k(u^{k+1}) \rangle + \frac{1}{2}\left(\|v^k - v\|_{H_1}^2 -
\|v^{k+1} - v\|_{H_1}^2 - \|v^k - v^{k+1}\|_{H_1}^2\right)`. -/
theorem lemma1_vi_ineq {m n : ℕ} {α β σ : Fin m → ℝ} {δ : ℝ}
    (hα : ∀ i : Fin m, 0 < α i) (hα_sum : ∑ i : Fin m, α i = 1)
    (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u lam : ℕ → ClientVec m n} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFedADMMInSeq α β σ δ g u lam z) (k : ℕ) (w : PrimalDualVec m n) :
    let v : ℕ → DualGlobalVec m n := fun j ↦ WithLp.toLp 2 (lam j, z j)
    let w_next : PrimalDualVec m n := WithLp.toLp 2 (u (k + 1), v (k + 1))
    ⟪w_next - w, viOp α g w_next⟫_ℝ ≤
      ⟪u (k + 1) - w.ofLp.1,
        scaleClient m n α (localResidualVec g β (lam k) (z k) (u (k + 1)))⟫_ℝ +
        (1 / 2) *
          (MonotoneOperator.metricNorm (globalMetricOp m n α β δ) (v k - w.ofLp.2) ^ 2 -
            MonotoneOperator.metricNorm (globalMetricOp m n α β δ) (v (k + 1) - w.ofLp.2) ^ 2 -
            MonotoneOperator.metricNorm (globalMetricOp m n α β δ) (v k - v (k + 1)) ^ 2) := by
  intro v w_next
  rcases hseq k with ⟨_, hlam, hz⟩
  have hne : Nonempty (Fin m) := nonempty_fin_of_sum_eq_one hα_sum
  have hsum_pos : 0 < ∑ i : Fin m, α i * β i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hα i) (hβ i)) Finset.univ_nonempty
  have hterm1 : (WithLp.toLp 2 fun i ↦ g i (u (k + 1) i)) - lam (k + 1) =
      localResidualVec g β (lam k) (z k) (u (k + 1)) := by
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    simp only [PiLp.sub_apply, localResidualVec_apply, localResidual_eq, hlam i]
    abel
  have hterm2 : scaleClient m n α (u (k + 1) - broadcast m n (z (k + 1))) =
      scaleClient m n (fun i ↦ α i / β i) (lam k - lam (k + 1)) +
        scaleClient m n α (broadcast m n (z k - z (k + 1))) := by
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    simp only [PiLp.add_apply, scaleClient_apply, PiLp.sub_apply, broadcast_apply, hlam i]
    rw [sub_sub_cancel, smul_smul, div_mul_cancel₀ _ (hβ i).ne', ← smul_add]
    congr 1
    exact (sub_add_sub_cancel _ _ _).symm
  have hterm3 : broadcastAdjoint m n (scaleClient m n α (lam (k + 1))) =
      broadcastAdjoint m n (scaleClient m n α (lam k - lam (k + 1))) +
        (1 + δ) • broadcastAdjoint m n
          (scaleClient m n α (scaleClient m n β (broadcast m n (z k - z (k + 1))))) := by
    have hvi0 := memoryServerAgg_vi_eq_zero hsum_pos.ne' (by positivity : 1 + δ ≠ 0)
      (u (k + 1)) (lam (k + 1)) (z k)
    dsimp only at hvi0
    rw [← hz] at hvi0
    have hlam_eq : scaleClient m n β (u (k + 1) - broadcast m n (z k)) = lam k - lam (k + 1) := by
      refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
      simp only [scaleClient_apply, PiLp.sub_apply, broadcast_apply, hlam i]
      abel
    have hdecomp : u (k + 1) - broadcast m n (z (k + 1)) =
        (u (k + 1) - broadcast m n (z k)) + broadcast m n (z k - z (k + 1)) := by
      refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
      simp only [PiLp.add_apply, PiLp.sub_apply, broadcast_apply]
      abel
    have hz_neg : z (k + 1) - z k = -(z k - z (k + 1)) := by abel
    have hba1 : broadcastAdjoint m n (scaleClient m n α (lam (k + 1))) =
        broadcastAdjoint m n (scaleClient m n α
          (scaleClient m n β (u (k + 1) - broadcast m n (z (k + 1))))) -
        δ • broadcastAdjoint m n (scaleClient m n α
          (scaleClient m n β (broadcast m n (z (k + 1) - z k)))) := by
      have hsub0 : broadcastAdjoint m n (scaleClient m n α (lam (k + 1))) -
          (broadcastAdjoint m n (scaleClient m n α
            (scaleClient m n β (u (k + 1) - broadcast m n (z (k + 1))))) -
          δ • broadcastAdjoint m n (scaleClient m n α
            (scaleClient m n β (broadcast m n (z (k + 1) - z k))))) = 0 := by
        rw [← hvi0]
        abel
      exact sub_eq_zero.mp hsub0
    have h1δ : ∀ x : EuclideanSpace ℝ (Fin n), x + δ • x = (1 + δ) • x := fun x ↦ by
      rw [add_smul, one_smul]
    rw [hba1, hdecomp, map_add, map_add, map_add, hlam_eq, hz_neg, map_neg, map_neg, map_neg,
      map_neg, smul_neg, sub_neg_eq_add, add_assoc, h1δ]
  have hmetric_pair :
      ⟪lam (k + 1) - w.ofLp.2.ofLp.1,
          scaleClient m n α (u (k + 1) - broadcast m n (z (k + 1)))⟫_ℝ +
        ⟪z (k + 1) - w.ofLp.2.ofLp.2,
          broadcastAdjoint m n (scaleClient m n α (lam (k + 1)))⟫_ℝ =
      ⟪v (k + 1) - w.ofLp.2, globalMetricOp m n α β δ (v k - v (k + 1))⟫_ℝ := by
    rw [hterm2, hterm3, WithLp.prod_inner_apply, globalMetricOp_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    rfl
  have hM := isMetricOperator_globalMetricOp (n := n) hα hα_sum hβ hδ
  have hpol := inner_metricOp_sub_eq hM w.ofLp.2 (v k) (v (k + 1))
  refine le_of_eq ?_
  rw [inner_viOp]
  dsimp only [w_next]
  rw [add_assoc, hterm1, hmetric_pair, hpol]

private lemma norm_localResidual_succ_le {m n : ℕ} {α β σ : Fin m → ℝ} {δ : ℝ}
    (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ) (hσ_pos : ∀ i : Fin m, 0 < σ i)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u lam : ℕ → ClientVec m n} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFedADMMInSeq α β σ δ g u lam z) (k : ℕ) (i : Fin m) :
    ‖localResidual (g i) (β i) (lam (k + 1) i) (z (k + 1)) (u (k + 2) i)‖ ≤
      σ i * ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖ +
        σ i * Real.sqrt (β i) *
          MonotoneOperator.metricNorm (clientMetricOp n (β i) δ)
            (dualGlobalSlice (WithLp.toLp 2 (lam k, z k)) i -
              dualGlobalSlice (WithLp.toLp 2 (lam (k + 1), z (k + 1))) i) := by
  have hinexact := (hseq (k + 1)).1 i
  have hsplit : localResidual (g i) (β i) (lam (k + 1) i) (z (k + 1)) (u (k + 1) i) =
      localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i) +
        ((lam k i - lam (k + 1) i) + β i • (z k - z (k + 1))) := by
    simp only [localResidual_eq, smul_sub]
    abel
  have htri : ‖localResidual (g i) (β i) (lam (k + 1) i) (z (k + 1)) (u (k + 1) i)‖ ≤
      ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖ +
        ‖(lam k i - lam (k + 1) i) + β i • (z k - z (k + 1))‖ :=
    hsplit ▸ norm_add_le _ _
  have h1 : ‖localResidual (g i) (β i) (lam (k + 1) i) (z (k + 1)) (u (k + 2) i)‖ ≤
      σ i * ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖ +
        σ i * ‖(lam k i - lam (k + 1) i) + β i • (z k - z (k + 1))‖ := by
    have hmul := mul_le_mul_of_nonneg_left htri (hσ_pos i).le
    linarith
  set vi_diff : ClientDualGlobal n :=
    dualGlobalSlice (WithLp.toLp 2 (lam k, z k)) i -
      dualGlobalSlice (WithLp.toLp 2 (lam (k + 1), z (k + 1))) i
  have hmetric_sq : ‖(lam k i - lam (k + 1) i) + β i • (z k - z (k + 1))‖ ^ 2 ≤
      (Real.sqrt (β i) * MonotoneOperator.metricNorm (clientMetricOp n (β i) δ) vi_diff) ^ 2 := by
    have hM := isMetricOperator_clientMetricOp n (hβ i) hδ
    have hvi1 : vi_diff.ofLp.1 = lam k i - lam (k + 1) i := rfl
    have hvi2 : vi_diff.ofLp.2 = z k - z (k + 1) := rfl
    rw [mul_pow, Real.sq_sqrt (hβ i).le, MonotoneOperator.metricNorm_sq hM,
      inner_clientMetricOp_self, hvi1, hvi2, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg (hβ i).le, real_inner_smul_right, mul_pow]
    have hbi_ne : β i ≠ 0 := (hβ i).ne'
    have hid : β i * ((1 / β i) * ‖lam k i - lam (k + 1) i‖ ^ 2 +
          2 * ⟪lam k i - lam (k + 1) i, z k - z (k + 1)⟫_ℝ +
          (1 + δ) * β i * ‖z k - z (k + 1)‖ ^ 2) =
        ‖lam k i - lam (k + 1) i‖ ^ 2 +
          2 * (β i * ⟪lam k i - lam (k + 1) i, z k - z (k + 1)⟫_ℝ) +
          β i ^ 2 * ‖z k - z (k + 1)‖ ^ 2 + δ * β i ^ 2 * ‖z k - z (k + 1)‖ ^ 2 := by
      field_simp
      ring
    have hnonneg : 0 ≤ δ * β i ^ 2 * ‖z k - z (k + 1)‖ ^ 2 := by positivity
    linarith
  have hmetric_le : ‖(lam k i - lam (k + 1) i) + β i • (z k - z (k + 1))‖ ≤
      Real.sqrt (β i) * MonotoneOperator.metricNorm (clientMetricOp n (β i) δ) vi_diff :=
    le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg _) (MonotoneOperator.metricNorm_nonneg _ _)) hmetric_sq
  have h2 : σ i * ‖(lam k i - lam (k + 1) i) + β i • (z k - z (k + 1))‖ ≤
      σ i * Real.sqrt (β i) * MonotoneOperator.metricNorm (clientMetricOp n (β i) δ) vi_diff := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmetric_le (hσ_pos i).le
  linarith

private lemma norm_localResidual_le_sum {m n : ℕ} {α β σ : Fin m → ℝ} {δ : ℝ}
    (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ) (hσ_pos : ∀ i : Fin m, 0 < σ i)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u lam : ℕ → ClientVec m n} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFedADMMInSeq α β σ δ g u lam z) (k : ℕ) (i : Fin m) :
    ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖ ≤
      (∑ j ∈ Finset.range k,
        σ i ^ (k - j) * (Real.sqrt (β i) *
          MonotoneOperator.metricNorm (clientMetricOp n (β i) δ)
            (dualGlobalSlice (WithLp.toLp 2 (lam j, z j)) i -
              dualGlobalSlice (WithLp.toLp 2 (lam (j + 1), z (j + 1))) i))) +
      σ i ^ k * ‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖ := by
  let q : ℕ → ℝ := fun j ↦ Real.sqrt (β i) *
    MonotoneOperator.metricNorm (clientMetricOp n (β i) δ)
      (dualGlobalSlice (WithLp.toLp 2 (lam j, z j)) i -
        dualGlobalSlice (WithLp.toLp 2 (lam (j + 1), z (j + 1))) i)
  change ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖ ≤
    (∑ j ∈ Finset.range k, σ i ^ (k - j) * q j) +
      σ i ^ k * ‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : ‖localResidual (g i) (β i) (lam (k + 1) i) (z (k + 1)) (u (k + 2) i)‖ ≤
        σ i * ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖ + σ i * q k := by
      simpa only [q, mul_assoc] using norm_localResidual_succ_le hβ hδ hσ_pos hseq k i
    have hmul := mul_le_mul_of_nonneg_left ih (hσ_pos i).le
    have hsum_shift :
        σ i * ∑ j ∈ Finset.range k, σ i ^ (k - j) * q j =
          ∑ j ∈ Finset.range k, σ i ^ (k + 1 - j) * q j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
      ring
    have hterm_k : σ i * q k = σ i ^ (k + 1 - k) * q k := by
      rw [Nat.add_sub_cancel_left, pow_one]
    have hrange : (∑ j ∈ Finset.range k, σ i ^ (k + 1 - j) * q j) + σ i ^ (k + 1 - k) * q k =
        ∑ j ∈ Finset.range (k + 1), σ i ^ (k + 1 - j) * q j :=
      (Finset.sum_range_succ _ k).symm
    have hinit : σ i * (σ i ^ k * ‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖) =
        σ i ^ (k + 1) * ‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖ := by
      rw [pow_succ']
      ring
    linarith

private lemma lemma2_client_sum_le {σ_i μ_i : ℝ}
    (hσ_pos : 0 < σ_i) (hσ_lt1 : σ_i < 1) (hμ : 0 < μ_i)
    (d q : ℕ → ℝ) (r₀ : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, d (k + 1) *
        ((∑ j ∈ Finset.range k, σ_i ^ (k - j) * q j) + σ_i ^ k * r₀) ≤
      ∑ k ∈ Finset.Icc 1 K, (μ_i / 2) * (σ_i / (1 - σ_i)) * d (k + 1) ^ 2 +
      ∑ j ∈ Finset.Icc 1 (K - 1), (1 / (2 * μ_i)) * (σ_i / (1 - σ_i)) * q j ^ 2 +
      (1 / (2 * μ_i)) * (σ_i / (1 - σ_i)) * (r₀ + q 0) ^ 2 := by
  have hk_bound : ∀ k ∈ Finset.Icc 1 K,
      d (k + 1) * ((∑ j ∈ Finset.range k, σ_i ^ (k - j) * q j) + σ_i ^ k * r₀) ≤
        (μ_i / 2) * (σ_i / (1 - σ_i)) * d (k + 1) ^ 2 +
        (∑ j ∈ Finset.Ico 1 k, σ_i ^ (k - j) * ((1 / (2 * μ_i)) * q j ^ 2)) +
        σ_i ^ k * ((1 / (2 * μ_i)) * (r₀ + q 0) ^ 2) := by
    intro k hk
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hsplit_range : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot_mem : 0 ∉ Finset.Ico 1 k := by simp
    have hsum_eq : (∑ j ∈ Finset.range k, σ_i ^ (k - j) * q j) + σ_i ^ k * r₀ =
        (∑ j ∈ Finset.Ico 1 k, σ_i ^ (k - j) * q j) + σ_i ^ k * (r₀ + q 0) := by
      rw [hsplit_range, Finset.sum_insert hnot_mem]
      simp only [Nat.sub_zero]
      ring
    rw [hsum_eq, mul_add, Finset.mul_sum]
    have hy_j : ∀ j ∈ Finset.Ico 1 k,
        d (k + 1) * (σ_i ^ (k - j) * q j) ≤
          σ_i ^ (k - j) * ((μ_i / 2) * d (k + 1) ^ 2) +
          σ_i ^ (k - j) * ((1 / (2 * μ_i)) * q j ^ 2) := fun j _ ↦ by
      have hmul := mul_le_mul_of_nonneg_left (young_mul_le hμ (x := d (k + 1)) (y := q j))
        (pow_nonneg hσ_pos.le (k - j))
      linarith
    have hy_0 : d (k + 1) * (σ_i ^ k * (r₀ + q 0)) ≤
        σ_i ^ k * ((μ_i / 2) * d (k + 1) ^ 2) +
        σ_i ^ k * ((1 / (2 * μ_i)) * (r₀ + q 0) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left (young_mul_le hμ (x := d (k + 1)) (y := r₀ + q 0))
        (pow_nonneg hσ_pos.le k)
      linarith
    have hsum_j := Finset.sum_le_sum hy_j
    rw [Finset.sum_add_distrib] at hsum_j
    have hgeom : (∑ j ∈ Finset.Ico 1 k, σ_i ^ (k - j) * ((μ_i / 2) * d (k + 1) ^ 2)) +
        σ_i ^ k * ((μ_i / 2) * d (k + 1) ^ 2) ≤
        (μ_i / 2) * (σ_i / (1 - σ_i)) * d (k + 1) ^ 2 := by
      have hpow_sum : (∑ j ∈ Finset.Ico 1 k, σ_i ^ (k - j)) + σ_i ^ k =
          ∑ j ∈ Finset.range k, σ_i ^ (k - j) := by
        rw [hsplit_range, Finset.sum_insert hnot_mem]
        simp only [Nat.sub_zero]
        ring
      have hpow_le : ∑ j ∈ Finset.range k, σ_i ^ (k - j) ≤ σ_i / (1 - σ_i) := by
        have h1 : ∑ j ∈ Finset.range k, σ_i ^ (k - j) = ∑ r ∈ Finset.range k, σ_i ^ (r + 1) := by
          rw [← Finset.sum_range_reflect (fun r ↦ σ_i ^ (r + 1)) k]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          congr 1
          omega
        rw [h1, sum_range_succ_eq_sum_Icc]
        exact sum_Icc_pow_le hσ_pos.le hσ_lt1 1 k
      rw [← Finset.sum_mul, ← add_mul, hpow_sum]
      have hmul := mul_le_mul_of_nonneg_right hpow_le
        (by positivity : 0 ≤ (μ_i / 2) * d (k + 1) ^ 2)
      linarith
    linarith
  have htot := Finset.sum_le_sum hk_bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
  have hdouble :
      (∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Ico 1 k, σ_i ^ (k - j) * ((1 / (2 * μ_i)) * q j ^ 2)) ≤
        ∑ j ∈ Finset.Icc 1 (K - 1), (1 / (2 * μ_i)) * (σ_i / (1 - σ_i)) * q j ^ 2 := by
    have hind_eq : ∀ k ∈ Finset.Icc 1 K,
        (∑ j ∈ Finset.Ico 1 k, σ_i ^ (k - j) * ((1 / (2 * μ_i)) * q j ^ 2)) =
          ∑ j ∈ Finset.Icc 1 (K - 1),
            if j < k then σ_i ^ (k - j) * ((1 / (2 * μ_i)) * q j ^ 2) else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hsub : Finset.Ico 1 k = (Finset.Icc 1 (K - 1)).filter (fun j ↦ j < k) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hsub, Finset.sum_filter]
    rw [Finset.sum_congr rfl hind_eq, Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hfilter_k :
        (∑ k ∈ Finset.Icc 1 K,
          if j < k then σ_i ^ (k - j) * ((1 / (2 * μ_i)) * q j ^ 2) else 0) =
        ∑ k ∈ Finset.Icc (j + 1) K, σ_i ^ (k - j) * ((1 / (2 * μ_i)) * q j ^ 2) := by
      have hsub_k : Finset.Icc (j + 1) K = (Finset.Icc 1 K).filter (fun k ↦ j < k) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_filter]
        omega
      rw [hsub_k, Finset.sum_filter]
    rw [hfilter_k, ← Finset.sum_mul]
    have hpow_j : ∑ k ∈ Finset.Icc (j + 1) K, σ_i ^ (k - j) ≤ σ_i / (1 - σ_i) := by
      have hcongr : ∑ k ∈ Finset.Icc (j + 1) K, σ_i ^ (k - j) =
          ∑ k ∈ Finset.Icc (j + 1) K, σ_i ^ (k + 1 - (j + 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        congr 1
        omega
      rw [hcongr]
      exact sum_Icc_pow_le hσ_pos.le hσ_lt1 (j + 1) K
    have hmul := mul_le_mul_of_nonneg_right hpow_j (by positivity : 0 ≤ (1 / (2 * μ_i)) * q j ^ 2)
    linarith
  have hinit_sum :
      (∑ k ∈ Finset.Icc 1 K, σ_i ^ k * ((1 / (2 * μ_i)) * (r₀ + q 0) ^ 2)) ≤
        (1 / (2 * μ_i)) * (σ_i / (1 - σ_i)) * (r₀ + q 0) ^ 2 := by
    rw [← Finset.sum_mul]
    have hpow_k : ∑ k ∈ Finset.Icc 1 K, σ_i ^ k ≤ σ_i / (1 - σ_i) := by
      simpa using sum_Icc_pow_le hσ_pos.le hσ_lt1 1 K
    have hmul := mul_le_mul_of_nonneg_right hpow_k
      (by positivity : 0 ≤ (1 / (2 * μ_i)) * (r₀ + q 0) ^ 2)
    linarith
  linarith

/-- Cumulative cross-term bound over `K` rounds for `FedADMM-In`:
for any `K : ℕ`, multipliers `\mu_i > 0`, and reference vector `u \in \mathbb{R}^{mn}`,
`\sum_{k=1}^K \langle u^{k+1} - u, I_\alpha e^k(u^{k+1}) \rangle` is bounded by the weighted
iterate differences plus the initial residual term. -/
theorem lemma2_cross_term_sum_le {m n : ℕ} {α β σ μ : Fin m → ℝ} {δ : ℝ}
    (hα : ∀ i : Fin m, 0 ≤ α i) (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ)
    (hσ_pos : ∀ i : Fin m, 0 < σ i) (hσ_lt1 : ∀ i : Fin m, σ i < 1)
    (hμ : ∀ i : Fin m, 0 < μ i)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u lam : ℕ → ClientVec m n} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFedADMMInSeq α β σ δ g u lam z) (K : ℕ) (u_ref : ClientVec m n) :
    let v_i : ℕ → Fin m → ClientDualGlobal n := fun k i ↦
      dualGlobalSlice (WithLp.toLp 2 (lam k, z k)) i
    let H_i : Fin m → (ClientDualGlobal n →L[ℝ] ClientDualGlobal n) := fun i ↦
      clientMetricOp n (β i) δ
    ∑ k ∈ Finset.Icc 1 K,
        ⟪u (k + 1) - u_ref, scaleClient m n α (localResidualVec g β (lam k) (z k) (u (k + 1)))⟫_ℝ ≤
      (∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
        α i * (μ i / 2) * (σ i / (1 - σ i)) * ‖u (k + 1) i - u_ref i‖ ^ 2) +
      (∑ k ∈ Finset.Icc 1 (K - 1), ∑ i : Fin m,
        α i * (1 / (2 * μ i)) * (σ i / (1 - σ i)) * β i *
          MonotoneOperator.metricNorm (H_i i) (v_i k i - v_i (k + 1) i) ^ 2) +
      (∑ i : Fin m, α i * (1 / (2 * μ i)) * (σ i / (1 - σ i)) *
        (‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖ +
          Real.sqrt (β i) * MonotoneOperator.metricNorm (H_i i) (v_i 0 i - v_i 1 i)) ^ 2) := by
  intro v_i H_i
  have hinner_expand : ∀ k : ℕ,
      ⟪u (k + 1) - u_ref, scaleClient m n α (localResidualVec g β (lam k) (z k) (u (k + 1)))⟫_ℝ ≤
        ∑ i : Fin m, α i * (‖u (k + 1) i - u_ref i‖ *
          ((∑ j ∈ Finset.range k,
            σ i ^ (k - j) * (Real.sqrt (β i) *
              MonotoneOperator.metricNorm (H_i i) (v_i j i - v_i (j + 1) i))) +
            σ i ^ k * ‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖)) := by
    intro k
    rw [inner_scaleClient_right]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, localResidualVec_apply]
    have hcs : ⟪u (k + 1) i - u_ref i,
        localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)⟫_ℝ ≤
        ‖u (k + 1) i - u_ref i‖ *
          ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖ :=
      real_inner_le_norm _ _
    have hres := norm_localResidual_le_sum hβ hδ hσ_pos hseq k i
    exact mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hres
      (norm_nonneg _))) (hα i)
  have hsum_k :
      (∑ k ∈ Finset.Icc 1 K,
        ⟪u (k + 1) - u_ref, scaleClient m n α (localResidualVec g β (lam k) (z k) (u (k + 1)))⟫_ℝ) ≤
      ∑ i : Fin m, α i * ∑ k ∈ Finset.Icc 1 K,
        ‖u (k + 1) i - u_ref i‖ *
          ((∑ j ∈ Finset.range k,
            σ i ^ (k - j) * (Real.sqrt (β i) *
              MonotoneOperator.metricNorm (H_i i) (v_i j i - v_i (j + 1) i))) +
            σ i ^ k * ‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc 1 K) ↦ hinner_expand k
    rw [Finset.sum_comm] at h1
    refine h1.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hclient : ∀ i : Fin m,
      (∑ k ∈ Finset.Icc 1 K,
        ‖u (k + 1) i - u_ref i‖ *
          ((∑ j ∈ Finset.range k,
            σ i ^ (k - j) * (Real.sqrt (β i) *
              MonotoneOperator.metricNorm (H_i i) (v_i j i - v_i (j + 1) i))) +
            σ i ^ k * ‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖)) ≤
      (∑ k ∈ Finset.Icc 1 K, (μ i / 2) * (σ i / (1 - σ i)) * ‖u (k + 1) i - u_ref i‖ ^ 2) +
      (∑ j ∈ Finset.Icc 1 (K - 1), (1 / (2 * μ i)) * (σ i / (1 - σ i)) *
        (Real.sqrt (β i) * MonotoneOperator.metricNorm (H_i i) (v_i j i - v_i (j + 1) i)) ^ 2) +
      (1 / (2 * μ i)) * (σ i / (1 - σ i)) *
        (‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖ +
          Real.sqrt (β i) * MonotoneOperator.metricNorm (H_i i) (v_i 0 i - v_i 1 i)) ^ 2 :=
    fun i ↦ lemma2_client_sum_le (hσ_pos i) (hσ_lt1 i) (hμ i)
      (fun k ↦ ‖u k i - u_ref i‖)
      (fun j ↦ Real.sqrt (β i) * MonotoneOperator.metricNorm (H_i i) (v_i j i - v_i (j + 1) i))
      ‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖ K
  have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hclient i) (hα i)
  refine hsum_k.trans (htot.trans_eq ?_)
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hβ i).le]
      ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Main Global Convergence Theorem (Theorem 3.3) -/

private lemma fedadmmIn_energy_bound {m n : ℕ} {α β σ c s μ : Fin m → ℝ} {δ : ℝ}
    (hα : ∀ i : Fin m, 0 < α i) (hα_sum : ∑ i : Fin m, α i = 1)
    (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ)
    (hσ_pos : ∀ i : Fin m, 0 < σ i) (hσ_lt1 : ∀ i : Fin m, σ i < 1)
    (hμ_pos : ∀ i : Fin m, 0 < μ i)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsmooth : ∀ i : Fin m, TauCeti.HasLipschitzGrad (s i) (f i) (g i))
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ (c i) (f i))
    {u lam : ℕ → ClientVec m n} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFedADMMInSeq α β σ δ g u lam z)
    {w_star : PrimalDualVec m n} (hw_star : viOp α g w_star = 0) :
    let v : ℕ → DualGlobalVec m n := fun k ↦ WithLp.toLp 2 (lam k, z k)
    let v_i : ℕ → Fin m → ClientDualGlobal n := fun k i ↦ dualGlobalSlice (v k) i
    let H_i : Fin m → (ClientDualGlobal n →L[ℝ] ClientDualGlobal n) := fun i ↦
      clientMetricOp n (β i) δ
    let M₁ : DualGlobalVec m n →L[ℝ] DualGlobalVec m n := globalMetricOp m n α β δ
    let C₀ : ℝ :=
      (∑ i : Fin m, α i * (1 / (2 * μ i)) * (σ i / (1 - σ i)) *
        (‖localResidual (g i) (β i) (lam 0 i) (z 0) (u 1 i)‖ +
          Real.sqrt (β i) * MonotoneOperator.metricNorm (H_i i) (v_i 0 i - v_i 1 i)) ^ 2) +
      (1 / 2) * MonotoneOperator.metricNorm M₁ (v 1 - w_star.ofLp.2) ^ 2
    ∀ K : ℕ,
      (∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
        α i * (c i - (μ i / 2) * (σ i / (1 - σ i))) * ‖u (k + 1) i - w_star.ofLp.1 i‖ ^ 2) +
      (∑ k ∈ Finset.Icc 1 (K - 1), ∑ i : Fin m,
        (α i / 2) * (1 - (1 / μ i) * (σ i * β i / (1 - σ i))) *
          MonotoneOperator.metricNorm (H_i i) (v_i k i - v_i (k + 1) i) ^ 2) ≤ C₀ := by
  intro v v_i H_i M₁ C₀ K
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp only [C₀]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by positivity)
    have hαi := hα i
    have hμi := hμ_pos i
    have h1 : 0 ≤ σ i / (1 - σ i) := div_nonneg (hσ_pos i).le (sub_pos.mpr (hσ_lt1 i)).le
    positivity
  by_cases hK : K = 0
  · subst hK
    simp [hC₀_nn]
  · have hvi_mono : ∀ k : ℕ,
        ∑ i : Fin m, α i * c i * ‖u (k + 1) i - w_star.ofLp.1 i‖ ^ 2 ≤
          ⟪WithLp.toLp 2 (u (k + 1), v (k + 1)) - w_star,
            viOp α g (WithLp.toLp 2 (u (k + 1), v (k + 1)))⟫_ℝ := by
      intro k
      have hdiff : ⟪WithLp.toLp 2 (u (k + 1), v (k + 1)) - w_star,
          viOp α g (WithLp.toLp 2 (u (k + 1), v (k + 1))) - viOp α g w_star⟫_ℝ =
          ∑ i : Fin m, α i * ⟪u (k + 1) i - w_star.ofLp.1 i,
            g i (u (k + 1) i) - g i (w_star.ofLp.1 i)⟫_ℝ :=
        inner_sub_viOp_sub α g (WithLp.toLp 2 (u (k + 1), v (k + 1))) w_star
      rw [hw_star, sub_zero] at hdiff
      rw [hdiff]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsc_i := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
        (hconv i) (hsmooth i).hasFDerivAt (u (k + 1) i) (w_star.ofLp.1 i)
      rw [real_inner_comm] at hsc_i
      have hmul := mul_le_mul_of_nonneg_left hsc_i (hα i).le
      linarith
    have h1 :
        (∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m, α i * c i * ‖u (k + 1) i - w_star.ofLp.1 i‖ ^ 2) ≤
        (∑ k ∈ Finset.Icc 1 K,
          ⟪u (k + 1) - w_star.ofLp.1,
            scaleClient m n α (localResidualVec g β (lam k) (z k) (u (k + 1)))⟫_ℝ) +
        (1 / 2) * (∑ k ∈ Finset.Icc 1 K,
          (MonotoneOperator.metricNorm M₁ (v k - w_star.ofLp.2) ^ 2 -
            MonotoneOperator.metricNorm M₁ (v (k + 1) - w_star.ofLp.2) ^ 2)) -
        (1 / 2) * (∑ k ∈ Finset.Icc 1 K,
          MonotoneOperator.metricNorm M₁ (v k - v (k + 1)) ^ 2) := by
      have hs1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc 1 K) ↦
        (hvi_mono k).trans (lemma1_vi_ineq hα hα_sum hβ hδ hseq k w_star)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs1
      have hsplit : ∑ k ∈ Finset.Icc 1 K,
          (MonotoneOperator.metricNorm M₁ (v k - w_star.ofLp.2) ^ 2 -
            MonotoneOperator.metricNorm M₁ (v (k + 1) - w_star.ofLp.2) ^ 2) =
          (∑ k ∈ Finset.Icc 1 K, MonotoneOperator.metricNorm M₁ (v k - w_star.ofLp.2) ^ 2) -
            ∑ k ∈ Finset.Icc 1 K, MonotoneOperator.metricNorm M₁ (v (k + 1) - w_star.ofLp.2) ^ 2 :=
        Finset.sum_sub_distrib _ _
      dsimp only [v, M₁] at hs1 hsplit ⊢
      linarith [hs1, hsplit]
    have htel :
        ∑ k ∈ Finset.Icc 1 K,
          (MonotoneOperator.metricNorm M₁ (v k - w_star.ofLp.2) ^ 2 -
            MonotoneOperator.metricNorm M₁ (v (k + 1) - w_star.ofLp.2) ^ 2) =
        MonotoneOperator.metricNorm M₁ (v 1 - w_star.ofLp.2) ^ 2 -
          MonotoneOperator.metricNorm M₁ (v (K + 1) - w_star.ofLp.2) ^ 2 := by
      rw [← sum_range_succ_eq_sum_Icc
        (fun k ↦ MonotoneOperator.metricNorm M₁ (v k - w_star.ofLp.2) ^ 2 -
          MonotoneOperator.metricNorm M₁ (v (k + 1) - w_star.ofLp.2) ^ 2) K]
      exact Finset.sum_range_sub'
        (fun k ↦ MonotoneOperator.metricNorm M₁ (v (k + 1) - w_star.ofLp.2) ^ 2) K
    have htel_le :
        ∑ k ∈ Finset.Icc 1 K,
          (MonotoneOperator.metricNorm M₁ (v k - w_star.ofLp.2) ^ 2 -
            MonotoneOperator.metricNorm M₁ (v (k + 1) - w_star.ofLp.2) ^ 2) ≤
        MonotoneOperator.metricNorm M₁ (v 1 - w_star.ofLp.2) ^ 2 :=
      htel ▸ sub_le_self _ (sq_nonneg _)
    have hv_sub :
        (∑ k ∈ Finset.Icc 1 (K - 1),
          ∑ i : Fin m, α i * MonotoneOperator.metricNorm (H_i i) (v_i k i - v_i (k + 1) i) ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 K,
          MonotoneOperator.metricNorm M₁ (v k - v (k + 1)) ^ 2 := by
      have hdecomp : ∀ k : ℕ, MonotoneOperator.metricNorm M₁ (v k - v (k + 1)) ^ 2 =
          ∑ i : Fin m, α i * MonotoneOperator.metricNorm (H_i i) (v_i k i - v_i (k + 1) i) ^ 2 :=
        fun k ↦ metricNorm_globalMetricOp_sq (fun i ↦ (hα i).le) hβ hδ (v k - v (k + 1))
      simp_rw [hdecomp]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le K 1))
        (fun _ _ _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i).le (sq_nonneg _))
    have hlem2 := lemma2_cross_term_sum_le (fun i ↦ (hα i).le) hβ hδ hσ_pos hσ_lt1 hμ_pos
      hseq K w_star.ofLp.1
    have halg1 :
        (∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
          α i * (c i - (μ i / 2) * (σ i / (1 - σ i))) * ‖u (k + 1) i - w_star.ofLp.1 i‖ ^ 2) =
        (∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m, α i * c i * ‖u (k + 1) i - w_star.ofLp.1 i‖ ^ 2) -
        (∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
          α i * (μ i / 2) * (σ i / (1 - σ i)) * ‖u (k + 1) i - w_star.ofLp.1 i‖ ^ 2) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have halg2 :
        (∑ k ∈ Finset.Icc 1 (K - 1), ∑ i : Fin m,
          (α i / 2) * (1 - (1 / μ i) * (σ i * β i / (1 - σ i))) *
            MonotoneOperator.metricNorm (H_i i) (v_i k i - v_i (k + 1) i) ^ 2) =
        (1 / 2) * (∑ k ∈ Finset.Icc 1 (K - 1),
          ∑ i : Fin m, α i * MonotoneOperator.metricNorm (H_i i) (v_i k i - v_i (k + 1) i) ^ 2) -
        (∑ k ∈ Finset.Icc 1 (K - 1), ∑ i : Fin m,
          α i * (1 / (2 * μ i)) * (σ i / (1 - σ i)) * β i *
            MonotoneOperator.metricNorm (H_i i) (v_i k i - v_i (k + 1) i) ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [halg1, halg2]
    dsimp only [v, v_i, H_i, M₁, C₀] at h1 htel_le hv_sub hlem2 ⊢
    have htel_half := mul_le_mul_of_nonneg_left htel_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hv_half := mul_le_mul_of_nonneg_left hv_sub (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith [h1, hlem2, htel_half, hv_half]

private lemma summable_sq_of_Icc_weighted_le {w C : ℝ} (hw : 0 < w) {d : ℕ → ℝ}
    (hle : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, w * d k ^ 2 ≤ C) :
    Summable (fun k : ℕ ↦ d k ^ 2) := by
  have hC0 : 0 ≤ C := by simpa using hle 0
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := d 0 ^ 2 + C / w) fun N ↦ ?_
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact add_nonneg (sq_nonneg _) (div_nonneg hC0 hw.le)
  | succ M =>
    rw [Finset.sum_range_succ', sum_range_succ_eq_sum_Icc (fun k ↦ d k ^ 2) M]
    have hdiv : ∑ k ∈ Finset.Icc 1 M, d k ^ 2 ≤ C / w := by
      rw [le_div_iff₀ hw]
      calc (∑ k ∈ Finset.Icc 1 M, d k ^ 2) * w
          = ∑ k ∈ Finset.Icc 1 M, w * d k ^ 2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ C := hle M
    linarith

private lemma tendsto_zero_of_Icc_weighted_le {w C : ℝ} (hw : 0 < w) {d : ℕ → ℝ}
    (hd : ∀ k : ℕ, 0 ≤ d k) (hle : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, w * d k ^ 2 ≤ C) :
    Tendsto d atTop (𝓝 0) :=
  tendsto_zero_of_sq_tendsto_zero hd (summable_sq_of_Icc_weighted_le hw hle).tendsto_atTop_zero

private lemma tendsto_lam_of_u_z_res {n : ℕ} {s_i β_i : ℝ} (hβ : 0 < β_i)
    {g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlip : ∀ x y, ‖g_i x - g_i y‖ ≤ s_i * ‖x - y‖)
    {u_i lam_i z : ℕ → EuclideanSpace ℝ (Fin n)} {z_star : EuclideanSpace ℝ (Fin n)}
    (hu : Tendsto u_i atTop (𝓝 z_star))
    (huz : Tendsto (fun k ↦ u_i (k + 1) - z k) atTop (𝓝 0))
    (hres : Tendsto (fun k ↦ ‖localResidual g_i β_i (lam_i k) (z k) (u_i (k + 1))‖)
      atTop (𝓝 0)) :
    Tendsto lam_i atTop (𝓝 (g_i z_star)) := by
  have hbound : ∀ k : ℕ, ‖lam_i k - g_i z_star‖ ≤
      s_i * ‖u_i (k + 1) - z_star‖ + β_i * ‖u_i (k + 1) - z k‖ +
        ‖localResidual g_i β_i (lam_i k) (z k) (u_i (k + 1))‖ := fun k ↦ by
    have hid : lam_i k - g_i z_star =
        (g_i (u_i (k + 1)) - g_i z_star) + β_i • (u_i (k + 1) - z k) -
          localResidual g_i β_i (lam_i k) (z k) (u_i (k + 1)) := by
      rw [localResidual_eq]
      abel
    rw [hid]
    have htri1 := norm_sub_le
      ((g_i (u_i (k + 1)) - g_i z_star) + β_i • (u_i (k + 1) - z k))
      (localResidual g_i β_i (lam_i k) (z k) (u_i (k + 1)))
    have htri2 := norm_add_le
      (g_i (u_i (k + 1)) - g_i z_star) (β_i • (u_i (k + 1) - z k))
    have hlip_k := hlip (u_i (k + 1)) z_star
    rw [norm_smul, Real.norm_of_nonneg hβ.le] at htri2
    linarith
  have ht1 : Tendsto (fun k ↦ ‖u_i (k + 1) - z_star‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa using ((tendsto_add_atTop_iff_nat (f := u_i) 1).mpr hu).sub_const z_star)
  have ht2 : Tendsto (fun k ↦ ‖u_i (k + 1) - z k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp huz
  have hrhs0 : Tendsto (fun k ↦ s_i * ‖u_i (k + 1) - z_star‖ +
      β_i * ‖u_i (k + 1) - z k‖ +
      ‖localResidual g_i β_i (lam_i k) (z k) (u_i (k + 1))‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul ht1).add (tendsto_const_nhds.mul ht2)).add hres
  have hsub0 : Tendsto (fun k ↦ lam_i k - g_i z_star) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ norm_nonneg _) hbound
  simpa using hsub0.add_const (g_i z_star)

/-- Convergence of `FedADMM-In` at a given variational zero `w^* = (u^*, \lambda^*, z^*)`
(`viOp α g w_star = 0`): `\|e_i^k(u_i^{k+1})\| \to 0`, `u_i^k \to u_i^*`,
`\lambda_i^k \to \lambda_i^*`, and `z^k \to z^*` as `k \to \infty` for every client `i \in [m]`. -/
theorem thm_fedadmmIn_at {m n : ℕ} {α β σ c s : Fin m → ℝ} {δ : ℝ}
    (hα : ∀ i : Fin m, 0 < α i) (hα_sum : ∑ i : Fin m, α i = 1)
    (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ)
    (hc : ∀ i : Fin m, 0 < c i)
    (hσ_pos : ∀ i : Fin m, 0 < σ i)
    (hσ_lt : ∀ i : Fin m, σ i < Real.sqrt (2 * c i) / (Real.sqrt (2 * c i) + Real.sqrt (β i)))
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsmooth : ∀ i : Fin m, TauCeti.HasLipschitzGrad (s i) (f i) (g i))
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ (c i) (f i))
    {u lam : ℕ → ClientVec m n} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFedADMMInSeq α β σ δ g u lam z)
    {w_star : PrimalDualVec m n} (hw_star : viOp α g w_star = 0) :
    (∀ i : Fin m,
      Tendsto (fun k ↦ ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖)
        atTop (𝓝 0)) ∧
    (∀ i : Fin m, Tendsto (fun k ↦ u k i) atTop (𝓝 (w_star.ofLp.1 i))) ∧
    (∀ i : Fin m, Tendsto (fun k ↦ lam k i) atTop (𝓝 (w_star.ofLp.2.ofLp.1 i))) ∧
    Tendsto z atTop (𝓝 w_star.ofLp.2.ofLp.2) := by
  have hσ_lt1 : ∀ i : Fin m, σ i < 1 := fun i ↦ (hσ_lt i).trans (sigmaBound_lt_one (hc i) (hβ i))
  choose μ hμ_pos hc_gap h1_gap using fun i ↦ exists_mu_pos (hc i) (hβ i) (hσ_pos i) (hσ_lt i)
  let v : ℕ → DualGlobalVec m n := fun k ↦ WithLp.toLp 2 (lam k, z k)
  let v_i : ℕ → Fin m → ClientDualGlobal n := fun k i ↦ dualGlobalSlice (v k) i
  let H_i : Fin m → (ClientDualGlobal n →L[ℝ] ClientDualGlobal n) := fun i ↦
    clientMetricOp n (β i) δ
  have henergy := fedadmmIn_energy_bound hα hα_sum hβ hδ hσ_pos hσ_lt1 hμ_pos hsmooth hconv
    hseq hw_star
  dsimp only at henergy
  have hu_conv : ∀ i : Fin m, Tendsto (fun k ↦ u k i) atTop (𝓝 (w_star.ofLp.1 i)) := by
    intro i
    have hnorm : Tendsto (fun k ↦ ‖u (k + 1) i - w_star.ofLp.1 i‖) atTop (𝓝 0) :=
      tendsto_zero_of_Icc_weighted_le (mul_pos (hα i) (hc_gap i)) (fun _ ↦ norm_nonneg _)
        fun N ↦ by
          have hs1 := Finset.sum_le_sum fun (k : ℕ) (_ : k ∈ Finset.Icc 1 N) ↦
            Finset.single_le_sum (fun j _ ↦
              mul_nonneg (mul_pos (hα j) (hc_gap j)).le
                (sq_nonneg ‖u (k + 1) j - w_star.ofLp.1 j‖)) (Finset.mem_univ i)
          have hs2 : 0 ≤ ∑ k ∈ Finset.Icc 1 (N - 1), ∑ j : Fin m,
              (α j / 2) * (1 - (1 / μ j) * (σ j * β j / (1 - σ j))) *
                MonotoneOperator.metricNorm (H_i j) (v_i k j - v_i (k + 1) j) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
              mul_nonneg (mul_pos (div_pos (hα j) zero_lt_two) (h1_gap j)).le (sq_nonneg _)
          dsimp only [v, v_i, H_i] at hs2
          exact (le_add_of_nonneg_right hs2).trans' hs1 |>.trans (henergy N)
    exact (tendsto_add_atTop_iff_nat 1).mp
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).add_const (w_star.ofLp.1 i))
  have hv_diff_conv : ∀ i : Fin m,
      Tendsto (fun k ↦ MonotoneOperator.metricNorm (H_i i) (v_i k i - v_i (k + 1) i))
        atTop (𝓝 0) := by
    intro i
    exact tendsto_zero_of_Icc_weighted_le (mul_pos (div_pos (hα i) zero_lt_two) (h1_gap i))
      (fun _ ↦ MonotoneOperator.metricNorm_nonneg _ _) fun N ↦ by
        have hs1 : ∑ k ∈ Finset.Icc 1 N,
            (α i / 2) * (1 - (1 / μ i) * (σ i * β i / (1 - σ i))) *
              MonotoneOperator.metricNorm (H_i i) (v_i k i - v_i (k + 1) i) ^ 2 ≤
            ∑ k ∈ Finset.Icc 1 ((N + 1) - 1), ∑ j : Fin m,
              (α j / 2) * (1 - (1 / μ j) * (σ j * β j / (1 - σ j))) *
                MonotoneOperator.metricNorm (H_i j) (v_i k j - v_i (k + 1) j) ^ 2 := by
          simp only [Nat.add_sub_cancel]
          exact Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum
            (fun j _ ↦ mul_nonneg (mul_pos (div_pos (hα j) zero_lt_two) (h1_gap j)).le
              (sq_nonneg (MonotoneOperator.metricNorm (H_i j) (v_i k j - v_i (k + 1) j))))
            (Finset.mem_univ i)
        have hs2 : 0 ≤ ∑ k ∈ Finset.Icc 1 (N + 1), ∑ j : Fin m,
            α j * (c j - (μ j / 2) * (σ j / (1 - σ j))) *
              ‖u (k + 1) j - w_star.ofLp.1 j‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
            mul_nonneg (mul_pos (hα j) (hc_gap j)).le (sq_nonneg _)
        dsimp only [v, v_i, H_i] at hs1
        exact (le_add_of_nonneg_left hs2).trans' hs1 |>.trans (henergy (N + 1))
  have hvi_norm_conv : ∀ i : Fin m, Tendsto (fun k ↦ v_i k i - v_i (k + 1) i) atTop (𝓝 0) := by
    intro i
    have hMi := isMetricOperator_clientMetricOp n (hβ i) hδ
    have hle : ∀ k : ℕ, ‖v_i k i - v_i (k + 1) i‖ ≤
        (Real.sqrt ((max (2 * β i) (2 * β i / δ) + 1 / (δ * β i))⁻¹))⁻¹ *
          MonotoneOperator.metricNorm (H_i i) (v_i k i - v_i (k + 1) i) := fun k ↦ by
      have hlow := MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hMi (v_i k i - v_i (k + 1) i)
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hMi.pos_lower)).mpr (by simpa [mul_comm] using hlow)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul (hv_diff_conv i))
      (fun _ ↦ norm_nonneg _) hle
  have hlam_diff_conv : ∀ i : Fin m, Tendsto (fun k ↦ lam k i - lam (k + 1) i) atTop (𝓝 0) := by
    intro i
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_zero_iff_norm_tendsto_zero).mp (hvi_norm_conv i))
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hvsq : ‖v_i k i - v_i (k + 1) i‖ ^ 2 =
        ‖lam k i - lam (k + 1) i‖ ^ 2 + ‖z k - z (k + 1)‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (v_i k i - v_i (k + 1) i)
    exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _)
      (by linarith [sq_nonneg ‖z k - z (k + 1)‖])
  have hu_sub_z_conv : ∀ i : Fin m, Tendsto (fun k ↦ u (k + 1) i - z k) atTop (𝓝 0) := by
    intro i
    have heq : ∀ k : ℕ, u (k + 1) i - z k = (β i)⁻¹ • (lam k i - lam (k + 1) i) := fun k ↦ by
      rw [(hseq k).2.1 i, sub_sub_cancel, smul_smul, inv_mul_cancel₀ (hβ i).ne', one_smul]
    simp_rw [heq]
    simpa using (tendsto_const_nhds (x := (β i)⁻¹)).smul (hlam_diff_conv i)
  have hz_conv : Tendsto z atTop (𝓝 w_star.ofLp.2.ofLp.2) := by
    obtain ⟨i₀⟩ := nonempty_fin_of_sum_eq_one hα_sum
    have hu_eq_z : w_star.ofLp.1 i₀ = w_star.ofLp.2.ofLp.2 :=
      ((viOp_eq_zero_iff (fun i ↦ (hα i).ne') g w_star).mp hw_star).1 i₀
    have hu_succ : Tendsto (fun k ↦ u (k + 1) i₀ - w_star.ofLp.1 i₀) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat (f := fun k ↦ u k i₀) 1).mpr
        (hu_conv i₀)).sub_const (w_star.ofLp.1 i₀)
    have hdecomp : (fun k : ℕ ↦ z k - w_star.ofLp.2.ofLp.2) =
        fun k : ℕ ↦ (u (k + 1) i₀ - w_star.ofLp.1 i₀) - (u (k + 1) i₀ - z k) :=
      funext fun k ↦ by rw [hu_eq_z]; abel
    have hsub0 : Tendsto (fun k ↦ z k - w_star.ofLp.2.ofLp.2) atTop (𝓝 0) := by
      rw [hdecomp]
      simpa using hu_succ.sub (hu_sub_z_conv i₀)
    simpa using hsub0.add_const w_star.ofLp.2.ofLp.2
  have hres_conv : ∀ i : Fin m,
      Tendsto (fun k ↦ ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖)
        atTop (𝓝 0) := by
    intro i
    refine tendsto_zero_of_le_mul_add (fun _ ↦ norm_nonneg _) (hσ_pos i).le (hσ_lt1 i)
      (fun k ↦ norm_localResidual_succ_le hβ hδ hσ_pos hseq k i) ?_
    simpa [mul_assoc, v, v_i, H_i] using
      (tendsto_const_nhds (x := σ i * Real.sqrt (β i))).mul (hv_diff_conv i)
  have hlam_conv : ∀ i : Fin m, Tendsto (fun k ↦ lam k i) atTop (𝓝 (w_star.ofLp.2.ofLp.1 i)) := by
    intro i
    have hvi_zero := (viOp_eq_zero_iff (fun j ↦ (hα j).ne') g w_star).mp hw_star
    rw [hvi_zero.2.1 i, ← hvi_zero.1 i]
    exact tendsto_lam_of_u_z_res (hβ i) (hsmooth i).lipschitz (hu_conv i)
      (hu_sub_z_conv i) (hres_conv i)
  exact ⟨hres_conv, hu_conv, hlam_conv, hz_conv⟩

/-- Global convergence of `FedADMM-In`:
for `s_i`-smooth and `c_i`-strongly convex client losses `f_i` (`c_i > 0`), positive client
weights `\alpha_i > 0` (`\sum_{i=1}^m \alpha_i = 1`), positive penalty parameters `\beta_i > 0`,
memory parameter `\delta > 0`, and adaptive inexactness parameters
`0 < \sigma_i < \frac{\sqrt{2 c_i}}{\sqrt{2 c_i} + \sqrt{\beta_i}}`, there exists a unique
primal-dual variational zero `w^* = (u^*, \lambda^*, z^*)` (`viOp α g w^* = 0`), and every
`FedADMM-In` sequence `{w^k} = {(u^k, \lambda^k, z^k)}` satisfies `\|e_i^k(u_i^{k+1})\| \to 0`,
`u_i^k \to u_i^*`, `\lambda_i^k \to \lambda_i^*`, and `z^k \to z^*` as `k \to \infty` for all
`i \in [m]`. -/
theorem thm_fedadmmIn {m n : ℕ} {α β σ c s : Fin m → ℝ} {δ : ℝ}
    (hα : ∀ i : Fin m, 0 < α i) (hα_sum : ∑ i : Fin m, α i = 1)
    (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ)
    (hc : ∀ i : Fin m, 0 < c i)
    (hσ_pos : ∀ i : Fin m, 0 < σ i)
    (hσ_lt : ∀ i : Fin m, σ i < Real.sqrt (2 * c i) / (Real.sqrt (2 * c i) + Real.sqrt (β i)))
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsmooth : ∀ i : Fin m, TauCeti.HasLipschitzGrad (s i) (f i) (g i))
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ (c i) (f i))
    {u lam : ℕ → ClientVec m n} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFedADMMInSeq α β σ δ g u lam z) :
    ∃! w_star : PrimalDualVec m n,
      viOp α g w_star = 0 ∧
      (∀ i : Fin m,
        Tendsto (fun k ↦ ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖)
          atTop (𝓝 0)) ∧
      (∀ i : Fin m, Tendsto (fun k ↦ u k i) atTop (𝓝 (w_star.ofLp.1 i))) ∧
      (∀ i : Fin m, Tendsto (fun k ↦ lam k i) atTop (𝓝 (w_star.ofLp.2.ofLp.1 i))) ∧
      Tendsto z atTop (𝓝 w_star.ofLp.2.ofLp.2) := by
  have hg : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)), HasGradientAt (f i) (g i x) x :=
    fun i x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hsmooth i).hasFDerivAt x)
  obtain ⟨w_star, hw_star, hw_uniq⟩ := existsUnique_viZero hα hα_sum hc hg hconv
  refine ⟨w_star, ⟨hw_star, thm_fedadmmIn_at hα hα_sum hβ hδ hc hσ_pos hσ_lt hsmooth hconv hseq
    hw_star⟩, fun w' hw' ↦ hw_uniq w' hw'.1⟩

end Papers.arxiv_2402_13989
