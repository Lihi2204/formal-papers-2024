module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11526.EulerianInterpolation
public import Papers.arxiv_2403_11526.OleinikTV

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Wasserstein-1 and $L^1$ Stability of Discrete Eulerian Densities

This module establishes the quantitative $1$-Wasserstein stability estimate between two
Follow-the-Leader (FtL) Eulerian discrete densities on $[0, T]$, the conditional $L^1$ stability
estimates in terms of the time-supremum of the $1$-Wasserstein distance (under either a uniform
initial discrete total variation bound or the Oleinik condition `(V2)`), and the full Discrete
Eulerian Stability Theorem (Theorem 1.3).

## Main declarations

* `Papers.arxiv_2403_11526.wasserstein1_eulerianMeasure_le_init_add`,
  `Papers.arxiv_2403_11526.sSup_wasserstein1_eulerianMeasure_le_init_add`,
  `Papers.arxiv_2403_11526.discrete_eulerian_wasserstein_stability`: single-$N$ and uniform-in-$T$
  $1$-Wasserstein stability estimates for Eulerian discrete densities along FtL solutions under
  `IsVelocityV1`.
* `Papers.arxiv_2403_11526.l1_eulerianDensity_sub_sq_le_of_init_tv_bdd`,
  `Papers.arxiv_2403_11526.l1_eulerianDensity_sub_sq_le_of_isVelocityV2`: $L^1(\mathbb{R})$
  squared stability bounds controlled by $\sup_{\tau \in [0, T]} W_1$ under a uniform initial
  total variation bound or under `IsVelocityV2`.
* `Papers.arxiv_2403_11526.discrete_eulerian_stability_of_init_tv_bdd`,
  `Papers.arxiv_2403_11526.discrete_eulerian_stability_delta_of_isVelocityV2`,
  `Papers.arxiv_2403_11526.discrete_eulerian_stability_subseq_of_isVelocityV2`,
  `Papers.arxiv_2403_11526.discrete_eulerian_stability`: uniform-in-time $L^1$ stability
  (for bounded initial discrete TV) and diagonal-subsequence uniform-on-$[1/(k+1), T]$ $L^1$
  stability (under `IsVelocityV2`), completing Theorem 1.3.

## Source correspondence (`arXiv:2403.11526v1`)

* Wasserstein-1 stability estimate.
* $L^1$ stability from time-uniform $W_1$ / CDF $L^1$ control.
* Discrete Eulerian Stability Theorem.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-! ### Private helpers for quantile estimates and cellwise integration -/

private lemma exists_fin_mem_Ico_grid {N : ℕ} (hN : 0 < N) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∃ j : Fin N, z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hk_lt : Nat.floor (z * N) < N := by
    rw [Nat.floor_lt (mul_nonneg hz.1.le hN_pos.le)]
    exact (mul_lt_iff_lt_one_left hN_pos).mpr hz.2
  refine ⟨⟨Nat.floor (z * N), hk_lt⟩, ?_, ?_⟩
  · exact (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg hz.1.le hN_pos.le))
  · exact (lt_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (z * N))

private lemma pseudoInverse_eulerianMeasure_eval {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) {j : Fin N} {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hj : z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    pseudoInverse (eulerianMeasure N x t) z =
      x t j.castSucc + (z - (j.val : ℝ) / N) / discreteDensity N x t j := by
  rw [pseudoInverse_eulerianMeasure_eq hN hmono ⟨hz0, hz1.le⟩,
    indicator_of_notMem (fun hm ↦ hz1.ne (mem_singleton_iff.mp hm)), add_zero]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ indicator_of_notMem (fun hm ↦ by
    have hle : ∀ {p q : Fin N}, p < q → ((p.val : ℝ) + 1) / N ≤ (q.val : ℝ) / N := fun h ↦
      div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)
    rcases lt_or_gt_of_ne hkj with hk | hk <;> linarith [hle hk, hm.1, hm.2, hj.1, hj.2]) _)
    (fun hm ↦ absurd (Finset.mem_univ j) hm), indicator_of_mem hj]

private lemma pseudoInverse_eulerianMeasure_sub_eq {N : ℕ} (hN : 0 < N)
    {x xTilde : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hmono : StrictMono (x t)) (hmonoT : StrictMono (xTilde t))
    {j : Fin N} {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hj : z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    pseudoInverse (eulerianMeasure N x t) z - pseudoInverse (eulerianMeasure N xTilde t) z =
      (1 - (z - (j.val : ℝ) / N) * N) * (x t j.castSucc - xTilde t j.castSucc) +
        ((z - (j.val : ℝ) / N) * N) * (x t j.succ - xTilde t j.succ) := by
  rw [pseudoInverse_eulerianMeasure_eval hN hmono hz0 hz1 hj,
    pseudoInverse_eulerianMeasure_eval hN hmonoT hz0 hz1 hj]
  have hdiv : ∀ (u : ℝ → Fin (N + 1) → ℝ),
      (z - (j.val : ℝ) / N) / discreteDensity N u t j =
        ((z - (j.val : ℝ) / N) * N) * (u t j.succ - u t j.castSucc) := fun u ↦ by
    rw [div_eq_mul_one_div, ← invDiscreteDensity_eq_one_div_discreteDensity,
      invDiscreteDensity_eq_mul_sub]
    ring
  rw [hdiv x, hdiv xTilde]
  ring

private lemma continuousOn_discreteDensity_Ici {v : ℝ → ℝ} {N : ℕ}
    {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (j : Fin N) :
    ContinuousOn (fun s ↦ discreteDensity N x s j) (Ici 0) := by
  have hN : (0 : ℝ) < (1 : ℝ) / N := by
    have := hx.pos
    positivity
  simp_rw [discreteDensity_apply]
  exact continuousOn_const.div
    ((hx.continuousOn_coord j.succ).sub (hx.continuousOn_coord j.castSucc))
    fun s hs ↦ (hN.trans_le (hx.gap_ge hs j)).ne'

private lemma intervalIntegrable_v_discreteDensity {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    IntervalIntegrable (fun s ↦ v (discreteDensity N x s j)) volume 0 t := by
  have hc : ContinuousOn (fun s ↦ v (discreteDensity N x s j)) (Ici 0) :=
    hv.continuousOn.comp (continuousOn_discreteDensity_Ici hx j) fun s hs ↦
      Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs j)
  exact (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht

private lemma integrableOn_abs_pseudoInverse_eulerianMeasure_sub {N : ℕ} (hN : 0 < N)
    {x xTilde : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hmono : StrictMono (x t)) (hmonoT : StrictMono (xTilde t)) :
    IntegrableOn (fun z ↦ |pseudoInverse (eulerianMeasure N x t) z -
        pseudoInverse (eulerianMeasure N xTilde t) z|) (Ioo (0 : ℝ) 1) volume := by
  let M : ℝ := |x t 0| + |x t (Fin.last N)| + |xTilde t 0| + |xTilde t (Fin.last N)|
  have hmeas : AEStronglyMeasurable (fun z ↦ |pseudoInverse (eulerianMeasure N x t) z -
      pseudoInverse (eulerianMeasure N xTilde t) z|) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simp_rw [pseudoInverse_eq_quantile, ← Real.norm_eq_abs]
    exact (((Measure.measurable_quantile _).sub
      (Measure.measurable_quantile _)).aestronglyMeasurable).norm
  refine Integrable.mono' (integrableOn_const (C := M) (by simp [Real.volume_Ioo])) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [Real.norm_eq_abs, abs_abs]
  obtain ⟨j, hj⟩ := exists_fin_mem_Ico_grid hN hz
  rw [pseudoInverse_eulerianMeasure_sub_eq hN hmono hmonoT hz.1 hz.2 hj]
  let α := (z - (j.val : ℝ) / N) * N
  have hα0 : 0 ≤ α := mul_nonneg (sub_nonneg.mpr hj.1) (Nat.cast_nonneg N)
  have hα1 : α ≤ 1 := (mul_le_mul_of_nonneg_right
    (by linarith [hj.2, show ((j.val : ℝ) + 1) / N = (j.val : ℝ) / N + (1 : ℝ) / N by ring])
    (Nat.cast_nonneg N)).trans_eq (one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne'))
  have hbd_u : ∀ (u : Fin (N + 1) → ℝ), StrictMono u → ∀ i : Fin (N + 1),
      |u i| ≤ |u 0| + |u (Fin.last N)| := fun u hu i ↦ by
    have h0 := hu.monotone (Fin.zero_le i)
    have h1 := hu.monotone (Fin.le_last i)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (u 0), abs_nonneg (u (Fin.last N))],
      by linarith [le_abs_self (u (Fin.last N)), abs_nonneg (u 0)]⟩
  have hc0 : |x t j.castSucc - xTilde t j.castSucc| ≤ M :=
    (abs_sub _ _).trans (by
      linarith [hbd_u (x t) hmono j.castSucc, hbd_u (xTilde t) hmonoT j.castSucc])
  have hc1 : |x t j.succ - xTilde t j.succ| ≤ M :=
    (abs_sub _ _).trans (by
      linarith [hbd_u (x t) hmono j.succ, hbd_u (xTilde t) hmonoT j.succ])
  calc
    |(1 - α) * (x t j.castSucc - xTilde t j.castSucc) +
        α * (x t j.succ - xTilde t j.succ)| ≤
      |(1 - α) * (x t j.castSucc - xTilde t j.castSucc)| +
        |α * (x t j.succ - xTilde t j.succ)| := abs_add_le _ _
    _ = (1 - α) * |x t j.castSucc - xTilde t j.castSucc| +
        α * |x t j.succ - xTilde t j.succ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]
    _ ≤ (1 - α) * M + α * M := add_le_add
      (mul_le_mul_of_nonneg_left hc0 (sub_nonneg.mpr hα1))
      (mul_le_mul_of_nonneg_left hc1 hα0)
    _ = M := by ring

private lemma setIntegral_grid_stepSum_Ioo {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) :
    ∫ z in Ioo (0 : ℝ) 1,
        (∑ j : Fin N, indicator (Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N))
          (fun _ ↦ c j) z) =
      (1 / (N : ℝ)) * ∑ j : Fin N, c j := by
  let g : ℝ → ℝ := fun z ↦
    ∑ j : Fin N, indicator (Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) (fun _ ↦ c j) z
  have hg_zero : ∀ z ∉ Ico (0 : ℝ) 1, g z = 0 := fun z hz ↦ by
    dsimp [g]
    refine Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hm ↦ hz ?_) _
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) / N := by positivity
    have hj1 : ((j.val : ℝ) + 1) / N ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast j.isLt) (Nat.cast_nonneg N)
    exact ⟨hj0.trans hm.1, hm.2.trans_le hj1⟩
  have hint_g : Integrable g volume := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    exact (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
  have hcongr : ∫ z in Ioo (0 : ℝ) 1, g z = ∫ z, g z := by
    rw [setIntegral_congr_set Ioo_ae_eq_Icc, ← setIntegral_congr_set Ico_ae_eq_Icc,
      setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero]
  rw [hcongr]
  have hsum_int : ∫ z, g z = ∑ j : Fin N,
      ∫ z, indicator (Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) (fun _ ↦ c j) z := by
    dsimp [g]
    exact integral_finsetSum Finset.univ fun j _ ↦
      (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
  rw [hsum_int, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : (j.val : ℝ) / N ≤ ((j.val : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  have hlen : ((j.val : ℝ) + 1) / N - (j.val : ℝ) / N = 1 / (N : ℝ) := by ring
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico, hlen,
    max_eq_left (div_nonneg zero_le_one (Nat.cast_nonneg N)), smul_eq_mul]

private lemma sum_shift_le_sum {N : ℕ} (hN : 0 < N) {I : Fin N → ℝ} (hI : ∀ k, 0 ≤ I k) :
    (∑ j : Fin N, if h : j.val + 1 < N then I ⟨j.val + 1, h⟩ else 0) ≤ ∑ k : Fin N, I k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
  rw [dite_eq_right_of_eq_false (eq_false hlast), add_zero]
  have hmid : (∑ j : Fin m,
      if h : (j.castSucc).val + 1 < m + 1 then I ⟨(j.castSucc).val + 1, h⟩ else 0) =
      ∑ j : Fin m, I j.succ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j.castSucc).val + 1 < m + 1 := by simp [j.isLt]
    rw [dite_eq_left_of_eq_true (eq_true hj)]
    rfl
  rw [hmid]
  exact le_add_of_nonneg_left (hI 0)

/-! ### Proposition 5.2: 1-Wasserstein stability for Eulerian discrete densities -/

/-- Single-$N$, single-time $1$-Wasserstein stability estimate between two Eulerian discrete
densities along FtL solutions under `IsVelocityV1`:
$W_1(\rho^{E,N}(t), \tilde{\rho}^{E,N}(t)) \le W_1(\rho^{E,N}(0), \tilde{\rho}^{E,N}(0)) +
  2 L t \sum_{j=0}^{N-1} |(\bar{x}_{j+1} - \bar{x}_j) - (\bar{\tilde{x}}_{j+1} -
  \bar{\tilde{x}}_j)|$. -/
theorem wasserstein1_eulerianMeasure_le_init_add {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar xTildeBar : Fin (N + 1) → ℝ} {x xTilde : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (hxTilde : IsFtLSolution v N xTildeBar xTilde)
    {t : ℝ} (ht : 0 ≤ t) :
    wasserstein1 (eulerianMeasure N x t) (eulerianMeasure N xTilde t) ≤
      wasserstein1 (eulerianMeasure N x 0) (eulerianMeasure N xTilde 0) +
        2 * (L : ℝ) * t *
          ∑ j : Fin N,
            |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)| := by
  have hN : 0 < N := hx.pos
  have hmono_t := hx.strictMono ht
  have hmonoT_t := hxTilde.strictMono ht
  have hmono_0 := hx.strictMono le_rfl
  have hmonoT_0 := hxTilde.strictMono le_rfl
  rw [wasserstein1_eq_setIntegral_abs_pseudoInverse_sub
      (isCompactProbMeasure_eulerianMeasure hN x t hmono_t)
      (isCompactProbMeasure_eulerianMeasure hN xTilde t hmonoT_t),
    wasserstein1_eq_setIntegral_abs_pseudoInverse_sub
      (isCompactProbMeasure_eulerianMeasure hN x 0 hmono_0)
      (isCompactProbMeasure_eulerianMeasure hN xTilde 0 hmonoT_0),
    ← setIntegral_congr_set Ioo_ae_eq_Icc, ← setIntegral_congr_set Ioo_ae_eq_Icc]
  let I : Fin N → ℝ := fun k ↦
    (L : ℝ) * ∫ s in (0 : ℝ)..t, |discreteDensity N x s k - discreteDensity N xTilde s k|
  have hI_nonneg : ∀ k : Fin N, 0 ≤ I k := fun k ↦
    mul_nonneg L.coe_nonneg (intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _)
  let c : Fin N → ℝ := fun j ↦
    I j + if h : j.val + 1 < N then I ⟨j.val + 1, h⟩ else 0
  let step : ℝ → ℝ := fun z ↦
    ∑ j : Fin N, indicator (Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) (fun _ ↦ c j) z
  have hpt : ∀ z ∈ Ioo (0 : ℝ) 1,
      |pseudoInverse (eulerianMeasure N x t) z -
          pseudoInverse (eulerianMeasure N xTilde t) z| ≤
        |pseudoInverse (eulerianMeasure N x 0) z -
            pseudoInverse (eulerianMeasure N xTilde 0) z| + step z := by
    intro z hz
    obtain ⟨j, hj⟩ := exists_fin_mem_Ico_grid hN hz
    rw [pseudoInverse_eulerianMeasure_sub_eq hN hmono_t hmonoT_t hz.1 hz.2 hj,
      pseudoInverse_eulerianMeasure_sub_eq hN hmono_0 hmonoT_0 hz.1 hz.2 hj]
    let α := (z - (j.val : ℝ) / N) * N
    have hα0 : 0 ≤ α := mul_nonneg (sub_nonneg.mpr hj.1) (Nat.cast_nonneg N)
    have hα1 : α ≤ 1 := (mul_le_mul_of_nonneg_right
      (by linarith [hj.2, show ((j.val : ℝ) + 1) / N = (j.val : ℝ) / N + (1 : ℝ) / N by ring])
      (Nat.cast_nonneg N)).trans_eq (one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne'))
    have hcast_eq : x t j.castSucc - xTilde t j.castSucc =
        (x 0 j.castSucc - xTilde 0 j.castSucc) +
          ∫ s in (0 : ℝ)..t,
            (v (discreteDensity N x s j) - v (discreteDensity N xTilde s j)) := by
      rw [hx.castSucc_eq_add_integral hv ht j, hxTilde.castSucc_eq_add_integral hv ht j,
        hx.init j.castSucc, hxTilde.init j.castSucc,
        intervalIntegral.integral_sub (intervalIntegrable_v_discreteDensity hv hx ht j)
          (intervalIntegrable_v_discreteDensity hv hxTilde ht j)]
      ring
    have hvel_bd : ∀ k : Fin N,
        |∫ s in (0 : ℝ)..t,
            (v (discreteDensity N x s k) - v (discreteDensity N xTilde s k))| ≤ I k := by
      intro k
      have hint_abs : IntervalIntegrable
          (fun s ↦ |discreteDensity N x s k - discreteDensity N xTilde s k|) volume 0 t :=
        (((continuousOn_discreteDensity_Ici hx k).sub
          (continuousOn_discreteDensity_Ici hxTilde k)).abs.mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
      have hsub_int : IntervalIntegrable
          (fun s ↦ v (discreteDensity N x s k) - v (discreteDensity N xTilde s k)) volume 0 t :=
        (intervalIntegrable_v_discreteDensity hv hx ht k).sub
          (intervalIntegrable_v_discreteDensity hv hxTilde ht k)
      calc
        |∫ s in (0 : ℝ)..t, (v (discreteDensity N x s k) - v (discreteDensity N xTilde s k))|
          ≤ ∫ s in (0 : ℝ)..t,
              |v (discreteDensity N x s k) - v (discreteDensity N xTilde s k)| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ s in (0 : ℝ)..t,
              (L : ℝ) * |discreteDensity N x s k - discreteDensity N xTilde s k| := by
            refine intervalIntegral.integral_mono_on ht hsub_int.abs (hint_abs.const_mul _) ?_
            intro s hs
            have h1 := Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs.1 k)
            have h2 := Ioc_subset_Icc_self (hxTilde.discreteDensity_mem_Ioc hs.1 k)
            simpa [Real.dist_eq] using hv.lipschitzOnWith.dist_le_mul _ h1 _ h2
        _ = I k := intervalIntegral.integral_const_mul _ _
    have hsucc_bd : ∃ err : ℝ,
        x t j.succ - xTilde t j.succ = (x 0 j.succ - xTilde 0 j.succ) + err ∧
          |err| ≤ if h : j.val + 1 < N then I ⟨j.val + 1, h⟩ else 0 := by
      by_cases hj_lt : j.val + 1 < N
      · let j₁ : Fin N := ⟨j.val + 1, hj_lt⟩
        have hsucc_eq : j.succ = j₁.castSucc := Fin.ext rfl
        refine ⟨∫ s in (0 : ℝ)..t,
            (v (discreteDensity N x s j₁) - v (discreteDensity N xTilde s j₁)), ?_, ?_⟩
        · rw [hsucc_eq, hx.castSucc_eq_add_integral hv ht j₁,
            hxTilde.castSucc_eq_add_integral hv ht j₁,
            hx.init j₁.castSucc, hxTilde.init j₁.castSucc,
            intervalIntegral.integral_sub (intervalIntegrable_v_discreteDensity hv hx ht j₁)
              (intervalIntegrable_v_discreteDensity hv hxTilde ht j₁)]
          ring
        · rw [dite_eq_left_of_eq_true (eq_true hj_lt)]
          exact hvel_bd j₁
      · have hj_last : j.succ = Fin.last N := by
          ext
          simp [Fin.last]
          omega
        refine ⟨0, ?_, ?_⟩
        · rw [hj_last, hx.last_eq ht, hxTilde.last_eq ht, hx.init (Fin.last N),
            hxTilde.init (Fin.last N)]
          ring
        · rw [dite_eq_right_of_eq_false (eq_false hj_lt), abs_zero]
    obtain ⟨err, herr_eq, herr_bd⟩ := hsucc_bd
    have hstep_eval : step z = c j := by
      dsimp [step]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ indicator_of_notMem (fun hm ↦ by
        have hle : ∀ {p q : Fin N}, p < q → ((p.val : ℝ) + 1) / N ≤ (q.val : ℝ) / N := fun h ↦
          div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)
        rcases lt_or_gt_of_ne hkj with hk | hk <;> linarith [hle hk, hm.1, hm.2, hj.1, hj.2]) _)
        (fun hm ↦ absurd (Finset.mem_univ j) hm), indicator_of_mem hj]
    change |(1 - α) * (x t j.castSucc - xTilde t j.castSucc) +
        α * (x t j.succ - xTilde t j.succ)| ≤ _
    rw [hcast_eq, herr_eq, hstep_eval]
    have hrew : (1 - α) * ((x 0 j.castSucc - xTilde 0 j.castSucc) +
          ∫ s in (0 : ℝ)..t, (v (discreteDensity N x s j) - v (discreteDensity N xTilde s j))) +
          α * ((x 0 j.succ - xTilde 0 j.succ) + err) =
        ((1 - α) * (x 0 j.castSucc - xTilde 0 j.castSucc) + α * (x 0 j.succ - xTilde 0 j.succ)) +
          ((1 - α) * (∫ s in (0 : ℝ)..t,
              (v (discreteDensity N x s j) - v (discreteDensity N xTilde s j))) + α * err) := by
      ring
    rw [hrew]
    have h1 := abs_add_le
      ((1 - α) * (x 0 j.castSucc - xTilde 0 j.castSucc) + α * (x 0 j.succ - xTilde 0 j.succ))
      ((1 - α) * (∫ s in (0 : ℝ)..t,
        (v (discreteDensity N x s j) - v (discreteDensity N xTilde s j))) + α * err)
    have h2 : |(1 - α) * (∫ s in (0 : ℝ)..t,
          (v (discreteDensity N x s j) - v (discreteDensity N xTilde s j))) + α * err| ≤ c j := by
      calc
        |(1 - α) * (∫ s in (0 : ℝ)..t,
              (v (discreteDensity N x s j) - v (discreteDensity N xTilde s j))) + α * err|
          ≤ |(1 - α) * (∫ s in (0 : ℝ)..t,
                (v (discreteDensity N x s j) - v (discreteDensity N xTilde s j)))| + |α * err| :=
            abs_add_le _ _
        _ = (1 - α) * |∫ s in (0 : ℝ)..t,
              (v (discreteDensity N x s j) - v (discreteDensity N xTilde s j))| + α * |err| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]
        _ ≤ 1 * I j + 1 * (if h : j.val + 1 < N then I ⟨j.val + 1, h⟩ else 0) :=
            add_le_add
              (mul_le_mul (by linarith) (hvel_bd j) (abs_nonneg _) zero_le_one)
              (mul_le_mul hα1 herr_bd (abs_nonneg _) zero_le_one)
        _ = c j := by dsimp [c]; ring
    exact h1.trans (add_le_add_right h2 _)
  have hint_t := integrableOn_abs_pseudoInverse_eulerianMeasure_sub hN hmono_t hmonoT_t
  have hint_0 := integrableOn_abs_pseudoInverse_eulerianMeasure_sub hN hmono_0 hmonoT_0
  have hint_step : IntegrableOn step (Ioo (0 : ℝ) 1) volume := by
    dsimp [step]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    exact ((integrableOn_const measure_Ico_lt_top.ne).integrable_indicator
      measurableSet_Ico).integrableOn
  have hint_mono : ∫ z in Ioo (0 : ℝ) 1, |pseudoInverse (eulerianMeasure N x t) z -
        pseudoInverse (eulerianMeasure N xTilde t) z| ≤
      (∫ z in Ioo (0 : ℝ) 1, |pseudoInverse (eulerianMeasure N x 0) z -
        pseudoInverse (eulerianMeasure N xTilde 0) z|) +
      ∫ z in Ioo (0 : ℝ) 1, step z := by
    rw [← integral_add hint_0 hint_step]
    exact setIntegral_mono_on hint_t (hint_0.add hint_step) measurableSet_Ioo hpt
  have hstep_int : ∫ z in Ioo (0 : ℝ) 1, step z = (1 / (N : ℝ)) * ∑ j : Fin N, c j :=
    setIntegral_grid_stepSum_Ioo hN c
  have hsum_c : ∑ j : Fin N, c j ≤ 2 * ∑ k : Fin N, I k := by
    dsimp [c]
    rw [Finset.sum_add_distrib]
    linarith [sum_shift_le_sum hN hI_nonneg]
  have hI_sum : ∑ k : Fin N, I k = (L : ℝ) *
      ∫ s in (0 : ℝ)..t, ∑ k : Fin N, |discreteDensity N x s k - discreteDensity N xTilde s k| := by
    dsimp [I]
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum]
    intro k _
    exact (((continuousOn_discreteDensity_Ici hx k).sub
      (continuousOn_discreteDensity_Ici hxTilde k)).abs.mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hcontr : ∫ s in (0 : ℝ)..t,
        ∑ k : Fin N, |discreteDensity N x s k - discreteDensity N xTilde s k| ≤
      t * ((N : ℝ) * ∑ j : Fin N,
        |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)|) := by
    have hint_sum_pi : IntervalIntegrable
        (∑ k : Fin N, fun s ↦ |discreteDensity N x s k - discreteDensity N xTilde s k|)
        volume 0 t :=
      IntervalIntegrable.sum Finset.univ fun k _ ↦
        (((continuousOn_discreteDensity_Ici hx k).sub
          (continuousOn_discreteDensity_Ici hxTilde k)).abs.mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hint_sum : IntervalIntegrable
        (fun s ↦ ∑ k : Fin N, |discreteDensity N x s k - discreteDensity N xTilde s k|)
        volume 0 t := by
      have hfn : (fun s ↦ ∑ k : Fin N, |discreteDensity N x s k - discreteDensity N xTilde s k|) =
          ∑ k : Fin N, fun s ↦ |discreteDensity N x s k - discreteDensity N xTilde s k| :=
        funext fun _ ↦ by simp only [Finset.sum_apply]
      rw [hfn]
      exact hint_sum_pi
    have hconst_eq : ∑ k : Fin N, |invDiscreteDensity N x 0 k - invDiscreteDensity N xTilde 0 k| =
        (N : ℝ) * ∑ j : Fin N,
          |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [invDiscreteDensity_eq_mul_sub, invDiscreteDensity_eq_mul_sub, hx.init, hx.init,
        hxTilde.init, hxTilde.init, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    calc
      ∫ s in (0 : ℝ)..t,
          ∑ k : Fin N, |discreteDensity N x s k - discreteDensity N xTilde s k|
        ≤ ∫ _ in (0 : ℝ)..t,
            ∑ k : Fin N, |invDiscreteDensity N x 0 k - invDiscreteDensity N xTilde 0 k| := by
          refine intervalIntegral.integral_mono_on ht hint_sum intervalIntegrable_const ?_
          intro s hs
          exact sum_abs_discreteDensity_sub_le hv hx hxTilde hs.1
      _ = t * ∑ k : Fin N, |invDiscreteDensity N x 0 k - invDiscreteDensity N xTilde 0 k| := by
          simp
      _ = t * ((N : ℝ) * ∑ j : Fin N,
            |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)|) := by
          rw [hconst_eq]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htail : (1 / (N : ℝ)) * ∑ j : Fin N, c j ≤
      2 * (L : ℝ) * t * ∑ j : Fin N,
        |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)| := by
    calc
      (1 / (N : ℝ)) * ∑ j : Fin N, c j
        ≤ (1 / (N : ℝ)) * (2 * ∑ k : Fin N, I k) :=
          mul_le_mul_of_nonneg_left hsum_c (by positivity)
      _ = (2 * (L : ℝ) / N) * ∫ s in (0 : ℝ)..t,
            ∑ k : Fin N, |discreteDensity N x s k - discreteDensity N xTilde s k| := by
          rw [hI_sum]; ring
      _ ≤ (2 * (L : ℝ) / N) * (t * ((N : ℝ) * ∑ j : Fin N,
            |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)|)) :=
          mul_le_mul_of_nonneg_left hcontr (by positivity)
      _ = 2 * (L : ℝ) * t * ∑ j : Fin N,
            |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)| := by
          field_simp [hN_pos.ne']
  linarith [hint_mono, hstep_int, htail]

/-- Boundedness above on $[0, T]$ of the 1-Wasserstein distance between two FtL Eulerian
measures under `IsVelocityV1`. -/
theorem bddAbove_wasserstein1_eulerianMeasure_image {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {N : ℕ} {xBar xTildeBar : Fin (N + 1) → ℝ}
    {x xTilde : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (hxTilde : IsFtLSolution v N xTildeBar xTilde)
    (T : ℝ) :
    BddAbove ((fun t ↦ wasserstein1 (eulerianMeasure N x t) (eulerianMeasure N xTilde t)) ''
      Icc 0 T) := by
  refine ⟨wasserstein1 (eulerianMeasure N x 0) (eulerianMeasure N xTilde 0) +
      2 * (L : ℝ) * T * ∑ j : Fin N,
        |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)|, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hstep := wasserstein1_eulerianMeasure_le_init_add hv hx hxTilde ht.1
  have hsum_nonneg : 0 ≤ ∑ j : Fin N,
      |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht_le : 2 * (L : ℝ) * t * ∑ j : Fin N,
        |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)| ≤
      2 * (L : ℝ) * T * ∑ j : Fin N,
        |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)| := by
    have hcoeff : 0 ≤ 2 * (L : ℝ) := by positivity
    nlinarith [ht.2, mul_nonneg hcoeff hsum_nonneg]
  linarith

/-- Proposition 5.2 (single-$N$ `sSup` form): under `IsVelocityV1`, for any $T > 0$,
$\sup_{t \in [0, T]} W_1(\rho^{E,N}(t), \tilde{\rho}^{E,N}(t)) \le
  W_1(\rho^{E,N}(0), \tilde{\rho}^{E,N}(0)) +
  2 L T \sum_{j=0}^{N-1} |(\bar{x}_{j+1} - \bar{x}_j) - (\bar{\tilde{x}}_{j+1} -
  \bar{\tilde{x}}_j)|$. -/
theorem sSup_wasserstein1_eulerianMeasure_le_init_add {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {N : ℕ} {xBar xTildeBar : Fin (N + 1) → ℝ}
    {x xTilde : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (hxTilde : IsFtLSolution v N xTildeBar xTilde)
    {T : ℝ} (hT : 0 < T) :
    sSup ((fun t ↦ wasserstein1 (eulerianMeasure N x t) (eulerianMeasure N xTilde t)) ''
        Icc 0 T) ≤
      wasserstein1 (eulerianMeasure N x 0) (eulerianMeasure N xTilde 0) +
        2 * (L : ℝ) * T *
          ∑ j : Fin N,
            |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)| := by
  refine csSup_le ((nonempty_Icc.mpr hT.le).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hstep := wasserstein1_eulerianMeasure_le_init_add hv hx hxTilde ht.1
  have hsum_nonneg : 0 ≤ ∑ j : Fin N,
      |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcoeff : 0 ≤ 2 * (L : ℝ) * ∑ j : Fin N,
      |(xBar j.succ - xBar j.castSucc) - (xTildeBar j.succ - xTildeBar j.castSucc)| :=
    mul_nonneg (by positivity) hsum_nonneg
  nlinarith [ht.2, hcoeff]

/-- Proposition 5.2 (family form) and Theorem 1.3 Wasserstein stability inequality: under
`IsVelocityV1`, for any $T > 0$ and any $N > 0$,
$\sup_{t \in [0, T]} W_1(\rho^{E,N}(t), \tilde{\rho}^{E,N}(t)) \le
  W_1(\rho^{E,N}(0), \tilde{\rho}^{E,N}(0)) +
  2 L T \sum_{j=0}^{N-1} |(x_{j+1}^N(0) - x_j^N(0)) - (\tilde{x}_{j+1}^N(0) -
  \tilde{x}_j^N(0))|$. -/
theorem discrete_eulerian_wasserstein_stability {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ}
    (hx : ∀ N : ℕ, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N : ℕ, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N)) :
    ∀ T > 0, ∀ N > 0,
      sSup ((fun t ↦ wasserstein1 (eulerianMeasure N (x N) t) (eulerianMeasure N (xTilde N) t)) ''
          Icc 0 T) ≤
        wasserstein1 (eulerianMeasure N (x N) 0) (eulerianMeasure N (xTilde N) 0) +
          2 * (L : ℝ) * T *
            ∑ j : Fin N,
              |(x N 0 j.succ - x N 0 j.castSucc) -
                (xTilde N 0 j.succ - xTilde N 0 j.castSucc)| :=
  fun _ hT N hN ↦ sSup_wasserstein1_eulerianMeasure_le_init_add hv (hx N hN) (hxTilde N hN) hT

/-- Exact identification of `wasserstein1` between two Eulerian discrete measures at $t \ge 0$
with the $L^1(\mathbb{R})$ difference of their cumulative distribution functions. -/
theorem wasserstein1_eulerianMeasure_eq_integral_abs_cumulDist_sub
    {v : ℝ → ℝ} {N : ℕ} {xBar xTildeBar : Fin (N + 1) → ℝ}
    {x xTilde : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (hxTilde : IsFtLSolution v N xTildeBar xTilde)
    {t : ℝ} (ht : 0 ≤ t) :
    wasserstein1 (eulerianMeasure N x t) (eulerianMeasure N xTilde t) =
      ∫ ξ : ℝ, |cumulDist (eulerianMeasure N x t) ξ - cumulDist (eulerianMeasure N xTilde t) ξ| :=
  wasserstein1_eq_integral_abs_cumulDist_sub
    (isCompactProbMeasure_eulerianMeasure hx.pos x t (hx.strictMono ht))
    (isCompactProbMeasure_eulerianMeasure hxTilde.pos xTilde t (hxTilde.strictMono ht))

/-! ### Total variation, support containment, and $L^1$ bounds for Proposition 5.3 -/

/-- Exact identification between `(eVariationOn (eulerianDensity N x t) univ).toReal` and
`discreteTotalVariation N x t` along an FtL solution for $t \ge 0$. -/
theorem eVariationOn_toReal_eulerianDensity_eq {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    (eVariationOn (eulerianDensity N x t) univ).toReal = discreteTotalVariation N x t := by
  rw [eVariationOn_eulerianDensity_univ hx.pos (hx.strictMono ht),
    discreteTotalVariation_of_pos hx.pos]
  exact ENNReal.toReal_ofReal (by
    rw [← discreteTotalVariation_of_pos hx.pos]
    exact hx.discreteTotalVariation_nonneg ht)

/-- Uniform $L^1(\mathbb{R})$ bound $\|\rho^{E,N}(t) - \tilde{\rho}^{E,N}(t)\|_{L^1(\mathbb{R})}
\le 2$ for strictly increasing configurations with $N > 0$. -/
theorem integral_abs_eulerianDensity_sub_le_two {N : ℕ} (hN : 0 < N)
    {x xTilde : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hmono : StrictMono (x t)) (hmonoT : StrictMono (xTilde t)) :
    ∫ ξ, |eulerianDensity N x t ξ - eulerianDensity N xTilde t ξ| ≤ 2 := by
  have hint₁ := integrable_eulerianDensity N x t
  have hint₂ := integrable_eulerianDensity N xTilde t
  have hle : ∀ ξ, |eulerianDensity N x t ξ - eulerianDensity N xTilde t ξ| ≤
      eulerianDensity N x t ξ + eulerianDensity N xTilde t ξ := fun ξ ↦ by
    have h1 := eulerianDensity_nonneg hN hmono ξ
    have h2 := eulerianDensity_nonneg hN hmonoT ξ
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
  calc
    ∫ ξ, |eulerianDensity N x t ξ - eulerianDensity N xTilde t ξ|
      ≤ ∫ ξ, (eulerianDensity N x t ξ + eulerianDensity N xTilde t ξ) :=
        integral_mono (hint₁.sub hint₂).abs (hint₁.add hint₂) hle
    _ = (∫ ξ, eulerianDensity N x t ξ) + ∫ ξ, eulerianDensity N xTilde t ξ :=
        integral_add hint₁ hint₂
    _ = 2 := by
        rw [integral_eulerianDensity_eq_one hN hmono, integral_eulerianDensity_eq_one hN hmonoT]
        norm_num

private lemma bddAbove_l1_eulerianDensity_sub_image {v : ℝ → ℝ} {N : ℕ}
    {xBar xTildeBar : Fin (N + 1) → ℝ} {x xTilde : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (hxTilde : IsFtLSolution v N xTildeBar xTilde)
    {a T : ℝ} (ha : 0 ≤ a) :
    BddAbove ((fun t ↦ ∫ ξ, |eulerianDensity N x t ξ - eulerianDensity N xTilde t ξ|) ''
      Icc a T) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact integral_abs_eulerianDensity_sub_le_two hx.pos
    (hx.strictMono (ha.trans ht.1)) (hxTilde.strictMono (ha.trans ht.1))

private lemma exists_common_support_radius {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {Kx KxTilde : Set ℝ}
    (hKx : HasUniformBoundedInitialSupport x Kx)
    (hKxTilde : HasUniformBoundedInitialSupport xTilde KxTilde)
    (hx : ∀ N : ℕ, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N : ℕ, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N)) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ T : ℝ, ∀ N : ℕ, 0 < N → ∀ t ∈ Icc (0 : ℝ) T,
      (∀ ξ ∉ Icc (-R₀) (R₀ + T * vmax v), eulerianDensity N (x N) t ξ = 0) ∧
        (∀ ξ ∉ Icc (-R₀) (R₀ + T * vmax v), eulerianDensity N (xTilde N) t ξ = 0) := by
  obtain ⟨Rx, hRx⟩ := ((hasUniformBoundedInitialSupport_iff x Kx).mp hKx).1.subset_closedBall 0
  obtain ⟨RxT, hRxT⟩ :=
    ((hasUniformBoundedInitialSupport_iff xTilde KxTilde).mp hKxTilde).1.subset_closedBall 0
  let R₀ : ℝ := max (max Rx RxT) 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right _ 0
  have hRx_le : Rx ≤ R₀ := (le_max_left Rx RxT).trans (le_max_left _ 0)
  have hRxT_le : RxT ≤ R₀ := (le_max_right Rx RxT).trans (le_max_left _ 0)
  refine ⟨R₀, hR₀_nonneg, fun T N hN t ht ↦ ?_⟩
  have h_one : ∀ {u : (M : ℕ) → ℝ → Fin (M + 1) → ℝ} {K : Set ℝ} {RK : ℝ},
      RK ≤ R₀ → (∀ y ∈ K, y ∈ Metric.closedBall (0 : ℝ) RK) →
      HasUniformBoundedInitialSupport u K →
      IsFtLSolution v N (u N 0) (u N) →
      ∀ ξ ∉ Icc (-R₀) (R₀ + T * vmax v), eulerianDensity N (u N) t ξ = 0 := by
    intro u K RK hRK_le hball hK hu ξ hξ
    have hmem0 := IsFtLSolution.mem_supportSetKT hv hu hK ht 0
    have hmemN := IsFtLSolution.mem_supportSetKT hv hu hK ht (Fin.last N)
    rw [mem_supportSetKT_iff] at hmem0 hmemN
    obtain ⟨a₀, ha₀, z₀, hz₀, h0_eq⟩ := hmem0
    obtain ⟨aN, haN, zN, hzN, hN_eq⟩ := hmemN
    have ha₀_ball := hball a₀ ha₀
    have haN_ball := hball aN haN
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at ha₀_ball haN_ball
    have hleft : -R₀ ≤ u N t 0 := by linarith [ha₀_ball.1, hz₀.1, hRK_le]
    have hright : u N t (Fin.last N) ≤ R₀ + T * vmax v := by
      linarith [haN_ball.2, hzN.2, hRK_le]
    refine eulerianDensity_of_notMem_Ico (hu.strictMono ht.1) fun hmem ↦ hξ ?_
    exact ⟨hleft.trans hmem.1, hmem.2.le.trans hright⟩
  exact ⟨h_one hRx_le hRx hKx (hx N hN), h_one hRxT_le hRxT hKxTilde (hxTilde N hN)⟩

private lemma l1_sq_eulerianDensity_sub_le_of_tv {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {x xTilde : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N (x 0) (x)) (hxTilde : IsFtLSolution v N (xTilde 0) (xTilde))
    {R₀ T t : ℝ} (hT : 0 < T) (hR₀ : 0 ≤ R₀) (ht : t ∈ Icc (0 : ℝ) T)
    (hsupp₁ : ∀ ξ ∉ Icc (-R₀) (R₀ + T * vmax v), eulerianDensity N x t ξ = 0)
    (hsupp₂ : ∀ ξ ∉ Icc (-R₀) (R₀ + T * vmax v), eulerianDensity N xTilde t ξ = 0)
    {C : ℝ} (hTV₁ : discreteTotalVariation N x t ≤ C)
    (hTV₂ : discreteTotalVariation N xTilde t ≤ C) :
    (∫ ξ, |eulerianDensity N x t ξ - eulerianDensity N xTilde t ξ|) ^ 2 ≤
      2 * ((2 * R₀ + T * vmax v) * C) *
        Real.sqrt (sSup ((fun τ ↦ wasserstein1 (eulerianMeasure N x τ)
          (eulerianMeasure N xTilde τ)) '' Icc 0 T)) := by
  have hN := hx.pos
  have hmono₁ := hx.strictMono ht.1
  have hmono₂ := hxTilde.strictMono ht.1
  have hab : -R₀ ≤ R₀ + T * vmax v := by nlinarith [hT, hv.vmax_pos]
  have hinterp := l1_sub_sq_le_diam_mul_sqrt_wasserstein1_mul_tv hab
    (eulerianDensity_mem_Icc hN ((isInitialVehicleConfig_iff N _).mpr (hx.gap_ge ht.1)))
    (eulerianDensity_mem_Icc hN ((isInitialVehicleConfig_iff N _).mpr (hxTilde.gap_ge ht.1)))
    hsupp₁ hsupp₂
    (integrable_eulerianDensity N x t) (integrable_eulerianDensity N xTilde t)
    (integral_eulerianDensity_eq_one hN hmono₁) (integral_eulerianDensity_eq_one hN hmono₂)
    (boundedVariationOn_eulerianDensity hN hmono₁)
    (boundedVariationOn_eulerianDensity hN hmono₂)
  have hdiam : R₀ + T * vmax v - (-R₀) = 2 * R₀ + T * vmax v := by ring
  have htv_sum : (eVariationOn (eulerianDensity N x t) univ).toReal +
      (eVariationOn (eulerianDensity N xTilde t) univ).toReal ≤ 2 * C := by
    rw [eVariationOn_toReal_eulerianDensity_eq hx ht.1,
      eVariationOn_toReal_eulerianDensity_eq hxTilde ht.1]
    linarith
  have hw_le : wasserstein1 (eulerianMeasure N x t) (eulerianMeasure N xTilde t) ≤
      sSup ((fun τ ↦ wasserstein1 (eulerianMeasure N x τ)
        (eulerianMeasure N xTilde τ)) '' Icc 0 T) :=
    le_csSup (bddAbove_wasserstein1_eulerianMeasure_image hv hx hxTilde T) ⟨t, ht, rfl⟩
  have hsqrt_le : Real.sqrt (wasserstein1 (eulerianMeasure N x t) (eulerianMeasure N xTilde t)) ≤
      Real.sqrt (sSup ((fun τ ↦ wasserstein1 (eulerianMeasure N x τ)
        (eulerianMeasure N xTilde τ)) '' Icc 0 T)) :=
    Real.sqrt_le_sqrt hw_le
  have hdiam_nonneg : 0 ≤ 2 * R₀ + T * vmax v := by positivity [hv.vmax_pos]
  have htv_nonneg : 0 ≤ (eVariationOn (eulerianDensity N x t) univ).toReal +
      (eVariationOn (eulerianDensity N xTilde t) univ).toReal :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hden₁ : densityMeasure (eulerianDensity N x t) = eulerianMeasure N x t := by
    rw [densityMeasure_def, eulerianMeasure_def]
  have hden₂ : densityMeasure (eulerianDensity N xTilde t) = eulerianMeasure N xTilde t := by
    rw [densityMeasure_def, eulerianMeasure_def]
  rw [hdiam, hden₁, hden₂] at hinterp
  calc
    (∫ ξ, |eulerianDensity N x t ξ - eulerianDensity N xTilde t ξ|) ^ 2
      ≤ (2 * R₀ + T * vmax v) *
          Real.sqrt (wasserstein1 (eulerianMeasure N x t) (eulerianMeasure N xTilde t)) *
          ((eVariationOn (eulerianDensity N x t) univ).toReal +
            (eVariationOn (eulerianDensity N xTilde t) univ).toReal) := hinterp
    _ ≤ (2 * R₀ + T * vmax v) *
          Real.sqrt (sSup ((fun τ ↦ wasserstein1 (eulerianMeasure N x τ)
            (eulerianMeasure N xTilde τ)) '' Icc 0 T)) * (2 * C) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hdiam_nonneg) htv_sum htv_nonneg
          (mul_nonneg hdiam_nonneg (Real.sqrt_nonneg _))
    _ = 2 * ((2 * R₀ + T * vmax v) * C) *
          Real.sqrt (sSup ((fun τ ↦ wasserstein1 (eulerianMeasure N x τ)
            (eulerianMeasure N xTilde τ)) '' Icc 0 T)) := by ring

/-! ### Proposition 5.3: $L^1$ control via time-uniform $W_1$ distance -/

/-- Proposition 5.3(i): under `IsVelocityV1`, uniformly bounded
initial support, and a uniform bound $C > 0$ on the initial discrete total variations, for every
$T > 0$ there exists $C_T > 0$ such that for all $N > 0$ and $t \in [0, T]$,
$\|\rho^{E,N}(t) - \tilde{\rho}^{E,N}(t)\|_{L^1(\mathbb{R})}^2 \le
  2 C_T \sqrt{\sup_{\tau \in [0, T]} W_1(\rho^{E,N}(\tau), \tilde{\rho}^{E,N}(\tau))}$. -/
theorem l1_eulerianDensity_sub_sq_le_of_init_tv_bdd {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {Kx KxTilde : Set ℝ}
    (hKx : HasUniformBoundedInitialSupport x Kx)
    (hKxTilde : HasUniformBoundedInitialSupport xTilde KxTilde)
    (hx : ∀ N : ℕ, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N : ℕ, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N))
    {T : ℝ} (hT : 0 < T)
    (hTV : ∃ C > 0, ∀ N : ℕ, 0 < N →
      discreteTotalVariation N (x N) 0 < C ∧ discreteTotalVariation N (xTilde N) 0 < C) :
    ∃ C_T > 0, ∀ N : ℕ, 0 < N → ∀ t ∈ Icc (0 : ℝ) T,
      (∫ ξ, |eulerianDensity N (x N) t ξ - eulerianDensity N (xTilde N) t ξ|) ^ 2 ≤
        2 * C_T * Real.sqrt (sSup ((fun τ ↦ wasserstein1 (eulerianMeasure N (x N) τ)
          (eulerianMeasure N (xTilde N) τ)) '' Icc 0 T)) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := hTV
  obtain ⟨R₀, hR₀_nonneg, hR₀_supp⟩ :=
    exists_common_support_radius hv1 hKx hKxTilde hx hxTilde
  refine ⟨(2 * R₀ + T * vmax v) * C, mul_pos (by positivity [hv1.vmax_pos]) hC_pos,
    fun N hN t ht ↦ ?_⟩
  obtain ⟨hsupp₁, hsupp₂⟩ := hR₀_supp T N hN t ht
  have hxN := hx N hN
  have hxTN := hxTilde N hN
  obtain ⟨hTV₁0, hTV₂0⟩ := hC_bd N hN
  exact l1_sq_eulerianDensity_sub_le_of_tv hv1 hxN hxTN hT hR₀_nonneg ht hsupp₁ hsupp₂
    ((discreteTotalVariation_le_init hv1 hxN ht.1).trans hTV₁0.le)
    ((discreteTotalVariation_le_init hv1 hxTN ht.1).trans hTV₂0.le)

/-- Proposition 5.3(ii): under `IsVelocityV1`, `IsVelocityV2`,
and uniformly bounded initial support, for every $T > 0$ and $\delta > 0$ there exist
$C_\delta, C_{\delta, T} > 0$ such that for all $N > 0$:
(a) $\mathrm{TV}(\rho^{E,N}(t); \mathbb{R}) < C_\delta$ and
    $\mathrm{TV}(\tilde{\rho}^{E,N}(t); \mathbb{R}) < C_\delta$ for all $t \ge \delta$, and
(b) $\|\rho^{E,N}(t) - \tilde{\rho}^{E,N}(t)\|_{L^1(\mathbb{R})}^2 \le
    2 C_{\delta, T} \sqrt{\sup_{\tau \in [0, T]} W_1(\rho^{E,N}(\tau),
    \tilde{\rho}^{E,N}(\tau))}$ for all $t \in [\delta, T]$. -/
theorem l1_eulerianDensity_sub_sq_le_of_isVelocityV2 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v)
    {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {Kx KxTilde : Set ℝ}
    (hKx : HasUniformBoundedInitialSupport x Kx)
    (hKxTilde : HasUniformBoundedInitialSupport xTilde KxTilde)
    (hx : ∀ N : ℕ, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N : ℕ, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N))
    {T : ℝ} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_δ > 0, ∃ C_δT > 0,
      (∀ N : ℕ, 0 < N → ∀ t ≥ δ,
        (eVariationOn (eulerianDensity N (x N) t) univ).toReal < C_δ ∧
          (eVariationOn (eulerianDensity N (xTilde N) t) univ).toReal < C_δ) ∧
      (∀ N : ℕ, 0 < N → ∀ t ∈ Icc δ T,
        (∫ ξ, |eulerianDensity N (x N) t ξ - eulerianDensity N (xTilde N) t ξ|) ^ 2 ≤
          2 * C_δT * Real.sqrt (sSup ((fun τ ↦ wasserstein1 (eulerianMeasure N (x N) τ)
            (eulerianMeasure N (xTilde N) τ)) '' Icc 0 T))) := by
  obtain ⟨Cx, hCx_pos, hCx_bd⟩ :=
    exists_discreteTotalVariation_le_of_isVelocityV2 hv1 hv2 hKx hx hδ
  obtain ⟨CxT, hCxT_pos, hCxT_bd⟩ :=
    exists_discreteTotalVariation_le_of_isVelocityV2 hv1 hv2 hKxTilde hxTilde hδ
  obtain ⟨R₀, hR₀_nonneg, hR₀_supp⟩ :=
    exists_common_support_radius hv1 hKx hKxTilde hx hxTilde
  let C_δ : ℝ := max Cx CxT + 1
  have hC_δ_pos : 0 < C_δ := by positivity
  let C_δT : ℝ := (2 * R₀ + T * vmax v) * C_δ
  have hC_δT_pos : 0 < C_δT := mul_pos (by positivity [hv1.vmax_pos]) hC_δ_pos
  refine ⟨C_δ, hC_δ_pos, C_δT, hC_δT_pos, ?_, ?_⟩
  · intro N hN t ht
    have ht_nonneg : 0 ≤ t := hδ.le.trans ht
    rw [eVariationOn_toReal_eulerianDensity_eq (hx N hN) ht_nonneg,
      eVariationOn_toReal_eulerianDensity_eq (hxTilde N hN) ht_nonneg]
    exact ⟨(hCx_bd N hN t ht).trans_lt (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)),
      (hCxT_bd N hN t ht).trans_lt (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))⟩
  · intro N hN t ht
    have ht_0T : t ∈ Icc (0 : ℝ) T := ⟨hδ.le.trans ht.1, ht.2⟩
    obtain ⟨hsupp₁, hsupp₂⟩ := hR₀_supp T N hN t ht_0T
    have hTV₁ : discreteTotalVariation N (x N) t ≤ C_δ :=
      (hCx_bd N hN t ht.1).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    have hTV₂ : discreteTotalVariation N (xTilde N) t ≤ C_δ :=
      (hCxT_bd N hN t ht.1).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    exact l1_sq_eulerianDensity_sub_le_of_tv hv1 (hx N hN) (hxTilde N hN) hT hR₀_nonneg ht_0T
      hsupp₁ hsupp₂ hTV₁ hTV₂

/-! ### Theorem 1.3: Discrete Eulerian Stability Theorem -/

private lemma tendsto_sSup_wasserstein1_eulerianMeasure {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ}
    (hx : ∀ N : ℕ, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N : ℕ, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N))
    (hlast : ∀ N : ℕ, 0 < N → x N 0 (Fin.last N) = xTilde N 0 (Fin.last N))
    (hgap : Tendsto (fun N ↦ ∑ j : Fin N,
      |(x N 0 j.succ - x N 0 j.castSucc) - (xTilde N 0 j.succ - xTilde N 0 j.castSucc)|)
      atTop (𝓝 0))
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N ↦ sSup ((fun t ↦ wasserstein1 (eulerianMeasure N (x N) t)
      (eulerianMeasure N (xTilde N) t)) '' Icc 0 T)) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun N ↦ ∑ j : Fin N,
    |(x N 0 j.succ - x N 0 j.castSucc) - (xTilde N 0 j.succ - xTilde N 0 j.castSucc)|
  have hrhs : Tendsto (fun N ↦ (2 + 2 * (L : ℝ) * T) * S N) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hgap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    exact (wasserstein1_nonneg _ _).trans
      (le_csSup (bddAbove_wasserstein1_eulerianMeasure_image hv1 (hx N hN) (hxTilde N hN) T)
        ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hw0 := wasserstein1_eulerianMeasure_le_two_mul_sum_gap_diff hN
      (hx N hN).initialConfig (hxTilde N hN).initialConfig (hlast N hN)
    have hwT := discrete_eulerian_wasserstein_stability hv1 hx hxTilde T hT N hN
    linarith

/-- Theorem 1.3(i): under `IsVelocityV1`, uniformly bounded initial
support, common initial leader position, vanishing initial $\ell^1$ gap difference, and a uniform
initial discrete total variation bound, for every $T > 0$,
$\lim_{N \to +\infty} \sup_{t \in [0, T]} \|\rho^{E,N}(t) -
  \tilde{\rho}^{E,N}(t)\|_{L^1(\mathbb{R})} = 0$. -/
theorem discrete_eulerian_stability_of_init_tv_bdd {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {Kx KxTilde : Set ℝ}
    (hKx : HasUniformBoundedInitialSupport x Kx)
    (hKxTilde : HasUniformBoundedInitialSupport xTilde KxTilde)
    (hx : ∀ N : ℕ, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N : ℕ, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N))
    (hlast : ∀ N : ℕ, 0 < N → x N 0 (Fin.last N) = xTilde N 0 (Fin.last N))
    (hgap : Tendsto (fun N ↦ ∑ j : Fin N,
      |(x N 0 j.succ - x N 0 j.castSucc) - (xTilde N 0 j.succ - xTilde N 0 j.castSucc)|)
      atTop (𝓝 0))
    (hTV : ∃ C > 0, ∀ N : ℕ, 0 < N →
      discreteTotalVariation N (x N) 0 < C ∧ discreteTotalVariation N (xTilde N) 0 < C) :
    ∀ T > 0, Tendsto (fun N ↦ sSup ((fun t ↦
      ∫ ξ, |eulerianDensity N (x N) t ξ - eulerianDensity N (xTilde N) t ξ|) '' Icc 0 T))
      atTop (𝓝 0) := by
  intro T hT
  obtain ⟨C_T, _, hC_T⟩ :=
    l1_eulerianDensity_sub_sq_le_of_init_tv_bdd hv1 hKx hKxTilde hx hxTilde hT hTV
  let W : ℕ → ℝ := fun N ↦ sSup ((fun τ ↦
    wasserstein1 (eulerianMeasure N (x N) τ) (eulerianMeasure N (xTilde N) τ)) '' Icc 0 T)
  have hW_lim : Tendsto W atTop (𝓝 0) :=
    tendsto_sSup_wasserstein1_eulerianMeasure hv1 hx hxTilde hlast hgap hT
  have hrhs : Tendsto (fun N ↦ Real.sqrt (2 * C_T * Real.sqrt (W N))) atTop (𝓝 0) := by
    have h0 : Real.sqrt (2 * C_T * Real.sqrt 0) = 0 := by simp
    rw [← h0]
    exact (Real.continuous_sqrt.comp (continuous_const.mul Real.continuous_sqrt)).tendsto 0
      |>.comp hW_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    exact le_csSup (bddAbove_l1_eulerianDensity_sub_image (hx N hN) (hxTilde N hN) le_rfl)
      ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩ |>.trans' (integral_nonneg fun _ ↦ abs_nonneg _)
  · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    refine csSup_le ((nonempty_Icc.mpr hT.le).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact Real.le_sqrt_of_sq_le (hC_T N hN t ht)

/-- Pre-diagonal fixed-$\delta$ uniform $L^1$ convergence under
`IsVelocityV1` and `IsVelocityV2`: for all $T > 0$ and $\delta > 0$,
$\lim_{N \to +\infty} \sup_{t \in [\delta, T]} \|\rho^{E,N}(t) -
  \tilde{\rho}^{E,N}(t)\|_{L^1(\mathbb{R})} = 0$. -/
theorem discrete_eulerian_stability_delta_of_isVelocityV2 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v)
    {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {Kx KxTilde : Set ℝ}
    (hKx : HasUniformBoundedInitialSupport x Kx)
    (hKxTilde : HasUniformBoundedInitialSupport xTilde KxTilde)
    (hx : ∀ N : ℕ, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N : ℕ, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N))
    (hlast : ∀ N : ℕ, 0 < N → x N 0 (Fin.last N) = xTilde N 0 (Fin.last N))
    (hgap : Tendsto (fun N ↦ ∑ j : Fin N,
      |(x N 0 j.succ - x N 0 j.castSucc) - (xTilde N 0 j.succ - xTilde N 0 j.castSucc)|)
      atTop (𝓝 0)) :
    ∀ T > 0, ∀ δ > 0, Tendsto (fun N ↦ sSup ((fun t ↦
      ∫ ξ, |eulerianDensity N (x N) t ξ - eulerianDensity N (xTilde N) t ξ|) '' Icc δ T))
      atTop (𝓝 0) := by
  intro T hT δ hδ
  by_cases hδT : δ ≤ T
  · obtain ⟨_, _, C_δT, _, _, hC_δT⟩ :=
      l1_eulerianDensity_sub_sq_le_of_isVelocityV2 hv1 hv2 hKx hKxTilde hx hxTilde hT hδ
    let W : ℕ → ℝ := fun N ↦ sSup ((fun τ ↦
      wasserstein1 (eulerianMeasure N (x N) τ) (eulerianMeasure N (xTilde N) τ)) '' Icc 0 T)
    have hW_lim : Tendsto W atTop (𝓝 0) :=
      tendsto_sSup_wasserstein1_eulerianMeasure hv1 hx hxTilde hlast hgap hT
    have hrhs : Tendsto (fun N ↦ Real.sqrt (2 * C_δT * Real.sqrt (W N))) atTop (𝓝 0) := by
      have h0 : Real.sqrt (2 * C_δT * Real.sqrt 0) = 0 := by simp
      rw [← h0]
      exact (Real.continuous_sqrt.comp (continuous_const.mul Real.continuous_sqrt)).tendsto 0
        |>.comp hW_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs ?_ ?_
    · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
      exact le_csSup (bddAbove_l1_eulerianDensity_sub_image (hx N hN) (hxTilde N hN) hδ.le)
        ⟨δ, ⟨le_rfl, hδT⟩, rfl⟩ |>.trans' (integral_nonneg fun _ ↦ abs_nonneg _)
    · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
      refine csSup_le ((nonempty_Icc.mpr hδT).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact Real.le_sqrt_of_sq_le (hC_δT N hN t ht)
  · have hemp : (Icc δ T : Set ℝ) = ∅ := Icc_eq_empty hδT
    simp [hemp]

/-- Theorem 1.3(ii): under `IsVelocityV1`, `IsVelocityV2`, uniformly
bounded initial support, common initial leader position, and vanishing initial $\ell^1$ gap
difference, for every $T > 0$ there exist strictly increasing indices $(N_k)$ with $N_k > 0$
such that
$\lim_{k \to +\infty} \sup_{t \in [1/(k+1), T]} \|\rho^{E,N_k}(t) -
  \tilde{\rho}^{E,N_k}(t)\|_{L^1(\mathbb{R})} = 0$. -/
theorem discrete_eulerian_stability_subseq_of_isVelocityV2 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v)
    {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {Kx KxTilde : Set ℝ}
    (hKx : HasUniformBoundedInitialSupport x Kx)
    (hKxTilde : HasUniformBoundedInitialSupport xTilde KxTilde)
    (hx : ∀ N : ℕ, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N : ℕ, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N))
    (hlast : ∀ N : ℕ, 0 < N → x N 0 (Fin.last N) = xTilde N 0 (Fin.last N))
    (hgap : Tendsto (fun N ↦ ∑ j : Fin N,
      |(x N 0 j.succ - x N 0 j.castSucc) - (xTilde N 0 j.succ - xTilde N 0 j.castSucc)|)
      atTop (𝓝 0)) :
    ∀ T > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k : ℕ, 0 < φ k) ∧
      Tendsto (fun k ↦ sSup ((fun t ↦
        ∫ ξ, |eulerianDensity (φ k) (x (φ k)) t ξ - eulerianDensity (φ k) (xTilde (φ k)) t ξ|) ''
          Icc (1 / ((k + 1 : ℕ) : ℝ)) T)) atTop (𝓝 0) := by
  intro T hT
  have hdelta :=
    discrete_eulerian_stability_delta_of_isVelocityV2
      hv1 hv2 hKx hKxTilde hx hxTilde hlast hgap T hT
  let f : ℕ → ℝ → ℝ := fun N δ ↦ sSup ((fun t ↦
    ∫ ξ, |eulerianDensity N (x N) t ξ - eulerianDensity N (xTilde N) t ξ|) '' Icc δ T)
  have hf_nonneg : ∀ N : ℕ, 0 < N → ∀ δ > 0, 0 ≤ f N δ := by
    intro N hN δ hδ
    by_cases hδT : δ ≤ T
    · exact (integral_nonneg fun _ ↦ abs_nonneg _).trans
        (le_csSup (bddAbove_l1_eulerianDensity_sub_image (hx N hN) (hxTilde N hN) hδ.le)
          ⟨δ, ⟨le_rfl, hδT⟩, rfl⟩)
    · simp [f, Icc_eq_empty hδT]
  have hstep : ∀ k M : ℕ, ∃ N : ℕ,
      M < N ∧ f N (1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k M
    have hε : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    have hev := (Metric.tendsto_atTop.mp (hdelta (1 / ((k + 1 : ℕ) : ℝ)) hε))
      (1 / ((k + 1 : ℕ) : ℝ)) hε
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨max N₀ (M + 1), by omega, ?_⟩
    have hbd := hN₀ (max N₀ (M + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hbd
    exact (le_abs_self _).trans hbd.le
  choose next hnext_gt hnext_bd using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0 0) fun k prev ↦ next (k + 1) prev
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (φ k)
  have hφ_pos : ∀ k : ℕ, 0 < φ k := fun k ↦ by
    cases k with
    | zero => exact hnext_gt 0 0
    | succ k => exact (Nat.zero_le (φ k)).trans_lt (hnext_gt (k + 1) (φ k))
  have hφ_bd : ∀ k : ℕ, f (φ k) (1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    cases k with
    | zero => exact hnext_bd 0 0
    | succ k => exact hnext_bd (k + 1) (φ k)
  have hlim_rhs : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) atTop (𝓝 0))
  refine ⟨φ, hφ_strict, hφ_pos, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim_rhs (fun k ↦ hf_nonneg (φ k) (hφ_pos k) _ (by positivity)) hφ_bd⟩

/-- Theorem 1.3 (Discrete Eulerian Stability Theorem):
under `IsVelocityV1`, for two families of FtL solutions with uniformly bounded initial support:
1. For every $T > 0$ and $N > 0$,
   $\sup_{t \in [0, T]} W_1(\rho^{E,N}(t), \tilde{\rho}^{E,N}(t)) \le
   W_1(\rho^{E,N}(0), \tilde{\rho}^{E,N}(0)) + 2 L T \sum_{j=0}^{N-1}
   |(x_{j+1}^N(0) - x_j^N(0)) - (\tilde{x}_{j+1}^N(0) - \tilde{x}_j^N(0))|$.
2. If moreover $x_N^N(0) = \tilde{x}_N^N(0)$ for all $N > 0$ and the initial $\ell^1$ gap difference
   tends to $0$ as $N \to +\infty$, then:
   * (i) under a uniform initial discrete TV bound,
     $\sup_{t \in [0, T]} \|\rho^{E,N}(t) - \tilde{\rho}^{E,N}(t)\|_{L^1(\mathbb{R})} \to 0$
     for all $T > 0$;
   * (ii) under `IsVelocityV2`, for every $T > 0$ there exists a strictly
     increasing sequence $(N_k)$ with $N_k > 0$ such that
     $\sup_{t \in [1/(k+1), T]} \|\rho^{E,N_k}(t) -
     \tilde{\rho}^{E,N_k}(t)\|_{L^1(\mathbb{R})} \to 0$. -/
theorem discrete_eulerian_stability {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {Kx KxTilde : Set ℝ}
    (hKx : HasUniformBoundedInitialSupport x Kx)
    (hKxTilde : HasUniformBoundedInitialSupport xTilde KxTilde)
    (hx : ∀ N : ℕ, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N : ℕ, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N)) :
    (∀ T > 0, ∀ N > 0,
      sSup ((fun t ↦ wasserstein1 (eulerianMeasure N (x N) t) (eulerianMeasure N (xTilde N) t)) ''
          Icc 0 T) ≤
        wasserstein1 (eulerianMeasure N (x N) 0) (eulerianMeasure N (xTilde N) 0) +
          2 * (L : ℝ) * T *
            ∑ j : Fin N,
              |(x N 0 j.succ - x N 0 j.castSucc) -
                (xTilde N 0 j.succ - xTilde N 0 j.castSucc)|) ∧
    ((∀ N : ℕ, 0 < N → x N 0 (Fin.last N) = xTilde N 0 (Fin.last N)) →
      Tendsto (fun N ↦ ∑ j : Fin N,
        |(x N 0 j.succ - x N 0 j.castSucc) - (xTilde N 0 j.succ - xTilde N 0 j.castSucc)|)
        atTop (𝓝 0) →
      ((∃ C > 0, ∀ N : ℕ, 0 < N →
          discreteTotalVariation N (x N) 0 < C ∧ discreteTotalVariation N (xTilde N) 0 < C) →
        ∀ T > 0, Tendsto (fun N ↦ sSup ((fun t ↦
          ∫ ξ, |eulerianDensity N (x N) t ξ - eulerianDensity N (xTilde N) t ξ|) '' Icc 0 T))
          atTop (𝓝 0)) ∧
      (IsVelocityV2 v → ∀ T > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k : ℕ, 0 < φ k) ∧
        Tendsto (fun k ↦ sSup ((fun t ↦
          ∫ ξ, |eulerianDensity (φ k) (x (φ k)) t ξ -
            eulerianDensity (φ k) (xTilde (φ k)) t ξ|) ''
          Icc (1 / ((k + 1 : ℕ) : ℝ)) T)) atTop (𝓝 0))) := by
  refine ⟨discrete_eulerian_wasserstein_stability hv1 hx hxTilde, fun hlast hgap ↦ ⟨?_, ?_⟩⟩
  · exact fun hTV ↦
      discrete_eulerian_stability_of_init_tv_bdd hv1 hKx hKxTilde hx hxTilde hlast hgap hTV
  · exact fun hv2 ↦
      discrete_eulerian_stability_subseq_of_isVelocityV2 hv1 hv2 hKx hKxTilde hx hxTilde hlast hgap

end Papers.arxiv_2403_11526
