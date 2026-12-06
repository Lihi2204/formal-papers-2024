module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457v1, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.LocalWellPosedness
public import Papers.arxiv_2412_12457.HsCauchyEstimates

/-!
# Strong Continuity, Continuous Dependence, and Local Well-Posedness

This module completes Section 3 (`HsContData`, `L1484–1585`), Section 4 (`L1730–1806`), and the
main local well-posedness theorem (`L135–139`) of Aitzhan–Ambrose (`arXiv:2412.12457v1`):

1. `H^s_{qp}` stability with identical data cutoff `QPSobolev.dataReg δ`
   (`norm_sub_regBOSolution_same_dataReg_le`,
   `exists_delta_eta_regBOSolution_same_dataReg_isCompact`).
2. General Hilbert-space continuity bridge
   `continuousOn_of_weaklyContinuousOn_of_continuousOn_norm`, limiting Riccati bound
   `norm_fracDerivL2_boSol_le_riccati`, and unconditional strong continuity
   `continuousOn_of_isBOSolution`, norm continuity `continuousOn_norm_of_isBOSolution`, and
   `IsBOSolution.integral_eq` on arbitrary `[0, T]`.
3. Compact-set uniform approximation `tendsto_uniform_boSol_sub_reg_isCompact`, continuous
   dependence on initial data `seq_tendsto_uniform_boSol` and `continuous_dependence_boSol`, and
   the main local well-posedness theorems `local_wellposedness_benjaminOno` and
   `local_wellposedness_benjaminOno_with_pde`.

## Source correspondence

Formalizes Proposition `[Continuous dependence in H^s_{qp} for regularized equation]`
(`HsContData`, `L1484–1585`), strong/norm continuity (`L1730–1771`), Remark
`ContinuityInInitialDataForRegEquation` (`L1773–1779`), Proposition
`[Continuity in initial data]` (`L1781–1806`), and Theorem 2 (`L135–139`) of Aitzhan–Ambrose,
`arXiv:2412.12457v1` (2024-12-16).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Distributions InnerProductSpace Real SchwartzMap Topology

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Section 3 (`HsContData`): Regularized Data Stability -/

section RegularizedDataStability

private lemma toL2_dataReg_comm {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (δ : ℝ) (w : QPSobolev N s) :
    QPSobolev.toL2 hs (QPSobolev.dataReg δ w) = QPSobolev.dataReg δ (QPSobolev.toL2 hs w) := by
  ext k
  simp only [QPSobolev.toL2_coeff, QPSobolev.dataReg_coeff]

private lemma continuous_hsCauchyConst (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B T : ℝ) :
    Continuous (fun R₀ ↦ hsCauchyConst N s α B T R₀) := by
  have heq : (fun R₀ ↦ hsCauchyConst N s α B T R₀) = fun R₀ ↦
      let M₁ := refinedBoundConst N s 1 α B T * R₀
      let M₂ := refinedBoundConst N s 2 α B T * R₀
      let M₃ := refinedBoundConst N s 3 α B T * R₀
      let C_err := hsCauchyCommRate N s α B * l2CauchyConst N s α B T +
        sobolevConst N (s - 1) * freqNorm α * M₁ * lowerInterpConst N s α B T +
        hsCauchyErrPrefactor N s α B M₁ M₂ M₃
      2 ^ (s / 2) * (l2CauchyConst N s α B T + (1 + C_err * T) * rexp (hsCauchyRate N s α B * T)) :=
    funext fun R₀ ↦ by simp only [hsCauchyConst_def, hsCauchyErrPrefactor_def]
  rw [heq]
  simp only [hsCauchyErrPrefactor_def]
  fun_prop

/-- Stability estimate for two regularized Benjamin–Ono solutions with truncated data
`QPSobolev.dataReg δ u₀` and `QPSobolev.dataReg δ v₀` (`HsContData`, `L1484–1585`). -/
theorem norm_sub_regBOSolution_same_dataReg_le {N : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) {n m δ T B ε : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hδ : 1 ≤ δ)
    (hε_low : 2 / 3 * ((s - 2) / s) < ε) (hε_high : ε < (s - 2) / s)
    (hscale : δ ≤ n ^ ((s - 2) / s - ε)) (u₀ v₀ : QPSobolev N s)
    {u v : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (by linarith : (N : ℝ) / 2 < s) α n (QPSobolev.dataReg δ u₀) T u)
    (hv : IsRegBOSolution (by linarith : (N : ℝ) / 2 < s) α m (QPSobolev.dataReg δ v₀) T v)
    (hbdd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖u t - v t‖ ≤ hsCauchyConst N s α B T ‖u₀‖ *
      (n ^ (-min ε (3 * ε - 2 * ((s - 2) / s))) +
        δ * ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (u₀ - v₀)‖ ^ (1 / s) +
        ‖u₀ - v₀‖) := by
  have hs_nn := QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs_pos : 0 < s := by linarith
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbdd 0 ⟨le_rfl, hT⟩).1
  have hbase := norm_sub_regBOSolution_dataReg_left_le hN hs α hn hnm hδ hε_low hε_high hscale
    u₀ (QPSobolev.dataReg δ v₀) hu hv hbdd t ht
  have hdiff : QPSobolev.dataReg δ u₀ - QPSobolev.dataReg δ v₀ = QPSobolev.dataReg δ (u₀ - v₀) :=
    (map_sub (QPSobolev.dataReg δ) u₀ v₀).symm
  have hnorm_diff : ‖QPSobolev.dataReg δ u₀ - QPSobolev.dataReg δ v₀‖ ≤ ‖u₀ - v₀‖ := by
    rw [hdiff]
    exact QPSobolev.norm_dataReg_le δ (u₀ - v₀)
  have hl2_diff : ‖QPSobolev.toL2 hs_nn (QPSobolev.dataReg δ u₀ - QPSobolev.dataReg δ v₀)‖ ≤
      ‖QPSobolev.toL2 hs_nn (u₀ - v₀)‖ := by
    rw [hdiff, toL2_dataReg_comm hs_nn δ (u₀ - v₀)]
    exact QPSobolev.norm_dataReg_le δ _
  have hl2_pow : ‖QPSobolev.toL2 hs_nn (QPSobolev.dataReg δ u₀ - QPSobolev.dataReg δ v₀)‖ ^
      (1 / s) ≤ ‖QPSobolev.toL2 hs_nn (u₀ - v₀)‖ ^ (1 / s) :=
    Real.rpow_le_rpow (norm_nonneg _) hl2_diff (by positivity)
  have hC : 0 ≤ hsCauchyConst N s α B T ‖u₀‖ :=
    (hsCauchyConst_pos hB hT (norm_nonneg u₀)).le
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl2_pow (by linarith : 0 ≤ δ))) hnorm_diff

/-- Uniform-on-compact choice of `δ > 1` and `r > 0` for small difference between regularized
solutions with `QPSobolev.dataReg δ` initial data (`L1578–1585`). -/
theorem exists_delta_eta_regBOSolution_same_dataReg_isCompact {N : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) {K : Set (QPSobolev N s)} (hK : IsCompact K)
    {T B ε η : ℝ} (hε_low : 2 / 3 * ((s - 2) / s) < ε) (hε_high : ε < (s - 2) / s)
    (hη : 0 < η) :
    ∃ δ > 1, ∃ r > 0, ∀ (n m : ℝ),
      nRegParam s ε δ ≤ n → n ≤ m →
      ∀ u₀ ∈ K, ∀ v₀ : QPSobolev N s, ‖u₀ - v₀‖ < r →
      ∀ u v : ℝ → QPSobolev N s,
        IsRegBOSolution (by linarith : (N : ℝ) / 2 < s) α n (QPSobolev.dataReg δ u₀) T u →
        IsRegBOSolution (by linarith : (N : ℝ) / 2 < s) α m (QPSobolev.dataReg δ v₀) T v →
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) →
        ∀ t ∈ Icc 0 T, ‖u t - v t‖ < η := by
  have hs_nn := QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs_pos : 0 < s := by linarith
  let img := (fun u₀ : QPSobolev N s ↦ hsCauchyConst N s α B T ‖u₀‖) '' K
  have himg : IsCompact img :=
    hK.image ((continuous_hsCauchyConst N s α B T).comp continuous_norm)
  obtain ⟨C₀, hC₀_mem⟩ := himg.bddAbove
  let M_C : ℝ := max C₀ 1
  have hM_C_pos : 0 < M_C := by dsimp only [M_C]; linarith [le_max_right C₀ 1]
  have hC_bound : ∀ u₀ ∈ K, hsCauchyConst N s α B T ‖u₀‖ ≤ M_C := fun u₀ hu₀ ↦
    (hC₀_mem ⟨u₀, hu₀, rfl⟩).trans (le_max_left C₀ 1)
  let p : ℝ := (s - 2) / s - ε
  have hp_pos : 0 < p := sub_pos.mpr hε_high
  let rate : ℝ := min ε (3 * ε - 2 * ((s - 2) / s))
  have hrate_pos : 0 < rate := lt_min (by linarith) (by linarith)
  have htend_n : Tendsto (fun δ : ℝ ↦ nRegParam s ε δ) atTop atTop := by
    have heq : (fun δ : ℝ ↦ nRegParam s ε δ) = fun δ : ℝ ↦ δ ^ p⁻¹ :=
      funext fun δ ↦ nRegParam_def s ε δ
    rw [heq]
    exact tendsto_rpow_atTop (inv_pos.mpr hp_pos)
  have htend_pow : Tendsto (fun δ : ℝ ↦ (nRegParam s ε δ) ^ (-rate)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hrate_pos).comp htend_n
  obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp htend_pow) (η / (4 * M_C)) (by positivity)
  let δ : ℝ := max D 2
  have hδ : 1 < δ := by dsimp only [δ]; linarith [le_max_right D 2]
  let r : ℝ := min ((η / (4 * M_C * δ)) ^ s) (η / (4 * M_C))
  have hr : 0 < r := lt_min (Real.rpow_pos_of_pos (by positivity) s) (by positivity)
  refine ⟨δ, hδ, r, hr, fun n m hn hnm u₀ hu₀ v₀ hv₀ u v hu hv hbdd t ht ↦ ?_⟩
  have hn₀ : 1 ≤ nRegParam s ε δ := one_le_nRegParam hε_high hδ.le
  have hn1 : 1 ≤ n := hn₀.trans hn
  have hscale_n₀ : δ ≤ (nRegParam s ε δ) ^ p := by
    rw [nRegParam_def, Real.rpow_inv_rpow (by linarith : 0 ≤ δ) hp_pos.ne']
  have hscale : δ ≤ n ^ p := hscale_n₀.trans (Real.rpow_le_rpow (by linarith) hn hp_pos.le)
  have hbd := norm_sub_regBOSolution_same_dataReg_le hN hs α hn1 hnm hδ.le hε_low hε_high hscale
    u₀ v₀ hu hv hbdd ht
  have h1 : n ^ (-rate) ≤ (nRegParam s ε δ) ^ (-rate) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hn (by linarith)
  have hD_δ : (nRegParam s ε δ) ^ (-rate) < η / (4 * M_C) := by
    have hdist := hD δ (le_max_left D 2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hdist
    exact hdist
  have hterm1 : M_C * n ^ (-rate) < η / 4 := by
    calc M_C * n ^ (-rate) ≤ M_C * (nRegParam s ε δ) ^ (-rate) :=
          mul_le_mul_of_nonneg_left h1 hM_C_pos.le
      _ < M_C * (η / (4 * M_C)) := mul_lt_mul_of_pos_left hD_δ hM_C_pos
      _ = η / 4 := by field_simp [hM_C_pos.ne']
  have hl2_le : ‖QPSobolev.toL2 hs_nn (u₀ - v₀)‖ < (η / (4 * M_C * δ)) ^ s :=
    (QPSobolev.norm_toL2_le hs_nn _).trans_lt (hv₀.trans_le (min_le_left _ _))
  have hl2_pow : ‖QPSobolev.toL2 hs_nn (u₀ - v₀)‖ ^ (1 / s) < η / (4 * M_C * δ) := by
    rw [one_div]
    exact (Real.rpow_lt_rpow (norm_nonneg _) hl2_le (by positivity)).trans_eq
      (Real.rpow_rpow_inv (by positivity) hs_pos.ne')
  have hterm2 : M_C * (δ * ‖QPSobolev.toL2 hs_nn (u₀ - v₀)‖ ^ (1 / s)) < η / 4 := by
    calc M_C * (δ * ‖QPSobolev.toL2 hs_nn (u₀ - v₀)‖ ^ (1 / s))
        < M_C * (δ * (η / (4 * M_C * δ))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hl2_pow (by linarith)) hM_C_pos
      _ = η / 4 := by field_simp [hM_C_pos.ne', (by linarith : δ ≠ 0)]
  have hterm3 : M_C * ‖u₀ - v₀‖ < η / 4 := by
    calc M_C * ‖u₀ - v₀‖ < M_C * (η / (4 * M_C)) :=
          mul_lt_mul_of_pos_left (hv₀.trans_le (min_le_right _ _)) hM_C_pos
      _ = η / 4 := by field_simp [hM_C_pos.ne']
  have hsum_nn : 0 ≤ n ^ (-rate) +
      δ * ‖QPSobolev.toL2 hs_nn (u₀ - v₀)‖ ^ (1 / s) + ‖u₀ - v₀‖ :=
    add_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _)
      (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))) (norm_nonneg _)
  calc ‖u t - v t‖
      ≤ hsCauchyConst N s α B T ‖u₀‖ *
          (n ^ (-rate) + δ * ‖QPSobolev.toL2 hs_nn (u₀ - v₀)‖ ^ (1 / s) + ‖u₀ - v₀‖) := hbd
    _ ≤ M_C * (n ^ (-rate) + δ * ‖QPSobolev.toL2 hs_nn (u₀ - v₀)‖ ^ (1 / s) + ‖u₀ - v₀‖) :=
        mul_le_mul_of_nonneg_right (hC_bound u₀ hu₀) hsum_nn
    _ = M_C * n ^ (-rate) + M_C * (δ * ‖QPSobolev.toL2 hs_nn (u₀ - v₀)‖ ^ (1 / s)) +
          M_C * ‖u₀ - v₀‖ := by ring
    _ < η / 4 + η / 4 + η / 4 := by linarith
    _ < η := by linarith

end RegularizedDataStability

/-! ### Section 4 (`L1730–1771`): Strong Continuity and Norm Continuity -/

section StrongContinuity

/-- In a real inner-product space, a weakly continuous curve with continuous norm is strongly
continuous (`L1730–1733`). -/
theorem continuousOn_of_weaklyContinuousOn_of_continuousOn_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ℝ → E} {S : Set ℝ}
    (hweak : WeaklyContinuousOn u S) (hnorm : ContinuousOn (fun t ↦ ‖u t‖) S) :
    ContinuousOn u S := by
  intro t₀ ht₀
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have ht_norm : Tendsto (fun t ↦ ‖u t‖ ^ 2) (𝓝[S] t₀) (𝓝 (‖u t₀‖ ^ 2)) :=
    ((hnorm t₀ ht₀).pow 2)
  have ht_inner : Tendsto (fun t ↦ ⟪u t₀, u t⟫_ℝ) (𝓝[S] t₀) (𝓝 ⟪u t₀, u t₀⟫_ℝ) := by
    have h := continuousOn_clm_of_weaklyContinuousOn hweak (innerSL ℝ (u t₀)) t₀ ht₀
    simp only [innerSL_apply_apply] at h
    exact h
  have ht_sq : Tendsto (fun t ↦ ‖u t - u t₀‖ ^ 2) (𝓝[S] t₀) (𝓝 0) := by
    have heq : (fun t ↦ ‖u t - u t₀‖ ^ 2) =
        fun t ↦ ‖u t‖ ^ 2 - 2 * ⟪u t₀, u t⟫_ℝ + ‖u t₀‖ ^ 2 := funext fun t ↦ by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [heq]
    have hlim : ‖u t₀‖ ^ 2 - 2 * ⟪u t₀, u t₀⟫_ℝ + ‖u t₀‖ ^ 2 = 0 := by
      rw [real_inner_self_eq_norm_sq]; ring
    rw [← hlim]
    exact (ht_norm.sub (tendsto_const_nhds.mul ht_inner)).add tendsto_const_nhds
  have ht_dist : Tendsto (fun t ↦ dist (u t) (u t₀)) (𝓝[S] t₀) (𝓝 0) := by
    have heq : (fun t ↦ dist (u t) (u t₀)) = fun t ↦ Real.sqrt (‖u t - u t₀‖ ^ 2) :=
      funext fun t ↦ by rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [heq, ← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp ht_sq
  simpa only [dist_zero_right, Real.norm_of_nonneg dist_nonneg] using
    (Metric.tendsto_nhds.mp ht_dist) ε hε

/-- Limiting Riccati bound on `‖fracDerivL2 hs_nn (boSol hs α u₀ t)‖` (`L1740–1743`). -/
theorem norm_fracDerivL2_boSol_le_riccati {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u₀ : QPSobolev N s) {t : ℝ}
    (ht : t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖)) :
    ‖QPSobolev.fracDerivL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
        (boSol hs α u₀ t)‖ ≤
      (‖QPSobolev.fracDerivL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖ +
          ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖) /
        (1 - riccatiConst N s α *
          (‖QPSobolev.fracDerivL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
              u₀‖ +
            ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖) *
          t) := by
  have hs_nn := QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)
  let C := riccatiConst N s α
  have hC : 0 < C := riccatiConst_pos N s α
  let T := uniformExistTime N s α ‖u₀‖
  have hT_eq : T = 1 / (8 * C * max ‖u₀‖ 1) := uniformExistTime_def N s α ‖u₀‖
  have hm_pos : 0 < max ‖u₀‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let A : QPSobolev N s → ℝ := fun v ↦
    ‖QPSobolev.fracDerivL2 hs_nn v‖ + ‖QPSobolev.toL2 hs_nn v‖
  have hA_le : ∀ δ : ℝ, A (QPSobolev.dataReg δ u₀) ≤ 2 * max ‖u₀‖ 1 := fun δ ↦ by
    have h1 := (QPSobolev.norm_fracDerivL2_le hs_nn _).trans (QPSobolev.norm_dataReg_le δ u₀)
    have h2 := (QPSobolev.norm_toL2_le hs_nn _).trans (QPSobolev.norm_dataReg_le δ u₀)
    linarith [le_max_left ‖u₀‖ 1]
  have hT_bd : ∀ δ : ℝ, C * A (QPSobolev.dataReg δ u₀) * T < 1 := fun δ ↦ by
    have hmul : C * A (QPSobolev.dataReg δ u₀) * T ≤ C * (2 * max ‖u₀‖ 1) * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA_le δ) hC.le)
        (uniformExistTime_pos N s α ‖u₀‖).le
    have hcalc : C * (2 * max ‖u₀‖ 1) * T = 1 / 4 := by
      rw [hT_eq]
      field_simp [hC.ne', hm_pos.ne']; ring
    linarith
  have hpoint : ∀ δ : ℝ,
      ‖QPSobolev.fracDerivL2 hs_nn (boApprox hs α u₀ δ t)‖ ≤
        A (QPSobolev.dataReg δ u₀) / (1 - C * A (QPSobolev.dataReg δ u₀) * t) := fun δ ↦
    norm_fracDerivL2_isRegBOSolution_le_riccati_div hs α _
      (isRegBOSolution_boApprox hs α u₀ δ) (hT_bd δ) t ht
  have htend_lhs : Tendsto (fun δ ↦ ‖QPSobolev.fracDerivL2 hs_nn (boApprox hs α u₀ δ t)‖)
      atTop (𝓝 ‖QPSobolev.fracDerivL2 hs_nn (boSol hs α u₀ t)‖) :=
    (continuous_norm.comp (QPSobolev.fracDerivL2 hs_nn).continuous).continuousAt.tendsto.comp
      (tendsto_boSol_atTop hN hs α u₀ ht)
  have htend_A : Tendsto (fun δ ↦ A (QPSobolev.dataReg δ u₀)) atTop (𝓝 (A u₀)) := by
    have hcontA : Continuous A :=
      (continuous_norm.comp (QPSobolev.fracDerivL2 hs_nn).continuous).add
        (continuous_norm.comp (QPSobolev.toL2 hs_nn).continuous)
    exact hcontA.continuousAt.tendsto.comp (QPSobolev.tendsto_dataReg_self u₀)
  have hA0_le : A u₀ ≤ 2 * max ‖u₀‖ 1 := by
    have h1 := QPSobolev.norm_fracDerivL2_le hs_nn u₀
    have h2 := QPSobolev.norm_toL2_le hs_nn u₀
    linarith [le_max_left ‖u₀‖ 1]
  have hdenom0 : 1 - C * A u₀ * t ≠ 0 := by
    have hmul : C * A u₀ * t ≤ C * (2 * max ‖u₀‖ 1) * T :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA0_le hC.le) ht.2 ht.1
        (mul_nonneg hC.le (by positivity))
    have hcalc : C * (2 * max ‖u₀‖ 1) * T = 1 / 4 := by
      rw [hT_eq]; field_simp [hC.ne', hm_pos.ne']; ring
    linarith
  have htend_rhs : Tendsto (fun δ ↦ A (QPSobolev.dataReg δ u₀) /
      (1 - C * A (QPSobolev.dataReg δ u₀) * t)) atTop (𝓝 (A u₀ / (1 - C * A u₀ * t))) :=
    htend_A.div
      (tendsto_const_nhds.sub ((tendsto_const_nhds.mul htend_A).mul tendsto_const_nhds)) hdenom0
  exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs hpoint

private lemma norm_spatialReflect {N : ℕ} {s : ℝ} (v : QPSobolev N s) :
    ‖QPSobolev.spatialReflect N s v‖ = ‖v‖ := by
  have hsq : ‖QPSobolev.spatialReflect N s v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      QPSobolev.inner_def, QPSobolev.inner_def, ← (Equiv.neg (Fin N → ℤ)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, QPSobolev.spatialReflect_coeff, neg_neg, jpBracket_neg]
  nlinarith [norm_nonneg (QPSobolev.spatialReflect N s v), norm_nonneg v]

private lemma spatialReflect_sub {N : ℕ} {s : ℝ} (u v : QPSobolev N s) :
    QPSobolev.spatialReflect N s u - QPSobolev.spatialReflect N s v =
      QPSobolev.spatialReflect N s (u - v) := by
  ext k
  simp only [QPSobolev.sub_coeff, QPSobolev.spatialReflect_coeff]

private lemma continuous_spatialReflect (N : ℕ) (s : ℝ) :
    Continuous (QPSobolev.spatialReflect N s) := by
  refine Isometry.continuous fun u v ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, spatialReflect_sub, norm_spatialReflect]

/-- Strong continuity in time `C([0, T]; H^s_{qp})` for EVERY `IsBOSolution` on `[0, T]` when
`2 ≤ N` and `s > N/2 + 1` (`L1730–1771`). -/
theorem continuousOn_of_isBOSolution {N : ℕ} (hN : 2 ≤ N) {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) : ContinuousOn u (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨B₀, hB₀⟩ := hu.bddAbove
    let B : ℝ := max B₀ 0
    have hB : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ B := fun t ht ↦ (hB₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    let τ₀ : ℝ := uniformExistTime N s α B
    have hτ₀ : 0 < τ₀ := uniformExistTime_pos N s α B
    intro t₀ ht₀
    have hright : ContinuousWithinAt u (Icc t₀ T) t₀ := by
      by_cases ht₀T : t₀ = T
      · subst ht₀T; rw [Icc_self]; exact continuousWithinAt_singleton
      · have ht₀T_lt : t₀ < T := lt_of_le_of_ne ht₀.2 ht₀T
        let TR : ℝ := min (T - t₀) τ₀
        have hTR_pos : 0 < TR := lt_min (sub_pos.mpr ht₀T_lt) hτ₀
        have hTR_le : TR ≤ uniformExistTime N s α ‖u t₀‖ :=
          (min_le_right _ _).trans (uniformExistTime_anti N s α (hB t₀ ht₀))
        have hu_shift : IsBOSolution hs α (u t₀) TR (fun τ ↦ u (t₀ + τ)) :=
          (hu.timeShift ht₀).mono (min_le_left _ _)
        have heq_R := eqOn_boSol_of_isBOSolution hN hTR_le hu_shift
        have hcont_R : ContinuousOn (fun t ↦ boSol hs α (u t₀) (t - t₀)) (Icc t₀ (t₀ + TR)) :=
          (continuousOn_boSol hN hs α (u t₀)).comp (continuous_id.sub continuous_const).continuousOn
            fun t ht ↦ ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
        have hcont_uR : ContinuousOn u (Icc t₀ (t₀ + TR)) :=
          hcont_R.congr fun t ht ↦ by
            have heq := heq_R ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
            simpa [add_sub_cancel] using heq
        have hmem : Icc t₀ (t₀ + TR) ∈ 𝓝[Icc t₀ T] t₀ :=
          mem_nhdsWithin.mpr ⟨Iio (t₀ + TR), isOpen_Iio, mem_Iio.mpr (by linarith),
            fun x ⟨hx1, hx2⟩ ↦ ⟨hx2.1, hx1.le⟩⟩
        exact (hcont_uR t₀ ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin hmem
    have hleft : ContinuousWithinAt u (Icc 0 t₀) t₀ := by
      by_cases ht₀0 : t₀ = 0
      · subst ht₀0; rw [Icc_self]; exact continuousWithinAt_singleton
      · have h0t₀ : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht₀0)
        let TL : ℝ := min t₀ τ₀
        have hTL_pos : 0 < TL := lt_min h0t₀ hτ₀
        have hnorm_ref : ‖QPSobolev.spatialReflect N s (u t₀)‖ ≤ B := by
          rw [norm_spatialReflect]; exact hB t₀ ht₀
        have hTL_le : TL ≤ uniformExistTime N s α ‖QPSobolev.spatialReflect N s (u t₀)‖ :=
          (min_le_right _ _).trans (uniformExistTime_anti N s α hnorm_ref)
        have hu_rev : IsBOSolution hs α (QPSobolev.spatialReflect N s (u t₀)) TL
            (fun τ ↦ QPSobolev.spatialReflect N s (u (t₀ - τ))) :=
          (hu.timeSpaceReverse ht₀).mono (min_le_left _ _)
        have heq_L := eqOn_boSol_of_isBOSolution hN hTL_le hu_rev
        have hcont_L : ContinuousOn
            (fun t ↦ QPSobolev.spatialReflect N s
              (boSol hs α (QPSobolev.spatialReflect N s (u t₀)) (t₀ - t)))
            (Icc (t₀ - TL) t₀) :=
          (continuous_spatialReflect N s).comp_continuousOn
            ((continuousOn_boSol hN hs α _).comp (continuous_const.sub continuous_id).continuousOn
              fun t ht ↦ ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩)
        have hcont_uL : ContinuousOn u (Icc (t₀ - TL) t₀) :=
          hcont_L.congr fun t ht ↦ by
            have heq := heq_L ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
            have href := congrArg (QPSobolev.spatialReflect N s) heq
            rw [QPSobolev.spatialReflect_involutive, sub_sub_cancel] at href
            exact href
        have hmem : Icc (t₀ - TL) t₀ ∈ 𝓝[Icc 0 t₀] t₀ :=
          mem_nhdsWithin.mpr ⟨Ioi (t₀ - TL), isOpen_Ioi, mem_Ioi.mpr (by linarith),
            fun x ⟨hx1, hx2⟩ ↦ ⟨hx1.le, hx2.2⟩⟩
        exact (hcont_uL t₀ ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin hmem
    rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
    exact hleft.union hright
  · intro t ht; exfalso; linarith [ht.1, ht.2]

/-- Continuity in time of `t ↦ ‖u t‖` on `[0, T]` for every `IsBOSolution` (`L1733`). -/
theorem continuousOn_norm_of_isBOSolution {N : ℕ} (hN : 2 ≤ N) {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) : ContinuousOn (fun t ↦ ‖u t‖) (Icc 0 T) :=
  continuous_norm.comp_continuousOn (continuousOn_of_isBOSolution hN hu)

/-- Strong integral form of the Benjamin–Ono equation in $H^{s-2}_{qp}$ for every `IsBOSolution`. -/
theorem IsBOSolution.integral_eq {N : ℕ} (hN : 2 ≤ N) {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    QPSobolev.castLE (by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith : s - 2 ≤ s) (u t) =
      QPSobolev.castLE (by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith : s - 2 ≤ s) u₀ +
        ∫ τ in (0 : ℝ)..t, boVectorField hs α (u τ) :=
  hu.integral_eq_of_continuousOn (continuousOn_of_isBOSolution hN hu) ht

end StrongContinuity

/-! ### Section 4 (`L1773–1806`) and Main Theorem (`L135–139`): Continuous Dependence & LWP -/

section WellPosedness

/-- Remark `ContinuityInInitialDataForRegEquation` (`L1773–1779`): on any compact set
`K ⊆ QPSobolev N s` bounded in norm by `R`, `boApprox hs α u₀ δ` converges uniformly on
`K × [0, uniformExistTime N s α R]` to `boSol hs α u₀` as `δ → ∞`. -/
theorem tendsto_uniform_boSol_sub_reg_isCompact {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) {K : Set (QPSobolev N s)} (hK : IsCompact K)
    {R : ℝ} (hR : ∀ u₀ ∈ K, ‖u₀‖ ≤ R) {η : ℝ} (hη : 0 < η) :
    ∃ M > 1, ∀ δ ≥ M, ∀ u₀ ∈ K, ∀ t ∈ Icc 0 (uniformExistTime N s α R),
      ‖boApprox hs α u₀ δ t - boSol hs α u₀ t‖ < η :=
  tendsto_uniform_boApprox_sub_boSol_isCompact hN hs α hK
    (uniformExistTime_pos N s α R).le (fun u₀ hu₀ ↦ uniformExistTime_anti N s α (hR u₀ hu₀))
    η hη

/-- Sequential continuous dependence in initial data (`L1781–1806`): if `v k → u₀` in $H^s_{qp}$
and `‖u₀‖ < R`, then `boSol hs α (v k) t → boSol hs α u₀ t` uniformly on
`[0, uniformExistTime N s α R]`. -/
theorem seq_tendsto_uniform_boSol {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) {R : ℝ} (hR : ‖u₀‖ < R)
    {v : ℕ → QPSobolev N s} (hv : Tendsto v atTop (𝓝 u₀)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (uniformExistTime N s α R),
      ‖boSol hs α (v k) t - boSol hs α u₀ t‖ < η := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs2 : 2 < s := by linarith
  have hs_nn := QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg _) hR
  let T : ℝ := uniformExistTime N s α R
  have hT_pos : 0 < T := uniformExistTime_pos N s α R
  let B : ℝ := uniformHsBound s * R
  have hB_pos : 0 ≤ B := mul_nonneg (uniformHsBound_pos s).le hR_pos.le
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hv) (R - ‖u₀‖) (sub_pos.mpr hR)
  let w : ℕ → QPSobolev N s := fun j ↦ v (j + k₀)
  have hw_tend : Tendsto w atTop (𝓝 u₀) := hv.comp (tendsto_add_atTop_nat k₀)
  have hw_norm : ∀ j : ℕ, ‖w j‖ ≤ R := fun j ↦ by
    have hd := hk₀ (j + k₀) (Nat.le_add_left k₀ j)
    rw [dist_eq_norm] at hd
    calc ‖v (j + k₀)‖ = ‖(v (j + k₀) - u₀) + u₀‖ := by congr 1; abel
      _ ≤ ‖v (j + k₀) - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ R := by linarith
  let K : Set (QPSobolev N s) := insert u₀ (Set.range w)
  have hK : IsCompact K := hw_tend.isCompact_insert_range
  have hK_norm : ∀ x ∈ K, ‖x‖ ≤ R := by
    rintro x (rfl | ⟨j, rfl⟩)
    · exact hR.le
    · exact hw_norm j
  have hK_time : ∀ x ∈ K, T ≤ uniformExistTime N s α ‖x‖ := fun x hx ↦
    uniformExistTime_anti N s α (hK_norm x hx)
  obtain ⟨M₁, hM₁, happrox_K⟩ := tendsto_uniform_boSol_sub_reg_isCompact hN hs α hK hK_norm
    (by positivity : 0 < η / 3)
  let ε : ℝ := defaultEps s
  have hε_eq : ε = 5 / 6 * ((s - 2) / s) := defaultEps_def s
  have hs2s : 0 < (s - 2) / s := by positivity
  have hε_low : 2 / 3 * ((s - 2) / s) < ε := by rw [hε_eq]; nlinarith
  have hε_high : ε < (s - 2) / s := by rw [hε_eq]; nlinarith
  let p : ℝ := (s - 2) / s - ε
  have hp_pos : 0 < p := sub_pos.mpr hε_high
  let rate : ℝ := min ε (3 * ε - 2 * ((s - 2) / s))
  have hrate_pos : 0 < rate := lt_min (by linarith) (by linarith)
  let C_hs : ℝ := hsCauchyConst N s α B T ‖u₀‖
  have hC_pos : 0 < C_hs := hsCauchyConst_pos hB_pos hT_pos.le (norm_nonneg u₀)
  have htend_n : Tendsto (fun δ : ℝ ↦ nRegParam s ε δ) atTop atTop := by
    have heq : (fun δ : ℝ ↦ nRegParam s ε δ) = fun δ : ℝ ↦ δ ^ p⁻¹ :=
      funext fun δ ↦ nRegParam_def s ε δ
    rw [heq]; exact tendsto_rpow_atTop (inv_pos.mpr hp_pos)
  have htend_pow : Tendsto (fun δ : ℝ ↦ (nRegParam s ε δ) ^ (-rate)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hrate_pos).comp htend_n
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htend_pow) (η / (6 * C_hs)) (by positivity)
  let δ : ℝ := max M₁ (max M₂ 2)
  have hδ1 : M₁ ≤ δ := le_max_left _ _
  have hδ2 : M₂ ≤ δ := (le_max_left _ _).trans (le_max_right _ _)
  have hδ_gt1 : 1 < δ := by
    have : 2 ≤ δ := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  let n : ℝ := nRegParam s ε δ
  have hn1 : 1 ≤ n := one_le_nRegParam hε_high hδ_gt1.le
  have hscale : δ ≤ n ^ p := by
    dsimp only [n]
    rw [nRegParam_def, Real.rpow_inv_rpow (by linarith : 0 ≤ δ) hp_pos.ne']
  have hterm1 : C_hs * n ^ (-rate) < η / 6 := by
    have hdist := hM₂ δ hδ2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hdist
    calc C_hs * n ^ (-rate) < C_hs * (η / (6 * C_hs)) := mul_lt_mul_of_pos_left hdist hC_pos
      _ = η / 6 := by field_simp [hC_pos.ne']
  let r_small : ℝ := min ((η / (12 * C_hs * δ)) ^ s) (η / (12 * C_hs))
  have hr_pos : 0 < r_small := lt_min (Real.rpow_pos_of_pos (by positivity) s) (by positivity)
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hw_tend) r_small hr_pos
  refine eventually_atTop.mpr ⟨J + k₀, fun k hk t ht ↦ ?_⟩
  let j : ℕ := k - k₀
  have hjk : j + k₀ = k := Nat.sub_add_cancel (le_trans (Nat.le_add_left k₀ J) hk)
  have hj_ge : J ≤ j := Nat.le_sub_of_add_le hk
  have hwj_eq : w j = v k := by dsimp only [w]; rw [hjk]
  have hwj_dist : ‖u₀ - w j‖ < r_small := by
    simpa [dist_eq_norm, norm_sub_rev] using hJ j hj_ge
  have hu_app := (isRegBOSolution_boApprox hs α u₀ δ).mono (hK_time u₀ (Or.inl rfl))
  have hw_app := (isRegBOSolution_boApprox hs α (w j) δ).mono
    (hK_time (w j) (Or.inr ⟨j, rfl⟩))
  have hbdd_app : ∀ τ ∈ Icc 0 T,
      ‖boApprox hs α u₀ δ τ‖ ≤ B ∧ ‖boApprox hs α (w j) δ τ‖ ≤ B := fun τ hτ ↦ by
    have h1 := norm_boApprox_le hs α u₀ δ ⟨hτ.1, hτ.2.trans (hK_time u₀ (Or.inl rfl))⟩
    have h2 := norm_boApprox_le hs α (w j) δ
      ⟨hτ.1, hτ.2.trans (hK_time (w j) (Or.inr ⟨j, rfl⟩))⟩
    exact ⟨h1.trans (mul_le_mul_of_nonneg_left hR.le (uniformHsBound_pos s).le),
      h2.trans (mul_le_mul_of_nonneg_left (hw_norm j) (uniformHsBound_pos s).le)⟩
  have hmid := norm_sub_regBOSolution_same_dataReg_le hN hs α hn1 le_rfl hδ_gt1.le
    hε_low hε_high hscale u₀ (w j) hu_app hw_app hbdd_app ht
  have hl2_le : ‖QPSobolev.toL2 hs_nn (u₀ - w j)‖ < (η / (12 * C_hs * δ)) ^ s :=
    (QPSobolev.norm_toL2_le hs_nn _).trans_lt (hwj_dist.trans_le (min_le_left _ _))
  have hl2_pow : ‖QPSobolev.toL2 hs_nn (u₀ - w j)‖ ^ (1 / s) < η / (12 * C_hs * δ) := by
    rw [one_div]
    exact (Real.rpow_lt_rpow (norm_nonneg _) hl2_le (by positivity)).trans_eq
      (Real.rpow_rpow_inv (by positivity) (by linarith : s ≠ 0))
  have hterm2 : C_hs * (δ * ‖QPSobolev.toL2 hs_nn (u₀ - w j)‖ ^ (1 / s)) < η / 12 := by
    calc C_hs * (δ * ‖QPSobolev.toL2 hs_nn (u₀ - w j)‖ ^ (1 / s))
        < C_hs * (δ * (η / (12 * C_hs * δ))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hl2_pow (by linarith)) hC_pos
      _ = η / 12 := by field_simp [hC_pos.ne', (by linarith : δ ≠ 0)]
  have hterm3 : C_hs * ‖u₀ - w j‖ < η / 12 := by
    calc C_hs * ‖u₀ - w j‖ < C_hs * (η / (12 * C_hs)) :=
          mul_lt_mul_of_pos_left (hwj_dist.trans_le (min_le_right _ _)) hC_pos
      _ = η / 12 := by field_simp [hC_pos.ne']
  have hmid_lt : ‖boApprox hs α u₀ δ t - boApprox hs α (w j) δ t‖ < η / 3 := by
    calc ‖boApprox hs α u₀ δ t - boApprox hs α (w j) δ t‖
        ≤ C_hs * (n ^ (-rate) +
            δ * ‖QPSobolev.toL2 hs_nn (u₀ - w j)‖ ^ (1 / s) + ‖u₀ - w j‖) := hmid
      _ = C_hs * n ^ (-rate) + C_hs * (δ * ‖QPSobolev.toL2 hs_nn (u₀ - w j)‖ ^ (1 / s)) +
            C_hs * ‖u₀ - w j‖ := by ring
      _ < η / 6 + η / 12 + η / 12 := by linarith
      _ = η / 3 := by ring
  have hleft := happrox_K δ hδ1 (w j) (Or.inr ⟨j, rfl⟩) t ht
  rw [norm_sub_rev (boApprox hs α (w j) δ t) (boSol hs α (w j) t)] at hleft
  have hright := happrox_K δ hδ1 u₀ (Or.inl rfl) t ht
  rw [← hwj_eq]
  have htri1 := norm_add_le (boSol hs α (w j) t - boApprox hs α (w j) δ t)
    (boApprox hs α (w j) δ t - boSol hs α u₀ t)
  have htri2 := norm_add_le (boApprox hs α (w j) δ t - boApprox hs α u₀ δ t)
    (boApprox hs α u₀ δ t - boSol hs α u₀ t)
  rw [sub_add_sub_cancel] at htri1 htri2
  rw [norm_sub_rev (boApprox hs α (w j) δ t) (boApprox hs α u₀ δ t)] at htri2
  linarith

/-- Proposition `[Continuity in initial data]` (`L1781–1806`): the solution map
`v₀ ↦ boSol hs α v₀` is continuous into `C([0, T]; H^s_{qp})` at `u₀` for
`T = uniformExistTime N s α R` (`‖u₀‖ < R`). -/
theorem continuous_dependence_boSol {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) {R : ℝ} (hR : ‖u₀‖ < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ v₀ : QPSobolev N s, ‖v₀ - u₀‖ < r →
      ∀ t ∈ Icc 0 (uniformExistTime N s α R), ‖boSol hs α v₀ t - boSol hs α u₀ t‖ < ε := by
  by_contra hneg
  push Not at hneg
  have hchoice : ∀ k : ℕ, ∃ v₀ : QPSobolev N s, ‖v₀ - u₀‖ < 1 / ((k : ℝ) + 1) ∧
      ∃ t ∈ Icc 0 (uniformExistTime N s α R), ε ≤ ‖boSol hs α v₀ t - boSol hs α u₀ t‖ :=
    fun k ↦ hneg (1 / ((k : ℝ) + 1)) (by positivity)
  choose v hv_norm t_seq ht_mem ht_ge using hchoice
  have hv_tend : Tendsto v atTop (𝓝 u₀) := by
    refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hv_norm k).trans ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hK)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (seq_tendsto_uniform_boSol hN hs α u₀ hR hv_tend hε)
  linarith [hK K le_rfl (t_seq K) (ht_mem K), ht_ge K]

/-- Main Theorem (`L135–139`): Local well-posedness of the Benjamin–Ono equation with spatially
quasiperiodic data $u_0 \in H^s_{qp}$ ($N \ge 2$, $s > N/2 + 1$). Gives a positive existence time
`T` depending only on `N, s, α, ‖u₀‖` such that solutions exist uniquely on `[0, T]` in
`C([0, T]; H^s_{qp})` and depend continuously on initial data in the `C([0, T]; H^s_{qp})` norm. -/
theorem local_wellposedness_benjaminOno {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) :
    ∃ T > 0, ∃ u : ℝ → QPSobolev N s,
      IsBOSolution hs α u₀ T u ∧
      ContinuousOn u (Icc 0 T) ∧
      (∀ v : ℝ → QPSobolev N s, IsBOSolution hs α u₀ T v → EqOn v u (Icc 0 T)) ∧
      (∀ ε > 0, ∃ r > 0, ∀ v₀ : QPSobolev N s, ‖v₀ - u₀‖ < r →
        ∃ v : ℝ → QPSobolev N s,
          IsBOSolution hs α v₀ T v ∧
          ContinuousOn v (Icc 0 T) ∧
          ∀ t ∈ Icc 0 T, ‖v t - u t‖ < ε) := by
  let R : ℝ := ‖u₀‖ + 1
  let T : ℝ := uniformExistTime N s α R
  have hT_pos : 0 < T := uniformExistTime_pos N s α R
  have hT_u₀ : T ≤ uniformExistTime N s α ‖u₀‖ :=
    uniformExistTime_anti N s α (by dsimp only [R]; linarith)
  refine ⟨T, hT_pos, boSol hs α u₀, (isBOSolution_boSol hN hs α u₀).mono hT_u₀,
    (continuousOn_boSol hN hs α u₀).mono (Icc_subset_Icc_right hT_u₀),
    fun v hv ↦ eqOn_of_isBOSolution hN hv ((isBOSolution_boSol hN hs α u₀).mono hT_u₀),
    fun ε hε ↦ ?_⟩
  obtain ⟨r₀, hr₀, hdep⟩ := continuous_dependence_boSol hN hs α u₀
    (R := R) (by dsimp only [R]; linarith) hε
  refine ⟨min r₀ 1, lt_min hr₀ zero_lt_one, fun v₀ hv₀ ↦ ?_⟩
  have hv₀_1 : ‖v₀ - u₀‖ < 1 := hv₀.trans_le (min_le_right _ _)
  have hv₀_R : ‖v₀‖ ≤ R := by
    calc ‖v₀‖ = ‖(v₀ - u₀) + u₀‖ := by congr 1; abel
      _ ≤ ‖v₀ - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ R := by dsimp only [R]; linarith
  have hT_v₀ : T ≤ uniformExistTime N s α ‖v₀‖ := uniformExistTime_anti N s α hv₀_R
  exact ⟨boSol hs α v₀, (isBOSolution_boSol hN hs α v₀).mono hT_v₀,
    (continuousOn_boSol hN hs α v₀).mono (Icc_subset_Icc_right hT_v₀),
    hdep v₀ (hv₀.trans_le (min_le_left _ _))⟩

/-- Main Theorem with explicit PDE realization (`L135–139`, `L1667`): for non-resonant `α`, the
unique local solution additionally satisfies the integral equation in $H^{s-2}_{qp}$, the pointwise
spatial equation, and the distributional equation in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$. -/
theorem local_wellposedness_benjaminOno_with_pde {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) {α : Fin N → ℝ} (hα : IsNonresonant α) (u₀ : QPSobolev N s) :
    ∃ T > 0, ∃ u : ℝ → QPSobolev N s,
      IsBOSolution hs α u₀ T u ∧
      ContinuousOn u (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T,
        QPSobolev.castLE (by
            have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            linarith : s - 2 ≤ s) (u t) =
          QPSobolev.castLE (by
            have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            linarith : s - 2 ≤ s) u₀ +
            ∫ τ in (0 : ℝ)..t, boVectorField hs α (u τ)) ∧
      (∀ t ∈ Icc 0 T, ∀ ψ : 𝓢(ℝ, ℂ),
        HasDerivWithinAt
          (fun τ ↦ (u τ).toTemperedDistribution (Nat.one_le_of_lt (by omega : 0 < N))
            (by linarith) hα ψ)
          (boVectorFieldDist (Nat.one_le_of_lt (by omega : 0 < N)) hs hα (u t) ψ)
          (Icc 0 T) t) ∧
      (∀ v : ℝ → QPSobolev N s, IsBOSolution hs α u₀ T v → EqOn v u (Icc 0 T)) ∧
      (∀ ε > 0, ∃ r > 0, ∀ v₀ : QPSobolev N s, ‖v₀ - u₀‖ < r →
        ∃ v : ℝ → QPSobolev N s,
          IsBOSolution hs α v₀ T v ∧
          ContinuousOn v (Icc 0 T) ∧
          ∀ t ∈ Icc 0 T, ‖v t - u t‖ < ε) := by
  obtain ⟨T, hT, u, hu, hcont, huniq, hdep⟩ := local_wellposedness_benjaminOno hN hs α u₀
  exact ⟨T, hT, u, hu, hcont, fun t ht ↦ hu.integral_eq hN ht,
    fun t ht ψ ↦ isBOSolution_dist_hasDerivWithinAt hN hs hα hu ht ψ, huniq, hdep⟩

end WellPosedness

end Papers.arxiv_2412_12457

end
