module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Ellis, Matthew T. Jackson, Andrei
   Lupu, Alexander D. Goldie, Mattie Fellows, Shimon Whiteson, Jakob Foerster, "Adam on Local
   Time: Addressing Nonstationarity in RL with Relative Adam Timesteps", arXiv:2412.17113 (v1),
   https://arxiv.org/abs/2412.17113v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17113.AdamRel
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic Limits and Update Bounds for Adam and Adam-Rel

Formalization of the main theoretical results of Ellis et al., *Adam on Local Time: Addressing
Nonstationarity in RL with Relative Adam Timesteps* (`arXiv:2412.17113v1`), Sections 3–4 and
Appendix A.

## Main declarations

- **Theorem 1 (Asymptotic step-change update for standard Adam)**:
  `Papers.arxiv_2412_17113.adam_stepChange_update_tendsto`.
- **Large-`k` and large-`t` limits for standard Adam**:
  `Papers.arxiv_2412_17113.tendsto_adamAsymptoticUpdate_atTop_k`,
  `Papers.arxiv_2412_17113.tendsto_adamAsymptoticUpdate_atTop_k_zero`,
  `Papers.arxiv_2412_17113.adamAsymptoticUpdate_default_large_k_t_zero`,
  `Papers.arxiv_2412_17113.tendsto_adamAsymptoticUpdate_atTop_time`.
- **Asymptotic step-change update and properties for Adam-Rel**:
  `Papers.arxiv_2412_17113.adamRel_stepChange_update_tendsto`,
  `Papers.arxiv_2412_17113.tendsto_adamRelAsymptoticUpdate_atTop_k`,
  `Papers.arxiv_2412_17113.tendsto_adamRelAsymptoticUpdate_atTop_time`,
  `Papers.arxiv_2412_17113.abs_adamRelAsymptoticUpdate_le`,
  `Papers.arxiv_2412_17113.abs_adamRelAsymptoticUpdate_default_t_zero_le`,
  `Papers.arxiv_2412_17113.adamAsymptoticUpdate_one`,
  `Papers.arxiv_2412_17113.adamRelAsymptoticUpdate_one`,
  `Papers.arxiv_2412_17113.adamRelAsymptoticUpdate_one_lt_one`,
  `Papers.arxiv_2412_17113.adamRelAsymptoticUpdate_default_one_t_zero`.
- **Non-vacuity witness**:
  `Papers.arxiv_2412_17113.exists_nonstationary_stepChange_regime`.

## Source correspondence

Anchored to `main_neurips.tex` (`arXiv:2412.17113v1`):
- Theorem 1 (`\label{proof:momentum_limit}`, Section 3 & Appendix A):
  `adam_stepChange_update_tendsto`.
- Large-`k` Adam overshoot (`(1 - β₁)/(√(1 - β₂)) = √10` for `β₁ = 0.9, β₂ = 0.999`, Section 3):
  `tendsto_adamAsymptoticUpdate_atTop_k`, `tendsto_adamAsymptoticUpdate_atTop_k_zero`,
  `adamAsymptoticUpdate_default_large_k_t_zero`.
- Equation (3) (`\label{eqn:count}`, Section 4): `adamRel_stepChange_update_tendsto`.
- Unit large-`k` limit, bounded update envelope, and stationary (`k = 1`) schedule reduction of
  Adam-Rel (Section 4): `tendsto_adamRelAsymptoticUpdate_atTop_k`,
  `tendsto_adamRelAsymptoticUpdate_atTop_time`, `abs_adamRelAsymptoticUpdate_le`,
  `abs_adamRelAsymptoticUpdate_default_t_zero_le`, `adamRelAsymptoticUpdate_one`,
  `adamRelAsymptoticUpdate_one_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17113

open Filter Topology

/-! ### Helper limits as pre-jump horizon `t' → ∞` -/

private lemma tendsto_one_sub_pow_add (beta : ℝ) (h0 : 0 ≤ beta) (h1 : beta < 1) (m : ℕ) :
    Tendsto (fun t' : ℕ ↦ 1 - beta ^ (t' + m)) atTop (nhds 1) := by
  have hpow : Tendsto (fun t' : ℕ ↦ beta ^ t') atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hmul : Tendsto (fun t' : ℕ ↦ beta ^ m * beta ^ t') atTop (nhds (beta ^ m * 0)) :=
    hpow.const_mul (beta ^ m)
  rw [mul_zero] at hmul
  have hsub : Tendsto (fun t' : ℕ ↦ 1 - beta ^ m * beta ^ t') atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hmul
  rw [sub_zero] at hsub
  refine hsub.congr fun t' ↦ ?_
  rw [pow_add, mul_comm]

private lemma tendsto_sqrt_one_sub_pow_add (beta : ℝ) (h0 : 0 ≤ beta) (h1 : beta < 1) (m : ℕ) :
    Tendsto (fun t' : ℕ ↦ Real.sqrt (1 - beta ^ (t' + m))) atTop (nhds 1) := by
  simpa using (tendsto_one_sub_pow_add beta h0 h1 m).sqrt

private lemma tendsto_stepChange_num (beta1 : ℝ) (h0 : 0 ≤ beta1) (h1 : beta1 < 1)
    (t : ℕ) (k : ℝ) :
    Tendsto
      (fun t' : ℕ ↦ beta1 ^ (t + 1) * (1 - beta1 ^ t') + k * (1 - beta1 ^ (t + 1)))
      atTop (nhds (beta1 ^ (t + 1) + k * (1 - beta1 ^ (t + 1)))) := by
  have hbase : Tendsto (fun t' : ℕ ↦ 1 - beta1 ^ t') atTop (nhds 1) := by
    simpa using tendsto_one_sub_pow_add beta1 h0 h1 0
  have hmul :
      Tendsto (fun t' : ℕ ↦ beta1 ^ (t + 1) * (1 - beta1 ^ t')) atTop
        (nhds (beta1 ^ (t + 1) * 1)) :=
    hbase.const_mul (beta1 ^ (t + 1))
  rw [mul_one] at hmul
  exact hmul.add tendsto_const_nhds

private lemma tendsto_stepChange_den (beta2 : ℝ) (h0 : 0 ≤ beta2) (h1 : beta2 < 1)
    (t : ℕ) (k : ℝ) :
    Tendsto
      (fun t' : ℕ ↦ beta2 ^ (t + 1) * (1 - beta2 ^ t') + k ^ 2 * (1 - beta2 ^ (t + 1)))
      atTop (nhds (beta2 ^ (t + 1) + k ^ 2 * (1 - beta2 ^ (t + 1)))) :=
  tendsto_stepChange_num beta2 h0 h1 t (k ^ 2)

private lemma tendsto_stepChange_ratio (beta1 beta2 : ℝ) (hβ1_0 : 0 ≤ beta1) (hβ1_1 : beta1 < 1)
    (hβ2_0 : 0 ≤ beta2) (hβ2_1 : beta2 < 1) (t : ℕ) (k : ℝ) :
    Tendsto
      (fun t' : ℕ ↦
        (beta1 ^ (t + 1) * (1 - beta1 ^ t') + k * (1 - beta1 ^ (t + 1))) /
          Real.sqrt (beta2 ^ (t + 1) * (1 - beta2 ^ t') + k ^ 2 * (1 - beta2 ^ (t + 1))))
      atTop (nhds (adamAsymptoticUpdate beta1 beta2 t k)) := by
  by_cases hzero : beta2 = 0 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := hzero
    have hfun :
        (fun t' : ℕ ↦
          (beta1 ^ (t + 1) * (1 - beta1 ^ t') + 0 * (1 - beta1 ^ (t + 1))) /
            Real.sqrt ((0 : ℝ) ^ (t + 1) * (1 - (0 : ℝ) ^ t') +
              0 ^ 2 * (1 - (0 : ℝ) ^ (t + 1)))) = fun _ ↦ 0 := by
      ext t'
      simp [zero_pow (Nat.succ_ne_zero t)]
    have hlim : adamAsymptoticUpdate beta1 0 t 0 = 0 := by
      simp [adamAsymptoticUpdate_def, zero_pow (Nat.succ_ne_zero t)]
    rw [hfun, hlim]
    exact tendsto_const_nhds
  · have hnum := tendsto_stepChange_num beta1 hβ1_0 hβ1_1 t k
    have hden := (tendsto_stepChange_den beta2 hβ2_0 hβ2_1 t k).sqrt
    have hden_pos :
        0 < Real.sqrt (beta2 ^ (t + 1) + k ^ 2 * (1 - beta2 ^ (t + 1))) := by
      refine Real.sqrt_pos.mpr ?_
      have h1 : 0 < 1 - beta2 ^ (t + 1) :=
        sub_pos.mpr (pow_lt_one₀ hβ2_0 hβ2_1 (Nat.succ_ne_zero t))
      rcases not_and_or.mp hzero with hb2 | hk
      · have hb2_pos : 0 < beta2 := lt_of_le_of_ne hβ2_0 (Ne.symm hb2)
        exact add_pos_of_pos_of_nonneg (pow_pos hb2_pos _) (mul_nonneg (sq_nonneg k) h1.le)
      · exact add_pos_of_nonneg_of_pos (pow_nonneg hβ2_0 _) (mul_pos (sq_pos_of_ne_zero hk) h1)
    rw [adamAsymptoticUpdate_def]
    exact hnum.div hden hden_pos.ne'

/-! ### Theorem 1: Asymptotic step-change update for standard Adam -/

/-- **Theorem 1**: Under `ε = 0`, `0 < g`, and
`β₁, β₂ ∈ [0, 1)`, as the pre-jump training horizon `t' → ∞`, standard Adam's per-coordinate
update at post-jump step `t` converges to
`(β₁^(t+1) + k * (1 - β₁^(t+1))) / √(β₂^(t+1) + k² * (1 - β₂^(t+1)))`. -/
theorem adam_stepChange_update_tendsto {ι : Type*} (cfg : Optimization.AdamParams)
    (heps : cfg.eps = 0) (hβ1_0 : 0 ≤ cfg.beta1) (hβ1_1 : cfg.beta1 < 1)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 < 1)
    {g : ℝ} (hg : 0 < g) (k : ℝ) (t : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    Tendsto
      (fun t' : ℕ ↦
        adamCoordinateUpdate cfg
          (Optimization.adamRollout cfg (stepChangeGrad g k t') (t' + t + 1)
            (Optimization.AdamState.init θ₀)) i)
      atTop (nhds (adamAsymptoticUpdate cfg.beta1 cfg.beta2 t k)) := by
  have hpre1 : Tendsto (fun t' : ℕ ↦ Real.sqrt (1 - cfg.beta2 ^ (t' + (t + 1)))) atTop (nhds 1) :=
    tendsto_sqrt_one_sub_pow_add cfg.beta2 hβ2_0 hβ2_1 (t + 1)
  have hpre2 : Tendsto (fun t' : ℕ ↦ 1 - cfg.beta1 ^ (t' + (t + 1))) atTop (nhds 1) :=
    tendsto_one_sub_pow_add cfg.beta1 hβ1_0 hβ1_1 (t + 1)
  have hpre :
      Tendsto
        (fun t' : ℕ ↦
          Real.sqrt (1 - cfg.beta2 ^ (t' + t + 1)) / (1 - cfg.beta1 ^ (t' + t + 1)))
        atTop (nhds 1) := by
    have hdiv := hpre1.div hpre2 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun t' ↦ ?_
    simp only [Pi.div_apply, Nat.add_assoc]
  have hlim := hpre.mul (tendsto_stepChange_ratio cfg.beta1 cfg.beta2 hβ1_0 hβ1_1 hβ2_0 hβ2_1 t k)
  rw [one_mul] at hlim
  refine hlim.congr fun t' ↦ ?_
  exact (adamCoordinateUpdate_stepChange_eq cfg heps hβ1_0 hβ1_1 hβ2_0 hβ2_1 hg k t' t θ₀ i).symm

/-! ### Large-`k` and large-`t` asymptotics for standard Adam -/

/-- Large-jump (`k → ∞`) limit of standard Adam's asymptotic step-change update at fixed post-jump
step `t`: converges to `(1 - β₁^(t+1)) / √(1 - β₂^(t+1))`. -/
theorem tendsto_adamAsymptoticUpdate_atTop_k (beta1 beta2 : ℝ)
    (hβ2_0 : 0 ≤ beta2) (hβ2_1 : beta2 < 1) (t : ℕ) :
    Tendsto (adamAsymptoticUpdate beta1 beta2 t) atTop
      (nhds ((1 - beta1 ^ (t + 1)) / Real.sqrt (1 - beta2 ^ (t + 1)))) := by
  have hd2 : 0 < 1 - beta2 ^ (t + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ2_0 hβ2_1 (Nat.succ_ne_zero t))
  have hinv : Tendsto (fun k : ℝ ↦ k⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hnum :
      Tendsto (fun k : ℝ ↦ beta1 ^ (t + 1) * k⁻¹ + (1 - beta1 ^ (t + 1))) atTop
        (nhds (1 - beta1 ^ (t + 1))) := by
    have h1 := (hinv.const_mul (beta1 ^ (t + 1))).add
      (tendsto_const_nhds (x := 1 - beta1 ^ (t + 1)))
    simpa using h1
  have hden :
      Tendsto
        (fun k : ℝ ↦ Real.sqrt (beta2 ^ (t + 1) * (k⁻¹) ^ 2 + (1 - beta2 ^ (t + 1))))
        atTop (nhds (Real.sqrt (1 - beta2 ^ (t + 1)))) := by
    have h2 := ((hinv.pow 2).const_mul (beta2 ^ (t + 1))).add
      (tendsto_const_nhds (x := 1 - beta2 ^ (t + 1)))
    have h2' :
        Tendsto (fun k : ℝ ↦ beta2 ^ (t + 1) * (k⁻¹) ^ 2 + (1 - beta2 ^ (t + 1))) atTop
          (nhds (1 - beta2 ^ (t + 1))) := by
      simpa using h2
    exact h2'.sqrt
  have hquot := hnum.div hden (Real.sqrt_pos.mpr hd2).ne'
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  simp only [Pi.div_apply, adamAsymptoticUpdate_def]
  have hrad_pos : 0 < beta2 ^ (t + 1) * (k⁻¹) ^ 2 + (1 - beta2 ^ (t + 1)) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (pow_nonneg hβ2_0 _) (sq_nonneg _)) hd2
  have hrad_eq :
      beta2 ^ (t + 1) + k ^ 2 * (1 - beta2 ^ (t + 1)) =
        k ^ 2 * (beta2 ^ (t + 1) * (k⁻¹) ^ 2 + (1 - beta2 ^ (t + 1))) := by
    field_simp [hk.ne']
  rw [hrad_eq, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  field_simp [hk.ne', (Real.sqrt_pos.mpr hrad_pos).ne']

/-- Immediately at the step change (`t = 0`), standard Adam's large-`k` update converges to
`(1 - β₁) / √(1 - β₂)`. -/
theorem tendsto_adamAsymptoticUpdate_atTop_k_zero (beta1 beta2 : ℝ)
    (hβ2_0 : 0 ≤ beta2) (hβ2_1 : beta2 < 1) :
    Tendsto (adamAsymptoticUpdate beta1 beta2 0) atTop
      (nhds ((1 - beta1) / Real.sqrt (1 - beta2))) := by
  simpa using tendsto_adamAsymptoticUpdate_atTop_k beta1 beta2 hβ2_0 hβ2_1 0

/-- For the standard Kingma–Ba hyperparameters `β₁ = 0.9` and `β₂ = 0.999`, the large-`k`
immediate Adam update `(1 - β₁) / √(1 - β₂)` equals `√10 > 3`. -/
theorem adamAsymptoticUpdate_default_large_k_t_zero :
    (1 - (9 / 10 : ℝ)) / Real.sqrt (1 - 999 / 1000) = Real.sqrt 10 ∧ (3 : ℝ) < Real.sqrt 10 := by
  refine ⟨?_, ?_⟩
  · have h1 : (1 - (9 / 10 : ℝ)) = 1 / 10 := by norm_num
    have h2 : (1 - (999 / 1000 : ℝ)) = 1 / 1000 := by norm_num
    rw [h1, h2]
    have hsq : Real.sqrt (1 / 1000 : ℝ) = Real.sqrt 10 / 100 := by
      rw [show (1 / 1000 : ℝ) = 10 * (1 / 100) ^ 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    have h10 : (10 : ℝ) = Real.sqrt 10 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    rw [hsq]
    calc
      (1 / 10 : ℝ) / (Real.sqrt 10 / 100) = 10 / Real.sqrt 10 := by ring
      _ = Real.sqrt 10 ^ 2 / Real.sqrt 10 := by rw [← h10]
      _ = Real.sqrt 10 := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne']
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Long-horizon (`t → ∞`) recovery of standard Adam's step-change update: for any fixed positive
jump factor `k > 0`, `adamAsymptoticUpdate β₁ β₂ t k → 1` as `t → ∞`. -/
theorem tendsto_adamAsymptoticUpdate_atTop_time (beta1 beta2 : ℝ)
    (hβ1_0 : 0 ≤ beta1) (hβ1_1 : beta1 < 1) (hβ2_0 : 0 ≤ beta2) (hβ2_1 : beta2 < 1)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℕ ↦ adamAsymptoticUpdate beta1 beta2 t k) atTop (nhds 1) := by
  have hb1 : Tendsto (fun t : ℕ ↦ beta1 ^ (t + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ1_0 hβ1_1).comp (tendsto_add_atTop_nat 1)
  have hb2 : Tendsto (fun t : ℕ ↦ beta2 ^ (t + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ2_0 hβ2_1).comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun t : ℕ ↦ beta1 ^ (t + 1) + k * (1 - beta1 ^ (t + 1))) atTop (nhds k) := by
    have h := hb1.add ((tendsto_const_nhds (x := (1 : ℝ)).sub hb1).const_mul k)
    simpa using h
  have hden :
      Tendsto (fun t : ℕ ↦ Real.sqrt (beta2 ^ (t + 1) + k ^ 2 * (1 - beta2 ^ (t + 1)))) atTop
        (nhds k) := by
    have h := (hb2.add ((tendsto_const_nhds (x := (1 : ℝ)).sub hb2).const_mul (k ^ 2))).sqrt
    simpa [Real.sqrt_sq hk.le] using h
  have hquot := hnum.div hden hk.ne'
  rw [div_self hk.ne'] at hquot
  exact hquot

/-! ### Equation (3) and update stability of Adam-Rel -/

/-- **Equation (3)**: Under `ε = 0`, `0 < g`, and `β₁, β₂ ∈ [0, 1)`, when
Adam's timestep counter is reset to `0` at the step change (`t = 0`), as `t' → ∞` the Adam-Rel
update at post-jump step `t` converges to `adamRelAsymptoticUpdate cfg.beta1 cfg.beta2 t k`. -/
theorem adamRel_stepChange_update_tendsto {ι : Type*} (cfg : Optimization.AdamParams)
    (heps : cfg.eps = 0) (hβ1_0 : 0 ≤ cfg.beta1) (hβ1_1 : cfg.beta1 < 1)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 < 1)
    {g : ℝ} (hg : 0 < g) (k : ℝ) (t : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    Tendsto
      (fun t' : ℕ ↦
        adamCoordinateUpdate cfg
          (Optimization.adamRollout cfg (fun _ _ _ ↦ k * g) (t + 1)
            (resetStep
              (Optimization.adamRollout cfg (fun _ _ _ ↦ g) t'
                (Optimization.AdamState.init θ₀)))) i)
      atTop (nhds (adamRelAsymptoticUpdate cfg.beta1 cfg.beta2 t k)) := by
  rw [adamRelAsymptoticUpdate_def]
  have hlim := (tendsto_stepChange_ratio cfg.beta1 cfg.beta2 hβ1_0 hβ1_1 hβ2_0 hβ2_1 t k).const_mul
    (Real.sqrt (1 - cfg.beta2 ^ (t + 1)) / (1 - cfg.beta1 ^ (t + 1)))
  refine hlim.congr fun t' ↦ ?_
  exact (adamRel_coordinateUpdate_stepChange_eq cfg heps hβ2_0 hβ2_1 hg k t' t θ₀ i).symm

/-- **Unit large-`k` limit of Adam-Rel**: For every post-jump step `t : ℕ` and all
`β₁, β₂ ∈ [0, 1)`, as `k → ∞`, `adamRelAsymptoticUpdate β₁ β₂ t k` converges to `1`. -/
theorem tendsto_adamRelAsymptoticUpdate_atTop_k (beta1 beta2 : ℝ)
    (hβ1_0 : 0 ≤ beta1) (hβ1_1 : beta1 < 1) (hβ2_0 : 0 ≤ beta2) (hβ2_1 : beta2 < 1) (t : ℕ) :
    Tendsto (adamRelAsymptoticUpdate beta1 beta2 t) atTop (nhds 1) := by
  have hd1 : 0 < 1 - beta1 ^ (t + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ1_0 hβ1_1 (Nat.succ_ne_zero t))
  have hd2 : 0 < 1 - beta2 ^ (t + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ2_0 hβ2_1 (Nat.succ_ne_zero t))
  have hlim := (tendsto_adamAsymptoticUpdate_atTop_k beta1 beta2 hβ2_0 hβ2_1 t).const_mul
    (Real.sqrt (1 - beta2 ^ (t + 1)) / (1 - beta1 ^ (t + 1)))
  have hcancel :
      (Real.sqrt (1 - beta2 ^ (t + 1)) / (1 - beta1 ^ (t + 1))) *
        ((1 - beta1 ^ (t + 1)) / Real.sqrt (1 - beta2 ^ (t + 1))) = 1 := by
    field_simp [hd1.ne', (Real.sqrt_pos.mpr hd2).ne']
  rw [hcancel] at hlim
  exact hlim

/-- Long-horizon (`t → ∞`) convergence of Adam-Rel's step-change update: for any fixed positive
jump factor `k > 0`, `adamRelAsymptoticUpdate β₁ β₂ t k → 1` as `t → ∞`. -/
theorem tendsto_adamRelAsymptoticUpdate_atTop_time (beta1 beta2 : ℝ)
    (hβ1_0 : 0 ≤ beta1) (hβ1_1 : beta1 < 1) (hβ2_0 : 0 ≤ beta2) (hβ2_1 : beta2 < 1)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℕ ↦ adamRelAsymptoticUpdate beta1 beta2 t k) atTop (nhds 1) := by
  have hb1 : Tendsto (fun t : ℕ ↦ beta1 ^ (t + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ1_0 hβ1_1).comp (tendsto_add_atTop_nat 1)
  have hb2 : Tendsto (fun t : ℕ ↦ beta2 ^ (t + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ2_0 hβ2_1).comp (tendsto_add_atTop_nat 1)
  have hpref :
      Tendsto (fun t : ℕ ↦ Real.sqrt (1 - beta2 ^ (t + 1)) / (1 - beta1 ^ (t + 1))) atTop
        (nhds 1) := by
    have hnum : Tendsto (fun t : ℕ ↦ Real.sqrt (1 - beta2 ^ (t + 1))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hb2).sqrt
    have hden : Tendsto (fun t : ℕ ↦ 1 - beta1 ^ (t + 1)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hb1
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun t ↦ Pi.div_apply _ _ t
  have hlim :=
    hpref.mul (tendsto_adamAsymptoticUpdate_atTop_time beta1 beta2 hβ1_0 hβ1_1 hβ2_0 hβ2_1 hk)
  simp only [adamRelAsymptoticUpdate_def]
  simpa using hlim

/-- **Uniform Cauchy–Schwarz update bound for Adam-Rel**: For all `β₁, β₂ ∈ (0, 1)`, every post-jump
step `t : ℕ`, and every jump factor `k : ℝ`, `|adamRelAsymptoticUpdate β₁ β₂ t k|` is bounded
above by `√(1 + ((1 - β₂^(t+1)) * β₁^(2(t+1))) / ((1 - β₁^(t+1))² * β₂^(t+1)))`. -/
theorem abs_adamRelAsymptoticUpdate_le (beta1 beta2 : ℝ)
    (hβ1_0 : 0 < beta1) (hβ1_1 : beta1 < 1) (hβ2_0 : 0 < beta2) (hβ2_1 : beta2 < 1)
    (t : ℕ) (k : ℝ) :
    |adamRelAsymptoticUpdate beta1 beta2 t k| ≤
      Real.sqrt (1 + ((1 - beta2 ^ (t + 1)) * beta1 ^ (2 * (t + 1))) /
        ((1 - beta1 ^ (t + 1)) ^ 2 * beta2 ^ (t + 1))) := by
  set a := 1 - beta1 ^ (t + 1)
  set b := 1 - beta2 ^ (t + 1)
  set c := beta1 ^ (t + 1)
  set d := beta2 ^ (t + 1)
  have ha : 0 < a := sub_pos.mpr (pow_lt_one₀ hβ1_0.le hβ1_1 (Nat.succ_ne_zero t))
  have hb : 0 < b := sub_pos.mpr (pow_lt_one₀ hβ2_0.le hβ2_1 (Nat.succ_ne_zero t))
  have hc : 0 < c := pow_pos hβ1_0 (t + 1)
  have hd : 0 < d := pow_pos hβ2_0 (t + 1)
  have hc_sq : c ^ 2 = beta1 ^ (2 * (t + 1)) := by
    simp only [c, ← pow_mul, Nat.mul_comm 2 (t + 1)]
  have hrad_pos : 0 < d + k ^ 2 * b := add_pos_of_pos_of_nonneg hd (mul_nonneg (sq_nonneg k) hb.le)
  rw [← hc_sq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [adamRelAsymptoticUpdate_def, adamAsymptoticUpdate_def]
  have hsq_eq :
      (Real.sqrt b / a * ((c + k * a) / Real.sqrt (d + k ^ 2 * b))) ^ 2 =
        (b * (c + k * a) ^ 2) / (a ^ 2 * (d + k ^ 2 * b)) := by
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hrad_pos.le]
    field_simp [ha.ne', hrad_pos.ne']
  rw [hsq_eq, div_le_iff₀ (mul_pos (sq_pos_of_pos ha) hrad_pos)]
  have hcs : b * d * (c + k * a) ^ 2 ≤ (a ^ 2 * d + c ^ 2 * b) * (d + k ^ 2 * b) := by
    have hdiff :
        (a ^ 2 * d + c ^ 2 * b) * (d + k ^ 2 * b) - b * d * (c + k * a) ^ 2 =
          (a * d - k * b * c) ^ 2 := by ring
    linarith [sq_nonneg (a * d - k * b * c)]
  have hfinal :
      d * (b * (c + k * a) ^ 2) ≤
        d * ((1 + b * c ^ 2 / (a ^ 2 * d)) * (a ^ 2 * (d + k ^ 2 * b))) := by
    have hrhs_simp :
        d * ((1 + b * c ^ 2 / (a ^ 2 * d)) * (a ^ 2 * (d + k ^ 2 * b))) =
          (a ^ 2 * d + c ^ 2 * b) * (d + k ^ 2 * b) := by
      field_simp [ha.ne', hd.ne']
    rw [hrhs_simp]
    linarith
  exact le_of_mul_le_mul_left hfinal hd

/-- Under Kingma–Ba defaults `β₁ = 0.9` and `β₂ = 0.999`, at `t = 0` the Adam-Rel asymptotic
update satisfies `|adamRelAsymptoticUpdate (9 / 10) (999 / 1000) 0 k| < 1.05` for every `k : ℝ`. -/
theorem abs_adamRelAsymptoticUpdate_default_t_zero_le (k : ℝ) :
    |adamRelAsymptoticUpdate (9 / 10) (999 / 1000) 0 k| < 105 / 100 := by
  refine lt_of_le_of_lt
    (abs_adamRelAsymptoticUpdate_le (9 / 10) (999 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 k) ?_
  rw [show (105 / 100 : ℝ) = Real.sqrt ((105 / 100) ^ 2) by
    rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### Stationary (`k = 1`) schedule reduction -/

/-- Under a stationary gradient (`k = 1`), standard Adam's asymptotic update equals `1` at every
step `t : ℕ`. -/
theorem adamAsymptoticUpdate_one (beta1 beta2 : ℝ) (t : ℕ) :
    adamAsymptoticUpdate beta1 beta2 t 1 = 1 := by
  have h1 : beta1 ^ (t + 1) + 1 * (1 - beta1 ^ (t + 1)) = 1 := by ring
  have h2 : beta2 ^ (t + 1) + 1 ^ 2 * (1 - beta2 ^ (t + 1)) = 1 := by ring
  rw [adamAsymptoticUpdate_def, h1, h2, Real.sqrt_one, div_one]

/-- **Learning-rate schedule reduction in the stationary (`k = 1`) regime**: When there is no jump
in gradient magnitude (`k = 1`), Adam-Rel's asymptotic update reduces to the bias-correction
schedule `√(1 - β₂^(t+1)) / (1 - β₁^(t+1))`. -/
theorem adamRelAsymptoticUpdate_one (beta1 beta2 : ℝ) (t : ℕ) :
    adamRelAsymptoticUpdate beta1 beta2 t 1 =
      Real.sqrt (1 - beta2 ^ (t + 1)) / (1 - beta1 ^ (t + 1)) := by
  rw [adamRelAsymptoticUpdate_def, adamAsymptoticUpdate_one beta1 beta2 t, mul_one]

/-- Whenever `1 - β₂^(t+1) < (1 - β₁^(t+1))²` with `β₁, β₂ ∈ [0, 1)`, Adam-Rel's stationary
(`k = 1`) multiplier `√(1 - β₂^(t+1)) / (1 - β₁^(t+1))` is strictly less than `1`. -/
theorem adamRelAsymptoticUpdate_one_lt_one (beta1 beta2 : ℝ)
    (hβ1_0 : 0 ≤ beta1) (hβ1_1 : beta1 < 1) (hβ2_0 : 0 ≤ beta2) (hβ2_1 : beta2 < 1) (t : ℕ)
    (hdom : 1 - beta2 ^ (t + 1) < (1 - beta1 ^ (t + 1)) ^ 2) :
    adamRelAsymptoticUpdate beta1 beta2 t 1 < 1 := by
  rw [adamRelAsymptoticUpdate_one beta1 beta2 t]
  have hd1 : 0 < 1 - beta1 ^ (t + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ1_0 hβ1_1 (Nat.succ_ne_zero t))
  have hd2 : 0 < 1 - beta2 ^ (t + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ2_0 hβ2_1 (Nat.succ_ne_zero t))
  rw [div_lt_one hd1, ← Real.sqrt_sq hd1.le]
  exact Real.sqrt_lt_sqrt hd2.le hdom

/-- Under Kingma–Ba defaults `β₁ = 0.9` and `β₂ = 0.999`, at `t = 0` in the stationary (`k = 1`)
regime, Adam-Rel's effective multiplier is `1 / √10 < 1`. -/
theorem adamRelAsymptoticUpdate_default_one_t_zero :
    adamRelAsymptoticUpdate (9 / 10) (999 / 1000) 0 1 = 1 / Real.sqrt 10 ∧
      adamRelAsymptoticUpdate (9 / 10) (999 / 1000) 0 1 < 1 := by
  refine ⟨?_, ?_⟩
  · rw [adamRelAsymptoticUpdate_one]
    have h1 : (1 - (9 / 10 : ℝ) ^ 1) = 1 / 10 := by norm_num
    have h2 : (1 - (999 / 1000 : ℝ) ^ 1) = 1 / 1000 := by norm_num
    rw [h1, h2]
    have hsq : Real.sqrt (1 / 1000 : ℝ) = Real.sqrt 10 / 100 := by
      rw [show (1 / 1000 : ℝ) = 10 * (1 / 100) ^ 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    have h10 : (10 : ℝ) = Real.sqrt 10 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    rw [hsq]
    calc
      (Real.sqrt 10 / 100) / (1 / 10 : ℝ) = Real.sqrt 10 / 10 := by ring
      _ = Real.sqrt 10 / Real.sqrt 10 ^ 2 := by rw [← h10]
      _ = 1 / Real.sqrt 10 := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne']
  · exact adamRelAsymptoticUpdate_one_lt_one (9 / 10) (999 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 (by norm_num)

/-! ### Non-vacuity witness on `Fin 2 → ℝ` -/

/-- Intended-domain non-vacuity witness on `Fin 2 → ℝ` with Kingma–Ba decay rates (`β₁ = 0.9`,
`β₂ = 0.999`, `ε = 0`), pre-jump gradient `g = 1`, and jump factor `k = 1000`: both Theorem 1
and Equation (3) hold jointly, while Adam's large-`k` immediate update exceeds `3` and Adam-Rel's
immediate update stays strictly below `1.05`. -/
theorem exists_nonstationary_stepChange_regime :
    ∃ (cfg : Optimization.AdamParams) (g k : ℝ) (θ₀ : Fin 2 → ℝ) (i : Fin 2),
      cfg.eps = 0 ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧
      0 < g ∧ 1 < k ∧
      Tendsto
        (fun t' : ℕ ↦
          adamCoordinateUpdate cfg
            (Optimization.adamRollout cfg (stepChangeGrad g k t') (t' + 1)
              (Optimization.AdamState.init θ₀)) i)
        atTop (nhds (adamAsymptoticUpdate cfg.beta1 cfg.beta2 0 k)) ∧
      Tendsto
        (fun t' : ℕ ↦
          adamCoordinateUpdate cfg
            (Optimization.adamRollout cfg (fun _ _ _ ↦ k * g) 1
              (resetStep
                (Optimization.adamRollout cfg (fun _ _ _ ↦ g) t'
                  (Optimization.AdamState.init θ₀)))) i)
        atTop (nhds (adamRelAsymptoticUpdate cfg.beta1 cfg.beta2 0 k)) ∧
      3 < (1 - cfg.beta1) / Real.sqrt (1 - cfg.beta2) ∧
      |adamRelAsymptoticUpdate cfg.beta1 cfg.beta2 0 k| < 105 / 100 := by
  let cfg : Optimization.AdamParams :=
    { lr := 1 / 1000, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 0 }
  refine ⟨cfg, 1, 1000, ![1, -2], 0, rfl, by norm_num [cfg], by norm_num [cfg],
    by norm_num [cfg], by norm_num [cfg], by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simpa using adam_stepChange_update_tendsto cfg rfl (by norm_num [cfg]) (by norm_num [cfg])
      (by norm_num [cfg]) (by norm_num [cfg]) zero_lt_one 1000 0 ![1, -2] 0
  · simpa using adamRel_stepChange_update_tendsto cfg rfl (by norm_num [cfg]) (by norm_num [cfg])
      (by norm_num [cfg]) (by norm_num [cfg]) zero_lt_one 1000 0 ![1, -2] 0
  · rw [show (1 - cfg.beta1) / Real.sqrt (1 - cfg.beta2) = Real.sqrt 10 from
      adamAsymptoticUpdate_default_large_k_t_zero.1]
    exact adamAsymptoticUpdate_default_large_k_t_zero.2
  · exact abs_adamRelAsymptoticUpdate_default_t_zero_le 1000

end Papers.arxiv_2412_17113
