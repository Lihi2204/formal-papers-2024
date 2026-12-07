module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Deng, Zhen-hua Jiang, Omar K. Matar,
   Chao Yan, "On the convection boundedness of numerical schemes across discontinuities",
   arXiv:2411.06152, https://arxiv.org/abs/2411.06152v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06152.TENODefs

/-!
# Convection Boundedness Evaluation of Fifth-Order TENO Schemes

Formalization of the fifth-order Targeted Essentially Non-Oscillatory (TENO5) evaluation in
Section 3.2 of Xi Deng, Zhen-hua Jiang, Omar K. Matar, and Chao Yan, *"On the convection
boundedness of numerical schemes across discontinuities"* (`arXiv:2411.06152v1`), building on
`Papers.arxiv_2411_06152.TENODefs`:

1. **Evaluation of TENO5 with $C_T = 10^{-7}$**: proof that $\mathrm{teno5NVD}(10^{-7}, 21/25) =
   1058/1000 > 1$ (`teno5_ct7_violates_top`), yielding a discrete overshoot on
   `isolatedDiscontinuityProfile 0 (21 / 25) 1 0` for every Courant number $c \in (0, 1)$
   (`teno5_ct7_discrete_overshoot_all_cfl`, including $c = 1/10$), global NVD comparison
   `teno5NVD_ct5_le_ct7`, global CFL $c = 3/10$ boundedness `teno5NVD_ct5_cfl03`, and the global
   CFL comparison `teno5_ct7_stricter_cfl_than_ct5` proving that $C_T = 10^{-7}$ requires a
   strictly stricter CFL condition over $t \in (0, 1)$ than $C_T = 10^{-5}$.
2. **Counterexamples and repaired cut-off threshold for $C_T = 10^{-5}$**: explicit rational
   counterexamples showing that $C_T = 10^{-5}$ violates both the $\mathrm{CFL} = 0.5$ bound at
   $\tilde{\phi}_i = 1/5$ (`teno5_ct5_violates_cfl05`) and the upper bound
   $\tilde{\phi}_{i+1/2} \le 1$ at $\tilde{\phi}_i = 39/50$ for all $c \in (0, 1)$
   (`teno5_ct5_violates_top`), together with the repaired upper-bound theorem
   `teno5NVD_le_one_of_le_cutoff` proving $\mathrm{teno5NVD}(C_T, t) \le 1$ for all
   $t \in (0, 1)$ whenever $10^{-4} \le C_T \le 1/3$ (and concretely for $C_T = 10^{-4}$).

## Main declarations

- `Papers.arxiv_2411_06152`: `teno5_ct7_violates_top`, `teno5_ct7_discrete_overshoot_step`,
  `teno5_ct7_discrete_overshoot_all_cfl`, `teno5_ct7_discrete_overshoot_cfl01`,
  `teno5_ct7_cfl03_pointwise`, `teno5NVD_ct5_le_ct7`, `teno5NVD_ct5_cfl03`,
  `teno5_ct7_stricter_cfl_than_ct5`, `teno5_ct5_cfl05_nvd`, `teno5_ct5_violates_cfl05`,
  `teno5_ct5_top_nvd`, `teno5_ct5_violates_top`, `one_add_teno5NVDTau_div_smoothness2`,
  `teno5NVDChi_zero_lt`, `teno5NVDChi_one_lt`, `teno5NVD_le_one_of_le_cutoff`,
  `teno5NVD_ct4_le_one`, `teno5Recon_normalisedInterfaceVal_le_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.06152v1`), Section 3.2.

## Formalization Notes

In Section 3.2 of `main.tex` (`arXiv:2411.06152v1`), the NVD curve
for TENO5 with cut-off parameter $C_T = 10^{-5}$ is sampled at 100 uniform points in $(0, 1)$, and
the text concludes that TENO5 with $C_T = 10^{-5}$ is convection bounded at $\mathrm{CFL} = 0.5$
while avoiding violations of $\tilde{\phi}_{i+1/2} \le 1$. Both conclusions admit exact rational
counterexamples:
1. At $\tilde{\phi}_i = 1/5$, the active stencil set for $C_T = 10^{-5}$ is $\delta = (1, 1, 0)$,
   yielding $\tilde{\phi}_{i+1/2} = 101/210 > 2/5 = \frac{1}{0.5}\tilde{\phi}_i$ and a discrete
   undershoot $\bar{\phi}_0^{n+1} = -17/420 < 0$ at $c = 1/2$ (`teno5_ct5_violates_cfl05`).
2. At $\tilde{\phi}_i = 39/50$, the active stencil set for $C_T = 10^{-5}$ is $\delta = (1, 1, 1)$,
   yielding $\tilde{\phi}_{i+1/2} = 1011/1000 > 1$ and a discrete overshoot
   $\bar{\phi}_1^{n+1} = 1 + (11/1000)c > 1$ for every Courant number $c \in (0, 1)$
   (`teno5_ct5_violates_top`).
3. Increasing the cut-off parameter to $10^{-4} \le C_T \le 1/3$ (above the exact transition
   threshold $\chi_0(36/47) \approx 3.17 \times 10^{-5}$) restores $\tilde{\phi}_{i+1/2} \le 1$
   across all $\tilde{\phi}_i \in (0, 1)$ (`teno5NVD_le_one_of_le_cutoff`).
-/

public section

namespace Papers.arxiv_2411_06152


/-! ### 3. Evaluation of TENO5 with Cut-Off $C_T = 10^{-7}$ -/

section TENO5Cutoff1e7

private lemma teno5NVDDelta_eq_triple {cT t d0 d1 d2 : ℝ}
    (h0 : teno5NVDDelta cT t 0 = d0) (h1 : teno5NVDDelta cT t 1 = d1)
    (h2 : teno5NVDDelta cT t 2 = d2) :
    teno5NVDDelta cT t = ![d0, d1, d2] := by
  ext k
  fin_cases k <;> simp [h0, h1, h2]

private lemma teno5NVDChi_eval_eq (t : ℝ) (k : Fin 3) :
    teno5NVDChi t k =
      (1 + (10 / 3 : ℝ) * |2 * t - 1| / teno5NVDSmoothness t k) ^ 6 /
        ((1 + (10 / 3 : ℝ) * |2 * t - 1| / ((10 / 3 : ℝ) * t ^ 2)) ^ 6 +
         (1 + (10 / 3 : ℝ) * |2 * t - 1| / ((13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4)) ^ 6 +
         (1 + (10 / 3 : ℝ) * |2 * t - 1| / ((10 / 3 : ℝ) * (1 - t) ^ 2)) ^ 6) := by
  rw [teno5NVDChi_def, Fin.sum_univ_three]
  simp only [teno5NVDGamma_def, teno5NVDTau_def, teno5NVDSmoothness_zero,
    teno5NVDSmoothness_one, teno5NVDSmoothness_two]

private lemma teno5Smoothness_eq_of_vals {φ : ℤ → ℝ} {i : ℤ} {vm2 vm1 v0 v1 v2 : ℝ}
    (hm2 : φ (i - 2) = vm2) (hm1 : φ (i - 1) = vm1) (h0 : φ i = v0)
    (h1 : φ (i + 1) = v1) (h2 : φ (i + 2) = v2) :
    teno5Smoothness φ i 0 =
      (13 / 12 : ℝ) * (vm2 - 2 * vm1 + v0) ^ 2 + (1 / 4 : ℝ) * (vm2 - 4 * vm1 + 3 * v0) ^ 2 ∧
    teno5Smoothness φ i 1 =
      (13 / 12 : ℝ) * (vm1 - 2 * v0 + v1) ^ 2 + (1 / 4 : ℝ) * (vm1 - v1) ^ 2 ∧
    teno5Smoothness φ i 2 =
      (13 / 12 : ℝ) * (v0 - 2 * v1 + v2) ^ 2 + (1 / 4 : ℝ) * (3 * v0 - 4 * v1 + v2) ^ 2 :=
  ⟨by rw [teno5Smoothness_zero, hm2, hm1, h0],
   by rw [teno5Smoothness_one, hm1, h0, h1],
   by rw [teno5Smoothness_two, h0, h1, h2]⟩

private lemma teno5StencilRecon_eq_of_vals {φ : ℤ → ℝ} {i : ℤ} {vm2 vm1 v0 v1 v2 : ℝ}
    (hm2 : φ (i - 2) = vm2) (hm1 : φ (i - 1) = vm1) (h0 : φ i = v0)
    (h1 : φ (i + 1) = v1) (h2 : φ (i + 2) = v2) :
    teno5StencilRecon φ i 0 = (1 / 3 : ℝ) * vm2 - (7 / 6 : ℝ) * vm1 + (11 / 6 : ℝ) * v0 ∧
    teno5StencilRecon φ i 1 = -(1 / 6 : ℝ) * vm1 + (5 / 6 : ℝ) * v0 + (1 / 3 : ℝ) * v1 ∧
    teno5StencilRecon φ i 2 = (1 / 3 : ℝ) * v0 + (5 / 6 : ℝ) * v1 - (1 / 6 : ℝ) * v2 :=
  ⟨by rw [teno5StencilRecon_zero, hm2, hm1, h0],
   by rw [teno5StencilRecon_one, hm1, h0, h1],
   by rw [teno5StencilRecon_two, h0, h1, h2]⟩

private lemma teno5Chi_eval_of_sm {C : ℝ} {q : ℕ} {ε : ℝ} {φ : ℤ → ℝ} {i : ℤ}
    {s0 s1 s2 : ℝ} (h0 : teno5Smoothness φ i 0 = s0) (h1 : teno5Smoothness φ i 1 = s1)
    (h2 : teno5Smoothness φ i 2 = s2) (k : Fin 3) :
    teno5Chi C q ε φ i k =
      (C + |s0 - s2| / (teno5Smoothness φ i k + ε)) ^ q /
        ((C + |s0 - s2| / (s0 + ε)) ^ q + (C + |s0 - s2| / (s1 + ε)) ^ q +
         (C + |s0 - s2| / (s2 + ε)) ^ q) := by
  rw [teno5Chi_def, Fin.sum_univ_three]
  simp only [teno5Gamma_def, teno5Tau_def, h0, h1, h2]

private lemma teno5Recon_eq_of_deltas {C : ℝ} {q : ℕ} {cT ε : ℝ} {φ : ℤ → ℝ} {i : ℤ}
    {d0 d1 d2 : ℝ}
    (h0 : teno5Delta cT (teno5Chi C q ε φ i) 0 = d0)
    (h1 : teno5Delta cT (teno5Chi C q ε φ i) 1 = d1)
    (h2 : teno5Delta cT (teno5Chi C q ε φ i) 2 = d2) :
    teno5Recon C q cT ε φ i =
      ((1 / 10 : ℝ) * d0 * teno5StencilRecon φ i 0 +
        (6 / 10 : ℝ) * d1 * teno5StencilRecon φ i 1 +
        (3 / 10 : ℝ) * d2 * teno5StencilRecon φ i 2) /
        ((1 / 10 : ℝ) * d0 + (6 / 10 : ℝ) * d1 + (3 / 10 : ℝ) * d2) := by
  rw [teno5Recon_def, Fin.sum_univ_three]
  simp only [teno5Weights_def, Fin.sum_univ_three, h0, h1, h2, teno5IdealWeights_zero,
    teno5IdealWeights_one, teno5IdealWeights_two]
  ring

/-- At $C_T = 10^{-7}$ and $\tilde{\phi}_i = 21/25$, all three TENO5 stencils remain active
(`δ = (1, 1, 1)`) and $\mathrm{teno5NVD}(10^{-7}, 21/25) = 1058/1000 > 1$, violating the NVD
upper bound $\tilde{\phi}_{i+1/2} \le 1$. -/
theorem teno5_ct7_violates_top :
    teno5NVDDelta (1 / 10 ^ 7) (21 / 25) = ![1, 1, 1] ∧
      teno5NVD (1 / 10 ^ 7) (21 / 25) = 1058 / 1000 ∧
      1 < teno5NVD (1 / 10 ^ 7) (21 / 25) := by
  have hd0 : teno5NVDDelta (1 / 10 ^ 7) (21 / 25) 0 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd1 : teno5NVDDelta (1 / 10 ^ 7) (21 / 25) 1 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd2 : teno5NVDDelta (1 / 10 ^ 7) (21 / 25) 2 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hnvd : teno5NVD (1 / 10 ^ 7) (21 / 25) = 1058 / 1000 := by
    rw [teno5NVD_eq_of_delta_111 hd0 hd1 hd2]
    norm_num
  refine ⟨teno5NVDDelta_eq_triple hd0 hd1 hd2, hnvd, ?_⟩
  rw [hnvd]
  norm_num

private lemma teno5Gamma_lt_64_of_tau_eq {φ : ℤ → ℝ} {i : ℤ} {k : Fin 3}
    (htau : teno5Tau φ i = teno5Smoothness φ i k) :
    teno5Gamma 1 6 (1 / 10 ^ 6) φ i k < 64 := by
  rw [teno5Gamma_def, htau]
  have hnonneg := teno5Smoothness_nonneg φ i k
  have hdiv : teno5Smoothness φ i k / (teno5Smoothness φ i k + 1 / 10 ^ 6) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  calc (1 + teno5Smoothness φ i k / (teno5Smoothness φ i k + 1 / 10 ^ 6)) ^ 6
      < (1 + 1 : ℝ) ^ 6 := pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    _ = 64 := by norm_num

private lemma teno5Chi_lt_of_bound {φ : ℤ → ℝ} {i : ℤ} {k : Fin 3} {num den cT : ℝ}
    (hnum : teno5Gamma 1 6 (1 / 10 ^ 6) φ i k < num) (hnum_pos : 0 < num)
    (hden : den < ∑ l : Fin 3, teno5Gamma 1 6 (1 / 10 ^ 6) φ i l) (hden_pos : 0 < den)
    (hfrac : num / den < cT) :
    teno5Chi 1 6 (1 / 10 ^ 6) φ i k < cT := by
  rw [teno5Chi_def]
  calc teno5Gamma 1 6 (1 / 10 ^ 6) φ i k / ∑ l : Fin 3, teno5Gamma 1 6 (1 / 10 ^ 6) φ i l
      < num / ∑ l : Fin 3, teno5Gamma 1 6 (1 / 10 ^ 6) φ i l :=
        div_lt_div_of_pos_right hnum (lt_trans hden_pos hden)
    _ < num / den := div_lt_div_of_pos_left hnum_pos hden_pos hden
    _ < cT := hfrac

private lemma teno5Recon_one_two_of_vals {φ : ℤ → ℝ} {t cT : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 22 / 25)
    (hcT0 : 1 / 10 ^ 7 ≤ cT) (hcT1 : cT ≤ 1 / 3) (hm1 : φ (-1) = 0) (h0 : φ 0 = t)
    (h1 : φ 1 = 1) (h2 : φ 2 = 1) (h3 : φ 3 = 1) (h4 : φ 4 = 1) :
    teno5Recon 1 6 cT (1 / 10 ^ 6) φ 1 = 1 ∧ teno5Recon 1 6 cT (1 / 10 ^ 6) φ 2 = 1 := by
  obtain ⟨h1_sm0, h1_sm1, h1_sm2⟩ :=
    teno5Smoothness_eq_of_vals (i := 1) hm1 h0 h1 h2 h3
  have h1_sm2' : teno5Smoothness φ 1 2 = 0 := by rw [h1_sm2]; norm_num
  have h1_tau : teno5Tau φ 1 = teno5Smoothness φ 1 0 := by
    rw [teno5Tau_def, h1_sm2', sub_zero, abs_of_nonneg (teno5Smoothness_nonneg φ 1 0)]
  have h1_gam0_pos : 0 < teno5Gamma 1 6 (1 / 10 ^ 6) φ 1 0 :=
    teno5Gamma_pos zero_lt_one 6 (by norm_num) φ 1 0 (Or.inl (by norm_num))
  have h1_gam1_pos : 0 < teno5Gamma 1 6 (1 / 10 ^ 6) φ 1 1 :=
    teno5Gamma_pos zero_lt_one 6 (by norm_num) φ 1 1 (Or.inl (by norm_num))
  have h1_sm0_ge : (1 / 8 : ℝ) ≤ teno5Smoothness φ 1 0 := by
    rw [h1_sm0]; nlinarith [sq_nonneg (50 * t - 31 : ℝ)]
  have h1_gam2_gt : (125001 : ℝ) ^ 6 ≤ teno5Gamma 1 6 (1 / 10 ^ 6) φ 1 2 := by
    rw [teno5Gamma_def, h1_tau, h1_sm2', zero_add]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 6
  have h1_sum_gt : (125001 : ℝ) ^ 6 < ∑ l : Fin 3, teno5Gamma 1 6 (1 / 10 ^ 6) φ 1 l := by
    rw [Fin.sum_univ_three]
    linarith only [h1_gam0_pos, h1_gam1_pos, h1_gam2_gt]
  have h1_chi0 : teno5Chi 1 6 (1 / 10 ^ 6) φ 1 0 < cT :=
    teno5Chi_lt_of_bound (teno5Gamma_lt_64_of_tau_eq h1_tau) (by norm_num) h1_sum_gt
      (by positivity) (lt_of_lt_of_le (by norm_num) hcT0)
  have h1_chi1 : teno5Chi 1 6 (1 / 10 ^ 6) φ 1 1 < cT := by
    have hsm0_nonneg := teno5Smoothness_nonneg φ 1 0
    have hsm1_nonneg := teno5Smoothness_nonneg φ 1 1
    have hsm0_le : teno5Smoothness φ 1 0 ≤ 12 := by rw [h1_sm0]; nlinarith
    have hsm1_ge : (12 / 625 : ℝ) ≤ teno5Smoothness φ 1 1 := by rw [h1_sm1]; nlinarith
    have hgam1_lt : teno5Gamma 1 6 (1 / 10 ^ 6) φ 1 1 < 626 ^ 6 := by
      rw [teno5Gamma_def, h1_tau]
      have hdiv : teno5Smoothness φ 1 0 / (teno5Smoothness φ 1 1 + 1 / 10 ^ 6) < 625 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      have hnonneg :
          0 ≤ 1 + teno5Smoothness φ 1 0 / (teno5Smoothness φ 1 1 + 1 / 10 ^ 6) := by
        linarith [div_nonneg hsm0_nonneg (by linarith : 0 ≤ teno5Smoothness φ 1 1 + 1 / 10 ^ 6)]
      exact pow_lt_pow_left₀ (by linarith) hnonneg (by decide)
    exact teno5Chi_lt_of_bound hgam1_lt (by positivity) h1_sum_gt (by positivity)
      (lt_of_lt_of_le (by norm_num) hcT0)
  have h1_chi2 : cT ≤ teno5Chi 1 6 (1 / 10 ^ 6) φ 1 2 := by
    have hsum1 : ∑ k : Fin 3, teno5Chi 1 6 (1 / 10 ^ 6) φ 1 k = 1 :=
      sum_teno5Chi_eq_one zero_lt_one 6 (by norm_num) φ 1 (Or.inl (by norm_num))
    rw [Fin.sum_univ_three] at hsum1
    linarith only [hsum1, h1_chi0, h1_chi1, hcT1]
  obtain ⟨_, _, h1_st2⟩ := teno5StencilRecon_eq_of_vals (i := 1) hm1 h0 h1 h2 h3
  have hR1 : teno5Recon 1 6 cT (1 / 10 ^ 6) φ 1 = 1 := by
    rw [teno5Recon_eq_of_deltas (teno5Delta_eq_zero_iff.mpr h1_chi0)
      (teno5Delta_eq_zero_iff.mpr h1_chi1) (teno5Delta_eq_one_iff.mpr h1_chi2), h1_st2]
    ring
  obtain ⟨h2_sm0, h2_sm1, h2_sm2⟩ :=
    teno5Smoothness_eq_of_vals (i := 2) h0 h1 h2 h3 h4
  have h2_sm1' : teno5Smoothness φ 2 1 = 0 := by rw [h2_sm1]; norm_num
  have h2_sm2' : teno5Smoothness φ 2 2 = 0 := by rw [h2_sm2]; norm_num
  have h2_gam_eq : teno5Gamma 1 6 (1 / 10 ^ 6) φ 2 1 = teno5Gamma 1 6 (1 / 10 ^ 6) φ 2 2 := by
    rw [teno5Gamma_def, teno5Gamma_def, h2_sm1', h2_sm2']
  have h2_chi_eq : teno5Chi 1 6 (1 / 10 ^ 6) φ 2 1 = teno5Chi 1 6 (1 / 10 ^ 6) φ 2 2 := by
    rw [teno5Chi_def, teno5Chi_def, h2_gam_eq]
  have h2_tau : teno5Tau φ 2 = teno5Smoothness φ 2 0 := by
    rw [teno5Tau_def, h2_sm2', sub_zero, abs_of_nonneg (teno5Smoothness_nonneg φ 2 0)]
  have h2_gam0_pos : 0 < teno5Gamma 1 6 (1 / 10 ^ 6) φ 2 0 :=
    teno5Gamma_pos zero_lt_one 6 (by norm_num) φ 2 0 (Or.inl (by norm_num))
  have h2_sum_gt : (19201 : ℝ) ^ 6 < ∑ l : Fin 3, teno5Gamma 1 6 (1 / 10 ^ 6) φ 2 l := by
    have h2_gam2_gt : (19201 : ℝ) ^ 6 ≤ teno5Gamma 1 6 (1 / 10 ^ 6) φ 2 2 := by
      rw [teno5Gamma_def, h2_tau, h2_sm2', zero_add]
      have hsm0_ge : (12 / 625 : ℝ) ≤ teno5Smoothness φ 2 0 := by rw [h2_sm0]; nlinarith
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 6
    rw [Fin.sum_univ_three, h2_gam_eq]
    linarith only [h2_gam0_pos, h2_gam2_gt]
  have h2_chi0 : teno5Chi 1 6 (1 / 10 ^ 6) φ 2 0 < cT :=
    teno5Chi_lt_of_bound (teno5Gamma_lt_64_of_tau_eq h2_tau) (by norm_num) h2_sum_gt
      (by positivity) (lt_of_lt_of_le (by norm_num) hcT0)
  have h2_chi2 : cT ≤ teno5Chi 1 6 (1 / 10 ^ 6) φ 2 2 := by
    have hsum2 : ∑ k : Fin 3, teno5Chi 1 6 (1 / 10 ^ 6) φ 2 k = 1 :=
      sum_teno5Chi_eq_one zero_lt_one 6 (by norm_num) φ 2 (Or.inl (by norm_num))
    rw [Fin.sum_univ_three, h2_chi_eq] at hsum2
    linarith only [hsum2, h2_chi0, hcT1]
  obtain ⟨_, h2_st1, h2_st2⟩ := teno5StencilRecon_eq_of_vals (i := 2) h0 h1 h2 h3 h4
  have hR2 : teno5Recon 1 6 cT (1 / 10 ^ 6) φ 2 = 1 := by
    rw [teno5Recon_eq_of_deltas (teno5Delta_eq_zero_iff.mpr h2_chi0)
      (teno5Delta_eq_one_iff.mpr (h2_chi_eq ▸ h2_chi2))
      (teno5Delta_eq_one_iff.mpr h2_chi2), h2_st1, h2_st2]
    ring
  exact ⟨hR1, hR2⟩

private lemma teno5_overshoot_step_of_isolated {cT t r0 : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 22 / 25)
    (hcT0 : 1 / 10 ^ 7 ≤ cT) (hcT1 : cT ≤ 1 / 3)
    (hR0 : teno5Recon 1 6 cT (1 / 10 ^ 6) (isolatedDiscontinuityProfile 0 t 1 0) 0 = r0)
    (c : ℝ) :
    advectionSchemeStep c (teno5Recon 1 6 cT (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 t 1 0) 1 = 1 + (r0 - 1) * c ∧
      advectionSchemeStep c (teno5Recon 1 6 cT (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 t 1 0) 2 = 1 := by
  obtain ⟨hR1, hR2⟩ := teno5Recon_one_two_of_vals ht0 ht1 hcT0 hcT1
    (isolatedDiscontinuityProfile_of_le 0 t 1 le_rfl)
    (isolatedDiscontinuityProfile_self 0 t 1 0)
    (isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl)
    (isolatedDiscontinuityProfile_of_ge 0 t 1 (by decide))
    (isolatedDiscontinuityProfile_of_ge 0 t 1 (by decide))
    (isolatedDiscontinuityProfile_of_ge 0 t 1 (by decide))
  have h1 : isolatedDiscontinuityProfile 0 t 1 0 1 = 1 :=
    isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl
  have h2 : isolatedDiscontinuityProfile 0 t 1 0 2 = 1 :=
    isolatedDiscontinuityProfile_of_ge 0 t 1 (by decide)
  have h11 : (1 : ℤ) - 1 = 0 := by omega
  have h21 : (2 : ℤ) - 1 = 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [advectionSchemeStep_def, advectionStep_def, h1, h11, hR1, hR0]; ring
  · rw [advectionSchemeStep_def, advectionStep_def, h2, h21, hR2, hR1]; ring

/-- Exact updated cell values at cells `1` and `2` for TENO5 with $C_T = 10^{-7}$ and
$\varepsilon = 10^{-6}$ on `isolatedDiscontinuityProfile 0 (21 / 25) 1 0`. -/
theorem teno5_ct7_discrete_overshoot_step (c : ℝ) :
    advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (21 / 25) 1 0) 1 = 1 + (29 / 500) * c ∧
      advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (21 / 25) 1 0) 2 = 1 := by
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (21 / 25) 1 0
  have hm2 : φ (-2) = 0 := isolatedDiscontinuityProfile_of_le 0 (21 / 25) 1 (by decide)
  have hm1 : φ (-1) = 0 := isolatedDiscontinuityProfile_of_le 0 (21 / 25) 1 le_rfl
  have h0 : φ 0 = 21 / 25 := isolatedDiscontinuityProfile_self 0 (21 / 25) 1 0
  have h1 : φ 1 = 1 := isolatedDiscontinuityProfile_of_ge 0 (21 / 25) 1 le_rfl
  have h2 : φ 2 = 1 := isolatedDiscontinuityProfile_of_ge 0 (21 / 25) 1 (by decide)
  obtain ⟨hsm0, hsm1, hsm2⟩ := teno5Smoothness_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have hd0 : teno5Delta (1 / 10 ^ 7) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 0 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm0]; norm_num)
  have hd1 : teno5Delta (1 / 10 ^ 7) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 1 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm1]; norm_num)
  have hd2 : teno5Delta (1 / 10 ^ 7) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 2 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm2]; norm_num)
  obtain ⟨hst0, hst1, hst2⟩ := teno5StencilRecon_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have hR0 : teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6) φ 0 = 529 / 500 := by
    rw [teno5Recon_eq_of_deltas hd0 hd1 hd2, hst0, hst1, hst2]
    norm_num
  have hstep := teno5_overshoot_step_of_isolated
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR0 c
  have hcoeff : ((529 / 500 : ℝ) - 1) = 29 / 500 := by norm_num
  rwa [hcoeff] at hstep

/-- For every Courant number $c \in (0, 1)$, TENO5 with $C_T = 10^{-7}$ and $\varepsilon = 10^{-6}$
violates the convection boundedness criterion across `isolatedDiscontinuityProfile 0 (21 / 25) 1 0`
because cell `1` overshoots cell `2`. -/
theorem teno5_ct7_discrete_overshoot_all_cfl {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (21 / 25) 1 0)
        (advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (21 / 25) 1 0)) 0 := by
  intro hcb
  obtain ⟨hstep1, hstep2⟩ := teno5_ct7_discrete_overshoot_step c
  have hle :
      advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (21 / 25) 1 0) 1 ≤
      advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (21 / 25) 1 0) 2 := by
    simpa using hcb.2.2.2.1
  rw [hstep1, hstep2] at hle
  linarith [hc.1]

/-- Concrete witness at $c = 1/10$: reducing the Courant number to $0.1$ does not eliminate the
overshoot for TENO5 with $C_T = 10^{-7}$. -/
theorem teno5_ct7_discrete_overshoot_cfl01 :
    ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (21 / 25) 1 0)
        (advectionSchemeStep (1 / 10) (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (21 / 25) 1 0)) 0 :=
  teno5_ct7_discrete_overshoot_all_cfl (by constructor <;> norm_num)

/-- At $\tilde{\phi}_i = 3/25$ and $c = 3/10$, TENO5 with $C_T = 10^{-7}$ activates
$\delta = (1, 1, 0)$ and violates $\tilde{\phi}_{i+1/2} \le \frac{1}{c}\tilde{\phi}_i$
($141/350 > 2/5$), whereas $C_T = 10^{-5}$ activates $\delta = (1, 0, 0)$ and satisfies
$11/50 \le 2/5$. -/
theorem teno5_ct7_cfl03_pointwise :
    teno5NVDDelta (1 / 10 ^ 7) (3 / 25) = ![1, 1, 0] ∧
      teno5NVD (1 / 10 ^ 7) (3 / 25) = 141 / 350 ∧
      (1 / (3 / 10 : ℝ)) * (3 / 25) < teno5NVD (1 / 10 ^ 7) (3 / 25) ∧
      teno5NVDDelta (1 / 10 ^ 5) (3 / 25) = ![1, 0, 0] ∧
      teno5NVD (1 / 10 ^ 5) (3 / 25) = 11 / 50 ∧
      teno5NVD (1 / 10 ^ 5) (3 / 25) ≤ (1 / (3 / 10 : ℝ)) * (3 / 25) := by
  have hd7_0 : teno5NVDDelta (1 / 10 ^ 7) (3 / 25) 0 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd7_1 : teno5NVDDelta (1 / 10 ^ 7) (3 / 25) 1 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd7_2 : teno5NVDDelta (1 / 10 ^ 7) (3 / 25) 2 = 0 :=
    teno5NVDDelta_eq_zero_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd5_0 : teno5NVDDelta (1 / 10 ^ 5) (3 / 25) 0 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd5_1 : teno5NVDDelta (1 / 10 ^ 5) (3 / 25) 1 = 0 :=
    teno5NVDDelta_eq_zero_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd5_2 : teno5NVDDelta (1 / 10 ^ 5) (3 / 25) 2 = 0 :=
    teno5NVDDelta_eq_zero_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hnvd7 : teno5NVD (1 / 10 ^ 7) (3 / 25) = 141 / 350 := by
    rw [teno5NVD_eq_of_delta_110 hd7_0 hd7_1 hd7_2]; norm_num
  have hnvd5 : teno5NVD (1 / 10 ^ 5) (3 / 25) = 11 / 50 := by
    rw [teno5NVD_eq_of_delta_100 hd5_0 hd5_1 hd5_2]; norm_num
  refine ⟨teno5NVDDelta_eq_triple hd7_0 hd7_1 hd7_2, hnvd7, ?_,
    teno5NVDDelta_eq_triple hd5_0 hd5_1 hd5_2, hnvd5, ?_⟩
  · rw [hnvd7]; norm_num
  · rw [hnvd5]; norm_num

private lemma sum_teno5NVDChi_eq_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ k : Fin 3, teno5NVDChi t k = 1 := by
  have hsum_pos : 0 < ∑ l : Fin 3, teno5NVDGamma t l :=
    Finset.sum_pos (fun l _ ↦ teno5NVDGamma_pos ht l) Finset.univ_nonempty
  simp_rw [teno5NVDChi_def]
  rw [← Finset.sum_div, div_self hsum_pos.ne']

private lemma teno5NVDChi_lt_of_sm_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (htau : 0 < teno5NVDTau t) {j k : Fin 3}
    (hsm : teno5NVDSmoothness t k < teno5NVDSmoothness t j) :
    teno5NVDChi t j < teno5NVDChi t k := by
  have hsmk_pos : 0 < teno5NVDSmoothness t k := teno5NVDSmoothness_pos ht0 ht1 k
  have hsmj_pos : 0 < teno5NVDSmoothness t j := teno5NVDSmoothness_pos ht0 ht1 j
  have hdiv_lt : teno5NVDTau t / teno5NVDSmoothness t j <
      teno5NVDTau t / teno5NVDSmoothness t k :=
    div_lt_div_of_pos_left htau hsmk_pos hsm
  have hgam_lt : teno5NVDGamma t j < teno5NVDGamma t k := by
    rw [teno5NVDGamma_def, teno5NVDGamma_def]
    have hnonneg : 0 ≤ 1 + teno5NVDTau t / teno5NVDSmoothness t j := by
      linarith [div_nonneg htau.le hsmj_pos.le]
    exact pow_lt_pow_left₀ (by linarith) hnonneg (by decide)
  have hsum_pos : 0 < ∑ l : Fin 3, teno5NVDGamma t l :=
    Finset.sum_pos (fun l _ ↦ teno5NVDGamma_pos ⟨ht0, ht1⟩ l) Finset.univ_nonempty
  rw [teno5NVDChi_def, teno5NVDChi_def]
  exact div_lt_div_of_pos_right hgam_lt hsum_pos

private lemma teno5NVDDelta_zero_or_one (cT t : ℝ) (k : Fin 3) :
    teno5NVDDelta cT t k = 0 ∨ teno5NVDDelta cT t k = 1 := by
  by_cases h : cT ≤ teno5NVDChi t k
  · exact Or.inr (teno5NVDDelta_eq_one_iff.mpr h)
  · exact Or.inl (teno5NVDDelta_eq_zero_iff.mpr (lt_of_not_ge h))

private lemma teno5NVDDelta_mono_one {cT1 cT2 t : ℝ} (hcT : cT1 ≤ cT2) {k : Fin 3}
    (h : teno5NVDDelta cT2 t k = 1) : teno5NVDDelta cT1 t k = 1 :=
  teno5NVDDelta_eq_one_iff.mpr (hcT.trans (teno5NVDDelta_eq_one_iff.mp h))

private lemma teno5NVDChi_ge_ct5_on_Icc {t : ℝ} (ht13 : 1 / 3 ≤ t) (ht23 : t ≤ 2 / 3)
    (k : Fin 3) : 1 / 10 ^ 5 ≤ teno5NVDChi t k := by
  have htau_le : teno5NVDTau t ≤ 10 / 9 := by
    rw [teno5NVDTau_def]
    have habs : |2 * t - 1| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsm_ge : ∀ l : Fin 3, (1 / 4 : ℝ) ≤ teno5NVDSmoothness t l := by
    intro l
    fin_cases l <;> dsimp
    · nlinarith
    · nlinarith
    · nlinarith
  have hgam_le : ∀ l : Fin 3, teno5NVDGamma t l ≤ (49 / 9 : ℝ) ^ 6 := by
    intro l
    rw [teno5NVDGamma_def]
    have hsm_pos : 0 < teno5NVDSmoothness t l := by linarith [hsm_ge l]
    have hdiv : teno5NVDTau t / teno5NVDSmoothness t l ≤ 40 / 9 := by
      rw [div_le_iff₀ hsm_pos]
      linarith [htau_le, hsm_ge l]
    have hnn : 0 ≤ teno5NVDTau t / teno5NVDSmoothness t l :=
      div_nonneg (teno5NVDTau_nonneg t) hsm_pos.le
    exact pow_le_pow_left₀ (by linarith) (by linarith) 6
  have hgam_ge : (1 : ℝ) ≤ teno5NVDGamma t k := by
    rw [teno5NVDGamma_def]
    have hdiv : 0 ≤ teno5NVDTau t / teno5NVDSmoothness t k :=
      div_nonneg (teno5NVDTau_nonneg t) (by linarith [hsm_ge k])
    exact one_le_pow₀ (by linarith)
  have hsum_pos : 0 < ∑ l : Fin 3, teno5NVDGamma t l :=
    Finset.sum_pos (fun l _ ↦ teno5NVDGamma_pos ⟨by linarith, by linarith⟩ l) Finset.univ_nonempty
  have hsum_le : ∑ l : Fin 3, teno5NVDGamma t l ≤ 3 * (49 / 9 : ℝ) ^ 6 := by
    rw [Fin.sum_univ_three]
    linarith [hgam_le 0, hgam_le 1, hgam_le 2]
  rw [teno5NVDChi_def, le_div_iff₀ hsum_pos]
  have hnum : (1 / 10 ^ 5 : ℝ) * (3 * (49 / 9 : ℝ) ^ 6) ≤ 1 := by norm_num
  have hmul : (1 / 10 ^ 5 : ℝ) * ∑ l : Fin 3, teno5NVDGamma t l ≤
      (1 / 10 ^ 5 : ℝ) * (3 * (49 / 9 : ℝ) ^ 6) :=
    mul_le_mul_of_nonneg_left hsum_le (by norm_num)
  linarith

private lemma teno5NVDChi_left_order {t : ℝ} (ht0 : 0 < t) (ht13 : t < 1 / 3) :
    teno5NVDChi t 2 < teno5NVDChi t 1 ∧ teno5NVDChi t 1 < teno5NVDChi t 0 ∧
      (1 / 3 : ℝ) < teno5NVDChi t 0 := by
  have ht1 : t < 1 := by linarith
  have htau : 0 < teno5NVDTau t := by
    rw [teno5NVDTau_def, abs_of_neg (by linarith)]
    linarith
  have h12 : teno5NVDChi t 2 < teno5NVDChi t 1 := by
    refine teno5NVDChi_lt_of_sm_lt ht0 ht1 htau ?_
    rw [teno5NVDSmoothness_one, teno5NVDSmoothness_two]
    have hdiff : (10 / 3 : ℝ) * (1 - t) ^ 2 - ((13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4) =
        (2 / 3 - t) * (t + 3) := by ring
    have hpos : 0 < (2 / 3 - t) * (t + 3) := mul_pos (by linarith) (by linarith)
    linarith
  have h01 : teno5NVDChi t 1 < teno5NVDChi t 0 := by
    refine teno5NVDChi_lt_of_sm_lt ht0 ht1 htau ?_
    rw [teno5NVDSmoothness_zero, teno5NVDSmoothness_one]
    have hdiff : (13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4 - (10 / 3 : ℝ) * t ^ 2 =
        (1 - 3 * t) * (4 - t) / 3 := by ring
    have hpos : 0 < (1 - 3 * t) * (4 - t) / 3 :=
      div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    linarith
  have hsum : teno5NVDChi t 0 + teno5NVDChi t 1 + teno5NVDChi t 2 = 1 := by
    have h := sum_teno5NVDChi_eq_one ⟨ht0, ht1⟩
    rwa [Fin.sum_univ_three] at h
  exact ⟨h12, h01, by linarith⟩

private lemma teno5NVDChi_right_order {t : ℝ} (ht23 : 2 / 3 < t) (ht1 : t < 1) :
    teno5NVDChi t 0 < teno5NVDChi t 1 ∧ teno5NVDChi t 1 < teno5NVDChi t 2 ∧
      (1 / 3 : ℝ) < teno5NVDChi t 2 := by
  have ht0 : 0 < t := by linarith
  have htau : 0 < teno5NVDTau t := by
    rw [teno5NVDTau_def, abs_of_pos (by linarith)]
    linarith
  have h01 : teno5NVDChi t 0 < teno5NVDChi t 1 := by
    refine teno5NVDChi_lt_of_sm_lt ht0 ht1 htau ?_
    rw [teno5NVDSmoothness_one, teno5NVDSmoothness_zero]
    have hdiff : (10 / 3 : ℝ) * t ^ 2 - ((13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4) =
        (3 * t - 1) * (4 - t) / 3 := by ring
    have hpos : 0 < (3 * t - 1) * (4 - t) / 3 :=
      div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    linarith
  have h12 : teno5NVDChi t 1 < teno5NVDChi t 2 := by
    refine teno5NVDChi_lt_of_sm_lt ht0 ht1 htau ?_
    rw [teno5NVDSmoothness_two, teno5NVDSmoothness_one]
    have hdiff : (13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4 - (10 / 3 : ℝ) * (1 - t) ^ 2 =
        (t - 2 / 3) * (t + 3) := by ring
    have hpos : 0 < (t - 2 / 3) * (t + 3) := mul_pos (by linarith) (by linarith)
    linarith
  have hsum : teno5NVDChi t 0 + teno5NVDChi t 1 + teno5NVDChi t 2 = 1 := by
    have h := sum_teno5NVDChi_eq_one ⟨ht0, ht1⟩
    rwa [Fin.sum_univ_three] at h
  exact ⟨h01, h12, by linarith⟩

/-- Global NVD comparison between $C_T = 10^{-5}$ and $C_T = 10^{-7}$: for every $t \in (0, 1)$,
$\mathrm{teno5NVD}(10^{-5}, t) \le \mathrm{teno5NVD}(10^{-7}, t)$. -/
theorem teno5NVD_ct5_le_ct7 {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    teno5NVD (1 / 10 ^ 5) t ≤ teno5NVD (1 / 10 ^ 7) t := by
  have hle_cT : (1 / 10 ^ 7 : ℝ) ≤ 1 / 10 ^ 5 := by norm_num
  by_cases h13 : t < 1 / 3
  · obtain ⟨h21, _, h0_gt⟩ := teno5NVDChi_left_order ht.1 h13
    have hd5_0 : teno5NVDDelta (1 / 10 ^ 5) t 0 = 1 :=
      teno5NVDDelta_eq_one_iff.mpr (by linarith)
    have hd7_0 : teno5NVDDelta (1 / 10 ^ 7) t 0 = 1 :=
      teno5NVDDelta_mono_one hle_cT hd5_0
    have h7_le : ∀ {cT : ℝ}, teno5NVDDelta cT t 2 = 1 → teno5NVDDelta cT t 1 = 1 := fun h2 ↦
      teno5NVDDelta_eq_one_iff.mpr ((teno5NVDDelta_eq_one_iff.mp h2).trans h21.le)
    rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 5) t 1 with hd5_1 | hd5_1 <;>
      rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 5) t 2 with hd5_2 | hd5_2 <;>
      rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 7) t 1 with hd7_1 | hd7_1 <;>
      rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 7) t 2 with hd7_2 | hd7_2
    · rw [teno5NVD_eq_of_delta_100 hd5_0 hd5_1 hd5_2,
        teno5NVD_eq_of_delta_100 hd7_0 hd7_1 hd7_2]
    · exact absurd (h7_le hd7_2) (by rw [hd7_1]; norm_num)
    · rw [teno5NVD_eq_of_delta_100 hd5_0 hd5_1 hd5_2,
        teno5NVD_eq_of_delta_110 hd7_0 hd7_1 hd7_2]; linarith
    · rw [teno5NVD_eq_of_delta_100 hd5_0 hd5_1 hd5_2,
        teno5NVD_eq_of_delta_111 hd7_0 hd7_1 hd7_2]; linarith
    · exact absurd (h7_le hd5_2) (by rw [hd5_1]; norm_num)
    · exact absurd (h7_le hd5_2) (by rw [hd5_1]; norm_num)
    · exact absurd (h7_le hd5_2) (by rw [hd5_1]; norm_num)
    · exact absurd (h7_le hd5_2) (by rw [hd5_1]; norm_num)
    · exact absurd (teno5NVDDelta_mono_one hle_cT hd5_1) (by rw [hd7_1]; norm_num)
    · exact absurd (teno5NVDDelta_mono_one hle_cT hd5_1) (by rw [hd7_1]; norm_num)
    · rw [teno5NVD_eq_of_delta_110 hd5_0 hd5_1 hd5_2,
        teno5NVD_eq_of_delta_110 hd7_0 hd7_1 hd7_2]
    · rw [teno5NVD_eq_of_delta_110 hd5_0 hd5_1 hd5_2,
        teno5NVD_eq_of_delta_111 hd7_0 hd7_1 hd7_2]; linarith
    · exact absurd (teno5NVDDelta_mono_one hle_cT hd5_1) (by rw [hd7_1]; norm_num)
    · exact absurd (teno5NVDDelta_mono_one hle_cT hd5_1) (by rw [hd7_1]; norm_num)
    · exact absurd (teno5NVDDelta_mono_one hle_cT hd5_2) (by rw [hd7_2]; norm_num)
    · rw [teno5NVD_eq_of_delta_111 hd5_0 hd5_1 hd5_2,
        teno5NVD_eq_of_delta_111 hd7_0 hd7_1 hd7_2]
  · push Not at h13
    by_cases h23 : t ≤ 2 / 3
    · have hd5 : ∀ k, teno5NVDDelta (1 / 10 ^ 5) t k = 1 := fun k ↦
        teno5NVDDelta_eq_one_iff.mpr (teno5NVDChi_ge_ct5_on_Icc h13 h23 k)
      have hd7 : ∀ k, teno5NVDDelta (1 / 10 ^ 7) t k = 1 := fun k ↦
        teno5NVDDelta_mono_one hle_cT (hd5 k)
      rw [teno5NVD_eq_of_delta_111 (hd5 0) (hd5 1) (hd5 2),
        teno5NVD_eq_of_delta_111 (hd7 0) (hd7 1) (hd7 2)]
    · push Not at h23
      obtain ⟨h01, _, h2_gt⟩ := teno5NVDChi_right_order h23 ht.2
      have hd5_2 : teno5NVDDelta (1 / 10 ^ 5) t 2 = 1 :=
        teno5NVDDelta_eq_one_iff.mpr (by linarith)
      have hd7_2 : teno5NVDDelta (1 / 10 ^ 7) t 2 = 1 :=
        teno5NVDDelta_mono_one hle_cT hd5_2
      have h0_le : ∀ {cT : ℝ}, teno5NVDDelta cT t 0 = 1 → teno5NVDDelta cT t 1 = 1 := fun h0 ↦
        teno5NVDDelta_eq_one_iff.mpr ((teno5NVDDelta_eq_one_iff.mp h0).trans h01.le)
      rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 5) t 0 with hd5_0 | hd5_0 <;>
        rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 5) t 1 with hd5_1 | hd5_1 <;>
        rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 7) t 0 with hd7_0 | hd7_0 <;>
        rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 7) t 1 with hd7_1 | hd7_1
      · rw [teno5NVD_eq_of_delta_001 hd5_0 hd5_1 hd5_2,
          teno5NVD_eq_of_delta_001 hd7_0 hd7_1 hd7_2]
      · rw [teno5NVD_eq_of_delta_001 hd5_0 hd5_1 hd5_2,
          teno5NVD_eq_of_delta_011 hd7_0 hd7_1 hd7_2]; linarith
      · exact absurd (h0_le hd7_0) (by rw [hd7_1]; norm_num)
      · rw [teno5NVD_eq_of_delta_001 hd5_0 hd5_1 hd5_2,
          teno5NVD_eq_of_delta_111 hd7_0 hd7_1 hd7_2]; linarith
      · exact absurd (teno5NVDDelta_mono_one hle_cT hd5_1) (by rw [hd7_1]; norm_num)
      · rw [teno5NVD_eq_of_delta_011 hd5_0 hd5_1 hd5_2,
          teno5NVD_eq_of_delta_011 hd7_0 hd7_1 hd7_2]
      · exact absurd (teno5NVDDelta_mono_one hle_cT hd5_1) (by rw [hd7_1]; norm_num)
      · rw [teno5NVD_eq_of_delta_011 hd5_0 hd5_1 hd5_2,
          teno5NVD_eq_of_delta_111 hd7_0 hd7_1 hd7_2]; linarith
      · exact absurd (h0_le hd5_0) (by rw [hd5_1]; norm_num)
      · exact absurd (h0_le hd5_0) (by rw [hd5_1]; norm_num)
      · exact absurd (h0_le hd5_0) (by rw [hd5_1]; norm_num)
      · exact absurd (h0_le hd5_0) (by rw [hd5_1]; norm_num)
      · exact absurd (teno5NVDDelta_mono_one hle_cT hd5_0) (by rw [hd7_0]; norm_num)
      · exact absurd (teno5NVDDelta_mono_one hle_cT hd5_0) (by rw [hd7_0]; norm_num)
      · exact absurd (teno5NVDDelta_mono_one hle_cT hd5_1) (by rw [hd7_1]; norm_num)
      · rw [teno5NVD_eq_of_delta_111 hd5_0 hd5_1 hd5_2,
          teno5NVD_eq_of_delta_111 hd7_0 hd7_1 hd7_2]

private lemma teno5NVDGamma_zero_eq {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 1 / 2) :
    teno5NVDGamma t 0 = ((1 - t) / t) ^ 12 := by
  have htau : teno5NVDTau t = (10 / 3 : ℝ) * (1 - 2 * t) := by
    rw [teno5NVDTau_def, abs_of_nonpos (by linarith)]
    ring
  rw [teno5NVDGamma_def, htau, teno5NVDSmoothness_zero]
  have hid : 1 + (10 / 3 : ℝ) * (1 - 2 * t) / ((10 / 3 : ℝ) * t ^ 2) =
      ((1 - t) / t) ^ 2 := by
    field_simp [ht0.ne']
    ring
  rw [hid, ← pow_mul]

private lemma teno5NVDChi_one_lt_ct5 {t : ℝ} (ht0 : 0 < t) (ht : t < 4 / 33) :
    teno5NVDChi t 1 < 1 / 10 ^ 5 := by
  have hgam0 : (29 / 4 : ℝ) ^ 12 < teno5NVDGamma t 0 := by
    rw [teno5NVDGamma_zero_eq ht0 (by linarith)]
    have hfrac : (29 / 4 : ℝ) < (1 - t) / t := by
      rw [lt_div_iff₀ ht0]; linarith
    exact pow_lt_pow_left₀ hfrac (by norm_num) (by decide)
  have hgam1 : teno5NVDGamma t 1 < 6 ^ 6 := by
    rw [teno5NVDGamma_def, teno5NVDTau_def, abs_of_neg (by linarith), teno5NVDSmoothness_one]
    have hsm1 : (79 / 108 : ℝ) < (13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4 := by
      have hsq : (2 / 3 : ℝ) ^ 2 < (1 - 2 * t) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
      linarith
    have htau : (10 / 3 : ℝ) * -(2 * t - 1) < 10 / 3 := by linarith
    have hdiv : (10 / 3 : ℝ) * -(2 * t - 1) /
        ((13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4) < 5 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hnum_nn : 0 ≤ (10 / 3 : ℝ) * -(2 * t - 1) := by linarith
    have hden_pos : 0 < (13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4 := by positivity
    have hbase_nn : 0 ≤ 1 + (10 / 3 : ℝ) * -(2 * t - 1) /
        ((13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4) := by
      linarith [div_nonneg hnum_nn hden_pos.le]
    exact pow_lt_pow_left₀ (by linarith) hbase_nn (by decide)
  have hsum : (29 / 4 : ℝ) ^ 12 < ∑ l : Fin 3, teno5NVDGamma t l := by
    rw [Fin.sum_univ_three]
    linarith [teno5NVDGamma_pos ⟨ht0, by linarith⟩ 1, teno5NVDGamma_pos ⟨ht0, by linarith⟩ 2]
  have hsum_pos : 0 < ∑ l : Fin 3, teno5NVDGamma t l := by
    linarith [show (0 : ℝ) < (29 / 4 : ℝ) ^ 12 by positivity]
  rw [teno5NVDChi_def]
  have hdiv : teno5NVDGamma t 1 / ∑ l : Fin 3, teno5NVDGamma t l <
      (6 ^ 6 : ℝ) / (29 / 4 : ℝ) ^ 12 := by
    have h1 : teno5NVDGamma t 1 / ∑ l : Fin 3, teno5NVDGamma t l <
        (6 ^ 6 : ℝ) / ∑ l : Fin 3, teno5NVDGamma t l :=
      div_lt_div_of_pos_right hgam1 hsum_pos
    have h2 : (6 ^ 6 : ℝ) / ∑ l : Fin 3, teno5NVDGamma t l <
        (6 ^ 6 : ℝ) / (29 / 4 : ℝ) ^ 12 :=
      div_lt_div_of_pos_left (by positivity) (by positivity) hsum
    exact h1.trans h2
  exact hdiv.trans (by norm_num)

private lemma teno5NVDChi_two_lt_ct5 {t : ℝ} (ht0 : 0 < t) (ht : t < 8 / 51) :
    teno5NVDChi t 2 < 1 / 10 ^ 5 := by
  have hgam0 : (43 / 8 : ℝ) ^ 12 < teno5NVDGamma t 0 := by
    rw [teno5NVDGamma_zero_eq ht0 (by linarith)]
    have hfrac : (43 / 8 : ℝ) < (1 - t) / t := by
      rw [lt_div_iff₀ ht0]; linarith
    exact pow_lt_pow_left₀ hfrac (by norm_num) (by decide)
  have hgam2 : teno5NVDGamma t 2 < 3 ^ 6 := by
    rw [teno5NVDGamma_def, teno5NVDTau_def, abs_of_neg (by linarith), teno5NVDSmoothness_two]
    have hsm2 : (10 / 3 : ℝ) * (43 / 51) ^ 2 < (10 / 3 : ℝ) * (1 - t) ^ 2 := by
      have hsq : (43 / 51 : ℝ) ^ 2 < (1 - t) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
      linarith
    have htau : (10 / 3 : ℝ) * -(2 * t - 1) < 10 / 3 := by linarith
    have hdiv : (10 / 3 : ℝ) * -(2 * t - 1) / ((10 / 3 : ℝ) * (1 - t) ^ 2) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hnum_nn : 0 ≤ (10 / 3 : ℝ) * -(2 * t - 1) := by linarith
    have hden_pos : 0 < (10 / 3 : ℝ) * (1 - t) ^ 2 := by positivity
    have hbase_nn : 0 ≤ 1 + (10 / 3 : ℝ) * -(2 * t - 1) / ((10 / 3 : ℝ) * (1 - t) ^ 2) := by
      linarith [div_nonneg hnum_nn hden_pos.le]
    exact pow_lt_pow_left₀ (by linarith) hbase_nn (by decide)
  have hsum : (43 / 8 : ℝ) ^ 12 < ∑ l : Fin 3, teno5NVDGamma t l := by
    rw [Fin.sum_univ_three]
    linarith [teno5NVDGamma_pos ⟨ht0, by linarith⟩ 1, teno5NVDGamma_pos ⟨ht0, by linarith⟩ 2]
  have hsum_pos : 0 < ∑ l : Fin 3, teno5NVDGamma t l := by
    linarith [show (0 : ℝ) < (43 / 8 : ℝ) ^ 12 by positivity]
  rw [teno5NVDChi_def]
  have hdiv : teno5NVDGamma t 2 / ∑ l : Fin 3, teno5NVDGamma t l <
      (3 ^ 6 : ℝ) / (43 / 8 : ℝ) ^ 12 := by
    have h1 : teno5NVDGamma t 2 / ∑ l : Fin 3, teno5NVDGamma t l <
        (3 ^ 6 : ℝ) / ∑ l : Fin 3, teno5NVDGamma t l :=
      div_lt_div_of_pos_right hgam2 hsum_pos
    have h2 : (3 ^ 6 : ℝ) / ∑ l : Fin 3, teno5NVDGamma t l <
        (3 ^ 6 : ℝ) / (43 / 8 : ℝ) ^ 12 :=
      div_lt_div_of_pos_left (by positivity) (by positivity) hsum
    exact h1.trans h2
  exact hdiv.trans (by norm_num)

/-- For every $t \in (0, 1)$, TENO5 with cut-off $C_T = 10^{-5}$ satisfies the CFL $c = 3/10$
NVD bound $\mathrm{teno5NVD}(10^{-5}, t) \le \frac{10}{3} t$. -/
theorem teno5NVD_ct5_cfl03 {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    teno5NVD (1 / 10 ^ 5) t ≤ (1 / (3 / 10 : ℝ)) * t := by
  have hslope : (1 / (3 / 10 : ℝ)) * t = (10 / 3 : ℝ) * t := by ring
  rw [hslope]
  by_cases h13 : t < 1 / 3
  · obtain ⟨h21, _, h0_gt⟩ := teno5NVDChi_left_order ht.1 h13
    have hd0 : teno5NVDDelta (1 / 10 ^ 5) t 0 = 1 :=
      teno5NVDDelta_eq_one_iff.mpr (by linarith)
    by_cases h433 : t < 4 / 33
    · have hd1 : teno5NVDDelta (1 / 10 ^ 5) t 1 = 0 :=
        teno5NVDDelta_eq_zero_iff.mpr (teno5NVDChi_one_lt_ct5 ht.1 h433)
      have hd2 : teno5NVDDelta (1 / 10 ^ 5) t 2 = 0 :=
        teno5NVDDelta_eq_zero_iff.mpr (h21.trans (teno5NVDChi_one_lt_ct5 ht.1 h433))
      rw [teno5NVD_eq_of_delta_100 hd0 hd1 hd2]
      linarith [ht.1]
    · push Not at h433
      by_cases h851 : t < 8 / 51
      · have hd2 : teno5NVDDelta (1 / 10 ^ 5) t 2 = 0 :=
          teno5NVDDelta_eq_zero_iff.mpr (teno5NVDChi_two_lt_ct5 ht.1 h851)
        rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 5) t 1 with hd1 | hd1
        · rw [teno5NVD_eq_of_delta_100 hd0 hd1 hd2]; linarith [ht.1]
        · rw [teno5NVD_eq_of_delta_110 hd0 hd1 hd2]; linarith
      · push Not at h851
        have h2_imp : teno5NVDDelta (1 / 10 ^ 5) t 2 = 1 →
            teno5NVDDelta (1 / 10 ^ 5) t 1 = 1 := fun h2 ↦
          teno5NVDDelta_eq_one_iff.mpr ((teno5NVDDelta_eq_one_iff.mp h2).trans h21.le)
        rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 5) t 1 with hd1 | hd1 <;>
          rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 5) t 2 with hd2 | hd2
        · rw [teno5NVD_eq_of_delta_100 hd0 hd1 hd2]; linarith [ht.1]
        · exact absurd (h2_imp hd2) (by rw [hd1]; norm_num)
        · rw [teno5NVD_eq_of_delta_110 hd0 hd1 hd2]; linarith
        · rw [teno5NVD_eq_of_delta_111 hd0 hd1 hd2]; linarith
  · push Not at h13
    have hst_le : ∀ k : Fin 3, teno5NVDStencil t k ≤ (10 / 3 : ℝ) * t := by
      intro k
      fin_cases k <;> dsimp
      · linarith [ht.1]
      · linarith
      · linarith
    have hterm : ∀ k : Fin 3,
        teno5IdealWeights k * teno5NVDDelta (1 / 10 ^ 5) t k * teno5NVDStencil t k ≤
          teno5IdealWeights k * teno5NVDDelta (1 / 10 ^ 5) t k * ((10 / 3 : ℝ) * t) := by
      intro k
      have hw : 0 ≤ teno5IdealWeights k * teno5NVDDelta (1 / 10 ^ 5) t k :=
        mul_nonneg (teno5IdealWeights_nonneg k) (teno5Delta_nonneg _ _ k)
      exact mul_le_mul_of_nonneg_left (hst_le k) hw
    have hsum_le :
        ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta (1 / 10 ^ 5) t k * teno5NVDStencil t k ≤
          (10 / 3 : ℝ) * t *
            ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta (1 / 10 ^ 5) t k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm ((10 / 3 : ℝ) * t)]
      exact hterm k
    have hactive : ∃ k : Fin 3, teno5NVDDelta (1 / 10 ^ 5) t k = 1 := by
      by_contra hnone
      push Not at hnone
      have hlt : ∀ k : Fin 3, teno5NVDChi t k < 1 / 10 ^ 5 := by
        intro k
        rcases teno5NVDDelta_zero_or_one (1 / 10 ^ 5) t k with hk0 | hk1
        · exact teno5NVDDelta_eq_zero_iff.mp hk0
        · exact absurd hk1 (hnone k)
      have hsum := sum_teno5NVDChi_eq_one ht
      rw [Fin.sum_univ_three] at hsum
      linarith [hlt 0, hlt 1, hlt 2]
    rcases hactive with ⟨k₀, hk₀⟩
    have hden_pos : 0 < ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta (1 / 10 ^ 5) t k := by
      have hk_pos : 0 < teno5IdealWeights k₀ * teno5NVDDelta (1 / 10 ^ 5) t k₀ := by
        rw [hk₀, mul_one]
        exact teno5IdealWeights_pos k₀
      exact lt_of_lt_of_le hk_pos (Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (teno5IdealWeights_nonneg k) (teno5Delta_nonneg _ _ k))
        (Finset.mem_univ k₀))
    rw [teno5NVD_def, div_le_iff₀ hden_pos]
    exact hsum_le

/-- Global CFL comparison between $C_T = 10^{-7}$ and $C_T = 10^{-5}$:
1. For every Courant number `0 < c`, if TENO5 with $C_T = 10^{-7}$ satisfies the NVD CFL bound
   `teno5NVD (1 / 10 ^ 7) t ≤ (1 / c) * t` globally on `(0, 1)`, then TENO5 with $C_T = 10^{-5}$
   also satisfies `teno5NVD (1 / 10 ^ 5) t ≤ (1 / c) * t` globally on `(0, 1)` (and `c < 3 / 10`);
2. At `c = 3 / 10`, TENO5 with $C_T = 10^{-5}$ satisfies `teno5NVD (1 / 10 ^ 5) t ≤ (1 / c) * t`
   globally on `(0, 1)`, whereas TENO5 with $C_T = 10^{-7}$ violates it at `t = 3 / 25`. -/
theorem teno5_ct7_stricter_cfl_than_ct5 :
    (∀ c : ℝ, 0 < c →
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, teno5NVD (1 / 10 ^ 7) t ≤ (1 / c) * t) →
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, teno5NVD (1 / 10 ^ 5) t ≤ (1 / c) * t) ∧ c < 3 / 10) ∧
      ((∀ t ∈ Set.Ioo (0 : ℝ) 1, teno5NVD (1 / 10 ^ 5) t ≤ (1 / (3 / 10 : ℝ)) * t) ∧
        (1 / (3 / 10 : ℝ)) * (3 / 25) < teno5NVD (1 / 10 ^ 7) (3 / 25)) := by
  refine ⟨fun c hc h7 ↦ ⟨fun t ht ↦ (teno5NVD_ct5_le_ct7 ht).trans (h7 t ht), ?_⟩,
    ⟨fun _ ht ↦ teno5NVD_ct5_cfl03 ht, teno5_ct7_cfl03_pointwise.2.2.1⟩⟩
  have hpt : teno5NVD (1 / 10 ^ 7) (3 / 25) ≤ (1 / c) * (3 / 25) :=
    h7 (3 / 25) ⟨by norm_num, by norm_num⟩
  have hgt : (1 / (3 / 10 : ℝ)) * (3 / 25) < (1 / c) * (3 / 25) :=
    lt_of_lt_of_le teno5_ct7_cfl03_pointwise.2.2.1 hpt
  have hinv : (1 / (3 / 10 : ℝ)) < 1 / c := by linarith
  have hmul : (1 / (3 / 10 : ℝ)) * c < (1 / c) * c := mul_lt_mul_of_pos_right hinv hc
  rw [one_div_mul_cancel hc.ne'] at hmul
  linarith

end TENO5Cutoff1e7

/-! ### 4. Counterexamples and Repaired Cut-Off Bound for $C_T = 10^{-5}$ -/

section TENO5Cutoff1e5AndRepair

/-- NVD counterexample to $\mathrm{CFL} = 0.5$ convection boundedness for TENO5 with
$C_T = 10^{-5}$: at $\tilde{\phi}_i = 1/5$, $\delta = (1, 1, 0)$ and
$\mathrm{teno5NVD}(10^{-5}, 1/5) = 101/210 > 2/5$. -/
theorem teno5_ct5_cfl05_nvd :
    teno5NVDDelta (1 / 10 ^ 5) (1 / 5) = ![1, 1, 0] ∧
      teno5NVD (1 / 10 ^ 5) (1 / 5) = 101 / 210 ∧
      (1 / (1 / 2 : ℝ)) * (1 / 5) < teno5NVD (1 / 10 ^ 5) (1 / 5) := by
  have hd0 : teno5NVDDelta (1 / 10 ^ 5) (1 / 5) 0 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd1 : teno5NVDDelta (1 / 10 ^ 5) (1 / 5) 1 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd2 : teno5NVDDelta (1 / 10 ^ 5) (1 / 5) 2 = 0 :=
    teno5NVDDelta_eq_zero_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hnvd : teno5NVD (1 / 10 ^ 5) (1 / 5) = 101 / 210 := by
    rw [teno5NVD_eq_of_delta_110 hd0 hd1 hd2]; norm_num
  refine ⟨teno5NVDDelta_eq_triple hd0 hd1 hd2, hnvd, ?_⟩
  rw [hnvd]; norm_num

/-- Discrete counterexample disproving convection boundedness of TENO5 with $C_T = 10^{-5}$ at
$\mathrm{CFL} = 0.5$: on `isolatedDiscontinuityProfile 0 (1 / 5) 1 0` with $\varepsilon = 10^{-6}$,
the updated value at cell `0` is $-17/420 < 0$. -/
theorem teno5_ct5_violates_cfl05 :
    advectionSchemeStep (1 / 2) (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (1 / 5) 1 0) 0 = -(17 / 420) ∧
      advectionSchemeStep (1 / 2) (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (1 / 5) 1 0) 0 < 0 ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (1 / 5) 1 0)
        (advectionSchemeStep (1 / 2) (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (1 / 5) 1 0)) 0 := by
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (1 / 5) 1 0
  set R : (ℤ → ℝ) → ℤ → ℝ := teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6)
  have hm3 : φ (-3) = 0 := isolatedDiscontinuityProfile_of_le 0 (1 / 5) 1 (by decide)
  have hm2 : φ (-2) = 0 := isolatedDiscontinuityProfile_of_le 0 (1 / 5) 1 (by decide)
  have hm1 : φ (-1) = 0 := isolatedDiscontinuityProfile_of_le 0 (1 / 5) 1 le_rfl
  have h0 : φ 0 = 1 / 5 := isolatedDiscontinuityProfile_self 0 (1 / 5) 1 0
  have h1 : φ 1 = 1 := isolatedDiscontinuityProfile_of_ge 0 (1 / 5) 1 le_rfl
  have h2 : φ 2 = 1 := isolatedDiscontinuityProfile_of_ge 0 (1 / 5) 1 (by decide)
  obtain ⟨hm1_sm0, hm1_sm1, hm1_sm2⟩ := teno5Smoothness_eq_of_vals (i := -1) hm3 hm2 hm1 h0 h1
  have hm1_d0 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ (-1)) 0 = 1 :=
    teno5Delta_eq_one_iff.mpr
      (by rw [teno5Chi_eval_of_sm hm1_sm0 hm1_sm1 hm1_sm2, hm1_sm0]; norm_num)
  have hm1_d1 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ (-1)) 1 = 0 :=
    teno5Delta_eq_zero_iff.mpr
      (by rw [teno5Chi_eval_of_sm hm1_sm0 hm1_sm1 hm1_sm2, hm1_sm1]; norm_num)
  have hm1_d2 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ (-1)) 2 = 0 :=
    teno5Delta_eq_zero_iff.mpr
      (by rw [teno5Chi_eval_of_sm hm1_sm0 hm1_sm1 hm1_sm2, hm1_sm2]; norm_num)
  obtain ⟨hm1_st0, _, _⟩ := teno5StencilRecon_eq_of_vals (i := -1) hm3 hm2 hm1 h0 h1
  have hRm1 : R φ (-1) = 0 := by
    change teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6) φ (-1) = 0
    rw [teno5Recon_eq_of_deltas hm1_d0 hm1_d1 hm1_d2, hm1_st0]; ring
  obtain ⟨h0_sm0, h0_sm1, h0_sm2⟩ := teno5Smoothness_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have h0_d0 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 0 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm h0_sm0 h0_sm1 h0_sm2, h0_sm0]; norm_num)
  have h0_d1 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 1 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm h0_sm0 h0_sm1 h0_sm2, h0_sm1]; norm_num)
  have h0_d2 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 2 = 0 :=
    teno5Delta_eq_zero_iff.mpr (by rw [teno5Chi_eval_of_sm h0_sm0 h0_sm1 h0_sm2, h0_sm2]; norm_num)
  obtain ⟨h0_st0, h0_st1, _⟩ := teno5StencilRecon_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have hR0 : R φ 0 = 101 / 210 := by
    change teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6) φ 0 = 101 / 210
    rw [teno5Recon_eq_of_deltas h0_d0 h0_d1 h0_d2, h0_st0, h0_st1]; norm_num
  have h01 : (0 : ℤ) - 1 = -1 := by omega
  have hstep0 : advectionSchemeStep (1 / 2) R φ 0 = -(17 / 420) := by
    rw [advectionSchemeStep_def, advectionStep_def, h0, h01, hR0, hRm1]; norm_num
  have hneg : advectionSchemeStep (1 / 2) R φ 0 < 0 := by rw [hstep0]; norm_num
  refine ⟨hstep0, hneg, fun hcb ↦ ?_⟩
  have hle : advectionSchemeStep (1 / 2) R φ (-1) ≤ advectionSchemeStep (1 / 2) R φ 0 := by
    simpa using hcb.2.1
  have hleft : advectionSchemeStep (1 / 2) R φ (-1) = 0 := by
    have h1 := hcb.left_eq (by decide : (-1 : ℤ) ≤ 0 - 1)
    have hidx : (0 : ℤ) - 2 = -2 := by omega
    rwa [hidx, hm2] at h1
  linarith

/-- NVD counterexample showing that TENO5 with $C_T = 10^{-5}$ violates
$\tilde{\phi}_{i+1/2} \le 1$: at $\tilde{\phi}_i = 39/50$, $\delta = (1, 1, 1)$ and
$\mathrm{teno5NVD}(10^{-5}, 39/50) = 1011/1000 > 1$. -/
theorem teno5_ct5_top_nvd :
    teno5NVDDelta (1 / 10 ^ 5) (39 / 50) = ![1, 1, 1] ∧
      teno5NVD (1 / 10 ^ 5) (39 / 50) = 1011 / 1000 ∧
      1 < teno5NVD (1 / 10 ^ 5) (39 / 50) := by
  have hd0 : teno5NVDDelta (1 / 10 ^ 5) (39 / 50) 0 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd1 : teno5NVDDelta (1 / 10 ^ 5) (39 / 50) 1 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd2 : teno5NVDDelta (1 / 10 ^ 5) (39 / 50) 2 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hnvd : teno5NVD (1 / 10 ^ 5) (39 / 50) = 1011 / 1000 := by
    rw [teno5NVD_eq_of_delta_111 hd0 hd1 hd2]; norm_num
  refine ⟨teno5NVDDelta_eq_triple hd0 hd1 hd2, hnvd, ?_⟩
  rw [hnvd]; norm_num

/-- Discrete overshoot counterexample showing that TENO5 with $C_T = 10^{-5}$ and
$\varepsilon = 10^{-6}$ violates convection boundedness on
`isolatedDiscontinuityProfile 0 (39 / 50) 1 0` for every Courant number $c \in (0, 1)$, with
updated value $1 + \frac{11}{1000}c > 1$ at cell `1`. -/
theorem teno5_ct5_violates_top {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (39 / 50) 1 0) 1 = 1 + (11 / 1000) * c ∧
      1 < advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (39 / 50) 1 0) 1 ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (39 / 50) 1 0)
        (advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (39 / 50) 1 0)) 0 := by
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (39 / 50) 1 0
  have hm2 : φ (-2) = 0 := isolatedDiscontinuityProfile_of_le 0 (39 / 50) 1 (by decide)
  have hm1 : φ (-1) = 0 := isolatedDiscontinuityProfile_of_le 0 (39 / 50) 1 le_rfl
  have h0 : φ 0 = 39 / 50 := isolatedDiscontinuityProfile_self 0 (39 / 50) 1 0
  have h1 : φ 1 = 1 := isolatedDiscontinuityProfile_of_ge 0 (39 / 50) 1 le_rfl
  have h2 : φ 2 = 1 := isolatedDiscontinuityProfile_of_ge 0 (39 / 50) 1 (by decide)
  obtain ⟨hsm0, hsm1, hsm2⟩ := teno5Smoothness_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have hd0 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 0 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm0]; norm_num)
  have hd1 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 1 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm1]; norm_num)
  have hd2 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 2 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm2]; norm_num)
  obtain ⟨hst0, hst1, hst2⟩ := teno5StencilRecon_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have hR0 : teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6) φ 0 = 1011 / 1000 := by
    rw [teno5Recon_eq_of_deltas hd0 hd1 hd2, hst0, hst1, hst2]; norm_num
  have hstep := teno5_overshoot_step_of_isolated
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR0 c
  have hcoeff : ((1011 / 1000 : ℝ) - 1) = 11 / 1000 := by norm_num
  rw [hcoeff] at hstep
  obtain ⟨hstep1, hstep2⟩ := hstep
  have hgt : 1 < advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6)) φ 1 := by
    rw [hstep1]; linarith [hc.1]
  refine ⟨hstep1, hgt, fun hcb ↦ ?_⟩
  have hle :
      advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6)) φ 1 ≤
      advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6)) φ 2 := by
    simpa using hcb.2.2.2.1
  linarith

/-- Exact algebraic identity $1 + \tau_5(t) / IS_2(t) = t^2 / (1 - t)^2$ for $1/2 \le t < 1$. -/
theorem one_add_teno5NVDTau_div_smoothness2 {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    1 + teno5NVDTau t / teno5NVDSmoothness t 2 = t ^ 2 / (1 - t) ^ 2 := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
  have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith)
  rw [teno5NVDTau_def, teno5NVDSmoothness_two, habs]
  field_simp [h1t]
  ring

/-- Sharp upper bound on $\chi_0(t)$ for $t \in (36/47, 1)$:
$\chi_0(t) < 64 \left(\frac{1 - t}{t}\right)^{12} < 10^{-4}$. -/
theorem teno5NVDChi_zero_lt {t : ℝ} (ht : t ∈ Set.Ioo (36 / 47 : ℝ) 1) :
    teno5NVDChi t 0 < 64 * ((1 - t) / t) ^ 12 ∧
      (64 * ((1 - t) / t) ^ 12 : ℝ) < 1 / 10 ^ 4 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t < 1 := ht.2
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hgam0_pos : 0 < teno5NVDGamma t 0 := teno5NVDGamma_pos ⟨ht0, ht1⟩ 0
  have hgam1_pos : 0 < teno5NVDGamma t 1 := teno5NVDGamma_pos ⟨ht0, ht1⟩ 1
  have hgam2_pos : 0 < teno5NVDGamma t 2 := teno5NVDGamma_pos ⟨ht0, ht1⟩ 2
  have hsum_gt : teno5NVDGamma t 2 < ∑ l : Fin 3, teno5NVDGamma t l := by
    rw [Fin.sum_univ_three]
    linarith
  have hchi_lt_div : teno5NVDChi t 0 < teno5NVDGamma t 0 / teno5NVDGamma t 2 := by
    rw [teno5NVDChi_def]
    exact div_lt_div_of_pos_left hgam0_pos hgam2_pos hsum_gt
  have hbase0 : 0 < 1 + teno5NVDTau t / teno5NVDSmoothness t 0 := by
    have hdiv := div_nonneg (teno5NVDTau_nonneg t) (teno5NVDSmoothness_pos ht0 ht1 0).le
    linarith
  have hbase0_lt : 1 + teno5NVDTau t / teno5NVDSmoothness t 0 < 2 := by
    have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith [ht.1])
    rw [teno5NVDTau_def, teno5NVDSmoothness_zero, habs]
    have hnum : (10 / 3 : ℝ) * t ^ 2 + (10 / 3 : ℝ) * (2 * t - 1) <
        2 * ((10 / 3 : ℝ) * t ^ 2) := by
      nlinarith
    rw [one_add_div (by positivity), div_lt_iff₀ (by positivity)]
    exact hnum
  have hbase2 : 1 + teno5NVDTau t / teno5NVDSmoothness t 2 = t ^ 2 / (1 - t) ^ 2 :=
    one_add_teno5NVDTau_div_smoothness2 (by linarith [ht.1]) ht1
  have hratio_lt :
      (1 + teno5NVDTau t / teno5NVDSmoothness t 0) /
        (1 + teno5NVDTau t / teno5NVDSmoothness t 2) < 2 * ((1 - t) / t) ^ 2 := by
    rw [hbase2, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    have hmul :
        (1 + teno5NVDTau t / teno5NVDSmoothness t 0) * (1 - t) ^ 2 < 2 * (1 - t) ^ 2 :=
      mul_lt_mul_of_pos_right hbase0_lt (sq_pos_of_pos h1t)
    have hrhs : 2 * ((1 - t) / t) ^ 2 * t ^ 2 = 2 * (1 - t) ^ 2 := by
      field_simp [ht0.ne']
    linarith
  have hpow_lt : teno5NVDGamma t 0 / teno5NVDGamma t 2 < 64 * ((1 - t) / t) ^ 12 := by
    rw [teno5NVDGamma_def, teno5NVDGamma_def, ← div_pow]
    have hdiv_nonneg : 0 ≤
        (1 + teno5NVDTau t / teno5NVDSmoothness t 0) /
          (1 + teno5NVDTau t / teno5NVDSmoothness t 2) := by
      rw [hbase2]
      exact div_nonneg hbase0.le (by positivity)
    calc ((1 + teno5NVDTau t / teno5NVDSmoothness t 0) /
            (1 + teno5NVDTau t / teno5NVDSmoothness t 2)) ^ 6
        < (2 * ((1 - t) / t) ^ 2) ^ 6 :=
          pow_lt_pow_left₀ hratio_lt hdiv_nonneg (by decide)
      _ = 64 * ((1 - t) / t) ^ 12 := by ring
  have hquot_lt : (1 - t) / t < 11 / 36 := by
    rw [div_lt_iff₀ ht0]
    linarith [ht.1]
  have hbound_lt : (64 * ((1 - t) / t) ^ 12 : ℝ) < 1 / 10 ^ 4 := by
    have hpow12 : ((1 - t) / t) ^ 12 < (11 / 36 : ℝ) ^ 12 :=
      pow_lt_pow_left₀ hquot_lt (div_nonneg h1t.le ht0.le) (by decide)
    calc (64 * ((1 - t) / t) ^ 12 : ℝ)
        < 64 * (11 / 36 : ℝ) ^ 12 := by linarith
      _ < 1 / 10 ^ 4 := by norm_num
  exact ⟨lt_trans hchi_lt_div hpow_lt, hbound_lt⟩

/-- Sharp upper bound on $\chi_1(t)$ for $t \in (5/6, 1)$:
$\chi_1(t) < \left(\frac{319}{1975}\right)^6 < 10^{-4}$. -/
theorem teno5NVDChi_one_lt {t : ℝ} (ht : t ∈ Set.Ioo (5 / 6 : ℝ) 1) :
    teno5NVDChi t 1 < (319 / 1975 : ℝ) ^ 6 ∧
      ((319 / 1975 : ℝ) ^ 6 : ℝ) < 1 / 10 ^ 4 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t < 1 := ht.2
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hgam0_pos : 0 < teno5NVDGamma t 0 := teno5NVDGamma_pos ⟨ht0, ht1⟩ 0
  have hgam1_pos : 0 < teno5NVDGamma t 1 := teno5NVDGamma_pos ⟨ht0, ht1⟩ 1
  have hgam2_pos : 0 < teno5NVDGamma t 2 := teno5NVDGamma_pos ⟨ht0, ht1⟩ 2
  have hsum_gt : teno5NVDGamma t 2 < ∑ l : Fin 3, teno5NVDGamma t l := by
    rw [Fin.sum_univ_three]
    linarith
  have hchi_lt_div : teno5NVDChi t 1 < teno5NVDGamma t 1 / teno5NVDGamma t 2 := by
    rw [teno5NVDChi_def]
    exact div_lt_div_of_pos_left hgam1_pos hgam2_pos hsum_gt
  have hsm1_pos : 0 < teno5NVDSmoothness t 1 := teno5NVDSmoothness_pos ht0 ht1 1
  have hbase1 : 0 < 1 + teno5NVDTau t / teno5NVDSmoothness t 1 := by
    linarith [div_nonneg (teno5NVDTau_nonneg t) hsm1_pos.le]
  have hbase2 : 1 + teno5NVDTau t / teno5NVDSmoothness t 2 = t ^ 2 / (1 - t) ^ 2 :=
    one_add_teno5NVDTau_div_smoothness2 (by linarith [ht.1]) ht1
  have hsm1_den_pos : 0 < 13 * t ^ 2 - 13 * t + 4 := by
    have hsm1_eq : teno5NVDSmoothness t 1 = (13 * t ^ 2 - 13 * t + 4) / 3 := by
      rw [teno5NVDSmoothness_one]
      ring
    linarith
  have hbase1_eq : 1 + teno5NVDTau t / teno5NVDSmoothness t 1 =
      (13 * t ^ 2 + 7 * t - 6) / (13 * t ^ 2 - 13 * t + 4) := by
    have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith [ht.1])
    have hsm1_eq : teno5NVDSmoothness t 1 = (13 * t ^ 2 - 13 * t + 4) / 3 := by
      rw [teno5NVDSmoothness_one]
      ring
    rw [teno5NVDTau_def, habs, hsm1_eq,
      one_add_div (div_ne_zero hsm1_den_pos.ne' (by norm_num))]
    field_simp [hsm1_den_pos.ne']
    ring
  have hratio_lt :
      (1 + teno5NVDTau t / teno5NVDSmoothness t 1) /
        (1 + teno5NVDTau t / teno5NVDSmoothness t 2) < 319 / 1975 := by
    rw [hbase1_eq, hbase2, div_div_eq_mul_div, div_lt_iff₀ (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ hsm1_den_pos]
    have ha : 0 < 6 * t - 5 := by linarith [ht.1]
    have hid :
        319 * t ^ 2 * (13 * t ^ 2 - 13 * t + 4) -
          (13 * t ^ 2 + 7 * t - 6) * (1 - t) ^ 2 * 1975 =
        1276 * (6 * t - 5) ^ 4 + 23925 * (6 * t - 5) ^ 3 * (1 - t) +
          141101 * (6 * t - 5) ^ 2 * (1 - t) ^ 2 + 264510 * (6 * t - 5) * (1 - t) ^ 3 := by
      ring
    have hpoly_pos :
        0 < 319 * t ^ 2 * (13 * t ^ 2 - 13 * t + 4) -
          (13 * t ^ 2 + 7 * t - 6) * (1 - t) ^ 2 * 1975 := by
      rw [hid]
      positivity
    linarith
  have hpow_lt : teno5NVDGamma t 1 / teno5NVDGamma t 2 < (319 / 1975 : ℝ) ^ 6 := by
    rw [teno5NVDGamma_def, teno5NVDGamma_def, ← div_pow]
    have hdiv_nonneg : 0 ≤
        (1 + teno5NVDTau t / teno5NVDSmoothness t 1) /
          (1 + teno5NVDTau t / teno5NVDSmoothness t 2) := by
      rw [hbase2]
      exact div_nonneg hbase1.le (by positivity)
    exact pow_lt_pow_left₀ hratio_lt hdiv_nonneg (by decide)
  exact ⟨lt_trans hchi_lt_div hpow_lt, by norm_num⟩

private lemma teno5NVD_le_one_of_active_le {cT t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hcT1 : cT ≤ 1 / 3) (h0 : teno5NVDDelta cT t 0 = 1 → teno5NVDStencil t 0 ≤ 1)
    (h1 : teno5NVDDelta cT t 1 = 1 → teno5NVDStencil t 1 ≤ 1)
    (h2 : teno5NVDDelta cT t 2 = 1 → teno5NVDStencil t 2 ≤ 1) :
    teno5NVD cT t ≤ 1 := by
  have hterm : ∀ k : Fin 3,
      teno5IdealWeights k * teno5NVDDelta cT t k * teno5NVDStencil t k ≤
        teno5IdealWeights k * teno5NVDDelta cT t k := by
    intro k
    rcases eq_or_ne (teno5NVDDelta cT t k) 1 with hk1 | hk_ne
    · have hst : teno5NVDStencil t k ≤ 1 := by
        fin_cases k
        · exact h0 hk1
        · exact h1 hk1
        · exact h2 hk1
      have hw : 0 ≤ teno5IdealWeights k * teno5NVDDelta cT t k :=
        mul_nonneg (teno5IdealWeights_nonneg k) (teno5Delta_nonneg _ _ k)
      calc teno5IdealWeights k * teno5NVDDelta cT t k * teno5NVDStencil t k
          ≤ teno5IdealWeights k * teno5NVDDelta cT t k * 1 := mul_le_mul_of_nonneg_left hst hw
        _ = teno5IdealWeights k * teno5NVDDelta cT t k := mul_one _
    · have hk0 : teno5NVDDelta cT t k = 0 := by
        rcases teno5NVDDelta_zero_or_one cT t k with hk0 | hk1
        · exact hk0
        · exact absurd hk1 hk_ne
      simp [hk0]
  have hsum_le :
      ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta cT t k * teno5NVDStencil t k ≤
        ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta cT t k :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  have hactive : ∃ k : Fin 3, teno5NVDDelta cT t k = 1 := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ k : Fin 3, teno5NVDChi t k < cT := by
      intro k
      rcases teno5NVDDelta_zero_or_one cT t k with hk0 | hk1
      · exact teno5NVDDelta_eq_zero_iff.mp hk0
      · exact absurd hk1 (hnone k)
    have hsum := sum_teno5NVDChi_eq_one ht
    rw [Fin.sum_univ_three] at hsum
    linarith [hlt 0, hlt 1, hlt 2]
  rcases hactive with ⟨k₀, hk₀⟩
  have hden_pos : 0 < ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta cT t k := by
    have hk_pos : 0 < teno5IdealWeights k₀ * teno5NVDDelta cT t k₀ := by
      rw [hk₀, mul_one]
      exact teno5IdealWeights_pos k₀
    exact lt_of_lt_of_le hk_pos (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (teno5IdealWeights_nonneg k) (teno5Delta_nonneg _ _ k))
      (Finset.mem_univ k₀))
  rw [teno5NVD_def]
  exact (div_le_one hden_pos).mpr hsum_le

private lemma teno5NVDChi_lt_of_smoothness_lt {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t < 1)
    {j k : Fin 3} (hsm : teno5NVDSmoothness t k < teno5NVDSmoothness t j) :
    teno5NVDChi t j < teno5NVDChi t k := by
  have htau_pos : 0 < teno5NVDTau t := by
    rw [teno5NVDTau_def, abs_of_pos (by linarith)]
    exact mul_pos (by norm_num) (by linarith)
  exact teno5NVDChi_lt_of_sm_lt (by linarith) ht1 htau_pos hsm

/-- Repaired TENO5 NVD upper-bound theorem: for any cut-off threshold
$10^{-4} \le C_T \le 1/3$, $\mathrm{teno5NVD}(C_T, t) \le 1$ holds for every $t \in (0, 1)$. -/
theorem teno5NVD_le_one_of_le_cutoff {cT : ℝ} (hcT : 1 / 10 ^ 4 ≤ cT) (hcT1 : cT ≤ 1 / 3) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, teno5NVD cT t ≤ 1 := by
  intro t ht
  have ht1 : t < 1 := ht.2
  by_cases hhalf : t ≤ 1 / 2
  · refine teno5NVD_le_one_of_active_le ht hcT1 (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
    · rw [teno5NVDStencil_zero]; linarith
    · rw [teno5NVDStencil_one]; linarith
    · rw [teno5NVDStencil_two]; linarith
  · push Not at hhalf
    have hchi01 : teno5NVDChi t 0 < teno5NVDChi t 1 := by
      refine teno5NVDChi_lt_of_smoothness_lt hhalf ht1 ?_
      rw [teno5NVDSmoothness_one, teno5NVDSmoothness_zero]
      have hdiff : (10 / 3 : ℝ) * t ^ 2 - ((13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4) =
          (4 - t) * (3 * t - 1) / 3 := by ring
      have hpos : 0 < (4 - t) * (3 * t - 1) / 3 :=
        div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
      linarith
    have hchi02 : teno5NVDChi t 0 < teno5NVDChi t 2 := by
      refine teno5NVDChi_lt_of_smoothness_lt hhalf ht1 ?_
      rw [teno5NVDSmoothness_two, teno5NVDSmoothness_zero]
      nlinarith
    by_cases h36 : t ≤ 36 / 47
    · by_cases hd0 : teno5NVDDelta cT t 0 = 1
      · have hchi0_ge : cT ≤ teno5NVDChi t 0 := teno5NVDDelta_eq_one_iff.mp hd0
        have hd1 : teno5NVDDelta cT t 1 = 1 :=
          teno5NVDDelta_eq_one_iff.mpr (hchi0_ge.trans hchi01.le)
        have hd2 : teno5NVDDelta cT t 2 = 1 :=
          teno5NVDDelta_eq_one_iff.mpr (hchi0_ge.trans hchi02.le)
        rw [teno5NVD_eq_of_delta_111 hd0 hd1 hd2]
        linarith
      · refine teno5NVD_le_one_of_active_le ht hcT1 (fun h ↦ absurd h hd0) (fun _ ↦ ?_) (fun _ ↦ ?_)
        · rw [teno5NVDStencil_one]; linarith
        · rw [teno5NVDStencil_two]; linarith
    · push Not at h36
      obtain ⟨hchi0_lt, hbound0_lt⟩ := teno5NVDChi_zero_lt ⟨h36, ht1⟩
      have hd0 : teno5NVDDelta cT t 0 = 0 :=
        teno5NVDDelta_eq_zero_iff.mpr ((hchi0_lt.trans hbound0_lt).trans_le hcT)
      by_cases h56 : t ≤ 5 / 6
      · by_cases hd1 : teno5NVDDelta cT t 1 = 1
        · have hchi12 : teno5NVDChi t 1 < teno5NVDChi t 2 := by
            refine teno5NVDChi_lt_of_smoothness_lt hhalf ht1 ?_
            rw [teno5NVDSmoothness_two, teno5NVDSmoothness_one]
            have hdiff :
                (13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4 - (10 / 3 : ℝ) * (1 - t) ^ 2 =
                  (3 + t) * (3 * t - 2) / 3 := by ring
            have hpos : 0 < (3 + t) * (3 * t - 2) / 3 :=
              div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
            linarith
          have hchi1_ge : cT ≤ teno5NVDChi t 1 := teno5NVDDelta_eq_one_iff.mp hd1
          have hd2 : teno5NVDDelta cT t 2 = 1 :=
            teno5NVDDelta_eq_one_iff.mpr (hchi1_ge.trans hchi12.le)
          rw [teno5NVD_eq_of_delta_011 hd0 hd1 hd2]
          linarith
        · refine teno5NVD_le_one_of_active_le ht hcT1 (fun h ↦ absurd h (by rw [hd0]; norm_num))
            (fun h ↦ absurd h hd1) (fun _ ↦ ?_)
          rw [teno5NVDStencil_two]; linarith
      · push Not at h56
        obtain ⟨hchi1_lt, hbound1_lt⟩ := teno5NVDChi_one_lt ⟨h56, ht1⟩
        have hd1 : teno5NVDDelta cT t 1 = 0 :=
          teno5NVDDelta_eq_zero_iff.mpr ((hchi1_lt.trans hbound1_lt).trans_le hcT)
        refine teno5NVD_le_one_of_active_le ht hcT1 (fun h ↦ absurd h (by rw [hd0]; norm_num))
          (fun h ↦ absurd h (by rw [hd1]; norm_num)) (fun _ ↦ ?_)
        rw [teno5NVDStencil_two]; linarith

/-- Concrete repaired NVD upper bound at $C_T = 10^{-4}$: for all $t \in (0, 1)$,
$\mathrm{teno5NVD}(10^{-4}, t) \le 1$. -/
theorem teno5NVD_ct4_le_one :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, teno5NVD (1 / 10 ^ 4) t ≤ 1 :=
  teno5NVD_le_one_of_le_cutoff le_rfl (by norm_num)

/-- End-to-end scale-independent NVD upper bound for TENO5 on any strictly increasing isolated
discontinuity profile `isolatedDiscontinuityProfile a m b i` (`a < m < b`) when
$10^{-4} \le C_T \le 1/3$ and $\varepsilon = 0$. -/
theorem teno5Recon_normalisedInterfaceVal_le_one {cT : ℝ}
    (hcT0 : 1 / 10 ^ 4 ≤ cT) (hcT1 : cT ≤ 1 / 3)
    {a m b : ℝ} (ham : a < m) (hmb : m < b) (i : ℤ) :
    normalisedInterfaceVal (isolatedDiscontinuityProfile a m b i)
        (teno5Recon 1 6 cT 0 (isolatedDiscontinuityProfile a m b i) i) i ≤ 1 := by
  have hab : a ≠ b := (ham.trans hmb).ne
  have hba : 0 < b - a := sub_pos.mpr (ham.trans hmb)
  have ht0 : 0 < (m - a) / (b - a) := div_pos (sub_pos.mpr ham) hba
  have ht1 : (m - a) / (b - a) < 1 := (div_lt_one hba).mpr (sub_lt_sub_right hmb a)
  rw [teno5_scale_independent zero_lt_one 6 hcT1 hab m ham.ne' hmb.ne i,
    ← teno5NVD_eq_normalisedInterfaceVal hcT1 ⟨ht0, ht1⟩]
  exact teno5NVD_le_one_of_le_cutoff hcT0 hcT1 ((m - a) / (b - a)) ⟨ht0, ht1⟩

end TENO5Cutoff1e5AndRepair

end Papers.arxiv_2411_06152
