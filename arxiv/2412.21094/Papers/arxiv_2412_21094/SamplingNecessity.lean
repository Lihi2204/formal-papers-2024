module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.SamplingInfNecessity

/-!
# Necessary Beurling Density Conditions for `L²`-Bargmann–Fock Sampling (Proposition 1, Theorem 3)

Formalization of Proposition 1 (`\label{sam-to-uni}`, `L988`–`L1026`), Theorem 3 (`\label{cct}`,
sharp `D^-(Z) \ge \alpha/\pi`, `L630`–`L633`, `L1028`–`L1042`), and critical-lattice refutations
of strict supercriticality (`D^-(Z) > \alpha/\pi`) and upward `\alpha`-openness
(`\alpha + \varepsilon`) in `arXiv:2412.21094v2`.

See `README.md#formalization-notes` for details on the critical-lattice counterexamples.
-/

public noncomputable section

open Complex MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal NNReal Real ComplexConjugate lp

namespace Papers.arxiv_2412_21094

private abbrev rExp := Real.exp
private abbrev cExp := Complex.exp
private abbrev wgt (α : ℝ) (z : ℂ) : ℝ := rExp (-(α / 2) * ‖z‖ ^ 2)

private lemma one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - rExp (-x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))

private lemma norm_ofReal_nn {c : ℝ} (hc : 0 ≤ c) : ‖(c : ℂ)‖ = c := by
  rw [Complex.norm_real, Real.norm_of_nonneg hc]

private lemma exp_wt_sq (α a r : ℝ) : (a * rExp (-(α / 2) * r)) ^ 2 = a ^ 2 * rExp (-α * r) := by
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring

/-! ### 5. Proposition 1 (`\label{sam-to-uni}`) and Theorem 3 (`\label{cct}`) -/

private lemma cylinderFockMode_sum_apply {α ν : ℝ} [Fact (0 < α)] (S : Finset ℤ) (c : ℤ → ℂ)
    (z : ℂ) :
    (∑ j ∈ S, (c j) • cylinderFockMode α ν j) z = ∑ j ∈ S, c j * cylinderFockMode α ν j z := by
  change (RKHS.coeCLM ℂ (∑ j ∈ S, (c j) • cylinderFockMode α ν j)) z = _
  rw [map_sum, Finset.sum_apply]; simp [map_smul, smul_eq_mul]

private lemma exists_eta_log_sq_lt {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ∃ η : ℝ, 0 < η ∧ η ≤ min (1 / 8) B ∧
      C * (1 + (1 / η + 1) * (|Real.log (η / B)| + 1)) * η ^ 2 < A := by
  let D : ℝ := C * (4 * Real.sqrt B + 3) + 1; have hD : 0 < D := by positivity
  let η : ℝ := min (min (1 / 8) B) ((A / D) ^ 2); have hη : 0 < η := by positivity
  have hηB : η ≤ B := (min_le_left _ _).trans (min_le_right _ _)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hlog : |Real.log (η / B)| ≤ 2 * Real.sqrt (B / η) := by
    have hneg : Real.log (η / B) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hB).mpr hηB)
    rw [abs_of_nonpos hneg, ← Real.log_inv, inv_div]
    have hsq_pos : 0 < Real.sqrt (B / η) := Real.sqrt_pos.mpr (div_pos hB hη)
    have hlog2 : Real.log (B / η) = 2 * Real.log (Real.sqrt (B / η)) := by
      conv_lhs => rw [← Real.sq_sqrt (div_nonneg hB.le hη.le)]; rw [Real.log_pow]; norm_num
    rw [hlog2]; linarith [Real.log_le_sub_one_of_pos hsq_pos]
  have hlog_eta : |Real.log (η / B)| * η ≤ 2 * Real.sqrt B * Real.sqrt η := by
    calc |Real.log (η / B)| * η
        ≤ (2 * Real.sqrt (B / η)) * η := mul_le_mul_of_nonneg_right hlog hη.le
      _ = 2 * Real.sqrt B * Real.sqrt η := by
          rw [Real.sqrt_div hB.le, mul_div_assoc']; have hsq := Real.mul_self_sqrt hη.le
          field_simp [Real.sqrt_ne_zero'.mpr hη]; nlinarith [hsq]
  have hsq_eta : η ≤ Real.sqrt η := by
    have h1 : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt hη1).trans_eq Real.sqrt_one
    calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη.le).symm
      _ ≤ 1 * Real.sqrt η := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt η := one_mul _
  have hsq2_eta : η ^ 2 ≤ Real.sqrt η := (by nlinarith : η ^ 2 ≤ η).trans hsq_eta
  have hfac : (1 + (1 / η + 1) * (|Real.log (η / B)| + 1)) * η ^ 2 ≤
      (4 * Real.sqrt B + 3) * Real.sqrt η := by
    rw [show (1 + (1 / η + 1) * (|Real.log (η / B)| + 1)) * η ^ 2 =
      η ^ 2 + (1 + η) * (|Real.log (η / B)| * η + η) by field_simp [hη.ne']]
    have h1 : |Real.log (η / B)| * η + η ≤ (2 * Real.sqrt B + 1) * Real.sqrt η := by linarith
    have h2 : (1 + η) * (|Real.log (η / B)| * η + η) ≤
        2 * ((2 * Real.sqrt B + 1) * Real.sqrt η) := by
      nlinarith [show 0 ≤ (2 * Real.sqrt B + 1) * Real.sqrt η by positivity]
    linarith
  have hsqrt_le : Real.sqrt η ≤ A / D :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨η, hη, min_le_left _ _, ?_⟩
  calc C * (1 + (1 / η + 1) * (|Real.log (η / B)| + 1)) * η ^ 2
      = C * ((1 + (1 / η + 1) * (|Real.log (η / B)| + 1)) * η ^ 2) := by ring
    _ ≤ C * ((4 * Real.sqrt B + 3) * Real.sqrt η) := mul_le_mul_of_nonneg_left hfac hC.le
    _ = (C * (4 * Real.sqrt B + 3)) * Real.sqrt η := by ring
    _ < D * Real.sqrt η := mul_lt_mul_of_pos_right (by dsimp [D]; linarith) (Real.sqrt_pos.mpr hη)
    _ ≤ D * (A / D) := mul_le_mul_of_nonneg_left hsqrt_le hD.le
    _ = A := mul_div_cancel₀ _ hD.ne'

private lemma fockMode_tail_bin_bound {α ν η R_band B_ν : ℝ} {L₀ N_max Q_cut : ℤ}
    (hα : 0 < α) (hL₀ : 1 ≤ (L₀ : ℝ)) (_hB_pos : 0 < B_ν) (hν : |ν| ≤ B_ν)
    (htail : (2 / (1 - rExp (-((π ^ 2 / α) / 2)))) * rExp (-((π ^ 2 / α) / 2) * (L₀ : ℝ)) ≤ η)
    (hR_eq : R_band = (π / α) * ((N_max : ℝ) + (L₀ : ℝ) + B_ν) + 2) (hQ_eq : Q_cut = ⌈R_band⌉)
    {a_coeff : ℤ → ℂ} (ha_norm : ∀ j : ℤ, ‖a_coeff j‖ ≤ rExp (-π ^ 2 * ((j : ℝ) + ν) ^ 2 / α))
    {ζ : ℂ} (hq : ¬ |⌊ζ.im⌋| ≤ Q_cut) :
    ‖∑ j ∈ Finset.Icc (-N_max) N_max, a_coeff j * cExp (((α / 2 : ℝ) : ℂ) * ζ ^ 2 +
        2 * π * I * ((j : ℂ) + (ν : ℂ)) * ζ)‖ * wgt α ζ ≤
      η * rExp (-((π ^ 2 / α) / 2) * (α / π) * (((|⌊ζ.im⌋| - Q_cut - 1 : ℤ) : ℝ))) := by
  push Not at hq; let c : ℝ := (π ^ 2 / α) / 2; have hc : 0 < c := by positivity
  let d_bin : ℝ := ((|⌊ζ.im⌋| - Q_cut - 1 : ℤ) : ℝ)
  have hd_nn : 0 ≤ d_bin := by dsimp [d_bin]; exact_mod_cast (by omega : 0 ≤ |⌊ζ.im⌋| - Q_cut - 1)
  have him_ge : R_band + d_bin ≤ |ζ.im| := by
    have hq_le : R_band ≤ (Q_cut : ℝ) := hQ_eq ▸ Int.le_ceil R_band
    rcases le_or_gt 0 (⌊ζ.im⌋ : ℤ) with hb0 | hb0
    · have := Int.floor_le ζ.im; dsimp [d_bin]; rw [abs_of_nonneg hb0]; push_cast
      linarith [le_abs_self ζ.im]
    · have := Int.lt_floor_add_one ζ.im; dsimp [d_bin]; rw [abs_of_neg hb0]; push_cast
      linarith [neg_le_abs ζ.im]
  have hR_mul : (α / π) * R_band = (N_max : ℝ) + (L₀ : ℝ) + B_ν + 2 * (α / π) := by
    rw [hR_eq]; field_simp [hα.ne', Real.pi_pos.ne']
  have hsub_u : (α / π) * |ζ.im| - |ν| ≤ |ν + (α / π) * ζ.im| := by
    have hsub := abs_sub_abs_le_abs_sub ((α / π) * ζ.im) (-ν)
    rwa [abs_mul, abs_of_pos (div_pos hα Real.pi_pos), abs_neg, sub_neg_eq_add, add_comm] at hsub
  have hu_ge : (N_max : ℝ) + (L₀ : ℝ) + (α / π) * d_bin ≤ |ν + (α / π) * ζ.im| := by
    have hmul := mul_le_mul_of_nonneg_left him_ge (div_nonneg hα.le Real.pi_pos.le)
    nlinarith [div_pos hα Real.pi_pos]
  have hju_ge : ∀ j ∈ Finset.Icc (-N_max) N_max,
      (L₀ : ℝ) + (α / π) * d_bin ≤ |(j : ℝ) + (ν + (α / π) * ζ.im)| := fun j hj ↦ by
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hj_lo : -(N_max : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj_hi : (j : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hj2
    rcases le_or_gt 0 (ν + (α / π) * ζ.im) with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hu_ge
      exact (by linarith : (L₀ : ℝ) + (α / π) * d_bin ≤ _).trans (le_abs_self _)
    · rw [abs_of_neg hu0] at hu_ge
      exact (by linarith : (L₀ : ℝ) + (α / π) * d_bin ≤ _).trans (neg_le_abs _)
  have hterm : ∀ j ∈ Finset.Icc (-N_max) N_max,
      ‖a_coeff j * cExp (((α / 2 : ℝ) : ℂ) * ζ ^ 2 +
          2 * π * I * ((j : ℂ) + (ν : ℂ)) * ζ)‖ * wgt α ζ ≤
        rExp (-c * (α / π) * d_bin) * rExp (-c * ((j : ℝ) + (ν + (α / π) * ζ.im)) ^ 2) :=
    fun j hj ↦ by
      refine (fockMode_weighted_le_exp_exact hα ha_norm j ζ).trans
        ((Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_add _ _))
      have hju := hju_ge j hj
      have hsq : ((L₀ : ℝ) + (α / π) * d_bin) ^ 2 ≤ ((j : ℝ) + (ν + (α / π) * ζ.im)) ^ 2 :=
        (sq_abs ((j : ℝ) + _)).symm ▸ pow_le_pow_left₀ (by positivity) hju 2
      have hge1 : 1 ≤ (L₀ : ℝ) + (α / π) * d_bin := by
        have hbin : 0 ≤ (α / π) * d_bin := by positivity
        linarith
      have hsq2 : (L₀ : ℝ) + (α / π) * d_bin ≤ ((L₀ : ℝ) + (α / π) * d_bin) ^ 2 := by nlinarith
      have hbin_le : (α / π) * d_bin ≤ ((j : ℝ) + (ν + (α / π) * ζ.im)) ^ 2 := by
        linarith [hL₀]
      have h2c : -(π ^ 2 / α) * ((j : ℝ) + (ν + (α / π) * ζ.im)) ^ 2 =
          -c * ((j : ℝ) + (ν + (α / π) * ζ.im)) ^ 2 +
            -c * ((j : ℝ) + (ν + (α / π) * ζ.im)) ^ 2 := by
        dsimp only [c]; ring
      rw [h2c]
      linarith [mul_le_mul_of_nonneg_left hbin_le hc.le]
  have hd_nn2 : 0 ≤ (α / π) * d_bin := by positivity
  refine ((mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans_eq
    (Finset.sum_mul _ _ _)).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_Icc_exp_neg_mul_sq_le hc hL₀ htail _ N_max
    fun j hj ↦ (by linarith [hju_ge j hj] : (L₀ : ℝ) ≤ |(j : ℝ) + (ν + (α / π) * ζ.im)|))
    (Real.exp_pos _).le

private lemma finite_sum_bin_maj_le {Z Z_k : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip) (w_k : ℂ)
    (hZk_eq : Z_k = (fun z : ℂ ↦ z - w_k) '' Z) {K_Z : ℕ}
    (hKZ : ∀ w ∈ cylinderStrip, (Z ∩ stripRect w 1).Finite ∧ (Z ∩ stripRect w 1).ncard ≤ K_Z)
    {Q_cut : ℤ} (hQ_nn : 0 ≤ Q_cut) {η c_geom : ℝ} (hη : 0 < η) (hc_geom : 0 < c_geom)
    (F : Finset Z_k) :
    ∑ ζ ∈ F, (if |⌊ζ.1.im⌋| ≤ Q_cut then 100 * η ^ 2
      else η ^ 2 * rExp (-c_geom * (((|⌊ζ.1.im⌋| - Q_cut - 1 : ℤ) : ℝ)))) ≤
      (K_Z : ℝ) * (100 * (2 * (Q_cut : ℝ) + 1) + 2 / (1 - rExp (-c_geom))) * η ^ 2 := by
  classical
  let bin : Z_k → ℤ := fun ζ ↦ ⌊ζ.1.im⌋; let C_geom : ℝ := 2 / (1 - rExp (-c_geom))
  have h1m := one_sub_exp_neg_pos hc_geom; have hC_geom : 0 < C_geom := by positivity
  let maj : Z_k → ℝ := fun ζ ↦ if |bin ζ| ≤ Q_cut then 100 * η ^ 2
    else η ^ 2 * rExp (-c_geom * (((|bin ζ| - Q_cut - 1 : ℤ) : ℝ)))
  change ∑ ζ ∈ F, maj ζ ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := bin) (t := F.image bin)
    fun ζ hζ ↦ Finset.mem_image_of_mem bin hζ]
  have hcard_bin : ∀ q : ℤ, ((F.filter fun ζ ↦ bin ζ = q).card : ℝ) ≤ (K_Z : ℝ) := fun q ↦ by
    let Fq := F.filter fun ζ ↦ bin ζ = q
    let center : ℂ := (((q : ℝ) + 1 / 2 + w_k.im : ℝ) : ℂ) * I
    have hsub : ((Fq.image fun ζ : Z_k ↦ ζ.1 + w_k) : Set ℂ) ⊆ Z ∩ stripRect center 1 := by
      intro w hw; obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.mp hw
      have hbq : bin ζ = q := (Finset.mem_filter.mp hζ).2
      obtain ⟨z, hzZ, hzw⟩ := (Set.ext_iff.mp hZk_eq ζ.1).mp ζ.2
      have hzeq : ζ.1 + w_k = z := by linear_combination -hzw
      refine ⟨hzeq ▸ hzZ, mem_stripRect_iff.mpr ⟨hZ_sub (hzeq ▸ hzZ), ?_, ?_⟩⟩
      · simp only [center, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
          add_zero]; have := Int.floor_le ζ.1.im; dsimp [bin] at hbq; rw [hbq] at this; linarith
      · simp only [center, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
          add_zero]; have := Int.lt_floor_add_one ζ.1.im; dsimp [bin] at hbq; rw [hbq] at this
        linarith
    have hfin_q := (hKZ center (mem_cylinderStrip_iff.mpr (by simp [center]))).1
    rw [← Finset.card_image_of_injective Fq (fun a b h ↦ Subtype.ext (add_right_cancel h)),
      ← Set.ncard_coe_finset]
    exact_mod_cast (Set.ncard_le_ncard hsub hfin_q).trans
      (hKZ center (mem_cylinderStrip_iff.mpr (by simp [center]))).2
  let inner_s := (F.image bin).filter fun q ↦ |q| ≤ Q_cut
  let outer_s := (F.image bin).filter fun q ↦ ¬ |q| ≤ Q_cut
  rw [← Finset.sum_filter_add_sum_filter_not (F.image bin) (fun q ↦ |q| ≤ Q_cut)]
  have h_in : ∑ q ∈ inner_s, ∑ ζ ∈ F.filter (fun ζ ↦ bin ζ = q), maj ζ ≤
      (K_Z : ℝ) * (100 * (2 * (Q_cut : ℝ) + 1)) * η ^ 2 := by
    have hpt : ∀ q ∈ inner_s, ∑ ζ ∈ F.filter (fun ζ ↦ bin ζ = q), maj ζ ≤
        (K_Z : ℝ) * (100 * η ^ 2) := fun q hq ↦ by
      refine (Finset.sum_le_sum (g := fun _ ↦ 100 * η ^ 2) fun ζ hζ ↦ ?_).trans ?_
      · dsimp [maj]; simp only [(Finset.mem_filter.mp hζ).2, (Finset.mem_filter.mp hq).2,
          ↓reduceIte, le_rfl]
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard_bin q) (by positivity)
    have hcard_in : (inner_s.card : ℝ) ≤ 2 * (Q_cut : ℝ) + 1 := by
      have hc1 : inner_s.card ≤ (Finset.Icc (-Q_cut) Q_cut).card :=
        Finset.card_le_card fun q hq ↦ Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hq).2)
      rw [Int.card_Icc] at hc1; exact_mod_cast (by omega : (inner_s.card : ℤ) ≤ 2 * Q_cut + 1)
    refine (Finset.sum_le_sum hpt).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    nlinarith [show 0 ≤ (K_Z : ℝ) * (100 * η ^ 2) by positivity]
  have h_out : ∑ q ∈ outer_s, ∑ ζ ∈ F.filter (fun ζ ↦ bin ζ = q), maj ζ ≤
      (K_Z : ℝ) * C_geom * η ^ 2 := by
    have hpt : ∀ q ∈ outer_s, ∑ ζ ∈ F.filter (fun ζ ↦ bin ζ = q), maj ζ ≤
        ((K_Z : ℝ) * η ^ 2) * rExp (-c_geom * (((|q| - Q_cut - 1 : ℤ) : ℝ))) := fun q hq ↦ by
      refine (Finset.sum_le_sum
        (g := fun _ ↦ η ^ 2 * rExp (-c_geom * (((|q| - Q_cut - 1 : ℤ) : ℝ))))
        fun ζ hζ ↦ ?_).trans ?_
      · dsimp [maj]; simp only [(Finset.mem_filter.mp hζ).2, (Finset.mem_filter.mp hq).2,
          ↓reduceIte, mul_comm (η ^ 2), le_rfl]
      · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hcard_bin q) (by positivity)) (by positivity)
    have hsum_q := sum_int_abs_gt_exp_le hc_geom Q_cut outer_s
      fun q hq ↦ not_le.mp (Finset.mem_filter.mp hq).2
    refine (Finset.sum_le_sum hpt).trans ?_; rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans_eq (by ring)
  linarith [show (K_Z : ℝ) * (100 * (2 * (Q_cut : ℝ) + 1) + C_geom) * η ^ 2 =
    (K_Z : ℝ) * (100 * (2 * (Q_cut : ℝ) + 1)) * η ^ 2 + (K_Z : ℝ) * C_geom * η ^ 2 by ring]

private lemma fock_Q_cut_bound {α ν η R_band : ℝ} (hpos : 0 < α) (hη : 0 < η) (K_Z : ℕ)
    {L₀ N_max Q_cut : ℤ} (hL₀ : 1 ≤ (L₀ : ℝ))
    (hL₀_hi : (L₀ : ℝ) ≤ |Real.log (η / (2 / (1 - rExp (-((π ^ 2 / α) / 2)))))| /
      ((π ^ 2 / α) / 2) + 2)
    (hNmax_le' : (N_max : ℝ) ≤ 4 * (|ν| + 2) +
      (2 * (4 * (2 + 2 / (1 - rExp (-(π ^ 2 / α)))) + 3) * (1 / η + 1) + 7) * (L₀ : ℝ))
    (hR_eq : R_band = (π / α) * ((N_max : ℝ) + (L₀ : ℝ) + (|ν| + 2)) + 2)
    (hQ_le_R : (Q_cut : ℝ) ≤ R_band + 1) :
    let c : ℝ := π ^ 2 / α
    let c_geom : ℝ := 2 * (c / 2) * (α / π)
    let pre_tail : ℝ := 2 / (1 - rExp (-(c / 2)))
    let C_unif : ℝ := 4 * (2 + 2 / (1 - rExp (-c)))
    let B_uni : ℝ := |ν| + 2
    let K_tot : ℝ := ((K_Z : ℝ) + 1) * (200 * (π / α) * (2 * (C_unif + 3) + 8) *
      (1 / (c / 2) + 2) + 1000 * (π / α) * B_uni + 1600 + 2 / (1 - rExp (-c_geom)))
    let Φ_factor : ℝ := 1 + (1 / η + 1) * (|Real.log (η / pre_tail)| + 1)
    (K_Z : ℝ) * (100 * (2 * (Q_cut : ℝ) + 1) + 2 / (1 - rExp (-c_geom))) ≤ K_tot * Φ_factor := by
  intro c c_geom pre_tail C_unif B_uni K_tot Φ_factor
  have hc : 0 < c := by positivity
  have hc_geom : 0 < c_geom := by positivity
  have h1m := one_sub_exp_neg_pos hc; have h1m2 := one_sub_exp_neg_pos (half_pos hc)
  have h1mg := one_sub_exp_neg_pos hc_geom
  have hpre_pos : 0 < pre_tail := by positivity
  have hC_unif : 0 < C_unif := by dsimp [C_unif]; positivity
  have hB_uni : 0 < B_uni := by positivity
  have hpa : 0 < π / α := div_pos Real.pi_pos hpos
  have hfac_ge : 1 ≤ Φ_factor := le_add_of_nonneg_right (by positivity)
  have hlog_le_fac : |Real.log (η / pre_tail)| + 1 ≤ Φ_factor := by
    dsimp [Φ_factor]; have h1 : 0 ≤ 1 / η := by positivity
    have h2 : 0 ≤ |Real.log (η / pre_tail)| + 1 := by positivity
    nlinarith
  have hL_bd : (L₀ : ℝ) ≤ (1 / (c / 2) + 2) * (|Real.log (η / pre_tail)| + 1) := by
    have h1 : (L₀ : ℝ) ≤ (1 / (c / 2)) * |Real.log (η / pre_tail)| + 2 := by
      dsimp [c, pre_tail] at hL₀_hi ⊢; ring_nf at hL₀_hi ⊢; linarith
    have : 0 ≤ (1 / (c / 2)) * |Real.log (η / pre_tail)| := by positivity
    linarith [show (1 / (c / 2) + 2) * (|Real.log (η / pre_tail)| + 1) =
      (1 / (c / 2)) * |Real.log (η / pre_tail)| + 2 + (1 / (c / 2) + 2 * |Real.log (η / pre_tail)|)
      by ring, show 0 ≤ 1 / (c / 2) + 2 * |Real.log (η / pre_tail)| by positivity]
  have h1 : 2 * (C_unif + 3) * (1 / η + 1) + 7 ≤ (2 * (C_unif + 3) + 7) * (1 / η + 1) := by
    have : 0 ≤ 1 / η := by positivity
    linarith [show (2 * (C_unif + 3) + 7) * (1 / η + 1) =
      2 * (C_unif + 3) * (1 / η + 1) + 7 + 7 * (1 / η) by ring]
  have h2 : ((2 * (C_unif + 3) + 7) * (1 / η + 1)) *
      ((1 / (c / 2) + 2) * (|Real.log (η / pre_tail)| + 1)) ≤
      (2 * (C_unif + 3) + 7) * (1 / (c / 2) + 2) * Φ_factor := by
    calc ((2 * (C_unif + 3) + 7) * (1 / η + 1)) *
          ((1 / (c / 2) + 2) * (|Real.log (η / pre_tail)| + 1))
        = ((2 * (C_unif + 3) + 7) * (1 / (c / 2) + 2)) *
            ((1 / η + 1) * (|Real.log (η / pre_tail)| + 1)) := by ring
      _ ≤ (2 * (C_unif + 3) + 7) * (1 / (c / 2) + 2) * Φ_factor :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hprod := (mul_le_mul h1 hL_bd (by linarith) (by positivity)).trans h2
  have hL_fac := hL_bd.trans (mul_le_mul_of_nonneg_left hlog_le_fac (by positivity))
  have h4B : 4 * B_uni ≤ 4 * B_uni * Φ_factor :=
    (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hfac_ge (by positivity))
  have hB_le_fac : B_uni ≤ B_uni * Φ_factor :=
    (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hfac_ge hB_uni.le)
  have hN' : (N_max : ℝ) ≤ 4 * B_uni + (2 * (C_unif + 3) * (1 / η + 1) + 7) * (L₀ : ℝ) := hNmax_le'
  have hNL : (N_max : ℝ) + (L₀ : ℝ) + B_uni ≤
      ((2 * (C_unif + 3) + 8) * (1 / (c / 2) + 2) + 5 * B_uni) * Φ_factor := by
    have hstep1 : (N_max : ℝ) + (L₀ : ℝ) + B_uni ≤
        (4 * B_uni + (2 * (C_unif + 3) * (1 / η + 1) + 7) * (L₀ : ℝ)) + ((L₀ : ℝ) + B_uni) := by
      linarith
    have hstep2 :
        (4 * B_uni + (2 * (C_unif + 3) * (1 / η + 1) + 7) * (L₀ : ℝ)) + ((L₀ : ℝ) + B_uni) ≤
        (4 * B_uni * Φ_factor + (2 * (C_unif + 3) + 7) * (1 / (c / 2) + 2) * Φ_factor) +
          ((1 / (c / 2) + 2) * Φ_factor + B_uni * Φ_factor) :=
      add_le_add (add_le_add h4B hprod) (add_le_add hL_fac hB_le_fac)
    exact hstep1.trans (hstep2.trans_eq (by ring))
  have hmul_pa : (π / α) * ((N_max : ℝ) + (L₀ : ℝ) + B_uni) ≤
      ((π / α) * (2 * (C_unif + 3) + 8) * (1 / (c / 2) + 2) + 5 * (π / α) * B_uni) * Φ_factor :=
    (mul_le_mul_of_nonneg_left hNL hpa.le).trans_eq (by ring)
  have hQ_le : (Q_cut : ℝ) ≤ (π / α) * ((N_max : ℝ) + (L₀ : ℝ) + B_uni) + 3 := by linarith
  have h100 : 100 * (2 * (Q_cut : ℝ) + 1) ≤
      (200 * (π / α) * (2 * (C_unif + 3) + 8) * (1 / (c / 2) + 2) +
        1000 * (π / α) * B_uni + 1600) * Φ_factor := by
    have : 700 ≤ 1600 * Φ_factor := by linarith
    linarith [show (200 * (π / α) * (2 * (C_unif + 3) + 8) * (1 / (c / 2) + 2) +
        1000 * (π / α) * B_uni + 1600) * Φ_factor =
      200 * (((π / α) * (2 * (C_unif + 3) + 8) * (1 / (c / 2) + 2) +
        5 * (π / α) * B_uni) * Φ_factor) + 1600 * Φ_factor by ring]
  have hgeom_le : 2 / (1 - rExp (-c_geom)) ≤ (2 / (1 - rExp (-c_geom))) * Φ_factor :=
    (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hfac_ge (by positivity))
  have hK_nn : 0 ≤ (200 * (π / α) * (2 * (C_unif + 3) + 8) * (1 / (c / 2) + 2) +
      1000 * (π / α) * B_uni + 1600 + 2 / (1 - rExp (-c_geom))) * Φ_factor := by positivity
  dsimp [K_tot]; refine (mul_le_mul_of_nonneg_left (add_le_add h100 hgeom_le)
    (Nat.cast_nonneg K_Z)).trans ?_
  rw [← add_mul]; exact (mul_le_mul_of_nonneg_right (by linarith : (K_Z : ℝ) ≤ (K_Z : ℝ) + 1)
    hK_nn).trans_eq (by ring)

/-- Every `L²`-sampling set for `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` is also a
weighted-supremum sampling set for `\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`. -/
theorem isCylinderFockInfSamplingSet_of_isCylinderFockSamplingSet {α ν : ℝ} [hα : Fact (0 < α)]
    {Z : Set ℂ} (hZ : IsCylinderFockSamplingSet α ν Z) :
    IsCylinderFockInfSamplingSet α ν Z := by
  classical
  have hpos : 0 < α := hα.out
  obtain ⟨hZ_sub, A, B, hA, _, hSamp⟩ := (isCylinderFockSamplingSet_iff_tsum α ν Z).mp hZ
  obtain ⟨_, K_Z, hKZ⟩ := (hasBoundedStripCounts_def Z).mp
    (HasBoundedStripCounts.of_isCylinderFockSamplingSet hZ)
  by_contra hnot
  choose g hg_mem hg_norm hg_samp using exists_unit_memCylinderFockInf_of_not_sampling hZ_sub hnot
  choose ξ _ hξ_lb using fun n : ℕ ↦ exists_strip_gt_half (hg_norm n)
  let m : ℕ → ℤ := fun n ↦ ⌊(α / π) * (ξ n).im⌋
  let w : ℕ → ℂ := fun n ↦ (((π / α) * (m n : ℝ) : ℝ) : ℂ) * I
  let f : ℕ → ℂ → ℂ := fun n ↦ cylinderWeylRaw α (-w n) (g n)
  let Z_n : ℕ → Set ℂ := fun n ↦ Papers.arxiv_2412_21094.reduceStripShift (-w n) Z
  let ζ : ℕ → ℂ := fun n ↦ ξ n - w n
  have hw_im : ∀ n : ℕ, (w n).im = (π / α) * (m n : ℝ) := fun n ↦ by simp [w]
  have hf_mem : ∀ n : ℕ,
      MemCylinderFockInf α ν (f n) ∧ cylinderFockInfNorm α (f n) = 1 := fun n ↦ by
    have h1 := memCylinderFockInf_cylinderWeylRaw (hg_mem n) (-w n)
    have hnu : ν - (α / π) * (-w n).im = ν + (m n : ℝ) := by
      simp only [neg_im, hw_im n]; field_simp [hpos.ne', Real.pi_pos.ne']; ring
    rwa [hnu, memCylinderFockInf_add_int_nu (m n), hg_norm n] at h1
  have hf_samp : ∀ n : ℕ, cylinderSampleInfNorm α (Z_n n) (f n) < 1 / (n + 1 : ℝ) := fun n ↦ by
    have h1 := cylinderSampleInfNorm_cylinderWeylRaw_reduceStripShift (hg_mem n).2.1 (-w n) Z
    change cylinderSampleInfNorm α (Z_n n) (f n) = cylinderSampleInfNorm α Z (g n) at h1
    rw [h1]; exact hg_samp n
  have hζ_im : ∀ n : ℕ, 0 ≤ (ζ n).im ∧ (ζ n).im ≤ π / α := fun n ↦ by
    have him : (ζ n).im = (ξ n).im - (π / α) * (m n : ℝ) := by simp [ζ, hw_im n]
    have hpa : 0 < π / α := div_pos Real.pi_pos hpos
    have h1 : (π / α) * (m n : ℝ) ≤ (ξ n).im :=
      (mul_le_mul_of_nonneg_left (Int.floor_le _) hpa.le).trans_eq
        (by field_simp [hpos.ne', Real.pi_pos.ne'])
    have h2 : (ξ n).im ≤ (π / α) * ((m n : ℝ) + 1) :=
      (by field_simp [hpos.ne', Real.pi_pos.ne'] :
          (ξ n).im = (π / α) * ((α / π) * (ξ n).im)).trans_le
        (mul_le_mul_of_nonneg_left (Int.lt_floor_add_one _).le hpa.le)
    rw [him]; exact ⟨by linarith, by linarith⟩
  have hζ_lb : ∀ n : ℕ, 1 / 2 < ‖f n (ζ n)‖ * wgt α (ζ n) := fun n ↦ by
    have h1 := norm_cylinderWeylRaw_mul_exp α (-w n) (g n) (ζ n)
    have heq : ζ n - (-w n) = ξ n := by dsimp [ζ]; ring
    rw [heq] at h1; change ‖f n (ζ n)‖ * _ = _ at h1; rw [h1]; exact hξ_lb n
  let c : ℝ := π ^ 2 / α; have hc : 0 < c := by positivity
  let c_geom : ℝ := 2 * (c / 2) * (α / π); have hc_geom : 0 < c_geom := by positivity
  let pre_tail : ℝ := 2 / (1 - rExp (-(c / 2)))
  have h1m2 := one_sub_exp_neg_pos (half_pos hc); have hpre_pos : 0 < pre_tail := by positivity
  let C_unif : ℝ := 4 * (2 + 2 / (1 - rExp (-c)))
  have hC_unif : 0 < C_unif := by have := one_sub_exp_neg_pos hc; dsimp [C_unif]; positivity
  let C_ker : ℝ := cylinderFockPointwiseConst α
  have hC_ker : 0 < C_ker := cylinderFockPointwiseConst_pos α
  let c_lo : ℝ := (1 / 4 / C_ker) ^ 2; have hc_lo : 0 < c_lo := by positivity
  let B_uni : ℝ := |ν| + 2; have hB_uni : 0 < B_uni := by positivity
  let K_tot : ℝ := ((K_Z : ℝ) + 1) * (200 * (π / α) * (2 * (C_unif + 3) + 8) *
    (1 / (c / 2) + 2) + 1000 * (π / α) * B_uni + 1600 + 2 / (1 - rExp (-c_geom)))
  have hK_tot : 0 < K_tot := by have := one_sub_exp_neg_pos hc_geom; dsimp [K_tot]; positivity
  obtain ⟨η, hη, hη_max, hη_lt⟩ := exists_eta_log_sq_lt (A := (A / 2) * c_lo) (B := pre_tail)
    (C := K_tot) (by positivity) hpre_pos hK_tot
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
  have hn_inv : 1 / (n + 1 : ℝ) ≤ η := (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    (by nlinarith [(div_lt_iff₀ hη).mp (hn.trans (by linarith : (n : ℝ) < (n : ℝ) + 1))])
  obtain ⟨L₀, N_max, R_band, a_coeff, Φ_fun, hL₀, hL₀_hi, htail_half, hNmax_le, hR_eq, hΦ_eq,
    hR_pos, _, _, ha_norm, hΦ_ζ, _, hΦ_all⟩ :=
    exists_cesaro_fockMode_approx hpos hη (hf_mem n).1 (hf_mem n).2 (ζ n)
  let Φ_hilb : CylinderFockSpace α ν :=
    ∑ j ∈ Finset.Icc (-N_max) N_max, (a_coeff j) • cylinderFockMode α ν j
  have hΦ_coe : ∀ z : ℂ, Φ_hilb z = Φ_fun z := fun z ↦ by
    rw [cylinderFockMode_sum_apply, hΦ_eq]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [cylinderFockMode_apply]; push_cast; rfl
  have hΦ_norm_lb : c_lo ≤ ‖Φ_hilb‖ ^ 2 := by
    have hη8 : η ≤ 1 / 8 := hη_max.trans (min_le_left _ _)
    have h1 : 1 / 4 ≤ ‖Φ_hilb (ζ n)‖ * wgt α (ζ n) := by rw [hΦ_coe]; linarith [hζ_lb n]
    have h3 : ‖Φ_hilb (ζ n)‖ * wgt α (ζ n) ≤ C_ker * ‖Φ_hilb‖ := by
      refine (mul_le_mul_of_nonneg_right (Φ_hilb.norm_apply_le (ζ n))
        (Real.exp_pos _).le).trans_eq ?_
      dsimp [C_ker, wgt]
      rw [mul_right_comm, mul_assoc (cylinderFockPointwiseConst α), ← Real.exp_add]
      simp
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀' hC_ker).mpr (h1.trans h3)) 2
  let Q_cut : ℤ := ⌈R_band⌉; have hQ_nn : 0 ≤ Q_cut := Int.ceil_nonneg hR_pos.le
  have hB_le : |ν| + (α / π) * |(ζ n).im| + 1 ≤ B_uni := by
    rw [abs_of_nonneg (hζ_im n).1]
    have h1 : (α / π) * (ζ n).im ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hζ_im n).2 (div_nonneg hpos.le Real.pi_pos.le)).trans_eq
        (by field_simp [hpos.ne', Real.pi_pos.ne'])
    dsimp [B_uni]; linarith
  have hw_grid : ∃ k : ℤ, (w n).im = (k : ℝ) * (π / α) := ⟨m n, by rw [hw_im n]; ring⟩
  let Ψ_hilb : CylinderFockSpace α ν := cylinderWeyl α ν (w n) hw_grid Φ_hilb
  have hΨ_norm : ‖Ψ_hilb‖ = ‖Φ_hilb‖ := (cylinderWeyl α ν (w n) hw_grid).norm_map Φ_hilb
  have hZ_sum := hSamp Ψ_hilb
  have htsum_Zn_summable :
      Summable (fun z : Z_n n ↦ ‖Φ_hilb z‖ ^ 2 * rExp (-α * ‖(z : ℂ)‖ ^ 2)) := by
    obtain ⟨_, _, _, _, _, hZn_all⟩ := (isCylinderFockSamplingSet_iff_tsum α ν (Z_n n)).mp
      (hZ.reduceStripShift (w := -w n) ⟨-m n, by
        simp [neg_im, hw_im n]; field_simp [hpos.ne', Real.pi_pos.ne']⟩)
    exact (hZn_all Φ_hilb).1
  have htsum_Zn_le : (∑' z : Z_n n, ‖Φ_hilb z‖ ^ 2 * rExp (-α * ‖(z : ℂ)‖ ^ 2)) ≤
      (K_Z : ℝ) * (100 * (2 * (Q_cut : ℝ) + 1) + 2 / (1 - rExp (-c_geom))) * η ^ 2 := by
    refine htsum_Zn_summable.tsum_le_of_sum_le fun F_fin ↦ (Finset.sum_le_sum fun z _ ↦ ?_).trans
      (finite_sum_bin_maj_le hZ_sub (w n) (reduceStripShift_eq_image_sub hZ_sub (by simp [w])) hKZ
        hQ_nn hη hc_geom F_fin)
    rw [hΦ_coe, ← exp_wt_sq α]; split_ifs with hq
    · have h1 : ‖Φ_fun z‖ * wgt α z.1 ≤ 10 * η := by
        have h3 := (norm_mul_exp_le_cylinderSampleInfNorm
          (reduceStripShift_subset_cylinderStrip _ _)
          (hf_mem n).1 z.2).trans (hf_samp n).le
        linarith [hΦ_all z.1]
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
    · have h1 := fockMode_tail_bin_bound hpos hL₀
        (by positivity : 0 < |ν| + (α / π) * |(ζ n).im| + 1)
        (by linarith [abs_nonneg ν, show 0 ≤ (α / π) * |(ζ n).im| by positivity])
        htail_half hR_eq rfl ha_norm hq
      rw [← congrFun hΦ_eq z.1] at h1
      refine (pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; dsimp only [c_geom, c, Q_cut]; congr 2; ring
  have htsum_Z_le : (∑' z : Z, ‖Ψ_hilb z‖ ^ 2 * rExp (-α * ‖(z : ℂ)‖ ^ 2)) ≤
      (∑' z : Z_n n, ‖Φ_hilb z‖ ^ 2 * rExp (-α * ‖(z : ℂ)‖ ^ 2)) := by
    let emb : Z → Z_n n := fun z ↦ ⟨reduceStrip (z.1 + (-w n)), by
      dsimp [Z_n]; rw [reduceStripShift_def]; exact ⟨z.1, z.2, rfl⟩⟩
    have hemb_inj : Function.Injective emb := fun z₁ z₂ heq ↦ Subtype.ext
      (injOn_reduceStrip_add hZ_sub (-w n) z₁.2 z₂.2 (congrArg Subtype.val heq))
    refine hZ_sum.1.tsum_le_tsum_of_inj emb hemb_inj (fun _ _ ↦ by positivity) (fun z ↦ ?_)
      htsum_Zn_summable
    have hval1 : ‖Ψ_hilb z‖ * wgt α z.1 = ‖Φ_hilb (z.1 - w n)‖ * wgt α (z.1 - w n) := by
      dsimp [Ψ_hilb]; rw [cylinderWeyl_apply, norm_cylinderWeylRaw_mul_exp]
    have hval2 : ‖Φ_hilb (emb z)‖ * wgt α ((emb z : Z_n n) : ℂ) =
        ‖Φ_hilb (z.1 - w n)‖ * wgt α (z.1 - w n) := by
      dsimp [emb]; rw [norm_mul_exp_reduceStrip_of_isCylinderQuasiPeriodic
        Φ_hilb.isCylinderQuasiPeriodic, sub_eq_add_neg]
    rw [← exp_wt_sq α, ← exp_wt_sq α, hval1, hval2]
  have hNmax_B : (N_max : ℝ) ≤ 4 * (|ν| + 2) +
      (2 * (4 * (2 + 2 / (1 - rExp (-(π ^ 2 / α)))) + 3) * (1 / η + 1) + 7) * (L₀ : ℝ) :=
    hNmax_le.trans (by linarith)
  let R_uni : ℝ := (π / α) * ((N_max : ℝ) + (L₀ : ℝ) + (|ν| + 2)) + 2
  have hQ_le_Ru : (Q_cut : ℝ) ≤ R_uni + 1 := by
    have hR_le : R_band ≤ R_uni := by
      rw [hR_eq]; dsimp [R_uni]; linarith [mul_le_mul_of_nonneg_left (by linarith :
        (N_max : ℝ) + (L₀ : ℝ) + (|ν| + (α / π) * |(ζ n).im| + 1) ≤
          (N_max : ℝ) + (L₀ : ℝ) + (|ν| + 2)) (div_nonneg Real.pi_pos.le hpos.le)]
    exact (Int.ceil_lt_add_one R_band).le.trans (by linarith)
  have hQ_bound := fock_Q_cut_bound (ν := ν) (R_band := R_uni) hpos hη K_Z hL₀ hL₀_hi hNmax_B rfl
    hQ_le_Ru
  have h1 : A * c_lo ≤
      (K_Z : ℝ) * (100 * (2 * (Q_cut : ℝ) + 1) + 2 / (1 - rExp (-c_geom))) * η ^ 2 :=
    (mul_le_mul_of_nonneg_left hΦ_norm_lb hA.le).trans
      ((by rw [← hΨ_norm] : A * ‖Φ_hilb‖ ^ 2 = A * ‖Ψ_hilb‖ ^ 2).le.trans
        (hZ_sum.2.1.trans (htsum_Z_le.trans htsum_Zn_le)))
  have h2 : (K_Z : ℝ) * (100 * (2 * (Q_cut : ℝ) + 1) + 2 / (1 - rExp (-c_geom))) * η ^ 2 ≤
      K_tot * (1 + (1 / η + 1) * (|Real.log (η / pre_tail)| + 1)) * η ^ 2 := by
    dsimp only [K_tot, pre_tail, c_geom]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hQ_bound (sq_nonneg η)
  linarith [h1.trans h2, hη_lt, (by positivity : 0 < A * c_lo)]

private lemma isCylinderWeakLimitSet_self (α : ℝ) {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip) :
    IsCylinderWeakLimitSet α Z Z := by
  rw [isCylinderWeakLimitSet_def]
  refine ⟨fun _ ↦ 0, id, strictMono_id, fun _ ↦ ⟨0, by simp⟩, ?_⟩
  rw [isCylinderWeakLimit_def]
  refine ⟨hZ_sub, fun _ ↦ by simpa [reduceStripShift_zero hZ_sub] using hZ_sub,
    fun R _ ε hε ↦ ⟨0, fun n _ ↦ ?_⟩⟩
  rw [reduceStripShift_zero hZ_sub]
  exact ⟨fun z hz _ ↦ ⟨z, hz, 0, by simpa using hε⟩, fun ζ hζ _ ↦ ⟨ζ, hζ, 0, by simpa using hε⟩⟩

/-- **Proposition 1 (`\label{sam-to-uni}`, `L988`–`L1026`)**: every separated sampling set `Z` for
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` is a set of uniqueness for
`\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`. -/
theorem IsCylinderFockInfUniquenessSet.of_isCylinderFockSamplingSet {α ν : ℝ} [hα : Fact (0 < α)]
    {Z : Set ℂ} (hZ_sep : IsCylinderSeparated Z) (hZ : IsCylinderFockSamplingSet α ν Z) :
    IsCylinderFockInfUniquenessSet α ν Z :=
  (isCylinderWeakLimitSet_self α ((isCylinderSeparated_def Z).mp hZ_sep).1
    |>.isCylinderFockInfUniquenessSet_of_isCylinderFockInfSamplingSet hα.out
      (isCylinderFockInfSamplingSet_of_isCylinderFockSamplingSet hZ))

/-- **Theorem 3 (`\label{cct}`, separated subset extraction, `L630`–`L633`, `L1028`–`L1042`)**:
every sampling set `Z` for `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` contains a
uniformly separated subset `Z' \subseteq Z` with lower Beurling density `D^-(Z') \ge \alpha/\pi`. -/
theorem IsCylinderFockSamplingSet.exists_separated_lowerBeurlingDensity_ge
    {α ν : ℝ} [hα : Fact (0 < α)] {Z : Set ℂ} (hZ : IsCylinderFockSamplingSet α ν Z) :
    ∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧ α / Real.pi ≤ cylinderLowerBeurlingDensity Z' :=
  (isCylinderFockInfSamplingSet_of_isCylinderFockSamplingSet
    hZ).exists_separated_lowerBeurlingDensity_ge hα.out

/-- **Theorem 3 (`\label{cct}`, lower bound, `L630`–`L633`, `L1028`–`L1042`)**:
every sampling set `Z` for `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` satisfies
`D^-(Z) \ge \alpha/\pi`. -/
theorem IsCylinderFockSamplingSet.lowerBeurlingDensity_ge
    {α ν : ℝ} [hα : Fact (0 < α)] {Z : Set ℂ} (hZ : IsCylinderFockSamplingSet α ν Z) :
    α / Real.pi ≤ cylinderLowerBeurlingDensity Z :=
  (isCylinderFockInfSamplingSet_of_isCylinderFockSamplingSet hZ).lowerBeurlingDensity_ge
    hα.out (HasBoundedStripCounts.of_isCylinderFockSamplingSet hZ)

/-! ### 6. Critical-Lattice Counterexamples to Strict Supercriticality and Upward Openness -/

/-- At `\alpha = \pi` and `\nu = 0`, the critical vertical lattice `Z = \{i n : n \in \mathbb{Z}\}`
is separated, has exact lower Beurling density `D^-(Z) = 1 = \alpha/\pi`, and is a sampling set
for `\mathcal{F}_{2,0}^\pi(\mathbb{C}/\mathbb{Z})`, refuting the strict density inequalities and
upward `\alpha`-openness claimed in `arXiv:2412.21094v2`. -/
theorem critical_lattice_isCylinderFockSamplingSet :
    let Z : Set ℂ := vertStripLattice 0 1
    IsCylinderSeparated Z ∧
      cylinderLowerBeurlingDensity Z = 1 ∧
      IsCylinderFockSamplingSet Real.pi 0 Z := by
  let Z : Set ℂ := vertStripLattice 0 1; let instPi : Fact (0 < π) := ⟨Real.pi_pos⟩
  have hZ_sub : Z ⊆ cylinderStrip := vertStripLattice_subset_cylinderStrip le_rfl zero_lt_one
  refine ⟨isCylinderSeparated_vertStripLattice le_rfl zero_lt_one zero_lt_one,
    by simpa [Z] using cylinderLowerBeurlingDensity_vertStripLattice le_rfl zero_lt_one zero_lt_one,
    ?_⟩
  rw [@isCylinderFockSamplingSet_def π 0 instPi Z]; refine ⟨hZ_sub, ?_⟩
  have hstar : star '' Z = Z := by
    ext w; simp only [Z, mem_image, mem_vertStripLattice_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨-n, by simp [conj_I]⟩
    · rintro ⟨n, rfl⟩; exact ⟨(0 : ℂ) + (((1 * ((-n : ℤ) : ℝ)) : ℝ) : ℂ) * I, ⟨-n, rfl⟩, by
        simp [conj_I]⟩
  rw [← hstar, ← isHilbertFrame_thetaGaborFamily_iff_rkhs 0 Z]
  let e : ℤ ≃ Z :=
    { toFun := fun n ↦ ⟨(0 : ℂ) + (((1 * (n : ℝ)) : ℝ) : ℂ) * I,
        mem_vertStripLattice_iff.mpr ⟨n, rfl⟩⟩
      invFun := fun z ↦ ⌊z.1.im⌋
      left_inv := fun n ↦ by simp
      right_inv := fun z ↦ by obtain ⟨n, hn⟩ := mem_vertStripLattice_iff.mp z.2; ext; simp [hn] }
  let θ₀ : ℝ → ℂ := periodizeQuasi 0 Gabor.gaussianWindow
  have hθ₀_qp : IsQuasiPeriodic 0 θ₀ := isQuasiPeriodic_periodizeQuasi 0 _
  have hθ₀_memLp : MemLp θ₀ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    memLp_Ico_periodizeQuasi 0 Gabor.memWienerShiftSpace_gaussianWindow
  let c_lo : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * rExp (-π)
  let c_hi : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * (2 + 2 / (1 - rExp (-π)))
  have hc_lo : 0 < c_lo := by dsimp [c_lo]; positivity
  have hc_hi : 0 < c_hi := by have := one_sub_exp_neg_pos Real.pi_pos; dsimp [c_hi]; positivity
  have hθ_eq : ∀ t : ℝ, θ₀ t = ∑' k : ℤ, Gabor.gaussianWindow (t - (k : ℝ)) := fun t ↦ by
    dsimp [θ₀]; simp only [periodizeQuasi_apply, ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have hθ₀_bounds : ∀ t ∈ Set.Ico (0 : ℝ) 1, c_lo ≤ ‖θ₀ t‖ ∧ ‖θ₀ t‖ ≤ c_hi := fun t ht ↦ by
    have hsum_g : Summable (fun k : ℤ ↦ Gabor.gaussianWindow (t - (k : ℝ))) :=
      Summable.of_norm_bounded ((summable_exp_neg_mul_sq_shift Real.pi_pos (-t)).mul_left
        ((2 : ℝ) ^ (1 / 4 : ℝ))) fun k ↦ by
          rw [Gabor.gaussianWindow_apply, norm_mul, norm_ofReal_nn (by positivity),
            Complex.norm_exp,
            ← ofReal_neg, ofReal_re]
          exact le_of_eq (by congr 2; ring)
    have hre_lb : c_lo ≤ (θ₀ t).re := by
      rw [hθ_eq t]; change c_lo ≤ reCLM (∑' k : ℤ, Gabor.gaussianWindow (t - (k : ℝ)))
      rw [reCLM.map_tsum hsum_g]
      have h0_le := (reCLM.summable hsum_g).le_tsum (0 : ℤ) fun k _ ↦ by
        rw [Gabor.gaussianWindow_apply, reCLM_apply, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul,
          ofReal_re]; positivity
      refine le_trans ?_ h0_le
      rw [Gabor.gaussianWindow_apply, reCLM_apply, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul,
        ofReal_re, Int.cast_zero, sub_zero]
      have ht_sq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
        (by positivity)
    have hub_t : ‖θ₀ t‖ ≤ c_hi := by
      rw [hθ_eq t]
      calc ‖∑' k : ℤ, Gabor.gaussianWindow (t - (k : ℝ))‖
          ≤ ∑' k : ℤ, ‖Gabor.gaussianWindow (t - (k : ℝ))‖ := norm_tsum_le_tsum_norm hsum_g.norm
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ∑' k : ℤ, rExp (-π * ((k : ℝ) + (-t)) ^ 2) := by
            rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
            rw [Gabor.gaussianWindow_apply, norm_mul, norm_ofReal_nn (by positivity),
              Complex.norm_exp,
              ← ofReal_neg, ofReal_re]; congr 2; ring
        _ ≤ c_hi := mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_sq_shift_le Real.pi_pos (-t))
            (by positivity)
    exact ⟨hre_lb.trans (re_le_norm _), hub_t⟩
  refine ⟨c_lo ^ 2, c_hi ^ 2, ?_⟩
  rw [← isHilbertFrame_comp_equiv_iff e, isHilbertFrame_iff]
  refine ⟨by positivity, pow_le_pow_left₀ hc_lo.le ((hθ₀_bounds 0 ⟨le_rfl, zero_lt_one⟩).1.trans
    (hθ₀_bounds 0 ⟨le_rfl, zero_lt_one⟩).2) 2, fun f ↦ ?_⟩
  let g_fun : ℝ → ℂ := fun t ↦ conj (θ₀ t) * f t
  have hg_qp : IsQuasiPeriodic 0 g_fun := by
    have hf_qp := isQuasiPeriodic_iff.mp (isQuasiPeriodic_coe f)
    rw [isQuasiPeriodic_iff] at hθ₀_qp ⊢; intro t m; dsimp [g_fun]; rw [hθ₀_qp t m, hf_qp t m]; simp
  have hg_memLp : MemLp g_fun 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    refine ((memLp_Ico_coe f).norm.const_mul c_hi).mono
      ((continuous_star.comp_aestronglyMeasurable hθ₀_memLp.aestronglyMeasurable).mul
        (memLp_Ico_coe f).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    dsimp [g_fun]
    rw [norm_mul, RCLike.norm_conj, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hθ₀_bounds t ht).2 (norm_nonneg _)
  let g : QuasiPeriodicL2 0 := ofQuasiPeriodic hg_qp hg_memLp
  have hinner_eq : ∀ n : ℤ,
      ⟪(thetaGaborFamily 0 Z ∘ e) n, f⟫_ℂ = ⟪quasiPeriodicModeBasis 0 n, g⟫_ℂ := fun n ↦ by
    rw [inner_eq_integral_Ico, inner_eq_integral_Ico]; refine integral_congr_ae ?_
    have h1 := coeFn_periodizeQuasiLp_Ico 0
      (MemWienerShiftSpace.timeFreqShift Gabor.memWienerShiftSpace_gaussianWindow 0 (n : ℝ))
    filter_upwards [h1, coeFn_quasiPeriodicMode_Ico 0 n, coeFn_ofQuasiPeriodic_Ico hg_qp hg_memLp]
      with t ht1 ht2 ht3
    have hframe_t : ((thetaGaborFamily 0 Z ∘ e) n : ℝ → ℂ) t =
        cExp (2 * π * I * (n : ℂ) * (t : ℂ)) * θ₀ t := by
      have he_val : (e n).1.re = 0 ∧ (e n).1.im = (n : ℝ) := by simp [e]
      rw [Function.comp_apply, thetaGaborFamily_def, he_val.1, he_val.2, ht1, periodizeQuasi_apply,
        hθ_eq t, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [Gabor.timeFreqShiftFun_apply]
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul, sub_zero]
      have hexp : cExp (2 * π * I * ((n : ℤ) : ℂ) * ((t - (k : ℝ) : ℝ) : ℂ)) =
          cExp (2 * π * I * ((n : ℤ) : ℂ) * (t : ℂ)) := by
        dsimp only [cExp]
        have hid : 2 * π * I * ((n : ℤ) : ℂ) * ((t - (k : ℝ) : ℝ) : ℂ) +
            ((n * k : ℤ) : ℤ) * (2 * π * I) = 2 * π * I * ((n : ℤ) : ℂ) * (t : ℂ) := by
          push_cast; ring
        rw [← mul_one (Complex.exp (2 * π * I * ((n : ℤ) : ℂ) * _)),
          ← exp_int_mul_two_pi_mul_I (n * k), ← Complex.exp_add, hid]
      dsimp only [cExp] at hexp ⊢; push_cast at hexp ⊢; rw [hexp, mul_assoc]
    change (starRingEnd ℂ (((thetaGaborFamily 0 Z ∘ e) n : ℝ → ℂ) t)) * (f : ℝ → ℂ) t =
      (starRingEnd ℂ ((quasiPeriodicModeBasis 0 n : ℝ → ℂ) t)) * (g : ℝ → ℂ) t
    rw [quasiPeriodicModeBasis_apply, hframe_t, ht2, ht3]; dsimp [g_fun]
    simp only [add_zero, map_mul]
    ring
  let b := quasiPeriodicModeBasis 0
  have hparseval : HasSum (fun n : ℤ ↦ ‖⟪b n, g⟫_ℂ‖ ^ 2) (‖g‖ ^ 2) := by
    have hs := reCLM.hasSum (b.hasSum_inner_mul_inner g g)
    rw [show reCLM ⟪g, g⟫_ℂ = ‖g‖ ^ 2 by rw [reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast]
      at hs
    refine hs.congr_fun fun n ↦ ?_
    have h1 : ⟪g, b n⟫_ℂ * ⟪b n, g⟫_ℂ = ((‖⟪b n, g⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm, conj_mul', ← ofReal_pow]
    rw [reCLM_apply, h1, ofReal_re]
  have hparseval' : HasSum (fun n : ℤ ↦ ‖⟪(thetaGaborFamily 0 Z ∘ e) n, f⟫_ℂ‖ ^ 2) (‖g‖ ^ 2) :=
    hparseval.congr_fun fun n ↦ by rw [hinner_eq n]
  have hnorm_g : ‖g‖ ^ 2 = ∫ t in Set.Ico (0 : ℝ) 1, ‖θ₀ t‖ ^ 2 * ‖f t‖ ^ 2 := by
    rw [norm_sq_eq_integral_Ico]; refine integral_congr_ae ?_
    filter_upwards [coeFn_ofQuasiPeriodic_Ico hg_qp hg_memLp] with t ht
    rw [ht]; dsimp [g_fun]; rw [norm_mul, RCLike.norm_conj, mul_pow]
  have hint_f : IntegrableOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (Set.Ico (0 : ℝ) 1) :=
    (memLp_Ico_coe f).norm.integrable_sq
  have hint_θf : IntegrableOn (fun t : ℝ ↦ ‖θ₀ t‖ ^ 2 * ‖f t‖ ^ 2) (Set.Ico (0 : ℝ) 1) := by
    refine Integrable.congr ((memLp_Ico_coe g).norm.integrable_sq) ?_
    filter_upwards [coeFn_ofQuasiPeriodic_Ico hg_qp hg_memLp] with t ht
    rw [ht]; dsimp [g_fun]; rw [norm_mul, RCLike.norm_conj, mul_pow]
  refine ⟨hparseval'.summable, ?_, ?_⟩
  · rw [hparseval'.tsum_eq, hnorm_g, norm_sq_eq_integral_Ico, ← integral_const_mul]
    exact setIntegral_mono_on (hint_f.const_mul _) hint_θf measurableSet_Ico fun t ht ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc_lo.le (hθ₀_bounds t ht).1 2) (sq_nonneg _)
  · rw [hparseval'.tsum_eq, hnorm_g, norm_sq_eq_integral_Ico, ← integral_const_mul]
    exact setIntegral_mono_on hint_θf (hint_f.const_mul _) measurableSet_Ico fun t ht ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hθ₀_bounds t ht).2 2)
        (sq_nonneg _)

/-- For every `\varepsilon > 0`, the critical vertical lattice `Z = \{i n : n \in \mathbb{Z}\}`
fails to be a sampling set for
`\mathcal{F}_{\infty,0}^{\pi + \varepsilon}(\mathbb{C}/\mathbb{Z})`. -/
theorem not_isCylinderFockInfSamplingSet_add_pi_critical_lattice {ε : ℝ} (hε : 0 < ε) :
    ¬ IsCylinderFockInfSamplingSet (Real.pi + ε) 0 (vertStripLattice 0 1) := by
  intro hSamp
  have hbdd :=
    (isCylinderSeparated_vertStripLattice le_rfl zero_lt_one zero_lt_one).hasBoundedStripCounts
  have hdens : cylinderLowerBeurlingDensity (vertStripLattice 0 1) = 1 := by
    simpa using cylinderLowerBeurlingDensity_vertStripLattice le_rfl zero_lt_one zero_lt_one
  have hnot := not_lowerBeurlingDensity_lt_of_sampling_zero (by linarith [Real.pi_pos]) hbdd hSamp
  rw [hdens] at hnot; exact hnot ((lt_div_iff₀ Real.pi_pos).mpr (by linarith))

/-- Refutation of the upward `\alpha`-openness statement of Lemma 4 (`\label{lemma2}`, `L845` of
`arXiv:2412.21094v2`) at the critical lattice `Z = \{i n : n \in \mathbb{Z}\}`, `\alpha = \pi`. -/
theorem not_lemma4_add_epsilon :
    ¬ (∀ {α ν : ℝ}, 0 < α → ∀ {Z : Set ℂ}, IsCylinderFockInfSamplingSet α ν Z →
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → IsCylinderFockInfSamplingSet (α + ε) ν Z) := by
  intro hall; let instPi : Fact (0 < π) := ⟨Real.pi_pos⟩
  obtain ⟨ε₀, hε₀, hup⟩ := hall Real.pi_pos
    (@isCylinderFockInfSamplingSet_of_isCylinderFockSamplingSet π 0 instPi _
      critical_lattice_isCylinderFockSamplingSet.2.2)
  exact not_isCylinderFockInfSamplingSet_add_pi_critical_lattice (half_pos hε₀)
    (hup (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀))

/-- Refutation of the strict supercriticality inequality `D^-(Z') > \alpha/\pi` in Theorem 4
(`\\label{SampInf}`, `L637` of `arXiv:2412.21094v2`) at `Z = \\{i n : n \\in \\mathbb{Z}\\}`,
`\\alpha = \\pi`. -/
theorem not_theorem4_strict_gt :
    ¬ (∀ {α ν : ℝ}, 0 < α → ∀ {Z : Set ℂ}, IsCylinderFockInfSamplingSet α ν Z →
      ∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧ α / Real.pi < cylinderLowerBeurlingDensity Z') := by
  intro hall; let instPi : Fact (0 < π) := ⟨Real.pi_pos⟩
  obtain ⟨hsep, hdens, hsamp2⟩ := critical_lattice_isCylinderFockSamplingSet
  obtain ⟨Z', hsub, _, hgt⟩ := hall Real.pi_pos
    (@isCylinderFockInfSamplingSet_of_isCylinderFockSamplingSet π 0 instPi _ hsamp2)
  have hmono := cylinderLowerBeurlingDensity_mono hsub hsep.hasBoundedStripCounts
  rw [hdens] at hmono
  rw [div_self Real.pi_ne_zero] at hgt
  linarith

/-- Refutation of the strict supercriticality inequality `D^-(Z) > \alpha/\pi` in Theorem 3
(`\label{cct}`, `L632` of `arXiv:2412.21094v2`) at `Z = \{i n : n \in \mathbb{Z}\}`,
`\alpha = \pi`. -/
theorem not_theorem3_strict_gt :
    ¬ (∀ {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}, IsCylinderFockSamplingSet α ν Z →
      α / Real.pi < cylinderLowerBeurlingDensity Z) := by
  intro hall; let instPi : Fact (0 < π) := ⟨Real.pi_pos⟩
  obtain ⟨_, hdens, hsamp2⟩ := critical_lattice_isCylinderFockSamplingSet
  have hgt := @hall π 0 instPi (vertStripLattice 0 1) hsamp2
  rw [hdens, div_self Real.pi_ne_zero] at hgt; exact lt_irrefl 1 hgt

end Papers.arxiv_2412_21094
