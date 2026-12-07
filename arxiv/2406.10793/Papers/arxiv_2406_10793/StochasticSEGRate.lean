module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "Symplectic
   Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem",
   arXiv:2406.10793, https://arxiv.org/abs/2406.10793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10793.StochasticSEG

/-!
# Section 6 & Appendix B: SSEG+ Expected Lyapunov Recursion (`arxiv-2406.10793`)

Formalizes the expected Lyapunov recursion (`thm:ssegrate`, `Manuscript.tex:1363-1377`,
`1412-1504`) and deterministic counterexamples on `ℝ` for Section 6 of Ya-xiang Yuan and Yi Zhang,
*Symplectic Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem*
(`arXiv:2406.10793`), under standard Lean axioms.

## Main declarations

- `sseg_expected_lyap_succ_le`, `sseg_expected_lyap_Ico_gen`, `sseg_expected_lyap_le`
  (`thm:ssegrate`, `Manuscript.tex:1363-1377`, `1412-1504`): repaired one-step, interval, and
  cumulative expected Lyapunov bounds valid for all `β_k ∈ (0, 1 / L]`.
- `ssegrate_L1367_L1368_inconsistent`, `ssegrate_missing_noninc_counterexample`,
  `ssegrate_L1370_sign_counterexample`: deterministic counterexamples on `ℝ` proving the
  inconsistency of `L1367` with `L1368`, the necessity of `(1 - α_k) B_{k+1} ≤ B_k`, and the
  necessity of repairing `B_k β_k (1 - α_k) / (2 α_k) ≤ A_k`.

## Source correspondence

- `Manuscript.tex:1363-1377` (`thm:ssegrate`)
- `Manuscript.tex:1412-1504` (proof of `thm:ssegrate`)

## Formalization Notes

See `README.md#formalization-notes` for details on all verified discrepancies and their
compiling counterexamples in this module.
-/

public section

namespace Papers.arxiv_2406_10793

open Filter Finset MeasureTheory Metric MonotoneOperator Optimization Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

/-! ## Expected Lyapunov Recursion (`thm:ssegrate`) and Deterministic Counterexamples -/

section SSEGRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [CompleteSpace H] in
private lemma ssegLyap_integral_eq {F : H → H} {L : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (α β C : ℕ → ℝ)
    {ζ ζHalf ζFull : ℕ → Ω → H} (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ)
    (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ) (hζFull_L2 : ∀ k, MemLp (ζFull k) 2 μ)
    (z₀ : H) (A B : ℕ → ℝ) (z_star : H) (m : ℕ) :
    ∫ ω, ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star m ∂μ =
      A m * ∫ ω, ‖F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m)‖ ^ 2 ∂μ +
        B m * ∫ ω, ⟪F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m),
          ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m -
            ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m⟫_ℝ ∂μ +
        ((B m - (1 - α m) * B (m + 1)) / (2 * (1 - α m) * C m)) *
          ∫ ω, ‖ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m - z_star‖ ^ 2 ∂μ := by
  obtain ⟨hzm, hum, _⟩ := memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ m
  have hFzm := memLp_two_comp_lipschitz hL.le hF_lip hzm
  have i1 := int_mul (A m) (integrable_norm_sq hFzm)
  have i2 := int_mul (B m) (integrable_inner hFzm (memLp_sub_fn hzm hum))
  have i3 := int_mul ((B m - (1 - α m) * B (m + 1)) / (2 * (1 - α m) * C m))
    (integrable_norm_sq (memLp_sub_fn hum (memLp_const z_star)))
  have hls : (fun ω ↦ ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star m) =
      fun ω ↦ (A m * ‖F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m)‖ ^ 2 +
        B m * ⟪F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m),
          ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m -
            ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m⟫_ℝ) +
        ((B m - (1 - α m) * B (m + 1)) / (2 * (1 - α m) * C m)) *
          ‖ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ m - z_star‖ ^ 2 := by
    ext ω; rw [ssegLyap_def]
  rw [hls, integral_add (int_add i1 i2) i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma integral_norm_sub_fHalf_sq_le {F : H → H} {L : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) {α β C : ℕ → ℝ}
    {k : ℕ} (hα : α k ∈ Set.Ioo 0 1) (hβ_pos : 0 < β k)
    {ζ ζHalf ζFull : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ)
    (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ) (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ)
    (hζFull_L2 : ∀ k, MemLp (ζFull k) 2 μ) (z₀ : H) :
    ∫ ω, ‖F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1)) -
        F (ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)‖ ^ 2 ∂μ ≤
      L ^ 2 * β k ^ 2 *
          ∫ ω, ‖F (ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)‖ ^ 2 ∂μ -
        2 * L ^ 2 * β k ^ 2 * (1 - α k) *
          ∫ ω, ⟪F (ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k),
            F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)⟫_ℝ ∂μ +
        L ^ 2 * β k ^ 2 * ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ +
        L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 * ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ +
        L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 *
          ∫ ω, ‖F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)‖ ^ 2 ∂μ +
        2 * L ^ 3 * β k ^ 3 * (1 - α k) ^ 2 * ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ := by
  have hF_cont := continuous_of_norm_sub_le hL.le hF_lip
  obtain ⟨hz_m, _, _, hzH_m, _⟩ := sm_sseg_fresh hL.le hF_lip α β C hd z₀ k
  obtain ⟨hz_L2, _, _, hzH_L2⟩ := memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ k
  obtain ⟨hz1_L2, _⟩ := memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ (k + 1)
  have hζ_m : StronglyMeasurable[ℱ (3 * k + 1)] (ζ k) := by
    have h1 := hd.stronglyMeasurable_succ (3 * k); rwa [ssegOracleSeq_mul_three_fn] at h1
  let Fz0 : Ω → H := fun ω ↦ F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)
  let Fzh : Ω → H := fun ω ↦ F (ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)
  let Fz1 : Ω → H := fun ω ↦ F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1))
  have hFz0_L2 := memLp_two_comp_lipschitz hL.le hF_lip hz_L2
  have hFzh_L2 := memLp_two_comp_lipschitz hL.le hF_lip hzH_L2
  have hFz1_L2 := memLp_two_comp_lipschitz hL.le hF_lip hz1_L2
  have hFz0_m : StronglyMeasurable[ℱ (3 * k)] Fz0 := hF_cont.comp_stronglyMeasurable hz_m
  have hFzh_m : StronglyMeasurable[ℱ (3 * k + 1)] Fzh := hF_cont.comp_stronglyMeasurable hzH_m
  let P : Ω → H := fun ω ↦ Fzh ω - (1 - α k) • Fz0 ω
  let Q : Ω → H := fun ω ↦ ζHalf k ω - (1 - α k) • ζ k ω
  have hP_L2 := memLp_sub_fn hFzh_L2 (memLp_smul_fn (1 - α k) hFz0_L2)
  have hQ_L2 := memLp_sub_fn (hζHalf_L2 k) (memLp_smul_fn (1 - α k) (hζ_L2 k))
  have hlip_int : ∫ ω, ‖Fz1 ω - Fzh ω‖ ^ 2 ∂μ ≤ L ^ 2 * β k ^ 2 * ∫ ω, ‖P ω + Q ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_norm_sq (memLp_sub_fn hFz1_L2 hFzh_L2))
      (int_mul _ (integrable_norm_sq (memLp_add_fn hP_L2 hQ_L2))) fun ω ↦ ?_
    have hsub : ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1) -
        ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k = (-β k) • (P ω + Q ω) := by
      dsimp only [P, Q, Fzh, Fz0]; rw [ssegZ_succ, ssegZHalf_def]; module
    have h1 : ‖Fz1 ω - Fzh ω‖ ≤ L * (β k * ‖P ω + Q ω‖) :=
      (hF_lip _ _).trans_eq (by rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hβ_pos])
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (L * (β k * ‖P ω + Q ω‖)) ^ 2 = L ^ 2 * β k ^ 2 * ‖P ω + Q ω‖ ^ 2 by ring]
  have hP_int : ∫ ω, ‖P ω‖ ^ 2 ∂μ =
      ∫ ω, ‖Fzh ω‖ ^ 2 ∂μ - 2 * (1 - α k) * ∫ ω, ⟪Fzh ω, Fz0 ω⟫_ℝ ∂μ +
        (1 - α k) ^ 2 * ∫ ω, ‖Fz0 ω‖ ^ 2 ∂μ :=
    integral_norm_sub_smul_sq (1 - α k) hFzh_L2 hFz0_L2
  have hQ_int : ∫ ω, ‖Q ω‖ ^ 2 ∂μ =
      ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ + (1 - α k) ^ 2 * ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ := by
    have horth : ∫ ω, ⟪ζHalf k ω, ζ k ω⟫_ℝ ∂μ = 0 := by
      have h1 := hd.integral_inner_right_eq_zero hζ_m
        (by rw [ssegOracleSeq_mul_three_add_one_fn]; exact hζHalf_L2 k) (hζ_L2 k)
      simpa only [ssegOracleSeq_mul_three_add_one] using h1
    change ∫ ω, ‖ζHalf k ω - (1 - α k) • ζ k ω‖ ^ 2 ∂μ = _
    rw [integral_norm_sub_smul_sq (1 - α k) (hζHalf_L2 k) (hζ_L2 k), horth]; ring
  have hPQ_int : ∫ ω, ⟪P ω, Q ω⟫_ℝ ∂μ ≤ L * β k * (1 - α k) ^ 2 * ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ := by
    have ho1 : ∫ ω, ⟪Fzh ω, ζHalf k ω⟫_ℝ ∂μ = 0 := by
      have h1 := hd.integral_inner_left_eq_zero hFzh_m hFzh_L2
        (by rw [ssegOracleSeq_mul_three_add_one_fn]; exact hζHalf_L2 k)
      simpa only [ssegOracleSeq_mul_three_add_one] using h1
    have ho2 : ∫ ω, ⟪Fz0 ω, ζHalf k ω⟫_ℝ ∂μ = 0 := by
      have h1 := hd.integral_inner_left_eq_zero (n := 3 * k + 1)
        (hFz0_m.mono (ℱ.mono (Nat.le_succ _))) hFz0_L2
        (by rw [ssegOracleSeq_mul_three_add_one_fn]; exact hζHalf_L2 k)
      simpa only [ssegOracleSeq_mul_three_add_one] using h1
    have ho3 : ∫ ω, ⟪Fz0 ω, ζ k ω⟫_ℝ ∂μ = 0 := by
      have h1 := hd.integral_inner_left_eq_zero hFz0_m hFz0_L2
        (by rw [ssegOracleSeq_mul_three_fn]; exact hζ_L2 k)
      simpa only [ssegOracleSeq_mul_three] using h1
    have hsplit : ∫ ω, ⟪P ω, Q ω⟫_ℝ ∂μ =
        ∫ ω, (⟪Fzh ω, ζHalf k ω⟫_ℝ - (1 - α k) * ⟪Fzh ω, ζ k ω⟫_ℝ) -
          ((1 - α k) * ⟪Fz0 ω, ζHalf k ω⟫_ℝ - (1 - α k) ^ 2 * ⟪Fz0 ω, ζ k ω⟫_ℝ) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [P, Q]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]; ring)
    have i1 := integrable_inner hFzh_L2 (hζHalf_L2 k)
    have i2 := int_mul (1 - α k) (integrable_inner hFzh_L2 (hζ_L2 k))
    have i3 := int_mul (1 - α k) (integrable_inner hFz0_L2 (hζHalf_L2 k))
    have i4 := int_mul ((1 - α k) ^ 2) (integrable_inner hFz0_L2 (hζ_L2 k))
    rw [hsplit, integral_sub (int_sub i1 i2) (int_sub i3 i4), integral_sub i1 i2,
      integral_sub i3 i4, integral_const_mul, integral_const_mul, integral_const_mul, ho1, ho2, ho3]
    have h1α_pos : 0 < 1 - α k := sub_pos.mpr hα.2
    have hnoise := sseg_inner_noise_zero_le hL.le hF_lip α β C hd hζ_L2 hζHalf_L2 hζFull_L2 z₀ k
    rw [abs_of_pos (mul_pos h1α_pos hβ_pos)] at hnoise
    nlinarith [mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hnoise) h1α_pos.le]
  have hbound : ∫ ω, ‖Fz1 ω - Fzh ω‖ ^ 2 ∂μ ≤
      L ^ 2 * β k ^ 2 *
        ((∫ ω, ‖P ω‖ ^ 2 ∂μ + 2 * (L * β k * (1 - α k) ^ 2 * ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ)) +
          ∫ ω, ‖Q ω‖ ^ 2 ∂μ) := by
    refine hlip_int.trans ?_
    rw [integral_norm_add_sq hP_L2 hQ_L2]
    gcongr
  refine hbound.trans_eq ?_
  rw [hP_int, hQ_int]
  dsimp only [Fzh, Fz0]
  ring

private lemma integral_norm_u_succ_sub_sq_le {F : H → H} {L : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hF_mono : IsMonotoneOperator F)
    {z_star : H} (hz_star : z_star ∈ zeroSet (ofFun F)) (α β C : ℕ → ℝ)
    {ζ ζHalf ζFull : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ)
    (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ) (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ)
    (hζFull_L2 : ∀ k, MemLp (ζFull k) 2 μ) (z₀ : H) (k : ℕ) (hC_pos : 0 < C k)
    {w : ℝ} (hw : 0 ≤ w) :
    (w / C k) *
        (∫ ω, ‖ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1) - z_star‖ ^ 2 ∂μ -
          ∫ ω, ‖ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k - z_star‖ ^ 2 ∂μ) ≤
      (2 * w) * ∫ ω, ⟪F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1)),
        ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1) -
          ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k⟫_ℝ ∂μ +
        (w * C k) * (∫ ω, ‖F (ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1))‖ ^ 2 ∂μ +
          ∫ ω, ‖ζFull k ω‖ ^ 2 ∂μ) := by
  let u0 : Ω → H := fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k
  let u1 : Ω → H := fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1)
  let z1 : Ω → H := fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1)
  let Fz1 : Ω → H := fun ω ↦ F (z1 ω)
  obtain ⟨_, hu_m, _, _, hz1_m⟩ := sm_sseg_fresh hL.le hF_lip α β C hd z₀ k
  obtain ⟨_, hu_L2, _⟩ := memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ k
  obtain ⟨hz1_L2, hu1_L2, _⟩ :=
    memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ (k + 1)
  have hFz1_L2 := memLp_two_comp_lipschitz hL.le hF_lip hz1_L2
  have hFz1_m := (continuous_of_norm_sub_le hL.le hF_lip).comp_stronglyMeasurable hz1_m
  have hmono_int : 0 ≤ ∫ ω, ⟪Fz1 ω, z1 ω - z_star⟫_ℝ ∂μ := integral_nonneg fun ω ↦ by
    have hm := isMonotoneOperator_iff.mp hF_mono (z1 ω) z_star
    rwa [show F z_star = 0 by simpa [zeroSet_ofFun] using hz_star, sub_zero] at hm
  have ho_Fz1 : ∫ ω, ⟪Fz1 ω, ζFull k ω⟫_ℝ ∂μ = 0 := by
    have h1 := hd.integral_inner_left_eq_zero hFz1_m hFz1_L2
      (by rw [ssegOracleSeq_mul_three_add_two_fn]; exact hζFull_L2 k)
    simpa only [ssegOracleSeq_mul_three_add_two] using h1
  have ho_z1 : ∫ ω, ⟪z1 ω - z_star, ζFull k ω⟫_ℝ ∂μ = 0 := by
    have h1 := hd.integral_inner_left_eq_zero (sm_sub hz1_m stronglyMeasurable_const)
      (memLp_sub_fn hz1_L2 (memLp_const z_star))
      (by rw [ssegOracleSeq_mul_three_add_two_fn]; exact hζFull_L2 k)
    simpa only [ssegOracleSeq_mul_three_add_two] using h1
  have ho_z1u0 : ∫ ω, ⟪z1 ω - u0 ω, ζFull k ω⟫_ℝ ∂μ = 0 := by
    have h1 := hd.integral_inner_left_eq_zero (sm_sub hz1_m (hu_m.mono (ℱ.mono (by omega))))
      (memLp_sub_fn hz1_L2 hu_L2)
      (by rw [ssegOracleSeq_mul_three_add_two_fn]; exact hζFull_L2 k)
    simpa only [ssegOracleSeq_mul_three_add_two] using h1
  have hnorm_sq : ∫ ω, ‖Fz1 ω + ζFull k ω‖ ^ 2 ∂μ =
      ∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ + ∫ ω, ‖ζFull k ω‖ ^ 2 ∂μ := by
    rw [integral_norm_add_sq hFz1_L2 (hζFull_L2 k), ho_Fz1, mul_zero, add_zero]
  have hpt_id : ∀ ω, (w / C k) * (‖u1 ω - z_star‖ ^ 2 - ‖u0 ω - z_star‖ ^ 2) =
      ((2 * w) * ⟪Fz1 ω, z1 ω - u0 ω⟫_ℝ - (2 * w) * ⟪Fz1 ω, z1 ω - z_star⟫_ℝ) +
        ((2 * w) * ⟪z1 ω - u0 ω, ζFull k ω⟫_ℝ - (2 * w) * ⟪z1 ω - z_star, ζFull k ω⟫_ℝ) +
        (w * C k) * ‖Fz1 ω + ζFull k ω‖ ^ 2 := fun ω ↦ by
    have hdiff := half_norm_sq_sub_half_norm_sq (u1 ω - z_star) (u0 ω - z_star)
    have hu_sub : (u1 ω - z_star) - (u0 ω - z_star) = (-C k) • (Fz1 ω + ζFull k ω) := by
      dsimp only [u1, u0, Fz1, z1]; rw [ssegU_succ]; module
    have hinner : ⟪(-C k) • (Fz1 ω + ζFull k ω), u0 ω - z_star⟫_ℝ =
        (-C k) * ((⟪Fz1 ω, z1 ω - z_star⟫_ℝ - ⟪Fz1 ω, z1 ω - u0 ω⟫_ℝ) +
          (⟪z1 ω - z_star, ζFull k ω⟫_ℝ - ⟪z1 ω - u0 ω, ζFull k ω⟫_ℝ)) := by
      rw [show u0 ω - z_star = (z1 ω - z_star) - (z1 ω - u0 ω) by module,
        real_inner_smul_left, inner_add_left, inner_sub_right,
        real_inner_comm (z1 ω - z_star - (z1 ω - u0 ω)) (ζFull k ω), inner_sub_left]
    rw [hu_sub, hinner, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at hdiff
    have h2 : ‖u1 ω - z_star‖ ^ 2 - ‖u0 ω - z_star‖ ^ 2 =
        2 * (C k * (⟪Fz1 ω, z1 ω - u0 ω⟫_ℝ - ⟪Fz1 ω, z1 ω - z_star⟫_ℝ +
          (⟪z1 ω - u0 ω, ζFull k ω⟫_ℝ - ⟪z1 ω - z_star, ζFull k ω⟫_ℝ))) +
        C k ^ 2 * ‖Fz1 ω + ζFull k ω‖ ^ 2 := by linarith
    rw [h2]; field_simp [hC_pos.ne']
  have i1 := int_mul (2 * w) (integrable_inner hFz1_L2 (memLp_sub_fn hz1_L2 hu_L2))
  have i2 := int_mul (2 * w) (integrable_inner hFz1_L2 (memLp_sub_fn hz1_L2 (memLp_const z_star)))
  have i3 := int_mul (2 * w) (integrable_inner (memLp_sub_fn hz1_L2 hu_L2) (hζFull_L2 k))
  have i4 := int_mul (2 * w)
    (integrable_inner (memLp_sub_fn hz1_L2 (memLp_const z_star)) (hζFull_L2 k))
  have i5 := int_mul (w * C k) (integrable_norm_sq (memLp_add_fn hFz1_L2 (hζFull_L2 k)))
  have hsplit : (w / C k) * (∫ ω, ‖u1 ω - z_star‖ ^ 2 ∂μ - ∫ ω, ‖u0 ω - z_star‖ ^ 2 ∂μ) =
      ∫ ω, (((2 * w) * ⟪Fz1 ω, z1 ω - u0 ω⟫_ℝ - (2 * w) * ⟪Fz1 ω, z1 ω - z_star⟫_ℝ) +
        ((2 * w) * ⟪z1 ω - u0 ω, ζFull k ω⟫_ℝ - (2 * w) * ⟪z1 ω - z_star, ζFull k ω⟫_ℝ)) +
        (w * C k) * ‖Fz1 ω + ζFull k ω‖ ^ 2 ∂μ := by
    rw [← integral_sub (integrable_norm_sq (memLp_sub_fn hu1_L2 (memLp_const z_star)))
      (integrable_norm_sq (memLp_sub_fn hu_L2 (memLp_const z_star))), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt_id)
  rw [hsplit, integral_add (int_add (int_sub i1 i2) (int_sub i3 i4)) i5,
    integral_add (int_sub i1 i2) (int_sub i3 i4), integral_sub i1 i2, integral_sub i3 i4,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, ho_z1, ho_z1u0, hnorm_sq]
  nlinarith

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
private lemma sseg_det_quad_bound {L α β C A0 A1 B0 B1 : ℝ} (hL : 0 < L)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβL : β ≤ 1 / L) (hB0 : 0 ≤ B0)
    (hA : (B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * L ^ 2 * β ^ 2 * (1 - α) ^ 2 ≤ A0)
    (hC_rel : B1 * C + (C * B0 - C * (1 - α) * B1) / (2 - 2 * α) + A1 ≤
      B0 * β / (2 * α) + B0 * β / (2 - 2 * α))
    (hβ_rel : B0 * β / α = (B0 * β / α + B0 * β / (1 - α)) * L ^ 2 * β ^ 2 * (1 - α))
    {E_F1 E_Fh E_F0 E_FhF0 E_F1Fh E_diffFh E_mono10 E_cross1u0 N_diff : ℝ}
    (hF1_nn : 0 ≤ E_F1) (hFh_nn : 0 ≤ E_Fh) (hF0_nn : 0 ≤ E_F0) (hmono_nn : 0 ≤ E_mono10)
    (hpol : -E_F1Fh = (1 / 2 : ℝ) * (E_diffFh - E_F1 - E_Fh))
    (hdiff : E_diffFh ≤ L ^ 2 * β ^ 2 * E_Fh - 2 * L ^ 2 * β ^ 2 * (1 - α) * E_FhF0 +
      L ^ 2 * β ^ 2 * (1 - α) ^ 2 * E_F0 + N_diff) :
    (A1 * E_F1 - A0 * E_F0) +
      (B0 * (α / (1 - α)) * (-E_cross1u0) - (B0 * β / (1 - α)) * E_F1Fh -
        (B0 / α) * E_mono10 - (B0 * β / α) * E_F1Fh + (B0 * β / α) * E_FhF0 +
        B1 * C * E_F1 + (B1 - B0) * E_cross1u0) +
      (((B0 - (1 - α) * B1) / (1 - α)) * E_cross1u0 +
        ((C * B0 - C * (1 - α) * B1) / (2 - 2 * α)) * E_F1) ≤
      (B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * N_diff := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2_1α : 0 < 2 - 2 * α := by linarith
  have hM_nn : 0 ≤ B0 * β / (2 * α) + B0 * β / (2 - 2 * α) := by positivity
  have hLβ_le : L * β ≤ 1 := (le_div_iff₀' hL).mp hβL
  have h1Lβ : 0 ≤ 1 - L ^ 2 * β ^ 2 := by
    nlinarith [mul_pos hL hβ0, show L ^ 2 * β ^ 2 = (L * β) ^ 2 by ring]
  have hcross_cancel : B0 * (α / (1 - α)) * (-E_cross1u0) + (B1 - B0) * E_cross1u0 +
      ((B0 - (1 - α) * B1) / (1 - α)) * E_cross1u0 = 0 := by field_simp [h1α.ne']; ring
  have hM_half : -(B0 * β / (1 - α)) * E_F1Fh - (B0 * β / α) * E_F1Fh =
      (B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * (E_diffFh - E_F1 - E_Fh) := by
    rw [show -(B0 * β / (1 - α)) * E_F1Fh - (B0 * β / α) * E_F1Fh =
      (B0 * β / (1 - α) + B0 * β / α) * (-E_F1Fh) by ring, hpol]
    field_simp [hα0.ne', h1α.ne', h2_1α.ne']; ring
  have hFhF0_cancel :
      (B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * (2 * L ^ 2 * β ^ 2 * (1 - α)) =
        B0 * β / α := by
    have h2 : (B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * 2 = B0 * β / α + B0 * β / (1 - α) := by
      field_simp [hα0.ne', h1α.ne', h2_1α.ne']
    rw [show (B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * (2 * L ^ 2 * β ^ 2 * (1 - α)) =
      ((B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * 2) * L ^ 2 * β ^ 2 * (1 - α) by ring, h2,
      ← hβ_rel]
  have hdiff_mul := mul_le_mul_of_nonneg_left hdiff hM_nn
  have hF1_term : (A1 + B1 * C + (C * B0 - C * (1 - α) * B1) / (2 - 2 * α) -
      (B0 * β / (2 * α) + B0 * β / (2 - 2 * α))) * E_F1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hC_rel]) hF1_nn
  have hFh_term : -(B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * (1 - L ^ 2 * β ^ 2) * E_Fh ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) h1Lβ) hFh_nn
  have hF0_term : ((B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * L ^ 2 * β ^ 2 * (1 - α) ^ 2 - A0) *
      E_F0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hA]) hF0_nn
  have hmono_term : -(B0 / α) * E_mono10 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (by have : 0 ≤ B0 / α := div_nonneg hB0 hα0.le; linarith) hmono_nn
  have hid : (A1 * E_F1 - A0 * E_F0) +
        (B0 * (α / (1 - α)) * (-E_cross1u0) - (B0 * β / (1 - α)) * E_F1Fh -
          (B0 / α) * E_mono10 - (B0 * β / α) * E_F1Fh + (B0 * β / α) * E_FhF0 +
          B1 * C * E_F1 + (B1 - B0) * E_cross1u0) +
        (((B0 - (1 - α) * B1) / (1 - α)) * E_cross1u0 +
          ((C * B0 - C * (1 - α) * B1) / (2 - 2 * α)) * E_F1) -
      (B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * N_diff =
      (B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) *
          (E_diffFh - (L ^ 2 * β ^ 2 * E_Fh - 2 * L ^ 2 * β ^ 2 * (1 - α) * E_FhF0 +
            L ^ 2 * β ^ 2 * (1 - α) ^ 2 * E_F0 + N_diff)) +
        (A1 + B1 * C + (C * B0 - C * (1 - α) * B1) / (2 - 2 * α) -
          (B0 * β / (2 * α) + B0 * β / (2 - 2 * α))) * E_F1 +
        (-(B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * (1 - L ^ 2 * β ^ 2) * E_Fh) +
        ((B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * L ^ 2 * β ^ 2 * (1 - α) ^ 2 - A0) * E_F0 +
        (-(B0 / α) * E_mono10) := by
    calc _ = (A1 * E_F1 - A0 * E_F0) +
            ((B0 * (α / (1 - α)) * (-E_cross1u0) + (B1 - B0) * E_cross1u0 +
              ((B0 - (1 - α) * B1) / (1 - α)) * E_cross1u0) +
            (-(B0 * β / (1 - α)) * E_F1Fh - (B0 * β / α) * E_F1Fh) -
            (B0 / α) * E_mono10 + (B0 * β / α) * E_FhF0 + B1 * C * E_F1 +
            ((C * B0 - C * (1 - α) * B1) / (2 - 2 * α)) * E_F1) -
          (B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * N_diff := by ring
      _ = (A1 * E_F1 - A0 * E_F0) +
            ((B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * (E_diffFh - E_F1 - E_Fh) -
            (B0 / α) * E_mono10 +
            ((B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * (2 * L ^ 2 * β ^ 2 * (1 - α))) * E_FhF0 +
            B1 * C * E_F1 + ((C * B0 - C * (1 - α) * B1) / (2 - 2 * α)) * E_F1) -
          (B0 * β / (2 * α) + B0 * β / (2 - 2 * α)) * N_diff := by
          rw [hcross_cancel, zero_add, hM_half, hFhF0_cancel]
      _ = _ := by ring
  linarith

/-- One-step expected Lyapunov recursion for SSEG+ (`thm:ssegrate`, `Manuscript.tex:1363-1377`,
`1412-1504`), repaired to allow `β_k ∈ (0, 1 / L]` (`L1367-1368`), require
`(1 - α_k) B_{k+1} ≤ B_k`, and fix the numerator sign in `L1369-1370`. -/
theorem sseg_expected_lyap_succ_le {F : H → H} {L : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hF_mono : IsMonotoneOperator F)
    {z_star : H} (hz_star : z_star ∈ zeroSet (ofFun F)) {α β C A B : ℕ → ℝ}
    {ζ ζHalf ζFull : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ)
    (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ) (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ)
    (hζFull_L2 : ∀ k, MemLp (ζFull k) 2 μ) (z₀ : H) (k : ℕ)
    (hα : α k ∈ Set.Ioo 0 1) (hβ_pos : 0 < β k) (hβ_le : β k ≤ 1 / L)
    (hC_pos : 0 < C k) (hB_nonneg : 0 ≤ B k)
    (hB_noninc : (1 - α k) * B (k + 1) ≤ B k)
    (hA : (B k * β k / (2 * α k) + B k * β k / (2 - 2 * α k)) *
      L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 ≤ A k)
    (hC_rel : B (k + 1) * C k +
      (C k * B k - C k * (1 - α k) * B (k + 1)) / (2 - 2 * α k) + A (k + 1) ≤
      B k * β k / (2 * α k) + B k * β k / (2 - 2 * α k))
    (hβ_rel : B k * β k / α k =
      (B k * β k / α k + B k * β k / (1 - α k)) * L ^ 2 * β k ^ 2 * (1 - α k))
    (hLyap_coeff : (B (k + 1) - (1 - α (k + 1)) * B (k + 2)) / (2 * (1 - α (k + 1)) * C (k + 1)) ≤
      (B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k) * C k)) :
    ∫ ω, ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star (k + 1) ∂μ ≤
      ∫ ω, ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star k ∂μ +
        (B k * β k / (1 - α k) + B k * β k / α k) * L * β k * ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ +
        ((C k * B k - C k * (1 - α k) * B (k + 1)) / (2 - 2 * α k)) *
          ∫ ω, ‖ζFull k ω‖ ^ 2 ∂μ +
        (B k * β k / (2 * α k) + B k * β k / (2 - 2 * α k)) *
          (L ^ 2 * β k ^ 2 * ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ +
            L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 * ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ +
            2 * L ^ 3 * β k ^ 3 * (1 - α k) ^ 2 * ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ) := by
  have hα0 : 0 < α k := hα.1
  have hα1 : α k < 1 := hα.2
  have h1α : 0 < 1 - α k := sub_pos.mpr hα1
  have h2_1α : 0 < 2 - 2 * α k := by linarith
  have hF_cont := continuous_of_norm_sub_le hL.le hF_lip
  let z0 : Ω → H := fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k
  let z1 : Ω → H := fun ω ↦ ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1)
  let u0 : Ω → H := fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k
  let u1 : Ω → H := fun ω ↦ ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ (k + 1)
  let zh : Ω → H := fun ω ↦ ssegZHalf F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k
  let Fz0 : Ω → H := fun ω ↦ F (z0 ω)
  let Fz1 : Ω → H := fun ω ↦ F (z1 ω)
  let Fzh : Ω → H := fun ω ↦ F (zh ω)
  obtain ⟨hz_m, _, _, _, hz1_m⟩ := sm_sseg_fresh hL.le hF_lip α β C hd z₀ k
  obtain ⟨hz_L2, hu_L2, _, hzH_L2⟩ :=
    memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ k
  obtain ⟨hz1_L2, hu1_L2, _⟩ :=
    memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ (k + 1)
  have hFz0_L2 := memLp_two_comp_lipschitz hL.le hF_lip hz_L2
  have hFzh_L2 := memLp_two_comp_lipschitz hL.le hF_lip hzH_L2
  have hFz1_L2 := memLp_two_comp_lipschitz hL.le hF_lip hz1_L2
  have ho_Fz1_full : ∫ ω, ⟪Fz1 ω, ζFull k ω⟫_ℝ ∂μ = 0 := by
    have h1 := hd.integral_inner_left_eq_zero (hF_cont.comp_stronglyMeasurable hz1_m) hFz1_L2
      (by rw [ssegOracleSeq_mul_three_add_two_fn]; exact hζFull_L2 k)
    simpa only [ssegOracleSeq_mul_three_add_two] using h1
  have ho_Fz0_half : ∫ ω, ⟪Fz0 ω, ζHalf k ω⟫_ℝ ∂μ = 0 := by
    have h1 := hd.integral_inner_left_eq_zero (n := 3 * k + 1)
      ((hF_cont.comp_stronglyMeasurable hz_m).mono (ℱ.mono (Nat.le_succ _))) hFz0_L2
      (by rw [ssegOracleSeq_mul_three_add_one_fn]; exact hζHalf_L2 k)
    simpa only [ssegOracleSeq_mul_three_add_one] using h1
  have hnoise_half : -∫ ω, ⟪Fz1 ω, ζHalf k ω⟫_ℝ ∂μ ≤ L * β k * ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ := by
    have h1 := sseg_inner_noise_half_le hL.le hF_lip α β C hd hζ_L2 hζHalf_L2 hζFull_L2 z₀ k
    rw [abs_of_pos hβ_pos] at h1; exact (neg_le_abs _).trans h1
  have hPartII :
      B (k + 1) * ∫ ω, ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ ∂μ - B k * ∫ ω, ⟪Fz0 ω, z0 ω - u0 ω⟫_ℝ ∂μ ≤
        B k * (α k / (1 - α k)) * ∫ ω, ⟪Fz1 ω, u0 ω - z1 ω⟫_ℝ ∂μ -
          (B k * β k / (1 - α k)) * ∫ ω, ⟪Fz1 ω, Fzh ω⟫_ℝ ∂μ -
          (B k / α k) * ∫ ω, ⟪Fz1 ω - Fz0 ω, z1 ω - z0 ω⟫_ℝ ∂μ -
          (B k * β k / α k) * ∫ ω, ⟪Fz1 ω, Fzh ω⟫_ℝ ∂μ +
          (B k * β k / α k) * ∫ ω, ⟪Fz0 ω, Fzh ω⟫_ℝ ∂μ +
          B (k + 1) * C k * ∫ ω, ⟪Fz1 ω, Fz1 ω⟫_ℝ ∂μ +
          (B (k + 1) - B k) * ∫ ω, ⟪Fz1 ω, z1 ω - u0 ω⟫_ℝ ∂μ +
          (B k * β k / (1 - α k) + B k * β k / α k) * L * β k * ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ := by
    have hpt_II : ∀ ω,
        B (k + 1) * ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ - B k * ⟪Fz0 ω, z0 ω - u0 ω⟫_ℝ =
          ((((B k * (α k / (1 - α k)) * ⟪Fz1 ω, u0 ω - z1 ω⟫_ℝ -
              (B k * β k / (1 - α k)) * ⟪Fz1 ω, Fzh ω⟫_ℝ) -
              (B k / α k) * ⟪Fz1 ω - Fz0 ω, z1 ω - z0 ω⟫_ℝ) -
              (B k * β k / α k) * ⟪Fz1 ω, Fzh ω⟫_ℝ) +
              (B k * β k / α k) * ⟪Fz0 ω, Fzh ω⟫_ℝ +
              B (k + 1) * C k * ⟪Fz1 ω, Fz1 ω⟫_ℝ +
              (B (k + 1) - B k) * ⟪Fz1 ω, z1 ω - u0 ω⟫_ℝ) +
            ((B k * β k / (1 - α k) + B k * β k / α k) * (-⟪Fz1 ω, ζHalf k ω⟫_ℝ) +
              (B k * β k / α k) * ⟪Fz0 ω, ζHalf k ω⟫_ℝ +
              B (k + 1) * C k * ⟪Fz1 ω, ζFull k ω⟫_ℝ) := fun ω ↦ by
      have hz_eq : z1 ω = (1 - α k) • z0 ω + α k • u0 ω - β k • (Fzh ω + ζHalf k ω) := by
        dsimp only [z1, z0, u0, Fzh, zh]; rw [ssegZ_succ, ssegZTilde_def]
      have hu_eq : u1 ω = u0 ω - C k • (Fz1 ω + ζFull k ω) :=
        ssegU_succ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k
      have h1 : z1 ω - z0 ω =
          (α k / (1 - α k)) • (u0 ω - z1 ω) - (β k / (1 - α k)) • (Fzh ω + ζHalf k ω) := by
        apply smul_right_injective H h1α.ne'; dsimp only
        rw [smul_sub, smul_sub, smul_smul, mul_div_cancel₀ _ h1α.ne', smul_smul,
          mul_div_cancel₀ _ h1α.ne', hz_eq]; module
      have h2 : z0 ω - u0 ω =
          -(1 / α k) • (z1 ω - z0 ω) - (β k / α k) • (Fzh ω + ζHalf k ω) := by
        apply smul_right_injective H hα0.ne'; dsimp only
        rw [smul_sub, smul_sub, smul_smul, show α k * -(1 / α k) = -1 by field_simp, smul_smul,
          mul_div_cancel₀ _ hα0.ne', hz_eq]; module
      have hmid_eq : B (k + 1) * ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ - B k * ⟪Fz0 ω, z0 ω - u0 ω⟫_ℝ =
          (B (k + 1) - B k) * ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ +
            B k * ⟪Fz1 ω, z1 ω - z0 ω⟫_ℝ - B k * ⟪Fz1 ω, u1 ω - u0 ω⟫_ℝ +
            B k * ⟪Fz1 ω - Fz0 ω, z0 ω - u0 ω⟫_ℝ := by
        have hv : ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ - ⟪Fz1 ω, z0 ω - u0 ω⟫_ℝ =
            ⟪Fz1 ω, z1 ω - z0 ω⟫_ℝ - ⟪Fz1 ω, u1 ω - u0 ω⟫_ℝ := by
          rw [← inner_sub_right, ← inner_sub_right]; congr 1; module
        rw [inner_sub_left]
        linear_combination B k * hv
      have hu_diff : u1 ω - u0 ω = -(C k • (Fz1 ω + ζFull k ω)) := by rw [hu_eq]; module
      have hu1_rhs : z1 ω - u1 ω = (z1 ω - u0 ω) + C k • (Fz1 ω + ζFull k ω) := by
        rw [hu_eq]; module
      conv_lhs => rw [hmid_eq, h1, h2, hu_diff, hu1_rhs]
      simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_sub_left,
        real_inner_smul_right]; ring
    have hLhs : B (k + 1) * ∫ ω, ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ ∂μ - B k * ∫ ω, ⟪Fz0 ω, z0 ω - u0 ω⟫_ℝ ∂μ =
        ∫ ω, B (k + 1) * ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ - B k * ⟪Fz0 ω, z0 ω - u0 ω⟫_ℝ ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (int_mul _ (integrable_inner hFz1_L2 (memLp_sub_fn hz1_L2 hu1_L2)))
          (int_mul _ (integrable_inner hFz0_L2 (memLp_sub_fn hz_L2 hu_L2)))]
    have t1 :=
      int_mul (B k * (α k / (1 - α k))) (integrable_inner hFz1_L2 (memLp_sub_fn hu_L2 hz1_L2))
    have t2 := int_mul (B k * β k / (1 - α k)) (integrable_inner hFz1_L2 hFzh_L2)
    have t3 := int_mul (B k / α k)
      (integrable_inner (memLp_sub_fn hFz1_L2 hFz0_L2) (memLp_sub_fn hz1_L2 hz_L2))
    have t4 := int_mul (B k * β k / α k) (integrable_inner hFz1_L2 hFzh_L2)
    have t5 := int_mul (B k * β k / α k) (integrable_inner hFz0_L2 hFzh_L2)
    have t6 := int_mul (B (k + 1) * C k) (integrable_inner hFz1_L2 hFz1_L2)
    have t7 := int_mul (B (k + 1) - B k) (integrable_inner hFz1_L2 (memLp_sub_fn hz1_L2 hu_L2))
    have t8 := int_mul (B k * β k / (1 - α k) + B k * β k / α k)
      (int_neg (integrable_inner hFz1_L2 (hζHalf_L2 k)))
    have t9 := int_mul (B k * β k / α k) (integrable_inner hFz0_L2 (hζHalf_L2 k))
    have t10 := int_mul (B (k + 1) * C k) (integrable_inner hFz1_L2 (hζFull_L2 k))
    rw [hLhs, integral_congr_ae (Filter.Eventually.of_forall hpt_II),
      integral_add (int_add (int_add (int_add (int_sub (int_sub (int_sub t1 t2) t3) t4) t5) t6) t7)
        (int_add (int_add t8 t9) t10),
      integral_add (int_add (int_add (int_sub (int_sub (int_sub t1 t2) t3) t4) t5) t6) t7,
      integral_add (int_add (int_sub (int_sub (int_sub t1 t2) t3) t4) t5) t6,
      integral_add (int_sub (int_sub (int_sub t1 t2) t3) t4) t5,
      integral_sub (int_sub (int_sub t1 t2) t3) t4,
      integral_sub (int_sub t1 t2) t3, integral_sub t1 t2,
      integral_add (int_add t8 t9) t10, integral_add t8 t9,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_neg, integral_const_mul, integral_const_mul,
      ho_Fz0_half, ho_Fz1_full, mul_zero, mul_zero, add_zero, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hnoise_half
      (by positivity : 0 ≤ B k * β k / (1 - α k) + B k * β k / α k)]
  have hw_nn : 0 ≤ (B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k)) :=
    div_nonneg (sub_nonneg.mpr hB_noninc) (by linarith)
  have hPartIII_raw := integral_norm_u_succ_sub_sq_le hL hF_lip hF_mono hz_star α β C hd
    hζ_L2 hζHalf_L2 hζFull_L2 z₀ k hC_pos hw_nn
  rw [show ((B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k))) / C k =
        (B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k) * C k) by field_simp [h1α.ne', hC_pos.ne'],
      show 2 * ((B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k))) =
        (B k - (1 - α k) * B (k + 1)) / (1 - α k) by field_simp [h1α.ne'],
      show ((B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k))) * C k =
        (C k * B k - C k * (1 - α k) * B (k + 1)) / (2 - 2 * α k) by
        field_simp [h1α.ne', h2_1α.ne']] at hPartIII_raw
  have hPartIII :
      ((B (k + 1) - (1 - α (k + 1)) * B (k + 2)) / (2 * (1 - α (k + 1)) * C (k + 1))) *
          ∫ ω, ‖u1 ω - z_star‖ ^ 2 ∂μ -
        ((B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k) * C k)) *
          ∫ ω, ‖u0 ω - z_star‖ ^ 2 ∂μ ≤
      ((B k - (1 - α k) * B (k + 1)) / (1 - α k)) * ∫ ω, ⟪Fz1 ω, z1 ω - u0 ω⟫_ℝ ∂μ +
        ((C k * B k - C k * (1 - α k) * B (k + 1)) / (2 - 2 * α k)) *
          (∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ + ∫ ω, ‖ζFull k ω‖ ^ 2 ∂μ) := by
    nlinarith [mul_le_mul_of_nonneg_right hLyap_coeff
      (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖u1 ω - z_star‖)]
  have hLyap_split :
      ∫ ω, ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star (k + 1) ∂μ -
        ∫ ω, ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star k ∂μ =
      (A (k + 1) * ∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ - A k * ∫ ω, ‖Fz0 ω‖ ^ 2 ∂μ) +
        (B (k + 1) * ∫ ω, ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ ∂μ - B k * ∫ ω, ⟪Fz0 ω, z0 ω - u0 ω⟫_ℝ ∂μ) +
        (((B (k + 1) - (1 - α (k + 1)) * B (k + 2)) / (2 * (1 - α (k + 1)) * C (k + 1))) *
            ∫ ω, ‖u1 ω - z_star‖ ^ 2 ∂μ -
          ((B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k) * C k)) *
            ∫ ω, ‖u0 ω - z_star‖ ^ 2 ∂μ) := by
    rw [ssegLyap_integral_eq hL hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ A B z_star (k + 1),
      ssegLyap_integral_eq hL hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ A B z_star k]; ring
  have hpol_int : -∫ ω, ⟪Fz1 ω, Fzh ω⟫_ℝ ∂μ =
      (1 / 2 : ℝ) * (∫ ω, ‖Fz1 ω - Fzh ω‖ ^ 2 ∂μ - ∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ - ∫ ω, ‖Fzh ω‖ ^ 2 ∂μ) := by
    rw [← integral_neg,
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_neg_eq _ _),
      integral_const_mul, integral_sub (int_sub (integrable_norm_sq (memLp_sub_fn hFz1_L2 hFzh_L2))
        (integrable_norm_sq hFz1_L2)) (integrable_norm_sq hFzh_L2),
      integral_sub (integrable_norm_sq (memLp_sub_fn hFz1_L2 hFzh_L2)) (integrable_norm_sq hFz1_L2)]
  have hcomm_FhF0 : ∫ ω, ⟪Fz0 ω, Fzh ω⟫_ℝ ∂μ = ∫ ω, ⟪Fzh ω, Fz0 ω⟫_ℝ ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
  have hcomm_z1u0 : ∫ ω, ⟪Fz1 ω, u0 ω - z1 ω⟫_ℝ ∂μ = -∫ ω, ⟪Fz1 ω, z1 ω - u0 ω⟫_ℝ ∂μ := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [← inner_neg_right, neg_sub])
  have hdiff_bd : ∫ ω, ‖Fz1 ω - Fzh ω‖ ^ 2 ∂μ ≤
      L ^ 2 * β k ^ 2 * ∫ ω, ‖Fzh ω‖ ^ 2 ∂μ -
        2 * L ^ 2 * β k ^ 2 * (1 - α k) * ∫ ω, ⟪Fzh ω, Fz0 ω⟫_ℝ ∂μ +
        L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 * ∫ ω, ‖Fz0 ω‖ ^ 2 ∂μ +
        (L ^ 2 * β k ^ 2 * ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ +
          L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 * ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ +
          2 * L ^ 3 * β k ^ 3 * (1 - α k) ^ 2 * ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ) := by
    have hraw := integral_norm_sub_fHalf_sq_le (C := C) hL hF_lip hα hβ_pos hd
      hζ_L2 hζHalf_L2 hζFull_L2 z₀
    dsimp only [Fz1, Fzh, Fz0, z1, zh, z0]; linarith
  have hdet := sseg_det_quad_bound (E_cross1u0 := ∫ ω, ⟪Fz1 ω, z1 ω - u0 ω⟫_ℝ ∂μ)
    hL hα0 hα1 hβ_pos hβ_le hB_nonneg hA hC_rel hβ_rel
    (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Fz1 ω‖)
    (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Fzh ω‖)
    (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Fz0 ω‖)
    (integral_nonneg (μ := μ) fun ω ↦ isMonotoneOperator_iff.mp hF_mono (z1 ω) (z0 ω))
    hpol_int hdiff_bd
  rw [← hcomm_FhF0, ← hcomm_z1u0] at hdet
  have hFz1_sq_eq : ∫ ω, ⟪Fz1 ω, Fz1 ω⟫_ℝ ∂μ = ∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq _)
  rw [hFz1_sq_eq] at hPartII; rw [mul_add] at hPartIII
  linarith [hLyap_split, hPartII, hPartIII, hdet]

/-- Interval expected Lyapunov recursion for SSEG+ (`thm:ssegrate`, `Manuscript.tex:1363-1377`,
`1412-1504`) over `[j, k)`. -/
theorem sseg_expected_lyap_Ico_gen {F : H → H} {L : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hF_mono : IsMonotoneOperator F)
    {z_star : H} (hz_star : z_star ∈ zeroSet (ofFun F)) {α β C A B : ℕ → ℝ}
    {ζ ζHalf ζFull : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ)
    (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ) (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ)
    (hζFull_L2 : ∀ k, MemLp (ζFull k) 2 μ) (z₀ : H) (j : ℕ)
    (hα : ∀ k, j ≤ k → α k ∈ Set.Ioo 0 1) (hβ_pos : ∀ k, j ≤ k → 0 < β k)
    (hβ_le : ∀ k, j ≤ k → β k ≤ 1 / L) (hC_pos : ∀ k, j ≤ k → 0 < C k)
    (hB_nonneg : ∀ k, j ≤ k → 0 ≤ B k) (hB_noninc : ∀ k, j ≤ k → (1 - α k) * B (k + 1) ≤ B k)
    (hA : ∀ k, j ≤ k → (B k * β k / (2 * α k) + B k * β k / (2 - 2 * α k)) *
      L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 ≤ A k)
    (hC_rel : ∀ k, j ≤ k → B (k + 1) * C k +
      (C k * B k - C k * (1 - α k) * B (k + 1)) / (2 - 2 * α k) + A (k + 1) ≤
      B k * β k / (2 * α k) + B k * β k / (2 - 2 * α k))
    (hβ_rel : ∀ k, j ≤ k → B k * β k / α k =
      (B k * β k / α k + B k * β k / (1 - α k)) * L ^ 2 * β k ^ 2 * (1 - α k))
    (hLyap_coeff : ∀ k, j ≤ k →
      (B (k + 1) - (1 - α (k + 1)) * B (k + 2)) / (2 * (1 - α (k + 1)) * C (k + 1)) ≤
        (B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k) * C k))
    {k : ℕ} (hjk : j ≤ k) :
    ∫ ω, ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star k ∂μ ≤
      ∫ ω, ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star j ∂μ +
        ∑ i ∈ Finset.Ico j k,
          ((B i * β i / (1 - α i) + B i * β i / α i) * L * β i * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
            ((C i * B i - C i * (1 - α i) * B (i + 1)) / (2 - 2 * α i)) *
              ∫ ω, ‖ζFull i ω‖ ^ 2 ∂μ +
            (B i * β i / (2 * α i) + B i * β i / (2 - 2 * α i)) *
              (L ^ 2 * β i ^ 2 * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
                L ^ 2 * β i ^ 2 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ +
                2 * L ^ 3 * β i ^ 3 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ)) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hstep := sseg_expected_lyap_succ_le hL hF_lip hF_mono hz_star hd
      hζ_L2 hζHalf_L2 hζFull_L2 z₀ m (hα m hm) (hβ_pos m hm) (hβ_le m hm) (hC_pos m hm)
      (hB_nonneg m hm) (hB_noninc m hm) (hA m hm) (hC_rel m hm) (hβ_rel m hm) (hLyap_coeff m hm)
    rw [Finset.sum_Ico_succ_top hm]; linarith

/-- Repaired Theorem `thm:ssegrate` (`Manuscript.tex:1363-1377`, `1412-1504`): cumulative
expected Lyapunov bound for stochastic SEG+ (Eqs. (50a)–(50d), `eq:ssega`–`eq:ssegd`). -/
theorem sseg_expected_lyap_le {F : H → H} {L : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hF_mono : IsMonotoneOperator F)
    {z_star : H} (hz_star : z_star ∈ zeroSet (ofFun F)) {α β C A B : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Ioo 0 1) (hβ_pos : ∀ k, 0 < β k) (hβ_le : ∀ k, β k ≤ 1 / L)
    (hC_pos : ∀ k, 0 < C k) (hB_nonneg : ∀ k, 0 ≤ B k)
    (hB_noninc : ∀ k, (1 - α k) * B (k + 1) ≤ B k)
    (hA : ∀ k, (B k * β k / (2 * α k) + B k * β k / (2 - 2 * α k)) *
      L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 ≤ A k)
    (hC_rel : ∀ k, B (k + 1) * C k +
      (C k * B k - C k * (1 - α k) * B (k + 1)) / (2 - 2 * α k) + A (k + 1) ≤
      B k * β k / (2 * α k) + B k * β k / (2 - 2 * α k))
    (hβ_rel : ∀ k, B k * β k / α k =
      (B k * β k / α k + B k * β k / (1 - α k)) * L ^ 2 * β k ^ 2 * (1 - α k))
    (hLyap_coeff : Antitone (fun k ↦ (B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k) * C k)))
    {ζ ζHalf ζFull : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ)
    (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ) (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ)
    (hζFull_L2 : ∀ k, MemLp (ζFull k) 2 μ) (z₀ : H) (k : ℕ) :
    ∫ ω, ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star k ∂μ ≤
      ∫ ω, ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star 0 ∂μ +
        ∑ i ∈ Finset.range k,
          ((B i * β i / (1 - α i) + B i * β i / α i) * L * β i * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
            ((C i * B i - C i * (1 - α i) * B (i + 1)) / (2 - 2 * α i)) *
              ∫ ω, ‖ζFull i ω‖ ^ 2 ∂μ +
            (B i * β i / (2 * α i) + B i * β i / (2 - 2 * α i)) *
              (L ^ 2 * β i ^ 2 * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
                L ^ 2 * β i ^ 2 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ +
                2 * L ^ 3 * β i ^ 3 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ)) := by
  simpa only [Finset.range_eq_Ico] using
    sseg_expected_lyap_Ico_gen hL hF_lip hF_mono hz_star hd hζ_L2 hζHalf_L2 hζFull_L2 z₀ 0
      (fun m _ ↦ hα m) (fun m _ ↦ hβ_pos m) (fun m _ ↦ hβ_le m) (fun m _ ↦ hC_pos m)
      (fun m _ ↦ hB_nonneg m) (fun m _ ↦ hB_noninc m) (fun m _ ↦ hA m) (fun m _ ↦ hC_rel m)
      (fun m _ ↦ hβ_rel m) (fun m _ ↦ hLyap_coeff (Nat.le_succ m)) (Nat.zero_le k)

end SSEGRate

section SSEGRateCounterexamples

/-- Inconsistency of `Manuscript.tex:1367` (`β_k ∈ (0, 1 / L)`) with `Manuscript.tex:1368`
(`B_k β_k / α_k = (B_k β_k / α_k + B_k β_k / (1 - α_k)) L^2 β_k^2 (1 - α_k)` when `B_k > 0`):
since `(1 / α_k + 1 / (1 - α_k)) (1 - α_k) = 1 / α_k`, `L1368` forces `L^2 β_k^2 = 1`, i.e.,
`β_k = 1 / L`, contradicting `β_k < 1 / L` at `L1367`. -/
theorem ssegrate_L1367_L1368_inconsistent {L α β B : ℝ} (hL : 0 < L)
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 (1 / L)) (hB : 0 < B) :
    B * β / α ≠ (B * β / α + B * β / (1 - α)) * L ^ 2 * β ^ 2 * (1 - α) := by
  intro heq
  have hα0 : 0 < α := hα.1; have h1α : 0 < 1 - α := sub_pos.mpr hα.2; have hβ0 : 0 < β := hβ.1
  have hLβ : L * β < 1 := (lt_div_iff₀' hL).mp hβ.2
  have h1 : (B * β / α + B * β / (1 - α)) * (1 - α) = B * β / α := by
    field_simp [hα0.ne', h1α.ne']; ring
  have h2 : B * β / α = (B * β / α) * (L ^ 2 * β ^ 2) := by
    rw [show (B * β / α) * (L ^ 2 * β ^ 2) =
      ((B * β / α + B * β / (1 - α)) * (1 - α)) * (L ^ 2 * β ^ 2) by rw [h1]]
    linarith [heq]
  have hsq : L ^ 2 * β ^ 2 = 1 := by nlinarith [show 0 < B * β / α by positivity]
  nlinarith [mul_pos hL hβ0, show L ^ 2 * β ^ 2 = (L * β) ^ 2 by ring]

/-- Counterexample showing that if `L1367` is relaxed to `β_k ≤ 1 / L` without requiring
`(1 - α_k) B_{k+1} ≤ B_k`, all remaining hypotheses of `thm:ssegrate` hold on `H = ℝ`, `F = id`,
`L = 1`, `z₀ = 1`, `z_star = 0`, deterministic noise `ζ = 0`, yet `E(0) = -159 / 2 < -76 = E(1)`. -/
theorem ssegrate_missing_noninc_counterexample :
    let F : ℝ → ℝ := fun x ↦ x
    let L : ℝ := 1
    let α : ℕ → ℝ := fun | 0 => 1 / 2 | _ + 1 => 9 / 10
    let β : ℕ → ℝ := fun _ ↦ 1
    let C : ℕ → ℝ := fun | 0 => 1 / 10 | _ + 1 => 9 / 80
    let A : ℕ → ℝ := fun | 0 => 1 / 2 | k + 1 => (11 : ℝ) ^ k
    let B : ℕ → ℝ := fun | 0 => 1 | k + 1 => 18 * (11 : ℝ) ^ k
    let z₀ : ℝ := 1
    let z_star : ℝ := 0
    (∀ x y : ℝ, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧
    IsMonotoneOperator F ∧
    z_star ∈ zeroSet (ofFun F) ∧
    (∀ k, α k ∈ Set.Ioo 0 1) ∧
    (∀ k, β k ∈ Set.Ioc 0 (1 / L)) ∧
    (∀ k, 0 < C k) ∧
    (∀ k, 0 ≤ B k) ∧
    (∀ k, (B k * β k / (2 * α k) + B k * β k / (2 - 2 * α k)) *
      L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 ≤ A k) ∧
    (∀ k, B (k + 1) * C k +
      (C k * B k - C k * (1 - α k) * B (k + 1)) / (2 - 2 * α k) + A (k + 1) ≤
      B k * β k / (2 * α k) + B k * β k / (2 - 2 * α k)) ∧
    (∀ k, B k * β k / α k =
      (B k * β k / α k + B k * β k / (1 - α k)) * L ^ 2 * β k ^ 2 * (1 - α k)) ∧
    Antitone (fun k ↦ (B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k) * C k)) ∧
    ssegLyap F α β C 0 0 0 z₀ A B z_star 0 < ssegLyap F α β C 0 0 0 z₀ A B z_star 1 := by
  dsimp only
  refine ⟨fun x y ↦ by simp [Real.norm_eq_abs], isMonotoneOperator_iff.mpr fun _ _ ↦
      real_inner_self_nonneg, by simp, fun k ↦ by cases k <;> norm_num,
    fun _ ↦ by norm_num, fun k ↦ by cases k <;> norm_num,
    fun k ↦ by cases k <;> positivity, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
    antitone_nat_of_succ_le fun k ↦ ?_, ?_⟩
  · cases k with | zero => norm_num | succ m => dsimp only; ring_nf; rfl
  · cases k with
    | zero => norm_num
    | succ m => have hp : (0 : ℝ) ≤ (11 : ℝ) ^ m := by positivity
                dsimp only; rw [pow_succ]; ring_nf; linarith
  · cases k <;> (dsimp only; field_simp; ring)
  · cases k with
    | zero => norm_num
    | succ m =>
      have hp : (0 : ℝ) ≤ (11 : ℝ) ^ m := by positivity
      dsimp only
      rw [show (11 : ℝ) ^ (m + 1 + 1) = 11 * 11 * (11 : ℝ) ^ m by ring,
        show (11 : ℝ) ^ (m + 1) = 11 * (11 : ℝ) ^ m by ring]
      ring_nf; linarith
  · norm_num [ssegLyap_def, ssegZ_succ, ssegU_succ, ssegZTilde_def, ssegZHalf_def,
      ssegZ_zero, ssegU_zero]

/-- Counterexample showing that if `L1370` uses `B_k β_k / (2 α_k) ≥ A_k` instead of the
repaired inequality `(B_k β_k / (2 α_k) + B_k β_k / (2 - 2 α_k)) L^2 β_k^2 (1 - α_k)^2 ≤ A_k`
(equivalently `B_k β_k (1 - α_k) / (2 α_k) ≤ A_k`), all remaining repaired hypotheses of
`thm:ssegrate` hold on `H = ℝ`, `F = id`, `L = 1`, `z₀ = 1`, `z_star = 0`, deterministic noise
`ζ = 0`, yet `E(0) = 0 < 28 / 45 = E(1)`. -/
theorem ssegrate_L1370_sign_counterexample :
    let F : ℝ → ℝ := fun x ↦ x
    let L : ℝ := 1
    let α : ℕ → ℝ := fun _ ↦ 1 / 3
    let β : ℕ → ℝ := fun _ ↦ 1
    let C : ℕ → ℝ := fun _ ↦ 1 / 10
    let A : ℕ → ℝ := fun | 0 => 0 | k + 1 => 2 * (3 / 2 : ℝ) ^ k
    let B : ℕ → ℝ := fun k ↦ (3 / 2 : ℝ) ^ k
    let z₀ : ℝ := 1
    let z_star : ℝ := 0
    (∀ x y : ℝ, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧
    IsMonotoneOperator F ∧
    z_star ∈ zeroSet (ofFun F) ∧
    (∀ k, α k ∈ Set.Ioo 0 1) ∧
    (∀ k, β k ∈ Set.Ioc 0 (1 / L)) ∧
    (∀ k, 0 < C k) ∧
    (∀ k, 0 ≤ B k) ∧
    (∀ k, (1 - α k) * B (k + 1) ≤ B k) ∧
    (∀ k, A k ≤ B k * β k / (2 * α k)) ∧
    (∀ k, B (k + 1) * C k +
      (C k * B k - C k * (1 - α k) * B (k + 1)) / (2 - 2 * α k) + A (k + 1) ≤
      B k * β k / (2 * α k) + B k * β k / (2 - 2 * α k)) ∧
    (∀ k, B k * β k / α k =
      (B k * β k / α k + B k * β k / (1 - α k)) * L ^ 2 * β k ^ 2 * (1 - α k)) ∧
    Antitone (fun k ↦ (B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k) * C k)) ∧
    ssegLyap F α β C 0 0 0 z₀ A B z_star 0 < ssegLyap F α β C 0 0 0 z₀ A B z_star 1 := by
  dsimp only
  have hzero : ∀ m : ℕ, ((3 / 2 : ℝ) ^ m - (1 - 1 / 3) * (3 / 2 : ℝ) ^ (m + 1)) /
      (2 * (1 - 1 / 3) * (1 / 10)) = 0 := fun m ↦ by rw [pow_succ]; ring
  refine ⟨fun x y ↦ by simp [Real.norm_eq_abs], isMonotoneOperator_iff.mpr fun _ _ ↦
      real_inner_self_nonneg, by simp, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by positivity, fun k ↦ by rw [pow_succ]; linarith,
    fun k ↦ ?_, fun k ↦ ?_, fun k ↦ by field_simp; ring,
    fun i j _ ↦ by dsimp only; rw [hzero i, hzero j], ?_⟩
  · cases k with
    | zero => norm_num
    | succ m => have hp : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ m := by positivity
                dsimp only; rw [pow_succ]; ring_nf; linarith
  · cases k with
    | zero => norm_num
    | succ m => have hp : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ m := by positivity
                rw [pow_succ, pow_succ]; ring_nf; linarith
  · norm_num [ssegLyap_def, ssegZ_succ, ssegU_succ, ssegZTilde_def, ssegZHalf_def,
      ssegZ_zero, ssegU_zero]

end SSEGRateCounterexamples

end Papers.arxiv_2406_10793

end
