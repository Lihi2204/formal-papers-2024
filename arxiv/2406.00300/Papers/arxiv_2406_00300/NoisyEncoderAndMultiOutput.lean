module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parsa Moradi, Behrooz Tahmasebi, Mohammad
   Ali Maddah-Ali, "Coded Computing for Resilient Distributed Computing: A Learning-Theoretic
   Framework", arXiv:2406.00300 (v3), https://arxiv.org/abs/2406.00300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00300.NoisyRates

/-!
# Noisy Encoder Design, Noisy Overall Convergence Rates, Multi-Output Bounds, and Non-Vacuity

Formalizes Main Theorem 3 and Appendix B.3 noisy RKHS encoder design (`thm3_optimal_encoder_noisy`,
`thm3_exists_kernel_optimal_encoder_noisy`), Main Theorem 4 and Appendix B.5 noisy overall
convergence rates (`thm4_conv_rate_noisy`), realization-scoped restricted-straggler variants
(`*_of_survMeshRatio`), Appendix G multi-output noisy risk bounds, and intended-domain non-vacuity
witnesses (`joint_letcc_nonvacuity` and `survMeshRatio_nonvacuous_arbitrary_S`).

## Source correspondence
`neurips_2024.tex` (`arXiv:2406.00300v3`):
* `\label{th:optimcal_encdoer}`, `\label{app:proof_convrate}`: `encoderPsiNoisy`, `encoderLamNoisy`,
  `thm3_optimal_encoder_noisy`, `thm3_exists_kernel_optimal_encoder_noisy`, `thm4NoisyConst`,
  `thm4NoisyConst_uncond_le`, `thm4_conv_rate_noisy`, and `*_of_survMeshRatio` variants.
* `\label{app:hdim_f}`, `\label{eq:decoder_opt_highdim}`: `coordNoise`, `multiOutputNoisyDecoder`,
  `multiOutput_noisy_letccRisk_le_sum`, `multiOutput_noisy_letccRisk_opt_le_sum`,
  `joint_letcc_nonvacuity`, `survMeshRatio_nonvacuous_arbitrary_S`.
-/

public section
noncomputable section
namespace Papers.arxiv_2406_00300

open MeasureTheory Set SmoothingSpline intervalIntegral
open scoped ENNReal NNReal InnerProductSpace Polynomial

/-! ### 1. Main Theorem 3 (Noisy) & Main Theorem 4 (Noisy) -/

/-- Strict positivity `0 < encoderPsi (‖u‖ ^ 2)` for any nonzero `u : IntervalH2 (-1) 1 ℝ`. -/
theorem encoderPsi_pos_of_ne_zero {u : IntervalH2 (-1) 1 ℝ} (hu : u ≠ 0) :
    0 < encoderPsi (‖u‖ ^ 2) := by
  have h0 : encoderPsi 0 = 0 := by rw [encoderPsi_def]; ring
  exact h0 ▸ strictMonoOn_encoderPsi (le_refl (0 : ℝ)) (sq_nonneg ‖u‖)
    (sq_pos_of_pos (norm_pos_iff.mpr hu))

/-- Sublinear noisy encoder penalty `\psi(t)^{2/5}`. -/
def encoderPsiNoisy (t : ℝ) : ℝ := (encoderPsi t) ^ (2 / 5 : ℝ)

/-- Definitional unfolding of `encoderPsiNoisy`. -/
theorem encoderPsiNoisy_def (t : ℝ) : encoderPsiNoisy t = (encoderPsi t) ^ (2 / 5 : ℝ) := by rfl

/-- Strict monotonicity of `encoderPsiNoisy` on `[0, \infty)`. -/
theorem strictMonoOn_encoderPsiNoisy : StrictMonoOn encoderPsiNoisy (Ici 0) :=
  fun _ hx _ hy hxy ↦ by
    rw [encoderPsiNoisy_def, encoderPsiNoisy_def]
    exact Real.rpow_lt_rpow (encoderPsi_nonneg hx) (strictMonoOn_encoderPsi hx hy hxy) (by norm_num)

/-- Monotonicity of `encoderPsiNoisy` on `[0, \infty)`. -/
theorem encoderPsiNoisy_mono : MonotoneOn encoderPsiNoisy (Ici 0) :=
  strictMonoOn_encoderPsiNoisy.monotoneOn

/-- Continuity of `encoderPsiNoisy` on `[0, \infty)`. -/
theorem continuousOn_encoderPsiNoisy : ContinuousOn encoderPsiNoisy (Ici 0) := by
  rw [show encoderPsiNoisy = fun t ↦ (encoderPsi t) ^ (2 / 5 : ℝ) from funext encoderPsiNoisy_def]
  exact continuousOn_encoderPsi.rpow_const fun _ _ ↦ Or.inr (by norm_num)

/-- Coercivity `encoderPsiNoisy t \to +\infty` as `t \to +\infty`. -/
theorem tendsto_encoderPsiNoisy_atTop :
    Filter.Tendsto encoderPsiNoisy Filter.atTop Filter.atTop := by
  rw [show encoderPsiNoisy = (fun s : ℝ ↦ s ^ (2 / 5 : ℝ)) ∘ encoderPsi from
    funext encoderPsiNoisy_def]
  exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_encoderPsi_atTop

/-- Noisy encoder regularization weight `\widetilde{\lambda}_e`. -/
def encoderLamNoisy (N S : ℕ) (B B_surv lam₀ σ₀ q ν : ℝ) : ℝ :=
  4 * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) ^ (3 / 5 : ℝ) *
    (thm2Const2 * thm2CLam0 B_surv lam₀ * thm2Poly4 B S * (q ^ 2 + ν ^ 2)) ^ (2 / 5 : ℝ)

/-- Definitional unfolding of `encoderLamNoisy`. -/
theorem encoderLamNoisy_def (N S : ℕ) (B B_surv lam₀ σ₀ q ν : ℝ) :
    encoderLamNoisy N S B B_surv lam₀ σ₀ q ν =
      4 * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) ^ (3 / 5 : ℝ) *
        (thm2Const2 * thm2CLam0 B_surv lam₀ * thm2Poly4 B S * (q ^ 2 + ν ^ 2)) ^ (2 / 5 : ℝ) := by
  rfl

/-- Strict positivity of `encoderLamNoisy` when `S < N`, `0 < lam₀`, `0 < σ₀`, `0 < q^2 + ν^2`. -/
theorem encoderLamNoisy_pos {N S : ℕ} (hSN : S < N) (B B_surv : ℝ) {lam₀ σ₀ q ν : ℝ}
    (hlam₀ : 0 < lam₀) (hσ₀ : 0 < σ₀) (hqν : 0 < q ^ 2 + ν ^ 2) :
    0 < encoderLamNoisy N S B B_surv lam₀ σ₀ q ν := by
  rw [encoderLamNoisy_def]
  have : (0 : ℝ) < ((N - S : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hSN)
  have := thm2Const2_pos; have := thm2CLam0_pos B_surv hlam₀; have := thm2Poly4_pos B S; positivity

/-- **Main Theorem 3, noisy case under a realization-scoped surviving mesh-ratio bound**. -/
theorem thm3_optimal_encoder_noisy_of_survMeshRatio {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B B_surv lam₀ : ℝ}
    (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    (hB_surv : ∀ ω, subBetaDeltaMax β (ℱ ω) / subBetaDeltaMin β (ℱ ω) ≤ B_surv)
    (hlam₀ : 0 < lam₀) (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1) (f : ℝ → ℝ)
    (hf_c2 : ContDiff ℝ 2 f) {q ν : ℝ} (hqν : 0 < q ^ 2 + ν ^ 2)
    (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|) (hν : ∀ s : ℝ, |deriv (deriv f) s| ≤ ν)
    {u_enc : IntervalH2 (-1) 1 ℝ} (hu_ne : u_enc ≠ 0)
    (hlam_lo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤
      thm2OptLam B B_surv S N lam₀ σ₀ ((q ^ 2 + ν ^ 2) * encoderPsi (‖u_enc‖ ^ 2)))
    (hlam_hi : thm2OptLam B B_surv S N lam₀ σ₀
      ((q ^ 2 + ν ^ 2) * encoderPsi (‖u_enc‖ ^ 2)) ≤ lam₀) :
    letccRiskScalar ℙ x α f
        (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (thm2OptLam_pos B B_surv (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS))
            hlam₀ hσ₀ (mul_pos hqν (encoderPsi_pos_of_ne_zero hu_ne))) f u_enc ω).eval t) ≤
      encoderRegObjective α x q (encoderLamNoisy N S B B_surv lam₀ σ₀ q ν)
        encoderPsiNoisy u_enc := by
  have h2 := thm2_conv_rate_noisy_of_survMeshRatio ℙ hℱ hNS hσ₀ hε hindep β hβ hβ_mem hB
    hB_surv hlam₀ (mul_pos hqν (encoderPsi_pos_of_ne_zero hu_ne)) x α hα f hf_c2 hlip u_enc
    (eq71_comp_deriv2_sq_le hf_c2 hlip hν u_enc) hlam_lo hlam_hi
  have hC2 := thm2Const2_pos; have hCL := thm2CLam0_pos B_surv hlam₀; have hP4 := thm2Poly4_pos B S
  have hsplit : (thm2Const2 * thm2CLam0 B_surv lam₀ * thm2Poly4 B S *
        ((q ^ 2 + ν ^ 2) * encoderPsi (‖u_enc‖ ^ 2))) ^ (2 / 5 : ℝ) =
      (thm2Const2 * thm2CLam0 B_surv lam₀ * thm2Poly4 B S * (q ^ 2 + ν ^ 2)) ^ (2 / 5 : ℝ) *
        encoderPsiNoisy (‖u_enc‖ ^ 2) := by
    rw [← mul_assoc _ (q ^ 2 + ν ^ 2), Real.mul_rpow (by positivity)
      (encoderPsi_nonneg (sq_nonneg _)), encoderPsiNoisy_def]
  rw [hsplit] at h2; rw [encoderRegObjective_def, encoderLamNoisy_def]; linarith

/-- **Main Theorem 3, noisy case:**
unconditional form under `betaDeltaMax β / betaDeltaMin β ≤ B` alone (`B_surv = (S + 1) * B`). -/
theorem thm3_optimal_encoder_noisy {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B lam₀ : ℝ}
    (hB : betaDeltaMax β / betaDeltaMin β ≤ B) (hlam₀ : 0 < lam₀)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1) (f : ℝ → ℝ)
    (hf_c2 : ContDiff ℝ 2 f) {q ν : ℝ} (hqν : 0 < q ^ 2 + ν ^ 2)
    (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|) (hν : ∀ s : ℝ, |deriv (deriv f) s| ≤ ν)
    {u_enc : IntervalH2 (-1) 1 ℝ} (hu_ne : u_enc ≠ 0)
    (hlam_lo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤
      thm2OptLam B ((S + 1 : ℝ) * B) S N lam₀ σ₀ ((q ^ 2 + ν ^ 2) * encoderPsi (‖u_enc‖ ^ 2)))
    (hlam_hi : thm2OptLam B ((S + 1 : ℝ) * B) S N lam₀ σ₀
      ((q ^ 2 + ν ^ 2) * encoderPsi (‖u_enc‖ ^ 2)) ≤ lam₀) :
    letccRiskScalar ℙ x α f
        (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (thm2OptLam_pos B ((S + 1 : ℝ) * B)
            (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS))
            hlam₀ hσ₀ (mul_pos hqν (encoderPsi_pos_of_ne_zero hu_ne))) f u_enc ω).eval t) ≤
      encoderRegObjective α x q (encoderLamNoisy N S B ((S + 1 : ℝ) * B) lam₀ σ₀ q ν)
        encoderPsiNoisy u_enc :=
  thm3_optimal_encoder_noisy_of_survMeshRatio ℙ hℱ hNS hσ₀ hε hindep β hβ hβ_mem hB
    (fun ω ↦ subBetaMeshRatio_le hβ hβ_mem (hℱ.card_ge ω) (hNS.trans (hℱ.card_ge ω)) hB)
    hlam₀ x α hα f hf_c2 hqν hlip hν hu_ne hlam_lo hlam_hi

/-- **Existence and kernel-span representation of a global optimal noisy encoder**. -/
theorem thm3_exists_kernel_optimal_encoder_noisy {N S K : ℕ} {α : Fin K → ℝ}
    (hα : ∀ k : Fin K, α k ∈ Icc (-1 : ℝ) 1) (x : Fin K → ℝ) {B B_surv lam₀ σ₀ q ν : ℝ}
    (hlam_e : 0 < encoderLamNoisy N S B B_surv lam₀ σ₀ q ν) :
    (∃ u_star : IntervalH2 (-1) 1 ℝ,
      IsMinOn (encoderRegObjective α x q (encoderLamNoisy N S B B_surv lam₀ σ₀ q ν)
          encoderPsiNoisy) Set.univ u_star ∧
        ∃ z : Fin K → ℝ, ∀ t ∈ Icc (-1 : ℝ) 1,
          u_star.eval t = ∑ k : Fin K, z k * intervalHmKernel (-1) 1 2 t (α k)) ∧
    ∀ u : IntervalH2 (-1) 1 ℝ,
      IsMinOn (encoderRegObjective α x q (encoderLamNoisy N S B B_surv lam₀ σ₀ q ν)
          encoderPsiNoisy) Set.univ u →
        ∃ z : Fin K → ℝ, ∀ t ∈ Icc (-1 : ℝ) 1,
          u.eval t = ∑ k : Fin K, z k * intervalHmKernel (-1) 1 2 t (α k) :=
  ⟨exists_isMinOn_encoderRegObjective hα q hlam_e continuousOn_encoderPsiNoisy
    encoderPsiNoisy_mono tendsto_encoderPsiNoisy_atTop,
   fun _ hu ↦ thm3_encoder_representer_span hα hlam_e strictMonoOn_encoderPsiNoisy hu⟩

/-- `(N, S)`-independent prefactor in Main Theorem 4's noisy rate given
base mesh ratio `B` and surviving mesh-ratio parameter `B_surv`. -/
def thm4NoisyConst (B B_surv lam₀ σ₀ q ν : ℝ) (u_lagr : IntervalH2 (-1) 1 ℝ) : ℝ :=
  4 * (2 * σ₀ ^ 2) ^ (3 / 5 : ℝ) *
    (thm2Const2 * thm2CLam0 B_surv lam₀ * (1 + thm1Dtilde B) * (q ^ 2 + ν ^ 2)) ^ (2 / 5 : ℝ) *
    encoderPsiNoisy (‖u_lagr‖ ^ 2)

/-- Definitional unfolding of `thm4NoisyConst`. -/
theorem thm4NoisyConst_def (B B_surv lam₀ σ₀ q ν : ℝ) (u_lagr : IntervalH2 (-1) 1 ℝ) :
    thm4NoisyConst B B_surv lam₀ σ₀ q ν u_lagr =
      4 * (2 * σ₀ ^ 2) ^ (3 / 5 : ℝ) *
        (thm2Const2 * thm2CLam0 B_surv lam₀ * (1 + thm1Dtilde B) * (q ^ 2 + ν ^ 2)) ^ (2 / 5 : ℝ) *
        encoderPsiNoisy (‖u_lagr‖ ^ 2) := by rfl

/-- Exact polynomial `(S + 1)^{83/20}` factorization of `thm4NoisyConst` when `B_surv = (S + 1) * B`
(since `thm2CLam0 ((S + 1) * B) lam₀ ≤ (S + 1)^{51/8} thm2CLam0 B lam₀`). -/
theorem thm4NoisyConst_uncond_le (S : ℕ) (B : ℝ) {lam₀ σ₀ q ν : ℝ} (hlam₀ : 0 < lam₀)
    (u_lagr : IntervalH2 (-1) 1 ℝ) :
    thm4NoisyConst B ((S + 1 : ℝ) * B) lam₀ σ₀ q ν u_lagr * (S + 1 : ℝ) ^ (8 / 5 : ℝ) ≤
      thm4NoisyConst B B lam₀ σ₀ q ν u_lagr * (S + 1 : ℝ) ^ (83 / 20 : ℝ) := by
  have hS1 : (0 : ℝ) < (S + 1 : ℝ) := by positivity
  have hC2 := thm2Const2_pos
  have hCL_pos := thm2CLam0_pos B hlam₀
  have hCLs_nn := (thm2CLam0_pos ((S + 1 : ℝ) * B) hlam₀).le
  have hD_nn : 0 ≤ 1 + thm1Dtilde B := by
    rw [thm1Dtilde_def]; have hD2 := ragozinD_pos 2
    have hB1 : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right B 1); positivity
  have hqn_nn : 0 ≤ q ^ 2 + ν ^ 2 := by positivity
  have hpsi_nn : 0 ≤ encoderPsiNoisy (‖u_lagr‖ ^ 2) := by
    rw [encoderPsiNoisy_def]; exact Real.rpow_nonneg (encoderPsi_nonneg (sq_nonneg _)) _
  have hbase : thm2Const2 * thm2CLam0 ((S + 1 : ℝ) * B) lam₀ * (1 + thm1Dtilde B) *
        (q ^ 2 + ν ^ 2) ≤
      (S + 1 : ℝ) ^ (51 / 8 : ℝ) * (thm2Const2 * thm2CLam0 B lam₀ * (1 + thm1Dtilde B) *
        (q ^ 2 + ν ^ 2)) :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (thm2CLam0_uncond_le S B hlam₀) hC2.le) hD_nn) hqn_nn)).trans_eq (by ring)
  have hrpow : (thm2Const2 * thm2CLam0 ((S + 1 : ℝ) * B) lam₀ * (1 + thm1Dtilde B) *
        (q ^ 2 + ν ^ 2)) ^ (2 / 5 : ℝ) ≤
      (S + 1 : ℝ) ^ (51 / 20 : ℝ) * (thm2Const2 * thm2CLam0 B lam₀ * (1 + thm1Dtilde B) *
        (q ^ 2 + ν ^ 2)) ^ (2 / 5 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) hbase (by positivity)).trans_eq <| by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS1.le]
      congr 2; norm_num
  have hadd : (S + 1 : ℝ) ^ (51 / 20 : ℝ) * (S + 1 : ℝ) ^ (8 / 5 : ℝ) =
      (S + 1 : ℝ) ^ (83 / 20 : ℝ) := by
    rw [← Real.rpow_add hS1]; congr 1; norm_num
  rw [thm4NoisyConst_def, thm4NoisyConst_def]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    hrpow (by positivity : 0 ≤ 4 * (2 * σ₀ ^ 2) ^ (3 / 5 : ℝ))) hpsi_nn)
    (Real.rpow_nonneg hS1.le (8 / 5 : ℝ))
  exact hm.trans_eq (by rw [← hadd]; ring)

private lemma thm2Poly4_le_one_add_thm1Dtilde (B : ℝ) (S : ℕ) :
    thm2Poly4 B S ≤ (1 + thm1Dtilde B) * (S + 1 : ℝ) ^ 4 := by
  rw [thm2Poly4_def, thm1Dtilde_def]
  have hS1 : (1 : ℝ) ≤ (S + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) S]
  have h04 : (1 : ℝ) ≤ (S + 1 : ℝ) ^ 4 := one_le_pow₀ hS1
  have h34 : (S + 1 : ℝ) ^ 3 ≤ (S + 1 : ℝ) ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have hB1 : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right B 1)
  have hP : ragozinP 2 ((S + 1 : ℝ) * max B 1) = 216 * max B 1 ^ 2 * (S + 1 : ℝ) ^ 2 := by
    change 2 * (2 : ℝ) ^ 2 * ((2 + 1 : ℕ) : ℝ) ^ (2 * 2 - 1) *
      ((S + 1 : ℝ) * max B 1) ^ (2 * (2 - 1)) = _; push_cast; ring
  rw [hP]; nlinarith [mul_le_mul_of_nonneg_left h34 (by positivity : 0 ≤ 432 * max B 1 ^ 3)]

private lemma encoderLamNoisy_le_thm4NoisyConst {N S : ℕ} (hNS : 2 ≤ N - S) (h2S : 2 * S ≤ N)
    (B B_surv : ℝ) {lam₀ σ₀ q ν : ℝ} (hlam₀ : 0 < lam₀) (hσ₀ : 0 < σ₀) (hqν : 0 < q ^ 2 + ν ^ 2)
    (u_lagr : IntervalH2 (-1) 1 ℝ) :
    encoderLamNoisy N S B B_surv lam₀ σ₀ q ν * encoderPsiNoisy (‖u_lagr‖ ^ 2) ≤
      thm4NoisyConst B B_surv lam₀ σ₀ q ν u_lagr *
        (S + 1 : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNS_pos : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
  have h2NS : (N : ℝ) ≤ 2 * ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (N - S))
  have hdiv : σ₀ ^ 2 / ((N - S : ℕ) : ℝ) ≤ (2 * σ₀ ^ 2) * (N : ℝ)⁻¹ := by
    rw [div_le_iff₀ hNS_pos]
    calc σ₀ ^ 2 = (2 * σ₀ ^ 2 * (N : ℝ)⁻¹) * ((N : ℝ) / 2) := by field_simp [hN_pos.ne']
      _ ≤ (2 * σ₀ ^ 2 * (N : ℝ)⁻¹) * ((N - S : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hr1 : (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) ^ (3 / 5 : ℝ) ≤
      (2 * σ₀ ^ 2) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) :=
    (Real.rpow_le_rpow (by positivity) hdiv (by positivity)).trans_eq <| by
      rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hN_pos.le),
        Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
  have hC2 := thm2Const2_pos; have hCL := thm2CLam0_pos B_surv hlam₀
  have hD_nn : 0 ≤ 1 + thm1Dtilde B := by
    rw [thm1Dtilde_def]; have hD2 := ragozinD_pos 2
    have hB1 : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right B 1); positivity
  have hpoly_le : thm2Const2 * thm2CLam0 B_surv lam₀ * thm2Poly4 B S * (q ^ 2 + ν ^ 2) ≤
      (thm2Const2 * thm2CLam0 B_surv lam₀ * (1 + thm1Dtilde B) * (q ^ 2 + ν ^ 2)) *
        (S + 1 : ℝ) ^ 4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (thm2Poly4_le_one_add_thm1Dtilde B S)
      (by positivity)) hqν.le).trans_eq (by ring)
  have hr2 : (thm2Const2 * thm2CLam0 B_surv lam₀ * thm2Poly4 B S * (q ^ 2 + ν ^ 2)) ^ (2 / 5 : ℝ) ≤
      (thm2Const2 * thm2CLam0 B_surv lam₀ * (1 + thm1Dtilde B) * (q ^ 2 + ν ^ 2)) ^ (2 / 5 : ℝ) *
        (S + 1 : ℝ) ^ (8 / 5 : ℝ) :=
    (Real.rpow_le_rpow (by have := thm2Poly4_pos B S; positivity) hpoly_le
      (by positivity)).trans_eq <| by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((S + 1 : ℝ)),
        ← Real.rpow_mul (by positivity)]; congr 2; norm_num
  have hpsi_nn : 0 ≤ encoderPsiNoisy (‖u_lagr‖ ^ 2) := by
    rw [encoderPsiNoisy_def]; exact Real.rpow_nonneg (encoderPsi_nonneg (sq_nonneg _)) _
  rw [encoderLamNoisy_def, thm4NoisyConst_def]
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by norm_num : (0 : ℝ) ≤ 4)) hr2
    (by have := thm2Poly4_pos B S; positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_right hm hpsi_nn).trans_eq (by ring)

/-- Lagrange interpolant `polyToIntervalH2` is nonzero whenever some target value `x k ≠ 0`. -/
theorem lagrange_polyToIntervalH2_ne_zero {K : ℕ} {α : Fin K → ℝ} (hα_inj : Function.Injective α)
    (hα_mem : ∀ k, α k ∈ Ioo (-1 : ℝ) 1) {x : Fin K → ℝ} (hx : ∃ k, x k ≠ 0) :
    polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) (Lagrange.interpolate Finset.univ α x) ≠ 0 := by
  intro h0; obtain ⟨k, hxk⟩ := hx
  have hk_icc : α k ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hα_mem k)
  have hev : (polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
      (Lagrange.interpolate Finset.univ α x)).eval (α k) = x k := by
    rw [polyToIntervalH2_eval (by norm_num) _ hk_icc]
    exact Lagrange.eval_interpolate_at_node x hα_inj.injOn (Finset.mem_univ k)
  rw [h0, ← IntervalH2.evalCLM_apply (by norm_num : (-1 : ℝ) ≤ 1) (α k) hk_icc, map_zero] at hev
  exact hxk hev.symm

/-- **Main Theorem 4, noisy convergence rate under a realization-scoped surviving mesh-ratio
bound**: when every realized straggler
set `ℱ ω` satisfies `subBetaDeltaMax β (ℱ ω) / subBetaDeltaMin β (ℱ ω) ≤ B_surv`, both `u_lagr`
and any global minimizer `u_star` achieve `O((S + 1)^{8/5} N^{-3/5})` (and `O(S^{8/5} N^{-3/5})`
for `1 ≤ S`) with `(N, S)`-independent prefactor `thm4NoisyConst B B_surv lam₀ σ₀ q ν u_lagr`. -/
theorem thm4_conv_rate_noisy_of_survMeshRatio {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (h2S : 2 * S ≤ N) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {ε : Ω_prob → Fin N → Vec 1}
    (hε : IsWorkerNoise ℙ σ₀ ε) (hindep : StragglerNoiseIndep ℙ ℱ ε)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B B_surv lam₀ : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    (hB_surv : ∀ ω, subBetaDeltaMax β (ℱ ω) / subBetaDeltaMin β (ℱ ω) ≤ B_surv)
    (hlam₀ : 0 < lam₀) {x : Fin K → ℝ} (hx : ∃ k, x k ≠ 0)
    {α : Fin K → ℝ} (hα_inj : Function.Injective α) (hα_mem : ∀ k, α k ∈ Ioo (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) {q ν : ℝ} (hqν : 0 < q ^ 2 + ν ^ 2)
    (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|) (hν : ∀ s : ℝ, |deriv (deriv f) s| ≤ ν) :
    let u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
      (Lagrange.interpolate Finset.univ α x)
    let D2_lagr := (q ^ 2 + ν ^ 2) * encoderPsi (‖u_lagr‖ ^ 2)
    ((((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ thm2OptLam B B_surv S N lam₀ σ₀ D2_lagr →
      thm2OptLam B B_surv S N lam₀ σ₀ D2_lagr ≤ lam₀ →
      letccRiskScalar ℙ x α f
          (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
            (thm2OptLam_pos B B_surv (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS))
              hlam₀ hσ₀ (mul_pos hqν (encoderPsi_pos_of_ne_zero
                (lagrange_polyToIntervalH2_ne_zero hα_inj hα_mem hx)))) f u_lagr ω).eval t) ≤
        thm4NoisyConst B B_surv lam₀ σ₀ q ν u_lagr *
          (S + 1 : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ))) ∧
    (1 ≤ S →
      thm4NoisyConst B B_surv lam₀ σ₀ q ν u_lagr *
          (S + 1 : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) ≤
        (2 : ℝ) ^ (8 / 5 : ℝ) * thm4NoisyConst B B_surv lam₀ σ₀ q ν u_lagr *
          (S : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ))) ∧
    ∀ u_star : IntervalH2 (-1) 1 ℝ,
      IsMinOn (encoderRegObjective α x q (encoderLamNoisy N S B B_surv lam₀ σ₀ q ν)
          encoderPsiNoisy) Set.univ u_star →
        ∀ (hu_ne : u_star ≠ 0),
          (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤
            thm2OptLam B B_surv S N lam₀ σ₀ ((q ^ 2 + ν ^ 2) * encoderPsi (‖u_star‖ ^ 2)) →
          thm2OptLam B B_surv S N lam₀ σ₀
            ((q ^ 2 + ν ^ 2) * encoderPsi (‖u_star‖ ^ 2)) ≤ lam₀ →
          letccRiskScalar ℙ x α f
              (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
                (thm2OptLam_pos B B_surv (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS))
                  hlam₀ hσ₀ (mul_pos hqν (encoderPsi_pos_of_ne_zero hu_ne))) f u_star ω).eval t) ≤
            thm4NoisyConst B B_surv lam₀ σ₀ q ν u_lagr *
              (S + 1 : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) := by
  dsimp only
  have hα_icc : ∀ k, α k ∈ Icc (-1 : ℝ) 1 := fun k ↦ Ioo_subset_Icc_self (hα_mem k)
  set u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
    (Lagrange.interpolate Finset.univ α x)
  have hu_lagr_ne := lagrange_polyToIntervalH2_ne_zero hα_inj hα_mem hx
  have hlagr_obj : encoderRegObjective α x q (encoderLamNoisy N S B B_surv lam₀ σ₀ q ν)
      encoderPsiNoisy u_lagr =
      encoderLamNoisy N S B B_surv lam₀ σ₀ q ν * encoderPsiNoisy (‖u_lagr‖ ^ 2) := by
    rw [encoderRegObjective_def, show (∑ k : Fin K, (u_lagr.eval (α k) - x k) ^ 2) = 0 from
      Finset.sum_eq_zero fun k _ ↦ by
        rw [polyToIntervalH2_eval (by norm_num) _ (hα_icc k),
          Lagrange.eval_interpolate_at_node x hα_inj.injOn (Finset.mem_univ k), sub_self, sq,
          mul_zero], mul_zero, zero_add]
  have hrate := encoderLamNoisy_le_thm4NoisyConst hNS h2S B B_surv hlam₀ hσ₀ hqν u_lagr
  refine ⟨fun hlo hhi ↦ ((thm3_optimal_encoder_noisy_of_survMeshRatio ℙ hℱ hNS hσ₀ hε hindep β
      hβ hβ_mem hB hB_surv hlam₀ x α hα_icc f hf_c2 hqν hlip hν hu_lagr_ne
      hlo hhi).trans_eq hlagr_obj).trans hrate,
    fun hS1 ↦ ?_,
    fun u_star hu_star hu_ne hlo hhi ↦
      (((thm3_optimal_encoder_noisy_of_survMeshRatio ℙ hℱ hNS hσ₀ hε hindep β hβ hβ_mem hB
        hB_surv hlam₀ x α hα_icc f hf_c2 hqν hlip hν hu_ne hlo hhi).trans
        (hu_star (Set.mem_univ u_lagr))).trans_eq hlagr_obj).trans hrate⟩
  have h2S_le : (S + 1 : ℝ) ≤ 2 * (S : ℝ) := by
    have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
    linarith
  have hrS : (S + 1 : ℝ) ^ (8 / 5 : ℝ) ≤ (2 : ℝ) ^ (8 / 5 : ℝ) * (S : ℝ) ^ (8 / 5 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) h2S_le (by positivity)).trans_eq
      (Real.mul_rpow (by norm_num) (Nat.cast_nonneg S))
  have hC_nn : 0 ≤ thm4NoisyConst B B_surv lam₀ σ₀ q ν u_lagr := by
    rw [thm4NoisyConst_def, encoderPsiNoisy_def]
    have hC2 := thm2Const2_pos; have hCL := thm2CLam0_pos B_surv hlam₀
    have hD : 0 ≤ 1 + thm1Dtilde B := by
      rw [thm1Dtilde_def]; have hD2 := ragozinD_pos 2
      have hB1 : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right B 1); positivity
    have hP := encoderPsi_nonneg (sq_nonneg ‖u_lagr‖)
    positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrS hC_nn)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_eq (by ring)

/-- **Main Theorem 4, unconditional noisy bound:** assumes only `betaDeltaMax β / betaDeltaMin β
≤ B`, yielding
for both `u_lagr` and any global minimizer `u_star ≠ 0`: (i) the `thm4NoisyConst B ((S + 1) * B)`
bound, and (ii) the `(N, S)`-separated `O((S + 1)^{83/20} N^{-3/5})` bound (`O_S(N^{-3/5})` for
fixed `S`), where `thm4NoisyConst B B lam₀ σ₀ q ν u_lagr` is strictly independent of `(N, S)`. -/
theorem thm4_conv_rate_noisy {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (h2S : 2 * S ≤ N) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {ε : Ω_prob → Fin N → Vec 1}
    (hε : IsWorkerNoise ℙ σ₀ ε) (hindep : StragglerNoiseIndep ℙ ℱ ε)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B lam₀ : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B) (hlam₀ : 0 < lam₀)
    {x : Fin K → ℝ} (hx : ∃ k, x k ≠ 0) {α : Fin K → ℝ} (hα_inj : Function.Injective α)
    (hα_mem : ∀ k, α k ∈ Ioo (-1 : ℝ) 1) (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) {q ν : ℝ}
    (hqν : 0 < q ^ 2 + ν ^ 2) (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|)
    (hν : ∀ s : ℝ, |deriv (deriv f) s| ≤ ν) :
    let u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
      (Lagrange.interpolate Finset.univ α x)
    let D2_lagr := (q ^ 2 + ν ^ 2) * encoderPsi (‖u_lagr‖ ^ 2)
    ((((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ thm2OptLam B ((S + 1 : ℝ) * B) S N lam₀ σ₀ D2_lagr →
      thm2OptLam B ((S + 1 : ℝ) * B) S N lam₀ σ₀ D2_lagr ≤ lam₀ →
      letccRiskScalar ℙ x α f
          (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
            (thm2OptLam_pos B ((S + 1 : ℝ) * B)
              (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS)) hlam₀ hσ₀
              (mul_pos hqν (encoderPsi_pos_of_ne_zero
                (lagrange_polyToIntervalH2_ne_zero hα_inj hα_mem hx)))) f u_lagr ω).eval t) ≤
        thm4NoisyConst B ((S + 1 : ℝ) * B) lam₀ σ₀ q ν u_lagr *
          (S + 1 : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) ∧
      letccRiskScalar ℙ x α f
          (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
            (thm2OptLam_pos B ((S + 1 : ℝ) * B)
              (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS)) hlam₀ hσ₀
              (mul_pos hqν (encoderPsi_pos_of_ne_zero
                (lagrange_polyToIntervalH2_ne_zero hα_inj hα_mem hx)))) f u_lagr ω).eval t) ≤
        thm4NoisyConst B B lam₀ σ₀ q ν u_lagr *
          (S + 1 : ℝ) ^ (83 / 20 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ))) ∧
    ∀ u_star : IntervalH2 (-1) 1 ℝ,
      IsMinOn (encoderRegObjective α x q (encoderLamNoisy N S B ((S + 1 : ℝ) * B) lam₀ σ₀ q ν)
          encoderPsiNoisy) Set.univ u_star →
        ∀ (hu_ne : u_star ≠ 0),
          (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤
            thm2OptLam B ((S + 1 : ℝ) * B) S N lam₀ σ₀
              ((q ^ 2 + ν ^ 2) * encoderPsi (‖u_star‖ ^ 2)) →
          thm2OptLam B ((S + 1 : ℝ) * B) S N lam₀ σ₀
            ((q ^ 2 + ν ^ 2) * encoderPsi (‖u_star‖ ^ 2)) ≤ lam₀ →
          letccRiskScalar ℙ x α f
              (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
                (thm2OptLam_pos B ((S + 1 : ℝ) * B)
                  (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS))
                  hlam₀ hσ₀ (mul_pos hqν (encoderPsi_pos_of_ne_zero hu_ne))) f u_star ω).eval t) ≤
            thm4NoisyConst B B lam₀ σ₀ q ν u_lagr *
              (S + 1 : ℝ) ^ (83 / 20 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) := by
  dsimp only
  set u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
    (Lagrange.interpolate Finset.univ α x)
  have hbase := thm4_conv_rate_noisy_of_survMeshRatio ℙ hℱ hNS h2S hσ₀ hε hindep β hβ hβ_mem hB
    (fun ω ↦ subBetaMeshRatio_le hβ hβ_mem (hℱ.card_ge ω) (hNS.trans (hℱ.card_ge ω)) hB)
    hlam₀ hx hα_inj hα_mem f hf_c2 hqν hlip hν
  have hsep : thm4NoisyConst B ((S + 1 : ℝ) * B) lam₀ σ₀ q ν u_lagr *
        (S + 1 : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) ≤
      thm4NoisyConst B B lam₀ σ₀ q ν u_lagr *
        (S + 1 : ℝ) ^ (83 / 20 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) :=
    mul_le_mul_of_nonneg_right (thm4NoisyConst_uncond_le S B hlam₀ u_lagr)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  exact ⟨fun hlo hhi ↦ ⟨hbase.1 hlo hhi, (hbase.1 hlo hhi).trans hsep⟩,
    fun u_star hu_star hu_ne hlo hhi ↦ (hbase.2.2 u_star hu_star hu_ne hlo hhi).trans hsep⟩

/-! ### 2. Appendix G Multi-Output Noisy Bounds -/

/-- Extract `j`-th output coordinate of worker noise `ε` into `Vec 1`. -/
def coordNoise {Ω_prob : Type*} {N m : ℕ} (ε : Ω_prob → Fin N → Vec m) (j : Fin m)
    (ω : Ω_prob) (n : Fin N) : Vec 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ ε ω n j)
@[simp, grind =] theorem coordNoise_apply {Ω_prob : Type*} {N m : ℕ}
    (ε : Ω_prob → Fin N → Vec m) (j : Fin m) (ω : Ω_prob) (n : Fin N) (i : Fin 1) :
    coordNoise ε j ω n i = ε ω n j := by rfl

/-- Coordinate projection `coordNoise ε j` preserves `IsWorkerNoise`. -/
theorem isWorkerNoise_coordNoise {Ω_prob : Type*} [MeasurableSpace Ω_prob] {N m : ℕ}
    {ℙ : Measure Ω_prob} {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec m} (hε : IsWorkerNoise ℙ σ₀ ε)
    (j : Fin m) : IsWorkerNoise ℙ σ₀ (coordNoise ε j) :=
  ⟨hε.sigma_nonneg, fun n _ ↦ hε.measurable_coord n j, fun n _ ↦ hε.memLp_two n j,
   fun n _ ↦ hε.mean_zero n j, fun n _ ↦ hε.second_moment_le n j,
   fun n₁ i₁ n₂ i₂ hne ↦ hε.uncorrelated n₁ j n₂ j fun h ↦
     hne (Prod.ext (Prod.ext_iff.mp h).1 (Subsingleton.elim i₁ i₂))⟩

/-- Coordinate projection `coordNoise ε j` preserves `StragglerNoiseIndep`. -/
theorem stragglerNoiseIndep_coordNoise {Ω_prob : Type*} [MeasurableSpace Ω_prob] {N m : ℕ}
    {ℙ : Measure Ω_prob} {ℱ : Ω_prob → Finset (Fin N)} {ε : Ω_prob → Fin N → Vec m}
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (j : Fin m) :
    StragglerNoiseIndep ℙ ℱ (coordNoise ε j) := by
  rw [stragglerNoiseIndep_iff] at hindep ⊢
  exact hindep.comp measurable_id (measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun _ ↦
    (measurable_pi_apply j).comp (measurable_pi_apply n))

/-- Coordinatewise noisy smoothing-spline decoder for `f : ℝ → Vec m`. -/
def multiOutputNoisyDecoder {Ω_prob : Type*} {N S m : ℕ} (ℱ : Ω_prob → Finset (Fin N))
    (ε : Ω_prob → Fin N → Vec m) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (hℱ_card : ∀ ω, N - S ≤ (ℱ ω).card) (hNS : 2 ≤ N - S)
    {lam_d : Fin m → ℝ} (hlam : ∀ j, 0 < lam_d j) (f : ℝ → Vec m)
    (u_enc : IntervalH2 (-1) 1 ℝ) (ω : Ω_prob) (t : ℝ) : Vec m :=
  WithLp.toLp 2 fun j : Fin m ↦
    (noisyDecoder ℱ (coordNoise ε j) β hβ hβ_mem hℱ_card hNS
      (hlam j) (fun s ↦ f s j) u_enc ω).eval t
@[simp, grind =] theorem multiOutputNoisyDecoder_apply {Ω_prob : Type*} {N S m : ℕ}
    (ℱ : Ω_prob → Finset (Fin N)) (ε : Ω_prob → Fin N → Vec m) (β : Fin N → ℝ)
    (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    (hℱ_card : ∀ ω, N - S ≤ (ℱ ω).card) (hNS : 2 ≤ N - S) {lam_d : Fin m → ℝ}
    (hlam : ∀ j, 0 < lam_d j) (f : ℝ → Vec m) (u_enc : IntervalH2 (-1) 1 ℝ)
    (ω : Ω_prob) (t : ℝ) (j : Fin m) :
    multiOutputNoisyDecoder ℱ ε β hβ hβ_mem hℱ_card hNS hlam f u_enc ω t j =
      (noisyDecoder ℱ (coordNoise ε j) β hβ hβ_mem hℱ_card hNS (hlam j)
        (fun s ↦ f s j) u_enc ω).eval t := by rfl

private lemma letccRisk_eq_sum_coord {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {K m : ℕ} (x α : Fin K → ℝ)
    (f : ℝ → Vec m) (u_dec : Ω_prob → ℝ → Vec m)
    (hmem : ∀ (j : Fin m) (k : Fin K), MemLp (fun ω ↦ u_dec ω (α k) j) 2 ℙ) :
    letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0)) u_dec =
      ∑ j : Fin m, letccRiskScalar ℙ x α (fun s ↦ f s j) (fun ω t ↦ u_dec ω t j) := by
  rw [letccRisk_def]; simp_rw [toVec1_apply]
  have hpt : (fun ω ↦ (1 / (K : ℝ)) * ∑ k : Fin K, ‖u_dec ω (α k) - f (x k)‖ ^ 2) =
      fun ω ↦ ∑ j : Fin m, ((1 / (K : ℝ)) * ∑ k : Fin K, (u_dec ω (α k) j - f (x k) j) ^ 2) := by
    ext ω; simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ω ↦ (1 / (K : ℝ)) * ∑ k : Fin K, (u_dec ω (α k) j - f (x k) j) ^ 2) ℙ :=
    fun j _ ↦ (integrable_finsetSum Finset.univ fun k _ ↦
      ((hmem j k).sub (memLp_const (f (x k) j))).integrable_sq).const_mul _
  rw [hpt, integral_finsetSum Finset.univ hint]
  exact Finset.sum_congr rfl fun j _ ↦
    (letccRiskScalar_def ℙ x α (fun s ↦ f s j) (fun ω t ↦ u_dec ω t j)).symm

/-- **Appendix G multi-output noisy `LeTCC` risk bound under a realization-scoped surviving
mesh-ratio bound**. -/
theorem multiOutput_noisy_letccRisk_le_sum_of_survMeshRatio {Ω_prob : Type*}
    [MeasurableSpace Ω_prob] (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K m : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec m} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B B_surv : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    (hB_surv : ∀ ω, subBetaDeltaMax β (ℱ ω) / subBetaDeltaMin β (ℱ ω) ≤ B_surv)
    {lam_d lam₀ : Fin m → ℝ} (hlam₀ : ∀ j, 0 < lam₀ j)
    (hlam_lo : ∀ j, (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ lam_d j) (hlam_hi : ∀ j, lam_d j ≤ lam₀ j)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1) (f : ℝ → Vec m)
    (hf_c2 : ∀ j, ContDiff ℝ 2 (fun s ↦ f s j)) {q : Fin m → ℝ}
    (hlip : ∀ j s t, |f s j - f t j| ≤ q j * |s - t|) (u_enc : IntervalH2 (-1) 1 ℝ) :
    letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0))
        (multiOutputNoisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (fun j ↦ lt_of_lt_of_le (by
            have : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
            positivity) (hlam_lo j)) f u_enc) ≤
      (∑ j : Fin m, (thm2BiasPrefactor (lam₀ j) * thm2Poly4 B S *
            ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) (fun s ↦ f s j)
              (hf_c2 j) u_enc).deriv2‖ ^ 2 * (lam_d j) ^ (3 / 4 : ℝ) +
          thm2VarPrefactor B_surv (lam₀ j) * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) *
            (lam_d j) ^ (-(1 / 2 : ℝ)))) +
        (2 * (∑ j : Fin m, (q j) ^ 2) / (K : ℝ)) * ∑ k : Fin K, (u_enc.eval (α k) - x k) ^ 2 := by
  have hNS_pos : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
  have hlam : ∀ j, 0 < lam_d j := fun j ↦ lt_of_lt_of_le (by positivity) (hlam_lo j)
  rw [letccRisk_eq_sum_coord ℙ x α f _ fun j k ↦ memLp_noisyDecoder_eval ℙ hℱ hNS
    (isWorkerNoise_coordNoise hε j) β hβ hβ_mem (hlam j) (fun s ↦ f s j) u_enc (hα k)]
  refine (Finset.sum_le_sum fun j _ ↦ thm2_conv_rate_noisy_general_lam_of_survMeshRatio ℙ hℱ hNS
    (isWorkerNoise_coordNoise hε j) (stragglerNoiseIndep_coordNoise hindep j) β hβ hβ_mem hB
    hB_surv (hlam₀ j) (hlam_lo j) (hlam_hi j) x α hα (fun s ↦ f s j) (hf_c2 j) (hlip j)
    u_enc).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    ← Finset.mul_sum Finset.univ (fun j ↦ (q j) ^ 2) 2]

/-- **Appendix G multi-output noisy `LeTCC` risk bound:** unconditional general-`\lambda_d`
noisy risk bound under
`betaDeltaMax β / betaDeltaMin β ≤ B` alone. -/
theorem multiOutput_noisy_letccRisk_le_sum {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K m : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec m} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d lam₀ : Fin m → ℝ} (hlam₀ : ∀ j, 0 < lam₀ j)
    (hlam_lo : ∀ j, (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ lam_d j) (hlam_hi : ∀ j, lam_d j ≤ lam₀ j)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1) (f : ℝ → Vec m)
    (hf_c2 : ∀ j, ContDiff ℝ 2 (fun s ↦ f s j)) {q : Fin m → ℝ}
    (hlip : ∀ j s t, |f s j - f t j| ≤ q j * |s - t|) (u_enc : IntervalH2 (-1) 1 ℝ) :
    letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0))
        (multiOutputNoisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (fun j ↦ lt_of_lt_of_le (by
            have : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
            positivity) (hlam_lo j)) f u_enc) ≤
      (∑ j : Fin m, (thm2BiasPrefactor (lam₀ j) * thm2Poly4 B S *
            ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) (fun s ↦ f s j)
              (hf_c2 j) u_enc).deriv2‖ ^ 2 * (lam_d j) ^ (3 / 4 : ℝ) +
          thm2VarPrefactor ((S + 1 : ℝ) * B) (lam₀ j) * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) *
            (lam_d j) ^ (-(1 / 2 : ℝ)))) +
        (2 * (∑ j : Fin m, (q j) ^ 2) / (K : ℝ)) * ∑ k : Fin K, (u_enc.eval (α k) - x k) ^ 2 :=
  multiOutput_noisy_letccRisk_le_sum_of_survMeshRatio ℙ hℱ hNS hε hindep β hβ hβ_mem hB
    (fun ω ↦ subBetaMeshRatio_le hβ hβ_mem (hℱ.card_ge ω) (hNS.trans (hℱ.card_ge ω)) hB)
    hlam₀ hlam_lo hlam_hi x α hα f hf_c2 hlip u_enc

/-- **Appendix G multi-output noisy `LeTCC` risk bound at coordinatewise optimal `\lambda_d^*`
under a realization-scoped surviving mesh-ratio bound**. -/
theorem multiOutput_noisy_letccRisk_opt_le_sum_of_survMeshRatio {Ω_prob : Type*}
    [MeasurableSpace Ω_prob] (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K m : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {ε : Ω_prob → Fin N → Vec m} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B B_surv : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    (hB_surv : ∀ ω, subBetaDeltaMax β (ℱ ω) / subBetaDeltaMin β (ℱ ω) ≤ B_surv)
    {lam₀ D2_upper : Fin m → ℝ} (hlam₀ : ∀ j, 0 < lam₀ j) (hD2_pos : ∀ j, 0 < D2_upper j)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1) (f : ℝ → Vec m)
    (hf_c2 : ∀ j, ContDiff ℝ 2 (fun s ↦ f s j)) {q : Fin m → ℝ}
    (hlip : ∀ j s t, |f s j - f t j| ≤ q j * |s - t|) (u_enc : IntervalH2 (-1) 1 ℝ)
    (hD2_le : ∀ j, ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) (fun s ↦ f s j)
      (hf_c2 j) u_enc).deriv2‖ ^ 2 ≤ D2_upper j)
    (hlam_lo : ∀ j, (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤
      thm2OptLam B B_surv S N (lam₀ j) σ₀ (D2_upper j))
    (hlam_hi : ∀ j, thm2OptLam B B_surv S N (lam₀ j) σ₀ (D2_upper j) ≤ lam₀ j) :
    letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0))
        (multiOutputNoisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (fun j ↦ thm2OptLam_pos B B_surv (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS))
            (hlam₀ j) hσ₀ (hD2_pos j)) f u_enc) ≤
      (∑ j : Fin m, 4 * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) ^ (3 / 5 : ℝ) *
          (thm2Const2 * thm2CLam0 B_surv (lam₀ j) * thm2Poly4 B S * D2_upper j) ^ (2 / 5 : ℝ)) +
        (2 * (∑ j : Fin m, (q j) ^ 2) / (K : ℝ)) * ∑ k : Fin K, (u_enc.eval (α k) - x k) ^ 2 := by
  have hSN : S < N := Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS)
  rw [letccRisk_eq_sum_coord ℙ x α f _ fun j k ↦ memLp_noisyDecoder_eval ℙ hℱ hNS
    (isWorkerNoise_coordNoise hε j) β hβ hβ_mem
    (thm2OptLam_pos B B_surv hSN (hlam₀ j) hσ₀ (hD2_pos j)) (fun s ↦ f s j) u_enc (hα k)]
  refine (Finset.sum_le_sum fun j _ ↦ thm2_conv_rate_noisy_of_survMeshRatio ℙ hℱ hNS hσ₀
    (isWorkerNoise_coordNoise hε j) (stragglerNoiseIndep_coordNoise hindep j) β hβ hβ_mem hB
    hB_surv (hlam₀ j) (hD2_pos j) x α hα (fun s ↦ f s j) (hf_c2 j) (hlip j) u_enc (hD2_le j)
    (hlam_lo j) (hlam_hi j)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    ← Finset.mul_sum Finset.univ (fun j ↦ (q j) ^ 2) 2]

/-- **Appendix G multi-output noisy `LeTCC` risk bound at coordinatewise optimal
`\lambda_d^*`**: unconditional form under `hB` alone. -/
theorem multiOutput_noisy_letccRisk_opt_le_sum {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K m : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {ε : Ω_prob → Fin N → Vec m} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam₀ D2_upper : Fin m → ℝ} (hlam₀ : ∀ j, 0 < lam₀ j) (hD2_pos : ∀ j, 0 < D2_upper j)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1) (f : ℝ → Vec m)
    (hf_c2 : ∀ j, ContDiff ℝ 2 (fun s ↦ f s j)) {q : Fin m → ℝ}
    (hlip : ∀ j s t, |f s j - f t j| ≤ q j * |s - t|) (u_enc : IntervalH2 (-1) 1 ℝ)
    (hD2_le : ∀ j, ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) (fun s ↦ f s j)
      (hf_c2 j) u_enc).deriv2‖ ^ 2 ≤ D2_upper j)
    (hlam_lo : ∀ j, (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤
      thm2OptLam B ((S + 1 : ℝ) * B) S N (lam₀ j) σ₀ (D2_upper j))
    (hlam_hi : ∀ j, thm2OptLam B ((S + 1 : ℝ) * B) S N (lam₀ j) σ₀ (D2_upper j) ≤ lam₀ j) :
    letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0))
        (multiOutputNoisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (fun j ↦ thm2OptLam_pos B ((S + 1 : ℝ) * B)
            (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS))
            (hlam₀ j) hσ₀ (hD2_pos j)) f u_enc) ≤
      (∑ j : Fin m, 4 * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) ^ (3 / 5 : ℝ) *
          (thm2Const2 * thm2CLam0 ((S + 1 : ℝ) * B) (lam₀ j) * thm2Poly4 B S * D2_upper j) ^
            (2 / 5 : ℝ)) +
        (2 * (∑ j : Fin m, (q j) ^ 2) / (K : ℝ)) * ∑ k : Fin K, (u_enc.eval (α k) - x k) ^ 2 :=
  multiOutput_noisy_letccRisk_opt_le_sum_of_survMeshRatio ℙ hℱ hNS hσ₀ hε hindep β hβ hβ_mem hB
    (fun ω ↦ subBetaMeshRatio_le hβ hβ_mem (hℱ.card_ge ω) (hNS.trans (hℱ.card_ge ω)) hB)
    hlam₀ hD2_pos x α hα f hf_c2 hlip u_enc hD2_le hlam_lo hlam_hi

/-! ### 3. Joint Intended-Domain & Arbitrary-`S` Fixed-`B_surv` Non-Vacuity Witnesses -/

/-- **Joint intended-domain non-vacuity witness** on `N = 6, S = 1, K = 3`,
`CanonicalSample 6 1 1`, `β_n = -5/7 + (2/7)n`, `α = ![-1/2, 0, 1/2]`, `x = ![0, 1/2, 1]`,
`f = Real.sin`, and `u_id(t) = t`, simultaneously instantiating `IsStragglerProcess`,
`IsWorkerNoise`, `StragglerNoiseIndep`, Main Theorems 1, 2, 3, 4 (noiseless and unconditional
noisy including the `\lambda_d^*` cutoff sandwich), and Proposition 1. -/
theorem joint_letcc_nonvacuity :
    let ℙ₀ := canonicalProb 6 1 1; let ℱ₀ := canonicalStragglers 6 1 1
    let ε₀ := canonicalNoise 6 1 1 (1 / 1000)
    let β : Fin 6 → ℝ := fun n ↦ -5 / 7 + (2 / 7 : ℝ) * (n.1 : ℝ)
    let α : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]; let x : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let u_id := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) Polynomial.X
    let u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
      (Lagrange.interpolate Finset.univ α x)
    IsStragglerProcess 6 1 ℱ₀ ∧
      IsWorkerNoise ℙ₀ (1 / 1000) ε₀ ∧ StragglerNoiseIndep ℙ₀ ℱ₀ ε₀ ∧
      StrictMono β ∧ (∀ n, β n ∈ Ioo (-1 : ℝ) 1) ∧ betaDeltaMax β / betaDeltaMin β ≤ 1 ∧
      StrictMono α ∧ (∀ k, α k ∈ Ioo (-1 : ℝ) 1) ∧ u_id.eval (-1 / 2) ≠ u_id.eval (1 / 2) ∧
      (∀ (hβ : StrictMono β) (hβ_m : ∀ n, β n ∈ Ioo (-1 : ℝ) 1),
        let dec₀ := fun u ω t ↦ (noiselessDecoder ℱ₀ β hβ hβ_m
          (isStragglerProcess_canonical 6 1 1).card_ge (by decide)
          (by positivity : (0 : ℝ) < (((6 : ℕ) : ℝ) ^ 4)⁻¹) Real.sin u ω).eval t
        letccRiskScalar ℙ₀ x α Real.sin (dec₀ u_id) ≤
          thm1Const 1 * ((((1 : ℕ) + 1 : ℝ) / ((6 : ℕ) : ℝ)) ^ 3) *
            ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) Real.sin Real.contDiff_sin
              u_id).deriv2‖ ^ 2 +
            (2 * 1 ^ 2 / ((3 : ℕ) : ℝ)) * ∑ k : Fin 3, (u_id.eval (α k) - x k) ^ 2 ∧
        letccRiskScalar ℙ₀ x α Real.sin (dec₀ u_id) ≤
          encoderRegObjective α x 1 (encoderLamNoiseless 6 1 1 1 1) encoderPsi u_id ∧
        letccRiskScalar ℙ₀ x α Real.sin
            (fun ω t ↦ (noisyDecoder ℱ₀ ε₀ β hβ hβ_m (isStragglerProcess_canonical 6 1 1).card_ge
              (by decide) (by positivity : (0 : ℝ) < (((6 - 1 : ℕ) : ℝ) ^ 4)⁻¹)
              Real.sin u_id ω).eval t) ≤
          thm2BiasPrefactor 1 * thm2Poly4 1 1 *
              ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) Real.sin Real.contDiff_sin
                u_id).deriv2‖ ^ 2 * ((((6 - 1 : ℕ) : ℝ) ^ 4)⁻¹) ^ (3 / 4 : ℝ) +
            thm2VarPrefactor (((1 : ℕ) + 1 : ℝ) * 1) 1 *
              ((1 / 1000 : ℝ) ^ 2 / ((6 - 1 : ℕ) : ℝ)) *
              ((((6 - 1 : ℕ) : ℝ) ^ 4)⁻¹) ^ (-(1 / 2 : ℝ)) +
            (2 * 1 ^ 2 / ((3 : ℕ) : ℝ)) * ∑ k : Fin 3, (u_id.eval (α k) - x k) ^ 2 ∧
        (∃! u_quad : IntervalH2 (-1) 1 ℝ,
          IsMinOn (encoderLinearUpperBound α x 1 (encoderLamNoiseless 6 1 1 1 1) (prop1M α x))
            Set.univ u_quad) ∧
        (∀ u_quad : IntervalH2 (-1) 1 ℝ,
          IsMinOn (encoderLinearUpperBound α x 1 (encoderLamNoiseless 6 1 1 1 1) (prop1M α x))
            Set.univ u_quad →
          ‖u_quad‖ ^ 2 ≤ prop1M α x ∧
            letccRiskScalar ℙ₀ x α Real.sin (dec₀ u_quad) ≤
              encoderLinearUpperBound α x 1 (encoderLamNoiseless 6 1 1 1 1) (prop1M α x) u_quad) ∧
        letccRiskScalar ℙ₀ x α Real.sin (dec₀ u_lagr) ≤
          thm1Const 1 * (1 ^ 2 + 1 ^ 2) * encoderPsi (‖u_lagr‖ ^ 2) *
            ((((1 : ℕ) + 1 : ℝ) / ((6 : ℕ) : ℝ)) ^ 3) ∧
        ∃ (σ_star : ℝ) (hσ : 0 < σ_star) (hD2 : 0 < (1 ^ 2 + 1 ^ 2) * encoderPsi (‖u_lagr‖ ^ 2)),
          (((6 - 1 : ℕ) : ℝ) ^ 4)⁻¹ ≤
            thm2OptLam 1 (((1 : ℕ) + 1 : ℝ) * 1) 1 6 1 σ_star
              ((1 ^ 2 + 1 ^ 2) * encoderPsi (‖u_lagr‖ ^ 2)) ∧
          thm2OptLam 1 (((1 : ℕ) + 1 : ℝ) * 1) 1 6 1 σ_star
              ((1 ^ 2 + 1 ^ 2) * encoderPsi (‖u_lagr‖ ^ 2)) ≤ 1 ∧
          letccRiskScalar ℙ₀ x α Real.sin
              (fun ω t ↦ (noisyDecoder ℱ₀ (canonicalNoise 6 1 1 σ_star) β hβ hβ_m
                (isStragglerProcess_canonical 6 1 1).card_ge (by decide)
                (thm2OptLam_pos 1 (((1 : ℕ) + 1 : ℝ) * 1) (S := 1) (N := 6) (by decide)
                  zero_lt_one hσ hD2) Real.sin u_lagr ω).eval t) ≤
            thm4NoisyConst 1 (((1 : ℕ) + 1 : ℝ) * 1) 1 σ_star 1 1 u_lagr *
              ((1 : ℕ) + 1 : ℝ) ^ (8 / 5 : ℝ) * ((6 : ℕ) : ℝ) ^ (-(3 / 5 : ℝ))) := by
  dsimp only
  set ℙ₀ := canonicalProb 6 1 1; set ℱ₀ := canonicalStragglers 6 1 1
  set ε₀ := canonicalNoise 6 1 1 (1 / 1000)
  set β : Fin 6 → ℝ := fun n ↦ -5 / 7 + (2 / 7 : ℝ) * (n.1 : ℝ)
  set α : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]; set x : Fin 3 → ℝ := ![0, 1 / 2, 1]
  set u_id := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) Polynomial.X
  set u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) (Lagrange.interpolate Finset.univ α x)
  have hℱ : IsStragglerProcess 6 1 ℱ₀ := isStragglerProcess_canonical 6 1 1
  have hε : IsWorkerNoise ℙ₀ (1 / 1000) ε₀ := (isWorkerNoise_canonical 6 1 1 (by norm_num)).1
  have hind : StragglerNoiseIndep ℙ₀ ℱ₀ ε₀ := stragglerNoiseIndep_canonical 6 1 1 (1 / 1000)
  have hβ : StrictMono β := fun i j hij ↦ by
    have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij; dsimp [β]; linarith
  have hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1 := fun n ↦ by fin_cases n <;> simp [β] <;> norm_num
  have hdmax : betaDeltaMax β ≤ 2 / 7 := by
    rw [betaDeltaMax_def, Finset.sup'_le_iff]
    intro i _; fin_cases i <;> simp [betaExtKnot_def, β] <;> norm_num
  have hdmin : 2 / 7 ≤ betaDeltaMin β := by
    rw [betaDeltaMin_def]; simp only [show (2 : ℕ) ≤ 6 by decide, ↓reduceDIte, Finset.le_inf'_iff]
    intro i _; fin_cases i <;> simp [β] <;> norm_num
  have hB : betaDeltaMax β / betaDeltaMin β ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hα_mono : StrictMono α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢ <;> norm_num
  have hα_mem : ∀ k, α k ∈ Ioo (-1 : ℝ) 1 := fun k ↦ by fin_cases k <;> simp [α] <;> norm_num
  have hα_icc : ∀ k, α k ∈ Icc (-1 : ℝ) 1 := fun k ↦ Ioo_subset_Icc_self (hα_mem k)
  have huid_ne : u_id.eval (-1 / 2) ≠ u_id.eval (1 / 2) := by
    rw [polyToIntervalH2_eval (by norm_num) Polynomial.X (by norm_num : (-1 / 2 : ℝ) ∈ Icc (-1) 1),
      polyToIntervalH2_eval (by norm_num) Polynomial.X (by norm_num : (1 / 2 : ℝ) ∈ Icc (-1) 1),
      Polynomial.eval_X, Polynomial.eval_X]; norm_num
  have hsin_lip : ∀ s t : ℝ, |Real.sin s - Real.sin t| ≤ 1 * |s - t| := fun s t ↦ by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) (fun u _ ↦ Real.abs_cos_le_one u)
      convex_univ (Set.mem_univ t) (Set.mem_univ s)
  have hsin_d2 : ∀ s : ℝ, |deriv (deriv Real.sin) s| ≤ 1 := fun s ↦ by
    rw [Real.deriv_sin, Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one s
  refine ⟨hℱ, hε, hind, hβ, hβ_mem, hB, hα_mono, hα_mem, huid_ne, fun hβ' hβ_m' ↦ ?_⟩
  have hlam_e_pos : 0 < encoderLamNoiseless 6 1 1 1 1 :=
    encoderLamNoiseless_pos (by decide) 1 1 (by norm_num)
  have hp1 := prop1_encoder_optimal (by decide : 2 ≤ 3) hα_mono hα_mem x
  have hx_nz : ∃ k : Fin 3, x k ≠ 0 := ⟨2, by simp [x]⟩
  have hD2_lagr_pos : 0 < (1 ^ 2 + 1 ^ 2 : ℝ) * encoderPsi (‖u_lagr‖ ^ 2) :=
    mul_pos (by norm_num) (encoderPsi_pos_of_ne_zero
      (lagrange_polyToIntervalH2_ne_zero hα_mono.injective hα_mem hx_nz))
  have hlam6_le : (((6 : ℕ) : ℝ) ^ 4)⁻¹ ≤ (((6 : ℕ) : ℝ) ^ 4)⁻¹ := le_rfl
  refine ⟨thm1_conv_rate_noiseless ℙ₀ hℱ (by decide) β hβ' hβ_m' hB (by positivity) hlam6_le x α
      hα_icc Real.sin Real.contDiff_sin hsin_lip u_id,
    thm3_optimal_encoder_noiseless ℙ₀ hℱ (by decide) β hβ' hβ_m' hB (by positivity) hlam6_le x α
      hα_icc Real.sin Real.contDiff_sin hsin_lip hsin_d2 u_id,
    thm2_conv_rate_noisy_general_lam ℙ₀ hℱ (by decide) hε hind β hβ' hβ_m' hB
      zero_lt_one le_rfl (by norm_num) x α hα_icc Real.sin Real.contDiff_sin hsin_lip u_id,
    hp1.2.2.1 zero_lt_one hlam_e_pos,
    fun u_quad hu_q ↦ ⟨hp1.2.2.2 u_quad zero_lt_one hlam_e_pos hu_q,
      prop1_letccRisk_le_encoderLinearUpperBound ℙ₀ (by decide) hℱ (by decide) β hβ' hβ_m' hB
        (by positivity) hlam6_le x hα_mono hα_mem Real.sin Real.contDiff_sin hsin_lip hsin_d2
        (hp1.2.2.2 u_quad zero_lt_one hlam_e_pos hu_q)⟩,
    (thm4_conv_rate_noiseless ℙ₀ hℱ (by decide) β hβ' hβ_m' hB (by positivity) hlam6_le x
      hα_mono.injective hα_mem Real.sin Real.contDiff_sin hsin_lip hsin_d2).1, ?_⟩
  set D2_l := (1 ^ 2 + 1 ^ 2 : ℝ) * encoderPsi (‖u_lagr‖ ^ 2)
  have hV_pos : 0 < thm2VarPrefactor (((1 : ℕ) + 1 : ℝ) * 1) 1 := by
    rw [thm2VarPrefactor_def]; have := thm2QMax_pos (((1 : ℕ) + 1 : ℝ) * 1) zero_lt_one; positivity
  have hB_pos : 0 < thm2BiasPrefactor 1 * thm2Poly4 1 1 * D2_l := by
    rw [thm2BiasPrefactor_def]; have := thm2Const2_pos; have := thm2Poly4_pos 1 1
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 + 1 / 16); positivity
  set C_opt := (2 * (thm2VarPrefactor (((1 : ℕ) + 1 : ℝ) * 1) 1 / ((6 - 1 : ℕ) : ℝ))) /
    (3 * (thm2BiasPrefactor 1 * thm2Poly4 1 1 * D2_l))
  have hC_pos : 0 < C_opt := by dsimp [C_opt]; positivity
  set σ_s := Real.sqrt C_opt⁻¹
  have hσ_pos : 0 < σ_s := Real.sqrt_pos.mpr (inv_pos.mpr hC_pos)
  have hopt_eq : thm2OptLam 1 (((1 : ℕ) + 1 : ℝ) * 1) 1 6 1 σ_s D2_l = 1 := by
    rw [thm2OptLam_def,
      show (2 * (thm2VarPrefactor (((1 : ℕ) + 1 : ℝ) * 1) 1 * (σ_s ^ 2 / ((6 - 1 : ℕ) : ℝ)))) /
        (3 * (thm2BiasPrefactor 1 * thm2Poly4 1 1 * D2_l)) = C_opt * σ_s ^ 2 by
      dsimp [C_opt]; ring,
      show σ_s ^ 2 = C_opt⁻¹ from Real.sq_sqrt (inv_nonneg.mpr hC_pos.le),
      mul_inv_cancel₀ hC_pos.ne', Real.one_rpow]
  refine ⟨σ_s, hσ_pos, hD2_lagr_pos, by rw [hopt_eq]; norm_num, hopt_eq.le, ?_⟩
  exact ((thm4_conv_rate_noisy ℙ₀ hℱ (by decide) (by decide) hσ_pos
    (isWorkerNoise_canonical 6 1 1 hσ_pos.le).1 (stragglerNoiseIndep_canonical 6 1 1 σ_s)
    β hβ' hβ_m' hB zero_lt_one hx_nz hα_mono.injective hα_mem Real.sin Real.contDiff_sin
    (by norm_num) hsin_lip hsin_d2).1 (by rw [hopt_eq]; norm_num) hopt_eq.le).1

/-- **Arbitrary-`S`, fixed-`B_surv` non-vacuity witness** for
`thm4_conv_rate_noisy_of_survMeshRatio`: for **every** `S ≥ 1`, on `N = 2 * S + 1` equispaced
workers (`B = 1`) and the non-consecutive even straggler subset `ℱ ω = {n | Even n}`, the
realization-scoped surviving mesh ratio satisfies `subBetaDeltaMax β (ℱ ω) /
subBetaDeltaMin β (ℱ ω) ≤ 2` (`B_surv = 2` independent of `S`), yielding an `(N, S)`-independent
prefactor in `O(S^{8/5} N^{-3/5})`. -/
theorem survMeshRatio_nonvacuous_arbitrary_S (S : ℕ) (hS : 1 ≤ S) :
    let N := 2 * S + 1
    let ℙ₀ := canonicalProb N S 1
    let ℱ_even : CanonicalSample N S 1 → Finset (Fin N) :=
      fun _ ↦ Finset.univ.filter (fun n : Fin N ↦ n.1 % 2 = 0)
    let δ : ℝ := 2 / (N + 1 : ℝ)
    let β : Fin N → ℝ := fun n ↦ -1 + (n.1 + 1 : ℝ) * δ
    let α : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]; let x : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
      (Lagrange.interpolate Finset.univ α x)
    IsStragglerProcess N S ℱ_even ∧ 2 ≤ N - S ∧ 2 * S ≤ N ∧
      StrictMono β ∧ (∀ n, β n ∈ Ioo (-1 : ℝ) 1) ∧ betaDeltaMax β / betaDeltaMin β ≤ 1 ∧
      (∀ ω, subBetaDeltaMax β (ℱ_even ω) / subBetaDeltaMin β (ℱ_even ω) ≤ 2) ∧
      ∃ (σ_star : ℝ) (hσ : 0 < σ_star) (hD2 : 0 < (1 ^ 2 + 1 ^ 2) * encoderPsi (‖u_lagr‖ ^ 2)),
        let ε₀ := canonicalNoise N S 1 σ_star
        IsWorkerNoise ℙ₀ σ_star ε₀ ∧ StragglerNoiseIndep ℙ₀ ℱ_even ε₀ ∧
        (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤
          thm2OptLam 1 2 S N 1 σ_star ((1 ^ 2 + 1 ^ 2) * encoderPsi (‖u_lagr‖ ^ 2)) ∧
        thm2OptLam 1 2 S N 1 σ_star ((1 ^ 2 + 1 ^ 2) * encoderPsi (‖u_lagr‖ ^ 2)) ≤ 1 ∧
        ∀ (hβ : StrictMono β) (hβ_m : ∀ n, β n ∈ Ioo (-1 : ℝ) 1),
          letccRiskScalar ℙ₀ x α Real.sin
              (fun ω t ↦ (noisyDecoder ℱ_even ε₀ β hβ hβ_m
                (fun ω ↦ show N - S ≤ (ℱ_even ω).card by
                  have hc : (ℱ_even ω).card = S + 1 := by
                    let e : Fin (S + 1) → Fin N := fun k ↦ ⟨2 * k.1, by omega⟩
                    have he_inj : Function.Injective e := fun i j hij ↦
                      Fin.ext (by have := congrArg Fin.val hij; dsimp [e] at this; omega)
                    have him : Finset.univ.image e = ℱ_even ω := by
                      ext n; simp only [Finset.mem_image, Finset.mem_univ, true_and, ℱ_even,
                        Finset.mem_filter, Fin.ext_iff, e]
                      exact ⟨fun ⟨k, hk⟩ ↦ by omega,
                        fun hn ↦ ⟨⟨n.1 / 2, by omega⟩, by dsimp only; omega⟩⟩
                    rw [← him, Finset.card_image_of_injective _ he_inj, Finset.card_fin]
                  rw [hc]; omega)
                (by omega : 2 ≤ N - S)
                (thm2OptLam_pos 1 2 (by omega : S < N) zero_lt_one hσ hD2)
                Real.sin u_lagr ω).eval t) ≤
            (2 : ℝ) ^ (8 / 5 : ℝ) * thm4NoisyConst 1 2 1 σ_star 1 1 u_lagr *
              (S : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) := by
  dsimp only
  set N := 2 * S + 1; set ℙ₀ := canonicalProb N S 1
  set A_even : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ n.1 % 2 = 0)
  let ℱ_even : CanonicalSample N S 1 → Finset (Fin N) := fun _ ↦ A_even
  set δ : ℝ := 2 / (N + 1 : ℝ)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  set β : Fin N → ℝ := fun n ↦ -1 + (n.1 + 1 : ℝ) * δ
  set α : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]; set x : Fin 3 → ℝ := ![0, 1 / 2, 1]
  set u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) (Lagrange.interpolate Finset.univ α x)
  have hA_card : A_even.card = S + 1 := by
    let e : Fin (S + 1) → Fin N := fun k ↦ ⟨2 * k.1, by omega⟩
    have he_inj : Function.Injective e := fun i j hij ↦
      Fin.ext (by have := congrArg Fin.val hij; dsimp [e] at this; omega)
    have him : Finset.univ.image e = A_even := by
      ext n; simp only [Finset.mem_image, Finset.mem_univ, true_and, A_even, Finset.mem_filter,
        Fin.ext_iff, e]
      exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun hn ↦ ⟨⟨n.1 / 2, by omega⟩, by dsimp only; omega⟩⟩
    rw [← him, Finset.card_image_of_injective _ he_inj, Finset.card_fin]
  have hℱ : IsStragglerProcess N S ℱ_even := ⟨fun A ↦ by
    by_cases h : A_even = A <;> simp [ℱ_even, h], fun _ ↦ by dsimp [ℱ_even]; omega⟩
  have hNS : 2 ≤ N - S := by omega
  have h2S : 2 * S ≤ N := by omega
  have hβ : StrictMono β := fun i j hij ↦ by
    have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij; dsimp [β]; nlinarith
  have hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1 := fun n ↦ by
    have h1 : (1 : ℝ) ≤ (n.1 + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n.1 + 1)
    have h2 : (n.1 + 1 : ℝ) < (N + 1 : ℝ) := by exact_mod_cast (by omega : n.1 + 1 < N + 1)
    have htop : (n.1 + 1 : ℝ) * δ < 2 :=
      (mul_lt_mul_of_pos_right h2 hδ_pos).trans_eq (by dsimp [δ]; field_simp)
    dsimp [β]; exact ⟨by nlinarith, by linarith⟩
  have hN2 : 2 ≤ N := by omega
  have hext_gap : ∀ i : Fin (N + 1),
      betaExtKnot β ⟨i.1 + 1, by omega⟩ - betaExtKnot β ⟨i.1, by omega⟩ = δ := fun i ↦ by
    rw [betaExtKnot_def, betaExtKnot_def]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, zero_add, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Nat.sub_self,
        show (0 : ℕ) < N by omega, ↓reduceDIte]
      dsimp [β]; simp
    · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hi1N : i.1 - 1 < N := by omega
      have his0 : i.1 + 1 ≠ 0 := by omega
      by_cases hiN : i.1 < N
      · simp only [hi0, ↓reduceIte, hi1N, ↓reduceDIte, his0, Nat.add_sub_cancel, hiN]
        dsimp [β]; rw [Nat.cast_sub (by omega : 1 ≤ i.1), Nat.cast_one]; ring
      · have hi_eq : i.1 = N := by omega
        simp only [hi0, ↓reduceIte, hi1N, ↓reduceDIte, his0, Nat.add_sub_cancel, hiN]
        dsimp [β]; rw [hi_eq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
        dsimp [δ]; field_simp [hN1]; ring
  have hdmax : betaDeltaMax β = δ := by
    rw [betaDeltaMax_def]
    exact le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hext_gap i).le)
      ((hext_gap 0).symm ▸ Finset.le_sup'
        (fun r : Fin (N + 1) ↦ betaExtKnot β r.succ - betaExtKnot β r.castSucc)
        (Finset.mem_univ (0 : Fin (N + 1))))
  have hdmin : betaDeltaMin β = δ := by
    rw [betaDeltaMin_def]; simp only [hN2, ↓reduceDIte]
    let _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)).trans_eq ?_)
      ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_)
    · dsimp [β]; simp; ring
    · dsimp [β]; push_cast; ring_nf; linarith
  have hB : betaDeltaMax β / betaDeltaMin β ≤ 1 := by rw [hdmax, hdmin, div_self hδ_pos.ne']
  have hB_surv : ∀ ω, subBetaDeltaMax β (ℱ_even ω) / subBetaDeltaMin β (ℱ_even ω) ≤ 2 := fun ω ↦ by
    dsimp [ℱ_even]
    have hA2 : 2 ≤ A_even.card := by rw [hA_card]; omega
    have hmin_le : δ ≤ subBetaDeltaMin β A_even :=
      hdmin ▸ betaDeltaMin_le_subBetaDeltaMin hβ hA2
    let emb := A_even.orderEmbOfFin rfl
    have hemb_even : ∀ j : Fin A_even.card, (emb j).1 % 2 = 0 := fun j ↦
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem A_even rfl j)).2
    have hemb_step : ∀ a b : Fin A_even.card, a ≤ b →
        2 * (b.1 - a.1) + (emb a).1 ≤ (emb b).1 := fun a b hab ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
      induction d generalizing a with
      | zero => have : a = b := Fin.ext (by omega); subst this; simp
      | succ d ih =>
        have ha1 : a.1 + 1 < A_even.card := by have := b.2; omega
        have hlt : (emb a).1 < (emb ⟨a.1 + 1, ha1⟩).1 :=
          emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have he1 := hemb_even a; have he2 := hemb_even ⟨a.1 + 1, ha1⟩
        have hrec := ih (a := ⟨a.1 + 1, ha1⟩) (Fin.mk_le_mk.mpr (by simp; omega)) (by simp; omega)
        dsimp only at hrec; omega
    have hemb_val : ∀ j : Fin A_even.card, (emb j).1 = 2 * j.1 := fun j ↦ by
      have hlo := hemb_step ⟨0, by rw [hA_card]; omega⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hhi := hemb_step j ⟨S, by rw [hA_card]; omega⟩
        (Fin.mk_le_mk.mpr (by have := j.2; omega))
      have htop : (emb ⟨S, by rw [hA_card]; omega⟩).1 ≤ 2 * S := by
        have h1 := (emb ⟨S, by rw [hA_card]; omega⟩).2
        have h2 := hemb_even ⟨S, by rw [hA_card]; omega⟩; omega
      dsimp only at hlo hhi; omega
    have hsub_val : ∀ j : Fin A_even.card, subKnots β A_even j = -1 + (2 * (j.1 : ℝ) + 1) * δ :=
      fun j ↦ by
        rw [subKnots_apply]; change β (emb j) = _; dsimp only [β]; rw [hemb_val j]
        push_cast; ring
    have hmax_le : subBetaDeltaMax β A_even ≤ 2 * δ := by
      rw [subBetaDeltaMax_def, betaDeltaMax_def, Finset.sup'_le_iff]
      intro i _
      change betaExtKnot (subKnots β A_even) ⟨i.1 + 1, by omega⟩ -
        betaExtKnot (subKnots β A_even) ⟨i.1, by omega⟩ ≤ 2 * δ
      rw [betaExtKnot_def, betaExtKnot_def]
      by_cases hi0 : i.1 = 0
      · have h0A : 0 < A_even.card := by rw [hA_card]; omega
        simp only [hi0, zero_add, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Nat.sub_self, h0A,
          ↓reduceDIte]
        rw [hsub_val ⟨0, h0A⟩]; dsimp only; push_cast; linarith
      · have hiA1 : i.1 - 1 < A_even.card := by have := i.2; omega
        have his0 : i.1 + 1 ≠ 0 := by omega
        by_cases hiA : i.1 < A_even.card
        · simp only [hi0, ↓reduceIte, hiA1, ↓reduceDIte, his0, Nat.add_sub_cancel, hiA]
          rw [hsub_val ⟨i.1, hiA⟩, hsub_val ⟨i.1 - 1, hiA1⟩]
          dsimp only
          rw [show ((i.1 : ℝ)) = ((i.1 - 1 : ℕ) : ℝ) + 1 by
            rw [Nat.cast_sub (by omega : 1 ≤ i.1), Nat.cast_one]; ring]
          ring_nf; linarith
        · simp only [hi0, ↓reduceIte, hiA1, ↓reduceDIte, his0, Nat.add_sub_cancel, hiA]
          rw [hsub_val ⟨i.1 - 1, hiA1⟩]; dsimp only
          have hlast_eq : ((i.1 - 1 : ℕ) : ℝ) = (S : ℝ) := by
            have := i.2; exact_mod_cast (by omega : i.1 - 1 = S)
          rw [hlast_eq]
          have htop : (2 * (S : ℝ) + 1 + 1) * δ = 2 := by
            have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
            dsimp [δ, N]; push_cast; field_simp [hN1]
          linarith
    have hmax_nn : 0 ≤ subBetaDeltaMax β A_even := by
      rw [subBetaDeltaMax_def]
      exact (betaDeltaMax_pos (strictMono_subKnots hβ A_even) (subKnots_mem_Ioo hβ_mem A_even)).le
    calc subBetaDeltaMax β A_even / subBetaDeltaMin β A_even
        ≤ subBetaDeltaMax β A_even / δ := div_le_div_of_nonneg_left hmax_nn hδ_pos hmin_le
      _ ≤ (2 * δ) / δ := div_le_div_of_nonneg_right hmax_le hδ_pos.le
      _ = 2 := mul_div_cancel_right₀ 2 hδ_pos.ne'
  have hα_mono : StrictMono α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢ <;> norm_num
  have hα_mem : ∀ k, α k ∈ Ioo (-1 : ℝ) 1 := fun k ↦ by fin_cases k <;> simp [α] <;> norm_num
  have hsin_lip : ∀ s t : ℝ, |Real.sin s - Real.sin t| ≤ 1 * |s - t| := fun s t ↦ by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) (fun u _ ↦ Real.abs_cos_le_one u)
      convex_univ (Set.mem_univ t) (Set.mem_univ s)
  have hsin_d2 : ∀ s : ℝ, |deriv (deriv Real.sin) s| ≤ 1 := fun s ↦ by
    rw [Real.deriv_sin, Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one s
  have hx_nz : ∃ k : Fin 3, x k ≠ 0 := ⟨2, by simp [x]⟩
  have hD2_pos : 0 < (1 ^ 2 + 1 ^ 2 : ℝ) * encoderPsi (‖u_lagr‖ ^ 2) :=
    mul_pos (by norm_num) (encoderPsi_pos_of_ne_zero
      (lagrange_polyToIntervalH2_ne_zero hα_mono.injective hα_mem hx_nz))
  set D2_l := (1 ^ 2 + 1 ^ 2 : ℝ) * encoderPsi (‖u_lagr‖ ^ 2)
  have hV_pos : 0 < thm2VarPrefactor 2 1 := by
    rw [thm2VarPrefactor_def]; have := thm2QMax_pos 2 zero_lt_one; positivity
  have hB_pos : 0 < thm2BiasPrefactor 1 * thm2Poly4 1 S * D2_l := by
    rw [thm2BiasPrefactor_def]; have := thm2Const2_pos; have := thm2Poly4_pos 1 S
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 + 1 / 16); positivity
  set C_opt := (2 * (thm2VarPrefactor 2 1 / ((N - S : ℕ) : ℝ))) /
    (3 * (thm2BiasPrefactor 1 * thm2Poly4 1 S * D2_l))
  have hNS_pos : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
  have hC_pos : 0 < C_opt := by dsimp [C_opt]; positivity
  set σ_s := Real.sqrt C_opt⁻¹
  have hσ_pos : 0 < σ_s := Real.sqrt_pos.mpr (inv_pos.mpr hC_pos)
  have hopt_eq : thm2OptLam 1 2 S N 1 σ_s D2_l = 1 := by
    rw [thm2OptLam_def,
      show (2 * (thm2VarPrefactor 2 1 * (σ_s ^ 2 / ((N - S : ℕ) : ℝ)))) /
        (3 * (thm2BiasPrefactor 1 * thm2Poly4 1 S * D2_l)) = C_opt * σ_s ^ 2 by
      dsimp [C_opt]; ring,
      show σ_s ^ 2 = C_opt⁻¹ from Real.sq_sqrt (inv_nonneg.mpr hC_pos.le),
      mul_inv_cancel₀ hC_pos.ne', Real.one_rpow]
  have hlo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ thm2OptLam 1 2 S N 1 σ_s D2_l := by
    rw [hopt_eq]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N - S)))
  have hind : StragglerNoiseIndep ℙ₀ ℱ_even (canonicalNoise N S 1 σ_s) := by
    rw [stragglerNoiseIndep_iff]
    refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t _ _ ↦ ?_
    change ℙ₀ ((fun _ ↦ fun n : Fin N ↦ decide (n ∈ A_even)) ⁻¹' s ∩ _) =
      ℙ₀ ((fun _ ↦ fun n : Fin N ↦ decide (n ∈ A_even)) ⁻¹' s) * ℙ₀ _
    by_cases h0 : (fun n : Fin N ↦ decide (n ∈ A_even)) ∈ s <;> simp [h0]
  refine ⟨hℱ, hNS, h2S, hβ, hβ_mem, hB, hB_surv, σ_s, hσ_pos, hD2_pos,
    (isWorkerNoise_canonical N S 1 hσ_pos.le).1, hind, hlo, hopt_eq.le, fun hβ' hβ_m' ↦ ?_⟩
  have h4 := thm4_conv_rate_noisy_of_survMeshRatio ℙ₀ hℱ hNS h2S hσ_pos
    (isWorkerNoise_canonical N S 1 hσ_pos.le).1 hind β hβ' hβ_m' hB hB_surv zero_lt_one hx_nz
    hα_mono.injective hα_mem Real.sin Real.contDiff_sin (by norm_num) hsin_lip hsin_d2
  exact (h4.1 hlo hopt_eq.le).trans (h4.2.1 hS)

end Papers.arxiv_2406_00300
