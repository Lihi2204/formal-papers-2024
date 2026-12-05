module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "Fast
   energy decay for damped wave equations with a potential and rotational inertia terms",
   arXiv:2412.03091, https://arxiv.org/abs/2412.03091, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129939. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03091.HigherMultipliers

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 2 Slow Energy Decay Estimates

Section 2 a priori bounds and slow `O((1 + t)⁻¹)` total energy decay for `arXiv:2412.03091`:
1. Repaired Lemma 2.1 (`repaired_lemma21`, preserving the `1/2` factor on `‖u(t)‖²`).
2. Weighted energy decomposition `(2.1)` (`estimate_2_1_weighted_energy`).
3. Young estimate `(2.5)`–`(2.6)`, `L²` Laplacian bound `Lemma 3.3` (`lemma33_laplacian_bound`),
   `(2.8)` / Remark 2.2 (`remark22_grad_dt_integral_le`), `(2.7)`, and `(2.9)`
   (`estimate_2_9_grad_integral_le`).
4. Repaired `(2.11)` (`repaired_estimate_2_11`), `Proposition 2.1` (`proposition21`), and
   `Remark 2.1` (`remark21_const_potential`).

## Main declarations

* `repaired_lemma21_full`, `repaired_lemma21`, `lemma21_u_integral_le`,
  `lemma21_norm_sq_add_grad_sq_le`.
* `estimate_2_1_weighted_energy`, `estimate_2_5_young`, `estimate_2_6_laplacian_dt`,
  `lemma33_laplacian_bound`, `estimate_2_8_K0`, `remark22_grad_dt_integral_le`,
  `estimate_2_7_grad_u`, `estimate_2_9_grad_integral_le`, `repaired_estimate_2_11`,
  `slowDecayConst`, `proposition21`, `remark21_const_potential`.

## Source correspondence

* Section 2 (`main.tex:187–325`): Lemma 2.1, Proposition 2.1, `(2.5)`–`(2.11)`, Remarks 2.1–2.2.
* Section 3 (`main.tex:496–520`): Lemma 3.3 (`‖Δu(t)‖²` bound derived from `(2.6)`).

## Formalization Notes

* `repaired_lemma21` restores the `1/2` factor on `‖u(t)‖²` (`main.tex:191, 217`).
* `repaired_estimate_2_11` uses the repaired constant `C1SqRep` (`main.tex:314`).
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti
open scoped InnerProductSpace Real

/-! ### 1. Elementary `L²` and Young Helpers -/

private lemma integral_sq_lp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, (f x) ^ 2 = ‖f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs])

private lemma integrable_sq_lp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ (f x) ^ 2) volume := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private lemma integral_V_sq_le {V : ℝ → ℝ} (hV : IsBC V)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, V x * (f x) ^ 2 ≤ realSupNorm V * ‖f‖ ^ 2 := by
  have hf_sq := integrable_sq_lp f
  have hVf_int : Integrable (fun x : ℝ ↦ V x * (f x) ^ 2) volume :=
    (hf_sq.const_mul (realSupNorm V)).mono'
      (hV.continuous.aestronglyMeasurable.mul hf_sq.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f x))]
        exact mul_le_mul_of_nonneg_right (hV.abs_le_realSupNorm x) (sq_nonneg _))
  rw [← integral_sq_lp f, ← integral_const_mul]
  exact integral_mono_ae hVf_int (hf_sq.const_mul (realSupNorm V)) (.of_forall fun x ↦
    mul_le_mul_of_nonneg_right ((le_abs_self (V x)).trans (hV.abs_le_realSupNorm x))
      (sq_nonneg _))

private lemma integrable_V_sq {V : ℝ → ℝ} (hV : IsBC V) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ V x * (f x) ^ 2) volume := by
  have hf_sq := integrable_sq_lp f
  refine (hf_sq.const_mul (realSupNorm V)).mono'
    (hV.continuous.aestronglyMeasurable.mul hf_sq.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f x))]
  exact mul_le_mul_of_nonneg_right (hV.abs_le_realSupNorm x) (sq_nonneg _)

private lemma abs_mul_le_eps_sq {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |a * b| ≤ ε * b ^ 2 + cEps ε * a ^ 2 := by
  rw [cEps_def]
  have h4 : 0 < 4 * ε := by positivity
  have hsq : 0 ≤ (2 * ε * |b| - |a|) ^ 2 := sq_nonneg _
  have hmul : 4 * ε * |a * b| ≤ 4 * ε * (ε * b ^ 2) + a ^ 2 := by
    rw [abs_mul, ← sq_abs b, ← sq_abs a]
    nlinarith [show (2 * ε * |b| - |a|) ^ 2 =
      4 * ε * (ε * |b| ^ 2) - 4 * ε * (|a| * |b|) + |a| ^ 2 by ring]
  have hdiv : 4 * ε * |a * b| ≤ 4 * ε * (ε * b ^ 2 + (4 * ε)⁻¹ * a ^ 2) := by
    calc 4 * ε * |a * b| ≤ 4 * ε * (ε * b ^ 2) + a ^ 2 := hmul
      _ = 4 * ε * (ε * b ^ 2 + (4 * ε)⁻¹ * a ^ 2) := by field_simp [h4.ne']
  exact le_of_mul_le_mul_left hdiv h4

private lemma integrable_triple_BC {W : ℝ → ℝ} (hW : IsBC W)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ f x * g x * W x) volume := by
  have h := (Lp.memLp (mulLp0L W hW f)).integrable_mul (Lp.memLp g)
  refine h.congr ((mulLp0L_ae W hW f).mono fun x hx ↦ ?_)
  dsimp only; rw [Pi.mul_apply, hx]; ring

private lemma abs_integral_triple_le {W : ℝ → ℝ} (hW : IsBC W) {ε : ℝ} (hε : 0 < ε)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    |∫ x : ℝ, f x * g x * W x| ≤
      ε * realSupNorm W * ‖g‖ ^ 2 + cEps ε * realSupNorm W * ‖f‖ ^ 2 := by
  have hint := integrable_triple_BC hW f g
  have hbound : Integrable (fun x : ℝ ↦ realSupNorm W * (ε * (g x) ^ 2 + cEps ε * (f x) ^ 2))
      volume :=
    (((integrable_sq_lp g).const_mul ε).add ((integrable_sq_lp f).const_mul (cEps ε))).const_mul
      (realSupNorm W)
  have hmono : ∫ x : ℝ, |f x * g x * W x| ≤
      ∫ x : ℝ, realSupNorm W * (ε * (g x) ^ 2 + cEps ε * (f x) ^ 2) := by
    refine integral_mono_ae hint.abs hbound (.of_forall fun x ↦ ?_)
    have h1 : |f x * g x * W x| = |W x| * |f x * g x| := by rw [abs_mul, mul_comm |f x * g x|]
    have h2 : |W x| * |f x * g x| ≤ realSupNorm W * (ε * (g x) ^ 2 + cEps ε * (f x) ^ 2) :=
      mul_le_mul (hW.abs_le_realSupNorm x) (abs_mul_le_eps_sq hε (f x) (g x))
        (abs_nonneg _) (realSupNorm_nonneg W)
    exact h1.trans_le h2
  have heval : ∫ x : ℝ, realSupNorm W * (ε * (g x) ^ 2 + cEps ε * (f x) ^ 2) =
      ε * realSupNorm W * ‖g‖ ^ 2 + cEps ε * realSupNorm W * ‖f‖ ^ 2 := by
    rw [integral_const_mul,
      integral_add ((integrable_sq_lp g).const_mul ε) ((integrable_sq_lp f).const_mul (cEps ε)),
      integral_const_mul, integral_const_mul, integral_sq_lp g, integral_sq_lp f]
    ring
  exact (abs_integral_le_integral_abs).trans (hmono.trans_eq heval)

private lemma inner_le_half_sum_sq' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) : inner ℝ a b ≤ (1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  have h1 := real_inner_le_norm a b; nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-! ### 2. Repaired Lemma 2.1 -/

/-- Repaired Lemma 2.1 (full bound on `u`, `∇u`, `∇w`, and `∫₀ᵗ ‖u‖²`), preserving the `1/2`
factor on `‖u(t)‖²` from the energy identity of `w(t) = ∫₀ᵗ u(s) ds`. -/
theorem repaired_lemma21_full (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * (‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
        ‖wkpIterDeriv1D 1 2 (by omega) (waveAntideriv V hV u₀ u₁ t)‖ ^ 2) +
      ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 ≤
      J0Sq V (by omega) u₀ u₁ := by
  have hid := waveAntideriv_energy_identity V hV u₀ u₁ ht
  let wt := wkpValue1D 2 (waveAntideriv V hV u₀ u₁ t)
  let F : ℝ → ℝ := fun x ↦ (wkpValue1D 2 u₀ x + wkpValue1D 2 u₁ x -
    wkpIterDeriv1D 2 2 le_rfl u₁ x) / Real.sqrt (V x)
  let G : ℝ → ℝ := fun x ↦ Real.sqrt (V x) * wt x
  have hF_mem : MemLp F 2 volume := hw.memLp
  have hG_meas : AEStronglyMeasurable G volume :=
    hV.continuous.sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable wt)
  have hG_mem : MemLp G 2 volume := by
    rw [memLp_two_iff_integrable_sq hG_meas]
    refine (integrable_V_sq hV wt).congr (.of_forall fun x ↦ ?_)
    dsimp only [G]
    rw [mul_pow, Real.sq_sqrt (hw.pos x).le]
  have hFG_int : Integrable (fun x : ℝ ↦ F x * G x) volume := hF_mem.integrable_mul hG_mem
  have hF_sq : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (F x) ^ 2) volume :=
    ((memLp_two_iff_integrable_sq hF_mem.aestronglyMeasurable).mp hF_mem).const_mul _
  have hG_sq : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (G x) ^ 2) volume :=
    ((memLp_two_iff_integrable_sq hG_mem.aestronglyMeasurable).mp hG_mem).const_mul _
  have hcross : ∫ x : ℝ, (wkpValue1D 2 u₀ x + wkpValue1D 2 u₁ x -
        wkpIterDeriv1D 2 2 le_rfl u₁ x) * wt x ≤
      (1 / 2 : ℝ) * weightedL2NormSq V (by omega) u₀ u₁ +
        (1 / 2 : ℝ) * ∫ x : ℝ, V x * (wt x) ^ 2 := by
    have heq1 : ∫ x : ℝ, (wkpValue1D 2 u₀ x + wkpValue1D 2 u₁ x -
          wkpIterDeriv1D 2 2 le_rfl u₁ x) * wt x = ∫ x : ℝ, F x * G x := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hsq : Real.sqrt (V x) ≠ 0 := (Real.sqrt_pos.mpr (hw.pos x)).ne'
      dsimp only [F, G]; field_simp [hsq]
    have heq2 : ∫ x : ℝ, ((1 / 2 : ℝ) * (F x) ^ 2 + (1 / 2 : ℝ) * (G x) ^ 2) =
        (1 / 2 : ℝ) * weightedL2NormSq V (by omega) u₀ u₁ +
          (1 / 2 : ℝ) * ∫ x : ℝ, V x * (wt x) ^ 2 := by
      rw [integral_add hF_sq hG_sq, integral_const_mul, integral_const_mul,
        weightedL2NormSq_def]
      congr 2
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [G]; rw [mul_pow, Real.sq_sqrt (hw.pos x).le])
    rw [heq1, ← heq2]
    exact integral_mono_ae hFG_int (hF_sq.add hG_sq)
      (.of_forall fun x ↦ by nlinarith [sq_nonneg (F x - G x)])
  rw [J0Sq_def]
  change _ ≤ _
  linarith [hid, hcross]

/-- Repaired Lemma 2.1: `(1/2) ‖u(t)‖² + ∫₀ᵗ ‖u(s)‖² ds ≤ J₀²`. -/
theorem repaired_lemma21 (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 ≤
      J0Sq V (by omega) u₀ u₁ := by
  have hfull := repaired_lemma21_full V hV u₀ u₁ hw ht
  have h1 : 0 ≤ ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ ‖wkpIterDeriv1D 1 2 (by omega) (waveAntideriv V hV u₀ u₁ t)‖ ^ 2 :=
    sq_nonneg _
  linarith

/-- Time-integrated `L²` bound from Lemma 2.1: `∫₀ᵗ ‖u(s)‖² ds ≤ J₀²`. -/
theorem lemma21_u_integral_le (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 ≤
      J0Sq V (by omega) u₀ u₁ := by
  have h := repaired_lemma21 V hV u₀ u₁ hw ht
  linarith [sq_nonneg ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖]

/-- Pointwise `H¹` bound from Lemma 2.1: `‖u(t)‖² + ‖∇u(t)‖² ≤ 2 J₀²`. -/
theorem lemma21_norm_sq_add_grad_sq_le (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
      ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 ≤
      2 * J0Sq V (by omega) u₀ u₁ := by
  have hfull := repaired_lemma21_full V hV u₀ u₁ hw ht
  have hw_nn : 0 ≤ ‖wkpIterDeriv1D 1 2 (by omega) (waveAntideriv V hV u₀ u₁ t)‖ ^ 2 :=
    sq_nonneg _
  have hi_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  linarith

/-! ### 3. Section 2 Estimates `(2.1)`, `(2.5)`–`(2.11)`, Remark 2.2, and Proposition 2.1 -/

/-- Weighted energy decomposition `(2.1)`:
`(1 + t) E_u(t) ≤ E_u(0) + ∫₀ᵗ ‖u_s‖² + ∫₀ᵗ ‖∇u_s‖² + ∫₀ᵗ ‖∇u‖² + ‖V‖_∞ ∫₀ᵗ ‖u‖²`. -/
theorem estimate_2_1_weighted_energy (V : ℝ → ℝ) (hV : IsBC V)
    (hVnn : ∀ x : ℝ, 0 ≤ V x) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)
        (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t) ≤
      totalEnergy V (by omega) u₀ u₁ +
        (∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t,
          ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t,
          ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        realSupNorm V * ∫ s in (0 : ℝ)..t,
          ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 := by
  let P := mulWkp0L V hV
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  have hid := totalEnergy_weighted_identity V hV u₀ u₁ ht
  have hwt_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpValue1D 2 (u_t s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (by linarith [hs.1]) (sq_nonneg _)
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have c0 : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpValue1D 2).continuous.comp_continuousOn hut_c).norm.pow 2
  have c1 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have c2 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c).norm.pow 2
  have c3 : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpValue1D 2).continuous.comp_continuousOn hu_c).norm.pow 2
  have cV : ContinuousOn (fun s ↦ ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) (Set.Icc 0 t) :=
    (continuousOn_V_sq_comp V hV (continuousOn_waveSol 0 P u₀ u₁) (wkpValue1D 2)).mono
      Set.Icc_subset_Ici_self
  have cE : ContinuousOn (fun s ↦ totalEnergy V (by omega) (u s) (u_t s)) (Set.Icc 0 t) := by
    simp_rw [totalEnergy_def]
    exact continuousOn_const.mul (((c0.add c1).add c2).add cV)
  have i0 : IntervalIntegrable (fun s ↦ ‖wkpValue1D 2 (u_t s)‖ ^ 2) volume 0 t :=
    c0.intervalIntegrable_of_Icc ht
  have i1 : IntervalIntegrable
      (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) volume 0 t :=
    c1.intervalIntegrable_of_Icc ht
  have i2 : IntervalIntegrable
      (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) volume 0 t :=
    c2.intervalIntegrable_of_Icc ht
  have i3 : IntervalIntegrable (fun s ↦ realSupNorm V * ‖wkpValue1D 2 (u s)‖ ^ 2) volume 0 t :=
    ((continuousOn_const (c := realSupNorm V)).mul c3).intervalIntegrable_of_Icc ht
  have hRHS_eq : ∫ s in (0 : ℝ)..t, (‖wkpValue1D 2 (u_t s)‖ ^ 2 +
      ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
      ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 +
      realSupNorm V * ‖wkpValue1D 2 (u s)‖ ^ 2) =
      (∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (u_t s)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) +
        realSupNorm V * ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (u s)‖ ^ 2 := by
    rw [intervalIntegral.integral_add ((i0.add i1).add i2) i3,
      intervalIntegral.integral_add (i0.add i1) i2,
      intervalIntegral.integral_add i0 i1, intervalIntegral.integral_const_mul]
  have hE_le : ∫ s in (0 : ℝ)..t, totalEnergy V (by omega) (u s) (u_t s) ≤
      ∫ s in (0 : ℝ)..t, (‖wkpValue1D 2 (u_t s)‖ ^ 2 +
        ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
        ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 +
        realSupNorm V * ‖wkpValue1D 2 (u s)‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on ht (cE.intervalIntegrable_of_Icc ht)
      (((i0.add i1).add i2).add i3) fun s _ ↦ ?_
    rw [totalEnergy_def]
    have hVle := integral_V_sq_le hV (wkpValue1D 2 (u s))
    have h0 : 0 ≤ ‖wkpValue1D 2 (u_t s)‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2 :=
      integral_nonneg fun x ↦ mul_nonneg (hVnn x) (sq_nonneg _)
    linarith
  rw [hRHS_eq] at hE_le
  dsimp only [u, u_t, P] at hid hwt_nn hE_le
  linarith

/-- Young estimate `(2.5)`: for `V ∈ BC¹(ℝ)` and `ε > 0`,
`|∫₀ᵗ ∫ u ∇u_s V'| ≤ ε ‖V'‖_∞ ∫₀ᵗ ‖∇u_s‖² + C_ε ‖V'‖_∞ ∫₀ᵗ ‖u‖²`. -/
theorem estimate_2_5_young (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) :
    |∫ s in (0 : ℝ)..t, ∫ x : ℝ, wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x *
        wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x *
        deriv V x| ≤
      ε * realSupNorm (deriv V) * (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2) +
      cEps ε * realSupNorm (deriv V) * ∫ s in (0 : ℝ)..t,
        ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2 := by
  let P := mulWkp0L V hV.isBC
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hcF : ContinuousOn (fun s ↦ ∫ x : ℝ, wkpValue1D 2 (u s) x *
      wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x) (Set.Icc 0 t) := by
    have heq : (fun s ↦ ∫ x : ℝ, wkpValue1D 2 (u s) x *
          wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x) =
        fun s ↦ ⟪mulLp0L (deriv V) hV.deriv_isBC (wkpValue1D 2 (u s)),
          wkpIterDeriv1D 1 2 (by omega) (u_t s)⟫_ℝ :=
      funext fun s ↦ by
        rw [L2_inner_mulLp0L_left]
        exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [heq]
    exact (((mulLp0L (deriv V) hV.deriv_isBC).comp (wkpValue1D 2)).continuous.comp_continuousOn
      hu_c).inner ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c)
  have hc1 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have hc2 : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpValue1D 2).continuous.comp_continuousOn hu_c).norm.pow 2
  have i1 : IntervalIntegrable
      (fun s ↦ ε * realSupNorm (deriv V) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2)
      volume 0 t :=
    (continuousOn_const.mul hc1).intervalIntegrable_of_Icc ht
  have i2 : IntervalIntegrable
      (fun s ↦ cEps ε * realSupNorm (deriv V) * ‖wkpValue1D 2 (u s)‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul hc2).intervalIntegrable_of_Icc ht
  have habs : |∫ s in (0 : ℝ)..t, ∫ x : ℝ, wkpValue1D 2 (u s) x *
      wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x| ≤
      ∫ s in (0 : ℝ)..t, |∫ x : ℝ, wkpValue1D 2 (u s) x *
        wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x| :=
    intervalIntegral.abs_integral_le_integral_abs ht
  have hmono : ∫ s in (0 : ℝ)..t, |∫ x : ℝ, wkpValue1D 2 (u s) x *
        wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x| ≤
      ∫ s in (0 : ℝ)..t, (ε * realSupNorm (deriv V) *
          ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
        cEps ε * realSupNorm (deriv V) * ‖wkpValue1D 2 (u s)‖ ^ 2) :=
    intervalIntegral.integral_mono_on ht (hcF.abs.intervalIntegrable_of_Icc ht) (i1.add i2)
      fun s _ ↦ abs_integral_triple_le hV.deriv_isBC hε (wkpValue1D 2 (u s))
        (wkpIterDeriv1D 1 2 (by omega) (u_t s))
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  exact habs.trans hmono

/-- Estimate `(2.6)` from `(2.4)` and Young's inequality `(2.5)` at `ε = epsChoice V`. -/
theorem estimate_2_6_laplacian_dt (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 +
      (1 - epsChoice V * realSupNorm (deriv V)) * (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2) +
      (1 / 2 : ℝ) * (∫ x : ℝ,
        V x * (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t) x) ^ 2) ≤
      I1Sq (by omega) u₀ u₁ +
        (1 / 2 : ℝ) * (∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2) +
        cEps (epsChoice V) * realSupNorm (deriv V) * ∫ s in (0 : ℝ)..t,
          ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2 := by
  have hid := laplacian_dt_multiplier_identity V hV u₀ u₁ ht
  have hy := estimate_2_5_young V hV u₀ u₁ (epsChoice_pos V) ht
  have hneg := (neg_le_abs _).trans hy
  linarith

/-- Estimate `(2.8)`: `(1 - ε ‖V'‖_∞) ∫₀ᵗ ‖∇u_s‖² ≤ K₀²`. -/
theorem estimate_2_8_K0 (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (1 - epsChoice V * realSupNorm (deriv V)) * (∫ s in (0 : ℝ)..t,
      ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2) ≤
      K0Sq V (by omega) u₀ u₁ := by
  have h26 := estimate_2_6_laplacian_dt V hV u₀ u₁ ht
  have hlem := lemma21_u_integral_le V hV.isBC u₀ u₁ hw ht
  have hc_nn : 0 ≤ cEps (epsChoice V) * realSupNorm (deriv V) :=
    mul_nonneg (cEps_pos (epsChoice_pos V)).le (realSupNorm_nonneg (deriv V))
  have hV_nn : 0 ≤ ∫ x : ℝ,
      V x * (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t) x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hw.pos x).le (sq_nonneg _)
  have h1 : 0 ≤ ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ ‖wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 :=
    sq_nonneg _
  have h3 : 0 ≤ ‖wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 :=
    sq_nonneg _
  rw [K0Sq_def]
  nlinarith

/-- Lemma 3.3 `(3.10)` (derived from `(2.6)` and Lemma 2.1): `(1/2) ‖Δu(t)‖² ≤ J₂²`. -/
theorem lemma33_laplacian_bound (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 ≤
      J2Sq V (by omega) u₀ u₁ := by
  have h26 := estimate_2_6_laplacian_dt V hV u₀ u₁ ht
  have hlem := lemma21_u_integral_le V hV.isBC u₀ u₁ hw ht
  have hε := one_sub_epsChoice_mul_gt_half V
  have hi_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hc_nn : 0 ≤ cEps (epsChoice V) * realSupNorm (deriv V) :=
    mul_nonneg (cEps_pos (epsChoice_pos V)).le (realSupNorm_nonneg (deriv V))
  have hV_nn : 0 ≤ ∫ x : ℝ,
      V x * (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t) x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hw.pos x).le (sq_nonneg _)
  have h1 : 0 ≤ ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ ‖wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 :=
    sq_nonneg _
  rw [j2Sq_eq_k0Sq, K0Sq_def]
  nlinarith

/-- Remark 2.2 `(2.10)`: `∫₀ᵗ ‖∇u_s‖² ds ≤ K₂²`. -/
theorem remark22_grad_dt_integral_le (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t,
      ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2 ≤
      K2Sq V (by omega) u₀ u₁ := by
  have h28 := estimate_2_8_K0 V hV u₀ u₁ hw ht
  have hpos : 0 < 1 - epsChoice V * realSupNorm (deriv V) := by
    linarith [one_sub_epsChoice_mul_gt_half V]
  rw [K2Sq_def, le_div_iff₀ hpos, mul_comm]
  exact h28

/-- Estimate `(2.7)` from the `u`-multiplier identity `(2.2)`:
`∫₀ᵗ ‖∇u‖² + ∫₀ᵗ ∫ V u² ≤ I0Signed + ∫₀ᵗ ‖u_s‖² + ∫₀ᵗ ‖∇u_s‖² + 1/2 (‖u_t‖² + ‖∇u_t‖² + ‖∇u‖²)`. -/
theorem estimate_2_7_grad_u (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
      (∫ s in (0 : ℝ)..t,
        ∫ x : ℝ, V x * (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) x) ^ 2) ≤
      I0Signed (by omega) u₀ u₁ +
        (∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t,
          ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        (1 / 2 : ℝ) * ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 := by
  have hid := u_multiplier_identity V hV u₀ u₁ ht
  have hcs0 := inner_le_half_sum_sq'
    (-wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t))
    (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t))
  have hcs1 := inner_le_half_sum_sq'
    (-wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t))
    (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t))
  rw [inner_neg_left, norm_neg] at hcs0 hcs1
  linarith

/-- Estimate `(2.9)`: `∫₀ᵗ ‖∇u‖² + ∫₀ᵗ ∫ V u² ≤ K₁²`. -/
theorem estimate_2_9_grad_integral_le (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2) +
      (∫ s in (0 : ℝ)..t,
        ∫ x : ℝ, V x * (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) ^ 2) ≤
      K1Sq V (by omega) u₀ u₁ := by
  have h27 := estimate_2_7_grad_u V hV.isBC u₀ u₁ ht
  have hE := totalEnergy_identity V hV.isBC u₀ u₁ ht
  have hE_def := totalEnergy_def V (by omega : 1 ≤ 2)
    (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t)
  have hVt_nn : 0 ≤ ∫ x : ℝ,
      V x * (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t) x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hw.pos x).le (sq_nonneg _)
  have hK2 := remark22_grad_dt_integral_le V hV u₀ u₁ hw ht
  have hV0_nn : 0 ≤ ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hw.pos x).le (sq_nonneg _)
  have hden : 0 < 1 - epsChoice V * realSupNorm (deriv V) := by
    linarith [one_sub_epsChoice_mul_gt_half V]
  have hK2_le : K2Sq V (by omega) u₀ u₁ ≤
      (1 - epsChoice V * realSupNorm (deriv V))⁻¹ *
        (I1Sq (by omega) u₀ u₁ + ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2) +
      (cEps (epsChoice V) * realSupNorm (deriv V) /
        (1 - epsChoice V * realSupNorm (deriv V))) * J0Sq V (by omega) u₀ u₁ := by
    rw [K2Sq_def, K0Sq_def]
    have hexp : (I1Sq (by omega) u₀ u₁ +
          (1 / 2 : ℝ) * (∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2) +
          cEps (epsChoice V) * realSupNorm (deriv V) * J0Sq V (by omega) u₀ u₁) /
          (1 - epsChoice V * realSupNorm (deriv V)) =
        (1 - epsChoice V * realSupNorm (deriv V))⁻¹ *
          (I1Sq (by omega) u₀ u₁ +
            (1 / 2 : ℝ) * (∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2)) +
          (cEps (epsChoice V) * realSupNorm (deriv V) /
            (1 - epsChoice V * realSupNorm (deriv V))) * J0Sq V (by omega) u₀ u₁ := by
      field_simp [hden.ne']
    rw [hexp]
    have hinv_nn : 0 ≤ (1 - epsChoice V * realSupNorm (deriv V))⁻¹ := inv_nonneg.mpr hden.le
    nlinarith
  rw [K1Sq_def]
  linarith

/-- Gradient integral bound `∫₀ᵗ ‖∇u‖² ds ≤ K₁²`. -/
theorem grad_integral_le_K1Sq (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t,
      ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2 ≤
      K1Sq V (by omega) u₀ u₁ := by
  have h := estimate_2_9_grad_integral_le V hV u₀ u₁ hw ht
  have hV_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      ∫ x : ℝ, V x * (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦
      integral_nonneg fun x ↦ mul_nonneg (hw.pos x).le (sq_nonneg _)
  linarith

/-- Repaired slow-decay estimate `(2.11)`: `(1 + t) E_u(t) ≤ C1SqRep` for `t ≥ 0`. -/
theorem repaired_estimate_2_11 (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t)
        (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t) ≤
      C1SqRep V (by omega) u₀ u₁ := by
  have h21 := estimate_2_1_weighted_energy V hV.isBC (fun x ↦ (hw.pos x).le) u₀ u₁ ht
  have hE := totalEnergy_identity V hV.isBC u₀ u₁ ht
  have hEt_nn := totalEnergy_nonneg (fun x ↦ (hw.pos x).le) (by omega : 1 ≤ 2)
    (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t)
  have hK2 := remark22_grad_dt_integral_le V hV u₀ u₁ hw ht
  have hK1 := grad_integral_le_K1Sq V hV u₀ u₁ hw ht
  have hJ0 := lemma21_u_integral_le V hV.isBC u₀ u₁ hw ht
  have hM0_nn : 0 ≤ realSupNorm V := realSupNorm_nonneg V
  have hM : realSupNorm V * ∫ s in (0 : ℝ)..t,
      ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2 ≤
      realSupNorm V * J0Sq V (by omega) u₀ u₁ :=
    mul_le_mul_of_nonneg_left hJ0 hM0_nn
  rw [C1SqRep_def]
  linarith

/-- Explicit positive constant `C(‖V‖_∞, ‖V'‖_∞)` in Proposition 2.1. -/
def slowDecayConst (M₀ M₁ : ℝ) : ℝ := 7 + 7 * M₀ + 4 * (1 + M₁) ^ 2

theorem slowDecayConst_def (M₀ M₁ : ℝ) :
    slowDecayConst M₀ M₁ = 7 + 7 * M₀ + 4 * (1 + M₁) ^ 2 := by
  unfold slowDecayConst; rfl

/-- Strict positivity of `slowDecayConst M₀ M₁` when `0 ≤ M₀`. -/
theorem slowDecayConst_pos {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) :
    0 < slowDecayConst M₀ M₁ := by
  rw [slowDecayConst_def]; positivity

/-- Proposition 2.1: slow `O((1 + t)⁻¹)` total energy decay for `H² × H²` initial data
satisfying `WeightedL2Condition` and `V ∈ BC¹(ℝ)`, `V > 0`. -/
theorem proposition21 (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hw : WeightedL2Condition V (by omega) u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t)
        (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t) ≤
      slowDecayConst (realSupNorm V) (realSupNorm (deriv V)) *
        (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) * (1 + t)⁻¹ := by
  have h11 := repaired_estimate_2_11 V hV u₀ u₁ hw ht
  have hC1 := C1SqRep_le hV.isBC (by omega : 2 ≤ 2) u₀ u₁
  have hden : 0 < 1 + t := by linarith
  rw [slowDecayConst_def, le_mul_inv_iff₀ hden, mul_comm _ (1 + t)]
  exact h11.trans hC1

/-- Remark 2.1 (identity): for a constant potential `V(x) = V₀`, `∇V = 0` so `(2.4)` reduces
directly to an exact identity with no Young error term. -/
theorem remark21_const_potential_identity (V₀ : ℝ)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega)
        (waveSolDt 0 (mulWkp0L (fun _ ↦ V₀) (isBC2_const V₀).isBC) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl
        (waveSolDt 0 (mulWkp0L (fun _ ↦ V₀) (isBC2_const V₀).isBC) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl
        (waveSol 0 (mulWkp0L (fun _ ↦ V₀) (isBC2_const V₀).isBC) u₀ u₁ t)‖ ^ 2 +
      (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega)
        (waveSolDt 0 (mulWkp0L (fun _ ↦ V₀) (isBC2_const V₀).isBC) u₀ u₁ s)‖ ^ 2) +
      (1 / 2 : ℝ) * (∫ x : ℝ, V₀ * (wkpIterDeriv1D 1 2 (by omega)
        (waveSol 0 (mulWkp0L (fun _ ↦ V₀) (isBC2_const V₀).isBC) u₀ u₁ t) x) ^ 2) =
      I1Sq (by omega) u₀ u₁ +
        (1 / 2 : ℝ) * ∫ x : ℝ, V₀ * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2 := by
  have hid := laplacian_dt_multiplier_identity (fun _ : ℝ ↦ V₀) (isBC2_const V₀).isBC1 u₀ u₁ ht
  simp only [deriv_const', mul_zero, integral_zero, intervalIntegral.integral_zero, add_zero]
    at hid
  exact hid

/-- Remark 2.1: for a positive constant potential `V(x) = V₀ > 0`, `‖V'‖_∞ = 0`, giving the
direct bound without Young error terms. -/
theorem remark21_const_potential {V₀ : ℝ} (hV₀ : 0 < V₀)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega)
        (waveSolDt 0 (mulWkp0L (fun _ ↦ V₀) (isBC2_const V₀).isBC) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl
        (waveSolDt 0 (mulWkp0L (fun _ ↦ V₀) (isBC2_const V₀).isBC) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl
        (waveSol 0 (mulWkp0L (fun _ ↦ V₀) (isBC2_const V₀).isBC) u₀ u₁ t)‖ ^ 2 +
      (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega)
        (waveSolDt 0 (mulWkp0L (fun _ ↦ V₀) (isBC2_const V₀).isBC) u₀ u₁ s)‖ ^ 2) ≤
      I1Sq (by omega) u₀ u₁ +
        (1 / 2 : ℝ) * ∫ x : ℝ, V₀ * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2 := by
  have hid := remark21_const_potential_identity V₀ u₀ u₁ ht
  have hnn : 0 ≤ ∫ x : ℝ, V₀ * (wkpIterDeriv1D 1 2 (by omega)
      (waveSol 0 (mulWkp0L (fun _ ↦ V₀) (isBC2_const V₀).isBC) u₀ u₁ t) x) ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg hV₀.le (sq_nonneg _)
  linarith

end Papers.arxiv_2412_03091
