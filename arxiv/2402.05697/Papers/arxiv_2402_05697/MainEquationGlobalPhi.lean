module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Global Unscaled Spectral-Mapping Convergence for `phi` and Eq. (3.5) Summability

This module proves the global unscaled spectral-mapping series representation on `[0, T]`
(`unscaled_mainEq_phi_global`), the norm-summability of the scaled main equation series on
`[0, b]` (`summable_norm_scaledALeft_mul_scaledFLeft`), and the shared contour-circle helper
lemmas used by `MainEquationUnscaled`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2402_05697

open Complex Filter MeasureTheory Metric Set
open scoped Topology

public section
noncomputable section

lemma exists_sq_eq (μ : ℂ) : ∃ ρ : ℂ, ρ ^ 2 = μ := by
  by_cases hμ : μ = 0
  · exact ⟨0, by simp [hμ]⟩
  · refine ⟨Complex.exp (Complex.log μ / 2), ?_⟩
    rw [← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log μ / 2) = Complex.log μ := by push_cast; ring
    rw [h2, Complex.exp_log hμ]

lemma norm_eq_of_sq_eq_of_nonneg {ρ μ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hsq : ρ ^ 2 = μ) (hμ : ‖μ‖ = r ^ 2) : ‖ρ‖ = r := by
  have h1 : ‖ρ‖ ^ 2 = r ^ 2 := by rw [← norm_pow, hsq, hμ]
  nlinarith [norm_nonneg ρ]

lemma tendsto_pairFinset_atTop {L Ltilde : JumpSturmLiouville}
    (P : SpectralPairing L Ltilde) : Tendsto P.pairFinset atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
  | @insert k s _ ih =>
    rcases ih with ⟨N₁, hN₁⟩
    have hev := P.eventually_mem_pairFinset k
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun N hN ↦ Finset.insert_subset_iff.mpr
      ⟨hN₂ N (le_trans (le_max_right _ _) hN), hN₁ N (le_trans (le_max_left _ _) hN)⟩⟩

private lemma tendsto_inv_sub_mul_sq_atTop (a : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ 2 / (r ^ 2 - a) * (1 / r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ (1 - a / r ^ 2)⁻¹ * (1 / r)) atTop (𝓝 ((1 - 0)⁻¹ * 0)) :=
    Tendsto.mul (Tendsto.inv₀ (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))) (by norm_num))
      (tendsto_const_nhds.div_atTop tendsto_id)
  simp only [sub_zero, inv_one, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (|a| + 1))] with r hr
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hra : |a| + 1 < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hr0 : r ≠ 0 := ne_of_gt (by linarith)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hr_sq : r ≤ r ^ 2 := le_self_pow₀ hr1.le (by norm_num)
  have hden : r ^ 2 - a ≠ 0 := by have := le_abs_self a; linarith
  field_simp [hr0, hr2, hden]

lemma tendsto_sq_div_sub_mul_sub_atTop (a b : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ 2 / ((r ^ 2 - a) * (r ^ 2 - b))) atTop (𝓝 0) := by
  have h1 : Tendsto
      (fun r : ℝ ↦ (1 / r ^ 2) / ((1 - a / r ^ 2) * (1 - b / r ^ 2))) atTop
      (𝓝 (0 / ((1 - 0) * (1 - 0)))) :=
    Tendsto.div (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
      (Tendsto.mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))))
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))))
      (by norm_num)
  simp only [sub_zero, mul_one, zero_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (max (|a| + 1) (|b| + 1)))] with r hr
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hra : |a| + 1 < r := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hrb : |b| + 1 < r := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  have hr_sq : r ≤ r ^ 2 := le_self_pow₀ hr1.le (by norm_num)
  have hr0 : r ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (by linarith))
  have hda : r ^ 2 - a ≠ 0 := by have := le_abs_self a; linarith
  have hdb : r ^ 2 - b ≠ 0 := by have := le_abs_self b; linarith
  field_simp [hr0, hda, hdb]

lemma tendsto_sq_mul_r_div_sub_mul_sub_atTop (a b : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ 2 / ((r ^ 2 - a) * (r ^ 2 - b)) * r) atTop (𝓝 0) := by
  have h1 : Tendsto
      (fun r : ℝ ↦ (1 / r) / ((1 - a / r ^ 2) * (1 - b / r ^ 2))) atTop
      (𝓝 (0 / ((1 - 0) * (1 - 0)))) :=
    Tendsto.div (tendsto_const_nhds.div_atTop tendsto_id)
      (Tendsto.mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))))
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))))
      (by norm_num)
  simp only [sub_zero, mul_one, zero_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (max (|a| + 1) (|b| + 1)))] with r hr
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hra : |a| + 1 < r := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hrb : |b| + 1 < r := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  have hr_sq : r ≤ r ^ 2 := le_self_pow₀ hr1.le (by norm_num)
  have hr0 : r ≠ 0 := ne_of_gt (by linarith)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hda : r ^ 2 - a ≠ 0 := by have := le_abs_self a; linarith
  have hdb : r ^ 2 - b ≠ 0 := by have := le_abs_self b; linarith
  field_simp [hr0, hr2, hda, hdb]

lemma rSeq_sphere_mem_offSpectrum {L Ltilde : JumpSturmLiouville}
    (P : SpectralPairing L Ltilde) (N : ℕ) {μ : ℂ} (hμ : μ ∈ sphere (0 : ℂ) (P.rSeq N ^ 2)) :
    ∃ ρ : ℂ, ρ ^ 2 = μ ∧ ‖ρ‖ = P.rSeq N ∧
      ρ ∈ offSpectrumGDelta L P.delta ∩ offSpectrumGDelta Ltilde P.delta ∧
      L.charDelta μ ≠ 0 ∧ Ltilde.charDelta μ ≠ 0 := by
  rcases exists_sq_eq μ with ⟨ρ, hsq⟩
  have hμnorm : ‖μ‖ = P.rSeq N ^ 2 := by simpa [mem_sphere_zero_iff_norm] using hμ
  have hr0 : 0 ≤ P.rSeq N := le_trans zero_le_one (P.rSeq_ge_one N)
  have hρnorm : ‖ρ‖ = P.rSeq N := norm_eq_of_sq_eq_of_nonneg hr0 hsq hμnorm
  have hoff := P.rSeq_offSpectrum N ρ hρnorm
  refine ⟨ρ, hsq, hρnorm, hoff, ?_, ?_⟩
  · intro h0
    have hle := hoff.1 ρ (by simpa [hsq] using h0)
    simp only [sub_self, norm_zero] at hle
    linarith [P.delta_pos]
  · intro h0
    have hle := hoff.2 ρ (by simpa [hsq] using h0)
    simp only [sub_self, norm_zero] at hle
    linarith [P.delta_pos]

lemma rSeq_circle_hyps {L Ltilde : JumpSturmLiouville}
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) (N : ℕ) :
    0 < P.rSeq N ^ 2 ∧
    (∀ z ∈ sphere (0 : ℂ) (P.rSeq N ^ 2), L.charDelta z ≠ 0) ∧
    (∀ z ∈ sphere (0 : ℂ) (P.rSeq N ^ 2), Ltilde.charDelta z ≠ 0) ∧
    (charDeltaZeroFinset L (P.rSeq N ^ 2) : Set ℂ) =
      {z ∈ ball (0 : ℂ) (P.rSeq N ^ 2) | L.charDelta z = 0} ∧
    (charDeltaZeroFinset Ltilde (P.rSeq N ^ 2) : Set ℂ) =
      {z ∈ ball (0 : ℂ) (P.rSeq N ^ 2) | Ltilde.charDelta z = 0} ∧
    (∀ z ∈ charDeltaZeroFinset L (P.rSeq N ^ 2), deriv L.charDelta z ≠ 0) ∧
    (∀ w ∈ charDeltaZeroFinset Ltilde (P.rSeq N ^ 2), deriv Ltilde.charDelta w ≠ 0) := by
  have hR : 0 < P.rSeq N ^ 2 := by have := P.rSeq_ge_one N; positivity
  have hsph : ∀ z ∈ sphere (0 : ℂ) (P.rSeq N ^ 2), L.charDelta z ≠ 0 := fun z hz ↦ by
    rcases rSeq_sphere_mem_offSpectrum P N hz with ⟨_, _, _, _, hL, _⟩; exact hL
  have hspht : ∀ z ∈ sphere (0 : ℂ) (P.rSeq N ^ 2), Ltilde.charDelta z ≠ 0 := fun z hz ↦ by
    rcases rSeq_sphere_mem_offSpectrum P N hz with ⟨_, _, _, _, _, hLt⟩; exact hLt
  refine ⟨hR, hsph, hspht, coe_charDeltaZeroFinset L hR hsph,
    coe_charDeltaZeroFinset Ltilde hR hspht, ?_, ?_⟩
  · exact fun z hz ↦ hsimple z ((mem_charDeltaZeroFinset L hR hsph z).1 hz).2
  · exact fun w hw ↦ hsimple_tilde w ((mem_charDeltaZeroFinset Ltilde hR hspht w).1 hw).2

private lemma tendsto_unscaled_phi_left_pairFinset {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) (n : ℕ) (i : Fin 2) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ P.pairFinset N,
        (kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            phiPairLeft L P.lam P.lamt k 0 x -
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            phiPairLeft L P.lam P.lamt k 1 x))
      atTop (𝓝 (phiPairLeft Ltilde P.lam P.lamt n i x - phiPairLeft L P.lam P.lamt n i x)) := by
  set lam₀ := zPair P.lam P.lamt n i
  have hx' : x ∈ Icc 0 Ltilde.b := hb ▸ hx
  rcases mapP_offSpectrum_bounds_left L Ltilde hT hb ha₁ ha₂ hd₁ P.delta_pos with
    ⟨ρ₀, _, C, _, hbound⟩
  let err : ℕ → ℂ := fun N ↦
    -(2 * (Real.pi : ℂ) * I)⁻¹ * ∮ μ in C(0, P.rSeq N ^ 2),
      (Ltilde.phiLeft lam₀ x * (mapP1Left L Ltilde μ x - 1) +
        Ltilde.phiDerivLeft lam₀ x * mapP0Left L Ltilde μ x) / (μ - lam₀)
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto
        (fun N : ℕ ↦ C * (‖Ltilde.phiLeft lam₀ x‖ + ‖Ltilde.phiDerivLeft lam₀ x‖) *
          (P.rSeq N ^ 2 / (P.rSeq N ^ 2 - ‖lam₀‖) * (1 / P.rSeq N))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        ((tendsto_inv_sub_mul_sq_atTop ‖lam₀‖).comp P.rSeq_tendsto))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [P.rSeq_tendsto.eventually_ge_atTop ρ₀,
      P.rSeq_tendsto.eventually_ge_atTop (‖lam₀‖ + 1)] with N hN1 hN2
    have hR : 0 < P.rSeq N ^ 2 := by have := P.rSeq_ge_one N; positivity
    have hlam : lam₀ ∈ ball (0 : ℂ) (P.rSeq N ^ 2) := by
      rw [mem_ball_zero_iff]
      have hsq : P.rSeq N ≤ P.rSeq N ^ 2 := le_self_pow₀ (P.rSeq_ge_one N) (by norm_num)
      linarith
    have hP : ∀ μ ∈ sphere (0 : ℂ) (P.rSeq N ^ 2),
        ‖mapP1Left L Ltilde μ x - 1‖ ≤ C / P.rSeq N ∧
          ‖mapP0Left L Ltilde μ x‖ ≤ C / P.rSeq N := by
      intro μ hμ
      rcases rSeq_sphere_mem_offSpectrum P N hμ with ⟨ρ, hsq, hρnorm, hoff, _, _⟩
      have hbd := hbound ρ hoff (hρnorm.symm ▸ hN1) x hx
      rw [hsq, hρnorm] at hbd
      exact ⟨hbd.2, hbd.1⟩
    have hrem := norm_circleIntegral_phi_rem_le (a := Ltilde.phiLeft lam₀ x)
      (b := Ltilde.phiDerivLeft lam₀ x) hR hlam hP
    calc
      ‖err N‖ ≤ P.rSeq N ^ 2 / (P.rSeq N ^ 2 - ‖lam₀‖) *
          (‖Ltilde.phiLeft lam₀ x‖ * (C / P.rSeq N) +
            ‖Ltilde.phiDerivLeft lam₀ x‖ * (C / P.rSeq N)) := hrem
      _ = C * (‖Ltilde.phiLeft lam₀ x‖ + ‖Ltilde.phiDerivLeft lam₀ x‖) *
            (P.rSeq N ^ 2 / (P.rSeq N ^ 2 - ‖lam₀‖) * (1 / P.rSeq N)) := by ring
  have heq : ∀ᶠ N in atTop,
      ∑ k ∈ P.pairFinset N,
        (kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            phiPairLeft L P.lam P.lamt k 0 x -
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            phiPairLeft L P.lam P.lamt k 1 x) =
        (phiPairLeft Ltilde P.lam P.lamt n i x - phiPairLeft L P.lam P.lamt n i x) - err N := by
    filter_upwards [eventually_ge_atTop P.N₀,
      P.rSeq_tendsto.eventually_ge_atTop (‖lam₀‖ + 1)] with N hN hN2
    rcases rSeq_circle_hyps hsimple hsimple_tilde P N with
      ⟨hR, hsph, hspht, hS, hSt, hs1, hs2⟩
    have hlam : lam₀ ∈ ball (0 : ℂ) (P.rSeq N ^ 2) := by
      rw [mem_ball_zero_iff]
      have hsq : P.rSeq N ≤ P.rSeq N ^ 2 := le_self_pow₀ (P.rSeq_ge_one N) (by norm_num)
      linarith
    have hmap := spectralMapping_phi_circle_left L Ltilde hR hsph hspht
      (charDeltaZeroFinset L (P.rSeq N ^ 2)) (charDeltaZeroFinset Ltilde (P.rSeq N ^ 2))
      hS hSt hs1 hs2 hlam hx hx'
    have hsum1 :
        ∑ z ∈ charDeltaZeroFinset L (P.rSeq N ^ 2),
          weylRes L z * greenKernelDEvalLeft Ltilde lam₀ z x * L.phiLeft z x =
        ∑ k ∈ P.pairFinset N,
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            phiPairLeft L P.lam P.lamt k 0 x := by
      rw [← P.pairFinset_image_lam N hN, Finset.sum_image (fun a _ b _ hab ↦ P.lam_inj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [kernelBLeft_apply, phiPairLeft_apply, zPair_zero, betaPair_zero, P.Mseq_eq k,
        lam₀]
      ring
    have hsum2 :
        ∑ w ∈ charDeltaZeroFinset Ltilde (P.rSeq N ^ 2),
          weylRes Ltilde w * greenKernelDEvalLeft Ltilde lam₀ w x * L.phiLeft w x =
        ∑ k ∈ P.pairFinset N,
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            phiPairLeft L P.lam P.lamt k 1 x := by
      rw [← P.pairFinset_image_lamt N hN, Finset.sum_image (fun a _ b _ hab ↦ P.lamt_inj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [kernelBLeft_apply, phiPairLeft_apply, zPair_one, betaPair_one, P.Mtseq_eq k, lam₀]
      ring
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib] at hmap
    change phiPairLeft Ltilde P.lam P.lamt n i x - phiPairLeft L P.lam P.lamt n i x -
      ∑ k ∈ P.pairFinset N, _ = err N at hmap
    linear_combination -hmap
  have hlim : Tendsto
      (fun N : ℕ ↦ (phiPairLeft Ltilde P.lam P.lamt n i x -
        phiPairLeft L P.lam P.lamt n i x) - err N)
      atTop (𝓝 (phiPairLeft Ltilde P.lam P.lamt n i x - phiPairLeft L P.lam P.lamt n i x)) := by
    simpa using tendsto_const_nhds.sub herr_tendsto
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

private lemma tendsto_unscaled_phi_right_pairFinset {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) (n : ℕ) (i : Fin 2) {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ P.pairFinset N,
        (kernelBRight Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            phiPairRight L P.lam P.lamt k 0 x -
          kernelBRight Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            phiPairRight L P.lam P.lamt k 1 x))
      atTop (𝓝 (phiPairRight Ltilde P.lam P.lamt n i x - phiPairRight L P.lam P.lamt n i x)) := by
  set lam₀ := zPair P.lam P.lamt n i
  have hx' : x ∈ Icc Ltilde.b Ltilde.T := by rwa [← hb, ← hT]
  rcases mapP_offSpectrum_bounds_right L Ltilde hT hb ha₁ ha₂ hd₁ P.delta_pos with
    ⟨ρ₀, _, C, _, hbound⟩
  let err : ℕ → ℂ := fun N ↦
    -(2 * (Real.pi : ℂ) * I)⁻¹ * ∮ μ in C(0, P.rSeq N ^ 2),
      (Ltilde.phiRight lam₀ x * (mapP1Right L Ltilde μ x - 1) +
        Ltilde.phiDerivRight lam₀ x * mapP0Right L Ltilde μ x) / (μ - lam₀)
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto
        (fun N : ℕ ↦ C * (‖Ltilde.phiRight lam₀ x‖ + ‖Ltilde.phiDerivRight lam₀ x‖) *
          (P.rSeq N ^ 2 / (P.rSeq N ^ 2 - ‖lam₀‖) * (1 / P.rSeq N))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        ((tendsto_inv_sub_mul_sq_atTop ‖lam₀‖).comp P.rSeq_tendsto))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [P.rSeq_tendsto.eventually_ge_atTop ρ₀,
      P.rSeq_tendsto.eventually_ge_atTop (‖lam₀‖ + 1)] with N hN1 hN2
    have hR : 0 < P.rSeq N ^ 2 := by have := P.rSeq_ge_one N; positivity
    have hlam : lam₀ ∈ ball (0 : ℂ) (P.rSeq N ^ 2) := by
      rw [mem_ball_zero_iff]
      have hsq : P.rSeq N ≤ P.rSeq N ^ 2 := le_self_pow₀ (P.rSeq_ge_one N) (by norm_num)
      linarith
    have hP : ∀ μ ∈ sphere (0 : ℂ) (P.rSeq N ^ 2),
        ‖mapP1Right L Ltilde μ x - 1‖ ≤ C / P.rSeq N ∧
          ‖mapP0Right L Ltilde μ x‖ ≤ C / P.rSeq N := by
      intro μ hμ
      rcases rSeq_sphere_mem_offSpectrum P N hμ with ⟨ρ, hsq, hρnorm, hoff, _, _⟩
      have hbd := hbound ρ hoff (hρnorm.symm ▸ hN1) x hx
      rw [hsq, hρnorm] at hbd
      exact ⟨hbd.2, hbd.1⟩
    have hrem := norm_circleIntegral_phi_rem_le (a := Ltilde.phiRight lam₀ x)
      (b := Ltilde.phiDerivRight lam₀ x) hR hlam hP
    calc
      ‖err N‖ ≤ P.rSeq N ^ 2 / (P.rSeq N ^ 2 - ‖lam₀‖) *
          (‖Ltilde.phiRight lam₀ x‖ * (C / P.rSeq N) +
            ‖Ltilde.phiDerivRight lam₀ x‖ * (C / P.rSeq N)) := hrem
      _ = C * (‖Ltilde.phiRight lam₀ x‖ + ‖Ltilde.phiDerivRight lam₀ x‖) *
            (P.rSeq N ^ 2 / (P.rSeq N ^ 2 - ‖lam₀‖) * (1 / P.rSeq N)) := by ring
  have heq : ∀ᶠ N in atTop,
      ∑ k ∈ P.pairFinset N,
        (kernelBRight Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            phiPairRight L P.lam P.lamt k 0 x -
          kernelBRight Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            phiPairRight L P.lam P.lamt k 1 x) =
        (phiPairRight Ltilde P.lam P.lamt n i x - phiPairRight L P.lam P.lamt n i x) - err N := by
    filter_upwards [eventually_ge_atTop P.N₀,
      P.rSeq_tendsto.eventually_ge_atTop (‖lam₀‖ + 1)] with N hN hN2
    rcases rSeq_circle_hyps hsimple hsimple_tilde P N with
      ⟨hR, hsph, hspht, hS, hSt, hs1, hs2⟩
    have hlam : lam₀ ∈ ball (0 : ℂ) (P.rSeq N ^ 2) := by
      rw [mem_ball_zero_iff]
      have hsq : P.rSeq N ≤ P.rSeq N ^ 2 := le_self_pow₀ (P.rSeq_ge_one N) (by norm_num)
      linarith
    have hmap := spectralMapping_phi_circle_right L Ltilde hR hsph hspht
      (charDeltaZeroFinset L (P.rSeq N ^ 2)) (charDeltaZeroFinset Ltilde (P.rSeq N ^ 2))
      hS hSt hs1 hs2 hlam hx hx'
    have hsum1 :
        ∑ z ∈ charDeltaZeroFinset L (P.rSeq N ^ 2),
          weylRes L z * greenKernelDEvalRight Ltilde lam₀ z x * L.phiRight z x =
        ∑ k ∈ P.pairFinset N,
          kernelBRight Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            phiPairRight L P.lam P.lamt k 0 x := by
      rw [← P.pairFinset_image_lam N hN, Finset.sum_image (fun a _ b _ hab ↦ P.lam_inj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [kernelBRight_apply, phiPairRight_apply, zPair_zero, betaPair_zero, P.Mseq_eq k,
        lam₀]
      ring
    have hsum2 :
        ∑ w ∈ charDeltaZeroFinset Ltilde (P.rSeq N ^ 2),
          weylRes Ltilde w * greenKernelDEvalRight Ltilde lam₀ w x * L.phiRight w x =
        ∑ k ∈ P.pairFinset N,
          kernelBRight Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            phiPairRight L P.lam P.lamt k 1 x := by
      rw [← P.pairFinset_image_lamt N hN, Finset.sum_image (fun a _ b _ hab ↦ P.lamt_inj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [kernelBRight_apply, phiPairRight_apply, zPair_one, betaPair_one, P.Mtseq_eq k,
        lam₀]
      ring
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib] at hmap
    change phiPairRight Ltilde P.lam P.lamt n i x - phiPairRight L P.lam P.lamt n i x -
      ∑ k ∈ P.pairFinset N, _ = err N at hmap
    linear_combination -hmap
  have hlim : Tendsto
      (fun N : ℕ ↦ (phiPairRight Ltilde P.lam P.lamt n i x -
        phiPairRight L P.lam P.lamt n i x) - err N)
      atTop (𝓝 (phiPairRight Ltilde P.lam P.lamt n i x -
        phiPairRight L P.lam P.lamt n i x)) := by
    simpa using tendsto_const_nhds.sub herr_tendsto
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-- Absolute summability of `scaledALeft Ltilde ... u v x * scaledFLeft L ... v x` on `[0, b]`. -/
theorem summable_norm_scaledALeft_mul_scaledFLeft {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) (u : SpectralMapIdx) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Summable (fun v : SpectralMapIdx ↦
      ‖scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x *
        scaledFLeft L P.lam P.lamt
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta v x‖) := by
  have hx' : x ∈ Icc 0 Ltilde.b := hb ▸ hx
  rcases scaledALeft_kernel_bound (L := L) (Ltilde := Ltilde) (L₀ := Ltilde)
    hT hb ha₁ ha₂ hd₁ hb.symm ha₁.symm P with ⟨C_A, hCA, hbdA⟩
  rcases scaledFLeft_uniform_bound (L := L) (Ltilde := Ltilde) (L₀ := L)
    hT hb ha₁ ha₂ hd₁ rfl rfl P with ⟨C_F, _, hbdF⟩
  rcases xiSeq_asymp_bound hT hb ha₁ ha₂ hd₁ P with ⟨C_ξ, _, hbdξ⟩
  let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
  have hprod : Summable (fun v : SpectralMapIdx ↦
      (((v.1 : ℝ) + 1) * (|(u.1 : ℝ) - (v.1 : ℝ)| + 1))⁻¹) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa [tsum_fintype, Fin.sum_univ_two, two_mul] using
      ((summable_inv_add_one_mul_abs_sub_add_one u.1).add
        (summable_inv_add_one_mul_abs_sub_add_one u.1))
  have hbase : Summable (fun v : SpectralMapIdx ↦
      (C_A * C_F * C_ξ) * (((v.1 : ℝ) + 1) * (|(u.1 : ℝ) - (v.1 : ℝ)| + 1))⁻¹) :=
    hprod.mul_left _
  refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun v ↦ ?_
  have h1 := hbdA u v x hx'
  have h2 := hbdF v x hx
  have h3 := hbdξ v.1
  have hden : 0 < |(u.1 : ℝ) - (v.1 : ℝ)| + 1 := by positivity
  have hmul_inv : ((v.1 : ℝ) + 1)⁻¹ * (|(u.1 : ℝ) - (v.1 : ℝ)| + 1)⁻¹ =
      (((v.1 : ℝ) + 1) * (|(u.1 : ℝ) - (v.1 : ℝ)| + 1))⁻¹ := (mul_inv _ _).symm
  calc
    ‖scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq xi P.theta u v x *
        scaledFLeft L P.lam P.lamt xi P.theta v x‖
      = ‖scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq xi P.theta u v x‖ *
          ‖scaledFLeft L P.lam P.lamt xi P.theta v x‖ := norm_mul _ _
    _ ≤ (C_A * xi v.1 / (|(u.1 : ℝ) - (v.1 : ℝ)| + 1)) * C_F :=
        mul_le_mul h1 h2 (norm_nonneg _)
          (div_nonneg (mul_nonneg hCA (xiSeq_nonneg _ _ _ _ _ _)) hden.le)
    _ ≤ (C_A * (C_ξ / ((v.1 : ℝ) + 1)) / (|(u.1 : ℝ) - (v.1 : ℝ)| + 1)) * C_F := by gcongr
    _ = (C_A * C_F * C_ξ) * (((v.1 : ℝ) + 1)⁻¹ * (|(u.1 : ℝ) - (v.1 : ℝ)| + 1)⁻¹) := by
        simp only [div_eq_mul_inv]; ring
    _ = (C_A * C_F * C_ξ) * (((v.1 : ℝ) + 1) * (|(u.1 : ℝ) - (v.1 : ℝ)| + 1))⁻¹ := by
        rw [hmul_inv]

private lemma summable_unscaled_phi_left_pair {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) (n : ℕ) (i : Fin 2) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Summable (fun k : ℕ ↦
      kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
          phiPairLeft L P.lam P.lamt k 0 x -
        kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
          phiPairLeft L P.lam P.lamt k 1 x) := by
  let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
  have hlam_eq : (fun k ↦ P.rho k ^ 2) = P.lam := funext P.rho_sq
  have hlamt_eq : (fun k ↦ P.rhot k ^ 2) = P.lamt := funext P.rhot_sq
  have hsum_j : ∀ (i₀ j : Fin 2), Summable (fun k : ℕ ↦
      scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq xi P.theta (n, i₀) (k, j) x *
        scaledFLeft L P.lam P.lamt xi P.theta (k, j) x) := by
    intro i₀ j
    have h0 := (summable_norm_scaledALeft_mul_scaledFLeft hT hb ha₁ ha₂ hd₁ P (n, i₀) hx).of_norm
    exact h0.comp_injective (fun a b hab ↦ by simpa using congrArg Prod.fst hab)
  have hterm1 : Summable (fun k : ℕ ↦
      kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n 1 k 0 x *
          phiPairLeft L P.lam P.lamt k 0 x -
        kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n 1 k 1 x *
          phiPairLeft L P.lam P.lamt k 1 x) := by
    have hmul : Summable (fun k : ℕ ↦ (P.theta n : ℂ) *
        (scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq xi P.theta (n, 1) (k, 0) x *
          scaledFLeft L P.lam P.lamt xi P.theta (k, 0) x +
         scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq xi P.theta (n, 1) (k, 1) x *
          scaledFLeft L P.lam P.lamt xi P.theta (k, 1) x)) :=
      ((hsum_j 1 0).add (hsum_j 1 1)).mul_left _
    refine hmul.congr fun k ↦ ?_
    have hpair := scaledALeft_pair_sum Ltilde L P.rho P.rhot P.Mseq P.Mtseq P.theta
      P.theta_pos n 1 k x
    dsimp only at hpair
    rw [hlam_eq, hlamt_eq] at hpair
    simp only [Fin.reduceEq, ↓reduceIte] at hpair
    have hth : (P.theta n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (P.theta_pos n))
    rw [hpair, mul_div_cancel₀ _ hth]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · by_cases hxi : xi n = 0
    · refine hterm1.congr fun k ↦ ?_
      have heq := eq_of_xiSeq_eq_zero (P.theta_pos n) hxi
      have hz : zPair P.lam P.lamt n 0 = zPair P.lam P.lamt n 1 := by
        simp only [zPair_zero, zPair_one]
        rw [← P.rho_sq n, ← P.rhot_sq n, heq.1]
      simp [kernelBLeft_apply, hz]
    · have hdiff : Summable (fun k : ℕ ↦ ((xi n : ℂ) * (P.theta n : ℂ)) *
          (scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq xi P.theta (n, 0) (k, 0) x *
            scaledFLeft L P.lam P.lamt xi P.theta (k, 0) x +
           scaledALeft Ltilde P.lam P.lamt P.Mseq P.Mtseq xi P.theta (n, 0) (k, 1) x *
            scaledFLeft L P.lam P.lamt xi P.theta (k, 1) x)) :=
        ((hsum_j 0 0).add (hsum_j 0 1)).mul_left _
      refine (hdiff.add hterm1).congr fun k ↦ ?_
      have hpair := scaledALeft_pair_sum Ltilde L P.rho P.rhot P.Mseq P.Mtseq P.theta
        P.theta_pos n 0 k x
      dsimp only at hpair
      rw [hlam_eq, hlamt_eq] at hpair
      simp only [↓reduceIte] at hpair
      have hden : (xi n : ℂ) * (P.theta n : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hxi)
          (Complex.ofReal_ne_zero.mpr (ne_of_gt (P.theta_pos n)))
      rw [hpair, mul_div_cancel₀ _ hden]
      ring
  · exact hterm1

/-- Global unscaled spectral-mapping representation of `Ltilde.phi - L.phi` across `[0, T]`
(`[0, b]` and `[b, T]`): unconditional `Summable` + `tsum` on `[0, b]` and `Tendsto` over
`P.pairFinset N` on both `[0, b]` and `[b, T]`. -/
theorem unscaled_mainEq_phi_global {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) :
    (∀ n : ℕ, ∀ i : Fin 2, ∀ x ∈ Icc 0 L.b,
      Summable (fun k : ℕ ↦
        kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            phiPairLeft L P.lam P.lamt k 0 x -
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            phiPairLeft L P.lam P.lamt k 1 x) ∧
      phiPairLeft Ltilde P.lam P.lamt n i x =
        phiPairLeft L P.lam P.lamt n i x +
          ∑' k : ℕ,
            (kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
                phiPairLeft L P.lam P.lamt k 0 x -
              kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
                phiPairLeft L P.lam P.lamt k 1 x) ∧
      Tendsto
        (fun N : ℕ ↦ ∑ k ∈ P.pairFinset N,
          (kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
              phiPairLeft L P.lam P.lamt k 0 x -
            kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
              phiPairLeft L P.lam P.lamt k 1 x))
        atTop (𝓝 (phiPairLeft Ltilde P.lam P.lamt n i x - phiPairLeft L P.lam P.lamt n i x))) ∧
    (∀ n : ℕ, ∀ i : Fin 2, ∀ x ∈ Icc L.b L.T,
      Tendsto
        (fun N : ℕ ↦ ∑ k ∈ P.pairFinset N,
          (kernelBRight Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
              phiPairRight L P.lam P.lamt k 0 x -
            kernelBRight Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
              phiPairRight L P.lam P.lamt k 1 x))
        atTop (𝓝 (phiPairRight Ltilde P.lam P.lamt n i x -
          phiPairRight L P.lam P.lamt n i x))) := by
  refine ⟨fun n i x hx ↦ ?_, fun n i x hx ↦ ?_⟩
  · have hsum := summable_unscaled_phi_left_pair hT hb ha₁ ha₂ hd₁ P n i hx
    have htend :=
      tendsto_unscaled_phi_left_pairFinset hT hb ha₁ ha₂ hd₁ hsimple hsimple_tilde P n i hx
    have htsum :
        (∑' k : ℕ,
          (kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
              phiPairLeft L P.lam P.lamt k 0 x -
            kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
              phiPairLeft L P.lam P.lamt k 1 x)) =
          phiPairLeft Ltilde P.lam P.lamt n i x - phiPairLeft L P.lam P.lamt n i x :=
      tendsto_nhds_unique (hsum.hasSum.comp (tendsto_pairFinset_atTop P)) htend
    refine ⟨hsum, ?_, htend⟩
    rw [htsum]; ring
  · exact tendsto_unscaled_phi_right_pairFinset hT hb ha₁ ha₂ hd₁ hsimple hsimple_tilde P n i hx

end
end

end Papers.arxiv_2402_05697
