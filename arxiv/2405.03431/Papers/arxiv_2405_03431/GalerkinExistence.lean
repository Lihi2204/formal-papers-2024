module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.GalerkinJetContinuity
public import Papers.arxiv_2405_03431.GalerkinODE
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
public import Papers.arxiv_2405_03431.SymmetrizedEstimates
public import Papers.arxiv_2405_03431.SymmetrizedEuler
public import Papers.arxiv_2405_03431.SymmetrizedH2Bounds
public import Papers.arxiv_2405_03431.SymmetrizedTameH5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Galerkin Limit Extraction, Local Existence, Gluing, and Tame `H⁵` Continuation

Extracts classical `IsC3SymmEulerSolOn` solutions from `H⁵`-bounded Galerkin trajectories
(`galerkin_cauchy_and_limit`) and proves the four core existence, continuation, and gluing theorems
called by `GlobalStability.lean`:
- `symm_exists_on_Icc_small_h2`
- `symm_local_existence_on_Icc`
- `symm_continue_on_Icc_of_h2_bound`
- `symm_glue_on_Icc`
all completely under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set Filter
open scoped ContDiff

/-! ### 1. Galerkin Limit Extraction to `IsC3SymmEulerSolOn` -/

private lemma hasDerivWithinAt_integral_sq_sub_galerkin {wSrc : ℝ → ℝ} {α K a b : ℝ}
    (hK : K < 1) (ha : 1 ≤ a) (hwSrc_c : ContinuousOn wSrc (Ici 1))
    {W Z : ℕ → ℝ → ℝ → ℝ}
    (hW_reg : ∀ N, ∀ s ∈ Icc a b, ContDiff ℝ 5 (W N s))
    (hZ_reg : ∀ N, ∀ s ∈ Icc a b, ContDiff ℝ 5 (Z N s))
    (hW_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ W N p.1 p.2) (Icc a b ×ˢ univ))
    (hZ_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ Z N p.1 p.2) (Icc a b ×ˢ univ))
    (hdW_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (W N p.1) p.2) (Icc a b ×ˢ univ))
    (hdZ_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (Z N p.1) p.2) (Icc a b ×ˢ univ))
    (hW_t : ∀ N, ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ W N r x)
      (trigProj N (symmF wSrc α K s (W N s) (Z N s)) x) (Icc a b) s)
    (hZ_t : ∀ N, ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ Z N r x)
      (trigProj N (symmG wSrc α K s (W N s) (Z N s)) x) (Icc a b) s)
    (m n : ℕ) (s : ℝ) (hs : s ∈ Icc a b) :
    HasDerivWithinAt
      (fun r ↦ (∫ x in (0 : ℝ)..(2 * Real.pi), (W m r x - W n r x) ^ 2) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), (Z m r x - Z n r x) ^ 2))
      (2 * ∫ x in (0 : ℝ)..(2 * Real.pi),
        (W m s x - W n s x) *
          (trigProj m (symmF wSrc α K s (W m s) (Z m s)) x -
           trigProj n (symmF wSrc α K s (W n s) (Z n s)) x) +
        (Z m s x - Z n s x) *
          (trigProj m (symmG wSrc α K s (W m s) (Z m s)) x -
           trigProj n (symmG wSrc α K s (W n s) (Z n s)) x))
      (Icc a b) s := by
  have hS_pos : ∀ r ∈ Icc a b, 0 < r := fun r hr ↦ by linarith [ha, hr.1]
  have hwSrc_ab : ContinuousOn wSrc (Icc a b) := hwSrc_c.mono fun r hr ↦ ha.trans hr.1
  have hsub_prod : Icc a b ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ Icc a b ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  obtain ⟨hFm_c, hGm_c⟩ :=
    continuousOn_symmFG (α := α) hK hS_pos hwSrc_ab (hW_cont m) (hdW_cont m) (hdZ_cont m)
  obtain ⟨hFn_c, hGn_c⟩ :=
    continuousOn_symmFG (α := α) hK hS_pos hwSrc_ab (hW_cont n) (hdW_cont n) (hdZ_cont n)
  have hpFm : ContinuousOn (fun p : ℝ × ℝ ↦ trigProj m (symmF wSrc α K p.1 (W m p.1) (Z m p.1)) p.2)
      (Icc a b ×ˢ univ) := by
    simpa only [iteratedDeriv_zero] using
      continuousOn_iteratedDeriv_trigProj_Icc
        (G := fun r y ↦ symmF wSrc α K r (W m r) (Z m r) y) m 0 hFm_c
  have hpFn : ContinuousOn (fun p : ℝ × ℝ ↦ trigProj n (symmF wSrc α K p.1 (W n p.1) (Z n p.1)) p.2)
      (Icc a b ×ˢ univ) := by
    simpa only [iteratedDeriv_zero] using
      continuousOn_iteratedDeriv_trigProj_Icc
        (G := fun r y ↦ symmF wSrc α K r (W n r) (Z n r) y) n 0 hFn_c
  have hpGm : ContinuousOn (fun p : ℝ × ℝ ↦ trigProj m (symmG wSrc α K p.1 (W m p.1) (Z m p.1)) p.2)
      (Icc a b ×ˢ univ) := by
    simpa only [iteratedDeriv_zero] using
      continuousOn_iteratedDeriv_trigProj_Icc
        (G := fun r y ↦ symmG wSrc α K r (W m r) (Z m r) y) m 0 hGm_c
  have hpGn : ContinuousOn (fun p : ℝ × ℝ ↦ trigProj n (symmG wSrc α K p.1 (W n p.1) (Z n p.1)) p.2)
      (Icc a b ×ˢ univ) := by
    simpa only [iteratedDeriv_zero] using
      continuousOn_iteratedDeriv_trigProj_Icc
        (G := fun r y ↦ symmG wSrc α K r (W n r) (Z n r) y) n 0 hGn_c
  let gW' : ℝ → ℝ → ℝ := fun r x ↦
    (2 : ℝ) * (W m r x - W n r x) *
      (trigProj m (symmF wSrc α K r (W m r) (Z m r)) x -
       trigProj n (symmF wSrc α K r (W n r) (Z n r)) x)
  let gZ' : ℝ → ℝ → ℝ := fun r x ↦
    (2 : ℝ) * (Z m r x - Z n r x) *
      (trigProj m (symmG wSrc α K r (W m r) (Z m r)) x -
       trigProj n (symmG wSrc α K r (W n r) (Z n r)) x)
  have hFW'_c : ContinuousOn (Function.uncurry gW') (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
    ((continuousOn_const.mul ((hW_cont m).sub (hW_cont n))).mul (hpFm.sub hpFn)).mono hsub_prod
  have hGZ'_c : ContinuousOn (Function.uncurry gZ') (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
    ((continuousOn_const.mul ((hZ_cont m).sub (hZ_cont n))).mul (hpGm.sub hpGn)).mono hsub_prod
  have dW := hasDerivWithinAt_integral_two_pi (convex_Icc a b) hs
    (fun r hr ↦ ((hW_reg m r hr).continuous.sub (hW_reg n r hr).continuous).pow 2 |>.continuousOn)
    (fun r hr x _ ↦ (((hW_t m r hr x).sub (hW_t n r hr x)).pow 2).congr_deriv
      (by dsimp only [Pi.sub_apply, gW']; norm_num))
    hFW'_c
  have dZ := hasDerivWithinAt_integral_two_pi (convex_Icc a b) hs
    (fun r hr ↦ ((hZ_reg m r hr).continuous.sub (hZ_reg n r hr).continuous).pow 2 |>.continuousOn)
    (fun r hr x _ ↦ (((hZ_t m r hr x).sub (hZ_t n r hr x)).pow 2).congr_deriv
      (by dsimp only [Pi.sub_apply, gZ']; norm_num))
    hGZ'_c
  refine (dW.add dZ).congr_deriv ?_
  have hi1 : IntervalIntegrable (fun x ↦ 2 * (W m s x - W n s x) *
      (trigProj m (symmF wSrc α K s (W m s) (Z m s)) x -
       trigProj n (symmF wSrc α K s (W n s) (Z n s)) x)) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul ((hW_reg m s hs).continuous.sub (hW_reg n s hs).continuous)).mul
      ((contDiff_trigProj m _).continuous.sub
        (contDiff_trigProj n _).continuous)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ 2 * (Z m s x - Z n s x) *
      (trigProj m (symmG wSrc α K s (W m s) (Z m s)) x -
       trigProj n (symmG wSrc α K s (W n s) (Z n s)) x)) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul ((hZ_reg m s hs).continuous.sub (hZ_reg n s hs).continuous)).mul
      ((contDiff_trigProj m _).continuous.sub
        (contDiff_trigProj n _).continuous)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma integral_sub_mul_trigProj_split {m n : ℕ}
    {P Q F G : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (hF : Continuous F) (hG : Continuous G) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), (P x - Q x) * (trigProj m F x - trigProj n G x)) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), (P x - Q x) * (F x - G x)) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), (P x - Q x) * (G x - trigProj n G x)) -
      (∫ x in (0 : ℝ)..(2 * Real.pi), (P x - Q x) * (F x - trigProj m F x)) := by
  have hPQ : Continuous (fun x ↦ P x - Q x) := hP.sub hQ
  have hpFm : Continuous (trigProj m F) := (contDiff_trigProj m F).continuous
  have hpGn : Continuous (trigProj n G) := (contDiff_trigProj n G).continuous
  have h1 : IntervalIntegrable (fun x ↦ (P x - Q x) * (F x - G x)) volume 0 (2 * Real.pi) :=
    (hPQ.mul (hF.sub hG)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ (P x - Q x) * (G x - trigProj n G x))
      volume 0 (2 * Real.pi) := (hPQ.mul (hG.sub hpGn)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun x ↦ (P x - Q x) * (F x - trigProj m F x))
      volume 0 (2 * Real.pi) := (hPQ.mul (hF.sub hpFm)).intervalIntegrable _ _
  have hid1 : (fun x ↦ (P x - Q x) * (trigProj m F x - trigProj n G x)) =
      fun x ↦ ((P x - Q x) * (F x - G x) + (P x - Q x) * (G x - trigProj n G x)) -
        (P x - Q x) * (F x - trigProj m F x) := by ext x; ring
  rw [hid1, intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2]

private lemma periodicHmSq_symmFG_le {wSrc : ℝ → ℝ} {α K t M₅ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht : 1 ≤ t)
    (hwSrc : |wSrc t| ≤ t ^ (-α)) {w z : ℝ → ℝ}
    (hw_per : Function.Periodic w (2 * Real.pi)) (hz_per : Function.Periodic z (2 * Real.pi))
    (hw : ContDiff ℝ 5 w) (hz : ContDiff ℝ 5 z)
    (hH5 : symmH5Sq w z ≤ M₅) :
    ∃ B_fg : ℝ, 0 < B_fg ∧
      periodicHmSq 1 (symmF wSrc α K t w z) ≤ B_fg * (1 + M₅) ^ 4 ∧
      periodicHmSq 1 (symmG wSrc α K t w z) ≤ B_fg * (1 + M₅) ^ 4 ∧
      periodicHmSq 3 (symmF wSrc α K t w z) ≤ B_fg * (1 + M₅) ^ 4 ∧
      periodicHmSq 3 (symmG wSrc α K t w z) ≤ B_fg * (1 + M₅) ^ 4 := by
  have hKlt : K < 1 := by linarith
  obtain ⟨C_rhs, hC_rhs_pos, hrhs⟩ := symm_rhs_deriv_l2_bound hα₀ hα₁ hK₀ hK₁
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hz2 : ContDiff ℝ 2 z := hz.of_le (by norm_num)
  have hw4 : ContDiff ℝ 4 w := hw.of_le (by norm_num)
  have hz4 : ContDiff ℝ 4 z := hz.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 (symmF wSrc α K t w z) := contDiff_symmF 1 wSrc α hKlt t hw2 hz2
  have hG1 : ContDiff ℝ 1 (symmG wSrc α K t w z) := contDiff_symmG 1 wSrc α hKlt t hw2 hz2
  have hF3 : ContDiff ℝ 3 (symmF wSrc α K t w z) := contDiff_symmF 3 wSrc α hKlt t hw4 hz4
  have hG3 : ContDiff ℝ 3 (symmG wSrc α K t w z) := contDiff_symmG 3 wSrc α hKlt t hw4 hz4
  have hF_per : Function.Periodic (symmF wSrc α K t w z) (2 * Real.pi) :=
    periodic_symmF wSrc α K t hw_per hz_per
  have hG_per : Function.Periodic (symmG wSrc α K t w z) (2 * Real.pi) :=
    periodic_symmG wSrc α K t hw_per hz_per
  have h0 := hrhs ht hwSrc hw_per hz_per hw hz 0 (by norm_num)
  have h1 := hrhs ht hwSrc hw_per hz_per hw hz 1 (by norm_num)
  have h3 := hrhs ht hwSrc hw_per hz_per hw hz 3 (by norm_num)
  simp only [iteratedDeriv_zero] at h0
  rw [symmH5Sq_apply] at hH5
  have hE4 : (1 + periodicHmSq 5 w + periodicHmSq 5 z) ^ 4 ≤ (1 + M₅) ^ 4 :=
    pow_le_pow_left₀ (by linarith [zero_le_periodicHmSq 5 w, zero_le_periodicHmSq 5 z])
      (by linarith) 4
  have h0_le := h0.trans (mul_le_mul_of_nonneg_left hE4 hC_rhs_pos.le)
  have h1_le := h1.trans (mul_le_mul_of_nonneg_left hE4 hC_rhs_pos.le)
  have h3_le := h3.trans (mul_le_mul_of_nonneg_left hE4 hC_rhs_pos.le)
  refine ⟨2 * C_rhs, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [periodicHmSq_eq_of_contDiff 1 hF_per hF1, ← periodicL2Sq_apply, ← periodicL2Sq_apply]
    linarith [periodicL2Sq_nonneg (symmG wSrc α K t w z),
      periodicL2Sq_nonneg (iteratedDeriv 1 (symmG wSrc α K t w z))]
  · rw [periodicHmSq_eq_of_contDiff 1 hG_per hG1, ← periodicL2Sq_apply, ← periodicL2Sq_apply]
    linarith [periodicL2Sq_nonneg (symmF wSrc α K t w z),
      periodicL2Sq_nonneg (iteratedDeriv 1 (symmF wSrc α K t w z))]
  · rw [periodicHmSq_eq_of_contDiff 3 hF_per hF3, ← periodicL2Sq_apply, ← periodicL2Sq_apply]
    linarith [periodicL2Sq_nonneg (symmG wSrc α K t w z),
      periodicL2Sq_nonneg (iteratedDeriv 3 (symmG wSrc α K t w z))]
  · rw [periodicHmSq_eq_of_contDiff 3 hG_per hG3, ← periodicL2Sq_apply, ← periodicL2Sq_apply]
    linarith [periodicL2Sq_nonneg (symmF wSrc α K t w z),
      periodicL2Sq_nonneg (iteratedDeriv 3 (symmF wSrc α K t w z))]

private lemma periodicHmSq_three_le_five {φ : ℝ → ℝ}
    (hφ_sob : IsPeriodicSobolev 5 φ) (hφ_reg : ContDiff ℝ 3 φ) :
    periodicHmSq 3 φ ≤ periodicHmSq 5 φ := by
  have hφ3 := isPeriodicSobolev_of_contDiff 3 ((isPeriodicSobolev_iff 5 φ).mp hφ_sob).2.1 hφ_reg
  rw [periodicHmSq_apply, periodicHmSq_apply]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((isPeriodicSobolev_iff 3 φ).mp hφ3).2.2 ((isPeriodicSobolev_iff 5 φ).mp hφ_sob).2.2
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [periodicSobolevWeight_apply, periodicSobolevWeight_apply]
  rcases Nat.eq_zero_or_pos (trigFreq n) with h0 | hpos
  · rw [h0]; norm_num
  · have hf1 : (1 : ℝ) ≤ (trigFreq n : ℝ) := Nat.one_le_cast.mpr hpos
    linarith [pow_le_pow_right₀ hf1 (by norm_num : 2 * 3 ≤ 2 * 5)]

private lemma galerkin_h2_unif {a b M₅_max : ℝ} {W Z : ℕ → ℝ → ℝ → ℝ} {w z : ℝ → ℝ → ℝ}
    (hW_inf : ∀ N t, ContDiff ℝ ⊤ (W N t)) (hZ_inf : ∀ N t, ContDiff ℝ ⊤ (Z N t))
    (hw_sob : ∀ t ∈ Icc a b, IsPeriodicSobolev 5 (w t) ∧ periodicHmSq 5 (w t) ≤ M₅_max ∧
      ContDiff ℝ 3 (w t))
    (hz_sob : ∀ t ∈ Icc a b, IsPeriodicSobolev 5 (z t) ∧ periodicHmSq 5 (z t) ≤ M₅_max ∧
      ContDiff ℝ 3 (z t))
    (hw_lim : ∀ k ≤ 3, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc a b, ∀ x,
      |iteratedDeriv k (W N t) x - iteratedDeriv k (w t) x| < ε)
    (hz_lim : ∀ k ≤ 3, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc a b, ∀ x,
      |iteratedDeriv k (Z N t) x - iteratedDeriv k (z t) x| < ε)
    (hM₅_nn : 0 ≤ M₅_max) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc a b,
      symmH2Sq (W N t) (Z N t) ≤ symmH2Sq (w t) (z t) + ε := by
  intro ε hε
  set M_w : ℝ := 5 * Real.sqrt (M₅_max + 1)
  set η : ℝ := min 1 (ε / (6 * (2 * Real.pi) * (2 * M_w + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨Nw0, hNw0⟩ := hw_lim 0 (by norm_num) η hη_pos
  obtain ⟨Nw1, hNw1⟩ := hw_lim 1 (by norm_num) η hη_pos
  obtain ⟨Nw2, hNw2⟩ := hw_lim 2 (by norm_num) η hη_pos
  obtain ⟨Nz0, hNz0⟩ := hz_lim 0 (by norm_num) η hη_pos
  obtain ⟨Nz1, hNz1⟩ := hz_lim 1 (by norm_num) η hη_pos
  obtain ⟨Nz2, hNz2⟩ := hz_lim 2 (by norm_num) η hη_pos
  refine ⟨max (max Nw0 Nw1) (max Nw2 (max Nz0 (max Nz1 Nz2))), fun N hN t ht ↦ ?_⟩
  have hpt_bd : ∀ (φ : ℝ → ℝ), IsPeriodicSobolev 5 φ → ContDiff ℝ 3 φ →
      periodicHmSq 5 φ ≤ M₅_max → ∀ k ≤ 2, ∀ (x : ℝ), |iteratedDeriv k φ x| ≤ M_w :=
    fun φ hφ_sob hφ_reg hφ_hm k hk x ↦ by
      have hφ_per : Function.Periodic φ (2 * Real.pi) :=
        ((isPeriodicSobolev_iff 5 φ).mp hφ_sob).2.1
      have hφ_hm3 : periodicHmSq 3 φ ≤ M₅_max :=
        (periodicHmSq_three_le_five hφ_sob hφ_reg).trans hφ_hm
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [iteratedDeriv_zero]
        have h1 := abs_le_three_mul_sqrt_l2_add_deriv hφ_per (hφ_reg.of_le (by norm_num)) x
        have h0' := integral_sq_iteratedDeriv_le_periodicHmSq (m := 3) (k := 0)
          (by norm_num) hφ_per hφ_reg
        have h1' := integral_sq_iteratedDeriv_le_periodicHmSq (m := 3) (k := 1)
          (by norm_num) hφ_per hφ_reg
        simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0' h1'
        rw [periodicL2Sq_apply, periodicL2Sq_apply] at h1
        have hsq : (∫ y in (0 : ℝ)..(2 * Real.pi), φ y ^ 2) +
            (∫ y in (0 : ℝ)..(2 * Real.pi), deriv φ y ^ 2) ≤ 2 * (M₅_max + 1) := by linarith
        have hrt : Real.sqrt ((∫ y in (0 : ℝ)..(2 * Real.pi), φ y ^ 2) +
            (∫ y in (0 : ℝ)..(2 * Real.pi), deriv φ y ^ 2)) ≤
            Real.sqrt (2 * (M₅_max + 1)) := Real.sqrt_le_sqrt hsq
        have h2 : Real.sqrt (2 * (M₅_max + 1)) ≤ 5 / 3 * Real.sqrt (M₅_max + 1) := by
          rw [Real.sqrt_mul (by norm_num)]
          have : Real.sqrt 2 ≤ 5 / 3 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
            exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg (M₅_max + 1)]
        dsimp [M_w]; linarith
      · have h1 := abs_iteratedDeriv_le_sqrt_two_pi_mul_l2 hk_pos hφ_per
          (hφ_reg.of_le (by exact_mod_cast (by omega : k + 1 ≤ 3))) x
        have h2 : periodicL2Norm (iteratedDeriv (k + 1) φ) ≤ Real.sqrt (M₅_max + 1) := by
          rw [periodicL2Norm_apply, periodicL2Sq_apply]
          exact Real.sqrt_le_sqrt ((integral_sq_iteratedDeriv_le_periodicHmSq (m := 3)
            (by omega : k + 1 ≤ 3) hφ_per hφ_reg).trans (by linarith))
        have hpi := two_pi_sqrt_le_three
        dsimp [M_w]
        nlinarith [periodicL2Norm_nonneg (iteratedDeriv (k + 1) φ), Real.sqrt_nonneg (M₅_max + 1)]
  have hl2_diff : ∀ (φN φ : ℝ → ℝ), Continuous φN → Continuous φ →
      (∀ x, |φN x - φ x| < η) → (∀ x, |φ x| ≤ M_w) →
      periodicL2Sq φN - periodicL2Sq φ ≤ ε / 6 := fun φN φ hN_c h_c hdiff hbd ↦ by
    rw [periodicL2Sq_apply, periodicL2Sq_apply,
      ← intervalIntegral.integral_sub (μ := volume)
        (f := fun x ↦ φN x ^ 2) (g := fun x ↦ φ x ^ 2)
        ((hN_c.pow 2).intervalIntegrable _ _) ((h_c.pow 2).intervalIntegrable _ _)]
    refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le (g := fun _ ↦ ε / (12 * Real.pi))
      (((hN_c.pow 2).sub (h_c.pow 2)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      fun x _ ↦ ?_).trans_eq ?_
    · have h1 := (hdiff x).le
      have h2 : |φN x + φ x| ≤ 2 * M_w + 1 := by
        have := abs_add_le (φN x - φ x) (2 * φ x)
        rw [show φN x - φ x + 2 * φ x = φN x + φ x by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        have := h1.trans (min_le_left _ _)
        linarith [hbd x]
      calc φN x ^ 2 - φ x ^ 2 ≤ |φN x ^ 2 - φ x ^ 2| := le_abs_self _
        _ = |φN x - φ x| * |φN x + φ x| := by rw [← abs_mul]; ring_nf
        _ ≤ (ε / (6 * (2 * Real.pi) * (2 * M_w + 1))) * (2 * M_w + 1) :=
            mul_le_mul (h1.trans (min_le_right _ _)) h2 (abs_nonneg _) (by positivity)
        _ = ε / (12 * Real.pi) := by
            have : 2 * M_w + 1 ≠ 0 := by positivity
            field_simp [Real.pi_pos.ne', this]; ring
    · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have := Real.pi_pos.ne'; field_simp; ring
  have hw0 := hl2_diff (W N t) (w t) (hW_inf N t).continuous
    (hw_sob t ht).2.2.continuous (fun x ↦ by
      simpa only [iteratedDeriv_zero] using hNw0 N (by omega) t ht x)
    (fun x ↦ by
      simpa only [iteratedDeriv_zero] using
        hpt_bd (w t) (hw_sob t ht).1 (hw_sob t ht).2.2 (hw_sob t ht).2.1 0 (by norm_num) x)
  have hw1 := hl2_diff (deriv (W N t)) (deriv (w t))
    ((hW_inf N t).continuous_deriv (by norm_num))
    ((hw_sob t ht).2.2.continuous_deriv (by norm_num))
    (fun x ↦ by simpa only [iteratedDeriv_one] using hNw1 N (by omega) t ht x)
    (fun x ↦ by
      simpa only [iteratedDeriv_one] using
        hpt_bd (w t) (hw_sob t ht).1 (hw_sob t ht).2.2 (hw_sob t ht).2.1 1 (by norm_num) x)
  have hw2 := hl2_diff (iteratedDeriv 2 (W N t)) (iteratedDeriv 2 (w t))
    (((hW_inf N t).of_le le_top).continuous_iteratedDeriv' 2)
    (((hw_sob t ht).2.2.of_le (by norm_num)).continuous_iteratedDeriv' 2)
    (fun x ↦ hNw2 N (by omega) t ht x)
    (fun x ↦ hpt_bd (w t) (hw_sob t ht).1 (hw_sob t ht).2.2 (hw_sob t ht).2.1 2 (by norm_num) x)
  have hz0 := hl2_diff (Z N t) (z t) (hZ_inf N t).continuous
    (hz_sob t ht).2.2.continuous (fun x ↦ by
      simpa only [iteratedDeriv_zero] using hNz0 N (by omega) t ht x)
    (fun x ↦ by
      simpa only [iteratedDeriv_zero] using
        hpt_bd (z t) (hz_sob t ht).1 (hz_sob t ht).2.2 (hz_sob t ht).2.1 0 (by norm_num) x)
  have hz1 := hl2_diff (deriv (Z N t)) (deriv (z t))
    ((hZ_inf N t).continuous_deriv (by norm_num))
    ((hz_sob t ht).2.2.continuous_deriv (by norm_num))
    (fun x ↦ by simpa only [iteratedDeriv_one] using hNz1 N (by omega) t ht x)
    (fun x ↦ by
      simpa only [iteratedDeriv_one] using
        hpt_bd (z t) (hz_sob t ht).1 (hz_sob t ht).2.2 (hz_sob t ht).2.1 1 (by norm_num) x)
  have hz2 := hl2_diff (iteratedDeriv 2 (Z N t)) (iteratedDeriv 2 (z t))
    (((hZ_inf N t).of_le le_top).continuous_iteratedDeriv' 2)
    (((hz_sob t ht).2.2.of_le (by norm_num)).continuous_iteratedDeriv' 2)
    (fun x ↦ hNz2 N (by omega) t ht x)
    (fun x ↦ hpt_bd (z t) (hz_sob t ht).1 (hz_sob t ht).2.2 (hz_sob t ht).2.1 2 (by norm_num) x)
  rw [symmH2Sq_eq, symmH2Sq_eq]
  linarith

private lemma galerkin_deriv_sol {wSrc : ℝ → ℝ} {α K a b M3 : ℝ}
    (hKlt : K < 1) (ha : 1 ≤ a) (hab : a ≤ b) (hM3_nn : 0 ≤ M3)
    (hwSrc_c : ContinuousOn wSrc (Ici 1))
    {W Z : ℕ → ℝ → ℝ → ℝ} {w z : ℝ → ℝ → ℝ}
    (hW_per : ∀ N t, Function.Periodic (W N t) (2 * Real.pi))
    (hZ_per : ∀ N t, Function.Periodic (Z N t) (2 * Real.pi))
    (hW_inf : ∀ N t, ContDiff ℝ ⊤ (W N t)) (hZ_inf : ∀ N t, ContDiff ℝ ⊤ (Z N t))
    (hW_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ W N p.1 p.2) (Icc a b ×ˢ univ))
    (hdW_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (W N p.1) p.2) (Icc a b ×ˢ univ))
    (hdZ_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (Z N p.1) p.2) (Icc a b ×ˢ univ))
    (hW_kt : ∀ N k, ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ iteratedDeriv k (W N r) x)
      (iteratedDeriv k (trigProj N (symmF wSrc α K s (W N s) (Z N s))) x) (Icc a b) s)
    (hZ_kt : ∀ N k, ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ iteratedDeriv k (Z N r) x)
      (iteratedDeriv k (trigProj N (symmG wSrc α K s (W N s) (Z N s))) x) (Icc a b) s)
    (hFG_hm3 : ∀ N, ∀ s ∈ Icc a b,
      periodicHmSq 3 (symmF wSrc α K s (W N s) (Z N s)) ≤ M3 ∧
      periodicHmSq 3 (symmG wSrc α K s (W N s) (Z N s)) ≤ M3)
    (hw3 : ∀ s ∈ Icc a b, ContDiff ℝ 3 (w s)) (hz3 : ∀ s ∈ Icc a b, ContDiff ℝ 3 (z s))
    (hw_lim : ∀ k ≤ 3,
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (w p.1) p.2) (Icc a b ×ˢ univ) ∧
      ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc a b, ∀ x,
        |iteratedDeriv k (W N t) x - iteratedDeriv k (w t) x| < ε)
    (hz_lim : ∀ k ≤ 3,
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (z p.1) p.2) (Icc a b ×ˢ univ) ∧
      ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc a b, ∀ x,
        |iteratedDeriv k (Z N t) x - iteratedDeriv k (z t) x| < ε) :
    ∀ k ≤ 2, ∀ t ∈ Icc a b, ∀ x : ℝ,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (w s) x)
        (iteratedDeriv k (symmF wSrc α K t (w t) (z t)) x) (Icc a b) t ∧
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (z s) x)
        (iteratedDeriv k (symmG wSrc α K t (w t) (z t)) x) (Icc a b) t := by
  have hab_a : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hS_pos : ∀ s ∈ Icc a b, 0 < s := fun s hs ↦ by linarith [ha, hs.1]
  have hwSrc_ab : ContinuousOn wSrc (Icc a b) := hwSrc_c.mono fun s hs ↦ ha.trans hs.1
  intro k hk t₀ ht₀ x
  let gFN (N : ℕ) (s : ℝ) : ℝ :=
    iteratedDeriv k (trigProj N (symmF wSrc α K s (W N s) (Z N s))) x
  let gGN (N : ℕ) (s : ℝ) : ℝ :=
    iteratedDeriv k (trigProj N (symmG wSrc α K s (W N s) (Z N s))) x
  let gFLim (s : ℝ) : ℝ := iteratedDeriv k (symmF wSrc α K s (w s) (z s)) x
  let gGLim (s : ℝ) : ℝ := iteratedDeriv k (symmG wSrc α K s (w s) (z s)) x
  have hFG_c : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ symmF wSrc α K p.1 (W N p.1) (Z N p.1) p.2)
        (Icc a b ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ symmG wSrc α K p.1 (W N p.1) (Z N p.1) p.2)
        (Icc a b ×ˢ univ) := fun N ↦
    continuousOn_symmFG (α := α) hKlt hS_pos hwSrc_ab (hW_cont N) (hdW_cont N) (hdZ_cont N)
  have hgFN_c : ∀ N, ContinuousOn (gFN N) (Icc a b) := fun N ↦
    (continuousOn_iteratedDeriv_trigProj_Icc
      (G := fun r y ↦ symmF wSrc α K r (W N r) (Z N r) y) N k (hFG_c N).1).comp
      (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, trivial⟩
  have hgGN_c : ∀ N, ContinuousOn (gGN N) (Icc a b) := fun N ↦
    (continuousOn_iteratedDeriv_trigProj_Icc
      (G := fun r y ↦ symmG wSrc α K r (W N r) (Z N r) y) N k (hFG_c N).2).comp
      (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, trivial⟩
  have hjw_c : ContinuousOn (fun s ↦ (fun j : Fin 4 ↦ iteratedDeriv j.1 (w s) x)) (Icc a b) :=
    continuousOn_jet4_Icc (fun j hj ↦ (hw_lim j hj).1) x
  have hjz_c : ContinuousOn (fun s ↦ (fun j : Fin 4 ↦ iteratedDeriv j.1 (z s) x)) (Icc a b) :=
    continuousOn_jet4_Icc (fun j hj ↦ (hz_lim j hj).1) x
  have hjet_c : ContinuousOn (fun s ↦
      (s, (fun j : Fin 4 ↦ iteratedDeriv j.1 (w s) x,
           fun j : Fin 4 ↦ iteratedDeriv j.1 (z s) x))) (Icc a b) :=
    continuousOn_id.prodMk (hjw_c.prodMk hjz_c)
  have hgFLim_c : ContinuousOn gFLim (Icc a b) :=
    ((continuousOn_symmJetEval (wSrc := wSrc) (α := α) hKlt ha hwSrc_c k true).comp hjet_c
      fun s hs ↦ ⟨hs.1, trivial⟩).congr fun s hs ↦
        (symmJetEval_eq_iteratedDeriv (wSrc := wSrc) (α := α)
          hKlt hk s (hw3 s hs) (hz3 s hs) x).1
  have hgGLim_c : ContinuousOn gGLim (Icc a b) :=
    ((continuousOn_symmJetEval (wSrc := wSrc) (α := α) hKlt ha hwSrc_c k false).comp hjet_c
      fun s hs ↦ ⟨hs.1, trivial⟩).congr fun s hs ↦
        (symmJetEval_eq_iteratedDeriv (wSrc := wSrc) (α := α)
          hKlt hk s (hw3 s hs) (hz3 s hs) x).2
  obtain ⟨hunifF_jet, hunifG_jet⟩ := symmFG_jet_uniform_tendsto (wSrc := wSrc) (α := α)
    hKlt ha hwSrc_c
    (fun N s _ ↦ (hW_inf N s).of_le le_top) (fun N s _ ↦ (hZ_inf N s).of_le le_top)
    hw3 hz3 (fun j hj ↦ (hw_lim j hj).1) (fun j hj ↦ (hz_lim j hj).1)
    (fun j hj ↦ (hw_lim j hj).2) (fun j hj ↦ (hz_lim j hj).2) hk x
  have hunif_aux : ∀ {G_rhs : ℕ → ℝ → ℝ → ℝ} {G_lim : ℝ → ℝ → ℝ},
      (∀ N s, Function.Periodic (G_rhs N s) (2 * Real.pi)) →
      (∀ N s, ContDiff ℝ 3 (G_rhs N s)) →
      (∀ N, ∀ s ∈ Icc a b, periodicHmSq 3 (G_rhs N s) ≤ M3) →
      (∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ s ∈ Icc a b,
        |iteratedDeriv k (G_rhs N s) x - iteratedDeriv k (G_lim s) x| < ε) →
      ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ s ∈ Icc a b,
        |iteratedDeriv k (trigProj N (G_rhs N s)) x - iteratedDeriv k (G_lim s) x| < ε := by
    intro G_rhs G_lim hGp hGc hGm hjet ε hε
    obtain ⟨N₁, hN₁⟩ := hjet (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((6 * Real.sqrt M3 / (ε / 2)) ^ 2 + 1)
    refine ⟨max 1 (max N₁ N₂), fun N hN s hs ↦ ?_⟩
    have hN1_ge : 1 ≤ N := (le_max_left _ _).trans hN
    have hN2_ge : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hproj := (abs_iteratedDeriv_trigProj_sub_le_of_hm3 (hGp N s) (hGc N s) hk hN1_ge x).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (hGm N s hs) (by positivity))) (by norm_num))
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1_ge
    have hrt_bd : 6 * Real.sqrt ((1 / (N : ℝ)) * M3) < ε / 2 := by
      rw [one_div_mul_eq_div, Real.sqrt_div hM3_nn,
        mul_div_assoc', div_lt_iff₀ (Real.sqrt_pos.mpr hN_pos)]
      have h1 : (6 * Real.sqrt M3 / (ε / 2)) ^ 2 < (N : ℝ) := by
        have : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2_ge; linarith
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rw [Real.sqrt_sq (by positivity)] at h2
      linarith [(div_lt_iff₀ (half_pos hε)).mp h2]
    have htri := abs_add_le (iteratedDeriv k (trigProj N (G_rhs N s)) x -
      iteratedDeriv k (G_rhs N s) x)
      (iteratedDeriv k (G_rhs N s) x - iteratedDeriv k (G_lim s) x)
    rw [sub_add_sub_cancel] at htri
    linarith [hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) s hs]
  have hunif_gF := hunif_aux
    (fun N s ↦ periodic_symmF wSrc α K s (hW_per N s) (hZ_per N s))
    (fun N s ↦ contDiff_symmF 3 wSrc α hKlt s ((hW_inf N s).of_le le_top)
      ((hZ_inf N s).of_le le_top))
    (fun N s hs ↦ (hFG_hm3 N s hs).1) hunifF_jet
  have hunif_gG := hunif_aux
    (fun N s ↦ periodic_symmG wSrc α K s (hW_per N s) (hZ_per N s))
    (fun N s ↦ contDiff_symmG 3 wSrc α hKlt s ((hW_inf N s).of_le le_top)
      ((hZ_inf N s).of_le le_top))
    (fun N s hs ↦ (hFG_hm3 N s hs).2) hunifG_jet
  have hintF : ∀ t ∈ Icc a b,
      iteratedDeriv k (w t) x = (∫ s in a..t, gFLim s) + iteratedDeriv k (w a) x := fun t ht ↦ by
    have hlim1 : Tendsto (fun N ↦ iteratedDeriv k (W N t) x - iteratedDeriv k (W N a) x)
        atTop (nhds (iteratedDeriv k (w t) x - iteratedDeriv k (w a) x)) :=
      (Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := (hw_lim k (by omega)).2 ε hε
        exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN t ht x⟩).sub
      (Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := (hw_lim k (by omega)).2 ε hε
        exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN a hab_a x⟩)
    have hlim2 : Tendsto (fun N ↦ ∫ s in a..t, gFN N s) atTop (nhds (∫ s in a..t, gFLim s)) :=
      tendsto_intervalIntegral_of_uniform hab ht hgFN_c hgFLim_c hunif_gF
    have heqN : ∀ N : ℕ, iteratedDeriv k (W N t) x - iteratedDeriv k (W N a) x =
        ∫ s in a..t, gFN N s := fun N ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (fun s hs ↦ (hW_kt N k s ⟨hs.1, hs.2.trans ht.2⟩ x).continuousWithinAt.mono
          fun r hr ↦ ⟨hr.1, hr.2.trans ht.2⟩)
        (fun s hs ↦ (hW_kt N k s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩ x).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        (((hgFN_c N).mono fun s (hs : s ∈ Icc a t) ↦ ⟨hs.1,
          hs.2.trans ht.2⟩).intervalIntegrable_of_Icc
          ht.1)).symm
    simp_rw [heqN] at hlim1
    linarith [tendsto_nhds_unique hlim1 hlim2]
  have hintG : ∀ t ∈ Icc a b,
      iteratedDeriv k (z t) x = (∫ s in a..t, gGLim s) + iteratedDeriv k (z a) x := fun t ht ↦ by
    have hlim1 : Tendsto (fun N ↦ iteratedDeriv k (Z N t) x - iteratedDeriv k (Z N a) x)
        atTop (nhds (iteratedDeriv k (z t) x - iteratedDeriv k (z a) x)) :=
      (Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := (hz_lim k (by omega)).2 ε hε
        exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN t ht x⟩).sub
      (Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := (hz_lim k (by omega)).2 ε hε
        exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN a hab_a x⟩)
    have hlim2 : Tendsto (fun N ↦ ∫ s in a..t, gGN N s) atTop (nhds (∫ s in a..t, gGLim s)) :=
      tendsto_intervalIntegral_of_uniform hab ht hgGN_c hgGLim_c hunif_gG
    have heqN : ∀ N : ℕ, iteratedDeriv k (Z N t) x - iteratedDeriv k (Z N a) x =
        ∫ s in a..t, gGN N s := fun N ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (fun s hs ↦ (hZ_kt N k s ⟨hs.1, hs.2.trans ht.2⟩ x).continuousWithinAt.mono
          fun r hr ↦ ⟨hr.1, hr.2.trans ht.2⟩)
        (fun s hs ↦ (hZ_kt N k s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩ x).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        (((hgGN_c N).mono fun s (hs : s ∈ Icc a t) ↦ ⟨hs.1,
          hs.2.trans ht.2⟩).intervalIntegrable_of_Icc
          ht.1)).symm
    simp_rw [heqN] at hlim1
    linarith [tendsto_nhds_unique hlim1 hlim2]
  have hsub_t0 : Icc a t₀ ⊆ Icc a b := fun s hs ↦ ⟨hs.1, hs.2.trans ht₀.2⟩
  have hint_deriv : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc a b) →
      HasDerivWithinAt (fun s ↦ (∫ r in a..s, g r)) (g t₀) (Icc a b) t₀ := fun {g} hg_c ↦ by
    have : Fact (t₀ ∈ Icc a b) := ⟨ht₀⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hg_c.mono hsub_t0).intervalIntegrable_of_Icc ht₀.1)
      (hg_c.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t₀)
      (hg_c t₀ ht₀)
  exact ⟨((hint_deriv hgFLim_c).add_const _).congr (fun s hs ↦ hintF s hs) (hintF t₀ ht₀),
    ((hint_deriv hgGLim_c).add_const _).congr (fun s hs ↦ hintG s hs) (hintG t₀ ht₀)⟩

private lemma galerkin_h5_lim {a b : ℝ}
    {u : ∀ N : ℕ, ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))}
    {w z : ℝ → ℝ → ℝ}
    (hW_per : ∀ N t, Function.Periodic (trigEval N (u N t).1) (2 * Real.pi))
    (hZ_per : ∀ N t, Function.Periodic (trigEval N (u N t).2) (2 * Real.pi))
    (hW_inf : ∀ N t, ContDiff ℝ ⊤ (trigEval N (u N t).1))
    (hZ_inf : ∀ N t, ContDiff ℝ ⊤ (trigEval N (u N t).2))
    (hw_sob : ∀ t ∈ Icc a b, IsPeriodicSobolev 5 (w t))
    (hz_sob : ∀ t ∈ Icc a b, IsPeriodicSobolev 5 (z t))
    (hw_lim0 : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc a b, ∀ x,
      |iteratedDeriv 0 (trigEval N (u N t).1) x - iteratedDeriv 0 (w t) x| < ε)
    (hz_lim0 : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc a b, ∀ x,
      |iteratedDeriv 0 (trigEval N (u N t).2) x - iteratedDeriv 0 (z t) x| < ε) :
    ∀ t ∈ Icc a b, ∀ B : ℝ,
      (∃ N₀ : ℕ, ∀ N ≥ N₀, symmH5Sq (trigEval N (u N t).1) (trigEval N (u N t).2) ≤ B) →
      symmH5Sq (w t) (z t) ≤ B := by
  intro t ht B ⟨N₀_b, hB⟩
  have hct : ∀ (φ : ℕ → ℝ → ℝ) (φLim : ℝ → ℝ),
      (∀ N, Continuous (φ N)) → Continuous φLim →
      (∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ x, |φ N x - φLim x| < ε) →
      ∀ m : ℕ, Tendsto (fun N ↦ trigCoeff (φ N) m) atTop (nhds (trigCoeff φLim m)) :=
    fun φ φLim hφc hLimc hunif m ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      have hden : 0 < 2 * Real.pi + 1 := by linarith [Real.two_pi_pos]
      obtain ⟨N₀, hN₀⟩ := hunif (ε / (2 * Real.pi + 1)) (div_pos hε hden)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, trigCoeff_apply, trigCoeff_apply]
      have hi : IntervalIntegrable (fun x ↦ (φ N x - φLim x) * trigMode m x)
          volume 0 (2 * Real.pi) :=
        ((hφc N |>.sub hLimc).mul (contDiff_trigMode m).continuous).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub (μ := volume)
        (f := fun x ↦ φ N x * trigMode m x) (g := fun x ↦ φLim x * trigMode m x)
        ((hφc N |>.mul (contDiff_trigMode m).continuous).intervalIntegrable _ _)
        ((hLimc.mul (contDiff_trigMode m).continuous).intervalIntegrable _ _),
        show (fun x ↦ φ N x * trigMode m x - φLim x * trigMode m x) =
          fun x ↦ (φ N x - φLim x) * trigMode m x by ext x; ring]
      refine ((intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
        (intervalIntegral.integral_mono_on Real.two_pi_pos.le (g := fun _ ↦ ε / (2 * Real.pi + 1))
          hi.abs (continuous_const.intervalIntegrable _ _) fun x _ ↦ ?_)).trans_lt ?_
      · rw [abs_mul]
        have hm1 : |trigMode m x| ≤ 1 := by
          have hpi : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
          have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) :=
            Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
          rw [trigMode_apply]; split_ifs
          · rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ h2pi (by positivity)
          · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
            exact div_le_one_of_le₀ ((Real.abs_cos_le_one _).trans hpi) (by positivity)
          · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
            exact div_le_one_of_le₀ ((Real.abs_sin_le_one _).trans hpi) (by positivity)
        exact (mul_le_of_le_one_right (abs_nonneg _) hm1).trans (hN₀ N hN x).le
      · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact (mul_lt_mul_of_pos_right (by linarith) (div_pos hε hden)).trans_eq
          (mul_div_cancel₀ ε hden.ne')
  have hwt_sob := (isPeriodicSobolev_iff 5 (w t)).mp (hw_sob t ht)
  have hzt_sob := (isPeriodicSobolev_iff 5 (z t)).mp (hz_sob t ht)
  have hcw := hct (fun N ↦ trigEval N (u N t).1) (w t)
    (fun N ↦ (hW_inf N t).continuous) hwt_sob.1
    fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := hw_lim0 ε hε
      exact ⟨N₀, fun N hN x ↦ by simpa only [iteratedDeriv_zero] using hN₀ N hN t ht x⟩
  have hcz := hct (fun N ↦ trigEval N (u N t).2) (z t)
    (fun N ↦ (hZ_inf N t).continuous) hzt_sob.1
    fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := hz_lim0 ε hε
      exact ⟨N₀, fun N hN x ↦ by simpa only [iteratedDeriv_zero] using hN₀ N hN t ht x⟩
  have hr (R : ℕ) :
      (∑ m ∈ Finset.range R, periodicSobolevWeight 5 m * trigCoeff (w t) m ^ 2) +
        (∑ m ∈ Finset.range R, periodicSobolevWeight 5 m * trigCoeff (z t) m ^ 2) ≤ B := by
    refine le_of_tendsto ((tendsto_finsetSum (Finset.range R) fun m _ ↦
        ((hcw m).pow 2).const_mul (periodicSobolevWeight 5 m)).add
      (tendsto_finsetSum (Finset.range R) fun m _ ↦
        ((hcz m).pow 2).const_mul (periodicSobolevWeight 5 m)))
      (eventually_atTop.mpr ⟨N₀_b, fun N hN ↦ ?_⟩)
    have hsw := (isPeriodicSobolev_iff 5 (trigEval N (u N t).1)).mp
      (isPeriodicSobolev_of_contDiff 5 (hW_per N t) ((hW_inf N t).of_le le_top)) |>.2.2
    have hsz := (isPeriodicSobolev_iff 5 (trigEval N (u N t).2)).mp
      (isPeriodicSobolev_of_contDiff 5 (hZ_per N t) ((hZ_inf N t).of_le le_top)) |>.2.2
    have h1 := hsw.sum_le_tsum (Finset.range R) fun m _ ↦ by
      rw [periodicSobolevWeight_apply]; positivity
    have h2 := hsz.sum_le_tsum (Finset.range R) fun m _ ↦ by
      rw [periodicSobolevWeight_apply]; positivity
    have h3 := hB N hN; rw [symmH5Sq_apply, periodicHmSq_apply, periodicHmSq_apply] at h3
    linarith
  rw [symmH5Sq_apply, periodicHmSq_apply, periodicHmSq_apply]
  exact le_of_tendsto
    ((hwt_sob.2.2.hasSum.tendsto_sum_nat).add (hzt_sob.2.2.hasSum.tendsto_sum_nat))
    (Eventually.of_forall hr)

private lemma galerkin_h2_lim {a b M₅_max : ℝ}
    {u : ∀ N : ℕ, ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))}
    {w z : ℝ → ℝ → ℝ}
    (hW_per : ∀ N t, Function.Periodic (trigEval N (u N t).1) (2 * Real.pi))
    (hZ_per : ∀ N t, Function.Periodic (trigEval N (u N t).2) (2 * Real.pi))
    (hW_inf : ∀ N t, ContDiff ℝ ⊤ (trigEval N (u N t).1))
    (hZ_inf : ∀ N t, ContDiff ℝ ⊤ (trigEval N (u N t).2))
    (hu_h5 : ∀ N : ℕ, ∀ t ∈ Icc a b,
      symmH5Sq (trigEval N (u N t).1) (trigEval N (u N t).2) ≤ M₅_max)
    (hw3 : ∀ t ∈ Icc a b, ContDiff ℝ 3 (w t)) (hz3 : ∀ t ∈ Icc a b, ContDiff ℝ 3 (z t))
    (hw_lim : ∀ k ≤ 3, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc a b, ∀ x,
      |iteratedDeriv k (trigEval N (u N t).1) x - iteratedDeriv k (w t) x| < ε)
    (hz_lim : ∀ k ≤ 3, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc a b, ∀ x,
      |iteratedDeriv k (trigEval N (u N t).2) x - iteratedDeriv k (z t) x| < ε) :
    ∀ t ∈ Icc a b, symmH2Sq (w t) (z t) ≤
      sSup (Set.range fun N : ℕ ↦ symmH2Sq (trigEval N (u N t).1) (trigEval N (u N t).2)) := by
  intro t ht
  set S2 := Set.range fun N : ℕ ↦ symmH2Sq (trigEval N (u N t).1) (trigEval N (u N t).2)
  have hbdd : BddAbove S2 := ⟨3 * M₅_max, by
    rintro _ ⟨N, rfl⟩
    exact (symmH2Sq_le_three_mul_symmH5Sq (hW_per N t) (hZ_per N t) ((hW_inf N t).of_le le_top)
      ((hZ_inf N t).of_le le_top)).trans (mul_le_mul_of_nonneg_left (hu_h5 N t ht) (by norm_num))⟩
  have hl2_tend : ∀ (φ : ℕ → ℝ → ℝ) (φLim : ℝ → ℝ),
      (∀ N, Continuous (φ N)) → Continuous φLim →
      (∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ x, |φ N x - φLim x| < ε) →
      Tendsto (fun N ↦ periodicL2Sq (φ N)) atTop (nhds (periodicL2Sq φLim)) :=
    fun φ φLim hφc hLimc hunif ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hLimc.continuousOn (s := Icc 0 (2 * Real.pi)))
      set M := max B 0
      have hden : 0 < (4 * Real.pi) * (2 * M + 1) := by
        have := Real.two_pi_pos; have : 0 ≤ M := le_max_right _ _; positivity
      obtain ⟨N₀, hN₀⟩ := hunif (min 1 (ε / ((4 * Real.pi) * (2 * M + 1))))
        (lt_min zero_lt_one (div_pos hε hden))
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, periodicL2Sq_apply, periodicL2Sq_apply,
        ← intervalIntegral.integral_sub (μ := volume)
          (f := fun x ↦ φ N x ^ 2) (g := fun x ↦ φLim x ^ 2)
          ((hφc N |>.pow 2).intervalIntegrable _ _) ((hLimc.pow 2).intervalIntegrable _ _)]
      refine ((intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
        (intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (g := fun _ ↦ ε / (4 * Real.pi))
          (((hφc N |>.pow 2).sub (hLimc.pow 2)).abs.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun x hx ↦ ?_)).trans_lt ?_
      · have hd1 := (hN₀ N hN x).le
        have hd_lt2 : |φ N x - φLim x| ≤ ε / ((4 * Real.pi) * (2 * M + 1)) :=
          hd1.trans (min_le_right _ _)
        have hbx : |φLim x| ≤ M := (Real.norm_eq_abs _ ▸ hB x hx).trans (le_max_left _ _)
        have hsum_bd : |φ N x + φLim x| ≤ 2 * M + 1 := by
          have := abs_add_le (φ N x - φLim x) (2 * φLim x)
          rw [show φ N x - φLim x + 2 * φLim x = φ N x + φLim x by ring,
            show |2 * φLim x| = 2 * |φLim x| by rw [abs_mul, abs_of_pos (by norm_num)]] at this
          linarith [hd1.trans (min_le_left _ _)]
        change |φ N x ^ 2 - φLim x ^ 2| ≤ ε / (4 * Real.pi)
        rw [show φ N x ^ 2 - φLim x ^ 2 = (φ N x - φLim x) * (φ N x + φLim x) by ring, abs_mul]
        calc |φ N x - φLim x| * |φ N x + φLim x|
            ≤ (ε / ((4 * Real.pi) * (2 * M + 1))) * (2 * M + 1) :=
              mul_le_mul hd_lt2 hsum_bd (abs_nonneg _) (div_nonneg hε.le hden.le)
          _ = ε / (4 * Real.pi) := by
              have h1 : (4 * Real.pi) ≠ 0 := by positivity [Real.pi_pos]
              have h2 : 2 * M + 1 ≠ 0 := by have : 0 ≤ M := le_max_right _ _; linarith
              field_simp [h1, h2]
      · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have : 2 * Real.pi * (ε / (4 * Real.pi)) = ε / 2 := by
          have h1 := Real.pi_pos.ne'; field_simp [h1]; ring
        rw [this]; exact half_lt_self hε
  have ht_h2 : Tendsto (fun N ↦ symmH2Sq (trigEval N (u N t).1) (trigEval N (u N t).2))
      atTop (nhds (symmH2Sq (w t) (z t))) := by
    simp only [symmH2Sq_apply]
    refine tendsto_finsetSum (Finset.range 3) fun k hk ↦ ?_
    have hk3 : k ≤ 3 := by have := Finset.mem_range.mp hk; omega
    exact (hl2_tend (fun N ↦ iteratedDeriv k (trigEval N (u N t).1)) (iteratedDeriv k (w t))
        (fun N ↦ ((hW_inf N t).of_le le_top).continuous_iteratedDeriv' k)
        (((hw3 t ht).of_le (by exact_mod_cast hk3)).continuous_iteratedDeriv' k)
        fun ε hε ↦ by
          obtain ⟨N₀, hN₀⟩ := hw_lim k hk3 ε hε
          exact ⟨N₀, fun N hN x ↦ hN₀ N hN t ht x⟩).add
      (hl2_tend (fun N ↦ iteratedDeriv k (trigEval N (u N t).2)) (iteratedDeriv k (z t))
        (fun N ↦ ((hZ_inf N t).of_le le_top).continuous_iteratedDeriv' k)
        (((hz3 t ht).of_le (by exact_mod_cast hk3)).continuous_iteratedDeriv' k)
        fun ε hε ↦ by
          obtain ⟨N₀, hN₀⟩ := hz_lim k hk3 ε hε
          exact ⟨N₀, fun N hN x ↦ hN₀ N hN t ht x⟩)
  exact le_of_tendsto ht_h2 (Eventually.of_forall fun N ↦ le_csSup hbdd ⟨N, rfl⟩)

private lemma galerkin_cauchy_l2 {wSrc : ℝ → ℝ} {α K a b M₅_max C_rhs : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hKlt : K < 1)
    (ha : 1 ≤ a) (_hab : a ≤ b) (hM₅_nn : 0 ≤ M₅_max) (hwSrc_c : ContinuousOn wSrc (Ici 1))
    (hwSrc : ∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) {w₀ z₀ : ℝ → ℝ}
    (hw₀ : IsPeriodicSobolev 5 w₀) (hz₀ : IsPeriodicSobolev 5 z₀) (hC_rhs_pos : 0 < C_rhs)
    {W Z : ℕ → ℝ → ℝ → ℝ}
    (hW_per : ∀ N t, Function.Periodic (W N t) (2 * Real.pi))
    (hZ_per : ∀ N t, Function.Periodic (Z N t) (2 * Real.pi))
    (hW_inf : ∀ N t, ContDiff ℝ ⊤ (W N t)) (hZ_inf : ∀ N t, ContDiff ℝ ⊤ (Z N t))
    (hW_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ W N p.1 p.2) (Icc a b ×ˢ univ))
    (hZ_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ Z N p.1 p.2) (Icc a b ×ˢ univ))
    (hdW_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (W N p.1) p.2) (Icc a b ×ˢ univ))
    (hdZ_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (Z N p.1) p.2) (Icc a b ×ˢ univ))
    (hW_t : ∀ N, ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ W N r x)
      (trigProj N (symmF wSrc α K s (W N s) (Z N s)) x) (Icc a b) s)
    (hZ_t : ∀ N, ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ Z N r x)
      (trigProj N (symmG wSrc α K s (W N s) (Z N s)) x) (Icc a b) s)
    (hW_init : ∀ N, W N a = trigProj N w₀) (hZ_init : ∀ N, Z N a = trigProj N z₀)
    (hgrad_bd : ∀ N, ∀ s ∈ Icc a b, ∀ x, |deriv (W N s) x| ≤ 3 * Real.sqrt (3 * M₅_max) ∧
      |deriv (Z N s) x| ≤ 3 * Real.sqrt (3 * M₅_max))
    (hFG_hm1 : ∀ N, ∀ s ∈ Icc a b,
      periodicHmSq 1 (symmF wSrc α K s (W N s) (Z N s)) ≤ 2 * C_rhs * (1 + M₅_max) ^ 4 ∧
      periodicHmSq 1 (symmG wSrc α K s (W N s) (Z N s)) ≤ 2 * C_rhs * (1 + M₅_max) ^ 4) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀, ∀ t ∈ Icc a b,
      (∫ x in (0 : ℝ)..(2 * Real.pi), (W m t x - W n t x) ^ 2) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), (Z m t x - Z n t x) ^ 2) < ε := by
  obtain ⟨C_diff, hC_diff_pos, hdiff⟩ := symm_l2_diff_inner_bound hα₀ hα₁ hK₀ hK₁
  set M_grad : ℝ := 3 * Real.sqrt (3 * M₅_max)
  have hM_grad_nn : 0 ≤ M_grad := by positivity
  set K_gron : ℝ := 2 * C_diff * (1 + M_grad) + 4
  have hK_gron_pos : 0 < K_gron := by positivity
  intro ε hε
  set C_exp : ℝ := Real.exp (K_gron * (b - a))
  have hC_exp_pos : 0 < C_exp := Real.exp_pos _
  set η : ℝ := ε / (2 * C_exp)
  have hη_pos : 0 < η := by positivity
  have hw0_c : Continuous w₀ := ((isPeriodicSobolev_iff 5 w₀).mp hw₀).1
  have hz0_c : Continuous z₀ := ((isPeriodicSobolev_iff 5 z₀).mp hz₀).1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_trigProj_l2 hw0_c) (η / 16) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_trigProj_l2 hz0_c) (η / 16) (by positivity)
  set C_tail : ℝ := 4 * (2 * C_rhs * (1 + M₅_max) ^ 4)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (Real.sqrt (2 * C_tail / (K_gron * (η / 2))) + 1)
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun m hm n hn t ht ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  let E : ℝ → ℝ := fun r ↦
    (∫ x in (0 : ℝ)..(2 * Real.pi), (W m r x - W n r x) ^ 2) +
    (∫ x in (0 : ℝ)..(2 * Real.pi), (Z m r x - Z n r x) ^ 2)
  set B_tail : ℝ := 2 * C_rhs * (1 + M₅_max) ^ 4 * (1 / (m : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2)
  have hB_tail_nn : 0 ≤ B_tail := by positivity
  have hgron := gronwall_affine_hasDerivWithinAt_Icc (a := a) (b := b) (K := K_gron)
    (ε := 4 * B_tail) hK_gron_pos (by positivity)
    (hasDerivWithinAt_integral_sq_sub_galerkin hKlt ha hwSrc_c
      (fun N s _ ↦ (hW_inf N s).of_le le_top) (fun N s _ ↦ (hZ_inf N s).of_le le_top)
      hW_cont hZ_cont hdW_cont hdZ_cont hW_t hZ_t m n)
    (fun s hs ↦ by
      have hEw_nn : 0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), (W m s x - W n s x) ^ 2 :=
        intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
      have hEz_nn : 0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), (Z m s x - Z n s x) ^ 2 :=
        intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
      have hEs_nn : 0 ≤ E s := add_nonneg hEw_nn hEz_nn
      have hspF := integral_sub_mul_trigProj_split (m := m) (n := n)
        (hW_inf m s).continuous (hW_inf n s).continuous
        (contDiff_symmF 1 wSrc α hKlt s ((hW_inf m s).of_le le_top)
          ((hZ_inf m s).of_le le_top)).continuous
        (contDiff_symmF 1 wSrc α hKlt s ((hW_inf n s).of_le le_top)
          ((hZ_inf n s).of_le le_top)).continuous
      have hspG := integral_sub_mul_trigProj_split (m := m) (n := n)
        (hZ_inf m s).continuous (hZ_inf n s).continuous
        (contDiff_symmG 1 wSrc α hKlt s ((hW_inf m s).of_le le_top)
          ((hZ_inf m s).of_le le_top)).continuous
        (contDiff_symmG 1 wSrc α hKlt s ((hW_inf n s).of_le le_top)
          ((hZ_inf n s).of_le le_top)).continuous
      have hmain := hdiff (ha.trans hs.1) (hwSrc s (ha.trans hs.1)) hM_grad_nn
        (hW_per m s) (hZ_per m s) (hW_per n s) (hZ_per n s)
        ((hW_inf m s).of_le le_top) ((hZ_inf m s).of_le le_top)
        ((hW_inf n s).of_le le_top) ((hZ_inf n s).of_le le_top)
        fun x ↦ ⟨(hgrad_bd m s hs x).1, (hgrad_bd n s hs x).1,
          (hgrad_bd m s hs x).2, (hgrad_bd n s hs x).2⟩
      have htail_bd : ∀ {P F : ℝ → ℝ} {N : ℕ}, 1 ≤ N →
          (∫ x in (0 : ℝ)..(2 * Real.pi), P x ^ 2) ≤ E s →
          Continuous P → Function.Periodic F (2 * Real.pi) → ContDiff ℝ 1 F →
          periodicHmSq 1 F ≤ 2 * C_rhs * (1 + M₅_max) ^ 4 →
          (1 / (N : ℝ) ^ 2) * (2 * C_rhs * (1 + M₅_max) ^ 4) ≤ B_tail →
          |∫ x in (0 : ℝ)..(2 * Real.pi), P x * (F x - trigProj N F x)| ≤
            (E s + B_tail) / 2 := fun {P F N} hN hP_le hP_c hF_p hF_r hF_hm hN_le ↦ by
        have h1 := abs_integral_mul_sub_trigProj_le hN hP_c hF_p hF_r
        have h2 : Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), P x ^ 2) ≤ Real.sqrt (E s) :=
          Real.sqrt_le_sqrt hP_le
        have h3 : Real.sqrt ((1 / (N : ℝ) ^ 2) * periodicHmSq 1 F) ≤ Real.sqrt B_tail :=
          Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hF_hm (by positivity)).trans hN_le)
        have h4 := h1.trans (mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        nlinarith [sq_nonneg (Real.sqrt (E s) - Real.sqrt B_tail),
          Real.sq_sqrt hEs_nn, Real.sq_sqrt hB_tail_nn]
      have hm_le : (1 / (m : ℝ) ^ 2) * (2 * C_rhs * (1 + M₅_max) ^ 4) ≤ B_tail := by
        dsimp only [B_tail]; rw [mul_comm (1 / (m : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)) (by positivity)
      have hn_le : (1 / (n : ℝ) ^ 2) * (2 * C_rhs * (1 + M₅_max) ^ 4) ≤ B_tail := by
        dsimp only [B_tail]; rw [mul_comm (1 / (n : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (by positivity : 0 ≤ 1 / (m : ℝ) ^ 2)) (by positivity)
      have haFn := abs_le.mp (htail_bd hn1 (le_add_of_nonneg_right hEz_nn)
        ((hW_inf m s).continuous.sub (hW_inf n s).continuous)
        (periodic_symmF wSrc α K s (hW_per n s) (hZ_per n s))
        (contDiff_symmF 1 wSrc α hKlt s ((hW_inf n s).of_le le_top) ((hZ_inf n s).of_le le_top))
        (hFG_hm1 n s hs).1 hn_le)
      have haFm := abs_le.mp (htail_bd hm1 (le_add_of_nonneg_right hEz_nn)
        ((hW_inf m s).continuous.sub (hW_inf n s).continuous)
        (periodic_symmF wSrc α K s (hW_per m s) (hZ_per m s))
        (contDiff_symmF 1 wSrc α hKlt s ((hW_inf m s).of_le le_top) ((hZ_inf m s).of_le le_top))
        (hFG_hm1 m s hs).1 hm_le)
      have haGn := abs_le.mp (htail_bd hn1 (le_add_of_nonneg_left hEw_nn)
        ((hZ_inf m s).continuous.sub (hZ_inf n s).continuous)
        (periodic_symmG wSrc α K s (hW_per n s) (hZ_per n s))
        (contDiff_symmG 1 wSrc α hKlt s ((hW_inf n s).of_le le_top) ((hZ_inf n s).of_le le_top))
        (hFG_hm1 n s hs).2 hn_le)
      have haGm := abs_le.mp (htail_bd hm1 (le_add_of_nonneg_left hEw_nn)
        ((hZ_inf m s).continuous.sub (hZ_inf n s).continuous)
        (periodic_symmG wSrc α K s (hW_per m s) (hZ_per m s))
        (contDiff_symmG 1 wSrc α hKlt s ((hW_inf m s).of_le le_top) ((hZ_inf m s).of_le le_top))
        (hFG_hm1 m s hs).2 hm_le)
      have hF_m_c := (contDiff_symmF 1 wSrc α hKlt s ((hW_inf m s).of_le le_top)
        ((hZ_inf m s).of_le le_top)).continuous
      have hF_n_c := (contDiff_symmF 1 wSrc α hKlt s ((hW_inf n s).of_le le_top)
        ((hZ_inf n s).of_le le_top)).continuous
      have hG_m_c := (contDiff_symmG 1 wSrc α hKlt s ((hW_inf m s).of_le le_top)
        ((hZ_inf m s).of_le le_top)).continuous
      have hG_n_c := (contDiff_symmG 1 wSrc α hKlt s ((hW_inf n s).of_le le_top)
        ((hZ_inf n s).of_le le_top)).continuous
      have hdw_c : Continuous fun x ↦ W m s x - W n s x :=
        (hW_inf m s).continuous.sub (hW_inf n s).continuous
      have hdz_c : Continuous fun x ↦ Z m s x - Z n s x :=
        (hZ_inf m s).continuous.sub (hZ_inf n s).continuous
      rw [intervalIntegral.integral_add (μ := volume)
        (f := fun x ↦ (W m s x - W n s x) *
          (symmF wSrc α K s (W m s) (Z m s) x - symmF wSrc α K s (W n s) (Z n s) x))
        (g := fun x ↦ (Z m s x - Z n s x) *
          (symmG wSrc α K s (W m s) (Z m s) x - symmG wSrc α K s (W n s) (Z n s) x))
        ((hdw_c.mul (hF_m_c.sub hF_n_c)).intervalIntegrable _ _)
        ((hdz_c.mul (hG_m_c.sub hG_n_c)).intervalIntegrable _ _)] at hmain
      rw [intervalIntegral.integral_add (μ := volume)
        (f := fun x ↦ (W m s x - W n s x) *
          (trigProj m (symmF wSrc α K s (W m s) (Z m s)) x -
            trigProj n (symmF wSrc α K s (W n s) (Z n s)) x))
        (g := fun x ↦ (Z m s x - Z n s x) *
          (trigProj m (symmG wSrc α K s (W m s) (Z m s)) x -
            trigProj n (symmG wSrc α K s (W n s) (Z n s)) x))
        ((hdw_c.mul ((contDiff_trigProj m _).continuous.sub
          (contDiff_trigProj n _).continuous)).intervalIntegrable _ _)
        ((hdz_c.mul ((contDiff_trigProj m _).continuous.sub
          (contDiff_trigProj n _).continuous)).intervalIntegrable _ _)]
      dsimp only [E] at haFn haFm haGn haGm
      have hmain2 := mul_le_mul_of_nonneg_left hmain zero_le_two
      rw [← mul_assoc 2 (C_diff * (1 + M_grad))] at hmain2
      dsimp only [K_gron]; rw [add_mul, mul_assoc 2 C_diff (1 + M_grad)]
      linarith [hmain2, hspF, hspG, haFn.2, haFm.1, haGn.2, haGm.1]) t ht
  have hEa : E a < η / 2 := by
    have hinit_sq : ∀ {f : ℝ → ℝ}, Continuous f →
        (∫ x in (0 : ℝ)..(2 * Real.pi), (trigProj m f x - trigProj n f x) ^ 2) ≤
        2 * (∫ x in (0 : ℝ)..(2 * Real.pi), (trigProj m f x - f x) ^ 2) +
        2 * (∫ x in (0 : ℝ)..(2 * Real.pi), (trigProj n f x - f x) ^ 2) := fun {f} hf ↦ by
      have hpm_c : Continuous (trigProj m f) := (contDiff_trigProj m f).continuous
      have hpn_c : Continuous (trigProj n f) := (contDiff_trigProj n f).continuous
      have hi1 : IntervalIntegrable (fun x ↦ (trigProj m f x - trigProj n f x) ^ 2)
          volume 0 (2 * Real.pi) := ((hpm_c.sub hpn_c).pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x ↦ 2 * (trigProj m f x - f x) ^ 2 +
          2 * (trigProj n f x - f x) ^ 2) volume 0 (2 * Real.pi) :=
        ((continuous_const.mul ((hpm_c.sub hf).pow 2)).add
          (continuous_const.mul ((hpn_c.sub hf).pow 2))).intervalIntegrable _ _
      calc ∫ x in (0 : ℝ)..(2 * Real.pi), (trigProj m f x - trigProj n f x) ^ 2
          ≤ ∫ x in (0 : ℝ)..(2 * Real.pi),
              (2 * (trigProj m f x - f x) ^ 2 + 2 * (trigProj n f x - f x) ^ 2) :=
            intervalIntegral.integral_mono_on Real.two_pi_pos.le hi1 hi2 fun x _ ↦ by
              nlinarith [sq_nonneg ((trigProj m f x - f x) + (trigProj n f x - f x))]
        _ = 2 * (∫ x in (0 : ℝ)..(2 * Real.pi), (trigProj m f x - f x) ^ 2) +
              2 * (∫ x in (0 : ℝ)..(2 * Real.pi), (trigProj n f x - f x) ^ 2) := by
            rw [intervalIntegral.integral_add (μ := volume)
              (f := fun x ↦ 2 * (trigProj m f x - f x) ^ 2)
              (g := fun x ↦ 2 * (trigProj n f x - f x) ^ 2)
              ((continuous_const.mul ((hpm_c.sub hf).pow 2)).intervalIntegrable _ _)
              ((continuous_const.mul ((hpn_c.sub hf).pow 2)).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul (μ := volume)
                (f := fun x ↦ (trigProj m f x - f x) ^ 2),
              intervalIntegral.integral_const_mul (μ := volume)
                (f := fun x ↦ (trigProj n f x - f x) ^ 2)]
    have htp : ∀ {f : ℝ → ℝ} {N₀ k : ℕ},
        (∀ r ≥ N₀, dist (∫ x in (0 : ℝ)..(2 * Real.pi), (trigProj r f x - f x) ^ 2) 0 < η / 16) →
        N₀ ≤ k → (∫ x in (0 : ℝ)..(2 * Real.pi), (trigProj k f x - f x) ^ 2) < η / 16 :=
      fun hN hk ↦ by
        simpa [Real.dist_eq, abs_of_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le
          fun _ _ ↦ sq_nonneg _)] using hN _ hk
    dsimp only [E]; rw [hW_init m, hW_init n, hZ_init m, hZ_init n]
    linarith [hinit_sq hw0_c, hinit_sq hz0_c,
      htp hN₁ ((le_max_left _ _).trans ((le_max_right _ _).trans hm)),
      htp hN₁ ((le_max_left _ _).trans ((le_max_right _ _).trans hn)),
      htp hN₂ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))),
      htp hN₂ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))]
  have heps_lt : 4 * B_tail / K_gron < η / 2 := by
    have hm3 : (N₃ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    have hn3 : (N₃ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have hN3_pos : 0 < (N₃ : ℝ) := by linarith [Real.sqrt_nonneg (2 * C_tail / (K_gron * (η / 2)))]
    have hN3_sq : 2 * C_tail / (K_gron * (η / 2)) < (N₃ : ℝ) ^ 2 := by
      have hsq := pow_lt_pow_left₀ (by linarith : Real.sqrt (2 * C_tail / (K_gron * (η / 2))) < N₃)
        (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hinv : 1 / (m : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 ≤ 2 / (N₃ : ℝ) ^ 2 := by
      linarith [one_div_le_one_div_of_le (sq_pos_of_pos hN3_pos)
        (pow_le_pow_left₀ hN3_pos.le hm3 2),
        one_div_le_one_div_of_le (sq_pos_of_pos hN3_pos) (pow_le_pow_left₀ hN3_pos.le hn3 2),
        show (2 : ℝ) / (N₃ : ℝ) ^ 2 = 1 / (N₃ : ℝ) ^ 2 + 1 / (N₃ : ℝ) ^ 2 by ring]
    have h4B : 4 * B_tail ≤ 2 * C_tail / (N₃ : ℝ) ^ 2 := by
      rw [show 4 * B_tail =
        C_tail * (1 / (m : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2) by dsimp [B_tail, C_tail]; ring]
      exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
    rw [div_lt_iff₀ hK_gron_pos]
    have h1 := (div_lt_iff₀ (mul_pos hK_gron_pos (half_pos hη_pos))).mp hN3_sq
    linarith [(div_lt_iff₀ (sq_pos_of_pos hN3_pos)).mpr
      (by linarith : 2 * C_tail < η / 2 * K_gron * N₃ ^ 2)]
  have hexp : Real.exp (K_gron * (t - a)) ≤ C_exp :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK_gron_pos.le)
  have hfin := hgron.trans (mul_le_mul_of_nonneg_right (by linarith : E a + 4 * B_tail / K_gron ≤ η)
    (Real.exp_pos _).le)
  have hη_eq : η * C_exp = ε / 2 := by dsimp only [η]; field_simp [hC_exp_pos.ne']
  linarith [hfin.trans (mul_le_mul_of_nonneg_left hexp hη_pos.le)]

/-- Extract a classical `IsC3SymmEulerSolOn` solution on `Icc a b` (`1 ≤ a ≤ b`) from any sequence
of un-cut Galerkin ODE trajectories with uniform `H⁵` control. -/
theorem galerkin_cauchy_and_limit {wSrc : ℝ → ℝ} {α K a b M₅_max : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3)
    (ha : 1 ≤ a) (hab : a ≤ b) (hwSrc_c : ContinuousOn wSrc (Ici 1))
    (hwSrc : ∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) {w₀ z₀ : ℝ → ℝ}
    (hw₀ : IsPeriodicSobolev 5 w₀) (hz₀ : IsPeriodicSobolev 5 z₀)
    (u : ∀ N : ℕ, ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)))
    (hu_init : ∀ N : ℕ, u N a = (trigCoeffVec N w₀, trigCoeffVec N z₀))
    (hu_deriv : ∀ N : ℕ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (u N) (galerkinRhs wSrc α K N t (u N t)) (Icc a b) t)
    (hu_h5 : ∀ N : ℕ, ∀ t ∈ Icc a b,
      symmH5Sq (trigEval N (u N t).1) (trigEval N (u N t).2) ≤ M₅_max) :
    ∃ w z : ℝ → ℝ → ℝ, w a = w₀ ∧ z a = z₀ ∧
      IsC3SymmEulerSolOn wSrc α K (Icc a b) w z ∧
      (∀ t ∈ Icc a b, ∀ B : ℝ,
        (∃ N₀ : ℕ, ∀ N ≥ N₀, symmH5Sq (trigEval N (u N t).1) (trigEval N (u N t).2) ≤ B) →
        symmH5Sq (w t) (z t) ≤ B) ∧
      (∀ t ∈ Icc a b, symmH2Sq (w t) (z t) ≤
        sSup (Set.range fun N : ℕ ↦ symmH2Sq (trigEval N (u N t).1) (trigEval N (u N t).2))) ∧
      (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc a b,
        symmH2Sq (trigEval N (u N t).1) (trigEval N (u N t).2) ≤ symmH2Sq (w t) (z t) + ε) := by
  have hKlt : K < 1 := by linarith
  have hM₅_nn : 0 ≤ M₅_max := (symmH5Sq_nonneg _ _).trans (hu_h5 0 a ⟨le_rfl, hab⟩)
  let W : ℕ → ℝ → ℝ → ℝ := fun N t ↦ trigEval N (u N t).1
  let Z : ℕ → ℝ → ℝ → ℝ := fun N t ↦ trigEval N (u N t).2
  have hW_per : ∀ N t, Function.Periodic (W N t) (2 * Real.pi) := fun N t ↦ periodic_trigEval N _
  have hZ_per : ∀ N t, Function.Periodic (Z N t) (2 * Real.pi) := fun N t ↦ periodic_trigEval N _
  have hW_inf : ∀ N t, ContDiff ℝ ⊤ (W N t) := fun N t ↦ contDiff_trigEval N _
  have hZ_inf : ∀ N t, ContDiff ℝ ⊤ (Z N t) := fun N t ↦ contDiff_trigEval N _
  have hu_cont : ∀ N, ContinuousOn (u N) (Icc a b) :=
    fun N t ht ↦ (hu_deriv N t ht).continuousWithinAt
  have hW_k_cont : ∀ N k, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (W N p.1) p.2)
      (Icc a b ×ˢ univ) := fun N k ↦
    continuousOn_iteratedDeriv_trigEval (continuous_fst.comp_continuousOn (hu_cont N)) k
  have hZ_k_cont : ∀ N k, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (Z N p.1) p.2)
      (Icc a b ×ˢ univ) := fun N k ↦
    continuousOn_iteratedDeriv_trigEval (continuous_snd.comp_continuousOn (hu_cont N)) k
  have hW_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ W N p.1 p.2) (Icc a b ×ˢ univ) := fun N ↦ by
    simpa only [iteratedDeriv_zero] using hW_k_cont N 0
  have hZ_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ Z N p.1 p.2) (Icc a b ×ˢ univ) := fun N ↦ by
    simpa only [iteratedDeriv_zero] using hZ_k_cont N 0
  have hdW_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (W N p.1) p.2) (Icc a b ×ˢ univ) :=
    fun N ↦ by simpa only [iteratedDeriv_one] using hW_k_cont N 1
  have hdZ_cont : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (Z N p.1) p.2) (Icc a b ×ˢ univ) :=
    fun N ↦ by simpa only [iteratedDeriv_one] using hZ_k_cont N 1
  have hW_kt : ∀ N k, ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ iteratedDeriv k (W N r) x)
      (iteratedDeriv k (trigProj N (symmF wSrc α K s (W N s) (Z N s))) x) (Icc a b) s :=
    fun N k s hs x ↦ by
      have hd := hasDerivWithinAt_iteratedDeriv_trigEval (k := k) (hu_deriv N s hs).fst x
      rwa [galerkinRhs_apply, trigEval_trigCoeffVec_eq_trigProj] at hd
  have hZ_kt : ∀ N k, ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ iteratedDeriv k (Z N r) x)
      (iteratedDeriv k (trigProj N (symmG wSrc α K s (W N s) (Z N s))) x) (Icc a b) s :=
    fun N k s hs x ↦ by
      have hd := hasDerivWithinAt_iteratedDeriv_trigEval (k := k) (hu_deriv N s hs).snd x
      rwa [galerkinRhs_apply, trigEval_trigCoeffVec_eq_trigProj] at hd
  have hW_t : ∀ N, ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ W N r x)
      (trigProj N (symmF wSrc α K s (W N s) (Z N s)) x) (Icc a b) s := fun N s hs x ↦ by
    simpa only [iteratedDeriv_zero] using hW_kt N 0 s hs x
  have hZ_t : ∀ N, ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ Z N r x)
      (trigProj N (symmG wSrc α K s (W N s) (Z N s)) x) (Icc a b) s := fun N s hs x ↦ by
    simpa only [iteratedDeriv_zero] using hZ_kt N 0 s hs x
  obtain ⟨C_rhs, hC_rhs_pos, hrhs⟩ := symm_rhs_deriv_l2_bound hα₀ hα₁ hK₀ hK₁
  have hgrad_bd : ∀ N, ∀ s ∈ Icc a b, ∀ x,
      |deriv (W N s) x| ≤ 3 * Real.sqrt (3 * M₅_max) ∧
      |deriv (Z N s) x| ≤ 3 * Real.sqrt (3 * M₅_max) := fun N s hs x ↦ by
    have hh2 : symmH2Sq (W N s) (Z N s) ≤ 3 * M₅_max :=
      (symmH2Sq_le_three_mul_symmH5Sq (hW_per N s) (hZ_per N s) ((hW_inf N s).of_le le_top)
        ((hZ_inf N s).of_le le_top)).trans (mul_le_mul_of_nonneg_left (hu_h5 N s hs) (by norm_num))
    have hw_bd :=
      (abs_deriv_le_three_sqrt_symmH2Sq (hW_per N s) ((hW_inf N s).of_le le_top) x).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh2) (by norm_num))
    have hz_bd := abs_deriv_le_three_sqrt_symmH2Sq (w := Z N s) (z := W N s)
      (hZ_per N s) ((hZ_inf N s).of_le le_top) x
    rw [symmH2Sq_comm] at hz_bd
    exact ⟨hw_bd, hz_bd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh2) (by norm_num))⟩
  have hFG_hm : ∀ (m : ℕ) (hm : m ≤ 3), ∀ N, ∀ s ∈ Icc a b,
      periodicHmSq m (symmF wSrc α K s (W N s) (Z N s)) ≤ 2 * C_rhs * (1 + M₅_max) ^ 4 ∧
      periodicHmSq m (symmG wSrc α K s (W N s) (Z N s)) ≤ 2 * C_rhs * (1 + M₅_max) ^ 4 := by
    intro m hm N s hs
    have h0 := hrhs (ha.trans hs.1) (hwSrc s (ha.trans hs.1)) (hW_per N s) (hZ_per N s)
      ((hW_inf N s).of_le le_top) ((hZ_inf N s).of_le le_top) 0 (by norm_num)
    have h1 := hrhs (ha.trans hs.1) (hwSrc s (ha.trans hs.1)) (hW_per N s) (hZ_per N s)
      ((hW_inf N s).of_le le_top) ((hZ_inf N s).of_le le_top) m hm
    simp only [iteratedDeriv_zero] at h0
    have hH5 := hu_h5 N s hs; rw [symmH5Sq_apply] at hH5
    have hE4 : (1 + periodicHmSq 5 (W N s) + periodicHmSq 5 (Z N s)) ^ 4 ≤ (1 + M₅_max) ^ 4 :=
      pow_le_pow_left₀ (by linarith [zero_le_periodicHmSq 5 (W N s),
        zero_le_periodicHmSq 5 (Z N s)]) (by linarith) 4
    have h0_le := h0.trans (mul_le_mul_of_nonneg_left hE4 hC_rhs_pos.le)
    have h1_le := h1.trans (mul_le_mul_of_nonneg_left hE4 hC_rhs_pos.le)
    rw [periodicHmSq_eq_of_contDiff m (periodic_symmF wSrc α K s (hW_per N s) (hZ_per N s))
        (contDiff_symmF m wSrc α hKlt s ((hW_inf N s).of_le le_top) ((hZ_inf N s).of_le le_top)),
      periodicHmSq_eq_of_contDiff m (periodic_symmG wSrc α K s (hW_per N s) (hZ_per N s))
        (contDiff_symmG m wSrc α hKlt s ((hW_inf N s).of_le le_top) ((hZ_inf N s).of_le le_top)),
      ← periodicL2Sq_apply, ← periodicL2Sq_apply, ← periodicL2Sq_apply, ← periodicL2Sq_apply]
    exact ⟨by linarith [periodicL2Sq_nonneg (symmG wSrc α K s (W N s) (Z N s)),
        periodicL2Sq_nonneg (iteratedDeriv m (symmG wSrc α K s (W N s) (Z N s)))],
      by linarith [periodicL2Sq_nonneg (symmF wSrc α K s (W N s) (Z N s)),
        periodicL2Sq_nonneg (iteratedDeriv m (symmF wSrc α K s (W N s) (Z N s)))]⟩
  have hcauchy_tot := galerkin_cauchy_l2 hα₀ hα₁ hK₀ hK₁ hKlt ha hab hM₅_nn hwSrc_c hwSrc hw₀ hz₀
    hC_rhs_pos hW_per hZ_per hW_inf hZ_inf hW_cont hZ_cont hdW_cont hdZ_cont
    hW_t hZ_t (fun N ↦ by dsimp [W]; rw [hu_init N, trigEval_trigCoeffVec_eq_trigProj])
    (fun N ↦ by dsimp [Z]; rw [hu_init N, trigEval_trigCoeffVec_eq_trigProj])
    hgrad_bd (hFG_hm 1 (by norm_num))
  obtain ⟨w, hw_sob, hw_lim⟩ := exists_limit_isPeriodicSobolev_five_of_galerkin_cauchy (M := M₅_max)
    hab (fun N t _ ↦ hW_per N t) (fun N t _ ↦ (hW_inf N t).of_le le_top) hW_cont
    (fun N t ht ↦ by
      have h := hu_h5 N t ht; rw [symmH5Sq_apply] at h; linarith [zero_le_periodicHmSq 5 (Z N t)])
    (fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := hcauchy_tot ε hε
      exact ⟨N₀, fun m hm n hn t ht ↦ lt_of_le_of_lt (le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _))
        (hN₀ m hm n hn t ht)⟩)
  obtain ⟨z, hz_sob, hz_lim⟩ := exists_limit_isPeriodicSobolev_five_of_galerkin_cauchy (M := M₅_max)
    hab (fun N t _ ↦ hZ_per N t) (fun N t _ ↦ (hZ_inf N t).of_le le_top) hZ_cont
    (fun N t ht ↦ by
      have h := hu_h5 N t ht; rw [symmH5Sq_apply] at h; linarith [zero_le_periodicHmSq 5 (W N t)])
    (fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := hcauchy_tot ε hε
      exact ⟨N₀, fun m hm n hn t ht ↦ lt_of_le_of_lt (le_add_of_nonneg_left
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _))
        (hN₀ m hm n hn t ht)⟩)
  have hab_a : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hw_init : w a = w₀ := by
    ext x
    have h1 : Tendsto (fun N ↦ W N a x) atTop (nhds (w a x)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := (hw_lim 0 (Nat.zero_le 3)).2 ε hε
        exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN a hab_a x⟩
    have h2 : Tendsto (fun N ↦ W N a x) atTop (nhds (w₀ x)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := uniform_iteratedDeriv_trigProj_of_isPeriodicSobolev_five hw₀
          (Nat.zero_le 3) hε
        refine ⟨N₀, fun N hN ↦ ?_⟩
        dsimp only [W]; rw [hu_init N, trigEval_trigCoeffVec_eq_trigProj]
        simpa [Real.dist_eq] using hN₀ N hN x
    exact tendsto_nhds_unique h1 h2
  have hz_init : z a = z₀ := by
    ext x
    have h1 : Tendsto (fun N ↦ Z N a x) atTop (nhds (z a x)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := (hz_lim 0 (Nat.zero_le 3)).2 ε hε
        exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN a hab_a x⟩
    have h2 : Tendsto (fun N ↦ Z N a x) atTop (nhds (z₀ x)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := uniform_iteratedDeriv_trigProj_of_isPeriodicSobolev_five hz₀
          (Nat.zero_le 3) hε
        refine ⟨N₀, fun N hN ↦ ?_⟩
        dsimp only [Z]; rw [hu_init N, trigEval_trigCoeffVec_eq_trigProj]
        simpa [Real.dist_eq] using hN₀ N hN x
    exact tendsto_nhds_unique h1 h2
  have h_h5_lim : ∀ t ∈ Icc a b, ∀ B : ℝ,
      (∃ N₀ : ℕ, ∀ N ≥ N₀, symmH5Sq (trigEval N (u N t).1) (trigEval N (u N t).2) ≤ B) →
      symmH5Sq (w t) (z t) ≤ B :=
    galerkin_h5_lim hW_per hZ_per hW_inf hZ_inf
      (fun t ht ↦ (hw_sob t ht).1) (fun t ht ↦ (hz_sob t ht).1)
      (hw_lim 0 (Nat.zero_le 3)).2 (hz_lim 0 (Nat.zero_le 3)).2
  have h_h2_lim : ∀ t ∈ Icc a b, symmH2Sq (w t) (z t) ≤
      sSup (Set.range fun N : ℕ ↦ symmH2Sq (trigEval N (u N t).1) (trigEval N (u N t).2)) :=
    galerkin_h2_lim hW_per hZ_per hW_inf hZ_inf hu_h5
      (fun t ht ↦ (hw_sob t ht).2.2) (fun t ht ↦ (hz_sob t ht).2.2)
      (fun k hk ↦ (hw_lim k hk).2) (fun k hk ↦ (hz_lim k hk).2)
  have h_h2_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc a b,
      symmH2Sq (trigEval N (u N t).1) (trigEval N (u N t).2) ≤ symmH2Sq (w t) (z t) + ε :=
    galerkin_h2_unif hW_inf hZ_inf hw_sob hz_sob
      (fun k hk ↦ (hw_lim k hk).2) (fun k hk ↦ (hz_lim k hk).2) hM₅_nn
  have h_deriv_sol : ∀ k ≤ 2, ∀ t ∈ Icc a b, ∀ x : ℝ,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (w s) x)
        (iteratedDeriv k (symmF wSrc α K t (w t) (z t)) x) (Icc a b) t ∧
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (z s) x)
        (iteratedDeriv k (symmG wSrc α K t (w t) (z t)) x) (Icc a b) t :=
    galerkin_deriv_sol hKlt ha hab (by positivity : 0 ≤ 2 * C_rhs * (1 + M₅_max) ^ 4)
      hwSrc_c hW_per hZ_per hW_inf hZ_inf hW_cont hdW_cont hdZ_cont hW_kt hZ_kt
      (hFG_hm 3 le_rfl) (fun s hs ↦ (hw_sob s hs).2.2) (fun s hs ↦ (hz_sob s hs).2.2)
      hw_lim hz_lim
  refine ⟨w, z, hw_init, hz_init, ?_, h_h5_lim, h_h2_lim, h_h2_unif⟩
  rw [isC3SymmEulerSolOn_iff, isSymmEulerSolutionOn_iff]
  refine ⟨⟨fun t ht ↦ ⟨((isPeriodicSobolev_iff 5 (w t)).mp (hw_sob t ht).1).2.1,
        ((isPeriodicSobolev_iff 5 (z t)).mp (hz_sob t ht).1).2.1⟩, fun t ht x ↦ ?_⟩,
    fun t ht ↦ ⟨(hw_sob t ht).1, (hz_sob t ht).1, (hw_sob t ht).2.2, (hz_sob t ht).2.2⟩,
    fun k hk ↦ ⟨(hw_lim k hk).1, (hz_lim k hk).1⟩, h_deriv_sol⟩
  simpa only [iteratedDeriv_zero, symmF_apply, symmG_apply] using
    h_deriv_sol 0 (Nat.zero_le 2) t ht x

/-! ### 2. Small-Data `[1, T₀]`, Local Existence, Tame `H⁵` Continuation, and Gluing -/

/-- Small-data finite-time existence on `[1, T₀]` for `IsC3SymmEulerSolOn`. -/
theorem symm_exists_on_Icc_small_h2 {α K T₀ δ_target : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hT₀ : 1 ≤ T₀) (hδ₀ : 0 < δ_target) (hδ₁ : δ_target ≤ 1) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ {wSrc : ℝ → ℝ}, ContinuousOn wSrc (Ici 1) →
      (∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) →
      ∀ {w₀ z₀ : ℝ → ℝ}, IsPeriodicSobolev 5 w₀ → IsPeriodicSobolev 5 z₀ →
      symmH2Sq w₀ z₀ ≤ η₁ ^ 2 →
      ∃ w z : ℝ → ℝ → ℝ, w 1 = w₀ ∧ z 1 = z₀ ∧
        IsC3SymmEulerSolOn wSrc α K (Icc 1 T₀) w z ∧
        (∀ t ∈ Icc 1 T₀, symmH2Sq (w t) (z t) ≤ δ_target ^ 2) := by
  obtain ⟨η₁, C_tame, hη₁, hC_tame, hgal⟩ :=
    galerkin_exists_small_h2 hα₀ hα₁ hK₀ hK₁ hT₀ hδ₀ hδ₁
  refine ⟨η₁, hη₁, fun {wSrc} hwSrc_c hwSrc {w₀ z₀} hw₀ hz₀ hH2₀ ↦ ?_⟩
  choose u hu_init hu_deriv hu_h2 hu_h5 using hgal hwSrc_c hwSrc hw₀ hz₀ hH2₀
  set M₅_max : ℝ := (symmH5Sq w₀ z₀ + 1) * Real.exp (C_tame * 32 * (T₀ - 1))
  have hM₅ : ∀ N : ℕ, ∀ t ∈ Icc 1 T₀,
      symmH5Sq (trigEval N (u N t).1) (trigEval N (u N t).2) ≤ M₅_max := fun N t ht ↦ by
    linarith [hu_h5 N t ht]
  obtain ⟨w, z, hw1, hz1, hsol, _, hh2_sup, _⟩ :=
    galerkin_cauchy_and_limit hα₀ hα₁ hK₀ hK₁ le_rfl hT₀ hwSrc_c hwSrc hw₀ hz₀ u hu_init
      hu_deriv hM₅
  refine ⟨w, z, hw1, hz1, hsol, fun t ht ↦ ?_⟩
  exact (hh2_sup t ht).trans (csSup_le (Set.range_nonempty _) fun _ ⟨N, hN⟩ ↦ hN ▸ hu_h2 N t ht)

/-- Local existence on `Icc t₀ b` (`1 ≤ t₀ ≤ b ≤ t₀ + 1/(C_loc (M₅ + 1)³)`) from `H⁵` data. -/
theorem symm_local_existence_on_Icc {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) :
    ∃ C_loc : ℝ, 0 < C_loc ∧ ∀ {wSrc : ℝ → ℝ}, ContinuousOn wSrc (Ici 1) →
      (∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) →
      ∀ {t₀ b M₅ : ℝ}, 1 ≤ t₀ → t₀ ≤ b → 0 ≤ M₅ → b ≤ t₀ + 1 / (C_loc * (M₅ + 1) ^ 3) →
      ∀ {w₀ z₀ : ℝ → ℝ}, IsPeriodicSobolev 5 w₀ → IsPeriodicSobolev 5 z₀ →
      symmH5Sq w₀ z₀ ≤ M₅ →
      ∃ w z : ℝ → ℝ → ℝ, w t₀ = w₀ ∧ z t₀ = z₀ ∧
        IsC3SymmEulerSolOn wSrc α K (Icc t₀ b) w z ∧
        (∀ t ∈ Icc t₀ b, symmH5Sq (w t) (z t) ≤ 2 * (M₅ + 1)) := by
  obtain ⟨C_loc, hC_loc, hgal⟩ := galerkin_exists_superlinear hα₀ hα₁ hK₀ hK₁
  refine ⟨C_loc, hC_loc, fun {wSrc} hwSrc_c hwSrc {t₀ b M₅} ht₀ htb hM₅ hb_le
      {w₀ z₀} hw₀ hz₀ hH5 ↦ ?_⟩
  choose u hu_init hu_deriv hu_h5 using hgal hwSrc_c hwSrc ht₀ htb hM₅ hb_le hw₀ hz₀ hH5
  obtain ⟨w, z, hwt0, hzt0, hsol, hh5_lim, _, _⟩ :=
    galerkin_cauchy_and_limit (M₅_max := 2 * (M₅ + 1))
      hα₀ hα₁ hK₀ hK₁ ht₀ htb hwSrc_c hwSrc hw₀ hz₀ u hu_init
      hu_deriv (fun N t ht ↦ by linarith [hu_h5 N t ht])
  exact ⟨w, z, hwt0, hzt0, hsol, fun t ht ↦ hh5_lim t ht _ ⟨0,
    fun N _ ↦ by linarith [hu_h5 N t ht]⟩⟩

/-- Tame `H⁵` continuation bound on `Icc a b` for any `IsC3SymmEulerSolOn` solution obeying a
uniform `H²` bound `symmH2Sq (w t) (z t) ≤ M₂ ^ 2`. -/
theorem symm_continue_on_Icc_of_h2_bound {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) :
    ∃ C_tame : ℝ, 0 < C_tame ∧ ∀ {wSrc : ℝ → ℝ}, ContinuousOn wSrc (Ici 1) →
      (∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) →
      ∀ {a b M₂ : ℝ}, 1 ≤ a → a ≤ b → 0 ≤ M₂ → ∀ {w z : ℝ → ℝ → ℝ},
      IsC3SymmEulerSolOn wSrc α K (Icc a b) w z →
      (∀ t ∈ Icc a b, symmH2Sq (w t) (z t) ≤ M₂ ^ 2) →
      ∀ t ∈ Icc a b, symmH5Sq (w t) (z t) + 1 ≤
        (symmH5Sq (w a) (z a) + 1) * Real.exp (C_tame * (1 + M₂) ^ 5 * (t - a)) := by
  have hKlt : K < 1 := by linarith
  obtain ⟨C_tame, hC_tame, htame⟩ := galerkin_tame_h5_bound_of_h2_bound hα₀ hα₁ hK₀ hK₁
  obtain ⟨C_sup, hC_sup_pos, hsup⟩ := symm_superlinear_h5_energy_inner_bound hα₀ hα₁ hK₀ hK₁
  refine ⟨C_tame, hC_tame, fun {wSrc} hwSrc_c hwSrc {a b M₂} ha hab hM₂ {w z} hsol hh2 ↦ ?_⟩
  set R_h5 : ℝ := (symmH5Sq (w a) (z a) + 1) * Real.exp (C_tame * (1 + M₂) ^ 5 * (b - a)) + 1
  have hR_pos : 0 < R_h5 := by
    have := mul_nonneg (by linarith [symmH5Sq_nonneg (w a) (z a)] : 0 ≤ symmH5Sq (w a) (z a) + 1)
      (Real.exp_pos (C_tame * (1 + M₂) ^ 5 * (b - a))).le
    linarith
  set τ_step : ℝ := 1 / (8 * C_sup * (R_h5 + 1) ^ 3)
  have hτ_pos : 0 < τ_step := by positivity
  let GoodT : ℝ → Prop := fun T ↦ a ≤ T ∧ T ≤ b ∧
    ∀ t ∈ Icc a T, symmH5Sq (w t) (z t) + 1 ≤
      (symmH5Sq (w a) (z a) + 1) * Real.exp (C_tame * (1 + M₂) ^ 5 * (t - a))
  have hGood_step : ∀ {t₀ t₁ : ℝ}, a ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ b → t₁ - t₀ ≤ τ_step →
      GoodT t₀ → GoodT t₁ := by
    intro t₀ t₁ hat0 ht01 ht1b hstep ht0_good
    have ht0_mem : t₀ ∈ Icc a b := ⟨hat0, ht01.trans ht1b⟩
    have hH5_t0_add : symmH5Sq (w t₀) (z t₀) + 1 ≤ R_h5 := by
      have h1 := ht0_good.2.2 t₀ ⟨hat0, le_rfl⟩
      have hexp : Real.exp (C_tame * (1 + M₂) ^ 5 * (t₀ - a)) ≤
          Real.exp (C_tame * (1 + M₂) ^ 5 * (b - a)) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith [ht01.trans ht1b]) (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hexp
        (by linarith [symmH5Sq_nonneg (w a) (z a)] : 0 ≤ symmH5Sq (w a) (z a) + 1)
      linarith
    rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol with ⟨_, hsob, _, _⟩
    have hw0_sob := (hsob t₀ ht0_mem).1
    have hz0_sob := (hsob t₀ ht0_mem).2.1
    set R_cut : ℝ := 2 * (R_h5 + 1)
    have hR_cut_pos : 0 < R_cut := by positivity
    have hgal_step : ∀ N : ℕ, ∃ u : ℝ →
        EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)),
        u t₀ = (trigCoeffVec N (w t₀), trigCoeffVec N (z t₀)) ∧
        (∀ s ∈ Icc t₀ t₁, HasDerivWithinAt u (galerkinRhs wSrc α K N s (u s)) (Icc t₀ t₁) s) ∧
        (∀ s ∈ Icc t₀ t₁, symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2) + 1 ≤ R_cut) := by
      intro N
      obtain ⟨u, hu₀, hu_d⟩ := galerkinCut_ode_exists hα₀ hα₁ hK₀ hK₁ hR_cut_pos (ha.trans hat0)
        ht01 hwSrc_c hwSrc N (trigCoeffVec N (w t₀), trigCoeffVec N (z t₀))
      let E : ℝ → ℝ := fun s ↦ symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2) + 1
      have hE_bd : ∀ s ∈ Icc t₀ t₁, E s ≤ R_cut := by
        refine riccati_quartic_hasDerivWithinAt_Icc (C := 2 * C_sup) (M := R_h5 + 1) (E := E)
          (by positivity) (by linarith) ?_ (fun s _ ↦ by
            have hnn := symmH5Sq_nonneg (trigEval N (u s).1) (trigEval N (u s).2)
            change 1 ≤ symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2) + 1; linarith)
          (fun s hs ↦ (hasDerivWithinAt_symmH5Sq_galerkin hKlt
            (by simpa only [galerkinCutRhs_apply] using hu_d s hs)).add_const 1)
          (fun s hs ↦ ?_) ?_
        · dsimp only [E]
          rw [hu₀, trigEval_trigCoeffVec_eq_trigProj, trigEval_trigCoeffVec_eq_trigProj]
          linarith [symmH5Sq_trigProj_le N hw0_sob hz0_sob]
        · have hinner := hsup ((ha.trans hat0).trans hs.1) (hwSrc s ((ha.trans hat0).trans hs.1))
            (periodic_trigEval N (u s).1) (periodic_trigEval N (u s).2)
            ((contDiff_trigEval N (u s).1).of_le le_top)
              ((contDiff_trigEval N (u s).2).of_le le_top)
          have hcut_nn := galerkinCut_nonneg R_cut (u s)
          have hcut_le := galerkinCut_le_one R_cut (u s)
          have hrhs_nn : 0 ≤
            C_sup * (symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2) + 1) ^ 4 := by
            have := symmH5Sq_nonneg (trigEval N (u s).1) (trigEval N (u s).2); positivity
          have h1 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤
            2 * galerkinCut R_cut (u s))
          have h2 := mul_le_mul_of_nonneg_right
            (by linarith : 2 * galerkinCut R_cut (u s) ≤ 2 * 1) hrhs_nn
          change 2 * galerkinCut R_cut (u s) * _ ≤
            2 * C_sup * (symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2) + 1) ^ 4
          linarith
        · calc 3 * (2 * C_sup) * (t₁ - t₀) * (R_h5 + 1) ^ 3
              ≤ 3 * (2 * C_sup) * (1 / (8 * C_sup * (R_h5 + 1) ^ 3)) * (R_h5 + 1) ^ 3 := by
                have hnn : 0 ≤ (R_h5 + 1) ^ 3 := by positivity
                nlinarith [mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 3 * (2 * C_sup))]
            _ = 3 / 4 := by field_simp [hC_sup_pos.ne', (by positivity : (R_h5 + 1) ^ 3 ≠ 0)]; ring
            _ ≤ 7 / 8 := by norm_num
      refine ⟨u, hu₀, fun s hs ↦ ?_, hE_bd⟩
      have hEs : symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2) ≤ R_cut := by
        have h1 := hE_bd s hs; dsimp only [E] at h1; linarith
      have hcut1 : galerkinCut R_cut (u s) = 1 :=
        galerkinCut_eq_one_of_le hR_cut_pos ((norm_sq_add_le_symmH5Sq N (u s)).trans hEs)
      simpa only [galerkinCutRhs_apply, hcut1, one_smul] using hu_d s hs
    choose u hu_init hu_deriv hu_h5 using hgal_step
    obtain ⟨w_loc, z_loc, hwl0, hzl0, hsol_loc, hh5_lim, _, hh2_unif⟩ :=
      galerkin_cauchy_and_limit (M₅_max := R_cut) hα₀ hα₁ hK₀ hK₁ (ha.trans hat0) ht01 hwSrc_c
        hwSrc hw0_sob hz0_sob u hu_init hu_deriv (fun N s hs ↦ by linarith [hu_h5 N s hs])
    have hsub_01 : Icc t₀ t₁ ⊆ Icc a b := fun s hs ↦ ⟨hat0.trans hs.1, hs.2.trans ht1b⟩
    have hagree := symm_uniqueness_on_Icc hα₀ hα₁ hK₀ hK₁ (ha.trans hat0) ht01 hwSrc_c hwSrc
      (isC3SymmEulerSolOn_mono hsol hsub_01) hsol_loc hwl0.symm hzl0.symm
    have hh2_loc : ∀ s ∈ Icc t₀ t₁, symmH2Sq (w_loc s) (z_loc s) ≤ M₂ ^ 2 := fun s hs ↦ by
      rw [← (hagree s hs).1, ← (hagree s hs).2]
      exact hh2 s (hsub_01 hs)
    have htame_step : ∀ s ∈ Icc t₀ t₁, symmH5Sq (w_loc s) (z_loc s) + 1 ≤
        (symmH5Sq (w t₀) (z t₀) + 1) * Real.exp (C_tame * (1 + M₂) ^ 5 * (s - t₀)) := by
      intro s hs
      have h_eps : ∀ δ > 0, symmH5Sq (w_loc s) (z_loc s) + 1 ≤
          (symmH5Sq (w t₀) (z t₀) + 1) * Real.exp (C_tame * (1 + (M₂ + δ)) ^ 5 * (s - t₀)) := by
        intro δ hδ
        have hM₂δ_nn : 0 ≤ M₂ + δ := by linarith
        have hδ2_le : M₂ ^ 2 + δ ^ 2 ≤ (M₂ + δ) ^ 2 := by nlinarith
        obtain ⟨N₀, hN₀⟩ := hh2_unif (δ ^ 2) (sq_pos_of_pos hδ)
        have h_exp_pos : 0 ≤ Real.exp (C_tame * (1 + (M₂ + δ)) ^ 5 * (s - t₀)) := Real.exp_nonneg _
        have h_allN : ∀ N ≥ N₀, symmH5Sq (trigEval N (u N s).1) (trigEval N (u N s).2) ≤
            (symmH5Sq (w t₀) (z t₀) + 1) *
              Real.exp (C_tame * (1 + (M₂ + δ)) ^ 5 * (s - t₀)) - 1 := by
          intro N hN
          have h_tN := htame (fun r hr ↦ hwSrc r hr) (ha.trans hat0) ht01 hM₂δ_nn
            (hu_deriv N) (fun r hr ↦ (hN₀ N hN r hr).trans (by linarith [hh2_loc r hr])) s hs
          rw [hu_init N, trigEval_trigCoeffVec_eq_trigProj,
            trigEval_trigCoeffVec_eq_trigProj] at h_tN
          have h_iN : symmH5Sq (trigProj N (w t₀)) (trigProj N (z t₀)) + 1 ≤
              symmH5Sq (w t₀) (z t₀) + 1 := by linarith [symmH5Sq_trigProj_le N hw0_sob hz0_sob]
          have := mul_le_mul_of_nonneg_right h_iN h_exp_pos
          linarith
        linarith [hh5_lim s hs _ ⟨N₀, h_allN⟩]
      have htend : Tendsto (fun δ : ℝ ↦ (symmH5Sq (w t₀) (z t₀) + 1) *
            Real.exp (C_tame * (1 + (M₂ + δ)) ^ 5 * (s - t₀))) (nhdsWithin 0 (Ioi 0))
          (nhds ((symmH5Sq (w t₀) (z t₀) + 1) * Real.exp (C_tame * (1 + M₂) ^ 5 * (s - t₀)))) := by
        have hcont : Continuous (fun δ : ℝ ↦ (symmH5Sq (w t₀) (z t₀) + 1) *
            Real.exp (C_tame * (1 + (M₂ + δ)) ^ 5 * (s - t₀))) :=
          continuous_const.mul (Real.continuous_exp.comp
            ((continuous_const.mul ((continuous_const.add
              (continuous_const.add continuous_id)).pow 5)).mul continuous_const))
        have h0_eq : (symmH5Sq (w t₀) (z t₀) + 1) *
            Real.exp (C_tame * (1 + (M₂ + 0)) ^ 5 * (s - t₀)) =
            (symmH5Sq (w t₀) (z t₀) + 1) * Real.exp (C_tame * (1 + M₂) ^ 5 * (s - t₀)) := by simp
        rw [← h0_eq]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ h_eps δ hδ)
    refine ⟨hat0.trans ht01, ht1b, fun s hs ↦ ?_⟩
    rcases le_or_gt s t₀ with hst0 | ht0s
    · exact ht0_good.2.2 s ⟨hs.1, hst0⟩
    · have hs01 : s ∈ Icc t₀ t₁ := ⟨ht0s.le, hs.2⟩
      rw [(hagree s hs01).1, (hagree s hs01).2]
      have h1 := htame_step s hs01
      have h2 := ht0_good.2.2 t₀ ⟨hat0, le_rfl⟩
      have hexp_pos : 0 ≤ Real.exp (C_tame * (1 + M₂) ^ 5 * (s - t₀)) := Real.exp_nonneg _
      have hmul := mul_le_mul_of_nonneg_right h2 hexp_pos
      calc symmH5Sq (w_loc s) (z_loc s) + 1
          ≤ (symmH5Sq (w t₀) (z t₀) + 1) * Real.exp (C_tame * (1 + M₂) ^ 5 * (s - t₀)) := h1
        _ ≤ ((symmH5Sq (w a) (z a) + 1) * Real.exp (C_tame * (1 + M₂) ^ 5 * (t₀ - a))) *
              Real.exp (C_tame * (1 + M₂) ^ 5 * (s - t₀)) := hmul
        _ = (symmH5Sq (w a) (z a) + 1) * Real.exp (C_tame * (1 + M₂) ^ 5 * (s - a)) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hGood_all : ∀ T ∈ Icc a b, GoodT T := by
    by_contra hnot
    push Not at hnot
    obtain ⟨T_fail, hTf_mem, hno⟩ := hnot
    let S_good : Set ℝ := {T : ℝ | a ≤ T ∧ T ≤ T_fail ∧ GoodT T}
    have hGood_a : GoodT a := ⟨le_rfl, hab, fun t ht ↦ by
      have heq : t = a := le_antisymm ht.2 ht.1; subst heq; simp⟩
    have hS_ne : S_good.Nonempty := ⟨a, le_rfl, hTf_mem.1, hGood_a⟩
    have hS_bdd : BddAbove S_good := ⟨T_fail, fun _ hT ↦ hT.2.1⟩
    set T_star : ℝ := sSup S_good
    have ha_star : a ≤ T_star := le_csSup hS_bdd ⟨le_rfl, hTf_mem.1, hGood_a⟩
    have hstar_Tf : T_star ≤ T_fail := csSup_le hS_ne fun _ hT ↦ hT.2.1
    have hGood_star : GoodT T_star := by
      rcases eq_or_lt_of_le ha_star with h_eq | h_lt
      · rw [← h_eq]; exact hGood_a
      · set t₀ : ℝ := max a (T_star - τ_step / 2)
        have ht₀_lt : t₀ < T_star := max_lt h_lt (by linarith)
        obtain ⟨T₂, hT₂_mem, ht₀_lt_T₂⟩ := exists_lt_of_lt_csSup hS_ne ht₀_lt
        have ht₀_good : GoodT t₀ := ⟨le_max_left _ _, ht₀_lt_T₂.le.trans hT₂_mem.2.2.2.1,
          fun t ht ↦ hT₂_mem.2.2.2.2 t ⟨ht.1, ht.2.trans ht₀_lt_T₂.le⟩⟩
        exact hGood_step (le_max_left _ _) ht₀_lt.le (hstar_Tf.trans hTf_mem.2)
          (by have : T_star - τ_step / 2 ≤ t₀ := le_max_right _ _; linarith) ht₀_good
    rcases eq_or_lt_of_le hstar_Tf with h_eq | h_lt
    · rw [h_eq] at hGood_star; exact hno hGood_star
    · set t₁ : ℝ := min T_fail (T_star + τ_step / 2)
      have ht₁_good : GoodT t₁ := hGood_step ha_star (le_min h_lt.le (by linarith))
        ((min_le_left _ _).trans hTf_mem.2)
        (by have hmr := min_le_right T_fail (T_star + τ_step / 2); linarith)
        hGood_star
      have hmem : t₁ ∈ S_good :=
        ⟨ha_star.trans (le_min h_lt.le (by linarith)), min_le_left _ _, ht₁_good⟩
      have hlt_sSup : T_star < t₁ := lt_min h_lt (by linarith)
      linarith [le_csSup hS_bdd hmem]
  exact fun t ht ↦ (hGood_all b ⟨hab, le_rfl⟩).2.2 t ht

/-- Gluing two `IsC3SymmEulerSolOn` solutions matching at the junction time `m`
(`1 ≤ a ≤ m ≤ b`). -/
theorem symm_glue_on_Icc {wSrc : ℝ → ℝ} {α K a m b : ℝ}
    (ha : a ≤ m) (hb : m ≤ b) {w₁ z₁ w₂ z₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsC3SymmEulerSolOn wSrc α K (Icc a m) w₁ z₁)
    (hsol₂ : IsC3SymmEulerSolOn wSrc α K (Icc m b) w₂ z₂)
    (hw_eq : w₁ m = w₂ m) (hz_eq : z₁ m = z₂ m) :
    ∃ w z : ℝ → ℝ → ℝ,
      (∀ t ∈ Icc a m, w t = w₁ t ∧ z t = z₁ t) ∧
      (∀ t ∈ Icc m b, w t = w₂ t ∧ z t = z₂ t) ∧
      IsC3SymmEulerSolOn wSrc α K (Icc a b) w z := by
  classical
  let w : ℝ → ℝ → ℝ := fun t ↦ if t ≤ m then w₁ t else w₂ t
  let z : ℝ → ℝ → ℝ := fun t ↦ if t ≤ m then z₁ t else z₂ t
  have hagree1 : ∀ t ∈ Icc a m, w t = w₁ t ∧ z t = z₁ t := fun t ht ↦ by
    simp [w, z, ht.2]
  have hagree2 : ∀ t ∈ Icc m b, w t = w₂ t ∧ z t = z₂ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [w, z, hw_eq, hz_eq]
    · simp [w, z, not_le.mpr hlt]
  rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol₁ with ⟨hb₁, hsob₁, hc₁, hd₁⟩
  rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol₂ with ⟨hb₂, hsob₂, hc₂, hd₂⟩
  rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hb₁ with ⟨hper₁, heq₁⟩
  rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hb₂ with ⟨hper₂, heq₂⟩
  have hunion : Icc a m ∪ Icc m b = Icc a b := Icc_union_Icc_eq_Icc ha hb
  have hderiv_union : ∀ (φ φ' : ℝ → ℝ → ℝ)
      (h1 : ∀ t ∈ Icc a m, ∀ x, HasDerivWithinAt (fun s ↦ φ s x) (φ' t x) (Icc a m) t)
      (h2 : ∀ t ∈ Icc m b, ∀ x, HasDerivWithinAt (fun s ↦ φ s x) (φ' t x) (Icc m b) t),
      ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s ↦ φ s x) (φ' t x) (Icc a b) t := by
    intro φ φ' h1 h2 t ht x
    rw [← hunion] at ht ⊢
    rcases ht with htm | htm
    · rcases lt_or_eq_of_le htm.2 with hlt | h_eq
      · have hnhds : Icc a m ∈ nhdsWithin t (Icc a m ∪ Icc m b) := by
          rw [hunion]
          rcases eq_or_lt_of_le htm.1 with h_eqa | hal
          · exact mem_nhdsWithin.mpr ⟨Ioo (a - 1) m, isOpen_Ioo, ⟨by linarith, by linarith⟩,
              fun s hs ↦ ⟨hs.2.1, hs.1.2.le⟩⟩
          · exact nhdsWithin_le_nhds (Icc_mem_nhds hal hlt)
        exact (h1 t htm x).mono_of_mem_nhdsWithin hnhds
      · subst h_eq
        exact (h1 _ ⟨ha, le_rfl⟩ x).union (h2 _ ⟨le_rfl, hb⟩ x)
    · rcases lt_or_eq_of_le htm.1 with hlt | h_eq
      · have hnhds : Icc m b ∈ nhdsWithin t (Icc a m ∪ Icc m b) := by
          rw [hunion]
          rcases eq_or_lt_of_le htm.2 with h_eqb | htb
          · exact mem_nhdsWithin.mpr ⟨Ioo m (b + 1), isOpen_Ioo, ⟨by linarith, by linarith⟩,
              fun s hs ↦ ⟨hs.1.1.le, hs.2.2⟩⟩
          · exact nhdsWithin_le_nhds (Icc_mem_nhds hlt htb)
        exact (h2 t htm x).mono_of_mem_nhdsWithin hnhds
      · subst h_eq
        exact (h1 _ ⟨ha, le_rfl⟩ x).union (h2 _ ⟨le_rfl, hb⟩ x)
  have h_dk : ∀ k ≤ 2, ∀ t ∈ Icc a b, ∀ x : ℝ,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (w s) x)
        (iteratedDeriv k (symmF wSrc α K t (w t) (z t)) x) (Icc a b) t ∧
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (z s) x)
        (iteratedDeriv k (symmG wSrc α K t (w t) (z t)) x) (Icc a b) t := by
    intro k hk
    have h1F : ∀ t ∈ Icc a m, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (w s) x)
          (iteratedDeriv k (symmF wSrc α K t (w t) (z t)) x) (Icc a m) t := fun t ht x ↦ by
      rw [(hagree1 t ht).1, (hagree1 t ht).2]
      exact (hd₁ k hk t ht x).1.congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ by rw [(hagree1 s hs).1])
        (by rw [(hagree1 t ht).1])
    have h2F : ∀ t ∈ Icc m b, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (w s) x)
          (iteratedDeriv k (symmF wSrc α K t (w t) (z t)) x) (Icc m b) t := fun t ht x ↦ by
      rw [(hagree2 t ht).1, (hagree2 t ht).2]
      exact (hd₂ k hk t ht x).1.congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ by rw [(hagree2 s hs).1])
        (by rw [(hagree2 t ht).1])
    have h1G : ∀ t ∈ Icc a m, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (z s) x)
          (iteratedDeriv k (symmG wSrc α K t (w t) (z t)) x) (Icc a m) t := fun t ht x ↦ by
      rw [(hagree1 t ht).1, (hagree1 t ht).2]
      exact (hd₁ k hk t ht x).2.congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ by rw [(hagree1 s hs).2])
        (by rw [(hagree1 t ht).2])
    have h2G : ∀ t ∈ Icc m b, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (z s) x)
          (iteratedDeriv k (symmG wSrc α K t (w t) (z t)) x) (Icc m b) t := fun t ht x ↦ by
      rw [(hagree2 t ht).1, (hagree2 t ht).2]
      exact (hd₂ k hk t ht x).2.congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ by rw [(hagree2 s hs).2])
        (by rw [(hagree2 t ht).2])
    have hdF := hderiv_union (fun s x ↦ iteratedDeriv k (w s) x)
      (fun t x ↦ iteratedDeriv k (symmF wSrc α K t (w t) (z t)) x) h1F h2F
    have hdG := hderiv_union (fun s x ↦ iteratedDeriv k (z s) x)
      (fun t x ↦ iteratedDeriv k (symmG wSrc α K t (w t) (z t)) x) h1G h2G
    exact fun t ht x ↦ ⟨hdF t ht x, hdG t ht x⟩
  refine ⟨w, z, hagree1, hagree2, ?_⟩
  rw [isC3SymmEulerSolOn_iff, isSymmEulerSolutionOn_iff]
  refine ⟨⟨fun t ht ↦ ?_, fun t ht x ↦ ?_⟩, fun t ht ↦ ?_, fun k hk ↦ ⟨?_, ?_⟩, h_dk⟩
  · rw [← hunion] at ht
    rcases ht with ht | ht
    · rw [(hagree1 t ht).1, (hagree1 t ht).2]; exact hper₁ t ht
    · rw [(hagree2 t ht).1, (hagree2 t ht).2]; exact hper₂ t ht
  · simpa only [iteratedDeriv_zero, symmF_apply, symmG_apply] using
      h_dk 0 (Nat.zero_le 2) t ht x
  · rw [← hunion] at ht
    rcases ht with ht | ht
    · rw [(hagree1 t ht).1, (hagree1 t ht).2]; exact hsob₁ t ht
    · rw [(hagree2 t ht).1, (hagree2 t ht).2]; exact hsob₂ t ht
  · have h1c : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (w p.1) p.2) (Icc a m ×ˢ univ) :=
      (hc₁ k hk).1.congr fun p hp ↦ by rw [(hagree1 p.1 hp.1).1]
    have h2c : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (w p.1) p.2) (Icc m b ×ˢ univ) :=
      (hc₂ k hk).1.congr fun p hp ↦ by rw [(hagree2 p.1 hp.1).1]
    rw [← hunion, union_prod]
    exact h1c.union_of_isClosed h2c (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)
  · have h1c : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (z p.1) p.2) (Icc a m ×ˢ univ) :=
      (hc₁ k hk).2.congr fun p hp ↦ by rw [(hagree1 p.1 hp.1).2]
    have h2c : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (z p.1) p.2) (Icc m b ×ˢ univ) :=
      (hc₂ k hk).2.congr fun p hp ↦ by rw [(hagree2 p.1 hp.1).2]
    rw [← hunion, union_prod]
    exact h1c.union_of_isClosed h2c (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)

end Papers.arxiv_2405_03431
