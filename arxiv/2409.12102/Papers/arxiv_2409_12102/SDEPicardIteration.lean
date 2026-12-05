module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12102.SDEPicardBounds

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds

/-!
# Picard Limit Process and Strong Existence of Multidimensional Itô SDE Solutions

This module defines the pointwise Picard limit process `sdePicardLimit` and proves that, under
joint measurability, linear growth (`HasSDELinearGrowth`, eq. (2.11)), repaired joint
drift-diffusion Lipschitz regularity (`HasSDELipschitz`, eq. (2.12)), and square-integrable
initial data $X_0 \in L^2(\mathcal{F}_0, P)$, `sdePicardLimit` solves the multidimensional Itô
SDE $dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t$.

## Main declarations

- `sdePicardLimit`, `sdePicardLimit_def`
- `isSDESolution_sdePicardLimit`
- `sde_solution_exists`

## Source correspondence

Corresponds to `Chapter2/ch2-preliminaries.tex`
(`arXiv:2409.12102v1`, §2.4, Theorem 2.5, `\label{thm: SDE Solution Existence and Uniqueness}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

section PicardIteration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P}

/-- Pointwise limit of the Picard iterates `sdePicardIter`. -/
def sdePicardLimit (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ)
    (X₀ : Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin N) : ℝ :=
  limUnder atTop fun k ↦ sdePicardIter ℱ W P hW b σ X₀ k t ω i

/-- Definitional unfolding of `sdePicardLimit`. -/
theorem sdePicardLimit_def (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ)
    (X₀ : Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin N) :
    sdePicardLimit ℱ W P hW b σ X₀ t ω i =
      limUnder atTop fun k ↦ sdePicardIter ℱ W P hW b σ X₀ k t ω i := by rfl

section Existence

variable [IsProbabilityMeasure P]
  {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
  {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
  {X₀ : Ω → Fin N → ℝ} {C D : ℝ}

/-- **Strong existence of SDE solutions via Picard iteration**: under joint measurability, linear
growth (`HasSDELinearGrowth`), repaired Lipschitz regularity (`HasSDELipschitz`), and
$X_0 \in L^2(\mathcal{F}_0, P)$, `sdePicardLimit` is a strong `L²` solution (`IsSDESolution`). -/
theorem isSDESolution_sdePicardLimit
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (hlip : HasSDELipschitz b σ D)
    (hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P) :
    IsSDESolution ℱ W P hW b σ X₀ (sdePicardLimit ℱ W P hW b σ X₀) := by
  let X := sdePicardIter ℱ W P hW b σ X₀
  let Xlim := sdePicardLimit ℱ W P hW b σ X₀
  have hpred_lim (i : Fin N) : IsStronglyPredictable ℱ (fun t ω ↦ Xlim t ω i) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun k ↦
      (sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ k).1 i
  have hcont_lim (i : Fin N) : ∀ᵐ ω ∂P, Continuous (fun t ↦ Xlim t ω i) := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦
        (sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ k).2.1 i,
      ae_all_iff.mpr fun n : ℕ ↦
        ae_tendstoUniformlyOn_sdePicardIter (hW := hW) hW_cont hb_meas hσ_meas
          hgrowth hlip hX₀ (n : ℝ≥0) i]
      with ω hc hunif
    rw [continuous_iff_continuousAt]; intro t₀
    obtain ⟨n, hn⟩ := exists_nat_gt t₀
    have hco : ContinuousOn (fun t ↦ Xlim t ω i) (Set.Icc 0 (n : ℝ≥0)) :=
      (hunif n).continuousOn (.of_forall fun k ↦ (hc k).continuousOn)
    rw [show Set.Icc (0 : ℝ≥0) (n : ℝ≥0) = Set.Iic (n : ℝ≥0) by ext s; simp] at hco
    exact hco.continuousAt (Iic_mem_nhds hn)
  have hL2_and_tendsto (T : ℝ≥0) :
      (∃ B : ℝ, ∀ t ≤ T, ∀ i : Fin N,
        MemLp (fun ω ↦ Xlim t ω i) 2 P ∧ ∫ ω, (Xlim t ω i) ^ 2 ∂P ≤ B) ∧
      (∀ t ≤ T, ∀ i : Fin N, Tendsto (fun m ↦ eLpNorm
        (fun ω ↦ X m t ω i - Xlim t ω i) 2 P) atTop (𝓝 0)) ∧
      (∀ i : Fin N, Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 i - Xlim p.1 p.2 i) 2
        ((timeMeasure T).prod P)) atTop (𝓝 0)) := by
    set r : ℝ := Real.sqrt (picardK D M T * (T : ℝ))
    have hA_nn := picardA_nonneg (P := P) (X₀ := X₀) (C := C) (M := M) T
    have hK_nn := picardK_nonneg (D := D) (M := M) T
    let f : ℕ → ℝ := fun n ↦
      Real.sqrt (picardA P X₀ C M T) * (r ^ n / Real.sqrt (n.factorial : ℝ))
    have hsum_f : Summable f := (summable_pow_div_sqrt_factorial (Real.sqrt_nonneg _)).mul_left _
    have hstep_eLp (n : ℕ) {t : ℝ≥0} (ht : t ≤ T) (i : Fin N) :
        eLpNorm (fun ω ↦ X (n + 1) t ω i - X n t ω i) 2 P ≤ ENNReal.ofReal (f n) := by
      obtain ⟨_, _, hL2_1⟩ :=
        sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ (n + 1)
      obtain ⟨_, _, hL2_0⟩ := sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ n
      obtain ⟨_, hB1⟩ := hL2_1 T; obtain ⟨_, hB0⟩ := hL2_0 T
      have hmem : MemLp (fun ω ↦ X (n + 1) t ω i - X n t ω i) 2 P :=
        (hB1 t ht i).1.sub (hB0 t ht i).1
      have hsingle : ∫ ω, (X (n + 1) t ω i - X n t ω i) ^ 2 ∂P ≤
          picardA P X₀ C M T * (picardK D M T * (T : ℝ)) ^ n / (n.factorial : ℝ) := by
        have hsum := sdePicardIter_diff_L2_le (hW := hW) hW_cont hb_meas hσ_meas
          hgrowth hlip hX₀ n ht
        have hle_i : ∫ ω, (X (n + 1) t ω i - X n t ω i) ^ 2 ∂P ≤
            ∑ j : Fin N, ∫ ω, (X (n + 1) t ω j - X n t ω j) ^ 2 ∂P :=
          Finset.single_le_sum (f := fun j ↦ ∫ ω, (X (n + 1) t ω j - X n t ω j) ^ 2 ∂P)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hmono : (picardK D M T * (t : ℝ)) ^ n ≤ (picardK D M T * (T : ℝ)) ^ n :=
          pow_le_pow_left₀ (mul_nonneg hK_nn t.coe_nonneg)
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hK_nn) n
        exact hle_i.trans (hsum.trans (by gcongr))
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, eLpNorm_two_toReal_eq_sqrt hmem]
      refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hsingle).trans_eq ?_)
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hA_nn, sqrt_pow_eq (by positivity)]
      simp only [f, r]; ring
    have htail_eLp (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) (i : Fin N) :
        eLpNorm (fun ω ↦ X m t ω i - Xlim t ω i) 2 P ≤ ENNReal.ofReal (∑' n : ℕ, f (n + m)) := by
      have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ X m t ω i - X (m + k) t ω i) atTop
          (𝓝 (X m t ω i - Xlim t ω i)) := by
        filter_upwards [ae_tendstoUniformlyOn_sdePicardIter (hW := hW) hW_cont hb_meas hσ_meas
          hgrowth hlip hX₀ T i] with ω hω
        exact tendsto_const_nhds.sub
          ((hω.tendsto_at ⟨zero_le, ht⟩).comp
            (by simpa only [add_comm] using tendsto_add_atTop_nat m))
      have hdiff_le (k : ℕ) :
          eLpNorm (fun ω ↦ X m t ω i - X (m + k) t ω i) 2 P ≤
            ENNReal.ofReal (∑' n : ℕ, f (n + m)) := by
        have hrew : (fun ω ↦ X m t ω i - X (m + k) t ω i) =
            -(∑ n ∈ Finset.range k, fun ω ↦ X (m + n + 1) t ω i - X (m + n) t ω i) := by
          ext ω; simp only [Pi.neg_apply, Finset.sum_apply]
          induction k with
          | zero => simp
          | succ k' ih =>
            rw [Finset.sum_range_succ, neg_add, ← ih, show m + (k' + 1) = m + k' + 1 by omega]
            ring
        rw [hrew, eLpNorm_neg]
        refine (eLpNorm_sum_le one_le_two).trans
          ((Finset.sum_le_sum fun n _ ↦ hstep_eLp (m + n) ht i).trans ?_)
        rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        simp_rw [add_comm m]
        exact Summable.sum_le_tsum (Finset.range k) (fun n _ ↦ by positivity)
          ((summable_nat_add_iff m).mpr hsum_f)
      have hmeas_k (k : ℕ) : AEStronglyMeasurable (fun ω ↦ X m t ω i - X (m + k) t ω i) P := by
        obtain ⟨_, _, h1⟩ := sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ m
        obtain ⟨_, _, h2⟩ :=
          sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ (m + k)
        exact ((h1 T).choose_spec t ht i |>.1.sub
          ((h2 T).choose_spec t ht i).1).aestronglyMeasurable
      have hmeas_lim : AEStronglyMeasurable (fun ω ↦ X m t ω i - Xlim t ω i) P := by
        obtain ⟨_, _, h1⟩ := sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ m
        exact ((h1 T).choose_spec t ht i).1.aestronglyMeasurable.sub
          (((hpred_lim i).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      exact (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas_k _ hmeas_lim hae_lim).trans
        (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall hdiff_le)))
    have htail_zero : Tendsto (fun m ↦ ∑' n : ℕ, f (n + m)) atTop (𝓝 0) := by
      have hrew (m : ℕ) : (∑' n : ℕ, f (n + m)) = (∑' n : ℕ, f n) - ∑ n ∈ Finset.range m, f n := by
        linarith [Summable.sum_add_tsum_nat_add m hsum_f]
      simp_rw [hrew]
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' n : ℕ, f n)).sub hsum_f.hasSum.tendsto_sum_nat
    have htail_enn : Tendsto (fun m ↦ ENNReal.ofReal (∑' n : ℕ, f (n + m))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htail_zero
    let S : ℝ := ∑' n : ℕ, f n
    have hS_nn : 0 ≤ S := tsum_nonneg fun n ↦ by positivity
    let B : ℝ := 2 * (∑ j : Fin N, ∫ ω, (X₀ ω j) ^ 2 ∂P) + 2 * S ^ 2
    have hmem_lim (t : ℝ≥0) (ht : t ≤ T) (i : Fin N) :
        MemLp (fun ω ↦ Xlim t ω i) 2 P ∧ ∫ ω, (Xlim t ω i) ^ 2 ∂P ≤ B := by
      have h0 : eLpNorm (fun ω ↦ X₀ ω i - Xlim t ω i) 2 P ≤ ENNReal.ofReal S := by
        simpa [X, S] using htail_eLp 0 ht i
      have hdiff_lp : MemLp (fun ω ↦ X₀ ω i - Xlim t ω i) 2 P := h0.trans_lt ENNReal.ofReal_lt_top
      have hXlim_eq :
          (fun ω ↦ Xlim t ω i) = (fun ω ↦ X₀ ω i) - (fun ω ↦ X₀ ω i - Xlim t ω i) := by
        ext ω; simp
      have hlp : MemLp (fun ω ↦ Xlim t ω i) 2 P := by rw [hXlim_eq]; exact (hX₀ i).2.sub hdiff_lp
      refine ⟨hlp, ?_⟩
      have hdiff_sq : ∫ ω, (X₀ ω i - Xlim t ω i) ^ 2 ∂P ≤ S ^ 2 := by
        have hs : Real.sqrt (∫ ω, (X₀ ω i - Xlim t ω i) ^ 2 ∂P) ≤ S := by
          rw [← eLpNorm_two_toReal_eq_sqrt hdiff_lp, ← ENNReal.toReal_ofReal hS_nn]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
        rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      have hpw : ∫ ω, (Xlim t ω i) ^ 2 ∂P ≤
          2 * (∫ ω, (X₀ ω i) ^ 2 ∂P) + 2 * (∫ ω, (X₀ ω i - Xlim t ω i) ^ 2 ∂P) := by
        calc ∫ ω, (Xlim t ω i) ^ 2 ∂P
            ≤ ∫ ω, (2 * (X₀ ω i) ^ 2 + 2 * (X₀ ω i - Xlim t ω i) ^ 2) ∂P :=
              integral_mono_ae hlp.integrable_sq
                (((hX₀ i).2.integrable_sq.const_mul 2).add (hdiff_lp.integrable_sq.const_mul 2))
                (.of_forall fun ω ↦ by nlinarith [sq_nonneg (2 * X₀ ω i - Xlim t ω i)])
          _ = _ := by
              rw [integral_add ((hX₀ i).2.integrable_sq.const_mul 2)
                  (hdiff_lp.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
      have h0_le : ∫ ω, (X₀ ω i) ^ 2 ∂P ≤ ∑ j : Fin N, ∫ ω, (X₀ ω j) ^ 2 ∂P :=
        Finset.single_le_sum (f := fun j ↦ ∫ ω, (X₀ ω j) ^ 2 ∂P)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
      dsimp only [B]; linarith
    refine ⟨⟨B, hmem_lim⟩, fun t ht i ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_enn
        (fun _ ↦ zero_le) fun m ↦ htail_eLp m ht i, fun i ↦ ?_⟩
    have hprod_le (m : ℕ) :
        eLpNorm (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 i - Xlim p.1 p.2 i) 2 ((timeMeasure T).prod P) ≤
          ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m)) := by
      have hsm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 i - Xlim p.1 p.2 i)
          ((timeMeasure T).prod P) :=
        (((sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ m).1 i |>.sub
          (hpred_lim i)).mono ℱ.predictable_le_prod).aestronglyMeasurable
      have hpow2 : (eLpNorm (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 i - Xlim p.1 p.2 i) 2
            ((timeMeasure T).prod P)) ^ (2 : ℝ) ≤
          (ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m))) ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top hsm,
          ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
          ENNReal.rpow_one, lintegral_prod _ (hsm.eNorm.pow_const (2 : ℝ))]
        calc ∫⁻ t, ∫⁻ ω, ‖X m t ω i - Xlim t ω i‖ₑ ^ (2 : ℝ) ∂P ∂(timeMeasure T)
            ≤ ∫⁻ _t, (ENNReal.ofReal (∑' n : ℕ, f (n + m))) ^ (2 : ℝ) ∂(timeMeasure T) := by
              refine lintegral_mono_ae ?_
              rw [timeMeasure_eq_nnvolume_restrict]
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              obtain ⟨_, _, hL2_m⟩ :=
                sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ m
              have hsm_t : AEStronglyMeasurable (fun ω ↦ X m t ω i - Xlim t ω i) P :=
                (((hL2_m T).choose_spec t ht.2 i).1.sub (hmem_lim t ht.2 i).1).aestronglyMeasurable
              have hle2 := ENNReal.rpow_le_rpow (htail_eLp m ht.2 i) (by norm_num : (0 : ℝ) ≤ 2)
              rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num)
                  ENNReal.ofNat_ne_top hsm_t, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
                one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hle2
          _ = (ENNReal.ofReal (∑' n : ℕ, f (n + m))) ^ (2 : ℝ) * (timeMeasure T) Set.univ :=
              lintegral_const _
          _ = (ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m))) ^ (2 : ℝ) := by
              have ht_nn : 0 ≤ ∑' n : ℕ, f (n + m) := tsum_nonneg fun n ↦ by positivity
              rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_apply_univ, nnvolume_Ioc,
                tsub_zero, ← ENNReal.ofReal_coe_nnreal, ENNReal.rpow_two, ENNReal.rpow_two,
                ← ENNReal.ofReal_pow ht_nn, ← ENNReal.ofReal_pow (by positivity),
                ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, Real.sq_sqrt T.coe_nonneg,
                mul_comm (T : ℝ)]
      simpa only [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one] using ENNReal.rpow_le_rpow hpow2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hprod_t : Tendsto (fun m ↦ ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m)))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa only [mul_zero] using htail_zero.const_mul (Real.sqrt (T : ℝ)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod_t
      (fun _ ↦ zero_le) hprod_le
  obtain ⟨hbi_b_lim, hbi_σ_lim⟩ := brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth
    hpred_lim (fun T ↦ (hL2_and_tendsto T).1)
  refine isSDESolution_iff.mpr fun i ↦ isMultiItoProcess_iff.mpr ?_
  refine ⟨(hX₀ i).1, (hX₀ i).2, hpred_lim i, hcont_lim i,
    fun t ↦ ((hL2_and_tendsto t).1.choose_spec t le_rfl i).1, hbi_b_lim i, hbi_σ_lim i, fun t ↦ ?_⟩
  obtain ⟨⟨_, hL2_lim⟩, htend_pt, htend_prod⟩ := hL2_and_tendsto t
  have hcoeff_tendsto {g : ℝ≥0 → (Fin N → ℝ) → ℝ}
      (hg_pred : ∀ k, BrownianIntegrable ℱ P (fun s ω ↦ g s (X k s ω)))
      (hg_lim : BrownianIntegrable ℱ P (fun s ω ↦ g s (Xlim s ω)))
      (hg_lip : ∀ s y z, |g s z - g s y| ≤ |D| * ∑ j : Fin N, |z j - y j|) :
      Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ g p.1 (X m p.1 p.2) - g p.1 (Xlim p.1 p.2)) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun m ↦ ENNReal.ofReal |D| * ∑ j : Fin N,
        eLpNorm (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 j - Xlim p.1 p.2 j) 2 ((timeMeasure t).prod P))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (tendsto_finset_sum_zero fun j _ ↦ htend_prod j) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hsm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ g p.1 (X m p.1 p.2) - g p.1 (Xlim p.1 p.2))
        ((timeMeasure t).prod P) :=
      (((hg_pred m).memLp_timeMeasure t).sub (hg_lim.memLp_timeMeasure t)).aestronglyMeasurable
    calc eLpNorm (fun p : ℝ≥0 × Ω ↦ g p.1 (X m p.1 p.2) - g p.1 (Xlim p.1 p.2)) 2
            ((timeMeasure t).prod P)
        ≤ eLpNorm (|D| • ∑ j : Fin N, fun p : ℝ≥0 × Ω ↦ |X m p.1 p.2 j - Xlim p.1 p.2 j|) 2
            ((timeMeasure t).prod P) :=
          eLpNorm_mono_ae_real hsm (.of_forall fun p ↦ by
            simpa only [Real.norm_eq_abs, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using
              hg_lip p.1 (Xlim p.1 p.2) (X m p.1 p.2))
      _ ≤ ENNReal.ofReal |D| * ∑ j : Fin N,
            eLpNorm (fun p : ℝ≥0 × Ω ↦ |X m p.1 p.2 j - Xlim p.1 p.2 j|) 2
              ((timeMeasure t).prod P) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (abs_nonneg D)]
          exact mul_le_mul_of_nonneg_left (eLpNorm_sum_le one_le_two) zero_le
      _ = ENNReal.ofReal |D| * ∑ j : Fin N,
            eLpNorm (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 j - Xlim p.1 p.2 j) 2
              ((timeMeasure t).prod P) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            have hsm_j :
                AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 j - Xlim p.1 p.2 j)
                  ((timeMeasure t).prod P) :=
              (((sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ m).1 j |>.sub
                (hpred_lim j)).mono ℱ.predictable_le_prod).aestronglyMeasurable
            simpa only [Real.norm_eq_abs] using
              eLpNorm_norm (fun p : ℝ≥0 × Ω ↦ X m p.1 p.2 j - Xlim p.1 p.2 j) hsm_j (p := 2)
  have hbi_bk (k : ℕ) :=
    (brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth
      (sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ k).1
      (sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ k).2.2).1 i
  have hbi_σk (k : ℕ) (m : Fin M) :=
    (brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth
      (sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ k).1
      (sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ k).2.2).2 i m
  have hb_lip (s : ℝ≥0) (y z : Fin N → ℝ) :
      |b s z i - b s y i| ≤ |D| * ∑ j : Fin N, |z j - y j| := by
    have h1 : (b s z i - b s y i) ^ 2 ≤ D ^ 2 * ∑ j : Fin N, (z j - y j) ^ 2 := by
      have ha : (b s z i - b s y i) ^ 2 ≤ ∑ j : Fin N, (b s z j - b s y j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ (b s z j - b s y j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hb : 0 ≤ ∑ j : Fin N, ∑ m : Fin M, (σ s z j m - σ s y j m) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [hlip.sq_sum_le s y z]
    have h2 : ∑ j : Fin N, (z j - y j) ^ 2 ≤ (∑ j : Fin N, |z j - y j|) ^ 2 := by
      simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun j : Fin N ↦ |z j - y j|) (fun _ _ ↦ abs_nonneg _)
    have h3 : (b s z i - b s y i) ^ 2 ≤ (|D| * ∑ j : Fin N, |z j - y j|) ^ 2 := by
      rw [mul_pow, sq_abs]; exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg D))
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (abs_nonneg D)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
    exact Real.sqrt_le_sqrt h3
  have hσ_lip (m : Fin M) (s : ℝ≥0) (y z : Fin N → ℝ) :
      |σ s z i m - σ s y i m| ≤ |D| * ∑ j : Fin N, |z j - y j| := by
    have h1 : (σ s z i m - σ s y i m) ^ 2 ≤ D ^ 2 * ∑ j : Fin N, (z j - y j) ^ 2 := by
      have ha := sq_entry_le_sq_matFrobNorm (σ s z - σ s y) i m
      rw [sq_matFrobNorm] at ha
      have hb : 0 ≤ ∑ j : Fin N, (b s z j - b s y j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have ha' : (σ s z i m - σ s y i m) ^ 2 ≤
          ∑ j : Fin N, ∑ m' : Fin M, (σ s z j m' - σ s y j m') ^ 2 := by
        simpa only [Matrix.sub_apply] using ha
      linarith [hlip.sq_sum_le s y z]
    have h2 : ∑ j : Fin N, (z j - y j) ^ 2 ≤ (∑ j : Fin N, |z j - y j|) ^ 2 := by
      simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun j : Fin N ↦ |z j - y j|) (fun _ _ ↦ abs_nonneg _)
    have h3 : (σ s z i m - σ s y i m) ^ 2 ≤ (|D| * ∑ j : Fin N, |z j - y j|) ^ 2 := by
      rw [mul_pow, sq_abs]; exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg D))
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (abs_nonneg D)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
    exact Real.sqrt_le_sqrt h3
  have hb_tendsto := hcoeff_tendsto (g := fun s y ↦ b s y i) hbi_bk (hbi_b_lim i) hb_lip
  have hσ_tendsto (m : Fin M) :=
    hcoeff_tendsto (g := fun s y ↦ σ s y i m) (fun k ↦ hbi_σk k m) (hbi_σ_lim i m) (hσ_lip m)
  have hlim1 : Tendsto (fun m ↦ eLpNorm (fun ω ↦ X (m + 1) t ω i - Xlim t ω i) 2 P) atTop (𝓝 0) :=
    (htend_pt t le_rfl i).comp (tendsto_add_atTop_nat 1)
  have hdrift_lim : Tendsto (fun m ↦ eLpNorm (fun ω ↦
      (∫ s in Set.Ioc 0 t, b s (X m s ω) i ∂nnvolume) -
      (∫ s in Set.Ioc 0 t, b s (Xlim s ω) i ∂nnvolume)) 2 P) atTop (𝓝 0) := by
    have hsc : Tendsto (fun m ↦ ENNReal.ofReal (Real.sqrt (t : ℝ)) *
        eLpNorm (fun p : ℝ≥0 × Ω ↦ b p.1 (X m p.1 p.2) i - b p.1 (Xlim p.1 p.2) i) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hb_tendsto
        (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsc
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hdiff_bi : BrownianIntegrable ℱ P (fun s ω ↦ b s (X m s ω) i - b s (Xlim s ω) i) :=
      (hbi_bk m).sub (hbi_b_lim i)
    have hprod_lp :
        MemLp (fun p : ℝ≥0 × Ω ↦ b p.1 (X m p.1 p.2) i - b p.1 (Xlim p.1 p.2) i) 2
          ((timeMeasure t).prod P) :=
      hdiff_bi.memLp_timeMeasure t
    obtain ⟨hdiff_lp, hdiff_le⟩ := memLp_and_integral_sq_Ioc_le hdiff_bi t
    have hae : (fun ω ↦ (∫ s in Set.Ioc 0 t, b s (X m s ω) i ∂nnvolume) -
        (∫ s in Set.Ioc 0 t, b s (Xlim s ω) i ∂nnvolume)) =ᵐ[P]
        fun ω ↦ ∫ s in Set.Ioc 0 t, (b s (X m s ω) i - b s (Xlim s ω) i) ∂nnvolume := by
      filter_upwards [ae_integrableOn_and_continuous_Ioc (hbi_bk m),
        ae_integrableOn_and_continuous_Ioc (hbi_b_lim i)] with ω h1 h2
      rw [← integral_sub (h1.1 t) (h2.1 t)]
    rw [eLpNorm_congr_ae hae, ← ENNReal.ofReal_toReal hdiff_lp.eLpNorm_ne_top,
      eLpNorm_two_toReal_eq_sqrt hdiff_lp,
      ← ENNReal.ofReal_toReal hprod_lp.eLpNorm_ne_top,
      eLpNorm_two_toReal_eq_sqrt hprod_lp,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul t.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hdiff_le)
  have hito_lim (m : Fin M) : Tendsto (fun k ↦ eLpNorm (fun ω ↦
      (hW m).itoIntegral (fun s ω' ↦ σ s (X k s ω') i m) t ω -
      (hW m).itoIntegral (fun s ω' ↦ σ s (Xlim s ω') i m) t ω) 2 P) atTop (𝓝 0) := by
    refine (hσ_tendsto m).congr fun k ↦ ?_
    have hdiff_bi := (hbi_σk k m).sub (hbi_σ_lim i m)
    exact ((hW m).eLpNorm_itoIntegral_eq (hW_cont m) hdiff_bi t).symm.trans
      (eLpNorm_congr_ae (((hW m).itoIntegral_sub_indist (hW_cont m)
        (hbi_σk k m) (hbi_σ_lim i m)).ae_eq_eval t))
  have hlim2 : Tendsto (fun k ↦ eLpNorm (fun ω ↦ X (k + 1) t ω i -
      (X₀ ω i + (∫ s in Set.Ioc 0 t, b s (Xlim s ω) i ∂nnvolume) +
        ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (Xlim s ω') i m) t ω)) 2 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        hdrift_lim.add (tendsto_finset_sum_zero (s := Finset.univ) fun m _ ↦ hito_lim m))
      (fun _ ↦ zero_le) fun k ↦ ?_
    have hrew : (fun ω ↦ X (k + 1) t ω i -
        (X₀ ω i + (∫ s in Set.Ioc 0 t, b s (Xlim s ω) i ∂nnvolume) +
          ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (Xlim s ω') i m) t ω)) =
        (fun ω ↦ (∫ s in Set.Ioc 0 t, b s (X k s ω) i ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, b s (Xlim s ω) i ∂nnvolume)) +
        ∑ m : Fin M, fun ω ↦
          (hW m).itoIntegral (fun s ω' ↦ σ s (X k s ω') i m) t ω -
          (hW m).itoIntegral (fun s ω' ↦ σ s (Xlim s ω') i m) t ω := by
      ext ω
      simp only [X, sdePicardIter_succ, Pi.add_apply, Finset.sum_apply, Finset.sum_sub_distrib]
      ring
    rw [hrew]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add_right (eLpNorm_sum_le one_le_two) _)
  have hrhs_lp : MemLp (fun ω ↦ X₀ ω i + (∫ s in Set.Ioc 0 t, b s (Xlim s ω) i ∂nnvolume) +
      ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (Xlim s ω') i m) t ω) 2 P :=
    ((hX₀ i).2.add (memLp_and_integral_sq_Ioc_le (hbi_b_lim i) t).1).add
      (memLp_and_integral_sq_sum_ito_le hW_cont (hbi_σ_lim i) t).1
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun k ↦
      ((sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ (k + 1)).2.2 t).choose_spec
        t le_rfl i |>.1)
    (hL2_lim t le_rfl i).1 hrhs_lp hlim1 hlim2

/-- Strong existence for an $N$-dimensional Itô SDE under joint measurability, linear growth
(eq. (2.11)), repaired joint Lipschitz regularity (eq. (2.12)), and
$X_0 \in L^2(\mathcal{F}_0, P)$. -/
theorem sde_solution_exists
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (hlip : HasSDELipschitz b σ D)
    (hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P) :
    ∃ X : ℝ≥0 → Ω → Fin N → ℝ, IsSDESolution ℱ W P hW b σ X₀ X :=
  ⟨sdePicardLimit ℱ W P hW b σ X₀,
    isSDESolution_sdePicardLimit hW_cont hb_meas hσ_meas hgrowth hlip hX₀⟩

end Existence

end PicardIteration

end Papers.arxiv_2409_12102

end
end
