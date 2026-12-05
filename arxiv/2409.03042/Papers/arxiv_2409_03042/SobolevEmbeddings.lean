module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora A. F. Albanez, Maicon Jose
   Benvenutti, Samuel Little, Jing Tian, "Parameter Analysis in Continuous Data Assimilation for
   Various Turbulence Models", arXiv:2409.03042 (v1), https://arxiv.org/abs/2409.03042. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03042.SkewSymmetry
public import PaperLib.Analysis.PDE.PeriodicLoomis

/-!
# Periodic 3D Sobolev, Gagliardo–Nirenberg, and Agmon Inequalities

This module establishes the dimensionless 3D periodic Sobolev embeddings
(`\eqref{Gagliardo-Nirenberg}`, `09-03.tex:251`) and Agmon $L^\infty$ estimates (`09-03.tex:251`,
`613`) on $[0, L]^3$ for divergence-free velocity fields $u \in \dot{V}_2$ and their spatial
derivatives $\partial_j u_r \in H^1_{\mathrm{per}}(\Omega)$:

* Parseval $L^2$ bounds for `uCompPhys` and `duCompPhys`.
* Dimensionless 3D $H^1 \hookrightarrow L^6$, $L^4$, and $L^3$ estimates via 3D Loomis–Whitney
  (`PaperLib.Analysis.PDE.integral_periodicBox_pow_six_le`) on smooth trigonometric truncations
  and Fatou's lemma.
* Dimensionless 3D Agmon inequality $\|u\|_{L^\infty} \le C_A \|\nabla u\|_H^{1/2} \|Au\|_H^{1/2}$
  via dyadic/shell Fourier decomposition.

## Main declarations

* `Papers.«arxiv-2409.03042».sobolevSixConst`, `Papers.«arxiv-2409.03042».agmonConst`: explicit
  dimensionless Sobolev and Agmon constants.
* `Papers.«arxiv-2409.03042».setIntegral_pow_six_uCompPhys_le`,
  `Papers.«arxiv-2409.03042».setIntegral_pow_four_uCompPhys_le`: $L^6$ and $L^4$ bounds for
  $u \in \dot{V}_2$.
* `Papers.«arxiv-2409.03042».setIntegral_pow_six_duCompPhys_le`,
  `Papers.«arxiv-2409.03042».setIntegral_pow_four_duCompPhys_le`,
  `Papers.«arxiv-2409.03042».setIntegral_cube_abs_duCompPhys_le`: $L^6$, $L^4$, and $L^3$ bounds for
  $\partial_j u_r$.
* `Papers.«arxiv-2409.03042».abs_uCompPhys_le_agmon`,
  `Papers.«arxiv-2409.03042».abs_uCompPhys_le_agmon_DA`: 3D Agmon $L^\infty$ bounds.

## Source correspondence

* `Section 2.1` (`09-03.tex:246-254`): `\eqref{Gagliardo-Nirenberg}` and 3D Agmon inequality.
* `Section 3` (`09-03.tex:613`): Agmon bound $\|g\|_{L^\infty} \le c \lambda_1^{-1/4} \|Ag\|_H$.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

private theorem summable_vvel2_comp_l2_sob {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (j : Fin 3) :
    Summable fun k : TauCeti.PDE.Mode3 ↦ ‖u.hat k j‖ ^ 2 := by
  have hs := (u.embed hL zero_le_two).summable_sobolev
  simp only [Real.rpow_zero, one_mul] at hs
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hs
  rw [modeVecNormSq_def]
  exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖u.hat k i‖ ^ 2)
    (fun i _ ↦ sq_nonneg ‖u.hat k i‖) (Finset.mem_univ j)

private theorem summable_vvel2_comp_h2_sob {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (j : Fin 3) :
    Summable fun k : TauCeti.PDE.Mode3 ↦
      TauCeti.PDE.modeWeight L L (L / 2) 2 k * ‖u.hat k j‖ ^ 2 := by
  have hs0 := summable_vvel2_comp_l2_sob hL u j
  have hs2 : Summable fun k : TauCeti.PDE.Mode3 ↦ cubeFreqSq L k ^ 2 * ‖u.hat k j‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) u.summable_sobolev
    simp only [Real.rpow_two]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [modeVecNormSq_def]
    exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖u.hat k i‖ ^ 2)
      (fun i _ ↦ sq_nonneg ‖u.hat k i‖) (Finset.mem_univ j)
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (TauCeti.PDE.modeWeight_pos 2 k).le (sq_nonneg _))
    (fun k ↦ ?_) ((hs0.add hs2).mul_left 2)
  have hw : TauCeti.PDE.modeWeight L L (L / 2) 2 k = (1 + cubeFreqSq L k) ^ 2 := by
    rw [TauCeti.PDE.modeWeight_def]; rfl
  rw [hw]
  nlinarith [sq_nonneg (cubeFreqSq L k - 1), sq_nonneg ‖u.hat k j‖]

/-! ### 1. Parseval $L^2$ component bounds for `uCompPhys` and `duCompPhys` -/

private theorem uCompPhys_eq_fourierEval (L : ℝ) (w : VVelField L 2) (j : Fin 3) :
    uCompPhys L w j = TauCeti.PDE.fourierEval L L (L / 2) (fun k ↦ w.hat k j) := rfl

theorem setIntegral_sq_uCompPhys_le_normHSq {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j : Fin 3) :
    ∫ x in TauCeti.PDE.periodicBox L L (L / 2), uCompPhys L u j x ^ 2 ≤
      normHSq L (u.embed hL zero_le_two) := by
  have hvol : TauCeti.PDE.boxVolume L L (L / 2) = L ^ 3 := by
    rw [TauCeti.PDE.boxVolume_eq_prod, Fin.prod_univ_three,
      TauCeti.PDE.boxPeriod_zero, TauCeti.PDE.boxPeriod_one, TauCeti.PDE.boxPeriod_two]; ring
  obtain ⟨hm, _, _, hfc⟩ := TauCeti.PDE.fourierEval_props hL hL (half_pos hL) le_rfl
    (fun k ↦ u.herm k j) (summable_vvel2_comp_h2_sob hL u j)
  have hlp : MemLp (uCompPhys L u j) 2
      (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
    (TauCeti.PDE.memDomainHk_zero_iff_memLp
      (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp (hm.1.mono (Nat.zero_le 2))
  rw [TauCeti.PDE.setIntegral_sq_eq_fourierHkSq_zero hL hL (half_pos hL) hlp,
    TauCeti.PDE.fourierHkSq_def, hvol, normHSq_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_j := summable_vvel2_comp_l2_sob hL u j
  have hsum_fc : Summable fun k : TauCeti.PDE.Mode3 ↦
      TauCeti.PDE.modeWeight L L (L / 2) 0 k *
        ‖TauCeti.PDE.perFourierCoeff L L (L / 2) (uCompPhys L u j) k‖ ^ 2 :=
    hsum_j.congr fun k ↦ by
      simp only [uCompPhys_eq_fourierEval, TauCeti.PDE.modeWeight_def, pow_zero, one_mul, hfc k]
  have hsum_all : Summable fun k : TauCeti.PDE.Mode3 ↦
      cubeFreqSq L k ^ (0 : ℝ) * modeVecNormSq ((u.embed hL zero_le_two).hat k) :=
    (u.embed hL zero_le_two).summable_sobolev
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_fc hsum_all
  simp only [uCompPhys_eq_fourierEval, TauCeti.PDE.modeWeight_def, pow_zero, one_mul,
    Real.rpow_zero, hfc k, modeVecNormSq_def, VVelField.embed_hat]
  exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖u.hat k i‖ ^ 2)
    (fun i _ ↦ sq_nonneg ‖u.hat k i‖) (Finset.mem_univ j)

theorem setIntegral_sq_duCompPhys_le_normVSq {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j r : Fin 3) :
    ∫ x in TauCeti.PDE.periodicBox L L (L / 2), duCompPhys hL u j r x ^ 2 ≤
      normVSq L (u.embed hL one_le_two) := by
  have hvol : TauCeti.PDE.boxVolume L L (L / 2) = L ^ 3 := by
    rw [TauCeti.PDE.boxVolume_eq_prod, Fin.prod_univ_three,
      TauCeti.PDE.boxPeriod_zero, TauCeti.PDE.boxPeriod_one, TauCeti.PDE.boxPeriod_two]; ring
  have hlp : MemLp (duCompPhys hL u j r) 2
      (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
    (TauCeti.PDE.memDomainHk_zero_iff_memLp
      (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp
      ((duCompPhys_mem hL u j r).1.mono (Nat.zero_le 1))
  rw [TauCeti.PDE.setIntegral_sq_eq_fourierHkSq_zero hL hL (half_pos hL) hlp,
    TauCeti.PDE.fourierHkSq_def, hvol, normVSq_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_all : Summable fun k : TauCeti.PDE.Mode3 ↦
      cubeFreqSq L k ^ (1 : ℝ) * modeVecNormSq ((u.embed hL one_le_two).hat k) :=
    (u.embed hL one_le_two).summable_sobolev
  have hpt : ∀ k : TauCeti.PDE.Mode3,
      TauCeti.PDE.modeWeight L L (L / 2) 0 k *
        ‖TauCeti.PDE.perFourierCoeff L L (L / 2) (duCompPhys hL u j r) k‖ ^ 2 ≤
      cubeFreqSq L k ^ (1 : ℝ) * modeVecNormSq ((u.embed hL one_le_two).hat k) := fun k ↦ by
    simp only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul, Real.rpow_one,
      duCompPhys_perFourierCoeff, TauCeti.PDE.norm_fourierDerivCoeff, mul_pow, sq_abs]
    change cubeFreq L k j ^ 2 * ‖u.hat k r‖ ^ 2 ≤ cubeFreqSq L k * modeVecNormSq (u.hat k)
    have hfreq : cubeFreq L k j ^ 2 ≤ cubeFreqSq L k := by
      rw [cubeFreqSq_eq]
      exact Finset.single_le_sum (f := fun i : Fin 3 ↦ cubeFreq L k i ^ 2)
        (fun i _ ↦ sq_nonneg (cubeFreq L k i)) (Finset.mem_univ j)
    have hcomp : ‖u.hat k r‖ ^ 2 ≤ modeVecNormSq (u.hat k) := by
      rw [modeVecNormSq_def]
      exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖u.hat k i‖ ^ 2)
        (fun i _ ↦ sq_nonneg ‖u.hat k i‖) (Finset.mem_univ r)
    exact mul_le_mul hfreq hcomp (sq_nonneg _) (cubeFreqSq_nonneg L k)
  exact Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (TauCeti.PDE.modeWeight_pos 0 k).le (sq_nonneg _)) hpt hsum_all) hsum_all

/-! ### 2. Smooth trigonometric truncations and 3D $H^1 \hookrightarrow L^6$ embedding -/

/-- Dimensionless 3D periodic $H^1 \hookrightarrow L^6$ Sobolev embedding constant
$((2\pi)^{-1} + 4)^6$ (`\eqref{Gagliardo-Nirenberg}`, `09-03.tex:251`). -/
@[expose] def sobolevSixConst : ℝ := ((2 * Real.pi)⁻¹ + 4) ^ 6

theorem sobolevSixConst_pos : 0 < sobolevSixConst := by
  rw [sobolevSixConst]; have := Real.pi_pos; positivity

private theorem hasDerivAt_fourierPoly_axis {L : ℝ} (s : Finset TauCeti.PDE.Mode3)
    (a : TauCeti.PDE.Mode3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun r ↦ TauCeti.PDE.fourierPoly L L (L / 2) s a (TauCeti.PDE.replaceCoord x i r))
      (TauCeti.PDE.fourierPoly L L (L / 2) s
        (TauCeti.PDE.fourierDerivCoeff L L (L / 2) i a) (TauCeti.PDE.replaceCoord x i t)) t := by
  have hsum : HasDerivAt
      (∑ k ∈ s, fun r ↦ a k * TauCeti.PDE.perMode L L (L / 2) k (TauCeti.PDE.replaceCoord x i r))
      (∑ k ∈ s, TauCeti.PDE.fourierDerivCoeff L L (L / 2) i a k *
        TauCeti.PDE.perMode L L (L / 2) k (TauCeti.PDE.replaceCoord x i t)) t := by
    refine HasDerivAt.sum fun k _ ↦ ?_
    have hd := (TauCeti.PDE.hasDerivAt_perMode_axis (L₁ := L) (L₂ := L) (h := L / 2)
      k x i t).const_mul (a k)
    have heq : a k * ((Complex.I * (TauCeti.PDE.modeFreq L L (L / 2) k i : ℂ)) *
        TauCeti.PDE.perMode L L (L / 2) k (TauCeti.PDE.replaceCoord x i t)) =
        TauCeti.PDE.fourierDerivCoeff L L (L / 2) i a k *
          TauCeti.PDE.perMode L L (L / 2) k (TauCeti.PDE.replaceCoord x i t) := by
      rw [TauCeti.PDE.fourierDerivCoeff_def]; ring
    rwa [heq] at hd
  have hfn : (∑ k ∈ s, fun r ↦
      a k * TauCeti.PDE.perMode L L (L / 2) k (TauCeti.PDE.replaceCoord x i r)) =
      fun r ↦ ∑ k ∈ s, a k * TauCeti.PDE.perMode L L (L / 2) k (TauCeti.PDE.replaceCoord x i r) :=
    funext fun r ↦ Finset.sum_apply r s _
  rw [hfn] at hsum
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsum
  simpa only [Function.comp_def, Complex.reCLM_apply, TauCeti.PDE.fourierPoly_def] using hre

private theorem setIntegral_pow_six_fourierPoly_le {L : ℝ} (hL : 0 < L)
    (N : ℕ) {a : TauCeti.PDE.Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (ha_l2 : Summable fun k : TauCeti.PDE.Mode3 ↦ ‖a k‖ ^ 2)
    (ha_h1 : ∀ i : Fin 3, Summable fun k : TauCeti.PDE.Mode3 ↦ cubeFreq L k i ^ 2 * ‖a k‖ ^ 2) :
    ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
        TauCeti.PDE.fourierPoly L L (L / 2) (TauCeti.PDE.modeBox N) a x ^ 6 ≤
      ((L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
          4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k 0 ^ 2 * ‖a k‖ ^ 2)) *
       (L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
          4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k 1 ^ 2 * ‖a k‖ ^ 2)) *
       (L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
          4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k 2 ^ 2 * ‖a k‖ ^ 2))) ^ 2 := by
  have hvol : TauCeti.PDE.boxVolume L L (L / 2) = L ^ 3 := by
    rw [TauCeti.PDE.boxVolume_eq_prod, Fin.prod_univ_three,
      TauCeti.PDE.boxPeriod_zero, TauCeti.PDE.boxPeriod_one, TauCeti.PDE.boxPeriod_two]; ring
  let P := TauCeti.PDE.fourierPoly L L (L / 2) (TauCeti.PDE.modeBox N) a
  let Q : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i ↦
    TauCeti.PDE.fourierPoly L L (L / 2) (TauCeti.PDE.modeBox N)
      (TauCeti.PDE.fourierDerivCoeff L L (L / 2) i a)
  have hP_cont : Continuous P :=
    (TauCeti.PDE.contDiff_fourierPoly (TauCeti.PDE.modeBox N) a).continuous
  have hQ_cont : ∀ i, Continuous (Q i) := fun i ↦
    (TauCeti.PDE.contDiff_fourierPoly (TauCeti.PDE.modeBox N)
      (TauCeti.PDE.fourierDerivCoeff L L (L / 2) i a)).continuous
  have hlw := PaperLib.Analysis.PDE.integral_periodicBox_pow_six_le hL hL (half_pos hL)
    hP_cont (hQ_cont 0) (hQ_cont 1) (hQ_cont 2)
    (fun x t ↦ hasDerivAt_fourierPoly_axis (TauCeti.PDE.modeBox N) a x 0 t)
    (fun x t ↦ hasDerivAt_fourierPoly_axis (TauCeti.PDE.modeBox N) a x 1 t)
    (fun x t ↦ hasDerivAt_fourierPoly_axis (TauCeti.PDE.modeBox N) a x 2 t)
  have h2_le : ∫ x in TauCeti.PDE.periodicBox L L (L / 2), P x ^ 2 ≤
      L ^ 3 * ∑' k, ‖a k‖ ^ 2 := by
    have hP_lp : MemLp P 2 (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
      (memLp_two_iff_integrable_sq hP_cont.aestronglyMeasurable).mpr
        (TauCeti.PDE.integrableOn_periodicBox_of_continuous (hP_cont.pow 2))
    rw [TauCeti.PDE.setIntegral_sq_eq_fourierHkSq_zero hL hL (half_pos hL) hP_lp,
      TauCeti.PDE.fourierHkSq_def, hvol]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hfc := TauCeti.PDE.perFourierCoeff_fourierPoly hL hL (half_pos hL)
      (s := TauCeti.PDE.modeBox N) (fun _ hk ↦ TauCeti.PDE.neg_mem_modeBox hk) ha_herm
    have hsum_fc : Summable fun k : TauCeti.PDE.Mode3 ↦
        TauCeti.PDE.modeWeight L L (L / 2) 0 k *
          ‖TauCeti.PDE.perFourierCoeff L L (L / 2) P k‖ ^ 2 := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (TauCeti.PDE.modeWeight_pos 0 k).le (sq_nonneg _))
        (fun k ↦ ?_) ha_l2
      dsimp only [P]; simp only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul, hfc k]
      split_ifs <;> simp
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_fc ha_l2
    dsimp only [P]; simp only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul, hfc k]
    split_ifs <;> simp
  have hd_le : ∀ i : Fin 3, ∫ x in TauCeti.PDE.periodicBox L L (L / 2), Q i x ^ 2 ≤
      L ^ 3 * ∑' k, cubeFreq L k i ^ 2 * ‖a k‖ ^ 2 := fun i ↦ by
    have hQ_lp : MemLp (Q i) 2 (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
      (memLp_two_iff_integrable_sq (hQ_cont i).aestronglyMeasurable).mpr
        (TauCeti.PDE.integrableOn_periodicBox_of_continuous ((hQ_cont i).pow 2))
    rw [TauCeti.PDE.setIntegral_sq_eq_fourierHkSq_zero hL hL (half_pos hL) hQ_lp,
      TauCeti.PDE.fourierHkSq_def, hvol]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hfc := TauCeti.PDE.perFourierCoeff_fourierPoly hL hL (half_pos hL)
      (s := TauCeti.PDE.modeBox N) (fun _ hk ↦ TauCeti.PDE.neg_mem_modeBox hk)
      (TauCeti.PDE.fourierDerivCoeff_herm (L₁ := L) (L₂ := L) (h := L / 2) i ha_herm)
    have hsum_fc : Summable fun k : TauCeti.PDE.Mode3 ↦
        TauCeti.PDE.modeWeight L L (L / 2) 0 k *
          ‖TauCeti.PDE.perFourierCoeff L L (L / 2) (Q i) k‖ ^ 2 := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (TauCeti.PDE.modeWeight_pos 0 k).le (sq_nonneg _))
        (fun k ↦ ?_) (ha_h1 i)
      dsimp only [Q]; simp only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul, hfc k]
      split_ifs
      · rw [TauCeti.PDE.norm_fourierDerivCoeff (L₁ := L) (L₂ := L) (h := L / 2), mul_pow, sq_abs]
        rfl
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_fc (ha_h1 i)
    dsimp only [Q]; simp only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul, hfc k]
    split_ifs
    · rw [TauCeti.PDE.norm_fourierDerivCoeff (L₁ := L) (L₂ := L) (h := L / 2), mul_pow, sq_abs]
      rfl
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  have hA : ∀ i : Fin 3,
      L⁻¹ * Real.sqrt (∫ x in TauCeti.PDE.periodicBox L L (L / 2), P x ^ 2) +
        4 * Real.sqrt (∫ x in TauCeti.PDE.periodicBox L L (L / 2), Q i x ^ 2) ≤
      L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
        4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k i ^ 2 * ‖a k‖ ^ 2) := fun i ↦ by
    have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2_le) (inv_nonneg.mpr hL.le)
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hd_le i)) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hA_nn : ∀ i : Fin 3, 0 ≤
      L⁻¹ * Real.sqrt (∫ x in TauCeti.PDE.periodicBox L L (L / 2), P x ^ 2) +
        4 * Real.sqrt (∫ x in TauCeti.PDE.periodicBox L L (L / 2), Q i x ^ 2) := fun _ ↦ by
    positivity
  have h2L : (2 * (L / 2))⁻¹ = L⁻¹ := by field_simp [hL.ne']
  rw [h2L] at hlw
  refine hlw.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  exact mul_le_mul (mul_le_mul (hA 0) (hA 1) (hA_nn 1) (by positivity))
    (hA 2) (hA_nn 2) (by positivity)

private theorem tendsto_setIntegral_sq_sub_fourierPoly {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_lp : MemLp f 2 (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))))
    {a : TauCeti.PDE.Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (ha_fc : ∀ k, TauCeti.PDE.perFourierCoeff L L (L / 2) f k = a k)
    (ha_l2 : Summable fun k : TauCeti.PDE.Mode3 ↦ ‖a k‖ ^ 2) :
    Tendsto (fun N : ℕ ↦ ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
        (f x - TauCeti.PDE.fourierPoly L L (L / 2) (TauCeti.PDE.modeBox N) a x) ^ 2)
      atTop (𝓝 0) := by
  have hvol : TauCeti.PDE.boxVolume L L (L / 2) = L ^ 3 := by
    rw [TauCeti.PDE.boxVolume_eq_prod, Fin.prod_univ_three,
      TauCeti.PDE.boxPeriod_zero, TauCeti.PDE.boxPeriod_one, TauCeti.PDE.boxPeriod_two]; ring
  have heq : (fun N : ℕ ↦ ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
        (f x - TauCeti.PDE.fourierPoly L L (L / 2) (TauCeti.PDE.modeBox N) a x) ^ 2) =
      fun N : ℕ ↦ L ^ 3 * ((∑' k : TauCeti.PDE.Mode3, ‖a k‖ ^ 2) -
        ∑ k ∈ TauCeti.PDE.modeBox N, ‖a k‖ ^ 2) := by
    ext N
    let P := TauCeti.PDE.fourierPoly L L (L / 2) (TauCeti.PDE.modeBox N) a
    have hP_cont : Continuous P :=
      (TauCeti.PDE.contDiff_fourierPoly (TauCeti.PDE.modeBox N) a).continuous
    have hP_lp : MemLp P 2 (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
      (memLp_two_iff_integrable_sq hP_cont.aestronglyMeasurable).mpr
        (TauCeti.PDE.integrableOn_periodicBox_of_continuous (hP_cont.pow 2))
    have hdiff_lp : MemLp (fun x ↦ f x - P x) 2
        (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
      hf_lp.sub hP_lp
    rw [TauCeti.PDE.setIntegral_sq_eq_fourierHkSq_zero hL hL (half_pos hL) hdiff_lp,
      TauCeti.PDE.fourierHkSq_def, hvol]
    congr 1
    have hfc_P := TauCeti.PDE.perFourierCoeff_fourierPoly hL hL (half_pos hL)
      (s := TauCeti.PDE.modeBox N) (fun _ hk ↦ TauCeti.PDE.neg_mem_modeBox hk) ha_herm
    have hfc_diff : ∀ k : TauCeti.PDE.Mode3,
        TauCeti.PDE.perFourierCoeff L L (L / 2) (fun x ↦ f x - P x) k =
          if k ∈ TauCeti.PDE.modeBox N then 0 else a k := fun k ↦ by
      change TauCeti.PDE.perFourierCoeff L L (L / 2) (f - P) k = _
      rw [TauCeti.PDE.perFourierCoeff_sub hf_lp hP_lp, ha_fc k, hfc_P k]
      split_ifs <;> simp
    have hterm : (fun k : TauCeti.PDE.Mode3 ↦
        TauCeti.PDE.modeWeight L L (L / 2) 0 k *
          ‖TauCeti.PDE.perFourierCoeff L L (L / 2) (fun x ↦ f x - P x) k‖ ^ 2) =
        fun k : TauCeti.PDE.Mode3 ↦ if k ∈ TauCeti.PDE.modeBox N then 0 else ‖a k‖ ^ 2 := by
      ext k
      simp only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul, hfc_diff k]
      split_ifs <;> simp
    rw [hterm]
    have hsplit := ha_l2.sum_add_tsum_compl (s := TauCeti.PDE.modeBox N)
    have hcompl : (∑' x : ↑(↑(TauCeti.PDE.modeBox N) : Set TauCeti.PDE.Mode3)ᶜ, ‖a x.1‖ ^ 2) =
        ∑' k : TauCeti.PDE.Mode3, if k ∈ TauCeti.PDE.modeBox N then 0 else ‖a k‖ ^ 2 := by
      rw [← tsum_subtype_eq_of_support_subset
        (s := (TauCeti.PDE.modeBox N : Set TauCeti.PDE.Mode3)ᶜ)]
      · refine tsum_congr fun x ↦ ?_
        have hx : x.1 ∉ TauCeti.PDE.modeBox N := x.2
        simp [hx]
      · intro k hk
        simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hk
        exact hk.1
    rw [← hcompl]
    linarith [hsplit]
  rw [heq]
  have hc : Tendsto (fun _ : ℕ ↦ ∑' k : TauCeti.PDE.Mode3, ‖a k‖ ^ 2) atTop
      (𝓝 (∑' k : TauCeti.PDE.Mode3, ‖a k‖ ^ 2)) := tendsto_const_nhds
  have hsub : Tendsto (fun N : ℕ ↦ (∑' k : TauCeti.PDE.Mode3, ‖a k‖ ^ 2) -
      ∑ k ∈ TauCeti.PDE.modeBox N, ‖a k‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self] using hc.sub (TauCeti.PDE.tendsto_sum_modeBox ha_l2)
  simpa using hsub.const_mul (L ^ 3)

private theorem integrableOn_and_setIntegral_pow_six_le_of_h1 {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_lp : MemLp f 2 (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))))
    {a : TauCeti.PDE.Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (ha_fc : ∀ k, TauCeti.PDE.perFourierCoeff L L (L / 2) f k = a k)
    (ha_l2 : Summable fun k : TauCeti.PDE.Mode3 ↦ ‖a k‖ ^ 2)
    (ha_h1 : ∀ i : Fin 3, Summable fun k : TauCeti.PDE.Mode3 ↦ cubeFreq L k i ^ 2 * ‖a k‖ ^ 2) :
    IntegrableOn (fun x ↦ f x ^ 6) (TauCeti.PDE.periodicBox L L (L / 2)) volume ∧
    ∫ x in TauCeti.PDE.periodicBox L L (L / 2), f x ^ 6 ≤
      ((L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
          4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k 0 ^ 2 * ‖a k‖ ^ 2)) *
       (L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
          4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k 1 ^ 2 * ‖a k‖ ^ 2)) *
       (L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
          4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k 2 ^ 2 * ‖a k‖ ^ 2))) ^ 2 := by
  let μ := volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))
  let P : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun N ↦
    TauCeti.PDE.fourierPoly L L (L / 2) (TauCeti.PDE.modeBox N) a
  have hP_cont : ∀ N : ℕ, Continuous (P N) := fun N ↦
    (TauCeti.PDE.contDiff_fourierPoly (TauCeti.PDE.modeBox N) a).continuous
  set M := ((L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
      4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k 0 ^ 2 * ‖a k‖ ^ 2)) *
    (L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
      4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k 1 ^ 2 * ‖a k‖ ^ 2)) *
    (L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
      4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k 2 ^ 2 * ‖a k‖ ^ 2))) ^ 2
  have hM_nn : 0 ≤ M := sq_nonneg _
  have htend := tendsto_setIntegral_sq_sub_fourierPoly hL hf_lp ha_herm ha_fc ha_l2
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∫ x, (f x - P N x) ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ k := fun k ↦ by
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos))
    exact ⟨N, (hN N le_rfl).le⟩
  choose φ hφ using hex
  let f₀ := hf_lp.aestronglyMeasurable.mk f
  have hf₀_meas : StronglyMeasurable f₀ := hf_lp.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_ae : f₀ =ᵐ[μ] f := hf_lp.aestronglyMeasurable.ae_eq_mk.symm
  have hlint_bound : ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal ((f₀ x - P (φ k) x) ^ 2) ∂μ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
    intro k
    have hcongr : (fun x ↦ ENNReal.ofReal ((f₀ x - P (φ k) x) ^ 2)) =ᵐ[μ]
        fun x ↦ ENNReal.ofReal ((f x - P (φ k) x) ^ 2) :=
      hf₀_ae.mono fun x hx ↦ by simp [hx]
    rw [lintegral_congr_ae hcongr]
    have hint_diff : Integrable (fun x ↦ (f x - P (φ k) x) ^ 2) μ := by
      have hP_lp : MemLp (P (φ k)) 2 μ :=
        (memLp_two_iff_integrable_sq (hP_cont (φ k)).aestronglyMeasurable).mpr
          (TauCeti.PDE.integrableOn_periodicBox_of_continuous ((hP_cont (φ k)).pow 2))
      exact (memLp_two_iff_integrable_sq
        (hf_lp.aestronglyMeasurable.sub hP_lp.aestronglyMeasurable)).mp (hf_lp.sub hP_lp)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hφ k)
  have hmeas_term : ∀ k : ℕ,
      Measurable fun x ↦ ENNReal.ofReal ((f₀ x - P (φ k) x) ^ 2) := fun k ↦
    ENNReal.measurable_ofReal.comp
      ((hf₀_meas.sub (hP_cont (φ k)).stronglyMeasurable).pow 2).measurable
  have hsum_lint : ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal ((f₀ x - P (φ k) x) ^ 2) ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hmeas_term k).aemeasurable]
    refine lt_of_le_of_lt (tsum_le_tsum hlint_bound) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  have hae_conv : ∀ᵐ x ∂μ, Tendsto (fun k : ℕ ↦ P (φ k) x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_lt_top' (Measurable.tsum hmeas_term).aemeasurable hsum_lint.ne,
      hf₀_ae] with x hx hx_eq
    have hsum_x : Summable fun k : ℕ ↦ (f₀ x - P (φ k) x) ^ 2 := by
      have hnn : (∑' k : ℕ, ((Real.toNNReal ((f₀ x - P (φ k) x) ^ 2)) : ℝ≥0∞)) ≠ ⊤ := hx.ne
      have hs_nn : Summable fun k : ℕ ↦ Real.toNNReal ((f₀ x - P (φ k) x) ^ 2) :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp hnn
      exact (NNReal.summable_coe.mpr hs_nn).congr
        fun k ↦ Real.coe_toNNReal ((f₀ x - P (φ k) x) ^ 2) (sq_nonneg _)
    have ht0 : Tendsto (fun k : ℕ ↦ |f₀ x - P (φ k) x|) atTop (𝓝 0) := by
      have hsq0 := hsum_x.tendsto_atTop_zero
      have habs : (fun k : ℕ ↦ |f₀ x - P (φ k) x|) = fun k ↦ Real.sqrt ((f₀ x - P (φ k) x) ^ 2) :=
        funext fun k ↦ (Real.sqrt_sq_eq_abs _).symm
      rw [habs]
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [← hx_eq, tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs, abs_sub_comm] using ht0
  have hfatou : ∫⁻ x, ENNReal.ofReal (f₀ x ^ 6) ∂μ ≤ ENNReal.ofReal M := by
    have hae_lim : (fun x ↦ ENNReal.ofReal (f₀ x ^ 6)) =ᵐ[μ]
        fun x ↦ liminf (fun k : ℕ ↦ ENNReal.ofReal (P (φ k) x ^ 6)) atTop := by
      filter_upwards [hae_conv, hf₀_ae] with x hx hx_eq
      rw [hx_eq]
      have hc : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (P (φ k) x ^ 6)) atTop
          (𝓝 (ENNReal.ofReal (f x ^ 6))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 6)
      exact hc.liminf_eq.symm
    rw [lintegral_congr_ae hae_lim]
    refine (lintegral_liminf_le fun k ↦ ENNReal.measurable_ofReal.comp
      ((hP_cont (φ k)).stronglyMeasurable.pow 6).measurable).trans ?_
    refine liminf_le_of_frequently_le (Eventually.of_forall fun k ↦ ?_).frequently
    have hint_P6 : Integrable (fun x ↦ P (φ k) x ^ 6) μ :=
      TauCeti.PDE.integrableOn_periodicBox_of_continuous ((hP_cont (φ k)).pow 6)
    simp only [Function.comp_apply, Pi.pow_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_P6
      (ae_of_all _ fun _ ↦ Even.pow_nonneg (n := 6) (by decide) _)]
    exact ENNReal.ofReal_le_ofReal (setIntegral_pow_six_fourierPoly_le hL (φ k) ha_herm ha_l2 ha_h1)
  have hf₀6_int : Integrable (fun x ↦ f₀ x ^ 6) μ := by
    refine ⟨(hf₀_meas.pow 6).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Even.pow_nonneg (n := 6) (by decide) _)]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hf6_int : Integrable (fun x ↦ f x ^ 6) μ :=
    hf₀6_int.congr (hf₀_ae.mono fun x hx ↦ by simp [hx])
  refine ⟨hf6_int, ?_⟩
  have hcongr : ∫ x, f x ^ 6 ∂μ = ∫ x, f₀ x ^ 6 ∂μ :=
    integral_congr_ae (hf₀_ae.symm.mono fun x hx ↦ by simp only [hx])
  rw [hcongr, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ Even.pow_nonneg (n := 6) (by decide) _) hf₀6_int.aestronglyMeasurable]
  exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne
    ENNReal.ofReal_ne_top).mpr hfatou |>.trans_eq (ENNReal.toReal_ofReal hM_nn)

/-- Dimensionless 3D periodic $H^1 \hookrightarrow L^6$ bound on velocity components
(`09-03.tex:251`):
$\int_\Omega u_j(x)^6\,dx \le C_6 \|\nabla u\|_H^6$. -/
theorem setIntegral_pow_six_uCompPhys_le {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j : Fin 3) :
    ∫ x in TauCeti.PDE.periodicBox L L (L / 2), uCompPhys L u j x ^ 6 ≤
      sobolevSixConst * normVSq L (u.embed hL one_le_two) ^ 3 := by
  obtain ⟨hm, _, _, hfc⟩ := TauCeti.PDE.fourierEval_props hL hL (half_pos hL) le_rfl
    (fun k ↦ u.herm k j) (summable_vvel2_comp_h2_sob hL u j)
  have hlp : MemLp (uCompPhys L u j) 2
      (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
    (TauCeti.PDE.memDomainHk_zero_iff_memLp
      (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp (hm.1.mono (Nat.zero_le 2))
  have hl2 : Summable fun k : TauCeti.PDE.Mode3 ↦ ‖u.hat k j‖ ^ 2 :=
    summable_vvel2_comp_l2_sob hL u j
  have hh1 : ∀ i : Fin 3,
      Summable fun k : TauCeti.PDE.Mode3 ↦ cubeFreq L k i ^ 2 * ‖u.hat k j‖ ^ 2 := by
    intro i
    have hs := (u.embed hL one_le_two).summable_sobolev
    simp only [Real.rpow_one] at hs
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs
    have hfreq : cubeFreq L k i ^ 2 ≤ cubeFreqSq L k := by
      rw [cubeFreqSq_eq]
      exact Finset.single_le_sum (f := fun l : Fin 3 ↦ cubeFreq L k l ^ 2)
        (fun l _ ↦ sq_nonneg (cubeFreq L k l)) (Finset.mem_univ i)
    have hcomp : ‖u.hat k j‖ ^ 2 ≤ modeVecNormSq (u.hat k) := by
      rw [modeVecNormSq_def]
      exact Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖u.hat k l‖ ^ 2)
        (fun l _ ↦ sq_nonneg ‖u.hat k l‖) (Finset.mem_univ j)
    exact mul_le_mul hfreq hcomp (sq_nonneg _) (cubeFreqSq_nonneg L k)
  have h6 :=
    (integrableOn_and_setIntegral_pow_six_le_of_h1 hL hlp (fun k ↦ u.herm k j) hfc hl2 hh1).2
  set V := normVSq L (u.embed hL one_le_two)
  have hV_nn : 0 ≤ V := normVSq_nonneg hL.le _
  have h0_le : L ^ 3 * ∑' k, ‖u.hat k j‖ ^ 2 ≤ normHSq L (u.embed hL zero_le_two) := by
    rw [normHSq_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs_all : Summable fun k : TauCeti.PDE.Mode3 ↦
        cubeFreqSq L k ^ (0 : ℝ) * modeVecNormSq ((u.embed hL zero_le_two).hat k) :=
      (u.embed hL zero_le_two).summable_sobolev
    have hpt : ∀ k : TauCeti.PDE.Mode3,
        ‖u.hat k j‖ ^ 2 ≤
          cubeFreqSq L k ^ (0 : ℝ) * modeVecNormSq ((u.embed hL zero_le_two).hat k) := fun k ↦ by
      simp only [Real.rpow_zero, one_mul]
      rw [modeVecNormSq_def]
      exact Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖u.hat k l‖ ^ 2)
        (fun l _ ↦ sq_nonneg ‖u.hat k l‖) (Finset.mem_univ j)
    exact Summable.tsum_le_tsum hpt hl2 hs_all
  have hpoinc : L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖u.hat k j‖ ^ 2) ≤
      (2 * Real.pi)⁻¹ * Real.sqrt V := by
    have h1 := poincare_H_le_V hL (u.embed hL one_le_two)
    have heq : (u.embed hL one_le_two).embed hL zero_le_one = u.embed hL zero_le_two := by
      ext k j; rfl
    rw [heq] at h1
    have h2 : L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖u.hat k j‖ ^ 2) ≤
        L⁻¹ * Real.sqrt (normHSq L (u.embed hL zero_le_two)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h0_le) (inv_nonneg.mpr hL.le)
    have h3 : L⁻¹ * Real.sqrt (normHSq L (u.embed hL zero_le_two)) ≤
        (2 * Real.pi)⁻¹ * Real.sqrt V := by
      have hp_sqrt : Real.sqrt (normHSq L (u.embed hL zero_le_two)) ≤
          (L / (2 * Real.pi)) * Real.sqrt V := by
        have hpi : 0 < Real.pi := Real.pi_pos
        rw [← Real.sqrt_sq (by positivity : 0 ≤ L / (2 * Real.pi)),
          ← Real.sqrt_mul (sq_nonneg _), div_pow]
        have hrew : (L ^ 2 / (2 * Real.pi) ^ 2) * V = (lambda1 L)⁻¹ * V := by
          rw [lambda1_def]; field_simp; ring
        rw [hrew]
        exact Real.sqrt_le_sqrt h1
      calc L⁻¹ * Real.sqrt (normHSq L (u.embed hL zero_le_two))
          ≤ L⁻¹ * ((L / (2 * Real.pi)) * Real.sqrt V) :=
            mul_le_mul_of_nonneg_left hp_sqrt (inv_nonneg.mpr hL.le)
        _ = (2 * Real.pi)⁻¹ * Real.sqrt V := by
            field_simp [hL.ne', Real.pi_pos.ne']
    exact h2.trans h3
  have hgrad_le : ∀ i : Fin 3, L ^ 3 * ∑' k, cubeFreq L k i ^ 2 * ‖u.hat k j‖ ^ 2 ≤ V := by
    intro i
    dsimp only [V]
    rw [normVSq_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs_all : Summable fun k : TauCeti.PDE.Mode3 ↦
        cubeFreqSq L k ^ (1 : ℝ) * modeVecNormSq ((u.embed hL one_le_two).hat k) :=
      (u.embed hL one_le_two).summable_sobolev
    have hpt : ∀ k : TauCeti.PDE.Mode3,
        cubeFreq L k i ^ 2 * ‖u.hat k j‖ ^ 2 ≤
          cubeFreqSq L k ^ (1 : ℝ) * modeVecNormSq ((u.embed hL one_le_two).hat k) := fun k ↦ by
      simp only [Real.rpow_one]
      have hfreq : cubeFreq L k i ^ 2 ≤ cubeFreqSq L k := by
        rw [cubeFreqSq_eq]
        exact Finset.single_le_sum (f := fun l : Fin 3 ↦ cubeFreq L k l ^ 2)
          (fun l _ ↦ sq_nonneg (cubeFreq L k l)) (Finset.mem_univ i)
      have hcomp : ‖u.hat k j‖ ^ 2 ≤ modeVecNormSq (u.hat k) := by
        rw [modeVecNormSq_def]
        exact Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖u.hat k l‖ ^ 2)
          (fun l _ ↦ sq_nonneg ‖u.hat k l‖) (Finset.mem_univ j)
      exact mul_le_mul hfreq hcomp (sq_nonneg _) (cubeFreqSq_nonneg L k)
    exact Summable.tsum_le_tsum hpt (hh1 i) hs_all
  have hfac : ∀ i : Fin 3,
      L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖u.hat k j‖ ^ 2) +
        4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k i ^ 2 * ‖u.hat k j‖ ^ 2) ≤
      ((2 * Real.pi)⁻¹ + 4) * Real.sqrt V := fun i ↦ by
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hgrad_le i))
      (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  set F : Fin 3 → ℝ := fun i ↦ L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖u.hat k j‖ ^ 2) +
    4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k i ^ 2 * ‖u.hat k j‖ ^ 2)
  have h3 : F 0 * F 1 * F 2 ≤ (((2 * Real.pi)⁻¹ + 4) * Real.sqrt V) ^ 3 := by
    have hp01 := mul_le_mul (hfac 0) (hfac 1) (by positivity) (by positivity)
    have hp012 := mul_le_mul hp01 (hfac 2) (by positivity) (by positivity)
    linarith [show (((2 * Real.pi)⁻¹ + 4) * Real.sqrt V) ^ 3 =
      (((2 * Real.pi)⁻¹ + 4) * Real.sqrt V) * (((2 * Real.pi)⁻¹ + 4) * Real.sqrt V) *
        (((2 * Real.pi)⁻¹ + 4) * Real.sqrt V) by ring]
  have hprod : (F 0 * F 1 * F 2) ^ 2 ≤ (((2 * Real.pi)⁻¹ + 4) * Real.sqrt V) ^ 6 := by
    calc (F 0 * F 1 * F 2) ^ 2 ≤ ((((2 * Real.pi)⁻¹ + 4) * Real.sqrt V) ^ 3) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
      _ = (((2 * Real.pi)⁻¹ + 4) * Real.sqrt V) ^ 6 := by ring
  refine h6.trans (hprod.trans_eq ?_)
  rw [mul_pow, sobolevSixConst]
  congr 1
  calc Real.sqrt V ^ 6 = (Real.sqrt V ^ 2) ^ 3 := by ring
    _ = V ^ 3 := by rw [Real.sq_sqrt hV_nn]

private theorem integrableOn_and_setIntegral_pow_six_duCompPhys_le {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j r : Fin 3) :
    IntegrableOn (fun x ↦ duCompPhys hL u j r x ^ 6)
        (TauCeti.PDE.periodicBox L L (L / 2)) volume ∧
      ∫ x in TauCeti.PDE.periodicBox L L (L / 2), duCompPhys hL u j r x ^ 6 ≤
        sobolevSixConst * normDASq L u ^ 3 := by
  have hlp : MemLp (duCompPhys hL u j r) 2
      (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
    (TauCeti.PDE.memDomainHk_zero_iff_memLp
      (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp
      ((duCompPhys_mem hL u j r).1.mono (Nat.zero_le 1))
  let a := TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ u.hat m r)
  have ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k) :=
    TauCeti.PDE.fourierDerivCoeff_herm (L₁ := L) (L₂ := L) (h := L / 2) j (fun m ↦ u.herm m r)
  have hl2 : Summable fun k : TauCeti.PDE.Mode3 ↦ ‖a k‖ ^ 2 := by
    have hs := (u.embed hL one_le_two).summable_sobolev
    simp only [Real.rpow_one] at hs
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hs
    simp only [a, TauCeti.PDE.norm_fourierDerivCoeff, mul_pow, sq_abs]
    change cubeFreq L k j ^ 2 * ‖u.hat k r‖ ^ 2 ≤ cubeFreqSq L k * modeVecNormSq (u.hat k)
    have hfreq : cubeFreq L k j ^ 2 ≤ cubeFreqSq L k := by
      rw [cubeFreqSq_eq]
      exact Finset.single_le_sum (f := fun l : Fin 3 ↦ cubeFreq L k l ^ 2)
        (fun l _ ↦ sq_nonneg (cubeFreq L k l)) (Finset.mem_univ j)
    have hcomp : ‖u.hat k r‖ ^ 2 ≤ modeVecNormSq (u.hat k) := by
      rw [modeVecNormSq_def]
      exact Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖u.hat k l‖ ^ 2)
        (fun l _ ↦ sq_nonneg ‖u.hat k l‖) (Finset.mem_univ r)
    exact mul_le_mul hfreq hcomp (sq_nonneg _) (cubeFreqSq_nonneg L k)
  have hh1 : ∀ i : Fin 3, Summable fun k : TauCeti.PDE.Mode3 ↦ cubeFreq L k i ^ 2 * ‖a k‖ ^ 2 := by
    intro i
    have hs := u.summable_sobolev
    simp only [Real.rpow_two] at hs
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs
    simp only [a, TauCeti.PDE.norm_fourierDerivCoeff, mul_pow, sq_abs]
    change cubeFreq L k i ^ 2 * (cubeFreq L k j ^ 2 * ‖u.hat k r‖ ^ 2) ≤
      cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k)
    have hfi : cubeFreq L k i ^ 2 ≤ cubeFreqSq L k := by
      rw [cubeFreqSq_eq]
      exact Finset.single_le_sum (f := fun l : Fin 3 ↦ cubeFreq L k l ^ 2)
        (fun l _ ↦ sq_nonneg (cubeFreq L k l)) (Finset.mem_univ i)
    have hfj : cubeFreq L k j ^ 2 ≤ cubeFreqSq L k := by
      rw [cubeFreqSq_eq]
      exact Finset.single_le_sum (f := fun l : Fin 3 ↦ cubeFreq L k l ^ 2)
        (fun l _ ↦ sq_nonneg (cubeFreq L k l)) (Finset.mem_univ j)
    have hcomp : ‖u.hat k r‖ ^ 2 ≤ modeVecNormSq (u.hat k) := by
      rw [modeVecNormSq_def]
      exact Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖u.hat k l‖ ^ 2)
        (fun l _ ↦ sq_nonneg ‖u.hat k l‖) (Finset.mem_univ r)
    calc cubeFreq L k i ^ 2 * (cubeFreq L k j ^ 2 * ‖u.hat k r‖ ^ 2)
        ≤ cubeFreqSq L k * (cubeFreqSq L k * modeVecNormSq (u.hat k)) :=
          mul_le_mul hfi (mul_le_mul hfj hcomp (sq_nonneg _) (cubeFreqSq_nonneg L k))
            (by positivity) (cubeFreqSq_nonneg L k)
      _ = cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k) := by ring
  obtain ⟨hint6, h6⟩ := integrableOn_and_setIntegral_pow_six_le_of_h1 hL hlp ha_herm
    (duCompPhys_perFourierCoeff hL u j r) hl2 hh1
  refine ⟨hint6, ?_⟩
  set D := normDASq L u
  have hD_nn : 0 ≤ D := normDASq_nonneg hL.le u
  have h0_le : L ^ 3 * ∑' k, ‖a k‖ ^ 2 ≤ normVSq L (u.embed hL one_le_two) := by
    rw [normVSq_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs_all : Summable fun k : TauCeti.PDE.Mode3 ↦
        cubeFreqSq L k ^ (1 : ℝ) * modeVecNormSq ((u.embed hL one_le_two).hat k) :=
      (u.embed hL one_le_two).summable_sobolev
    have hpt : ∀ k : TauCeti.PDE.Mode3,
        ‖a k‖ ^ 2 ≤
          cubeFreqSq L k ^ (1 : ℝ) * modeVecNormSq ((u.embed hL one_le_two).hat k) := fun k ↦ by
      simp only [Real.rpow_one, a, TauCeti.PDE.norm_fourierDerivCoeff, mul_pow, sq_abs]
      change cubeFreq L k j ^ 2 * ‖u.hat k r‖ ^ 2 ≤ cubeFreqSq L k * modeVecNormSq (u.hat k)
      have hfreq : cubeFreq L k j ^ 2 ≤ cubeFreqSq L k := by
        rw [cubeFreqSq_eq]
        exact Finset.single_le_sum (f := fun l : Fin 3 ↦ cubeFreq L k l ^ 2)
          (fun l _ ↦ sq_nonneg (cubeFreq L k l)) (Finset.mem_univ j)
      have hcomp : ‖u.hat k r‖ ^ 2 ≤ modeVecNormSq (u.hat k) := by
        rw [modeVecNormSq_def]
        exact Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖u.hat k l‖ ^ 2)
          (fun l _ ↦ sq_nonneg ‖u.hat k l‖) (Finset.mem_univ r)
      exact mul_le_mul hfreq hcomp (sq_nonneg _) (cubeFreqSq_nonneg L k)
    exact Summable.tsum_le_tsum hpt hl2 hs_all
  have hpoinc : L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) ≤
      (2 * Real.pi)⁻¹ * Real.sqrt D := by
    have h1 := poincare_V_le_DA hL u
    have h2 : L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) ≤
        L⁻¹ * Real.sqrt (normVSq L (u.embed hL one_le_two)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h0_le) (inv_nonneg.mpr hL.le)
    have h3 : L⁻¹ * Real.sqrt (normVSq L (u.embed hL one_le_two)) ≤
        (2 * Real.pi)⁻¹ * Real.sqrt D := by
      have hp_sqrt : Real.sqrt (normVSq L (u.embed hL one_le_two)) ≤
          (L / (2 * Real.pi)) * Real.sqrt D := by
        have hpi : 0 < Real.pi := Real.pi_pos
        rw [← Real.sqrt_sq (by positivity : 0 ≤ L / (2 * Real.pi)),
          ← Real.sqrt_mul (sq_nonneg _), div_pow]
        have hrew : (L ^ 2 / (2 * Real.pi) ^ 2) * D = (lambda1 L)⁻¹ * D := by
          rw [lambda1_def]; field_simp; ring
        rw [hrew]
        exact Real.sqrt_le_sqrt h1
      calc L⁻¹ * Real.sqrt (normVSq L (u.embed hL one_le_two))
          ≤ L⁻¹ * ((L / (2 * Real.pi)) * Real.sqrt D) :=
            mul_le_mul_of_nonneg_left hp_sqrt (inv_nonneg.mpr hL.le)
        _ = (2 * Real.pi)⁻¹ * Real.sqrt D := by
            field_simp [hL.ne', Real.pi_pos.ne']
    exact h2.trans h3
  have hgrad_le : ∀ i : Fin 3, L ^ 3 * ∑' k, cubeFreq L k i ^ 2 * ‖a k‖ ^ 2 ≤ D := by
    intro i
    dsimp only [D]
    rw [normDASq_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs_all : Summable fun k : TauCeti.PDE.Mode3 ↦
        cubeFreqSq L k ^ (2 : ℝ) * modeVecNormSq (u.hat k) := u.summable_sobolev
    have hpt : ∀ k : TauCeti.PDE.Mode3,
        cubeFreq L k i ^ 2 * ‖a k‖ ^ 2 ≤
          cubeFreqSq L k ^ (2 : ℝ) * modeVecNormSq (u.hat k) := fun k ↦ by
      simp only [Real.rpow_two, a, TauCeti.PDE.norm_fourierDerivCoeff, mul_pow, sq_abs]
      change cubeFreq L k i ^ 2 * (cubeFreq L k j ^ 2 * ‖u.hat k r‖ ^ 2) ≤
        cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k)
      have hfi : cubeFreq L k i ^ 2 ≤ cubeFreqSq L k := by
        rw [cubeFreqSq_eq]
        exact Finset.single_le_sum (f := fun l : Fin 3 ↦ cubeFreq L k l ^ 2)
          (fun l _ ↦ sq_nonneg (cubeFreq L k l)) (Finset.mem_univ i)
      have hfj : cubeFreq L k j ^ 2 ≤ cubeFreqSq L k := by
        rw [cubeFreqSq_eq]
        exact Finset.single_le_sum (f := fun l : Fin 3 ↦ cubeFreq L k l ^ 2)
          (fun l _ ↦ sq_nonneg (cubeFreq L k l)) (Finset.mem_univ j)
      have hcomp : ‖u.hat k r‖ ^ 2 ≤ modeVecNormSq (u.hat k) := by
        rw [modeVecNormSq_def]
        exact Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖u.hat k l‖ ^ 2)
          (fun l _ ↦ sq_nonneg ‖u.hat k l‖) (Finset.mem_univ r)
      calc cubeFreq L k i ^ 2 * (cubeFreq L k j ^ 2 * ‖u.hat k r‖ ^ 2)
          ≤ cubeFreqSq L k * (cubeFreqSq L k * modeVecNormSq (u.hat k)) :=
            mul_le_mul hfi (mul_le_mul hfj hcomp (sq_nonneg _) (cubeFreqSq_nonneg L k))
              (by positivity) (cubeFreqSq_nonneg L k)
        _ = cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k) := by ring
    exact Summable.tsum_le_tsum hpt (hh1 i) hs_all
  have hfac : ∀ i : Fin 3,
      L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
        4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k i ^ 2 * ‖a k‖ ^ 2) ≤
      ((2 * Real.pi)⁻¹ + 4) * Real.sqrt D := fun i ↦ by
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hgrad_le i))
      (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  refine h6.trans ?_
  set F : Fin 3 → ℝ := fun i ↦ L⁻¹ * Real.sqrt (L ^ 3 * ∑' k, ‖a k‖ ^ 2) +
    4 * Real.sqrt (L ^ 3 * ∑' k, cubeFreq L k i ^ 2 * ‖a k‖ ^ 2)
  have h3 : F 0 * F 1 * F 2 ≤ (((2 * Real.pi)⁻¹ + 4) * Real.sqrt D) ^ 3 := by
    have hp01 := mul_le_mul (hfac 0) (hfac 1) (by positivity) (by positivity)
    have hp012 := mul_le_mul hp01 (hfac 2) (by positivity) (by positivity)
    linarith [show (((2 * Real.pi)⁻¹ + 4) * Real.sqrt D) ^ 3 =
      (((2 * Real.pi)⁻¹ + 4) * Real.sqrt D) * (((2 * Real.pi)⁻¹ + 4) * Real.sqrt D) *
        (((2 * Real.pi)⁻¹ + 4) * Real.sqrt D) by ring]
  have hprod : (F 0 * F 1 * F 2) ^ 2 ≤ (((2 * Real.pi)⁻¹ + 4) * Real.sqrt D) ^ 6 := by
    calc (F 0 * F 1 * F 2) ^ 2 ≤ ((((2 * Real.pi)⁻¹ + 4) * Real.sqrt D) ^ 3) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
      _ = (((2 * Real.pi)⁻¹ + 4) * Real.sqrt D) ^ 6 := by ring
  refine hprod.trans_eq ?_
  rw [mul_pow, sobolevSixConst]
  congr 1
  calc Real.sqrt D ^ 6 = (Real.sqrt D ^ 2) ^ 3 := by ring
    _ = D ^ 3 := by rw [Real.sq_sqrt hD_nn]

/-- Dimensionless 3D periodic $H^1 \hookrightarrow L^6$ bound on first derivatives
$\partial_j u_r$ (`09-03.tex:251`):
$\int_\Omega (\partial_j u_r(x))^6\,dx \le C_6 \|Au\|_H^6$. -/
theorem setIntegral_pow_six_duCompPhys_le {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j r : Fin 3) :
    ∫ x in TauCeti.PDE.periodicBox L L (L / 2), duCompPhys hL u j r x ^ 6 ≤
      sobolevSixConst * normDASq L u ^ 3 :=
  (integrableOn_and_setIntegral_pow_six_duCompPhys_le hL u j r).2

theorem integrableOn_pow_six_duCompPhys {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j r : Fin 3) :
    IntegrableOn (fun x ↦ duCompPhys hL u j r x ^ 6)
      (TauCeti.PDE.periodicBox L L (L / 2)) volume :=
  (integrableOn_and_setIntegral_pow_six_duCompPhys_le hL u j r).1

/-! ### 3. 3D Gagliardo–Nirenberg $L^4$ and $L^3$ estimates -/

theorem setIntegral_pow_four_uCompPhys_le {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j : Fin 3) :
    ∫ x in TauCeti.PDE.periodicBox L L (L / 2), uCompPhys L u j x ^ 4 ≤
      Real.sqrt sobolevSixConst * Real.sqrt (normHSq L (u.embed hL zero_le_two)) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ 3 := by
  let μ := volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))
  have hcont : Continuous (uCompPhys L u j) :=
    TauCeti.PDE.continuous_fourierEval
      (TauCeti.PDE.summable_norm_of_summable_modeWeight_two hL hL (half_pos hL)
        (summable_vvel2_comp_h2_sob hL u j))
  have h4 := TauCeti.PDE.sq_integral_pow_four_le (μ := μ)
    (TauCeti.PDE.integrableOn_periodicBox_of_continuous (hcont.pow 2))
    (TauCeti.PDE.integrableOn_periodicBox_of_continuous (hcont.pow 4))
    (TauCeti.PDE.integrableOn_periodicBox_of_continuous (hcont.pow 6))
  have h2 := setIntegral_sq_uCompPhys_le_normHSq hL u j
  have h6 := setIntegral_pow_six_uCompPhys_le hL u j
  have h4_nn : 0 ≤ ∫ x, uCompPhys L u j x ^ 4 ∂μ :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (n := 4) (by decide) _
  have h2_nn : 0 ≤ ∫ x, uCompPhys L u j x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h6_nn : 0 ≤ ∫ x, uCompPhys L u j x ^ 6 ∂μ :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (n := 6) (by decide) _
  have hV_nn : 0 ≤ normVSq L (u.embed hL one_le_two) := normVSq_nonneg hL.le _
  have hsq_le : (∫ x, uCompPhys L u j x ^ 4 ∂μ) ^ 2 ≤
      (Real.sqrt sobolevSixConst * Real.sqrt (normHSq L (u.embed hL zero_le_two)) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ 3) ^ 2 := by
    calc (∫ x, uCompPhys L u j x ^ 4 ∂μ) ^ 2
        ≤ (∫ x, uCompPhys L u j x ^ 2 ∂μ) * (∫ x, uCompPhys L u j x ^ 6 ∂μ) := h4
      _ ≤ normHSq L (u.embed hL zero_le_two) *
            (sobolevSixConst * normVSq L (u.embed hL one_le_two) ^ 3) :=
          mul_le_mul h2 h6 h6_nn (normHSq_nonneg hL.le _)
      _ = (Real.sqrt sobolevSixConst * Real.sqrt (normHSq L (u.embed hL zero_le_two)) *
            Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ 3) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt sobolevSixConst_pos.le,
            Real.sq_sqrt (normHSq_nonneg hL.le _), ← pow_mul, mul_comm 3 2, pow_mul,
            Real.sq_sqrt hV_nn]
          ring
  nlinarith [show (0 : ℝ) ≤ Real.sqrt sobolevSixConst *
    Real.sqrt (normHSq L (u.embed hL zero_le_two)) *
    Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ 3 by positivity]

/-- Dimensionless 3D Gagliardo–Nirenberg $L^4$ bound on first derivatives $\partial_j u_r$
(`09-03.tex:251`, `400`, `488`):
$\int_\Omega (\partial_j u_r(x))^4\,dx \le C_6^{1/2} \|\nabla u\|_H \|Au\|_H^3$. -/
theorem setIntegral_pow_four_duCompPhys_le {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j r : Fin 3) :
    ∫ x in TauCeti.PDE.periodicBox L L (L / 2), duCompPhys hL u j r x ^ 4 ≤
      Real.sqrt sobolevSixConst * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
        Real.sqrt (normDASq L u) ^ 3 := by
  let μ := volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))
  have hlp : MemLp (duCompPhys hL u j r) 2 μ :=
    (TauCeti.PDE.memDomainHk_zero_iff_memLp
      (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp
      ((duCompPhys_mem hL u j r).1.mono (Nat.zero_le 1))
  have h2_int : Integrable (fun x ↦ duCompPhys hL u j r x ^ 2) μ := hlp.integrable_sq
  have h6_int : Integrable (fun x ↦ duCompPhys hL u j r x ^ 6) μ :=
    (integrableOn_and_setIntegral_pow_six_duCompPhys_le hL u j r).1
  have h4_int : Integrable (fun x ↦ duCompPhys hL u j r x ^ 4) μ := by
    refine (h2_int.add h6_int).mono' (hlp.aestronglyMeasurable.pow 4) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (Even.pow_nonneg (n := 4) (by decide) (duCompPhys hL u j r x))]
    have hsq : 0 ≤ duCompPhys hL u j r x ^ 2 * (duCompPhys hL u j r x ^ 2 - 1) ^ 2 := by
      positivity
    linarith [show duCompPhys hL u j r x ^ 2 * (duCompPhys hL u j r x ^ 2 - 1) ^ 2 =
      duCompPhys hL u j r x ^ 6 - 2 * duCompPhys hL u j r x ^ 4 + duCompPhys hL u j r x ^ 2 by ring,
      Even.pow_nonneg (n := 4) (by decide) (duCompPhys hL u j r x)]
  have h4 := TauCeti.PDE.sq_integral_pow_four_le (μ := μ) h2_int h4_int h6_int
  have h2 := setIntegral_sq_duCompPhys_le_normVSq hL u j r
  have h6 := setIntegral_pow_six_duCompPhys_le hL u j r
  have h4_nn : 0 ≤ ∫ x, duCompPhys hL u j r x ^ 4 ∂μ :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (n := 4) (by decide) _
  have h2_nn : 0 ≤ ∫ x, duCompPhys hL u j r x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h6_nn : 0 ≤ ∫ x, duCompPhys hL u j r x ^ 6 ∂μ :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (n := 6) (by decide) _
  have hV_nn : 0 ≤ normVSq L (u.embed hL one_le_two) := normVSq_nonneg hL.le _
  have hD_nn : 0 ≤ normDASq L u := normDASq_nonneg hL.le u
  have hsq_le : (∫ x, duCompPhys hL u j r x ^ 4 ∂μ) ^ 2 ≤
      (Real.sqrt sobolevSixConst * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
        Real.sqrt (normDASq L u) ^ 3) ^ 2 := by
    calc (∫ x, duCompPhys hL u j r x ^ 4 ∂μ) ^ 2
        ≤ (∫ x, duCompPhys hL u j r x ^ 2 ∂μ) * (∫ x, duCompPhys hL u j r x ^ 6 ∂μ) := h4
      _ ≤ normVSq L (u.embed hL one_le_two) * (sobolevSixConst * normDASq L u ^ 3) :=
          mul_le_mul h2 h6 h6_nn hV_nn
      _ = (Real.sqrt sobolevSixConst * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
            Real.sqrt (normDASq L u) ^ 3) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt sobolevSixConst_pos.le,
            Real.sq_sqrt hV_nn, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hD_nn]
          ring
  nlinarith [show (0 : ℝ) ≤ Real.sqrt sobolevSixConst *
    Real.sqrt (normVSq L (u.embed hL one_le_two)) * Real.sqrt (normDASq L u) ^ 3 by positivity]

/-- Dimensionless 3D Gagliardo–Nirenberg $L^3$ bound on first derivatives $\partial_j u_r$
(`09-03.tex:251`, `610`):
$\int_\Omega |\partial_j u_r(x)|^3\,dx \le C_6^{1/4} \|\nabla u\|_H^{3/2} \|Au\|_H^{3/2}$. -/
theorem setIntegral_cube_abs_duCompPhys_le {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j r : Fin 3) :
    ∫ x in TauCeti.PDE.periodicBox L L (L / 2), |duCompPhys hL u j r x| ^ 3 ≤
      Real.sqrt (Real.sqrt sobolevSixConst) *
        Real.sqrt (Real.sqrt (normVSq L (u.embed hL one_le_two))) ^ 3 *
        Real.sqrt (Real.sqrt (normDASq L u)) ^ 3 := by
  let μ := volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))
  have hlp : MemLp (duCompPhys hL u j r) 2 μ :=
    (TauCeti.PDE.memDomainHk_zero_iff_memLp
      (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp
      ((duCompPhys_mem hL u j r).1.mono (Nat.zero_le 1))
  have h2_int : Integrable (fun x ↦ duCompPhys hL u j r x ^ 2) μ := hlp.integrable_sq
  have h6_int : Integrable (fun x ↦ duCompPhys hL u j r x ^ 6) μ :=
    (integrableOn_and_setIntegral_pow_six_duCompPhys_le hL u j r).1
  have h4_int : Integrable (fun x ↦ duCompPhys hL u j r x ^ 4) μ := by
    refine (h2_int.add h6_int).mono' (hlp.aestronglyMeasurable.pow 4) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (Even.pow_nonneg (n := 4) (by decide) (duCompPhys hL u j r x))]
    have hsq : 0 ≤ duCompPhys hL u j r x ^ 2 * (duCompPhys hL u j r x ^ 2 - 1) ^ 2 := by
      positivity
    linarith [show duCompPhys hL u j r x ^ 2 * (duCompPhys hL u j r x ^ 2 - 1) ^ 2 =
      duCompPhys hL u j r x ^ 6 - 2 * duCompPhys hL u j r x ^ 4 + duCompPhys hL u j r x ^ 2 by ring,
      Even.pow_nonneg (n := 4) (by decide) (duCompPhys hL u j r x)]
  have h3_int : Integrable (fun x ↦ |duCompPhys hL u j r x| ^ 3) μ := by
    refine (h2_int.add h4_int).mono' (hlp.aestronglyMeasurable.norm.pow 3)
      (ae_of_all _ fun x ↦ ?_)
    set t := |duCompPhys hL u j r x|
    have ht : 0 ≤ t := abs_nonneg _
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht 3)]
    have ht2 : t ^ 2 = duCompPhys hL u j r x ^ 2 := sq_abs _
    have ht4 : t ^ 4 = duCompPhys hL u j r x ^ 4 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (duCompPhys hL u j r x ^ 2) ^ 2 := by rw [ht2]
        _ = duCompPhys hL u j r x ^ 4 := by ring
    have hsq : 0 ≤ t ^ 2 * (t - 1) ^ 2 := by positivity
    nlinarith [ht2, ht4]
  have h3 := TauCeti.PDE.pow_four_integral_cube_abs_le (μ := μ) h2_int h3_int h4_int h6_int
  have h2 := setIntegral_sq_duCompPhys_le_normVSq hL u j r
  have h6 := setIntegral_pow_six_duCompPhys_le hL u j r
  have h3_nn : 0 ≤ ∫ x, |duCompPhys hL u j r x| ^ 3 ∂μ :=
    integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have h2_nn : 0 ≤ ∫ x, duCompPhys hL u j r x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h6_nn : 0 ≤ ∫ x, duCompPhys hL u j r x ^ 6 ∂μ :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (n := 6) (by decide) _
  have hV_nn : 0 ≤ normVSq L (u.embed hL one_le_two) := normVSq_nonneg hL.le _
  have hD_nn : 0 ≤ normDASq L u := normDASq_nonneg hL.le u
  set B := Real.sqrt (Real.sqrt sobolevSixConst) *
    Real.sqrt (Real.sqrt (normVSq L (u.embed hL one_le_two))) ^ 3 *
    Real.sqrt (Real.sqrt (normDASq L u)) ^ 3
  have hB_nn : 0 ≤ B := by positivity
  have hB4 : B ^ 4 = sobolevSixConst * normVSq L (u.embed hL one_le_two) ^ 3 *
      normDASq L u ^ 3 := by
    have hpow4_sqrt : ∀ {a : ℝ}, 0 ≤ a → Real.sqrt (Real.sqrt a) ^ 4 = a := fun {a} ha ↦ by
      calc Real.sqrt (Real.sqrt a) ^ 4 = (Real.sqrt (Real.sqrt a) ^ 2) ^ 2 := by ring
        _ = Real.sqrt a ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = a := Real.sq_sqrt ha
    calc B ^ 4 = Real.sqrt (Real.sqrt sobolevSixConst) ^ 4 *
          (Real.sqrt (Real.sqrt (normVSq L (u.embed hL one_le_two))) ^ 4) ^ 3 *
          (Real.sqrt (Real.sqrt (normDASq L u)) ^ 4) ^ 3 := by dsimp only [B]; ring
      _ = sobolevSixConst * normVSq L (u.embed hL one_le_two) ^ 3 * normDASq L u ^ 3 := by
          rw [hpow4_sqrt sobolevSixConst_pos.le, hpow4_sqrt hV_nn, hpow4_sqrt hD_nn]
  have hpow4 : (∫ x, |duCompPhys hL u j r x| ^ 3 ∂μ) ^ 4 ≤ B ^ 4 := by
    rw [hB4]
    calc (∫ x, |duCompPhys hL u j r x| ^ 3 ∂μ) ^ 4
        ≤ (∫ x, duCompPhys hL u j r x ^ 2 ∂μ) ^ 3 * (∫ x, duCompPhys hL u j r x ^ 6 ∂μ) := h3
      _ ≤ normVSq L (u.embed hL one_le_two) ^ 3 * (sobolevSixConst * normDASq L u ^ 3) :=
          mul_le_mul (pow_le_pow_left₀ h2_nn h2 3) h6 h6_nn (pow_nonneg hV_nn 3)
      _ = sobolevSixConst * normVSq L (u.embed hL one_le_two) ^ 3 * normDASq L u ^ 3 := by ring
  have hpow2 : ((∫ x, |duCompPhys hL u j r x| ^ 3 ∂μ) ^ 2) ^ 2 ≤ (B ^ 2) ^ 2 := by
    calc ((∫ x, |duCompPhys hL u j r x| ^ 3 ∂μ) ^ 2) ^ 2
        = (∫ x, |duCompPhys hL u j r x| ^ 3 ∂μ) ^ 4 := by ring
      _ ≤ B ^ 4 := hpow4
      _ = (B ^ 2) ^ 2 := by ring
  have hsq : (∫ x, |duCompPhys hL u j r x| ^ 3 ∂μ) ^ 2 ≤ B ^ 2 := by
    nlinarith [sq_nonneg (∫ x, |duCompPhys hL u j r x| ^ 3 ∂μ), sq_nonneg B]
  nlinarith

/-! ### 4. Dimensionless 3D Agmon $L^\infty$ estimates -/

/-- Dimensionless 3D periodic Agmon $L^\infty$ constant
$\sqrt{\frac{26}{8\pi^3}} + \sqrt{\frac{52}{8\pi^3}}$ (`09-03.tex:251`, `613`). -/
@[expose] def agmonConst : ℝ :=
  Real.sqrt (26 / (8 * Real.pi ^ 3)) + Real.sqrt (52 / (8 * Real.pi ^ 3))

theorem agmonConst_pos : 0 < agmonConst := by
  rw [agmonConst]
  have := Real.pi_pos
  positivity

private theorem card_modeBox (N : ℕ) : (TauCeti.PDE.modeBox N).card = (2 * N + 1) ^ 3 := by
  have heq : TauCeti.PDE.modeBox N =
      Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(N : ℤ)) N := by
    ext k
    rw [TauCeti.PDE.mem_modeBox_iff, Fintype.mem_piFinset]
    simp only [Finset.mem_Icc]
  rw [heq, Fintype.card_piFinset, Fin.prod_univ_three]
  simp only [Int.card_Icc]
  have hc : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [hc]
  ring

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.biUnion f, g b ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hsub : ∑ b ∈ f a ∪ s.biUnion f, g b ≤ ∑ b ∈ f a, g b + ∑ b ∈ s.biUnion f, g b := by
        linarith [Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g),
          Finset.sum_nonneg (s := f a ∩ s.biUnion f) (fun b _ ↦ hg b)]
      exact hsub.trans (add_le_add_right ih _)

private theorem card_modeBox_sdiff {m : ℕ} (hm : 1 ≤ m) :
    ((TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1)).card : ℝ) ≤ 26 * (m : ℝ) ^ 2 := by
  have hsub := TauCeti.PDE.modeBox_mono (Nat.sub_le m 1)
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [card_modeBox, card_modeBox] at hcard
  have hcast : ((TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1)).card : ℝ) =
      (2 * (m : ℝ) + 1) ^ 3 - (2 * ((m : ℝ) - 1) + 1) ^ 3 := by
    have hnat : (((TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1)).card +
        (2 * (m - 1) + 1) ^ 3 : ℕ) : ℝ) = (((2 * m + 1) ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm] at hnat
    push_cast at hnat
    linarith
  rw [hcast]
  have hm1 : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  nlinarith [sq_nonneg ((m : ℝ) - 1)]

private theorem freqSq_ge_of_not_mem_modeBox {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    {k : TauCeti.PDE.Mode3} (hk : k ∉ TauCeti.PDE.modeBox (m - 1)) :
    (2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2 ≤ cubeFreqSq L k := by
  rw [TauCeti.PDE.mem_modeBox_iff, not_forall] at hk
  obtain ⟨j, hj⟩ := hk
  have habs : (m : ℝ) ≤ |(k j : ℝ)| := by
    have hm_sub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub hm
    rw [hm_sub] at hj
    have : (m : ℤ) ≤ |k j| := by
      rcases le_total 0 (k j) with hk_nn | hk_neg
      · rw [abs_of_nonneg hk_nn]; omega
      · rw [abs_of_nonpos hk_neg]; omega
    exact_mod_cast this
  have hfreq : (2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2 ≤ cubeFreq L k j ^ 2 := by
    rw [cubeFreq_eq]
    have heq : (2 * Real.pi * (k j : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * |(k j : ℝ)| ^ 2 := by
      rw [sq_abs]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) habs 2) (by positivity)
  refine hfreq.trans ?_
  rw [cubeFreqSq_eq]
  exact Finset.single_le_sum (f := fun i : Fin 3 ↦ cubeFreq L k i ^ 2)
    (fun i _ ↦ sq_nonneg (cubeFreq L k i)) (Finset.mem_univ j)

private theorem sum_inv_cubeFreqSq_modeBox_le {L : ℝ} (hL : 0 < L) (M : ℕ) :
    ∑ k ∈ TauCeti.PDE.modeBox M \ {0}, (cubeFreqSq L k)⁻¹ ≤
      26 * (M : ℝ) * (L / (2 * Real.pi)) ^ 2 := by
  have hcov : TauCeti.PDE.modeBox M \ {0} ⊆
      Finset.biUnion (Finset.Icc 1 M)
        (fun m ↦ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1)) := by
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_singleton, TauCeti.PDE.mem_modeBox_iff] at hk
    obtain ⟨hkM, hk0⟩ := hk
    let m : ℕ := max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)
    have hm1 : 1 ≤ m := by
      by_contra hlt
      have hm0 : m = 0 := by omega
      apply hk0
      ext j
      fin_cases j <;> dsimp [m] at hm0 <;> simp <;> omega
    have hmM : m ≤ M := by
      have h0 := hkM 0; have h1 := hkM 1; have h2 := hkM 2
      dsimp [m]; omega
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmM⟩, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · rw [TauCeti.PDE.mem_modeBox_iff]
      intro j
      fin_cases j <;> dsimp [m] <;> constructor <;> omega
    · rw [TauCeti.PDE.mem_modeBox_iff, not_forall]
      by_cases h0 : (k 0).natAbs = m
      · refine ⟨0, fun h ↦ by omega⟩
      · by_cases h1 : (k 1).natAbs = m
        · refine ⟨1, fun h ↦ by omega⟩
        · refine ⟨2, fun h ↦ by dsimp [m] at h0 h1 ⊢; omega⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  calc ∑ k ∈ TauCeti.PDE.modeBox M \ {0}, (cubeFreqSq L k)⁻¹
      ≤ ∑ k ∈ Finset.biUnion (Finset.Icc 1 M)
          (fun m ↦ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1)), (cubeFreqSq L k)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov
          fun _ _ _ ↦ inv_nonneg.mpr (cubeFreqSq_nonneg L _)
    _ ≤ ∑ m ∈ Finset.Icc 1 M,
          ∑ k ∈ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1), (cubeFreqSq L k)⁻¹ :=
        sum_biUnion_le_of_nonneg _ _ fun _ ↦ inv_nonneg.mpr (cubeFreqSq_nonneg L _)
    _ ≤ ∑ m ∈ Finset.Icc 1 M, 26 * (L / (2 * Real.pi)) ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hpt : ∀ k ∈ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1),
            (cubeFreqSq L k)⁻¹ ≤ ((2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2)⁻¹ := fun k hk ↦
          inv_anti₀ (by positivity)
            (freqSq_ge_of_not_mem_modeBox hL hm1 (Finset.mem_sdiff.mp hk).2)
        calc ∑ k ∈ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1), (cubeFreqSq L k)⁻¹
            ≤ ∑ _k ∈ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1),
                ((2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hpt
          _ = ((TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1)).card : ℝ) *
                ((2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2)⁻¹ := by simp
          _ ≤ (26 * (m : ℝ) ^ 2) * ((2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (card_modeBox_sdiff hm1) (by positivity)
          _ = 26 * (L / (2 * Real.pi)) ^ 2 := by
              field_simp [hL.ne', hpi.ne', hm_pos.ne']
    _ = 26 * (M : ℝ) * (L / (2 * Real.pi)) ^ 2 := by
        simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
        ring

private theorem summable_inv_cubeFreqSq_sq_compl {L : ℝ} (hL : 0 < L) (M : ℕ) :
    Summable fun x : {k : TauCeti.PDE.Mode3 // k ∉ TauCeti.PDE.modeBox M} ↦
      ((cubeFreqSq L x.1) ^ 2)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hw := Summable.subtype (TauCeti.PDE.summable_inv_modeWeight_two hL hL (half_pos hL))
    (fun k : TauCeti.PDE.Mode3 ↦ k ∉ TauCeti.PDE.modeBox M)
  let C : ℝ := (1 + (L / (2 * Real.pi)) ^ 2) ^ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) (hw.mul_left C)
  have hfreq : (2 * Real.pi / L) ^ 2 ≤ cubeFreqSq L x.1 := by
    have h1 := freqSq_ge_of_not_mem_modeBox hL (m := M + 1) (by omega)
      (by simpa using x.2)
    have hm1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
    have hm2 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (2 * Real.pi / L)]
  have hfreq_pos : 0 < cubeFreqSq L x.1 := lt_of_lt_of_le (by positivity) hfreq
  have hw_le : TauCeti.PDE.modeWeight L L (L / 2) 2 x.1 ≤ C * cubeFreqSq L x.1 ^ 2 := by
    have hwdef : TauCeti.PDE.modeWeight L L (L / 2) 2 x.1 = (1 + cubeFreqSq L x.1) ^ 2 := by
      rw [TauCeti.PDE.modeWeight_def]; rfl
    rw [hwdef]
    have h1 : 1 ≤ (L / (2 * Real.pi)) ^ 2 * cubeFreqSq L x.1 := by
      have : (2 * Real.pi / L) ^ 2 * (L / (2 * Real.pi)) ^ 2 = 1 := by
        field_simp [hL.ne', hpi.ne']
      nlinarith [sq_nonneg (L / (2 * Real.pi))]
    have hbase : 1 + cubeFreqSq L x.1 ≤ (1 + (L / (2 * Real.pi)) ^ 2) * cubeFreqSq L x.1 := by
      linarith
    calc (1 + cubeFreqSq L x.1) ^ 2
        ≤ ((1 + (L / (2 * Real.pi)) ^ 2) * cubeFreqSq L x.1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hbase 2
      _ = C * cubeFreqSq L x.1 ^ 2 := by dsimp [C]; ring
  have hinv := inv_anti₀ (TauCeti.PDE.modeWeight_pos 2 x.1) hw_le
  calc ((cubeFreqSq L x.1) ^ 2)⁻¹
      = C * (C * cubeFreqSq L x.1 ^ 2)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ C * (TauCeti.PDE.modeWeight L L (L / 2) 2 x.1)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)

private theorem sum_Icc_telescoping (M N : ℕ) (_hM : 1 ≤ M) (hMN : M + 1 ≤ N) :
    ∑ m ∈ Finset.Icc (M + 1) N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
      1 / (M : ℝ) - 1 / (N : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_add, Nat.cast_one]
      ring
  | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : M + 1 ≤ k + 1), ih]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

private theorem tsum_inv_cubeFreqSq_sq_compl_le {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 1 ≤ M) :
    ∑' x : {k : TauCeti.PDE.Mode3 // k ∉ TauCeti.PDE.modeBox M}, ((cubeFreqSq L x.1) ^ 2)⁻¹ ≤
      26 * (L / (2 * Real.pi)) ^ 4 / (M : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ ?_
  let N : ℕ := max (M + 1) (F.sup fun x ↦ (x.1 0).natAbs + (x.1 1).natAbs + (x.1 2).natAbs)
  have hMN : M + 1 ≤ N := le_max_left _ _
  have hF_sub : F.image Subtype.val ⊆ Finset.biUnion (Finset.Icc (M + 1) N)
      (fun m ↦ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1)) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hxF, rfl⟩
    let m : ℕ := max (x.1 0).natAbs (max (x.1 1).natAbs (x.1 2).natAbs)
    have hm_gt : M < m := by
      by_contra hle
      apply x.2
      rw [TauCeti.PDE.mem_modeBox_iff]
      intro j
      fin_cases j <;> dsimp [m] at hle ⊢ <;> constructor <;> omega
    have hmN : m ≤ N := by
      have hsup : (x.1 0).natAbs + (x.1 1).natAbs + (x.1 2).natAbs ≤ N :=
        (Finset.le_sup (f := fun y : {k // k ∉ TauCeti.PDE.modeBox M} ↦
          (y.1 0).natAbs + (y.1 1).natAbs + (y.1 2).natAbs) hxF).trans (le_max_right _ _)
      dsimp [m]; omega
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, hmN⟩, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · rw [TauCeti.PDE.mem_modeBox_iff]
      intro j
      fin_cases j <;> dsimp [m] <;> constructor <;> omega
    · rw [TauCeti.PDE.mem_modeBox_iff, not_forall]
      by_cases h0 : (x.1 0).natAbs = m
      · refine ⟨0, fun h ↦ by omega⟩
      · by_cases h1 : (x.1 1).natAbs = m
        · refine ⟨1, fun h ↦ by omega⟩
        · refine ⟨2, fun h ↦ by dsimp [m] at h0 h1 ⊢; omega⟩
  have hsum_F : ∑ x ∈ F, ((cubeFreqSq L x.1) ^ 2)⁻¹ =
      ∑ k ∈ F.image Subtype.val, ((cubeFreqSq L k) ^ 2)⁻¹ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  rw [hsum_F]
  calc ∑ k ∈ F.image Subtype.val, ((cubeFreqSq L k) ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.biUnion (Finset.Icc (M + 1) N)
          (fun m ↦ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1)),
          ((cubeFreqSq L k) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ by positivity
    _ ≤ ∑ m ∈ Finset.Icc (M + 1) N,
          ∑ k ∈ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1), ((cubeFreqSq L k) ^ 2)⁻¹ :=
        sum_biUnion_le_of_nonneg _ _ fun _ ↦ by positivity
    _ ≤ ∑ m ∈ Finset.Icc (M + 1) N,
          26 * (L / (2 * Real.pi)) ^ 4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_ge : M + 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm1 : 1 ≤ m := by omega
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
          linarith
        have hpt : ∀ k ∈ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1),
            ((cubeFreqSq L k) ^ 2)⁻¹ ≤ (((2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2) ^ 2)⁻¹ := fun k hk ↦
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
            (freqSq_ge_of_not_mem_modeBox hL hm1 (Finset.mem_sdiff.mp hk).2) 2)
        calc ∑ k ∈ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1), ((cubeFreqSq L k) ^ 2)⁻¹
            ≤ ∑ _k ∈ TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1),
                (((2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2) ^ 2)⁻¹ := Finset.sum_le_sum hpt
          _ = ((TauCeti.PDE.modeBox m \ TauCeti.PDE.modeBox (m - 1)).card : ℝ) *
                (((2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2) ^ 2)⁻¹ := by simp
          _ ≤ (26 * (m : ℝ) ^ 2) * (((2 * Real.pi / L) ^ 2 * (m : ℝ) ^ 2) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (card_modeBox_sdiff hm1) (by positivity)
          _ = 26 * (L / (2 * Real.pi)) ^ 4 * ((m : ℝ) ^ 2)⁻¹ := by
              field_simp [hL.ne', hpi.ne', hm_pos.ne']
          _ ≤ 26 * (L / (2 * Real.pi)) ^ 4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hdiff : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
                field_simp [hm_pos.ne', hm_sub_pos.ne']; ring
              rw [hdiff, one_div]
              exact inv_anti₀ (by positivity) (by nlinarith)
    _ = 26 * (L / (2 * Real.pi)) ^ 4 *
          ∑ m ∈ Finset.Icc (M + 1) N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 26 * (L / (2 * Real.pi)) ^ 4 / (M : ℝ) := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_Icc_telescoping M N hM hMN, one_div, one_div]
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        linarith [inv_nonneg.mpr hN_pos.le]

/-- Dimensionless 3D periodic Agmon $L^\infty$ inequality (`09-03.tex:251`):
$\|g\|_{L^\infty} \le C_A \|\nabla g\|_H^{1/2} \|Ag\|_H^{1/2}$ for $g \in \dot{V}_2$. -/
theorem abs_uCompPhys_le_agmon {L : ℝ} (hL : 0 < L)
    (g : VVelField L 2) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    |uCompPhys L g j x| ≤
      agmonConst *
        Real.sqrt (Real.sqrt (normVSq L (g.embed hL one_le_two))) *
        Real.sqrt (Real.sqrt (normDASq L g)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL3 : L ^ (-3 : ℤ) = (L ^ 3)⁻¹ := zpow_neg L 3
  have hnorm_sum : Summable fun k : TauCeti.PDE.Mode3 ↦ ‖g.hat k j‖ :=
    TauCeti.PDE.summable_norm_of_summable_modeWeight_two hL hL (half_pos hL)
      (summable_vvel2_comp_h2_sob hL g j)
  have habs_le : |uCompPhys L g j x| ≤ ∑' k : TauCeti.PDE.Mode3, ‖g.hat k j‖ :=
    TauCeti.PDE.abs_fourierEval_le_tsum_norm hnorm_sum x
  set V2 := normVSq L (g.embed hL one_le_two)
  set D2 := normDASq L g
  have hV2_nn : 0 ≤ V2 := normVSq_nonneg hL.le _
  have hD2_nn : 0 ≤ D2 := normDASq_nonneg hL.le g
  by_cases hV2_zero : V2 = 0
  · have hzero_k : ∀ k : TauCeti.PDE.Mode3, ‖g.hat k j‖ = 0 := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        rw [g.zero_mean]; simp
      · have hs := (g.embed hL one_le_two).summable_sobolev
        simp only [Real.rpow_one] at hs
        have hsum0 : ∑' m : TauCeti.PDE.Mode3,
            cubeFreqSq L m * modeVecNormSq ((g.embed hL one_le_two).hat m) = 0 := by
          have hv := hV2_zero
          dsimp only [V2] at hv
          rw [normVSq_def, normSobolevSq_def] at hv
          simp only [Real.rpow_one] at hv
          exact (mul_eq_zero.mp hv).resolve_left (by positivity)
        have hterm0 : cubeFreqSq L k * modeVecNormSq ((g.embed hL one_le_two).hat k) = 0 := by
          by_contra hne
          have hpos : 0 < cubeFreqSq L k * modeVecNormSq ((g.embed hL one_le_two).hat k) :=
            lt_of_le_of_ne (mul_nonneg (cubeFreqSq_nonneg L k) (modeVecNormSq_nonneg _))
              (Ne.symm hne)
          linarith [hs.le_tsum k
            (fun m _ ↦ mul_nonneg (cubeFreqSq_nonneg L m) (modeVecNormSq_nonneg _))]
        have hfk : 0 < cubeFreqSq L k :=
          lt_of_lt_of_le (lambda1_pos hL) (lambda1_le_cubeFreqSq hL hk0)
        have hm0 : modeVecNormSq (g.hat k) = 0 := (mul_eq_zero.mp hterm0).resolve_left hfk.ne'
        rw [modeVecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hm0
        exact sq_eq_zero_iff.mp (hm0 j (Finset.mem_univ j))
    have hts0 : ∑' k : TauCeti.PDE.Mode3, ‖g.hat k j‖ = 0 := by simp [hzero_k]
    rw [hts0] at habs_le
    have := agmonConst_pos
    exact habs_le.trans (by positivity)
  have hV2_pos : 0 < V2 := lt_of_le_of_ne hV2_nn (Ne.symm hV2_zero)
  have hpoinc := poincare_V_le_DA hL g
  have hD2_pos : 0 < D2 := by
    by_contra hle
    have hD2_0 : D2 = 0 := le_antisymm (not_lt.mp hle) hD2_nn
    have : V2 ≤ 0 := by
      calc V2 ≤ (lambda1 L)⁻¹ * D2 := hpoinc
        _ = 0 := by rw [hD2_0, mul_zero]
    linarith
  set V := Real.sqrt V2
  set D := Real.sqrt D2
  have hV_pos : 0 < V := Real.sqrt_pos.mpr hV2_pos
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2_pos
  set R := (L / (2 * Real.pi)) * (D / V)
  have hR_ge_one : 1 ≤ R := by
    have hsq : 1 ≤ R ^ 2 := by
      have h1 : V ^ 2 ≤ (L / (2 * Real.pi)) ^ 2 * D ^ 2 := by
        rw [Real.sq_sqrt hV2_nn, Real.sq_sqrt hD2_nn]
        have hrew : (L / (2 * Real.pi)) ^ 2 * D2 = (lambda1 L)⁻¹ * D2 := by
          rw [lambda1_def]; field_simp; ring
        rw [hrew]; exact hpoinc
      have h1' : V ^ 2 ≤ L ^ 2 / (2 * Real.pi) ^ 2 * D ^ 2 := by rw [← div_pow]; exact h1
      dsimp only [R]
      rw [mul_pow, div_pow, div_pow, mul_div_assoc', one_le_div (sq_pos_of_pos hV_pos)]
      exact h1'
    nlinarith [show 0 ≤ R by positivity]
  let M : ℕ := Nat.floor R
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hR_ge_one)
  have hM1' : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_le : (M : ℝ) ≤ R := Nat.floor_le (by positivity)
  have hM_inv : (M : ℝ)⁻¹ ≤ 2 * (2 * Real.pi / L) * (V / D) := by
    have hlt : R < (M : ℝ) + 1 := Nat.lt_floor_add_one R
    have hR_le : R ≤ 2 * (M : ℝ) := by linarith
    have hR_pos : 0 < R := by positivity
    have hhalf : R / 2 ≤ (M : ℝ) := by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith
    calc (M : ℝ)⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ (by positivity) hhalf
      _ = 2 * R⁻¹ := by field_simp [hR_pos.ne']
      _ = 2 * (2 * Real.pi / L) * (V / D) := by
          dsimp [R]; field_simp [hL.ne', hpi.ne', hV_pos.ne', hD_pos.ne']
  have hsplit := hnorm_sum.sum_add_tsum_compl (s := TauCeti.PDE.modeBox M)
  have hlow_sum : ∑ k ∈ TauCeti.PDE.modeBox M, ‖g.hat k j‖ ≤
      Real.sqrt (26 / (8 * Real.pi ^ 3)) * Real.sqrt V * Real.sqrt D := by
    have h0 : ‖g.hat 0 j‖ = 0 := by rw [g.zero_mean]; simp
    have hsdiff : ∑ k ∈ TauCeti.PDE.modeBox M, ‖g.hat k j‖ =
        ∑ k ∈ TauCeti.PDE.modeBox M \ {0}, ‖g.hat k j‖ := by
      have hmem0 : (0 : TauCeti.PDE.Mode3) ∈ TauCeti.PDE.modeBox M :=
        TauCeti.PDE.mem_modeBox_iff.mpr fun _ ↦ by simp
      rw [← Finset.sum_erase_add _ _ hmem0, h0, add_zero]; simp [Finset.sdiff_singleton_eq_erase]
    rw [hsdiff]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (TauCeti.PDE.modeBox M \ {0})
      (fun k ↦ Real.sqrt (cubeFreqSq L k)⁻¹) (fun k ↦ Real.sqrt (cubeFreqSq L k) * ‖g.hat k j‖)
    have hprod_eq : ∑ k ∈ TauCeti.PDE.modeBox M \ {0},
        Real.sqrt (cubeFreqSq L k)⁻¹ * (Real.sqrt (cubeFreqSq L k) * ‖g.hat k j‖) =
        ∑ k ∈ TauCeti.PDE.modeBox M \ {0}, ‖g.hat k j‖ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_sdiff.mp hk).2 |> Finset.mem_singleton.not.mp
      have hfk : 0 < cubeFreqSq L k :=
        lt_of_lt_of_le (lambda1_pos hL) (lambda1_le_cubeFreqSq hL hk0)
      rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hfk.le),
        inv_mul_cancel₀ hfk.ne', Real.sqrt_one, one_mul]
    rw [hprod_eq] at hcs
    have ha_sq : ∑ k ∈ TauCeti.PDE.modeBox M \ {0}, Real.sqrt (cubeFreqSq L k)⁻¹ ^ 2 =
        ∑ k ∈ TauCeti.PDE.modeBox M \ {0}, (cubeFreqSq L k)⁻¹ :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (inv_nonneg.mpr (cubeFreqSq_nonneg L k))
    have hb_sq : ∑ k ∈ TauCeti.PDE.modeBox M \ {0},
        (Real.sqrt (cubeFreqSq L k) * ‖g.hat k j‖) ^ 2 ≤ L ^ (-3 : ℤ) * V2 := by
      have h1 : ∑ k ∈ TauCeti.PDE.modeBox M \ {0},
          (Real.sqrt (cubeFreqSq L k) * ‖g.hat k j‖) ^ 2 =
          ∑ k ∈ TauCeti.PDE.modeBox M \ {0}, cubeFreqSq L k * ‖g.hat k j‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (cubeFreqSq_nonneg L k)]
      rw [h1]
      have hs := (g.embed hL one_le_two).summable_sobolev
      simp only [Real.rpow_one] at hs
      have hsub := hs.sum_le_tsum (TauCeti.PDE.modeBox M \ {0})
        (fun k _ ↦ mul_nonneg (cubeFreqSq_nonneg L k) (modeVecNormSq_nonneg _))
      have hpt_le : ∑ k ∈ TauCeti.PDE.modeBox M \ {0}, cubeFreqSq L k * ‖g.hat k j‖ ^ 2 ≤
          ∑ k ∈ TauCeti.PDE.modeBox M \ {0},
            cubeFreqSq L k * modeVecNormSq ((g.embed hL one_le_two).hat k) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (cubeFreqSq_nonneg L k)
        rw [modeVecNormSq_def]
        exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖g.hat k i‖ ^ 2)
          (fun i _ ↦ sq_nonneg ‖g.hat k i‖) (Finset.mem_univ j)
      have hv_eq : ∑' k : TauCeti.PDE.Mode3,
          cubeFreqSq L k * modeVecNormSq ((g.embed hL one_le_two).hat k) = L ^ (-3 : ℤ) * V2 := by
        dsimp only [V2]; rw [normVSq_def, normSobolevSq_def, hL3]
        simp only [Real.rpow_one]; rw [inv_mul_cancel_left₀ (pow_ne_zero 3 hL.ne')]
      linarith
    rw [ha_sq] at hcs
    have hsq_bound : (∑ k ∈ TauCeti.PDE.modeBox M \ {0}, ‖g.hat k j‖) ^ 2 ≤
        (Real.sqrt (26 / (8 * Real.pi ^ 3)) * Real.sqrt V * Real.sqrt D) ^ 2 := by
      calc (∑ k ∈ TauCeti.PDE.modeBox M \ {0}, ‖g.hat k j‖) ^ 2
          ≤ (∑ k ∈ TauCeti.PDE.modeBox M \ {0}, (cubeFreqSq L k)⁻¹) * (L ^ (-3 : ℤ) * V2) :=
            hcs.trans (mul_le_mul_of_nonneg_left hb_sq
              (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (cubeFreqSq_nonneg L _)))
        _ ≤ (26 * (M : ℝ) * (L / (2 * Real.pi)) ^ 2) * (L ^ (-3 : ℤ) * V2) :=
            mul_le_mul_of_nonneg_right (sum_inv_cubeFreqSq_modeBox_le hL M) (by positivity)
        _ ≤ (26 * R * (L / (2 * Real.pi)) ^ 2) * (L ^ (-3 : ℤ) * V2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM_le (by norm_num)) (by positivity)) (by positivity)
        _ = (26 / (8 * Real.pi ^ 3)) * V * D := by
            dsimp only [R]; rw [← Real.sq_sqrt hV2_nn, hL3]
            field_simp [hL.ne', hpi.ne', hV_pos.ne', hD_pos.ne']; ring
        _ = (Real.sqrt (26 / (8 * Real.pi ^ 3)) * Real.sqrt V * Real.sqrt D) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt hV_pos.le, Real.sq_sqrt hD_pos.le]
    nlinarith [Finset.sum_nonneg (s := TauCeti.PDE.modeBox M \ {0})
      (fun k _ ↦ norm_nonneg (g.hat k j)),
      show (0 : ℝ) ≤ Real.sqrt (26 / (8 * Real.pi ^ 3)) * Real.sqrt V * Real.sqrt D by positivity]
  have hhigh_sum : ∑' x : {k : TauCeti.PDE.Mode3 // k ∉ TauCeti.PDE.modeBox M}, ‖g.hat x.1 j‖ ≤
      Real.sqrt (52 / (8 * Real.pi ^ 3)) * Real.sqrt V * Real.sqrt D := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun F ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun x : {k : TauCeti.PDE.Mode3 // k ∉ TauCeti.PDE.modeBox M} ↦ (cubeFreqSq L x.1)⁻¹)
      (fun x : {k : TauCeti.PDE.Mode3 // k ∉ TauCeti.PDE.modeBox M} ↦
        cubeFreqSq L x.1 * ‖g.hat x.1 j‖)
    have hprod_eq : ∑ x ∈ F, (cubeFreqSq L x.1)⁻¹ * (cubeFreqSq L x.1 * ‖g.hat x.1 j‖) =
        ∑ x ∈ F, ‖g.hat x.1 j‖ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx0 : x.1 ≠ 0 := fun h ↦ x.2 (h ▸ TauCeti.PDE.mem_modeBox_iff.mpr fun _ ↦ by simp)
      have hfk : 0 < cubeFreqSq L x.1 :=
        lt_of_lt_of_le (lambda1_pos hL) (lambda1_le_cubeFreqSq hL hx0)
      rw [← mul_assoc, inv_mul_cancel₀ hfk.ne', one_mul]
    rw [hprod_eq] at hcs
    have ha_le : ∑ x ∈ F, ((cubeFreqSq L x.1)⁻¹) ^ 2 ≤ 26 * (L / (2 * Real.pi)) ^ 4 / (M : ℝ) := by
      have h1 : ∑ x ∈ F, ((cubeFreqSq L x.1)⁻¹) ^ 2 = ∑ x ∈ F, ((cubeFreqSq L x.1) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun x _ ↦ by rw [inv_pow]
      rw [h1]
      exact ((summable_inv_cubeFreqSq_sq_compl hL M).sum_le_tsum F (fun _ _ ↦ by positivity)).trans
        (tsum_inv_cubeFreqSq_sq_compl_le hL hM1)
    have hb_le : ∑ x ∈ F, (cubeFreqSq L x.1 * ‖g.hat x.1 j‖) ^ 2 ≤ L ^ (-3 : ℤ) * D2 := by
      have h1 : ∑ x ∈ F, (cubeFreqSq L x.1 * ‖g.hat x.1 j‖) ^ 2 =
          ∑ x ∈ F, cubeFreqSq L x.1 ^ 2 * ‖g.hat x.1 j‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow]
      rw [h1]
      have hs := Summable.subtype g.summable_sobolev
        (fun k : TauCeti.PDE.Mode3 ↦ k ∉ TauCeti.PDE.modeBox M)
      simp only [Real.rpow_two] at hs
      have hsub := hs.sum_le_tsum F (fun _ _ ↦ mul_nonneg (sq_nonneg _) (modeVecNormSq_nonneg _))
      have hpt_le : ∑ x ∈ F, cubeFreqSq L x.1 ^ 2 * ‖g.hat x.1 j‖ ^ 2 ≤
          ∑ x ∈ F, cubeFreqSq L x.1 ^ 2 * modeVecNormSq (g.hat x.1) := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [modeVecNormSq_def]
        exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖g.hat x.1 i‖ ^ 2)
          (fun i _ ↦ sq_nonneg ‖g.hat x.1 i‖) (Finset.mem_univ j)
      have hd_eq : ∑' x : {k : TauCeti.PDE.Mode3 // k ∉ TauCeti.PDE.modeBox M},
          cubeFreqSq L x.1 ^ 2 * modeVecNormSq (g.hat x.1) ≤ L ^ (-3 : ℤ) * D2 := by
        have hfull := g.summable_sobolev
        simp only [Real.rpow_two] at hfull
        have hcomp := (Summable.subtype hfull
          (fun k : TauCeti.PDE.Mode3 ↦ k ∉ TauCeti.PDE.modeBox M)).tsum_le_tsum_of_inj
          Subtype.val Subtype.val_injective
          (fun _ _ ↦ mul_nonneg (sq_nonneg _) (modeVecNormSq_nonneg _)) (fun _ ↦ le_rfl) hfull
        have hd_full : ∑' k : TauCeti.PDE.Mode3, cubeFreqSq L k ^ 2 * modeVecNormSq (g.hat k) =
            L ^ (-3 : ℤ) * D2 := by
          change ∑' k : TauCeti.PDE.Mode3, cubeFreqSq L k ^ 2 * modeVecNormSq (g.hat k) =
            L ^ (-3 : ℤ) * normDASq L g
          rw [normDASq_def, normSobolevSq_def, hL3]
          simp only [Real.rpow_two]; rw [inv_mul_cancel_left₀ (pow_ne_zero 3 hL.ne')]
        linarith
      linarith
    have hsq_bound : (∑ x ∈ F, ‖g.hat x.1 j‖) ^ 2 ≤
        (Real.sqrt (52 / (8 * Real.pi ^ 3)) * Real.sqrt V * Real.sqrt D) ^ 2 := by
      calc (∑ x ∈ F, ‖g.hat x.1 j‖) ^ 2
          ≤ (∑ x ∈ F, ((cubeFreqSq L x.1)⁻¹) ^ 2) *
              (∑ x ∈ F, (cubeFreqSq L x.1 * ‖g.hat x.1 j‖) ^ 2) := hcs
        _ ≤ (26 * (L / (2 * Real.pi)) ^ 4 / (M : ℝ)) * (L ^ (-3 : ℤ) * D2) :=
            mul_le_mul ha_le hb_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (26 * (L / (2 * Real.pi)) ^ 4 * (M : ℝ)⁻¹) * (L ^ (-3 : ℤ) * D2) := by
            rw [div_eq_mul_inv]
        _ ≤ (26 * (L / (2 * Real.pi)) ^ 4 * (2 * (2 * Real.pi / L) * (V / D))) *
              (L ^ (-3 : ℤ) * D2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM_inv (by positivity)) (by positivity)
        _ = (52 / (8 * Real.pi ^ 3)) * V * D := by
            rw [← Real.sq_sqrt hD2_nn, hL3]
            field_simp [hL.ne', hpi.ne', hV_pos.ne', hD_pos.ne']; ring
        _ = (Real.sqrt (52 / (8 * Real.pi ^ 3)) * Real.sqrt V * Real.sqrt D) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt hV_pos.le, Real.sq_sqrt hD_pos.le]
    nlinarith [Finset.sum_nonneg (s := F) (fun x _ ↦ norm_nonneg (g.hat x.1 j)),
      show (0 : ℝ) ≤ Real.sqrt (52 / (8 * Real.pi ^ 3)) * Real.sqrt V * Real.sqrt D by positivity]
  calc |uCompPhys L g j x|
      ≤ ∑' k : TauCeti.PDE.Mode3, ‖g.hat k j‖ := habs_le
    _ = (∑ k ∈ TauCeti.PDE.modeBox M, ‖g.hat k j‖) +
          (∑' x : {k : TauCeti.PDE.Mode3 // k ∉ TauCeti.PDE.modeBox M}, ‖g.hat x.1 j‖) :=
        hsplit.symm
    _ ≤ Real.sqrt (26 / (8 * Real.pi ^ 3)) * Real.sqrt V * Real.sqrt D +
          Real.sqrt (52 / (8 * Real.pi ^ 3)) * Real.sqrt V * Real.sqrt D :=
        add_le_add hlow_sum hhigh_sum
    _ = agmonConst * Real.sqrt V * Real.sqrt D := by rw [agmonConst]; ring

/-- Poincaré-combined 3D Agmon $L^\infty$ bound (`09-03.tex:613`):
$\|g\|_{L^\infty} \le C_A \lambda_1^{-1/4} \|Ag\|_H$ for $g \in \dot{V}_2$. -/
theorem abs_uCompPhys_le_agmon_DA {L : ℝ} (hL : 0 < L)
    (g : VVelField L 2) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    |uCompPhys L g j x| ≤
      agmonConst * (lambda1 L) ^ (-(1 / 4 : ℝ)) * Real.sqrt (normDASq L g) := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have h1 : Real.sqrt (normVSq L (g.embed hL one_le_two)) ≤
      (lambda1 L) ^ (-(1 / 2 : ℝ)) * Real.sqrt (normDASq L g) := by
    calc Real.sqrt (normVSq L (g.embed hL one_le_two))
        ≤ Real.sqrt ((lambda1 L)⁻¹ * normDASq L g) := Real.sqrt_le_sqrt (poincare_V_le_DA hL g)
      _ = Real.sqrt (lambda1 L)⁻¹ * Real.sqrt (normDASq L g) := Real.sqrt_mul (by positivity) _
      _ = (lambda1 L) ^ (-(1 / 2 : ℝ)) * Real.sqrt (normDASq L g) := by
          rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le]
  have hsqrt_V : Real.sqrt (Real.sqrt (normVSq L (g.embed hL one_le_two))) ≤
      (lambda1 L) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.sqrt (normDASq L g)) := by
    calc Real.sqrt (Real.sqrt (normVSq L (g.embed hL one_le_two)))
        ≤ Real.sqrt ((lambda1 L) ^ (-(1 / 2 : ℝ)) * Real.sqrt (normDASq L g)) :=
          Real.sqrt_le_sqrt h1
      _ = Real.sqrt ((lambda1 L) ^ (-(1 / 2 : ℝ))) * Real.sqrt (Real.sqrt (normDASq L g)) :=
          Real.sqrt_mul (Real.rpow_nonneg hlam.le _) _
      _ = (lambda1 L) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.sqrt (normDASq L g)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]; norm_num
  calc |uCompPhys L g j x|
      ≤ agmonConst * Real.sqrt (Real.sqrt (normVSq L (g.embed hL one_le_two))) *
          Real.sqrt (Real.sqrt (normDASq L g)) := abs_uCompPhys_le_agmon hL g j x
    _ ≤ agmonConst * ((lambda1 L) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.sqrt (normDASq L g))) *
          Real.sqrt (Real.sqrt (normDASq L g)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_V agmonConst_pos.le) (Real.sqrt_nonneg _)
    _ = agmonConst * (lambda1 L) ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (Real.sqrt (normDASq L g)) * Real.sqrt (Real.sqrt (normDASq L g))) := by ring
    _ = agmonConst * (lambda1 L) ^ (-(1 / 4 : ℝ)) * Real.sqrt (normDASq L g) := by
        rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]

end Papers.arxiv_2409_03042
