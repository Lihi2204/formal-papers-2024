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

public import Papers.arxiv_2409_03042.SobolevEmbeddings

/-!
# Trilinear and Helmholtz-Smoothed Nonlinear Bounds for $B$ and $\tilde{B}$

This module proves all six trilinear and Helmholtz-smoothed Gagliardo–Nirenberg bounds for the
convective operator $B(u, v) = \mathcal{P}[(u \cdot \nabla)v]$ and rotational operator
$\tilde{B}(u, v) = -\mathcal{P}(u \times (\nabla \times v))$ used in `Section 2.2`
(`\eqref{bilin6}`, `09-03.tex:278`), `Section 3.1` (`Lemma \ref{lem3}`, `09-03.tex:400`), and
`Section 3` (`Theorem \ref{teoBardina}` at `09-03.tex:488` and `Theorem \ref{teoNSalpha}` at
`09-03.tex:608-625`), with an explicit positive Gagliardo–Nirenberg constant `gnConst`.

## Main declarations

* `Papers.«arxiv-2409.03042».gnConst`, `Papers.«arxiv-2409.03042».gnConst_pos`: explicit
  dimensionless Gagliardo–Nirenberg constant $c > 0$ built from `agmonConst` and
  `sobolevSixConst`.
* `Papers.«arxiv-2409.03042».helmholtz_bilinearB_bound`: Helmholtz-smoothed $H$-norm bound
  for $B(u, u)$ (`09-03.tex:400`).
* `Papers.«arxiv-2409.03042».abs_innerModesH_bilinearB_bound`: trilinear bound for
  $|(B(u, v), u)_H|$ (`09-03.tex:488`).
* `Papers.«arxiv-2409.03042».helmholtz_bilinearBTilde_bound`: Helmholtz-smoothed $H$-norm bound
  for $\tilde{B}(u, v)$ (`\eqref{bilin6}`, `09-03.tex:278`).
* `Papers.«arxiv-2409.03042».abs_innerModesH_bilinearBTilde_self_bound`,
  `Papers.«arxiv-2409.03042».abs_innerModesH_bilinearBTilde_stokes_right_bound`,
  `Papers.«arxiv-2409.03042».abs_innerModesH_bilinearBTilde_stokes_left_bound`: trilinear
  bounds for $|(\tilde{B}(u, g), g)_H|$, $|(\tilde{B}(u, Ag), g)_H|$, and
  $|(\tilde{B}(u, Au), g)_H|$ (`09-03.tex:608-625`).

## Source correspondence

* `Section 2.2` (`09-03.tex:276-279`): `helmholtz_bilinearBTilde_bound` (`\eqref{bilin6}`).
* `Section 3.1` (`09-03.tex:399-400`): `helmholtz_bilinearB_bound`.
* `Section 3` (`09-03.tex:487-488`, `608-625`): `abs_innerModesH_bilinearB_bound`,
  `abs_innerModesH_bilinearBTilde_self_bound`, `abs_innerModesH_bilinearBTilde_stokes_right_bound`,
  `abs_innerModesH_bilinearBTilde_stokes_left_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

/-- Explicit dimensionless Gagliardo–Nirenberg constant $c > 0$ for the 3D periodic trilinear and
Helmholtz-smoothed estimates on $\dot{V}_2$. -/
@[expose] def gnConst : ℝ :=
  18 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) + 1

theorem gnConst_def :
    gnConst = 18 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) + 1 := rfl

theorem gnConst_pos : 0 < gnConst := by
  rw [gnConst]; have := agmonConst_pos; have := sobolevSixConst_pos; positivity

private theorem one_le_gnConst : 1 ≤ gnConst := by
  rw [gnConst]; have := agmonConst_pos; linarith [Real.sqrt_nonneg (Real.sqrt sobolevSixConst)]

private theorem nine_consts_le_gnConst :
    9 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) ≤ gnConst := by
  rw [gnConst]; have := agmonConst_pos; linarith [Real.sqrt_nonneg (Real.sqrt sobolevSixConst)]

private theorem nine_consts_le_gnConst_sq :
    9 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) ≤ gnConst ^ 2 := by
  have h1 := nine_consts_le_gnConst; have hgn1 := one_le_gnConst; nlinarith

/-! ### 1. Parseval $L^2$ bound for `vCompPhys` and physical representation of $B$ -/

private theorem setIntegral_sq_vCompPhys_le_normHSq {L : ℝ} (hL : 0 < L)
    (v : VVelField L 0) (r : Fin 3) :
    ∫ x in TauCeti.PDE.periodicBox L L (L / 2), vCompPhys hL v r x ^ 2 ≤ normHSq L v := by
  have hvol : TauCeti.PDE.boxVolume L L (L / 2) = L ^ 3 := by
    rw [TauCeti.PDE.boxVolume_eq_prod, Fin.prod_univ_three,
      TauCeti.PDE.boxPeriod_zero, TauCeti.PDE.boxPeriod_one, TauCeti.PDE.boxPeriod_two]; ring
  have hlp : MemLp (vCompPhys hL v r) 2 (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
    (TauCeti.PDE.memDomainHk_zero_iff_memLp
      (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp (vCompPhys_mem hL v r).1
  rw [TauCeti.PDE.setIntegral_sq_eq_fourierHkSq_zero hL hL (half_pos hL) hlp,
    TauCeti.PDE.fourierHkSq_def, hvol, normHSq_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_all : Summable fun k : TauCeti.PDE.Mode3 ↦
      cubeFreqSq L k ^ (0 : ℝ) * modeVecNormSq (v.hat k) := v.summable_sobolev
  have hsum_r : Summable fun k : TauCeti.PDE.Mode3 ↦ ‖v.hat k r‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum_all
    simp only [Real.rpow_zero, one_mul, modeVecNormSq_def]
    exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖v.hat k i‖ ^ 2)
      (fun i _ ↦ sq_nonneg ‖v.hat k i‖) (Finset.mem_univ r)
  have hsum_fc : Summable fun k : TauCeti.PDE.Mode3 ↦
      TauCeti.PDE.modeWeight L L (L / 2) 0 k *
        ‖TauCeti.PDE.perFourierCoeff L L (L / 2) (vCompPhys hL v r) k‖ ^ 2 :=
    hsum_r.congr fun k ↦ by
      simp only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul, vCompPhys_perFourierCoeff]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_fc hsum_all
  simp only [TauCeti.PDE.modeWeight_def, pow_zero, one_mul, Real.rpow_zero,
    vCompPhys_perFourierCoeff, modeVecNormSq_def]
  exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖v.hat k i‖ ^ 2)
    (fun i _ ↦ sq_nonneg ‖v.hat k i‖) (Finset.mem_univ r)

private theorem summable_vvel2_comp_l2_nb {L : ℝ} (hL : 0 < L) (w : VVelField L 2) (j : Fin 3) :
    Summable fun k : TauCeti.PDE.Mode3 ↦ ‖w.hat k j‖ ^ 2 := by
  have hs := (w.embed hL zero_le_two).summable_sobolev
  simp only [Real.rpow_zero, one_mul] at hs
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hs
  rw [modeVecNormSq_def]
  exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖w.hat k i‖ ^ 2)
    (fun i _ ↦ sq_nonneg ‖w.hat k i‖) (Finset.mem_univ j)

private theorem summable_vvel2_comp_h2_nb {L : ℝ} (hL : 0 < L) (w : VVelField L 2) (j : Fin 3) :
    Summable fun k : TauCeti.PDE.Mode3 ↦
      TauCeti.PDE.modeWeight L L (L / 2) 2 k * ‖w.hat k j‖ ^ 2 := by
  have hs0 := summable_vvel2_comp_l2_nb hL w j
  have hs2 : Summable fun k : TauCeti.PDE.Mode3 ↦ cubeFreqSq L k ^ 2 * ‖w.hat k j‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) w.summable_sobolev
    simp only [Real.rpow_two]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [modeVecNormSq_def]
    exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖w.hat k i‖ ^ 2)
      (fun i _ ↦ sq_nonneg ‖w.hat k i‖) (Finset.mem_univ j)
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (TauCeti.PDE.modeWeight_pos 2 k).le (sq_nonneg _))
    (fun k ↦ ?_) ((hs0.add hs2).mul_left 2)
  have hw : TauCeti.PDE.modeWeight L L (L / 2) 2 k = (1 + cubeFreqSq L k) ^ 2 := by
    rw [TauCeti.PDE.modeWeight_def]; rfl
  rw [hw]; nlinarith [sq_nonneg (cubeFreqSq L k - 1), sq_nonneg ‖w.hat k j‖]

private theorem uCompPhys_continuous {L : ℝ} (hL : 0 < L) (w : VVelField L 2) (j : Fin 3) :
    Continuous (uCompPhys L w j) :=
  TauCeti.PDE.continuous_fourierEval
    (TauCeti.PDE.summable_norm_of_summable_modeWeight_two hL hL (half_pos hL)
      (summable_vvel2_comp_h2_nb hL w j))

private theorem uCompPhys_memLp_two {L : ℝ} (hL : 0 < L) (w : VVelField L 2) (j : Fin 3) :
    MemLp (uCompPhys L w j) 2 (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
  (memLp_two_iff_integrable_sq (uCompPhys_continuous hL w j).aestronglyMeasurable).mpr
    (TauCeti.PDE.integrableOn_periodicBox_of_continuous ((uCompPhys_continuous hL w j).pow 2))

private theorem duCompPhys_memLp_two {L : ℝ} (hL : 0 < L) (w : VVelField L 2) (j r : Fin 3) :
    MemLp (duCompPhys hL w j r) 2 (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
  (TauCeti.PDE.memDomainHk_zero_iff_memLp (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp
    ((duCompPhys_mem hL w j r).1.mono (Nat.zero_le 1))

private theorem memLp_uCompPhys_mul_duCompPhys {L : ℝ} (hL : 0 < L)
    (u w : VVelField L 2) (ju jw rw : Fin 3) :
    MemLp (fun x ↦ uCompPhys L u ju x * duCompPhys hL w jw rw x) 2
      (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) := by
  have hcont := uCompPhys_continuous hL u ju
  obtain ⟨B, hB⟩ := (TauCeti.PDE.isBounded_periodicBox L L (L / 2)).isCompact_closure
    |>.exists_bound_of_continuousOn hcont.continuousOn
  have hdu := duCompPhys_memLp_two hL w jw rw
  have hmeas : AEStronglyMeasurable (fun x ↦ uCompPhys L u ju x * duCompPhys hL w jw rw x)
      (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) :=
    hcont.aestronglyMeasurable.mul hdu.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (hdu.integrable_sq.const_mul (B ^ 2)).mono' (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem (TauCeti.PDE.isOpen_periodicBox L L (L / 2)).measurableSet]
    with x hx
  have hbx : ‖uCompPhys L u ju x‖ ≤ B := hB x (subset_closure hx)
  rw [Real.norm_eq_abs, abs_sq, mul_pow]
  have hsq : uCompPhys L u ju x ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbx 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

private theorem uCompPhys_four_and_six_integrable {L : ℝ} (hL : 0 < L)
    (w : VVelField L 2) (j : Fin 3) :
    Integrable (fun x ↦ uCompPhys L w j x ^ 4)
        (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) ∧
      Integrable (fun x ↦ uCompPhys L w j x ^ 6)
        (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) := by
  have hcont := uCompPhys_continuous hL w j
  exact ⟨TauCeti.PDE.integrableOn_periodicBox_of_continuous (hcont.pow 4),
    TauCeti.PDE.integrableOn_periodicBox_of_continuous (hcont.pow 6)⟩

private theorem duCompPhys_four_and_cube_abs_integrable {L : ℝ} (hL : 0 < L)
    (w : VVelField L 2) (j r : Fin 3) :
    Integrable (fun x ↦ duCompPhys hL w j r x ^ 4)
        (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) ∧
      Integrable (fun x ↦ |duCompPhys hL w j r x| ^ 3)
        (volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))) := by
  let μ := volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))
  have hlp := duCompPhys_memLp_two hL w j r
  have h2_int : Integrable (fun x ↦ duCompPhys hL w j r x ^ 2) μ := hlp.integrable_sq
  have h6_int : Integrable (fun x ↦ duCompPhys hL w j r x ^ 6) μ :=
    integrableOn_pow_six_duCompPhys hL w j r
  have h4_int : Integrable (fun x ↦ duCompPhys hL w j r x ^ 4) μ := by
    refine (h2_int.add h6_int).mono' (hlp.aestronglyMeasurable.pow 4) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (Even.pow_nonneg (n := 4) (by decide) (duCompPhys hL w j r x))]
    have hsq : 0 ≤ duCompPhys hL w j r x ^ 2 * (duCompPhys hL w j r x ^ 2 - 1) ^ 2 := by positivity
    linarith [show duCompPhys hL w j r x ^ 2 * (duCompPhys hL w j r x ^ 2 - 1) ^ 2 =
      duCompPhys hL w j r x ^ 6 - 2 * duCompPhys hL w j r x ^ 4 + duCompPhys hL w j r x ^ 2 by ring,
      Even.pow_nonneg (n := 4) (by decide) (duCompPhys hL w j r x)]
  refine ⟨h4_int, ?_⟩
  refine (h2_int.add h4_int).mono' (hlp.aestronglyMeasurable.norm.pow 3) (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (abs_nonneg (duCompPhys hL w j r x)) 3)]
  set t := |duCompPhys hL w j r x|
  have ht2 : t ^ 2 = duCompPhys hL w j r x ^ 2 := sq_abs _
  have ht4 : t ^ 4 = duCompPhys hL w j r x ^ 4 := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (duCompPhys hL w j r x ^ 2) ^ 2 := by rw [ht2]
      _ = duCompPhys hL w j r x ^ 4 := by ring
  have hsq : 0 ≤ t ^ 2 * (t - 1) ^ 2 := by positivity
  nlinarith [ht2, ht4]

private theorem innerModesH_bilinearBModes_eq_physical {L : ℝ} (hL : 0 < L)
    (u v g : VVelField L 2) :
    innerModesH L (bilinearBModes L u.hat v.hat) (g.embed hL zero_le_two) =
      ∑ j : Fin 3, ∑ r : Fin 3,
        ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          uCompPhys L u j x * duCompPhys hL v j r x * uCompPhys L g r x := by
  have hvol : TauCeti.PDE.boxVolume L L (L / 2) = L ^ 3 := by
    rw [TauCeti.PDE.boxVolume_eq_prod, Fin.prod_univ_three,
      TauCeti.PDE.boxPeriod_zero, TauCeti.PDE.boxPeriod_one, TauCeti.PDE.boxPeriod_two]; ring
  have hvol_inv : (TauCeti.PDE.boxVolume L L (L / 2))⁻¹ = (L ^ 3)⁻¹ := by rw [hvol]
  have hL3_ne : L ^ 3 ≠ 0 := pow_ne_zero 3 hL.ne'
  have hw_props : ∀ (w : VVelField L 2) (j : Fin 3),
      TauCeti.PDE.MemPeriodicDomainHk L L (L / 2) 2 (uCompPhys L w j) ∧
        TauCeti.PDE.IsBoxPeriodic L L (L / 2) (uCompPhys L w j) ∧
        (∀ k, TauCeti.PDE.perFourierCoeff L L (L / 2) (uCompPhys L w j) k = w.hat k j) := by
    intro w j
    obtain ⟨hm, _, hp, hfc⟩ := TauCeti.PDE.fourierEval_props hL hL (half_pos hL) le_rfl
      (fun k ↦ w.herm k j) (summable_vvel2_comp_h2_nb hL w j)
    exact ⟨hm, hp, hfc⟩
  have hconv_sum : ∀ (j r : Fin 3),
      Summable fun k : TauCeti.PDE.Mode3 ↦
        (TauCeti.PDE.fourierConv (fun m ↦ u.hat m j)
          (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ v.hat m r)) k *
          starRingEnd ℂ (g.hat k r)).re := by
    intro j r
    have h1 : Summable fun m : TauCeti.PDE.Mode3 ↦ ‖u.hat m j‖ :=
      TauCeti.PDE.summable_norm_of_summable_modeWeight_two hL hL (half_pos hL)
        (summable_vvel2_comp_h2_nb hL u j)
    have h2 : Summable fun m : TauCeti.PDE.Mode3 ↦
        ‖TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun k ↦ v.hat k r) m‖ ^ 2 := by
      have hs := (v.embed hL one_le_two).summable_sobolev
      simp only [Real.rpow_one] at hs
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hs
      simp only [TauCeti.PDE.norm_fourierDerivCoeff, mul_pow, sq_abs]
      change cubeFreq L m j ^ 2 * ‖v.hat m r‖ ^ 2 ≤ cubeFreqSq L m * modeVecNormSq (v.hat m)
      have hfreq : cubeFreq L m j ^ 2 ≤ cubeFreqSq L m := by
        rw [cubeFreqSq_eq]
        exact Finset.single_le_sum (f := fun i : Fin 3 ↦ cubeFreq L m i ^ 2)
          (fun i _ ↦ sq_nonneg (cubeFreq L m i)) (Finset.mem_univ j)
      have hcomp : ‖v.hat m r‖ ^ 2 ≤ modeVecNormSq (v.hat m) := by
        rw [modeVecNormSq_def]
        exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖v.hat m i‖ ^ 2)
          (fun i _ ↦ sq_nonneg ‖v.hat m i‖) (Finset.mem_univ r)
      exact mul_le_mul hfreq hcomp (sq_nonneg _) (cubeFreqSq_nonneg L m)
    have hc := (TauCeti.PDE.summable_and_tsum_sq_fourierConv_l1_l2 h1 h2).2.1
    refine Summable.of_norm_bounded
      ((hc.add (summable_vvel2_comp_l2_nb hL g r)).mul_left (1 / 2)) fun k ↦ ?_
    have hre := Complex.abs_re_le_norm
      (TauCeti.PDE.fourierConv (fun m ↦ u.hat m j)
        (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ v.hat m r)) k *
        starRingEnd ℂ (g.hat k r))
    rw [norm_mul, Complex.norm_conj] at hre
    simp only [Real.norm_eq_abs]
    nlinarith [sq_nonneg (‖TauCeti.PDE.fourierConv (fun m ↦ u.hat m j)
      (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ v.hat m r)) k‖ - ‖g.hat k r‖)]
  have hint_eq : ∀ (j r : Fin 3),
      ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
        uCompPhys L u j x * duCompPhys hL v j r x * uCompPhys L g r x =
      L ^ 3 * ∑' k : TauCeti.PDE.Mode3,
        (TauCeti.PDE.fourierConv (fun m ↦ u.hat m j)
          (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ v.hat m r)) k *
          starRingEnd ℂ (g.hat k r)).re := by
    intro j r
    have hdu := duCompPhys_memLp_two hL v j r
    have hprod_lp := memLp_uCompPhys_mul_duCompPhys hL u v j j r
    have hg_lp := uCompPhys_memLp_two hL g r
    have hs :=
      (TauCeti.PDE.hasSum_re_prod_perFourierCoeff hL hL (half_pos hL) hg_lp hprod_lp).tsum_eq
    rw [hvol_inv] at hs
    have hfc_prod : ∀ k : TauCeti.PDE.Mode3,
        TauCeti.PDE.perFourierCoeff L L (L / 2)
          (fun x ↦ uCompPhys L u j x * duCompPhys hL v j r x) k =
        TauCeti.PDE.fourierConv (fun m ↦ u.hat m j)
          (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ v.hat m r)) k := by
      intro k
      have hcomm : (fun x ↦ uCompPhys L u j x * duCompPhys hL v j r x) =
          fun x ↦ duCompPhys hL v j r x * uCompPhys L u j x := funext fun _ ↦ mul_comm _ _
      rw [hcomm, TauCeti.PDE.perFourierCoeff_mul_of_h2 hL hL (half_pos hL) hdu
        (hw_props u j).1 (hw_props u j).2.1 k]
      simp only [TauCeti.PDE.fourierConv_def, duCompPhys_perFourierCoeff, (hw_props u j).2.2]
      rw [← (Equiv.subLeft k).tsum_eq]
      refine tsum_congr fun m ↦ ?_
      simp only [Equiv.subLeft_apply, sub_sub_cancel]; ring
    have hint_comm : ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          uCompPhys L u j x * duCompPhys hL v j r x * uCompPhys L g r x =
        ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          uCompPhys L g r x * (uCompPhys L u j x * duCompPhys hL v j r x) :=
      setIntegral_congr_fun (TauCeti.PDE.isOpen_periodicBox L L (L / 2)).measurableSet
        fun x _ ↦ by ring
    rw [hint_comm]
    calc ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
            uCompPhys L g r x * (uCompPhys L u j x * duCompPhys hL v j r x)
        = L ^ 3 * ((L ^ 3)⁻¹ * ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
            uCompPhys L g r x * (uCompPhys L u j x * duCompPhys hL v j r x)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hL3_ne, one_mul]
      _ = L ^ 3 * ∑' k : TauCeti.PDE.Mode3,
            (starRingEnd ℂ (TauCeti.PDE.perFourierCoeff L L (L / 2) (uCompPhys L g r) k) *
              TauCeti.PDE.perFourierCoeff L L (L / 2)
                (fun x ↦ uCompPhys L u j x * duCompPhys hL v j r x) k).re := by rw [← hs]
      _ = L ^ 3 * ∑' k : TauCeti.PDE.Mode3,
            (TauCeti.PDE.fourierConv (fun m ↦ u.hat m j)
              (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ v.hat m r)) k *
              starRingEnd ℂ (g.hat k r)).re := by
          congr 1; refine tsum_congr fun k ↦ ?_
          rw [(hw_props g r).2.2 k, hfc_prod k, mul_comm]
  change innerModesH L (lerayProjModes (convectModes L u.hat v.hat)) (g.embed hL zero_le_two) = _
  rw [innerModesH_lerayProjModes_eq hL, innerModesH_def, Finset.sum_comm]
  simp_rw [hint_eq, ← Finset.mul_sum]
  congr 1
  have hpt : ∀ r : Fin 3,
      (fun k : TauCeti.PDE.Mode3 ↦
        (convectModes L u.hat v.hat k r * starRingEnd ℂ (g.hat k r)).re) =
      fun k ↦ ∑ j : Fin 3,
        (TauCeti.PDE.fourierConv (fun m ↦ u.hat m j)
          (TauCeti.PDE.fourierDerivCoeff L L (L / 2) j (fun m ↦ v.hat m r)) k *
          starRingEnd ℂ (g.hat k r)).re := fun r ↦ by
    ext k
    rw [convectModes_def, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
  have hcomp_sum : ∀ r : Fin 3,
      Summable fun k : TauCeti.PDE.Mode3 ↦
        (convectModes L u.hat v.hat k r * starRingEnd ℂ (g.hat k r)).re := fun r ↦ by
    rw [hpt r]; exact summable_sum fun j _ ↦ hconv_sum j r
  have hswap : (∑' k : TauCeti.PDE.Mode3, modeVecInner (convectModes L u.hat v.hat k)
      ((g.embed hL zero_le_two).hat k)) =
      ∑ r : Fin 3, ∑' k : TauCeti.PDE.Mode3,
        (convectModes L u.hat v.hat k r * starRingEnd ℂ (g.hat k r)).re := by
    simp_rw [modeVecInner_def, VVelField.embed_hat]
    exact Summable.tsum_finsetSum fun r _ ↦ hcomp_sum r
  rw [hswap]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hpt r]; exact Summable.tsum_finsetSum fun j _ ↦ hconv_sum j r

/-! ### 2. Elementary $L^4$–$L^4$–$L^2$, $L^2$–$L^6$–$L^3$, and $L^\infty$–$L^2$–$L^2$ lemmas -/

private theorem abs_integral_mul_mul_le_four_four_two
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {f₁ f₂ h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₁_aes : AEStronglyMeasurable f₁ μ) (hf₂_aes : AEStronglyMeasurable f₂ μ)
    (hh_aes : AEStronglyMeasurable h μ)
    (hf₁4 : Integrable (fun x ↦ f₁ x ^ 4) μ)
    (hf₂4 : Integrable (fun x ↦ f₂ x ^ 4) μ)
    (hh2 : Integrable (fun x ↦ h x ^ 2) μ) :
    |∫ x, f₁ x * h x * f₂ x ∂μ| ≤
      Real.sqrt (Real.sqrt (∫ x, f₁ x ^ 4 ∂μ)) *
        Real.sqrt (Real.sqrt (∫ x, f₂ x ^ 4 ∂μ)) * Real.sqrt (∫ x, h x ^ 2 ∂μ) := by
  have h12 : Integrable (fun x ↦ (f₁ x * f₂ x) ^ 2) μ := by
    refine (hf₁4.add hf₂4).mono' ((hf₁_aes.mul hf₂_aes).pow 2) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f₁ x * f₂ x))]
    have hsq : 0 ≤ (f₁ x ^ 2 - f₂ x ^ 2) ^ 2 := sq_nonneg _
    nlinarith [show (f₁ x * f₂ x) ^ 2 = f₁ x ^ 2 * f₂ x ^ 2 by ring,
      Even.pow_nonneg (n := 4) (by decide) (f₁ x), Even.pow_nonneg (n := 4) (by decide) (f₂ x)]
  have hf₁4' : Integrable (fun x ↦ (f₁ x ^ 2) ^ 2) μ := by simpa only [← pow_mul] using hf₁4
  have hf₂4' : Integrable (fun x ↦ (f₂ x ^ 2) ^ 2) μ := by simpa only [← pow_mul] using hf₂4
  have h12_lp : MemLp (fun x ↦ f₁ x * f₂ x) 2 μ :=
    (memLp_two_iff_integrable_sq (hf₁_aes.mul hf₂_aes)).mpr h12
  have hh_lp : MemLp h 2 μ := (memLp_two_iff_integrable_sq hh_aes).mpr hh2
  have hf₁_lp : MemLp (fun x ↦ f₁ x ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hf₁_aes.pow 2)).mpr hf₁4'
  have hf₂_lp : MemLp (fun x ↦ f₂ x ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hf₂_aes.pow 2)).mpr hf₂4'
  have hcs1 := TauCeti.PDE.sq_integral_mul_le h12 hh2 (h12_lp.integrable_mul hh_lp)
  have hcs2 := TauCeti.PDE.sq_integral_mul_le hf₁4' hf₂4' (hf₁_lp.integrable_mul hf₂_lp)
  simp only [← pow_mul] at hcs2
  have h12_eq : (fun x ↦ (f₁ x * f₂ x) ^ 2) = fun x ↦ f₁ x ^ 2 * f₂ x ^ 2 := funext fun _ ↦ by ring
  rw [h12_eq] at hcs1
  have hint_eq : ∫ x, f₁ x * h x * f₂ x ∂μ = ∫ x, (f₁ x * f₂ x) * h x ∂μ :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hint_eq]
  have h12_nn : 0 ≤ ∫ x, f₁ x ^ 2 * f₂ x ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hf₁4_nn : 0 ≤ ∫ x, f₁ x ^ 4 ∂μ :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (n := 4) (by decide) _
  have hf₂4_nn : 0 ≤ ∫ x, f₂ x ^ 4 ∂μ :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (n := 4) (by decide) _
  have hh2_nn : 0 ≤ ∫ x, h x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hrt12 : Real.sqrt (∫ x, f₁ x ^ 2 * f₂ x ^ 2 ∂μ) ≤
      Real.sqrt (Real.sqrt (∫ x, f₁ x ^ 4 ∂μ)) * Real.sqrt (Real.sqrt (∫ x, f₂ x ^ 4 ∂μ)) := by
    rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← Real.sqrt_mul hf₁4_nn, Real.le_sqrt h12_nn (mul_nonneg hf₁4_nn hf₂4_nn)]; exact hcs2
  have hfinal_sq : (∫ x, (f₁ x * f₂ x) * h x ∂μ) ^ 2 ≤
      (Real.sqrt (Real.sqrt (∫ x, f₁ x ^ 4 ∂μ)) *
        Real.sqrt (Real.sqrt (∫ x, f₂ x ^ 4 ∂μ)) * Real.sqrt (∫ x, h x ^ 2 ∂μ)) ^ 2 := by
    calc (∫ x, (f₁ x * f₂ x) * h x ∂μ) ^ 2
        ≤ (∫ x, f₁ x ^ 2 * f₂ x ^ 2 ∂μ) * (∫ x, h x ^ 2 ∂μ) := hcs1
      _ ≤ (Real.sqrt (Real.sqrt (∫ x, f₁ x ^ 4 ∂μ)) *
            Real.sqrt (Real.sqrt (∫ x, f₂ x ^ 4 ∂μ))) ^ 2 * (∫ x, h x ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right
            (by rw [← Real.sq_sqrt h12_nn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt12 2)
            hh2_nn
      _ = (Real.sqrt (Real.sqrt (∫ x, f₁ x ^ 4 ∂μ)) *
            Real.sqrt (Real.sqrt (∫ x, f₂ x ^ 4 ∂μ)) * Real.sqrt (∫ x, h x ^ 2 ∂μ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hh2_nn]; ring
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt hfinal_sq).trans_eq (Real.sqrt_sq (by positivity))

private theorem abs_integral_mul_mul_le_two_six_three
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {v u d : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv_aes : AEStronglyMeasurable v μ) (hu_aes : AEStronglyMeasurable u μ)
    (hd_aes : AEStronglyMeasurable d μ)
    (hv2 : Integrable (fun x ↦ v x ^ 2) μ)
    (hu2 : Integrable (fun x ↦ u x ^ 2) μ) (hu6 : Integrable (fun x ↦ u x ^ 6) μ)
    (hd3 : Integrable (fun x ↦ |d x| ^ 3) μ) (hd4 : Integrable (fun x ↦ d x ^ 4) μ) :
    |∫ x, v x * (u x * d x) ∂μ| ≤
      Real.sqrt (∫ x, v x ^ 2 ∂μ) *
        Real.sqrt ((∫ x, u x ^ 6 ∂μ) ^ (1 / 3 : ℝ) * (∫ x, |d x| ^ 3 ∂μ) ^ (2 / 3 : ℝ)) := by
  have hud : Integrable (fun x ↦ (u x * d x) ^ 2) μ := by
    have hu4 : Integrable (fun x ↦ u x ^ 4) μ := by
      refine (hu2.add hu6).mono' (hu_aes.pow 4) (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs,
        abs_of_nonneg (Even.pow_nonneg (n := 4) (by decide) (u x))]
      have hsq : 0 ≤ u x ^ 2 * (u x ^ 2 - 1) ^ 2 := by positivity
      linarith [show u x ^ 2 * (u x ^ 2 - 1) ^ 2 = u x ^ 6 - 2 * u x ^ 4 + u x ^ 2 by ring,
        Even.pow_nonneg (n := 4) (by decide) (u x)]
    refine (hu4.add hd4).mono' ((hu_aes.mul hd_aes).pow 2) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u x * d x))]
    have hsq : 0 ≤ (u x ^ 2 - d x ^ 2) ^ 2 := sq_nonneg _
    nlinarith [show (u x * d x) ^ 2 = u x ^ 2 * d x ^ 2 by ring,
      Even.pow_nonneg (n := 4) (by decide) (u x), Even.pow_nonneg (n := 4) (by decide) (d x)]
  have hud_eq : (fun x ↦ (u x * d x) ^ 2) = fun x ↦ u x ^ 2 * d x ^ 2 := funext fun _ ↦ by ring
  set A := ∫ x, u x ^ 6 ∂μ
  set B := ∫ x, |d x| ^ 3 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ Even.pow_nonneg (n := 6) (by decide) _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have hud_bound : ∫ x, u x ^ 2 * d x ^ 2 ∂μ ≤ A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
    rcases hA_nn.eq_or_lt with hA0 | hApos
    · have hae : (fun x ↦ u x ^ 6) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ Even.pow_nonneg (n := 6) (by decide) _) hu6).mp
          hA0.symm
      have hzero : ∫ x, u x ^ 2 * d x ^ 2 ∂μ = 0 :=
        integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
          have hu0 : u x = 0 := (pow_eq_zero_iff (by decide : 6 ≠ 0)).mp hx; simp [hu0])
      rw [hzero, ← hA0, Real.zero_rpow (by norm_num), zero_mul]
    · rcases hB_nn.eq_or_lt with hB0 | hBpos
      · have hae : (fun x ↦ |d x| ^ 3) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ pow_nonneg (abs_nonneg _) 3) hd3).mp hB0.symm
        have hzero : ∫ x, u x ^ 2 * d x ^ 2 ∂μ = 0 :=
          integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
            have hd0 : d x = 0 := abs_eq_zero.mp ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hx)
            simp [hd0])
        rw [hzero, ← hB0, Real.zero_rpow (by norm_num), mul_zero]
      · set s : ℝ := (A / B) ^ (1 / 3 : ℝ)
        set t : ℝ := (A / B) ^ (1 / 9 : ℝ)
        have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hApos hBpos) _
        have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hApos hBpos) _
        have hpt : ∀ x, u x ^ 2 * d x ^ 2 ≤
            (1 / 3 : ℝ) * s⁻¹ ^ 2 * u x ^ 6 + (2 / 3 : ℝ) * s * |d x| ^ 3 := fun x ↦ by
          set X := t⁻¹ ^ 2 * u x ^ 2
          set Y := t * |d x|
          have hX : 0 ≤ X := by positivity
          have hY : 0 ≤ Y := mul_nonneg ht_pos.le (abs_nonneg _)
          have hyoung : X * Y ^ 2 ≤ (1 / 3 : ℝ) * X ^ 3 + (2 / 3 : ℝ) * Y ^ 3 := by
            have hsq : 0 ≤ (X - Y) ^ 2 * (X + 2 * Y) := by positivity
            linarith [show (X - Y) ^ 2 * (X + 2 * Y) = X ^ 3 + 2 * Y ^ 3 - 3 * X * Y ^ 2 by ring]
          have hXY : X * Y ^ 2 = u x ^ 2 * d x ^ 2 := by
            dsimp only [X, Y]; rw [← sq_abs (d x)]
            calc t⁻¹ ^ 2 * u x ^ 2 * (t * |d x|) ^ 2
                = (t⁻¹ * t) ^ 2 * (u x ^ 2 * |d x| ^ 2) := by ring
              _ = u x ^ 2 * |d x| ^ 2 := by rw [inv_mul_cancel₀ ht_pos.ne', one_pow, one_mul]
          have ht3 : t ^ 3 = s := by
            dsimp only [t, s]
            rw [← Real.rpow_natCast ((A / B) ^ (1 / 9 : ℝ)) 3,
              ← Real.rpow_mul (div_nonneg hA_nn hB_nn)]; norm_num
          have hX3 : X ^ 3 = s⁻¹ ^ 2 * u x ^ 6 := by
            dsimp only [X]
            calc (t⁻¹ ^ 2 * u x ^ 2) ^ 3 = (t ^ 3)⁻¹ ^ 2 * u x ^ 6 := by ring
              _ = s⁻¹ ^ 2 * u x ^ 6 := by rw [ht3]
          have hY3 : Y ^ 3 = s * |d x| ^ 3 := by
            dsimp only [Y]
            calc (t * |d x|) ^ 3 = t ^ 3 * |d x| ^ 3 := by ring
              _ = s * |d x| ^ 3 := by rw [ht3]
          linarith
        have hint := integral_mono (hud_eq ▸ hud) ((hu6.const_mul ((1 / 3 : ℝ) * s⁻¹ ^ 2)).add
          (hd3.const_mul ((2 / 3 : ℝ) * s))) hpt
        simp only [Pi.add_apply] at hint
        rw [integral_add (hu6.const_mul _) (hd3.const_mul _), integral_const_mul,
          integral_const_mul] at hint
        have hA13 : (A ^ (1 / 3 : ℝ)) ^ 3 = A := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hA_nn]; norm_num
        have hB13_3 : (B ^ (1 / 3 : ℝ)) ^ 3 = B := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hB_nn]; norm_num
        have hB13_2 : (B ^ (1 / 3 : ℝ)) ^ 2 = B ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB_nn]; norm_num
        have hs_eq : s = A ^ (1 / 3 : ℝ) / B ^ (1 / 3 : ℝ) :=
          Real.div_rpow hA_nn hB_nn (1 / 3 : ℝ)
        have hA13_ne : A ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hApos _).ne'
        have hB13_ne : B ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hBpos _).ne'
        have hterm1 : s⁻¹ ^ 2 * A = A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
          rw [hs_eq, inv_div]
          calc (B ^ (1 / 3 : ℝ) / A ^ (1 / 3 : ℝ)) ^ 2 * A
              = ((B ^ (1 / 3 : ℝ)) ^ 2 / (A ^ (1 / 3 : ℝ)) ^ 2) * (A ^ (1 / 3 : ℝ)) ^ 3 := by
                rw [div_pow, hA13]
            _ = A ^ (1 / 3 : ℝ) * (B ^ (1 / 3 : ℝ)) ^ 2 := by field_simp [hA13_ne]
            _ = A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by rw [hB13_2]
        have hterm2 : s * B = A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
          rw [hs_eq]
          calc (A ^ (1 / 3 : ℝ) / B ^ (1 / 3 : ℝ)) * B
              = (A ^ (1 / 3 : ℝ) / B ^ (1 / 3 : ℝ)) * (B ^ (1 / 3 : ℝ)) ^ 3 := by rw [hB13_3]
            _ = A ^ (1 / 3 : ℝ) * (B ^ (1 / 3 : ℝ)) ^ 2 := by field_simp [hB13_ne]
            _ = A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by rw [hB13_2]
        linarith
  have hvud : Integrable (fun x ↦ v x * (u x * d x)) μ := by
    refine (hv2.add hud).mono' (hv_aes.mul (hu_aes.mul hd_aes)) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|v x| - |u x * d x|), sq_abs (v x), sq_abs (u x * d x),
      abs_mul (v x) (u x * d x)]
  have hcs := TauCeti.PDE.sq_integral_mul_le hv2 hud hvud
  rw [hud_eq] at hcs
  have hv2_nn : 0 ≤ ∫ x, v x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : (∫ x, v x * (u x * d x) ∂μ) ^ 2 ≤
      (Real.sqrt (∫ x, v x ^ 2 ∂μ) * Real.sqrt (A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ))) ^ 2 := by
    calc (∫ x, v x * (u x * d x) ∂μ) ^ 2
        ≤ (∫ x, v x ^ 2 ∂μ) * (∫ x, u x ^ 2 * d x ^ 2 ∂μ) := hcs
      _ ≤ (∫ x, v x ^ 2 ∂μ) * (A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hud_bound hv2_nn
      _ = (Real.sqrt (∫ x, v x ^ 2 ∂μ) * Real.sqrt (A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hv2_nn, Real.sq_sqrt (by positivity)]
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private theorem abs_integral_mul_mul_le_inf_two_two
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {v d g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hg_cont : Continuous g) (hg_bound : ∀ x, |g x| ≤ M)
    (hv_aes : AEStronglyMeasurable v μ) (hd_aes : AEStronglyMeasurable d μ)
    (hv2 : Integrable (fun x ↦ v x ^ 2) μ) (hd2 : Integrable (fun x ↦ d x ^ 2) μ) :
    |∫ x, v x * d x * g x ∂μ| ≤ M * Real.sqrt (∫ x, v x ^ 2 ∂μ) * Real.sqrt (∫ x, d x ^ 2 ∂μ) := by
  have hvd : Integrable (fun x ↦ v x * d x) μ := by
    refine (hv2.add hd2).mono' (hv_aes.mul hd_aes) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|v x| - |d x|), sq_abs (v x), sq_abs (d x), abs_mul (v x) (d x)]
  have hvdg : Integrable (fun x ↦ v x * d x * g x) μ := by
    refine (hvd.norm.const_mul M).mono'
      ((hv_aes.mul hd_aes).mul hg_cont.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]; rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hg_bound x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hmono : |∫ x, v x * d x * g x ∂μ| ≤ M * ∫ x, |v x * d x| ∂μ := by
    calc |∫ x, v x * d x * g x ∂μ|
        ≤ ∫ x, |v x * d x * g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, M * |v x * d x| ∂μ := by
          refine integral_mono hvdg.abs (hvd.abs.const_mul M) fun x ↦ ?_
          rw [abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hg_bound x) (abs_nonneg (v x * d x))
      _ = M * ∫ x, |v x * d x| ∂μ := integral_const_mul _ _
  have habs_int : ∫ x, |v x * d x| ∂μ ≤
      Real.sqrt (∫ x, v x ^ 2 ∂μ) * Real.sqrt (∫ x, d x ^ 2 ∂μ) := by
    have hv_abs2 : Integrable (fun x ↦ |v x| ^ 2) μ := by simpa only [sq_abs] using hv2
    have hd_abs2 : Integrable (fun x ↦ |d x| ^ 2) μ := by simpa only [sq_abs] using hd2
    have habs_mul : Integrable (fun x ↦ |v x| * |d x|) μ :=
      hvd.abs.congr (ae_of_all _ fun x ↦ abs_mul (v x) (d x))
    have hcs := TauCeti.PDE.sq_integral_mul_le hv_abs2 hd_abs2 habs_mul
    simp only [sq_abs, ← abs_mul] at hcs
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _),
      Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    exact h1
  calc |∫ x, v x * d x * g x ∂μ|
      ≤ M * ∫ x, |v x * d x| ∂μ := hmono
    _ ≤ M * (Real.sqrt (∫ x, v x ^ 2 ∂μ) * Real.sqrt (∫ x, d x ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left habs_int hM
    _ = M * Real.sqrt (∫ x, v x ^ 2 ∂μ) * Real.sqrt (∫ x, d x ^ 2 ∂μ) := by ring

/-! ### 3. Componentwise physical trilinear bounds -/

private theorem abs_sum_fin3_fin3_le {f : Fin 3 → Fin 3 → ℝ} {C : ℝ}
    (hf : ∀ j r, |f j r| ≤ C) : |∑ j : Fin 3, ∑ r : Fin 3, f j r| ≤ 9 * C := by
  calc |∑ j : Fin 3, ∑ r : Fin 3, f j r|
      ≤ ∑ j : Fin 3, ∑ r : Fin 3, |f j r| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _j : Fin 3, ∑ _r : Fin 3, C :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ hf j r
    _ = 9 * C := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem sqrt_sqrt_setIntegral_pow_four_uCompPhys_le {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j : Fin 3) :
    Real.sqrt (Real.sqrt
      (∫ x in TauCeti.PDE.periodicBox L L (L / 2), uCompPhys L u j x ^ 4)) ≤
      Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) *
        Real.sqrt (normHSq L (u.embed hL zero_le_two)) ^ (1 / 4 : ℝ) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ (3 / 4 : ℝ) := by
  have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (setIntegral_pow_four_uCompPhys_le hL u j))
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul sobolevSixConst_pos.le,
    ← Real.rpow_mul (normHSq_nonneg hL.le _),
    ← Real.rpow_mul (normVSq_nonneg hL.le _)] at h1 ⊢
  norm_num at h1 ⊢; exact h1

private theorem sqrt_sqrt_setIntegral_pow_four_duCompPhys_le {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (j r : Fin 3) :
    Real.sqrt (Real.sqrt
      (∫ x in TauCeti.PDE.periodicBox L L (L / 2), duCompPhys hL u j r x ^ 4)) ≤
      Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ (1 / 4 : ℝ) *
        Real.sqrt (normDASq L u) ^ (3 / 4 : ℝ) := by
  have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (setIntegral_pow_four_duCompPhys_le hL u j r))
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul sobolevSixConst_pos.le,
    ← Real.rpow_mul (normVSq_nonneg hL.le _),
    ← Real.rpow_mul (normDASq_nonneg hL.le _)] at h1 ⊢
  norm_num at h1 ⊢; exact h1

private theorem setIntegral_v_sub_du_g_u_dg {L : ℝ} (hL : 0 < L)
    (v : VVelField L 0) (u g : VVelField L 2) (j r : Fin 3) :
    (∫ x in TauCeti.PDE.periodicBox L L (L / 2),
      vCompPhys hL v r x *
        (duCompPhys hL u j r x * uCompPhys L g j x -
          uCompPhys L u j x * duCompPhys hL g j r x)) =
    (∫ x in TauCeti.PDE.periodicBox L L (L / 2),
      vCompPhys hL v r x * (duCompPhys hL u j r x * uCompPhys L g j x)) -
    (∫ x in TauCeti.PDE.periodicBox L L (L / 2),
      vCompPhys hL v r x * (uCompPhys L u j x * duCompPhys hL g j r x)) := by
  let μ := volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))
  have hv_lp : MemLp (vCompPhys hL v r) 2 μ :=
    (TauCeti.PDE.memDomainHk_zero_iff_memLp
      (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp (vCompPhys_mem hL v r).1
  have hp1 : MemLp (fun x ↦ duCompPhys hL u j r x * uCompPhys L g j x) 2 μ := by
    simpa only [mul_comm] using memLp_uCompPhys_mul_duCompPhys hL g u j j r
  have hp2 : MemLp (fun x ↦ uCompPhys L u j x * duCompPhys hL g j r x) 2 μ :=
    memLp_uCompPhys_mul_duCompPhys hL u g j j r
  have hint1 : Integrable
      (fun x ↦ vCompPhys hL v r x * (duCompPhys hL u j r x * uCompPhys L g j x)) μ :=
    hv_lp.integrable_mul hp1
  have hint2 : Integrable
      (fun x ↦ vCompPhys hL v r x * (uCompPhys L u j x * duCompPhys hL g j r x)) μ :=
    hv_lp.integrable_mul hp2
  have hsplit : (fun x ↦ vCompPhys hL v r x *
        (duCompPhys hL u j r x * uCompPhys L g j x -
          uCompPhys L u j x * duCompPhys hL g j r x)) =
      fun x ↦ vCompPhys hL v r x * (duCompPhys hL u j r x * uCompPhys L g j x) -
        vCompPhys hL v r x * (uCompPhys L u j x * duCompPhys hL g j r x) := by ext x; ring
  change ∫ x, _ ∂μ = (∫ x, _ ∂μ) - ∫ x, _ ∂μ
  rw [hsplit, integral_sub hint1 hint2]

private theorem abs_setIntegral_u_du_u_le {L : ℝ} (hL : 0 < L)
    (u v g : VVelField L 2) (j r : Fin 3) :
    |∫ x in TauCeti.PDE.periodicBox L L (L / 2),
        uCompPhys L u j x * duCompPhys hL v j r x * uCompPhys L g r x| ≤
      Real.sqrt (Real.sqrt sobolevSixConst) *
        Real.sqrt (normHSq L (u.embed hL zero_le_two)) ^ (1 / 4 : ℝ) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ (3 / 4 : ℝ) *
        Real.sqrt (normHSq L (g.embed hL zero_le_two)) ^ (1 / 4 : ℝ) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (3 / 4 : ℝ) *
        Real.sqrt (normVSq L (v.embed hL one_le_two)) := by
  let μ := volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))
  change |∫ x, uCompPhys L u j x * duCompPhys hL v j r x * uCompPhys L g r x ∂μ| ≤ _
  have hulp := uCompPhys_memLp_two hL u j
  obtain ⟨hu4, _⟩ := uCompPhys_four_and_six_integrable hL u j
  have hglp := uCompPhys_memLp_two hL g r
  obtain ⟨hg4, _⟩ := uCompPhys_four_and_six_integrable hL g r
  have hdvlp := duCompPhys_memLp_two hL v j r
  have hhold := abs_integral_mul_mul_le_four_four_two hulp.aestronglyMeasurable
    hglp.aestronglyMeasurable hdvlp.aestronglyMeasurable hu4 hg4 hdvlp.integrable_sq
  have h4u := sqrt_sqrt_setIntegral_pow_four_uCompPhys_le hL u j
  have h4g := sqrt_sqrt_setIntegral_pow_four_uCompPhys_le hL g r
  have h2v : Real.sqrt (∫ x, duCompPhys hL v j r x ^ 2 ∂μ) ≤
      Real.sqrt (normVSq L (v.embed hL one_le_two)) :=
    Real.sqrt_le_sqrt (setIntegral_sq_duCompPhys_le_normVSq hL v j r)
  have hc_prod : Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) *
      Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) =
      Real.sqrt (Real.sqrt sobolevSixConst) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  calc |∫ x, uCompPhys L u j x * duCompPhys hL v j r x * uCompPhys L g r x ∂μ|
      ≤ Real.sqrt (Real.sqrt (∫ x, uCompPhys L u j x ^ 4 ∂μ)) *
          Real.sqrt (Real.sqrt (∫ x, uCompPhys L g r x ^ 4 ∂μ)) *
          Real.sqrt (∫ x, duCompPhys hL v j r x ^ 2 ∂μ) := hhold
    _ ≤ (Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) *
          Real.sqrt (normHSq L (u.embed hL zero_le_two)) ^ (1 / 4 : ℝ) *
          Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ (3 / 4 : ℝ)) *
        (Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) *
          Real.sqrt (normHSq L (g.embed hL zero_le_two)) ^ (1 / 4 : ℝ) *
          Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (3 / 4 : ℝ)) *
        Real.sqrt (normVSq L (v.embed hL one_le_two)) :=
        mul_le_mul (mul_le_mul h4u h4g (by positivity) (by positivity)) h2v
          (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) *
          Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst))) *
        Real.sqrt (normHSq L (u.embed hL zero_le_two)) ^ (1 / 4 : ℝ) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ (3 / 4 : ℝ) *
        Real.sqrt (normHSq L (g.embed hL zero_le_two)) ^ (1 / 4 : ℝ) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (3 / 4 : ℝ) *
        Real.sqrt (normVSq L (v.embed hL one_le_two)) := by ring
    _ = Real.sqrt (Real.sqrt sobolevSixConst) *
        Real.sqrt (normHSq L (u.embed hL zero_le_two)) ^ (1 / 4 : ℝ) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ (3 / 4 : ℝ) *
        Real.sqrt (normHSq L (g.embed hL zero_le_two)) ^ (1 / 4 : ℝ) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (3 / 4 : ℝ) *
        Real.sqrt (normVSq L (v.embed hL one_le_two)) := by rw [hc_prod]

private theorem abs_setIntegral_v_u_dg_le {L : ℝ} (hL : 0 < L)
    (v : VVelField L 0) (u g : VVelField L 2) (j r : Fin 3) :
    |∫ x in TauCeti.PDE.periodicBox L L (L / 2),
        vCompPhys hL v r x * (uCompPhys L u j x * duCompPhys hL g j r x)| ≤
      Real.sqrt (Real.sqrt sobolevSixConst) * Real.sqrt (normHSq L v) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
        Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ) := by
  let μ := volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))
  change |∫ x, vCompPhys hL v r x * (uCompPhys L u j x * duCompPhys hL g j r x) ∂μ| ≤ _
  have hvlp := (TauCeti.PDE.memDomainHk_zero_iff_memLp
    (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp (vCompPhys_mem hL v r).1
  have hulp := uCompPhys_memLp_two hL u j
  have hdglp := duCompPhys_memLp_two hL g j r
  obtain ⟨_, hu6⟩ := uCompPhys_four_and_six_integrable hL u j
  obtain ⟨hdg4, hdg3⟩ := duCompPhys_four_and_cube_abs_integrable hL g j r
  have hhold := abs_integral_mul_mul_le_two_six_three hvlp.aestronglyMeasurable
    hulp.aestronglyMeasurable hdglp.aestronglyMeasurable
    hvlp.integrable_sq hulp.integrable_sq hu6 hdg3 hdg4
  have hv_le : Real.sqrt (∫ x, vCompPhys hL v r x ^ 2 ∂μ) ≤ Real.sqrt (normHSq L v) :=
    Real.sqrt_le_sqrt (setIntegral_sq_vCompPhys_le_normHSq hL v r)
  have hu6_nn : 0 ≤ ∫ x, uCompPhys L u j x ^ 6 ∂μ :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (n := 6) (by decide) _
  have hdg3_nn : 0 ≤ ∫ x, |duCompPhys hL g j r x| ^ 3 ∂μ :=
    integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have hV_u : 0 ≤ normVSq L (u.embed hL one_le_two) := normVSq_nonneg hL.le _
  have hV_g : 0 ≤ normVSq L (g.embed hL one_le_two) := normVSq_nonneg hL.le _
  have hD_g : 0 ≤ normDASq L g := normDASq_nonneg hL.le g
  have hc13_nn : 0 ≤ sobolevSixConst ^ (1 / 3 : ℝ) := Real.rpow_nonneg sobolevSixConst_pos.le _
  have hc16_nn : 0 ≤ sobolevSixConst ^ (1 / 6 : ℝ) := Real.rpow_nonneg sobolevSixConst_pos.le _
  have hu6_rpow : (∫ x, uCompPhys L u j x ^ 6 ∂μ) ^ (1 / 3 : ℝ) ≤
      sobolevSixConst ^ (1 / 3 : ℝ) * normVSq L (u.embed hL one_le_two) := by
    calc (∫ x, uCompPhys L u j x ^ 6 ∂μ) ^ (1 / 3 : ℝ)
        ≤ (sobolevSixConst * normVSq L (u.embed hL one_le_two) ^ 3) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hu6_nn (setIntegral_pow_six_uCompPhys_le hL u j) (by norm_num)
      _ = sobolevSixConst ^ (1 / 3 : ℝ) * normVSq L (u.embed hL one_le_two) := by
          rw [Real.mul_rpow sobolevSixConst_pos.le (pow_nonneg hV_u 3),
            ← Real.rpow_natCast (normVSq L (u.embed hL one_le_two)) 3, ← Real.rpow_mul hV_u]
          norm_num
  have hdg3_rpow : (∫ x, |duCompPhys hL g j r x| ^ 3 ∂μ) ^ (2 / 3 : ℝ) ≤
      sobolevSixConst ^ (1 / 6 : ℝ) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) * Real.sqrt (normDASq L g) := by
    calc (∫ x, |duCompPhys hL g j r x| ^ 3 ∂μ) ^ (2 / 3 : ℝ)
        ≤ (Real.sqrt (Real.sqrt sobolevSixConst) *
            Real.sqrt (Real.sqrt (normVSq L (g.embed hL one_le_two))) ^ 3 *
            Real.sqrt (Real.sqrt (normDASq L g)) ^ 3) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hdg3_nn (setIntegral_cube_abs_duCompPhys_le hL g j r) (by norm_num)
      _ = sobolevSixConst ^ (1 / 6 : ℝ) *
            Real.sqrt (normVSq L (g.embed hL one_le_two)) * Real.sqrt (normDASq L g) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (Real.sqrt (Real.sqrt (normVSq L (g.embed hL one_le_two)))) 3,
            ← Real.rpow_natCast (Real.sqrt (Real.sqrt (normDASq L g))) 3,
            Real.sqrt_eq_rpow (Real.sqrt sobolevSixConst), Real.sqrt_eq_rpow sobolevSixConst,
            Real.sqrt_eq_rpow (Real.sqrt (normVSq L (g.embed hL one_le_two))),
            Real.sqrt_eq_rpow (normVSq L (g.embed hL one_le_two)),
            Real.sqrt_eq_rpow (Real.sqrt (normDASq L g)), Real.sqrt_eq_rpow (normDASq L g),
            ← Real.rpow_mul sobolevSixConst_pos.le, ← Real.rpow_mul sobolevSixConst_pos.le,
            ← Real.rpow_mul hV_g, ← Real.rpow_mul hV_g, ← Real.rpow_mul hV_g,
            ← Real.rpow_mul hD_g, ← Real.rpow_mul hD_g, ← Real.rpow_mul hD_g]
          norm_num
  have hcoeff : Real.sqrt (sobolevSixConst ^ (1 / 3 : ℝ) * sobolevSixConst ^ (1 / 6 : ℝ)) =
      Real.sqrt (Real.sqrt sobolevSixConst) := by
    rw [← Real.rpow_add sobolevSixConst_pos,
      Real.sqrt_eq_rpow (sobolevSixConst ^ (1 / 3 + 1 / 6 : ℝ)),
      Real.sqrt_eq_rpow (Real.sqrt sobolevSixConst), Real.sqrt_eq_rpow sobolevSixConst,
      ← Real.rpow_mul sobolevSixConst_pos.le, ← Real.rpow_mul sobolevSixConst_pos.le]
    norm_num
  have hprod_rt :
      Real.sqrt ((∫ x, uCompPhys L u j x ^ 6 ∂μ) ^ (1 / 3 : ℝ) *
        (∫ x, |duCompPhys hL g j r x| ^ 3 ∂μ) ^ (2 / 3 : ℝ)) ≤
      Real.sqrt (Real.sqrt sobolevSixConst) * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
        Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ) := by
    calc Real.sqrt ((∫ x, uCompPhys L u j x ^ 6 ∂μ) ^ (1 / 3 : ℝ) *
            (∫ x, |duCompPhys hL g j r x| ^ 3 ∂μ) ^ (2 / 3 : ℝ))
        ≤ Real.sqrt ((sobolevSixConst ^ (1 / 3 : ℝ) * normVSq L (u.embed hL one_le_two)) *
            (sobolevSixConst ^ (1 / 6 : ℝ) *
              Real.sqrt (normVSq L (g.embed hL one_le_two)) * Real.sqrt (normDASq L g))) :=
          Real.sqrt_le_sqrt (mul_le_mul hu6_rpow hdg3_rpow (Real.rpow_nonneg hdg3_nn _)
            (mul_nonneg hc13_nn hV_u))
      _ = Real.sqrt (((sobolevSixConst ^ (1 / 3 : ℝ) * sobolevSixConst ^ (1 / 6 : ℝ)) *
            normVSq L (u.embed hL one_le_two)) *
            (Real.sqrt (normVSq L (g.embed hL one_le_two)) * Real.sqrt (normDASq L g))) := by
          ring_nf
      _ = Real.sqrt (sobolevSixConst ^ (1 / 3 : ℝ) * sobolevSixConst ^ (1 / 6 : ℝ)) *
            Real.sqrt (normVSq L (u.embed hL one_le_two)) *
            (Real.sqrt (Real.sqrt (normVSq L (g.embed hL one_le_two))) *
              Real.sqrt (Real.sqrt (normDASq L g))) := by
          rw [Real.sqrt_mul (mul_nonneg (mul_nonneg hc13_nn hc16_nn) hV_u),
            Real.sqrt_mul (mul_nonneg hc13_nn hc16_nn), Real.sqrt_mul (Real.sqrt_nonneg _)]
      _ = Real.sqrt (Real.sqrt sobolevSixConst) * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
            Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
            Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ) := by
          rw [hcoeff, Real.sqrt_eq_rpow (Real.sqrt (normVSq L _)),
            Real.sqrt_eq_rpow (Real.sqrt (normDASq L g))]; ring
  calc |∫ x, vCompPhys hL v r x * (uCompPhys L u j x * duCompPhys hL g j r x) ∂μ|
      ≤ Real.sqrt (∫ x, vCompPhys hL v r x ^ 2 ∂μ) *
          Real.sqrt ((∫ x, uCompPhys L u j x ^ 6 ∂μ) ^ (1 / 3 : ℝ) *
            (∫ x, |duCompPhys hL g j r x| ^ 3 ∂μ) ^ (2 / 3 : ℝ)) := hhold
    _ ≤ Real.sqrt (normHSq L v) *
          (Real.sqrt (Real.sqrt sobolevSixConst) *
            Real.sqrt (normVSq L (u.embed hL one_le_two)) *
            Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
            Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hv_le hprod_rt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.sqrt sobolevSixConst) * Real.sqrt (normHSq L v) *
          Real.sqrt (normVSq L (u.embed hL one_le_two)) *
          Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
          Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ) := by ring

private theorem abs_setIntegral_v_du_g_le {L : ℝ} (hL : 0 < L)
    (v : VVelField L 0) (u g : VVelField L 2) (j r : Fin 3) :
    |∫ x in TauCeti.PDE.periodicBox L L (L / 2),
        vCompPhys hL v r x * (duCompPhys hL u j r x * uCompPhys L g j x)| ≤
      agmonConst * Real.sqrt (normHSq L v) * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
        Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ) := by
  let μ := volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))
  change |∫ x, vCompPhys hL v r x * (duCompPhys hL u j r x * uCompPhys L g j x) ∂μ| ≤ _
  have hvlp := (TauCeti.PDE.memDomainHk_zero_iff_memLp
    (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp (vCompPhys_mem hL v r).1
  have hdu_lp := duCompPhys_memLp_two hL u j r
  have hM_nn : 0 ≤ agmonConst * Real.sqrt (Real.sqrt (normVSq L (g.embed hL one_le_two))) *
      Real.sqrt (Real.sqrt (normDASq L g)) := by have := agmonConst_pos; positivity
  have hint_eq : ∫ x, vCompPhys hL v r x * (duCompPhys hL u j r x * uCompPhys L g j x) ∂μ =
      ∫ x, vCompPhys hL v r x * duCompPhys hL u j r x * uCompPhys L g j x ∂μ :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hint_eq]
  have hinf := abs_integral_mul_mul_le_inf_two_two (μ := μ) hM_nn (uCompPhys_continuous hL g j)
    (fun x ↦ abs_uCompPhys_le_agmon hL g j x) hvlp.aestronglyMeasurable
    hdu_lp.aestronglyMeasurable hvlp.integrable_sq hdu_lp.integrable_sq
  have hv_le := Real.sqrt_le_sqrt (setIntegral_sq_vCompPhys_le_normHSq hL v r)
  have hdu_le := Real.sqrt_le_sqrt (setIntegral_sq_duCompPhys_le_normVSq hL u j r)
  calc |∫ x, vCompPhys hL v r x * duCompPhys hL u j r x * uCompPhys L g j x ∂μ|
      ≤ (agmonConst * Real.sqrt (Real.sqrt (normVSq L (g.embed hL one_le_two))) *
          Real.sqrt (Real.sqrt (normDASq L g))) *
        Real.sqrt (∫ x, vCompPhys hL v r x ^ 2 ∂μ) *
        Real.sqrt (∫ x, duCompPhys hL u j r x ^ 2 ∂μ) := hinf
    _ ≤ (agmonConst * Real.sqrt (Real.sqrt (normVSq L (g.embed hL one_le_two))) *
          Real.sqrt (Real.sqrt (normDASq L g))) *
        Real.sqrt (normHSq L v) * Real.sqrt (normVSq L (u.embed hL one_le_two)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv_le hM_nn) hdu_le
          (Real.sqrt_nonneg _) (by positivity)
    _ = agmonConst * Real.sqrt (normHSq L v) * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
        Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow (Real.sqrt (normVSq L _)),
          Real.sqrt_eq_rpow (Real.sqrt (normDASq L g))]; ring

private theorem abs_innerModesH_bilinearBTilde_general_bound {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (v : VVelField L 0) (g : VVelField L 2) :
    |innerModesH L (bilinearBTildeModes L u.hat v.hat) (g.embed hL zero_le_two)| ≤
      9 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) *
        Real.sqrt (normHSq L v) * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
        Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ) := by
  rw [innerModesH_bilinearBTildeModes_eq_physical hL u v g]
  have hterm : ∀ (j r : Fin 3),
      |∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          vCompPhys hL v r x *
            (duCompPhys hL u j r x * uCompPhys L g j x -
              uCompPhys L u j x * duCompPhys hL g j r x)| ≤
        (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) *
          Real.sqrt (normHSq L v) * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
          Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
          Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ) := by
    intro j r
    rw [setIntegral_v_sub_du_g_u_dg hL v u g j r]
    have h1 := abs_setIntegral_v_du_g_le hL v u g j r
    have h2 := abs_setIntegral_v_u_dg_le hL v u g j r
    refine (abs_sub _ _).trans ?_; linarith
  have h9 := abs_sum_fin3_fin3_le hterm
  linarith [show 9 * ((agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) *
    Real.sqrt (normHSq L v) * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
    Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
    Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ)) =
    9 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) *
      Real.sqrt (normHSq L v) * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
      Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
      Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ) by ring]

/-! ### 4. Finite-mode Helmholtz duality test field -/

private theorem lerayProjModes_zero_at_zero (G : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    lerayProjModes G 0 = 0 := by
  ext j; rw [lerayProjModes_def]; simp

private theorem lerayProjModes_herm {G : TauCeti.PDE.Mode3 → Fin 3 → ℂ}
    (hG : ∀ k j, G (-k) j = starRingEnd ℂ (G k j))
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    lerayProjModes G (-k) j = starRingEnd ℂ (lerayProjModes G k j) := by
  by_cases hk : k = 0
  · subst hk; simp [lerayProjModes_def]
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    have hG0 := hG k 0; have hG1 := hG k 1; have hG2 := hG k 2; have hGj := hG k j
    simp only [lerayProjModes_def, hk, hnk, ↓reduceIte, Pi.neg_apply, Int.cast_neg,
      map_add, map_sub, map_mul, map_div₀, Complex.conj_ofReal, map_intCast,
      hG0, hG1, hG2, hGj, Fin.sum_univ_three]
    have hden : ((-(k 0 : ℝ)) ^ 2 + (-(k 1 : ℝ)) ^ 2 + (-(k 2 : ℝ)) ^ 2) =
        (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2 := by ring
    rw [hden]; ring

private theorem starRingEnd_tsum (f : TauCeti.PDE.Mode3 → ℂ) :
    starRingEnd ℂ (∑' n, f n) = ∑' n, starRingEnd ℂ (f n) :=
  Complex.conjCLE.map_tsum

private theorem bilinearBModes_herm {L : ℝ} (u : VVelField L 2)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    bilinearBModes L u.hat u.hat (-k) j = starRingEnd ℂ (bilinearBModes L u.hat u.hat k j) := by
  refine lerayProjModes_herm (fun m i ↦ ?_) k j
  simp only [convectModes_def, TauCeti.PDE.fourierConv_def, map_sum, starRingEnd_tsum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← (Equiv.neg TauCeti.PDE.Mode3).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hsub : -m - -n = -(m - n) := by ext a; simp; ring
  simp only [Equiv.neg_apply, hsub, u.herm, cubeFreq_neg, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast; ring

private theorem curlModes_herm {L : ℝ} (v : VVelField L 0)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    curlModes L v.hat (-k) j = starRingEnd ℂ (curlModes L v.hat k j) := by
  fin_cases j <;>
    simp only [curlModes_def, cubeFreq_neg, v.herm, map_sub, map_mul,
      Complex.conj_I, Complex.conj_ofReal] <;> push_cast <;> ring

private theorem bilinearBTildeModes_herm {L : ℝ} (u : VVelField L 2) (v : VVelField L 0)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    bilinearBTildeModes L u.hat v.hat (-k) j =
      starRingEnd ℂ (bilinearBTildeModes L u.hat v.hat k j) := by
  refine lerayProjModes_herm (fun m i ↦ ?_) k j
  fin_cases i <;>
    simp only [rotConvModes_def, TauCeti.PDE.fourierConv_def, map_neg, map_sub,
      starRingEnd_tsum] <;>
    (congr 1; refine congrArg₂ (· - ·) ?_ ?_ <;>
      (rw [← (Equiv.neg TauCeti.PDE.Mode3).tsum_eq]; refine tsum_congr fun n ↦ ?_;
       have hsub : -m - -n = -(m - n) := by ext a; simp; ring;
       simp only [Equiv.neg_apply, hsub, u.herm, curlModes_herm, map_mul]))

private def helmholtzTestField (L α : ℝ) (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (hF0 : F 0 = 0)
    (hF_div : ∀ k : TauCeti.PDE.Mode3, ∑ j : Fin 3, (cubeFreq L k j : ℂ) * F k j = 0)
    (hF_herm : ∀ k : TauCeti.PDE.Mode3, ∀ j : Fin 3, F (-k) j = starRingEnd ℂ (F k j))
    (N : ℕ) : VVelField L 2 where
  hat := fun k j ↦
    if k ∈ TauCeti.PDE.modeBox N then
      (((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 : ℝ) : ℂ) * F k j
    else 0
  zero_mean := by ext j; simp [hF0]
  div_free := fun k ↦ by
    split_ifs with hk
    · have hd := hF_div k
      have hfac : ∀ j : Fin 3,
          (cubeFreq L k j : ℂ) *
            ((((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 : ℝ) : ℂ) * F k j) =
          (((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 : ℝ) : ℂ) *
            ((cubeFreq L k j : ℂ) * F k j) := fun j ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, hd, mul_zero]
    · simp
  herm := fun k j ↦ by
    have hm : (-k ∈ TauCeti.PDE.modeBox N) ↔ (k ∈ TauCeti.PDE.modeBox N) :=
      ⟨fun h ↦ by simpa using TauCeti.PDE.neg_mem_modeBox h, fun h ↦ TauCeti.PDE.neg_mem_modeBox h⟩
    by_cases hk : k ∈ TauCeti.PDE.modeBox N
    · have hnk : -k ∈ TauCeti.PDE.modeBox N := hm.mpr hk
      simp only [hk, hnk, ↓reduceIte, cubeFreqSq_neg, hF_herm, map_mul, Complex.conj_ofReal]
    · have hnk : -k ∉ TauCeti.PDE.modeBox N := fun h ↦ hk (hm.mp h)
      simp only [hk, hnk, ↓reduceIte, map_zero]
  summable_sobolev := by
    refine summable_of_ne_finset_zero (s := TauCeti.PDE.modeBox N) fun k hk ↦ ?_
    simp [hk, modeVecNormSq_def]

private theorem modeVecNormSq_embed {L s₁ s₂ : ℝ} (hL : 0 < L) (h : s₁ ≤ s₂)
    (u : VVelField L s₂) (k : TauCeti.PDE.Mode3) :
    modeVecNormSq ((u.embed hL h).hat k) = modeVecNormSq (u.hat k) := by
  simp only [modeVecNormSq_def, VVelField.embed_hat]

private theorem helmholtzTestField_hat_mem (L α : ℝ) (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (hF0 : F 0 = 0)
    (hF_div : ∀ k : TauCeti.PDE.Mode3, ∑ j : Fin 3, (cubeFreq L k j : ℂ) * F k j = 0)
    (hF_herm : ∀ k : TauCeti.PDE.Mode3, ∀ j : Fin 3, F (-k) j = starRingEnd ℂ (F k j))
    (N : ℕ) {k : TauCeti.PDE.Mode3} (hk : k ∈ TauCeti.PDE.modeBox N) (j : Fin 3) :
    (helmholtzTestField L α F hF0 hF_div hF_herm N).hat k j =
      (((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 : ℝ) : ℂ) * F k j := by
  dsimp only [helmholtzTestField]; split_ifs; rfl

private theorem helmholtzTestField_hat_not_mem (L α : ℝ) (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (hF0 : F 0 = 0)
    (hF_div : ∀ k : TauCeti.PDE.Mode3, ∑ j : Fin 3, (cubeFreq L k j : ℂ) * F k j = 0)
    (hF_herm : ∀ k : TauCeti.PDE.Mode3, ∀ j : Fin 3, F (-k) j = starRingEnd ℂ (F k j))
    (N : ℕ) {k : TauCeti.PDE.Mode3} (hk : k ∉ TauCeti.PDE.modeBox N) (j : Fin 3) :
    (helmholtzTestField L α F hF0 hF_div hF_herm N).hat k j = 0 := by
  dsimp only [helmholtzTestField]; split_ifs; rfl

private theorem innerModesH_helmholtzTestField {L : ℝ} (hL : 0 < L) (α : ℝ)
    (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (hF0 : F 0 = 0)
    (hF_div : ∀ k : TauCeti.PDE.Mode3, ∑ j : Fin 3, (cubeFreq L k j : ℂ) * F k j = 0)
    (hF_herm : ∀ k : TauCeti.PDE.Mode3, ∀ j : Fin 3, F (-k) j = starRingEnd ℂ (F k j))
    (N : ℕ) :
    innerModesH L F ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two) =
      L ^ 3 * ∑ k ∈ TauCeti.PDE.modeBox N,
        (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k) := by
  rw [innerModesH_def]; congr 1
  rw [tsum_eq_sum (s := TauCeti.PDE.modeBox N)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [VVelField.embed_hat, modeVecInner_def, modeVecNormSq_def,
      helmholtzTestField_hat_mem L α F hF0 hF_div hF_herm N hk,
      map_mul, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : F k j * ((((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (F k j)) =
        (((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 : ℝ) : ℂ) * (F k j * starRingEnd ℂ (F k j)) := by ring
    rw [h1, Complex.re_ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  · intro k hk
    simp only [VVelField.embed_hat, modeVecInner_def,
      helmholtzTestField_hat_not_mem L α F hF0 hF_div hF_herm N hk,
      map_zero, mul_zero, Complex.zero_re, Finset.sum_const_zero]

private theorem norms_helmholtzTestField_le {L : ℝ} (hL : 0 < L) {α : ℝ} (hα : α ≠ 0)
    (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (hF0 : F 0 = 0)
    (hF_div : ∀ k : TauCeti.PDE.Mode3, ∑ j : Fin 3, (cubeFreq L k j : ℂ) * F k j = 0)
    (hF_herm : ∀ k : TauCeti.PDE.Mode3, ∀ j : Fin 3, F (-k) j = starRingEnd ℂ (F k j))
    (N : ℕ) :
    normHSq L ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two) ≤
        innerModesH L F ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two) ∧
      normVSq L ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL one_le_two) ≤
        (1 / α ^ 2) * innerModesH L F
          ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two) ∧
      normDASq L (helmholtzTestField L α F hF0 hF_div hF_herm N) ≤
        (1 / α ^ 4) * innerModesH L F
          ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hL3 : 0 ≤ L ^ 3 := pow_nonneg hL.le 3
  rw [innerModesH_helmholtzTestField hL]
  have hmode_norm : ∀ k ∈ TauCeti.PDE.modeBox N,
      modeVecNormSq ((helmholtzTestField L α F hF0 hF_div hF_herm N).hat k) =
        (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 4 * modeVecNormSq (F k) := fun k hk ↦ by
    simp only [modeVecNormSq_def, helmholtzTestField_hat_mem L α F hF0 hF_div hF_herm N hk,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq, mul_pow, ← Finset.mul_sum]; ring
  have hmode_zero : ∀ k ∉ TauCeti.PDE.modeBox N,
      modeVecNormSq ((helmholtzTestField L α F hF0 hF_div hF_herm N).hat k) = 0 := fun k hk ↦ by
    simp only [modeVecNormSq_def, helmholtzTestField_hat_not_mem L α F hF0 hF_div hF_herm N hk,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
  have hinv_props : ∀ k : TauCeti.PDE.Mode3,
      0 ≤ (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ∧ (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ≤ 1 ∧
        cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ≤ 1 / α ^ 2 := fun k ↦ by
    have hden : 1 ≤ 1 + α ^ 2 * cubeFreqSq L k := by
      have := cubeFreqSq_nonneg L k; linarith [mul_nonneg hα2.le this]
    have hden_pos : 0 < 1 + α ^ 2 * cubeFreqSq L k := by linarith
    refine ⟨inv_nonneg.mpr hden_pos.le, inv_le_one_of_one_le₀ hden, ?_⟩
    rw [← div_eq_mul_inv, div_le_div_iff₀ hden_pos hα2]; nlinarith [cubeFreqSq_nonneg L k]
  have hH : normHSq L ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two) ≤
      L ^ 3 * ∑ k ∈ TauCeti.PDE.modeBox N,
        (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k) := by
    rw [normHSq_def, normSobolevSq_def]; refine mul_le_mul_of_nonneg_left ?_ hL3
    rw [tsum_eq_sum (s := TauCeti.PDE.modeBox N)]
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      simp only [Real.rpow_zero, one_mul, modeVecNormSq_embed, hmode_norm k hk]
      obtain ⟨hnn, hle1, _⟩ := hinv_props k
      have hpow4 : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 4 ≤ (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 := by
        nlinarith [pow_le_one₀ (n := 2) hnn hle1, sq_nonneg (1 + α ^ 2 * cubeFreqSq L k)⁻¹]
      exact mul_le_mul_of_nonneg_right hpow4 (modeVecNormSq_nonneg _)
    · intro k hk; simp [modeVecNormSq_embed, hmode_zero k hk]
  have hV : normVSq L ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL one_le_two) ≤
      (1 / α ^ 2) * (L ^ 3 * ∑ k ∈ TauCeti.PDE.modeBox N,
        (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k)) := by
    rw [normVSq_def, normSobolevSq_def, ← mul_assoc, mul_comm (1 / α ^ 2) (L ^ 3), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL3
    rw [tsum_eq_sum (s := TauCeti.PDE.modeBox N), Finset.mul_sum]
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      simp only [Real.rpow_one, modeVecNormSq_embed, hmode_norm k hk]
      obtain ⟨hnn, _, hfb⟩ := hinv_props k
      have hpow3 : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 3 ≤ (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 := by
        nlinarith [sq_nonneg (1 + α ^ 2 * cubeFreqSq L k)⁻¹]
      have hprod : cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 4 ≤
          (1 / α ^ 2) * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 := by
        calc cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 4
            = (cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k)⁻¹) *
                (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 3 := by ring
          _ ≤ (1 / α ^ 2) * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 :=
              mul_le_mul hfb hpow3 (pow_nonneg hnn 3) (by positivity)
      calc cubeFreqSq L k * ((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 4 * modeVecNormSq (F k))
          = (cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 4) * modeVecNormSq (F k) := by ring
        _ ≤ ((1 / α ^ 2) * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2) * modeVecNormSq (F k) :=
            mul_le_mul_of_nonneg_right hprod (modeVecNormSq_nonneg _)
        _ = (1 / α ^ 2) * ((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k)) := by ring
    · intro k hk; simp [modeVecNormSq_embed, hmode_zero k hk]
  have hDA : normDASq L (helmholtzTestField L α F hF0 hF_div hF_herm N) ≤
      (1 / α ^ 4) * (L ^ 3 * ∑ k ∈ TauCeti.PDE.modeBox N,
        (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k)) := by
    rw [normDASq_def, normSobolevSq_def, ← mul_assoc, mul_comm (1 / α ^ 4) (L ^ 3), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL3
    rw [tsum_eq_sum (s := TauCeti.PDE.modeBox N), Finset.mul_sum]
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      simp only [Real.rpow_two, hmode_norm k hk]
      obtain ⟨hnn, _, hfb⟩ := hinv_props k
      have hfreq2 : (cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k)⁻¹) ^ 2 ≤ (1 / α ^ 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (cubeFreqSq_nonneg L k) hnn) hfb 2
      have hprod : cubeFreqSq L k ^ 2 * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 4 ≤
          (1 / α ^ 4) * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 := by
        calc cubeFreqSq L k ^ 2 * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 4
            = (cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k)⁻¹) ^ 2 *
                (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 := by ring
          _ ≤ (1 / α ^ 2) ^ 2 * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 :=
              mul_le_mul_of_nonneg_right hfreq2 (sq_nonneg _)
          _ = (1 / α ^ 4) * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 := by ring
      calc cubeFreqSq L k ^ 2 * ((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 4 * modeVecNormSq (F k))
          = (cubeFreqSq L k ^ 2 * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 4) *
              modeVecNormSq (F k) := by ring
        _ ≤ ((1 / α ^ 4) * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2) * modeVecNormSq (F k) :=
            mul_le_mul_of_nonneg_right hprod (modeVecNormSq_nonneg _)
        _ = (1 / α ^ 4) * ((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k)) := by ring
    · intro k hk; simp [hmode_zero k hk]
  exact ⟨hH, hV, hDA⟩

private theorem sqrt_helmholtzSmoothedNormHSq_le_of_test_bound {L : ℝ} (hL : 0 < L) (α : ℝ)
    (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (hF0 : F 0 = 0)
    (hF_div : ∀ k : TauCeti.PDE.Mode3, ∑ j : Fin 3, (cubeFreq L k j : ℂ) * F k j = 0)
    (hF_herm : ∀ k : TauCeti.PDE.Mode3, ∀ j : Fin 3, F (-k) j = starRingEnd ℂ (F k j))
    {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ N : ℕ,
      innerModesH L F ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two) ≤
        C * Real.sqrt (innerModesH L F
          ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two))) :
    Real.sqrt (helmholtzSmoothedNormHSq L α F) ≤ C := by
  have hL3 : 0 < L ^ 3 := pow_pos hL 3
  have hSN_le : ∀ N : ℕ,
      innerModesH L F ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two) ≤
        C ^ 2 := by
    intro N
    set S := innerModesH L F ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two)
      with hS_def
    have hS_nn : 0 ≤ S := by
      rw [hS_def, innerModesH_helmholtzTestField hL]
      exact mul_nonneg hL3.le (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sq_nonneg _) (modeVecNormSq_nonneg _))
    have hrt_le : Real.sqrt S ≤ C := by
      rcases hS_nn.eq_or_lt with hS0 | hSpos
      · rw [← hS0, Real.sqrt_zero]; exact hC
      · have hrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
        have hS_le : S ≤ C * Real.sqrt S := by
          calc S = innerModesH L F
                ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two) := hS_def
            _ ≤ C * Real.sqrt (innerModesH L F
                ((helmholtzTestField L α F hF0 hF_div hF_herm N).embed hL zero_le_two)) := htest N
            _ = C * Real.sqrt S := by rw [← hS_def]
        exact le_of_mul_le_mul_right ((Real.mul_self_sqrt hS_nn).trans_le hS_le) hrt_pos
    calc S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS_nn).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
  have hfin_bound : ∀ s : Finset TauCeti.PDE.Mode3,
      ∑ k ∈ s, (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k) ≤ C ^ 2 / L ^ 3 := by
    intro s
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (TauCeti.PDE.tendsto_modeBox_atTop.eventually (Filter.eventually_ge_atTop s))
    have hsub : ∑ k ∈ s, (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k) ≤
        ∑ k ∈ TauCeti.PDE.modeBox N,
          (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (hN N le_rfl)
        fun k _ _ ↦ mul_nonneg (sq_nonneg _) (modeVecNormSq_nonneg _)
    have hSN := hSN_le N
    rw [innerModesH_helmholtzTestField hL] at hSN; rw [le_div_iff₀ hL3]
    nlinarith [mul_le_mul_of_nonneg_left hsub hL3.le]
  have htsum_le : (∑' k : TauCeti.PDE.Mode3,
      (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k)) ≤ C ^ 2 / L ^ 3 :=
    Real.tsum_le_of_sum_le (fun _ ↦ mul_nonneg (sq_nonneg _) (modeVecNormSq_nonneg _)) hfin_bound
  rw [Real.sqrt_le_left hC, helmholtzSmoothedNormHSq_def]
  have h1 := mul_le_mul_of_nonneg_left htsum_le hL3.le
  rwa [mul_div_cancel₀ _ hL3.ne'] at h1

/-! ### 5. The six public trilinear and Helmholtz-smoothed nonlinear bounds -/

/-- Helmholtz-smoothed $H$-norm estimate for $B(u, u)$ (`Lemma \ref{lem3}`, `09-03.tex:400`):
$\|(I + \alpha^2 A)^{-1} B(u, u)\|_H \le c^2 \|u\|_H^{1/4} \|\nabla u\|_H \|Au\|_H^{3/4}$. -/
theorem helmholtz_bilinearB_bound {L α : ℝ} (hL : 0 < L) (hα : α ≠ 0) (u : VVelField L 2) :
    Real.sqrt (helmholtzSmoothedNormHSq L α (bilinearBModes L u.hat u.hat)) ≤
      gnConst ^ 2 * Real.sqrt (normHSq L (u.embed hL zero_le_two)) ^ (1 / 4 : ℝ) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) * Real.sqrt (normDASq L u) ^ (3 / 4 : ℝ) := by
  let nH := Real.sqrt (normHSq L (u.embed hL zero_le_two))
  let nV := Real.sqrt (normVSq L (u.embed hL one_le_two))
  let nD := Real.sqrt (normDASq L u)
  have hC_nn : 0 ≤ gnConst ^ 2 * nH ^ (1 / 4 : ℝ) * nV * nD ^ (3 / 4 : ℝ) := by
    have := gnConst_pos; positivity
  refine sqrt_helmholtzSmoothedNormHSq_le_of_test_bound hL α (bilinearBModes L u.hat u.hat)
    (lerayProjModes_zero_at_zero _) (lerayProjModes_div_free L _) (bilinearBModes_herm u)
    hC_nn fun N ↦ ?_
  set φN := helmholtzTestField L α (bilinearBModes L u.hat u.hat)
    (lerayProjModes_zero_at_zero _) (lerayProjModes_div_free L _) (bilinearBModes_herm u) N
  let nΦ := Real.sqrt (innerModesH L (bilinearBModes L u.hat u.hat) (φN.embed hL zero_le_two))
  have hH_φN := (norms_helmholtzTestField_le hL hα (bilinearBModes L u.hat u.hat)
    (lerayProjModes_zero_at_zero _) (lerayProjModes_div_free L _) (bilinearBModes_herm u) N).1
  conv_lhs => rw [innerModesH_bilinearBModes_eq_physical hL u u φN]
  have hterm : ∀ (j r : Fin 3),
      |∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          uCompPhys L u j x * duCompPhys hL u j r x * uCompPhys L φN r x| ≤
        Real.sqrt (Real.sqrt sobolevSixConst) * nH ^ (1 / 4 : ℝ) * nV * nD ^ (3 / 4 : ℝ) * nΦ := by
    intro j r
    obtain ⟨hu4, _⟩ := uCompPhys_four_and_six_integrable hL u j
    obtain ⟨hdu4, _⟩ := duCompPhys_four_and_cube_abs_integrable hL u j r
    have hφ2 := (uCompPhys_memLp_two hL φN r).integrable_sq
    have hhold := abs_integral_mul_mul_le_four_four_two
      (uCompPhys_memLp_two hL u j).aestronglyMeasurable
      (duCompPhys_memLp_two hL u j r).aestronglyMeasurable
      (uCompPhys_memLp_two hL φN r).aestronglyMeasurable hu4 hdu4 hφ2
    have h2φ : Real.sqrt (∫ x in TauCeti.PDE.periodicBox L L (L / 2), uCompPhys L φN r x ^ 2) ≤
        nΦ := Real.sqrt_le_sqrt ((setIntegral_sq_uCompPhys_le_normHSq hL φN r).trans hH_φN)
    have hc_prod : Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) *
        Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) = Real.sqrt (Real.sqrt sobolevSixConst) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hV_prod : nV ^ (3 / 4 : ℝ) * nV ^ (1 / 4 : ℝ) = nV := by
      dsimp only [nV]; rw [← Real.rpow_add' (Real.sqrt_nonneg _) (by norm_num)]; norm_num
    have hint_eq : (∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          uCompPhys L u j x * duCompPhys hL u j r x * uCompPhys L φN r x) =
        ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          uCompPhys L u j x * uCompPhys L φN r x * duCompPhys hL u j r x :=
      setIntegral_congr_fun (TauCeti.PDE.isOpen_periodicBox L L (L / 2)).measurableSet
        fun x _ ↦ by ring
    rw [hint_eq]
    calc |∫ x in TauCeti.PDE.periodicBox L L (L / 2),
            uCompPhys L u j x * uCompPhys L φN r x * duCompPhys hL u j r x|
        ≤ (Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) *
              nH ^ (1 / 4 : ℝ) * nV ^ (3 / 4 : ℝ)) *
          (Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) *
              nV ^ (1 / 4 : ℝ) * nD ^ (3 / 4 : ℝ)) *
          nΦ := hhold.trans (mul_le_mul (mul_le_mul
            (sqrt_sqrt_setIntegral_pow_four_uCompPhys_le hL u j)
            (sqrt_sqrt_setIntegral_pow_four_duCompPhys_le hL u j r)
            (by positivity) (by positivity)) h2φ (Real.sqrt_nonneg _) (by positivity))
      _ = (Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst)) *
            Real.sqrt (Real.sqrt (Real.sqrt sobolevSixConst))) *
          nH ^ (1 / 4 : ℝ) * (nV ^ (3 / 4 : ℝ) * nV ^ (1 / 4 : ℝ)) *
          nD ^ (3 / 4 : ℝ) * nΦ := by ring
      _ = Real.sqrt (Real.sqrt sobolevSixConst) *
          nH ^ (1 / 4 : ℝ) * nV * nD ^ (3 / 4 : ℝ) * nΦ := by rw [hc_prod, hV_prod]
  have hsum_le := (le_abs_self _).trans (abs_sum_fin3_fin3_le hterm)
  have hc9 : 9 * Real.sqrt (Real.sqrt sobolevSixConst) ≤ gnConst ^ 2 := by
    have := agmonConst_pos; linarith [nine_consts_le_gnConst_sq]
  have hfac_nn : 0 ≤ nH ^ (1 / 4 : ℝ) * nV * nD ^ (3 / 4 : ℝ) * nΦ := by positivity
  calc ∑ j : Fin 3, ∑ r : Fin 3,
          ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
            uCompPhys L u j x * duCompPhys hL u j r x * uCompPhys L φN r x
      ≤ (9 * Real.sqrt (Real.sqrt sobolevSixConst)) *
          (nH ^ (1 / 4 : ℝ) * nV * nD ^ (3 / 4 : ℝ) * nΦ) := by linarith
    _ ≤ gnConst ^ 2 * (nH ^ (1 / 4 : ℝ) * nV * nD ^ (3 / 4 : ℝ) * nΦ) :=
        mul_le_mul_of_nonneg_right hc9 hfac_nn
    _ = gnConst ^ 2 * nH ^ (1 / 4 : ℝ) * nV * nD ^ (3 / 4 : ℝ) * nΦ := by ring

/-- Trilinear Gagliardo–Nirenberg estimate for $|(B(u, v), u)_H|$ (`Theorem \ref{teoBardina}`,
`09-03.tex:488`):
$|(B(u, v), u)_H| \le c \|u\|_H^{1/2} \|\nabla u\|_H^{3/2} \|\nabla v\|_H$. -/
theorem abs_innerModesH_bilinearB_bound {L : ℝ} (hL : 0 < L) (u v : VVelField L 2) :
    |innerModesH L (bilinearBModes L u.hat v.hat) (u.embed hL zero_le_two)| ≤
      gnConst * Real.sqrt (normHSq L (u.embed hL zero_le_two)) ^ (1 / 2 : ℝ) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) ^ (3 / 2 : ℝ) *
        Real.sqrt (normVSq L (v.embed hL one_le_two)) := by
  let nHu := Real.sqrt (normHSq L (u.embed hL zero_le_two))
  let nVu := Real.sqrt (normVSq L (u.embed hL one_le_two))
  let nVv := Real.sqrt (normVSq L (v.embed hL one_le_two))
  rw [innerModesH_bilinearBModes_eq_physical hL u v u]
  have hterm : ∀ (j r : Fin 3),
      |∫ x in TauCeti.PDE.periodicBox L L (L / 2),
          uCompPhys L u j x * duCompPhys hL v j r x * uCompPhys L u r x| ≤
        Real.sqrt (Real.sqrt sobolevSixConst) *
          nHu ^ (1 / 2 : ℝ) * nVu ^ (3 / 2 : ℝ) * nVv := by
    intro j r
    have h1 := abs_setIntegral_u_du_u_le hL u v u j r
    have hs0 : nHu ^ (1 / 4 : ℝ) * nHu ^ (1 / 4 : ℝ) = nHu ^ (1 / 2 : ℝ) := by
      dsimp only [nHu]; rw [← Real.rpow_add' (Real.sqrt_nonneg _) (by norm_num)]; norm_num
    have hs1 : nVu ^ (3 / 4 : ℝ) * nVu ^ (3 / 4 : ℝ) = nVu ^ (3 / 2 : ℝ) := by
      dsimp only [nVu]; rw [← Real.rpow_add' (Real.sqrt_nonneg _) (by norm_num)]; norm_num
    calc |∫ x in TauCeti.PDE.periodicBox L L (L / 2),
            uCompPhys L u j x * duCompPhys hL v j r x * uCompPhys L u r x|
        ≤ Real.sqrt (Real.sqrt sobolevSixConst) *
            (nHu ^ (1 / 4 : ℝ) * nHu ^ (1 / 4 : ℝ)) *
            (nVu ^ (3 / 4 : ℝ) * nVu ^ (3 / 4 : ℝ)) * nVv := by linarith
      _ = Real.sqrt (Real.sqrt sobolevSixConst) *
            nHu ^ (1 / 2 : ℝ) * nVu ^ (3 / 2 : ℝ) * nVv := by rw [hs0, hs1]
  have hsum_le := abs_sum_fin3_fin3_le hterm
  have hc9 : 9 * Real.sqrt (Real.sqrt sobolevSixConst) ≤ gnConst := by
    have := agmonConst_pos; linarith [nine_consts_le_gnConst]
  have hfac_nn : 0 ≤ nHu ^ (1 / 2 : ℝ) * nVu ^ (3 / 2 : ℝ) * nVv := by positivity
  calc |∑ j : Fin 3, ∑ r : Fin 3,
          ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
            uCompPhys L u j x * duCompPhys hL v j r x * uCompPhys L u r x|
      ≤ (9 * Real.sqrt (Real.sqrt sobolevSixConst)) *
          (nHu ^ (1 / 2 : ℝ) * nVu ^ (3 / 2 : ℝ) * nVv) := by linarith
    _ ≤ gnConst * (nHu ^ (1 / 2 : ℝ) * nVu ^ (3 / 2 : ℝ) * nVv) :=
        mul_le_mul_of_nonneg_right hc9 hfac_nn
    _ = gnConst * nHu ^ (1 / 2 : ℝ) * nVu ^ (3 / 2 : ℝ) * nVv := by ring

private theorem bilinearBTildeModes_zero_at_zero (L : ℝ)
    (u_hat v_hat : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    bilinearBTildeModes L u_hat v_hat 0 = 0 := by
  rw [bilinearBTildeModes_def, lerayProjModes_zero_at_zero]

private theorem bilinearBTildeModes_div_free (L : ℝ)
    (u_hat v_hat : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (k : TauCeti.PDE.Mode3) :
    ∑ j : Fin 3, (cubeFreq L k j : ℂ) * bilinearBTildeModes L u_hat v_hat k j = 0 := by
  simp_rw [bilinearBTildeModes_def]; exact lerayProjModes_div_free L _ k

/-- Helmholtz-smoothed $H$-norm estimate for $\tilde{B}(u, v)$ (`\eqref{bilin6}`, `09-03.tex:278`):
$\|(I + \alpha^2 A)^{-1} \tilde{B}(u, v)\|_H \le
c^2 \frac{\lambda_1^{-1/4}}{\alpha^2} \|\nabla u\|_H \|v\|_H$. -/
theorem helmholtz_bilinearBTilde_bound {L α : ℝ} (hL : 0 < L) (hα : α ≠ 0)
    (u : VVelField L 2) (v : VVelField L 0) :
    Real.sqrt (helmholtzSmoothedNormHSq L α (bilinearBTildeModes L u.hat v.hat)) ≤
      (gnConst ^ 2 * (lambda1 L) ^ (-(1 / 4 : ℝ)) / α ^ 2) *
        Real.sqrt (normVSq L (u.embed hL one_le_two)) * Real.sqrt (normHSq L v) := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  let nVu := Real.sqrt (normVSq L (u.embed hL one_le_two))
  let nHv := Real.sqrt (normHSq L v)
  have hC_nn : 0 ≤ (gnConst ^ 2 * (lambda1 L) ^ (-(1 / 4 : ℝ)) / α ^ 2) * nVu * nHv := by
    have := gnConst_pos; positivity
  let hz := bilinearBTildeModes_zero_at_zero L u.hat v.hat
  let hd := bilinearBTildeModes_div_free L u.hat v.hat
  let hh := bilinearBTildeModes_herm u v
  refine sqrt_helmholtzSmoothedNormHSq_le_of_test_bound hL α
    (bilinearBTildeModes L u.hat v.hat) hz hd hh hC_nn fun N ↦ ?_
  set φN := helmholtzTestField L α (bilinearBTildeModes L u.hat v.hat) hz hd hh N
  obtain ⟨_, _, hDA_φN⟩ :=
    norms_helmholtzTestField_le hL hα (bilinearBTildeModes L u.hat v.hat) hz hd hh N
  set S := innerModesH L (bilinearBTildeModes L u.hat v.hat) (φN.embed hL zero_le_two)
    with hS_def
  have hS_nn : 0 ≤ S := by
    calc 0 ≤ innerModesH L (bilinearBTildeModes L u.hat v.hat) (φN.embed hL zero_le_two) := by
          dsimp only [φN]; rw [innerModesH_helmholtzTestField hL]
          exact mul_nonneg (pow_nonneg hL.le 3) (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (sq_nonneg _) (modeVecNormSq_nonneg _))
      _ = S := hS_def.symm
  let nVφ := Real.sqrt (normVSq L (φN.embed hL one_le_two))
  let nDφ := Real.sqrt (normDASq L φN)
  have hgen := (le_abs_self S).trans (abs_innerModesH_bilinearBTilde_general_bound hL u v φN)
  have hpoinc : nVφ ≤ (lambda1 L) ^ (-(1 / 2 : ℝ)) * nDφ := by
    calc nVφ ≤ Real.sqrt ((lambda1 L)⁻¹ * normDASq L φN) :=
          Real.sqrt_le_sqrt (poincare_V_le_DA hL φN)
      _ = (lambda1 L) ^ (-(1 / 2 : ℝ)) * nDφ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow,
            ← Real.rpow_neg hlam.le]
  have hDA_sqrt : nDφ ≤ (1 / α ^ 2) * Real.sqrt S := by
    calc nDφ ≤ Real.sqrt ((1 / α ^ 4) * S) := Real.sqrt_le_sqrt hDA_φN
      _ = (1 / α ^ 2) * Real.sqrt S := by
          rw [show (1 / α ^ 4 : ℝ) = (1 / α ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (by positivity)]
  have hφ_prod : nVφ ^ (1 / 2 : ℝ) * nDφ ^ (1 / 2 : ℝ) ≤
      ((lambda1 L) ^ (-(1 / 4 : ℝ)) / α ^ 2) * Real.sqrt S := by
    have h1 : nVφ ^ (1 / 2 : ℝ) ≤ ((lambda1 L) ^ (-(1 / 2 : ℝ)) * nDφ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) hpoinc (by norm_num)
    rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) (Real.sqrt_nonneg _),
      ← Real.rpow_mul hlam.le] at h1
    norm_num at h1
    calc nVφ ^ (1 / 2 : ℝ) * nDφ ^ (1 / 2 : ℝ)
        ≤ (lambda1 L) ^ (-(1 / 4 : ℝ)) * (nDφ ^ (1 / 2 : ℝ) * nDφ ^ (1 / 2 : ℝ)) := by
          nlinarith [Real.rpow_nonneg (Real.sqrt_nonneg (normDASq L φN)) (1 / 2 : ℝ)]
      _ = (lambda1 L) ^ (-(1 / 4 : ℝ)) * nDφ := by
          dsimp only [nDφ]; rw [← Real.rpow_add' (Real.sqrt_nonneg _) (by norm_num)]; norm_num
      _ ≤ (lambda1 L) ^ (-(1 / 4 : ℝ)) * ((1 / α ^ 2) * Real.sqrt S) :=
          mul_le_mul_of_nonneg_left hDA_sqrt (Real.rpow_nonneg hlam.le _)
      _ = ((lambda1 L) ^ (-(1 / 4 : ℝ)) / α ^ 2) * Real.sqrt S := by ring
  have hconst_nn : 0 ≤ 9 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) * nHv * nVu := by
    have := agmonConst_pos; positivity
  calc S
      ≤ 9 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) *
          nHv * nVu * (nVφ ^ (1 / 2 : ℝ) * nDφ ^ (1 / 2 : ℝ)) := by linarith
    _ ≤ 9 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst)) *
          nHv * nVu * (((lambda1 L) ^ (-(1 / 4 : ℝ)) / α ^ 2) * Real.sqrt S) :=
        mul_le_mul_of_nonneg_left hφ_prod hconst_nn
    _ ≤ gnConst ^ 2 * nHv * nVu * (((lambda1 L) ^ (-(1 / 4 : ℝ)) / α ^ 2) * Real.sqrt S) := by
        have hfac : 0 ≤ nHv * nVu * (((lambda1 L) ^ (-(1 / 4 : ℝ)) / α ^ 2) * Real.sqrt S) := by
          positivity
        nlinarith [nine_consts_le_gnConst_sq]
    _ = ((gnConst ^ 2 * (lambda1 L) ^ (-(1 / 4 : ℝ)) / α ^ 2) * nVu * nHv) * Real.sqrt S := by ring

private theorem vCompPhys_embed_zero_ae {L : ℝ} (hL : 0 < L) (g : VVelField L 2) (r : Fin 3) :
    vCompPhys hL (g.embed hL zero_le_two) r
      =ᵐ[volume.restrict (TauCeti.PDE.periodicBox L L (L / 2))] uCompPhys L g r := by
  have hvlp := (TauCeti.PDE.memDomainHk_zero_iff_memLp
    (TauCeti.PDE.isOpen_periodicBox L L (L / 2))).mp (vCompPhys_mem hL (g.embed hL zero_le_two) r).1
  have hulp := uCompPhys_memLp_two hL g r
  obtain ⟨_, _, _, hfc⟩ := TauCeti.PDE.fourierEval_props hL hL (half_pos hL) le_rfl
    (fun k ↦ g.herm k r) (summable_vvel2_comp_h2_nb hL g r)
  refine TauCeti.PDE.ae_eq_of_perFourierCoeff_eq hL hL (half_pos hL) hvlp hulp fun k ↦ ?_
  rw [vCompPhys_perFourierCoeff, VVelField.embed_hat, ← hfc k]; rfl

/-- Trilinear Gagliardo–Nirenberg estimate for $|(\tilde{B}(u, g), g)_H|$
(`Theorem \ref{teoNSalpha}`, `\eqref{est3}`, `09-03.tex:608-610`):
$|(\tilde{B}(u, g), g)_H| \le c^2 \|\nabla u\|_H \|\nabla g\|_H^{3/2} \|g\|_H^{1/2}$. -/
theorem abs_innerModesH_bilinearBTilde_self_bound {L : ℝ} (hL : 0 < L) (u g : VVelField L 2) :
    |innerModesH L (bilinearBTildeModes L u.hat g.hat) (g.embed hL zero_le_two)| ≤
      gnConst ^ 2 * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (3 / 2 : ℝ) *
        Real.sqrt (normHSq L (g.embed hL zero_le_two)) ^ (1 / 2 : ℝ) := by
  let nVu := Real.sqrt (normVSq L (u.embed hL one_le_two))
  let nVg := Real.sqrt (normVSq L (g.embed hL one_le_two))
  let nHg := Real.sqrt (normHSq L (g.embed hL zero_le_two))
  have hg_hat : g.hat = (g.embed hL zero_le_two).hat :=
    funext fun k ↦ funext fun j ↦ (VVelField.embed_hat hL zero_le_two g k j).symm
  rw [hg_hat, innerModesH_bilinearBTildeModes_eq_physical hL u (g.embed hL zero_le_two) g]
  have h1 := abs_innerModesH_bilinearB_bound hL g u
  rw [innerModesH_bilinearBModes_eq_physical hL g u g] at h1
  have hae : ∀ r (w₁ w₂ : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∫ x in TauCeti.PDE.periodicBox L L (L / 2),
        vCompPhys hL (g.embed hL zero_le_two) r x * (w₁ x * w₂ x)) =
      ∫ x in TauCeti.PDE.periodicBox L L (L / 2), w₁ x * w₂ x * uCompPhys L g r x := fun r w₁ w₂ ↦
    setIntegral_congr_ae (TauCeti.PDE.isOpen_periodicBox L L (L / 2)).measurableSet
      (((ae_restrict_iff' (TauCeti.PDE.isOpen_periodicBox L L (L / 2)).measurableSet).mp
        (vCompPhys_embed_zero_ae hL g r)).mono fun x hx hm ↦ by simp only [hx hm]; ring)
  have h1' : |∑ j : Fin 3, ∑ r : Fin 3, ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
      vCompPhys hL (g.embed hL zero_le_two) r x * (duCompPhys hL u j r x * uCompPhys L g j x)| ≤
      gnConst * nHg ^ (1 / 2 : ℝ) * nVg ^ (3 / 2 : ℝ) * nVu := by
    convert h1 using 2
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
      (hae _ _ _).trans (setIntegral_congr_fun
        (TauCeti.PDE.isOpen_periodicBox L L (L / 2)).measurableSet fun x _ ↦ by ring)
  have h2' : |∑ j : Fin 3, ∑ r : Fin 3, ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
      vCompPhys hL (g.embed hL zero_le_two) r x *
        (uCompPhys L u j x * duCompPhys hL g j r x)| = 0 := by
    have heq : (∑ j : Fin 3, ∑ r : Fin 3, ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
        vCompPhys hL (g.embed hL zero_le_two) r x *
          (uCompPhys L u j x * duCompPhys hL g j r x)) =
        innerModesH L (bilinearBModes L u.hat g.hat) (g.embed hL zero_le_two) := by
      rw [innerModesH_bilinearBModes_eq_physical hL u g g]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ hae _ _ _
    rw [heq, bilinearBModes_skew hL u g, abs_zero]
  simp_rw [setIntegral_v_sub_du_g_u_dg hL (g.embed hL zero_le_two) u g, Finset.sum_sub_distrib]
  have hgn1 := one_le_gnConst; have hgn_le : gnConst ≤ gnConst ^ 2 := by nlinarith
  have hfac_nn : 0 ≤ nVu * nVg ^ (3 / 2 : ℝ) * nHg ^ (1 / 2 : ℝ) := by positivity
  have hab := abs_sub
    (∑ j : Fin 3, ∑ r : Fin 3, ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
      vCompPhys hL (g.embed hL zero_le_two) r x * (duCompPhys hL u j r x * uCompPhys L g j x))
    (∑ j : Fin 3, ∑ r : Fin 3, ∫ x in TauCeti.PDE.periodicBox L L (L / 2),
      vCompPhys hL (g.embed hL zero_le_two) r x * (uCompPhys L u j x * duCompPhys hL g j r x))
  calc _ ≤ gnConst * (nVu * nVg ^ (3 / 2 : ℝ) * nHg ^ (1 / 2 : ℝ)) := by linarith
    _ ≤ gnConst ^ 2 * (nVu * nVg ^ (3 / 2 : ℝ) * nHg ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hgn_le hfac_nn
    _ = gnConst ^ 2 * nVu * nVg ^ (3 / 2 : ℝ) * nHg ^ (1 / 2 : ℝ) := by ring

private theorem normHSq_stokesOp_eq_normDASq_nb (L : ℝ) (g : VVelField L 2) :
    normHSq L (stokesOp L g) = normDASq L g := by
  rw [normHSq_def, normSobolevSq_def, normDASq_def, normSobolevSq_def]
  congr 1; refine tsum_congr fun k ↦ ?_
  simp only [Real.rpow_zero, one_mul, Real.rpow_two, stokesOp_hat, modeVecNormSq_def,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

/-- Trilinear Gagliardo–Nirenberg estimate for $|(\tilde{B}(u, Ag), g)_H|$
(`Theorem \ref{teoNSalpha}`, `\eqref{est4}`, `09-03.tex:616-617`):
$|(\tilde{B}(u, Ag), g)_H| \le c^2 \|\nabla u\|_H \|Ag\|_H^{3/2} \|\nabla g\|_H^{1/2}$. -/
theorem abs_innerModesH_bilinearBTilde_stokes_right_bound {L : ℝ} (hL : 0 < L)
    (u g : VVelField L 2) :
    |innerModesH L (bilinearBTildeModes L u.hat (stokesOp L g).hat) (g.embed hL zero_le_two)| ≤
      gnConst ^ 2 * Real.sqrt (normVSq L (u.embed hL one_le_two)) *
        Real.sqrt (normDASq L g) ^ (3 / 2 : ℝ) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) := by
  let nVu := Real.sqrt (normVSq L (u.embed hL one_le_two))
  let nDg := Real.sqrt (normDASq L g)
  let nVg := Real.sqrt (normVSq L (g.embed hL one_le_two))
  have hgen := abs_innerModesH_bilinearBTilde_general_bound hL u (stokesOp L g) g
  rw [normHSq_stokesOp_eq_normDASq_nb] at hgen
  have hD_32 : nDg * nDg ^ (1 / 2 : ℝ) = nDg ^ (3 / 2 : ℝ) := by
    dsimp only [nDg]; nth_rw 1 [← Real.rpow_one (Real.sqrt (normDASq L g))]
    rw [← Real.rpow_add' (Real.sqrt_nonneg _) (by norm_num)]; norm_num
  have h1 : |innerModesH L (bilinearBTildeModes L u.hat (stokesOp L g).hat)
      (g.embed hL zero_le_two)| ≤ (9 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst))) *
        (nVu * nDg ^ (3 / 2 : ℝ) * nVg ^ (1 / 2 : ℝ)) := by rw [← hD_32]; linarith
  exact h1.trans ((mul_le_mul_of_nonneg_right nine_consts_le_gnConst_sq (by positivity)).trans_eq
    (by ring))

/-- Trilinear Gagliardo–Nirenberg estimate for $|(\tilde{B}(u, Au), g)_H|$
(`Theorem \ref{teoNSalpha}`, `\eqref{est5}`, `09-03.tex:624-625`):
$|(\tilde{B}(u, Au), g)_H| \le c^2 \|\nabla u\|_H \|Au\|_H \|\nabla g\|_H^{1/2} \|Ag\|_H^{1/2}$. -/
theorem abs_innerModesH_bilinearBTilde_stokes_left_bound {L : ℝ} (hL : 0 < L)
    (u g : VVelField L 2) :
    |innerModesH L (bilinearBTildeModes L u.hat (stokesOp L u).hat) (g.embed hL zero_le_two)| ≤
      gnConst ^ 2 * Real.sqrt (normVSq L (u.embed hL one_le_two)) * Real.sqrt (normDASq L u) *
        Real.sqrt (normVSq L (g.embed hL one_le_two)) ^ (1 / 2 : ℝ) *
        Real.sqrt (normDASq L g) ^ (1 / 2 : ℝ) := by
  let nVu := Real.sqrt (normVSq L (u.embed hL one_le_two))
  let nDu := Real.sqrt (normDASq L u)
  let nVg := Real.sqrt (normVSq L (g.embed hL one_le_two))
  let nDg := Real.sqrt (normDASq L g)
  have hgen := abs_innerModesH_bilinearBTilde_general_bound hL u (stokesOp L u) g
  rw [normHSq_stokesOp_eq_normDASq_nb] at hgen
  have h1 : |innerModesH L (bilinearBTildeModes L u.hat (stokesOp L u).hat)
      (g.embed hL zero_le_two)| ≤ (9 * (agmonConst + Real.sqrt (Real.sqrt sobolevSixConst))) *
        (nVu * nDu * nVg ^ (1 / 2 : ℝ) * nDg ^ (1 / 2 : ℝ)) := by linarith
  exact h1.trans ((mul_le_mul_of_nonneg_right nine_consts_le_gnConst_sq (by positivity)).trans_eq
    (by ring))

end Papers.arxiv_2409_03042
