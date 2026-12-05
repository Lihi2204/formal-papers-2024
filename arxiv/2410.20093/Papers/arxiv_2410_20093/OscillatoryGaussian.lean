module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20093.Defs

import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Complex Gaussian Moments and Half-Line Stationary Phase

Complex Gaussian moment evaluation and sharp one-dimensional stationary phase on `(0, ∞)` for
smooth even compactly supported profiles, supporting the spherical stationary-phase expansion in
Maxim N. Demchenko, *Existence of a solution to the scattering problem for the ultrahyperbolic
equation*, `arXiv:2410.20093v1`.

## Main declarations

* `Papers.«arxiv-2410.20093».stationaryPhase_halfLine_even`: sharp 1D half-line stationary phase
  for smooth even compactly supported profiles.

## Source correspondence

Section 3 (`\label{sec-asymp}`, `\label{int-local}`) of `main.tex`
(`arXiv:2410.20093v1`): one-dimensional half-line stationary phase after spherical slice
symmetrization.

## Formalization notes

None.
-/

public section

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Nat Real RealInnerProductSpace

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add hi_int (integrable_finset_sum' s hs_int), ih hs_int]

private lemma two_mul_integral_Ioi_cexp_neg_mul_sq {b : ℂ} (hb : 0 < b.re) :
    (2 : ℂ) * (∫ u in Ioi (0 : ℝ), Complex.exp (-b * (u : ℂ) ^ 2)) =
      (Real.pi / b) ^ (1 / 2 : ℂ) := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-b * (u : ℂ) ^ 2)
  have hg_int : Integrable g volume := integrable_cexp_neg_mul_sq hb
  have hneg_eq : (∫ u in Iio (0 : ℝ), g u) = ∫ u in Ioi (0 : ℝ), g u := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← hmp.setIntegral_preimage_emb hemb g (Iio 0),
      show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by ext u; simp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [g]; rw [Complex.ofReal_neg, neg_sq]
  have hsplit : (∫ u : ℝ, g u) = (∫ u in Iio (0 : ℝ), g u) + ∫ u in Ici (0 : ℝ), g u := by
    rw [← setIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)),
      setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici hg_int.integrableOn
        hg_int.integrableOn]
  rw [integral_Ici_eq_integral_Ioi, hneg_eq, ← two_mul] at hsplit
  exact hsplit.symm.trans (integral_gaussian_complex hb)

private lemma integrable_and_integral_cexp_neg_mul_norm_sq_euclideanSpace (m : ℕ) {b : ℂ}
    (hb : 0 < b.re) :
    Integrable (fun w : 𝔼[m + 1] ↦ Complex.exp (-b * (‖w‖ : ℂ) ^ 2)) volume ∧
      (∫ w : 𝔼[m + 1], Complex.exp (-b * (‖w‖ : ℂ) ^ 2)) =
        ((Real.pi / b) ^ (1 / 2 : ℂ)) ^ (m + 1) := by
  induction m with
  | zero =>
    have : Nontrivial 𝔼[1] := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
    let f : 𝔼[1] → ℂ := fun w ↦ Complex.exp (-b * (‖w‖ : ℂ) ^ 2)
    have hf_cont : Continuous f := by dsimp only [f]; fun_prop
    have hf_int : Integrable f volume := by
      refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def,
        TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf_cont.eNorm.measurable,
        finrank_euclideanSpace_fin]
      have hrad : IntegrableOn (fun r : ℝ ↦ Real.exp (-b.re * r ^ 2)) (Ioi 0) volume :=
        (integrable_exp_neg_mul_sq hb).integrableOn
      have hinner : ∀ u : 𝕊[1],
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (1 - 1)) * ‖f (r • (u : 𝔼[1]))‖ₑ) =
            ∫⁻ r in Ioi (0 : ℝ), ‖Real.exp (-b.re * r ^ 2)‖ₑ := fun u ↦ by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        dsimp only [f]
        rw [pow_zero, ENNReal.ofReal_one, one_mul, norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_of_nonneg hr.le, ← ofReal_norm, ← ofReal_norm,
          norm_cexp_neg_mul_sq, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp_rw [hinner]
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hrad.2 (measure_lt_top _ _)
    refine ⟨hf_int, ?_⟩
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hf_int,
      finrank_euclideanSpace_fin, pow_one, ← two_mul_integral_Ioi_cexp_neg_mul_sq hb,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hconst : (fun η : 𝕊[1] ↦ f (u • (η : 𝔼[1]))) =
        fun _ ↦ Complex.exp (-b * (u : ℂ) ^ 2) := funext fun η ↦ by
      dsimp only [f]; rw [norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_of_nonneg hu.le]
    rw [pow_zero, one_smul, hconst, integral_const, MeasureTheory.toSphere_real_univ_fin_one,
      Complex.real_smul, Complex.ofReal_ofNat]
  | succ k ih =>
    obtain ⟨hint_k, hval_k⟩ := ih
    let G : WithLp 2 (𝔼[k + 1] × ℝ) → ℂ := fun p ↦ Complex.exp (-b * (‖p‖ : ℂ) ^ 2)
    have hG_prod : ∀ p : 𝔼[k + 1] × ℝ, G (WithLp.toLp 2 p) =
        Complex.exp (-b * (‖p.1‖ : ℂ) ^ 2) * Complex.exp (-b * (p.2 : ℂ) ^ 2) := fun p ↦ by
      have hnsq : ‖WithLp.toLp 2 p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 (x := WithLp.toLp 2 p)
      have hnsqC : (‖WithLp.toLp 2 p‖ : ℂ) ^ 2 = (‖p.1‖ : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using congrArg (Complex.ofReal : ℝ → ℂ) hnsq
      dsimp only [G]; rw [hnsqC, mul_add, Complex.exp_add]
    have h1 : Integrable (fun p : 𝔼[k + 1] × ℝ ↦
        Complex.exp (-b * (‖p.1‖ : ℂ) ^ 2) * Complex.exp (-b * (p.2 : ℂ) ^ 2)) volume := by
      rw [Measure.volume_eq_prod]; exact hint_k.mul_prod (integrable_cexp_neg_mul_sq hb)
    have hpres_lp := WithLp.volume_preserving_toLp (𝔼[k + 1]) ℝ
    have hemb_lp := (MeasurableEquiv.toLp 2 (𝔼[k + 1] × ℝ)).measurableEmbedding
    have hG_int : Integrable G volume := by
      rw [← hpres_lp.integrable_comp_emb hemb_lp]
      exact h1.congr (.of_forall fun p ↦ (hG_prod p).symm)
    have hmp := MeasureTheory.measurePreserving_euclideanSpaceSuccEquiv (k + 1)
    have hemb := (euclideanSpaceSuccEquiv (k + 1)).toHomeomorph.measurableEmbedding
    have hcomp : G ∘ euclideanSpaceSuccEquiv (k + 1) =
        fun w : 𝔼[k + 2] ↦ Complex.exp (-b * (‖w‖ : ℂ) ^ 2) := by
      funext w; change Complex.exp (-b * (‖euclideanSpaceSuccEquiv (k + 1) w‖ : ℂ) ^ 2) = _
      rw [(euclideanSpaceSuccEquiv (k + 1)).norm_map]
    refine ⟨hcomp ▸ (hmp.integrable_comp_emb hemb).mpr hG_int, ?_⟩
    rw [← hcomp]; change (∫ w : 𝔼[k + 2], G (euclideanSpaceSuccEquiv (k + 1) w)) = _
    rw [hmp.integral_comp hemb G, ← hpres_lp.integral_comp hemb_lp G]
    change (∫ p : 𝔼[k + 1] × ℝ, G (WithLp.toLp 2 p)) = _
    simp_rw [hG_prod]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun w : 𝔼[k + 1] ↦ Complex.exp (-b * (‖w‖ : ℂ) ^ 2))
        (fun x : ℝ ↦ Complex.exp (-b * (x : ℂ) ^ 2)),
      hval_k, integral_gaussian_complex hb, ← pow_succ]

private lemma toSphere_real_univ_pos (m : ℕ) :
    0 < (volume : Measure 𝔼[m + 1]).toSphere.real univ := by
  induction m with
  | zero => rw [MeasureTheory.toSphere_real_univ_fin_one]; norm_num
  | succ m ih =>
    rw [MeasureTheory.toSphere_real_univ_fin_succ]
    exact mul_pos (MeasureTheory.integral_cos_pow_neg_pi_div_two_pos m) ih

private lemma integrableOn_Ioi_cexp_neg_mul_sq_mul_pow (m : ℕ) {b : ℂ} (hb : 0 < b.re) :
    IntegrableOn (fun u : ℝ ↦ Complex.exp (-b * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ)) (Ioi 0)
      volume := by
  have hreal : IntegrableOn (fun u : ℝ ↦ u ^ m * Real.exp (-b.re * u ^ 2)) (Ioi 0) volume := by
    simpa only [Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_sq hb
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-1 : ℝ) < (m : ℝ))
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (-b * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ)) := by
    fun_prop
  refine hreal.mono' hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, norm_cexp_neg_mul_sq, Complex.norm_of_nonneg (pow_nonneg hu.le m), mul_comm]

private lemma integral_Ioi_cexp_neg_mul_sq_mul_pow (m : ℕ) {b : ℂ} (hb : 0 < b.re) :
    (((volume : Measure 𝔼[m + 1]).toSphere.real univ : ℝ) : ℂ) *
        (∫ u in Ioi (0 : ℝ), Complex.exp (-b * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ)) =
      ((Real.pi / b) ^ (1 / 2 : ℂ)) ^ (m + 1) := by
  have : Nontrivial 𝔼[m + 1] := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  obtain ⟨hint, hval⟩ := integrable_and_integral_cexp_neg_mul_norm_sq_euclideanSpace m hb
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint,
    finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hval
  rw [← hval, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hconst : (fun η : 𝕊[m + 1] ↦ Complex.exp (-b * (‖u • (η : 𝔼[m + 1])‖ : ℂ) ^ 2)) =
      fun _ ↦ Complex.exp (-b * (u : ℂ) ^ 2) := funext fun η ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_of_nonneg hu.le]
  rw [hconst, integral_const, Complex.real_smul, Complex.real_smul]; ring

private lemma norm_cpow_one_half (u : ℂ) : ‖u ^ (1 / 2 : ℂ)‖ = ‖u‖ ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hsq : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by rw [sq, ← Complex.cpow_add _ _ hu]; norm_num
  rw [← Real.sqrt_sq (norm_nonneg (u ^ (1 / 2 : ℂ))), ← norm_pow, hsq, Real.sqrt_eq_rpow]

private lemma norm_Ioi_cexp_neg_one_add_I_sq_mul_pow_le (q : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) :
    ‖∫ u in Ioi (0 : ℝ),
        Complex.exp (-(1 + Complex.I * (lam : ℂ)) * (u : ℂ) ^ 2) * ((u ^ q : ℝ) : ℂ)‖ ≤
      ((Real.pi ^ (((q : ℝ) + 1) / 2)) / (volume : Measure 𝔼[q + 1]).toSphere.real univ) *
        lam ^ (-(((q : ℝ) + 1) / 2)) := by
  let b : ℂ := 1 + Complex.I * (lam : ℂ)
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hsurf_pos : 0 < (volume : Measure 𝔼[q + 1]).toSphere.real univ := toSphere_real_univ_pos q
  have hid := congrArg norm (integral_Ioi_cexp_neg_mul_sq_mul_pow q (b := b) (by simp [b]))
  rw [norm_mul, Complex.norm_of_nonneg hsurf_pos.le, norm_pow] at hid
  have hb_norm : lam ≤ ‖b‖ := by
    have hle : lam ^ 2 ≤ Complex.normSq b := by simp [b, Complex.normSq_apply, sq]
    have := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq hlam_pos.le, ← Complex.norm_def] at this
  have hhalf_norm : ‖(Real.pi / b) ^ (1 / 2 : ℂ)‖ ≤ (Real.pi / lam) ^ (1 / 2 : ℝ) := by
    rw [norm_cpow_one_half, norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le hlam_pos hb_norm) (by norm_num)
  have hpow_le : ‖(Real.pi / b) ^ (1 / 2 : ℂ)‖ ^ (q + 1) ≤
      Real.pi ^ (((q : ℝ) + 1) / 2) * lam ^ (-(((q : ℝ) + 1) / 2)) := by
    calc ‖(Real.pi / b) ^ (1 / 2 : ℂ)‖ ^ (q + 1)
        ≤ ((Real.pi / lam) ^ (1 / 2 : ℝ)) ^ (q + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) hhalf_norm (q + 1)
      _ = (Real.pi / lam) ^ (((q : ℝ) + 1) / 2) := by
          rw [← Real.rpow_natCast _ (q + 1),
            ← Real.rpow_mul (div_nonneg Real.pi_pos.le hlam_pos.le)]
          congr 1; push_cast; ring
      _ = Real.pi ^ (((q : ℝ) + 1) / 2) * lam ^ (-(((q : ℝ) + 1) / 2)) := by
          rw [Real.div_rpow Real.pi_pos.le hlam_pos.le, Real.rpow_neg hlam_pos.le, div_eq_mul_inv]
  rw [show ‖∫ u in Ioi (0 : ℝ), Complex.exp (-b * (u : ℂ) ^ 2) * ((u ^ q : ℝ) : ℂ)‖ =
      ‖(Real.pi / b) ^ (1 / 2 : ℂ)‖ ^ (q + 1) / (volume : Measure 𝔼[q + 1]).toSphere.real univ by
    rw [← hid, mul_div_cancel_left₀ _ hsurf_pos.ne']]
  exact (div_le_div_of_nonneg_right hpow_le hsurf_pos.le).trans_eq (by ring)

private lemma re_cpow_one_half_nonneg_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    0 ≤ (u ^ (1 / 2 : ℂ)).re := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hcos : 0 < Real.cos u.arg := by
    rw [Complex.cos_arg hu_ne]; exact div_pos hu (norm_pos_iff.mpr hu_ne)
  have harg_lt : u.arg < Real.pi / 2 := by
    by_contra! hge
    exact hcos.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (u.arg_le_pi.trans (by linarith [Real.pi_pos])))
  have harg_gt : -Real.pi / 2 < u.arg := by
    by_contra! hle
    have hcos_neg := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith : Real.pi / 2 ≤ -u.arg)
      ((neg_lt_neg (Complex.neg_pi_lt_arg u)).le.trans (by linarith [Real.pi_pos]))
    rw [Real.cos_neg] at hcos_neg; exact hcos.not_ge hcos_neg
  have him : (Complex.log u * (1 / 2 : ℂ)).im = u.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]; ring
  rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.exp_re, him]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)

private lemma norm_gaussian_half_power_sub_le (m : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) :
    ‖((Real.pi / (1 + Complex.I * (lam : ℂ))) ^ (1 / 2 : ℂ)) ^ (m + 1) -
        (((Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ))‖ ≤
      ((m + 1 : ℝ) * Real.sqrt 2 * Real.pi ^ (((m : ℝ) + 1) / 2)) *
        lam ^ (-(((m : ℝ) + 3) / 2)) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  let b : ℂ := 1 + Complex.I * (lam : ℂ)
  have hb_norm_ge : lam ≤ ‖b‖ := by
    have hle : lam ^ 2 ≤ Complex.normSq b := by simp [b, Complex.normSq_apply, sq]
    have := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq hlam_pos.le, ← Complex.norm_def] at this
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (hlam_pos.trans_le hb_norm_ge).ne'
  let u : ℂ := Real.pi / b
  have hu_ne : u ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hb_ne
  have hu_re : 0 < u.re := by
    rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero,
      show b.re = 1 by simp [b], mul_one]
    exact div_pos Real.pi_pos (Complex.normSq_pos.mpr hb_ne)
  let z : ℂ := u ^ (1 / 2 : ℂ)
  let w : ℂ := (((Real.pi / lam) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  have hz_re : 0 ≤ z.re := re_cpow_one_half_nonneg_of_re_pos hu_re
  have hw_re : w.re = Real.sqrt (Real.pi / (2 * lam)) := by
    dsimp only [w]
    rw [show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_div, Real.cos_neg,
      Real.cos_pi_div_four, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, ← Real.sqrt_eq_rpow]
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
    ring
  have hsum_ge : Real.sqrt (Real.pi / (2 * lam)) ≤ ‖z + w‖ :=
    (by linarith : Real.sqrt (Real.pi / (2 * lam)) ≤ z.re + w.re).trans
      ((Complex.add_re z w).symm ▸ (le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hz_sq : z ^ 2 = u := by rw [sq, ← Complex.cpow_add _ _ hu_ne]; norm_num
  have hw_sq : w ^ 2 = (Real.pi : ℂ) / (Complex.I * (lam : ℂ)) := by
    dsimp only [w]
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_div, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, zero_add, neg_one_mul,
      Complex.ofReal_div]
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    field_simp [hlamC, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hdiff_sq : ‖z ^ 2 - w ^ 2‖ ≤ Real.pi / lam ^ 2 := by
    have hIlam : Complex.I * (lam : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
    have hsub : z ^ 2 - w ^ 2 = -(Real.pi : ℂ) / (b * (Complex.I * (lam : ℂ))) := by
      rw [hz_sq, hw_sq]; dsimp only [u]
      rw [div_sub_div _ _ hb_ne hIlam]; congr 1; dsimp only [b]; ring
    rw [hsub, norm_div, norm_neg, Complex.norm_of_nonneg Real.pi_pos.le, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_of_nonneg hlam_pos.le]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (sq_pos_of_pos hlam_pos)
      (by nlinarith [hb_norm_ge])
  have hzw_diff : ‖z - w‖ ≤ Real.sqrt (2 * Real.pi) * lam ^ (-(3 / 2 : ℝ)) := by
    have h1 : ‖z - w‖ ≤ (Real.pi / lam ^ 2) / Real.sqrt (Real.pi / (2 * lam)) := by
      rw [le_div_iff₀ (by positivity)]
      calc ‖z - w‖ * Real.sqrt (Real.pi / (2 * lam))
          ≤ ‖z - w‖ * ‖z + w‖ := mul_le_mul_of_nonneg_left hsum_ge (norm_nonneg _)
        _ = ‖z ^ 2 - w ^ 2‖ := by rw [← norm_mul]; congr 1; ring
        _ ≤ Real.pi / lam ^ 2 := hdiff_sq
    refine h1.trans_eq ?_
    rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul hlam_pos.le, show -(3 / 2 : ℝ) * (2 : ℕ) = -3 by norm_num,
      Real.rpow_neg hlam_pos.le, show lam ^ (3 : ℝ) = lam ^ 3 by norm_num]
    field_simp [Real.pi_pos.ne', hlam_pos.ne']
  have hz_norm : ‖z‖ ≤ (Real.pi / lam) ^ (1 / 2 : ℝ) := by
    rw [norm_cpow_one_half, norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le hlam_pos hb_norm_ge) (by norm_num)
  have hw_norm : ‖w‖ = (Real.pi / lam) ^ (1 / 2 : ℝ) := by
    dsimp only [w]
    rw [norm_mul, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
        ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (by positivity)]
  have hw_pow : w ^ (m + 1) = (((Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) := by
    dsimp only [w]
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg Real.pi_pos.le hlam_pos.le), ← Complex.exp_nat_mul]
    congr 2 <;> [congr 1; skip] <;> push_cast <;> ring
  rw [← hw_pow, show z ^ (m + 1) - w ^ (m + 1) =
      (z - w) * ∑ j ∈ Finset.range (m + 1), z ^ j * w ^ (m - j) by
    rw [mul_comm]; simpa using (geom_sum₂_mul z w (m + 1)).symm, norm_mul]
  have hsum_norm : ‖∑ j ∈ Finset.range (m + 1), z ^ j * w ^ (m - j)‖ ≤
      ((m : ℝ) + 1) * (Real.pi ^ ((m : ℝ) / 2) * lam ^ (-((m : ℝ) / 2))) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ Real.pi ^ ((m : ℝ) / 2) * lam ^ (-((m : ℝ) / 2)))
        fun j hj ↦ ?_).trans_eq ?_)
    · have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_pow, norm_pow, hw_norm]
      calc ‖z‖ ^ j * ((Real.pi / lam) ^ (1 / 2 : ℝ)) ^ (m - j)
          ≤ ((Real.pi / lam) ^ (1 / 2 : ℝ)) ^ j * ((Real.pi / lam) ^ (1 / 2 : ℝ)) ^ (m - j) := by
            gcongr
        _ = ((Real.pi / lam) ^ (1 / 2 : ℝ)) ^ m := by rw [← pow_add, Nat.add_sub_of_le hj_le]
        _ = (Real.pi / lam) ^ ((m : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
        _ = Real.pi ^ ((m : ℝ) / 2) * lam ^ (-((m : ℝ) / 2)) := by
            rw [Real.div_rpow Real.pi_pos.le hlam_pos.le, Real.rpow_neg hlam_pos.le, div_eq_mul_inv]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc ‖z - w‖ * ‖∑ j ∈ Finset.range (m + 1), z ^ j * w ^ (m - j)‖
      ≤ (Real.sqrt (2 * Real.pi) * lam ^ (-(3 / 2 : ℝ))) *
          (((m : ℝ) + 1) * (Real.pi ^ ((m : ℝ) / 2) * lam ^ (-((m : ℝ) / 2)))) :=
        mul_le_mul hzw_diff hsum_norm (norm_nonneg _) (by positivity)
    _ = ((m : ℝ) + 1) * Real.sqrt 2 * (Real.sqrt Real.pi * Real.pi ^ ((m : ℝ) / 2)) *
          (lam ^ (-(3 / 2 : ℝ)) * lam ^ (-((m : ℝ) / 2))) := by
        rw [Real.sqrt_mul zero_le_two]; ring
    _ = ((m + 1 : ℝ) * Real.sqrt 2 * Real.pi ^ (((m : ℝ) + 1) / 2)) *
          lam ^ (-(((m : ℝ) + 3) / 2)) := by
        rw [Real.sqrt_eq_rpow Real.pi, ← Real.rpow_add Real.pi_pos, ← Real.rpow_add hlam_pos]
        congr 2 <;> [congr 1; skip] <;> ring

private lemma pow_mul_one_add_sq_pow_expand (k N : ℕ) (u : ℝ) :
    u ^ k * (1 + u ^ 2) ^ N * Real.exp (-u ^ 2) =
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (u ^ (k + 2 * j) * Real.exp (-u ^ 2)) := by
  rw [add_comm (1 : ℝ) (u ^ 2), add_pow]
  simp only [one_pow, mul_one, ← pow_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : u ^ k * u ^ (2 * j) = u ^ (k + 2 * j) := (pow_add u k (2 * j)).symm
  linear_combination (norm := ring) ((N.choose j : ℝ) * Real.exp (-u ^ 2)) * hp

private lemma integrableOn_pow_one_add_sq_pow_exp_neg_sq (k N : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * (1 + u ^ 2) ^ N * Real.exp (-u ^ 2)) (Ioi 0) volume := by
  rw [IntegrableOn, funext (pow_mul_one_add_sq_pow_expand k N)]
  refine integrable_finset_sum' _ fun j _ ↦ Integrable.const_mul ?_ _
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (k + 2 * j) * Real.exp (-x ^ 2)) (Ioi 0) volume := by
    simpa only [Real.rpow_natCast, neg_one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := ((k + 2 * j : ℕ) : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) (k + 2 * j)])
  exact hint

private lemma tendsto_pow_one_add_sq_pow_exp_neg_sq_atTop (k N : ℕ) :
    Tendsto (fun u : ℝ ↦ u ^ k * (1 + u ^ 2) ^ N * Real.exp (-u ^ 2)) atTop (𝓝 0) := by
  rw [funext (pow_mul_one_add_sq_pow_expand k N)]
  have hterm : ∀ j : ℕ, Tendsto
      (fun u : ℝ ↦ (N.choose j : ℝ) * (u ^ (k + 2 * j) * Real.exp (-u ^ 2))) atTop (𝓝 0) :=
    fun j ↦ by
      simpa only [mul_zero, Real.rpow_natCast, neg_one_mul] using
        ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1) one_pos
          ((k + 2 * j : ℕ) : ℝ)).tendsto_zero_of_tendsto
          (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0)))).const_mul
          (N.choose j : ℝ)
  suffices ∀ s : Finset ℕ, Tendsto
      (fun u : ℝ ↦ ∑ j ∈ s, (N.choose j : ℝ) * (u ^ (k + 2 * j) * Real.exp (-u ^ 2)))
      atTop (𝓝 0) from this _
  intro s; classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih => simp_rw [Finset.sum_insert hj]; simpa using (hterm j).add ih

private lemma oscillatory_gaussian_ibp_step (k N : ℕ) {Q : ℝ → ℂ} (hQ : ContDiff ℝ 1 Q)
    {B : ℝ} (hQ0 : ∀ u : ℝ, ‖Q u‖ ≤ B * (1 + u ^ 2) ^ N)
    (hQ1 : ∀ u : ℝ, ‖deriv Q u‖ ≤ B * (1 + u ^ 2) ^ N) {lam : ℝ} (hlam : 1 ≤ lam) :
    (∫ u in Ioi (0 : ℝ), Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
        ((u ^ (k + 2) : ℝ) : ℂ) * (Q u * (Real.exp (-u ^ 2) : ℂ))) =
      (2 * Complex.I * (lam : ℂ))⁻¹ *
        ∫ u in Ioi (0 : ℝ), Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
          ((u ^ k : ℝ) : ℂ) *
          ((((k + 1 : ℂ) - 2 * (u : ℂ) ^ 2) * Q u + (u : ℂ) * deriv Q u) *
            (Real.exp (-u ^ 2) : ℂ)) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg (Q 0)).trans (hQ0 0)
  have h2Ilam : 2 * Complex.I * (lam : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
  let c : ℂ := -(2 * Complex.I * (lam : ℂ))⁻¹
  let Q' : ℝ → ℂ := fun u ↦ ((k + 1 : ℂ) - 2 * (u : ℂ) ^ 2) * Q u + (u : ℂ) * deriv Q u
  let F : ℝ → ℂ := fun u ↦ (c * Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2)) *
    (((u : ℂ) ^ (k + 1) * Q u) * (Real.exp (-u ^ 2) : ℂ))
  let F₁ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
    ((u ^ (k + 2) : ℝ) : ℂ) * (Q u * (Real.exp (-u ^ 2) : ℂ))
  let F₂ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
    ((u ^ k : ℝ) : ℂ) * (Q' u * (Real.exp (-u ^ 2) : ℂ))
  have hderiv : ∀ u : ℝ, HasDerivAt F (F₁ u + c * F₂ u) u := fun u ↦ by
    have hd_osc : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ) ^ 2))
        ((-Complex.I * (lam : ℂ) * (2 * (u : ℂ))) *
          Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2)) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -Complex.I * (lam : ℂ) * (x : ℂ) ^ 2)
          (-Complex.I * (lam : ℂ) * (2 * (u : ℂ))) u := by
        simpa using ((hasDerivAt_pow 2 (u : ℂ)).const_mul (-Complex.I * (lam : ℂ))).comp_ofReal
      simpa [mul_comm] using h1.cexp
    have hd_pow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (u : ℂ) ^ k) u := by
      simpa using (hasDerivAt_pow (k + 1) (u : ℂ)).comp_ofReal
    have hd_Q : HasDerivAt Q (deriv Q u) u := (hQ.differentiable one_ne_zero u).hasDerivAt
    have hd_exp : HasDerivAt (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ))
        ((-2 * (u : ℂ)) * (Real.exp (-u ^ 2) : ℂ)) u := by
      have hr : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) ((-2 * u) * Real.exp (-u ^ 2)) u := by
        convert ((hasDerivAt_pow 2 u).fun_neg).exp using 1; ring
      simpa [Complex.ofReal_mul, Complex.ofReal_neg] using hr.ofReal_comp
    refine ((hd_osc.const_mul c).fun_mul ((hd_pow.fun_mul hd_Q).fun_mul hd_exp)).congr_deriv ?_
    dsimp only [F₁, F₂, Q']
    have hc_cancel : c * (-Complex.I * (lam : ℂ) * (2 * (u : ℂ))) = (u : ℂ) := by
      dsimp only [c]
      calc -(2 * Complex.I * (lam : ℂ))⁻¹ * (-Complex.I * (lam : ℂ) * (2 * (u : ℂ)))
          = ((2 * Complex.I * (lam : ℂ))⁻¹ * (2 * Complex.I * (lam : ℂ))) * (u : ℂ) := by ring
        _ = (u : ℂ) := by rw [inv_mul_cancel₀ h2Ilam, one_mul]
    simp only [Complex.ofReal_pow, Nat.cast_add, Nat.cast_one]
    linear_combination (norm := ring)
      (Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (k + 1) * Q u *
        (Real.exp (-u ^ 2) : ℂ)) * hc_cancel
  have hexp_norm : ∀ u : ℝ, ‖Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2)‖ = 1 := fun u ↦ by
    rw [show -Complex.I * (lam : ℂ) * (u : ℂ) ^ 2 = ((-lam * u ^ 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hint₁ : IntegrableOn F₁ (Ioi 0) volume := by
    have hcont : Continuous F₁ := by dsimp only [F₁]; have := hQ.continuous; fun_prop
    refine ((integrableOn_pow_one_add_sq_pow_exp_neg_sq (k + 2) N).const_mul B).mono'
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with (u : ℝ) (hu : 0 < u)
    dsimp only [F₁]
    rw [norm_mul, norm_mul, norm_mul, hexp_norm, one_mul,
      Complex.norm_of_nonneg (pow_nonneg hu.le _), Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hQ0 u) (Real.exp_pos _).le)
      (pow_nonneg hu.le _)).trans_eq (by ring)
  have hint₂ : IntegrableOn F₂ (Ioi 0) volume := by
    have hQ'_cont : Continuous Q' := by
      dsimp only [Q']; have := hQ.continuous; have := hQ.continuous_deriv le_rfl; fun_prop
    have hcont : Continuous F₂ := by dsimp only [F₂]; fun_prop
    refine ((integrableOn_pow_one_add_sq_pow_exp_neg_sq k (N + 1)).const_mul
      ((k + 4 : ℝ) * B)).mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with (u : ℝ) (hu : 0 < u)
    dsimp only [F₂, Q']
    rw [norm_mul, norm_mul, norm_mul, hexp_norm, one_mul,
      Complex.norm_of_nonneg (pow_nonneg hu.le _), Complex.norm_of_nonneg (Real.exp_pos _).le]
    have hu_le : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    have hp1 : ‖(k + 1 : ℂ) - 2 * (u : ℂ) ^ 2‖ ≤ (k + 3 : ℝ) * (1 + u ^ 2) := by
      refine (norm_sub_le _ _).trans ?_
      have hk1 : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
      rw [hk1, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℝ) k]
    have hQ'_le : ‖((k + 1 : ℂ) - 2 * (u : ℂ) ^ 2) * Q u + (u : ℂ) * deriv Q u‖ ≤
        (k + 4 : ℝ) * B * (1 + u ^ 2) ^ (N + 1) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (add_le_add (mul_le_mul hp1 (hQ0 u) (norm_nonneg _) (by positivity))
        (mul_le_mul hu_le (hQ1 u) (norm_nonneg _) (by positivity))).trans_eq
        (by rw [pow_succ]; ring)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ'_le (Real.exp_pos _).le)
      (pow_nonneg hu.le _)).trans_eq (by ring)
  have htend : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_pow_one_add_sq_pow_exp_neg_sq_atTop (k + 1) N).const_mul (‖c‖ * B))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with (u : ℝ) (hu : 0 < u)
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hexp_norm, mul_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hu.le, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hQ0 u) (pow_nonneg hu.le _)) (Real.exp_pos _).le)
      (norm_nonneg c)).trans_eq (by ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hderiv u)
    (hint₁.add (hint₂.const_mul c)) htend
  rw [show F 0 = 0 by simp [F], sub_zero, integral_add hint₁ (hint₂.const_mul c),
    integral_const_mul] at hftc
  dsimp only [c] at hftc; rw [neg_mul] at hftc; exact sub_eq_zero.mp hftc

private lemma contDiff_infty_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  hf.iterate_deriv 1

private lemma iteratedDeriv_succ_const (m : ℕ) (c : ℂ) (u : ℝ) :
    iteratedDeriv (m + 1) (fun _ : ℝ ↦ c) u = 0 := by
  induction m generalizing u with
  | zero => simp [deriv_const']
  | succ m ih => rw [iteratedDeriv_succ]; simp [funext ih, deriv_const']

private lemma norm_iteratedDeriv_step_poly (r k N : ℕ) {Q : ℝ → ℂ} (hQ : ContDiff ℝ ∞ Q)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j ≤ r + 1, ∀ u : ℝ, ‖iteratedDeriv j Q u‖ ≤ B * (1 + u ^ 2) ^ N) :
    ∀ j ≤ r, ∀ u : ℝ,
      ‖iteratedDeriv j
          (fun x : ℝ ↦ ((k + 1 : ℂ) - 2 * (x : ℂ) ^ 2) * Q x + (x : ℂ) * deriv Q x) u‖ ≤
        (((k + 5 : ℝ) * 2 ^ r) * B) * (1 + u ^ 2) ^ (N + 1) := by
  let p₁ : ℝ → ℂ := fun x ↦ (k + 1 : ℂ) - 2 * (Complex.ofRealCLM x) ^ 2
  let p₂ : ℝ → ℂ := fun x ↦ Complex.ofRealCLM x
  have hp₁_smooth : ContDiff ℝ ∞ p₁ :=
    contDiff_const.sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2))
  have hp₂_smooth : ContDiff ℝ ∞ p₂ := Complex.ofRealCLM.contDiff
  have hdQ_smooth : ContDiff ℝ ∞ (deriv Q) := contDiff_infty_deriv hQ
  have hp₁_d1 : deriv p₁ = fun x : ℝ ↦ -4 * (x : ℂ) := funext fun x ↦ by
    refine HasDerivAt.deriv ?_
    change HasDerivAt (fun y : ℝ ↦ (k + 1 : ℂ) - 2 * (y : ℂ) ^ 2) (-4 * (x : ℂ)) x
    convert (hasDerivAt_const x (k + 1 : ℂ)).sub
      (((hasDerivAt_pow 2 (x : ℂ)).const_mul (2 : ℂ)).comp_ofReal) using 1; ring
  have hp₁_d2 : deriv (deriv p₁) = fun _ : ℝ ↦ (-4 : ℂ) := funext fun x ↦ by
    rw [hp₁_d1]; simpa using (((hasDerivAt_id (x : ℂ)).const_mul (-4 : ℂ)).comp_ofReal).deriv
  have hp₁_bd : ∀ i : ℕ, ∀ u : ℝ, ‖iteratedFDeriv ℝ i p₁ u‖ ≤ (k + 4 : ℝ) * (1 + u ^ 2) := by
    intro i u; rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    match i with
    | 0 =>
      rw [iteratedDeriv_zero]; change ‖(k + 1 : ℂ) - 2 * (u : ℂ) ^ 2‖ ≤ _
      refine (norm_sub_le _ _).trans ?_
      have hk1 : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
      rw [hk1, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℝ) k]
    | 1 =>
      rw [iteratedDeriv_one, hp₁_d1, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs]
      nlinarith [sq_abs u, sq_nonneg (|u| - 1), sq_nonneg u, Nat.cast_nonneg (α := ℝ) k]
    | 2 =>
      change ‖iteratedDeriv (1 + 1) p₁ u‖ ≤ _
      rw [iteratedDeriv_succ, iteratedDeriv_one, hp₁_d2, norm_neg, Complex.norm_ofNat]
      nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℝ) k]
    | m + 3 =>
      change ‖iteratedDeriv ((m + 1) + 1 + 1) p₁ u‖ ≤ _
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hp₁_d2, iteratedDeriv_succ_const m (-4) u,
        norm_zero]; positivity
  have hp₂_d1 : deriv p₂ = fun _ : ℝ ↦ (1 : ℂ) := funext fun x ↦ by
    change deriv (fun y : ℝ ↦ (y : ℂ)) x = 1
    simpa using ((hasDerivAt_id (x : ℂ)).comp_ofReal).deriv
  have hp₂_bd : ∀ i : ℕ, ∀ u : ℝ, ‖iteratedFDeriv ℝ i p₂ u‖ ≤ 1 + u ^ 2 := by
    intro i u; rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    match i with
    | 0 =>
      rw [iteratedDeriv_zero]; change ‖(u : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    | 1 => rw [iteratedDeriv_one, hp₂_d1, norm_one]; nlinarith [sq_nonneg u]
    | m + 2 =>
      change ‖iteratedDeriv ((m + 1) + 1) p₂ u‖ ≤ _
      rw [iteratedDeriv_succ', hp₂_d1, iteratedDeriv_succ_const m 1 u, norm_zero]; positivity
  intro j hj u
  have hj_wt : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hadd : iteratedFDeriv ℝ j (fun x ↦ p₁ x * Q x + p₂ x * deriv Q x) u =
      iteratedFDeriv ℝ j (fun x ↦ p₁ x * Q x) u +
        iteratedFDeriv ℝ j (fun x ↦ p₂ x * deriv Q x) u := by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_add_apply
      ((hp₁_smooth.mul hQ).contDiffAt.of_le hj_wt).contDiffWithinAt
      ((hp₂_smooth.mul hdQ_smooth).contDiffAt.of_le hj_wt).contDiffWithinAt
      uniqueDiffOn_univ (mem_univ u)
  change ‖iteratedFDeriv ℝ j (fun x ↦ p₁ x * Q x + p₂ x * deriv Q x) u‖ ≤ _
  rw [hadd]
  have hsum_choose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ one_le_two hj
  have hb1 : ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i p₁ u‖ * ‖iteratedFDeriv ℝ (j - i) Q u‖ ≤
      (2 : ℝ) ^ r * ((k + 4 : ℝ) * B * (1 + u ^ 2) ^ (N + 1)) := by
    refine (Finset.sum_le_sum
      (g := fun i ↦ (j.choose i : ℝ) * ((k + 4 : ℝ) * (1 + u ^ 2)) * (B * (1 + u ^ 2) ^ N))
      fun i _ ↦ ?_).trans ?_
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (f := Q)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hp₁_bd i u) (Nat.cast_nonneg _))
        (hB (j - i) ((Nat.sub_le j i).trans (hj.trans (Nat.le_succ r))) u)
        (norm_nonneg _) (by positivity)
    · rw [show (∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ((k + 4 : ℝ) * (1 + u ^ 2)) * (B * (1 + u ^ 2) ^ N)) =
          (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
            ((k + 4 : ℝ) * B * (1 + u ^ 2) ^ (N + 1)) by
        rw [Finset.sum_mul, pow_succ]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hsum_choose]
      exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  have hb2 : ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i p₂ u‖ * ‖iteratedFDeriv ℝ (j - i) (deriv Q) u‖ ≤
      (2 : ℝ) ^ r * (B * (1 + u ^ 2) ^ (N + 1)) := by
    refine (Finset.sum_le_sum
      (g := fun i ↦ (j.choose i : ℝ) * (1 + u ^ 2) * (B * (1 + u ^ 2) ^ N))
      fun i _ ↦ ?_).trans ?_
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (f := deriv Q), ← iteratedDeriv_succ']
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hp₂_bd i u) (Nat.cast_nonneg _))
        (hB (j - i + 1) (Nat.succ_le_succ ((Nat.sub_le j i).trans hj)) u)
        (norm_nonneg _) (by positivity)
    · rw [show (∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (1 + u ^ 2) * (B * (1 + u ^ 2) ^ N)) =
          (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (B * (1 + u ^ 2) ^ (N + 1)) by
        rw [Finset.sum_mul, pow_succ]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hsum_choose]
      exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_iteratedFDeriv_mul_le (N := ∞) hp₁_smooth hQ u (n := j) hj_wt).trans hb1)
    ((norm_iteratedFDeriv_mul_le (N := ∞) hp₂_smooth hdQ_smooth u (n := j) hj_wt).trans
      hb2)).trans_eq (by ring))

private lemma oscillatory_gaussian_ibp_bound (r m N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Q : ℝ → ℂ}, ContDiff ℝ ∞ Q → ∀ {B : ℝ}, 0 ≤ B →
      (∀ j ≤ r, ∀ u : ℝ, ‖iteratedDeriv j Q u‖ ≤ B * (1 + u ^ 2) ^ N) →
      ∀ {lam : ℝ}, 1 ≤ lam →
      ‖∫ u in Ioi (0 : ℝ), Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
          ((u ^ (m + 2 * r) : ℝ) : ℂ) * (Q u * (Real.exp (-u ^ 2) : ℂ))‖ ≤
        K * B * lam ^ (-(r : ℝ)) := by
  induction r generalizing m N with
  | zero =>
    let K₀ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ m * (1 + u ^ 2) ^ N * Real.exp (-u ^ 2)
    refine ⟨K₀, setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity,
      fun {Q} hQ {B} _ hB {lam} _ ↦ ?_⟩
    simp only [mul_zero, add_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint := (integrableOn_pow_one_add_sq_pow_exp_neg_sq m N).const_mul B
    have hle : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi (0 : ℝ)),
        ‖Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
          (Q u * (Real.exp (-u ^ 2) : ℂ))‖ ≤
        B * (u ^ m * (1 + u ^ 2) ^ N * Real.exp (-u ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with (u : ℝ) (hu : 0 < u)
      rw [norm_mul, norm_mul, norm_mul,
        show -Complex.I * (lam : ℂ) * (u : ℂ) ^ 2 = ((-lam * u ^ 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_of_nonneg (pow_nonneg hu.le _),
        Complex.norm_of_nonneg (Real.exp_pos _).le]
      have h0 := hB 0 le_rfl u; rw [iteratedDeriv_zero] at h0
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le)
        (pow_nonneg hu.le _)).trans_eq (by ring)
    have hcont : Continuous (fun u : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
        ((u ^ m : ℝ) : ℂ) * (Q u * (Real.exp (-u ^ 2) : ℂ))) := by
      have := hQ.continuous; fun_prop
    exact (integral_mono_ae (hint.mono' hcont.aestronglyMeasurable.restrict hle).norm hint
      hle).trans_eq (by rw [integral_const_mul, mul_comm])
  | succ r ih =>
    obtain ⟨K₁, hK₁_nn, hK₁⟩ := ih m (N + 1)
    refine ⟨K₁ * ((m + 2 * r + 5 : ℝ) * 2 ^ r), by positivity,
      fun {Q} hQ {B} hB0 hB {lam} hlam ↦ ?_⟩
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    rw [show m + 2 * (r + 1) = (m + 2 * r) + 2 by omega,
      oscillatory_gaussian_ibp_step (m + 2 * r) N
        (hQ.of_le (WithTop.coe_le_coe.mpr le_top))
        (fun u ↦ by simpa using hB 0 (Nat.zero_le _) u)
        (fun u ↦ by simpa using hB 1 (by omega) u) hlam, norm_mul]
    let Q' : ℝ → ℂ := fun x ↦
      (((m + 2 * r : ℕ) + 1 : ℂ) - 2 * (x : ℂ) ^ 2) * Q x + (x : ℂ) * deriv Q x
    have hQ'_smooth : ContDiff ℝ ∞ Q' :=
      ((contDiff_const.sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2))).mul hQ).add
        (Complex.ofRealCLM.contDiff.mul (contDiff_infty_deriv hQ))
    have hQ'_bd : ∀ j ≤ r, ∀ u : ℝ,
        ‖iteratedDeriv j Q' u‖ ≤ (((m + 2 * r + 5 : ℝ) * 2 ^ r) * B) * (1 + u ^ 2) ^ (N + 1) := by
      simpa [Q', Nat.cast_add, add_assoc] using
        norm_iteratedDeriv_step_poly r (m + 2 * r) N hQ hB0 hB
    have hinv_le : ‖(2 * Complex.I * (lam : ℂ))⁻¹‖ ≤ lam ^ (-1 : ℝ) := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_of_nonneg hlam_pos.le, Real.rpow_neg_one]
      exact inv_anti₀ hlam_pos (by linarith)
    have hrec := hK₁ hQ'_smooth (by positivity) hQ'_bd hlam
    change ‖(2 * Complex.I * (lam : ℂ))⁻¹‖ *
      ‖∫ u in Ioi (0 : ℝ), Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
        ((u ^ (m + 2 * r) : ℝ) : ℂ) * (Q' u * (Real.exp (-u ^ 2) : ℂ))‖ ≤ _
    refine (mul_le_mul hinv_le hrec (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show lam ^ (-1 : ℝ) * (K₁ * (((m + 2 * r + 5 : ℝ) * 2 ^ r) * B) * lam ^ (-(r : ℝ))) =
        K₁ * ((m + 2 * r + 5 : ℝ) * 2 ^ r) * B * (lam ^ (-1 : ℝ) * lam ^ (-(r : ℝ))) by ring,
      ← Real.rpow_add hlam_pos]
    congr 2; push_cast; ring

private lemma even_iteratedDeriv_odd_zero {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (heven : ∀ u : ℝ, F (-u) = F u) (j : ℕ) :
    iteratedDeriv (2 * j + 1) F 0 = 0 := by
  have hneg : ∀ (k : ℕ) (u : ℝ), iteratedDeriv k F (-u) = (-1 : ℂ) ^ k * iteratedDeriv k F u := by
    intro k; induction k with
    | zero => intro u; simp [heven u]
    | succ k ih =>
      intro u
      have hdiff_k : Differentiable ℝ (iteratedDeriv k F) := by
        rw [iteratedDeriv_eq_iterate]
        exact (hF.iterate_deriv k).differentiable (by simp)
      have h1 : HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F (-u)) (-u) := by
        rw [iteratedDeriv_succ]; exact (hdiff_k (-u)).hasDerivAt
      have hd1 : deriv (fun x : ℝ ↦ iteratedDeriv k F (-x)) u = -iteratedDeriv (k + 1) F (-u) := by
        simpa only [Function.comp_def, neg_smul, one_smul] using
          (h1.scomp u (hasDerivAt_neg u)).deriv
      have hd2 : deriv (fun x : ℝ ↦ (-1 : ℂ) ^ k * iteratedDeriv k F x) u =
          (-1 : ℂ) ^ k * iteratedDeriv (k + 1) F u := by
        rw [iteratedDeriv_succ]
        exact ((hdiff_k u).hasDerivAt.const_mul _).deriv
      have heq : deriv (fun x : ℝ ↦ iteratedDeriv k F (-x)) u =
          deriv (fun x : ℝ ↦ (-1 : ℂ) ^ k * iteratedDeriv k F x) u := by
        rw [funext ih]
      rw [hd1, hd2] at heq
      rw [pow_succ]; linear_combination -heq
  have h := hneg (2 * j + 1) 0
  rw [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul] at h
  linear_combination h / 2

private lemma sum_range_even_add_odd {E : Type*} [AddCommMonoid E] (M : ℕ) (f : ℕ → E) :
    ∑ k ∈ Finset.range (2 * (M + 1)), f k =
      ∑ j ∈ Finset.range (M + 1), (f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp [Finset.sum_range_succ]
  | succ M ih =>
    rw [show 2 * (M + 1 + 1) = 2 * (M + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (n := M + 1), add_assoc]

private lemma taylorIntegralKernel_smooth_and_bound (M : ℕ) {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    {BF : ℝ} (hBF : ∀ j ≤ 3 * M + 3, ∀ u : ℝ, ‖iteratedDeriv j F u‖ ≤ BF) :
    let Q₀ : ℝ → ℂ := fun u ↦ ∫ s in Ioc (0 : ℝ) 1,
      (((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) : ℝ) •
        iteratedDeriv (2 * M + 2) F (s * u)
    ContDiff ℝ ∞ Q₀ ∧
      (∀ r ≤ M + 1, ∀ u : ℝ, ‖iteratedDeriv r Q₀ u‖ ≤ BF) ∧
      (∀ u : ℝ, 0 < u → F u - taylorWithinEval F (2 * M + 1) (Icc 0 u) 0 u =
        ((u ^ (2 * M + 2) : ℝ) : ℂ) * Q₀ u) := by
  intro Q₀
  let Qaux : ℕ → ℝ → ℂ := fun r u ↦ ∫ s in Ioc (0 : ℝ) 1,
    (((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ r) •
      iteratedDeriv (2 * M + 2 + r) F (s * u)
  have hQaux_zero : Q₀ = Qaux 0 := funext fun u ↦ by simp [Q₀, Qaux]
  have hmu_fin : volume (Ioc (0 : ℝ) 1) ≠ ⊤ := by simp
  have hstep : ∀ r : ℕ, ∀ u : ℝ, HasDerivAt (Qaux r) (Qaux (r + 1) u) u := by
    intro r u
    let g_k : ℝ → ℂ := iteratedDeriv (2 * M + 2 + r) F
    let g_k1 : ℝ → ℂ := iteratedDeriv (2 * M + 2 + (r + 1)) F
    have hg_smooth : ContDiff ℝ ∞ g_k := by
      dsimp only [g_k]; rw [iteratedDeriv_eq_iterate]; exact hF.iterate_deriv _
    have hg1_eq : deriv g_k = g_k1 := by
      dsimp only [g_k, g_k1]
      rw [show 2 * M + 2 + (r + 1) = (2 * M + 2 + r) + 1 by omega, iteratedDeriv_succ]
    have hg1_smooth : ContDiff ℝ ∞ g_k1 := hg1_eq ▸ contDiff_infty_deriv hg_smooth
    obtain ⟨C_loc, hC_loc⟩ :=
      (isCompact_Icc (a := -(‖u‖ + 2)) (b := ‖u‖ + 2)).exists_bound_of_continuousOn
        hg1_smooth.continuous.continuousOn
    let B_loc : ℝ := max C_loc 0
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x s ↦ (((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ r) • g_k (s * x))
      (F' := fun x s ↦ (((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ (r + 1)) •
        g_k1 (s * x))
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := ball u 1)
      (ball_mem_nhds u one_pos) ?_ ?_ ?_ (bound := fun _ ↦ B_loc) ?_
      (integrableOn_const hmu_fin) ?_).2
    · refine Eventually.of_forall fun x ↦ ?_
      have hc : Continuous (fun s : ℝ ↦
          (((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ r) • g_k (s * x)) := by
        have := hg_smooth.continuous; fun_prop
      exact hc.aestronglyMeasurable.restrict
    · have hc : Continuous (fun s : ℝ ↦
          (((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ r) • g_k (s * u)) := by
        have := hg_smooth.continuous; fun_prop
      exact hc.integrableOn_Ioc
    · have hc : Continuous (fun s : ℝ ↦
          (((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ (r + 1)) • g_k1 (s * u)) := by
        have := hg1_smooth.continuous; fun_prop
      exact hc.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2
      have hwt : |((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ (r + 1)| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact (mul_le_mul (div_le_div₀ zero_le_one (pow_le_one₀ (by linarith) (by linarith))
          one_pos (by exact_mod_cast Nat.factorial_pos _)) (pow_le_one₀ hs0 hs1)
          (pow_nonneg hs0 _) (by positivity)).trans_eq (by norm_num)
      have hx_norm : |s * x| ≤ ‖u‖ + 2 := by
        have hx_le : ‖x‖ ≤ ‖u‖ + 1 := by linarith [mem_ball_iff_norm.mp hx, norm_sub_norm_le x u]
        rw [abs_mul, abs_of_nonneg hs0, ← Real.norm_eq_abs]
        exact (mul_le_mul hs1 hx_le (norm_nonneg _) zero_le_one).trans (by linarith)
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hwt ((hC_loc (s * x) (abs_le.mp hx_norm)).trans (le_max_left _ _))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _ x _
      have hgk : HasDerivAt g_k (g_k1 (s * x)) (s * x) := by
        rw [← hg1_eq]; exact (hg_smooth.differentiable (by simp) (s * x)).hasDerivAt
      have hd1 : HasDerivAt (g_k ∘ HMul.hMul s) (s • g_k1 (s * x)) x :=
        (hgk.scomp x ((hasDerivAt_id x).const_mul s)).congr_deriv (by rw [mul_one])
      refine (hd1.const_smul (((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ r)).congr_deriv ?_
      rw [smul_smul]; congr 1; rw [pow_succ]; ring
  have hderiv_eq : ∀ r : ℕ, deriv (Qaux r) = Qaux (r + 1) := fun r ↦
    funext fun u ↦ (hstep r u).deriv
  have hdiff_all : ∀ r : ℕ, Differentiable ℝ (Qaux r) := fun r u ↦ (hstep r u).differentiableAt
  have hcontDiff : ∀ (n r : ℕ), ContDiff ℝ n (Qaux r) := by
    intro n; induction n with
    | zero => intro r; exact contDiff_zero.mpr (hdiff_all r).continuous
    | succ n ih =>
      intro r
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
      exact ⟨hdiff_all r, by simp, hderiv_eq r ▸ ih (r + 1)⟩
  have hiter_eq : ∀ r : ℕ, iteratedDeriv r Q₀ = Qaux r := by
    intro r; rw [hQaux_zero]; induction r with
    | zero => simp
    | succ r ih => rw [iteratedDeriv_succ, ih, hderiv_eq]
  refine ⟨hQaux_zero ▸ contDiff_infty.mpr fun n ↦ hcontDiff n 0, fun r hr u ↦ ?_,
    fun u hu ↦ ?_⟩
  · rw [hiter_eq r]; dsimp only [Qaux]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ᵐ (s : ℝ) ∂volume.restrict (Ioc (0 : ℝ) 1),
        ‖(((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ r) •
          iteratedDeriv (2 * M + 2 + r) F (s * u)‖ ≤ BF := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2
      have hwt : ((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ r ≤ 1 :=
        (mul_le_mul (div_le_div₀ zero_le_one (pow_le_one₀ (by linarith) (by linarith))
          one_pos (by exact_mod_cast Nat.factorial_pos _)) (pow_le_one₀ hs0 hs1)
          (pow_nonneg hs0 _) (by positivity)).trans_eq (by norm_num)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul hwt (hBF (2 * M + 2 + r) (by omega) (s * u)) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    have hc : Continuous (fun s : ℝ ↦
        ‖(((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) * s ^ r) •
          iteratedDeriv (2 * M + 2 + r) F (s * u)‖) := by
      have hFc : Continuous (iteratedDeriv (2 * M + 2 + r) F) := by
        rw [iteratedDeriv_eq_iterate]; exact (hF.iterate_deriv _).continuous
      fun_prop
    refine (integral_mono_ae hc.integrableOn_Ioc (integrableOn_const hmu_fin) hle).trans ?_
    simp [Real.volume_real_Ioc_of_le zero_le_one]
  · have huIcc : uIcc 0 u = Icc 0 u := uIcc_of_le hu.le
    have hrem := taylor_integral_remainder (f := F) (x₀ := 0) (x := u) (n := 2 * M + 1)
      (hF.contDiffOn.of_le
        (WithTop.coe_le_coe.mpr le_top : (((2 * M + 1 + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)))
    rw [huIcc] at hrem; rw [hrem]
    have huniq : UniqueDiffOn ℝ (Icc 0 u) := uniqueDiffOn_Icc hu
    have hcongr : ∫ t in (0 : ℝ)..u,
          ((u - t) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) •
            iteratedDerivWithin (2 * M + 2) F (Icc 0 u) t =
        ∫ t in (0 : ℝ)..u,
          ((u - t) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) • iteratedDeriv (2 * M + 2) F t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [huIcc] at ht
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq
        (hF.contDiffAt.of_le
          (WithTop.coe_le_coe.mpr le_top : (((2 * M + 2 : ℕ) : WithTop ℕ∞) ≤ ∞))) ht]
    rw [hcongr]
    let g_int : ℝ → ℂ := fun t ↦
      ((u - t) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) • iteratedDeriv (2 * M + 2) F t
    have hsub := intervalIntegral.integral_comp_mul_right g_int hu.ne' (a := 0) (b := 1)
    rw [zero_mul, one_mul] at hsub
    have hinv_eq : (∫ t in (0 : ℝ)..u, g_int t) = u • ∫ s in (0 : ℝ)..1, g_int (s * u) := by
      rw [hsub, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
    rw [hinv_eq, intervalIntegral.integral_of_le zero_le_one]
    dsimp only [Q₀, g_int]
    rw [Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [Complex.real_smul, Complex.real_smul]
    have hpow : (u : ℂ) * ↑((u - s * u) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) =
        ((u ^ (2 * M + 2) : ℝ) : ℂ) * ↑((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) := by
      have hr : u * ((u - s * u) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) =
          u ^ (2 * M + 2) * ((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) := by
        rw [show u - s * u = u * (1 - s) by ring, mul_pow,
          show 2 * M + 2 = 1 + (2 * M + 1) by omega, pow_add, pow_one]; ring
      exact_mod_cast hr
    rw [← mul_assoc, hpow, mul_assoc]

/-- Sharp one-dimensional half-line stationary phase for smooth even profiles supported in
`[-5 / 4, 5 / 4]`, achieving `O(λ ^ (-(m + 3) / 2))` remainder for all `λ ≥ 1`. -/
theorem stationaryPhase_halfLine_even (m : ℕ) :
    ∃ (K_ord : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {H : ℝ → ℂ}, ContDiff ℝ ∞ H →
        (∀ u : ℝ, H (-u) = H u) →
        (∀ u : ℝ, 5 / 4 ≤ |u| → H u = 0) →
        ∀ {B : ℝ}, (∀ j ≤ K_ord, ∀ u : ℝ, ‖iteratedDeriv j H u‖ ≤ B) →
        ∀ {lam : ℝ}, 1 ≤ lam →
        ‖(∫ u in Ioi (0 : ℝ), Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
            ((u ^ m : ℝ) : ℂ) * H u) -
          ((((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ *
            (Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) * H 0‖ ≤
          C * B * lam ^ (-(((m : ℝ) + 3) / 2)) := by
  let M : ℕ := m + 1
  let K_ord : ℕ := 3 * M + 3
  let e_pos : ℝ → ℂ := fun u ↦ Complex.ofRealCLM (Real.exp (u ^ 2))
  have he_smooth : ContDiff ℝ ∞ e_pos :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.pow 2))
  have hex_bound : ∀ i : ℕ, ∃ E : ℝ, 0 ≤ E ∧
      ∀ u ∈ Icc (-2 : ℝ) 2, ‖iteratedFDeriv ℝ i e_pos u‖ ≤ E := fun i ↦ by
    have hc : Continuous (iteratedFDeriv ℝ i e_pos) :=
      (he_smooth.of_le
        (WithTop.coe_le_coe.mpr le_top : ((i : WithTop ℕ∞) ≤ ∞))).continuous_iteratedFDeriv le_rfl
    obtain ⟨E, hE⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max E 0, le_max_right _ _, fun u hu ↦ (hE u hu).trans (le_max_left _ _)⟩
  choose E_seq hE_nn hE_bd using hex_bound
  let E_max : ℝ := ∑ i ∈ Finset.range (K_ord + 1), E_seq i
  have hE_max_nn : 0 ≤ E_max := Finset.sum_nonneg fun i _ ↦ hE_nn i
  have hE_le : ∀ i ≤ K_ord, ∀ u ∈ Icc (-2 : ℝ) 2, ‖iteratedFDeriv ℝ i e_pos u‖ ≤ E_max :=
    fun i hi u hu ↦ (hE_bd i u hu).trans (Finset.single_le_sum (fun k _ ↦ hE_nn k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  obtain ⟨K_ibp, hK_ibp_nn, hK_ibp⟩ := oscillatory_gaussian_ibp_bound (M + 1) m 0
  let C_lead : ℝ := ((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ *
    ((m + 1 : ℝ) * Real.sqrt 2 * Real.pi ^ (((m : ℝ) + 1) / 2))
  let C_moments : ℝ := ∑ j ∈ Finset.range M,
    (Real.pi ^ ((((m + 2 * (j + 1) : ℕ) : ℝ) + 1) / 2) /
      (volume : Measure 𝔼[m + 2 * (j + 1) + 1]).toSphere.real univ)
  let C_F_fac : ℝ := (2 : ℝ) ^ K_ord * E_max
  let C_tot : ℝ := C_lead + C_F_fac * (C_moments + K_ibp)
  have hC_tot_nn : 0 ≤ C_tot := by
    have hsurf_pos := toSphere_real_univ_pos m
    have hC_mom_nn : 0 ≤ C_moments := Finset.sum_nonneg fun j _ ↦
      div_nonneg (by positivity) (toSphere_real_univ_pos _).le
    positivity
  refine ⟨K_ord, C_tot, hC_tot_nn, fun {H} hH heven hsupp {B} hB {lam} hlam ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hH0_norm : ‖H 0‖ ≤ B := by simpa using hB 0 (Nat.zero_le _) 0
  let F : ℝ → ℂ := fun u ↦ e_pos u * H u
  have hF_smooth : ContDiff ℝ ∞ F := he_smooth.mul hH
  have hF_even : ∀ u : ℝ, F (-u) = F u := fun u ↦ by dsimp only [F, e_pos]; rw [neg_sq, heven u]
  have hF0 : F 0 = H 0 := by simp [F, e_pos]
  let BF : ℝ := C_F_fac * B
  have hBF0 : 0 ≤ BF := by positivity
  have hBF : ∀ j ≤ K_ord, ∀ u : ℝ, ‖iteratedDeriv j F u‖ ≤ BF := by
    intro j hj u
    by_cases hu : |u| ≤ 2
    · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_mul_le (N := ∞) he_smooth hH u (n := j)
        (WithTop.coe_le_coe.mpr le_top : (j : WithTop ℕ∞) ≤ ∞)).trans ?_
      refine (Finset.sum_le_sum (g := fun i ↦ (j.choose i : ℝ) * E_max * B)
        fun i hi ↦ ?_).trans ?_
      · have hi_le : i ≤ K_ord := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (f := H)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hE_le i hi_le u (abs_le.mp hu))
          (Nat.cast_nonneg _)) (hB (j - i) ((Nat.sub_le j i).trans hj) u)
          (norm_nonneg _) (by positivity)
      · rw [show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * E_max * B) =
            (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (E_max * B) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
          show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j by
            exact_mod_cast Nat.sum_range_choose j]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj)
          (by positivity)).trans_eq (by dsimp only [BF, C_F_fac]; ring)
    · push Not at hu
      have hev : F =ᶠ[𝓝 u] (fun _ : ℝ ↦ (0 : ℂ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (mem_ofPred_eq.mpr (by linarith : (5 / 4 : ℝ) < |u|))] with x hx
        simp [F, hsupp x (le_of_lt hx)]
      have hzero_iter : iteratedDeriv j (fun _ : ℝ ↦ (0 : ℂ)) u = 0 := by
        cases j with
        | zero => simp
        | succ k => exact iteratedDeriv_succ_const k 0 u
      rw [(hev.iteratedDeriv j).eq_of_nhds, hzero_iter, norm_zero]; exact hBF0
  obtain ⟨hQ₀_smooth, hQ₀_bd, hQ₀_rem⟩ := taylorIntegralKernel_smooth_and_bound M hF_smooth hBF
  set Q₀ : ℝ → ℂ := fun u ↦ ∫ s in Ioc (0 : ℝ) 1,
    (((1 - s) ^ (2 * M + 1) / ((2 * M + 1)! : ℝ)) : ℝ) • iteratedDeriv (2 * M + 2) F (s * u)
  let c_coeff : ℕ → ℂ := fun j ↦
    ((((2 * (j + 1))! : ℝ)⁻¹ : ℝ) : ℂ) * iteratedDeriv (2 * (j + 1)) F 0
  let b : ℂ := 1 + Complex.I * (lam : ℂ)
  have hbre : 0 < b.re := by simp [b]
  have htaylor_eval : ∀ u : ℝ, 0 < u →
      taylorWithinEval F (2 * M + 1) (Icc 0 u) 0 u =
        H 0 + ∑ j ∈ Finset.range M, c_coeff j * ((u ^ (2 * (j + 1)) : ℝ) : ℂ) := by
    intro u hu
    rw [taylor_within_apply, show 2 * M + 1 + 1 = 2 * (M + 1) by omega]
    have hcongr : ∀ k : ℕ, (((k ! : ℝ)⁻¹ * (u - 0) ^ k) • iteratedDerivWithin k F (Icc 0 u) 0) =
        (((k ! : ℝ)⁻¹ * u ^ k : ℝ) : ℂ) * iteratedDeriv k F 0 := fun k ↦ by
      rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hu)
        (hF_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top : (k : WithTop ℕ∞) ≤ ∞))
        ⟨le_rfl, hu.le⟩, Complex.real_smul]
    simp_rw [hcongr]; rw [sum_range_even_add_odd M]
    simp_rw [show ∀ j : ℕ, ((((2 * j + 1)! : ℝ)⁻¹ * u ^ (2 * j + 1) : ℝ) : ℂ) *
        iteratedDeriv (2 * j + 1) F 0 = 0 from
      fun j ↦ by rw [even_iteratedDeriv_odd_zero hF_smooth hF_even j, mul_zero], add_zero]
    rw [Finset.sum_range_succ']
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
      Complex.ofReal_one, iteratedDeriv_zero, hF0, add_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c_coeff]; rw [Complex.ofReal_mul]; ring
  let g₁ : ℝ → ℂ := fun u ↦ H 0 * (Complex.exp (-b * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ))
  let g₂ : ℝ → ℂ := fun u ↦ ∑ j ∈ Finset.range M, c_coeff j *
    (Complex.exp (-b * (u : ℂ) ^ 2) * ((u ^ (m + 2 * (j + 1)) : ℝ) : ℂ))
  let g₃ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
    ((u ^ (m + 2 * (M + 1)) : ℝ) : ℂ) * (Q₀ u * (Real.exp (-u ^ 2) : ℂ))
  have hptwise : ∀ u ∈ Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) * H u =
        (g₁ u + g₂ u) + g₃ u := by
    intro u (hu : 0 < u)
    have hHF : H u = F u * (Real.exp (-u ^ 2) : ℂ) := by
      dsimp only [F, e_pos, Complex.ofRealCLM_apply]
      rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    have hFu : F u = H 0 + (∑ j ∈ Finset.range M, c_coeff j * ((u ^ (2 * (j + 1)) : ℝ) : ℂ)) +
        ((u ^ (2 * M + 2) : ℝ) : ℂ) * Q₀ u := by
      have := hQ₀_rem u hu; rw [htaylor_eval u hu] at this; linear_combination this
    have hexp_b : Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * (Real.exp (-u ^ 2) : ℂ) =
        Complex.exp (-b * (u : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp only [b]; push_cast; ring
    have hpow_rem : ((u ^ m : ℝ) : ℂ) * ((u ^ (2 * M + 2) : ℝ) : ℂ) =
        ((u ^ (m + 2 * (M + 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← pow_add, show 2 * M + 2 = 2 * (M + 1) by omega]
    rw [hHF, hFu]; dsimp only [g₁, g₂, g₃]
    calc Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
          ((H 0 + (∑ j ∈ Finset.range M, c_coeff j * ((u ^ (2 * (j + 1)) : ℝ) : ℂ)) +
            ((u ^ (2 * M + 2) : ℝ) : ℂ) * Q₀ u) * (Real.exp (-u ^ 2) : ℂ))
        = H 0 * ((Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
              (Real.exp (-u ^ 2) : ℂ)) * ((u ^ m : ℝ) : ℂ)) +
            ((Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * (Real.exp (-u ^ 2) : ℂ)) *
              ((u ^ m : ℝ) : ℂ) *
              ∑ j ∈ Finset.range M, c_coeff j * ((u ^ (2 * (j + 1)) : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) *
              (((u ^ m : ℝ) : ℂ) * ((u ^ (2 * M + 2) : ℝ) : ℂ)) *
              (Q₀ u * (Real.exp (-u ^ 2) : ℂ)) := by ring
      _ = _ := by
          rw [hexp_b, hpow_rem, Finset.mul_sum]; congr 1; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpj : ((u ^ m : ℝ) : ℂ) * ((u ^ (2 * (j + 1)) : ℝ) : ℂ) =
              ((u ^ (m + 2 * (j + 1)) : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, ← pow_add]
          linear_combination (norm := ring) (c_coeff j * Complex.exp (-b * (u : ℂ) ^ 2)) * hpj
  have hint₁ : IntegrableOn g₁ (Ioi 0) volume :=
    (integrableOn_Ioi_cexp_neg_mul_sq_mul_pow m hbre).const_mul (H 0)
  have hint₂ : IntegrableOn g₂ (Ioi 0) volume :=
    integrable_finset_sum' _ fun j _ ↦
      (integrableOn_Ioi_cexp_neg_mul_sq_mul_pow (m + 2 * (j + 1)) hbre).const_mul (c_coeff j)
  have hint₃ : IntegrableOn g₃ (Ioi 0) volume := by
    have hcont : Continuous g₃ := by dsimp only [g₃]; have := hQ₀_smooth.continuous; fun_prop
    refine ((integrableOn_pow_one_add_sq_pow_exp_neg_sq (m + 2 * (M + 1)) 0).const_mul BF).mono'
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with (u : ℝ) (hu : 0 < u)
    dsimp only [g₃]
    rw [norm_mul, norm_mul, norm_mul,
      show -Complex.I * (lam : ℂ) * (u : ℂ) ^ 2 = ((-lam * u ^ 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_of_nonneg (pow_nonneg hu.le _),
      Complex.norm_of_nonneg (Real.exp_pos _).le, pow_zero, mul_one]
    have hQ0u := hQ₀_bd 0 (Nat.zero_le _) u; rw [iteratedDeriv_zero] at hQ0u
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ0u (Real.exp_pos _).le)
      (pow_nonneg hu.le _)).trans_eq (by ring)
  rw [setIntegral_congr_fun measurableSet_Ioi hptwise,
    integral_add (f := fun u ↦ g₁ u + g₂ u) (g := g₃) (hint₁.add hint₂) hint₃,
    integral_add (f := g₁) (g := g₂) hint₁ hint₂]
  let target : ℂ := ((((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ *
      (Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) * H 0
  have hlead_bd : ‖(∫ u in Ioi (0 : ℝ), g₁ u) - target‖ ≤
      C_lead * B * lam ^ (-(((m : ℝ) + 3) / 2)) := by
    have hsurf_pos := toSphere_real_univ_pos m
    have hsurfC : (((volume : Measure 𝔼[m + 1]).toSphere.real univ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsurf_pos.ne'
    have hint_eq : (∫ u in Ioi (0 : ℝ), Complex.exp (-b * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ)) =
        ((((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ : ℝ) : ℂ) *
          ((Real.pi / b) ^ (1 / 2 : ℂ)) ^ (m + 1) := by
      rw [Complex.ofReal_inv, ← integral_Ioi_cexp_neg_mul_sq_mul_pow m hbre,
        inv_mul_cancel_left₀ hsurfC]
    dsimp only [g₁, target]
    rw [integral_const_mul, hint_eq, show H 0 *
          (((((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ : ℝ) : ℂ) *
            ((Real.pi / b) ^ (1 / 2 : ℂ)) ^ (m + 1)) -
        ((((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ *
            (Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) * H 0 =
        ((((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ : ℝ) : ℂ) * H 0 *
          (((Real.pi / b) ^ (1 / 2 : ℂ)) ^ (m + 1) -
            (((Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ))) by
      push_cast; ring,
      norm_mul, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hsurf_pos.le)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hH0_norm (inv_nonneg.mpr hsurf_pos.le))
      (norm_gaussian_half_power_sub_le m hlam) (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [C_lead]; ring)
  have hmom_bd : ‖∫ u in Ioi (0 : ℝ), g₂ u‖ ≤
      (C_F_fac * C_moments) * B * lam ^ (-(((m : ℝ) + 3) / 2)) := by
    dsimp only [g₂]
    rw [integral_finset_sum' _ fun j _ ↦
      (integrableOn_Ioi_cexp_neg_mul_sq_mul_pow (m + 2 * (j + 1)) hbre).const_mul (c_coeff j)]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun j ↦
          (Real.pi ^ ((((m + 2 * (j + 1) : ℕ) : ℝ) + 1) / 2) /
            (volume : Measure 𝔼[m + 2 * (j + 1) + 1]).toSphere.real univ) *
            (BF * lam ^ (-(((m : ℝ) + 3) / 2))))
        fun j hj ↦ ?_).trans_eq ?_)
    · have hj_lt : j < M := Finset.mem_range.mp hj
      rw [integral_const_mul, norm_mul]
      have hcj : ‖c_coeff j‖ ≤ BF := by
        dsimp only [c_coeff]; rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
        exact (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _))
          (hBF (2 * (j + 1)) (by dsimp only [K_ord]; omega) 0) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _)
      have hexp_le : lam ^ (-((((m + 2 * (j + 1) : ℕ) : ℝ) + 1) / 2)) ≤
          lam ^ (-(((m : ℝ) + 3) / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hlam (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      refine (mul_le_mul hcj (norm_Ioi_cexp_neg_one_add_I_sq_mul_pow_le (m + 2 * (j + 1)) hlam)
        (norm_nonneg _) hBF0).trans ?_
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le
        (div_nonneg (by positivity) (toSphere_real_univ_pos _).le)) hBF0).trans_eq (by ring)
    · rw [← Finset.sum_mul]; dsimp only [C_moments, BF]; ring
  have hrem_bd : ‖∫ u in Ioi (0 : ℝ), g₃ u‖ ≤
      (C_F_fac * K_ibp) * B * lam ^ (-(((m : ℝ) + 3) / 2)) := by
    have hibp := hK_ibp hQ₀_smooth hBF0 (fun r hr u ↦ by simpa using hQ₀_bd r hr u) hlam
    have hexp_le : lam ^ (-((M + 1 : ℕ) : ℝ)) ≤ lam ^ (-(((m : ℝ) + 3) / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hlam (by dsimp only [M]; push_cast; linarith)
    exact (hibp.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans_eq
      (by dsimp only [BF]; ring)
  rw [show ((∫ u in Ioi (0 : ℝ), g₁ u) + ∫ u in Ioi (0 : ℝ), g₂ u) +
        (∫ u in Ioi (0 : ℝ), g₃ u) - target =
      ((∫ u in Ioi (0 : ℝ), g₁ u) - target) + (∫ u in Ioi (0 : ℝ), g₂ u) +
        ∫ u in Ioi (0 : ℝ), g₃ u by ring]
  exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
    ((add_le_add (add_le_add hlead_bd hmom_bd) hrem_bd).trans_eq (by dsimp only [C_tot]; ring))

end Papers.arxiv_2410_20093
