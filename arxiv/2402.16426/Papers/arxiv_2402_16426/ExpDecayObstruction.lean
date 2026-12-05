module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nenad Teofanov, Filip Tomić, Stefan Tutić,
   "Band-limited wavelets beyond Gevrey regularity", arXiv:2402.16426,
   https://arxiv.org/abs/2402.16426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import PaperLib.Analysis.WaveletMRA.MallatWavelet

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponential-Decay Obstruction for Orthonormal Wavelets ([Daubechies 1992, Cor. 5.5.3])

This module formalizes the exponential-decay obstruction (`Eq:exp-decay`, `main.tex:162-168`,
citing [Daubechies 1992, Corollary 5.5.3]) from Teofanov, Tomić, and Tutić (*Band-limited
wavelets beyond Gevrey regularity*, `arXiv:2402.16426`) using only standard Lean axioms:

* `not_orthonormal_of_bounded_iteratedDeriv_of_exp_decay_complex` and
  `not_orthonormal_of_bounded_iteratedDeriv_of_exp_decay` prove directly without any band-limited
  assumption that no function $\psi \in C^\infty(\mathbb{R})$ with all derivatives bounded and
  exponential decay $|\psi(x)| \le C e^{-h|x|}$ ($h > 0$) can generate an orthonormal wavelet
  system: orthogonality to fine-scale atoms forces all moments $\int x^k \psi(x)\,\mathrm{d}x
  = 0$, strip holomorphicity forces $\widehat{\psi} \equiv 0$, and Plancherel forces $\psi = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16426

open MeasureTheory Real Set Filter Topology
open scoped ContDiff InnerProductSpace

section DaubechiesObstruction

/-- Any continuous function on `ℝ` satisfying an exponential decay bound `‖ψ x‖ ≤ C e^{-h|x|}`
(`h > 0`) belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_of_continuous_of_exp_decay {C h : ℝ} (hh : 0 < h) {ψ : ℝ → ℂ}
    (hψ_cont : Continuous ψ) (hdec : ∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-h * |x|)) :
    MemLp ψ 2 (volume : Measure ℝ) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg (ψ 0)).trans (hdec 0)
  have h2h : 0 < 2 * h := by positivity
  have hsq : Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) volume := by
    refine ((TauCeti.integrable_exp_neg_mul_abs h2h).const_mul (C ^ 2)).mono'
      (hψ_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖ψ x‖ ^ 2 ≤ (C * Real.exp (-h * |x|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hdec x) 2
      _ = C ^ 2 * Real.exp (-(2 * h * |x|)) := by
          rw [mul_pow, sq (Real.exp (-h * |x|)), ← Real.exp_add]; congr 2; ring
  exact (memLp_two_iff_integrable_sq_norm hψ_cont.aestronglyMeasurable).mpr hsq

private lemma integrable_pow_mul_of_exp_decay {C h : ℝ} (hh : 0 < h) {ψ : ℝ → ℂ}
    (hψ_cont : Continuous ψ) (hdec : ∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-h * |x|)) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ k * ψ x) volume := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg (ψ 0)).trans (hdec 0)
  have hh2 : 0 < h / 2 := half_pos hh
  let M : ℝ := C * (k.factorial : ℝ) * (h / 2)⁻¹ ^ k
  refine ((TauCeti.integrable_exp_neg_mul_abs hh2).const_mul M).mono'
    ((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ k).mul
      hψ_cont).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hfac : ((h / 2) * |x|) ^ k / (k.factorial : ℝ) ≤ Real.exp ((h / 2) * |x|) :=
    Real.pow_div_factorial_le_exp ((h / 2) * |x|) (by positivity) k
  have hpow : |x| ^ k ≤ (k.factorial : ℝ) * (h / 2)⁻¹ ^ k * Real.exp ((h / 2) * |x|) := by
    have hk : ((h / 2) * |x|) ^ k ≤ (k.factorial : ℝ) * Real.exp ((h / 2) * |x|) :=
      ((div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp hfac).trans_eq (mul_comm _ _)
    rw [mul_pow] at hk
    calc |x| ^ k = (h / 2)⁻¹ ^ k * ((h / 2) ^ k * |x| ^ k) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh2.ne', one_pow, one_mul]
      _ ≤ (h / 2)⁻¹ ^ k * ((k.factorial : ℝ) * Real.exp ((h / 2) * |x|)) := by gcongr
      _ = (k.factorial : ℝ) * (h / 2)⁻¹ ^ k * Real.exp ((h / 2) * |x|) := by ring
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |x| ^ k * ‖ψ x‖
      ≤ ((k.factorial : ℝ) * (h / 2)⁻¹ ^ k * Real.exp ((h / 2) * |x|)) *
          (C * Real.exp (-h * |x|)) :=
        mul_le_mul hpow (hdec x) (norm_nonneg _) (by positivity)
    _ = M * (Real.exp ((h / 2) * |x|) * Real.exp (-h * |x|)) := by dsimp only [M]; ring
    _ = M * Real.exp (-(h / 2 * |x|)) := by rw [← Real.exp_add]; congr 2; ring

private lemma eq_zero_of_iteratedDeriv_eq_zero_of_tendsto {f : ℝ → ℂ} (k : ℕ)
    (hf_cd : ContDiff ℝ ∞ f) (hder : ∀ x : ℝ, iteratedDeriv k f x = 0)
    (htend : Tendsto f atTop (𝓝 0)) (x : ℝ) : f x = 0 := by
  induction k generalizing f x with
  | zero => exact hder x
  | succ k ih =>
    have hconst : ∀ y z : ℝ, iteratedDeriv k f y = iteratedDeriv k f z :=
      is_const_of_deriv_eq_zero
        (hf_cd.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)))
        fun y ↦ by rw [← iteratedDeriv_succ]; exact hder y
    let g : ℝ → ℂ := fun y ↦ f (y + 1) - f y
    have hg_cd : ContDiff ℝ ∞ g :=
      (hf_cd.comp (contDiff_id.add contDiff_const)).sub hf_cd
    have hg_der : ∀ y : ℝ, iteratedDeriv k g y = 0 := fun y ↦ by
      have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ f (t + 1)) :=
        hf_cd.comp (contDiff_id.add contDiff_const)
      change iteratedDeriv k (fun t : ℝ ↦ f (t + 1) - f t) y = 0
      rw [iteratedDeriv_fun_sub (h1.contDiffAt.of_le (by simp)) (hf_cd.contDiffAt.of_le (by simp)),
        congrFun (iteratedDeriv_comp_add_const k f 1) y, hconst (y + 1) y, sub_self]
    have hg_tend : Tendsto g atTop (𝓝 0) := by
      simpa only [g, Function.comp_apply, id_eq, sub_zero] using
        (htend.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub htend
    have hper : ∀ y : ℝ, f (y + 1) = f y := fun y ↦ sub_eq_zero.mp (ih hg_cd hg_der hg_tend y)
    have hshift : ∀ n : ℕ, f (x + n) = f x := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hper (x + n), ihn]
    have hlim : Tendsto (fun n : ℕ ↦ f (x + n)) atTop (𝓝 0) :=
      htend.comp (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
    have hconst_lim : Tendsto (fun _ : ℕ ↦ f x) atTop (𝓝 0) :=
      hlim.congr (fun n ↦ hshift n)
    exact tendsto_nhds_unique tendsto_const_nhds hconst_lim

private lemma taylor_remainder_bound_symm {ψ : ℝ → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ)
    {k : ℕ} {M : ℝ} (hM : ∀ y : ℝ, ‖iteratedDeriv (k + 1) ψ y‖ ≤ M) (t₀ s : ℝ) :
    ‖ψ (t₀ + s) - ∑ j ∈ Finset.range (k + 1),
        (((j.factorial : ℝ)⁻¹ * s ^ j) : ℝ) • iteratedDeriv j ψ t₀‖ ≤
      M * |s| ^ (k + 1) / (k.factorial : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let g : ℝ → ℂ := fun u ↦ ψ (t₀ + u)
  have hg_cd : ContDiff ℝ ∞ g := hψ_cd.comp (contDiff_const.add contDiff_id)
  have hder : ∀ j : ℕ, ∀ u : ℝ, iteratedDeriv j g u = iteratedDeriv j ψ (t₀ + u) := fun j u ↦
    congrFun (iteratedDeriv_comp_const_add j ψ t₀) u
  have hrem := taylor_integral_remainder (f := g) (x := s) (x₀ := 0) (n := k)
    (hg_cd.contDiffOn.of_le (by simp))
  have htay_eq : taylorWithinEval g k (uIcc 0 s) 0 s =
      ∑ j ∈ Finset.range (k + 1),
        (((j.factorial : ℝ)⁻¹ * s ^ j) : ℝ) • iteratedDeriv j ψ t₀ := by
    rw [taylor_within_apply]
    rcases eq_or_ne 0 s with rfl | hne
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases j with
      | zero => simp [g, iteratedDerivWithin_zero, iteratedDeriv_zero]
      | succ j => simp
    · have hu : UniqueDiffOn ℝ (uIcc 0 s) := uniqueDiffOn_uIcc hne
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv hu
        (hg_cd.contDiffAt.of_le (by simp)) left_mem_uIcc, hder j 0, add_zero]
  have hsub : ψ (t₀ + s) - ∑ j ∈ Finset.range (k + 1),
      (((j.factorial : ℝ)⁻¹ * s ^ j) : ℝ) • iteratedDeriv j ψ t₀ =
      ∫ t in (0 : ℝ)..s, ((s - t) ^ k / (k.factorial : ℝ)) •
        iteratedDerivWithin (k + 1) g (uIcc 0 s) t := by
    simpa only [g, htay_eq] using hrem
  rw [hsub]
  have hbound : ∀ t ∈ uIoc 0 s,
      ‖((s - t) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin (k + 1) g (uIcc 0 s) t‖ ≤
        (M * |s| ^ k / (k.factorial : ℝ)) := fun t ht ↦ by
    have hne : 0 ≠ s := by
      intro h0; subst h0; simp at ht
    have hu : UniqueDiffOn ℝ (uIcc 0 s) := uniqueDiffOn_uIcc hne
    have hmem : t ∈ uIcc 0 s := uIoc_subset_uIcc ht
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
      iteratedDerivWithin_eq_iteratedDeriv hu (hg_cd.contDiffAt.of_le (by simp)) hmem, hder]
    have hst : |s - t| ≤ |s| := by
      rcases le_total 0 s with hs | hs
      · rw [uIoc_of_le hs] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg hs]
        linarith [ht.1]
      · rw [uIoc_of_ge hs] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le), abs_of_nonpos hs]
        linarith [ht.2]
    calc |s - t| ^ k / (k.factorial : ℝ) * ‖iteratedDeriv (k + 1) ψ (t₀ + t)‖
        ≤ |s| ^ k / (k.factorial : ℝ) * M :=
          mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hst k)
            (by positivity)) (hM _) (norm_nonneg _) (by positivity)
      _ = M * |s| ^ k / (k.factorial : ℝ) := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq ?_
  rw [sub_zero, pow_succ]
  ring

private lemma dyadic_orthog_change_of_vars {ψ : ℝ → ℂ}
    {ψ_lp : Lp ℂ 2 (volume : Measure ℝ)} (hcoe : (ψ_lp : ℝ → ℂ) =ᵐ[volume] ψ)
    (h_ortho : Orthonormal ℂ (fun kn : ℤ × ℤ ↦ dyadicAtomLp ψ_lp kn.1 kn.2))
    {m : ℕ} (hm : 1 ≤ m) (n : ℤ) :
    ∫ u : ℝ, star (ψ u) * ψ (((n : ℝ) / (2 : ℝ) ^ m) + ((2 : ℝ) ^ m)⁻¹ * u) = 0 := by
  have hne : ((m : ℤ), n) ≠ ((0 : ℤ), (0 : ℤ)) := by
    intro heq
    have hm0 : (m : ℤ) = 0 := (Prod.ext_iff.mp heq).1
    omega
  have hinner0 : ⟪dyadicAtomLp ψ_lp (m : ℤ) n, ψ_lp⟫_ℂ = 0 := by
    have h00 : dyadicAtomLp ψ_lp 0 0 = ψ_lp := by
      rw [dyadicAtomLp_zero, Int.cast_zero, Gabor.translateLp_zero]
    simpa only [h00] using h_ortho.2 hne
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos zero_lt_two m
  have ha_half : (0 : ℝ) < (2 : ℝ) ^ (((m : ℤ) : ℝ) / 2) := by positivity
  have hL2 : ⟪dyadicAtomLp ψ_lp (m : ℤ) n, ψ_lp⟫_ℂ =
      (((2 : ℝ) ^ (((m : ℤ) : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : ℝ, star (ψ ((2 : ℝ) ^ m * x - (n : ℝ))) * ψ x := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    have hcomp : ∀ᵐ x ∂volume, ψ_lp ((2 : ℝ) ^ (m : ℤ) * x - (n : ℝ)) =
        ψ ((2 : ℝ) ^ (m : ℤ) * x - (n : ℝ)) := by
      have hae := ((measurePreserving_sub_right (volume : Measure ℝ)
        (n : ℝ)).quasiMeasurePreserving.ae_eq_comp hcoe)
      have hae2 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (zpow_ne_zero (m : ℤ) two_ne_zero)).ae_eq_comp hae
      filter_upwards [hae2] with x hx
      simpa only [Function.comp_apply, smul_eq_mul] using hx
    filter_upwards [coeFn_dyadicAtomLp ψ_lp (m : ℤ) n, hcoe, hcomp] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, RCLike.inner_apply]
    simp only [starRingEnd_apply]
    rw [Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [show ((2 : ℝ) ^ (m : ℤ) : ℝ) = (2 : ℝ) ^ m from zpow_natCast (2 : ℝ) m]
    ring
  rw [hL2] at hinner0
  have hsub : ∫ x : ℝ, star (ψ ((2 : ℝ) ^ m * x - (n : ℝ))) * ψ x = 0 :=
    (mul_eq_zero.mp hinner0).resolve_left (Complex.ofReal_ne_zero.mpr ha_half.ne')
  let t : ℝ := (n : ℝ) / (2 : ℝ) ^ m
  let H : ℝ → ℂ := fun x ↦ star (ψ ((2 : ℝ) ^ m * x - (n : ℝ))) * ψ x
  have hadd : ∫ x : ℝ, H x = ∫ y : ℝ, H (t + y) := by
    simpa only [add_comm _ t] using (integral_add_right_eq_self H t).symm
  have hmul : ∫ u : ℝ, H (t + ((2 : ℝ) ^ m)⁻¹ * u) = (2 : ℝ) ^ m • ∫ y : ℝ, H (t + y) := by
    have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦ H (t + y)) ((2 : ℝ) ^ m)⁻¹
    rw [inv_inv, abs_of_pos h2m_pos] at hcomp
    exact hcomp
  have heq_int : (∫ u : ℝ, star (ψ u) * ψ (t + ((2 : ℝ) ^ m)⁻¹ * u)) =
      ∫ u : ℝ, H (t + ((2 : ℝ) ^ m)⁻¹ * u) := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [H, t]
    have harg : (2 : ℝ) ^ m * ((n : ℝ) / (2 : ℝ) ^ m + ((2 : ℝ) ^ m)⁻¹ * u) - (n : ℝ) = u := by
      field_simp [h2m_pos.ne']; ring
    rw [harg]
  rw [heq_int, hmul, ← hadd, show ∫ x : ℝ, H x = 0 from hsub, smul_zero]

private lemma integrable_sum_range {E : Type*} [NormedAddCommGroup E] (f : ℕ → ℝ → E)
    (n : ℕ) (hf : ∀ i ∈ Finset.range n, Integrable (f i) volume) :
    Integrable (fun y : ℝ ↦ ∑ i ∈ Finset.range n, f i y) volume := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    refine (ih fun i hi ↦ hf i (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))).add
      (hf n (Finset.mem_range.mpr (Nat.lt_succ_self n)))

private lemma integral_sum_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ℝ → E) (n : ℕ) (hf : ∀ i ∈ Finset.range n, Integrable (f i) volume) :
    (∫ y : ℝ, ∑ i ∈ Finset.range n, f i y) = ∑ i ∈ Finset.range n, ∫ y : ℝ, f i y := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    have hf' : ∀ i ∈ Finset.range n, Integrable (f i) volume := fun i hi ↦
      hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    rw [integral_add (integrable_sum_range f n hf')
      (hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))), ih hf']

private lemma moments_zero_of_orthonormal_of_exp_decay {C h : ℝ} (hh : 0 < h)
    {ψ : ℝ → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_bd : ∀ k : ℕ, ∃ M : ℝ, ∀ x : ℝ, ‖iteratedDeriv k ψ x‖ ≤ M)
    (hdec : ∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-h * |x|))
    {ψ_lp : Lp ℂ 2 (volume : Measure ℝ)} (hcoe : (ψ_lp : ℝ → ℂ) =ᵐ[volume] ψ)
    (h_ortho : Orthonormal ℂ (fun kn : ℤ × ℤ ↦ dyadicAtomLp ψ_lp kn.1 kn.2)) (k : ℕ) :
    ∫ y : ℝ, (y : ℂ) ^ k * ψ y = 0 := by
  have hstar_zero : ∀ j : ℕ, ∫ y : ℝ, (y : ℂ) ^ j * star (ψ y) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hψ_ne0 : ∃ x₀ : ℝ, ψ x₀ ≠ 0 := by
        by_contra! hzero
        have hfun0 : ψ = 0 := funext hzero
        have hlp0 : ψ_lp = 0 := Lp.ext <|
          hcoe.trans (by rw [hfun0]; exact (Lp.coeFn_zero _ _ _).symm)
        have h00 : dyadicAtomLp ψ_lp 0 0 = ψ_lp := by
          rw [dyadicAtomLp_zero, Int.cast_zero, Gabor.translateLp_zero]
        have hnorm1 := h_ortho.1 (0, 0)
        dsimp only at hnorm1
        rw [h00, hlp0, norm_zero] at hnorm1
        exact zero_ne_one hnorm1
      have htend0 : Tendsto ψ atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hC_tend : Tendsto (fun x : ℝ ↦ C * Real.exp (-h * |x|)) atTop (𝓝 0) := by
          have hlim : Tendsto (fun x : ℝ ↦ -h * x) atTop atBot :=
            tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hh)
          have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-h * |x|)) atTop (𝓝 0) := by
            refine (Real.tendsto_exp_atBot.comp hlim).congr' ?_
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
            simp [abs_of_nonneg hx]
          simpa using tendsto_const_nhds.mul hexp
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hdec hC_tend
      have hxk_ex : ∃ xk : ℝ, iteratedDeriv j ψ xk ≠ 0 := by
        by_contra! hder0
        obtain ⟨x₀, hx₀⟩ := hψ_ne0
        exact hx₀ (eq_zero_of_iteratedDeriv_eq_zero_of_tendsto j hψ_cd hder0 htend0 x₀)
      obtain ⟨xk, hxk⟩ := hxk_ex
      obtain ⟨M, hM⟩ := hψ_bd (j + 1)
      let nSeq : ℕ → ℤ := fun m ↦ ⌊(2 : ℝ) ^ m * xk⌋
      let tSeq : ℕ → ℝ := fun m ↦ (nSeq m : ℝ) / (2 : ℝ) ^ m
      let δ : ℕ → ℝ := fun m ↦ ((2 : ℝ) ^ m)⁻¹
      have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ inv_pos.mpr (pow_pos zero_lt_two m)
      have ht_dist : ∀ m : ℕ, |tSeq m - xk| ≤ δ m := fun m ↦ by
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos zero_lt_two m
        have hfl : (nSeq m : ℝ) ≤ (2 : ℝ) ^ m * xk := Int.floor_le _
        have hlt : (2 : ℝ) ^ m * xk < (nSeq m : ℝ) + 1 := Int.lt_floor_add_one _
        have hdiff : tSeq m - xk = ((nSeq m : ℝ) - (2 : ℝ) ^ m * xk) / (2 : ℝ) ^ m := by
          dsimp only [tSeq]; field_simp [h2m.ne']
        have hnum : |(nSeq m : ℝ) - (2 : ℝ) ^ m * xk| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hdiff, abs_div, abs_of_pos h2m]
        exact (div_le_div_of_nonneg_right hnum h2m.le).trans_eq (one_div ((2 : ℝ) ^ m))
      have hδ_tend : Tendsto δ atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have ht_tend : Tendsto tSeq atTop (𝓝 xk) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _) ht_dist hδ_tend
      have hder_tend : Tendsto (fun m ↦ iteratedDeriv j ψ (tSeq m)) atTop
          (𝓝 (iteratedDeriv j ψ xk)) :=
        (hψ_cd.continuous_iteratedDeriv j (by simp)).continuousAt.tendsto.comp ht_tend
      let I_j : ℂ := ∫ y : ℝ, (y : ℂ) ^ j * star (ψ y)
      let I_next : ℝ := ∫ y : ℝ, |y| ^ (j + 1) * ‖ψ y‖
      have hInt_next : Integrable (fun y : ℝ ↦ |y| ^ (j + 1) * ‖ψ y‖) volume := by
        simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using
          (integrable_pow_mul_of_exp_decay hh hψ_cd.continuous hdec (j + 1)).norm
      have hRem_eq : ∀ (m : ℕ), 1 ≤ m →
          ((((j.factorial : ℝ)⁻¹ * (δ m) ^ j : ℝ) : ℂ) * iteratedDeriv j ψ (tSeq m)) * I_j =
            -∫ y : ℝ, star (ψ y) * (ψ (tSeq m + δ m * y) -
              ∑ i ∈ Finset.range (j + 1),
                (((i.factorial : ℝ)⁻¹ * (δ m * y) ^ i : ℝ) : ℂ) •
                  iteratedDeriv i ψ (tSeq m)) := fun m hm ↦ by
        have horth := dyadic_orthog_change_of_vars hcoe h_ortho hm (nSeq m)
        have hpoly_int : ∀ i ∈ Finset.range (j + 1),
            Integrable (fun y : ℝ ↦ star (ψ y) *
              ((((i.factorial : ℝ)⁻¹ * (δ m * y) ^ i : ℝ) : ℂ) •
                iteratedDeriv i ψ (tSeq m))) volume := fun i _ ↦ by
          have hi_int : Integrable (fun x : ℝ ↦ star ((x : ℂ) ^ i * ψ x)) volume :=
            Complex.conjCLE.toContinuousLinearMap.integrable_comp
              (integrable_pow_mul_of_exp_decay hh hψ_cd.continuous hdec i)
          have hrew : (fun y : ℝ ↦ star (ψ y) *
              ((((i.factorial : ℝ)⁻¹ * (δ m * y) ^ i : ℝ) : ℂ) •
                iteratedDeriv i ψ (tSeq m))) =
              fun y : ℝ ↦ (((i.factorial : ℝ)⁻¹ * (δ m) ^ i : ℝ) : ℂ) *
                iteratedDeriv i ψ (tSeq m) * star ((y : ℂ) ^ i * ψ y) := by
            ext y
            rw [smul_eq_mul, Complex.star_def, map_mul, map_pow, Complex.conj_ofReal]
            push_cast
            ring
          rw [hrew]
          exact hi_int.const_mul _
        have hsum_int : Integrable (fun y : ℝ ↦ star (ψ y) *
            ∑ i ∈ Finset.range (j + 1),
              (((i.factorial : ℝ)⁻¹ * (δ m * y) ^ i : ℝ) : ℂ) •
                iteratedDeriv i ψ (tSeq m)) volume := by
          simp_rw [Finset.mul_sum]
          exact integrable_sum_range _ (j + 1) hpoly_int
        have hfull_int : Integrable (fun y : ℝ ↦ star (ψ y) * ψ (tSeq m + δ m * y)) volume := by
          have hsq0 : Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) volume :=
            (memLp_two_iff_integrable_sq_norm hψ_cd.continuous.aestronglyMeasurable).mp
              (memLp_two_of_continuous_of_exp_decay hh hψ_cd.continuous hdec)
          have hsq_tr : Integrable (fun y : ℝ ↦ ‖ψ (tSeq m + δ m * y)‖ ^ 2) volume := by
            have h1 := (hsq0.comp_add_right (tSeq m)).comp_mul_left' (hδ_pos m).ne'
            simpa only [add_comm (tSeq m)] using h1
          have hmem : MemLp (fun y : ℝ ↦ ψ (tSeq m + δ m * y)) 2 volume :=
            (memLp_two_iff_integrable_sq_norm
              (hψ_cd.continuous.comp (continuous_const.add
                (continuous_const.mul continuous_id))).aestronglyMeasurable).mpr hsq_tr
          have hmem_star : MemLp (fun y : ℝ ↦ star (ψ y)) 2 volume :=
            (memLp_two_of_continuous_of_exp_decay hh hψ_cd.continuous hdec).star
          exact (hmem.integrable_mul hmem_star).congr
            (.of_forall fun y ↦ by dsimp [Pi.mul_apply]; ring)
        have hsplit := integral_sub hfull_int hsum_int
        have hsum_eval : (∫ y : ℝ, star (ψ y) *
            ∑ i ∈ Finset.range (j + 1),
              (((i.factorial : ℝ)⁻¹ * (δ m * y) ^ i : ℝ) : ℂ) •
                iteratedDeriv i ψ (tSeq m)) =
            ((((j.factorial : ℝ)⁻¹ * (δ m) ^ j : ℝ) : ℂ) *
              iteratedDeriv j ψ (tSeq m)) * I_j := by
          simp_rw [Finset.mul_sum]
          rw [integral_sum_range _ (j + 1) hpoly_int, Finset.sum_range_succ]
          have hprev : ∑ i ∈ Finset.range j, ∫ y : ℝ, star (ψ y) *
              ((((i.factorial : ℝ)⁻¹ * (δ m * y) ^ i : ℝ) : ℂ) •
                iteratedDeriv i ψ (tSeq m)) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hij : i < j := Finset.mem_range.mp hi
            have hrew : (fun y : ℝ ↦ star (ψ y) *
                ((((i.factorial : ℝ)⁻¹ * (δ m * y) ^ i : ℝ) : ℂ) •
                  iteratedDeriv i ψ (tSeq m))) =
                fun y : ℝ ↦ ((((i.factorial : ℝ)⁻¹ * (δ m) ^ i : ℝ) : ℂ) *
                  iteratedDeriv i ψ (tSeq m)) * ((y : ℂ) ^ i * star (ψ y)) := by
              ext y; rw [smul_eq_mul]; push_cast; ring
            rw [hrew, integral_const_mul, ih i hij, mul_zero]
          rw [hprev, zero_add]
          have hrewj : (fun y : ℝ ↦ star (ψ y) *
              ((((j.factorial : ℝ)⁻¹ * (δ m * y) ^ j : ℝ) : ℂ) •
                iteratedDeriv j ψ (tSeq m))) =
              fun y : ℝ ↦ ((((j.factorial : ℝ)⁻¹ * (δ m) ^ j : ℝ) : ℂ) *
                iteratedDeriv j ψ (tSeq m)) * ((y : ℂ) ^ j * star (ψ y)) := by
            ext y; rw [smul_eq_mul]; push_cast; ring
          rw [hrewj, integral_const_mul]
        have hzero0 : ∫ y : ℝ, star (ψ y) * ψ (tSeq m + δ m * y) = 0 := horth
        have hsub_eq : (∫ y : ℝ, star (ψ y) * (ψ (tSeq m + δ m * y) -
            ∑ i ∈ Finset.range (j + 1),
              (((i.factorial : ℝ)⁻¹ * (δ m * y) ^ i : ℝ) : ℂ) •
                iteratedDeriv i ψ (tSeq m))) =
            (∫ y : ℝ, star (ψ y) * ψ (tSeq m + δ m * y)) -
              ∫ y : ℝ, star (ψ y) * ∑ i ∈ Finset.range (j + 1),
                (((i.factorial : ℝ)⁻¹ * (δ m * y) ^ i : ℝ) : ℂ) •
                  iteratedDeriv i ψ (tSeq m) := by
          rw [← hsplit]; refine integral_congr_ae (.of_forall fun y ↦ ?_); ring
        rw [hsub_eq, hzero0, zero_sub, hsum_eval, neg_neg]
      have hnorm_bound : ∀ m : ℕ, 1 ≤ m →
          ‖iteratedDeriv j ψ (tSeq m) * I_j‖ ≤ M * I_next * δ m := fun m hm ↦ by
        have hfac_pos : (0 : ℝ) < (j.factorial : ℝ)⁻¹ * (δ m) ^ j := by
          positivity
        have hmul_bd : ‖((((j.factorial : ℝ)⁻¹ * (δ m) ^ j : ℝ) : ℂ) *
            iteratedDeriv j ψ (tSeq m)) * I_j‖ ≤
            (M * (δ m) ^ (j + 1) / (j.factorial : ℝ)) * I_next := by
          rw [hRem_eq m hm, norm_neg]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hle_pt : ∀ y : ℝ, ‖star (ψ y) * (ψ (tSeq m + δ m * y) -
              ∑ i ∈ Finset.range (j + 1),
                (((i.factorial : ℝ)⁻¹ * (δ m * y) ^ i : ℝ) : ℂ) •
                  iteratedDeriv i ψ (tSeq m))‖ ≤
              (M * (δ m) ^ (j + 1) / (j.factorial : ℝ)) * (|y| ^ (j + 1) * ‖ψ y‖) := fun y ↦ by
            have htay := taylor_remainder_bound_symm hψ_cd hM (tSeq m) (δ m * y)
            rw [abs_mul, abs_of_pos (hδ_pos m), mul_pow] at htay
            rw [norm_mul, norm_star]
            calc ‖ψ y‖ * ‖ψ (tSeq m + δ m * y) - _‖
                ≤ ‖ψ y‖ * (M * ((δ m) ^ (j + 1) * |y| ^ (j + 1)) / (j.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left htay (norm_nonneg _)
              _ = (M * (δ m) ^ (j + 1) / (j.factorial : ℝ)) * (|y| ^ (j + 1) * ‖ψ y‖) := by ring
          exact (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hInt_next.const_mul _) (.of_forall hle_pt)).trans_eq
            (integral_const_mul _ _)
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hfac_pos] at hmul_bd
        have hmul_bd' : ((j.factorial : ℝ)⁻¹ * (δ m) ^ j) * ‖iteratedDeriv j ψ (tSeq m) * I_j‖ ≤
            ((j.factorial : ℝ)⁻¹ * (δ m) ^ j) * (M * I_next * δ m) :=
          hmul_bd.trans_eq (by rw [pow_succ]; ring)
        exact le_of_mul_le_mul_left hmul_bd' hfac_pos
      have hlim_prod : Tendsto (fun m ↦ ‖iteratedDeriv j ψ (tSeq m) * I_j‖) atTop
          (𝓝 ‖iteratedDeriv j ψ xk * I_j‖) :=
        (hder_tend.mul_const I_j).norm
      have hrhs_tend : Tendsto (fun m ↦ M * I_next * δ m) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hδ_tend
      have hnorm0 : ‖iteratedDeriv j ψ xk * I_j‖ ≤ 0 :=
        le_of_tendsto_of_tendsto hlim_prod hrhs_tend
          (eventually_atTop.mpr ⟨1, fun m hm ↦ hnorm_bound m hm⟩)
      have hprod0 : iteratedDeriv j ψ xk * I_j = 0 :=
        norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
      exact (mul_eq_zero.mp hprod0).resolve_left hxk
  have hconj := congrArg (starRingEnd ℂ) (hstar_zero k)
  rw [map_zero, ← integral_conj] at hconj
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans hconj
  simp only [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]

private lemma strip_fourier_iteratedDeriv_at_zero {C h : ℝ} (hh : 0 < h)
    {ψ : ℝ → ℂ} (hψ_cont : Continuous ψ)
    (hdec : ∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-h * |x|)) :
    let g : ℂ → ℂ := fun z ↦ angularInvFourier ψ z
    AnalyticOnNhd ℂ g {z : ℂ | |z.im| < h} ∧
      ∀ k : ℕ, iteratedDeriv k g 0 = Complex.I ^ k * ∫ x : ℝ, (x : ℂ) ^ k * ψ x := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg (ψ 0)).trans (hdec 0)
  let S : Set ℂ := {z : ℂ | |z.im| < h}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  let g_k : ℕ → ℂ → ℂ := fun k z ↦
    Complex.I ^ k * ∫ x : ℝ, (x : ℂ) ^ k * ψ x * Complex.exp (Complex.I * (x : ℂ) * z)
  have hdiff : ∀ k : ℕ, ∀ z₀ ∈ S,
      HasDerivAt (g_k k) (g_k (k + 1) z₀) z₀ := fun k z₀ hz₀ ↦ by
    have hz₀' : |z₀.im| < h := hz₀
    let r : ℝ := (h - |z₀.im|) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hz₀')
    let c' : ℝ := (|z₀.im| + h) / 2
    let η : ℝ := h - c'
    have hη_pos : 0 < η := by dsimp only [η, c']; linarith
    let f_k : ℝ → ℂ := fun x ↦ (x : ℂ) ^ k * ψ x
    have hf_dec : ∃ M_k : ℝ, ∀ x : ℝ, ‖f_k x‖ ≤ M_k * Real.exp (-(c' + η / 2) * |x|) := by
      have hrate : 0 < η / 2 := half_pos hη_pos
      let M_k : ℝ := C * (k.factorial : ℝ) * (η / 2)⁻¹ ^ k
      refine ⟨M_k, fun x ↦ ?_⟩
      have hfac := Real.pow_div_factorial_le_exp ((η / 2) * |x|) (by positivity) k
      have hpow : |x| ^ k ≤ (k.factorial : ℝ) * (η / 2)⁻¹ ^ k * Real.exp ((η / 2) * |x|) := by
        have hk : ((η / 2) * |x|) ^ k ≤ (k.factorial : ℝ) * Real.exp ((η / 2) * |x|) :=
          ((div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp hfac).trans_eq
            (mul_comm _ _)
        rw [mul_pow] at hk
        calc |x| ^ k = (η / 2)⁻¹ ^ k * ((η / 2) ^ k * |x| ^ k) := by
              rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hrate.ne', one_pow, one_mul]
          _ ≤ (η / 2)⁻¹ ^ k * ((k.factorial : ℝ) * Real.exp ((η / 2) * |x|)) := by gcongr
          _ = (k.factorial : ℝ) * (η / 2)⁻¹ ^ k * Real.exp ((η / 2) * |x|) := by ring
      dsimp only [f_k, M_k]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc |x| ^ k * ‖ψ x‖
          ≤ ((k.factorial : ℝ) * (η / 2)⁻¹ ^ k * Real.exp ((η / 2) * |x|)) *
              (C * Real.exp (-h * |x|)) :=
            mul_le_mul hpow (hdec x) (norm_nonneg _) (by positivity)
        _ = C * (k.factorial : ℝ) * (η / 2)⁻¹ ^ k *
              (Real.exp ((η / 2) * |x|) * Real.exp (-h * |x|)) := by ring
        _ = C * (k.factorial : ℝ) * (η / 2)⁻¹ ^ k * Real.exp (-(c' + η / 2) * |x|) := by
            rw [← Real.exp_add]; congr 2; dsimp only [η]; ring
    obtain ⟨M_k, hM_k⟩ := hf_dec
    have hM_k0 : 0 ≤ M_k := by simpa using (norm_nonneg (f_k 0)).trans (hM_k 0)
    let F : ℂ → ℝ → ℂ := fun z x ↦ f_k x * Complex.exp (Complex.I * (x : ℂ) * z)
    let F' : ℂ → ℝ → ℂ := fun z x ↦
      f_k x * (Complex.exp (Complex.I * (x : ℂ) * z) * (Complex.I * (x : ℂ)))
    have hf_cont : Continuous f_k :=
      (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ k).mul hψ_cont
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume :=
      Eventually.of_forall fun z ↦
        (hf_cont.mul (by fun_prop : Continuous _)).aestronglyMeasurable
    have hF_int : Integrable (F z₀) volume := by
      refine ((TauCeti.integrable_exp_neg_mul_abs (half_pos hη_pos)).const_mul M_k).mono'
        (hf_cont.mul (by fun_prop : Continuous _)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      have hexp0 : ‖Complex.exp (Complex.I * (x : ℂ) * z₀)‖ ≤ Real.exp (c' * |x|) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre : (Complex.I * (x : ℂ) * z₀).re = -(x * z₀.im) := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre]
        calc -(x * z₀.im) ≤ |-(x * z₀.im)| := le_abs_self _
          _ = |x| * |z₀.im| := by rw [abs_neg, abs_mul]
          _ ≤ |x| * c' := mul_le_mul_of_nonneg_left (by dsimp only [c']; linarith) (abs_nonneg _)
          _ = c' * |x| := mul_comm _ _
      rw [norm_mul]
      calc ‖f_k x‖ * ‖Complex.exp (Complex.I * (x : ℂ) * z₀)‖
          ≤ (M_k * Real.exp (-(c' + η / 2) * |x|)) * Real.exp (c' * |x|) :=
            mul_le_mul (hM_k x) hexp0 (norm_nonneg _) (by positivity)
        _ = M_k * (Real.exp (-(c' + η / 2) * |x|) * Real.exp (c' * |x|)) := by ring
        _ = M_k * Real.exp (-(η / 2 * |x|)) := by rw [← Real.exp_add]; congr 2; ring
    have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
      (hf_cont.mul (by fun_prop : Continuous _)).aestronglyMeasurable
    let B : ℝ := M_k * (η / 4)⁻¹
    have hB_int : Integrable (fun x : ℝ ↦ B * Real.exp (-(η / 4 * |x|))) volume :=
      (TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < η / 4)).const_mul B
    have h_bound : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ r,
        ‖F' z x‖ ≤ B * Real.exp (-(η / 4 * |x|)) := .of_forall fun x z hz ↦ by
      have hz_im : |z.im| ≤ c' := by
        have hd : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have hsub : |z.im| - |z₀.im| ≤ |(z - z₀).im| := by
          rw [Complex.sub_im]; exact abs_sub_abs_le_abs_sub z.im z₀.im
        have him : |(z - z₀).im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
        dsimp only [c', r] at *; linarith
      have hexp : ‖Complex.exp (Complex.I * (x : ℂ) * z)‖ ≤ Real.exp (c' * |x|) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre : (Complex.I * (x : ℂ) * z).re = -(x * z.im) := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre]
        calc -(x * z.im) ≤ |-(x * z.im)| := le_abs_self _
          _ = |x| * |z.im| := by rw [abs_neg, abs_mul]
          _ ≤ |x| * c' := mul_le_mul_of_nonneg_left hz_im (abs_nonneg _)
          _ = c' * |x| := mul_comm _ _
      have hlin_bd : |x| * Real.exp (-(η / 4 * |x|)) ≤ (η / 4)⁻¹ := by
        have h1 : η / 4 * |x| + 1 ≤ Real.exp (η / 4 * |x|) := Real.add_one_le_exp (η / 4 * |x|)
        have h2 : η / 4 * |x| ≤ Real.exp (η / 4 * |x|) := by linarith
        have h3 : (η / 4 * |x|) * Real.exp (-(η / 4 * |x|)) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact h2
        calc |x| * Real.exp (-(η / 4 * |x|))
            = (η / 4)⁻¹ * ((η / 4 * |x|) * Real.exp (-(η / 4 * |x|))) := by
              field_simp [hη_pos.ne']
          _ ≤ (η / 4)⁻¹ * 1 := by gcongr
          _ = (η / 4)⁻¹ := mul_one _
      have hx_norm : ‖Complex.I * (x : ℂ)‖ = |x| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp_split : Real.exp (-(c' + η / 2) * |x|) * Real.exp (c' * |x|) =
          Real.exp (-(η / 4 * |x|)) * Real.exp (-(η / 4 * |x|)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hF'n : ‖F' z x‖ = ‖f_k x‖ * (‖Complex.exp (Complex.I * (x : ℂ) * z)‖ * |x|) := by
        rw [show F' z x = f_k x * (Complex.exp (Complex.I * (x : ℂ) * z) * (Complex.I * (x : ℂ)))
          from rfl, norm_mul (f_k x), norm_mul _ (Complex.I * (x : ℂ)), hx_norm]
      dsimp only [B]
      rw [hF'n]
      calc ‖f_k x‖ * (‖Complex.exp (Complex.I * (x : ℂ) * z)‖ * |x|)
          ≤ (M_k * Real.exp (-(c' + η / 2) * |x|)) * (Real.exp (c' * |x|) * |x|) :=
            mul_le_mul (hM_k x) (mul_le_mul_of_nonneg_right hexp (abs_nonneg x))
              (by positivity) (by positivity)
        _ = M_k * (Real.exp (-(c' + η / 2) * |x|) * Real.exp (c' * |x|)) * |x| := by ring
        _ = M_k * (|x| * Real.exp (-(η / 4 * |x|))) * Real.exp (-(η / 4 * |x|)) := by
            rw [hexp_split]; ring
        _ ≤ M_k * (η / 4)⁻¹ * Real.exp (-(η / 4 * |x|)) := by gcongr
    have h_diff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · x) (F' z x) z :=
      Eventually.of_forall fun x z _ ↦ by
        have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * (x : ℂ) * w) (Complex.I * (x : ℂ)) z := by
          simpa using (hasDerivAt_id z).const_mul (Complex.I * (x : ℂ))
        exact hlin.cexp.const_mul (f_k x)
    have hd_at := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
      hF_meas hF_int hF'_meas h_bound hB_int h_diff).2
    have hd_scaled := hd_at.const_mul (Complex.I ^ k)
    have hcongr : (fun z ↦ Complex.I ^ k * ∫ x : ℝ, F z x) = g_k k := rfl
    rw [hcongr] at hd_scaled
    convert hd_scaled using 1
    dsimp only [g_k, F', f_k]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [pow_succ]
    ring
  have hg_diff : DifferentiableOn ℂ (g_k 0) S := fun z₀ hz₀ ↦
    (hdiff 0 z₀ hz₀).differentiableAt.differentiableWithinAt
  have hg_ana : AnalyticOnNhd ℂ (g_k 0) S := hg_diff.analyticOnNhd hS_open
  have hgk_eq : ∀ k : ℕ, ∀ z ∈ S, iteratedDeriv k (g_k 0) z = g_k k z := fun k ↦ by
    induction k with
    | zero => intro z _; simp [g_k, iteratedDeriv_zero]
    | succ k ih =>
      intro z hz
      have hev : iteratedDeriv k (g_k 0) =ᶠ[𝓝 z] g_k k :=
        Filter.eventually_of_mem (hS_open.mem_nhds hz) ih
      rw [iteratedDeriv_succ, hev.deriv_eq, (hdiff k z hz).deriv]
  have hg0 : g_k 0 = fun z ↦ angularInvFourier ψ z := funext fun z ↦ by
    simp [g_k, angularInvFourier_apply]
  refine ⟨hg0 ▸ hg_ana, fun k ↦ ?_⟩
  rw [← hg0, hgk_eq k 0 (by simp [S, hh])]
  simp [g_k]

/-- **Exponential-decay obstruction (`Eq:exp-decay`, [Daubechies 1992, Cor. 5.5.3])**:
no $C^\infty(\mathbb{R}, \mathbb{C})$ function with all derivatives bounded and exponential decay
$\|\psi(x)\| \le C e^{-h|x|}$ ($h > 0$) can generate an orthonormal wavelet system in
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem not_orthonormal_of_bounded_iteratedDeriv_of_exp_decay_complex
    {C h : ℝ} (hh : 0 < h) {ψ : ℝ → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_bd : ∀ k : ℕ, ∃ M : ℝ, ∀ x : ℝ, ‖iteratedDeriv k ψ x‖ ≤ M)
    (hdec : ∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-h * |x|))
    {ψ_lp : Lp ℂ 2 (volume : Measure ℝ)} (hcoe : (ψ_lp : ℝ → ℂ) =ᵐ[volume] ψ) :
    ¬ Orthonormal ℂ (fun kn : ℤ × ℤ ↦ dyadicAtomLp ψ_lp kn.1 kn.2) := by
  intro h_ortho
  have hmom := moments_zero_of_orthonormal_of_exp_decay hh hψ_cd hψ_bd hdec hcoe h_ortho
  obtain ⟨hana, hder⟩ := strip_fourier_iteratedDeriv_at_zero hh hψ_cd.continuous hdec
  let S : Set ℂ := {z : ℂ | |z.im| < h}
  let g : ℂ → ℂ := fun z ↦ angularInvFourier ψ z
  have hS_conv : Convex ℝ S := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hz₁' : |z₁.im| < h := hz₁
    have hz₂' : |z₂.im| < h := hz₂
    change |((a • z₁ + b • z₂).im)| < h
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    calc |a * z₁.im + b * z₂.im|
        ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
      _ = a * |z₁.im| + b * |z₂.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * h + b * h := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1]; simpa using hz₂'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁' ha_pos)
              (mul_le_mul_of_nonneg_left hz₂'.le hb)
      _ = h := by rw [← add_mul, hab, one_mul]
  have hder0 : ∀ k : ℕ, iteratedDeriv k g 0 = 0 := fun k ↦ by
    rw [hder k, hmom k, mul_zero]
  have h0_mem : (0 : ℂ) ∈ S := by simp [S, hh]
  have hord : analyticOrderAt g 0 = ⊤ := by
    by_contra hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt g 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hana 0 h0_mem)).mpr
        fun i _ ↦ hder0 i
    rw [← hn] at hle
    exact absurd (WithTop.coe_le_coe.mp hle) (Nat.not_succ_le_self n)
  have hev0 : g =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.mp hord
  have hg_zero : EqOn g 0 S :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hS_conv.isPreconnected h0_mem hev0
  have hψ_int : Integrable ψ volume := by
    simpa only [pow_zero, one_mul] using
      integrable_pow_mul_of_exp_decay hh hψ_cd.continuous hdec 0
  have hψ_mem : MemLp ψ 2 volume :=
    memLp_two_of_continuous_of_exp_decay hh hψ_cd.continuous hdec
  have hae_symm : (⇑(angularFourierL2.symm (hψ_mem.toLp ψ)) : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [coeFn_angularFourierL2_symm_toLp hψ_int hψ_mem] with x hx
    have hmem : (x : ℂ) ∈ S := by simp [S, hh]
    exact hx.trans (hg_zero hmem)
  have hlp0 : hψ_mem.toLp ψ = 0 := by
    have hsymm0 : angularFourierL2.symm (hψ_mem.toLp ψ) = 0 :=
      Lp.ext (hae_symm.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm)
    rw [← angularFourierL2.apply_symm_apply (hψ_mem.toLp ψ), hsymm0, map_zero]
  have hψlp0 : ψ_lp = 0 := Lp.ext <| by
    simpa only [hlp0] using hcoe.trans hψ_mem.coeFn_toLp.symm
  have h00 : dyadicAtomLp ψ_lp 0 0 = ψ_lp := by
    rw [dyadicAtomLp_zero, Int.cast_zero, Gabor.translateLp_zero]
  have hnorm1 := h_ortho.1 (0, 0)
  dsimp only at hnorm1
  rw [h00, hψlp0, norm_zero] at hnorm1
  exact zero_ne_one hnorm1

private lemma iteratedDeriv_ofReal_comp_exp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∀ (n : ℕ) (x : ℝ),
      ((iteratedDeriv n ψ x : ℝ) : ℂ) = iteratedDeriv n (fun t : ℝ ↦ (ψ t : ℂ)) x
  | 0, x => by simp
  | n + 1, x => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd_eq : deriv (fun t : ℝ ↦ (ψ t : ℂ)) = fun t : ℝ ↦ ((deriv ψ t : ℝ) : ℂ) := by
      ext t
      have hd : HasDerivAt (fun r : ℝ ↦ (ψ r : ℂ)) (deriv ψ t • (1 : ℂ)) t :=
        (Complex.ofRealCLM.hasDerivAt (x := ψ t)).scomp t
          ((hψ.differentiable (by simp) t).hasDerivAt)
      simpa [Complex.real_smul] using hd.deriv
    rw [hd_eq]
    exact iteratedDeriv_ofReal_comp_exp ((contDiff_infty_iff_deriv.mp hψ).2) n x

/-- Real-valued specialization of `not_orthonormal_of_bounded_iteratedDeriv_of_exp_decay_complex`
matching `Eq:exp-decay` / `[Daubechies 1992, Cor. 5.5.3]` (`main.tex:162-168`). -/
theorem not_orthonormal_of_bounded_iteratedDeriv_of_exp_decay
    {C h : ℝ} (hh : 0 < h) {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_bd : ∀ k : ℕ, ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv k ψ x| ≤ M)
    (hdec : ∀ x : ℝ, |ψ x| ≤ C * Real.exp (-h * |x|))
    {ψ_lp : Lp ℂ 2 (volume : Measure ℝ)}
    (hcoe : (ψ_lp : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (ψ x : ℂ)) :
    ¬ Orthonormal ℂ (fun kn : ℤ × ℤ ↦ dyadicAtomLp ψ_lp kn.1 kn.2) := by
  refine not_orthonormal_of_bounded_iteratedDeriv_of_exp_decay_complex (C := C) hh
    (ψ := fun x : ℝ ↦ (ψ x : ℂ)) (Complex.ofRealCLM.contDiff.comp hψ_cd)
    (fun k ↦ ?_) (fun x ↦ ?_) hcoe
  · obtain ⟨M, hM⟩ := hψ_bd k
    refine ⟨M, fun x ↦ ?_⟩
    rw [← iteratedDeriv_ofReal_comp_exp hψ_cd k x, Complex.norm_real, Real.norm_eq_abs]
    exact hM x
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hdec x

end DaubechiesObstruction

end Papers.arxiv_2402_16426
