/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, "A complete Bernstein
   function related to the fractal dimension of Pascal's pyramid modulo a prime",
   arXiv:2402.08378v2, https://arxiv.org/abs/2402.08378v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08378.SmallR

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness

/-!
# Stieltjes Representation and Boundary Analysis of $f_r$ for $r > 1$

Formalizes `thm:main0` for $r \ge 1$ (`IsStieltjesFunction`), boundary limits and local uniform
convergence to $\omega_r$, Theorem `thm:main2` (`RepresentsStieltjes`, `eq:41`, `eq:42`, strict
anti-monotonicity, strict convexity, pole limit at $-1/r$), `eq:2cor2`, and Remark `thm:Rem2`.

## Source correspondence

Corresponds to `berg133arxiv2.tex` (`arXiv:2402.08378v2`):
* Section 1: `\label{thm:main0}`,
  `\label{thm:Rem2}`.
* Section 3: proof of `\label{thm:main2}` and Corollary `\label{eq:2cor2}`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2402_08378

/-! ### Stieltjes property for $r \ge 1$ (`thm:main0`) -/

/-- **Theorem (`thm:main0` for $r \ge 1$):** for $r \ge 1$, `bergFnReal r` is Stieltjes. -/
theorem isStieltjesFunction_bergFnReal {r : ℝ} (hr : 1 ≤ r) :
    TauCeti.IsStieltjesFunction (bergFnReal r) := by
  rcases hr.eq_or_lt with rfl | hr1
  · exact (TauCeti.isStieltjesFunction_const zero_le_one).congr fun _ hx ↦
      bergFnReal_one (by linarith [mem_Ioi.mp hx])
  · have hr0 : 0 < r := zero_lt_one.trans hr1
    exact ((isCompleteBernsteinFunction_bergFnReal (inv_pos.mpr hr0).le
      (inv_lt_one_of_one_lt₀ hr1).le).comp_const_mul hr0.le).isStieltjesFunction_inv.congr
      fun _ hx ↦ bergFnReal_eq_inv hr0 (lt_of_le_of_lt
        (max_le (by norm_num) (neg_nonpos.mpr (inv_pos.mpr hr0).le)) (mem_Ioi.mp hx))

/-! ### Boundary limits and locally uniform convergence -/

private lemma log_eq_log_neg_add_pi_mul_I {w : ℂ} (hw : 0 < w.im) :
    Complex.log w = Complex.log (-w) + I * Real.pi :=
  Complex.ext (by simp [Complex.log_re])
    (by simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw])

private lemma neg_im_div_pi_real_den {a b : ℝ} (hb : b ≠ 0) :
    -(((a : ℂ) + I * Real.pi) / (b : ℂ)).im / Real.pi = -1 / b := by
  simp [Complex.div_im, Complex.normSq_ofReal]; field_simp [Real.pi_ne_zero, hb]

private lemma neg_im_div_pi_complex_den (a b : ℝ) :
    -(((a : ℂ) + I * Real.pi) / ((b : ℂ) + I * Real.pi)).im / Real.pi =
      (a - b) / (b ^ 2 + Real.pi ^ 2) := by
  simp [Complex.div_im, show Complex.normSq ((b : ℂ) + I * Real.pi) = b ^ 2 + Real.pi ^ 2 by
    simp [Complex.normSq_apply]; ring]; field_simp [Real.pi_ne_zero]

private lemma tendsto_clog_neg_add_pi {c t : ℝ} (hc : 0 < c) (hct : 1 < c * t) :
    Tendsto (fun z : ℂ ↦ Complex.log (1 + (c : ℂ) * z))
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-t : ℝ) : ℂ))
      (𝓝 ((Real.log (c * t - 1) : ℂ) + I * Real.pi)) := by
  have hre : -(1 + (c : ℂ) * ((-t : ℝ) : ℂ)) = ((c * t - 1 : ℝ) : ℂ) := by push_cast; ring
  have hsp : -(1 + (c : ℂ) * ((-t : ℝ) : ℂ)) ∈ Complex.slitPlane :=
    hre ▸ Complex.ofReal_mem_slitPlane.mpr (by linarith)
  have hlim : Tendsto (fun z : ℂ ↦ Complex.log (-(1 + (c : ℂ) * z)) + I * Real.pi)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-t : ℝ) : ℂ))
      (𝓝 ((Real.log (c * t - 1) : ℂ) + I * Real.pi)) := by
    rw [Complex.ofReal_log (by linarith), ← hre]
    exact (((by fun_prop : ContinuousAt (fun z : ℂ ↦ -(1 + (c : ℂ) * z)) ((-t : ℝ) : ℂ)).clog
      hsp).add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.im)
    exact (log_eq_log_neg_add_pi_mul_I (by simpa using mul_pos hc hz)).symm)

/-- Pointwise boundary limit for $r > 1$: for $t \neq 1/r, 1$,
$-(1/\pi)\,\mathrm{Im}\,f_r(z) \to \omega_r(t)$ as $z \to -t$ within $\mathbb{H}$. -/
theorem tendsto_neg_im_div_pi_bergFn_nhdsWithin {r t : ℝ} (hr : 1 < r)
    (ht_inv : t ≠ r⁻¹) (ht_one : t ≠ 1) :
    Tendsto (fun z : ℂ ↦ -(bergFn r z).im / Real.pi)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-t : ℝ) : ℂ)) (𝓝 (bergOmega r t)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  rcases lt_or_gt_of_ne ht_inv with hlt_inv | hgt_inv
  · rw [bergOmega_of_lt_inv hlt_inv]
    have hmax : max (-1) (-r⁻¹) < -t :=
      max_lt (by linarith [inv_lt_one_of_one_lt₀ hr]) (by linarith)
    have him : Tendsto (fun z : ℂ ↦ -(bergFn r z).im / Real.pi)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-t : ℝ) : ℂ))
        (𝓝 (-(bergFn r ((-t : ℝ) : ℂ)).im / Real.pi)) :=
      ((Complex.continuous_im.continuousAt.comp (analyticOnNhd_bergFn hr0 ((-t : ℝ) : ℂ)
        (Or.inr (by simpa using hmax))).continuousAt).neg.div_const Real.pi).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [bergFn_ofReal hr0 hmax, Complex.ofReal_im, neg_zero, zero_div] at him
  · have hrt_gt : 1 < r * t := (mul_inv_cancel₀ hr0.ne') ▸ mul_lt_mul_of_pos_left hgt_inv hr0
    have hnum := tendsto_clog_neg_add_pi hr0 hrt_gt
    have hz_ne : ∀ᶠ z in 𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-t : ℝ) : ℂ), z ≠ 0 :=
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun z (hz : 0 < z.im) h0 ↦ by
        simp [h0] at hz)
    have hdiv_lim : ∀ {D : ℂ}, D ≠ 0 → Tendsto (fun z : ℂ ↦ Complex.log (1 + z))
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-t : ℝ) : ℂ)) (𝓝 D) →
        Tendsto (fun z : ℂ ↦ -(bergFn r z).im / Real.pi)
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-t : ℝ) : ℂ))
          (𝓝 (-(((Real.log (r * t - 1) : ℂ) + I * Real.pi) / D).im / Real.pi)) := by
      intro D hD hden
      have hq : Tendsto (fun z : ℂ ↦ -(Complex.log (1 + (r : ℂ) * z) / Complex.log (1 + z)).im /
          Real.pi) (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-t : ℝ) : ℂ))
          (𝓝 (-(((Real.log (r * t - 1) : ℂ) + I * Real.pi) / D).im / Real.pi)) :=
        (Complex.continuous_im.continuousAt.tendsto.comp (hnum.div hden hD)).neg.div_const Real.pi
      exact hq.congr' (hz_ne.mono fun z hz ↦ by dsimp only; rw [bergFn_of_ne_zero r hz])
    rcases lt_or_gt_of_ne ht_one with hlt1 | hgt1
    · have h1t : 0 < 1 - t := by linarith
      have hlog_ne : Real.log (1 - t) ≠ 0 := (Real.log_neg h1t (by linarith [inv_pos.mpr hr0])).ne
      have hden : Tendsto (fun z : ℂ ↦ Complex.log (1 + z))
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-t : ℝ) : ℂ)) (𝓝 (Real.log (1 - t) : ℂ)) := by
        have ht0 := ((by fun_prop : ContinuousAt (fun z : ℂ ↦ 1 + z) ((-t : ℝ) : ℂ)).clog (by
          rw [← Complex.ofReal_one, ← Complex.ofReal_add]
          exact Complex.ofReal_mem_slitPlane.mpr (by linarith))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := UpperHalfPlane.upperHalfPlaneSet))
        rwa [show 1 + ((-t : ℝ) : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_log h1t.le] at ht0
      have hlim := hdiv_lim (Complex.ofReal_ne_zero.mpr hlog_ne) hden
      rwa [neg_im_div_pi_real_den hlog_ne, ← bergOmega_of_Ico hgt_inv.le hlt1] at hlim
    · have hden : Tendsto (fun z : ℂ ↦ Complex.log (1 + z))
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-t : ℝ) : ℂ))
          (𝓝 ((Real.log (t - 1) : ℂ) + I * Real.pi)) := by
        simpa only [one_mul, Complex.ofReal_one] using
          tendsto_clog_neg_add_pi one_pos (by linarith : 1 < 1 * t)
      have hlim := hdiv_lim (fun h ↦ by
        have := congrArg Complex.im h; simp [Real.pi_ne_zero] at this) hden
      rwa [neg_im_div_pi_complex_den, ← Real.log_div (by linarith) (by linarith),
        ← bergOmega_of_gt_one hr hgt1] at hlim

private lemma tendstoUniformlyOn_of_continuousOn_Icc' {K : Set ℝ} (hK : IsCompact K)
    {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ K))
    (hF0 : ∀ t ∈ K, F (0, t) = φ t) (hFy : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ t ∈ K, F (y, t) = g y t) :
    TendstoUniformlyOn g φ (𝓝[>] 0) K := by
  have ht0 := ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
    (f := ↿(fun y t ↦ F (y, t))) hF).tendstoUniformlyOn (left_mem_Icc.mpr zero_le_one)
  rw [Metric.tendstoUniformlyOn_iff] at ht0 ⊢; intro ε hε
  filter_upwards [(ht0 ε hε).filter_mono (tendsto_nhdsWithin_iff.mpr
      ⟨continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds,
        Filter.mem_of_superset (Ioc_mem_nhdsGT one_pos) fun _ hy ↦ Ioc_subset_Icc_self hy⟩),
    Ioo_mem_nhdsGT one_pos] with y hy hyIoo t htK
  simpa [hF0 t htK, hFy y hyIoo t htK] using hy t htK

/-- Locally uniform boundary convergence for $r > 1$: on compact $K \subseteq (0, \infty)
\setminus \{1/r, 1\}$, $-(1/\pi)\,\mathrm{Im}\,f_r(-t + i y) \to \omega_r(t)$ uniformly on $K$. -/
theorem tendstoUniformlyOn_neg_im_div_pi_bergFn {r : ℝ} (hr : 1 < r)
    {K : Set ℝ} (hK : IsCompact K) (hK_inv : r⁻¹ ∉ K) (hK_one : (1 : ℝ) ∉ K) :
    TendstoUniformlyOn (fun (y : ℝ) (t : ℝ) ↦ -(bergFn r ((-t : ℂ) + (y : ℂ) * I)).im / Real.pi)
      (bergOmega r) (𝓝[>] 0) K := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let g : ℝ → ℝ → ℝ := fun y t ↦ -(bergFn r ((-t : ℂ) + (y : ℂ) * I)).im / Real.pi
  let zPt : ℝ × ℝ → ℂ := fun p ↦ (-p.2 : ℂ) + (p.1 : ℂ) * I
  let N : ℝ × ℝ → ℂ := fun p ↦ Complex.log (-(1 + (r : ℂ) * zPt p)) + I * Real.pi
  let K₁ := K ∩ Iic r⁻¹; let K₂ := K ∩ Icc r⁻¹ 1; let K₃ := K ∩ Ici 1
  have hK₂_bnd : ∀ t ∈ K₂, r⁻¹ < t ∧ t < 1 := fun t ht ↦
    ⟨lt_of_le_of_ne ht.2.1 fun h ↦ hK_inv (h ▸ ht.1),
      lt_of_le_of_ne ht.2.2 fun h ↦ hK_one (h ▸ ht.1)⟩
  have hz_ne : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, zPt (y, t) ≠ 0 := fun y hy t h ↦ by
    have := congrArg Complex.im h; simp [zPt] at this; linarith [hy.1]
  have hN_cont : ∀ {S : Set ℝ}, (∀ t ∈ S, r⁻¹ < t) → ContinuousOn N (Icc 0 1 ×ˢ S) := fun hS ↦
    (ContinuousOn.clog (by fun_prop) fun p hp ↦ by
      have hm := (mul_inv_cancel₀ hr0.ne') ▸ mul_lt_mul_of_pos_left (hS p.2 hp.2) hr0
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [zPt]; linarith))).add continuousOn_const
  have mkF : ∀ {S : Set ℝ} {D : ℝ × ℝ → ℂ}, ContinuousOn N (Icc 0 1 ×ˢ S) →
      ContinuousOn D (Icc 0 1 ×ˢ S) → (∀ p ∈ Icc 0 1 ×ˢ S, D p ≠ 0) →
      ContinuousOn (fun p ↦ -(N p / D p).im / Real.pi) (Icc 0 1 ×ˢ S) := fun hN hD hne ↦
    ((Complex.continuous_im.comp_continuousOn (hN.div hD hne)).neg).div_const Real.pi
  have hunif₁ : TendstoUniformlyOn g (bergOmega r) (𝓝[>] 0) K₁ := by
    have ht_lt : ∀ t ∈ K₁, t < r⁻¹ := fun t ht ↦ lt_of_le_of_ne ht.2 fun h ↦ hK_inv (h ▸ ht.1)
    refine tendstoUniformlyOn_of_continuousOn_Icc' (hK.inter_right isClosed_Iic)
      (F := fun p ↦ -(bergFn r (zPt p)).im / Real.pi) (fun p hp ↦ ?_) (fun t ht ↦ ?_)
      (fun _ _ _ _ ↦ rfl)
    · have hlt := ht_lt p.2 hp.2; have hre : (zPt p).re = -p.2 := by simp [zPt]
      have hc := (analyticOnNhd_bergFn hr0 _ (Or.inr (hre ▸ max_lt
        (by linarith [inv_lt_one_of_one_lt₀ hr]) (by linarith)))).continuousAt.comp_of_eq
        (by fun_prop : ContinuousAt zPt p) rfl
      exact ((Complex.continuous_im.continuousAt.comp hc).neg.div_const Real.pi).continuousWithinAt
    · simp only [zPt, Complex.ofReal_zero, zero_mul, add_zero]
      rw [show (-t : ℂ) = ((-t : ℝ) : ℂ) by simp, bergFn_ofReal hr0 (max_lt
        (by linarith [inv_lt_one_of_one_lt₀ hr, ht_lt t ht]) (by linarith [ht_lt t ht])),
        Complex.ofReal_im, neg_zero, zero_div, bergOmega_of_lt_inv (ht_lt t ht)]
  have hunif₂ : TendstoUniformlyOn g (bergOmega r) (𝓝[>] 0) K₂ := by
    let D : ℝ × ℝ → ℂ := fun p ↦ Complex.log (1 + zPt p)
    have hD : ContinuousOn D (Icc 0 1 ×ˢ K₂) := ContinuousOn.clog (by fun_prop) fun p hp ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [zPt]; linarith [(hK₂_bnd p.2 hp.2).2]))
    refine tendstoUniformlyOn_of_continuousOn_Icc' (hK.inter_right isClosed_Icc)
      (F := fun p ↦ -(N p / D p).im / Real.pi)
      (mkF (hN_cont fun t ht ↦ (hK₂_bnd t ht).1) hD fun p hp h0 ↦ by
        have ht := hK₂_bnd p.2 hp.2; have hexp := congrArg Complex.re (congrArg Complex.exp h0)
        rw [Complex.exp_log (fun h ↦ by
          have := congrArg Complex.re h; simp [zPt] at this; linarith), Complex.exp_zero] at hexp
        simp [zPt] at hexp; linarith [inv_pos.mpr hr0]) (fun t ht ↦ ?_) (fun y hy t ht ↦ ?_)
    · have ht := hK₂_bnd t ht; have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hrt : 0 ≤ r * t - 1 := sub_nonneg.mpr
        ((mul_inv_cancel₀ hr0.ne') ▸ mul_le_mul_of_nonneg_left ht.1.le hr0.le)
      have hlog : Real.log (1 - t) ≠ 0 := (Real.log_neg h1t (by linarith [inv_pos.mpr hr0])).ne
      simp only [N, D, zPt, Complex.ofReal_zero, zero_mul, add_zero,
        show -(1 + (r : ℂ) * (-t : ℂ)) = ((r * t - 1 : ℝ) : ℂ) by push_cast; ring,
        show 1 + (-t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log hrt,
        ← Complex.ofReal_log h1t.le]
      rw [neg_im_div_pi_real_den hlog, bergOmega_of_Ico ht.1.le ht.2]
    · dsimp only [g]; conv_rhs => rw [bergFn_of_ne_zero r (hz_ne y hy t),
        log_eq_log_neg_add_pi_mul_I (by simpa [zPt] using mul_pos hr0 hy.1)]
  have hunif₃ : TendstoUniformlyOn g (bergOmega r) (𝓝[>] 0) K₃ := by
    have ht_gt : ∀ t ∈ K₃, 1 < t := fun t ht ↦ lt_of_le_of_ne ht.2 fun h ↦ hK_one (h.symm ▸ ht.1)
    let D : ℝ × ℝ → ℂ := fun p ↦ Complex.log (-(1 + zPt p)) + I * Real.pi
    have hD : ContinuousOn D (Icc 0 1 ×ˢ K₃) := (ContinuousOn.clog (by fun_prop) fun p hp ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [zPt]; linarith [ht_gt p.2 hp.2]))).add
        continuousOn_const
    refine tendstoUniformlyOn_of_continuousOn_Icc' (hK.inter_right isClosed_Ici)
      (F := fun p ↦ -(N p / D p).im / Real.pi)
      (mkF (hN_cont fun t ht ↦ (inv_lt_one_of_one_lt₀ hr).trans (ht_gt t ht)) hD fun p hp h0 ↦ by
        have hre : 0 < (-(1 + zPt p)).re := by simp [zPt]; linarith [ht_gt p.2 hp.2]
        have harg := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre)
        have him := congrArg Complex.im h0
        simp only [D, Complex.add_im, Complex.log_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, mul_zero, one_mul, zero_add] at him
        linarith [Real.pi_pos]) (fun t ht ↦ ?_) (fun y hy t ht ↦ ?_)
    · have ht1 := ht_gt t ht
      simp only [N, D, zPt, Complex.ofReal_zero, zero_mul, add_zero,
        show -(1 + (r : ℂ) * (-t : ℂ)) = ((r * t - 1 : ℝ) : ℂ) by push_cast; ring,
        show -(1 + (-t : ℂ)) = ((t - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by nlinarith : 0 ≤ r * t - 1),
        ← Complex.ofReal_log (by linarith : 0 ≤ t - 1)]
      rw [neg_im_div_pi_complex_den, bergOmega_of_gt_one hr ht1,
        Real.log_div (by nlinarith) (by linarith)]
    · dsimp only [g]; conv_rhs => rw [bergFn_of_ne_zero r (hz_ne y hy t),
        log_eq_log_neg_add_pi_mul_I (w := 1 + (r : ℂ) * zPt (y, t))
          (by simpa [zPt] using mul_pos hr0 hy.1),
        log_eq_log_neg_add_pi_mul_I (w := 1 + zPt (y, t)) (by simpa [zPt] using hy.1)]
  rw [Metric.tendstoUniformlyOn_iff] at hunif₁ hunif₂ hunif₃ ⊢; intro ε hε
  filter_upwards [hunif₁ ε hε, hunif₂ ε hε, hunif₃ ε hε] with y hy₁ hy₂ hy₃ t ht
  rcases le_or_gt t r⁻¹ with h1 | h1; · exact hy₁ t ⟨ht, h1⟩
  rcases le_or_gt t 1 with h2 | h2 <;> [exact hy₂ t ⟨ht, h1.le, h2⟩; exact hy₃ t ⟨ht, h2.le⟩]

/-! ### Vanishing point masses at $0$, $1/r$, and $1$ -/

private lemma tendsto_add_mul_I_upperHalfPlane (c : ℝ) :
    Tendsto (fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝[UpperHalfPlane.upperHalfPlaneSet] (c : ℂ)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (by fun_prop : ContinuousAt (fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * I) 0
        ).tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); simpa using hy⟩

private lemma tendsto_ofReal_nhdsGT_zero : Tendsto (fun y : ℝ ↦ (y : ℂ)) (𝓝[>] 0) (𝓝 0) :=
  Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_log_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ ↦ y * Real.log (c * y)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ y * Real.log c + Real.log y * y ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).mul_const (Real.log c)).add
      (tendsto_log_mul_rpow_nhdsGT_zero one_pos)
  exact h1.congr' (by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [Real.rpow_one, Real.log_mul hc.ne' hy.ne']; ring)

private lemma log_real_mul_I {c : ℝ} (hc : 0 < c) :
    Complex.log ((c : ℂ) * I) = (Real.log c : ℂ) + I * (Real.pi / 2) :=
  Complex.ext (by simp [Complex.log_re, abs_of_pos hc])
    (by simp [Complex.log_im, Complex.arg_real_mul I hc, Complex.arg_I])

private lemma tendsto_neg_mul_im_bergFn_zero {r : ℝ} (hr : 1 < r) :
    Tendsto (fun y : ℝ ↦ -(y * (bergFn r ((y : ℂ) * I)).im)) (𝓝[>] 0) (𝓝 0) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlim : Tendsto (fun y : ℝ ↦ (bergFn r ((y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ ↦ (bergFn r ((y : ℂ) * I)).im) 0 :=
      Complex.continuous_im.continuousAt.comp ((analyticOnNhd_bergFn hr0 (0 : ℂ)
        (Or.inr (by simp [inv_pos.mpr hr0]))).continuousAt.comp_of_eq (by fun_prop) (by simp))
    simpa [bergFn_zero] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using ((continuous_id.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).mul hlim).neg

private lemma tendsto_neg_mul_im_bergFn_neg_one {r : ℝ} (hr : 1 < r) :
    Tendsto (fun y : ℝ ↦ -(y * (bergFn r ((-1 : ℝ) + (y : ℂ) * I)).im)) (𝓝[>] 0) (𝓝 0) := by
  have hr0 : 0 < r := zero_lt_one.trans hr; let ζ : ℝ → ℂ := fun y ↦ ((-1 : ℝ) : ℂ) + (y : ℂ) * I
  have hnum0 : Tendsto (fun y : ℝ ↦ Complex.log (1 + (r : ℂ) * ζ y))
      (𝓝[>] 0) (𝓝 ((Real.log (r * 1 - 1) : ℂ) + I * Real.pi)) :=
    (tendsto_clog_neg_add_pi hr0 (by linarith : 1 < r * 1)).comp
      (tendsto_add_mul_I_upperHalfPlane (-1))
  rw [mul_one] at hnum0
  have hden_norm : Tendsto (fun y : ℝ ↦ ‖Complex.log (1 + ζ y)‖) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [show 1 + ζ y = (y : ℂ) * I by dsimp [ζ]; push_cast; ring, log_real_mul_I hy]
    simpa using Complex.abs_re_le_norm ((Real.log y : ℂ) + I * (Real.pi / 2))
  have h0 : Tendsto (fun y : ℝ ↦ ‖Complex.log (1 + ζ y)‖⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden_norm
  have hden_inv : Tendsto (fun y : ℝ ↦ (Complex.log (1 + ζ y))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [norm_inv] using h0)
  have hq : Tendsto (fun y : ℝ ↦ (y : ℂ) * (Complex.log (1 + (r : ℂ) * ζ y) *
      (Complex.log (1 + ζ y))⁻¹)) (𝓝[>] 0)
      (𝓝 (0 * (((Real.log (r - 1) : ℂ) + I * Real.pi) * 0))) :=
    tendsto_ofReal_nhdsGT_zero.mul (hnum0.mul hden_inv)
  rw [mul_zero, mul_zero] at hq
  have hprod : Tendsto (fun y : ℝ ↦ (y : ℂ) * bergFn r ((-1 : ℝ) + (y : ℂ) * I)) (𝓝[>] 0) (𝓝 0) :=
    hq.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [bergFn_of_ne_zero r (fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith), div_eq_mul_inv])
  simpa using (Complex.continuous_im.continuousAt.tendsto.comp hprod).neg

private lemma tendsto_neg_mul_im_bergFn_neg_inv {r : ℝ} (hr : 1 < r) :
    Tendsto (fun y : ℝ ↦ -(y * (bergFn r ((-r⁻¹ : ℝ) + (y : ℂ) * I)).im)) (𝓝[>] 0) (𝓝 0) := by
  have hr0 : 0 < r := zero_lt_one.trans hr; have hinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  let ζ : ℝ → ℂ := fun y ↦ ((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I
  have hlog_ne : Real.log (1 - r⁻¹) ≠ 0 :=
    (Real.log_neg (by linarith) (by linarith [inv_pos.mpr hr0])).ne
  have hden : Tendsto (fun y : ℝ ↦ Complex.log (1 + ζ y)) (𝓝[>] 0)
      (𝓝 (Real.log (1 - r⁻¹) : ℂ)) := by
    have ht := (((by fun_prop : ContinuousAt (fun z : ℂ ↦ 1 + z) ((-r⁻¹ : ℝ) : ℂ)).clog (by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_mem_slitPlane.mpr (by linarith))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := UpperHalfPlane.upperHalfPlaneSet))).comp
      (tendsto_add_mul_I_upperHalfPlane (-r⁻¹))
    rwa [← Complex.ofReal_one, ← Complex.ofReal_add, ← sub_eq_add_neg,
      ← Complex.ofReal_log (by linarith : 0 ≤ 1 - r⁻¹)] at ht
  have hnum : Tendsto (fun y : ℝ ↦ (y : ℂ) * Complex.log (1 + (r : ℂ) * ζ y)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ ((y * Real.log (r * y) : ℝ) : ℂ) +
        (y : ℂ) * (I * (Real.pi / 2))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_mul_log_mul_nhdsGT hr0)).add
        (tendsto_ofReal_nhdsGT_zero.mul_const (I * (Real.pi / 2)))
    refine h0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [show 1 + (r : ℂ) * ζ y = ((r * y : ℝ) : ℂ) * I by
        dsimp [ζ]; rw [mul_add, ← add_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_neg,
          mul_inv_cancel₀ hr0.ne']; push_cast; ring,
        log_real_mul_I (mul_pos hr0 hy), mul_add, ← Complex.ofReal_mul])
  have h0 : Tendsto (fun y : ℝ ↦ ((y : ℂ) * Complex.log (1 + (r : ℂ) * ζ y)) /
      Complex.log (1 + ζ y)) (𝓝[>] 0) (𝓝 ((0 : ℂ) / (Real.log (1 - r⁻¹) : ℂ))) :=
    hnum.div hden (Complex.ofReal_ne_zero.mpr hlog_ne)
  rw [zero_div] at h0
  have hprod : Tendsto (fun y : ℝ ↦ (y : ℂ) * bergFn r ((-r⁻¹ : ℝ) + (y : ℂ) * I)) (𝓝[>] 0)
      (𝓝 0) := h0.congr' (by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [bergFn_of_ne_zero r (fun h ↦ by have := congrArg Complex.im h; simp at this; linarith),
      mul_div_assoc'])
  simpa using (Complex.continuous_im.continuousAt.tendsto.comp hprod).neg

/-! ### Spectral measure `bergOmegaMeasure` and `RepresentsStieltjes` (`thm:main2`) -/

private lemma measurable_bergOmega (r : ℝ) : Measurable (bergOmega r) := by
  rw [bergOmega_def]
  exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const))
    (Measurable.div measurable_const (Measurable.log (by fun_prop)))
    (Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter (.const _))
      (Measurable.div (Measurable.log (Measurable.div (by fun_prop) (by fun_prop))) (by fun_prop))
      measurable_const)

/-- Spectral Stieltjes measure $\omega_r(t)\,dt$ on $[1/r, \infty) \subset \mathbb{R}_{\ge 0}$. -/
def bergOmegaMeasure (r : ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Ici r⁻¹)).withDensity (fun t ↦ ENNReal.ofReal (bergOmega r t))).map
    Real.toNNReal

/-- Definitional unfolding of `bergOmegaMeasure`. -/
theorem bergOmegaMeasure_def (r : ℝ) :
    bergOmegaMeasure r = ((volume.restrict (Ici r⁻¹)).withDensity
      (fun t ↦ ENNReal.ofReal (bergOmega r t))).map Real.toNNReal := by rfl

@[simp]
theorem bergOmegaMeasure_apply (r : ℝ) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    bergOmegaMeasure r s =
      ∫⁻ t in Real.toNNReal ⁻¹' s ∩ Ici r⁻¹, ENNReal.ofReal (bergOmega r t) := by
  rw [bergOmegaMeasure_def, Measure.map_apply measurable_real_toNNReal hs,
    withDensity_apply _ (hs.preimage measurable_real_toNNReal),
    Measure.restrict_restrict (hs.preimage measurable_real_toNNReal)]

private lemma restrict_subset_eq_restrict_Ioi {μ : Measure ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hsub : U ⊆ Ioi 0) (hdiff : μ (Ioi 0 \ U) = 0) : μ.restrict U = μ.restrict (Ioi 0) := by
  have h1 : (μ.restrict (Ioi 0)).restrict U = μ.restrict (Ioi 0) :=
    Measure.restrict_eq_self_of_ae_mem ((measure_eq_zero_iff_ae_notMem.mp (by
      rw [Measure.restrict_apply hU.measurableSet.compl, inter_comm]; exact hdiff)).mono
        fun _ ↦ not_not.mp)
  rwa [Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hsub] at h1

/-- **Theorem (`thm:main2` Stieltjes representation):** for $r > 1$, `bergFnReal r` has the
Stieltjes representation with measure `bergOmegaMeasure r` and $(a, b) = (0, 1)$. -/
theorem representsStieltjes_bergFnReal {r : ℝ} (hr : 1 < r) :
    TauCeti.RepresentsStieltjes (bergOmegaMeasure r) 0 1 (bergFnReal r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨⟨a, b, ν⟩, hrep, _⟩ :=
    (isStieltjesFunction_bergFnReal hr.le).existsUnique_representsStieltjes
  have hwt : Integrable TauCeti.stieltjesWeight ν := hrep.integrable_weight
  have hExt : EqOn (bergFn r) (TauCeti.stieltjesExtension ν a b) slitPlane :=
    hrep.eqOn_stieltjesExtension (analyticOnNhd_bergFn_slitPlane hr0) fun t ht ↦ by
      rw [bergFn_ofReal hr0
        (lt_of_le_of_lt (max_le (by norm_num) (neg_nonpos.mpr (inv_pos.mpr hr0).le)) ht)]
  have ha0 : a = 0 := mod_cast (Complex.coe_eq_iff_tendsto_neg_mul_im_zero hrep).mpr
    ((tendsto_neg_mul_im_bergFn_zero hr).congr' (by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [hExt (mem_slitPlane_iff.mpr (Or.inr (by simpa using hy.ne')))]))
  have hb1 : b = 1 := by
    have h1 : Tendsto (fun t : ℝ ↦ (a : ℝ) / t + (b : ℝ) + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂ν)
        atTop (𝓝 (b : ℝ)) := by
      simpa using ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).add
        (TauCeti.tendsto_integral_inv_add_atTop_nhds_zero hwt)
    have h2 : Tendsto (fun t : ℝ ↦ (a : ℝ) / t + (b : ℝ) + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂ν)
        atTop (𝓝 1) := (tendsto_bergFnReal_atTop hr0).congr'
      (Eventually.mono (eventually_gt_atTop 0) fun _ ht ↦ hrep.eq_div_add_add_integral_inv_add ht)
    exact_mod_cast tendsto_nhds_unique h1 h2
  let U : Set ℝ := Ioi 0 \ {r⁻¹, 1}
  have hU_open : IsOpen U := isOpen_Ioi.sdiff (Set.Finite.isClosed (by simp))
  have hconv : ∀ K : Set ℝ, K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun (y c : ℝ) ↦
          -(TauCeti.stieltjesExtension ν a b ((-c : ℂ) + (y : ℂ) * I)).im / Real.pi)
        (bergOmega r) (𝓝[>] 0) K := fun K hKU hKcomp ↦ by
    have hu := tendstoUniformlyOn_neg_im_div_pi_bergFn hr hKcomp
      (fun h ↦ (hKU h).2 (Or.inl rfl)) (fun h ↦ (hKU h).2 (Or.inr rfl))
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢; intro ε hε
    filter_upwards [hu ε hε, self_mem_nhdsWithin] with y hy (hy0 : 0 < y) c hc
    rw [← hExt (mem_slitPlane_iff.mpr (Or.inr (by simp [hy0.ne'])))]; exact hy c hc
  obtain ⟨_, _, hμ_rest⟩ := Complex.measure_map_restrict_eq_withDensity_of_tendstoUniformlyOn
    hrep hU_open sdiff_subset hconv
  have hsing_zero : ∀ c : ℝ, 0 < c →
      Tendsto (fun y : ℝ ↦ -(y * (bergFn r ((-c : ℂ) + (y : ℂ) * I)).im)) (𝓝[>] 0) (𝓝 0) →
      (ν.map NNReal.toReal) {c} = 0 := fun c hc hlim ↦ by
    have hw_pos : 0 < TauCeti.stieltjesWeight (Real.toNNReal c) := by
      rw [TauCeti.stieltjesWeight_apply]; positivity
    have hpre : NNReal.toReal ⁻¹' {c} = {Real.toNNReal c} := by
      ext x; simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ NNReal.coe_injective (h.trans (Real.coe_toNNReal c hc.le).symm),
        fun h ↦ by rw [h, Real.coe_toNNReal c hc.le]⟩
    have hfin : (ν.map NNReal.toReal) {c} ≠ ⊤ := by
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c), hpre]
      exact ((measure_mono fun x (hx : x ∈ ({Real.toNNReal c} : Set ℝ≥0)) ↦
        (mem_singleton_iff.mp hx).symm ▸ le_rfl).trans_lt (hwt.measure_ge_lt_top hw_pos)).ne
    exact (measureReal_eq_zero_iff hfin).mp
      ((Complex.measureReal_map_singleton_eq_iff_tendsto_neg_mul_im hrep hc).mpr (hlim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        rw [hExt (mem_slitPlane_iff.mpr (Or.inr (by simpa using hy.ne')))])))
  have hdiff_null : ∀ μ : Measure ℝ, μ {r⁻¹} = 0 → μ {1} = 0 → μ (Ioi 0 \ U) = 0 := fun μ h1 h2 ↦
    measure_mono_null (fun t ht ↦ by
      simp only [U, Set.mem_sdiff, not_and] at ht; exact not_not.mp (ht.2 ht.1))
      (measure_union_null h1 h2)
  have hν_map_eq : ν.map NNReal.toReal =
      (volume.restrict (Ici r⁻¹)).withDensity (fun t ↦ ENNReal.ofReal (bergOmega r t)) := by
    have hcompl_ν : (ν.map NNReal.toReal) (Ioi (0 : ℝ))ᶜ = 0 := by
      rw [Measure.map_apply (by fun_prop) measurableSet_Ioi.compl,
        show NNReal.toReal ⁻¹' (Ioi (0 : ℝ))ᶜ = {0} by
          ext x; simp only [mem_preimage, mem_compl_iff, mem_Ioi, not_lt, mem_singleton_iff]
          exact ⟨fun h ↦ NNReal.coe_injective (le_antisymm h x.coe_nonneg), fun h ↦ by simp [h]⟩,
        hrep.measure_singleton_zero]
    have hrest_Ioi : (ν.map NNReal.toReal).restrict (Ioi 0) = ν.map NNReal.toReal :=
      Measure.restrict_eq_self_of_ae_mem
        ((measure_eq_zero_iff_ae_notMem.mp hcompl_ν).mono fun _ ↦ not_not.mp)
    have hvol_U : (volume.restrict U).withDensity (fun t ↦ ENNReal.ofReal (bergOmega r t)) =
        (volume.restrict (Ici r⁻¹)).withDensity (fun t ↦ ENNReal.ofReal (bergOmega r t)) := by
      rw [restrict_subset_eq_restrict_Ioi hU_open sdiff_subset
        (hdiff_null volume Real.volume_singleton Real.volume_singleton)]
      ext s hs; simp only [withDensity_apply _ hs, Measure.restrict_restrict hs,
        ← lintegral_indicator (hs.inter measurableSet_Ioi),
        ← lintegral_indicator (hs.inter measurableSet_Ici)]
      refine lintegral_congr_ae ((ae_iff.mpr (by simp)).mono fun t (ht : t ≠ r⁻¹) ↦ ?_)
      by_cases hts : t ∈ s; swap; · simp [hts]
      rcases lt_trichotomy t r⁻¹ with hlt | rfl | hgt
      · simp [hts, not_le_of_gt hlt, bergOmega_of_lt_inv hlt]
      · exact (ht rfl).elim
      · simp [hts, hgt.le, lt_trans (inv_pos.mpr hr0) hgt]
    rw [← hrest_Ioi, ← restrict_subset_eq_restrict_Ioi hU_open sdiff_subset (hdiff_null _
      (hsing_zero r⁻¹ (inv_pos.mpr hr0) (by simpa using tendsto_neg_mul_im_bergFn_neg_inv hr))
      (hsing_zero 1 one_pos (by simpa using tendsto_neg_mul_im_bergFn_neg_one hr))), hμ_rest,
      hvol_U]
  have hmap := congrArg (Measure.map Real.toNNReal) hν_map_eq
  rw [Measure.map_map measurable_real_toNNReal (by fun_prop),
    show Real.toNNReal ∘ NNReal.toReal = id from funext fun _ ↦ Real.toNNReal_coe,
    Measure.map_id, ← bergOmegaMeasure_def] at hmap
  rwa [← ha0, ← hb1, ← hmap]

/-! ### Integrability, Equation `\label{eq:41}`, and Equation `\label{eq:42}` -/

private lemma integral_bergOmegaMeasure {r : ℝ} (hr : 1 < r) {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    ∫ t : ℝ≥0, f t ∂(bergOmegaMeasure r) =
      ∫ t in Ici r⁻¹, bergOmega r t * f (Real.toNNReal t) := by
  rw [bergOmegaMeasure_def, integral_map measurable_real_toNNReal.aemeasurable
      (by simpa [bergOmegaMeasure_def] using hf.aestronglyMeasurable),
    integral_withDensity_eq_integral_toReal_smul (measurable_bergOmega r).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by
    rw [ENNReal.toReal_ofReal (bergOmega_nonneg hr), smul_eq_mul]

/-- For $r > 1$, $t \mapsto \omega_r(t) / t$ is integrable on $[1/r, \infty)$. -/
theorem integrableOn_bergOmega_div {r : ℝ} (hr : 1 < r) :
    IntegrableOn (fun t : ℝ ↦ bergOmega r t / t) (Ici r⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hwt := (representsStieltjes_bergFnReal hr).integrable_weight
  rw [bergOmegaMeasure_def, integrable_map_measure
      TauCeti.measurable_stieltjesWeight.aestronglyMeasurable measurable_real_toNNReal.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀'
      (measurable_bergOmega r).ennreal_ofReal.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hwt
  have hwt0 : IntegrableOn (fun t : ℝ ↦
      (ENNReal.ofReal (bergOmega r t)).toReal • (TauCeti.stieltjesWeight ∘ Real.toNNReal) t)
      (Ici r⁻¹) := hwt
  have hwt' : IntegrableOn (fun t : ℝ ↦ bergOmega r t / (1 + t)) (Ici r⁻¹) :=
    hwt0.congr_fun (fun t (ht : r⁻¹ ≤ t) ↦ by
      simp [TauCeti.stieltjesWeight_apply, ENNReal.toReal_ofReal (bergOmega_nonneg hr),
        Real.coe_toNNReal t ((inv_pos.mpr hr0).le.trans ht), div_eq_mul_inv]) measurableSet_Ici
  refine (hwt'.const_mul (1 + r)).mono'
    ((measurable_bergOmega r).div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : r⁻¹ ≤ t)
  have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hr0) ht
  rw [Real.norm_of_nonneg (div_nonneg (bergOmega_nonneg hr) ht_pos.le), mul_div_assoc',
    div_le_div_iff₀ ht_pos (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ht hr0.le, mul_inv_cancel₀ hr0.ne',
    bergOmega_nonneg hr (t := t)]

/-- For $r > 1$, $t \mapsto \omega_r(t) / t$ is integrable on $(1/r, \infty)$. -/
theorem integrableOn_bergOmega_div_Ioi {r : ℝ} (hr : 1 < r) :
    IntegrableOn (fun t : ℝ ↦ bergOmega r t / t) (Ioi r⁻¹) :=
  (integrableOn_bergOmega_div hr).mono_set Ioi_subset_Ici_self

private lemma integrableOn_bergOmega_div_add {r x : ℝ} (hr : 1 < r) (hx : -r⁻¹ < x) :
    IntegrableOn (fun t : ℝ ↦ bergOmega r t / (x + t)) (Ici r⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1rx : 0 < 1 + r * x := by
    have := mul_lt_mul_of_pos_left hx hr0; rw [mul_neg, mul_inv_cancel₀ hr0.ne'] at this; linarith
  let c : ℝ := min (1 + r * x) 1; have hc : 0 < c := lt_min h1rx zero_lt_one
  refine ((integrableOn_bergOmega_div hr).const_mul c⁻¹).mono'
    ((measurable_bergOmega r).div (measurable_const.add measurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : r⁻¹ ≤ t)
  have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hr0) ht
  have hle : c * t ≤ x + t := by
    rcases le_or_gt 0 x with hx0 | hx0; · nlinarith [min_le_right (1 + r * x) 1]
    have hm := mul_le_mul_of_nonneg_left ht hr0.le; rw [mul_inv_cancel₀ hr0.ne'] at hm
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1 + r * x) 1) ht_pos.le]
  rw [Real.norm_of_nonneg (div_nonneg (bergOmega_nonneg hr) (by linarith [mul_pos hc ht_pos]))]
  exact (div_le_div_of_nonneg_left (bergOmega_nonneg hr) (mul_pos hc ht_pos) hle).trans_eq (by ring)

/-- **Equation `\label{eq:41}` (complex form):** for $r > 1$ and $z \in \mathbb{C} \setminus
(-\infty, -1/r]$, $f_r(z) = 1 + \int_{1/r}^\infty \frac{\omega_r(t)}{z + t}\, dt$. -/
theorem bergFn_eq_41 {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : 1 + (r : ℂ) * z ∈ Complex.slitPlane) :
    bergFn r z = 1 + ∫ t in Ioi r⁻¹, (bergOmega r t : ℂ) / (z + (t : ℂ)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr; have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
  let V : Set ℂ := {w : ℂ | 1 + (r : ℂ) * w ∈ Complex.slitPlane}
  have hV_open : IsOpen V := Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hV_pre : IsPreconnected V := by
    open scoped ComplexOrder in
    rw [show V = (fun u : ℂ ↦ (u - 1) / (r : ℂ)) '' Complex.slitPlane by
      ext w; exact ⟨fun hw ↦ ⟨1 + (r : ℂ) * w, hw, by field_simp [hr0.ne']; ring⟩,
        fun ⟨u, hu, h⟩ ↦ h ▸ by
          simpa [V, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')] using hu⟩]
    exact ((Complex.starConvex_slitPlane zero_lt_one).isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected.image _ (by fun_prop)
  have hV_sub_dom : V ⊆ {w : ℂ | w.im ≠ 0 ∨ max (-1) (-r⁻¹) < w.re} := fun w hw ↦ by
    rcases Complex.mem_slitPlane_iff.mp hw with hre | him
    · have hm := mul_lt_mul_of_pos_left (by simpa using hre : 0 < 1 + r * w.re) hinv_pos
      rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul] at hm
      exact Or.inr (max_lt (by linarith [inv_lt_one_of_one_lt₀ hr]) (by linarith))
    · exact Or.inl (by simpa [hr0.ne'] using him)
  let φ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (r * t - 1)
  have hφ : Measurable φ :=
    measurable_real_toNNReal.comp ((measurable_const.mul measurable_id).sub measurable_const)
  let ν : Measure ℝ≥0 :=
    ((volume.restrict (Ici r⁻¹)).withDensity (fun t ↦ ENNReal.ofReal (bergOmega r t))).map φ
  have hν_wt : Integrable TauCeti.stieltjesWeight ν := by
    rw [integrable_map_measure TauCeti.measurable_stieltjesWeight.aestronglyMeasurable
        hφ.aemeasurable, integrable_withDensity_iff_integrable_smul₀'
        (measurable_bergOmega r).ennreal_ofReal.aemeasurable
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine IntegrableOn.congr_fun ((integrableOn_bergOmega_div hr).const_mul r⁻¹)
      (fun t (ht : r⁻¹ ≤ t) ↦ ?_) measurableSet_Ici
    have ht0 : 0 < t := lt_of_lt_of_le hinv_pos ht
    have hrt1 : 0 ≤ r * t - 1 := by
      have hm := mul_le_mul_of_nonneg_left ht hr0.le; rw [mul_inv_cancel₀ hr0.ne'] at hm; linarith
    simp only [Function.comp_apply, φ, TauCeti.stieltjesWeight_apply,
      ENNReal.toReal_ofReal (bergOmega_nonneg hr), Real.coe_toNNReal _ hrt1, smul_eq_mul]
    field_simp [hr0.ne', ht0.ne']; ring
  let G : ℂ → ℂ := fun w ↦ 1 + (r : ℂ) * ∫ x : ℝ≥0, ((1 + (r : ℂ) * w) + (x : ℂ))⁻¹ ∂ν
  have hG_an : AnalyticOnNhd ℂ G V := DifferentiableOn.analyticOnNhd (fun w hw ↦ by
    have hd : HasDerivAt (fun u : ℂ ↦ 1 + (r : ℂ) * u) (r : ℂ) w := by
      simpa using (((hasDerivAt_id w).const_mul (r : ℂ)).const_add (1 : ℂ))
    exact (((TauCeti.hasDerivAt_integral_inv_add hν_wt hw).comp w hd).const_mul
      (r : ℂ)).const_add 1 |>.differentiableAt.differentiableWithinAt) hV_open
  have hG_eq : ∀ w ∈ V, G w = 1 + ∫ t in Ici r⁻¹, (bergOmega r t : ℂ) / (w + (t : ℂ)) :=
    fun w hw ↦ by
      have hint := TauCeti.integrable_inv_add_of_mem_slitPlane hν_wt hw
      dsimp only [G]
      rw [integral_map hφ.aemeasurable hint.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul (measurable_bergOmega r).ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      congr 1; refine setIntegral_congr_fun measurableSet_Ici fun t (ht : r⁻¹ ≤ t) ↦ ?_
      have hrt1 : 0 ≤ r * t - 1 := by
        have hm := mul_le_mul_of_nonneg_left ht hr0.le
        rw [mul_inv_cancel₀ hr0.ne'] at hm; linarith
      rw [ENNReal.toReal_ofReal (bergOmega_nonneg hr), Complex.real_smul,
        show ((φ t : ℝ) : ℂ) = ((r * t - 1 : ℝ) : ℂ) by simp [φ, Real.coe_toNNReal _ hrt1],
        show 1 + (r : ℂ) * w + ((r * t - 1 : ℝ) : ℂ) = (r : ℂ) * (w + (t : ℂ)) by push_cast; ring,
        mul_inv, mul_left_comm (bergOmega r t : ℂ) (r : ℂ)⁻¹ _, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne'), one_mul, ← div_eq_mul_inv]
  have hslit_sub : Complex.slitPlane ⊆ V := fun w hw ↦
    Complex.mem_slitPlane_iff.mpr (match Complex.mem_slitPlane_iff.mp hw with
      | Or.inl hre => Or.inl (by simpa using add_pos one_pos (mul_pos hr0 hre))
      | Or.inr him => Or.inr (by simpa [hr0.ne'] using him))
  have hrep := representsStieltjes_bergFnReal hr
  have hG_real : ∀ x : ℝ, 0 < x → G x = bergFnReal r x := fun x hx ↦ by
    have hcast : ∫ t in Ici r⁻¹, (bergOmega r t : ℂ) / ((x : ℂ) + (t : ℂ)) =
        ((∫ t in Ici r⁻¹, bergOmega r t / (x + t) : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm
        (integrableOn_bergOmega_div_add hr (lt_trans (neg_neg_of_pos hinv_pos) hx))
    have hint_m : ∫ t : ℝ≥0, (x + (t : ℝ))⁻¹ ∂(bergOmegaMeasure r) =
        ∫ t in Ici r⁻¹, bergOmega r t / (x + t) := by
      rw [integral_bergOmegaMeasure hr (f := fun t : ℝ≥0 ↦ (x + (t : ℝ))⁻¹) (by fun_prop)]
      exact setIntegral_congr_fun measurableSet_Ici fun t (ht : r⁻¹ ≤ t) ↦ by
        rw [Real.coe_toNNReal t (hinv_pos.le.trans ht), div_eq_mul_inv]
    rw [hG_eq _ (hslit_sub (Complex.ofReal_mem_slitPlane.mpr hx)), hcast,
      hrep.eq_div_add_add_integral_inv_add hx, NNReal.coe_zero, NNReal.coe_one, zero_div,
      zero_add, hint_m]; push_cast; rfl
  have hslit_eq : EqOn (bergFn r) G Complex.slitPlane := fun w hw ↦
    (hrep.eqOn_stieltjesExtension (analyticOnNhd_bergFn_slitPlane hr0) (fun t ht ↦ by
      rw [bergFn_ofReal hr0
        (lt_of_le_of_lt (max_le (by norm_num) (neg_nonpos.mpr hinv_pos.le)) ht)]) hw).trans
      ((hrep.eqOn_stieltjesExtension (hG_an.mono hslit_sub) hG_real hw).symm)
  have heq := ((analyticOnNhd_bergFn hr0).mono hV_sub_dom).eqOn_of_preconnected_of_eventuallyEq
    hG_an hV_pre (hslit_sub Complex.one_mem_slitPlane)
    (Eventually.mono (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane) hslit_eq) hz
  rwa [hG_eq z hz, integral_Ici_eq_integral_Ioi] at heq

/-- **Equation `\label{eq:41}` (complex, closed interval):** for $r > 1$ and $1 + r z \in
\mathbb{C} \setminus (-\infty, 0]$,
$f_r(z) = 1 + \int_{[1/r, \infty)} \frac{\omega_r(t)}{z + t}\, dt$. -/
theorem bergFn_eq_41_Ici {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : 1 + (r : ℂ) * z ∈ Complex.slitPlane) :
    bergFn r z = 1 + ∫ t in Ici r⁻¹, (bergOmega r t : ℂ) / (z + (t : ℂ)) := by
  rw [integral_Ici_eq_integral_Ioi, bergFn_eq_41 hr hz]

/-- **Equation `\label{eq:41}` (real form):** for $r > 1$ and $x > -1/r$,
$f_r(x) = 1 + \int_{1/r}^\infty \frac{\omega_r(t)}{x + t}\, dt$. -/
theorem bergFnReal_eq_41 {r x : ℝ} (hr : 1 < r) (hx : -r⁻¹ < x) :
    bergFnReal r x = 1 + ∫ t in Ioi r⁻¹, bergOmega r t / (x + t) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have heq := bergFn_eq_41 hr (by
    have hm := mul_lt_mul_of_pos_left hx hr0; rw [mul_neg, mul_inv_cancel₀ hr0.ne'] at hm
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith))
  rw [bergFn_ofReal hr0
      (lt_of_le_of_lt (max_le (by linarith [inv_lt_one_of_one_lt₀ hr]) le_rfl) hx),
    show ∫ t in Ioi r⁻¹, (bergOmega r t : ℂ) / ((x : ℂ) + (t : ℂ)) =
        ((∫ t in Ioi r⁻¹, bergOmega r t / (x + t) : ℝ) : ℂ) by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm
        ((integrableOn_bergOmega_div_add hr hx).mono_set Ioi_subset_Ici_self),
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_inj] at heq
  exact heq

/-- **Equation `\label{eq:42}`:** for $r > 1$, $\int_{1/r}^\infty \frac{\omega_r(t)}{t}\, dt
= r - 1$. -/
theorem integral_bergOmega_div {r : ℝ} (hr : 1 < r) :
    ∫ t in Ioi r⁻¹, bergOmega r t / t = r - 1 := by
  have h0 := bergFnReal_eq_41 hr (by linarith [inv_pos.mpr (zero_lt_one.trans hr)] : -r⁻¹ < 0)
  rw [bergFnReal_zero] at h0
  simpa using (by linarith : ∫ t in Ioi r⁻¹, bergOmega r t / (0 + t) = r - 1)

/-- **Equation `\label{eq:42}` (closed interval):** for $r > 1$,
$\int_{[1/r, \infty)} \frac{\omega_r(t)}{t}\, dt = r - 1$. -/
theorem integral_bergOmega_div_Ici {r : ℝ} (hr : 1 < r) :
    ∫ t in Ici r⁻¹, bergOmega r t / t = r - 1 := by
  rw [integral_Ici_eq_integral_Ioi, integral_bergOmega_div hr]

/-! ### Monotonicity, convexity, pole limit, `eq:2cor2`, and `thm:Rem2` -/

private lemma bergOmega_pos_of_Ioo {r t : ℝ} (hr : 1 < r) (ht1 : r⁻¹ < t) (ht2 : t < 1) :
    0 < bergOmega r t := by
  rw [bergOmega_of_Ico ht1.le ht2]
  exact div_pos_of_neg_of_neg (by norm_num)
    (Real.log_neg (sub_pos.mpr ht2) (by linarith [inv_pos.mpr (zero_lt_one.trans hr)]))

private lemma setIntegral_Ioi_inv_pos_of_nonneg {r : ℝ} (hr : 1 < r) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi r⁻¹)) (hf_nn : ∀ t ∈ Ioi r⁻¹, 0 ≤ f t)
    (hf_pos : ∀ t ∈ Ioo r⁻¹ 1, 0 < f t) : 0 < ∫ t in Ioi r⁻¹, f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn) hf_int]
  exact lt_of_lt_of_le (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)))
    (measure_mono fun t ht ↦ ⟨(hf_pos t ht).ne', ht.1⟩)

/-- For $r > 1$, `bergFnReal r` is strictly decreasing on $(-1/r, \infty)$. -/
theorem strictAntiOn_bergFnReal {r : ℝ} (hr : 1 < r) :
    StrictAntiOn (bergFnReal r) (Ioi (-r⁻¹)) := by
  intro x hx y hy hxy; rw [← sub_pos]
  have hint_x := (integrableOn_bergOmega_div_add hr (mem_Ioi.mp hx)).mono_set Ioi_subset_Ici_self
  have hint_y := (integrableOn_bergOmega_div_add hr (mem_Ioi.mp hy)).mono_set Ioi_subset_Ici_self
  rw [bergFnReal_eq_41 hr (mem_Ioi.mp hx), bergFnReal_eq_41 hr (mem_Ioi.mp hy),
    show 1 + (∫ t in Ioi r⁻¹, bergOmega r t / (x + t)) -
      (1 + ∫ t in Ioi r⁻¹, bergOmega r t / (y + t)) =
      ∫ t in Ioi r⁻¹, (bergOmega r t / (x + t) - bergOmega r t / (y + t)) by
      rw [integral_sub hint_x hint_y]; ring]
  exact setIntegral_Ioi_inv_pos_of_nonneg hr (hint_x.sub hint_y)
    (fun t (ht : r⁻¹ < t) ↦ sub_nonneg.mpr (div_le_div_of_nonneg_left (bergOmega_nonneg hr)
      (by linarith [mem_Ioi.mp hx]) (by linarith)))
    (fun t ht ↦ sub_pos.mpr (div_lt_div_of_pos_left (bergOmega_pos_of_Ioo hr ht.1 ht.2)
      (by linarith [mem_Ioi.mp hx, ht.1]) (by linarith)))

/-- For $r > 1$, `bergFnReal r` is strictly convex on $(-1/r, \infty)$. -/
theorem strictConvexOn_bergFnReal {r : ℝ} (hr : 1 < r) :
    StrictConvexOn ℝ (Ioi (-r⁻¹)) (bergFnReal r) := by
  refine ⟨convex_Ioi (-r⁻¹), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hconv : a * x + b * y ∈ Ioi (-r⁻¹) := (convex_Ioi (-r⁻¹)) hx hy ha.le hb.le hab
  have hint_x := (integrableOn_bergOmega_div_add hr (mem_Ioi.mp hx)).mono_set Ioi_subset_Ici_self
  have hint_y := (integrableOn_bergOmega_div_add hr (mem_Ioi.mp hy)).mono_set Ioi_subset_Ici_self
  have hint_c :=
    (integrableOn_bergOmega_div_add hr (mem_Ioi.mp hconv)).mono_set Ioi_subset_Ici_self
  have hint_xy : IntegrableOn (fun t : ℝ ↦
      a * (bergOmega r t / (x + t)) + b * (bergOmega r t / (y + t))) (Ioi r⁻¹) :=
    (hint_x.const_mul a).add (hint_y.const_mul b)
  have hb1 : b = 1 - a := by linarith
  have hid : ∀ {t s : ℝ}, 0 < x + t → 0 < y + t → 0 < a * x + b * y + t →
      a * (s / (x + t)) + b * (s / (y + t)) - s / (a * x + b * y + t) =
        s * (a * b * (x - y) ^ 2) / ((x + t) * (y + t) * (a * x + b * y + t)) :=
    fun hxt hyt hct ↦ by subst hb1; field_simp [hxt.ne', hyt.ne', hct.ne']; ring
  rw [← sub_pos, show (a • bergFnReal r x + b • bergFnReal r y) - bergFnReal r (a • x + b • y) =
      ∫ t in Ioi r⁻¹, (a * (bergOmega r t / (x + t)) + b * (bergOmega r t / (y + t)) -
        bergOmega r t / (a * x + b * y + t)) by
    rw [integral_sub hint_xy hint_c, integral_add (hint_x.const_mul a) (hint_y.const_mul b),
      integral_const_mul, integral_const_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, bergFnReal_eq_41 hr (mem_Ioi.mp hx), bergFnReal_eq_41 hr (mem_Ioi.mp hy),
      bergFnReal_eq_41 hr (mem_Ioi.mp hconv)]; subst hb1; ring]
  refine setIntegral_Ioi_inv_pos_of_nonneg hr (hint_xy.sub hint_c)
    (fun t (ht : r⁻¹ < t) ↦ by
      rw [hid (by linarith [mem_Ioi.mp hx]) (by linarith [mem_Ioi.mp hy])
        (by linarith [mem_Ioi.mp hconv])]
      exact div_nonneg (mul_nonneg (bergOmega_nonneg hr)
        (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (by linarith [mem_Ioi.mp hx]) (by linarith [mem_Ioi.mp hy]))
          (by linarith [mem_Ioi.mp hconv])))
    (fun t ht ↦ by
      have hom := bergOmega_pos_of_Ioo hr ht.1 ht.2
      have hxy2 : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
      have hxt : 0 < x + t := by linarith [mem_Ioi.mp hx, ht.1]
      have hyt : 0 < y + t := by linarith [mem_Ioi.mp hy, ht.1]
      have hct : 0 < a * x + b * y + t := by linarith [mem_Ioi.mp hconv, ht.1]
      rw [hid hxt hyt hct]
      positivity)

/-- For $r > 1$, $\lim_{x \to (-1/r)^+} f_r(x) = +\infty$. -/
theorem tendsto_bergFnReal_nhdsGT_neg_inv {r : ℝ} (hr : 1 < r) :
    Tendsto (bergFnReal r) (𝓝[>] (-r⁻¹)) atTop := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hsub : Tendsto (fun x : ℝ ↦ 1 + r * x) (𝓝[>] (-r⁻¹)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      rw [show (0 : ℝ) = 1 + r * (-r⁻¹) by field_simp [hr0.ne']; ring]
      exact (by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 + r * x) (-r⁻¹)).tendsto.mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with x (hx : -r⁻¹ < x)
         have := mul_lt_mul_of_pos_left hx hr0; rw [mul_neg, mul_inv_cancel₀ hr0.ne'] at this
         exact mem_Ioi.mpr (by linarith)⟩
  have hden_pos : 0 < -Real.log (1 - r⁻¹) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr))
      (by linarith [inv_pos.mpr hr0]))
  have hden_lim : Tendsto (fun x : ℝ ↦ (-Real.log (1 + x))⁻¹) (𝓝[>] (-r⁻¹))
      (𝓝 ((-Real.log (1 - r⁻¹))⁻¹)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (-Real.log (1 + x))⁻¹) (-r⁻¹) :=
      ((Real.continuousAt_log (by linarith [inv_lt_one_of_one_lt₀ hr])).comp
        (by fun_prop)).neg.inv₀ (by simpa [sub_eq_add_neg] using hden_pos.ne')
    simpa [sub_eq_add_neg] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-r⁻¹)))
  refine ((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)).atTop_mul_pos
    (inv_pos.mpr hden_pos) hden_lim).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (neg_lt_zero.mpr (inv_pos.mpr hr0))] with x hx
  dsimp only [Function.comp_apply]; rw [bergFnReal_of_ne_zero r hx.2.ne]; ring

/-- For $r > 1$ and $z \in \mathbb{H}$, $\mathrm{Im}\,f_r(z) < 0$. -/
theorem im_bergFn_neg {r : ℝ} (hr : 1 < r) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : (bergFn r z).im < 0 := by
  have hr0 : 0 < r := zero_lt_one.trans hr; have hz_im : 0 < z.im := hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_im
  have heq : bergFn r z = (bergFn r⁻¹ ((r : ℂ) * z))⁻¹ := by
    rw [bergFn_of_ne_zero r hz0, bergFn_of_ne_zero r⁻¹
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hz0), inv_div]
    congr 1; rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne',
      Complex.ofReal_one, one_mul]
  have him := im_bergFn_pos (inv_pos.mpr hr0) (inv_lt_one_of_one_lt₀ hr)
    (show (0 : ℝ) < ((r : ℂ) * z).im by simpa using mul_pos hr0 hz_im)
  rw [heq, Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr him)
    (Complex.normSq_pos.mpr fun h ↦ by simp [h] at him)

/-- **Upper-half-plane argument inequality (`eq:2cor2`):** for $r > 1$ and $z \in \mathbb{H}$,
$\log|1 + z|\, \mathrm{Arg}(1 + r z) < \log|1 + r z|\, \mathrm{Arg}(1 + z)$. -/
theorem bergFn_2cor2 {r : ℝ} (hr : 1 < r) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Real.log ‖1 + z‖ * Complex.arg (1 + (r : ℂ) * z) <
      Real.log ‖1 + (r : ℂ) * z‖ * Complex.arg (1 + z) := by
  have him_neg := im_bergFn_neg hr hz; rw [im_bergFn_eq hz] at him_neg; by_contra! hle
  have := div_nonneg (sub_nonneg.mpr hle)
    (by positivity : 0 ≤ Real.log ‖1 + z‖ ^ 2 + Complex.arg (1 + z) ^ 2)
  linarith

/-! ### Scaling invariance and logarithmic ratios (`thm:Rem2`) -/

/-- **Remark (`thm:Rem2`, CBF scaling):** CBF is closed under positive argument scaling. -/
theorem isCompleteBernsteinFunction_comp_const_mul {f : ℝ → ℝ}
    (hf : TauCeti.IsCompleteBernsteinFunction f) {c : ℝ} (hc : 0 < c) :
    TauCeti.IsCompleteBernsteinFunction (fun x ↦ f (c * x)) := hf.comp_const_mul hc.le

/-- **Remark (`thm:Rem2`, Stieltjes scaling):** Stieltjes class is closed under positive scaling. -/
theorem isStieltjesFunction_comp_const_mul {f : ℝ → ℝ}
    (hf : TauCeti.IsStieltjesFunction f) {c : ℝ} (hc : 0 < c) :
    TauCeti.IsStieltjesFunction (fun x ↦ f (c * x)) := hf.comp_const_mul hc

/-- Complex scaling (`thm:Rem2`): $f_{a/b}(b z) = \mathrm{Log}(1+a z)/\mathrm{Log}(1+b z)$. -/
theorem bergFn_div_mul_eq_log_div_log {a b : ℝ} (hb : b ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    bergFn (a / b) ((b : ℂ) * z) =
      Complex.log (1 + (a : ℂ) * z) / Complex.log (1 + (b : ℂ) * z) := by
  rw [bergFn_of_ne_zero (a / b) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb) hz),
    Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb)]

/-- Real scaling (`thm:Rem2`): $f_{a/b}(b x) = \log(1+a x)/\log(1+b x)$ for $b, x \neq 0$. -/
theorem bergFnReal_div_mul_eq_log_div_log {a b x : ℝ} (hb : b ≠ 0) (hx : x ≠ 0) :
    bergFnReal (a / b) (b * x) = Real.log (1 + a * x) / Real.log (1 + b * x) := by
  rw [bergFnReal_of_ne_zero (a / b) (mul_ne_zero hb hx), ← mul_assoc, div_mul_cancel₀ _ hb]

/-- **Remark (`thm:Rem2`, CBF quotient):** for $0 < a < b$, $x \mapsto f_{a/b}(b x)$ is CBF. -/
theorem isCompleteBernsteinFunction_log_div_log {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    TauCeti.IsCompleteBernsteinFunction (fun x ↦ bergFnReal (a / b) (b * x)) :=
  (isCompleteBernsteinFunction_bergFnReal (div_pos ha (ha.trans hab)).le
    ((div_lt_one (ha.trans hab)).mpr hab).le).comp_const_mul (ha.trans hab).le

/-- **Remark (`thm:Rem2`, CBF `if` form):** for $0 < a < b$, the continuous extension of
$\log(1 + a x) / \log(1 + b x)$ by $a / b$ at $x = 0$ is complete Bernstein. -/
theorem isCompleteBernsteinFunction_log_div_log_ite {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    TauCeti.IsCompleteBernsteinFunction
      (fun x ↦ if x = 0 then a / b else Real.log (1 + a * x) / Real.log (1 + b * x)) := by
  refine (isCompleteBernsteinFunction_log_div_log ha hab).congr fun x _ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx <;>
    simp [*, bergFnReal_div_mul_eq_log_div_log (ha.trans hab).ne']

/-- **Remark (`thm:Rem2`, Stieltjes quotient):** for $0 < a < b$, $x \mapsto f_{b/a}(a x)$
is Stieltjes. -/
theorem isStieltjesFunction_log_div_log {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    TauCeti.IsStieltjesFunction (fun x ↦ bergFnReal (b / a) (a * x)) :=
  (isStieltjesFunction_bergFnReal ((one_lt_div ha).mpr hab).le).comp_const_mul ha

/-- **Remark (`thm:Rem2`, Stieltjes ratio on $(0, \infty)$):** for $0 < a < b$,
$x \mapsto \log(1 + b x) / \log(1 + a x)$ is Stieltjes. -/
theorem isStieltjesFunction_log_div_log_ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    TauCeti.IsStieltjesFunction (fun x ↦ Real.log (1 + b * x) / Real.log (1 + a * x)) :=
  (isStieltjesFunction_log_div_log ha hab).congr fun _ hx ↦
    (bergFnReal_div_mul_eq_log_div_log ha.ne' (mem_Ioi.mp hx).ne').symm


end Papers.arxiv_2402_08378

end

end
