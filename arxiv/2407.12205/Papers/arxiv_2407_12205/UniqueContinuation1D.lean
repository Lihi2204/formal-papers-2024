module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_12205.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2407_12205.CarlemanEstimate1D
import Papers.arxiv_2407_12205.CarlemanMollifier1D

/-!
# One-Dimensional Unique Continuation from Cauchy Data at `x = 0`

Assembles the decoupled `L²` Carleman estimate (`CarlemanEstimate1D`) with time mollification
and quintic Hermite cutoffs (`CarlemanMollifier1D`) to prove one-dimensional unique continuation
for `N × N` linear evolution systems `σ ∂_t w - ∂_x^2 w + Q(x) w = 0` (`σ : ℂ`,
`Q ∈ C⁰([0, ℓ])`) with zero Cauchy data `w(t, 0) = ∂_x w(t, 0) = 0` on `(0, T)`.

## Main declarations

* `Papers.«arxiv-2407.12205».unique_continuation_1d`: 1D unique continuation for `N × N` systems.
* `Papers.«arxiv-2407.12205».scalar_unique_continuation_1d`: scalar specialization (`N = 1`).
* `Papers.«arxiv-2407.12205».unique_continuation_1d_jointly_nonvacuous`,
  `scalar_neumann_nonvanishing_witness`: joint non-vacuity and boundary-condition necessity checks.

## Source correspondence

* `main.tex` (Section 1, lines 393–396; Section 2, lines
  957–962; Section 3, lines 1303–1305): 1D unique continuation for `L_Q` from zero Cauchy data at
  `x = 0`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology

/-! ### 1. Exponential Conjugation, Cutoff Assembly, and Unique Continuation -/

section UniqueContinuation

private lemma carleman_l2_estimate_exp {N : ℕ} {σ : ℂ} {a b ℓ ε t₀ s : ℝ}
    (hab : a ≤ b) (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s)
    {v vt vx vxx vtx : ℝ → ℝ → (Fin N → ℂ)}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ Icc 0 ℓ))
    (hvt_cont : ContinuousOn (Function.uncurry vt) (Icc a b ×ˢ Icc 0 ℓ))
    (hvx_cont : ContinuousOn (Function.uncurry vx) (Icc a b ×ˢ Icc 0 ℓ))
    (hvxx_cont : ContinuousOn (Function.uncurry vxx) (Icc a b ×ˢ Icc 0 ℓ))
    (hvtx_cont : ContinuousOn (Function.uncurry vtx) (Icc a b ×ˢ Icc 0 ℓ))
    (hv_t : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ v τ x) (vt t x) (Icc a b) t)
    (hvx_t : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ vx τ x) (vtx t x) (Icc a b) t)
    (hv_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ, HasDerivWithinAt (fun y ↦ v t y) (vx t x) (Icc 0 ℓ) x)
    (hvx_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ, HasDerivWithinAt (fun y ↦ vx t y) (vxx t x) (Icc 0 ℓ) x)
    (hvt_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ, HasDerivWithinAt (fun y ↦ vt t y) (vtx t x) (Icc 0 ℓ) x)
    (hb_t : ∀ x ∈ Icc 0 ℓ, v a x = 0 ∧ vx a x = 0 ∧ v b x = 0 ∧ vx b x = 0)
    (hb_x : ∀ t ∈ Icc a b,
      v t 0 = 0 ∧ vx t 0 = 0 ∧ vt t 0 = 0 ∧ v t ℓ = 0 ∧ vx t ℓ = 0 ∧ vt t ℓ = 0) :
    (32 * s ^ 3 - 2 * ε * Complex.normSq σ * s) *
        ∫ t in a..b, ∫ x in 0..ℓ, Real.exp (2 * s * carlemanPhi t₀ ℓ ε t x) * l2NormSq (v t x) ≤
      ∫ t in a..b, ∫ x in 0..ℓ,
        Real.exp (2 * s * carlemanPhi t₀ ℓ ε t x) * l2NormSq (σ • vt t x - vxx t x) := by
  let E : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (s * carlemanPhi t₀ ℓ ε t x)
  let z : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦ E t x • v t x
  let zt : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦ (s * phiT ε t₀ t) • z t x + E t x • vt t x
  let zx : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦ (s * phiX ℓ x) • z t x + E t x • vx t x
  let zxx : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦
    (s ^ 2 * phiX ℓ x ^ 2 + 2 * s) • z t x + (2 * s * phiX ℓ x * E t x) • vx t x + E t x • vxx t x
  let ztx : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦
    (s ^ 2 * phiT ε t₀ t * phiX ℓ x) • z t x + (s * phiX ℓ x * E t x) • vt t x +
      (s * phiT ε t₀ t * E t x) • vx t x + E t x • vtx t x
  have hE_cont : Continuous (Function.uncurry E) := continuous_exp_mul_carlemanPhi t₀ ℓ ε s
  have hphiT_cont : Continuous (fun p : ℝ × ℝ ↦ phiT ε t₀ p.1) := by
    simp only [phiT_apply]
    exact continuous_const.mul (continuous_fst.sub continuous_const)
  have hphiX_cont : Continuous (fun p : ℝ × ℝ ↦ phiX ℓ p.2) := by
    simp only [phiX_apply]
    exact continuous_const.mul ((continuous_const.sub continuous_snd).add continuous_const)
  have hz_cont : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ Icc 0 ℓ) :=
    hE_cont.continuousOn.smul hv_cont
  have hzt_cont : ContinuousOn (Function.uncurry zt) (Icc a b ×ˢ Icc 0 ℓ) :=
    ((continuous_const.mul hphiT_cont).continuousOn.smul hz_cont).add
      (hE_cont.continuousOn.smul hvt_cont)
  have hzx_cont : ContinuousOn (Function.uncurry zx) (Icc a b ×ˢ Icc 0 ℓ) :=
    ((continuous_const.mul hphiX_cont).continuousOn.smul hz_cont).add
      (hE_cont.continuousOn.smul hvx_cont)
  have hzxx_cont : ContinuousOn (Function.uncurry zxx) (Icc a b ×ˢ Icc 0 ℓ) :=
    ((((continuous_const.mul (hphiX_cont.pow 2)).add
      continuous_const).continuousOn.smul hz_cont).add
      (((continuous_const.mul hphiX_cont).mul hE_cont).continuousOn.smul hvx_cont)).add
      (hE_cont.continuousOn.smul hvxx_cont)
  have hztx_cont : ContinuousOn (Function.uncurry ztx) (Icc a b ×ˢ Icc 0 ℓ) :=
    (((((continuous_const.mul hphiT_cont).mul hphiX_cont).continuousOn.smul hz_cont).add
      (((continuous_const.mul hphiX_cont).mul hE_cont).continuousOn.smul hvt_cont)).add
      (((continuous_const.mul hphiT_cont).mul hE_cont).continuousOn.smul hvx_cont)).add
      (hE_cont.continuousOn.smul hvtx_cont)
  have hE_t : ∀ x t, HasDerivWithinAt (fun τ ↦ E τ x) ((s * phiT ε t₀ t) * E t x) (Icc a b) t :=
    fun x t ↦ by
      have hd := ((carlemanPhi_hasDerivAt_t t₀ ℓ ε t x).const_mul s).exp.hasDerivWithinAt
        (s := Icc a b)
      convert hd using 1; ring
  have hE_x : ∀ t x, HasDerivWithinAt (fun y ↦ E t y) ((s * phiX ℓ x) * E t x) (Icc 0 ℓ) x :=
    fun t x ↦ by
      have hd := ((carlemanPhi_hasDerivAt_x t₀ ℓ ε t x).const_mul s).exp.hasDerivWithinAt
        (s := Icc 0 ℓ)
      convert hd using 1; ring
  have hz_t : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ z τ x) (zt t x) (Icc a b) t := fun x hx t ht ↦ by
    convert (hE_t x t).smul (hv_t x hx t ht) using 1
    ext i; simp only [z, zt, Pi.add_apply, Pi.smul_apply, Complex.real_smul]; push_cast; ring
  have hz_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ z t y) (zx t x) (Icc 0 ℓ) x := fun t ht x hx ↦ by
    convert (hE_x t x).smul (hv_x t ht x hx) using 1
    ext i; simp only [z, zx, Pi.add_apply, Pi.smul_apply, Complex.real_smul]; push_cast; ring
  have hzx_t : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ zx τ x) (ztx t x) (Icc a b) t := fun x hx t ht ↦ by
    have h1 := ((hasDerivWithinAt_const t (Icc a b) (s * phiX ℓ x)).smul (hz_t x hx t ht)).add
      ((hE_t x t).smul (hvx_t x hx t ht))
    convert h1 using 1
    ext i; simp only [zt, ztx, z, Pi.add_apply, Pi.smul_apply, Complex.real_smul]; push_cast; ring
  have hzx_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ zx t y) (zxx t x) (Icc 0 ℓ) x := fun t ht x hx ↦ by
    have hsx : HasDerivWithinAt (fun y ↦ s * phiX ℓ y) (2 * s) (Icc 0 ℓ) x := by
      have hd := ((phiX_hasDerivAt ℓ x).hasDerivWithinAt (s := Icc 0 ℓ)).const_mul s
      convert hd using 1; ring
    have h1 := (hsx.smul (hz_x t ht x hx)).add ((hE_x t x).smul (hvx_x t ht x hx))
    convert h1 using 1
    ext i; simp only [zx, zxx, z, Pi.add_apply, Pi.smul_apply, Complex.real_smul]; push_cast; ring
  have hzt_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ zt t y) (ztx t x) (Icc 0 ℓ) x := fun t ht x hx ↦ by
    have h1 := ((hasDerivWithinAt_const x (Icc 0 ℓ) (s * phiT ε t₀ t)).smul (hz_x t ht x hx)).add
      ((hE_x t x).smul (hvt_x t ht x hx))
    convert h1 using 1
    ext i; simp only [zx, ztx, z, Pi.add_apply, Pi.smul_apply, Complex.real_smul]; push_cast; ring
  have hz_bt : ∀ x ∈ Icc 0 ℓ, z a x = 0 ∧ zx a x = 0 ∧ z b x = 0 ∧ zx b x = 0 := fun x hx ↦ by
    rcases hb_t x hx with ⟨ha, hxa, hb, hxb⟩
    refine ⟨by simp [z, ha], by simp [zx, z, ha, hxa], by simp [z, hb], by simp [zx, z, hb, hxb]⟩
  have hz_bx : ∀ t ∈ Icc a b,
      z t 0 = 0 ∧ zx t 0 = 0 ∧ zt t 0 = 0 ∧ z t ℓ = 0 ∧ zx t ℓ = 0 ∧ zt t ℓ = 0 := fun t ht ↦ by
    rcases hb_x t ht with ⟨h0, hx0, ht0, hL, hxL, htL⟩
    refine ⟨by simp [z, h0], by simp [zx, z, h0, hx0], by simp [zt, z, h0, ht0],
      by simp [z, hL], by simp [zx, z, hL, hxL], by simp [zt, z, hL, htL]⟩
  have hest := carleman_l2_estimate (σ := σ) (ε := ε) (t₀ := t₀) hab hℓ hs hz_cont hzt_cont
    hzx_cont hzxx_cont hztx_cont hz_t hzx_t hz_x hzx_x hzt_x hz_bt hz_bx
  have hnorm_z : ∀ t x, l2NormSq (z t x) =
      Real.exp (2 * s * carlemanPhi t₀ ℓ ε t x) * l2NormSq (v t x) := fun t x ↦ by
    simp only [z, l2NormSq_smul, E, sq, ← Real.exp_add]
    congr 2; ring
  have hnorm_op : ∀ t x,
      l2NormSq (carlemanS σ ℓ ε t₀ s z zt zxx t x + carlemanA σ ℓ ε t₀ s z zt zx t x) =
        Real.exp (2 * s * carlemanPhi t₀ ℓ ε t x) * l2NormSq (σ • vt t x - vxx t x) := by
    intro t x
    have hconj : carlemanS σ ℓ ε t₀ s z zt zxx t x + carlemanA σ ℓ ε t₀ s z zt zx t x =
        E t x • (σ • vt t x - vxx t x) := by
      ext i
      simp only [carlemanS_apply, carlemanA_apply, z, zt, zx, zxx, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      conv_rhs => rw [← Complex.re_add_im σ]
      push_cast; ring
    rw [hconj, l2NormSq_smul]
    simp only [E, sq, ← Real.exp_add]
    congr 2; ring
  simp_rw [hnorm_z, hnorm_op] at hest
  exact hest

private lemma intervalIntegral_subinterval_le {p q r s : ℝ}
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc p s)) (hnn : ∀ x ∈ Icc p s, 0 ≤ f x) :
    ∫ x in q..r, f x ≤ ∫ x in p..s, f x := by
  have hi1 := (hf.mono (Icc_subset_Icc_right (hqr.trans hrs))).intervalIntegrable_of_Icc
    (μ := volume) hpq
  have hi2 := (hf.mono (Icc_subset_Icc hpq hrs)).intervalIntegrable_of_Icc (μ := volume) hqr
  have hi3 := (hf.mono (Icc_subset_Icc_left (hpq.trans hqr))).intervalIntegrable_of_Icc
    (μ := volume) hrs
  have h1 : 0 ≤ ∫ x in p..q, f x :=
    intervalIntegral.integral_nonneg hpq fun x hx ↦ hnn x ⟨hx.1, hx.2.trans (hqr.trans hrs)⟩
  have h3 : 0 ≤ ∫ x in r..s, f x :=
    intervalIntegral.integral_nonneg hrs fun x hx ↦ hnn x ⟨(hpq.trans hqr).trans hx.1, hx.2⟩
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
  linarith

private lemma doubleIntegral_subbox_le {a a' b' b c c' d' d : ℝ}
    (haa' : a ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b)
    (hcc' : c ≤ c') (hc'd' : c' ≤ d') (hd'd : d' ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    (hnn : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, 0 ≤ F t x) :
    ∫ t in a'..b', ∫ x in c'..d', F t x ≤ ∫ t in a..b, ∫ x in c..d, F t x := by
  have hinner : ∫ t in a'..b', ∫ x in c'..d', F t x ≤ ∫ t in a'..b', ∫ x in c..d, F t x := by
    have hF_sub : ContinuousOn (Function.uncurry F) (Icc a' b' ×ˢ Icc c' d') :=
      hF.mono (prod_mono (Icc_subset_Icc haa' hb'b) (Icc_subset_Icc hcc' hd'd))
    have hF_x : ContinuousOn (Function.uncurry F) (Icc a' b' ×ˢ Icc c d) :=
      hF.mono (prod_mono (Icc_subset_Icc haa' hb'b) Subset.rfl)
    refine intervalIntegral.integral_mono_on ha'b'
      ((continuousOn_intervalIntegral_box hc'd' hF_sub).intervalIntegrable_of_Icc ha'b')
      ((continuousOn_intervalIntegral_box (hcc'.trans (hc'd'.trans hd'd))
        hF_x).intervalIntegrable_of_Icc ha'b') fun t ht ↦ ?_
    exact intervalIntegral_subinterval_le hcc' hc'd' hd'd
      (continuousOn_slice_x hF ⟨haa'.trans ht.1, ht.2.trans hb'b⟩)
      (hnn t ⟨haa'.trans ht.1, ht.2.trans hb'b⟩)
  have houter : ∫ t in a'..b', ∫ x in c..d, F t x ≤ ∫ t in a..b, ∫ x in c..d, F t x := by
    have hcd : c ≤ d := hcc'.trans (hc'd'.trans hd'd)
    refine intervalIntegral_subinterval_le haa' ha'b' hb'b
      (continuousOn_intervalIntegral_box hcd hF) fun t ht ↦ ?_
    exact intervalIntegral.integral_nonneg hcd fun x hx ↦ hnn t ht x hx
  exact hinner.trans houter

private lemma doubleIntegral_pos_of_pos_at {a b c d t₀ x₀ : ℝ} (hab : a < b) (hcd : c < d)
    (ht₀ : t₀ ∈ Icc a b) (hx₀ : x₀ ∈ Icc c d) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    (hnn : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, 0 ≤ F t x) (hpos : 0 < F t₀ x₀) :
    0 < ∫ t in a..b, ∫ x in c..d, F t x := by
  have hinner_pos : 0 < ∫ x in c..d, F t₀ x :=
    intervalIntegral.integral_pos hcd (continuousOn_slice_x hF ht₀)
      (fun x hx ↦ hnn t₀ ht₀ x (Ioc_subset_Icc_self hx)) ⟨x₀, hx₀, hpos⟩
  exact intervalIntegral.integral_pos hab (continuousOn_intervalIntegral_box hcd.le hF)
    (fun t ht ↦ intervalIntegral.integral_nonneg hcd.le (hnn t (Ioc_subset_Icc_self ht)))
    ⟨t₀, ht₀, hinner_pos⟩

private lemma carlemanPhi_le_cutoff_outer {t₀ ℓ d ℓ₁ ε t x : ℝ} (hd : 0 < d)
    (hε : ε = 4 * (ℓ + 1) ^ 2 / d ^ 2) (hε_pos : 0 < ε) (hx : x ∈ Icc 0 ℓ)
    (hnot : ¬(|t - t₀| ≤ d / 2 ∧ x ≤ ℓ₁)) :
    carlemanPhi t₀ ℓ ε t x ≤ (ℓ - ℓ₁ + 1) ^ 2 := by
  rcases not_and_or.mp hnot with ht_out | hx_out
  · have ht_gt : d / 2 < |t - t₀| := lt_of_not_ge ht_out
    have hsq_t : (d / 2) ^ 2 ≤ (t - t₀) ^ 2 := by
      nlinarith [sq_abs (t - t₀), abs_nonneg (t - t₀)]
    have hεt : (ℓ + 1) ^ 2 ≤ ε * (t - t₀) ^ 2 := by
      calc (ℓ + 1) ^ 2 = ε * (d / 2) ^ 2 := by rw [hε]; field_simp [hd.ne']; ring
        _ ≤ ε * (t - t₀) ^ 2 := mul_le_mul_of_nonneg_left hsq_t hε_pos.le
    have hsq_x : (ℓ - x + 1) ^ 2 ≤ (ℓ + 1) ^ 2 := by
      have h1 : 0 ≤ ℓ - x + 1 := by linarith [hx.2]
      nlinarith [hx.1]
    have hclo : 0 ≤ (ℓ - ℓ₁ + 1) ^ 2 := sq_nonneg _
    rw [carlemanPhi_def]; linarith
  · have hx_gt : ℓ₁ < x := lt_of_not_ge hx_out
    have h1 : 1 ≤ ℓ - x + 1 := by linarith [hx.2]
    have h2 : ℓ - x + 1 < ℓ - ℓ₁ + 1 := by linarith
    have hsq_x : (ℓ - x + 1) ^ 2 ≤ (ℓ - ℓ₁ + 1) ^ 2 := by nlinarith
    have ht_nn : 0 ≤ ε * (t - t₀) ^ 2 := mul_nonneg hε_pos.le (sq_nonneg _)
    rw [carlemanPhi_def]; linarith

private lemma exp_decay_integral_zero {c_lo c_hi I_small I_res S₀ : ℝ}
    (hc : c_lo < c_hi) (hsmall : 0 ≤ I_small) (hres : 0 ≤ I_res)
    (hbound : ∀ s : ℝ, max 1 S₀ ≤ s →
      Real.exp (2 * s * c_hi) * I_small ≤ 2 * Real.exp (2 * s * c_lo) * I_res) :
    I_small = 0 := by
  by_contra hne
  have hpos : 0 < I_small := lt_of_le_of_ne hsmall (Ne.symm hne)
  let s := max (max 1 S₀) ((I_res + 1) / (I_small * (c_hi - c_lo)))
  have hs_ge : max 1 S₀ ≤ s := le_max_left _ _
  have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hs_ge
  have hb := hbound s hs_ge
  have hmul_exp : Real.exp (2 * s * c_lo) * Real.exp (-2 * s * c_hi) =
      Real.exp (-(2 * s * (c_hi - c_lo))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_inv : Real.exp (-(2 * s * (c_hi - c_lo))) ≤ 1 / (2 * s * (c_hi - c_lo)) := by
    have hy : 0 < 2 * s * (c_hi - c_lo) := by positivity
    have hadd := Real.add_one_le_exp (2 * s * (c_hi - c_lo))
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hy (by linarith)
  have hdiv : I_small ≤ 2 * Real.exp (-(2 * s * (c_hi - c_lo))) * I_res := by
    have h1 := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-2 * s * c_hi)).le
    have h2 : Real.exp (2 * s * c_hi) * I_small * Real.exp (-2 * s * c_hi) = I_small := by
      rw [mul_assoc, mul_comm I_small, ← mul_assoc, ← Real.exp_add]; simp
    have h3 : 2 * Real.exp (2 * s * c_lo) * I_res * Real.exp (-2 * s * c_hi) =
        2 * Real.exp (-(2 * s * (c_hi - c_lo))) * I_res := by
      calc 2 * Real.exp (2 * s * c_lo) * I_res * Real.exp (-2 * s * c_hi)
          = 2 * (Real.exp (2 * s * c_lo) * Real.exp (-2 * s * c_hi)) * I_res := by ring
        _ = 2 * Real.exp (-(2 * s * (c_hi - c_lo))) * I_res := by rw [hmul_exp]
    linarith
  have hle1 : I_small ≤ 2 * (1 / (2 * s * (c_hi - c_lo))) * I_res :=
    hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_inv (by norm_num)) hres)
  have hle2 : 2 * (1 / (2 * s * (c_hi - c_lo))) * I_res = I_res / (s * (c_hi - c_lo)) := by
    field_simp [hs_pos.ne', (sub_pos.mpr hc).ne']
  have hs_big : (I_res + 1) / (I_small * (c_hi - c_lo)) ≤ s := le_max_right _ _
  have hlt : I_res / (s * (c_hi - c_lo)) < I_small := by
    rw [div_lt_iff₀ (mul_pos hs_pos (sub_pos.mpr hc))]
    have hmul : I_res + 1 ≤ I_small * (s * (c_hi - c_lo)) := by
      have := (div_le_iff₀ (mul_pos hpos (sub_pos.mpr hc))).mp hs_big
      linarith
    linarith
  linarith

private lemma cutoff_carleman_exp_bound {N : ℕ} {σ : ℂ}
    {t₀ ℓ x₀ d ℓ₁ ε c_lo c_hi r C_Q s : ℝ}
    (hℓ : 0 < ℓ) (hd : 0 < d) (hx₀ : x₀ ∈ Ioo 0 ℓ)
    (hε : 0 < ε) (hε_eq : ε = 4 * (ℓ + 1) ^ 2 / d ^ 2) (hc_lo : c_lo = (ℓ - ℓ₁ + 1) ^ 2)
    (hc_hi : c_hi = ((ℓ - x₀ + 1) ^ 2 + c_lo) / 2)
    (hr_pos : 0 < r) (hrd2 : r ≤ d / 2) (hr_sq : ε * r ^ 2 ≤ ((ℓ - x₀ + 1) ^ 2 - c_lo) / 2)
    (hCQ_nn : 0 ≤ C_Q)
    {Q : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hCQ : ∀ x ∈ Icc 0 ℓ, ∀ u : Fin N → ℂ, l2NormSq (Q x *ᵥ u) ≤ C_Q * l2NormSq u)
    {w₀ v vt vx vxx vtx res : ℝ → ℝ → (Fin N → ℂ)}
    (hw₀_cont : ContinuousOn (Function.uncurry w₀) (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ))
    (hvt_cont : ContinuousOn (Function.uncurry vt) (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ))
    (hvx_cont : ContinuousOn (Function.uncurry vx) (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ))
    (hvxx_cont : ContinuousOn (Function.uncurry vxx) (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ))
    (hvtx_cont : ContinuousOn (Function.uncurry vtx) (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ))
    (hres_cont : ContinuousOn (Function.uncurry res) (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ))
    (hv_t : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc (t₀ - d) (t₀ + d),
      HasDerivWithinAt (fun τ ↦ v τ x) (vt t x) (Icc (t₀ - d) (t₀ + d)) t)
    (hvx_t : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc (t₀ - d) (t₀ + d),
      HasDerivWithinAt (fun τ ↦ vx τ x) (vtx t x) (Icc (t₀ - d) (t₀ + d)) t)
    (hv_x : ∀ t ∈ Icc (t₀ - d) (t₀ + d), ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ v t y) (vx t x) (Icc 0 ℓ) x)
    (hvx_x : ∀ t ∈ Icc (t₀ - d) (t₀ + d), ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ vx t y) (vxx t x) (Icc 0 ℓ) x)
    (hvt_x : ∀ t ∈ Icc (t₀ - d) (t₀ + d), ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ vt t y) (vtx t x) (Icc 0 ℓ) x)
    (hb_t : ∀ x ∈ Icc 0 ℓ, v (t₀ - d) x = 0 ∧ vx (t₀ - d) x = 0 ∧
      v (t₀ + d) x = 0 ∧ vx (t₀ + d) x = 0)
    (hb_x : ∀ t ∈ Icc (t₀ - d) (t₀ + d),
      v t 0 = 0 ∧ vx t 0 = 0 ∧ vt t 0 = 0 ∧ v t ℓ = 0 ∧ vx t ℓ = 0 ∧ vt t ℓ = 0)
    (hres_eq : ∀ t x, res t x = σ • vt t x - vxx t x + Q x *ᵥ v t x)
    (hres_zero : ∀ t ∈ Icc (t₀ - d) (t₀ + d), ∀ x ∈ Icc 0 ℓ,
      |t - t₀| ≤ d / 2 → x ≤ ℓ₁ → res t x = 0)
    (hv_eq : ∀ t ∈ Icc (t₀ - r) (t₀ + r), ∀ x ∈ Icc 0 x₀, v t x = w₀ t x)
    (hs_ge : max 1 (ε * Complex.normSq σ + C_Q + 1) ≤ s) :
    Real.exp (2 * s * c_hi) *
        ∫ t in (t₀ - r)..(t₀ + r), ∫ x in 0..x₀, l2NormSq (w₀ t x) ≤
      2 * Real.exp (2 * s * c_lo) *
        ∫ t in (t₀ - d)..(t₀ + d), ∫ x in 0..ℓ, l2NormSq (res t x) := by
  let a := t₀ - d
  let b := t₀ + d
  let K := Icc a b ×ˢ Icc 0 ℓ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs_ge
  have hsA : ε * Complex.normSq σ + C_Q + 1 ≤ s := le_trans (le_max_right _ _) hs_ge
  have hs0_nn : 0 ≤ s := zero_le_one.trans hs1
  have hcoeff : 1 ≤ 32 * s ^ 3 - 2 * ε * Complex.normSq σ * s - 2 * C_Q := by
    have h1 : ε * Complex.normSq σ ≤ s := by linarith [hCQ_nn]
    have h2 : C_Q ≤ s := by linarith [mul_nonneg hε.le (Complex.normSq_nonneg σ)]
    have hsq : s ≤ s ^ 2 := by nlinarith
    have hcu : s ^ 2 ≤ s ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hs0_nn]
  have hest := carleman_l2_estimate_exp hab hℓ.le hs0_nn (σ := σ) (ε := ε) (t₀ := t₀)
    hv_cont hvt_cont hvx_cont hvxx_cont hvtx_cont hv_t hvx_t hv_x hvx_x hvt_x hb_t hb_x
  let E2 : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (2 * s * carlemanPhi t₀ ℓ ε t x)
  have hE2_cont : Continuous (Function.uncurry E2) := continuous_exp_mul_carlemanPhi t₀ ℓ ε (2 * s)
  let I_res := ∫ t in a..b, ∫ x in 0..ℓ, l2NormSq (res t x)
  let I_v := ∫ t in a..b, ∫ x in 0..ℓ, E2 t x * l2NormSq (v t x)
  let I_small := ∫ t in (t₀ - r)..(t₀ + r), ∫ x in 0..x₀, l2NormSq (w₀ t x)
  have hEv_K_cont : ContinuousOn (Function.uncurry fun t x ↦ E2 t x * l2NormSq (v t x)) K :=
    hE2_cont.continuousOn.fun_mul (l2NormSq_continuous.comp_continuousOn hv_cont)
  have hrhs_bound : ∫ t in a..b, ∫ x in 0..ℓ, E2 t x * l2NormSq (σ • vt t x - vxx t x) ≤
      2 * Real.exp (2 * s * c_lo) * I_res + 2 * C_Q * I_v := by
    let f_op : ℝ → ℝ → ℝ := fun t x ↦ E2 t x * l2NormSq (σ • vt t x - vxx t x)
    let f_res : ℝ → ℝ → ℝ := fun t x ↦ 2 * Real.exp (2 * s * c_lo) * l2NormSq (res t x)
    let f_v : ℝ → ℝ → ℝ := fun t x ↦ 2 * C_Q * (E2 t x * l2NormSq (v t x))
    have hfop_cont : ContinuousOn (Function.uncurry f_op) K :=
      hE2_cont.continuousOn.fun_mul (l2NormSq_continuous.comp_continuousOn
        (((continuousOn_const (c := σ)).smul hvt_cont).sub hvxx_cont))
    have hfres_cont : ContinuousOn (Function.uncurry f_res) K :=
      (continuousOn_const (c := 2 * Real.exp (2 * s * c_lo))).mul
        (l2NormSq_continuous.comp_continuousOn hres_cont)
    have hfv_cont : ContinuousOn (Function.uncurry f_v) K :=
      (continuousOn_const (c := 2 * C_Q)).mul hEv_K_cont
    have hsum_cont : ContinuousOn (Function.uncurry fun t x ↦ f_res t x + f_v t x) K :=
      hfres_cont.fun_add hfv_cont
    have hmono := doubleIntegral_mono_on hab hℓ.le hfop_cont hsum_cont fun t ht x hx ↦ by
      have hsub_eq : σ • vt t x - vxx t x = res t x + (-(Q x *ᵥ v t x)) := by
        rw [hres_eq t x]; abel
      have hns_le : l2NormSq (σ • vt t x - vxx t x) ≤
          2 * l2NormSq (res t x) + 2 * C_Q * l2NormSq (v t x) := by
        rw [hsub_eq]
        have ha := l2NormSq_add_le (res t x) (-(Q x *ᵥ v t x))
        rw [l2NormSq_neg] at ha
        linarith [hCQ x hx (v t x)]
      have hE2_res : E2 t x * l2NormSq (res t x) ≤
          Real.exp (2 * s * c_lo) * l2NormSq (res t x) := by
        by_cases hcond : |t - t₀| ≤ d / 2 ∧ x ≤ ℓ₁
        · simp [hres_zero t ht x hx hcond.1 hcond.2]
        · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (l2NormSq_nonneg _)
          have hle := carlemanPhi_le_cutoff_outer hd hε_eq hε hx hcond
          rw [← hc_lo] at hle
          exact mul_le_mul_of_nonneg_left hle (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hns_le
        (Real.exp_pos (2 * s * carlemanPhi t₀ ℓ ε t x)).le
      dsimp only [f_op, f_res, f_v, E2] at hmul ⊢
      linarith only [hmul, hE2_res]
    have hsplit2 : ∫ t in a..b, ∫ x in 0..ℓ, (f_res t x + f_v t x) =
        2 * Real.exp (2 * s * c_lo) * I_res + 2 * C_Q * I_v := by
      rw [doubleIntegral_add hab hℓ.le hfres_cont hfv_cont]
      simp_rw [f_res, f_v, intervalIntegral.integral_const_mul, I_res, I_v]
    linarith [hmono, hsplit2]
  have hI_v_nn : 0 ≤ I_v :=
    intervalIntegral.integral_nonneg hab fun t _ ↦
      intervalIntegral.integral_nonneg hℓ.le fun x _ ↦
        mul_nonneg (Real.exp_pos _).le (l2NormSq_nonneg _)
  have hI_v_upper : I_v ≤ 2 * Real.exp (2 * s * c_lo) * I_res := by
    have h1 : I_v ≤ (32 * s ^ 3 - 2 * ε * Complex.normSq σ * s - 2 * C_Q) * I_v := by
      nlinarith [hcoeff, hI_v_nn]
    linarith [hest, hrhs_bound, h1]
  have hI_v_lower : Real.exp (2 * s * c_hi) * I_small ≤ I_v := by
    have hsub := doubleIntegral_subbox_le (a := a) (a' := t₀ - r) (b' := t₀ + r) (b := b)
      (c := 0) (c' := 0) (d' := x₀) (d := ℓ)
      (by dsimp [a]; linarith) (by linarith) (by dsimp [b]; linarith)
      le_rfl hx₀.1.le hx₀.2.le hEv_K_cont
      (fun t _ x _ ↦ mul_nonneg (Real.exp_pos _).le (l2NormSq_nonneg _))
    let g_hi : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (2 * s * c_hi) * l2NormSq (w₀ t x)
    have hsub_K : Icc (t₀ - r) (t₀ + r) ×ˢ Icc 0 x₀ ⊆ K :=
      prod_mono (Icc_subset_Icc (by dsimp [a]; linarith) (by dsimp [b]; linarith))
        (Icc_subset_Icc le_rfl hx₀.2.le)
    have hg_cont : ContinuousOn (Function.uncurry g_hi) (Icc (t₀ - r) (t₀ + r) ×ˢ Icc 0 x₀) :=
      (continuousOn_const (c := Real.exp (2 * s * c_hi))).mul
        (l2NormSq_continuous.comp_continuousOn (hw₀_cont.mono hsub_K))
    have hlo := doubleIntegral_mono_on (by linarith) hx₀.1.le hg_cont (hEv_K_cont.mono hsub_K)
      fun t ht x hx ↦ by
        have htr : (t - t₀) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [ht.1]) (by linarith [ht.2])
        have hφ_ge : c_hi ≤ carlemanPhi t₀ ℓ ε t x := by
          have h1 : 0 ≤ ℓ - x + 1 := by linarith [hx.2, hx₀.2]
          have h10 : 0 ≤ ℓ - x₀ + 1 := by linarith [hx₀.2]
          have h2 : (ℓ - x₀ + 1) ^ 2 ≤ (ℓ - x + 1) ^ 2 := by nlinarith [hx.2]
          have h3 : ε * (t - t₀) ^ 2 ≤ ε * r ^ 2 := mul_le_mul_of_nonneg_left htr hε.le
          rw [carlemanPhi_def]; linarith [hc_hi, hr_sq, h2, h3]
        rw [hv_eq t ht x hx]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφ_ge (by linarith))) (l2NormSq_nonneg _)
    have hpull : ∫ t in (t₀ - r)..(t₀ + r), ∫ x in 0..x₀, g_hi t x =
        Real.exp (2 * s * c_hi) * I_small := by
      simp_rw [g_hi, intervalIntegral.integral_const_mul, I_small]
    linarith [hsub, hlo, hpull]
  exact hI_v_lower.trans hI_v_upper

private lemma mollified_vanishes_at_point {N : ℕ} {σ : ℂ} {T ℓ t₀ x₀ d : ℝ}
    (hT : 0 < T) (hℓ : 0 < ℓ) (hd : 0 < d) (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T)
    (hx₀ : x₀ ∈ Ioo 0 ℓ) {Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hQ : IsC0MatrixOn ℓ Q)
    {w : ℝ → ℝ → (Fin N → ℂ)} (hw : IsC12On T ℓ w)
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q w t x = 0)
    (hdir : ∀ t ∈ Ioo 0 T, w t 0 = 0) (hneu : ∀ t ∈ Ioo 0 T, dx ℓ w t 0 = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδd : δ < d) :
    timeMollify w δ t₀ x₀ = 0 := by
  obtain ⟨C_Q, hCQ_nn, hCQ⟩ := exists_l2NormSq_mulVec_le hQ
  let a := t₀ - d; let b := t₀ + d
  let ℓ₁ := (x₀ + ℓ) / 2; let ℓ₂ := (ℓ₁ + ℓ) / 2
  have hx₀1 : x₀ < ℓ₁ := by dsimp [ℓ₁]; linarith [hx₀.2]
  have h12 : ℓ₁ < ℓ₂ := by dsimp [ℓ₁, ℓ₂]; linarith [hx₀.2]
  have h2L : ℓ₂ < ℓ := by dsimp [ℓ₁, ℓ₂]; linarith [hx₀.2]
  let ε := 4 * (ℓ + 1) ^ 2 / d ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let c_lo := (ℓ - ℓ₁ + 1) ^ 2; let c_hi := ((ℓ - x₀ + 1) ^ 2 + c_lo) / 2
  have hc_lh : c_lo < c_hi := by
    have h1 : 1 < ℓ - ℓ₁ + 1 := by linarith
    have h2 : ℓ - ℓ₁ + 1 < ℓ - x₀ + 1 := by linarith
    dsimp [c_hi, c_lo]; nlinarith
  let Δ := ((ℓ - x₀ + 1) ^ 2 - c_lo) / (2 * ε)
  have hΔ : 0 < Δ := by
    have h1 : 1 < ℓ - ℓ₁ + 1 := by linarith
    have h2 : ℓ - ℓ₁ + 1 < ℓ - x₀ + 1 := by linarith
    have hc_lt : c_lo < (ℓ - x₀ + 1) ^ 2 := by dsimp [c_lo]; nlinarith
    dsimp [Δ]; positivity
  let r := min (d / 4) (min 1 (Δ / 2))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hrd2 : r ≤ d / 2 := (min_le_left _ _).trans (by linarith)
  have hr_sq : ε * r ^ 2 ≤ ((ℓ - x₀ + 1) ^ 2 - c_lo) / 2 := by
    have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hrΔ : r ≤ Δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hr2 : r ^ 2 ≤ Δ := by nlinarith
    calc ε * r ^ 2 ≤ ε * Δ := mul_le_mul_of_nonneg_left hr2 hε.le
      _ = ((ℓ - x₀ + 1) ^ 2 - c_lo) / 2 := by dsimp [Δ]; field_simp [hε.ne']
  let χ := timeCutoff t₀ d; let χ' := timeCutoffDeriv t₀ d
  let η := spaceCutoff ℓ₁ ℓ₂; let η' := spaceCutoffDeriv ℓ₁ ℓ₂; let η'' := spaceCutoffDeriv2 ℓ₁ ℓ₂
  let w₀ := timeMollify w δ; let wt := timeMollifyDt w δ; let wx := timeMollifyDx ℓ w δ
  let wxx := timeMollifyDxx ℓ w δ; let wtx := timeMollifyDtx ℓ w δ
  let v : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦ (χ t * η x) • w₀ t x
  let vt : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦ (χ' t * η x) • w₀ t x + (χ t * η x) • wt t x
  let vx : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦ (χ t * η' x) • w₀ t x + (χ t * η x) • wx t x
  let vxx : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦
    (χ t * η'' x) • w₀ t x + (2 * χ t * η' x) • wx t x + (χ t * η x) • wxx t x
  let vtx : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦
    (χ' t * η' x) • w₀ t x + (χ' t * η x) • wx t x + (χ t * η' x) • wt t x + (χ t * η x) • wtx t x
  have hw₀_cont := timeMollify_continuousOn (w := w) hδ0 hδd ht_lo ht_hi hw
  have hwt_cont := timeMollifyDt_continuousOn (w := w) hδ0 hδd ht_lo ht_hi hw
  have hwx_cont := timeMollifyDx_continuousOn (w := w) hδ0 hδd ht_lo ht_hi hw
  have hwxx_cont := timeMollifyDxx_continuousOn (w := w) hδ0 hδd ht_lo ht_hi hw
  have hwtx_cont := timeMollifyDtx_continuousOn (w := w) hδ0 hδd ht_lo ht_hi hw
  let K := Icc a b ×ˢ Icc 0 ℓ
  have hχ_p : Continuous (fun p : ℝ × ℝ ↦ χ p.1) := (timeCutoff_continuous t₀ d).comp continuous_fst
  have hχ'_p : Continuous (fun p : ℝ × ℝ ↦ χ' p.1) :=
    (timeCutoffDeriv_continuous t₀ d).comp continuous_fst
  have hη_p : Continuous (fun p : ℝ × ℝ ↦ η p.2) :=
    (spaceCutoff_continuous ℓ₁ ℓ₂).comp continuous_snd
  have hη'_p : Continuous (fun p : ℝ × ℝ ↦ η' p.2) :=
    (spaceCutoffDeriv_continuous ℓ₁ ℓ₂).comp continuous_snd
  have hη''_p : Continuous (fun p : ℝ × ℝ ↦ η'' p.2) :=
    (spaceCutoffDeriv2_continuous ℓ₁ ℓ₂).comp continuous_snd
  have hv_cont : ContinuousOn (Function.uncurry v) K := (hχ_p.mul hη_p).continuousOn.smul hw₀_cont
  have hvt_cont : ContinuousOn (Function.uncurry vt) K :=
    ((hχ'_p.mul hη_p).continuousOn.smul hw₀_cont).add ((hχ_p.mul hη_p).continuousOn.smul hwt_cont)
  have hvx_cont : ContinuousOn (Function.uncurry vx) K :=
    ((hχ_p.mul hη'_p).continuousOn.smul hw₀_cont).add ((hχ_p.mul hη_p).continuousOn.smul hwx_cont)
  have hvxx_cont : ContinuousOn (Function.uncurry vxx) K :=
    (((hχ_p.mul hη''_p).continuousOn.smul hw₀_cont).add
      (((continuous_const.mul hχ_p).mul hη'_p).continuousOn.smul hwx_cont)).add
      ((hχ_p.mul hη_p).continuousOn.smul hwxx_cont)
  have hvtx_cont : ContinuousOn (Function.uncurry vtx) K :=
    ((((hχ'_p.mul hη'_p).continuousOn.smul hw₀_cont).add
      ((hχ'_p.mul hη_p).continuousOn.smul hwx_cont)).add
      ((hχ_p.mul hη'_p).continuousOn.smul hwt_cont)).add
      ((hχ_p.mul hη_p).continuousOn.smul hwtx_cont)
  have hv_t : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ v τ x) (vt t x) (Icc a b) t := fun x hx t ht ↦ by
    have h1 := ((timeCutoff_hasDerivAt t₀ d t).hasDerivWithinAt (s := Icc a b)).mul_const (η x)
    convert h1.smul (timeMollify_hasDerivWithinAt_t hδ0 hδd ht_lo ht_hi hw ht hx) using 1
    ext i; dsimp only [v, vt]; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast; ring
  have hvx_t : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ vx τ x) (vtx t x) (Icc a b) t := fun x hx t ht ↦ by
    have hd1 := (timeCutoff_hasDerivAt t₀ d t).hasDerivWithinAt (s := Icc a b)
    have h1 := (hd1.mul_const (η' x)).smul
      (timeMollify_hasDerivWithinAt_t hδ0 hδd ht_lo ht_hi hw ht hx)
    have h2 := (hd1.mul_const (η x)).smul
      (timeMollifyDx_hasDerivWithinAt_t hδ0 hδd ht_lo ht_hi hw ht hx)
    convert h1.add h2 using 1
    ext i; dsimp only [vx, vtx]; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast; ring
  have hv_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ v t y) (vx t x) (Icc 0 ℓ) x := fun t ht x hx ↦ by
    have h1 := ((spaceCutoff_hasDerivAt ℓ₁ ℓ₂ x).hasDerivWithinAt (s := Icc 0 ℓ)).const_mul (χ t)
    convert h1.smul (timeMollify_hasDerivWithinAt_x hδ0 hδd ht_lo ht_hi hw ht hx) using 1
    ext i; dsimp only [v, vx]; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast; ring
  have hvx_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ vx t y) (vxx t x) (Icc 0 ℓ) x := fun t ht x hx ↦ by
    have h1 := (((spaceCutoffDeriv_hasDerivAt ℓ₁ ℓ₂ x).hasDerivWithinAt
      (s := Icc 0 ℓ)).const_mul (χ t)).smul
      (timeMollify_hasDerivWithinAt_x hδ0 hδd ht_lo ht_hi hw ht hx)
    have h2 := (((spaceCutoff_hasDerivAt ℓ₁ ℓ₂ x).hasDerivWithinAt (s := Icc 0 ℓ)).const_mul
      (χ t)).smul (timeMollifyDx_hasDerivWithinAt_x hδ0 hδd ht_lo ht_hi hw ht hx)
    convert h1.add h2 using 1
    ext i; dsimp only [vx, vxx, η, η', η'', w₀, wx, wxx]
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]; push_cast; ring
  have hvt_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ vt t y) (vtx t x) (Icc 0 ℓ) x := fun t ht x hx ↦ by
    have hd1 := (spaceCutoff_hasDerivAt ℓ₁ ℓ₂ x).hasDerivWithinAt (s := Icc 0 ℓ)
    have h1 := (hd1.const_mul (χ' t)).smul
      (timeMollify_hasDerivWithinAt_x hδ0 hδd ht_lo ht_hi hw ht hx)
    have h2 := (hd1.const_mul (χ t)).smul
      (timeMollifyDt_hasDerivWithinAt_x hδ0 hδd ht_lo ht_hi hw ht hx)
    convert h1.add h2 using 1
    ext i; dsimp only [vt, vtx]; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast; ring
  have hb_t : ∀ x ∈ Icc 0 ℓ, v a x = 0 ∧ vx a x = 0 ∧ v b x = 0 ∧ vx b x = 0 := fun x _ ↦ by
    have ha0 : χ a = 0 := timeCutoff_eq_zero hd
      (by dsimp [a]; rw [abs_of_neg (by linarith)]; ring_nf; linarith)
    have hb0 : χ b = 0 := timeCutoff_eq_zero hd
      (by dsimp [b]; rw [abs_of_pos (by linarith)]; ring_nf; linarith)
    simp [v, vx, ha0, hb0]
  have hb_x : ∀ t ∈ Icc a b,
      v t 0 = 0 ∧ vx t 0 = 0 ∧ vt t 0 = 0 ∧ v t ℓ = 0 ∧ vx t ℓ = 0 ∧ vt t ℓ = 0 := fun t ht ↦ by
    have hw0 : w₀ t 0 = 0 := timeMollify_zero_left hδ0 hδd ht_lo ht_hi hdir ht
    have hwx0 : wx t 0 = 0 := timeMollifyDx_zero_left hδ0 hδd ht_lo ht_hi hneu ht
    have hwt0 : wt t 0 = 0 := by
      have hconst := (hasDerivWithinAt_const t (Icc a b) (0 : Fin N → ℂ)).congr
        (fun τ hτ ↦ timeMollify_zero_left hδ0 hδd ht_lo ht_hi hdir hτ) hw0
      have hU := uniqueDiffOn_Icc (by dsimp [a, b]; linarith) t ht
      dsimp only [wt]
      rw [← (timeMollify_hasDerivWithinAt_t hδ0 hδd ht_lo ht_hi hw ht
        (left_mem_Icc.mpr hℓ.le)).derivWithin hU, hconst.derivWithin hU]
    have hηL : η ℓ = 0 := spaceCutoff_eq_zero h12 h2L.le
    have hη'L : η' ℓ = 0 := spaceCutoffDeriv_eq_zero_of_ge h12 h2L.le
    refine ⟨by simp [v, hw0], by simp [vx, hw0, hwx0], by simp [vt, hw0, hwt0],
      by simp [v, hηL], by simp [vx, hηL, hη'L], by simp [vt, hηL]⟩
  let res : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦ σ • vt t x - vxx t x + Q x *ᵥ v t x
  have hres_cont : ContinuousOn (Function.uncurry res) K := by
    have hmul : ContinuousOn (fun p : ℝ × ℝ ↦ Q p.2 *ᵥ v p.1 p.2) K := by
      refine continuousOn_pi.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      have hgen : ∀ s : Finset (Fin N),
          ContinuousOn (fun p : ℝ × ℝ ↦ ∑ j ∈ s, Q p.2 i j * v p.1 p.2 j) K := fun s ↦
        Finset.induction_on s continuousOn_const fun j t hj ih ↦ by
          have hj_term : ContinuousOn (fun p : ℝ × ℝ ↦ Q p.2 i j * v p.1 p.2 j) K :=
            (((isC0MatrixOn_def ℓ Q).mp hQ i j).comp continuous_snd.continuousOn
              (fun (_ : ℝ × ℝ) (hp : _ ∈ K) ↦ hp.2)).fun_mul (continuousOn_pi.mp hv_cont j)
          simpa only [Finset.sum_insert hj] using hj_term.fun_add ih
      exact hgen Finset.univ
    exact (((continuousOn_const (c := σ)).smul hvt_cont).sub hvxx_cont).add hmul
  have hres_zero : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ, |t - t₀| ≤ d / 2 → x ≤ ℓ₁ → res t x = 0 := by
    intro t ht x hx ht_in hx_in
    have hpde := timeMollify_pde hT hℓ hδ0 hδd ht_lo ht_hi hQ hw hsol ht hx
    dsimp only [res, v, vt, vxx, χ, χ', η, η', η'', w₀, wt, wxx]
    simp only [timeCutoff_eq_one hd ht_in, timeCutoffDeriv_eq_zero_of_le hd ht_in,
      spaceCutoff_eq_one h12 hx_in, spaceCutoffDeriv_eq_zero_of_le h12 hx_in,
      spaceCutoffDeriv2_eq_zero_of_le h12 hx_in, mul_one, mul_zero, zero_smul, one_smul,
      zero_add, add_zero]
    exact hpde
  have hv_eq : ∀ t ∈ Icc (t₀ - r) (t₀ + r), ∀ x ∈ Icc 0 x₀, v t x = w₀ t x := fun t ht x hx ↦ by
    have ht_abs : |t - t₀| ≤ d / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only [v, χ, η]
    rw [timeCutoff_eq_one hd ht_abs, spaceCutoff_eq_one h12 (hx.2.trans hx₀1.le),
      mul_one, one_smul]
  let I_res := ∫ t in a..b, ∫ x in 0..ℓ, l2NormSq (res t x)
  let I_small := ∫ t in (t₀ - r)..(t₀ + r), ∫ x in 0..x₀, l2NormSq (w₀ t x)
  have hI_small_nn : 0 ≤ I_small :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦
      intervalIntegral.integral_nonneg hx₀.1.le fun x _ ↦ l2NormSq_nonneg _
  have hI_res_nn : 0 ≤ I_res :=
    intervalIntegral.integral_nonneg (by dsimp [a, b]; linarith) fun t _ ↦
      intervalIntegral.integral_nonneg hℓ.le fun x _ ↦ l2NormSq_nonneg _
  have hs0 : ∀ s : ℝ, max 1 (ε * Complex.normSq σ + C_Q + 1) ≤ s →
      Real.exp (2 * s * c_hi) * I_small ≤ 2 * Real.exp (2 * s * c_lo) * I_res := fun s hs_ge ↦
    cutoff_carleman_exp_bound hℓ hd hx₀ hε rfl rfl rfl hr_pos hrd2 hr_sq hCQ_nn hCQ
      hw₀_cont hv_cont hvt_cont hvx_cont hvxx_cont hvtx_cont hres_cont hv_t hvx_t hv_x hvx_x
      hvt_x hb_t hb_x (fun _ _ ↦ rfl) hres_zero hv_eq hs_ge
  have hI_small_zero : I_small = 0 :=
    exp_decay_integral_zero hc_lh hI_small_nn hI_res_nn hs0
  by_contra hw_ne
  have hw_pos : 0 < l2NormSq (w₀ t₀ x₀) :=
    lt_of_le_of_ne (l2NormSq_nonneg _) (Ne.symm (mt (l2NormSq_eq_zero_iff _).mp hw_ne))
  have hsub_K : Icc (t₀ - r) (t₀ + r) ×ˢ Icc 0 x₀ ⊆ K :=
    prod_mono (Icc_subset_Icc (by dsimp [a]; linarith) (by dsimp [b]; linarith))
      (Icc_subset_Icc le_rfl hx₀.2.le)
  have hpos_int : 0 < I_small :=
    doubleIntegral_pos_of_pos_at (by linarith) hx₀.1 ⟨by linarith, by linarith⟩
      ⟨hx₀.1.le, le_rfl⟩ (l2NormSq_continuous.comp_continuousOn (hw₀_cont.mono hsub_K))
      (fun _ _ _ _ ↦ l2NormSq_nonneg _) hw_pos
  linarith

/-- One-dimensional unique continuation for `N × N` linear evolution systems
`σ ∂_t w - ∂_x^2 w + Q(x) w = 0` (`σ : ℂ`, `Q ∈ C⁰([0, ℓ])`) with zero Cauchy data
`w(t, 0) = ∂_x w(t, 0) = 0` on `(0, T)`. -/
theorem unique_continuation_1d {N : ℕ} {σ : ℂ} {T ℓ : ℝ}
    (hT : 0 < T) (hℓ : 0 < ℓ) {Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hQ : IsC0MatrixOn ℓ Q)
    {w : ℝ → ℝ → (Fin N → ℂ)} (hw : IsC12On T ℓ w)
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q w t x = 0)
    (hdir : ∀ t ∈ Ioo 0 T, w t 0 = 0) (hneu : ∀ t ∈ Ioo 0 T, dx ℓ w t 0 = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, w t x = 0 := by
  have hint : ∀ t₀ ∈ Ioo 0 T, ∀ x₀ ∈ Ioo 0 ℓ, w t₀ x₀ = 0 := by
    intro t₀ ht₀ x₀ hx₀
    let d := min t₀ (T - t₀) / 4
    have hd : 0 < d := div_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2)) (by norm_num)
    have ht_lo : 0 < t₀ - 2 * d := by
      have hd1 : d ≤ t₀ / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith [ht₀.1]
    have ht_hi : t₀ + 2 * d < T := by
      have hd2 : d ≤ (T - t₀) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith [ht₀.2]
    by_contra hne
    have hnorm_pos : 0 < ‖w t₀ x₀‖ := norm_pos_iff.mpr hne
    have hcont_t : ContinuousAt (fun τ ↦ w τ x₀) t₀ := by
      have hcw : ContinuousWithinAt (fun τ ↦ w τ x₀) (Icc 0 T) t₀ :=
        (hw.continuousOn.comp (Continuous.prodMk continuous_id continuous_const).continuousOn
          fun _ hτ ↦ ⟨hτ, Ioo_subset_Icc_self hx₀⟩) t₀ (Ioo_subset_Icc_self ht₀)
      exact hcw.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    obtain ⟨η, hη_pos, hη⟩ :=
      Metric.continuousAt_iff.mp hcont_t (‖w t₀ x₀‖ / 2) (div_pos hnorm_pos two_pos)
    let δ := min (d / 2) (η / 2)
    have hδ0 : 0 < δ := lt_min (div_pos hd two_pos) (div_pos hη_pos two_pos)
    have hδd : δ < d := (min_le_left _ _).trans_lt (by linarith)
    have hclose : ∀ τ ∈ Icc (-δ) δ, ‖w (t₀ - τ) x₀ - w t₀ x₀‖ ≤ ‖w t₀ x₀‖ / 2 := fun τ hτ ↦ by
      have hdist : dist (t₀ - τ) t₀ < η := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
        exact (abs_le.mpr ⟨hτ.1, hτ.2⟩).trans_lt ((min_le_right _ _).trans_lt (by linarith))
      simpa only [dist_eq_norm] using (hη hdist).le
    have hmol0 := mollified_vanishes_at_point hT hℓ hd ht_lo ht_hi hx₀ hQ hw hsol hdir hneu hδ0 hδd
    have hbd := norm_sub_timeMollify_le hδ0 hδd ht_lo ht_hi (Ioo_subset_Icc_self hx₀) hw hclose
    rw [hmol0, zero_sub, norm_neg] at hbd
    linarith
  have hclosure : Icc 0 T ×ˢ Icc 0 ℓ ⊆ closure (Ioo 0 T ×ˢ Ioo 0 ℓ) := by
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hℓ.ne]
  have hsub : EqOn (Function.uncurry w) 0 (Ioo 0 T ×ˢ Ioo 0 ℓ) :=
    fun p hp ↦ hint p.1 hp.1 p.2 hp.2
  have hzero : EqOn (Function.uncurry w) 0 (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hsub.of_subset_closure hw.continuousOn continuousOn_const
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hclosure
  intro t ht x hx
  exact hzero (mk_mem_prod ht hx)

/-- Scalar (`N = 1`) specialization of `unique_continuation_1d`. -/
theorem scalar_unique_continuation_1d {σ : ℂ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc 0 ℓ)) {w : ℝ → ℝ → ℂ} (hw : IsC12On T ℓ w)
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ q w t x = 0)
    (hdir : ∀ t ∈ Ioo 0 T, w t 0 = 0) (hneu : ∀ t ∈ Ioo 0 T, dx ℓ w t 0 = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, w t x = 0 := by
  have hQ : IsC0MatrixOn ℓ (toScalarMatrix q) :=
    (isC0MatrixOn_def ℓ _).mpr fun i j ↦ hq.congr fun x _ ↦ toScalarMatrix_apply q x i j
  have hsol_vec : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      evolutionOp σ T ℓ (toScalarMatrix q) (toVec1 w) t x = 0 := fun t ht x hx ↦ by
    ext i
    rw [evolutionOp_toVec1_eq hw (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx) i]
    exact hsol t ht x hx
  have hdir_vec : ∀ t ∈ Ioo 0 T, toVec1 w t 0 = 0 := fun t ht ↦ by
    ext i; rw [toVec1_apply]; exact hdir t ht
  have hneu_vec : ∀ t ∈ Ioo 0 T, dx ℓ (toVec1 w) t 0 = 0 := fun t ht ↦ by
    ext i
    have hpi : ∀ j : Fin 1, IsC12On T ℓ (fun τ y ↦ toVec1 w τ y j) :=
      isC12On_pi_iff.mp hw.toVec1
    rw [IsC12On.dx_apply hpi (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr hℓ.le) i,
      dx_congr_Icc (T := T) (ℓ := ℓ) (fun τ _ y _ ↦ toVec1_apply w τ y i)
        (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr hℓ.le)]
    exact hneu t ht
  have hzero := unique_continuation_1d hT hℓ hQ hw.toVec1 hsol_vec hdir_vec hneu_vec
  intro t ht x hx
  simpa only [toVec1_apply, Pi.zero_apply] using congrFun (hzero t ht x hx) 0

end UniqueContinuation

/-! ### 2. Joint Non-Vacuity and Boundary-Condition Necessity Checks -/

section NonVacuity

/-- Joint non-vacuity of `unique_continuation_1d`: for every `N`, `σ`, `T`, and `ℓ` (in particular
when `σ ≠ 0`, `0 < T`, and `0 < ℓ`), there exists a non-zero continuous matrix potential `Q = 1`
and `w ∈ C^{1,2}` satisfying all hypotheses of `unique_continuation_1d`. -/
theorem unique_continuation_1d_jointly_nonvacuous (N : ℕ) (σ : ℂ) (T ℓ : ℝ) :
    ∃ (Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (w : ℝ → ℝ → (Fin N → ℂ)),
      IsC0MatrixOn ℓ Q ∧ IsC12On T ℓ w ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q w t x = 0) ∧
      (∀ t ∈ Ioo 0 T, w t 0 = 0) ∧ (∀ t ∈ Ioo 0 T, dx ℓ w t 0 = 0) := by
  refine ⟨fun _ ↦ 1, 0, (isC0MatrixOn_def ℓ _).mpr fun _ _ ↦ continuousOn_const,
    IsC12On.zero T ℓ, ?_, fun _ _ ↦ rfl, fun _ _ ↦ dx_zero ℓ _ _⟩
  intro t _ x _
  rw [evolutionOp_def, dt_zero, dxx_zero, smul_zero, sub_zero, zero_add]
  simp

/-- Non-trivial heat solution `u(t, x) = exp(-t) cos(x)` showing that `scalarEvolutionOp 1 T ℓ 0 u
= 0` and the homogeneous Neumann condition `∂_x u(t, 0) = 0` are jointly satisfiable without
forcing `u(t, 0) = 0`. -/
theorem scalar_neumann_nonvanishing_witness {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) :
    ∃ u : ℝ → ℝ → ℂ, IsC12On T ℓ u ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp 1 T ℓ 0 u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ u t 0 = 0) ∧
      (∀ t ∈ Icc 0 T, u t 0 ≠ 0) := by
  let u : ℝ → ℝ → ℂ := fun t x ↦ ((Real.exp (-t) * Real.cos x : ℝ) : ℂ)
  let ut : ℝ → ℝ → ℂ := fun t x ↦ ((-Real.exp (-t) * Real.cos x : ℝ) : ℂ)
  let ux : ℝ → ℝ → ℂ := fun t x ↦ ((-Real.exp (-t) * Real.sin x : ℝ) : ℂ)
  let uxx : ℝ → ℝ → ℂ := fun t x ↦ ((-Real.exp (-t) * Real.cos x : ℝ) : ℂ)
  have hu_t : ∀ t x, HasDerivAt (fun τ ↦ u τ x) (ut t x) t := fun t x ↦ by
    have hd := (hasDerivAt_neg t).exp.mul_const (Real.cos x)
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd using 1
    · rfl
    · simp only [ut, Complex.ofRealCLM_apply]; push_cast; ring
  have hu_x : ∀ t x, HasDerivAt (fun y ↦ u t y) (ux t x) x := fun t x ↦ by
    have hd := (Real.hasDerivAt_cos x).const_mul (Real.exp (-t))
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd using 1
    · rfl
    · simp only [ux, Complex.ofRealCLM_apply]; push_cast; ring
  have hux_x : ∀ t x, HasDerivAt (fun y ↦ ux t y) (uxx t x) x := fun t x ↦ by
    have hd := (Real.hasDerivAt_sin x).const_mul (-Real.exp (-t))
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv
      (by simp [uxx, Complex.ofRealCLM_apply])
  have hdt_eq : ∀ t ∈ Icc 0 T, ∀ x, dt T u t x = ut t x := fun t ht x ↦ by
    rw [dt_def]
    exact (hu_t t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)
  have hdx_eq : ∀ t, ∀ x ∈ Icc 0 ℓ, dx ℓ u t x = ux t x := fun t x hx ↦ by
    rw [dx_def]
    exact (hu_x t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ x hx)
  have hdxx_eq : ∀ t, ∀ x ∈ Icc 0 ℓ, dxx ℓ u t x = uxx t x := fun t x hx ↦ by
    rw [dxx_def, derivWithin_congr (fun y hy ↦ hdx_eq t y hy) (hdx_eq t x hx)]
    exact (hux_x t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ x hx)
  have hu_cont : Continuous (Function.uncurry u) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp continuous_fst.neg).mul (Real.continuous_cos.comp continuous_snd))
  have hut_cont : Continuous (Function.uncurry ut) :=
    Complex.continuous_ofReal.comp
      (((Real.continuous_exp.comp continuous_fst.neg).neg).mul
        (Real.continuous_cos.comp continuous_snd))
  have hux_cont : Continuous (Function.uncurry ux) :=
    Complex.continuous_ofReal.comp
      (((Real.continuous_exp.comp continuous_fst.neg).neg).mul
        (Real.continuous_sin.comp continuous_snd))
  have hc12 : IsC12On T ℓ u := by
    rw [isC12On_iff]
    refine ⟨hu_cont.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun x _ t _ ↦ (hu_t t x).differentiableAt.differentiableWithinAt
    · exact fun t _ x _ ↦ (hu_x t x).differentiableAt.differentiableWithinAt
    · intro t _
      exact (DifferentiableOn.congr (fun x _ ↦ (hux_x t x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ hdx_eq t x hx)
    · exact hut_cont.continuousOn.congr fun p hp ↦ hdt_eq p.1 hp.1 p.2
    · exact hux_cont.continuousOn.congr fun p hp ↦ hdx_eq p.1 p.2 hp.2
    · exact hut_cont.continuousOn.congr fun p hp ↦ hdxx_eq p.1 p.2 hp.2
  refine ⟨u, hc12, ?_, ?_, ?_⟩
  · intro t ht x hx
    rw [scalarEvolutionOp_def, hdt_eq t (Ioo_subset_Icc_self ht) x,
      hdxx_eq t x (Ioo_subset_Icc_self hx)]
    simp [ut, uxx]
  · intro t _
    rw [hdx_eq t 0 (left_mem_Icc.mpr hℓ.le)]
    simp [ux]
  · intro t _
    simp [u]

end NonVacuity

end Papers.arxiv_2407_12205
