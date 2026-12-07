module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "New Lyapunov functions for
   systems with source terms", arXiv:2410.00671v1, https://arxiv.org/abs/2410.00671. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_00671.BastinCoronResolvent
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Explicit Variation-of-Constants Resolvent and Strip Norm Bounds

This module constructs the explicit variation-of-constants resolvent of the complexified
closed-loop Bastin--Coron generator $A_{\mathbb{C}}$ on a vertical strip
$-\delta \le \mathrm{Re}\, z \le \omega_1$ whenever the characteristic determinant
`bcCharDet L M k z` is bounded away from zero, establishing the uniform resolvent norm estimate
used by `Papers.arxiv_2410_00671.BastinCoronResolventStability`.

## Main results

- `HyperbolicBalance.bcComplexGen`: complexified Bastin--Coron generator $A_{\mathbb{C}}$.
- `HyperbolicBalance.stripResolventBound`: explicit uniform resolvent norm bound on a strip.
- `HyperbolicBalance.mem_resolventSet_and_norm_le_of_bounds`: proves
  $z \in \rho(A_{\mathbb{C}})$ and $\|R(z, A_{\mathbb{C}})\| \le \text{stripResolventBound}$
  from a lower bound on $|\Delta(z)|$ and upper bounds on $\Phi(z, x)$.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2410_00671.HyperbolicBalance

/-! ### 1. L² integral, pointwise a.e. algebra, and Sobolev lifting helpers -/

/-- Complexified Bastin--Coron generator `Aℂ` on `BastinCoronStateℂ L`. -/
abbrev bcComplexGen {L : ℝ} (hL : 0 < L) (M k : ℝ) :
    BastinCoronStateℂ L →ₗ.[ℂ] BastinCoronStateℂ L :=
  (bastinCoronSemigroupℂ hL M k).complexGenerator (isComplexLinear_bastinCoronSemigroupℂ hL M k)

private lemma restrict_Ioo_eq_Ioc'' (L : ℝ) :
    volume.restrict (Set.Ioo (0 : ℝ) L) = volume.restrict (Set.Ioc (0 : ℝ) L) :=
  Measure.restrict_congr_set (s := Set.Ioo 0 L) (t := Set.Ioc 0 L) MeasureTheory.Ioo_ae_eq_Ioc

private lemma integral_sq_eq_norm_sq'' {L : ℝ} (g : IntervalL2 0 L) :
    ∫ x in Set.Ioc (0 : ℝ) L, (g x) ^ 2 = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])

private lemma integral_abs_le_sqrt_mul_norm {L : ℝ} (hL : 0 < L)
    (g : IntervalL2 0 L) :
    ∫ x in Set.Ioc (0 : ℝ) L, |g x| ≤ Real.sqrt L * ‖g‖ := by
  by_cases hg0 : ‖g‖ = 0
  · have hg : g = 0 := norm_eq_zero.mp hg0
    subst hg
    have h0 : (fun x ↦ |(0 : IntervalL2 0 L) x|) =ᵐ[
        volume.restrict (Set.Ioc 0 L)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) L))] with x hx
      rw [hx]; simp
    rw [integral_congr_ae h0, integral_zero, norm_zero, mul_zero]
  · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    set t : ℝ := ‖g‖ / Real.sqrt L
    have ht_pos : 0 < t := div_pos hgpos hsqrt_pos
    have hint_abs : Integrable (fun x ↦ |g x|) (volume.restrict (Set.Ioc 0 L)) :=
      ((Lp.memLp g).integrable one_le_two).norm
    have hint_sq : Integrable (fun x ↦ (g x) ^ 2) (volume.restrict (Set.Ioc 0 L)) :=
      (L2.integrable_inner (𝕜 := ℝ) g g).congr (.of_forall fun x ↦ by simp [sq])
    have hint_rhs : Integrable (fun x ↦ t / 2 + (g x) ^ 2 / (2 * t))
        (volume.restrict (Set.Ioc 0 L)) :=
      (integrable_const (t / 2)).add (hint_sq.div_const (2 * t))
    have hpt : ∀ x, |g x| ≤ t / 2 + (g x) ^ 2 / (2 * t) := fun x ↦ by
      have hsq : 0 ≤ (|g x| - t) ^ 2 := sq_nonneg _
      have hsq2 : |g x| ^ 2 = (g x) ^ 2 := sq_abs (g x)
      rw [← sub_nonneg]
      have hmul : 2 * t * (t / 2 + (g x) ^ 2 / (2 * t) - |g x|) = (|g x| - t) ^ 2 := by
        field_simp [ht_pos.ne']; linarith
      nlinarith
    have hle := integral_mono hint_abs hint_rhs hpt
    rw [integral_add (integrable_const (t / 2)) (hint_sq.div_const (2 * t)),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hL.le, sub_zero,
      integral_div, integral_sq_eq_norm_sq''] at hle
    have hcalc : L * (t / 2) + ‖g‖ ^ 2 / (2 * t) = Real.sqrt L * ‖g‖ := by
      dsimp only [t]
      have hLsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
      field_simp [hsqrt_pos.ne', hgpos.ne']
      nlinarith
    linarith

private lemma norm_lp_le_of_bound {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (u : IntervalL2 0 L) {h : ℝ → ℝ}
    (hae : (u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] h)
    (hb : ∀ x ∈ Set.Icc 0 L, |h x| ≤ C) :
    ‖u‖ ≤ C * Real.sqrt L := by
  have hint_sq : Integrable (fun x ↦ (u x) ^ 2) (volume.restrict (Set.Ioc 0 L)) :=
    (L2.integrable_inner (𝕜 := ℝ) u u).congr (.of_forall fun x ↦ by simp [sq])
  have hle : ∫ x in Set.Ioc (0 : ℝ) L, (u x) ^ 2 ≤ ∫ _ in Set.Ioc (0 : ℝ) L, C ^ 2 := by
    refine integral_mono_ae hint_sq (integrable_const (C ^ 2)) ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    rw [hx, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x (Set.Ioc_subset_Icc_self hmem)) 2
  rw [integral_sq_eq_norm_sq'', setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hL.le, sub_zero] at hle
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hL.le]; linarith) (by positivity)

private lemma coeFn_lincomb_Ioc {L : ℝ} (a b c d : ℝ)
    (x y w g : IntervalL2 0 L) :
    ((a • x + b • y - (c • w + d • g) : IntervalL2 0 L) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioc 0 L)]
      fun t ↦ a * x t + b * y t - (c * w t + d * g t) := by
  filter_upwards [Lp.coeFn_sub (a • x + b • y) (c • w + d • g),
    Lp.coeFn_add (a • x) (b • y), Lp.coeFn_add (c • w) (d • g),
    Lp.coeFn_smul a x, Lp.coeFn_smul b y, Lp.coeFn_smul c w, Lp.coeFn_smul d g]
    with t hsub ha1 ha2 hs1 hs2 hs3 hs4
  rw [hsub, Pi.sub_apply, ha1, ha2, Pi.add_apply, Pi.add_apply,
    hs1, hs2, hs3, hs4, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

private lemma ac_of_hasDerivAt_continuous {a b : ℝ} {g g' : ℝ → ℂ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') :
    AbsolutelyContinuousOnInterval g a b := by
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hg'.continuousOn
  refine (Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_uIcc a b)
    (C := ⟨max K 0, le_max_right _ _⟩) (fun x _ ↦ (hg x).hasDerivWithinAt) fun x hx ↦
      (hK x hx).trans (le_max_left _ _)).absolutelyContinuousOnInterval

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine (Complex.continuous_re.continuousAt.tendsto.comp hf).congr fun t ↦ ?_
  simp [Complex.real_smul, smul_eq_mul]

private lemma hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).im) f'.im x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine (Complex.continuous_im.continuousAt.tendsto.comp hf).congr fun t ↦ ?_
  simp [Complex.real_smul, smul_eq_mul]

private lemma hasDerivAt_mk_complex {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ (⟨f t, g t⟩ : ℂ)) ⟨f', g'⟩ x := by
  have hfun : (fun t ↦ (⟨f t, g t⟩ : ℂ)) = fun t ↦ (f t : ℂ) + (g t : ℂ) * Complex.I := by
    ext t; exact (Complex.re_add_im ⟨f t, g t⟩).symm
  rw [hfun]
  exact ((hf.ofReal_comp).add ((hg.ofReal_comp).mul_const Complex.I)).congr_deriv
    (Complex.re_add_im ⟨f', g'⟩)

private lemma ac_re_comp {f : ℝ → ℂ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t).re) a b :=
  Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf

private lemma ac_im_comp {f : ℝ → ℂ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t).im) a b :=
  Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf

private lemma ac_mk_complex {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (⟨f t, g t⟩ : ℂ)) a b := by
  have hfun : (fun t ↦ (⟨f t, g t⟩ : ℂ)) = fun t ↦ (f t : ℂ) + Complex.I • (g t : ℂ) := by
    ext t; apply Complex.ext <;> simp
  rw [hfun]
  exact (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf).add
    ((Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg).const_smul Complex.I)

private lemma exists_w1p_of_ac_deriv {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hfc : AbsolutelyContinuousOnInterval f 0 L)
    (hg : MemLp g 2 (volume.restrict (Set.Ioo 0 L)))
    (hdf : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)), HasDerivAt f (g x) x) :
    ∃ U : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)] f ∧
      (TauCeti.W1p.gradient U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)] g ∧
      TauCeti.W1p.intervalTraceL hL U = (f 0, f L) := by
  have hderiv_ae : deriv f =ᵐ[volume.restrict (Set.Ioo 0 L)] g := by
    filter_upwards [hdf] with x hx; exact hx.deriv
  obtain ⟨U, hUv, hUg⟩ := hfc.exists_w1p_value_gradient_ae_eq (hg.ae_eq hderiv_ae.symm)
  have hrep : ∀ t : Set.Icc 0 L, TauCeti.W1p.intervalRepresentativeL hL U t = f t.val := by
    let w : C(Set.Icc 0 L, ℝ) :=
      ⟨fun t ↦ f t.val, (Set.uIcc_of_le hL.le ▸ hfc.continuousOn).domRestrict⟩
    have heq : TauCeti.W1p.intervalRepresentativeL hL U = w := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hL U w).2
      filter_upwards [hUv, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      dsimp [w]; rw [Set.projIcc_of_mem hL.le (Set.Ioo_subset_Icc_self hmem)]; exact ht
    intro t; exact congrArg (fun q : C(Set.Icc 0 L, ℝ) ↦ q t) heq
  refine ⟨U, hUv, hUg.trans hderiv_ae, ?_⟩
  rw [TauCeti.W1p.intervalTraceL_apply, hrep, hrep]

private lemma memLp_of_continuousOn_Ioo {L : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    MemLp f 2 (volume.restrict (Set.Ioo 0 L)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

private lemma continuous_bcPhi_entries (M : ℝ) (z : ℂ) :
    Continuous (fun x : ℝ ↦ bcPhi11 M z x) ∧ Continuous (fun x : ℝ ↦ bcPhi12 M z x) ∧
    Continuous (fun x : ℝ ↦ bcPhi21 M z x) ∧ Continuous (fun x : ℝ ↦ bcPhi22 M z x) := by
  have hcs : Continuous (fun x : ℝ ↦ bcCs M z x) :=
    (continuous_bcCs M).comp (continuous_const.prodMk continuous_id)
  have hsn : Continuous (fun x : ℝ ↦ bcSn M z x) :=
    (continuous_bcSn M).comp (continuous_const.prodMk continuous_id)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (fun x : ℝ ↦ bcPhi11 M z x) = fun x ↦ bcCs M z x - z * bcSn M z x from
      funext (bcPhi11_def M z)]
    exact hcs.sub (continuous_const.mul hsn)
  · rw [show (fun x : ℝ ↦ bcPhi12 M z x) = fun x ↦ -(M : ℂ) * bcSn M z x from
      funext (bcPhi12_def M z)]
    exact continuous_const.mul hsn
  · rw [show (fun x : ℝ ↦ bcPhi21 M z x) = fun x ↦ (M : ℂ) * bcSn M z x from
      funext (bcPhi21_def M z)]
    exact continuous_const.mul hsn
  · rw [show (fun x : ℝ ↦ bcPhi22 M z x) = fun x ↦ bcCs M z x + z * bcSn M z x from
      funext (bcPhi22_def M z)]
    exact hcs.add (continuous_const.mul hsn)

/-! ### 2. Injectivity of `z • I - Aℂ` whenever `bcCharDet L M k z ≠ 0` -/

private lemma smul_sub_complexGenerator_injective {L M k : ℝ} (hL : 0 < L) {z : ℂ}
    (hdet : bcCharDet L M k z ≠ 0) :
    Function.Injective fun u : (bcComplexGen hL M k).domain ↦
      z • (u : BastinCoronStateℂ L) - bcComplexGen hL M k u := by
  have hker : ∀ u : (bcComplexGen hL M k).domain,
      z • (u : BastinCoronStateℂ L) - bcComplexGen hL M k u = 0 → u = 0 := by
    intro u hu0
    have hdom_pair := (mem_bastinCoronSemigroupℂ_domain_iff hL M k u).mp u.2
    let u₁R := domainFstW1p hL hdom_pair.1
    let u₂R := domainSndW1p hL hdom_pair.1
    let u₁I := domainFstW1p hL hdom_pair.2
    let u₂I := domainSndW1p hL hdom_pair.2
    have hspecR := domainW1p_spec hL hdom_pair.1
    have hspecI := domainW1p_spec hL hdom_pair.2
    let v₁R : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL u₁R (Set.projIcc 0 L hL.le x)
    let v₂R : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL u₂R (Set.projIcc 0 L hL.le x)
    let v₁I : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL u₁I (Set.projIcc 0 L hL.le x)
    let v₂I : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL u₂I (Set.projIcc 0 L hL.le x)
    let U₁ : ℝ → ℂ := fun x ↦ ⟨v₁R x, v₁I x⟩
    let U₂ : ℝ → ℂ := fun x ↦ ⟨v₂R x, v₂I x⟩
    have hA_eq := bastinCoronSemigroupℂ_complexGenerator_apply hL M k u
    dsimp only at hA_eq
    have hre_eq : z.re • (u : BastinCoronStateℂ L).ofLp.re +
        (-z.im) • (u : BastinCoronStateℂ L).ofLp.im -
        bastinCoronOp hL M k ⟨(u : BastinCoronStateℂ L).ofLp.re,
          bastinCoronOp_domain hL M k ▸ hdom_pair.1⟩ = 0 := by
      have h := congrArg (fun q : BastinCoronStateℂ L ↦ q.ofLp.re) hu0
      rw [WithLp.ofLp_sub, TauCeti.Complexification.sub_re, hA_eq, WithLp.ofLp_toLp] at h
      simpa only [WithLp.ofLp_smul, TauCeti.Complexification.smul_re,
        WithLp.ofLp_zero, TauCeti.Complexification.zero_re, neg_smul, ← sub_eq_add_neg] using h
    have him_eq : z.im • (u : BastinCoronStateℂ L).ofLp.re +
        z.re • (u : BastinCoronStateℂ L).ofLp.im -
        bastinCoronOp hL M k ⟨(u : BastinCoronStateℂ L).ofLp.im,
          bastinCoronOp_domain hL M k ▸ hdom_pair.2⟩ = 0 := by
      have h := congrArg (fun q : BastinCoronStateℂ L ↦ q.ofLp.im) hu0
      rw [WithLp.ofLp_sub, TauCeti.Complexification.sub_im, hA_eq, WithLp.ofLp_toLp] at h
      simpa only [WithLp.ofLp_smul, TauCeti.Complexification.smul_im,
        WithLp.ofLp_zero, TauCeti.Complexification.zero_im] using h
    have hAR := bastinCoronOp_apply hL M k ⟨_, bastinCoronOp_domain hL M k ▸ hdom_pair.1⟩ hspecR.1
    have hAI := bastinCoronOp_apply hL M k ⟨_, bastinCoronOp_domain hL M k ▸ hdom_pair.2⟩ hspecI.1
    rw [hAR, bastinCoronSourceOp_apply] at hre_eq
    rw [hAI, bastinCoronSourceOp_apply] at him_eq
    have h1R_val : ((u : BastinCoronStateℂ L).ofLp.re.ofLp.1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 L)] v₁R := by
      have h1 : ((u : BastinCoronStateℂ L).ofLp.re.ofLp.1 : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo 0 L)] TauCeti.W1p.value u₁R := by
        rw [hspecR.1]
        exact ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L))
          (coeFn_w1pToBastinCoronState_fst (u₁R, u₂R))
      exact h1.trans (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u₁R)
    have h2R_val : ((u : BastinCoronStateℂ L).ofLp.re.ofLp.2 : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 L)] v₂R := by
      have h1 : ((u : BastinCoronStateℂ L).ofLp.re.ofLp.2 : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo 0 L)] TauCeti.W1p.value u₂R := by
        rw [hspecR.1]
        exact ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L))
          (coeFn_w1pToBastinCoronState_snd (u₁R, u₂R))
      exact h1.trans (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u₂R)
    have h1I_val : ((u : BastinCoronStateℂ L).ofLp.im.ofLp.1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 L)] v₁I := by
      have h1 : ((u : BastinCoronStateℂ L).ofLp.im.ofLp.1 : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo 0 L)] TauCeti.W1p.value u₁I := by
        rw [hspecI.1]
        exact ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L))
          (coeFn_w1pToBastinCoronState_fst (u₁I, u₂I))
      exact h1.trans (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u₁I)
    have h2I_val : ((u : BastinCoronStateℂ L).ofLp.im.ofLp.2 : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 L)] v₂I := by
      have h1 : ((u : BastinCoronStateℂ L).ofLp.im.ofLp.2 : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo 0 L)] TauCeti.W1p.value u₂I := by
        rw [hspecI.1]
        exact ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L))
          (coeFn_w1pToBastinCoronState_snd (u₁I, u₂I))
      exact h1.trans (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u₂I)
    have hzero_ae : ∀ (w : IntervalL2 0 L), w = 0 →
        (w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)] 0 := fun w hw ↦ by
      rw [hw]; exact ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L))
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) L)))
    have hg1R : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)),
        TauCeti.W1p.gradient u₁R x = -(z.re * v₁R x - z.im * v₁I x) - M * v₂R x := by
      have h0 : z.re • (u : BastinCoronStateℂ L).ofLp.re.ofLp.1 +
          (-z.im) • (u : BastinCoronStateℂ L).ofLp.im.ofLp.1 -
          ((-M) • (u : BastinCoronStateℂ L).ofLp.re.ofLp.2 +
            (-1 : ℝ) • lpIooEquivIntervalL2 L (TauCeti.W1p.gradient u₁R)) = 0 := by
        have h := congrArg (fun q : BastinCoronState L ↦ q.ofLp.1) hre_eq
        simpa only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
          WithLp.ofLp_zero, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_zero,
          neg_one_smul] using h
      filter_upwards [hzero_ae _ h0,
        ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L)) (coeFn_lincomb_Ioc z.re (-z.im) (-M) (-1)
          (u : BastinCoronStateℂ L).ofLp.re.ofLp.1 (u : BastinCoronStateℂ L).ofLp.im.ofLp.1
          (u : BastinCoronStateℂ L).ofLp.re.ofLp.2
          (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient u₁R))),
        coeFn_lpIooEquivIntervalL2_Ioo (TauCeti.W1p.gradient u₁R),
        h1R_val, h2R_val, h1I_val] with x hz0 hlc hgl h1 h2 h3
      rw [hlc, hgl, h1, h2, h3] at hz0; simp only [Pi.zero_apply] at hz0; linarith
    have hg2R : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)),
        TauCeti.W1p.gradient u₂R x = M * v₁R x + (z.re * v₂R x - z.im * v₂I x) := by
      have h0 : z.re • (u : BastinCoronStateℂ L).ofLp.re.ofLp.2 +
          (-z.im) • (u : BastinCoronStateℂ L).ofLp.im.ofLp.2 -
          ((-M) • (u : BastinCoronStateℂ L).ofLp.re.ofLp.1 +
            (1 : ℝ) • lpIooEquivIntervalL2 L (TauCeti.W1p.gradient u₂R)) = 0 := by
        have h := congrArg (fun q : BastinCoronState L ↦ q.ofLp.2) hre_eq
        simpa only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
          WithLp.ofLp_zero, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_zero,
          one_smul] using h
      filter_upwards [hzero_ae _ h0,
        ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L)) (coeFn_lincomb_Ioc z.re (-z.im) (-M) 1
          (u : BastinCoronStateℂ L).ofLp.re.ofLp.2 (u : BastinCoronStateℂ L).ofLp.im.ofLp.2
          (u : BastinCoronStateℂ L).ofLp.re.ofLp.1
          (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient u₂R))),
        coeFn_lpIooEquivIntervalL2_Ioo (TauCeti.W1p.gradient u₂R),
        h1R_val, h2R_val, h2I_val] with x hz0 hlc hgl h1 h2 h3
      rw [hlc, hgl, h1, h2, h3] at hz0; simp only [Pi.zero_apply] at hz0; linarith
    have hg1I : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)),
        TauCeti.W1p.gradient u₁I x = -(z.im * v₁R x + z.re * v₁I x) - M * v₂I x := by
      have h0 : z.im • (u : BastinCoronStateℂ L).ofLp.re.ofLp.1 +
          z.re • (u : BastinCoronStateℂ L).ofLp.im.ofLp.1 -
          ((-M) • (u : BastinCoronStateℂ L).ofLp.im.ofLp.2 +
            (-1 : ℝ) • lpIooEquivIntervalL2 L (TauCeti.W1p.gradient u₁I)) = 0 := by
        have h := congrArg (fun q : BastinCoronState L ↦ q.ofLp.1) him_eq
        simpa only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
          WithLp.ofLp_zero, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_zero,
          neg_one_smul] using h
      filter_upwards [hzero_ae _ h0,
        ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L)) (coeFn_lincomb_Ioc z.im z.re (-M) (-1)
          (u : BastinCoronStateℂ L).ofLp.re.ofLp.1 (u : BastinCoronStateℂ L).ofLp.im.ofLp.1
          (u : BastinCoronStateℂ L).ofLp.im.ofLp.2
          (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient u₁I))),
        coeFn_lpIooEquivIntervalL2_Ioo (TauCeti.W1p.gradient u₁I),
        h1R_val, h1I_val, h2I_val] with x hz0 hlc hgl h1 h2 h3
      rw [hlc, hgl, h1, h2, h3] at hz0; simp only [Pi.zero_apply] at hz0; linarith
    have hg2I : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)),
        TauCeti.W1p.gradient u₂I x = M * v₁I x + (z.im * v₂R x + z.re * v₂I x) := by
      have h0 : z.im • (u : BastinCoronStateℂ L).ofLp.re.ofLp.2 +
          z.re • (u : BastinCoronStateℂ L).ofLp.im.ofLp.2 -
          ((-M) • (u : BastinCoronStateℂ L).ofLp.im.ofLp.1 +
            (1 : ℝ) • lpIooEquivIntervalL2 L (TauCeti.W1p.gradient u₂I)) = 0 := by
        have h := congrArg (fun q : BastinCoronState L ↦ q.ofLp.2) him_eq
        simpa only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
          WithLp.ofLp_zero, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_zero,
          one_smul] using h
      filter_upwards [hzero_ae _ h0,
        ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L)) (coeFn_lincomb_Ioc z.im z.re (-M) 1
          (u : BastinCoronStateℂ L).ofLp.re.ofLp.2 (u : BastinCoronStateℂ L).ofLp.im.ofLp.2
          (u : BastinCoronStateℂ L).ofLp.im.ofLp.1
          (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient u₂I))),
        coeFn_lpIooEquivIntervalL2_Ioo (TauCeti.W1p.gradient u₂I),
        h2R_val, h1I_val, h2I_val] with x hz0 hlc hgl h1 h2 h3
      rw [hlc, hgl, h1, h2, h3] at hz0; simp only [Pi.zero_apply] at hz0; linarith
    have hU_deriv : ∀ᵐ x, x ∈ Set.uIoc 0 L →
        HasDerivAt U₁ (-z * U₁ x - (M : ℂ) * U₂ x) x ∧
        HasDerivAt U₂ ((M : ℂ) * U₁ x + z * U₂ x) x := by
      have hg1R' := (ae_restrict_iff' measurableSet_Ioo).mp hg1R
      have hg2R' := (ae_restrict_iff' measurableSet_Ioo).mp hg2R
      have hg1I' := (ae_restrict_iff' measurableSet_Ioo).mp hg1I
      have hg2I' := (ae_restrict_iff' measurableSet_Ioo).mp hg2I
      have hneL : ∀ᵐ x : ℝ, x ≠ L := by rw [ae_iff]; simp
      filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL u₁R,
        TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL u₂R,
        TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL u₁I,
        TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL u₂I,
        hg1R', hg2R', hg1I', hg2I', hneL]
        with x hd1R hd2R hd1I hd2I h1R h2R h1I h2I hxL hxI
      have hx_Ioo : x ∈ Set.Ioo 0 L := by
        rw [Set.uIoc_of_le hL.le] at hxI; exact ⟨hxI.1, lt_of_le_of_ne hxI.2 hxL⟩
      constructor
      · refine (hasDerivAt_mk_complex (hd1R hxI) (hd1I hxI)).congr_deriv ?_
        apply Complex.ext
        · simp [U₁, U₂, h1R hx_Ioo]
        · simp [U₁, U₂, h1I hx_Ioo]; ring
      · refine (hasDerivAt_mk_complex (hd2R hxI) (hd2I hxI)).congr_deriv ?_
        apply Complex.ext
        · simp [U₁, U₂, h2R hx_Ioo]
        · simp [U₁, U₂, h2I hx_Ioo]; ring
    let W₁ : ℝ → ℂ := fun x ↦ bcPhi11 M z (-x) * U₁ x + bcPhi12 M z (-x) * U₂ x
    let W₂ : ℝ → ℂ := fun x ↦ bcPhi21 M z (-x) * U₁ x + bcPhi22 M z (-x) * U₂ x
    have hU₁_ac : AbsolutelyContinuousOnInterval U₁ 0 L :=
      ac_mk_complex (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL u₁R)
        (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL u₁I)
    have hU₂_ac : AbsolutelyContinuousOnInterval U₂ 0 L :=
      ac_mk_complex (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL u₂R)
        (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL u₂I)
    obtain ⟨hphi11_cont, hphi12_cont, hphi21_cont, hphi22_cont⟩ := continuous_bcPhi_entries M z
    have hphi11_neg_d : ∀ x, HasDerivAt (fun t ↦ bcPhi11 M z (-t))
        (-(-z * bcPhi11 M z (-x) - (M : ℂ) * bcPhi21 M z (-x))) x := fun x ↦
      (HasDerivAt.scomp x (hasDerivAt_bcPhi11 M z (-x)) (hasDerivAt_neg x)).congr_deriv
        (neg_one_smul ℝ _)
    have hphi12_neg_d : ∀ x, HasDerivAt (fun t ↦ bcPhi12 M z (-t))
        (-(-z * bcPhi12 M z (-x) - (M : ℂ) * bcPhi22 M z (-x))) x := fun x ↦
      (HasDerivAt.scomp x (hasDerivAt_bcPhi12 M z (-x)) (hasDerivAt_neg x)).congr_deriv
        (neg_one_smul ℝ _)
    have hphi21_neg_d : ∀ x, HasDerivAt (fun t ↦ bcPhi21 M z (-t))
        (-((M : ℂ) * bcPhi11 M z (-x) + z * bcPhi21 M z (-x))) x := fun x ↦
      (HasDerivAt.scomp x (hasDerivAt_bcPhi21 M z (-x)) (hasDerivAt_neg x)).congr_deriv
        (neg_one_smul ℝ _)
    have hphi22_neg_d : ∀ x, HasDerivAt (fun t ↦ bcPhi22 M z (-t))
        (-((M : ℂ) * bcPhi12 M z (-x) + z * bcPhi22 M z (-x))) x := fun x ↦
      (HasDerivAt.scomp x (hasDerivAt_bcPhi22 M z (-x)) (hasDerivAt_neg x)).congr_deriv
        (neg_one_smul ℝ _)
    have hW₁_ac : AbsolutelyContinuousOnInterval W₁ 0 L :=
      ((ac_of_hasDerivAt_continuous hphi11_neg_d (by fun_prop)).smul hU₁_ac).add
        ((ac_of_hasDerivAt_continuous hphi12_neg_d (by fun_prop)).smul hU₂_ac)
    have hW₂_ac : AbsolutelyContinuousOnInterval W₂ 0 L :=
      ((ac_of_hasDerivAt_continuous hphi21_neg_d (by fun_prop)).smul hU₁_ac).add
        ((ac_of_hasDerivAt_continuous hphi22_neg_d (by fun_prop)).smul hU₂_ac)
    have hW₁_d0 : ∀ᵐ x, x ∈ Set.uIoc 0 L → HasDerivAt W₁ 0 x := by
      filter_upwards [hU_deriv] with x hx hxI
      refine (((hphi11_neg_d x).mul (hx hxI).1).add
        ((hphi12_neg_d x).mul (hx hxI).2)).congr_deriv ?_
      simp only [bcPhi11_def, bcPhi12_def, bcPhi21_def, bcPhi22_def]; ring
    have hW₂_d0 : ∀ᵐ x, x ∈ Set.uIoc 0 L → HasDerivAt W₂ 0 x := by
      filter_upwards [hU_deriv] with x hx hxI
      refine (((hphi21_neg_d x).mul (hx hxI).1).add
        ((hphi22_neg_d x).mul (hx hxI).2)).congr_deriv ?_
      simp only [bcPhi11_def, bcPhi12_def, bcPhi21_def, bcPhi22_def]; ring
    have hW_const : ∀ x ∈ Set.Icc 0 L, W₁ x = U₁ 0 ∧ W₂ x = U₂ 0 := by
      intro x hx
      have hsub : Set.uIcc 0 x ⊆ Set.uIcc 0 L := by
        rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hL.le]; exact Set.Icc_subset_Icc_right hx.2
      have huIoc_sub : Set.uIoc 0 x ⊆ Set.uIoc 0 L := by
        rw [Set.uIoc_of_le hx.1, Set.uIoc_of_le hL.le]; exact Set.Ioc_subset_Ioc_right hx.2
      have h1 := (hW₁_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt
        (hW₁_d0.mono fun t ht htI ↦ ht (huIoc_sub htI))
      have h2 := (hW₂_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt
        (hW₂_d0.mono fun t ht htI ↦ ht (huIoc_sub htI))
      simp only [intervalIntegral.integral_zero] at h1 h2
      have hW10 : W₁ 0 = U₁ 0 := by simp [W₁]
      have hW20 : W₂ 0 = U₂ 0 := by simp [W₂]
      exact ⟨by rw [← hW10]; exact sub_eq_zero.mp h1.symm,
        by rw [← hW20]; exact sub_eq_zero.mp h2.symm⟩
    have hU0_bc : U₁ 0 = (k : ℂ) * U₂ 0 := by
      apply Complex.ext
      · simp only [U₁, U₂, v₁R, v₂R, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        simpa [TauCeti.W1p.intervalTraceL_apply] using hspecR.2.1
      · simp only [U₁, U₂, v₁I, v₂I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        simpa [TauCeti.W1p.intervalTraceL_apply] using hspecI.2.1
    have hUL_bc : U₂ L = U₁ L := by
      apply Complex.ext
      · simp only [U₁, U₂, v₁R, v₂R]
        simpa [TauCeti.W1p.intervalTraceL_apply] using hspecR.2.2
      · simp only [U₁, U₂, v₁I, v₂I]
        simpa [TauCeti.W1p.intervalTraceL_apply] using hspecI.2.2
    set c : ℂ := U₂ 0
    have hU_formula : ∀ x ∈ Set.Icc 0 L,
        U₁ x = (bcPhi11 M z x * (k : ℂ) + bcPhi12 M z x) * c ∧
        U₂ x = (bcPhi21 M z x * (k : ℂ) + bcPhi22 M z x) * c := by
      intro x hx
      obtain ⟨h1, h2⟩ := hW_const x hx
      rw [hU0_bc] at h1
      have hU1 : U₁ x = bcPhi11 M z x * W₁ x + bcPhi12 M z x * W₂ x := by
        dsimp only [W₁, W₂]
        linear_combination -U₁ x * bcPhi_mul_neg_11 M z x - U₂ x * bcPhi_mul_neg_12 M z x
      have hU2 : U₂ x = bcPhi21 M z x * W₁ x + bcPhi22 M z x * W₂ x := by
        dsimp only [W₁, W₂]
        linear_combination -U₁ x * bcPhi_mul_neg_21 M z x - U₂ x * bcPhi_mul_neg_22 M z x
      rw [h1, h2] at hU1 hU2
      exact ⟨by rw [hU1]; ring, by rw [hU2]; ring⟩
    obtain ⟨hU1L, hU2L⟩ := hU_formula L ⟨hL.le, le_rfl⟩
    have hc_mul : c * bcCharDet L M k z = 0 := by
      rw [← bcPhi_boundary_diff]
      have hdiff : U₁ L - U₂ L = 0 := sub_eq_zero.mpr hUL_bc.symm
      rw [hU1L, hU2L] at hdiff; linear_combination hdiff
    have hc0 : c = 0 := (mul_eq_zero.mp hc_mul).resolve_right hdet
    have hU_zero : ∀ x ∈ Set.Icc 0 L, U₁ x = 0 ∧ U₂ x = 0 := fun x hx ↦ by
      obtain ⟨h1, h2⟩ := hU_formula x hx; simp [h1, h2, hc0]
    have hlp_zero : ∀ (w : IntervalL2 0 L) (v : ℝ → ℝ),
        (w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)] v →
        (∀ x ∈ Set.Icc 0 L, v x = 0) → w = 0 := fun w v hv h0 ↦ by
      apply Lp.ext
      filter_upwards [ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L).symm) hv,
        ae_restrict_mem measurableSet_Ioc,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) L))] with x hx hmem hz0
      rw [hx, hz0, Pi.zero_apply]; exact h0 x (Set.Ioc_subset_Icc_self hmem)
    apply Subtype.ext; apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext
    · apply WithLp.ofLp_injective 2
      exact Prod.ext
        (hlp_zero _ _ h1R_val fun x hx ↦ congrArg Complex.re (hU_zero x hx).1)
        (hlp_zero _ _ h2R_val fun x hx ↦ congrArg Complex.re (hU_zero x hx).2)
    · apply WithLp.ofLp_injective 2
      exact Prod.ext
        (hlp_zero _ _ h1I_val fun x hx ↦ congrArg Complex.im (hU_zero x hx).1)
        (hlp_zero _ _ h2I_val fun x hx ↦ congrArg Complex.im (hU_zero x hx).2)
  intro u v huv
  have hdiff : z • ((u - v : (bcComplexGen hL M k).domain) : BastinCoronStateℂ L) -
      bcComplexGen hL M k (u - v) = 0 := by
    rw [Submodule.coe_sub, smul_sub, (bcComplexGen hL M k).map_sub]
    have hrearr : z • (u : BastinCoronStateℂ L) - z • (v : BastinCoronStateℂ L) -
        (bcComplexGen hL M k u - bcComplexGen hL M k v) =
        (z • (u : BastinCoronStateℂ L) - bcComplexGen hL M k u) -
          (z • (v : BastinCoronStateℂ L) - bcComplexGen hL M k v) := by abel
    dsimp only at huv
    rw [hrearr, huv, sub_self]
  exact sub_eq_zero.mp (hker (u - v) hdiff)

/-! ### 3. Explicit variation-of-constants resolvent construction and norm bound -/

/-- Explicit uniform bound on the resolvent norm `‖(z • I - Aℂ)⁻¹‖` on a vertical strip. -/
def stripResolventBound (L M k cΔ CΦ : ℝ) : ℝ :=
  let BΦ : ℝ := (2 + M) * CΦ
  2 * Real.sqrt L *
    (BΦ * ((|k| + 1) * (32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 16 * BΦ * Real.sqrt L))

private lemma stripResolventBound_nonneg {L M k cΔ CΦ : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hcΔ : 0 < cΔ) (hCΦ : 0 < CΦ) : 0 ≤ stripResolventBound L M k cΔ CΦ := by
  unfold stripResolventBound; dsimp only
  have hB : 0 ≤ (2 + M) * CΦ := by positivity
  positivity

private lemma intervalIntegrable_complex_combo {L : ℝ} (hL : 0 < L)
    {φ₁ φ₂ : ℝ → ℂ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (f₁R f₁I f₂R f₂I : IntervalL2 0 L) :
    IntervalIntegrable (fun y ↦ (φ₁ y * ⟨f₁R y, f₁I y⟩ - φ₂ y * ⟨f₂R y, f₂I y⟩).re) volume 0 L ∧
    IntervalIntegrable (fun y ↦ (φ₁ y * ⟨f₁R y, f₁I y⟩ - φ₂ y * ⟨f₂R y, f₂I y⟩).im) volume 0 L := by
  have h1R : IntervalIntegrable (f₁R : ℝ → ℝ) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr ((Lp.memLp f₁R).integrable one_le_two)
  have h1I : IntervalIntegrable (f₁I : ℝ → ℝ) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr ((Lp.memLp f₁I).integrable one_le_two)
  have h2R : IntervalIntegrable (f₂R : ℝ → ℝ) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr ((Lp.memLp f₂R).integrable one_le_two)
  have h2I : IntervalIntegrable (f₂I : ℝ → ℝ) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr ((Lp.memLp f₂I).integrable one_le_two)
  constructor
  · have hfun : (fun y ↦ (φ₁ y * ⟨f₁R y, f₁I y⟩ - φ₂ y * ⟨f₂R y, f₂I y⟩).re) = fun y ↦
        ((φ₁ y).re * f₁R y - (φ₁ y).im * f₁I y) - ((φ₂ y).re * f₂R y - (φ₂ y).im * f₂I y) := by
      ext y; simp
    rw [hfun]
    exact ((h1R.continuousOn_mul (Complex.continuous_re.comp hφ₁).continuousOn).sub
      (h1I.continuousOn_mul (Complex.continuous_im.comp hφ₁).continuousOn)).sub
      ((h2R.continuousOn_mul (Complex.continuous_re.comp hφ₂).continuousOn).sub
      (h2I.continuousOn_mul (Complex.continuous_im.comp hφ₂).continuousOn))
  · have hfun : (fun y ↦ (φ₁ y * ⟨f₁R y, f₁I y⟩ - φ₂ y * ⟨f₂R y, f₂I y⟩).im) = fun y ↦
        ((φ₁ y).re * f₁I y + (φ₁ y).im * f₁R y) - ((φ₂ y).re * f₂I y + (φ₂ y).im * f₂R y) := by
      ext y; simp
    rw [hfun]
    exact ((h1I.continuousOn_mul (Complex.continuous_re.comp hφ₁).continuousOn).add
      (h1R.continuousOn_mul (Complex.continuous_im.comp hφ₁).continuousOn)).sub
      ((h2I.continuousOn_mul (Complex.continuous_re.comp hφ₂).continuousOn).add
      (h2R.continuousOn_mul (Complex.continuous_im.comp hφ₂).continuousOn))

private lemma bastinCoronState_eq_of_ae {L M : ℝ} (a b : ℝ)
    (x y w rhs : BastinCoronState L)
    (g₁ g₂ : IntervalL2 0 L)
    (h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 L)),
      a * x.ofLp.1 t + b * y.ofLp.1 t - ((-M) * w.ofLp.2 t + (-1) * g₁ t) = rhs.ofLp.1 t)
    (h2 : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 L)),
      a * x.ofLp.2 t + b * y.ofLp.2 t - ((-M) * w.ofLp.1 t + 1 * g₂ t) = rhs.ofLp.2 t) :
    a • x + b • y - (bastinCoronSourceOp L M w + WithLp.toLp 2 (-g₁, g₂)) = rhs := by
  rw [bastinCoronSourceOp_apply]
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · apply Lp.ext
    have hrew : (a • x + b • y -
        (WithLp.toLp 2 (-M • w.ofLp.2, -M • w.ofLp.1) + WithLp.toLp 2 (-g₁, g₂))).ofLp.1 =
        a • x.ofLp.1 + b • y.ofLp.1 - ((-M) • w.ofLp.2 + (-1 : ℝ) • g₁) := by
      simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.fst_sub, Prod.fst_add, Prod.smul_fst, neg_smul, one_smul]
    rw [hrew]
    filter_upwards [coeFn_lincomb_Ioc a b (-M) (-1) x.ofLp.1 y.ofLp.1 w.ofLp.2 g₁, h1]
      with t hlc ht
    rw [hlc]; exact ht
  · apply Lp.ext
    have hrew : (a • x + b • y -
        (WithLp.toLp 2 (-M • w.ofLp.2, -M • w.ofLp.1) + WithLp.toLp 2 (-g₁, g₂))).ofLp.2 =
        a • x.ofLp.2 + b • y.ofLp.2 - ((-M) • w.ofLp.1 + (1 : ℝ) • g₂) := by
      simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.snd_sub, Prod.snd_add, Prod.smul_snd, neg_smul, one_smul]
    rw [hrew]
    filter_upwards [coeFn_lincomb_Ioc a b (-M) 1 x.ofLp.2 y.ofLp.2 w.ofLp.1 g₂, h2]
      with t hlc ht
    rw [hlc]; exact ht

private lemma exists_variation_of_constants_ac {L M k cΔ CΦ : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hcΔ : 0 < cΔ) (hCΦ : 0 < CΦ) {z : ℂ}
    (hdet_ge : cΔ ≤ ‖bcCharDet L M k z‖)
    (hPhi_le : ∀ x ∈ Set.Icc (-L) L,
      ‖bcCs M z x‖ ≤ CΦ ∧ ‖bcSn M z x‖ ≤ CΦ ∧ ‖z * bcSn M z x‖ ≤ CΦ)
    (f : BastinCoronStateℂ L) :
    let BΦ : ℝ := (2 + M) * CΦ
    let Kpt : ℝ := BΦ * ((|k| + 1) * (32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 16 * BΦ * Real.sqrt L)
    let f₁ : ℝ → ℂ := fun x ↦ ⟨f.ofLp.re.ofLp.1 x, f.ofLp.im.ofLp.1 x⟩
    let f₂ : ℝ → ℂ := fun x ↦ ⟨f.ofLp.re.ofLp.2 x, f.ofLp.im.ofLp.2 x⟩
    ∃ U₁ U₂ : ℝ → ℂ,
      (∀ x ∈ Set.Icc 0 L, ‖U₁ x‖ ≤ Kpt * ‖f‖ ∧ ‖U₂ x‖ ≤ Kpt * ‖f‖) ∧
      AbsolutelyContinuousOnInterval U₁ 0 L ∧
      AbsolutelyContinuousOnInterval U₂ 0 L ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)),
        HasDerivAt U₁ (-z * U₁ x - (M : ℂ) * U₂ x + f₁ x) x ∧
        HasDerivAt U₂ ((M : ℂ) * U₁ x + z * U₂ x - f₂ x) x) ∧
      U₁ 0 = (k : ℂ) * U₂ 0 ∧ U₂ L = U₁ L := by
  intro BΦ Kpt f₁ f₂
  have hdet_ne : bcCharDet L M k z ≠ 0 := norm_pos_iff.mp (hcΔ.trans_le hdet_ge)
  have hBΦ_pos : 0 < BΦ := mul_pos (by linarith) hCΦ
  have hPhi_entry : ∀ x ∈ Set.Icc (-L) L,
      ‖bcPhi11 M z x‖ ≤ BΦ ∧ ‖bcPhi12 M z x‖ ≤ BΦ ∧
      ‖bcPhi21 M z x‖ ≤ BΦ ∧ ‖bcPhi22 M z x‖ ≤ BΦ := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hPhi_le x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [bcPhi11_def]
      calc ‖bcCs M z x - z * bcSn M z x‖ ≤ ‖bcCs M z x‖ + ‖z * bcSn M z x‖ := norm_sub_le _ _
        _ ≤ CΦ + CΦ := add_le_add h1 h3
        _ ≤ BΦ := by dsimp [BΦ]; nlinarith
    · rw [bcPhi12_def, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
      calc M * ‖bcSn M z x‖ ≤ M * CΦ := mul_le_mul_of_nonneg_left h2 hM
        _ ≤ BΦ := by dsimp [BΦ]; nlinarith
    · rw [bcPhi21_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
      calc M * ‖bcSn M z x‖ ≤ M * CΦ := mul_le_mul_of_nonneg_left h2 hM
        _ ≤ BΦ := by dsimp [BΦ]; nlinarith
    · rw [bcPhi22_def]
      calc ‖bcCs M z x + z * bcSn M z x‖ ≤ ‖bcCs M z x‖ + ‖z * bcSn M z x‖ := norm_add_le _ _
        _ ≤ CΦ + CΦ := add_le_add h1 h3
        _ ≤ BΦ := by dsimp [BΦ]; nlinarith
  let f₁R : IntervalL2 0 L := f.ofLp.re.ofLp.1
  let f₂R : IntervalL2 0 L := f.ofLp.re.ofLp.2
  let f₁I : IntervalL2 0 L := f.ofLp.im.ofLp.1
  let f₂I : IntervalL2 0 L := f.ofLp.im.ofLp.2
  have hfnorm_sq : ‖f‖ ^ 2 = ‖f₁R‖ ^ 2 + ‖f₂R‖ ^ 2 + ‖f₁I‖ ^ 2 + ‖f₂I‖ ^ 2 := by
    rw [WithLp.complexification_norm_sq_eq f, bastinCoronState_norm_sq, bastinCoronState_norm_sq]
    ring
  have hf1R_le : ‖f₁R‖ ≤ ‖f‖ :=
    le_of_sq_le_sq
      (by nlinarith [sq_nonneg ‖f₂R‖, sq_nonneg ‖f₁I‖, sq_nonneg ‖f₂I‖]) (norm_nonneg f)
  have hf2R_le : ‖f₂R‖ ≤ ‖f‖ :=
    le_of_sq_le_sq
      (by nlinarith [sq_nonneg ‖f₁R‖, sq_nonneg ‖f₁I‖, sq_nonneg ‖f₂I‖]) (norm_nonneg f)
  have hf1I_le : ‖f₁I‖ ≤ ‖f‖ :=
    le_of_sq_le_sq
      (by nlinarith [sq_nonneg ‖f₁R‖, sq_nonneg ‖f₂R‖, sq_nonneg ‖f₂I‖]) (norm_nonneg f)
  have hf2I_le : ‖f₂I‖ ≤ ‖f‖ :=
    le_of_sq_le_sq
      (by nlinarith [sq_nonneg ‖f₁R‖, sq_nonneg ‖f₂R‖, sq_nonneg ‖f₁I‖]) (norm_nonneg f)
  obtain ⟨hphi11_cont, hphi12_cont, hphi21_cont, hphi22_cont⟩ := continuous_bcPhi_entries M z
  let q₁ : ℝ → ℂ := fun y ↦ bcPhi11 M z (-y) * f₁ y - bcPhi12 M z (-y) * f₂ y
  let q₂ : ℝ → ℂ := fun y ↦ bcPhi21 M z (-y) * f₁ y - bcPhi22 M z (-y) * f₂ y
  obtain ⟨hq1R_ii, hq1I_ii⟩ := intervalIntegrable_complex_combo hL
    (hphi11_cont.comp continuous_neg) (hphi12_cont.comp continuous_neg) f₁R f₁I f₂R f₂I
  obtain ⟨hq2R_ii, hq2I_ii⟩ := intervalIntegrable_complex_combo hL
    (hphi21_cont.comp continuous_neg) (hphi22_cont.comp continuous_neg) f₁R f₁I f₂R f₂I
  let Q₁R : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, (q₁ y).re
  let Q₁I : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, (q₁ y).im
  let Q₂R : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, (q₂ y).re
  let Q₂I : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, (q₂ y).im
  let Q₁ : ℝ → ℂ := fun x ↦ ⟨Q₁R x, Q₁I x⟩
  let Q₂ : ℝ → ℂ := fun x ↦ ⟨Q₂R x, Q₂I x⟩
  have hdom_int : Integrable (fun y ↦ BΦ * (|f₁R y| + |f₁I y| + |f₂R y| + |f₂I y|))
      (volume.restrict (Set.Ioc 0 L)) :=
    ((((((Lp.memLp f₁R).integrable one_le_two).norm.add
      ((Lp.memLp f₁I).integrable one_le_two).norm).add
      ((Lp.memLp f₂R).integrable one_le_two).norm).add
      ((Lp.memLp f₂I).integrable one_le_two).norm).const_mul BΦ)
  have hdom_bound : ∫ y in Set.Ioc (0 : ℝ) L,
      BΦ * (|f₁R y| + |f₁I y| + |f₂R y| + |f₂I y|) ≤ 4 * BΦ * Real.sqrt L * ‖f‖ := by
    rw [integral_const_mul]
    have h1 : Integrable (fun y ↦ |f₁R y|) (volume.restrict (Set.Ioc 0 L)) :=
      ((Lp.memLp f₁R).integrable one_le_two).norm
    have h2 : Integrable (fun y ↦ |f₁I y|) (volume.restrict (Set.Ioc 0 L)) :=
      ((Lp.memLp f₁I).integrable one_le_two).norm
    have h3 : Integrable (fun y ↦ |f₂R y|) (volume.restrict (Set.Ioc 0 L)) :=
      ((Lp.memLp f₂R).integrable one_le_two).norm
    have h4 : Integrable (fun y ↦ |f₂I y|) (volume.restrict (Set.Ioc 0 L)) :=
      ((Lp.memLp f₂I).integrable one_le_two).norm
    have h12 : Integrable (fun y ↦ |f₁R y| + |f₁I y|) (volume.restrict (Set.Ioc 0 L)) := h1.add h2
    have h123 : Integrable (fun y ↦ |f₁R y| + |f₁I y| + |f₂R y|)
        (volume.restrict (Set.Ioc 0 L)) := h12.add h3
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
    have i1 := integral_abs_le_sqrt_mul_norm hL f₁R
    have i2 := integral_abs_le_sqrt_mul_norm hL f₁I
    have i3 := integral_abs_le_sqrt_mul_norm hL f₂R
    have i4 := integral_abs_le_sqrt_mul_norm hL f₂I
    have hsum : (∫ y in Set.Ioc 0 L, |f₁R y|) + (∫ y in Set.Ioc 0 L, |f₁I y|) +
        (∫ y in Set.Ioc 0 L, |f₂R y|) + (∫ y in Set.Ioc 0 L, |f₂I y|) ≤
        4 * Real.sqrt L * ‖f‖ := by
      have hsqnn : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L; nlinarith
    nlinarith
  have hq_pt : ∀ y ∈ Set.Icc 0 L,
      ‖q₁ y‖ ≤ BΦ * (|f₁R y| + |f₁I y| + |f₂R y| + |f₂I y|) ∧
      ‖q₂ y‖ ≤ BΦ * (|f₁R y| + |f₁I y| + |f₂R y| + |f₂I y|) := by
    intro y hy
    obtain ⟨h11, h12, h21, h22⟩ := hPhi_entry (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hf1_le : ‖f₁ y‖ ≤ |f₁R y| + |f₁I y| := by
      simpa [f₁, f₁R, f₁I] using Complex.norm_le_abs_re_add_abs_im (f₁ y)
    have hf2_le : ‖f₂ y‖ ≤ |f₂R y| + |f₂I y| := by
      simpa [f₂, f₂R, f₂I] using Complex.norm_le_abs_re_add_abs_im (f₂ y)
    constructor
    · calc ‖q₁ y‖ ≤ ‖bcPhi11 M z (-y)‖ * ‖f₁ y‖ + ‖bcPhi12 M z (-y)‖ * ‖f₂ y‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ BΦ * (|f₁R y| + |f₁I y|) + BΦ * (|f₂R y| + |f₂I y|) :=
            add_le_add (mul_le_mul h11 hf1_le (norm_nonneg _) hBΦ_pos.le)
              (mul_le_mul h12 hf2_le (norm_nonneg _) hBΦ_pos.le)
        _ = BΦ * (|f₁R y| + |f₁I y| + |f₂R y| + |f₂I y|) := by ring
    · calc ‖q₂ y‖ ≤ ‖bcPhi21 M z (-y)‖ * ‖f₁ y‖ + ‖bcPhi22 M z (-y)‖ * ‖f₂ y‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ BΦ * (|f₁R y| + |f₁I y|) + BΦ * (|f₂R y| + |f₂I y|) :=
            add_le_add (mul_le_mul h21 hf1_le (norm_nonneg _) hBΦ_pos.le)
              (mul_le_mul h22 hf2_le (norm_nonneg _) hBΦ_pos.le)
        _ = BΦ * (|f₁R y| + |f₁I y| + |f₂R y| + |f₂I y|) := by ring
  have hQ_bound : ∀ x ∈ Set.Icc 0 L,
      ‖Q₁ x‖ ≤ 8 * BΦ * Real.sqrt L * ‖f‖ ∧ ‖Q₂ x‖ ≤ 8 * BΦ * Real.sqrt L * ‖f‖ := by
    intro x hx
    have hcomp_bound : ∀ (g : ℝ → ℝ) (hg_ii : IntervalIntegrable g volume 0 L)
        (hg_le : ∀ y ∈ Set.Icc 0 L, |g y| ≤ BΦ * (|f₁R y| + |f₁I y| + |f₂R y| + |f₂I y|)),
        |∫ y in (0 : ℝ)..x, g y| ≤ 4 * BΦ * Real.sqrt L * ‖f‖ := by
      intro g hg_ii hg_le
      have hg_int : IntegrableOn g (Set.Ioc 0 L) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hg_ii
      rw [intervalIntegral.integral_of_le hx.1]
      calc |∫ y in Set.Ioc (0 : ℝ) x, g y|
          ≤ ∫ y in Set.Ioc (0 : ℝ) x, |g y| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := g) (μ := volume.restrict (Set.Ioc 0 x))
        _ ≤ ∫ y in Set.Ioc (0 : ℝ) L, |g y| :=
            setIntegral_mono_set hg_int.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall (Set.Ioc_subset_Ioc_right hx.2))
        _ ≤ ∫ y in Set.Ioc (0 : ℝ) L, BΦ * (|f₁R y| + |f₁I y| + |f₂R y| + |f₂I y|) := by
            refine integral_mono_ae hg_int.norm hdom_int ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
            exact hg_le y (Set.Ioc_subset_Icc_self hy)
        _ ≤ 4 * BΦ * Real.sqrt L * ‖f‖ := hdom_bound
    have h1R := hcomp_bound (fun y ↦ (q₁ y).re) hq1R_ii fun y hy ↦
      (Complex.abs_re_le_norm (q₁ y)).trans (hq_pt y hy).1
    have h1I := hcomp_bound (fun y ↦ (q₁ y).im) hq1I_ii fun y hy ↦
      (Complex.abs_im_le_norm (q₁ y)).trans (hq_pt y hy).1
    have h2R := hcomp_bound (fun y ↦ (q₂ y).re) hq2R_ii fun y hy ↦
      (Complex.abs_re_le_norm (q₂ y)).trans (hq_pt y hy).2
    have h2I := hcomp_bound (fun y ↦ (q₂ y).im) hq2I_ii fun y hy ↦
      (Complex.abs_im_le_norm (q₂ y)).trans (hq_pt y hy).2
    constructor
    · calc ‖Q₁ x‖ ≤ |Q₁R x| + |Q₁I x| := by
            simpa [Q₁] using Complex.norm_le_abs_re_add_abs_im (Q₁ x)
        _ ≤ 4 * BΦ * Real.sqrt L * ‖f‖ + 4 * BΦ * Real.sqrt L * ‖f‖ := add_le_add h1R h1I
        _ = 8 * BΦ * Real.sqrt L * ‖f‖ := by ring
    · calc ‖Q₂ x‖ ≤ |Q₂R x| + |Q₂I x| := by
            simpa [Q₂] using Complex.norm_le_abs_re_add_abs_im (Q₂ x)
        _ ≤ 4 * BΦ * Real.sqrt L * ‖f‖ + 4 * BΦ * Real.sqrt L * ‖f‖ := add_le_add h2R h2I
        _ = 8 * BΦ * Real.sqrt L * ‖f‖ := by ring
  let W₁L : ℂ := bcPhi11 M z L * Q₁ L + bcPhi12 M z L * Q₂ L
  let W₂L : ℂ := bcPhi21 M z L * Q₁ L + bcPhi22 M z L * Q₂ L
  let c : ℂ := -(W₁L - W₂L) / bcCharDet L M k z
  have hc_bound : ‖c‖ ≤ (32 * BΦ ^ 2 * Real.sqrt L / cΔ) * ‖f‖ := by
    obtain ⟨h11, h12, h21, h22⟩ := hPhi_entry L ⟨by linarith, le_rfl⟩
    obtain ⟨hQ1L, hQ2L⟩ := hQ_bound L ⟨hL.le, le_rfl⟩
    have hW1 : ‖W₁L‖ ≤ 16 * BΦ ^ 2 * Real.sqrt L * ‖f‖ := by
      calc ‖W₁L‖ ≤ ‖bcPhi11 M z L‖ * ‖Q₁ L‖ + ‖bcPhi12 M z L‖ * ‖Q₂ L‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ BΦ * (8 * BΦ * Real.sqrt L * ‖f‖) + BΦ * (8 * BΦ * Real.sqrt L * ‖f‖) :=
            add_le_add (mul_le_mul h11 hQ1L (norm_nonneg _) hBΦ_pos.le)
              (mul_le_mul h12 hQ2L (norm_nonneg _) hBΦ_pos.le)
        _ = 16 * BΦ ^ 2 * Real.sqrt L * ‖f‖ := by ring
    have hW2 : ‖W₂L‖ ≤ 16 * BΦ ^ 2 * Real.sqrt L * ‖f‖ := by
      calc ‖W₂L‖ ≤ ‖bcPhi21 M z L‖ * ‖Q₁ L‖ + ‖bcPhi22 M z L‖ * ‖Q₂ L‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ BΦ * (8 * BΦ * Real.sqrt L * ‖f‖) + BΦ * (8 * BΦ * Real.sqrt L * ‖f‖) :=
            add_le_add (mul_le_mul h21 hQ1L (norm_nonneg _) hBΦ_pos.le)
              (mul_le_mul h22 hQ2L (norm_nonneg _) hBΦ_pos.le)
        _ = 16 * BΦ ^ 2 * Real.sqrt L * ‖f‖ := by ring
    rw [show ‖c‖ = ‖W₁L - W₂L‖ / ‖bcCharDet L M k z‖ by simp only [c, norm_div, norm_neg]]
    calc ‖W₁L - W₂L‖ / ‖bcCharDet L M k z‖
        ≤ (‖W₁L‖ + ‖W₂L‖) / cΔ :=
          div_le_div₀ (by positivity) (norm_sub_le _ _) hcΔ hdet_ge
      _ ≤ (32 * BΦ ^ 2 * Real.sqrt L * ‖f‖) / cΔ :=
          div_le_div_of_nonneg_right (by linarith) hcΔ.le
      _ = (32 * BΦ ^ 2 * Real.sqrt L / cΔ) * ‖f‖ := by ring
  let U₁ : ℝ → ℂ := fun x ↦ bcPhi11 M z x * ((k : ℂ) * c + Q₁ x) + bcPhi12 M z x * (c + Q₂ x)
  let U₂ : ℝ → ℂ := fun x ↦ bcPhi21 M z x * ((k : ℂ) * c + Q₁ x) + bcPhi22 M z x * (c + Q₂ x)
  have hU_bound : ∀ x ∈ Set.Icc 0 L, ‖U₁ x‖ ≤ Kpt * ‖f‖ ∧ ‖U₂ x‖ ≤ Kpt * ‖f‖ := by
    intro x hx
    obtain ⟨h11, h12, h21, h22⟩ := hPhi_entry x ⟨by linarith [hx.1], hx.2⟩
    obtain ⟨hQ1x, hQ2x⟩ := hQ_bound x hx
    have hkc : ‖(k : ℂ) * c + Q₁ x‖ ≤
        (|k| * (32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 8 * BΦ * Real.sqrt L) * ‖f‖ := by
      calc ‖(k : ℂ) * c + Q₁ x‖ ≤ |k| * ‖c‖ + ‖Q₁ x‖ :=
            (norm_add_le _ _).trans (by simp)
        _ ≤ |k| * ((32 * BΦ ^ 2 * Real.sqrt L / cΔ) * ‖f‖) + 8 * BΦ * Real.sqrt L * ‖f‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hc_bound (abs_nonneg k)) hQ1x
        _ = (|k| * (32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 8 * BΦ * Real.sqrt L) * ‖f‖ := by ring
    have hc2 : ‖c + Q₂ x‖ ≤
        ((32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 8 * BΦ * Real.sqrt L) * ‖f‖ := by
      calc ‖c + Q₂ x‖ ≤ ‖c‖ + ‖Q₂ x‖ := norm_add_le _ _
        _ ≤ (32 * BΦ ^ 2 * Real.sqrt L / cΔ) * ‖f‖ + 8 * BΦ * Real.sqrt L * ‖f‖ :=
            add_le_add hc_bound hQ2x
        _ = ((32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 8 * BΦ * Real.sqrt L) * ‖f‖ := by ring
    constructor
    · calc ‖U₁ x‖ ≤ ‖bcPhi11 M z x‖ * ‖(k : ℂ) * c + Q₁ x‖ +
              ‖bcPhi12 M z x‖ * ‖c + Q₂ x‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ BΦ * ((|k| * (32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 8 * BΦ * Real.sqrt L) * ‖f‖) +
            BΦ * (((32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 8 * BΦ * Real.sqrt L) * ‖f‖) :=
            add_le_add (mul_le_mul h11 hkc (norm_nonneg _) hBΦ_pos.le)
              (mul_le_mul h12 hc2 (norm_nonneg _) hBΦ_pos.le)
        _ = Kpt * ‖f‖ := by dsimp [Kpt]; ring
    · calc ‖U₂ x‖ ≤ ‖bcPhi21 M z x‖ * ‖(k : ℂ) * c + Q₁ x‖ +
              ‖bcPhi22 M z x‖ * ‖c + Q₂ x‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ BΦ * ((|k| * (32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 8 * BΦ * Real.sqrt L) * ‖f‖) +
            BΦ * (((32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 8 * BΦ * Real.sqrt L) * ‖f‖) :=
            add_le_add (mul_le_mul h21 hkc (norm_nonneg _) hBΦ_pos.le)
              (mul_le_mul h22 hc2 (norm_nonneg _) hBΦ_pos.le)
        _ = Kpt * ‖f‖ := by dsimp [Kpt]; ring
  have hQ₁_ac : AbsolutelyContinuousOnInterval Q₁ 0 L :=
    ac_mk_complex (hq1R_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
      (hq1I_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hQ₂_ac : AbsolutelyContinuousOnInterval Q₂ 0 L :=
    ac_mk_complex (hq2R_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
      (hq2I_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hkc_ac : AbsolutelyContinuousOnInterval (fun x ↦ (k : ℂ) * c + Q₁ x) 0 L :=
    (contDiffOn_const (c := (k : ℂ) * c)).absolutelyContinuousOnInterval.add hQ₁_ac
  have hc2_ac : AbsolutelyContinuousOnInterval (fun x ↦ c + Q₂ x) 0 L :=
    (contDiffOn_const (c := c)).absolutelyContinuousOnInterval.add hQ₂_ac
  have hU₁_ac : AbsolutelyContinuousOnInterval U₁ 0 L :=
    ((ac_of_hasDerivAt_continuous (hasDerivAt_bcPhi11 M z) (by fun_prop)).smul hkc_ac).add
      ((ac_of_hasDerivAt_continuous (hasDerivAt_bcPhi12 M z) (by fun_prop)).smul hc2_ac)
  have hU₂_ac : AbsolutelyContinuousOnInterval U₂ 0 L :=
    ((ac_of_hasDerivAt_continuous (hasDerivAt_bcPhi21 M z) (by fun_prop)).smul hkc_ac).add
      ((ac_of_hasDerivAt_continuous (hasDerivAt_bcPhi22 M z) (by fun_prop)).smul hc2_ac)
  have hQ_deriv : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)),
      HasDerivAt Q₁ (q₁ x) x ∧ HasDerivAt Q₂ (q₂ x) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hq1R_ii.ae_hasDerivAt_integral, hq1I_ii.ae_hasDerivAt_integral,
      hq2R_ii.ae_hasDerivAt_integral, hq2I_ii.ae_hasDerivAt_integral]
      with x h1R h1I h2R h2I hmem
    have hx_uIcc : x ∈ Set.uIcc 0 L := Set.uIcc_of_le hL.le ▸ Set.Ioo_subset_Icc_self hmem
    have h0_uIcc : (0 : ℝ) ∈ Set.uIcc 0 L := Set.uIcc_of_le hL.le ▸ ⟨le_rfl, hL.le⟩
    exact ⟨hasDerivAt_mk_complex (h1R hx_uIcc 0 h0_uIcc) (h1I hx_uIcc 0 h0_uIcc),
      hasDerivAt_mk_complex (h2R hx_uIcc 0 h0_uIcc) (h2I hx_uIcc 0 h0_uIcc)⟩
  have hU_deriv : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)),
      HasDerivAt U₁ (-z * U₁ x - (M : ℂ) * U₂ x + f₁ x) x ∧
      HasDerivAt U₂ ((M : ℂ) * U₁ x + z * U₂ x - f₂ x) x := by
    filter_upwards [hQ_deriv] with x ⟨hdQ1, hdQ2⟩
    constructor
    · refine (((hasDerivAt_bcPhi11 M z x).mul (hdQ1.const_add _)).add
        ((hasDerivAt_bcPhi12 M z x).mul (hdQ2.const_add _))).congr_deriv ?_
      dsimp only [U₁, U₂, q₁, q₂]
      linear_combination f₁ x * bcPhi_mul_neg_11 M z x - f₂ x * bcPhi_mul_neg_12 M z x
    · refine (((hasDerivAt_bcPhi21 M z x).mul (hdQ1.const_add _)).add
        ((hasDerivAt_bcPhi22 M z x).mul (hdQ2.const_add _))).congr_deriv ?_
      dsimp only [U₁, U₂, q₁, q₂]
      linear_combination f₁ x * bcPhi_mul_neg_21 M z x - f₂ x * bcPhi_mul_neg_22 M z x
  have hU_bc0 : U₁ 0 = (k : ℂ) * U₂ 0 := by
    have hQ10 : Q₁ 0 = 0 := by apply Complex.ext <;> simp [Q₁, Q₁R, Q₁I]
    have hQ20 : Q₂ 0 = 0 := by apply Complex.ext <;> simp [Q₂, Q₂R, Q₂I]
    simp [U₁, U₂, hQ10, hQ20]
  have hU_bcL : U₂ L = U₁ L := by
    have hdiff : U₁ L - U₂ L = c * bcCharDet L M k z + (W₁L - W₂L) := by
      rw [← bcPhi_boundary_diff]; dsimp only [U₁, U₂, W₁L, W₂L]; ring
    rw [div_mul_cancel₀ _ hdet_ne, neg_add_cancel] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  exact ⟨U₁, U₂, hU_bound, hU₁_ac, hU₂_ac, hU_deriv, hU_bc0, hU_bcL⟩

private lemma exists_resolvent_sol_of_bounds {L M k cΔ CΦ : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hcΔ : 0 < cΔ) (hCΦ : 0 < CΦ) {z : ℂ}
    (hdet_ge : cΔ ≤ ‖bcCharDet L M k z‖)
    (hPhi_le : ∀ x ∈ Set.Icc (-L) L,
      ‖bcCs M z x‖ ≤ CΦ ∧ ‖bcSn M z x‖ ≤ CΦ ∧ ‖z * bcSn M z x‖ ≤ CΦ)
    (f : BastinCoronStateℂ L) :
    ∃ (u : BastinCoronStateℂ L) (hu : u ∈ (bcComplexGen hL M k).domain),
      z • u - bcComplexGen hL M k ⟨u, hu⟩ = f ∧
      ‖u‖ ≤ stripResolventBound L M k cΔ CΦ * ‖f‖ := by
  set BΦ : ℝ := (2 + M) * CΦ
  set Kpt : ℝ := BΦ * ((|k| + 1) * (32 * BΦ ^ 2 * Real.sqrt L / cΔ) + 16 * BΦ * Real.sqrt L)
  have hKpt_nn : 0 ≤ Kpt := by dsimp [Kpt, BΦ]; positivity
  let f₁R : IntervalL2 0 L := f.ofLp.re.ofLp.1
  let f₂R : IntervalL2 0 L := f.ofLp.re.ofLp.2
  let f₁I : IntervalL2 0 L := f.ofLp.im.ofLp.1
  let f₂I : IntervalL2 0 L := f.ofLp.im.ofLp.2
  obtain ⟨U₁, U₂, hU_bound, hU₁_ac, hU₂_ac, hU_deriv, hU_bc0, hU_bcL⟩ :=
    exists_variation_of_constants_ac hL hM hcΔ hCΦ hdet_ge hPhi_le f
  have hU₁R_memLp : MemLp (fun x ↦ (U₁ x).re) 2 (volume.restrict (Set.Ioo 0 L)) :=
    memLp_of_continuousOn_Ioo (Set.uIcc_of_le hL.le ▸ (ac_re_comp hU₁_ac).continuousOn)
  have hU₁I_memLp : MemLp (fun x ↦ (U₁ x).im) 2 (volume.restrict (Set.Ioo 0 L)) :=
    memLp_of_continuousOn_Ioo (Set.uIcc_of_le hL.le ▸ (ac_im_comp hU₁_ac).continuousOn)
  have hU₂R_memLp : MemLp (fun x ↦ (U₂ x).re) 2 (volume.restrict (Set.Ioo 0 L)) :=
    memLp_of_continuousOn_Ioo (Set.uIcc_of_le hL.le ▸ (ac_re_comp hU₂_ac).continuousOn)
  have hU₂I_memLp : MemLp (fun x ↦ (U₂ x).im) 2 (volume.restrict (Set.Ioo 0 L)) :=
    memLp_of_continuousOn_Ioo (Set.uIcc_of_le hL.le ▸ (ac_im_comp hU₂_ac).continuousOn)
  let g₁R : ℝ → ℝ := fun x ↦ -(z.re * (U₁ x).re - z.im * (U₁ x).im) - M * (U₂ x).re + f₁R x
  let g₁I : ℝ → ℝ := fun x ↦ -(z.im * (U₁ x).re + z.re * (U₁ x).im) - M * (U₂ x).im + f₁I x
  let g₂R : ℝ → ℝ := fun x ↦ M * (U₁ x).re + (z.re * (U₂ x).re - z.im * (U₂ x).im) - f₂R x
  let g₂I : ℝ → ℝ := fun x ↦ M * (U₁ x).im + (z.im * (U₂ x).re + z.re * (U₂ x).im) - f₂I x
  have memLp_Ioo : ∀ w : IntervalL2 0 L,
      MemLp (w : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 L)) := fun w ↦ by
    rw [restrict_Ioo_eq_Ioc'' L]; exact Lp.memLp w
  have hg₁R_lp : MemLp g₁R 2 (volume.restrict (Set.Ioo 0 L)) :=
    ((((hU₁R_memLp.const_mul z.re).sub (hU₁I_memLp.const_mul z.im)).neg).sub
      (hU₂R_memLp.const_mul M)).add (memLp_Ioo f₁R)
  have hg₁I_lp : MemLp g₁I 2 (volume.restrict (Set.Ioo 0 L)) :=
    ((((hU₁R_memLp.const_mul z.im).add (hU₁I_memLp.const_mul z.re)).neg).sub
      (hU₂I_memLp.const_mul M)).add (memLp_Ioo f₁I)
  have hg₂R_lp : MemLp g₂R 2 (volume.restrict (Set.Ioo 0 L)) :=
    ((hU₁R_memLp.const_mul M).add
      ((hU₂R_memLp.const_mul z.re).sub (hU₂I_memLp.const_mul z.im))).sub (memLp_Ioo f₂R)
  have hg₂I_lp : MemLp g₂I 2 (volume.restrict (Set.Ioo 0 L)) :=
    ((hU₁I_memLp.const_mul M).add
      ((hU₂R_memLp.const_mul z.im).add (hU₂I_memLp.const_mul z.re))).sub (memLp_Ioo f₂I)
  obtain ⟨u₁R, hu₁R_v, hu₁R_g, hu₁R_tr⟩ := exists_w1p_of_ac_deriv hL (ac_re_comp hU₁_ac) hg₁R_lp
    (by filter_upwards [hU_deriv] with x hx
        refine (hasDerivAt_re_comp hx.1).congr_deriv ?_; simp [g₁R, f₁R])
  obtain ⟨u₁I, hu₁I_v, hu₁I_g, hu₁I_tr⟩ := exists_w1p_of_ac_deriv hL (ac_im_comp hU₁_ac) hg₁I_lp
    (by filter_upwards [hU_deriv] with x hx
        refine (hasDerivAt_im_comp hx.1).congr_deriv ?_; simp [g₁I, f₁I]; ring)
  obtain ⟨u₂R, hu₂R_v, hu₂R_g, hu₂R_tr⟩ := exists_w1p_of_ac_deriv hL (ac_re_comp hU₂_ac) hg₂R_lp
    (by filter_upwards [hU_deriv] with x hx
        refine (hasDerivAt_re_comp hx.2).congr_deriv ?_; simp [g₂R, f₂R])
  obtain ⟨u₂I, hu₂I_v, hu₂I_g, hu₂I_tr⟩ := exists_w1p_of_ac_deriv hL (ac_im_comp hU₂_ac) hg₂I_lp
    (by filter_upwards [hU_deriv] with x hx
        refine (hasDerivAt_im_comp hx.2).congr_deriv ?_; simp [g₂I, f₂I]; ring)
  let uRe : BastinCoronState L := w1pToBastinCoronState (u₁R, u₂R)
  let uIm : BastinCoronState L := w1pToBastinCoronState (u₁I, u₂I)
  let u : BastinCoronStateℂ L := WithLp.toLp 2 ⟨uRe, uIm⟩
  have huRe_dom : uRe ∈ bastinCoronDomain hL k := by
    rw [w1pToBastinCoronState_mem_bastinCoronDomain_iff, hu₁R_tr, hu₂R_tr]
    exact ⟨by simpa using congrArg Complex.re hU_bc0, congrArg Complex.re hU_bcL⟩
  have huIm_dom : uIm ∈ bastinCoronDomain hL k := by
    rw [w1pToBastinCoronState_mem_bastinCoronDomain_iff, hu₁I_tr, hu₂I_tr]
    exact ⟨by simpa using congrArg Complex.im hU_bc0, congrArg Complex.im hU_bcL⟩
  have hu_dom : u ∈ (bcComplexGen hL M k).domain :=
    (mem_bastinCoronSemigroupℂ_domain_iff hL M k u).mpr ⟨huRe_dom, huIm_dom⟩
  have hv1R : (uRe.ofLp.1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] fun x ↦ (U₁ x).re :=
    (coeFn_w1pToBastinCoronState_fst (u₁R, u₂R)).trans
      (ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L).symm) hu₁R_v)
  have hv2R : (uRe.ofLp.2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] fun x ↦ (U₂ x).re :=
    (coeFn_w1pToBastinCoronState_snd (u₁R, u₂R)).trans
      (ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L).symm) hu₂R_v)
  have hv1I : (uIm.ofLp.1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] fun x ↦ (U₁ x).im :=
    (coeFn_w1pToBastinCoronState_fst (u₁I, u₂I)).trans
      (ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L).symm) hu₁I_v)
  have hv2I : (uIm.ofLp.2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] fun x ↦ (U₂ x).im :=
    (coeFn_w1pToBastinCoronState_snd (u₁I, u₂I)).trans
      (ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L).symm) hu₂I_v)
  refine ⟨u, hu_dom, ?_, ?_⟩
  · have hA_eq := bastinCoronSemigroupℂ_complexGenerator_apply hL M k ⟨u, hu_dom⟩
    dsimp only at hA_eq
    have hAR := bastinCoronOp_apply hL M k ⟨uRe, bastinCoronOp_domain hL M k ▸ huRe_dom⟩ rfl
    have hAI := bastinCoronOp_apply hL M k ⟨uIm, bastinCoronOp_domain hL M k ▸ huIm_dom⟩ rfl
    apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext
    · rw [WithLp.ofLp_sub, TauCeti.Complexification.sub_re, WithLp.ofLp_smul,
        TauCeti.Complexification.smul_re, hA_eq]
      change z.re • uRe - z.im • uIm -
        bastinCoronOp hL M k ⟨uRe, bastinCoronOp_domain hL M k ▸ huRe_dom⟩ = f.ofLp.re
      rw [hAR, show z.re • uRe - z.im • uIm = z.re • uRe + (-z.im) • uIm by
        rw [neg_smul, sub_eq_add_neg]]
      refine bastinCoronState_eq_of_ae z.re (-z.im) uRe uIm uRe f.ofLp.re _ _ ?_ ?_
      · filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient u₁R),
          hv1R, hv2R, hv1I, ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L).symm) hu₁R_g]
          with x hgl h1 h2 h3 hg
        rw [hgl, h1, h2, h3, hg]; dsimp only [g₁R, f₁R]; ring
      · filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient u₂R),
          hv1R, hv2R, hv2I, ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L).symm) hu₂R_g]
          with x hgl h1 h2 h3 hg
        rw [hgl, h1, h2, h3, hg]; dsimp only [g₂R, f₂R]; ring
    · rw [WithLp.ofLp_sub, TauCeti.Complexification.sub_im, WithLp.ofLp_smul,
        TauCeti.Complexification.smul_im, hA_eq]
      change z.im • uRe + z.re • uIm -
        bastinCoronOp hL M k ⟨uIm, bastinCoronOp_domain hL M k ▸ huIm_dom⟩ = f.ofLp.im
      rw [hAI]
      refine bastinCoronState_eq_of_ae z.im z.re uRe uIm uIm f.ofLp.im _ _ ?_ ?_
      · filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient u₁I),
          hv1R, hv1I, hv2I, ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L).symm) hu₁I_g]
          with x hgl h1 h2 h3 hg
        rw [hgl, h1, h2, h3, hg]; dsimp only [g₁I, f₁I]; ring
      · filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient u₂I),
          hv2R, hv1I, hv2I, ae_mono (le_of_eq (restrict_Ioo_eq_Ioc'' L).symm) hu₂I_g]
          with x hgl h1 h2 h3 hg
        rw [hgl, h1, h2, h3, hg]; dsimp only [g₂I, f₂I]; ring
  · have hn1R : ‖uRe.ofLp.1‖ ≤ Kpt * ‖f‖ * Real.sqrt L :=
      norm_lp_le_of_bound hL (mul_nonneg hKpt_nn (norm_nonneg f)) uRe.ofLp.1 hv1R
        fun x hx ↦ (Complex.abs_re_le_norm (U₁ x)).trans (hU_bound x hx).1
    have hn2R : ‖uRe.ofLp.2‖ ≤ Kpt * ‖f‖ * Real.sqrt L :=
      norm_lp_le_of_bound hL (mul_nonneg hKpt_nn (norm_nonneg f)) uRe.ofLp.2 hv2R
        fun x hx ↦ (Complex.abs_re_le_norm (U₂ x)).trans (hU_bound x hx).2
    have hn1I : ‖uIm.ofLp.1‖ ≤ Kpt * ‖f‖ * Real.sqrt L :=
      norm_lp_le_of_bound hL (mul_nonneg hKpt_nn (norm_nonneg f)) uIm.ofLp.1 hv1I
        fun x hx ↦ (Complex.abs_im_le_norm (U₁ x)).trans (hU_bound x hx).1
    have hn2I : ‖uIm.ofLp.2‖ ≤ Kpt * ‖f‖ * Real.sqrt L :=
      norm_lp_le_of_bound hL (mul_nonneg hKpt_nn (norm_nonneg f)) uIm.ofLp.2 hv2I
        fun x hx ↦ (Complex.abs_im_le_norm (U₂ x)).trans (hU_bound x hx).2
    have hsq : ‖u‖ ^ 2 ≤ (stripResolventBound L M k cΔ CΦ * ‖f‖) ^ 2 := by
      rw [WithLp.complexification_norm_sq_eq u, WithLp.ofLp_toLp,
        bastinCoronState_norm_sq, bastinCoronState_norm_sq]
      have hconst : stripResolventBound L M k cΔ CΦ * ‖f‖ =
          2 * (Kpt * ‖f‖ * Real.sqrt L) := by
        unfold stripResolventBound; dsimp only [Kpt, BΦ]; ring
      rw [hconst]
      nlinarith [norm_nonneg uRe.ofLp.1, norm_nonneg uRe.ofLp.2,
        norm_nonneg uIm.ofLp.1, norm_nonneg uIm.ofLp.2]
    exact le_of_sq_le_sq hsq
      (mul_nonneg (stripResolventBound_nonneg hL hM hcΔ hCΦ) (norm_nonneg f))

private lemma mem_resolventSet_and_norm_le_of_injective_surjective
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →ₗ.[ℂ] H) {z : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hinj : Function.Injective fun u : A.domain ↦ z • (u : H) - A u)
    (hsurj : ∀ f : H, ∃ (u : H) (hu : u ∈ A.domain), z • u - A ⟨u, hu⟩ = f ∧ ‖u‖ ≤ C * ‖f‖) :
    z ∈ A.resolventSet ∧ ‖LinearPMap.resolvent A z‖ ≤ C := by
  let Rf : H → H := fun f ↦ (hsurj f).choose
  have hRf_dom : ∀ f, Rf f ∈ A.domain := fun f ↦ (hsurj f).choose_spec.choose
  have hRf_eq : ∀ f, z • Rf f - A ⟨Rf f, hRf_dom f⟩ = f :=
    fun f ↦ (hsurj f).choose_spec.choose_spec.1
  have hRf_norm : ∀ f, ‖Rf f‖ ≤ C * ‖f‖ :=
    fun f ↦ (hsurj f).choose_spec.choose_spec.2
  let Rlin : H →ₗ[ℂ] H :=
    { toFun := Rf
      map_add' := fun f g ↦ by
        let x : A.domain := ⟨Rf (f + g), hRf_dom (f + g)⟩
        let y : A.domain := ⟨Rf f, hRf_dom f⟩ + ⟨Rf g, hRf_dom g⟩
        have hy : z • (y : H) - A y = f + g := by
          dsimp only [y]
          rw [Submodule.coe_add, smul_add, A.map_add,
            show z • Rf f + z • Rf g -
                (A ⟨Rf f, hRf_dom f⟩ + A ⟨Rf g, hRf_dom g⟩) =
              (z • Rf f - A ⟨Rf f, hRf_dom f⟩) + (z • Rf g - A ⟨Rf g, hRf_dom g⟩) by abel,
            hRf_eq f, hRf_eq g]
        exact congrArg Subtype.val (hinj (a₁ := x) (a₂ := y) ((hRf_eq (f + g)).trans hy.symm))
      map_smul' := fun α f ↦ by
        let x : A.domain := ⟨Rf (α • f), hRf_dom (α • f)⟩
        let y : A.domain := α • (⟨Rf f, hRf_dom f⟩ : A.domain)
        have hy : z • (y : H) - A y = α • f := by
          dsimp only [y]
          rw [Submodule.coe_smul, smul_comm, A.map_smul, ← smul_sub, hRf_eq f]
        exact congrArg Subtype.val (hinj (a₁ := x) (a₂ := y) ((hRf_eq (α • f)).trans hy.symm)) }
  let R : H →L[ℂ] H := Rlin.mkContinuous C hRf_norm
  have hIsRes : LinearPMap.IsResolventAt A z R :=
    { mem_domain := hRf_dom
      smul_sub_apply := hRf_eq
      apply_smul_sub := fun x ↦ by
        let y : A.domain := ⟨R (z • (x : H) - A x), hRf_dom _⟩
        exact congrArg Subtype.val (hinj (a₁ := y) (a₂ := x) (hRf_eq (z • (x : H) - A x))) }
  refine ⟨hIsRes.mem_resolventSet, ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hIsRes]
  exact LinearMap.mkContinuous_norm_le Rlin hC hRf_norm

/-- If `|bcCharDet L M k z| ≥ cΔ > 0` and the fundamental matrix entries are bounded by `CΦ`
on `[-L, L]`, then `z` lies in the resolvent set of `bcComplexGen hL M k` with resolvent norm
bounded by `stripResolventBound L M k cΔ CΦ`. -/
theorem mem_resolventSet_and_norm_le_of_bounds {L M k cΔ CΦ : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hcΔ : 0 < cΔ) (hCΦ : 0 < CΦ) {z : ℂ}
    (hdet_ge : cΔ ≤ ‖bcCharDet L M k z‖)
    (hPhi_le : ∀ x ∈ Set.Icc (-L) L,
      ‖bcCs M z x‖ ≤ CΦ ∧ ‖bcSn M z x‖ ≤ CΦ ∧ ‖z * bcSn M z x‖ ≤ CΦ) :
    z ∈ (bcComplexGen hL M k).resolventSet ∧
      ‖LinearPMap.resolvent (bcComplexGen hL M k) z‖ ≤ stripResolventBound L M k cΔ CΦ := by
  have hdet_ne : bcCharDet L M k z ≠ 0 := norm_pos_iff.mp (hcΔ.trans_le hdet_ge)
  exact mem_resolventSet_and_norm_le_of_injective_surjective (bcComplexGen hL M k)
    (stripResolventBound_nonneg hL hM hcΔ hCΦ)
    (smul_sub_complexGenerator_injective hL hdet_ne (M := M) (k := k))
    (exists_resolvent_sol_of_bounds hL hM hcΔ hCΦ hdet_ge hPhi_le)


end HyperbolicBalance
end arxiv_2410_00671
end Papers
