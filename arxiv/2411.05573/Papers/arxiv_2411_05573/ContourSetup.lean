module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2411_05573.ExtremaBijection
public import Papers.arxiv_2411_05573.PerronAk
public import Papers.arxiv_2411_05573.VerticalIntegrals
public import Papers.arxiv_2411_05573.Z1Function

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StechkinZeroFree
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Papers.arxiv_2411_05573.LogDerivExpansion
import Papers.arxiv_2411_05573.SecondMoment
import Papers.arxiv_2411_05573.StationaryPhase
import Papers.arxiv_2411_05573.StationaryPhaseQuarter
import Papers.arxiv_2411_05573.VerticalTruncation
import Papers.arxiv_2411_05573.Z1CriticalLine
import Papers.arxiv_2411_05573.Z1HorizontalLine

/-!
# Cauchy Contour Reduction, `J₀` Cancellation, and Reduction to `J_k`

Formalization of Sections 4.2–4.3 (`main.tex`, lines 391–525) of
Hughes–Lugmayer–Pearce-Crump (`arXiv:2411.05573`):
1. Rectangular Cauchy residue theorem on `[1 - c, c] × [y₀, T']` (`c = 1 + (log T)⁻¹`), left-edge
   reflection, and twisted contour shift (`extremaSecondMomentSum_eq_two_re_intI1_add_twisted`).
2. Stationary-phase evaluation of `J₀` (`intJ0_eq_neg_partialSumA0_add_isBigO`, `intJ0_asymp` for
   Eq. `\label{eq:J0}`), cancellation lemma (`two_intJ0_add_twistedSecondMoment_isBigO`), and
   Eq. `\label{eq:ZetaSumInTermsOfJk}` (`extremaSecondMomentSum_eq_two_re_tsum_intJkFrom`,
   `exists_cutoffK2_extremaSecondMomentSum_sub_two_re_sum_intJkFrom`).

Each RH-dependent result is proved conditionally as `*_of_rh` under `(hRH : RiemannHypothesis)`
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and instantiated
unconditionally as the headline theorem using `RiemannZeta.riemannHypothesis` (from
`PaperLib.NumberTheory.LFunctions.RiemannHypothesis`). `intJ0_eq_neg_partialSumA0_add_isBigO`
is proved unconditionally using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_05573.extremaSecondMomentSum_eq_two_re_intI1_add_twisted_of_rh`,
  `Papers.arxiv_2411_05573.extremaSecondMomentSum_eq_two_re_intI1_add_twisted`.
- `Papers.arxiv_2411_05573.intJ0_eq_neg_partialSumA0_add_isBigO`.
- `Papers.arxiv_2411_05573.intJ0_asymp_of_rh`,
  `Papers.arxiv_2411_05573.intJ0_asymp`,
  `Papers.arxiv_2411_05573.two_intJ0_add_twistedSecondMoment_isBigO_of_rh`,
  `Papers.arxiv_2411_05573.two_intJ0_add_twistedSecondMoment_isBigO`.
- `Papers.arxiv_2411_05573.extremaSecondMomentSum_eq_two_re_tsum_intJkFrom_of_rh`,
  `Papers.arxiv_2411_05573.extremaSecondMomentSum_eq_two_re_tsum_intJkFrom`.
- `Papers.arxiv_2411_05573.exists_cutoffK2_extremaSecondMomentSum_sub_two_re_sum_intJkFrom_of_rh`
  and
  `Papers.arxiv_2411_05573.exists_cutoffK2_extremaSecondMomentSum_sub_two_re_sum_intJkFrom`.

## Source correspondence

- `main.tex` (lines 391–525): Cauchy contour reduction, `J₀` evaluation, cancellation lemma,
  and reduction to `J_k`.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Metric Real Set Topology
open PaperLib
open scoped ArithmeticFunction ArithmeticFunction.zeta BigOperators

namespace Papers.arxiv_2411_05573

/-! ### Section 3: Rectangular Cauchy Residue Theorem & Contour Manipulations -/

private lemma logDeriv_prod_sub_pow (S : Finset ℂ) (m : ℂ → ℕ) {z : ℂ} (hz : ∀ ρ ∈ S, z ≠ ρ) :
    logDeriv (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z = ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
  induction S using Finset.cons_induction with
  | empty => simp [logDeriv_apply]
  | cons a s has ih =>
    have ha_ne : z ≠ a := hz a (Finset.mem_cons_self _ _)
    have hs_ne : ∀ ρ ∈ s, z ≠ ρ := fun ρ hρ ↦ hz ρ (Finset.mem_cons_of_mem hρ)
    have hfun : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        fun w : ℂ ↦ (w - a) ^ m a * ∏ ρ ∈ s, (w - ρ) ^ m ρ := by ext w; rw [Finset.prod_cons]
    have hpow_ld : logDeriv (fun w : ℂ ↦ (w - a) ^ m a) z = (m a : ℂ) / (z - a) := by
      have hd : HasDerivAt (fun w : ℂ ↦ (w - a) ^ m a) ((m a : ℂ) * (z - a) ^ (m a - 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const a).fun_pow (m a)
      rw [logDeriv_apply, hd.deriv]
      cases hm : m a with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ']; field_simp [sub_ne_zero.mpr ha_ne]
    have hmul := logDeriv_fun_mul z (f := fun w : ℂ ↦ (w - a) ^ m a)
      (g := fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ)
      (pow_ne_zero _ (sub_ne_zero.mpr ha_ne))
      (Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hs_ne ρ hρ)))
      (by fun_prop) (by fun_prop)
    rw [hfun, hmul, hpow_ld, ih hs_ne, Finset.sum_cons]

private lemma logDeriv_Z1_of_fac {S : Finset ℂ} {q : ℂ → ℂ} {s : ℂ} (hs : 0 < s.im)
    (hfac : ∀ z : ℂ, 0 < z.im → Z1 z = (∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Z1 ρ) * q z)
    (hq_an : AnalyticAt ℂ q s) (hq_ne : q s ≠ 0) (hs_notS : ∀ ρ ∈ S, s ≠ ρ) :
    logDeriv Z1 s = (∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ)) + logDeriv q s := by
  have hnhds : Z1 =ᶠ[𝓝 s] fun z ↦ (∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Z1 ρ) * q z := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hs] with z hz
    exact hfac z hz
  have hmul := logDeriv_fun_mul s (f := fun z : ℂ ↦ ∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Z1 ρ)
    (g := q)
    (Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hs_notS ρ hρ)))
    hq_ne (by fun_prop) hq_an.differentiableAt
  rw [logDeriv_apply, hnhds.deriv_eq, hnhds.self_of_nhds, ← logDeriv_apply, hmul,
    logDeriv_prod_sub_pow S (analyticOrderNatAt Z1) hs_notS]

private lemma logDeriv_Z1_conj {s : ℂ} (hs : 0 < s.im) :
    logDeriv Z1 (conj s) = conj (logDeriv Z1 s) := by
  have hd : HasDerivAt Z1 (conj (deriv Z1 s)) (conj s) := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hmap : Tendsto (starRingEnd ℂ) (𝓝[≠] (conj s)) (𝓝[≠] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_conj.tendsto (conj s)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with z hz h
            exact hz ((starRingEnd ℂ).injective (by simpa using h)))
    refine (((Complex.continuous_conj.tendsto (deriv Z1 s)).comp
      (hasDerivAt_iff_tendsto_slope.mp
        (analyticOnNhd_Z1_upperHalf s hs).differentiableAt.hasDerivAt)).comp hmap).congr fun z ↦ ?_
    simp only [Function.comp_apply, slope_def_field, Z1_conj, map_div₀, map_sub, Complex.conj_conj]
  rw [logDeriv_apply, logDeriv_apply, hd.deriv, Z1_conj, map_div₀]

private noncomputable def rectBdry (a b y₁ y₂ : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x : ℝ in a..b, f ((x : ℂ) + (y₂ : ℂ) * I)) +
    I * (∫ y : ℝ in y₁..y₂, f ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in y₁..y₂, f ((a : ℂ) + (y : ℂ) * I))

private def RectInt (a b y₁ y₂ : ℝ) (f : ℂ → ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y₁ : ℂ) * I)) volume a b ∧
  IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y₂ : ℂ) * I)) volume a b ∧
  IntervalIntegrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)) volume y₁ y₂ ∧
  IntervalIntegrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)) volume y₁ y₂

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  have heq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp [Finset.sum_apply]
  rw [heq]; exact IntervalIntegrable.sum s h

private lemma rectInt_sum {ι : Type*} (S : Finset ι) {a b y₁ y₂ : ℝ} {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ S, RectInt a b y₁ y₂ (f i)) : RectInt a b y₁ y₂ (fun s ↦ ∑ i ∈ S, f i s) :=
  ⟨intervalIntegrable_finset_sum S fun i hi ↦ (h i hi).1,
    intervalIntegrable_finset_sum S fun i hi ↦ (h i hi).2.1,
    intervalIntegrable_finset_sum S fun i hi ↦ (h i hi).2.2.1,
    intervalIntegrable_finset_sum S fun i hi ↦ (h i hi).2.2.2⟩

private lemma rectBdry_add {a b y₁ y₂ : ℝ} {f g : ℂ → ℂ}
    (hf : RectInt a b y₁ y₂ f) (hg : RectInt a b y₁ y₂ g) :
    rectBdry a b y₁ y₂ (fun s ↦ f s + g s) = rectBdry a b y₁ y₂ f + rectBdry a b y₁ y₂ g := by
  simp only [rectBdry]
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]; ring

private lemma rectBdry_const_mul {a b y₁ y₂ : ℝ} (c : ℂ) (f : ℂ → ℂ) :
    rectBdry a b y₁ y₂ (fun s ↦ c * f s) = c * rectBdry a b y₁ y₂ f := by
  simp only [rectBdry, intervalIntegral.integral_const_mul]; ring

private lemma rectBdry_sum {ι : Type*} (S : Finset ι) {a b y₁ y₂ : ℝ} (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ S, RectInt a b y₁ y₂ (f i)) :
    rectBdry a b y₁ y₂ (fun s ↦ ∑ i ∈ S, f i s) = ∑ i ∈ S, rectBdry a b y₁ y₂ (f i) := by
  induction S using Finset.cons_induction with
  | empty => simp [rectBdry]
  | cons i s his ih =>
    have hfun : (fun z ↦ ∑ j ∈ Finset.cons i s his, f j z) = fun z ↦ f i z + ∑ j ∈ s, f j z := by
      ext z; exact Finset.sum_cons his
    have hsub : ∀ j ∈ s, RectInt a b y₁ y₂ (f j) := fun j hj ↦ h j (Finset.mem_cons_of_mem hj)
    rw [hfun, rectBdry_add (h i (Finset.mem_cons_self _ _)) (rectInt_sum s hsub), ih hsub,
      Finset.sum_cons]

private lemma differentiableAt_zetaProd {s : ℂ} (hs : 0 < s.im) :
    DifferentiableAt ℂ zetaProd s := by
  have hfun : zetaProd = fun z ↦ riemannZeta z * riemannZeta (1 - z) := funext zetaProd_def
  rw [hfun]
  exact (differentiableAt_riemannZeta (fun h ↦ by simp [h] at hs)).mul
    ((differentiableAt_riemannZeta (fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith)).comp s
      ((differentiableAt_const 1).sub differentiableAt_id))

private lemma rect_residue_Z1 {c y₀ T' : ℝ} (hc1 : 1 < c) (hy₀ : 0 < y₀) (hyT : y₀ < T')
    (hbot : ∀ x ∈ Set.Icc (1 - c) c, Z1 ((x : ℂ) + (y₀ : ℂ) * I) ≠ 0)
    (htop : ∀ x ∈ Set.Icc (1 - c) c, Z1 ((x : ℂ) + (T' : ℂ) * I) ≠ 0)
    (hright : ∀ y ∈ Set.Icc y₀ T', Z1 ((c : ℂ) + (y : ℂ) * I) ≠ 0)
    (hleft : ∀ y ∈ Set.Icc y₀ T', Z1 (((1 - c : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0)
    (S : Finset ℂ)
    (hS : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ Set.Icc (1 - c) c ×ℂ Set.Icc y₀ T' ∧ Z1 ρ = 0) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      rectBdry (1 - c) c y₀ T' (fun s ↦ logDeriv Z1 s * zetaProd s) =
      ∑ ρ ∈ S, resTerm ρ := by
  classical
  set z₁ : ℂ := ((1 - c : ℝ) : ℂ) + (y₀ : ℂ) * I; set z₂ : ℂ := (c : ℂ) + (T' : ℂ) * I
  have hz₁_re : z₁.re = 1 - c := by simp [z₁]
  have hz₁_im : z₁.im = y₀ := by simp [z₁]
  have hz₂_re : z₂.re = c := by simp [z₂]
  have hz₂_im : z₂.im = T' := by simp [z₂]
  have h1c_lt : 1 - c < c := by linarith
  have hS_im : ∀ ρ ∈ S, 0 < ρ.im := fun ρ hρ ↦ hy₀.trans_le ((hS ρ).mp hρ).1.2.1
  have hS_int : ∀ ρ ∈ S, ρ ∈ Set.Ioo z₁.re z₂.re ×ℂ Set.Ioo z₁.im z₂.im := fun ρ hρ ↦ by
    have hm := (hS ρ).mp hρ; rw [hz₁_re, hz₂_re, hz₁_im, hz₂_im]
    refine ⟨⟨lt_of_le_of_ne hm.1.1.1 fun h ↦ hleft ρ.im hm.1.2 (by
        have he : ((1 - c : ℝ) : ℂ) + (ρ.im : ℂ) * I = ρ := by apply Complex.ext <;> simp [h]
        exact he.symm ▸ hm.2),
      lt_of_le_of_ne hm.1.1.2 fun h ↦ hright ρ.im hm.1.2 (by
        have he : (c : ℂ) + (ρ.im : ℂ) * I = ρ := by apply Complex.ext <;> simp [h]
        exact he.symm ▸ hm.2)⟩,
      ⟨lt_of_le_of_ne hm.1.2.1 fun h ↦ hbot ρ.re hm.1.1 (by
        have he : (ρ.re : ℂ) + (y₀ : ℂ) * I = ρ := by apply Complex.ext <;> simp [h]
        exact he.symm ▸ hm.2),
      lt_of_le_of_ne hm.1.2.2 fun h ↦ htop ρ.re hm.1.1 (by
        have he : (ρ.re : ℂ) + (T' : ℂ) * I = ρ := by apply Complex.ext <;> simp [h]
        exact he.symm ▸ hm.2)⟩⟩
  obtain ⟨q, hq_an, hZ1_fac, hq_neS, hq_iff⟩ :=
    exists_analytic_factorization_Z1 S hS_im exists_Z1_upperHalf_ne_zero
  have hq_rect_ne : ∀ s ∈ Set.Icc (1 - c) c ×ℂ Set.Icc y₀ T', q s ≠ 0 := fun s hs ↦ by
    by_cases hsS : s ∈ S
    · exact hq_neS s hsS
    · exact (hq_iff s (hy₀.trans_le hs.2.1) hsS).not.mpr fun h0 ↦ hsS ((hS s).mpr ⟨hs, h0⟩)
  have hqF_zero : rectBdry (1 - c) c y₀ T' (fun s ↦ logDeriv q s * zetaProd s) = 0 := by
    have hdiff : DifferentiableOn ℂ (fun s ↦ logDeriv q s * zetaProd s)
        (Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im) := fun s hs ↦ by
      rw [hz₁_re, hz₂_re, hz₁_im, hz₂_im, Set.uIcc_of_le h1c_lt.le, Set.uIcc_of_le hyT.le] at hs
      have him := hy₀.trans_le hs.2.1
      exact (((hq_an s him).deriv.div (hq_an s him) (hq_rect_ne s hs)).differentiableAt.mul
        (differentiableAt_zetaProd him)).differentiableWithinAt
    simpa only [rectBdry, hz₁_re, hz₂_re, hz₁_im, hz₂_im, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ z₁ z₂ hdiff
  have hpole : ∀ ρ ∈ S,
      rectBdry (1 - c) c y₀ T' (fun s ↦ zetaProd s / (s - ρ)) =
        2 * (Real.pi : ℂ) * I * zetaProd ρ := fun ρ hρ ↦ by
    have hdiff_ρ : ∀ u ∈ Complex.Rectangle z₁ z₂, u ≠ ρ →
        DifferentiableAt ℂ (fun s ↦ zetaProd s / (s - ρ)) u := fun u hu hne ↦ by
      have hu_im : 0 < u.im := by
        have := hu.2; rw [hz₁_im, hz₂_im, Set.uIcc_of_le hyT.le] at this; exact hy₀.trans_le this.1
      exact (differentiableAt_zetaProd hu_im).div
        (differentiableAt_id.sub (differentiableAt_const ρ)) (sub_ne_zero.mpr hne)
    have htend : Tendsto (fun u ↦ zetaProd u / (u - ρ) - zetaProd ρ * (u - ρ)⁻¹)
        (𝓝[≠] ρ) (𝓝 (deriv zetaProd ρ)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp
        (differentiableAt_zetaProd (hS_im ρ hρ)).hasDerivAt).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [slope_def_field]; field_simp [sub_ne_zero.mpr hu]
    simpa only [rectBdry, hz₁_re, hz₂_re, hz₁_im, hz₂_im] using
      ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole (hS_int ρ hρ) hdiff_ρ htend
  have hfac_ld : ∀ s : ℂ, 0 < s.im → Z1 s ≠ 0 →
      logDeriv Z1 s * zetaProd s = logDeriv q s * zetaProd s +
        ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) * (zetaProd s / (s - ρ)) := fun s hs hZ1s ↦ by
    have hs_notS : ∀ ρ ∈ S, s ≠ ρ := fun ρ hρ hEq ↦ hZ1s (hEq ▸ ((hS ρ).mp hρ).2)
    rw [logDeriv_Z1_of_fac hs hZ1_fac (hq_an s hs)
      ((hq_iff s hs (fun h ↦ hs_notS s h rfl)).not.mpr hZ1s) hs_notS,
      add_mul, Finset.sum_mul, add_comm]
    exact congrArg _ (Finset.sum_congr rfl fun ρ _ ↦ by ring)
  have hEdge_int : ∀ (g : ℂ → ℂ),
      (∀ x ∈ Set.Icc (1 - c) c, ContinuousAt g ((x : ℂ) + (y₀ : ℂ) * I)) →
      (∀ x ∈ Set.Icc (1 - c) c, ContinuousAt g ((x : ℂ) + (T' : ℂ) * I)) →
      (∀ y ∈ Set.Icc y₀ T', ContinuousAt g ((c : ℂ) + (y : ℂ) * I)) →
      (∀ y ∈ Set.Icc y₀ T', ContinuousAt g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) →
      RectInt (1 - c) c y₀ T' g := fun g h1 h2 h3 h4 ↦
    ⟨ContinuousOn.intervalIntegrable_of_Icc h1c_lt.le fun x hx ↦
        (ContinuousAt.comp (g := g) (f := fun u : ℝ ↦ (u : ℂ) + (y₀ : ℂ) * I)
          (h1 x hx) (by fun_prop)).continuousWithinAt,
      ContinuousOn.intervalIntegrable_of_Icc h1c_lt.le fun x hx ↦
        (ContinuousAt.comp (g := g) (f := fun u : ℝ ↦ (u : ℂ) + (T' : ℂ) * I)
          (h2 x hx) (by fun_prop)).continuousWithinAt,
      ContinuousOn.intervalIntegrable_of_Icc hyT.le fun y hy ↦
        (ContinuousAt.comp (g := g) (f := fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * I)
          (h3 y hy) (by fun_prop)).continuousWithinAt,
      ContinuousOn.intervalIntegrable_of_Icc hyT.le fun y hy ↦
        (ContinuousAt.comp (g := g) (f := fun u : ℝ ↦ ((1 - c : ℝ) : ℂ) + (u : ℂ) * I)
          (h4 y hy) (by fun_prop)).continuousWithinAt⟩
  have hqF_cont : ∀ s ∈ Set.Icc (1 - c) c ×ℂ Set.Icc y₀ T',
      ContinuousAt (fun z ↦ logDeriv q z * zetaProd z) s := fun s hs ↦
    (((hq_an s (hy₀.trans_le hs.2.1)).deriv.div (hq_an s (hy₀.trans_le hs.2.1))
      (hq_rect_ne s hs)).continuousAt.mul
      (differentiableAt_zetaProd (hy₀.trans_le hs.2.1)).continuousAt)
  have hqF_int : RectInt (1 - c) c y₀ T' (fun s ↦ logDeriv q s * zetaProd s) :=
    hEdge_int _ (fun x hx ↦ hqF_cont _ ⟨by simpa using hx, by simp [hyT.le]⟩)
      (fun x hx ↦ hqF_cont _ ⟨by simpa using hx, by simp [hyT.le]⟩)
      (fun y hy ↦ hqF_cont _ ⟨by simp [h1c_lt.le], by simpa using hy⟩)
      (fun y hy ↦ hqF_cont _ ⟨by simp [h1c_lt.le], by simpa using hy⟩)
  have hterm_cont : ∀ ρ ∈ S, ∀ s : ℂ, 0 < s.im → Z1 s ≠ 0 →
      ContinuousAt (fun z ↦ (analyticOrderNatAt Z1 ρ : ℂ) * (zetaProd z / (z - ρ))) s :=
    fun ρ hρ s hs hZ1s ↦ continuousAt_const.mul ((differentiableAt_zetaProd hs).continuousAt.div
      (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr fun h ↦ hZ1s (h ▸ ((hS ρ).mp hρ).2)))
  have hterm_int : ∀ ρ ∈ S,
      RectInt (1 - c) c y₀ T' (fun z ↦ (analyticOrderNatAt Z1 ρ : ℂ) * (zetaProd z / (z - ρ))) :=
    fun ρ hρ ↦ hEdge_int _ (fun x hx ↦ hterm_cont ρ hρ _ (by simp [hy₀]) (hbot x hx))
      (fun x hx ↦ hterm_cont ρ hρ _ (by simp; linarith) (htop x hx))
      (fun y hy ↦ hterm_cont ρ hρ _ (by simp; linarith [hy.1]) (hright y hy))
      (fun y hy ↦ hterm_cont ρ hρ _ (by simp; linarith [hy.1]) (hleft y hy))
  have hcongr_rect : rectBdry (1 - c) c y₀ T' (fun s ↦ logDeriv Z1 s * zetaProd s) =
      rectBdry (1 - c) c y₀ T' (fun s ↦ logDeriv q s * zetaProd s +
        ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) * (zetaProd s / (s - ρ))) := by
    simp only [rectBdry]
    congr 1
    · congr 1
      · congr 1
        · exact intervalIntegral.integral_congr fun x hx ↦
            hfac_ld _ (by simp [hy₀]) (hbot x (by rwa [Set.uIcc_of_le h1c_lt.le] at hx))
        · exact intervalIntegral.integral_congr fun x hx ↦
            hfac_ld _ (by simp; linarith) (htop x (by rwa [Set.uIcc_of_le h1c_lt.le] at hx))
      · congr 1; exact intervalIntegral.integral_congr fun y hy ↦
          hfac_ld _ (by rw [Set.uIcc_of_le hyT.le] at hy; simp; linarith [hy.1])
            (hright y (by rwa [Set.uIcc_of_le hyT.le] at hy))
    · congr 1; exact intervalIntegral.integral_congr fun y hy ↦
        hfac_ld _ (by rw [Set.uIcc_of_le hyT.le] at hy; simp; linarith [hy.1])
          (hleft y (by rwa [Set.uIcc_of_le hyT.le] at hy))
  have hsum_eq : rectBdry (1 - c) c y₀ T' (fun s ↦ logDeriv Z1 s * zetaProd s) =
      2 * (Real.pi : ℂ) * I * ∑ ρ ∈ S, resTerm ρ := by
    rw [hcongr_rect, rectBdry_add hqF_int (rectInt_sum S hterm_int), hqF_zero, zero_add,
      rectBdry_sum S _ hterm_int, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ hρ ↦ by rw [rectBdry_const_mul, hpole ρ hρ, resTerm_def]; ring
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_mul]

private lemma zetaProd_eq_chi_mul_sq {s : ℂ} (hs : 0 < s.im) :
    zetaProd s = chi (1 - s) * riemannZeta s ^ 2 := by
  have h1s0 : 1 - s ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have h1s1 : 1 - s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hG : Gammaℝ (1 - (1 - s)) ≠ 0 := by rw [sub_sub_cancel]; exact Gammaℝ_ne_zero_of_im_ne hs.ne'
  rw [zetaProd_def, riemannZeta_eq_chi_mul_one_sub h1s0 h1s1 hG, sub_sub_cancel]; ring

private lemma vertical_sum_eq_two_re_add_twisted_left {c y₀ T' : ℝ} (hy₀ : 0 < y₀) (hyT : y₀ ≤ T')
    (hZ1_right : ∀ y ∈ Set.Icc y₀ T', Z1 ((c : ℂ) + (y : ℂ) * I) ≠ 0) :
    let I_R : ℂ := (1 / (2 * (Real.pi : ℂ))) *
      ∫ y in y₀..T', logDeriv Z1 ((c : ℂ) + (y : ℂ) * I) * zetaProd ((c : ℂ) + (y : ℂ) * I)
    let I_L : ℂ := -(1 / (2 * (Real.pi : ℂ))) *
      ∫ y in y₀..T', logDeriv Z1 (((1 - c : ℝ) : ℂ) + (y : ℂ) * I) *
        zetaProd (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)
    I_R + I_L = 2 * (I_R.re : ℂ) +
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y in y₀..T', (-logDeriv chi (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) *
          zetaProd (((1 - c : ℝ) : ℂ) + (y : ℂ) * I) := by
  intro I_R I_L
  have hleft_pt : ∀ y ∈ Set.uIcc y₀ T',
      logDeriv Z1 (((1 - c : ℝ) : ℂ) + (y : ℂ) * I) * zetaProd (((1 - c : ℝ) : ℂ) + (y : ℂ) * I) =
        logDeriv chi (((1 - c : ℝ) : ℂ) + (y : ℂ) * I) * zetaProd (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)
          - conj (logDeriv Z1 ((c : ℂ) + (y : ℂ) * I) * zetaProd ((c : ℂ) + (y : ℂ) * I)) := by
    intro y hy; rw [Set.uIcc_of_le hyT] at hy
    have hy_pos : 0 < y := hy₀.trans_le hy.1
    set s : ℂ := ((1 - c : ℝ) : ℂ) + (y : ℂ) * I; set w : ℂ := (c : ℂ) + (y : ℂ) * I
    have h1s_eq : 1 - s = conj w := by apply Complex.ext <;> simp [s, w]
    have hs_eq : s = conj (1 - w) := by apply Complex.ext <;> simp [s, w]
    have hld := logDeriv_Z1_functional_eq (s := s)
      (fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith)
      (fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith)
      (Gammaℝ_ne_zero_of_im_ne (s := s) (by simp [s, hy_pos.ne']))
      (Gammaℝ_ne_zero_of_im_ne (s := 1 - s) (by simp [s, hy_pos.ne']))
      (by rw [h1s_eq, Z1_conj, ne_eq, map_eq_zero]; exact hZ1_right y hy)
    have hF_conj : zetaProd s = conj (zetaProd w) := by
      rw [zetaProd_def, zetaProd_def, h1s_eq, hs_eq, riemannZeta_conj, riemannZeta_conj,
        map_mul, mul_comm]
    rw [hld, sub_mul, h1s_eq, logDeriv_Z1_conj (by simp [w, hy_pos]), hF_conj, ← map_mul]
  have hint_chi : IntervalIntegrable (fun y : ℝ ↦ logDeriv chi (((1 - c : ℝ) : ℂ) + (y : ℂ) * I) *
        zetaProd (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) volume y₀ T' :=
    ContinuousOn.intervalIntegrable_of_Icc hyT fun y hy ↦ by
      have hy_pos : 0 < y := hy₀.trans_le hy.1
      set s : ℂ := ((1 - c : ℝ) : ℂ) + (y : ℂ) * I
      exact (ContinuousAt.comp (g := fun z ↦ logDeriv chi z * zetaProd z)
        (f := fun u : ℝ ↦ ((1 - c : ℝ) : ℂ) + (u : ℂ) * I)
        ((analyticAt_logDeriv_chi (s := s)
          (Gammaℝ_ne_zero_of_im_ne (s := s) (by simp [s, hy_pos.ne']))
          (Gammaℝ_ne_zero_of_im_ne (s := 1 - s) (by simp [s, hy_pos.ne']))).continuousAt.mul
          (differentiableAt_zetaProd (s := s) (by simp [s, hy_pos])).continuousAt)
        (by fun_prop)).continuousWithinAt
  have hint_conj : IntervalIntegrable (fun y : ℝ ↦ conj (logDeriv Z1 ((c : ℂ) + (y : ℂ) * I) *
        zetaProd ((c : ℂ) + (y : ℂ) * I))) volume y₀ T' :=
    ContinuousOn.intervalIntegrable_of_Icc hyT fun y hy ↦ by
      have hy_pos : 0 < y := hy₀.trans_le hy.1
      have hZ1_an := analyticOnNhd_Z1_upperHalf ((c : ℂ) + (y : ℂ) * I) (by simp [hy_pos])
      exact (Complex.continuous_conj.continuousAt.comp
        (ContinuousAt.comp (g := fun z ↦ logDeriv Z1 z * zetaProd z)
          (f := fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * I)
          ((hZ1_an.deriv.div hZ1_an (hZ1_right y hy)).continuousAt.mul
            (differentiableAt_zetaProd (by simp [hy_pos])).continuousAt)
          (by fun_prop))).continuousWithinAt
  have hIL_eq : I_L = conj I_R + (1 / (2 * (Real.pi : ℂ))) *
      ∫ y in y₀..T', (-logDeriv chi (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) *
        zetaProd (((1 - c : ℝ) : ℂ) + (y : ℂ) * I) := by
    dsimp only [I_L, I_R]
    rw [intervalIntegral.integral_congr hleft_pt, intervalIntegral.integral_sub hint_chi hint_conj,
      intervalIntegral.intervalIntegral_conj, map_mul, map_div₀, map_one, map_mul,
      map_ofNat, Complex.conj_ofReal]
    have hneg : (∫ y in y₀..T', (-logDeriv chi (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) *
          zetaProd (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) =
        -(∫ y in y₀..T', logDeriv chi (((1 - c : ℝ) : ℂ) + (y : ℂ) * I) *
          zetaProd (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) := by
      simp_rw [neg_mul, intervalIntegral.integral_neg]
    rw [hneg]; ring
  rw [hIL_eq, ← add_assoc,
    show I_R + conj I_R = 2 * (I_R.re : ℂ) by apply Complex.ext <;> simp; ring]

private lemma twisted_left_sub_criticalLine {c y₀ T' : ℝ} (hy₀ : 0 < y₀) (hyT : y₀ ≤ T') :
    let g : ℂ → ℂ := fun s ↦ (-logDeriv chi s) * zetaProd s
    (1 / (2 * (Real.pi : ℂ))) * (∫ y in y₀..T', g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ y in y₀..T', (-logDeriv chi ((1 / 2 : ℂ) + (y : ℂ) * I)) *
          ((‖riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)) =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ x : ℝ in (1 - c)..(1 / 2 : ℝ), g ((x : ℂ) + (y₀ : ℂ) * I)) -
          (∫ x : ℝ in (1 - c)..(1 / 2 : ℝ), g ((x : ℂ) + (T' : ℂ) * I))) := by
  intro g
  set z₁ : ℂ := ((1 - c : ℝ) : ℂ) + (y₀ : ℂ) * I; set z₂ : ℂ := ((1 / 2 : ℝ) : ℂ) + (T' : ℂ) * I
  have hz₁_re : z₁.re = 1 - c := by simp [z₁]
  have hz₁_im : z₁.im = y₀ := by simp [z₁]
  have hz₂_re : z₂.re = 1 / 2 := by simp [z₂]
  have hz₂_im : z₂.im = T' := by simp [z₂]
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₁ z₂ fun s hs ↦ by
    have him : 0 < s.im := by
      have hsim := hs.2; rw [hz₁_im, hz₂_im, Set.uIcc_of_le hyT] at hsim
      exact hy₀.trans_le hsim.1
    exact ((analyticAt_logDeriv_chi (Gammaℝ_ne_zero_of_im_ne (s := s) him.ne')
      (Gammaℝ_ne_zero_of_im_ne (s := 1 - s) (by simp; linarith))).differentiableAt.neg.mul
      (differentiableAt_zetaProd him)).differentiableWithinAt
  rw [hz₁_re, hz₁_im, hz₂_re, hz₂_im] at hzero
  simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hzero
  rw [← intervalIntegral.integral_congr fun y _ ↦ (by dsimp only [g]; rw [zetaProd_criticalLine] :
    g ((1 / 2 : ℂ) + (y : ℂ) * I) = (-logDeriv chi ((1 / 2 : ℂ) + (y : ℂ) * I)) *
      ((‖riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * I)‖ ^ 2 : ℝ) : ℂ))]
  have hI_eq : I * ((∫ y in y₀..T', g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) -
        (∫ y in y₀..T', g ((1 / 2 : ℂ) + (y : ℂ) * I))) =
      (∫ x : ℝ in (1 - c)..(1 / 2 : ℝ), g ((x : ℂ) + (y₀ : ℂ) * I)) -
        (∫ x : ℝ in (1 - c)..(1 / 2 : ℝ), g ((x : ℂ) + (T' : ℂ) * I)) := by
    linear_combination -hzero
  rw [← hI_eq, mul_inv, mul_assoc, inv_mul_cancel_left₀ Complex.I_ne_zero, ← one_div, mul_sub]

private lemma exists_y0_avoiding_Z1 :
    ∃ y₀ ∈ Set.Icc (1 : ℝ) 2, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
      Z1 ((σ : ℂ) + (y₀ : ℂ) * I) ≠ 0 := by
  obtain ⟨S, hS⟩ := exists_Z1ZerosInRect (-1) 2 1 2 zero_lt_one
  obtain ⟨y₀, hy₀, hgap⟩ := Complex.exists_mem_Icc_abs_sub_ge S (fun ρ ↦ ρ.im) one_lt_two
  refine ⟨y₀, hy₀, fun σ hσ hZ0 ↦ ?_⟩
  have := hgap _ ((hS _).mpr ⟨⟨by simpa using hσ, by simpa using hy₀⟩, hZ0⟩)
  simp at this; linarith [show (0 : ℝ) < (2 - 1) / (2 * ((S.card : ℝ) + 1)) by positivity]

private lemma exists_contourC_avoids_Z1_and_low_bound (hRH : RiemannHypothesis)
    {y₀ : ℝ} (hy₀1 : 1 ≤ y₀) (hy₀2 : y₀ ≤ 2) :
    ∃ C > 0, ∃ T_c : ℝ, Real.exp 2 ≤ T_c ∧ ∀ T : ℝ, T_c ≤ T →
      (∀ t : ℝ, 1 ≤ t → Z1 ((contourC T : ℂ) + (t : ℂ) * I) ≠ 0) ∧
      (∀ t : ℝ, 1 ≤ t → Z1 (((1 - contourC T : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0) ∧
      ‖∫ t in (1 : ℝ)..y₀, logDeriv Z1 ((contourC T : ℂ) + (t : ℂ) * I) *
        zetaProd ((contourC T : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.log T := by
  obtain ⟨T_rh, hT_rh, hZ1_rh⟩ := Z1_re_eq_half_of_im_ge_of_rh hRH
  obtain ⟨S, hS⟩ := exists_Z1ZerosInRect 1 2 1 T_rh zero_lt_one
  obtain ⟨q, hq_an, hZ1_fac, hq_neS, hq_iff⟩ := exists_analytic_factorization_Z1 S
    (fun ρ hρ ↦ zero_lt_one.trans_le ((hS ρ).mp hρ).1.2.1) exists_Z1_upperHalf_ne_zero
  let S_gt1 := S.filter fun ρ ↦ 1 < ρ.re
  let δ₁ := if h : S_gt1.Nonempty then S_gt1.inf' h (fun ρ ↦ ρ.re - 1) else 1
  have hδ₁_pos : 0 < δ₁ := by
    dsimp only [δ₁]; split_ifs with h
    · obtain ⟨ρ, hρ, hlt⟩ := Finset.exists_mem_eq_inf' h (fun ρ ↦ ρ.re - 1)
      rw [hlt]; exact sub_pos.mpr (Finset.mem_filter.mp hρ).2
    · norm_num
  have hδ₁_le : ∀ ρ ∈ S, 1 < ρ.re → δ₁ ≤ ρ.re - 1 := fun ρ hρ h1 ↦ by
    have hmem : ρ ∈ S_gt1 := Finset.mem_filter.mpr ⟨hρ, h1⟩
    dsimp only [δ₁]; split_ifs with hne2
    · exact Finset.inf'_le (fun ρ ↦ ρ.re - 1) hmem
    · exact absurd ⟨ρ, hmem⟩ hne2
  have hK_comp : IsCompact (Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (1 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hq_ne_K : ∀ z ∈ Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (1 : ℝ) 2, q z ≠ 0 := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · exact hq_neS z hzS
    · exact (hq_iff z (zero_lt_one.trans_le hz.2.1) hzS).not.mpr fun h0 ↦
        hzS ((hS z).mpr ⟨⟨hz.1, ⟨hz.2.1, hz.2.2.trans (by linarith)⟩⟩, h0⟩)
  obtain ⟨Mq, hMq⟩ := hK_comp.exists_bound_of_continuousOn fun z hz ↦
    ((hq_an z (zero_lt_one.trans_le hz.2.1)).deriv.div (hq_an z (zero_lt_one.trans_le hz.2.1))
      (hq_ne_K z hz)).continuousAt.continuousWithinAt
  obtain ⟨MF, hMF⟩ := hK_comp.exists_bound_of_continuousOn fun z hz ↦
    (differentiableAt_zetaProd (zero_lt_one.trans_le hz.2.1)).continuousAt.continuousWithinAt
  set M_ord : ℝ := ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℝ)
  set C_bd : ℝ := max MF 0 * (M_ord + max Mq 0) + 1
  refine ⟨C_bd, by positivity, max (Real.exp 2) (Real.exp (2 / δ₁)), le_max_left _ _,
    fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT; rcases hT with ⟨hT_exp2, hT_expδ⟩
  have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have hc32 : contourC T ≤ 3 / 2 := contourC_le_three_halves hT_exp2
  have hlog2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hT_exp2)
  have hinv_δ : (Real.log T)⁻¹ ≤ δ₁ / 2 := by
    have h1 : 2 / δ₁ ≤ Real.log T :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT_expδ)
    rw [← one_div, div_le_div_iff₀ (by linarith) zero_lt_two]
    have : 2 ≤ Real.log T * δ₁ :=
      (show (2 : ℝ) = (2 / δ₁) * δ₁ by field_simp [hδ₁_pos.ne']).trans_le
        (mul_le_mul_of_nonneg_right h1 hδ₁_pos.le)
    linarith
  have hdist_S : ∀ t : ℝ, ∀ ρ ∈ S, (Real.log T)⁻¹ ≤ ‖((contourC T : ℂ) + (t : ℂ) * I) - ρ‖ :=
    fun t ρ hρ ↦ by
      set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
      have h2 := Complex.abs_re_le_norm (s - ρ); rw [sub_re] at h2
      rcases le_or_gt ρ.re 1 with hle | hgt
      · exact (show (Real.log T)⁻¹ ≤ s.re - ρ.re by simp [s, contourC_def]; linarith).trans
          ((le_abs_self _).trans h2)
      · rw [abs_sub_comm] at h2; have := hδ₁_le ρ hρ hgt
        exact (show (Real.log T)⁻¹ ≤ ρ.re - s.re by simp [s, contourC_def]; linarith).trans
          ((le_abs_self _).trans h2)
  have hZ1_right : ∀ t : ℝ, 1 ≤ t → Z1 ((contourC T : ℂ) + (t : ℂ) * I) ≠ 0 := fun t ht h0 ↦ by
    rcases le_or_gt t T_rh with hle | hgt
    · have hd := hdist_S t _ ((hS _).mpr
        ⟨⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simpa using ht, by simpa using hle⟩⟩, h0⟩)
      rw [sub_self, norm_zero] at hd; linarith [inv_pos.mpr (by linarith : 0 < Real.log T)]
    · have hre := hZ1_rh _ (by simp; linarith) h0; simp at hre; linarith
  have hZ1_left : ∀ t : ℝ, 1 ≤ t → Z1 (((1 - contourC T : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 :=
    fun t ht h0 ↦ by
      set s : ℂ := ((1 - contourC T : ℝ) : ℂ) + (t : ℂ) * I
      have ht0 : 0 < t := by linarith
      have hGs := Gammaℝ_ne_zero_of_im_ne (s := s) (by simp [s, ht0.ne'])
      have hG1s := Gammaℝ_ne_zero_of_im_ne (s := 1 - s) (by simp [s, ht0.ne'])
      have hfe := Z1_functional_eq (s := s)
        (fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith)
        (fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith) hGs hG1s
      rw [h0] at hfe
      have h1s0 : Z1 (1 - s) = 0 :=
        (mul_eq_zero.mp hfe.symm).resolve_left (neg_ne_zero.mpr (chi_ne_zero hGs hG1s))
      rw [show 1 - s = conj ((contourC T : ℂ) + (t : ℂ) * I) by apply Complex.ext <;> simp [s],
        Z1_conj, map_eq_zero] at h1s0
      exact hZ1_right t ht h1s0
  refine ⟨hZ1_right, hZ1_left, ?_⟩
  have hpt : ∀ t ∈ Set.uIoc (1 : ℝ) y₀,
      ‖logDeriv Z1 ((contourC T : ℂ) + (t : ℂ) * I) *
        zetaProd ((contourC T : ℂ) + (t : ℂ) * I)‖ ≤ C_bd * Real.log T := fun t ht ↦ by
    rw [Set.uIoc_of_le hy₀1] at ht
    set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
    have hsK : s ∈ Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (1 : ℝ) 2 :=
      ⟨⟨by simp [s]; linarith, by simp [s]; linarith⟩,
        ⟨by simp [s]; linarith [ht.1], by simp [s]; linarith [ht.2]⟩⟩
    have him : 0 < s.im := by simp [s]; linarith [ht.1]
    have hld_eq := logDeriv_Z1_of_fac him hZ1_fac (hq_an s him) (hq_ne_K s hsK)
      fun ρ hρ hEq ↦ hZ1_right t ht.1.le (by change Z1 s = 0; rw [hEq]; exact ((hS ρ).mp hρ).2)
    have hsum_bd : ‖∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ)‖ ≤ M_ord * Real.log T := by
      have h1 : ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℝ) * ‖s - ρ‖⁻¹ ≤
          ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℝ) * Real.log T :=
        Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left
          (by have := inv_anti₀ (inv_pos.mpr (by linarith)) (hdist_S t ρ hρ); rwa [inv_inv] at this)
          (Nat.cast_nonneg _)
      exact (norm_sum_le _ _).trans <|
        (Finset.sum_congr rfl fun ρ _ ↦ by
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]).trans_le <|
          h1.trans_eq (by rw [← Finset.sum_mul])
    have hld_bd : ‖logDeriv Z1 s‖ ≤ (M_ord + max Mq 0) * Real.log T := by
      rw [hld_eq]
      have hq_le : ‖logDeriv q s‖ ≤ max Mq 0 * Real.log T :=
        ((hMq s hsK).trans (le_max_left Mq 0)).trans
          (le_mul_of_one_le_right (le_max_right Mq 0) (by linarith))
      exact (norm_add_le _ _).trans ((add_le_add hsum_bd hq_le).trans_eq (by ring))
    rw [norm_mul]
    exact (mul_le_mul hld_bd ((hMF s hsK).trans (le_max_left MF 0)) (norm_nonneg _)
      (by positivity)).trans (by dsimp [C_bd]; nlinarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr hy₀1)] at hint
  exact hint.trans (mul_le_of_le_one_right (by positivity) (by linarith))

private lemma rpow_contourC_top_le {T T' : ℝ} (hT : Real.exp 2 ≤ T) (hTT' : T ≤ T')
    (hT'1 : T' ≤ T + 1) : T' ^ (contourC T - 1) ≤ 2 * Real.exp 1 := by
  have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  calc T' ^ (contourC T - 1) ≤ (2 * T) ^ (contourC T - 1) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (sub_pos.mpr (one_lt_contourC hT1)).le
    _ = 2 ^ (contourC T - 1) * T ^ (contourC T - 1) := Real.mul_rpow zero_le_two (by linarith)
    _ ≤ 2 ^ (1 : ℝ) * Real.exp 1 := mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [contourC_le_three_halves hT]))
        (rpow_contourC_sub_one_le ((Real.exp_le_exp.mpr one_le_two).trans hT) hT1.le le_rfl)
        (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = 2 * Real.exp 1 := by rw [Real.rpow_one]

private lemma exists_logDeriv_Z1_right_top_bound (hRH : RiemannHypothesis) :
    ∃ C > 0, ∃ T_tr : ℝ, 100 ≤ T_tr ∧ ∀ T y : ℝ, max T_tr (Real.exp 2) ≤ T → T ≤ y →
      ‖logDeriv Z1 ((contourC T : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.log T := by
  obtain ⟨_, _, hα1, T_tr, C_f, C_r, hT_tr, hC_f, hC_r, hTrunc⟩ :=
    logDeriv_Z1_finite_truncation_of_rh hRH
  refine ⟨1 + C_r + C_f, by positivity, T_tr, hT_tr, fun T y hT hTy ↦ ?_⟩
  simp only [max_le_iff] at hT; rcases hT with ⟨hT_tr', hT_exp2⟩
  have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have hc32 : contourC T ≤ 3 / 2 := contourC_le_three_halves hT_exp2
  have hlog2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hT_exp2)
  set s : ℂ := (contourC T : ℂ) + (y : ℂ) * I
  have hs_re : 1 < s.re := by simp [s, hc1]
  have htr := hTrunc s hs_re (by simp [s]; linarith) 0
  have hL_bd : ‖-LSeries (fun n ↦ (Λ n : ℂ)) s‖ ≤ Real.log T := by
    rw [norm_neg, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re,
      neg_div, ← logDeriv_apply, norm_neg]
    have h1 := (norm_logDeriv_riemannZeta_le_neg_re hs_re).trans_lt
      (by rw [show s.re = contourC T by simp [s]]
          exact Complex.re_neg_logDeriv_riemannZeta_lt_inv_sub_one hc1 (by linarith))
    have hinv : (contourC T - 1)⁻¹ = Real.log T := by rw [contourC_def]; ring_nf; rw [inv_inv]
    linarith
  have hs_im1 : 1 ≤ s.im := by simp [s]; linarith
  have hlog_y1 : 1 ≤ Real.log s.im := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by simp [s]; linarith [Real.exp_one_lt_d9]))
  have hrem1 : ‖(-logDeriv riemannZeta s / fAux s) ^ 0 *
      (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s))‖ ≤ C_r * Real.log T := by
    have h1 := htr.2.2.2.2.2.1; rw [pow_one] at h1
    exact (h1.trans (div_le_self hC_r.le (Real.one_le_rpow hlog_y1 (by linarith)))).trans
      (le_mul_of_one_le_right hC_r.le (by linarith))
  have hrem2 : ‖deriv fAux s / (logDeriv riemannZeta s + fAux s)‖ ≤ C_f * Real.log T :=
    (htr.2.2.2.2.2.2.trans (div_le_self hC_f.le (by nlinarith))).trans
      (le_mul_of_one_le_right hC_f.le (by linarith))
  have heq := htr.2.2.2.2.1
  simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, add_zero] at heq
  rw [heq]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

private lemma norm_mul_integral_le {c : ℂ} {a b C : ℝ} {f : ℝ → ℂ} (hab : a ≤ b)
    (hc : ‖c‖ ≤ 1) (hf : ∀ x ∈ Set.uIoc a b, ‖f x‖ ≤ C) :
    ‖c * ∫ x in a..b, f x‖ ≤ C * (b - a) := by
  rw [norm_mul]
  have hi : ‖∫ x in a..b, f x‖ ≤ C * (b - a) := by
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hf
  exact (mul_le_mul hc hi (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma exists_contour_edge_bounds (hRH : RiemannHypothesis) {ε C_hz : ℝ}
    (hε : 0 < ε) (hC_hz : 0 < C_hz) {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc (1 : ℝ) 2)
    (hy₀_avoid : ∀ σ ∈ Set.Icc (-1 : ℝ) 2, Z1 ((σ : ℂ) + (y₀ : ℂ) * I) ≠ 0) :
    ∃ C_e > 0, ∃ T_e : ℝ, 200 ≤ T_e ∧ ∀ T T' : ℝ, T_e ≤ T → T ≤ T' → T' ≤ T + 1 →
      (∀ σ ∈ Set.Icc (-1 : ℝ) 2, ‖logDeriv Z1 ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        C_hz * (Real.log T) ^ 2) →
      ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
          ∫ x in (1 - contourC T)..(contourC T),
            logDeriv Z1 ((x : ℂ) + (y₀ : ℂ) * I) * zetaProd ((x : ℂ) + (y₀ : ℂ) * I)‖ +
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
          ∫ x in (1 - contourC T)..(contourC T),
            logDeriv Z1 ((x : ℂ) + (T' : ℂ) * I) * zetaProd ((x : ℂ) + (T' : ℂ) * I)‖ +
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
          ∫ x in (1 - contourC T)..(1 / 2 : ℝ),
            (-logDeriv chi ((x : ℂ) + (y₀ : ℂ) * I)) * zetaProd ((x : ℂ) + (y₀ : ℂ) * I)‖ +
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
          ∫ x in (1 - contourC T)..(1 / 2 : ℝ),
            (-logDeriv chi ((x : ℂ) + (T' : ℂ) * I)) * zetaProd ((x : ℂ) + (T' : ℂ) * I)‖ +
        ‖(1 / (2 * (Real.pi : ℂ))) *
          ∫ t in T..T', (-logDeriv chi ((1 / 2 : ℂ) + (t : ℂ) * I)) *
            ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)‖ +
        2 * ‖(1 / (2 * (Real.pi : ℂ))) *
          ∫ y in T..T', logDeriv Z1 ((contourC T : ℂ) + (y : ℂ) * I) *
            zetaProd ((contourC T : ℂ) + (y : ℂ) * I)‖ ≤
        C_e * T ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨C_tr, hC_tr, T_tr, _, hTr⟩ := exists_logDeriv_Z1_right_top_bound hRH
  obtain ⟨C_χ, hC_χ, hχ_ld⟩ := exists_norm_logDeriv_chi_sub_neg_log_le
  obtain ⟨C_F, hC_F, hF_bd⟩ := exists_norm_zetaProd_le_of_rh hRH (half_pos (half_pos hε))
  obtain ⟨C_l2, hC_l2, T_l2, _, hT_l2⟩ := exists_log_pow_le_rpow 2 (half_pos hε)
  obtain ⟨M_bot, hM_bot⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x : ℝ ↦ logDeriv Z1 ((x : ℂ) + (y₀ : ℂ) * I) * zetaProd ((x : ℂ) + (y₀ : ℂ) * I))
    (s := Set.Icc (-1 : ℝ) 2) fun x hx ↦ by
      have him : 0 < ((x : ℂ) + (y₀ : ℂ) * I).im := by simp; linarith [hy₀.1]
      have hZ1_an := analyticOnNhd_Z1_upperHalf _ him
      exact (ContinuousAt.comp (g := fun z ↦ logDeriv Z1 z * zetaProd z)
        (f := fun u : ℝ ↦ (u : ℂ) + (y₀ : ℂ) * I)
        ((hZ1_an.deriv.div hZ1_an (hy₀_avoid x hx)).continuousAt.mul
          (differentiableAt_zetaProd him).continuousAt) (by fun_prop)).continuousWithinAt
  obtain ⟨M_btw, hM_btw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x : ℝ ↦ (-logDeriv chi ((x : ℂ) + (y₀ : ℂ) * I)) * zetaProd ((x : ℂ) + (y₀ : ℂ) * I))
    (s := Set.Icc (-1 : ℝ) 2) fun x hx ↦ by
      set s : ℂ := (x : ℂ) + (y₀ : ℂ) * I
      have him : 0 < s.im := by simp [s]; linarith [hy₀.1]
      have hG1 := Gammaℝ_ne_zero_of_im_ne (s := 1 - s) (by simp [s]; linarith [hy₀.1])
      exact (ContinuousAt.comp (g := fun z ↦ (-logDeriv chi z) * zetaProd z)
        (f := fun u : ℝ ↦ (u : ℂ) + (y₀ : ℂ) * I)
        ((analyticAt_logDeriv_chi (s := s) (Gammaℝ_ne_zero_of_im_ne (s := s) him.ne')
          hG1).continuousAt.neg.mul
          (differentiableAt_zetaProd him).continuousAt) (by fun_prop)).continuousWithinAt
  set K_F := C_F * (2 * Real.exp 1) * 2 ^ ((1 / 2 : ℝ) + ε / 2)
  set C_e := 2 * max M_bot 0 + max M_btw 0 + 2 * C_hz * K_F * C_l2 +
    (2 + C_χ) * K_F * C_l2 + (2 + C_χ) * (C_F * 2 ^ (ε / 2)) * C_l2 + 2 * C_tr * K_F * C_l2
  refine ⟨C_e, by positivity, max (max 200 (Real.exp 2)) (max T_tr T_l2),
    (le_max_left _ _).trans (le_max_left _ _), fun T T' hT hTT' hT'1 hT'_bd ↦ ?_⟩
  simp only [max_le_iff] at hT; rcases hT with ⟨⟨hT200, hTexp2⟩, ⟨hT_tr', hT_l2'⟩⟩
  have hT1 : 1 < T := by linarith
  have hTpos : 0 < T := by linarith
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have hc32 : contourC T ≤ 3 / 2 := contourC_le_three_halves hTexp2
  have h1c_lt : 1 - contourC T < contourC T := by linarith
  have hlog_ge2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hTexp2)
  have hlog2_le : (Real.log T) ^ 2 ≤ C_l2 * T ^ (ε / 2) := hT_l2 T hT_l2'
  have h1_le_pow : 1 ≤ T ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow hT1.le (by positivity)
  have h2piI_le1 : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have h2pi_le1 : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hpow2 : (Real.log T) ^ 2 * T ^ ((1 / 2 : ℝ) + ε / 2) ≤ C_l2 * T ^ ((1 / 2 : ℝ) + ε) :=
    (mul_le_mul_of_nonneg_right hlog2_le (by positivity)).trans_eq <| by
      rw [mul_assoc, ← Real.rpow_add hTpos]; congr 2; ring
  have hpow1 : Real.log T * T ^ ((1 / 2 : ℝ) + ε / 2) ≤ C_l2 * T ^ ((1 / 2 : ℝ) + ε) :=
    (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hTpos.le _)).trans hpow2
  have hF_top : ∀ x ∈ Set.Icc (1 - contourC T) (contourC T), ∀ y ∈ Set.Icc T T',
      ‖zetaProd ((x : ℂ) + (y : ℂ) * I)‖ ≤ K_F * T ^ ((1 / 2 : ℝ) + ε / 2) := fun x hx y hy ↦ by
    have h1 := hF_bd ((x : ℂ) + (y : ℂ) * I) (by simp; linarith [hx.1])
      (by simp; linarith [hx.2]) (by simp; linarith [hy.1])
    rw [show ((x : ℂ) + (y : ℂ) * I).re = x by simp,
      show ((x : ℂ) + (y : ℂ) * I).im = y by simp] at h1
    have hxabs : |x - 1 / 2| ≤ contourC T - 1 / 2 :=
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hpow_a : y ^ (|x - 1 / 2| + 2 * (ε / 2 / 2)) ≤
        y ^ (contourC T - 1) * y ^ ((1 / 2 : ℝ) + ε / 2) := by
      rw [← Real.rpow_add (by linarith [hy.1])]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [hy.1]) (by linarith)
    have hpow_b : y ^ (contourC T - 1) ≤ 2 * Real.exp 1 :=
      (Real.rpow_le_rpow (by linarith [hy.1]) hy.2 (sub_pos.mpr hc1).le).trans
        (rpow_contourC_top_le hTexp2 hTT' hT'1)
    have hpow_c : y ^ ((1 / 2 : ℝ) + ε / 2) ≤
        2 ^ ((1 / 2 : ℝ) + ε / 2) * T ^ ((1 / 2 : ℝ) + ε / 2) := by
      rw [← Real.mul_rpow zero_le_two hTpos.le]
      exact Real.rpow_le_rpow (by linarith [hy.1]) (by linarith [hy.2]) (by positivity)
    have hbc := mul_le_mul hpow_b hpow_c (Real.rpow_nonneg (by linarith [hy.1]) _) (by positivity)
    exact (h1.trans (mul_le_mul_of_nonneg_left (hpow_a.trans hbc) hC_F.le)).trans_eq
      (by dsimp [K_F]; ring)
  have hχ_top : ∀ x ∈ Set.Icc (-1 : ℝ) 2, ∀ y ∈ Set.Icc T T',
      ‖-logDeriv chi ((x : ℂ) + (y : ℂ) * I)‖ ≤ (2 + C_χ) * Real.log T := fun x hx y hy ↦ by
    rw [norm_neg]
    have hypos : 0 < y := by linarith [hy.1]
    have h1 := hχ_ld ((x : ℂ) + (y : ℂ) * I)
      (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simp [abs_of_pos hypos]; linarith [hy.1])
    rw [show |((x : ℂ) + (y : ℂ) * I).im| = y by simp [abs_of_pos hypos]] at h1
    have hlog_y : |Real.log (y / (2 * Real.pi))| ≤ 2 * Real.log T := by
      rw [abs_of_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr
        (by linarith [hy.1, Real.pi_lt_four])))]
      have hy_le : y / (2 * Real.pi) ≤ T ^ (2 : ℕ) :=
        (div_le_self hypos.le (by linarith [Real.pi_gt_three])).trans (by nlinarith [hy.2])
      exact (Real.log_le_log (by positivity) hy_le).trans_eq (by rw [Real.log_pow]; norm_num)
    have htri := norm_sub_le (logDeriv chi ((x : ℂ) + (y : ℂ) * I) +
      (Real.log (y / (2 * Real.pi)) : ℂ)) (Real.log (y / (2 * Real.pi)) : ℂ)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at htri
    have hdiv_χ : C_χ / (1 + y) ≤ C_χ * Real.log T :=
      (div_le_self hC_χ.le (by linarith [hy.1])).trans
        (le_mul_of_one_le_right hC_χ.le (by linarith))
    linarith
  have h1_bd : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in (1 - contourC T)..(contourC T),
      logDeriv Z1 ((x : ℂ) + (y₀ : ℂ) * I) * zetaProd ((x : ℂ) + (y₀ : ℂ) * I)‖ ≤
      2 * max M_bot 0 * T ^ ((1 / 2 : ℝ) + ε) :=
    (norm_mul_integral_le h1c_lt.le h2piI_le1 (C := max M_bot 0) fun x hx ↦ by
      rw [Set.uIoc_of_le h1c_lt.le] at hx
      exact (hM_bot x ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans (le_max_left _ _)).trans <|
      (show max M_bot 0 * (contourC T - (1 - contourC T)) ≤ 2 * max M_bot 0 by
        nlinarith [le_max_right M_bot 0]).trans (le_mul_of_one_le_right (by positivity) h1_le_pow)
  have h2_bd : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in (1 - contourC T)..(contourC T),
      logDeriv Z1 ((x : ℂ) + (T' : ℂ) * I) * zetaProd ((x : ℂ) + (T' : ℂ) * I)‖ ≤
      2 * C_hz * K_F * C_l2 * T ^ ((1 / 2 : ℝ) + ε) := by
    refine (norm_mul_integral_le h1c_lt.le h2piI_le1
      (C := C_hz * (Real.log T) ^ 2 * (K_F * T ^ ((1 / 2 : ℝ) + ε / 2))) fun x hx ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le h1c_lt.le] at hx; rw [norm_mul]
      exact mul_le_mul (hT'_bd x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (hF_top x ⟨hx.1.le, hx.2⟩ T' ⟨hTT', le_rfl⟩) (norm_nonneg _) (by positivity)
    · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans <|
        (show _ * 2 = 2 * C_hz * K_F * ((Real.log T) ^ 2 * T ^ ((1 / 2 : ℝ) + ε / 2)) by
          ring).trans_le ((mul_le_mul_of_nonneg_left hpow2 (by positivity)).trans_eq (by ring))
  have h3_bd : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in (1 - contourC T)..(1 / 2 : ℝ),
      (-logDeriv chi ((x : ℂ) + (y₀ : ℂ) * I)) * zetaProd ((x : ℂ) + (y₀ : ℂ) * I)‖ ≤
      max M_btw 0 * T ^ ((1 / 2 : ℝ) + ε) :=
    (norm_mul_integral_le (by linarith) h2piI_le1 (C := max M_btw 0) fun x hx ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hx
      exact (hM_btw x ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans (le_max_left _ _)).trans <|
      (show max M_btw 0 * (1 / 2 - (1 - contourC T)) ≤ max M_btw 0 by
        nlinarith [le_max_right M_btw 0]).trans (le_mul_of_one_le_right (by positivity) h1_le_pow)
  have h4_bd : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in (1 - contourC T)..(1 / 2 : ℝ),
      (-logDeriv chi ((x : ℂ) + (T' : ℂ) * I)) * zetaProd ((x : ℂ) + (T' : ℂ) * I)‖ ≤
      (2 + C_χ) * K_F * C_l2 * T ^ ((1 / 2 : ℝ) + ε) := by
    refine (norm_mul_integral_le (by linarith) h2piI_le1
      (C := (2 + C_χ) * Real.log T * (K_F * T ^ ((1 / 2 : ℝ) + ε / 2))) fun x hx ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith)] at hx; rw [norm_mul]
      exact mul_le_mul (hχ_top x ⟨by linarith [hx.1], by linarith [hx.2]⟩ T' ⟨hTT', le_rfl⟩)
        (hF_top x ⟨hx.1.le, by linarith [hx.2]⟩ T' ⟨hTT', le_rfl⟩) (norm_nonneg _) (by positivity)
    · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans <|
        (show _ * 1 = (2 + C_χ) * K_F * (Real.log T * T ^ ((1 / 2 : ℝ) + ε / 2)) by
          ring).trans_le ((mul_le_mul_of_nonneg_left hpow1 (by positivity)).trans_eq (by ring))
  have h5_bd : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in T..T',
      (-logDeriv chi ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (2 + C_χ) * (C_F * 2 ^ (ε / 2)) * C_l2 * T ^ ((1 / 2 : ℝ) + ε) := by
    refine (norm_mul_integral_le hTT' h2pi_le1
      (C := (2 + C_χ) * Real.log T * (C_F * 2 ^ (ε / 2) * T ^ (ε / 2))) fun t ht ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hTT'] at ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hf := hF_bd ((1 / 2 : ℂ) + (t : ℂ) * I) (by simp; norm_num) (by simp; norm_num)
        (by simp; linarith [ht.1])
      rw [zetaProd_criticalLine, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        show ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 by simp,
        show ((1 / 2 : ℂ) + (t : ℂ) * I).im = t by simp, sub_self, abs_zero, zero_add,
        show 2 * (ε / 2 / 2) = ε / 2 by ring] at hf
      have hpow : t ^ (ε / 2) ≤ 2 ^ (ε / 2) * T ^ (ε / 2) := by
        rw [← Real.mul_rpow zero_le_two hTpos.le]
        exact Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) (by positivity)
      have hχ := hχ_top (1 / 2) (by norm_num) t ⟨ht.1.le, ht.2⟩
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hχ
      exact mul_le_mul hχ (hf.trans ((mul_le_mul_of_nonneg_left hpow hC_F.le).trans_eq (by ring)))
        (sq_nonneg _) (by positivity)
    · have hpow_c : Real.log T * T ^ (ε / 2) ≤ C_l2 * T ^ ((1 / 2 : ℝ) + ε) :=
        (mul_le_mul_of_nonneg_right ((by nlinarith : Real.log T ≤ _).trans hlog2_le)
          (by positivity)).trans <| (show _ = C_l2 * T ^ ε by
            rw [mul_assoc, ← Real.rpow_add hTpos]; congr 2; ring).trans_le <|
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)) (by positivity)
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans <|
        (show _ * 1 = (2 + C_χ) * (C_F * 2 ^ (ε / 2)) * (Real.log T * T ^ (ε / 2)) by
          ring).trans_le ((mul_le_mul_of_nonneg_left hpow_c (by positivity)).trans_eq (by ring))
  have h6_bd : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y in T..T',
      logDeriv Z1 ((contourC T : ℂ) + (y : ℂ) * I) *
        zetaProd ((contourC T : ℂ) + (y : ℂ) * I)‖ ≤
      C_tr * K_F * C_l2 * T ^ ((1 / 2 : ℝ) + ε) := by
    refine (norm_mul_integral_le hTT' h2pi_le1
      (C := C_tr * Real.log T * (K_F * T ^ ((1 / 2 : ℝ) + ε / 2))) fun y hy ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hTT'] at hy; rw [norm_mul]
      exact mul_le_mul (hTr T y (max_le hT_tr' hTexp2) hy.1.le)
        (hF_top (contourC T) ⟨h1c_lt.le, le_rfl⟩ y ⟨hy.1.le, hy.2⟩)
        (norm_nonneg _) (by positivity)
    · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans <|
        (show _ * 1 = C_tr * K_F * (Real.log T * T ^ ((1 / 2 : ℝ) + ε / 2)) by
          ring).trans_le ((mul_le_mul_of_nonneg_left hpow1 (by positivity)).trans_eq (by ring))
  have hCe_exp : C_e * T ^ ((1 / 2 : ℝ) + ε) =
      2 * max M_bot 0 * T ^ ((1 / 2 : ℝ) + ε) + max M_btw 0 * T ^ ((1 / 2 : ℝ) + ε) +
      2 * C_hz * K_F * C_l2 * T ^ ((1 / 2 : ℝ) + ε) +
      (2 + C_χ) * K_F * C_l2 * T ^ ((1 / 2 : ℝ) + ε) +
      (2 + C_χ) * (C_F * 2 ^ (ε / 2)) * C_l2 * T ^ ((1 / 2 : ℝ) + ε) +
      2 * (C_tr * K_F * C_l2 * T ^ ((1 / 2 : ℝ) + ε)) := by dsimp [C_e]; ring
  linarith

private lemma integral_sub_split {f : ℝ → ℂ} {a b c d : ℝ}
    (h1 : IntervalIntegrable f volume a b) (h2 : IntervalIntegrable f volume b d)
    (h3 : IntervalIntegrable f volume a c) (h4 : IntervalIntegrable f volume c d) :
    (∫ x in b..d, f x) - (∫ x in a..c, f x) = -(∫ x in a..b, f x) + ∫ x in c..d, f x := by
  linear_combination intervalIntegral.integral_add_adjacent_intervals h1 h2 -
    intervalIntegral.integral_add_adjacent_intervals h3 h4

/-- **Cauchy contour reduction (§4.1–4.2)**: under `RiemannHypothesis`, for every `ε > 0`,
`extremaSecondMomentSum T = 2 Re(I₁(T)) - (1 / (2π)) ∫_1^T (χ'/χ)(1/2 + it) |ζ(1/2 + it)|² dt
  + O_ε(T ^ (1 / 2 + ε))`. -/
theorem extremaSecondMomentSum_eq_two_re_intI1_add_twisted_of_rh (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦
      (extremaSecondMomentSum T : ℂ) -
        (2 * ((intI1 T).re : ℂ) +
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (1 : ℝ)..T,
              (-logDeriv chi ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨y₀, hy₀, hy₀_avoid⟩ := exists_y0_avoiding_Z1
  obtain ⟨C_res, _, T_r, _, hRes⟩ := exists_residueSum_sub_extremaSum_le_of_rh hRH hε
  obtain ⟨C_hz, hC_hz, T_hz, _, hHz⟩ := exists_horizontal_line_logDeriv_Z1_le
  obtain ⟨C_low, hC_low, T_c, hT_c, hLow⟩ :=
    exists_contourC_avoids_Z1_and_low_bound hRH hy₀.1 hy₀.2
  obtain ⟨C_e, _, T_e, _, hEdges⟩ := exists_contour_edge_bounds hRH hε hC_hz hy₀ hy₀_avoid
  obtain ⟨C_l, _, T_l, _, hT_l⟩ := exists_log_pow_le_rpow 1 hε
  set Tw : ℝ → ℝ → ℂ := fun a b ↦ (1 / (2 * (Real.pi : ℂ))) *
    ∫ t in a..b, (-logDeriv chi ((1 / 2 : ℂ) + (t : ℂ) * I)) *
      ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
  have hTw_cont : Continuous (fun t : ℝ ↦ (-logDeriv chi ((1 / 2 : ℂ) + (t : ℂ) * I)) *
      ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)) :=
    (Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := logDeriv chi) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
        (analyticAt_logDeriv_chi (Complex.Gammaℝ_ne_zero_of_re_pos (by simp))
          (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; norm_num))).continuousAt (by fun_prop))).mul
      (Complex.continuous_ofReal.comp continuous_norm_zeta_sq_criticalLine)
  set K_tot := C_res + C_e + ‖Tw 1 y₀‖ + 2 * (2 * Real.pi)⁻¹ * C_low * C_l
  refine IsBigO.of_bound K_tot ?_
  filter_upwards [eventually_ge_atTop
    (max (max (max T_r T_hz) (max T_c T_e)) (max T_l 200))] with T hT
  simp only [max_le_iff] at hT
  rcases hT with ⟨⟨⟨hT_Tr, hT_Thz⟩, ⟨hT_Tc, hT_Te⟩⟩, ⟨hT_Tl, hT_200⟩⟩
  have hT1 : 1 < T := by linarith
  have hTpos : 0 < T := by linarith
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have hc32 : contourC T ≤ 3 / 2 := contourC_le_three_halves (hT_c.trans hT_Tc)
  obtain ⟨T', hT'mem, hT'_nz, hT'_bd⟩ := hHz T hT_Thz
  have hTT' : T ≤ T' := hT'mem.1; have hT'1 : T' ≤ T + 1 := hT'mem.2
  have hyT' : y₀ < T' := by linarith [hy₀.2]
  obtain ⟨hZ1_right, hZ1_left, hLow_bd⟩ := hLow T hT_Tc
  obtain ⟨S, hS⟩ := exists_Z1ZerosInRect (1 - contourC T) (contourC T) y₀ T' (by linarith [hy₀.1])
  have hRes_bd := hRes T T' (contourC T) y₀ hT_Tr hTT' hT'1 hc1 hc32 hy₀.1 hy₀.2 S hS
  have hCauchy := rect_residue_Z1 hc1 (by linarith [hy₀.1]) hyT'
    (fun x hx ↦ hy₀_avoid x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun x hx ↦ hT'_nz x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun y hy ↦ hZ1_right y (by linarith [hy.1, hy₀.1]))
    (fun y hy ↦ hZ1_left y (by linarith [hy.1, hy₀.1])) S hS
  have hV_eq := vertical_sum_eq_two_re_add_twisted_left (c := contourC T) (y₀ := y₀) (T' := T')
    (by linarith [hy₀.1]) hyT'.le (fun y hy ↦ hZ1_right y (by linarith [hy.1, hy₀.1]))
  have hTw_shift := twisted_left_sub_criticalLine (c := contourC T) (by linarith [hy₀.1]) hyT'.le
  set I_R : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ y in y₀..T',
    logDeriv Z1 ((contourC T : ℂ) + (y : ℂ) * I) * zetaProd ((contourC T : ℂ) + (y : ℂ) * I)
  set B_main : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in (1 - contourC T)..(contourC T),
    logDeriv Z1 ((x : ℂ) + (y₀ : ℂ) * I) * zetaProd ((x : ℂ) + (y₀ : ℂ) * I)
  set T_main : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in (1 - contourC T)..(contourC T),
    logDeriv Z1 ((x : ℂ) + (T' : ℂ) * I) * zetaProd ((x : ℂ) + (T' : ℂ) * I)
  set B_tw : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in (1 - contourC T)..(1 / 2 : ℝ),
    (-logDeriv chi ((x : ℂ) + (y₀ : ℂ) * I)) * zetaProd ((x : ℂ) + (y₀ : ℂ) * I)
  set T_tw : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in (1 - contourC T)..(1 / 2 : ℝ),
    (-logDeriv chi ((x : ℂ) + (T' : ℂ) * I)) * zetaProd ((x : ℂ) + (T' : ℂ) * I)
  set IR_low : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ y in (1 : ℝ)..y₀,
    logDeriv Z1 ((contourC T : ℂ) + (y : ℂ) * I) * zetaProd ((contourC T : ℂ) + (y : ℂ) * I)
  set IR_top : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ y in T..T',
    logDeriv Z1 ((contourC T : ℂ) + (y : ℂ) * I) * zetaProd ((contourC T : ℂ) + (y : ℂ) * I)
  have hTw_end : Tw y₀ T' - Tw 1 T = -Tw 1 y₀ + Tw T T' := by
    dsimp only [Tw]; rw [← mul_sub, integral_sub_split
      (hTw_cont.intervalIntegrable (μ := volume) 1 y₀)
      (hTw_cont.intervalIntegrable (μ := volume) y₀ T')
      (hTw_cont.intervalIntegrable (μ := volume) 1 T)
      (hTw_cont.intervalIntegrable (μ := volume) T T')]; ring
  have hI1_eq : I_R - intI1 T = -IR_low + IR_top := by
    have hI1_F : intI1 T = (1 / (2 * (Real.pi : ℂ))) * ∫ y in (1 : ℝ)..T,
        logDeriv Z1 ((contourC T : ℂ) + (y : ℂ) * I) *
          zetaProd ((contourC T : ℂ) + (y : ℂ) * I) := by
      rw [intI1_def, intI1From_def]; congr 1
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hT1.le] at hy
      rw [zetaProd_eq_chi_mul_sq (by simp; linarith [hy.1])]; ring
    have hint_F : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
        IntervalIntegrable (fun y : ℝ ↦ logDeriv Z1 ((contourC T : ℂ) + (y : ℂ) * I) *
          zetaProd ((contourC T : ℂ) + (y : ℂ) * I)) volume a b := fun a b ha hab ↦
      ContinuousOn.intervalIntegrable_of_Icc hab fun y hy ↦ by
        have him : 0 < ((contourC T : ℂ) + (y : ℂ) * I).im := by simp; linarith [hy.1]
        have hZ1_an := analyticOnNhd_Z1_upperHalf _ him
        exact (ContinuousAt.comp (g := fun z ↦ logDeriv Z1 z * zetaProd z)
          (f := fun u : ℝ ↦ (contourC T : ℂ) + (u : ℂ) * I)
          ((hZ1_an.deriv.div hZ1_an (hZ1_right y (ha.trans hy.1))).continuousAt.mul
            (differentiableAt_zetaProd him).continuousAt) (by fun_prop)).continuousWithinAt
    rw [hI1_F]; dsimp only [I_R, IR_low, IR_top]
    rw [← mul_sub, integral_sub_split (hint_F 1 y₀ le_rfl hy₀.1) (hint_F y₀ T' hy₀.1 hyT'.le)
      (hint_F 1 T le_rfl hT1.le) (hint_F T T' hT1.le hTT')]; ring
  have hCauchy_id : ∑ ρ ∈ S, resTerm ρ =
      B_main - T_main + (2 * (I_R.re : ℂ) + Tw y₀ T' + B_tw - T_tw) := by
    have hsplit : ∑ ρ ∈ S, resTerm ρ = B_main - T_main +
        (I_R + -(1 / (2 * (Real.pi : ℂ))) * ∫ y in y₀..T',
          logDeriv Z1 (((1 - contourC T : ℝ) : ℂ) + (y : ℂ) * I) *
            zetaProd (((1 - contourC T : ℝ) : ℂ) + (y : ℂ) * I)) := by
      rw [← hCauchy]; dsimp only [rectBdry, B_main, T_main, I_R]
      field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; ring
    have htw : (1 / (2 * (Real.pi : ℂ))) * (∫ y in y₀..T',
          (-logDeriv chi (((1 - contourC T : ℝ) : ℂ) + (y : ℂ) * I)) *
            zetaProd (((1 - contourC T : ℝ) : ℂ) + (y : ℂ) * I)) - Tw y₀ T' = B_tw - T_tw := by
      simpa only [Tw, B_tw, T_tw, mul_sub] using hTw_shift
    linear_combination hsplit + hV_eq + htw
  have hmain_id : (extremaSecondMomentSum T : ℂ) - (2 * ((intI1 T).re : ℂ) + Tw 1 T) =
      ((extremaSecondMomentSum T : ℂ) - ∑ ρ ∈ S, resTerm ρ) +
      ((B_main - T_main) + (B_tw - T_tw) + (Tw T T' - Tw 1 y₀)) +
      2 * ((I_R.re : ℂ) - ((intI1 T).re : ℂ)) := by linear_combination hCauchy_id + hTw_end
  have hEdge_bd := hEdges T T' hT_Te hTT' hT'1 hT'_bd
  have hre_diff : ‖2 * ((I_R.re : ℂ) - ((intI1 T).re : ℂ))‖ ≤ 2 * ‖IR_low‖ + 2 * ‖IR_top‖ := by
    have hre : ‖2 * ((I_R.re : ℂ) - ((intI1 T).re : ℂ))‖ ≤ 2 * ‖I_R - intI1 T‖ := by
      rw [norm_mul, Complex.norm_ofNat, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.sub_re]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two
    have hsub : ‖I_R - intI1 T‖ ≤ ‖IR_low‖ + ‖IR_top‖ := by
      rw [hI1_eq]; simpa [norm_neg] using norm_add_le (-IR_low) IR_top
    linarith
  have hlow_eps : 2 * ‖IR_low‖ ≤ 2 * (2 * Real.pi)⁻¹ * C_low * C_l * T ^ ((1 / 2 : ℝ) + ε) := by
    dsimp only [IR_low]
    rw [norm_mul, show ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ by
      rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]]
    have hlg : Real.log T ≤ C_l * T ^ ε := by simpa using hT_l T hT_Tl
    calc 2 * ((2 * Real.pi)⁻¹ * ‖∫ y in (1 : ℝ)..y₀, _‖)
        ≤ 2 * (2 * Real.pi)⁻¹ * C_low * C_l * T ^ ε :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hLow_bd.trans (mul_le_mul_of_nonneg_left hlg hC_low.le)) (by positivity))
            zero_le_two).trans_eq (by ring)
      _ ≤ 2 * (2 * Real.pi)⁻¹ * C_low * C_l * T ^ ((1 / 2 : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)) (by positivity)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le _)]
  change ‖(extremaSecondMomentSum T : ℂ) - (2 * ((intI1 T).re : ℂ) + Tw 1 T)‖ ≤ _
  rw [hmain_id]
  have htri : ‖((extremaSecondMomentSum T : ℂ) - ∑ ρ ∈ S, resTerm ρ) +
        ((B_main - T_main) + (B_tw - T_tw) + (Tw T T' - Tw 1 y₀)) +
        2 * ((I_R.re : ℂ) - ((intI1 T).re : ℂ))‖ ≤
      ‖(extremaSecondMomentSum T : ℂ) - ∑ ρ ∈ S, resTerm ρ‖ +
        (‖B_main‖ + ‖T_main‖ + ‖B_tw‖ + ‖T_tw‖ + ‖Tw T T'‖ + 2 * ‖IR_top‖) +
        ‖Tw 1 y₀‖ + 2 * ‖IR_low‖ := by
    set X₁ : ℂ := (extremaSecondMomentSum T : ℂ) - ∑ ρ ∈ S, resTerm ρ
    set X₂ : ℂ := (B_main - T_main) + (B_tw - T_tw) + (Tw T T' - Tw 1 y₀)
    set X₃ : ℂ := 2 * ((I_R.re : ℂ) - ((intI1 T).re : ℂ))
    have hmid : ‖X₂‖ ≤ ‖B_main‖ + ‖T_main‖ + ‖B_tw‖ + ‖T_tw‖ + ‖Tw T T'‖ + ‖Tw 1 y₀‖ := by
      have h1 := norm_add_le ((B_main - T_main) + (B_tw - T_tw)) (Tw T T' - Tw 1 y₀)
      have h2 := norm_add_le (B_main - T_main) (B_tw - T_tw)
      have h3 := norm_sub_le B_main T_main
      have h4 := norm_sub_le B_tw T_tw
      have h5 := norm_sub_le (Tw T T') (Tw 1 y₀)
      linarith
    have hout := (norm_add_le (X₁ + X₂) X₃).trans (add_le_add (norm_add_le X₁ X₂) hre_diff)
    linarith
  have hRes' : ‖(extremaSecondMomentSum T : ℂ) - ∑ ρ ∈ S, resTerm ρ‖ ≤
      C_res * T ^ ((1 / 2 : ℝ) + ε) := by rwa [norm_sub_rev]
  have hMtw1 : ‖Tw 1 y₀‖ ≤ ‖Tw 1 y₀‖ * T ^ ((1 / 2 : ℝ) + ε) :=
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow hT1.le (by positivity))
  have hK_exp : K_tot * T ^ ((1 / 2 : ℝ) + ε) =
      C_res * T ^ ((1 / 2 : ℝ) + ε) + C_e * T ^ ((1 / 2 : ℝ) + ε) +
      ‖Tw 1 y₀‖ * T ^ ((1 / 2 : ℝ) + ε) +
      2 * (2 * Real.pi)⁻¹ * C_low * C_l * T ^ ((1 / 2 : ℝ) + ε) := by dsimp [K_tot]; ring
  linarith

/-- Unconditional Cauchy contour reduction via `RiemannZeta.riemannHypothesis`: for every
`ε > 0`, `extremaSecondMomentSum T = 2 Re(I₁(T)) - (1 / (2π)) ∫_1^T (χ'/χ)(1/2 + it)
|ζ(1/2 + it)|² dt + O_ε(T ^ (1 / 2 + ε))`. -/
theorem extremaSecondMomentSum_eq_two_re_intI1_add_twisted {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦
      (extremaSecondMomentSum T : ℂ) -
        (2 * ((intI1 T).re : ℂ) +
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (1 : ℝ)..T,
              (-logDeriv chi ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) :=
  extremaSecondMomentSum_eq_two_re_intI1_add_twisted_of_rh RiemannZeta.riemannHypothesis hε

/-! ### Section 4: `J₀` Evaluation, Cancellation Lemma, and Reduction to `J_k` -/

private lemma vonMangoldt_mul_divisorCount_le (n : ℕ) :
    (Λ * divisorCount) n ≤ Real.log n * divisorCount n := by
  have hconv : Λ * divisorCount = ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) := by
    rw [divisorCount_eq_zeta_mul_zeta, ← mul_assoc, ArithmeticFunction.vonMangoldt_mul_zeta]
  rw [hconv, ArithmeticFunction.coe_mul_zeta_apply]
  have hsum : ∑ d ∈ n.divisors, ArithmeticFunction.log d ≤ ∑ _ ∈ n.divisors, Real.log n :=
    Finset.sum_le_sum fun d hd ↦ by
      rw [ArithmeticFunction.log_apply]
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))
        (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
          (Nat.dvd_of_mem_divisors hd)))
  exact hsum.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, divisorCount_apply, mul_comm])

/-- Stationary-phase evaluation of `J₀(T)` in terms of `-partialSumA0 (T / (2π))` up to
`O_ε(T ^ (1 / 2 + ε))`. -/
theorem intJ0_eq_neg_partialSumA0_add_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦ intJ0 T - ((-partialSumA0 (T / (2 * Real.pi)) : ℝ) : ℂ))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨C_d, hC_d, hd_bd⟩ := exists_divisorCount_le_rpow (δ := ε / 4) (by positivity)
  obtain ⟨C_sp, hC_sp, hSP⟩ := stationaryPhase_negPow_quant 0
  obtain ⟨C_l3, hC_l3, T_l3, _, hT_l3⟩ := exists_log_pow_le_rpow 3 (half_pos hε)
  let b : ℕ → ℂ := fun m ↦ -(((Λ * divisorCount) m : ℝ) : ℂ)
  have hΛd_nn : ∀ m : ℕ, 0 ≤ (Λ * divisorCount) m := fun m ↦ by
    rw [ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (divisorCount_nonneg x.2)
  set m₀ : ℕ := ⌈(100 : ℝ) / (2 * Real.pi)⌉₊
  set M_init := ‖∑ m ∈ Finset.Ico 1 m₀, b m‖
  set K := M_init + C_sp * (4 * Real.exp 1 * C_l3 + C_d * 102 * C_l3)
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (max (max 200 (Real.exp 2)) T_l3)] with T hT
  simp only [max_le_iff] at hT; rcases hT with ⟨⟨hT200, hTexp2⟩, hTTl3⟩
  have hT1 : 1 < T := by linarith
  have hTpos : 0 < T := by linarith
  have hlog_ge2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hTexp2)
  have hlog3_le : (Real.log T) ^ 3 ≤ C_l3 * T ^ (ε / 2) := hT_l3 T hTTl3
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have hc32 : contourC T ≤ 3 / 2 := contourC_le_three_halves hTexp2
  have hsum_b : LSeriesSummable b (contourC T : ℂ) := by
    refine (LSeriesSummable_vonMangoldt_mul_divisorCount (s := (contourC T : ℂ))
      (by simpa using hc1)).neg.congr fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [b, LSeries.term, hn, neg_div]
  set B_max := C_d * Real.log T * T ^ (ε / 4)
  have hbm : ∀ m ∈ Finset.Icc 1 ⌊T / Real.pi⌋₊, ‖b m‖ ≤ B_max := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmT : (m : ℝ) ≤ T :=
      ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm).2).trans
        (div_le_self hTpos.le (by linarith [Real.pi_gt_three]))
    dsimp only [b]; rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hΛd_nn m)]
    exact ((vonMangoldt_mul_divisorCount_le m).trans
      (mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hm1) hmT) (hd_bd m hm1)
        (divisorCount_nonneg m) (by linarith))).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg m) hmT (by positivity)) hC_d.le) (by linarith)).trans_eq
        (by dsimp [B_max]; ring)
  have hsp := hSP 100 T (by linarith [Real.pi_lt_four]) (by linarith)
    (contourC T) ⟨hc1, by linarith⟩ b hsum_b B_max (by dsimp [B_max]; positivity) hbm
  simp only [Nat.cast_zero, neg_zero, zpow_zero, Complex.ofReal_one, mul_one] at hsp
  have hint_eq : intJ0 T = (1 / (2 * Real.pi : ℂ)) *
      (∫ t in (100 : ℝ)..T, RiemannZeta.chiFactor (1 - (contourC T : ℂ) - (t : ℂ) * I) *
        (∑' m : ℕ, LSeries.term b ((contourC T : ℂ) + (t : ℂ) * I) m)) := by
    rw [intJ0_def, intJ0From_def]; congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s, hc1]
    have hchi : chi (1 - s) = RiemannZeta.chiFactor (1 - (contourC T : ℂ) - (t : ℂ) * I) := by
      rw [chi_eq_RiemannZeta_chiFactor (by simp [s]; linarith)]; congr 1; dsimp [s]; ring
    have hL : (∑' m : ℕ, LSeries.term b s m) =
        (-LSeries (fun n ↦ (Λ n : ℂ)) s) * riemannZeta s ^ 2 := by
      have hterm : (fun m : ℕ ↦ LSeries.term b s m) =
          fun m : ℕ ↦ -LSeries.term (fun n ↦ ((Λ * divisorCount) n : ℂ)) s m := by
        ext m; by_cases hm : m = 0 <;> simp [b, LSeries.term, hm, neg_div]
      rw [hterm, tsum_neg, show (∑' m, LSeries.term (fun n ↦ ((Λ * divisorCount) n : ℂ)) s m) =
          LSeries (fun n ↦ ((Λ * divisorCount) n : ℂ)) s from rfl,
        LSeries_vonMangoldt_mul_divisorCount hs_re,
        ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re,
        neg_div, ← logDeriv_apply]; ring
    rw [hchi, hL]; ring
  have hsum_main_eq : (∑ m ∈ Finset.Icc m₀ ⌊T / (2 * Real.pi)⌋₊, b m) -
        ((-partialSumA0 (T / (2 * Real.pi)) : ℝ) : ℂ) = -(∑ m ∈ Finset.Ico 1 m₀, b m) := by
    have hm₀_ge1 : 1 ≤ m₀ := Nat.ceil_pos.mpr (by positivity)
    have hm₀_le : m₀ ≤ ⌊T / (2 * Real.pi)⌋₊ + 1 :=
      (Nat.ceil_mono (div_le_div_of_nonneg_right (show (100 : ℝ) ≤ T by linarith)
        (by positivity))).trans
        (Nat.ceil_le.mpr (by push_cast; linarith [Nat.lt_floor_add_one (T / (2 * Real.pi))]))
    have hA0 : ((-partialSumA0 (T / (2 * Real.pi)) : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, b m := by
      rw [partialSumA0_def, Complex.ofReal_neg, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    have hsplit : Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊ =
        Finset.Ico 1 m₀ ∪ Finset.Icc m₀ ⌊T / (2 * Real.pi)⌋₊ := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico 1 m₀) (Finset.Icc m₀ ⌊T / (2 * Real.pi)⌋₊) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    rw [hA0, hsplit, Finset.sum_union hdisj]; ring
  have htsum_bd : (∑' m : ℕ, ‖LSeries.term b (contourC T : ℂ) m‖) ≤ 4 * (Real.log T) ^ 3 := by
    have hof : LSeries (fun m ↦ ((Λ * divisorCount) m : ℂ)) (contourC T : ℂ) =
        ↑(∑' m : ℕ, ‖LSeries.term b (contourC T : ℂ) m‖) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [LSeries.term_of_ne_zero hm, LSeries.norm_term_eq, ite_eq_right hm]
        dsimp only [b]
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hΛd_nn m), Complex.ofReal_re,
          Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg m), Complex.ofReal_natCast]
    have hre : (∑' m : ℕ, ‖LSeries.term b (contourC T : ℂ) m‖) =
        (LSeries (fun m ↦ ((Λ * divisorCount) m : ℂ)) (contourC T : ℂ)).re := by
      rw [hof, Complex.ofReal_re]
    rw [hre, LSeries_vonMangoldt_mul_divisorCount (by simpa using hc1)]
    have hld : ‖logDeriv riemannZeta (contourC T : ℂ)‖ ≤ Real.log T := by
      have h1 := norm_logDeriv_riemannZeta_le_neg_re (s := (contourC T : ℂ)) (by simpa using hc1)
      have h2 := Complex.re_neg_logDeriv_riemannZeta_lt_inv_sub_one hc1 (by linarith)
      simp only [Complex.ofReal_re, Complex.neg_re] at h1 h2
      have hinv : (contourC T - 1)⁻¹ = Real.log T := by rw [contourC_def]; ring_nf; rw [inv_inv]
      linarith
    have hζ : ‖riemannZeta (contourC T : ℂ)‖ ≤ 2 * Real.log T := by
      have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (contourC T : ℂ))
        (by simpa using hc1)
      rw [show 1 / ((contourC T : ℂ).re - 1) = Real.log T by simp [contourC_def]] at h1; linarith
    calc (-logDeriv riemannZeta (contourC T : ℂ) * riemannZeta (contourC T : ℂ) ^ 2).re
        ≤ ‖-logDeriv riemannZeta (contourC T : ℂ) * riemannZeta (contourC T : ℂ) ^ 2‖ :=
          Complex.re_le_norm _
      _ = ‖logDeriv riemannZeta (contourC T : ℂ)‖ * ‖riemannZeta (contourC T : ℂ)‖ ^ 2 := by
          rw [norm_mul, norm_neg, norm_pow]
      _ ≤ Real.log T * (2 * Real.log T) ^ 2 :=
          mul_le_mul hld (pow_le_pow_left₀ (norm_nonneg _) hζ 2) (by positivity) (by linarith)
      _ = 4 * (Real.log T) ^ 3 := by ring
  have hT2pi_pow : (T / (2 * Real.pi)) ^ (contourC T - 1 / 2) ≤ Real.exp 1 * T ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) (div_le_self hTpos.le (by linarith [Real.pi_gt_three]))
      (by linarith)).trans <|
        (show T ^ (contourC T - 1 / 2) = T ^ (contourC T - 1) * T ^ (1 / 2 : ℝ) by
          rw [← Real.rpow_add hTpos]; congr 1; ring).trans_le <| mul_le_mul_of_nonneg_right
          (rpow_contourC_sub_one_le ((Real.exp_le_exp.mpr one_le_two).trans hTexp2) hT1.le le_rfl)
          (Real.rpow_nonneg hTpos.le _)
  have hterm1 : (∑' m : ℕ, ‖LSeries.term b (contourC T : ℂ) m‖) *
      (T / (2 * Real.pi)) ^ (contourC T - 1 / 2) ≤
      4 * Real.exp 1 * C_l3 * T ^ ((1 / 2 : ℝ) + ε) :=
    (mul_le_mul htsum_bd hT2pi_pow (Real.rpow_nonneg (by positivity) _) (by positivity)).trans <|
      (show _ = 4 * Real.exp 1 * ((Real.log T) ^ 3 * T ^ (1 / 2 : ℝ)) by ring).trans_le <|
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog3_le (by positivity))
          (by positivity)).trans <| (show _ = 4 * Real.exp 1 * C_l3 * T ^ ((1 / 2 : ℝ) + ε / 2) by
            rw [show (C_l3 * T ^ (ε / 2)) * T ^ (1 / 2 : ℝ) =
              C_l3 * (T ^ (1 / 2 : ℝ) * T ^ (ε / 2)) by ring, ← Real.rpow_add hTpos]; ring).trans_le
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith))
            (by positivity))
  have hterm2 : B_max * (100 + Real.sqrt T * (1 + Real.log T)) ≤
      C_d * 102 * C_l3 * T ^ ((1 / 2 : ℝ) + ε) := by
    have hsqrt : 100 + Real.sqrt T * (1 + Real.log T) ≤ 102 * T ^ (1 / 2 : ℝ) * Real.log T := by
      rw [Real.sqrt_eq_rpow]
      nlinarith [Real.one_le_rpow hT1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hlog2 : (Real.log T) ^ 2 ≤ C_l3 * T ^ (ε / 2) :=
      (by nlinarith : (Real.log T) ^ 2 ≤ (Real.log T) ^ 3).trans hlog3_le
    exact (mul_le_mul_of_nonneg_left hsqrt (by dsimp [B_max]; positivity)).trans <|
      (show _ = C_d * 102 * ((Real.log T) ^ 2 * (T ^ (1 / 2 : ℝ) * T ^ (ε / 4))) by
        dsimp [B_max]; ring).trans_le <|
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog2 (by positivity))
          (by positivity)).trans <|
          (show _ = C_d * 102 * C_l3 * T ^ ((1 / 2 : ℝ) + (3 / 4 : ℝ) * ε) by
            have : T ^ (ε / 2) * (T ^ (1 / 2 : ℝ) * T ^ (ε / 4)) =
                T ^ ((1 / 2 : ℝ) + (3 / 4 : ℝ) * ε) := by
              rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; ring
            linear_combination (C_d * 102 * C_l3) * this).trans_le
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith))
            (by positivity))
  rw [← hint_eq] at hsp
  rw [show intJ0 T - ((-partialSumA0 (T / (2 * Real.pi)) : ℝ) : ℂ) =
      (intJ0 T - ∑ m ∈ Finset.Icc m₀ ⌊T / (2 * Real.pi)⌋₊, b m) - ∑ m ∈ Finset.Ico 1 m₀, b m by
        linear_combination hsum_main_eq,
    Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le _)]
  have htri := norm_sub_le (intJ0 T - ∑ m ∈ Finset.Icc m₀ ⌊T / (2 * Real.pi)⌋₊, b m)
    (∑ m ∈ Finset.Ico 1 m₀, b m)
  have hM_le : M_init ≤ M_init * T ^ ((1 / 2 : ℝ) + ε) :=
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow hT1.le (by positivity))
  have hsp' := (hsp.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC_sp.le)).trans_eq
    (by ring : C_sp * (4 * Real.exp 1 * C_l3 * T ^ ((1 / 2 : ℝ) + ε) +
      C_d * 102 * C_l3 * T ^ ((1 / 2 : ℝ) + ε)) =
      C_sp * (4 * Real.exp 1 * C_l3 + C_d * 102 * C_l3) * T ^ ((1 / 2 : ℝ) + ε))
  dsimp only [K, M_init] at hM_le ⊢; linarith

/-- Asymptotic evaluation of `J₀(T)` under `RiemannHypothesis` (Eq. `\label{eq:J0}`). -/
theorem intJ0_asymp_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦
      intJ0 T -
        ((-(T / (4 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) *
            (1 - Real.eulerMascheroniConstant) +
          (T / (2 * Real.pi)) * (-1 + Real.eulerMascheroniConstant) : ℝ) : ℂ))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  have h1 := intJ0_eq_neg_partialSumA0_add_isBigO hε
  obtain ⟨C, hC⟩ := ((partialSumA0_asymp_of_rh hRH hε).comp_tendsto
    (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 * Real.pi by positivity))).bound
  have h2 : (fun T : ℝ ↦
      ((-partialSumA0 (T / (2 * Real.pi)) : ℝ) : ℂ) -
        ((-(T / (4 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) *
            (1 - Real.eulerMascheroniConstant) +
          (T / (2 * Real.pi)) * (-1 + Real.eulerMascheroniConstant) : ℝ) : ℂ))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
    refine IsBigO.of_bound (max C 0) ?_
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with T hT hTpos
    have hdiv_le : (T / (2 * Real.pi)) ^ ((1 / 2 : ℝ) + ε) ≤ T ^ ((1 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow (by positivity) (div_le_self hTpos.le (by linarith [Real.pi_gt_three]))
        (by positivity)
    rw [← Complex.ofReal_sub, Complex.norm_real,
      show -partialSumA0 (T / (2 * Real.pi)) -
        (-(T / (4 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) *
            (1 - Real.eulerMascheroniConstant) +
          (T / (2 * Real.pi)) * (-1 + Real.eulerMascheroniConstant)) =
        -partialSumA0 (T / (2 * Real.pi)) - (T / (2 * Real.pi)) *
          (-(1 / 2) * (Real.log (T / (2 * Real.pi))) ^ 2 +
            (1 - Real.eulerMascheroniConstant) * Real.log (T / (2 * Real.pi)) +
            (-1 + Real.eulerMascheroniConstant)) by ring,
      Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le _)]
    have hT' : ‖-partialSumA0 (T / (2 * Real.pi)) - (T / (2 * Real.pi)) *
        (-(1 / 2) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          (1 - Real.eulerMascheroniConstant) * Real.log (T / (2 * Real.pi)) +
          (-1 + Real.eulerMascheroniConstant))‖ ≤
        C * (T / (2 * Real.pi)) ^ ((1 / 2 : ℝ) + ε) := by
      simpa [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity :
        0 ≤ T / (2 * Real.pi)) _)] using hT
    exact hT'.trans (mul_le_mul (le_max_left C 0) hdiv_le (by positivity) (le_max_right C 0))
  exact (h1.add h2).congr_left fun T ↦ by ring

/-- Unconditional asymptotic evaluation of `J₀(T)` via `RiemannZeta.riemannHypothesis`
(Eq. `\label{eq:J0}`). -/
theorem intJ0_asymp {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦
      intJ0 T -
        ((-(T / (4 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) *
            (1 - Real.eulerMascheroniConstant) +
          (T / (2 * Real.pi)) * (-1 + Real.eulerMascheroniConstant) : ℝ) : ℂ))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) :=
  intJ0_asymp_of_rh RiemannZeta.riemannHypothesis hε

/-- **Cancellation lemma (Section 4.3)**: under `RiemannHypothesis`, `2 * J₀(T)` cancels the
twisted second moment `-(1 / (2π)) ∫_1^T (χ'/χ)(1/2 + it) |ζ(1/2 + it)|² dt` up to
`O_ε(T ^ (1 / 2 + ε))`. -/
theorem two_intJ0_add_twistedSecondMoment_isBigO_of_rh (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦
      2 * intJ0 T +
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (1 : ℝ)..T,
            (-logDeriv chi ((1 / 2 : ℂ) + (t : ℂ) * I)) *
              ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  refine (((intJ0_asymp_of_rh hRH hε).const_mul_left (2 : ℂ)).add
    (twistedSecondMoment_asymp hε)).congr_left fun T ↦ ?_
  push_cast; ring

/-- Unconditional cancellation lemma via `RiemannZeta.riemannHypothesis`: `2 * J₀(T)` cancels
the twisted second moment `-(1 / (2π)) ∫_1^T (χ'/χ)(1/2 + it) |ζ(1/2 + it)|² dt` up to
`O_ε(T ^ (1 / 2 + ε))`. -/
theorem two_intJ0_add_twistedSecondMoment_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦
      2 * intJ0 T +
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (1 : ℝ)..T,
            (-logDeriv chi ((1 / 2 : ℂ) + (t : ℂ) * I)) *
              ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) :=
  two_intJ0_add_twistedSecondMoment_isBigO_of_rh RiemannZeta.riemannHypothesis hε

private lemma rpow_half_mul_log_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T) =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  refine ((isBigO_refl (fun T : ℝ ↦ T ^ (1 / 2 : ℝ)) atTop).mul
    (isLittleO_log_rpow_atTop hε).isBigO).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; rw [← Real.rpow_add hT]

private lemma isBigO_rpow_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun T : ℝ ↦ T ^ a) =O[atTop] fun T : ℝ ↦ T ^ b :=
  IsBigO.of_bound 1 (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hT hab)

private lemma isBigO_re_of_complex {f : ℝ → ℂ} {g : ℝ → ℝ}
    (h : f =O[atTop] g) : (fun T ↦ (f T).re) =O[atTop] g := by
  obtain ⟨C, hC⟩ := h.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with T hT; exact (Complex.abs_re_le_norm _).trans hT

/-- **Equation**: under `RiemannHypothesis`, for every `ε > 0`,
there is `T₀ ≥ 100` such that `∑' k, intJkFrom (k + 1) T₀ T` converges for large `T` and
`extremaSecondMomentSum T = 2 * Re(∑' k, intJkFrom (k + 1) T₀ T) + O_ε(T ^ (1 / 2 + ε))`. -/
theorem extremaSecondMomentSum_eq_two_re_tsum_intJkFrom_of_rh (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧
      (∀ᶠ T : ℝ in atTop, Summable (fun k : ℕ ↦ intJkFrom (k + 1) T₀ T)) ∧
      (fun T : ℝ ↦
        extremaSecondMomentSum T -
          2 * (∑' k : ℕ, intJkFrom (k + 1) T₀ T).re)
        =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨T₀, hT₀, hsumm, hI1⟩ := intI1_eq_intJ0From_add_tsum_intJkFrom_of_rh hRH
  refine ⟨T₀, hT₀, hsumm, ?_⟩
  have h1 := isBigO_re_of_complex
    (extremaSecondMomentSum_eq_two_re_intI1_add_twisted_of_rh hRH hε)
  have h2 := isBigO_re_of_complex (two_intJ0_add_twistedSecondMoment_isBigO_of_rh hRH hε)
  have hJ0_shift : (fun T : ℝ ↦ intJ0From T₀ T - intJ0 T)
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) :=
    (((intJ0From_sub_isBigO_const T₀ (by linarith)).sub
      intJ0_sub_intJ0From_one_isBigO).congr_left fun T ↦ by ring).trans <|
      (isBigO_rpow_of_le (a := 0) (by positivity)).congr_left fun _ ↦ Real.rpow_zero _
  have h3 := (isBigO_re_of_complex ((hI1.trans (rpow_half_mul_log_isBigO hε)).add
    hJ0_shift)).const_mul_left (2 : ℝ)
  refine ((h1.add h2).add h3).congr_left fun T ↦ ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]; ring

/-- Unconditional **Equation** via
`RiemannZeta.riemannHypothesis`: for every `ε > 0`, there is `T₀ ≥ 100` such that
`∑' k, intJkFrom (k + 1) T₀ T` converges for large `T` and
`extremaSecondMomentSum T = 2 * Re(∑' k, intJkFrom (k + 1) T₀ T) + O_ε(T ^ (1 / 2 + ε))`. -/
theorem extremaSecondMomentSum_eq_two_re_tsum_intJkFrom {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧
      (∀ᶠ T : ℝ in atTop, Summable (fun k : ℕ ↦ intJkFrom (k + 1) T₀ T)) ∧
      (fun T : ℝ ↦
        extremaSecondMomentSum T -
          2 * (∑' k : ℕ, intJkFrom (k + 1) T₀ T).re)
        =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) :=
  extremaSecondMomentSum_eq_two_re_tsum_intJkFrom_of_rh RiemannZeta.riemannHypothesis hε

/-- **Truncated reduction to `J_k` on `[T^(1/4), T]`**: under `RiemannHypothesis`, there exists
`A₀ > 0` such that for every `A ≥ A₀` and `ε > 0`, with `K₂ T = ⌈A log T / log log T⌉₊`,
`extremaSecondMomentSum T = 2 * Re(∑_{k=1}^{K₂ T} intJkFrom k (T^(1/4)) T) + O_ε(T^(1/2 + ε))`. -/
theorem exists_cutoffK2_extremaSecondMomentSum_sub_two_re_sum_intJkFrom_of_rh
    (hRH : RiemannHypothesis) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ ε : ℝ, 0 < ε →
      let K₂ : ℝ → ℕ := fun T ↦ ⌈A * Real.log T / Real.log (Real.log T)⌉₊
      (fun T : ℝ ↦
        extremaSecondMomentSum T -
          2 * (∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T).re)
        =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨A₀, hA₀, htrunc⟩ := exists_cutoffK2_intI1_sub_trunc_of_rh hRH
  refine ⟨A₀, hA₀, fun A hA ε hε ↦ ?_⟩
  intro K₂
  have h1 := isBigO_re_of_complex
    (extremaSecondMomentSum_eq_two_re_intI1_add_twisted_of_rh hRH hε)
  have h2 := isBigO_re_of_complex (two_intJ0_add_twistedSecondMoment_isBigO_of_rh hRH hε)
  have hJ0_q : (fun T : ℝ ↦ intJ0From (T ^ (1 / 4 : ℝ)) T - intJ0 T)
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) :=
    ((intJ0From_rpow_quarter_sub_intJ0From_one_isBigO.trans
      (isBigO_rpow_of_le (by linarith))).sub
      (intJ0_sub_intJ0From_one_isBigO.trans
        ((isBigO_rpow_of_le (a := 0) (by positivity)).congr_left fun _ ↦
          Real.rpow_zero _))).congr_left fun T ↦ by ring
  have h3 := (isBigO_re_of_complex (((htrunc A hA).trans (rpow_half_mul_log_isBigO hε)).add
    hJ0_q)).const_mul_left (2 : ℝ)
  refine ((h1.add h2).add h3).congr_left fun T ↦ ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]; ring

/-- Unconditional truncated reduction to `J_k` on `[T^(1/4), T]` via
`RiemannZeta.riemannHypothesis`: there exists `A₀ > 0` such that for every `A ≥ A₀` and `ε > 0`,
with `K₂ T = ⌈A log T / log log T⌉₊`,
`extremaSecondMomentSum T = 2 * Re(∑_{k=1}^{K₂ T} intJkFrom k (T^(1/4)) T) + O_ε(T^(1/2 + ε))`.
-/
theorem exists_cutoffK2_extremaSecondMomentSum_sub_two_re_sum_intJkFrom :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ ε : ℝ, 0 < ε →
      let K₂ : ℝ → ℕ := fun T ↦ ⌈A * Real.log T / Real.log (Real.log T)⌉₊
      (fun T : ℝ ↦
        extremaSecondMomentSum T -
          2 * (∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T).re)
        =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) :=
  exists_cutoffK2_extremaSecondMomentSum_sub_two_re_sum_intJkFrom_of_rh
    RiemannZeta.riemannHypothesis

end Papers.arxiv_2411_05573
