module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import Papers.arxiv_2408_15015.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Recession-Aware Discrete $f$-Divergences, General Properties, and Canonical Families

Recession-aware discrete Csiszár $f$-divergences on finite probability mass functions, general
properties (affine invariance, linearity in the generator, joint convexity, lower semicontinuity,
and RDPF attainment), and canonical divergence families (Kullback–Leibler, Jensen–Shannon, total
variation, and $\alpha$-divergences).

## Main declarations
* `fRecessionSlope`, `monotoneOn_div_sub_one_of_convexOn`, `tendsto_fRecessionSlope`,
  `fDivSubgrad_le_fRecessionSlope`, `fRecessionSlope_ne_bot`.
* `pmfFDiv`, `pmfFDivReal`, `pmfFDiv_eq_fDiv_of_ac`, `pmfFDiv_eq_fDiv_of_forall_ne_zero`,
  `pmfFDiv_eq_fDiv_of_fRecessionSlope_eq_top`, `pmfFDivReal_eq_sum_of_forall_ne_zero`,
  `pmfFDivReal_eq_sum_of_fRecessionSlope_eq_coe`, `pmfFDiv_self`, `pmfFDivReal_nonneg`,
  `pmfFDiv_eq_zero_iff`.
* `pmfFDiv_add_mul_sub_one`, `pmfFDiv_add`, `pmfFDiv_mix_le`, `pmfFDiv_mix_right_le`,
  `rdpf_pmfFDiv_convex`, `rdpfReal_pmfFDiv_convex`, `isClosed_pmfFDiv_sublevel`,
  `exists_achiever_rdpf_pmfFDiv`.
* `pmfFDiv_mul_log`, `fJS`, `strictConvexOn_fJS`, `convexOn_fJS`, `pmfFDiv_fJS`,
  `pmfFDiv_fJS_ne_top`, `pmfFDiv_fJS_eq_two_mul_jensenShannonDiv`, `fTV`, `convexOn_fTV`,
  `pmfFDiv_fTV`, `pmfFDiv_fTV_ne_top`, `pmfFDivReal_fTV`, `fAlphaGen`, `strictConvexOn_fAlphaGen`,
  `convexOn_fAlphaGen`, `pmfFDiv_fAlphaGen_one`, `pmfFDiv_fAlphaGen_zero`, `pmfFDiv_fAlphaGen_two`.

## Source correspondence (`main.tex`)
* `\label{sec: f-divergences}` (`lines 200–255`): recession-aware discrete $f$-divergence
  (`pmfFDiv`, `pmfFDivReal`), KL/JS/TV/$\alpha$-divergence families, linearity, joint convexity,
  and affine invariance.
* `\label{def:rdpf}` (`lines 165–191`): lower semicontinuity (`isClosed_pmfFDiv_sublevel`) and
  primal RDPF attainment (`exists_achiever_rdpf_pmfFDiv`) for general $f$-divergences.

## Formalization notes
* None in the discrete $f$-divergence core and canonical families; smooth second-argument
  dual-tilt calculus and the `\label{lemma: LowboundTV}` normalization note live in
  `Papers/arxiv-2408.15015/FDivergenceSmooth.lean`. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Recession Slope and Recession-Aware Discrete $f$-Divergence -/

section RecessionAndPMFFDiv
/-- Asymptotic recession slope $f'(\infty) = \lim_{t \to \infty} f(t)/t \in [-\infty, +\infty]$ of a
generator $f : \mathbb{R} \to \mathbb{R}$. -/
def fRecessionSlope (f : ℝ → ℝ) : EReal :=
  limUnder atTop (fun t : ℝ ↦ ((f t / t : ℝ) : EReal))
/-- Definitional unfolding of `fRecessionSlope`. -/
theorem fRecessionSlope_def (f : ℝ → ℝ) :
    fRecessionSlope f = limUnder atTop (fun t : ℝ ↦ ((f t / t : ℝ) : EReal)) := by rfl
/-- For `f` convex on `(0, ∞)` with `f 1 = 0`, the secant `t ↦ f t / (t - 1)` is monotone on
`(1, ∞)`. -/
theorem monotoneOn_div_sub_one_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) : MonotoneOn (fun t ↦ f t / (t - 1)) (Set.Ioi 1) := by
  intro s hs t ht hst; rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
  have hs1 : 0 < s - 1 := sub_pos.mpr hs; have ht1 : 0 < t - 1 := sub_pos.mpr ht
  set u := (t - s) / (t - 1); set v := (s - 1) / (t - 1)
  have huv : u + v = 1 := by
    dsimp [u, v]; rw [← add_div, show t - s + (s - 1) = t - 1 by ring, div_self ht1.ne']
  have hcomb : u • (1 : ℝ) + v • t = s := by
    change u * 1 + v * t = s; dsimp [u, v]; field_simp [ht1.ne']; ring
  have hineq := hf.2 zero_lt_one (zero_lt_one.trans ht)
    (div_nonneg (sub_pos.mpr hlt).le ht1.le) (div_nonneg hs1.le ht1.le) huv
  rw [hcomb, hf1] at hineq; simp only [smul_eq_mul, mul_zero, zero_add] at hineq
  rw [div_le_iff₀ hs1]; exact hineq.trans_eq (by dsimp [v]; ring)
private lemma convexOn_sub_subgrad' {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun t ↦ f t - a * (t - 1)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hfx := hf.2 hx hy hu hv huv; simp only [smul_eq_mul] at hfx ⊢
  have hlin : a * (u * x + v * y - 1) = u * (a * (x - 1)) + v * (a * (y - 1)) := by
    linear_combination a * huv
  linarith
private lemma tendsto_atTop_iSup_of_monotoneOn {α : Type*} [CompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {g : ℝ → α} (hg : MonotoneOn g (Set.Ioi 1)) :
    Tendsto g atTop (𝓝 (⨆ t : Set.Ioi (1 : ℝ), g t)) := by
  rw [tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨⟨t₀, ht₀⟩, hbt₀⟩ := lt_iSup_iff.mp hb
    exact (eventually_ge_atTop t₀).mono fun t ht ↦ hbt₀.trans_le (hg ht₀ (ht₀.trans_le ht) ht)
  · exact (eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦
      (le_iSup (fun s : Set.Ioi (1 : ℝ) ↦ g s) ⟨t, ht⟩).trans_lt hb
private lemma tendsto_fDivShifted_nhdsGT_zero' {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) :
    Tendsto (fDivShifted f a) (𝓝[>] 0) (𝓝 (fDivShifted f a 0)) :=
  ((continuousOn_fDivShifted hf hf1 ha).continuousWithinAt (le_rfl : (0 : ℝ) ∈ Set.Ici 0))
    |>.mono_left (nhdsWithin_mono 0 (Ioi_subset_Ici le_rfl))
private lemma tendsto_fRecessionSlope_aux {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) :
    let M : EReal := ⨆ t : Set.Ioi (1 : ℝ), (((f t - a * (t - 1)) / (t - 1) : ℝ) : EReal)
    ((0 : ℝ) : EReal) ≤ M ∧
      Tendsto (fun t : ℝ ↦ ((f t / t : ℝ) : EReal)) atTop (𝓝 (M + (a : EReal))) ∧
      fRecessionSlope f = M + (a : EReal) ∧
      (fRecessionSlope f - (a : EReal)).toENNReal =
        ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal ((f t - a * (t - 1)) / (t - 1)) := by
  intro M; set g : ℝ → ℝ := fun t ↦ f t - a * (t - 1)
  have hsec_mono := monotoneOn_div_sub_one_of_convexOn (convexOn_sub_subgrad' hf a) (by simp [hf1])
  have hM_nn : ((0 : ℝ) : EReal) ≤ M :=
    (EReal.coe_le_coe_iff.mpr (div_nonneg (sub_nonneg.mpr (ha 2 two_pos))
      (sub_pos.mpr one_lt_two).le)).trans
      (le_iSup (fun s : Set.Ioi (1 : ℝ) ↦ ((g s / (s - 1) : ℝ) : EReal)) ⟨2, one_lt_two⟩)
  have hratio : Tendsto (fun t : ℝ ↦ (t - 1) / t) atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t⁻¹) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h1; refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only; rw [sub_div, div_self ht.ne', one_div]
  have hM_tend : Tendsto (fun t : ℝ ↦ ((g t / (t - 1) : ℝ) : EReal)) atTop (𝓝 M) :=
    tendsto_atTop_iSup_of_monotoneOn fun _ hs _ ht hst ↦
      EReal.coe_le_coe_iff.mpr (hsec_mono hs ht hst)
  have hcongr : (fun t : ℝ ↦ (g t / (t - 1) + a) * ((t - 1) / t)) =ᶠ[atTop]
      fun t : ℝ ↦ f t / t := (eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
    have ht1 : t - 1 ≠ 0 := (sub_pos.mpr ht).ne'; have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    dsimp [g]; field_simp [ht1, ht0]; ring
  have htend_and_eq : Tendsto (fun t : ℝ ↦ ((f t / t : ℝ) : EReal)) atTop (𝓝 (M + (a : EReal))) ∧
      (M + (a : EReal) - (a : EReal)).toENNReal =
        ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal (g t / (t - 1)) := by
    generalize hM_eq : M = M₀; induction M₀ using EReal.rec with
    | bot => exact absurd (hM_eq ▸ hM_nn) (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe m =>
      have hm_real := EReal.tendsto_coe.mp (hM_eq ▸ hM_tend)
      have hreal : Tendsto (fun t : ℝ ↦ (g t / (t - 1) + a) * ((t - 1) / t))
          atTop (𝓝 (m + a)) := by simpa using (hm_real.add tendsto_const_nhds).mul hratio
      refine ⟨(EReal.coe_add m a) ▸ (EReal.tendsto_coe.mpr hreal).congr'
        (hcongr.mono fun _ h ↦ congrArg Real.toEReal h), ?_⟩
      rw [← EReal.coe_add, ← EReal.coe_sub, add_sub_cancel_right, EReal.real_coe_toENNReal]
      exact le_antisymm (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto m).comp hm_real)
          ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦
            le_iSup (fun s : Set.Ioi (1 : ℝ) ↦ ENNReal.ofReal (g s / (s - 1))) ⟨t, ht⟩))
        (iSup_le fun ⟨t, ht⟩ ↦ ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.mp
          (hM_eq ▸ le_iSup (fun s : Set.Ioi (1 : ℝ) ↦ ((g s / (s - 1) : ℝ) : EReal)) ⟨t, ht⟩)))
    | top =>
      rw [EReal.top_add_coe]
      have hsec_top : Tendsto (fun t : ℝ ↦ g t / (t - 1)) atTop atTop :=
        tendsto_atTop.mpr fun B ↦ by
          obtain ⟨⟨t₀, ht₀⟩, ht₀_gt⟩ := lt_iSup_iff.mp (hM_eq ▸ EReal.coe_lt_top B)
          exact (eventually_ge_atTop t₀).mono fun t ht ↦
            (EReal.coe_lt_coe_iff.mp ht₀_gt).le.trans (hsec_mono ht₀ (ht₀.trans_le ht) ht)
      refine ⟨(EReal.tendsto_coe_atTop.comp
        ((hsec_top.atTop_add tendsto_const_nhds).atTop_mul_pos zero_lt_one hratio)).congr'
        (hcongr.mono fun _ h ↦ congrArg Real.toEReal h), ?_⟩
      rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe, EReal.toENNReal_top]
      refine (eq_top_iff.mpr <| le_of_forall_lt fun c hc ↦ ?_).symm
      rcases eq_top_or_lt_top c with rfl | hc_lt; · exact absurd hc (lt_irrefl _)
      obtain ⟨t, ht1, hgt⟩ :=
        ((eventually_gt_atTop (1 : ℝ)).and (hsec_top.eventually_gt_atTop c.toReal)).exists
      calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_lt.ne).symm
        _ < ENNReal.ofReal (g t / (t - 1)) :=
            (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hgt)).mpr hgt
        _ ≤ _ := le_iSup (fun s : Set.Ioi (1 : ℝ) ↦ ENNReal.ofReal (g s / (s - 1))) ⟨t, ht1⟩
  have hlim : fRecessionSlope f = M + (a : EReal) := htend_and_eq.1.limUnder_eq
  exact ⟨hM_nn, htend_and_eq.1, hlim, hlim ▸ htend_and_eq.2⟩
/-- For `f` convex on `(0, ∞)` with `f 1 = 0`, `(f t / t : EReal)` converges to
`fRecessionSlope f` as `t → ∞`. -/
theorem tendsto_fRecessionSlope {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    Tendsto (fun t : ℝ ↦ ((f t / t : ℝ) : EReal)) atTop (𝓝 (fRecessionSlope f)) :=
  let ⟨_, htend, hlim, _⟩ :=
    tendsto_fRecessionSlope_aux hf hf1 (fun _ ht ↦ fDivSubgrad_spec hf hf1 ht)
  hlim ▸ htend
/-- Any global subgradient `a` supporting `f` at `1` on `(0, ∞)` is bounded above by
`fRecessionSlope f`. -/
theorem subgrad_le_fRecessionSlope {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) : (a : EReal) ≤ fRecessionSlope f := by
  obtain ⟨hM_nn, _, hlim, _⟩ := tendsto_fRecessionSlope_aux hf hf1 ha
  rw [hlim]; simpa using add_le_add_left hM_nn (a : EReal)
/-- For `f` convex on `(0, ∞)` with `f 1 = 0`, `fDivSubgrad f ≤ fRecessionSlope f`. -/
theorem fDivSubgrad_le_fRecessionSlope {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) : (fDivSubgrad f : EReal) ≤ fRecessionSlope f :=
  subgrad_le_fRecessionSlope hf hf1 fun _ ht ↦ fDivSubgrad_spec hf hf1 ht
/-- For `f` convex on `(0, ∞)` with `f 1 = 0`, `fRecessionSlope f ≠ ⊥`. -/
theorem fRecessionSlope_ne_bot {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    fRecessionSlope f ≠ ⊥ :=
  ne_of_gt ((EReal.bot_lt_coe (fDivSubgrad f)).trans_le (fDivSubgrad_le_fRecessionSlope hf hf1))
/-- **Recession-aware discrete $f$-divergence** $D_f(p \Vert q) \in [0, \infty]$ on a finite
alphabet $X$, summing the `fDivSubgrad f`-shifted integrand with the conventions
$0 \cdot f(0/0) = 0$, $q(x) f(0^+/1)$ when $p(x) = 0 < q(x)$, and $p(x)(f'(\infty) - a)$ when
$q(x) = 0 < p(x)$. -/
def pmfFDiv {X : Type*} [Fintype X] (f : ℝ → ℝ) (p q : PMF X) : ℝ≥0∞ :=
  ∑ x : X, @ite ℝ≥0∞ (q x = 0) (Classical.propDecidable _)
    (@ite ℝ≥0∞ (p x = 0) (Classical.propDecidable _) 0
      (p x * (fRecessionSlope f - (fDivSubgrad f : EReal)).toENNReal))
    (q x * fDivIntegrand f ((p x).toReal / (q x).toReal))
/-- Definitional unfolding of `pmfFDiv`. -/
theorem pmfFDiv_def {X : Type*} [Fintype X] (f : ℝ → ℝ) (p q : PMF X) :
    pmfFDiv f p q = ∑ x : X, @ite ℝ≥0∞ (q x = 0) (Classical.propDecidable _)
      (@ite ℝ≥0∞ (p x = 0) (Classical.propDecidable _) 0
        (p x * (fRecessionSlope f - (fDivSubgrad f : EReal)).toENNReal))
      (q x * fDivIntegrand f ((p x).toReal / (q x).toReal)) := by rfl
/-- Real-valued discrete $f$-divergence $D_{f,\mathbb{R}}(p \Vert q) =
(D_f(p \Vert q))_{\mathbb{R}}$. -/
def pmfFDivReal {X : Type*} [Fintype X] (f : ℝ → ℝ) (p q : PMF X) : ℝ :=
  (pmfFDiv f p q).toReal
/-- Definitional unfolding of `pmfFDivReal`. -/
theorem pmfFDivReal_def {X : Type*} [Fintype X] (f : ℝ → ℝ) (p q : PMF X) :
    pmfFDivReal f p q = (pmfFDiv f p q).toReal := by rfl
/-- Self-divergence `pmfFDiv f p p` vanishes whenever `f 1 = 0`. -/
@[simp, grind =]
theorem pmfFDiv_self {X : Type*} [Fintype X] {f : ℝ → ℝ} (hf1 : f 1 = 0) (p : PMF X) :
    pmfFDiv f p p = 0 := by
  rw [pmfFDiv_def]; refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hp : p x = 0; · simp [hp]
  · rw [ite_eq_right hp, div_self (ENNReal.toReal_pos hp (p.apply_ne_top x)).ne',
      fDivIntegrand_one hf1, mul_zero]
/-- Real-valued self-divergence `pmfFDivReal f p p` vanishes whenever `f 1 = 0`. -/
@[simp, grind =]
theorem pmfFDivReal_self {X : Type*} [Fintype X] {f : ℝ → ℝ} (hf1 : f 1 = 0) (p : PMF X) :
    pmfFDivReal f p p = 0 := by rw [pmfFDivReal_def, pmfFDiv_self hf1, ENNReal.toReal_zero]
/-- Real-valued discrete $f$-divergence is always nonnegative. -/
theorem pmfFDivReal_nonneg {X : Type*} [Fintype X] (f : ℝ → ℝ) (p q : PMF X) :
    0 ≤ pmfFDivReal f p q := ENNReal.toReal_nonneg
private def pmfFDivPair (f : ℝ → ℝ) (a u v : ℝ) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (v ≤ 0) (Classical.propDecidable _)
    (ENNReal.ofReal u * (fRecessionSlope f - (a : EReal)).toENNReal)
    (ENNReal.ofReal v * fDivShifted f a (u / v))
private lemma pmfFDiv_eq_sum_pair {X : Type*} [Fintype X] (f : ℝ → ℝ) (p q : PMF X) :
    pmfFDiv f p q = ∑ x : X, pmfFDivPair f (fDivSubgrad f) (p x).toReal (q x).toReal := by
  rw [pmfFDiv_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp [pmfFDivPair]
  have hp_ofReal : ENNReal.ofReal (p x).toReal = p x := ENNReal.ofReal_toReal (p.apply_ne_top x)
  have hq_ofReal : ENNReal.ofReal (q x).toReal = q x := ENNReal.ofReal_toReal (q.apply_ne_top x)
  by_cases hq : q x = 0
  · have hq0 : (q x).toReal ≤ 0 := by simp [hq]
    rw [ite_eq_left hq, ite_eq_left hq0, hp_ofReal]
    by_cases hp : p x = 0
    · rw [ite_eq_left hp, hp]; simp
    · rw [ite_eq_right hp]
  · have hq_pos := ENNReal.toReal_pos hq (q.apply_ne_top x)
    rw [ite_eq_right hq, ite_eq_right (not_le.mpr hq_pos), hq_ofReal, fDivIntegrand_def]
private lemma fDivShifted_add_subgrad_diff' {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a b : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t)
    (hb : ∀ t > 0, b * (t - 1) ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    fDivShifted f a t + ENNReal.ofReal (max (a - b) 0) * ENNReal.ofReal t +
        ENNReal.ofReal (max (b - a) 0) =
      fDivShifted f b t + ENNReal.ofReal (max (b - a) 0) * ENNReal.ofReal t +
        ENNReal.ofReal (max (a - b) 0) := by
  set cp := max (a - b) 0; set cm := max (b - a) 0
  have hcp : 0 ≤ cp := le_max_right _ _; have hcm : 0 ≤ cm := le_max_right _ _
  have hdiff : cp - cm = a - b := by
    dsimp [cp, cm]; rcases le_total (a - b) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
  have hpos_eq (s : ℝ) (hs : 0 < s) :
      fDivShifted f a s + ENNReal.ofReal cp * ENNReal.ofReal s + ENNReal.ofReal cm =
        fDivShifted f b s + ENNReal.ofReal cm * ENNReal.ofReal s + ENNReal.ofReal cp := by
    rw [fDivShifted_of_pos f a hs, fDivShifted_of_pos f b hs,
      ← ENNReal.ofReal_mul hcp, ← ENNReal.ofReal_mul hcm,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (ha s hs)) (mul_nonneg hcp hs.le),
      ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr (ha s hs)) (mul_nonneg hcp hs.le)) hcm,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (hb s hs)) (mul_nonneg hcm hs.le),
      ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr (hb s hs)) (mul_nonneg hcm hs.le)) hcp]
    congr 1; linear_combination (s - 1) * hdiff
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have htend (d : ℝ) (hd : ∀ u > 0, d * (u - 1) ≤ f u) (c₁ c₂ : ℝ) :
        Tendsto (fun s : ℝ ↦
          fDivShifted f d s + ENNReal.ofReal c₁ * ENNReal.ofReal s + ENNReal.ofReal c₂)
          (𝓝[>] 0) (𝓝 (fDivShifted f d 0 + ENNReal.ofReal c₁ * ENNReal.ofReal 0 +
            ENNReal.ofReal c₂)) :=
      Tendsto.add (Tendsto.add (tendsto_fDivShifted_nhdsGT_zero' hf hf1 hd)
        ((((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
          ENNReal.continuous_ofReal).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds))
        tendsto_const_nhds
    exact tendsto_nhds_unique ((htend a ha cp cm).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ hpos_eq s hs)) (htend b hb cm cp)
  · exact hpos_eq t ht_pos
private lemma pmfFDiv_eq_sum_pair_of_subgrad {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {b : ℝ}
    (hb : ∀ t > 0, b * (t - 1) ≤ f t) (p q : PMF X) :
    pmfFDiv f p q = ∑ x : X, pmfFDivPair f b (p x).toReal (q x).toReal := by
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  set cp := max (a - b) 0; set cm := max (b - a) 0
  have hcp : 0 ≤ cp := le_max_right _ _; have hcm : 0 ≤ cm := le_max_right _ _
  have hL_a : (a : EReal) ≤ fRecessionSlope f := subgrad_le_fRecessionSlope hf hf1 ha
  have hL_b : (b : EReal) ≤ fRecessionSlope f := subgrad_le_fRecessionSlope hf hf1 hb
  have hrec_diff : (fRecessionSlope f - (a : EReal)).toENNReal + ENNReal.ofReal cp =
      (fRecessionSlope f - (b : EReal)).toENNReal + ENNReal.ofReal cm := by
    generalize hL : fRecessionSlope f = L at hL_a hL_b; induction L using EReal.rec with
    | bot => exact absurd hL_a (not_le_of_gt (EReal.bot_lt_coe a))
    | coe r =>
      have har := EReal.coe_le_coe_iff.mp hL_a; have hbr := EReal.coe_le_coe_iff.mp hL_b
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
        ← ENNReal.ofReal_add (sub_nonneg.mpr har) hcp,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hbr) hcm]
      congr 1; dsimp [cp, cm]; rcases le_total (a - b) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (by linarith)]; linarith
      · rw [max_eq_left hge, max_eq_right (by linarith)]; linarith
    | top =>
      rw [sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg,
        EReal.top_add_coe, EReal.top_add_coe, EReal.toENNReal_top, top_add, top_add]
  have hpt (x : X) :
      pmfFDivPair f a (p x).toReal (q x).toReal +
          ENNReal.ofReal cp * p x + ENNReal.ofReal cm * q x =
        pmfFDivPair f b (p x).toReal (q x).toReal +
          ENNReal.ofReal cm * p x + ENNReal.ofReal cp * q x := by
    have hp_ofReal : ENNReal.ofReal (p x).toReal = p x := ENNReal.ofReal_toReal (p.apply_ne_top x)
    have hq_ofReal : ENNReal.ofReal (q x).toReal = q x := ENNReal.ofReal_toReal (q.apply_ne_top x)
    dsimp [pmfFDivPair]; by_cases hq0 : (q x).toReal ≤ 0
    · have hqx : q x = 0 := (ENNReal.toReal_eq_zero_iff (q x)).mp
        (le_antisymm hq0 ENNReal.toReal_nonneg) |>.resolve_right (q.apply_ne_top x)
      rw [ite_eq_left hq0, ite_eq_left hq0, hp_ofReal, hqx, mul_zero, mul_zero, add_zero, add_zero,
        mul_comm (ENNReal.ofReal cp) (p x), mul_comm (ENNReal.ofReal cm) (p x),
        ← mul_add, ← mul_add, hrec_diff]
    · have hq_pos : 0 < (q x).toReal := not_le.mp hq0; set t := (p x).toReal / (q x).toReal
      have hmul : q x * (fDivShifted f a t + ENNReal.ofReal cp * ENNReal.ofReal t +
            ENNReal.ofReal cm) =
          q x * (fDivShifted f b t + ENNReal.ofReal cm * ENNReal.ofReal t +
            ENNReal.ofReal cp) := congrArg (fun z : ℝ≥0∞ ↦ q x * z)
        (fDivShifted_add_subgrad_diff' hf hf1 ha hb (div_nonneg ENNReal.toReal_nonneg hq_pos.le))
      have hqt : q x * (ENNReal.ofReal cp * ENNReal.ofReal t) = ENNReal.ofReal cp * p x := by
        rw [← hq_ofReal, mul_left_comm, ← ENNReal.ofReal_mul hq_pos.le,
          mul_div_cancel₀ _ hq_pos.ne', hp_ofReal]
      have hqt' : q x * (ENNReal.ofReal cm * ENNReal.ofReal t) = ENNReal.ofReal cm * p x := by
        rw [← hq_ofReal, mul_left_comm, ← ENNReal.ofReal_mul hq_pos.le,
          mul_div_cancel₀ _ hq_pos.ne', hp_ofReal]
      rw [ite_eq_right hq0, ite_eq_right hq0, hq_ofReal]
      simpa only [mul_add, hqt, hqt', mul_comm (q x) (ENNReal.ofReal cm),
        mul_comm (q x) (ENNReal.ofReal cp), add_assoc] using hmul
  have hsum : (∑ x : X, (pmfFDivPair f a (p x).toReal (q x).toReal +
        ENNReal.ofReal cp * p x + ENNReal.ofReal cm * q x)) =
      ∑ x : X, (pmfFDivPair f b (p x).toReal (q x).toReal +
        ENNReal.ofReal cm * p x + ENNReal.ofReal cp * q x) := Finset.sum_congr rfl fun x _ ↦ hpt x
  have hp_sum : ∑ x : X, p x = 1 := (tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe
  have hq_sum : ∑ x : X, q x = 1 := (tsum_fintype fun x ↦ q x).symm.trans q.tsum_coe
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hq_sum, mul_one, add_assoc,
    add_comm (ENNReal.ofReal cm) (ENNReal.ofReal cp)] at hsum
  rw [pmfFDiv_eq_sum_pair]
  exact (ENNReal.add_left_inj
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mp hsum
private lemma fRecessionSlope_sub_toENNReal_eq_iSup_rat {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {a : ℝ}
    (ha : ∀ t > 0, a * (t - 1) ≤ f t) :
    (fRecessionSlope f - (a : EReal)).toENNReal =
      ⨆ r : {r : ℚ // (0 : ℝ) < r}, ENNReal.ofReal (max 0 (fDivRightSlope f a r)) := by
  obtain ⟨_, _, _, hrec_eq⟩ := tendsto_fRecessionSlope_aux hf hf1 ha; rw [hrec_eq]
  set g : ℝ → ℝ := fun s ↦ f s - a * (s - 1); have hg_cvx := convexOn_sub_subgrad' hf a
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hsec_mono := monotoneOn_div_sub_one_of_convexOn hg_cvx hg1
  apply le_antisymm
  · refine iSup_le fun ⟨t, ht⟩ ↦ ?_; obtain ⟨r, htr⟩ := exists_rat_gt t
    have hr1 : (1 : ℝ) < r := ht.trans htr; have hr0 : (0 : ℝ) < r := zero_lt_one.trans hr1
    have hr_int : (r : ℝ) ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hr0
    have h1 := (hg_cvx.slope_le_leftDeriv_of_mem_interior zero_lt_one hr_int hr1).trans
      (hg_cvx.leftDeriv_le_rightDeriv_of_mem_interior hr_int)
    rw [slope_def_field] at h1
    have hfdr : derivWithin (fun t ↦ f t - a * (t - 1)) (Set.Ioi (r : ℝ)) r =
        fDivRightSlope f a r := by rw [fDivRightSlope_def]
    rw [hfdr] at h1; change (f ↑r - a * (↑r - 1) - (f 1 - a * (1 - 1))) / (↑r - 1) ≤ _ at h1
    rw [hf1] at h1; simp only [sub_self, mul_zero, sub_zero] at h1
    exact le_iSup_of_le ⟨r, hr0⟩ (ENNReal.ofReal_le_ofReal
      (((hsec_mono ht hr1 htr.le).trans h1).trans (le_max_right 0 _)))
  · refine iSup_le fun ⟨r, hr0⟩ ↦ ?_; rcases le_or_gt (fDivRightSlope f a r) 0 with hnp | hpos
    · rw [max_eq_left hnp, ENNReal.ofReal_zero]; exact bot_le
    · rw [max_eq_right hpos.le]
      have hratio : Tendsto (fun s : ℝ ↦ fDivRightSlope f a r * ((s - r) / (s - 1)))
          atTop (𝓝 (fDivRightSlope f a r)) := by
        have h1 : Tendsto (fun s : ℝ ↦ (1 : ℝ) + (1 - (r : ℝ)) * (s - 1)⁻¹) atTop (𝓝 1) := by
          have hsub : Tendsto (fun s : ℝ ↦ s + (-1 : ℝ)) atTop atTop :=
            tendsto_id.atTop_add tendsto_const_nhds
          simpa [sub_eq_add_neg] using tendsto_const_nhds.add
            ((tendsto_inv_atTop_zero.comp hsub).const_mul (1 - (r : ℝ)))
        have h2 : Tendsto (fun s : ℝ ↦ fDivRightSlope f a r *
            (1 + (1 - (r : ℝ)) * (s - 1)⁻¹)) atTop (𝓝 (fDivRightSlope f a r * 1)) :=
          tendsto_const_nhds.mul h1
        rw [mul_one] at h2; refine h2.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
        have hs1 : s - 1 ≠ 0 := (sub_pos.mpr hs).ne'; dsimp only; field_simp [hs1]; ring
      refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hratio)
        ((eventually_gt_atTop (max (r : ℝ) 1)).mono fun s hs ↦ ?_)
      have hsr : (r : ℝ) < s := (le_max_left _ _).trans_lt hs
      have hs1 : (1 : ℝ) < s := (le_max_right _ _).trans_lt hs
      have hsl := hg_cvx.rightDeriv_le_slope_of_mem_interior (by simpa using hr0)
        (zero_lt_one.trans hs1) hsr
      rw [slope_def_field] at hsl; have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hsr).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hsr).ne'] at hmul
      have hle_gs : fDivRightSlope f a r * (s - r) ≤ g s := by
        rw [fDivRightSlope_def]; change derivWithin g (Set.Ioi ↑r) ↑r * (s - ↑r) ≤ g s
        linarith [sub_nonneg.mpr (ha r hr0)]
      have hdiv := div_le_div_of_nonneg_right hle_gs (sub_pos.mpr hs1).le
      rw [mul_div_assoc] at hdiv
      exact (ENNReal.ofReal_le_ofReal hdiv).trans
        (le_iSup (fun u : Set.Ioi (1 : ℝ) ↦ ENNReal.ofReal (g u / (u - 1))) ⟨s, hs1⟩)
private lemma pmfFDivPair_eq_iSup_affine {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    pmfFDivPair f a u v = ⨆ r : {r : ℚ // (0 : ℝ) < r}, ENNReal.ofReal (max 0
      ((f r - a * ((r : ℝ) - 1) - fDivRightSlope f a r * r) * v + fDivRightSlope f a r * u)) := by
  dsimp [pmfFDivPair]; rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [ite_eq_left le_rfl]; simp only [mul_zero, zero_add]
    rcases eq_or_lt_of_le hu with rfl | hu_pos; · simp
    · rw [fRecessionSlope_sub_toENNReal_eq_iSup_rat hf hf1 ha, ENNReal.mul_iSup]
      refine iSup_congr fun r ↦ ?_
      rw [← ENNReal.ofReal_mul hu, mul_max_of_nonneg _ _ hu, mul_zero, mul_comm u]
  · rw [ite_eq_right (not_le.mpr hv_pos),
      fDivShifted_eq_iSup_affine hf hf1 ha (div_nonneg hu hv_pos.le), ENNReal.mul_iSup]
    refine iSup_congr fun r ↦ ?_
    rw [← ENNReal.ofReal_mul hv_pos.le, mul_max_of_nonneg _ _ hv_pos.le, mul_zero]
    congr 2; field_simp [hv_pos.ne']; ring
/-- **Measure-theoretic `fDiv` bridge under absolute continuity**: when
`p.toMeasure ≪ q.toMeasure`, `pmfFDiv f p q` coincides with `fDiv f p.toMeasure q.toMeasure`. -/
theorem pmfFDiv_eq_fDiv_of_ac {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : ℝ → ℝ) {p q : PMF X} (hac : p.toMeasure ≪ q.toMeasure) :
    pmfFDiv f p q = fDiv f p.toMeasure q.toMeasure := by
  rw [pmfFDiv_def, fDiv_of_ac f hac, lintegral_fintype]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hqx_m : q.toMeasure {x} = q x := q.toMeasure_apply_singleton x (measurableSet_singleton x)
  have hpx_m : p.toMeasure {x} = p x := p.toMeasure_apply_singleton x (measurableSet_singleton x)
  by_cases hq : q x = 0
  · have hp : p x = 0 := hpx_m ▸ hac (hqx_m.trans hq); simp [hq, hp, hqx_m]
  · rw [ite_eq_right hq, Measure.rnDeriv_eq_measure_singleton_div (hqx_m ▸ hq)
      (measure_ne_top q.toMeasure {x}), hpx_m, hqx_m, ENNReal.toReal_div, mul_comm]
/-- When `q` assigns positive mass to every state,
`pmfFDiv f p q = fDiv f p.toMeasure q.toMeasure`. -/
theorem pmfFDiv_eq_fDiv_of_forall_ne_zero {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : ℝ → ℝ) (p : PMF X) {q : PMF X} (hq : ∀ x, q x ≠ 0) :
    pmfFDiv f p q = fDiv f p.toMeasure q.toMeasure :=
  pmfFDiv_eq_fDiv_of_ac f <| TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun x ↦ by
    rw [q.toMeasure_apply_singleton x (measurableSet_singleton x)]; exact hq x
private lemma exists_zero_pos_of_not_ac {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : PMF X} (hac : ¬ p.toMeasure ≪ q.toMeasure) :
    ∃ x : X, q x = 0 ∧ p x ≠ 0 := by
  by_contra! hsupp; refine hac (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_)
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hqx0 : q x = 0 := by
    rw [← q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    exact measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
  rw [p.toMeasure_apply_singleton x (measurableSet_singleton x), hsupp x hqx0]
/-- **Unconditional measure-theoretic `fDiv` bridge under infinite recession slope**: when
`fRecessionSlope f = ⊤`, `pmfFDiv f p q = fDiv f p.toMeasure q.toMeasure` for all `p, q : PMF X`. -/
theorem pmfFDiv_eq_fDiv_of_fRecessionSlope_eq_top {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : ℝ → ℝ} (hrec : fRecessionSlope f = ⊤) (p q : PMF X) :
    pmfFDiv f p q = fDiv f p.toMeasure q.toMeasure := by
  by_cases hac : p.toMeasure ≪ q.toMeasure
  · exact pmfFDiv_eq_fDiv_of_ac f hac
  · obtain ⟨x₀, hqx₀, hpx₀⟩ := exists_zero_pos_of_not_ac hac
    rw [fDiv_of_not_ac f hac, eq_top_iff, pmfFDiv_def]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ x₀))
    rw [ite_eq_left hqx₀, ite_eq_right hpx₀, hrec, sub_eq_add_neg, ← EReal.coe_neg,
      EReal.top_add_coe, EReal.toENNReal_top, ENNReal.mul_top hpx₀]
private lemma sum_sub_subgrad_diff_eq {X : Type*} [Fintype X] (g : X → ℝ) (a : ℝ) (p q : PMF X) :
    ∑ x : X, (g x - a * ((p x).toReal - (q x).toReal)) = ∑ x : X, g x := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, p.sum_toReal_eq_one,
    q.sum_toReal_eq_one, sub_self, mul_zero, sub_zero]
/-- **Interior real-sum formula**: for convex `f` on `(0, ∞)` with `f 1 = 0` and strictly positive
`p, q : PMF X`, `pmfFDiv f p q ≠ ⊤` and `pmfFDivReal f p q = ∑ x, q(x) f(p(x)/q(x))`. -/
theorem pmfFDivReal_eq_sum_of_forall_ne_zero {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {p q : PMF X}
    (hp : ∀ x, p x ≠ 0) (hq : ∀ x, q x ≠ 0) :
    pmfFDiv f p q ≠ ⊤ ∧
      pmfFDivReal f p q = ∑ x : X, (q x).toReal * f ((p x).toReal / (q x).toReal) := by
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have hnn (x : X) : 0 ≤ (q x).toReal * f ((p x).toReal / (q x).toReal) -
      a * ((p x).toReal - (q x).toReal) := by
    have hp_pos := ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
    have hq_pos := ENNReal.toReal_pos (hq x) (q.apply_ne_top x)
    have hmul := mul_le_mul_of_nonneg_left (ha _ (div_pos hp_pos hq_pos)) hq_pos.le
    rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hq_pos.ne', mul_one] at hmul; linarith
  have hsum : pmfFDiv f p q = ENNReal.ofReal
      (∑ x : X, (q x).toReal * f ((p x).toReal / (q x).toReal)) := by
    rw [pmfFDiv_eq_sum_pair]
    have hterm (x : X) : pmfFDivPair f a (p x).toReal (q x).toReal =
        ENNReal.ofReal ((q x).toReal * f ((p x).toReal / (q x).toReal) -
          a * ((p x).toReal - (q x).toReal)) := by
      have hp_pos := ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
      have hq_pos := ENNReal.toReal_pos (hq x) (q.apply_ne_top x)
      dsimp [pmfFDivPair]; rw [ite_eq_right (not_le.mpr hq_pos),
        fDivShifted_of_pos f a (div_pos hp_pos hq_pos), ← ENNReal.ofReal_mul hq_pos.le]
      congr 1; field_simp [hq_pos.ne']
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x,
      ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x, sum_sub_subgrad_diff_eq]
  have hsum_nn : 0 ≤ ∑ x : X, (q x).toReal * f ((p x).toReal / (q x).toReal) := by
    rw [← sum_sub_subgrad_diff_eq (fun x ↦ (q x).toReal * f ((p x).toReal / (q x).toReal)) a p q]
    exact Finset.sum_nonneg fun x _ ↦ hnn x
  rw [pmfFDivReal_def, hsum]; exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hsum_nn⟩
/-- **General real-sum formula under right-continuity at `0` and finite recession slope**: when `f`
is convex on `(0, ∞)` with `f 1 = 0`, `f t → f 0` as `t ↓ 0`, and `fRecessionSlope f = (r : ℝ)`,
`pmfFDiv f p q` is finite for all `p, q : PMF X` and equals the real sum with recession weight `r`
on `{x | q x = 0}`. -/
theorem pmfFDivReal_eq_sum_of_fRecessionSlope_eq_coe {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {r : ℝ} (hrec : fRecessionSlope f = (r : EReal)) (p q : PMF X) :
    pmfFDiv f p q = ENNReal.ofReal (∑ x : X, @ite ℝ (q x = 0) (Classical.propDecidable _)
        ((p x).toReal * r) ((q x).toReal * f ((p x).toReal / (q x).toReal))) ∧
      pmfFDiv f p q ≠ ⊤ ∧
      pmfFDivReal f p q = ∑ x : X, @ite ℝ (q x = 0) (Classical.propDecidable _)
        ((p x).toReal * r) ((q x).toReal * f ((p x).toReal / (q x).toReal)) := by
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have har : a ≤ r := EReal.coe_le_coe_iff.mp (hrec ▸ fDivSubgrad_le_fRecessionSlope hf hf1)
  have hlin0 : Tendsto (fun t : ℝ ↦ a * (t - 1)) (𝓝[>] 0) (𝓝 (-a)) := by
    have hc : Continuous (fun t : ℝ ↦ a * (t - 1)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hf0_ge : -a ≤ f 0 :=
    le_of_tendsto_of_tendsto hlin0 hcont0 (eventually_nhdsWithin_of_forall fun t ht ↦ ha t ht)
  have hsh0 : fDivShifted f a 0 = ENNReal.ofReal (f 0 + a) := by
    have hreal_tend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (f t - a * (t - 1))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (f 0 + a))) := by
      have hc : Tendsto (fun t : ℝ ↦ f t - a * (t - 1)) (𝓝[>] 0) (𝓝 (f 0 - (-a))) :=
        hcont0.sub hlin0
      rw [sub_neg_eq_add] at hc; exact (ENNReal.continuous_ofReal.tendsto _).comp hc
    refine tendsto_nhds_unique (tendsto_fDivShifted_nhdsGT_zero' hf hf1 ha)
      (hreal_tend.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
        (fDivShifted_of_pos f a ht).symm))
  let raw (x : X) : ℝ := @ite ℝ (q x = 0) (Classical.propDecidable _) ((p x).toReal * r)
    ((q x).toReal * f ((p x).toReal / (q x).toReal))
  let term (x : X) : ℝ := raw x - a * ((p x).toReal - (q x).toReal)
  have hterm_nn (x : X) : 0 ≤ term x := by
    dsimp [term, raw]; by_cases hqx : q x = 0
    · rw [ite_eq_left hqx, hqx, ENNReal.toReal_zero, sub_zero]
      have := mul_le_mul_of_nonneg_left har (ENNReal.toReal_nonneg (a := p x)); linarith
    · rw [ite_eq_right hqx]; have hq_pos := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      by_cases hpx : p x = 0
      · rw [hpx, ENNReal.toReal_zero, zero_div, zero_sub]
        have := mul_le_mul_of_nonneg_left (show 0 ≤ f 0 + a by linarith) hq_pos.le; linarith
      · have hp_pos := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        have hmul := mul_le_mul_of_nonneg_left (ha _ (div_pos hp_pos hq_pos)) hq_pos.le
        rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hq_pos.ne', mul_one] at hmul; linarith
  have hpt_eq (x : X) : pmfFDivPair f a (p x).toReal (q x).toReal = ENNReal.ofReal (term x) := by
    dsimp [pmfFDivPair, term, raw]; by_cases hqx : q x = 0
    · rw [hqx, ENNReal.toReal_zero, ite_eq_left le_rfl, ite_eq_left rfl, hrec, ← EReal.coe_sub,
        EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]; congr 1; ring
    · have hq_pos := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      rw [ite_eq_right (not_le.mpr hq_pos), ite_eq_right hqx]; by_cases hpx : p x = 0
      · rw [hpx, ENNReal.toReal_zero, zero_div, hsh0, ← ENNReal.ofReal_mul hq_pos.le]; congr 1; ring
      · have hp_pos := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        rw [fDivShifted_of_pos f a (div_pos hp_pos hq_pos), ← ENNReal.ofReal_mul hq_pos.le]
        congr 1; field_simp [hq_pos.ne']
  have hsum_term : ∑ x : X, term x = ∑ x : X, raw x := sum_sub_subgrad_diff_eq raw a p q
  have hpmf_eq : pmfFDiv f p q = ENNReal.ofReal (∑ x : X, raw x) := by
    rw [pmfFDiv_eq_sum_pair, Finset.sum_congr rfl fun x _ ↦ hpt_eq x,
      ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hterm_nn x, hsum_term]
  have hsum_nn : 0 ≤ ∑ x : X, raw x := hsum_term ▸ Finset.sum_nonneg fun x _ ↦ hterm_nn x
  exact ⟨hpmf_eq, hpmf_eq ▸ ENNReal.ofReal_ne_top,
    by rw [pmfFDivReal_def, hpmf_eq, ENNReal.toReal_ofReal hsum_nn]⟩
/-- **Identity of indiscernibles**: for `f` strictly convex on `(0, ∞)` with `f 1 = 0`,
`pmfFDiv f p q = 0 ↔ p = q`. -/
theorem pmfFDiv_eq_zero_iff {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {p q : PMF X} :
    pmfFDiv f p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ pmfFDiv_self hf1 p⟩; set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf.convexOn hf1 ht
  set g : ℝ → ℝ := fun t ↦ f t - a * (t - 1)
  have hg_scvx : StrictConvexOn ℝ (Set.Ioi 0) g := by
    refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
    have hfx := hf.2 hx hy hxy hu hv huv; simp only [smul_eq_mul] at hfx ⊢
    have hlin : a * (u * x + v * y - 1) = u * (a * (x - 1)) + v * (a * (y - 1)) := by
      linear_combination a * huv
    linarith
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hg_nn : ∀ t > 0, 0 ≤ g t := fun t ht ↦ sub_nonneg.mpr (ha t ht)
  have hg_pos : ∀ {t : ℝ}, 0 < t → t ≠ 1 → 0 < g t := fun {t} ht hne ↦ by
    by_contra! hle; have hgt0 : g t = 0 := le_antisymm hle (hg_nn t ht)
    have hsc := hg_scvx.2 ht zero_lt_one hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, hgt0, hg1, mul_zero, add_zero] at hsc
    linarith [hg_nn _ (by linarith : 0 < (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * 1)]
  have hsh0_pos : 0 < fDivIntegrand f 0 := by
    rw [fDivIntegrand_def, fDivShifted_of_nonpos f a le_rfl]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hg_pos (t := 1 / 2) (by norm_num) (by norm_num)))
      (le_iSup (fun s : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (g s)) ⟨1 / 2, by norm_num, by norm_num⟩)
  have hrec_pos : 0 < (fRecessionSlope f - (a : EReal)).toENNReal := by
    obtain ⟨_, _, _, hrec_eq⟩ := tendsto_fRecessionSlope_aux hf.convexOn hf1 ha; rw [hrec_eq]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by simpa using hg_pos two_pos (by norm_num)))
      (le_iSup (fun s : Set.Ioi (1 : ℝ) ↦ ENNReal.ofReal (g s / (s - 1))) ⟨2, one_lt_two⟩)
  rw [pmfFDiv_def, Finset.sum_eq_zero_iff] at h0; ext x; have hx := h0 x (Finset.mem_univ x)
  by_cases hq : q x = 0
  · rw [ite_eq_left hq] at hx; by_cases hp : p x = 0
    · rw [hp, hq]
    · rw [ite_eq_right hp, mul_eq_zero] at hx; exact absurd (hx.resolve_left hp) hrec_pos.ne'
  · rw [ite_eq_right hq, mul_eq_zero] at hx; have hf0 := hx.resolve_left hq; by_cases hp : p x = 0
    · rw [hp, ENNReal.toReal_zero, zero_div] at hf0; exact absurd hf0 hsh0_pos.ne'
    · have ht_pos := div_pos (ENNReal.toReal_pos hp (p.apply_ne_top x))
        (ENNReal.toReal_pos hq (q.apply_ne_top x))
      rw [fDivIntegrand_def, fDivShifted_of_pos f a ht_pos, ENNReal.ofReal_eq_zero] at hf0
      have ht_eq : (p x).toReal / (q x).toReal = 1 := by
        by_contra hne; exact not_lt_of_ge hf0 (hg_pos ht_pos hne)
      exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp
        ((div_eq_one_iff_eq (ENNReal.toReal_pos hq (q.apply_ne_top x)).ne').mp ht_eq)
end RecessionAndPMFFDiv

/-! ### 2. General Properties: Affine Invariance, Linearity, Joint Convexity, and RDPF Attainment -/

section GeneralProperties
variable {X : Type*} [Fintype X]
/-- **Affine invariance**: adding $c(x - 1)$ to a convex generator $f$ with $f(1) = 0$ leaves
`pmfFDiv` unchanged for all $p, q : \mathrm{PMF}\,X$. -/
theorem pmfFDiv_add_mul_sub_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (c : ℝ) (p q : PMF X) :
    pmfFDiv (fun x ↦ f x + c * (x - 1)) p q = pmfFDiv f p q := by
  let f' : ℝ → ℝ := fun x ↦ f x + c * (x - 1)
  have hf'_cvx : ConvexOn ℝ (Set.Ioi 0) f' := by
    convert convexOn_sub_subgrad' hf (-c) using 1; ext x; dsimp [f']; ring
  have hf'1 : f' 1 = 0 := by simp [f', hf1]
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have ha' : ∀ t > 0, (a + c) * (t - 1) ≤ f' t := fun t ht ↦ by
    have := ha t ht; dsimp [f']; linarith
  rw [pmfFDiv_eq_sum_pair_of_subgrad hf'_cvx hf'1 ha', pmfFDiv_eq_sum_pair]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsh_eq : ∀ s : ℝ, f' s - (a + c) * (s - 1) = f s - a * (s - 1) := fun s ↦ by dsimp [f']; ring
  obtain ⟨_, _, _, h1⟩ := tendsto_fRecessionSlope_aux hf'_cvx hf'1 ha'
  obtain ⟨_, _, _, h2⟩ := tendsto_fRecessionSlope_aux hf hf1 ha
  have hrec_eq : (fRecessionSlope f' - ((a + c : ℝ) : EReal)).toENNReal =
      (fRecessionSlope f - (a : EReal)).toENNReal := by rw [h1, h2]; simp_rw [hsh_eq]
  have hfsh_eq : ∀ t : ℝ, fDivShifted f' (a + c) t = fDivShifted f a t := fun t ↦ by
    rw [fDivShifted_def, fDivShifted_def]; simp_rw [hsh_eq]
  rw [pmfFDivPair, pmfFDivPair, hrec_eq]; simp_rw [hfsh_eq]; rfl
/-- **Linearity in the generator**: for convex $f_1, f_2$ on $(0, \infty)$ with
$f_1(1) = f_2(1) = 0$, $D_{f_1 + f_2}(p \Vert q) = D_{f_1}(p \Vert q) + D_{f_2}(p \Vert q)$. -/
theorem pmfFDiv_add {f₁ f₂ : ℝ → ℝ} (hf₁ : ConvexOn ℝ (Set.Ioi 0) f₁) (hf₁1 : f₁ 1 = 0)
    (hf₂ : ConvexOn ℝ (Set.Ioi 0) f₂) (hf₂1 : f₂ 1 = 0) (p q : PMF X) :
    pmfFDiv (fun x ↦ f₁ x + f₂ x) p q = pmfFDiv f₁ p q + pmfFDiv f₂ p q := by
  let f : ℝ → ℝ := fun x ↦ f₁ x + f₂ x; have hf : ConvexOn ℝ (Set.Ioi 0) f := hf₁.add hf₂
  have hf1 : f 1 = 0 := by simp [f, hf₁1, hf₂1]
  set a₁ := fDivSubgrad f₁; set a₂ := fDivSubgrad f₂
  have ha₁ : ∀ t > 0, a₁ * (t - 1) ≤ f₁ t := fun t ht ↦ fDivSubgrad_spec hf₁ hf₁1 ht
  have ha₂ : ∀ t > 0, a₂ * (t - 1) ≤ f₂ t := fun t ht ↦ fDivSubgrad_spec hf₂ hf₂1 ht
  have ha : ∀ t > 0, (a₁ + a₂) * (t - 1) ≤ f t := fun t ht ↦ by
    have := ha₁ t ht; have := ha₂ t ht; dsimp [f]; linarith
  rw [pmfFDiv_eq_sum_pair_of_subgrad hf hf1 ha, pmfFDiv_eq_sum_pair, pmfFDiv_eq_sum_pair,
    ← Finset.sum_add_distrib]
  have hsh_pos (s : ℝ) (hs : 0 < s) :
      fDivShifted f (a₁ + a₂) s = fDivShifted f₁ a₁ s + fDivShifted f₂ a₂ s := by
    rw [fDivShifted_of_pos f (a₁ + a₂) hs, fDivShifted_of_pos f₁ a₁ hs,
      fDivShifted_of_pos f₂ a₂ hs,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (ha₁ s hs)) (sub_nonneg.mpr (ha₂ s hs))]
    congr 1; dsimp [f]; ring
  have hsh_zero : fDivShifted f (a₁ + a₂) 0 = fDivShifted f₁ a₁ 0 + fDivShifted f₂ a₂ 0 :=
    tendsto_nhds_unique (tendsto_fDivShifted_nhdsGT_zero' hf hf1 ha)
      (((tendsto_fDivShifted_nhdsGT_zero' hf₁ hf₁1 ha₁).add
        (tendsto_fDivShifted_nhdsGT_zero' hf₂ hf₂1 ha₂)).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hsh_pos s hs).symm))
  have hrec_add : (fRecessionSlope f - ((a₁ + a₂ : ℝ) : EReal)).toENNReal =
      (fRecessionSlope f₁ - (a₁ : EReal)).toENNReal +
        (fRecessionSlope f₂ - (a₂ : EReal)).toENNReal := by
    obtain ⟨_, _, _, hrec₁⟩ := tendsto_fRecessionSlope_aux hf₁ hf₁1 ha₁
    obtain ⟨_, _, _, hrec₂⟩ := tendsto_fRecessionSlope_aux hf₂ hf₂1 ha₂
    obtain ⟨_, _, _, hrec⟩ := tendsto_fRecessionSlope_aux hf hf1 ha; rw [hrec, hrec₁, hrec₂]
    set h₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((f₁ t - a₁ * (t - 1)) / (t - 1))
    set h₂ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((f₂ t - a₂ * (t - 1)) / (t - 1))
    have hh₁_mono : MonotoneOn h₁ (Set.Ioi 1) := fun s hs t ht hst ↦ ENNReal.ofReal_le_ofReal
      (monotoneOn_div_sub_one_of_convexOn (convexOn_sub_subgrad' hf₁ a₁) (by simp [hf₁1]) hs ht hst)
    have hh₂_mono : MonotoneOn h₂ (Set.Ioi 1) := fun s hs t ht hst ↦ ENNReal.ofReal_le_ofReal
      (monotoneOn_div_sub_one_of_convexOn (convexOn_sub_subgrad' hf₂ a₂) (by simp [hf₂1]) hs ht hst)
    have hh_eq : ∀ t : Set.Ioi (1 : ℝ),
        ENNReal.ofReal ((f t - (a₁ + a₂) * (t.1 - 1)) / (t.1 - 1)) = h₁ t.1 + h₂ t.1 := fun t ↦ by
      have ht1 : 0 < t.1 - 1 := sub_pos.mpr t.2; have ht0 : 0 < t.1 := zero_lt_one.trans t.2
      dsimp [h₁, h₂, f]
      rw [← ENNReal.ofReal_add (div_nonneg (sub_nonneg.mpr (ha₁ t.1 ht0)) ht1.le)
        (div_nonneg (sub_nonneg.mpr (ha₂ t.1 ht0)) ht1.le), ← add_div]; congr 2; ring
    simp_rw [hh_eq]
    exact tendsto_nhds_unique (tendsto_atTop_iSup_of_monotoneOn (hh₁_mono.add hh₂_mono))
      ((tendsto_atTop_iSup_of_monotoneOn hh₁_mono).add (tendsto_atTop_iSup_of_monotoneOn hh₂_mono))
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [pmfFDivPair, pmfFDivPair, pmfFDivPair]
  by_cases hq0 : (q x).toReal ≤ 0
  · rw [ite_eq_left hq0, ite_eq_left hq0, ite_eq_left hq0, hrec_add, mul_add]
  · rw [ite_eq_right hq0, ite_eq_right hq0, ite_eq_right hq0, ← mul_add]; congr 1
    rcases (div_nonneg ENNReal.toReal_nonneg (not_le.mp hq0).le).eq_or_lt with h0 | hpos
    · rw [← h0, hsh_zero]
    · exact hsh_pos _ hpos
private lemma pmf_mix_apply_toReal {X : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF X)
    (x : X) : (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- **Joint convexity of `pmfFDiv`**: for `f` convex on `(0, ∞)` with `f 1 = 0`, all
`p₁, p₂, q₁, q₂ : PMF X`, and `a + b = 1`,
`pmfFDiv f (p₁.mix hab p₂) (q₁.mix hab q₂) ≤ a * pmfFDiv f p₁ q₁ + b * pmfFDiv f p₂ q₂`. -/
theorem pmfFDiv_mix_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ q₁ q₂ : PMF X) :
    pmfFDiv f (p₁.mix hab p₂) (q₁.mix hab q₂) ≤
      (a : ℝ≥0∞) * pmfFDiv f p₁ q₁ + (b : ℝ≥0∞) * pmfFDiv f p₂ q₂ := by
  set ag := fDivSubgrad f
  have ha : ∀ s > 0, ag * (s - 1) ≤ f s := fun s hs ↦ fDivSubgrad_spec hf hf1 hs
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg; have hb0 : (0 : ℝ) ≤ b := b.coe_nonneg
  rw [pmfFDiv_eq_sum_pair, pmfFDiv_eq_sum_pair, pmfFDiv_eq_sum_pair,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [pmfFDivPair_eq_iSup_affine hf hf1 ha ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    pmfFDivPair_eq_iSup_affine hf hf1 ha ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    pmfFDivPair_eq_iSup_affine hf hf1 ha ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  refine iSup_le fun r ↦ ?_; set c := f r - ag * ((r : ℝ) - 1) - fDivRightSlope f ag r * r
  set m := fDivRightSlope f ag r
  rw [pmf_mix_apply_toReal hab p₁ p₂ x, pmf_mix_apply_toReal hab q₁ q₂ x]
  set A₁ := c * (q₁ x).toReal + m * (p₁ x).toReal; set A₂ := c * (q₂ x).toReal + m * (p₂ x).toReal
  have hlin : c * ((a : ℝ) * (q₁ x).toReal + (b : ℝ) * (q₂ x).toReal) +
      m * ((a : ℝ) * (p₁ x).toReal + (b : ℝ) * (p₂ x).toReal) = (a : ℝ) * A₁ + (b : ℝ) * A₂ := by
    dsimp [A₁, A₂]; ring
  have hmax : max 0 ((a : ℝ) * A₁ + (b : ℝ) * A₂) ≤ (a : ℝ) * max 0 A₁ + (b : ℝ) * max 0 A₂ :=
    max_le (add_nonneg (mul_nonneg ha0 (le_max_left _ _)) (mul_nonneg hb0 (le_max_left _ _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha0)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb0))
  calc ENNReal.ofReal (max 0 (c * ((a : ℝ) * (q₁ x).toReal + (b : ℝ) * (q₂ x).toReal) +
          m * ((a : ℝ) * (p₁ x).toReal + (b : ℝ) * (p₂ x).toReal)))
      ≤ ENNReal.ofReal ((a : ℝ) * max 0 A₁ + (b : ℝ) * max 0 A₂) := by
        rw [hlin]; exact ENNReal.ofReal_le_ofReal hmax
    _ = (a : ℝ≥0∞) * ENNReal.ofReal (max 0 A₁) + (b : ℝ≥0∞) * ENNReal.ofReal (max 0 A₂) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
          ENNReal.ofReal_add (mul_nonneg ha0 (le_max_left _ _)) (mul_nonneg hb0 (le_max_left _ _)),
          ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul hb0]
    _ ≤ _ := add_le_add
        (mul_le_mul_right (le_iSup (fun q : {q : ℚ // (0 : ℝ) < q} ↦ ENNReal.ofReal (max 0
          ((f q - ag * ((q : ℝ) - 1) - fDivRightSlope f ag q * q) * (q₁ x).toReal +
            fDivRightSlope f ag q * (p₁ x).toReal))) r) _)
        (mul_le_mul_right (le_iSup (fun q : {q : ℚ // (0 : ℝ) < q} ↦ ENNReal.ofReal (max 0
          ((f q - ag * ((q : ℝ) - 1) - fDivRightSlope f ag q * q) * (q₂ x).toReal +
            fDivRightSlope f ag q * (p₂ x).toReal))) r) _)

/-- **Right-argument convexity of `pmfFDiv`** under `PMF.mix`. -/
theorem pmfFDiv_mix_right_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {a b : ℝ≥0} (hab : a + b = 1) (p q₁ q₂ : PMF X) :
    pmfFDiv f p (q₁.mix hab q₂) ≤
      (a : ℝ≥0∞) * pmfFDiv f p q₁ + (b : ℝ≥0∞) * pmfFDiv f p q₂ := by
  have hp : p.mix hab p = p := by
    ext x; rw [PMF.mix_apply, ← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  simpa only [hp] using pmfFDiv_mix_le hf hf1 hab p p q₁ q₂
/-- **Closedness of the simplex sublevel set of `pmfFDiv f p_X`** for any convex generator `f` on
`(0, ∞)` with `f 1 = 0`. -/
theorem isClosed_pmfFDiv_sublevel {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p_X : PMF X) (P : ℝ) :
    IsClosed {w : X → ℝ |
      ∃ q : PMF X, (∀ y, (q y).toReal = w y) ∧ pmfFDiv f p_X q ≤ ENNReal.ofReal P} := by
  set a := fDivSubgrad f
  have ha : ∀ s > 0, a * (s - 1) ≤ f s := fun s hs ↦ fDivSubgrad_spec hf hf1 hs
  let termFn (y : X) (w : X → ℝ) : ℝ≥0∞ := ⨆ r : {r : ℚ // (0 : ℝ) < r}, ENNReal.ofReal (max 0
    ((f r - a * ((r : ℝ) - 1) - fDivRightSlope f a r * r) * max 0 (w y) +
      fDivRightSlope f a r * (p_X y).toReal))
  have hlsc_term (y : X) : LowerSemicontinuous (termFn y) :=
    lowerSemicontinuous_iSup fun r ↦
      (ENNReal.continuous_ofReal.comp (continuous_const.max
        ((continuous_const.mul (continuous_const.max (continuous_apply y))).add
          continuous_const))).lowerSemicontinuous
  have hlsc_sum : LowerSemicontinuous (fun w : X → ℝ ↦ ∑ y : X, termFn y w) := by
    classical
    have hind : ∀ s : Finset X, LowerSemicontinuous (fun w : X → ℝ ↦ ∑ y ∈ s, termFn y w) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const.lowerSemicontinuous
      | insert y₀ J hy₀ ih => simp_rw [Finset.sum_insert hy₀]; exact (hlsc_term y₀).add ih
    exact hind Finset.univ
  have hc_nn : IsClosed {w : X → ℝ | ∀ y, 0 ≤ w y} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_apply y)
  have hc_sum : IsClosed {w : X → ℝ | ∑ y : X, w y = 1} := by
    have hcont : Continuous (fun w : X → ℝ ↦ ∑ y : X, w y) := by
      classical
      have hind : ∀ s : Finset X, Continuous (fun w : X → ℝ ↦ ∑ y ∈ s, w y) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert y₀ J hy₀ ih => simp_rw [Finset.sum_insert hy₀]; exact (continuous_apply y₀).add ih
      exact hind Finset.univ
    exact isClosed_eq hcont continuous_const
  suffices heq : {w : X → ℝ |
      ∃ q : PMF X, (∀ y, (q y).toReal = w y) ∧ pmfFDiv f p_X q ≤ ENNReal.ofReal P} =
      ({w : X → ℝ | ∀ y, 0 ≤ w y} ∩ {w : X → ℝ | ∑ y : X, w y = 1}) ∩
        {w : X → ℝ | (∑ y : X, termFn y w) ≤ ENNReal.ofReal P} by
    rw [heq]; exact (hc_nn.inter hc_sum).inter (hlsc_sum.isClosed_preimage (ENNReal.ofReal P))
  ext w; refine ⟨?_, ?_⟩
  · rintro ⟨q, hqw, hle⟩
    refine ⟨⟨fun y ↦ hqw y ▸ ENNReal.toReal_nonneg,
      (by simp_rw [← hqw]; exact q.sum_toReal_eq_one : ∑ y, w y = 1)⟩, ?_⟩
    change (∑ y : X, termFn y w) ≤ ENNReal.ofReal P
    have hterm_eq : (∑ y : X, termFn y w) = pmfFDiv f p_X q := by
      rw [pmfFDiv_eq_sum_pair]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [pmfFDivPair_eq_iSup_affine hf hf1 ha ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      dsimp [termFn]; simp_rw [← hqw y, max_eq_right (ENNReal.toReal_nonneg (a := q y))]
    rwa [hterm_eq]
  · rintro ⟨⟨hnn, hsum1⟩, hle⟩
    let q : PMF X := PMF.ofFintype (fun y ↦ ENNReal.ofReal (w y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y, hsum1, ENNReal.ofReal_one])
    have hqw : ∀ y, (q y).toReal = w y := fun y ↦ ENNReal.toReal_ofReal (hnn y)
    refine ⟨q, hqw, ?_⟩; rw [pmfFDiv_eq_sum_pair]
    have hterm_eq : (∑ y : X, pmfFDivPair f a (p_X y).toReal (q y).toReal) =
        ∑ y : X, termFn y w := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [pmfFDivPair_eq_iSup_affine hf hf1 ha ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      dsimp [termFn]; simp_rw [hqw y, max_eq_right (hnn y)]
    exact hterm_eq.trans_le hle
section RDPFPMFFDiv
variable [MeasurableSpace X] [MeasurableSingletonClass X]
/-- **Joint convexity of `rdpfReal` under `pmfFDiv f`** in $(D, P)$. -/
theorem rdpfReal_pmfFDiv_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {p_X : PMF X} {d : X → X → ℝ} {D₁ D₂ P₁ P₂ : ℝ}
    (hne₁ : (rdpfFeasibleSet p_X d (pmfFDiv f) D₁ P₁).Nonempty)
    (hne₂ : (rdpfFeasibleSet p_X d (pmfFDiv f) D₂ P₂).Nonempty) {a b : ℝ≥0} (hab : a + b = 1) :
    (rdpfFeasibleSet p_X d (pmfFDiv f)
        ((a : ℝ) * D₁ + (b : ℝ) * D₂) ((a : ℝ) * P₁ + (b : ℝ) * P₂)).Nonempty ∧
      rdpfReal p_X d (pmfFDiv f) ((a : ℝ) * D₁ + (b : ℝ) * D₂) ((a : ℝ) * P₁ + (b : ℝ) * P₂) ≤
        (a : ℝ) * rdpfReal p_X d (pmfFDiv f) D₁ P₁ + (b : ℝ) * rdpfReal p_X d (pmfFDiv f) D₂ P₂ :=
  rdpfReal_convex (fun hab' ↦ pmfFDiv_mix_right_le hf hf1 hab' p_X) hne₁ hne₂ hab
/-- **Joint convexity of `rdpf` under `pmfFDiv f`** in $(D, P)$. -/
theorem rdpf_pmfFDiv_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {p_X : PMF X} {d : X → X → ℝ} {D₁ D₂ P₁ P₂ : ℝ}
    (hne₁ : (rdpfFeasibleSet p_X d (pmfFDiv f) D₁ P₁).Nonempty)
    (hne₂ : (rdpfFeasibleSet p_X d (pmfFDiv f) D₂ P₂).Nonempty) {a b : ℝ≥0} (hab : a + b = 1) :
    rdpf p_X d (pmfFDiv f) ((a : ℝ) * D₁ + (b : ℝ) * D₂) ((a : ℝ) * P₁ + (b : ℝ) * P₂) ≤
      (a : ℝ≥0∞) * rdpf p_X d (pmfFDiv f) D₁ P₁ + (b : ℝ≥0∞) * rdpf p_X d (pmfFDiv f) D₂ P₂ :=
  rdpf_convex (fun hab' ↦ pmfFDiv_mix_right_le hf hf1 hab' p_X) hne₁ hne₂ hab
/-- **Attainment of the primal RDPF minimum under any discrete $f$-divergence** `pmfFDiv f` with
`f` convex on `(0, ∞)` and `f 1 = 0`. -/
theorem exists_achiever_rdpf_pmfFDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {p_X : PMF X} {d : X → X → ℝ} {D P : ℝ}
    (hne : (rdpfFeasibleSet p_X d (pmfFDiv f) D P).Nonempty) :
    ∃ Qstar ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D P,
      channelMutualInfoENN p_X Qstar = rdpf p_X d (pmfFDiv f) D P ∧
        channelMutualInfoNat p_X Qstar = rdpfReal p_X d (pmfFDiv f) D P :=
  exists_achiever_rdpf hne (isClosed_pmfFDiv_sublevel hf hf1 p_X P)
end RDPFPMFFDiv
end GeneralProperties

/-! ### 3. Canonical Divergence Families: KL, JS, Total Variation, and $\alpha$-Divergences -/

section CanonicalFamilies
private lemma fRecessionSlope_mul_log : fRecessionSlope (fun x : ℝ ↦ x * Real.log x) = ⊤ := by
  have ht : Tendsto (fun t : ℝ ↦ (((t * Real.log t) / t : ℝ) : EReal)) atTop (𝓝 ⊤) := by
    refine (EReal.tendsto_coe_atTop.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact congrArg Real.toEReal (mul_div_cancel_left₀ (Real.log t) ht.ne').symm
  exact ht.limUnder_eq
/-- **Kullback–Leibler generator bridge**: for $f(x) = x \log x$, `pmfFDiv` coincides
unconditionally with `klDiv p.toMeasure q.toMeasure`. -/
theorem pmfFDiv_mul_log {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) :
    pmfFDiv (fun x : ℝ ↦ x * Real.log x) p q = klDiv p.toMeasure q.toMeasure := by
  rw [pmfFDiv_eq_fDiv_of_fRecessionSlope_eq_top fRecessionSlope_mul_log, fDiv_mul_log]
/-- Unnormalized **Jensen–Shannon generator**
$f_{\mathrm{JS}}(x) = x \log\frac{2x}{x+1} + \log\frac{2}{x+1}$. -/
def fJS (x : ℝ) : ℝ := x * Real.log (2 * x / (x + 1)) + Real.log (2 / (x + 1))
/-- Definitional unfolding of `fJS`. -/
theorem fJS_def (x : ℝ) : fJS x = x * Real.log (2 * x / (x + 1)) + Real.log (2 / (x + 1)) := by rfl
/-- Normalization `fJS 1 = 0`. -/
@[simp, grind =]
theorem fJS_one : fJS 1 = 0 := by rw [fJS_def]; norm_num
private lemma fJS_eq_klFun {x : ℝ} (hx : 0 ≤ x) :
    fJS x = ((x + 1) / 2) * klFun (2 * x / (x + 1)) + ((x + 1) / 2) * klFun (2 / (x + 1)) := by
  have hx1 : x + 1 ≠ 0 := by linarith
  rw [fJS_def, klFun_apply, klFun_apply]; field_simp [hx1]; ring
/-- Nonnegativity of `fJS` on `[0, ∞)`. -/
theorem fJS_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ fJS x := by
  have hx1 : 0 < x + 1 := by linarith
  rw [fJS_eq_klFun hx]
  exact add_nonneg (mul_nonneg (by positivity) (klFun_nonneg (by positivity)))
    (mul_nonneg (by positivity) (klFun_nonneg (by positivity)))
/-- **Strict convexity of `fJS`** on `(0, ∞)`. -/
theorem strictConvexOn_fJS : StrictConvexOn ℝ (Set.Ioi 0) fJS := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hx0 : 0 < x := hx; have hy0 : 0 < y := hy
  have hcomb_pos : 0 < a * x + b * y := by positivity
  rw [fJS_eq_klFun hcomb_pos.le, fJS_eq_klFun hx0.le, fJS_eq_klFun hy0.le]
  have hv₁ : 0 < a * (x + 1) := by positivity
  have hv₂ : 0 < b * (y + 1) := by positivity
  have hv_sum : a * (x + 1) + b * (y + 1) = a * x + b * y + 1 := by linear_combination hab
  have h1 := mul_klFun_div_add_le (x₁ := 2 * a * x) (x₂ := 2 * b * y)
    (by positivity) (by positivity) hv₁ hv₂
  have h2 := mul_klFun_div_add_lt_of_ne (x₁ := 2 * a) (x₂ := 2 * b)
    (by positivity) (by positivity) hv₁ hv₂ fun heq ↦ by
      rcases mul_eq_zero.mp (show 2 * a * b * (y - x) = 0 by linear_combination heq) with h0 | hyx
      · exact (mul_pos (mul_pos two_pos ha) hb).ne' h0
      · exact hxy (sub_eq_zero.mp hyx).symm
  have hx1 : x + 1 ≠ 0 := by linarith
  have hy1 : y + 1 ≠ 0 := by linarith
  rw [hv_sum, show 2 * a * x + 2 * b * y = 2 * (a * x + b * y) by ring,
    show (2 * a * x) / (a * (x + 1)) = 2 * x / (x + 1) by field_simp [ha.ne', hx1],
    show (2 * b * y) / (b * (y + 1)) = 2 * y / (y + 1) by field_simp [hb.ne', hy1]] at h1
  rw [hv_sum, show (2 * a + 2 * b : ℝ) = 2 by linear_combination 2 * hab,
    show (2 * a) / (a * (x + 1)) = 2 / (x + 1) by field_simp [ha.ne', hx1],
    show (2 * b) / (b * (y + 1)) = 2 / (y + 1) by field_simp [hb.ne', hy1]] at h2
  linarith
/-- **Convexity of `fJS`** on `(0, ∞)`. -/
theorem convexOn_fJS : ConvexOn ℝ (Set.Ioi 0) fJS := strictConvexOn_fJS.convexOn
/-- Asymptotic recession slope of `fJS` equals `Real.log 2`. -/
theorem fRecessionSlope_fJS : fRecessionSlope fJS = (Real.log 2 : EReal) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 + t⁻¹) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
    (tendsto_const_nhds.add tendsto_inv_atTop_zero).div_const 2
  have h2 : Tendsto (fun t : ℝ ↦ 2 / (1 + t⁻¹)) atTop (𝓝 (2 / (1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_inv_atTop_zero) (by norm_num)
  have h3 : Tendsto (fun t : ℝ ↦ 2 * (t + 1)⁻¹) atTop (𝓝 (2 * 0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)).const_mul 2
  have hreal : Tendsto (fun t : ℝ ↦ ((1 + t⁻¹) / 2) * klFun (2 / (1 + t⁻¹)) +
      ((1 + t⁻¹) / 2) * klFun (2 * (t + 1)⁻¹)) atTop (𝓝 (Real.log 2)) := by
    have ht := (h1.mul ((continuous_klFun.tendsto _).comp h2)).add
      (h1.mul ((continuous_klFun.tendsto _).comp h3))
    rwa [show ((1 + (0 : ℝ)) / 2) * klFun (2 / (1 + 0)) +
      ((1 + 0) / 2) * klFun (2 * 0) = Real.log 2 by norm_num [klFun_zero, klFun_apply]; ring] at ht
  refine ((EReal.tendsto_coe.mpr hreal).congr' ?_).limUnder_eq
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; congr 1; rw [fJS_eq_klFun ht.le]
  have ht1 : t + 1 ≠ 0 := by linarith
  have h1t : 1 + t⁻¹ ≠ 0 := by positivity
  rw [show 2 * t / (t + 1) = 2 / (1 + t⁻¹) by field_simp [ht.ne', ht1, h1t],
    show 2 / (t + 1) = 2 * (t + 1)⁻¹ from div_eq_mul_inv 2 (t + 1)]; field_simp [ht.ne']
private lemma tendsto_fJS_nhdsGT_zero : Tendsto fJS (𝓝[>] 0) (𝓝 (fJS 0)) := by
  let φ (x : ℝ) : ℝ :=
    ((x + 1) / 2) * klFun (2 * x / (x + 1)) + ((x + 1) / 2) * klFun (2 / (x + 1))
  have hφ0 : ContinuousAt φ 0 := by
    have hc1 : ContinuousAt (fun x : ℝ ↦ (x + 1) / 2) 0 := by fun_prop
    have hc2 : ContinuousAt (fun x : ℝ ↦ 2 * x / (x + 1)) 0 :=
      (continuousAt_const.mul continuousAt_id).div (continuousAt_id.add continuousAt_const)
        (by norm_num)
    have hc3 : ContinuousAt (fun x : ℝ ↦ 2 / (x + 1)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
    exact (hc1.mul (continuous_klFun.continuousAt.comp hc2)).add
      (hc1.mul (continuous_klFun.continuousAt.comp hc3))
  have hφ0_eq : φ 0 = fJS 0 := (fJS_eq_klFun le_rfl).symm
  refine ((hφ0_eq ▸ hφ0.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using (fJS_eq_klFun (le_of_lt hx)).symm
/-- `pmfFDiv fJS p q` is finite for all `p, q : PMF X`. -/
theorem pmfFDiv_fJS_ne_top {X : Type*} [Fintype X] (p q : PMF X) : pmfFDiv fJS p q ≠ ⊤ :=
  (pmfFDivReal_eq_sum_of_fRecessionSlope_eq_coe convexOn_fJS fJS_one tendsto_fJS_nhdsGT_zero
    fRecessionSlope_fJS p q).2.1
private lemma klDiv_pmf_eq_sum_klFun_of_ac {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p m : PMF X} (hpm : p.toMeasure ≪ m.toMeasure) :
    klDiv p.toMeasure m.toMeasure =
      ∑ x : X, ENNReal.ofReal (klFun ((p x).toReal / (m x).toReal)) * m x := by
  rw [klDiv_eq_lintegral_klFun_of_ac hpm, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmx_m : m.toMeasure {x} = m x := m.toMeasure_apply_singleton x (measurableSet_singleton x)
  have hpx_m : p.toMeasure {x} = p x := p.toMeasure_apply_singleton x (measurableSet_singleton x)
  by_cases hmx : m x = 0; · simp [hmx_m, hmx]
  · rw [Measure.rnDeriv_eq_measure_singleton_div (hmx_m ▸ hmx) (measure_ne_top _ _),
      hpx_m, hmx_m, ENNReal.toReal_div]
/-- **Jensen–Shannon divergence bridge**: for all `p, q : PMF X`, `pmfFDiv fJS p q` equals
`klDiv p.toMeasure m.toMeasure + klDiv q.toMeasure m.toMeasure` where `m` is the midpoint mixture
`p.mix _ q`. -/
theorem pmfFDiv_fJS {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) :
    let m := p.mix (show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num) q
    pmfFDiv fJS p q = klDiv p.toMeasure m.toMeasure + klDiv q.toMeasure m.toMeasure := by
  intro m; have hm_meas : m.toMeasure = (2⁻¹ : ℝ≥0) • p.toMeasure + (2⁻¹ : ℝ≥0) • q.toMeasure :=
    PMF.toMeasure_mix _ _ _
  have hpm : p.toMeasure ≪ m.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [hm_meas, add_apply, Measure.coe_nnreal_smul_apply,
      Measure.coe_nnreal_smul_apply, add_eq_zero] at hs
    exact (mul_eq_zero.mp hs.1).resolve_left (by norm_num)
  have hqm : q.toMeasure ≪ m.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [hm_meas, add_apply, Measure.coe_nnreal_smul_apply,
      Measure.coe_nnreal_smul_apply, add_eq_zero] at hs
    exact (mul_eq_zero.mp hs.2).resolve_left (by norm_num)
  rw [(pmfFDivReal_eq_sum_of_fRecessionSlope_eq_coe convexOn_fJS fJS_one tendsto_fJS_nhdsGT_zero
      fRecessionSlope_fJS p q).1,
    klDiv_pmf_eq_sum_klFun_of_ac hpm, klDiv_pmf_eq_sum_klFun_of_ac hqm, ← Finset.sum_add_distrib]
  let raw (x : X) : ℝ := @ite ℝ (q x = 0) (Classical.propDecidable _)
    ((p x).toReal * Real.log 2) ((q x).toReal * fJS ((p x).toReal / (q x).toReal))
  have hraw_nn (x : X) : 0 ≤ raw x := by
    dsimp [raw]; by_cases hqx : q x = 0
    · rw [ite_eq_left hqx]; exact mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg one_le_two)
    · rw [ite_eq_right hqx]; exact mul_nonneg ENNReal.toReal_nonneg
        (fJS_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hraw_nn x]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmx_real : (m x).toReal = ((p x).toReal + (q x).toReal) / 2 := by
    rw [pmf_mix_apply_toReal]; norm_num; ring
  have hmx_ofReal : m x = ENNReal.ofReal (m x).toReal :=
    (ENNReal.ofReal_toReal (m.apply_ne_top x)).symm
  dsimp [raw]; by_cases hqx : q x = 0
  · rw [ite_eq_left hqx]; by_cases hpx : p x = 0
    · simp [m, PMF.mix_apply, hpx, hqx]
    · have hp_pos := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have hm_pos : 0 < (m x).toReal := by rw [hmx_real, hqx, ENNReal.toReal_zero]; linarith
      rw [hqx, ENNReal.toReal_zero, zero_div, klFun_zero,
        show (p x).toReal / (m x).toReal = 2 by
          rw [hmx_real, hqx, ENNReal.toReal_zero, add_zero]; field_simp,
        hmx_ofReal, ← ENNReal.ofReal_mul (klFun_nonneg two_pos.le),
        ← ENNReal.ofReal_mul zero_le_one,
        ← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg two_pos.le) hm_pos.le)
          (mul_nonneg zero_le_one hm_pos.le)]
      congr 1; rw [klFun_apply, hmx_real, hqx, ENNReal.toReal_zero]; ring
  · rw [ite_eq_right hqx]; have hq_pos := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    have hm_pos : 0 < (m x).toReal := by
      have := ENNReal.toReal_nonneg (a := p x); linarith [hmx_real]
    set t := (p x).toReal / (q x).toReal
    have ht_nn : 0 ≤ t := div_nonneg ENNReal.toReal_nonneg hq_pos.le
    have ht1_pos : 0 < t + 1 := by linarith
    have h1 : (p x).toReal / (m x).toReal = 2 * t / (t + 1) := by
      rw [hmx_real]; dsimp [t]; field_simp [hq_pos.ne', ht1_pos.ne', hm_pos.ne']
    have h2 : (q x).toReal / (m x).toReal = 2 / (t + 1) := by
      rw [hmx_real]; dsimp [t]; field_simp [hq_pos.ne', ht1_pos.ne', hm_pos.ne']
    rw [h1, h2, hmx_ofReal, ← ENNReal.ofReal_mul (klFun_nonneg (by positivity)),
      ← ENNReal.ofReal_mul (klFun_nonneg (by positivity)),
      ← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg (by positivity)) hm_pos.le)
        (mul_nonneg (klFun_nonneg (by positivity)) hm_pos.le)]
    congr 1; rw [fJS_eq_klFun ht_nn, show (m x).toReal = (q x).toReal * ((t + 1) / 2) by
      rw [hmx_real]; dsimp [t]; field_simp [hq_pos.ne']]; ring
/-- `pmfFDiv fJS p q` equals `2 * jensenShannonDiv p.toMeasure q.toMeasure`. -/
theorem pmfFDiv_fJS_eq_two_mul_jensenShannonDiv {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    pmfFDiv fJS p q = 2 * jensenShannonDiv p.toMeasure q.toMeasure := by
  rw [pmfFDiv_fJS, jensenShannonDiv_def, PMF.toMeasure_mix]
  have h2inv : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]; norm_num
  rw [mul_add, ← mul_assoc, ← mul_assoc, h2inv, one_mul, one_mul]
/-- **Total-variation generator** $f_{\mathrm{TV}}(x) = \frac{1}{2}|x - 1|$. -/
def fTV (x : ℝ) : ℝ := |x - 1| / 2
/-- Definitional unfolding of `fTV`. -/
theorem fTV_def (x : ℝ) : fTV x = |x - 1| / 2 := by rfl
/-- Normalization `fTV 1 = 0`. -/
@[simp, grind =]
theorem fTV_one : fTV 1 = 0 := by rw [fTV_def]; norm_num
/-- Convexity of `fTV` on `Set.univ`. -/
theorem convexOn_univ_fTV : ConvexOn ℝ Set.univ fTV := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [fTV_def, smul_eq_mul]
  have htri : |a * x + b * y - 1| ≤ a * |x - 1| + b * |y - 1| := by
    rw [show a * x + b * y - 1 = a * (x - 1) + b * (y - 1) by linear_combination hab]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith
/-- Convexity of `fTV` on `(0, ∞)`. -/
theorem convexOn_fTV : ConvexOn ℝ (Set.Ioi 0) fTV :=
  convexOn_univ_fTV.subset (subset_univ _) (convex_Ioi 0)
/-- Asymptotic recession slope of `fTV` equals `1 / 2`. -/
theorem fRecessionSlope_fTV : fRecessionSlope fTV = ((1 / 2 : ℝ) : EReal) := by
  have hreal : Tendsto (fun t : ℝ ↦ (1 - t⁻¹) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub tendsto_inv_atTop_zero).div_const 2
  rw [sub_zero] at hreal
  refine ((EReal.tendsto_coe.mpr hreal).congr' ?_).limUnder_eq
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  congr 1; rw [fTV_def, abs_of_pos (sub_pos.mpr ht)]; field_simp [(zero_lt_one.trans ht).ne']
/-- **Total-variation divergence formula (`ℝ≥0∞`)**: for all `p, q : PMF X` (without any absolute
continuity assumption), `pmfFDiv fTV p q = ENNReal.ofReal ((1 / 2) * ∑ x, |p(x) - q(x)|)`. -/
theorem pmfFDiv_fTV {X : Type*} [Fintype X] (p q : PMF X) :
    pmfFDiv fTV p q = ENNReal.ofReal ((1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal|) := by
  have hcont : Continuous fTV := by rw [funext fTV_def]; fun_prop
  rw [(pmfFDivReal_eq_sum_of_fRecessionSlope_eq_coe convexOn_fTV fTV_one
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) fRecessionSlope_fTV p q).1,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hqx : q x = 0
  · rw [ite_eq_left hqx, hqx, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg,
      mul_comm]
  · rw [ite_eq_right hqx, fTV_def]; have hq_pos := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    rw [show (p x).toReal / (q x).toReal - 1 = ((p x).toReal - (q x).toReal) / (q x).toReal by
        field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos]; field_simp [hq_pos.ne']
/-- `pmfFDiv fTV p q` is always finite. -/
theorem pmfFDiv_fTV_ne_top {X : Type*} [Fintype X] (p q : PMF X) : pmfFDiv fTV p q ≠ ⊤ := by
  rw [pmfFDiv_fTV]; exact ENNReal.ofReal_ne_top
/-- **Real total-variation divergence formula**: for all `p, q : PMF X`,
`pmfFDivReal fTV p q = (1 / 2) * ∑ x, |p(x) - q(x)|`. -/
theorem pmfFDivReal_fTV {X : Type*} [Fintype X] (p q : PMF X) :
    pmfFDivReal fTV p q = (1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal| := by
  rw [pmfFDivReal_def, pmfFDiv_fTV, ENNReal.toReal_ofReal]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- **Amari–Csiszár $\alpha$-divergence generator** $f_\alpha(x)$ for $\alpha \in \mathbb{R}$. -/
def fAlphaGen (α x : ℝ) : ℝ :=
  if α = 0 then -Real.log x + x - 1
  else if α = 1 then x * Real.log x - x + 1
  else (x ^ α - α * x - (1 - α)) / (α * (α - 1))
/-- Definitional unfolding of `fAlphaGen`. -/
theorem fAlphaGen_def (α x : ℝ) :
    fAlphaGen α x = if α = 0 then -Real.log x + x - 1
      else if α = 1 then x * Real.log x - x + 1
      else (x ^ α - α * x - (1 - α)) / (α * (α - 1)) := by rfl
/-- Evaluation of `fAlphaGen` at `α = 0`. -/
@[simp, grind =]
theorem fAlphaGen_zero (x : ℝ) : fAlphaGen 0 x = -Real.log x + x - 1 := by simp [fAlphaGen_def]
/-- Evaluation of `fAlphaGen` at `α = 1`. -/
@[simp, grind =]
theorem fAlphaGen_one_left (x : ℝ) : fAlphaGen 1 x = x * Real.log x - x + 1 := by
  simp [fAlphaGen_def]
/-- Evaluation of `fAlphaGen` for `α ≠ 0` and `α ≠ 1`. -/
theorem fAlphaGen_of_ne {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1) (x : ℝ) :
    fAlphaGen α x = (x ^ α - α * x - (1 - α)) / (α * (α - 1)) := by simp [fAlphaGen_def, h0, h1]
/-- Normalization `fAlphaGen α 1 = 0` for all `α : ℝ`. -/
@[simp, grind =]
theorem fAlphaGen_apply_one (α : ℝ) : fAlphaGen α 1 = 0 := by
  rw [fAlphaGen_def]; split_ifs with h0 h1 <;> simp [Real.one_rpow]
/-- **Strict convexity of `fAlphaGen α`** on `(0, ∞)` for every `α : ℝ`. -/
theorem strictConvexOn_fAlphaGen (α : ℝ) : StrictConvexOn ℝ (Set.Ioi 0) (fAlphaGen α) := by
  by_cases h0 : α = 0
  · subst h0; refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hlog := strictConcaveOn_log_Ioi.neg.2 hx hy hxy ha hb hab
    simp only [fAlphaGen_zero, smul_eq_mul, Pi.neg_apply] at hlog ⊢
    have hlin : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by linear_combination hab
    linarith
  by_cases h1 : α = 1
  · subst h1
    exact (strictConvexOn_klFun.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)).congr fun x _ ↦ by
      rw [fAlphaGen_one_left, klFun_apply]; ring
  have h1_sub : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hcont : ContinuousOn (fAlphaGen α) (Set.Ioi 0) := by
    rw [funext (fAlphaGen_of_ne h0 h1)]
    exact (((continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).sub
      (continuousOn_const.mul continuousOn_id)).sub continuousOn_const).div_const _
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) hcont fun x hx ↦ ?_
  have hd1_eq : (deriv (fAlphaGen α)) =ᶠ[𝓝 x] fun t : ℝ ↦ (t ^ (α - 1) - 1) / (α - 1) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht; rw [funext (fAlphaGen_of_ne h0 h1)]
    have hd : HasDerivAt (fun s : ℝ ↦ (s ^ α - α * s - (1 - α)) / (α * (α - 1)))
        ((α * t ^ (α - 1) - α) / (α * (α - 1))) t :=
      (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).sub
        (by simpa using (hasDerivAt_id t).const_mul α)).sub_const (1 - α)).div_const _
    rw [hd.deriv]; field_simp [h0, h1_sub]
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1_eq.deriv_eq]
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t ^ (α - 1) - 1) / (α - 1))
      (((α - 1) * x ^ (α - 1 - 1)) / (α - 1)) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).sub_const 1).div_const (α - 1)
  rw [hd2.deriv, mul_div_cancel_left₀ _ h1_sub]; exact Real.rpow_pos_of_pos hx (α - 1 - 1)
/-- **Convexity of `fAlphaGen α`** on `(0, ∞)` for every `α : ℝ`. -/
theorem convexOn_fAlphaGen (α : ℝ) : ConvexOn ℝ (Set.Ioi 0) (fAlphaGen α) :=
  (strictConvexOn_fAlphaGen α).convexOn
/-- At `α = 1`, `pmfFDiv (fAlphaGen 1)` coincides with `klDiv p.toMeasure q.toMeasure`. -/
theorem pmfFDiv_fAlphaGen_one {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    pmfFDiv (fAlphaGen 1) p q = klDiv p.toMeasure q.toMeasure := by
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x * Real.log x) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have heq : fAlphaGen 1 = fun x : ℝ ↦ x * Real.log x + (-1) * (x - 1) := by
    ext x; rw [fAlphaGen_one_left]; ring
  rw [heq, pmfFDiv_add_mul_sub_one hcvx (by simp) (-1), pmfFDiv_mul_log]
/-- At `α = 0`, `pmfFDiv (fAlphaGen 0) p q` coincides unconditionally with reverse KL divergence
`klDiv q.toMeasure p.toMeasure`. -/
theorem pmfFDiv_fAlphaGen_zero {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    pmfFDiv (fAlphaGen 0) p q = klDiv q.toMeasure p.toMeasure := by
  have ha0 : ∀ t > 0, (0 : ℝ) * (t - 1) ≤ fAlphaGen 0 t := fun t ht ↦ by
    have hlog := Real.log_le_sub_one_of_pos ht; rw [fAlphaGen_zero]; linarith
  have hrec0 : fRecessionSlope (fAlphaGen 0) = (1 : EReal) := by
    have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hreal : Tendsto (fun t : ℝ ↦ -(Real.log t / t) + 1 - t⁻¹) atTop (𝓝 1) := by
      simpa using (hlog_div.neg.add tendsto_const_nhds).sub tendsto_inv_atTop_zero
    refine ((EReal.tendsto_coe.mpr hreal).congr' ?_).limUnder_eq
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    congr 1; rw [fAlphaGen_zero]; field_simp [ht.ne']
  have hsh0_top : fDivShifted (fAlphaGen 0) 0 0 = ⊤ := by
    rw [eq_top_iff]; refine le_of_forall_lt fun c hc ↦ ?_
    rcases eq_top_or_lt_top c with rfl | hc_lt; · exact absurd hc (lt_irrefl _)
    have h2_tend : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 0) (𝓝 (-1)) := by
      have hc : Continuous (fun s : ℝ ↦ s - (1 : ℝ)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have ht_top : Tendsto (fAlphaGen 0) (𝓝[>] 0) atTop :=
      ((Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_add h2_tend).congr
        fun s ↦ by rw [fAlphaGen_zero]; dsimp; ring
    obtain ⟨s, hs_gt, hs_mem⟩ :=
      ((ht_top.eventually_gt_atTop c.toReal).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    rw [fDivShifted_of_nonpos (fAlphaGen 0) 0 le_rfl]
    calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_lt.ne).symm
      _ < ENNReal.ofReal (fAlphaGen 0 s - 0 * (s - 1)) := by
          rw [zero_mul, sub_zero]
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hs_gt)).mpr hs_gt
      _ ≤ _ := le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦
          ENNReal.ofReal (fAlphaGen 0 u - 0 * (u - 1))) ⟨s, hs_mem⟩
  rw [pmfFDiv_eq_sum_pair_of_subgrad (convexOn_fAlphaGen 0) (fAlphaGen_apply_one 0) ha0]
  by_cases hqp : q.toMeasure ≪ p.toMeasure
  · rw [klDiv_pmf_eq_sum_klFun_of_ac hqp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpx_m : p.toMeasure {x} = p x := p.toMeasure_apply_singleton x (measurableSet_singleton x)
    have hqx_m : q.toMeasure {x} = q x := q.toMeasure_apply_singleton x (measurableSet_singleton x)
    dsimp [pmfFDivPair]; by_cases hqx : q x = 0
    · have hrec_val : (fRecessionSlope (fAlphaGen 0) - ((0 : ℝ) : EReal)).toENNReal = 1 := by
        rw [hrec0, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, ← EReal.coe_sub, sub_zero,
          EReal.real_coe_toENNReal, ENNReal.ofReal_one]
      have h0_eq : ((0 : ℝ) : EReal) = 0 := rfl
      rw [ite_eq_left (by simp [hqx]), ← h0_eq, hrec_val, mul_one,
        ENNReal.ofReal_toReal (p.apply_ne_top x), hqx, ENNReal.toReal_zero, zero_div, klFun_zero,
        ENNReal.ofReal_one, one_mul]
    · have hq_pos := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hpx : p x ≠ 0 := fun hp0 ↦ hqx (hqx_m ▸ hqp (hpx_m.trans hp0))
      have hp_pos := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      rw [ite_eq_right (not_le.mpr hq_pos),
        fDivShifted_of_pos (fAlphaGen 0) 0 (div_pos hp_pos hq_pos), zero_mul, sub_zero,
        ← ENNReal.ofReal_toReal (p.apply_ne_top x), ← ENNReal.ofReal_mul hq_pos.le,
        mul_comm (ENNReal.ofReal (klFun _)) (ENNReal.ofReal (p x).toReal),
        ← ENNReal.ofReal_mul hp_pos.le, ENNReal.toReal_ofReal hp_pos.le]; congr 1
      rw [fAlphaGen_zero, klFun_apply, Real.log_div hp_pos.ne' hq_pos.ne',
        Real.log_div hq_pos.ne' hp_pos.ne']; field_simp [hp_pos.ne', hq_pos.ne']; ring
  · obtain ⟨x₀, hpx₀, hqx₀⟩ := exists_zero_pos_of_not_ac hqp; rw [klDiv_of_not_ac hqp, eq_top_iff]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ x₀))
    dsimp [pmfFDivPair]; have hq_pos := ENNReal.toReal_pos hqx₀ (q.apply_ne_top x₀)
    rw [ite_eq_right (not_le.mpr hq_pos), hpx₀, ENNReal.toReal_zero, zero_div, hsh0_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq_pos).ne']
/-- At `α = 2`, `pmfFDiv (fAlphaGen 2) p q` equals `(1 / 2) * chiSqDiv p.toMeasure q.toMeasure`. -/
theorem pmfFDiv_fAlphaGen_two {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    pmfFDiv (fAlphaGen 2) p q = (1 / 2 : ℝ≥0∞) * chiSqDiv p.toMeasure q.toMeasure := by
  have hf2_eq : ∀ x > 0, fAlphaGen 2 x = (1 / 2 : ℝ) * (x - 1) ^ 2 := fun x _ ↦ by
    rw [fAlphaGen_of_ne two_ne_zero (by norm_num), Real.rpow_two]; ring
  have hrec2 : fRecessionSlope (fAlphaGen 2) = ⊤ := by
    have hreal : Tendsto (fun t : ℝ ↦ (t - 2 + t⁻¹) / 2) atTop atTop :=
      ((tendsto_id.atTop_add tendsto_const_nhds).atTop_add tendsto_inv_atTop_zero).atTop_div_const
        two_pos
    refine ((EReal.tendsto_coe_atTop.comp hreal).congr' ?_).limUnder_eq
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hval : (t - 2 + t⁻¹) / 2 = fAlphaGen 2 t / t := by
      rw [hf2_eq t ht]; field_simp [ht.ne']; ring
    exact congrArg Real.toEReal hval
  rw [pmfFDiv_eq_fDiv_of_fRecessionSlope_eq_top hrec2]
  by_cases hac : p.toMeasure ≪ q.toMeasure
  · have hf2_cont0 : Tendsto (fAlphaGen 2) (𝓝[>] 0) (𝓝 (fAlphaGen 2 0)) := by
      have h0 : fAlphaGen 2 0 = 1 / 2 := by
        rw [fAlphaGen_of_ne two_ne_zero (by norm_num), Real.zero_rpow two_ne_zero]; norm_num
      have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2) := by fun_prop
      have ht_lim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
        simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      rw [h0]; exact ht_lim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hf2_eq t ht).symm)
    rw [fDiv_eq_lintegral_of_nonneg (convexOn_fAlphaGen 2) (fAlphaGen_apply_one 2)
      (fun t ht ↦ by rw [hf2_eq t ht]; positivity) hf2_cont0 hac, chiSqDiv_of_ac hac,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ from one_div 2,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ from one_div 2, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num)]; congr 1
    rcases (ENNReal.toReal_nonneg (a := p.toMeasure.rnDeriv q.toMeasure x)).eq_or_lt with hx0 | hx
    · rw [← hx0, fAlphaGen_of_ne two_ne_zero (by norm_num), Real.zero_rpow two_ne_zero]; norm_num
    · exact hf2_eq _ hx
  · rw [fDiv_of_not_ac _ hac, chiSqDiv_of_not_ac hac, ENNReal.mul_top (by norm_num)]
end CanonicalFamilies

end Papers.arxiv_2408_15015
end

