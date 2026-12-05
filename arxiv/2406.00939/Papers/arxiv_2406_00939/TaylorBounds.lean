module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00939.Neighborhood

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Order.Interval.Set.UnorderedInterval

/-!
# Section III (Part 1): Generator Classes, Taylor Remainder, and $\Gamma_{\sup}, \Gamma_{\inf}$

Formalization of the analytic generator framework and cubic remainder bounds from Section III
of Yu–Wei–Zhang (`arXiv:2406.00939v1`), used in `NeighborhoodBounds.lean` for Theorems 1–2 and
Corollaries 1–2:

* **Generator classes**: `IsD1Generator` ($D_1$: unequal one-sided derivatives at $1$) and
  `IsD2Generator` ($D_2$: $C^3$ on $(0, \infty)$), together with the Bochner integral bridge
  `fDiv_toReal_eq_integral_sub_deriv` and strict positivity `fDiv_toReal_pos_of_chiSqDivReal_pos`.
* **Third-order integral remainder and tail bridge**: `taylor_integral_order_three_sub_deriv`,
  `taylor_integral_order_three_of_zero`, `setIntegral_sub_deriv_compl_eq_tailTaylorRemainder`, and
  `fDiv_toReal_eq_deltaCoeff_add_remainder`.
* **Cubic remainder extrema $\Gamma_{\sup}, \Gamma_{\inf}$**: `gammaSet`, `gammaSup`, `gammaInf`,
  unconditional sign lemmas (`gammaSup_nonneg`, `gammaInf_nonpos`), compact endpoint extension
  `cubic_remainder_bounds_of_mem_Icc`, exact third-derivative sign-case evaluations, uniform
  bound `abs_gammaSup_le_and_abs_gammaInf_le`, and asymptotic vanishing as
  $(m, M) \to (0^+, 0^+)$.

## Source correspondence

* `arXiv:2406.00939`
  `Bounds_on_f-Divergences_between_Distributions_within_Generalized_Quasi--Neighborhood.tex`
  (compiled lines 656–1190): generator classes (`lines 663–667`), Lemma 1 (`lines 759–775`),
  $\Gamma_{\sup}, \Gamma_{\inf}$ (`lines 779–784`), remainder split (`lines 808–876`), and
  third-derivative sign cases (`lines 1166–1190`).

## Formalization notes

* Lemma 1 (`lines 762, 817`) omits one factor of $u$ and the square on $(1 - \phi)$;
  `taylor_integral_order_three_of_zero` uses the corrected factor $u^3 (1 - \phi)^2$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

open scoped Pointwise

namespace Papers.arxiv_2406_00939

private lemma iteratedDeriv_two_eq (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-! ### Generator Classes $D_1, D_2$ and Integral Bridge -/

section GeneratorClasses

/-- First generator class $D_1$: functions convex on $(0, \infty)$ with `f 1 = 0` and strictly
different one-sided derivatives at `1`. -/
def IsD1Generator (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ convexLeftDeriv f 1 < convexRightDeriv f 1

/-- Definitional unfolding of `IsD1Generator`. -/
theorem isD1Generator_def (f : ℝ → ℝ) :
    IsD1Generator f ↔
      ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ convexLeftDeriv f 1 < convexRightDeriv f 1 :=
  Iff.rfl

/-- Characterization of `IsD1Generator`. -/
@[simp, grind =]
theorem isD1Generator_iff (f : ℝ → ℝ) :
    IsD1Generator f ↔
      ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ convexLeftDeriv f 1 < convexRightDeriv f 1 :=
  Iff.rfl

/-- Second generator class $D_2$: functions convex on $(0, \infty)$ with `g 1 = 0` and $C^3$
regularity on $(0, \infty)$. -/
def IsD2Generator (g : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ioi 0) g ∧ g 1 = 0 ∧ ContDiffOn ℝ 3 g (Set.Ioi 0)

/-- Definitional unfolding of `IsD2Generator`. -/
theorem isD2Generator_def (g : ℝ → ℝ) :
    IsD2Generator g ↔ ConvexOn ℝ (Set.Ioi 0) g ∧ g 1 = 0 ∧ ContDiffOn ℝ 3 g (Set.Ioi 0) :=
  Iff.rfl

/-- Characterization of `IsD2Generator`. -/
@[simp, grind =]
theorem isD2Generator_iff (g : ℝ → ℝ) :
    IsD2Generator g ↔ ConvexOn ℝ (Set.Ioi 0) g ∧ g 1 = 0 ∧ ContDiffOn ℝ 3 g (Set.Ioi 0) :=
  Iff.rfl

/-- Any $D_2$ generator is convex on `(0, ∞)`. -/
theorem IsD2Generator.convex {g : ℝ → ℝ} (hg : IsD2Generator g) :
    ConvexOn ℝ (Set.Ioi 0) g := (isD2Generator_def g).mp hg |>.1

/-- Any $D_2$ generator satisfies `g 1 = 0`. -/
theorem IsD2Generator.one {g : ℝ → ℝ} (hg : IsD2Generator g) : g 1 = 0 :=
  (isD2Generator_def g).mp hg |>.2.1

/-- Any $D_2$ generator is `ContDiffOn ℝ 3 g (Set.Ioi 0)`. -/
theorem IsD2Generator.contDiff {g : ℝ → ℝ} (hg : IsD2Generator g) :
    ContDiffOn ℝ 3 g (Set.Ioi 0) := (isD2Generator_def g).mp hg |>.2.2

/-- A $D_2$ generator is differentiable at every `t > 0`. -/
theorem IsD2Generator.differentiableAt {g : ℝ → ℝ} (hg : IsD2Generator g) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ g t :=
  (hg.contDiff.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by norm_num)

/-- Tangent-line supporting inequality `deriv g 1 * (t - 1) ≤ g t` on `(0, ∞)` for any
`IsD2Generator`. -/
theorem IsD2Generator.deriv_sub_one_le {g : ℝ → ℝ} (hg : IsD2Generator g) {t : ℝ} (ht : 0 < t) :
    deriv g 1 * (t - 1) ≤ g t := by
  have hd : HasDerivAt g (deriv g 1) 1 := (hg.differentiableAt zero_lt_one).hasDerivAt
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hsl := hg.convex.slope_le_of_hasDerivAt ht zero_lt_one hlt hd
    rw [slope_def_field, hg.one, zero_sub] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
  · simp [hg.one]
  · have hsl := hg.convex.le_slope_of_hasDerivAt zero_lt_one ht hgt hd
    rw [slope_def_field, hg.one, sub_zero] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

/-- Strict positivity `0 < g t - deriv g 1 * (t - 1)` for `t > 0, t ≠ 1` when
`0 < iteratedDeriv 2 g 1`. -/
theorem IsD2Generator.sub_deriv_pos_of_ne_one {g : ℝ → ℝ} (hg : IsD2Generator g)
    (hg2 : 0 < iteratedDeriv 2 g 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    0 < g t - deriv g 1 * (t - 1) := by
  have hcd1 : ContDiffAt ℝ 1 (deriv g) 1 :=
    (hg.contDiff.contDiffAt (isOpen_Ioi.mem_nhds zero_lt_one)).derivWithin (m := 1) (by norm_num)
  have hd2 : HasDerivAt (deriv g) (iteratedDeriv 2 g 1) 1 := by
    rw [iteratedDeriv_two_eq]; exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
  rcases ht1.lt_or_gt with hlt | hgt
  · have hmem : ∃ s ∈ Set.Ioo t 1, deriv g s < deriv g 1 := by
      have hev : ∀ᶠ h in 𝓝[<] (0 : ℝ), 0 < (deriv g (1 + h) - deriv g 1) / h := by
        filter_upwards [hd2.tendsto_slope_zero_left (Ioi_mem_nhds hg2)] with h hh
        simpa [mem_Ioi, smul_eq_mul, inv_mul_eq_div] using hh
      obtain ⟨h, hh_gt, ⟨hh_lo, hh_hi⟩⟩ := (hev.and (Ioo_mem_nhdsLT (sub_neg.mpr hlt))).exists
      refine ⟨1 + h, ⟨by linarith, by linarith⟩, ?_⟩
      have hneg := mul_lt_mul_of_neg_right hh_gt hh_hi
      rw [div_mul_cancel₀ _ hh_hi.ne, zero_mul] at hneg
      linarith
    obtain ⟨s, ⟨hts, hs1⟩, hds⟩ := hmem
    have hs0 : 0 < s := ht.trans hts
    have h1 := hg.convex.slope_le_of_hasDerivAt hs0 zero_lt_one hs1
      (hg.differentiableAt zero_lt_one).hasDerivAt
    have h2 := hg.convex.slope_le_of_hasDerivAt ht hs0 hts (hg.differentiableAt hs0).hasDerivAt
    rw [slope_def_field, hg.one, zero_sub] at h1
    rw [slope_def_field] at h2
    have hm1 := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hs1).le
    have hm2 := mul_le_mul_of_nonneg_right h2 (sub_pos.mpr hts).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hs1).ne'] at hm1
    rw [div_mul_cancel₀ _ (sub_pos.mpr hts).ne'] at hm2
    have hm3 := mul_lt_mul_of_pos_right hds (sub_pos.mpr hts)
    linarith
  · have hmem : ∃ s ∈ Set.Ioo 1 t, deriv g 1 < deriv g s := by
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < (deriv g (1 + h) - deriv g 1) / h := by
        filter_upwards [hd2.tendsto_slope_zero_right (Ioi_mem_nhds hg2)] with h hh
        simpa [mem_Ioi, smul_eq_mul, inv_mul_eq_div] using hh
      obtain ⟨h, hh_gt, ⟨hh_lo, hh_hi⟩⟩ := (hev.and (Ioo_mem_nhdsGT (sub_pos.mpr hgt))).exists
      refine ⟨1 + h, ⟨by linarith, by linarith⟩, ?_⟩
      have hpos := mul_lt_mul_of_pos_right hh_gt hh_lo
      rw [div_mul_cancel₀ _ hh_lo.ne', zero_mul] at hpos
      linarith
    obtain ⟨s, ⟨h1s, hst⟩, hds⟩ := hmem
    have hs0 : 0 < s := zero_lt_one.trans h1s
    have h1 := hg.convex.le_slope_of_hasDerivAt zero_lt_one hs0 h1s
      (hg.differentiableAt zero_lt_one).hasDerivAt
    have h2 := hg.convex.le_slope_of_hasDerivAt hs0 ht hst (hg.differentiableAt hs0).hasDerivAt
    rw [slope_def_field, hg.one, sub_zero] at h1
    rw [slope_def_field] at h2
    have hm1 := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr h1s).le
    have hm2 := mul_le_mul_of_nonneg_right h2 (sub_pos.mpr hst).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr h1s).ne'] at hm1
    rw [div_mul_cancel₀ _ (sub_pos.mpr hst).ne'] at hm2
    have hm3 := mul_lt_mul_of_pos_right hds (sub_pos.mpr hst)
    linarith

/-- Extended-nonnegative integral formula for `fDiv g P₁ P₀` via the tangent-shifted
integrand `g r - deriv g 1 * (r - 1)`. -/
theorem fDiv_eq_lintegral_ofReal_sub_deriv {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] (hPQ : P₁ ≪ P₀)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    InformationTheory.fDiv g P₁ P₀ =
      ∫⁻ x, ENNReal.ofReal
        (g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) ∂P₀ := by
  set a : ℝ := deriv g 1
  rcases h0 with htend | hpos
  · set φ : ℝ → ℝ := affineShift g (-a)
    have hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ := convexOn_affineShift hg.convex (-a)
    have hφ1 : φ 1 = 0 := by simp [φ, hg.one]
    have hφ_nn : ∀ t > 0, 0 ≤ φ t := fun t ht ↦ by
      dsimp only [φ]; rw [affineShift_def]; linarith [hg.deriv_sub_one_le ht]
    have hφ_cont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) := by
      have hlin : Continuous (fun t : ℝ ↦ (-a) * (t - 1)) := by fun_prop
      have heq : φ = fun t ↦ g t + (-a) * (t - 1) := by ext t; exact affineShift_def g (-a) t
      rw [heq]
      exact htend.add ((hlin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    rw [← fDiv_affineShift hg.convex hg.one (-a) P₁ P₀,
      InformationTheory.fDiv_eq_lintegral_of_nonneg hφ_cvx hφ1 hφ_nn hφ_cont0 hPQ]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [φ]; rw [affineShift_def]; congr 1; ring
  · have ha : ∀ t > 0, a * (t - 1) ≤ g t := fun _ ht ↦ hg.deriv_sub_one_le ht
    rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hg.convex hg.one ha hPQ]
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with x hx
    rw [InformationTheory.fDivShifted_of_pos g a hx]

/-- Integrability of `x ↦ g (r x) - deriv g 1 * (r x - 1)` when `fDiv g P₁ P₀ ≠ ⊤`. -/
theorem integrable_sub_deriv_of_fDiv_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤) (hPQ : P₁ ≪ P₀)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    Integrable
      (fun x ↦ g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) P₀ := by
  let gtilde : ℝ → ℝ := fun t ↦ if 0 < t then g t else g 0
  have hgtilde_meas : Measurable gtilde :=
    hg.contDiff.continuousOn.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hr_meas : Measurable (fun x ↦ (P₁.rnDeriv P₀ x).toReal) :=
    (P₁.measurable_rnDeriv P₀).ennreal_toReal
  have hmeas : Measurable
      (fun x ↦ g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) := by
    have heq :
        (fun x ↦ g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) =
          fun x ↦ gtilde (P₁.rnDeriv P₀ x).toReal -
            deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) := by
      ext x
      rcases (ENNReal.toReal_nonneg (a := P₁.rnDeriv P₀ x)).eq_or_lt with hzero | hpos
      · simp [gtilde, ← hzero]
      · simp [gtilde, hpos]
    rw [heq]
    exact (hgtilde_meas.comp hr_meas).sub (measurable_const.mul (hr_meas.sub measurable_const))
  have hae_nn : ∀ᵐ x ∂P₀,
      0 ≤ g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) := by
    rcases h0 with htend | hpos
    · have h0_nn : 0 ≤ g 0 - deriv g 1 * (0 - 1) := by
        have hlin : Continuous (fun t : ℝ ↦ deriv g 1 * (t - 1)) := by fun_prop
        have htend' : Tendsto (fun t : ℝ ↦ g t - deriv g 1 * (t - 1))
            (𝓝[>] 0) (𝓝 (g 0 - deriv g 1 * (0 - 1))) :=
          htend.sub ((hlin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
        exact ge_of_tendsto htend' (eventually_nhdsWithin_of_forall fun t ht ↦
          sub_nonneg.mpr (hg.deriv_sub_one_le ht))
      refine ae_of_all _ fun x ↦ ?_
      rcases (ENNReal.toReal_nonneg (a := P₁.rnDeriv P₀ x)).eq_or_lt with hzero | hx
      · simpa [← hzero] using h0_nn
      · exact sub_nonneg.mpr (hg.deriv_sub_one_le hx)
    · filter_upwards [hpos] with x hx
      exact sub_nonneg.mpr (hg.deriv_sub_one_le hx)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hlt : ∫⁻ x, ENNReal.ofReal
      (g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) ∂P₀ < ⊤ := by
    rw [← fDiv_eq_lintegral_ofReal_sub_deriv hg hPQ h0]; exact hfin.lt_top
  refine hlt.trans_eq' (lintegral_congr_ae ?_)
  filter_upwards [hae_nn] with x hx
  rw [Real.eNorm_of_nonneg hx, ENNReal.ofReal_eq_coe_nnreal hx]

/-- Bochner integral representation of `(fDiv g P₁ P₀).toReal` for any `IsD2Generator g` with
finite divergence, `P₁ ≪ P₀`, and either right-continuity at `0` or a.e. positive density ratio. -/
theorem fDiv_toReal_eq_integral_sub_deriv {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤) (hPQ : P₁ ≪ P₀)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    (InformationTheory.fDiv g P₁ P₀).toReal =
      ∫ x, g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ∂P₀ := by
  have hint := integrable_sub_deriv_of_fDiv_ne_top hg hfin hPQ h0
  have hae_nn : ∀ᵐ x ∂P₀,
      0 ≤ g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) := by
    rcases h0 with htend | hpos
    · have h0_nn : 0 ≤ g 0 - deriv g 1 * (0 - 1) := by
        have hlin : Continuous (fun t : ℝ ↦ deriv g 1 * (t - 1)) := by fun_prop
        exact ge_of_tendsto
          (htend.sub ((hlin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds))
          (eventually_nhdsWithin_of_forall fun t ht ↦ sub_nonneg.mpr (hg.deriv_sub_one_le ht))
      exact ae_of_all _ fun x ↦ by
        rcases (ENNReal.toReal_nonneg (a := P₁.rnDeriv P₀ x)).eq_or_lt with hz | hx
        · simpa [← hz] using h0_nn
        · exact sub_nonneg.mpr (hg.deriv_sub_one_le hx)
    · filter_upwards [hpos] with x hx
      exact sub_nonneg.mpr (hg.deriv_sub_one_le hx)
  rw [fDiv_eq_lintegral_ofReal_sub_deriv hg hPQ h0,
    ← ofReal_integral_eq_lintegral_ofReal hint hae_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae_nn)]

/-- Strict positivity of `(fDiv g P₁ P₀).toReal` when `0 < chiSqDivReal P₁ P₀` and
`0 < iteratedDeriv 2 g 1`. -/
theorem fDiv_toReal_pos_of_chiSqDivReal_pos {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤) (hPQ : P₁ ≪ P₀)
    (hchi_pos : 0 < chiSqDivReal P₁ P₀)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    0 < (InformationTheory.fDiv g P₁ P₀).toReal := by
  have hint := integrable_sub_deriv_of_fDiv_ne_top hg hfin hPQ h0
  rw [fDiv_toReal_eq_integral_sub_deriv hg hfin hPQ h0]
  have hneq : ¬ (P₁.rnDeriv P₀ =ᵐ[P₀] 1) := by
    intro hae
    have h1 : P₁ = P₀ := (Measure.rnDeriv_eq_one_iff_eq hPQ).mp hae
    rw [h1, chiSqDivReal_self] at hchi_pos
    exact lt_irrefl 0 hchi_pos
  have hr_ne_one : ¬ (∀ᵐ x ∂P₀, (P₁.rnDeriv P₀ x).toReal = 1) := by
    intro hae; apply hneq
    filter_upwards [hae, P₁.rnDeriv_ne_top P₀] with x hx htop
    exact (ENNReal.toReal_eq_one_iff _).mp hx
  have hpos_set : 0 < P₀ {x | 0 < (P₁.rnDeriv P₀ x).toReal ∧ (P₁.rnDeriv P₀ x).toReal ≠ 1} := by
    by_contra h0set
    have h0eq : P₀ {x | 0 < (P₁.rnDeriv P₀ x).toReal ∧ (P₁.rnDeriv P₀ x).toReal ≠ 1} = 0 :=
      le_antisymm (not_lt.mp h0set) bot_le
    have hae_cases : ∀ᵐ x ∂P₀,
        (P₁.rnDeriv P₀ x).toReal = 0 ∨ (P₁.rnDeriv P₀ x).toReal = 1 := by
      have hae_not : ∀ᵐ x ∂P₀,
          ¬ (0 < (P₁.rnDeriv P₀ x).toReal ∧ (P₁.rnDeriv P₀ x).toReal ≠ 1) :=
        ae_iff.mpr (by simpa using h0eq)
      filter_upwards [hae_not] with x hx
      rcases (ENNReal.toReal_nonneg (a := P₁.rnDeriv P₀ x)).eq_or_lt with hz | hp
      · exact Or.inl hz.symm
      · exact Or.inr (by_contra fun hne ↦ hx ⟨hp, hne⟩)
    have hint_r : ∫ x, (P₁.rnDeriv P₀ x).toReal ∂P₀ = 1 :=
      (Measure.integral_toReal_rnDeriv hPQ).trans probReal_univ
    have hint_le : ∀ᵐ x ∂P₀, (P₁.rnDeriv P₀ x).toReal ≤ 1 := by
      filter_upwards [hae_cases] with x hx
      rcases hx with hx0 | hx1 <;> linarith
    have hae1 : ∀ᵐ x ∂P₀, (P₁.rnDeriv P₀ x).toReal = 1 := by
      have hint1 : ∫ x, (1 - (P₁.rnDeriv P₀ x).toReal) ∂P₀ = 0 := by
        rw [integral_sub (integrable_const 1) Measure.integrable_toReal_rnDeriv,
          integral_const, probReal_univ, smul_eq_mul, mul_one, hint_r, sub_self]
      have hnonneg : (0 : Ω → ℝ) ≤ᵐ[P₀] fun x ↦ 1 - (P₁.rnDeriv P₀ x).toReal := by
        filter_upwards [hint_le] with x hx
        change (0 : ℝ) ≤ 1 - (P₁.rnDeriv P₀ x).toReal
        linarith
      have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg
        ((integrable_const 1).sub Measure.integrable_toReal_rnDeriv)).mp hint1
      filter_upwards [hzero] with x hx
      simp only [Pi.zero_apply] at hx; linarith
    exact hr_ne_one hae1
  let φ : Ω → ℝ :=
    fun x ↦ g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)
  have hφ_nn : ∀ᵐ x ∂P₀, 0 ≤ φ x := by
    rcases h0 with htend | hpos
    · have h0_nn : 0 ≤ g 0 - deriv g 1 * (0 - 1) := by
        have hlin : Continuous (fun t : ℝ ↦ deriv g 1 * (t - 1)) := by fun_prop
        exact ge_of_tendsto
          (htend.sub ((hlin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds))
          (eventually_nhdsWithin_of_forall fun t ht ↦ sub_nonneg.mpr (hg.deriv_sub_one_le ht))
      exact ae_of_all _ fun x ↦ by
        rcases (ENNReal.toReal_nonneg (a := P₁.rnDeriv P₀ x)).eq_or_lt with hz | hx
        · dsimp [φ]; simpa [← hz] using h0_nn
        · exact sub_nonneg.mpr (hg.deriv_sub_one_le hx)
    · filter_upwards [hpos] with x hx; exact sub_nonneg.mpr (hg.deriv_sub_one_le hx)
  by_contra hle; push Not at hle
  have heq0 : ∫ x, φ x ∂P₀ = 0 := le_antisymm hle (integral_nonneg_of_ae hφ_nn)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hφ_nn hint).mp heq0
  have hbad : P₀ {x | 0 < (P₁.rnDeriv P₀ x).toReal ∧ (P₁.rnDeriv P₀ x).toReal ≠ 1} = 0 := by
    have hzero_ae :
        P₀ {x | ¬ ¬ (0 < (P₁.rnDeriv P₀ x).toReal ∧ (P₁.rnDeriv P₀ x).toReal ≠ 1)} = 0 :=
      ae_iff.mp (hae0.mono fun x (hx : φ x = 0) ⟨hp, h1⟩ ↦
        (hg.sub_deriv_pos_of_ne_one hg2 hp h1).ne' hx)
    simpa using hzero_ae
  exact hpos_set.ne' hbad

end GeneratorClasses

/-! ### Repaired Lemma 1 and Tail Taylor Remainder Bridge -/

section TaylorRemainder

/-- Integral form of the third-order Taylor remainder for $C^3$ functions centered at `1`. -/
theorem taylor_integral_order_three_sub_deriv {g : ℝ → ℝ} {s : Set ℝ}
    (hg : ContDiffOn ℝ 3 g s) (h1 : (1 : ℝ) ∈ interior s) {u : ℝ} (hu : uIcc 1 (1 + u) ⊆ s) :
    g (1 + u) - g 1 - deriv g 1 * u =
      (1 / 2) * iteratedDeriv 2 g 1 * u ^ 2 +
        (1 / 2) * u ^ 3 * ∫ φ in (0 : ℝ)..1, iteratedDeriv 3 g (1 + φ * u) * (1 - φ) ^ 2 := by
  have ht := taylor_order_two_eq_integral hg h1 hu
  rw [add_sub_cancel_left] at ht
  rw [iteratedDeriv_two_eq]; linarith

/-- Repaired Lemma 1: for $C^3$ functions on `s` with `1 ∈ interior s`, `f 1 = 0`, and
`deriv f 1 = 0`, `f (1 + u)` equals
`(1/2) * iteratedDeriv 2 f 1 * u^2 + (1/2) * u^3 * ∫₀¹ f'''(1 + φ u) (1 - φ)^2 dφ`. -/
theorem taylor_integral_order_three_of_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ 3 f s) (h1 : (1 : ℝ) ∈ interior s) (hf1 : f 1 = 0) (hdf1 : deriv f 1 = 0)
    {u : ℝ} (hu : uIcc 1 (1 + u) ⊆ s) :
    f (1 + u) =
      (1 / 2) * iteratedDeriv 2 f 1 * u ^ 2 +
        (1 / 2) * u ^ 3 * ∫ φ in (0 : ℝ)..1, iteratedDeriv 3 f (1 + φ * u) * (1 - φ) ^ 2 := by
  have h := taylor_integral_order_three_sub_deriv hf h1 hu
  rw [hf1, hdf1, sub_zero, zero_mul, sub_zero] at h; exact h

/-- Complement-set integral bridge connecting `(g (r x) - deriv g 1 * (r x - 1))` on `Sᶜ` to
`deltaPiCompl` and `tailTaylorRemainder`. -/
theorem setIntegral_sub_deriv_compl_eq_tailTaylorRemainder {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) {ε : ℝ} (hε : ε ≠ 0) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤)
    (hchi : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) (hPQ : P₁ ≪ P₀) (S : Set Ω)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    ∫ x in Sᶜ, (g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) ∂P₀ =
      (ε ^ 2 / 2) * iteratedDeriv 2 g 1 * deltaPiCompl ε P₁ P₀ S +
        (ε ^ 2 / 2) * tailTaylorRemainder g ε P₁ P₀ S := by
  have hφ_int := (integrable_sub_deriv_of_fDiv_ne_top hg hfin hPQ h0).integrableOn (s := Sᶜ)
  have hsq_int := (integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hchi).2.integrableOn (s := Sᶜ)
  have hq_int : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * iteratedDeriv 2 g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) Sᶜ P₀ :=
    hsq_int.const_mul _
  have hrem_eq :
      (fun x ↦ g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) =
        fun x ↦ (1 / 2) * iteratedDeriv 2 g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 +
          (ε ^ 2 / 2) * ((2 / ε ^ 2) *
            (g (P₁.rnDeriv P₀ x).toReal - g 1 - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) -
              (1 / 2) * deriv (deriv g) 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2)) := by
    ext x; rw [hg.one, iteratedDeriv_two_eq]; field_simp [hε]; ring
  have htail_int : IntegrableOn
      (fun x ↦ (ε ^ 2 / 2) * ((2 / ε ^ 2) *
        (g (P₁.rnDeriv P₀ x).toReal - g 1 - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) -
          (1 / 2) * deriv (deriv g) 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2))) Sᶜ P₀ := by
    have hdiff := hφ_int.sub hq_int
    refine hdiff.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]
    rw [hg.one, iteratedDeriv_two_eq]
    field_simp [hε]; ring
  rw [hrem_eq, integral_add hq_int htail_int, integral_const_mul, integral_const_mul,
    ← tailTaylorRemainder_def, deltaPiCompl_def]
  have hsq_rel : ∫ x in Sᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ =
      ε ^ 2 * ∫ x in Sᶜ, (relPerturb ε P₁ P₀ x) ^ 2 ∂P₀ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [relPerturb_def, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hε, one_pow,
      one_mul]
  rw [hsq_rel]; ring

/-- Full decomposition of `(fDiv g P₁ P₀).toReal` into the global quadratic `deltaCoeff` term,
the `S`-localized third-order Taylor remainder, and `tailTaylorRemainder`. -/
theorem fDiv_toReal_eq_deltaCoeff_add_remainder {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) {ε : ℝ} (hε : ε ≠ 0) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤)
    (hchi : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) (hPQ : P₁ ≪ P₀)
    {S : Set Ω} (hS : MeasurableSet S)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    (InformationTheory.fDiv g P₁ P₀).toReal =
      (ε ^ 2 / 2) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ +
        (∫ x in S,
          (g (P₁.rnDeriv P₀ x).toReal - g 1 - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) -
            (1 / 2) * iteratedDeriv 2 g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) ∂P₀) +
        (ε ^ 2 / 2) * tailTaylorRemainder g ε P₁ P₀ S := by
  have hint := integrable_sub_deriv_of_fDiv_ne_top hg hfin hPQ h0
  rw [fDiv_toReal_eq_integral_sub_deriv hg hfin hPQ h0, ← integral_add_compl hS hint,
    setIntegral_sub_deriv_compl_eq_tailTaylorRemainder hg hε hfin hchi hPQ S h0]
  have hS_int : IntegrableOn
      (fun x ↦ g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) S P₀ :=
    hint.integrableOn
  have hqS_int : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * iteratedDeriv 2 g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) S P₀ :=
    (integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hchi).2.integrableOn.const_mul _
  have hS_split :
      ∫ x in S, (g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) ∂P₀ =
        (ε ^ 2 / 2) * iteratedDeriv 2 g 1 * deltaPi ε P₁ P₀ S +
          ∫ x in S,
            (g (P₁.rnDeriv P₀ x).toReal - g 1 - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) -
              (1 / 2) * iteratedDeriv 2 g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) ∂P₀ := by
    have heq :
        (fun x ↦ g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) =
          fun x ↦ (1 / 2 : ℝ) * iteratedDeriv 2 g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 +
            (g (P₁.rnDeriv P₀ x).toReal - g 1 - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) -
              (1 / 2) * iteratedDeriv 2 g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) := by
      ext x; rw [hg.one]; ring
    rw [heq, integral_add hqS_int ((hS_int.sub hqS_int).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.sub_apply]; rw [hg.one]; ring)), integral_const_mul, deltaPi_def]
    have hsq_rel : ∫ x in S, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ =
        ε ^ 2 * ∫ x in S, (relPerturb ε P₁ P₀ x) ^ 2 ∂P₀ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [relPerturb_def, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hε, one_pow,
        one_mul]
    rw [hsq_rel]; ring
  rw [hS_split, ← deltaPi_add_deltaPiCompl_eq_deltaCoeff ε hS hchi]; ring

end TaylorRemainder

/-! ### $\Gamma_{\sup}, \Gamma_{\inf}$, Pointwise Cubic Bounds, and Sign Cases -/

section GammaBounds

/-- Set of products $g'''(\theta) \cdot \eta$ over $\theta \in (1 - m\varepsilon, 1 + M\varepsilon)$
and $\eta \in (-m, M)$. -/
noncomputable def gammaSet (g : ℝ → ℝ) (ε m M : ℝ) : Set ℝ :=
  (fun p : ℝ × ℝ ↦ iteratedDeriv 3 g p.1 * p.2) ''
    (Set.Ioo (1 - m * ε) (1 + M * ε) ×ˢ Set.Ioo (-m) M)

/-- Definitional unfolding of `gammaSet`. -/
theorem gammaSet_def (g : ℝ → ℝ) (ε m M : ℝ) :
    gammaSet g ε m M = (fun p : ℝ × ℝ ↦ iteratedDeriv 3 g p.1 * p.2) ''
      (Set.Ioo (1 - m * ε) (1 + M * ε) ×ˢ Set.Ioo (-m) M) := rfl

/-- Supremum $\Gamma_{\sup} = \sup_{\theta \in (1 - m\varepsilon, 1 + M\varepsilon),
\eta \in (-m, M)} g'''(\theta) \eta$. -/
noncomputable def gammaSup (g : ℝ → ℝ) (ε m M : ℝ) : ℝ := sSup (gammaSet g ε m M)

/-- Definitional unfolding of `gammaSup`. -/
theorem gammaSup_def (g : ℝ → ℝ) (ε m M : ℝ) :
    gammaSup g ε m M = sSup (gammaSet g ε m M) := rfl

/-- Infimum $\Gamma_{\inf} = \inf_{\theta \in (1 - m\varepsilon, 1 + M\varepsilon),
\eta \in (-m, M)} g'''(\theta) \eta$. -/
noncomputable def gammaInf (g : ℝ → ℝ) (ε m M : ℝ) : ℝ := sInf (gammaSet g ε m M)

/-- Definitional unfolding of `gammaInf`. -/
theorem gammaInf_def (g : ℝ → ℝ) (ε m M : ℝ) :
    gammaInf g ε m M = sInf (gammaSet g ε m M) := rfl

/-- `0 ∈ gammaSet g ε m M` whenever `0 < ε`, `0 < m`, and `0 < M`. -/
theorem zero_mem_gammaSet (g : ℝ → ℝ) {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) :
    (0 : ℝ) ∈ gammaSet g ε m M := by
  refine ⟨(1, 0), ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, hM⟩⟩, by simp⟩

/-- Nonemptiness of `gammaSet g ε m M` whenever `0 < ε`, `0 < m`, and `0 < M`. -/
theorem gammaSet_nonempty (g : ℝ → ℝ) {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) :
    (gammaSet g ε m M).Nonempty := ⟨0, zero_mem_gammaSet g hε hm hM⟩

private lemma continuousOn_iteratedDeriv_three {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0)) :
    ContinuousOn (iteratedDeriv 3 g) (Set.Ioi 0) :=
  (hg.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioi.uniqueDiffOn).congr
    fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm

/-- `gammaSet g ε m M` is bounded above and below whenever `ContDiffOn ℝ 3 g (Set.Ioi 0)`
and `0 < 1 - m * ε`. -/
theorem gammaSet_bdd {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0)) {ε m M : ℝ}
    (hmε : 0 < 1 - m * ε) :
    BddAbove (gammaSet g ε m M) ∧ BddBelow (gammaSet g ε m M) := by
  let K : Set (ℝ × ℝ) := Set.Icc (1 - m * ε) (1 + M * ε) ×ˢ Set.Icc (-m) M
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Set.Ioi 0 ×ˢ Set.univ := fun p hp ↦
    ⟨lt_of_lt_of_le hmε hp.1.1, trivial⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 3 g p.1 * p.2) K :=
    ((continuousOn_iteratedDeriv_three hg).comp continuousOn_fst (fun p hp ↦ (hK_sub hp).1)).mul
      continuousOn_snd
  have himg := hK_cpt.image_of_continuousOn hcont
  have hsub : gammaSet g ε m M ⊆ (fun p : ℝ × ℝ ↦ iteratedDeriv 3 g p.1 * p.2) '' K :=
    Set.image_mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  exact ⟨himg.bddAbove.mono hsub, himg.bddBelow.mono hsub⟩

/-- Unconditional nonnegativity `0 ≤ gammaSup g ε m M` whenever `0 < ε`, `0 < m`, `0 < M`. -/
theorem gammaSup_nonneg (g : ℝ → ℝ) {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) :
    0 ≤ gammaSup g ε m M := by
  rw [gammaSup_def]
  by_cases hbdd : BddAbove (gammaSet g ε m M)
  · exact le_csSup hbdd (zero_mem_gammaSet g hε hm hM)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Unconditional nonpositivity `gammaInf g ε m M ≤ 0` whenever `0 < ε`, `0 < m`, `0 < M`. -/
theorem gammaInf_nonpos (g : ℝ → ℝ) {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) :
    gammaInf g ε m M ≤ 0 := by
  rw [gammaInf_def]
  by_cases hbdd : BddBelow (gammaSet g ε m M)
  · exact csInf_le hbdd (zero_mem_gammaSet g hε hm hM)
  · rw [Real.sInf_of_not_bddBelow hbdd]

/-- Pointwise cubic remainder bounds for `η ∈ Set.Ioo (-m) M`. -/
theorem cubic_remainder_bounds_of_mem_Ioo {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0))
    {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε)
    {η : ℝ} (hη : η ∈ Set.Ioo (-m) M) :
    (1 / 6 : ℝ) * ε ^ 3 * η ^ 2 * gammaInf g ε m M ≤
      g (1 + ε * η) - g 1 - deriv g 1 * (ε * η) -
        (1 / 2) * iteratedDeriv 2 g 1 * (ε * η) ^ 2 ∧
      g (1 + ε * η) - g 1 - deriv g 1 * (ε * η) -
        (1 / 2) * iteratedDeriv 2 g 1 * (ε * η) ^ 2 ≤
      (1 / 6 : ℝ) * ε ^ 3 * η ^ 2 * gammaSup g ε m M := by
  rcases eq_or_ne η 0 with rfl | hη0
  · simp
  have h1_ne : (1 : ℝ) ≠ 1 + ε * η :=
    fun h ↦ hη0 ((mul_eq_zero.mp (by linarith)).resolve_left hε.ne')
  have h1_eta : -(m * ε) < ε * η := by linarith [mul_lt_mul_of_pos_left hη.1 hε]
  have h2_eta : ε * η < M * ε := by linarith [mul_lt_mul_of_pos_left hη.2 hε]
  have hpos_rhs : 0 < 1 + ε * η := by linarith
  have huIcc : uIcc 1 (1 + ε * η) ⊆ Set.Ioi 0 :=
    ordConnected_Ioi.uIcc_subset zero_lt_one hpos_rhs
  obtain ⟨θ, hθ_mem, hrem⟩ := taylor_lagrange_order_three hg (by simp) huIcc h1_ne
  have hθ_Ioo : θ ∈ Set.Ioo (1 - m * ε) (1 + M * ε) := by
    rw [mem_uIoo] at hθ_mem
    have hmε_pos : 0 < m * ε := mul_pos hm hε
    have hMε_pos : 0 < M * ε := mul_pos hM hε
    rcases hθ_mem with ⟨h1θ, hθb⟩ | ⟨hbθ, hθ1⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hmem : iteratedDeriv 3 g θ * η ∈ gammaSet g ε m M := ⟨(θ, η), ⟨hθ_Ioo, hη⟩, rfl⟩
  obtain ⟨hbdd_above, hbdd_below⟩ := gammaSet_bdd hg hmε
  have hinf := csInf_le hbdd_below hmem
  have hsup := le_csSup hbdd_above hmem
  have hrem_eq : g (1 + ε * η) - g 1 - deriv g 1 * (ε * η) -
      (1 / 2) * iteratedDeriv 2 g 1 * (ε * η) ^ 2 =
      (1 / 6) * ε ^ 3 * η ^ 2 * (iteratedDeriv 3 g θ * η) := by
    rw [hrem, iteratedDeriv_two_eq]; ring
  rw [hrem_eq]
  have hnn : 0 ≤ (1 / 6 : ℝ) * ε ^ 3 * η ^ 2 := by positivity
  exact ⟨mul_le_mul_of_nonneg_left hinf hnn, mul_le_mul_of_nonneg_left hsup hnn⟩

/-- Pointwise cubic remainder bounds extended to the closed interval `-m ≤ η ≤ M` by continuity. -/
theorem cubic_remainder_bounds_of_mem_Icc {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0))
    {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε)
    {η : ℝ} (hη : η ∈ Set.Icc (-m) M) :
    (1 / 6 : ℝ) * ε ^ 3 * η ^ 2 * gammaInf g ε m M ≤
      g (1 + ε * η) - g 1 - deriv g 1 * (ε * η) -
        (1 / 2) * iteratedDeriv 2 g 1 * (ε * η) ^ 2 ∧
      g (1 + ε * η) - g 1 - deriv g 1 * (ε * η) -
        (1 / 2) * iteratedDeriv 2 g 1 * (ε * η) ^ 2 ≤
      (1 / 6 : ℝ) * ε ^ 3 * η ^ 2 * gammaSup g ε m M := by
  let rem : ℝ → ℝ := fun x ↦
    g (1 + ε * x) - g 1 - deriv g 1 * (ε * x) - (1 / 2) * iteratedDeriv 2 g 1 * (ε * x) ^ 2
  have hcl : Set.Icc (-m) M = closure (Set.Ioo (-m) M) :=
    (closure_Ioo (by linarith : -m ≠ M)).symm
  have hcont_rem : ContinuousOn rem (closure (Set.Ioo (-m) M)) := by
    rw [← hcl]
    have h1 : ContinuousOn (fun x : ℝ ↦ g (1 + ε * x)) (Set.Icc (-m) M) :=
      hg.continuousOn.comp (by fun_prop) fun x hx ↦ by
        change 0 < 1 + ε * x; nlinarith [hx.1]
    exact ((h1.sub continuousOn_const).sub (by fun_prop)).sub (by fun_prop)
  have hη_cl : η ∈ closure (Set.Ioo (-m) M) := hcl ▸ hη
  refine ⟨le_on_closure (fun x hx ↦ (cubic_remainder_bounds_of_mem_Ioo hg hε hm hM hmε hx).1)
      (by fun_prop) hcont_rem hη_cl,
    le_on_closure (fun x hx ↦ (cubic_remainder_bounds_of_mem_Ioo hg hε hm hM hmε hx).2)
      hcont_rem (by fun_prop) hη_cl⟩

/-- Sign case (1): if `iteratedDeriv 3 g` vanishes on `(1 - m * ε, 1 + M * ε)`, then
`gammaSup = 0` and `gammaInf = 0`. -/
theorem gammaSup_gammaInf_eq_zero_of_thirdDeriv_eq_zero {g : ℝ → ℝ} {ε m M : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (h0 : ∀ θ ∈ Set.Ioo (1 - m * ε) (1 + M * ε), iteratedDeriv 3 g θ = 0) :
    gammaSup g ε m M = 0 ∧ gammaInf g ε m M = 0 := by
  have hset : gammaSet g ε m M = {0} := by
    apply Set.Subset.antisymm
    · rintro z ⟨⟨θ, η⟩, ⟨hθ, _⟩, rfl⟩
      simp [h0 θ hθ]
    · exact Set.singleton_subset_iff.mpr (zero_mem_gammaSet g hε hm hM)
  rw [gammaSup_def, gammaInf_def, hset, csSup_singleton, csInf_singleton]; exact ⟨rfl, rfl⟩

/-- Sign case (2): if `0 ≤ iteratedDeriv 3 g θ` on `I := (1 - m * ε, 1 + M * ε)`, then
`gammaSup = M * sSup (iteratedDeriv 3 g '' I)` and
`gammaInf = -m * sSup (iteratedDeriv 3 g '' I)`. -/
theorem gammaSup_gammaInf_of_thirdDeriv_nonneg {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0))
    {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε)
    (hpos : ∀ θ ∈ Set.Ioo (1 - m * ε) (1 + M * ε), 0 ≤ iteratedDeriv 3 g θ) :
    gammaSup g ε m M =
        M * sSup (iteratedDeriv 3 g '' Set.Ioo (1 - m * ε) (1 + M * ε)) ∧
      gammaInf g ε m M =
        -m * sSup (iteratedDeriv 3 g '' Set.Ioo (1 - m * ε) (1 + M * ε)) := by
  let I : Set ℝ := Set.Ioo (1 - m * ε) (1 + M * ε)
  let T : Set ℝ := iteratedDeriv 3 g '' I
  have hI_ne : I.Nonempty := ⟨1, by nlinarith, by nlinarith⟩
  have hT_ne : T.Nonempty := hI_ne.image _
  have hT_bdd : BddAbove T := by
    have hK_cpt : IsCompact (Set.Icc (1 - m * ε) (1 + M * ε)) := isCompact_Icc
    have hcont := (continuousOn_iteratedDeriv_three hg).mono
      fun x (hx : x ∈ Set.Icc (1 - m * ε) (1 + M * ε)) ↦ lt_of_lt_of_le hmε hx.1
    exact (hK_cpt.image_of_continuousOn hcont).bddAbove.mono
      (Set.image_mono Set.Ioo_subset_Icc_self)
  set S : ℝ := sSup T
  have hS_nn : 0 ≤ S := by
    obtain ⟨θ, hθ⟩ := hI_ne
    exact (hpos θ hθ).trans (le_csSup hT_bdd ⟨θ, hθ, rfl⟩)
  obtain ⟨hbdd_above, hbdd_below⟩ := gammaSet_bdd hg hmε
  have hne := gammaSet_nonempty g hε hm hM
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [gammaSup_def]; refine csSup_le hne ?_
    rintro z ⟨⟨θ, η⟩, ⟨hθ, hη⟩, rfl⟩
    have h1 : iteratedDeriv 3 g θ ≤ S := le_csSup hT_bdd ⟨θ, hθ, rfl⟩
    have h2 := mul_le_mul_of_nonneg_left hη.2.le (hpos θ hθ)
    exact h2.trans (by nlinarith)
  · rw [gammaSup_def]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hθ_gt⟩ := exists_lt_of_lt_csSup hT_ne
      (show S - δ / (2 * M) < S by linarith [div_pos hδ (by positivity : 0 < 2 * M)])
    set η : ℝ := max (M / 2) (M - δ / (2 * (S + 1)))
    have hη_pos : 0 < η := lt_of_lt_of_le (half_pos hM) (le_max_left _ _)
    have hη_mem : η ∈ Set.Ioo (-m) M := ⟨by linarith, max_lt (by linarith)
      (by linarith [div_pos hδ (by positivity : 0 < 2 * (S + 1))])⟩
    have hle : iteratedDeriv 3 g θ * η ≤ sSup (gammaSet g ε m M) :=
      le_csSup hbdd_above ⟨(θ, η), ⟨hθ, hη_mem⟩, rfl⟩
    have h1 : M * S - δ / 2 < M * iteratedDeriv 3 g θ := by
      have := mul_lt_mul_of_pos_left hθ_gt hM; field_simp [hM.ne'] at this; linarith
    have h2 : (M - η) * iteratedDeriv 3 g θ ≤ δ / 2 := by
      have hMη : 0 ≤ M - η := sub_nonneg.mpr hη_mem.2.le
      have hgS : iteratedDeriv 3 g θ ≤ S + 1 :=
        (le_csSup hT_bdd ⟨θ, hθ, rfl⟩).trans (by linarith)
      have hsub : M - η ≤ δ / (2 * (S + 1)) := by
        linarith [le_max_right (M / 2) (M - δ / (2 * (S + 1)))]
      calc (M - η) * iteratedDeriv 3 g θ
          ≤ (M - η) * (S + 1) := mul_le_mul_of_nonneg_left hgS hMη
        _ ≤ (δ / (2 * (S + 1))) * (S + 1) := mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = δ / 2 := by field_simp [show S + 1 ≠ 0 by linarith]
    linarith
  · rw [gammaInf_def]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hθ_gt⟩ := exists_lt_of_lt_csSup hT_ne
      (show S - δ / (2 * m) < S by linarith [div_pos hδ (by positivity : 0 < 2 * m)])
    set η : ℝ := min (-m / 2) (-m + δ / (2 * (S + 1)))
    have hη_mem : η ∈ Set.Ioo (-m) M :=
      ⟨lt_min (by linarith) (by linarith [div_pos hδ (by positivity : 0 < 2 * (S + 1))]),
       by linarith [min_le_left (-m / 2) (-m + δ / (2 * (S + 1)))]⟩
    have hle : sInf (gammaSet g ε m M) ≤ iteratedDeriv 3 g θ * η :=
      csInf_le hbdd_below ⟨(θ, η), ⟨hθ, hη_mem⟩, rfl⟩
    have h1 : -m * iteratedDeriv 3 g θ < -m * S + δ / 2 := by
      have := mul_lt_mul_of_pos_left hθ_gt hm; field_simp [hm.ne'] at this; linarith
    have h2 : (η + m) * iteratedDeriv 3 g θ ≤ δ / 2 := by
      have hηm : 0 ≤ η + m := by linarith [hη_mem.1]
      have hgS : iteratedDeriv 3 g θ ≤ S + 1 :=
        (le_csSup hT_bdd ⟨θ, hθ, rfl⟩).trans (by linarith)
      have hsub : η + m ≤ δ / (2 * (S + 1)) := by
        linarith [min_le_right (-m / 2) (-m + δ / (2 * (S + 1)))]
      calc (η + m) * iteratedDeriv 3 g θ
          ≤ (η + m) * (S + 1) := mul_le_mul_of_nonneg_left hgS hηm
        _ ≤ (δ / (2 * (S + 1))) * (S + 1) := mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = δ / 2 := by field_simp [show S + 1 ≠ 0 by linarith]
    linarith
  · rw [gammaInf_def]; refine le_csInf hne ?_
    rintro z ⟨⟨θ, η⟩, ⟨hθ, hη⟩, rfl⟩
    have h1 : iteratedDeriv 3 g θ ≤ S := le_csSup hT_bdd ⟨θ, hθ, rfl⟩
    have h2 := mul_le_mul_of_nonneg_left hη.1.le (hpos θ hθ)
    nlinarith

/-- Sign case (3): if `iteratedDeriv 3 g θ ≤ 0` on `I := (1 - m * ε, 1 + M * ε)`, then
`gammaSup = -m * sInf (iteratedDeriv 3 g '' I)` and
`gammaInf = M * sInf (iteratedDeriv 3 g '' I)`. -/
theorem gammaSup_gammaInf_of_thirdDeriv_nonpos {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0))
    {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε)
    (hneg : ∀ θ ∈ Set.Ioo (1 - m * ε) (1 + M * ε), iteratedDeriv 3 g θ ≤ 0) :
    gammaSup g ε m M =
        -m * sInf (iteratedDeriv 3 g '' Set.Ioo (1 - m * ε) (1 + M * ε)) ∧
      gammaInf g ε m M =
        M * sInf (iteratedDeriv 3 g '' Set.Ioo (1 - m * ε) (1 + M * ε)) := by
  have hneg_g :
      gammaSup (-g) ε m M =
          M * sSup (iteratedDeriv 3 (-g) '' Set.Ioo (1 - m * ε) (1 + M * ε)) ∧
        gammaInf (-g) ε m M =
          -m * sSup (iteratedDeriv 3 (-g) '' Set.Ioo (1 - m * ε) (1 + M * ε)) :=
    gammaSup_gammaInf_of_thirdDeriv_nonneg (g := -g) hg.neg hε hm hM hmε fun θ hθ ↦ by
      rw [iteratedDeriv_neg]; linarith [hneg θ hθ]
  have hset_g : gammaSet (-g) ε m M = -(gammaSet g ε m M) := by
    ext z; simp only [gammaSet_def, Set.mem_neg, Set.mem_image, Prod.exists, iteratedDeriv_neg]
    constructor
    · rintro ⟨a, b, hab, rfl⟩; exact ⟨a, b, hab, by ring⟩
    · rintro ⟨a, b, hab, hz⟩; exact ⟨a, b, hab, by linarith⟩
  have hT_eq : (iteratedDeriv 3 (-g) '' Set.Ioo (1 - m * ε) (1 + M * ε)) =
      -(iteratedDeriv 3 g '' Set.Ioo (1 - m * ε) (1 + M * ε)) := by
    ext z; simp only [Set.mem_neg, Set.mem_image, iteratedDeriv_neg]
    constructor
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, by ring⟩
    · rintro ⟨θ, hθ, hz⟩; exact ⟨θ, hθ, by linarith⟩
  rw [gammaSup_def, gammaInf_def, hset_g, Real.sSup_neg, Real.sInf_neg, hT_eq, Real.sSup_neg]
    at hneg_g
  rw [← gammaInf_def] at hneg_g
  rw [← gammaSup_def] at hneg_g
  exact ⟨by linarith [hneg_g.2], by linarith [hneg_g.1]⟩

/-- Uniform bound on `|gammaSup|` and `|gammaInf|` from a local bound on `|iteratedDeriv 3 g|`. -/
theorem abs_gammaSup_le_and_abs_gammaInf_le {g : ℝ → ℝ} {ε m M K : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hK : ∀ θ ∈ Set.Ioo (1 - m * ε) (1 + M * ε), |iteratedDeriv 3 g θ| ≤ K) :
    |gammaSup g ε m M| ≤ max m M * K ∧ |gammaInf g ε m M| ≤ max m M * K := by
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (hK 1 ⟨by nlinarith, by nlinarith⟩)
  have hmem : ∀ z ∈ gammaSet g ε m M, |z| ≤ max m M * K := by
    rintro z ⟨⟨θ, η⟩, ⟨hθ, hη⟩, rfl⟩
    have hη_abs : |η| ≤ max m M := abs_le.mpr ⟨by linarith [le_max_left m M, hη.1],
      hη.2.le.trans (le_max_right m M)⟩
    rw [abs_mul, mul_comm]
    exact mul_le_mul hη_abs (hK θ hθ) (abs_nonneg _) (by positivity)
  have hne := gammaSet_nonempty g hε hm hM
  have hbddA : BddAbove (gammaSet g ε m M) := ⟨max m M * K, fun z hz ↦ (abs_le.mp (hmem z hz)).2⟩
  have hbddB : BddBelow (gammaSet g ε m M) :=
    ⟨-(max m M * K), fun z hz ↦ (abs_le.mp (hmem z hz)).1⟩
  refine ⟨abs_le.mpr
      ⟨by linarith [gammaSup_nonneg g hε hm hM, show 0 ≤ max m M * K by positivity],
       csSup_le hne fun z hz ↦ (abs_le.mp (hmem z hz)).2⟩,
    abs_le.mpr ⟨le_csInf hne fun z hz ↦ (abs_le.mp (hmem z hz)).1,
      by linarith [gammaInf_nonpos g hε hm hM, show 0 ≤ max m M * K by positivity]⟩⟩

/-- Asymptotic vanishing $\Gamma_{\sup} \downarrow 0$ and $\Gamma_{\inf} \uparrow 0$ as
$(m, M) \to (0^+, 0^+)$. -/
theorem tendsto_gammaSup_and_gammaInf_nhdsGT_zero {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun p : ℝ × ℝ ↦ gammaSup g ε p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun p : ℝ × ℝ ↦ gammaInf g ε p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousAt (iteratedDeriv 3 g) 1 :=
    (continuousOn_iteratedDeriv_three hg).continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  let K : ℝ := |iteratedDeriv 3 g 1| + 1
  have hbound : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      |gammaSup g ε p.1 p.2| ≤ max p.1 p.2 * K ∧
        |gammaInf g ε p.1 p.2| ≤ max p.1 p.2 * K := by
    have hm_ev : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < m ∧ m * ε < δ := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (div_pos hδ_pos hε)] with m hm1 hm2
      exact ⟨hm1, (lt_div_iff₀ hε).mp hm2.2⟩
    have hM_ev : ∀ᶠ M in 𝓝[>] (0 : ℝ), 0 < M ∧ M * ε < δ := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (div_pos hδ_pos hε)] with M hM1 hM2
      exact ⟨hM1, (lt_div_iff₀ hε).mp hM2.2⟩
    filter_upwards [hm_ev.prod_mk hM_ev] with ⟨m, M⟩ ⟨⟨hm, hmδ⟩, ⟨hM, hMδ⟩⟩
    refine abs_gammaSup_le_and_abs_gammaInf_le hε hm hM fun θ hθ ↦ ?_
    have hdist : dist θ 1 < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hlt := hδ hdist
    rw [Real.dist_eq] at hlt
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp hlt).1, neg_abs_le (iteratedDeriv 3 g 1)],
      by linarith [(abs_lt.mp hlt).2, le_abs_self (iteratedDeriv 3 g 1)]⟩
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ max p.1 p.2 * K)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ max p.1 p.2 * K) := by fun_prop
    have h0 : max (0 : ℝ) 0 * K = 0 := by simp
    have hle : 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    have hlim_at : Tendsto (fun p : ℝ × ℝ ↦ max p.1 p.2 * K) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
      simpa [h0] using (hc.continuousAt (x := (0, 0))).tendsto
    exact hlim_at.mono_left hle
  refine ⟨squeeze_zero_norm'
      (hbound.mono fun _ hp ↦ by simpa [Real.norm_eq_abs] using hp.1) hlim,
    squeeze_zero_norm'
      (hbound.mono fun _ hp ↦ by simpa [Real.norm_eq_abs] using hp.2) hlim⟩

end GammaBounds

end Papers.arxiv_2406_00939
