module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Alan P Jose,
   "Uniformization of intrinsic Gromov hyperbolic spaces", arXiv:2411.00906,
   https://arxiv.org/abs/2411.00906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2411_00906.BoundaryMetametric
public import Papers.arxiv_2411_00906.ConformalDeformation
public import Papers.arxiv_2411_00906.GehringHayman

import Papers.arxiv_2411_00906.ShortArcsAndRoads

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniformization of Intrinsic Gromov Hyperbolic Spaces and Natural Boundary Quasi-Isometry

Main uniformization and boundary-identification theorems of Allu and Jose, *Uniformization of
intrinsic Gromov hyperbolic spaces* (`arXiv:2411.00906v1`), formalized under standard Lean axioms:
- Uniformization of complete intrinsic $\delta$-hyperbolic spaces with nonempty Gromov boundary via
  conformal deformations $X_\epsilon = (X, d_\epsilon)$ for $0 < \epsilon \le \epsilon_0(\delta)$,
  and deduction of the Bonk–Heinonen–Koskela theorem for unbounded proper geodesic spaces.
- Two-sided Gromov-product comparison for $d_\epsilon(x, y)$ on intrinsic $\delta$-hyperbolic
  spaces, and explicit bijective bi-Lipschitz quasi-isometry
  $(\delta_\infty X, \theta_{\epsilon, o}) \simeq (\delta_\epsilon X, d_\epsilon)$, instantiated on
  $\mathbb{R}$ and on `ThreeRayTree`.

## Main declarations

- `uniformizationEps0`, `uniformizationConst`, `uniformization_of_intrinsic_hyperbolic_with`,
  `uniformization_of_intrinsic_hyperbolic`, `bhk_uniformization`.
- `deformedDistComparisonConst`, `conformalDist_gromovProduct_comparison`,
  `exists_conformalDist_gromovProduct_comparison`.
- `gromovToDeformedBoundary`, `tendsto_gromovToDeformedBoundary`,
  `gromovToDeformedBoundary_injective`, `gromovToDeformedBoundary_surjective`,
  `gromovToDeformedBoundaryEquiv`, `boundaryUniformizationEquiv`, `boundaryQuasiIsometryConst`,
  `boundary_uniformization_quasiIsometry_with`, `boundary_uniformization_quasiIsometry`,
  `boundaryUniformizationHomeomorph`.
- `real_uniformization_witness`, `ThreeRayTree`, `threeRayTree_uniformization_witness`.

## Source correspondence

Citing `main.tex` (`arXiv:2411.00906v1`):
- §1, Theorem 1.1 (lines 138–140 & §2.5, line 231): `bhk_uniformization`.
- §1, Theorem 1.2 (lines 151–153) & §3 (lines 400–457):
  `uniformizationEps0`, `uniformizationConst`, `uniformization_of_intrinsic_hyperbolic_with`,
  `uniformization_of_intrinsic_hyperbolic`.
- §3, Lemma 3.2 & eq. (3.2) (lines 459–557): `deformedDistComparisonConst`,
  `conformalDist_gromovProduct_comparison`, `exists_conformalDist_gromovProduct_comparison`.
- §1, Theorem 1.3 (lines 155–157) & §3 (lines 558–576): `gromovToDeformedBoundary`,
  `gromovToDeformedBoundaryEquiv`, `boundaryUniformizationEquiv`, `boundaryQuasiIsometryConst`,
  `boundary_uniformization_quasiIsometry_with`, `boundary_uniformization_quasiIsometry`,
  `boundaryUniformizationHomeomorph`.

## Formalization Notes

1. In `arXiv:2411.00906v1` §1, Theorems 1.2 and 1.3 omit completeness of $X$ (compare line 150).
   As shown in `ConformalDeformation.lean`, `Counterexamples.lean`, and
   `README.md#formalization-notes`, completeness is needed for
   $d_\epsilon(x, \partial_\epsilon X) \ge \rho_\epsilon(x) / (e\epsilon)$ in Theorem 1.2
   (counterexample `PuncturedComb`), and for surjectivity of
   $\delta_\infty X \to \delta_\epsilon X$ in Theorem 1.3 (counterexample $(0, \infty)$;
   Lemma 3.2 holds without completeness).
2. Theorem 1.2 also requires $\delta_\infty X \ne \emptyset$ (`Nonempty (Metric.GromovBoundary p)`)
   for incompleteness of $X_\epsilon$ (counterexample `FiniteRayStar` in `Counterexamples.lean`
   and `README.md#formalization-notes`; Theorem 1.1 uses `¬ BoundedSpace X`, which implies
   boundary nonemptiness for proper geodesic hyperbolic spaces).
   Lines 451–454 also transcribe $8\delta\epsilon + 8h\epsilon$ as $\delta\epsilon + 9h\epsilon$;
   `uniformizationConst` retains $8\delta\epsilon$.
3. Theorem 1.3 (`main.tex` lines 155–157) invokes Theorem 2.8 and Lemma 3.2, both of which assume
   $X$ is intrinsic, and conformal deformations (§2.3, line 193) require rectifiable connectivity;
   our formalization makes `[TauCeti.IsLengthSpace X]` explicit in Theorem 1.3 and phrases
   $\epsilon < \min\{1, 1/(5\delta)\}$ multiplication-safely as $\epsilon < 1$ and
   $\epsilon \delta < 1/5$ to include $\delta = 0$.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_00906

/-! ### 1. Uniformization Constants and Integral Helpers -/

section UniformizationConstants

/-- Admissible conformal exponent threshold $\varepsilon_0(\delta) :=
\varepsilon_0^{\mathrm{GH}}(\delta, 1 / 14)$ for uniformization of $\delta$-hyperbolic spaces. -/
@[expose] noncomputable def uniformizationEps0 (δ : ℝ) : ℝ := gehringHaymanEps0 δ (1 / 14)
/-- Definitional equation for `uniformizationEps0`. -/
theorem uniformizationEps0_def (δ : ℝ) : uniformizationEps0 δ = gehringHaymanEps0 δ (1 / 14) := rfl
/-- Strict positivity $0 < \mathrm{uniformizationEps0}\,\delta$ for all $\delta \in \mathbb{R}$. -/
theorem uniformizationEps0_pos (δ : ℝ) : 0 < uniformizationEps0 δ :=
  uniformizationEps0_def δ ▸ gehringHaymanEps0_pos δ (1 / 14)
/-- Upper bound $\mathrm{uniformizationEps0}\,\delta < 1$ for all $\delta \in \mathbb{R}$. -/
theorem uniformizationEps0_lt_one (δ : ℝ) : uniformizationEps0 δ < 1 :=
  uniformizationEps0_def δ ▸ gehringHaymanEps0_lt_one δ (1 / 14)
/-- Metametric admissibility $\mathrm{uniformizationEps0}(\delta)\,\delta < 1 / 5$ ($\delta \ge 0$).
-/
theorem uniformizationEps0_mul_lt_one_fifth {δ : ℝ} (hδ : 0 ≤ δ) :
    uniformizationEps0 δ * δ < 1 / 5 :=
  uniformizationEps0_def δ ▸ gehringHaymanEps0_mul_lt_one_fifth hδ (1 / 14)
/-- Inverse-multiple bound $\mathrm{uniformizationEps0}\,\delta < 1 / (5\delta)$ for $\delta > 0$.
-/
theorem uniformizationEps0_lt_inv_five_mul {δ : ℝ} (hδ : 0 < δ) :
    uniformizationEps0 δ < 1 / (5 * δ) :=
  uniformizationEps0_def δ ▸ gehringHaymanEps0_lt_inv_five_mul hδ (1 / 14)

/-- Explicit uniformity constant $A(\delta)$ for conformal deformations of intrinsic
$\delta$-hyperbolic spaces at short-arc parameter $h = 1 / 14$. -/
@[expose] noncomputable def uniformizationConst (δ : ℝ) : ℝ :=
  max (gehringHaymanConst δ (1 / 14))
    (Real.exp (8 * max δ 0 * uniformizationEps0 δ + 9 * (1 / 14) * uniformizationEps0 δ + 1))
/-- Definitional equation for `uniformizationConst`. -/
theorem uniformizationConst_def (δ : ℝ) :
    uniformizationConst δ = max (gehringHaymanConst δ (1 / 14))
      (Real.exp (8 * max δ 0 * uniformizationEps0 δ + 9 * (1 / 14) * uniformizationEps0 δ + 1)) :=
  rfl
/-- Lower bound $1 \le \mathrm{uniformizationConst}\,\delta$ for all $\delta \in \mathbb{R}$. -/
theorem one_le_uniformizationConst (δ : ℝ) : 1 ≤ uniformizationConst δ :=
  uniformizationConst_def δ ▸ (one_le_gehringHaymanConst δ (1 / 14)).trans (le_max_left _ _)
/-- Strict positivity $0 < \mathrm{uniformizationConst}\,\delta$ for all $\delta \in \mathbb{R}$. -/
theorem uniformizationConst_pos (δ : ℝ) : 0 < uniformizationConst δ :=
  zero_lt_one.trans_le (one_le_uniformizationConst δ)

private lemma lintegral_exp_neg_mul_sub_left_le {c u v : ℝ} (hc : 0 < c) (huv : u ≤ v) :
    ∫⁻ s in Icc u v, ENNReal.ofReal (Real.exp (-c * (s - u))) ≤ ENNReal.ofReal (1 / c) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-c * (s - u))
  let F : ℝ → ℝ := fun s ↦ -(1 / c) * Real.exp (-c * (s - u))
  have hf_cont : Continuous f := by fun_prop
  have hF_cont : Continuous F := by fun_prop
  have hderiv : ∀ s ∈ Ioo u v, HasDerivAt F (f s) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun x ↦ -c * (x - u)) (-c) s := by
      simpa only [id_eq, mul_one] using
        HasDerivAt.const_mul (-c) (HasDerivAt.sub_const u (hasDerivAt_id s))
    exact (HasDerivAt.const_mul (-(1 / c)) (HasDerivAt.exp hd1)).congr_deriv
      (by dsimp only [f]; field_simp [hc.ne'])
  have hIcc : ∫ s in Icc u v, f s = F v - F u := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hF_cont.continuousOn hderiv
      (hf_cont.intervalIntegrable u v)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Icc
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _), hIcc]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [F]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  linarith [mul_nonneg (one_div_nonneg.mpr hc.le) (Real.exp_nonneg (-c * (v - u)))]

private lemma lintegral_exp_neg_mul_sub_right_le {c u v : ℝ} (hc : 0 < c) (huv : u ≤ v) :
    ∫⁻ s in Icc u v, ENNReal.ofReal (Real.exp (-c * (v - s))) ≤ ENNReal.ofReal (1 / c) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-c * (v - s))
  let F : ℝ → ℝ := fun s ↦ (1 / c) * Real.exp (-c * (v - s))
  have hf_cont : Continuous f := by fun_prop
  have hF_cont : Continuous F := by fun_prop
  have hderiv : ∀ s ∈ Ioo u v, HasDerivAt F (f s) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun x ↦ -c * (v - x)) c s := by
      simpa only [id_eq, mul_neg, mul_one, neg_neg] using
        HasDerivAt.const_mul (-c) (HasDerivAt.const_sub v (hasDerivAt_id s))
    exact (HasDerivAt.const_mul (1 / c) (HasDerivAt.exp hd1)).congr_deriv
      (by dsimp only [f]; field_simp [hc.ne'])
  have hIcc : ∫ s in Icc u v, f s = F v - F u := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hF_cont.continuousOn hderiv
      (hf_cont.intervalIntegrable u v)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Icc
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _), hIcc]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [F]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  linarith [mul_nonneg (one_div_nonneg.mpr hc.le) (Real.exp_nonneg (-c * (v - u)))]

private lemma lintegral_exp_neg_mul_abs_sub_le {c L s₀ : ℝ} (hc : 0 < c) (hs₀ : s₀ ∈ Icc 0 L) :
    ∫⁻ s in Icc 0 L, ENNReal.ofReal (Real.exp (-c * |s - s₀|)) ≤ ENNReal.ofReal (2 / c) := by
  have hsub : Icc 0 L ⊆ Icc 0 s₀ ∪ Icc s₀ L := fun s hs ↦
    (le_total s s₀).imp (fun h1 ↦ ⟨hs.1, h1⟩) (fun h2 ↦ ⟨h2, hs.2⟩)
  have hleft : ∫⁻ s in Icc 0 s₀, ENNReal.ofReal (Real.exp (-c * |s - s₀|)) ≤
      ENNReal.ofReal (1 / c) := by
    rw [setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]]
    exact lintegral_exp_neg_mul_sub_right_le hc hs₀.1
  have hright : ∫⁻ s in Icc s₀ L, ENNReal.ofReal (Real.exp (-c * |s - s₀|)) ≤
      ENNReal.ofReal (1 / c) := by
    rw [setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]]
    exact lintegral_exp_neg_mul_sub_left_le hc hs₀.2
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  exact (add_le_add hleft hright).trans_eq <| by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma isLogHarnackDensity_conformalDensity {X : Type*} [PseudoMetricSpace X] (p : X)
    {ε : ℝ} (hε : 0 ≤ ε) : IsLogHarnackDensity ε (conformalDensity p ε) :=
  (funext fun x ↦ conformalDensity_def p ε x) ▸ isLogHarnackDensity_exp_neg_mul_dist p hε

private lemma toReal_curveLIntegral_le_gehringHaymanConst_mul_conformalDist {X : Type*}
    [MetricSpace X] [TauCeti.IsLengthSpace X] {δ h ε : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (p : X) (hε0 : 0 < ε) (hε : ε ≤ gehringHaymanEps0 δ h) {α : ℝ → X} {x y : X}
    (hα : IsShortArc h α x y) (hα2 : arcLength α ≤ 2 * dist x y) :
    (MeasureTheory.curveLIntegral (conformalDensity p ε) α).toReal ≤
      gehringHaymanConst δ h * conformalDist p ε x y := by
  have hK : 0 < gehringHaymanConst δ h := gehringHaymanConst_pos δ h
  rw [← div_le_iff₀' hK, conformalDist_def]
  refine le_csInf
    (isRectifiablyConnected_of_isLengthSpace.nonempty_conformalIntegralSet p ε x y) fun r hr ↦ ?_
  obtain ⟨γ, hγ_join, hγ_rect, rfl⟩ := mem_conformalIntegralSet_iff.mp hr
  exact (div_le_iff₀' hK).mpr (gehring_hayman_curveLIntegral_toReal hδ hε0 hε
    (isLogHarnackDensity_conformalDensity p hε0.le) hα hα2 hγ_join hγ_rect)

end UniformizationConstants

/-! ### 2. Uniformization of Intrinsic and Proper Geodesic Gromov Hyperbolic Spaces -/

section MainUniformization

private lemma affineSubcurve_symm_prefix_eq_symm_suffix {Y : Type*} (γ : ℝ → Y) (t : ℝ) :
    Metric.affineSubcurve (Metric.affineSubcurve γ 1 0) 0 (1 - t) =
      Metric.affineSubcurve (Metric.affineSubcurve γ t 1) 1 0 := by
  funext r; simp only [Metric.affineSubcurve_apply, AffineMap.lineMap_apply_ring']; congr 1; ring

private lemma doubleCone_prefix_le_of_shortArc {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ h ε : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) (hne : Nonempty (Metric.GromovBoundary p))
    (hε0 : 0 < ε) {α : ℝ → X} {a b : X} (hα : IsShortArc h α a b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hsz : variationOnFromTo α (Icc 0 1) 0 t ≤ subdivRightParam α p a b) :
    arcLength (Metric.affineSubcurve
        (fun r ↦ (ConformalDeformation.ofPoint (α r) : ConformalDeformation p ε)) 0 t) ≤
      Real.exp (8 * δ * ε + 8 * h * ε + 1) *
        distToMetricBoundary (ConformalDeformation.ofPoint (α t) : ConformalDeformation p ε) := by
  let sz := variationOnFromTo α (Icc 0 1) 0 t
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsz0 : 0 ≤ sz := by
    have hm := hα.isRectifiableCurve.monotoneOn_variationOnFromTo h01 ht ht.1
    rwa [variationOnFromTo.self] at hm
  have hα_sz : arcLengthParam α sz = α t :=
    arcLengthParam_variationOnFromTo hα.isRectifiableCurve ht
  let C₀ := Real.exp (8 * δ * ε + 8 * h * ε) * conformalDensity p ε (α t)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Real.exp_nonneg _) (conformalDensity_nonneg p ε (α t))
  have hint_le : MeasureTheory.curveLIntegral (conformalDensity p ε)
      (Metric.affineSubcurve α 0 t) ≤ ENNReal.ofReal (C₀ * (1 / ε)) := by
    rw [MeasureTheory.curveLIntegral_apply,
      hα.isRectifiableCurve.curveELIntegral_affineSubcurve_eq _ h01 ht,
      min_eq_left ht.1, max_eq_right ht.1, variationOnFromTo.self, ← arcLengthParam_def]
    refine (setLIntegral_mono' (g := fun s ↦ ENNReal.ofReal C₀ *
      ENNReal.ofReal (Real.exp (-ε * (sz - s)))) measurableSet_Icc fun s hs ↦ ?_).trans ?_
    · rw [← ENNReal.ofReal_mul hC₀]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd := dist_sub_dist_ge_of_shortArc_subdiv_param hδ hα p hs.1 hs.2 hsz
      rw [hα_sz, dist_comm p (arcLengthParam α s), dist_comm p (α t)] at hd
      dsimp only [C₀]
      rw [conformalDensity_def, conformalDensity_def, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_le_mul_right (lintegral_exp_neg_mul_sub_right_le hε0 hsz0) _).trans_eq
        (ENNReal.ofReal_mul hC₀).symm
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_le
  rw [ENNReal.toReal_ofReal (mul_nonneg hC₀ (by positivity)),
    ← arcLength_affineSubcurve_conformalDeformation p hε0 hα.isRectifiableCurve h01 ht] at hto
  have hto' : arcLength (Metric.affineSubcurve
      (fun r ↦ (ConformalDeformation.ofPoint (α r) : ConformalDeformation p ε)) 0 t) ≤
        Real.exp (8 * δ * ε + 8 * h * ε) * (conformalDensity p ε (α t) * (1 / ε)) := by
    simpa only [C₀, mul_assoc] using hto
  have hbdry := mul_le_mul_of_nonneg_left
    (conformalDensity_div_exp_mul_le_distToMetricBoundary_of_nonempty_gromovBoundary p hne hε0
      (α t)) (Real.exp_nonneg 1)
  rw [show Real.exp 1 * (conformalDensity p ε (α t) / (Real.exp 1 * ε)) =
    conformalDensity p ε (α t) * (1 / ε) by field_simp [(Real.exp_pos 1).ne', hε0.ne']] at hbdry
  exact (hto'.trans (mul_le_mul_of_nonneg_left hbdry (Real.exp_nonneg _))).trans_eq
    (by rw [← mul_assoc, ← Real.exp_add])

private lemma doubleCone_min_le_of_shortArc {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ h ε : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) (hne : Nonempty (Metric.GromovBoundary p))
    (hε0 : 0 < ε) {γ : ℝ → X} {x y : X} (hγ : IsShortArc h γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let γ_ε : ℝ → ConformalDeformation p ε := fun r ↦ .ofPoint (γ r)
    min (arcLength (Metric.affineSubcurve γ_ε 0 t))
        (arcLength (Metric.affineSubcurve γ_ε t 1)) ≤
      Real.exp (8 * δ * ε + 8 * h * ε + 1) * distToMetricBoundary (γ_ε t) := by
  intro γ_ε
  let sz := variationOnFromTo γ (Icc 0 1) 0 t
  rcases le_or_gt sz (subdivRightParam γ p x y) with hle | hgt
  · exact (min_le_left _ _).trans (doubleCone_prefix_le_of_shortArc hδ p hne hε0 hγ ht hle)
  · let γ_rev := Metric.affineSubcurve γ 1 0
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hsz_eq : arcLength (Metric.affineSubcurve γ 0 t) = sz := by
      rw [arcLength_affineSubcurve_eq_variationOnFromTo_sub hγ.isRectifiableCurve h01 ht,
        max_eq_right ht.1, min_eq_left ht.1, variationOnFromTo.self, sub_zero]
    have hrev_var : variationOnFromTo γ_rev (Icc 0 1) 0 (1 - t) = arcLength γ - sz := by
      have hlen_rev : variationOnFromTo γ_rev (Icc 0 1) 0 (1 - t) =
          arcLength (Metric.affineSubcurve γ_rev 0 (1 - t)) := by
        rw [arcLength_affineSubcurve_eq_variationOnFromTo_sub hγ.symm.isRectifiableCurve h01 h1t,
          max_eq_right h1t.1, min_eq_left h1t.1, variationOnFromTo.self, sub_zero]
      rw [hlen_rev, affineSubcurve_symm_prefix_eq_symm_suffix, arcLength_affineSubcurve_symm]
      linarith [arcLength_split hγ.isRectifiableCurve ht, hsz_eq]
    have hsz_rev : variationOnFromTo γ_rev (Icc 0 1) 0 (1 - t) ≤ subdivRightParam γ_rev p y x := by
      rw [hrev_var]; rw [subdivRightParam_def] at hgt
      exact (show arcLength γ - sz < subdivLeftParam p y x by
        rw [subdivLeftParam_def]; linarith).le.trans (hγ.symm.subdivLeftParam_le_subdivRightParam p)
    have hpt_eq : Metric.affineSubcurve γ 1 0 (1 - t) = γ t := by
      simp only [Metric.affineSubcurve_apply, AffineMap.lineMap_apply_ring']; congr 1; ring
    have hlen_def_eq : arcLength (Metric.affineSubcurve
        (fun r ↦ (ConformalDeformation.ofPoint (γ_rev r) : ConformalDeformation p ε)) 0 (1 - t)) =
          arcLength (Metric.affineSubcurve γ_ε t 1) := by
      change arcLength (Metric.affineSubcurve (Metric.affineSubcurve γ_ε 1 0) 0 (1 - t)) = _
      rw [affineSubcurve_symm_prefix_eq_symm_suffix, arcLength_affineSubcurve_symm]
    have hpref := doubleCone_prefix_le_of_shortArc hδ p hne hε0 hγ.symm h1t hsz_rev
    rw [hlen_def_eq, hpt_eq] at hpref
    exact (min_le_right _ _).trans hpref

/-- **Quantitative Uniformization of Complete Intrinsic Gromov Hyperbolic Spaces**: for any complete
intrinsic $\delta$-hyperbolic metric space $X$, basepoint $p \in X$ with nonempty Gromov boundary,
and $0 < \varepsilon \le \mathrm{uniformizationEps0}\,\delta$, the conformal deformation
`ConformalDeformation p ε` is a bounded `uniformizationConst δ`-uniform metric space. -/
theorem uniformization_of_intrinsic_hyperbolic_with {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) (hne : Nonempty (Metric.GromovBoundary p))
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ uniformizationEps0 δ) :
    BoundedSpace (ConformalDeformation p ε) ∧
      IsUniformMetricSpace (uniformizationConst δ) (ConformalDeformation p ε) := by
  refine ⟨boundedSpace_conformalDeformation p hε0, isUniformMetricSpace_iff.mpr
    ⟨one_le_uniformizationConst δ, isRectifiablyConnected_conformalDeformation p hε0,
      not_completeSpace_conformalDeformation p hne hε0, fun x' y' ↦ ?_⟩⟩
  obtain ⟨γ, hγ, hγ2⟩ :=
    exists_isShortArc_le_two_mul_dist (by norm_num : (0 : ℝ) < 1 / 14) x'.toPoint y'.toPoint
  let γ_ε : ℝ → ConformalDeformation p ε := fun r ↦ .ofPoint (γ r)
  have hγ_arc : IsArc γ_ε x' y' := by
    rw [← ConformalDeformation.ofPoint_toPoint x', ← ConformalDeformation.ofPoint_toPoint y']
    exact (isArc_conformalDeformation_iff p ε).mpr hγ.isArc
  have hquasi : arcLength γ_ε ≤ uniformizationConst δ * dist x' y' := by
    rw [arcLength_conformalDeformation_eq_toReal_curveLIntegral p hε0 hγ.isRectifiableCurve,
      dist_conformalDeformation]
    exact (toReal_curveLIntegral_le_gehringHaymanConst_mul_conformalDist hδ p hε0
      (uniformizationEps0_def δ ▸ hε) hγ hγ2).trans
      (mul_le_mul_of_nonneg_right (uniformizationConst_def δ ▸ le_max_left _ _)
        (conformalDist_nonneg p ε _ _))
  refine ⟨γ_ε, hγ_arc, isRectifiableCurve_conformalDeformation p hε0 hγ.isRectifiableCurve,
    hquasi, fun t ht ↦ (doubleCone_min_le_of_shortArc hδ p hne hε0 hγ ht).trans
      (mul_le_mul_of_nonneg_right ?_ (distToMetricBoundary_nonneg (γ_ε t)))⟩
  rw [uniformizationConst_def]
  have hε0_pos := uniformizationEps0_pos δ
  have hδ_le := le_max_left δ 0; have hδ_nn := le_max_right δ 0; have hδ0 := hδ.nonneg
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)

/-- **Existential Uniformization of Complete Intrinsic Gromov Hyperbolic Spaces**: for any complete
intrinsic Gromov hyperbolic metric space $X$ and basepoint $p \in X$ with nonempty Gromov boundary,
there exist $\varepsilon_0 > 0$ and $A \ge 1$ such that `ConformalDeformation p ε` is a bounded
$A$-uniform metric space for every $0 < \varepsilon \le \varepsilon_0$. -/
theorem uniformization_of_intrinsic_hyperbolic {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] (p : X)
    (hne : Nonempty (Metric.GromovBoundary p)) :
    ∃ ε₀ > 0, ∃ A ≥ 1, ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ ε₀ →
      BoundedSpace (ConformalDeformation p ε) ∧
        IsUniformMetricSpace A (ConformalDeformation p ε) := by
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  exact ⟨uniformizationEps0 δ, uniformizationEps0_pos δ,
    uniformizationConst δ, one_le_uniformizationConst δ,
    fun _ hε0 hε ↦ uniformization_of_intrinsic_hyperbolic_with hδ p hne hε0 hε⟩

/-- **Bonk–Heinonen–Koskela Uniformization Theorem**: for any unbounded proper geodesic
$\delta$-hyperbolic metric space $X$, basepoint $p \in X$, and
$0 < \varepsilon \le \mathrm{uniformizationEps0}\,\delta$, the conformal deformation
`ConformalDeformation p ε` is a bounded `uniformizationConst δ`-uniform metric space. -/
theorem bhk_uniformization {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (hunb : ¬ BoundedSpace X) (p : X) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ uniformizationEps0 δ) :
    BoundedSpace (ConformalDeformation p ε) ∧
      IsUniformMetricSpace (uniformizationConst δ) (ConformalDeformation p ε) :=
  uniformization_of_intrinsic_hyperbolic_with hδ p
    (nonempty_gromovBoundary_of_proper_geodesic_unbounded hunb p) hε0 hε

end MainUniformization

/-! ### 3. Two-Sided Gromov-Product Comparison for the Conformally Deformed Distance -/

section DeformedDistComparison

/-- Explicit comparison constant $C(\delta) \ge 1$ governing the two-sided estimate between
$d_\varepsilon(x, y)$ and $(\exp(-\varepsilon (x \mid y)_p) / \varepsilon)\,\min(1 / 2,
\varepsilon\,\mathrm{dist}(x, y))$ on intrinsic $\delta$-hyperbolic spaces. -/
@[expose] noncomputable def deformedDistComparisonConst (δ : ℝ) : ℝ :=
  4 * Real.exp 1 * gehringHaymanConst δ (1 / 14) *
    Real.exp ((12 * max δ 0 + 12 * (1 / 14)) * uniformizationEps0 δ)
/-- Definitional equation for `deformedDistComparisonConst`. -/
theorem deformedDistComparisonConst_def (δ : ℝ) : deformedDistComparisonConst δ =
    4 * Real.exp 1 * gehringHaymanConst δ (1 / 14) *
      Real.exp ((12 * max δ 0 + 12 * (1 / 14)) * uniformizationEps0 δ) := rfl
/-- Lower bound $1 \le \mathrm{deformedDistComparisonConst}\,\delta$ ($\delta \in \mathbb{R}$). -/
theorem one_le_deformedDistComparisonConst (δ : ℝ) : 1 ≤ deformedDistComparisonConst δ := by
  rw [deformedDistComparisonConst_def]
  have h4e : 1 ≤ 4 * Real.exp 1 := by linarith [Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)]
  have hexp : 1 ≤ Real.exp ((12 * max δ 0 + 12 * (1 / 14)) * uniformizationEps0 δ) :=
    Real.one_le_exp (mul_nonneg (by positivity) (uniformizationEps0_pos δ).le)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h4e (one_le_gehringHaymanConst δ (1 / 14))) hexp
/-- Strict positivity $0 < \mathrm{deformedDistComparisonConst}\,\delta$ ($\delta \in \mathbb{R}$).
-/
theorem deformedDistComparisonConst_pos (δ : ℝ) : 0 < deformedDistComparisonConst δ :=
  zero_lt_one.trans_le (one_le_deformedDistComparisonConst δ)

private lemma dist_sub_dist_subdivLeftPt_ge_abs {X : Type*} [MetricSpace X] {δ h : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) {γ : ℝ → X} {p x y : X}
    (hγ : IsShortArc h γ x y) {s : ℝ} (hs : s ∈ Icc 0 (arcLength γ)) :
    |s - subdivLeftParam p x y| - 8 * δ - 8 * h ≤
      dist p (arcLengthParam γ s) - dist p (subdivLeftPt γ p x y) := by
  let s₀ := subdivLeftParam p x y
  rcases le_total s s₀ with hle | hge
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), subdivLeftPt_def]
    exact dist_sub_dist_ge_of_shortArc_subdiv_param hδ hγ p hs.1 hle
      (hγ.subdivLeftParam_le_subdivRightParam p)
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    let γ_rev := Metric.affineSubcurve γ 1 0; let L := arcLength γ
    have hs_rev : L - s ∈ Icc 0 L := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have hs₀_Icc : s₀ ∈ Icc 0 L := hγ.subdivLeftParam_mem_Icc p
    have hs₀_rev : L - s₀ ∈ Icc 0 L := ⟨sub_nonneg.mpr hs₀_Icc.2, by linarith [hs₀_Icc.1]⟩
    have hright_rev : L - s₀ ≤ subdivRightParam γ_rev p y x := by
      rw [subdivRightParam_def, arcLength_affineSubcurve_symm, ← subdivLeftParam_def]
    have hd := dist_sub_dist_ge_of_shortArc_subdiv_param hδ hγ.symm p hs_rev.1
      (sub_le_sub_left hge L) hright_rev
    rw [arcLengthParam_affineSubcurve_symm hγ.isRectifiableCurve hs_rev,
      arcLengthParam_affineSubcurve_symm hγ.isRectifiableCurve hs₀_rev,
      sub_sub_cancel, sub_sub_cancel, ← subdivLeftPt_def] at hd
    linarith

private lemma subdivLeftPt_density_sandwich {X : Type*} [MetricSpace X] {δ h ε : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) {γ : ℝ → X} {p x y : X}
    (hγ : IsShortArc h γ x y) (hε0 : 0 ≤ ε) :
    conformalDensity p ε (subdivLeftPt γ p x y) ≤
        Real.exp ((4 * δ + 4 * h) * ε) * Real.exp (-ε * Metric.gromovProduct p x y) ∧
      Real.exp (-ε * Metric.gromovProduct p x y) ≤
        Real.exp ((4 * δ + 4 * h) * ε) * conformalDensity p ε (subdivLeftPt γ p x y) := by
  have habs := abs_le.mp (abs_dist_subdivLeftPt_sub_gromovProduct_le hδ hγ p)
  rw [conformalDensity_def, dist_comm (subdivLeftPt γ p x y) p, ← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by nlinarith [habs.1]), Real.exp_le_exp.mpr (by nlinarith [habs.2])⟩

private lemma toReal_curveLIntegral_ge_of_subinterval {X : Type*} [MetricSpace X] (p : X) (ε : ℝ)
    {γ : ℝ → X} (hγ : Metric.IsRectifiableCurve γ) {a b c : ℝ} (hc0 : 0 ≤ c) (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc 0 (arcLength γ))
    (hpt : ∀ s ∈ Icc a b, c ≤ conformalDensity p ε (arcLengthParam γ s)) :
    c * (b - a) ≤ (MeasureTheory.curveLIntegral (conformalDensity p ε) γ).toReal := by
  have hlint : ENNReal.ofReal (c * (b - a)) ≤
      MeasureTheory.curveLIntegral (conformalDensity p ε) γ := by
    rw [curveLIntegral_eq_lintegral_arcLengthParam hγ]
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine (le_of_eq ?_).trans (setLIntegral_mono' (f := fun _ ↦ ENNReal.ofReal c)
      measurableSet_Icc fun s hs ↦ ENNReal.ofReal_le_ofReal (hpt s hs))
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hc0]
  have hto := ENNReal.toReal_mono (curveLIntegral_conformalDensity_ne_top p ε hγ) hlint
  rwa [ENNReal.toReal_ofReal (mul_nonneg hc0 (sub_nonneg.mpr hab))] at hto

/-- **Two-Sided Deformed Distance Comparison**: in any intrinsic $\delta$-hyperbolic metric space
$X$ (without requiring completeness or boundary nonemptiness), for every $p \in X$,
$0 < \varepsilon \le \mathrm{uniformizationEps0}\,\delta$, and $x, y \in X$,
`conformalDist p ε x y` is comparable within `deformedDistComparisonConst δ` to
`(Real.exp (-ε * Metric.gromovProduct p x y) / ε) * min (1 / 2) (ε * dist x y)`. -/
theorem conformalDist_gromovProduct_comparison {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ uniformizationEps0 δ) (x y : X) :
    conformalDist p ε x y / deformedDistComparisonConst δ ≤
        (Real.exp (-ε * Metric.gromovProduct p x y) / ε) * min (1 / 2) (ε * dist x y) ∧
      (Real.exp (-ε * Metric.gromovProduct p x y) / ε) * min (1 / 2) (ε * dist x y) ≤
        deformedDistComparisonConst δ * conformalDist p ε x y := by
  let h : ℝ := 1 / 14; let C := deformedDistComparisonConst δ; let K := gehringHaymanConst δ h
  obtain ⟨γ, hγ, hγ2⟩ := exists_isShortArc_le_two_mul_dist (by norm_num : (0 : ℝ) < 1 / 14) x y
  let L := arcLength γ; let s₀ := subdivLeftParam p x y; let xγ := subdivLeftPt γ p x y
  let I := (MeasureTheory.curveLIntegral (conformalDensity p ε) γ).toReal
  have hs₀ : s₀ ∈ Icc 0 L := hγ.subdivLeftParam_mem_Icc p
  have hd_le_I : conformalDist p ε x y ≤ I :=
    conformalDist_le_toReal_curveLIntegral p ε hγ.toIsCurveJoining hγ.isRectifiableCurve
  have hI_le_Kd : I ≤ K * conformalDist p ε x y :=
    toReal_curveLIntegral_le_gehringHaymanConst_mul_conformalDist hδ p hε0
      (uniformizationEps0_def δ ▸ hε) hγ hγ2
  obtain ⟨hρ_hi, hρ_lo⟩ := subdivLeftPt_density_sandwich hδ hγ hε0.le
  have hE12_prod : Real.exp ((8 * δ + 8 * h) * ε) * Real.exp ((4 * δ + 4 * h) * ε) ≤
      Real.exp ((12 * max δ 0 + 12 * h) * uniformizationEps0 δ) := by
    rw [← Real.exp_add, show (8 * δ + 8 * h) * ε + (4 * δ + 4 * h) * ε = (12 * δ + 12 * h) * ε
      by ring]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hε
      (by dsimp only [h]; linarith [hδ.nonneg])).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left δ 0]) (uniformizationEps0_pos δ).le))
  have hE4_le : Real.exp ((4 * δ + 4 * h) * ε) ≤
      Real.exp ((12 * max δ 0 + 12 * h) * uniformizationEps0 δ) := by
    refine (le_mul_of_one_le_left (Real.exp_nonneg _) ?_).trans hE12_prod
    exact Real.one_le_exp (mul_nonneg (by dsimp only [h]; linarith [hδ.nonneg]) hε0.le)
  have hK_ge1 : 1 ≤ K := one_le_gehringHaymanConst δ h
  have he_ge1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have heK_nn : 0 ≤ Real.exp 1 * K := mul_nonneg (Real.exp_nonneg 1) (zero_le_one.trans hK_ge1)
  rcases le_or_gt (ε * dist x y) (1 / 2) with hsmall | hlarge
  · rw [show (Real.exp (-ε * Metric.gromovProduct p x y) / ε) * min (1 / 2) (ε * dist x y) =
      Real.exp (-ε * Metric.gromovProduct p x y) * dist x y by
      rw [min_eq_right hsmall]; field_simp [hε0.ne']]
    have hdist_s₀ : ∀ s ∈ Icc 0 L, ε * dist (arcLengthParam γ s) xγ ≤ 1 := fun s hs ↦ by
      have hd : dist (arcLengthParam γ s) xγ ≤ L := by
        rw [show xγ = arcLengthParam γ s₀ from subdivLeftPt_def γ p x y]
        exact (hγ.dist_arcLengthParam_le_abs_sub hs hs₀).trans
          (abs_sub_le_iff.mpr ⟨by linarith [hs.2, hs₀.1], by linarith [hs₀.2, hs.1]⟩)
      nlinarith [hγ2]
    have hI_upper : I ≤ 2 * Real.exp 1 * conformalDensity p ε xγ * dist x y := by
      have hlint : MeasureTheory.curveLIntegral (conformalDensity p ε) γ ≤
          ENNReal.ofReal (conformalDensity p ε xγ * Real.exp 1 * L) := by
        rw [curveLIntegral_eq_lintegral_arcLengthParam hγ.isRectifiableCurve]
        refine (setLIntegral_mono'
          (g := fun _ ↦ ENNReal.ofReal (conformalDensity p ε xγ * Real.exp 1))
          measurableSet_Icc fun s hs ↦ ENNReal.ofReal_le_ofReal
            ((conformalDensity_le_mul_exp p hε0.le _ _).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (hdist_s₀ s hs)) (conformalDensity_nonneg p ε xγ)))).trans ?_
        rw [setLIntegral_const, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_mul (mul_nonneg (conformalDensity_nonneg p ε xγ) (Real.exp_nonneg 1))]
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
      rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (conformalDensity_nonneg p ε xγ)
        (Real.exp_nonneg 1)) (arcLength_nonneg γ))] at hto
      exact (hto.trans (mul_le_mul_of_nonneg_left hγ2
        (mul_nonneg (conformalDensity_nonneg p ε xγ) (Real.exp_nonneg 1)))).trans_eq (by ring)
    have hI_lower : conformalDensity p ε xγ * Real.exp (-1) * dist x y ≤ I := by
      refine (mul_le_mul_of_nonneg_left hγ.dist_le_arcLength
        (mul_nonneg (conformalDensity_nonneg p ε xγ) (Real.exp_nonneg _))).trans ?_
      simpa only [sub_zero] using toReal_curveLIntegral_ge_of_subinterval p ε hγ.isRectifiableCurve
        (mul_nonneg (conformalDensity_nonneg p ε xγ) (Real.exp_nonneg _)) (arcLength_nonneg γ)
        Subset.rfl fun s hs ↦ (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [hdist_s₀ s hs]))
          (conformalDensity_nonneg p ε xγ)).trans (mul_exp_neg_le_conformalDensity p hε0.le _ _)
    refine ⟨(div_le_iff₀' (deformedDistComparisonConst_pos δ)).mpr ?_, ?_⟩
    · have hC1 : 2 * Real.exp 1 * Real.exp ((4 * δ + 4 * h) * ε) ≤ C := by
        dsimp only [C]; rw [deformedDistComparisonConst_def]
        exact (mul_le_mul_of_nonneg_left hE4_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos 1]) (Real.exp_nonneg _))
      exact (hd_le_I.trans hI_upper).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ_hi (by positivity)) dist_nonneg).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hC1 (by positivity))))
    · have hxγ_I : conformalDensity p ε xγ * dist x y ≤ Real.exp 1 * I := by
        have hmul := mul_le_mul_of_nonneg_left hI_lower (Real.exp_nonneg 1)
        rwa [show Real.exp 1 * (conformalDensity p ε xγ * Real.exp (-1) * dist x y) =
          (Real.exp 1 * Real.exp (-1)) * conformalDensity p ε xγ * dist x y by ring,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      have hC2 : Real.exp 1 * K * Real.exp ((4 * δ + 4 * h) * ε) ≤ C := by
        dsimp only [C]; rw [deformedDistComparisonConst_def]
        exact (mul_le_mul_of_nonneg_left hE4_le heK_nn).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
      calc
        Real.exp (-ε * Metric.gromovProduct p x y) * dist x y
            ≤ Real.exp ((4 * δ + 4 * h) * ε) * (conformalDensity p ε xγ * dist x y) := by
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hρ_lo dist_nonneg
        _ ≤ Real.exp ((4 * δ + 4 * h) * ε) * (Real.exp 1 * (K * conformalDist p ε x y)) :=
              mul_le_mul_of_nonneg_left
                (hxγ_I.trans (mul_le_mul_of_nonneg_left hI_le_Kd (Real.exp_nonneg 1)))
                (Real.exp_nonneg _)
        _ = (Real.exp 1 * K * Real.exp ((4 * δ + 4 * h) * ε)) * conformalDist p ε x y := by ring
        _ ≤ C * conformalDist p ε x y :=
              mul_le_mul_of_nonneg_right hC2 (conformalDist_nonneg p ε x y)
  · rw [show (Real.exp (-ε * Metric.gromovProduct p x y) / ε) * min (1 / 2) (ε * dist x y) =
      Real.exp (-ε * Metric.gromovProduct p x y) / (2 * ε) by rw [min_eq_left hlarge.le]; ring]
    have hI_upper : I ≤ Real.exp ((8 * δ + 8 * h) * ε) * conformalDensity p ε xγ * (2 / ε) := by
      let B := Real.exp ((8 * δ + 8 * h) * ε) * conformalDensity p ε xγ
      have hB : 0 ≤ B := mul_nonneg (Real.exp_nonneg _) (conformalDensity_nonneg p ε xγ)
      have hlint : MeasureTheory.curveLIntegral (conformalDensity p ε) γ ≤
          ENNReal.ofReal (B * (2 / ε)) := by
        rw [curveLIntegral_eq_lintegral_arcLengthParam hγ.isRectifiableCurve]
        refine (setLIntegral_mono' (g := fun s ↦ ENNReal.ofReal B *
          ENNReal.ofReal (Real.exp (-ε * |s - s₀|))) measurableSet_Icc fun s hs ↦ ?_).trans ?_
        · rw [← ENNReal.ofReal_mul hB]; refine ENNReal.ofReal_le_ofReal ?_
          have hd : |s - s₀| - 8 * δ - 8 * h ≤ dist p (arcLengthParam γ s) - dist p xγ :=
            dist_sub_dist_subdivLeftPt_ge_abs (p := p) hδ hγ hs
          rw [dist_comm p (arcLengthParam γ s), dist_comm p xγ] at hd
          have hmul := mul_le_mul_of_nonneg_left hd hε0.le
          have hlin : -ε * dist (arcLengthParam γ s) p ≤
              (8 * δ + 8 * h) * ε + (-ε * dist xγ p + -ε * |s - s₀|) := by linarith
          dsimp only [B]
          rw [conformalDensity_def, conformalDensity_def, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr hlin
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact (mul_le_mul_right (lintegral_exp_neg_mul_abs_sub_le hε0 hs₀) _).trans_eq
            (ENNReal.ofReal_mul hB).symm
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
      rwa [ENNReal.toReal_ofReal (mul_nonneg hB (by positivity))] at hto
    let q : ℝ := 1 / (4 * ε)
    have hq_pos : 0 < q := by positivity
    have hsub_ex : ∃ a b : ℝ, Icc a b ⊆ Icc 0 L ∧ b - a = q ∧
        ∀ s ∈ Icc a b, |s - s₀| ≤ q := by
      have hL_ge : 2 * q ≤ L := by
        have h2q : 2 * q = 1 / (2 * ε) := by dsimp only [q]; field_simp [hε0.ne']; ring
        rw [h2q]
        exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mpr (by linarith)).le.trans
          hγ.dist_le_arcLength
      have hsplit_s₀ : q ≤ s₀ ∨ q ≤ L - s₀ := by by_contra hnot; push Not at hnot; linarith
      rcases hsplit_s₀ with hleft | hright
      · refine ⟨s₀ - q, s₀, Icc_subset_Icc (sub_nonneg.mpr hleft) hs₀.2, by ring, fun s hs ↦ ?_⟩
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1]
      · refine ⟨s₀, s₀ + q, Icc_subset_Icc hs₀.1 (by linarith), by ring, fun s hs ↦ ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    obtain ⟨a, b, hab_sub, hab_len, hab_abs⟩ := hsub_ex
    have hI_lower : conformalDensity p ε xγ * Real.exp (-1 / 4) * q ≤ I := by
      rw [← hab_len]
      refine toReal_curveLIntegral_ge_of_subinterval p ε hγ.isRectifiableCurve
        (mul_nonneg (conformalDensity_nonneg p ε xγ) (Real.exp_nonneg _))
        (by linarith [hab_len, hq_pos]) hab_sub fun s hs ↦ ?_
      have hd1 : dist (arcLengthParam γ s) xγ ≤ q := by
        rw [show xγ = arcLengthParam γ s₀ from subdivLeftPt_def γ p x y]
        exact (hγ.dist_arcLengthParam_le_abs_sub (hab_sub hs) hs₀).trans (hab_abs s hs)
      have hd_s : ε * dist (arcLengthParam γ s) xγ ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left hd1 hε0.le).trans_eq (by dsimp only [q]; field_simp [hε0.ne'])
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (conformalDensity_nonneg p ε xγ)).trans (mul_exp_neg_le_conformalDensity p hε0.le _ _)
    refine ⟨(div_le_iff₀' (deformedDistComparisonConst_pos δ)).mpr ?_, ?_⟩
    · have hC3 : 4 * (Real.exp ((8 * δ + 8 * h) * ε) * Real.exp ((4 * δ + 4 * h) * ε)) ≤ C := by
        dsimp only [C]; rw [deformedDistComparisonConst_def]
        have h1K := one_le_mul_of_one_le_of_one_le he_ge1 hK_ge1
        exact (mul_le_mul_of_nonneg_left hE12_prod (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
      calc
        conformalDist p ε x y ≤ Real.exp ((8 * δ + 8 * h) * ε) * conformalDensity p ε xγ *
              (2 / ε) := hd_le_I.trans hI_upper
        _ ≤ Real.exp ((8 * δ + 8 * h) * ε) *
              (Real.exp ((4 * δ + 4 * h) * ε) *
                Real.exp (-ε * Metric.gromovProduct p x y)) * (2 / ε) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hρ_hi (Real.exp_nonneg _)) (by positivity)
        _ = (4 * (Real.exp ((8 * δ + 8 * h) * ε) * Real.exp ((4 * δ + 4 * h) * ε))) *
              (Real.exp (-ε * Metric.gromovProduct p x y) / (2 * ε)) := by
              field_simp [hε0.ne']; ring
        _ ≤ C * (Real.exp (-ε * Metric.gromovProduct p x y) / (2 * ε)) :=
              mul_le_mul_of_nonneg_right hC3 (by positivity)
    · have hxγ_I : conformalDensity p ε xγ / (2 * ε) ≤ 2 * Real.exp (1 / 4) * I := by
        have hmul := mul_le_mul_of_nonneg_left hI_lower
          (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (Real.exp_nonneg (1 / 4)))
        have hexp0 : Real.exp (1 / 4 : ℝ) * Real.exp (-1 / 4) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hlhs : 2 * Real.exp (1 / 4) * (conformalDensity p ε xγ * Real.exp (-1 / 4) * q) =
            conformalDensity p ε xγ / (2 * ε) := by
          rw [show 2 * Real.exp (1 / 4) * (conformalDensity p ε xγ * Real.exp (-1 / 4) * q) =
            (Real.exp (1 / 4) * Real.exp (-1 / 4)) * (conformalDensity p ε xγ * (2 * q)) by ring,
            hexp0, one_mul]; dsimp only [q]; field_simp [hε0.ne']; ring
        rwa [hlhs] at hmul
      have hC4 : 2 * Real.exp (1 / 4) * K * Real.exp ((4 * δ + 4 * h) * ε) ≤ C := by
        dsimp only [C]; rw [deformedDistComparisonConst_def]
        have he4 : Real.exp (1 / 4 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        have h2K : 2 * Real.exp (1 / 4) * K ≤ 4 * Real.exp 1 * K :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos 1]) (zero_le_one.trans hK_ge1)
        exact mul_le_mul h2K hE4_le (Real.exp_nonneg _) (by positivity)
      calc
        Real.exp (-ε * Metric.gromovProduct p x y) / (2 * ε)
            ≤ Real.exp ((4 * δ + 4 * h) * ε) * (conformalDensity p ε xγ / (2 * ε)) := by
              rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hρ_lo (by positivity)
        _ ≤ Real.exp ((4 * δ + 4 * h) * ε) *
              (2 * Real.exp (1 / 4) * (K * conformalDist p ε x y)) :=
              mul_le_mul_of_nonneg_left
                (hxγ_I.trans (mul_le_mul_of_nonneg_left hI_le_Kd (by positivity)))
                (Real.exp_nonneg _)
        _ = (2 * Real.exp (1 / 4) * K * Real.exp ((4 * δ + 4 * h) * ε)) *
              conformalDist p ε x y := by ring
        _ ≤ C * conformalDist p ε x y :=
              mul_le_mul_of_nonneg_right hC4 (conformalDist_nonneg p ε x y)

/-- Existential formulation of `conformalDist_gromovProduct_comparison`. -/
theorem exists_conformalDist_gromovProduct_comparison {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) :
    ∃ C ≥ 1, ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ uniformizationEps0 δ → ∀ x y : X,
      conformalDist p ε x y / C ≤
          (Real.exp (-ε * Metric.gromovProduct p x y) / ε) * min (1 / 2) (ε * dist x y) ∧
        (Real.exp (-ε * Metric.gromovProduct p x y) / ε) * min (1 / 2) (ε * dist x y) ≤
          C * conformalDist p ε x y :=
  ⟨deformedDistComparisonConst δ, one_le_deformedDistComparisonConst δ,
    fun _ hε0 hε x y ↦ conformalDist_gromovProduct_comparison hδ p hε0 hε x y⟩

end DeformedDistComparison

/-! ### 4. Natural Boundary Identification and Quasi-Isometry -/

section BoundaryUniformization

private lemma conformalDist_le_of_gromovProduct_ge {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ uniformizationEps0 δ) {x y : X} {M : ℝ}
    (hM : M ≤ Metric.gromovProduct p x y) :
    conformalDist p ε x y ≤
      (deformedDistComparisonConst δ / (2 * ε)) * Real.exp (-ε * M) := by
  have h1 := (div_le_iff₀' (deformedDistComparisonConst_pos δ)).mp
    (conformalDist_gromovProduct_comparison hδ p hε0 hε x y).1
  have hexp : Real.exp (-ε * Metric.gromovProduct p x y) ≤ Real.exp (-ε * M) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod : (Real.exp (-ε * Metric.gromovProduct p x y) / ε) * min (1 / 2) (ε * dist x y) ≤
      (Real.exp (-ε * M) / ε) * (1 / 2) :=
    mul_le_mul (div_le_div_of_nonneg_right hexp hε0.le) (min_le_left _ _)
      (le_min (by positivity) (mul_nonneg hε0.le dist_nonneg)) (by positivity)
  exact (h1.trans (mul_le_mul_of_nonneg_left hprod
    (deformedDistComparisonConst_pos δ).le)).trans_eq (by ring)

private lemma exists_conformalDist_lt_of_gromovSeqEquiv {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ uniformizationEps0 δ) {u v : ℕ → X}
    (huv : Metric.GromovSeqEquiv p u v) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, conformalDist p ε (u m) (v n) < r := by
  let B := deformedDistComparisonConst δ / (2 * ε)
  have hB : 0 < B := div_pos (deformedDistComparisonConst_pos δ) (by positivity)
  let η := min 1 (r / B); have hη : 0 < η := lt_min one_pos (div_pos hr hB)
  let M := (-Real.log η + 1) / ε
  obtain ⟨N, hN⟩ := huv M
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hexp_lt : Real.exp (-ε * M) < η :=
    calc Real.exp (-ε * M) = Real.exp (Real.log η - 1) := by
          congr 1; dsimp only [M]; field_simp [hε0.ne']; ring
      _ < Real.exp (Real.log η) := Real.exp_lt_exp.mpr (sub_lt_self _ one_pos)
      _ = η := Real.exp_log hη
  exact (conformalDist_le_of_gromovProduct_ge hδ p hε0 hε (hN m hm n hn)).trans_lt
    ((mul_lt_mul_of_pos_left hexp_lt hB).trans_le
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le).trans_eq (mul_div_cancel₀ r hB.ne')))

private lemma cauchySeq_and_not_tendsto_of_isGromovSeq {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ uniformizationEps0 δ) {u : ℕ → X}
    (hu : Metric.IsGromovSeq p u) :
    CauchySeq (fun n ↦ (ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε)) ∧
      ∀ w : ConformalDeformation p ε,
        ¬ Tendsto (fun n ↦ (ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε))
          atTop (𝓝 w) :=
  ⟨Metric.cauchySeq_iff.mpr fun _ hr ↦ exists_conformalDist_lt_of_gromovSeqEquiv hδ p hε0 hε hu hr,
    not_tendsto_conformalDeformation_of_tendsto_dist_atTop p ε hu.tendsto_dist_atTop⟩

private lemma gromovSeqEquiv_of_conformalDist_small {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ uniformizationEps0 δ) {u v : ℕ → X}
    (hu : Tendsto (fun n ↦ dist p (u n)) atTop atTop)
    (hv : Tendsto (fun n ↦ dist p (v n)) atTop atTop)
    (hcd : ∀ r > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, conformalDist p ε (u m) (v n) < r) :
    Metric.GromovSeqEquiv p u v := fun M ↦ by
  let C := deformedDistComparisonConst δ; have hC : 0 < C := deformedDistComparisonConst_pos δ
  let c₀ := min (1 / 2 : ℝ) ε; have hc₀ : 0 < c₀ := lt_min (by positivity) hε0
  let r₀ := ((Real.exp (-ε * M) / ε) * c₀) / C
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp hu) (M + 1)
  obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hv) (M + 1)
  obtain ⟨N₃, hN₃⟩ := hcd r₀ (by positivity)
  refine ⟨max (max N₁ N₂) N₃, fun m hm n hn ↦ ?_⟩
  have hm₁ : N₁ ≤ m := ((le_max_left N₁ N₂).trans (le_max_left _ N₃)).trans hm
  have hn₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_left _ N₃)).trans hn
  have hm₃ : N₃ ≤ m := (le_max_right _ N₃).trans hm
  have hn₃ : N₃ ≤ n := (le_max_right _ N₃).trans hn
  rcases le_or_gt (dist (u m) (v n)) 1 with hd_le | hd_gt
  · linarith [Metric.gromovProduct_eq p (u m) (v n), hN₁ m hm₁, hN₂ n hn₂]
  · have hlt : (Real.exp (-ε * Metric.gromovProduct p (u m) (v n)) / ε) * c₀ <
        (Real.exp (-ε * M) / ε) * c₀ :=
      ((mul_le_mul_of_nonneg_left (min_le_min_left (1 / 2) (by nlinarith)) (by positivity)).trans
        (conformalDist_gromovProduct_comparison hδ p hε0 hε (u m) (v n)).2).trans_lt
        ((mul_lt_mul_of_pos_left (hN₃ m hm₃ n hn₃) hC).trans_eq (mul_div_cancel₀ _ hC.ne'))
    have hlin := Real.exp_lt_exp.mp
      ((div_lt_div_iff_of_pos_right hε0).mp (lt_of_mul_lt_mul_right hlt hc₀.le))
    nlinarith

/-- Canonical boundary map $\delta_\infty X \to \delta_\varepsilon X$ sending the equivalence class
of a Gromov sequence $(u_n)$ at basepoint $p$ to the limit of $(u_n)$ in
`DeformedMetricBoundary p ε`. -/
noncomputable def gromovToDeformedBoundary {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    [Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ uniformizationEps0 δ)
    (ξ : Metric.GromovBoundary p) : DeformedMetricBoundary p ε := by
  classical
  have hc := cauchySeq_and_not_tendsto_of_isGromovSeq hδ p hε0 hε
    (Classical.choose (Classical.choose_spec ξ.exists_rep))
  exact Classical.choose (exists_metricBoundary_tendsto_of_cauchySeq_not_tendsto hc.1 hc.2)

/-- Every Gromov sequence $u$ representing $\xi = [u] \in \delta_\infty X$ converges in
`UniformSpace.Completion (ConformalDeformation p ε)` to `gromovToDeformedBoundary`. -/
theorem tendsto_gromovToDeformedBoundary {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    [Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ uniformizationEps0 δ) {u : ℕ → X}
    (hu : Metric.IsGromovSeq p u) :
    Tendsto (fun n ↦ ((ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε) :
      UniformSpace.Completion (ConformalDeformation p ε)))
      atTop (𝓝 (gromovToDeformedBoundary hδ p hε0 hε (Metric.GromovBoundary.mk u hu)).1) := by
  classical
  let ξ := Metric.GromovBoundary.mk u hu
  let u₀ := Classical.choose ξ.exists_rep
  let hu₀ := Classical.choose (Classical.choose_spec ξ.exists_rep)
  have hc₀ := cauchySeq_and_not_tendsto_of_isGromovSeq hδ p hε0 hε hu₀
  have hlim₀ : Tendsto (fun n ↦ ((ConformalDeformation.ofPoint (u₀ n) : ConformalDeformation p ε) :
      UniformSpace.Completion (ConformalDeformation p ε)))
      atTop (𝓝 (gromovToDeformedBoundary hδ p hε0 hε ξ).1) :=
    Classical.choose_spec (exists_metricBoundary_tendsto_of_cauchySeq_not_tendsto hc₀.1 hc₀.2)
  have heqv : Metric.GromovSeqEquiv p u u₀ := (Metric.GromovBoundary.mk_eq_mk_iff hu hu₀).mp
    (Classical.choose_spec (Classical.choose_spec ξ.exists_rep)).symm
  rw [Metric.tendsto_atTop]; intro r hr
  obtain ⟨N₁, hN₁⟩ := exists_conformalDist_lt_of_gromovSeqEquiv hδ p hε0 hε heqv (half_pos hr)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim₀ (r / 2) (half_pos hr)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let un_c : UniformSpace.Completion (ConformalDeformation p ε) :=
    (ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε)
  let u0n_c : UniformSpace.Completion (ConformalDeformation p ε) :=
    (ConformalDeformation.ofPoint (u₀ n) : ConformalDeformation p ε)
  have hd_pair : dist un_c u0n_c < r / 2 := by
    rw [UniformSpace.Completion.dist_eq, dist_conformalDeformation]
    exact hN₁ n ((le_max_left N₁ N₂).trans hn) n ((le_max_left N₁ N₂).trans hn)
  have h2 : dist u0n_c (gromovToDeformedBoundary hδ p hε0 hε ξ).1 < r / 2 :=
    hN₂ n ((le_max_right N₁ N₂).trans hn)
  linarith [dist_triangle un_c u0n_c (gromovToDeformedBoundary hδ p hε0 hε ξ).1]

/-- Equivalent Gromov sequences map to the same point under `gromovToDeformedBoundary`. -/
theorem gromovToDeformedBoundary_mk_eq_of_equiv {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) {u v : ℕ → X} (hu : Metric.IsGromovSeq p u)
    (hv : Metric.IsGromovSeq p v) (huv : Metric.GromovSeqEquiv p u v) :
    gromovToDeformedBoundary hδ p hε0 hε (Metric.GromovBoundary.mk u hu) =
      gromovToDeformedBoundary hδ p hε0 hε (Metric.GromovBoundary.mk v hv) :=
  congrArg _ ((Metric.GromovBoundary.mk_eq_mk_iff hu hv).mpr huv)

/-- Injectivity of `gromovToDeformedBoundary` (holding without completeness of $X$). -/
theorem gromovToDeformedBoundary_injective {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    [Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ uniformizationEps0 δ) :
    Function.Injective (gromovToDeformedBoundary hδ p hε0 hε) := by
  intro ξ η hξη
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep; obtain ⟨v, hv, rfl⟩ := η.exists_rep
  have hlim_u := tendsto_gromovToDeformedBoundary hδ p hε0 hε hu
  have hlim_v := tendsto_gromovToDeformedBoundary hδ p hε0 hε hv
  rw [← hξη] at hlim_v
  refine (Metric.GromovBoundary.mk_eq_mk_iff hu hv).mpr (gromovSeqEquiv_of_conformalDist_small
    hδ p hε0 hε hu.tendsto_dist_atTop hv.tendsto_dist_atTop fun r hr ↦ ?_)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_u (r / 2) (half_pos hr)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim_v (r / 2) (half_pos hr)
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  let um_c : UniformSpace.Completion (ConformalDeformation p ε) :=
    (ConformalDeformation.ofPoint (u m) : ConformalDeformation p ε)
  let vn_c : UniformSpace.Completion (ConformalDeformation p ε) :=
    (ConformalDeformation.ofPoint (v n) : ConformalDeformation p ε)
  let z := (gromovToDeformedBoundary hδ p hε0 hε (Metric.GromovBoundary.mk u hu)).1
  have hd_eq : dist um_c vn_c = conformalDist p ε (u m) (v n) := by
    rw [UniformSpace.Completion.dist_eq, dist_conformalDeformation]
  have h1 : dist um_c z < r / 2 := hN₁ m ((le_max_left N₁ N₂).trans hm)
  have h2 : dist vn_c z < r / 2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
  linarith [dist_triangle um_c z vn_c, dist_comm z vn_c]

/-- Surjectivity of `gromovToDeformedBoundary` for complete intrinsic Gromov hyperbolic spaces. -/
theorem gromovToDeformedBoundary_surjective {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) :
    Function.Surjective (gromovToDeformedBoundary hδ p hε0 hε) := by
  intro z
  obtain ⟨w, hw_cauchy, hw_not, hw_lim⟩ := exists_cauchySeq_tendsto_of_metricBoundary z
  let u : ℕ → X := fun n ↦ (w n).toPoint
  have hw_eq : w = fun n ↦ (ConformalDeformation.ofPoint (u n) : ConformalDeformation p ε) :=
    funext fun _ ↦ rfl
  rw [hw_eq] at hw_cauchy hw_not
  have hu_dist := tendsto_dist_atTop_of_cauchySeq_not_tendsto p hε0 hw_cauchy hw_not
  have hu_gromov : Metric.IsGromovSeq p u := gromovSeqEquiv_of_conformalDist_small hδ p hε0 hε
    hu_dist hu_dist fun r hr ↦ Metric.cauchySeq_iff.mp hw_cauchy r hr
  exact ⟨Metric.GromovBoundary.mk u hu_gromov, Subtype.ext <|
    tendsto_nhds_unique (tendsto_gromovToDeformedBoundary hδ p hε0 hε hu_gromov)
      (by simpa only [hw_eq] using hw_lim)⟩

/-- Canonical bijection between `Metric.GromovBoundary p` and `DeformedMetricBoundary p ε`. -/
@[expose] noncomputable def gromovToDeformedBoundaryEquiv {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) :
    Metric.GromovBoundary p ≃ DeformedMetricBoundary p ε :=
  Equiv.ofBijective (gromovToDeformedBoundary hδ p hε0 hε)
    ⟨gromovToDeformedBoundary_injective hδ p hε0 hε,
      gromovToDeformedBoundary_surjective hδ p hε0 hε⟩

/-- Forward evaluation of `gromovToDeformedBoundaryEquiv`. -/
@[simp, grind =] theorem gromovToDeformedBoundaryEquiv_apply {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) (ξ : Metric.GromovBoundary p) :
    gromovToDeformedBoundaryEquiv hδ p hε0 hε ξ = gromovToDeformedBoundary hδ p hε0 hε ξ := rfl

private lemma eventually_min_eq_half_of_not_gromovSeqEquiv {X : Type*} [MetricSpace X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) {ε : ℝ} (hε0 : 0 < ε) {u v : ℕ → X}
    (hu : Metric.IsGromovSeq p u) (hv : Metric.IsGromovSeq p v)
    (hne : ¬ Metric.GromovSeqEquiv p u v) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, min (1 / 2 : ℝ) (ε * dist (u m) (v n)) = 1 / 2 := by
  rw [Metric.gromovSeqEquiv_iff] at hne; push Not at hne
  obtain ⟨M, hM⟩ := hne
  obtain ⟨N₁, hN₁⟩ := hu (M + 2 * δ + 1); obtain ⟨N₂, hN₂⟩ := hv (M + 2 * δ + 1)
  let N₀ := max N₁ N₂
  obtain ⟨m₀, hm₀, n₀, hn₀, hlt_M⟩ := hM N₀
  have hgp_ub : ∀ m ≥ N₀, ∀ n ≥ N₀, Metric.gromovProduct p (u m) (v n) ≤ M + 2 * δ + 1 := by
    intro m hm n hn; by_contra hgt; push Not at hgt
    have hu_pair := hN₁ m₀ ((le_max_left N₁ N₂).trans hm₀) m ((le_max_left N₁ N₂).trans hm)
    have hv_pair := hN₂ n ((le_max_right N₁ N₂).trans hn) n₀ ((le_max_right N₁ N₂).trans hn₀)
    have hmid1 : M + δ + 1 ≤ Metric.gromovProduct p (u m₀) (v n) := by
      linarith [hδ.le_gromovProduct p (u m₀) (u m) (v n), le_min hu_pair hgt.le]
    linarith [hδ.le_gromovProduct p (u m₀) (v n) (v n₀),
      le_min hmid1 (by linarith [hδ.nonneg] : M + δ + 1 ≤ Metric.gromovProduct p (v n) (v n₀))]
  let R := M + 2 * δ + 1 + 1 / (2 * ε)
  obtain ⟨N₃, hN₃⟩ := (tendsto_atTop_atTop.mp hu.tendsto_dist_atTop) R
  obtain ⟨N₄, hN₄⟩ := (tendsto_atTop_atTop.mp hv.tendsto_dist_atTop) R
  refine ⟨max N₀ (max N₃ N₄), fun m hm n hn ↦ min_eq_left ?_⟩
  have hd_ge : 1 / ε ≤ dist (u m) (v n) := by
    have h2R : 2 * R - 2 * (M + 2 * δ + 1) = 1 / ε := by
      dsimp only [R]; field_simp [hε0.ne']; ring
    have hg := hgp_ub m ((le_max_left N₀ _).trans hm) n ((le_max_left N₀ _).trans hn)
    have hdu := hN₃ m (((le_max_left N₃ N₄).trans (le_max_right N₀ _)).trans hm)
    have hdv := hN₄ n (((le_max_right N₃ N₄).trans (le_max_right N₀ _)).trans hn)
    linarith [Metric.gromovProduct_eq p (u m) (v n)]
  have h1 := mul_le_mul_of_nonneg_left hd_ge hε0.le
  rw [mul_one_div_cancel hε0.ne'] at h1; linarith

private lemma dist_gromovToDeformedBoundary_seqPairLiminf_bounds {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) {u v : ℕ → X}
    (hu : Metric.IsGromovSeq p u) (hv : Metric.IsGromovSeq p v)
    (hne : ¬ Metric.GromovSeqEquiv p u v) :
    let ξ := Metric.GromovBoundary.mk u hu; let η := Metric.GromovBoundary.mk v hv
    let D := dist (gromovToDeformedBoundary hδ p hε0 hε ξ)
      (gromovToDeformedBoundary hδ p hε0 hε η)
    let S := Metric.expNegMulENNReal ε (Metric.seqPairLiminf p u v)
    D / deformedDistComparisonConst δ ≤ S / (2 * ε) ∧
      S / (2 * ε) ≤ deformedDistComparisonConst δ * D := by
  intro ξ η D S
  let C := deformedDistComparisonConst δ; have hC : 0 < C := deformedDistComparisonConst_pos δ
  have hL_ne : Metric.seqPairLiminf p u v ≠ ⊤ := fun h ↦ hne (Metric.seqPairLiminf_eq_top_iff.mp h)
  let r₀ := (Metric.seqPairLiminf p u v).toReal; have hr₀_nn : 0 ≤ r₀ := ENNReal.toReal_nonneg
  have hL_eq : Metric.seqPairLiminf p u v = ENNReal.ofReal r₀ := (ENNReal.ofReal_toReal hL_ne).symm
  obtain ⟨N_min, hN_min⟩ := eventually_min_eq_half_of_not_gromovSeqEquiv hδ p hε0 hu hv hne
  have hlim_u := tendsto_gromovToDeformedBoundary hδ p hε0 hε hu
  have hlim_v := tendsto_gromovToDeformedBoundary hδ p hε0 hε hv
  have hclose : ∀ δ' > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |conformalDist p ε (u m) (v n) - D| ≤ δ' := fun δ' hδ' ↦ by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_u (δ' / 2) (half_pos hδ')
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim_v (δ' / 2) (half_pos hδ')
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    let um_c : UniformSpace.Completion (ConformalDeformation p ε) :=
      (ConformalDeformation.ofPoint (u m) : ConformalDeformation p ε)
    let vn_c : UniformSpace.Completion (ConformalDeformation p ε) :=
      (ConformalDeformation.ofPoint (v n) : ConformalDeformation p ε)
    let zξ := (gromovToDeformedBoundary hδ p hε0 hε ξ).1
    let zη := (gromovToDeformedBoundary hδ p hε0 hε η).1
    have hd_uv : conformalDist p ε (u m) (v n) = dist um_c vn_c := by
      rw [← dist_conformalDeformation, ← UniformSpace.Completion.dist_eq]
    have h1 : dist um_c zξ < δ' / 2 := hN₁ m ((le_max_left N₁ N₂).trans hm)
    have h2 : dist vn_c zη < δ' / 2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
    rw [hd_uv, show D = dist zξ zη from rfl, abs_le]
    exact ⟨by linarith [dist_triangle zξ um_c zη, dist_triangle um_c vn_c zη, dist_comm zξ um_c],
      by linarith [dist_triangle um_c zξ vn_c, dist_triangle zξ zη vn_c, dist_comm zη vn_c]⟩
  have h1_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [show S = Real.exp (-ε * r₀) by dsimp only [S]; rw [hL_eq,
    Metric.expNegMulENNReal_ofReal ε hr₀_nn]]
  refine ⟨?_, ?_⟩
  · have hseq_le : ∀ k : ℕ, (D - 1 / ((k : ℝ) + 1)) / C ≤
        Real.exp (-ε * (r₀ - 1 / ((k : ℝ) + 1))) / (2 * ε) := fun k ↦ by
      let δk : ℝ := 1 / ((k : ℝ) + 1); have hδk : 0 < δk := by positivity
      obtain ⟨N_c, hN_c⟩ := hclose δk hδk
      have hgp_ev : ∃ N_g : ℕ, ∀ m ≥ N_g, ∀ n ≥ N_g,
          r₀ - δk ≤ Metric.gromovProduct p (u m) (v n) := by
        rcases lt_or_ge (r₀ - δk) 0 with hneg | hnn
        · exact ⟨0, fun m _ n _ ↦ hneg.le.trans (Metric.gromovProduct_nonneg p (u m) (v n))⟩
        · have hlt_L : ENNReal.ofReal (r₀ - δk) < Metric.seqPairLiminf p u v := by
            rw [hL_eq, ENNReal.ofReal_lt_ofReal_iff (by linarith)]; linarith
          obtain ⟨N_g, hN_g⟩ := Metric.exists_nat_of_lt_seqPairLiminf hlt_L
          exact ⟨N_g, fun m hm n hn ↦ (ENNReal.ofReal_le_ofReal_iff
            (Metric.gromovProduct_nonneg p (u m) (v n))).mp (hN_g m hm n hn).le⟩
      obtain ⟨N_g, hN_g⟩ := hgp_ev
      let N := max N_min (max N_c N_g)
      have hcmp := (conformalDist_gromovProduct_comparison hδ p hε0 hε (u N) (v N)).1
      rw [hN_min N (le_max_left _ _) N (le_max_left _ _),
        show (Real.exp (-ε * Metric.gromovProduct p (u N) (v N)) / ε) * (1 / 2) =
          Real.exp (-ε * Metric.gromovProduct p (u N) (v N)) / (2 * ε) by ring] at hcmp
      have hcN := (abs_le.mp (hN_c N ((le_max_left _ _).trans (le_max_right _ _))
        N ((le_max_left _ _).trans (le_max_right _ _)))).1
      have hgN := hN_g N ((le_max_right _ _).trans (le_max_right _ _))
        N ((le_max_right _ _).trans (le_max_right _ _))
      exact (div_le_div_of_nonneg_right (by linarith) hC.le).trans
        (hcmp.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
          (by positivity)))
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-ε * (r₀ - t)) / (2 * ε)) := by fun_prop
    exact le_of_tendsto_of_tendsto
      (by simpa only [sub_zero] using ((tendsto_const_nhds.sub h1_lim).div_const C))
      (by simpa only [sub_zero, Function.comp_def] using (hcont.tendsto 0).comp h1_lim)
      (Eventually.of_forall hseq_le)
  · have hseq_ge : ∀ k : ℕ, Real.exp (-ε * (r₀ + 1 / ((k : ℝ) + 1))) / (2 * ε) ≤
        C * (D + 1 / ((k : ℝ) + 1)) := fun k ↦ by
      let δk : ℝ := 1 / ((k : ℝ) + 1); have hδk : 0 < δk := by positivity
      obtain ⟨N_c, hN_c⟩ := hclose δk hδk
      let N := max N_min N_c
      have hex_pair : ∃ m ≥ N, ∃ n ≥ N, Metric.gromovProduct p (u m) (v n) < r₀ + δk := by
        by_contra hall; push Not at hall
        have hle_L := Metric.le_seqPairLiminf_of_exists
          ⟨N, fun m hm n hn ↦ ENNReal.ofReal_le_ofReal (hall m hm n hn)⟩
        rw [hL_eq, ENNReal.ofReal_le_ofReal_iff hr₀_nn] at hle_L; linarith
      obtain ⟨m, hm, n, hn, hgp_lt⟩ := hex_pair
      have hcmp := (conformalDist_gromovProduct_comparison hδ p hε0 hε (u m) (v n)).2
      rw [hN_min m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn),
        show (Real.exp (-ε * Metric.gromovProduct p (u m) (v n)) / ε) * (1 / 2) =
          Real.exp (-ε * Metric.gromovProduct p (u m) (v n)) / (2 * ε) by ring] at hcmp
      have hcmn := (abs_le.mp (hN_c m ((le_max_right _ _).trans hm)
        n ((le_max_right _ _).trans hn))).2
      exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)).trans
        (hcmp.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le))
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-ε * (r₀ + t)) / (2 * ε)) := by fun_prop
    exact le_of_tendsto_of_tendsto
      (by simpa only [add_zero, Function.comp_def] using (hcont.tendsto 0).comp h1_lim)
      (by simpa only [add_zero] using ((tendsto_const_nhds.add h1_lim).const_mul C))
      (Eventually.of_forall hseq_ge)

/-- Two-sided comparison between `thetaBoundaryDist p ε` and deformed boundary distance along
`gromovToDeformedBoundary` (holding without completeness of $X$). -/
theorem gromovToDeformedBoundary_dist_bounds {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) (ξ η : Metric.GromovBoundary p) :
    thetaBoundaryDist p ε ξ η /
        (2 * ε * deformedDistComparisonConst δ * Real.exp (2 * ε * δ)) ≤
      dist (gromovToDeformedBoundary hδ p hε0 hε ξ)
        (gromovToDeformedBoundary hδ p hε0 hε η) ∧
    dist (gromovToDeformedBoundary hδ p hε0 hε ξ)
        (gromovToDeformedBoundary hδ p hε0 hε η) ≤
      (deformedDistComparisonConst δ / ε) * thetaBoundaryDist p ε ξ η := by
  rcases eq_or_ne ξ η with rfl | hξη
  · simp
  · obtain ⟨u, hu, rfl⟩ := ξ.exists_rep; obtain ⟨v, hv, rfl⟩ := η.exists_rep
    have hne : ¬ Metric.GromovSeqEquiv p u v := fun heq ↦
      hξη ((Metric.GromovBoundary.mk_eq_mk_iff hu hv).mpr heq)
    have hεδ : ε * δ < 1 / 5 := (mul_le_mul_of_nonneg_right hε hδ.nonneg).trans_lt
      (uniformizationEps0_mul_lt_one_fifth hδ.nonneg)
    obtain ⟨hD_le_S, hS_le_D⟩ :=
      dist_gromovToDeformedBoundary_seqPairLiminf_bounds hδ p hε0 hε hu hv hne
    let ξ₀ := Metric.GromovBoundary.mk u hu; let η₀ := Metric.GromovBoundary.mk v hv
    let D := dist (gromovToDeformedBoundary hδ p hε0 hε ξ₀)
      (gromovToDeformedBoundary hδ p hε0 hε η₀)
    let S := Metric.expNegMulENNReal ε (Metric.seqPairLiminf p u v)
    let C := deformedDistComparisonConst δ; have hC : 0 < C := deformedDistComparisonConst_pos δ
    have hS_le_tau : S ≤ tauPremetric p ε (.inr p ξ₀) (.inr p η₀) := by
      rw [tauPremetric_def]
      exact Metric.expNegMulENNReal_anti hε0.le (extGromovProductInf_inr_mk_le hu hv)
    have htau_le_S : tauPremetric p ε (.inr p ξ₀) (.inr p η₀) ≤ Real.exp (2 * ε * δ) * S := by
      have hanti := Metric.expNegMulENNReal_anti hε0.le
        (seqPairLiminf_le_extGromovProductInf_inr_mk_add hδ hu hv)
      rw [Metric.expNegMulENNReal_add_ofReal ε _ (by linarith [hδ.nonneg]), ← tauPremetric_def]
        at hanti
      have hexp : Real.exp (2 * ε * δ) * Real.exp (-ε * (2 * δ)) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero; ring
      exact (le_of_eq (by rw [← mul_assoc, hexp, one_mul])).trans
        (mul_le_mul_of_nonneg_left hanti (Real.exp_nonneg _))
    have htau_theta := half_tauPremetric_inr_le_thetaBoundaryDist hδ p hε0 hεδ ξ₀ η₀
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, ?_⟩
    · have hSD : S ≤ 2 * ε * C * D := by
        have hmul := mul_le_mul_of_nonneg_left hS_le_D (by positivity : (0 : ℝ) ≤ 2 * ε)
        linarith [mul_div_cancel₀ S (by positivity : (2 * ε : ℝ) ≠ 0)]
      exact ((thetaBoundaryDist_le_tauPremetric_inr p ε ξ₀ η₀).trans htau_le_S).trans
        ((mul_le_mul_of_nonneg_left hSD (Real.exp_nonneg _)).trans_eq (by ring))
    · have hDS : D ≤ (C / (2 * ε)) * S := by
        linarith [(div_le_iff₀' hC).mp hD_le_S, show C * (S / (2 * ε)) = (C / (2 * ε)) * S by ring]
      have htau2 : tauPremetric p ε (.inr p ξ₀) (.inr p η₀) ≤ 2 * thetaBoundaryDist p ε ξ₀ η₀ := by
        linarith
      exact (hDS.trans (mul_le_mul_of_nonneg_left hS_le_tau (by positivity))).trans
        ((mul_le_mul_of_nonneg_left htau2 (by positivity)).trans_eq
          (by field_simp [hε0.ne']; ring))

/-- Canonical bijection $(\delta_\infty X, \theta_{\varepsilon, o}) \simeq (\delta_\varepsilon X,
d_\varepsilon)$ between the Gromov boundary at an arbitrary basepoint $o \in X$ and the deformed
metric boundary centered at $p \in X$. -/
@[expose] noncomputable def boundaryUniformizationEquiv {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (o p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) :
    GromovBoundaryTheta o ε ≃ DeformedMetricBoundary p ε :=
  ((GromovBoundaryTheta.equivBoundary o ε).trans
    (Metric.gromovBoundaryChangeBasepoint o p)).trans
    (gromovToDeformedBoundaryEquiv hδ p hε0 hε)

/-- Forward evaluation of `boundaryUniformizationEquiv`. -/
@[simp, grind =] theorem boundaryUniformizationEquiv_apply {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (o p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) (x : GromovBoundaryTheta o ε) :
    boundaryUniformizationEquiv hδ o p hε0 hε x =
      gromovToDeformedBoundary hδ p hε0 hε
        (Metric.gromovBoundaryChangeBasepoint o p x.toBoundary) := rfl

/-- Explicit bi-Lipschitz quasi-isometry constant between $(\delta_\infty X,
\theta_{\varepsilon, o})$ and $(\delta_\varepsilon X, d_\varepsilon)$. -/
@[expose] noncomputable def boundaryQuasiIsometryConst (δ ε dist_op : ℝ) : ℝ :=
  max 1 (deformedDistComparisonConst δ *
    Real.exp (|ε| * |dist_op| + 2 * |ε| * max δ 0) * max (1 / |ε|) (2 * |ε|))
/-- Definitional equation for `boundaryQuasiIsometryConst`. -/
theorem boundaryQuasiIsometryConst_def (δ ε dist_op : ℝ) :
    boundaryQuasiIsometryConst δ ε dist_op =
      max 1 (deformedDistComparisonConst δ *
        Real.exp (|ε| * |dist_op| + 2 * |ε| * max δ 0) * max (1 / |ε|) (2 * |ε|)) := rfl
/-- Lower bound $1 \le \mathrm{boundaryQuasiIsometryConst}\,\delta\,\varepsilon\,d$ for all
parameters. -/
theorem one_le_boundaryQuasiIsometryConst (δ ε dist_op : ℝ) :
    1 ≤ boundaryQuasiIsometryConst δ ε dist_op := le_max_left 1 _

/-- **Quantitative Natural Boundary Quasi-Isometry**: for any complete intrinsic
$\delta$-hyperbolic metric space $X$, basepoints $o, p \in X$, and
$0 < \varepsilon \le \mathrm{uniformizationEps0}\,\delta$ (which automatically satisfies
$\varepsilon < 1$ and $\varepsilon\delta < 1 / 5$), `boundaryUniformizationEquiv` is a bijective
`boundaryQuasiIsometryConst δ ε (dist o p)`-quasi-isometry between
`GromovBoundaryTheta o ε` and `DeformedMetricBoundary p ε`. -/
theorem boundary_uniformization_quasiIsometry_with {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (o p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) :
    let hεδ : ε * δ < 1 / 5 := (mul_le_mul_of_nonneg_right hε hδ.nonneg).trans_lt
      (uniformizationEps0_mul_lt_one_fifth hδ.nonneg)
    let _ : MetricSpace (GromovBoundaryTheta o ε) := metricSpaceGromovBoundaryTheta hδ o hε0 hεδ
    IsBiLipschitzQuasiIsometry (boundaryQuasiIsometryConst δ ε (dist o p))
      (boundaryUniformizationEquiv hδ o p hε0 hε) := by
  intro hεδ
  let _ : MetricSpace (GromovBoundaryTheta o ε) := metricSpaceGromovBoundaryTheta hδ o hε0 hεδ
  let A := boundaryQuasiIsometryConst δ ε (dist o p)
  have hA1 : 1 ≤ A := one_le_boundaryQuasiIsometryConst δ ε (dist o p)
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  rw [isBiLipschitzQuasiIsometry_iff]; refine ⟨hA1, fun x y ↦ ?_⟩
  rw [dist_gromovBoundaryTheta hδ o hε0 hεδ x y, boundaryUniformizationEquiv_apply,
    boundaryUniformizationEquiv_apply]
  let ξ := Metric.gromovBoundaryChangeBasepoint o p x.toBoundary
  let η := Metric.gromovBoundaryChangeBasepoint o p y.toBoundary
  obtain ⟨hlo_p, hhi_p⟩ := gromovToDeformedBoundary_dist_bounds hδ p hε0 hε ξ η
  have hcb := thetaBoundaryDist_changeBasepoint_le p o hε0.le ξ η
  simp only [ξ, η, gromovBoundaryChangeBasepoint_apply_apply] at hcb
  let C := deformedDistComparisonConst δ; have hC : 0 < C := deformedDistComparisonConst_pos δ
  have hE_ge : Real.exp (ε * dist o p + 2 * ε * δ) ≤
      Real.exp (|ε| * |dist o p| + 2 * |ε| * max δ 0) := by
    rw [abs_of_pos hε0, abs_of_nonneg dist_nonneg, max_eq_left hδ.nonneg]
  have hE1_ge : Real.exp (ε * dist o p) ≤ Real.exp (|ε| * |dist o p| + 2 * |ε| * max δ 0) := by
    rw [abs_of_pos hε0, abs_of_nonneg dist_nonneg]
    exact Real.exp_le_exp.mpr (by nlinarith [le_max_right δ 0])
  have hA_lo : 2 * ε * C * Real.exp (2 * ε * δ) * Real.exp (ε * dist o p) ≤ A := by
    dsimp only [A]; rw [boundaryQuasiIsometryConst_def,
      show 2 * ε * C * Real.exp (2 * ε * δ) * Real.exp (ε * dist o p) =
        C * Real.exp (ε * dist o p + 2 * ε * δ) * (2 * ε) by rw [Real.exp_add]; ring]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hE_ge hC.le) ?_ (by positivity)
      (mul_nonneg hC.le (Real.exp_nonneg _))).trans (le_max_right 1 _)
    rw [abs_of_pos hε0]; exact le_max_right _ _
  have hA_hi : (C / ε) * Real.exp (ε * dist o p) ≤ A := by
    dsimp only [A]; rw [boundaryQuasiIsometryConst_def,
      show (C / ε) * Real.exp (ε * dist o p) = C * Real.exp (ε * dist o p) * (1 / ε) by ring]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hE1_ge hC.le) ?_ (by positivity)
      (mul_nonneg hC.le (Real.exp_nonneg _))).trans (le_max_right 1 _)
    rw [abs_of_pos hε0]; exact le_max_left _ _
  have hp_le_theta : thetaBoundaryDist p ε ξ η ≤
      Real.exp (ε * dist o p) * thetaBoundaryDist o ε x.toBoundary y.toBoundary := by
    have hmul := mul_le_mul_of_nonneg_left hcb.1 (Real.exp_nonneg (ε * dist o p))
    rwa [← mul_assoc, ← Real.exp_add, show ε * dist o p + -ε * dist o p = 0 by ring,
      Real.exp_zero, one_mul] at hmul
  refine ⟨(div_le_iff₀ hA_pos).mpr ?_, ?_⟩
  · have hD_mul := (div_le_iff₀ (by positivity)).mp hlo_p
    exact (hcb.2.trans (mul_le_mul_of_nonneg_left hD_mul (Real.exp_nonneg _))).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hA_lo dist_nonneg))
  · exact (hhi_p.trans (mul_le_mul_of_nonneg_left hp_le_theta (by positivity))).trans
      ((le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hA_hi (thetaBoundaryDist_nonneg o ε _ _)))

/-- **Existential Natural Boundary Quasi-Isometry**: for any complete intrinsic
$\delta$-hyperbolic metric space $X$, basepoints $o, p \in X$, and
$0 < \varepsilon \le \mathrm{uniformizationEps0}\,\delta$, there exists $A \ge 1$ such that the
natural boundary bijection `boundaryUniformizationEquiv` is an $A$-quasi-isometry from
$(\delta_\infty X, \theta_{\varepsilon, o})$ onto $(\delta_\varepsilon X, d_\varepsilon)$. -/
theorem boundary_uniformization_quasiIsometry {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (o p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) :
    let hεδ : ε * δ < 1 / 5 := (mul_le_mul_of_nonneg_right hε hδ.nonneg).trans_lt
      (uniformizationEps0_mul_lt_one_fifth hδ.nonneg)
    let _ : MetricSpace (GromovBoundaryTheta o ε) := metricSpaceGromovBoundaryTheta hδ o hε0 hεδ
    ∃ A ≥ 1, IsBiLipschitzQuasiIsometry A (boundaryUniformizationEquiv hδ o p hε0 hε) := by
  intro hεδ
  let _ : MetricSpace (GromovBoundaryTheta o ε) := metricSpaceGromovBoundaryTheta hδ o hε0 hεδ
  exact ⟨_, one_le_boundaryQuasiIsometryConst δ ε (dist o p),
    boundary_uniformization_quasiIsometry_with hδ o p hε0 hε⟩

/-- Canonical boundary homeomorphism `GromovBoundaryTheta o ε ≃ₜ DeformedMetricBoundary p ε`
induced by the natural boundary quasi-isometry. -/
noncomputable def boundaryUniformizationHomeomorph {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (o p : X) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ uniformizationEps0 δ) :
    GromovBoundaryTheta o ε ≃ₜ DeformedMetricBoundary p ε := by
  let hεδ : ε * δ < 1 / 5 := (mul_le_mul_of_nonneg_right hε hδ.nonneg).trans_lt
    (uniformizationEps0_mul_lt_one_fifth hδ.nonneg)
  let _ : MetricSpace (GromovBoundaryTheta o ε) := metricSpaceGromovBoundaryTheta hδ o hε0 hεδ
  exact (boundary_uniformization_quasiIsometry_with hδ o p hε0 hε).toHomeomorphOfEquiv
    (boundaryUniformizationEquiv hδ o p hε0 hε)

end BoundaryUniformization

/-! ### 5. Joint Intended-Domain Witnesses on $\mathbb{R}$ and the Branching Tree `ThreeRayTree` -/

section IntendedDomainWitnesses

/-- Joint benchmark instantiation on $\mathbb{R}$ verifying Bonk–Heinonen–Koskela uniformization,
intrinsic uniformization, the two-sided deformed distance comparison, nontriviality of the deformed
metric boundary (`≥ 2` distinct ends), and the natural boundary quasi-isometry. -/
theorem real_uniformization_witness :
    let h0 : Metric.IsGromovHyperbolicWith 0 ℝ := Metric.isGromovHyperbolicWith_zero_real
    let ε := uniformizationEps0 0
    have hε0 : 0 < ε := uniformizationEps0_pos 0
    have hεδ : ε * 0 < 1 / 5 := uniformizationEps0_mul_lt_one_fifth le_rfl
    let _ : MetricSpace (GromovBoundaryTheta (1 : ℝ) ε) :=
      metricSpaceGromovBoundaryTheta h0 1 hε0 hεδ
    BoundedSpace (ConformalDeformation (0 : ℝ) ε) ∧
      IsUniformMetricSpace (uniformizationConst 0) (ConformalDeformation (0 : ℝ) ε) ∧
      Nontrivial (DeformedMetricBoundary (0 : ℝ) ε) ∧
      (∀ x y : ℝ,
        conformalDist (0 : ℝ) ε x y / deformedDistComparisonConst 0 ≤
            (Real.exp (-ε * Metric.gromovProduct (0 : ℝ) x y) / ε) * min (1 / 2) (ε * dist x y) ∧
          (Real.exp (-ε * Metric.gromovProduct (0 : ℝ) x y) / ε) * min (1 / 2) (ε * dist x y) ≤
            deformedDistComparisonConst 0 * conformalDist (0 : ℝ) ε x y) ∧
      IsBiLipschitzQuasiIsometry (boundaryQuasiIsometryConst 0 ε (dist (1 : ℝ) 0))
        (boundaryUniformizationEquiv h0 1 0 hε0 le_rfl) := by
  intro h0 ε hε0 hεδ
  let _ : MetricSpace (GromovBoundaryTheta (1 : ℝ) ε) :=
    metricSpaceGromovBoundaryTheta h0 1 hε0 hεδ
  have hunb : ¬ BoundedSpace ℝ := fun hbdd ↦ by
    obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp hbdd
    have h1 := hC 0 (max C 0 + 1)
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h1
    linarith [le_max_left C 0]
  obtain ⟨hbdd, hunif⟩ := bhk_uniformization h0 hunb 0 hε0 le_rfl
  have hne_ends : Metric.posInfReal ≠ Metric.negInfReal := fun heq ↦ by
    have hbm := (thetaMetametric_real_benchmark hε0).2.2
    rw [heq, thetaBoundaryDist_self] at hbm; norm_num at hbm
  have hnt : Nontrivial (DeformedMetricBoundary (0 : ℝ) ε) :=
    ⟨gromovToDeformedBoundaryEquiv h0 0 hε0 le_rfl Metric.posInfReal,
      gromovToDeformedBoundaryEquiv h0 0 hε0 le_rfl Metric.negInfReal,
      (gromovToDeformedBoundaryEquiv h0 0 hε0 le_rfl).injective.ne hne_ends⟩
  exact ⟨hbdd, hunif, hnt, conformalDist_gromovProduct_comparison h0 0 hε0 le_rfl,
    boundary_uniformization_quasiIsometry_with h0 1 0 hε0 le_rfl⟩

/-- Branching three-ray metric tree obtained by gluing three isometric rays $[0, \infty)$ at a
common root $(0, 0)$ inside the $\ell^1$ plane `WithLp 1 (ℝ × ℝ)`. -/
abbrev ThreeRayTree : Type :=
  { q : WithLp 1 (ℝ × ℝ) // 0 ≤ q.snd ∧ (q.snd = 0 ∨ q.fst = 0) }

namespace ThreeRayTree

/-- Canonical root $(0, 0)$ of `ThreeRayTree`. -/
def root : ThreeRayTree := ⟨0, le_rfl, Or.inl rfl⟩

private lemma dist_withLp_one (p q : WithLp 1 (ℝ × ℝ)) :
    dist p q = |p.fst - q.fst| + |p.snd - q.snd| := by
  rw [WithLp.prod_dist_eq_add (by simp), ENNReal.toReal_one, div_one,
    Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.dist_eq, Real.dist_eq]

/-- Explicit $\ell^1$ intrinsic tree distance formula on `ThreeRayTree`. -/
theorem dist_eq (u v : ThreeRayTree) : dist u v = |u.1.fst - v.1.fst| + |u.1.snd - v.1.snd| :=
  (Subtype.dist_eq u v).trans (dist_withLp_one u.1 v.1)

private lemma isClosed_carrier :
    IsClosed { q : WithLp 1 (ℝ × ℝ) | 0 ≤ q.snd ∧ (q.snd = 0 ∨ q.fst = 0) } := by
  have hc1 : Continuous (fun q : WithLp 1 (ℝ × ℝ) ↦ q.fst) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_withLp_one]
      linarith [abs_nonneg (p.snd - q.snd)]).continuous
  have hc2 : Continuous (fun q : WithLp 1 (ℝ × ℝ) ↦ q.snd) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_withLp_one]
      linarith [abs_nonneg (p.fst - q.fst)]).continuous
  exact (isClosed_le continuous_const hc2).inter
    ((isClosed_eq hc2 continuous_const).union (isClosed_eq hc1 continuous_const))

/-- `ThreeRayTree` is a complete metric space. -/
instance instCompleteSpace : CompleteSpace ThreeRayTree := isClosed_carrier.completeSpace_coe

private lemma ext_tree {u v : ThreeRayTree} (h1 : u.1.fst = v.1.fst) (h2 : u.1.snd = v.1.snd) :
    u = v := Subtype.ext ((WithLp.equiv 1 (ℝ × ℝ)).injective (Prod.ext h1 h2))

private noncomputable def treeSgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private noncomputable def horizVertSeg (x y t : ℝ) : ThreeRayTree :=
  ⟨WithLp.toLp 1 (if t * (|x| + y) ≤ |x| then (treeSgn x * (|x| - t * (|x| + y)), 0)
    else (0, max 0 (t * (|x| + y) - |x|))), by split_ifs <;> simp⟩

private lemma isGeodesicSegment_horizVertSeg {x y : ℝ} (hy : 0 ≤ y) :
    TauCeti.IsGeodesicSegment (horizVertSeg x y)
      ⟨WithLp.toLp 1 (x, 0), le_rfl, Or.inl rfl⟩ ⟨WithLp.toLp 1 (0, y), hy, Or.inr rfl⟩ := by
  have hD_nn : 0 ≤ |x| + y := add_nonneg (abs_nonneg x) hy
  have hσ_mul : treeSgn x * |x| = x := by
    dsimp only [treeSgn]; split_ifs with hx
    · rw [one_mul, abs_of_nonneg hx]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hx), neg_neg]
  have hσ_abs (r : ℝ) : |treeSgn x * r| = |r| := by dsimp only [treeSgn]; split_ifs <;> simp
  have hsrc : horizVertSeg x y 0 = ⟨WithLp.toLp 1 (x, 0), le_rfl, Or.inl rfl⟩ := by
    refine ext_tree ?_ ?_ <;>
      (dsimp only [horizVertSeg]; rw [ite_eq_left (by linarith [abs_nonneg x])]; simp [hσ_mul])
  have hdst : horizVertSeg x y 1 = ⟨WithLp.toLp 1 (0, y), hy, Or.inr rfl⟩ := by
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · refine ext_tree ?_ ?_ <;> (dsimp only [horizVertSeg]; rw [ite_eq_left (by linarith)]; simp)
    · refine ext_tree ?_ ?_ <;>
        (dsimp only [horizVertSeg]; rw [ite_eq_right (by linarith)]; simp [max_eq_right hy])
  have hdist_uv : dist (⟨WithLp.toLp 1 (x, 0), le_rfl, Or.inl rfl⟩ : ThreeRayTree)
      ⟨WithLp.toLp 1 (0, y), hy, Or.inr rfl⟩ = |x| + y := by rw [dist_eq]; simp [abs_of_nonneg hy]
  refine TauCeti.isGeodesicSegment_of_dist_le hsrc hdst fun s _ t _ hst ↦ ?_
  rw [hdist_uv, dist_eq]
  have hle_st : s * (|x| + y) ≤ t * (|x| + y) := mul_le_mul_of_nonneg_right hst hD_nn
  dsimp only [horizVertSeg]
  by_cases ht_le : t * (|x| + y) ≤ |x|
  · rw [ite_eq_left (hle_st.trans ht_le), ite_eq_left ht_le]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, sub_self, abs_zero, add_zero]
    rw [show treeSgn x * (|x| - s * (|x| + y)) - treeSgn x * (|x| - t * (|x| + y)) =
      treeSgn x * ((t - s) * (|x| + y)) by ring, hσ_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hst) hD_nn)]
  · push Not at ht_le; rw [ite_eq_right ht_le.not_ge]
    by_cases hs_le : s * (|x| + y) ≤ |x|
    · rw [ite_eq_left hs_le, max_eq_right (sub_nonneg.mpr ht_le.le)]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, sub_zero, zero_sub, abs_neg, hσ_abs]
      rw [abs_of_nonneg (sub_nonneg.mpr hs_le), abs_of_nonneg (sub_nonneg.mpr ht_le.le)]; linarith
    · push Not at hs_le
      rw [ite_eq_right hs_le.not_ge, max_eq_right (sub_nonneg.mpr hs_le.le),
        max_eq_right (sub_nonneg.mpr ht_le.le)]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, sub_self, abs_zero, zero_add]
      rw [show s * (|x| + y) - |x| - (t * (|x| + y) - |x|) = -((t - s) * (|x| + y)) by ring,
        abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hst) hD_nn)]

/-- `ThreeRayTree` is a geodesic metric space (`TauCeti.IsGeodesicSpace`). -/
instance instIsGeodesicSpace : TauCeti.IsGeodesicSpace ThreeRayTree where
  exists_isGeodesicSegment u v := by
    rcases u.2.2 with hu0 | hu0 <;> rcases v.2.2 with hv0 | hv0
    · refine ⟨fun t ↦ ⟨WithLp.toLp 1 ((1 - t) * u.1.fst + t * v.1.fst, 0), le_rfl, Or.inl rfl⟩,
        ext_tree (by simp) (by simp [hu0]), ext_tree (by simp) (by simp [hv0]), fun s _ t _ ↦ ?_⟩
      rw [dist_eq, dist_eq]; simp only [WithLp.toLp_fst, WithLp.toLp_snd, hu0, hv0, sub_self,
        abs_zero, add_zero]
      rw [show (1 - s) * u.1.fst + s * v.1.fst - ((1 - t) * u.1.fst + t * v.1.fst) =
        (s - t) * (v.1.fst - u.1.fst) by ring, abs_mul, abs_sub_comm u.1.fst v.1.fst]
    · rw [ext_tree (u := u) (v := ⟨WithLp.toLp 1 (u.1.fst, 0), le_rfl, Or.inl rfl⟩) rfl hu0,
        ext_tree (u := v) (v := ⟨WithLp.toLp 1 (0, v.1.snd), v.2.1, Or.inr rfl⟩) hv0 rfl]
      exact ⟨_, isGeodesicSegment_horizVertSeg v.2.1⟩
    · rw [ext_tree (u := u) (v := ⟨WithLp.toLp 1 (0, u.1.snd), u.2.1, Or.inr rfl⟩) hu0 rfl,
        ext_tree (u := v) (v := ⟨WithLp.toLp 1 (v.1.fst, 0), le_rfl, Or.inl rfl⟩) rfl hv0]
      exact ⟨_, (isGeodesicSegment_horizVertSeg u.2.1).reverse⟩
    · refine ⟨fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then
        ⟨WithLp.toLp 1 (0, (1 - t) * u.1.snd + t * v.1.snd),
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) u.2.1) (mul_nonneg ht.1 v.2.1),
          Or.inr rfl⟩ else u, ?_, ?_, fun s hs t ht ↦ ?_⟩
      · rw [dite_eq_left ⟨le_rfl, zero_le_one⟩]; exact ext_tree hu0.symm (by simp)
      · rw [dite_eq_left ⟨zero_le_one, le_rfl⟩]; exact ext_tree hv0.symm (by simp)
      · rw [dite_eq_left hs, dite_eq_left ht, dist_eq, dist_eq]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, hu0, hv0, sub_self, abs_zero, zero_add]
        rw [show (1 - s) * u.1.snd + s * v.1.snd - ((1 - t) * u.1.snd + t * v.1.snd) =
          (s - t) * (v.1.snd - u.1.snd) by ring, abs_mul, abs_sub_comm u.1.snd v.1.snd]

private noncomputable def sameSignMin (a b : ℝ) : ℝ := if 0 ≤ a * b then min |a| |b| else 0

private lemma sameSignMin_nonneg (a b : ℝ) : 0 ≤ sameSignMin a b := by
  dsimp only [sameSignMin]; split_ifs <;> positivity

private lemma two_mul_sameSignMin (a b : ℝ) : 2 * sameSignMin a b = |a| + |b| - |a - b| := by
  dsimp only [sameSignMin]
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [ite_eq_left (mul_nonneg ha hb), abs_of_nonneg ha, abs_of_nonneg hb]
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · rw [ite_eq_right (mul_neg_of_pos_of_neg ha_pos hb).not_ge, abs_of_pos ha_pos,
        abs_of_neg hb, abs_of_pos (by linarith)]; ring
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · rw [ite_eq_right (mul_neg_of_neg_of_pos ha hb_pos).not_ge, abs_of_neg ha,
        abs_of_pos hb_pos, abs_sub_comm, abs_of_pos (by linarith)]; ring
  · rw [ite_eq_left (mul_nonneg_of_nonpos_of_nonpos ha.le hb.le), abs_of_neg ha, abs_of_neg hb]
    rcases le_total (-a) (-b) with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right h, abs_sub_comm, abs_of_nonneg (by linarith)]; ring

private lemma min_sameSignMin_le (a b c : ℝ) :
    min (sameSignMin a b) (sameSignMin b c) ≤ sameSignMin a c := by
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [show sameSignMin a 0 = 0 by simp [sameSignMin]]
    exact (min_le_left _ _).trans (sameSignMin_nonneg a c)
  · by_cases hab : 0 ≤ a * b
    · by_cases hbc : 0 ≤ b * c
      · have hac : 0 ≤ a * c := nonneg_of_mul_nonneg_left
          ((mul_nonneg hab hbc).trans_eq (by ring : (a * b) * (b * c) = (a * c) * (b ^ 2)))
          (sq_pos_of_ne_zero hb0)
        dsimp only [sameSignMin]; rw [ite_eq_left hab, ite_eq_left hbc, ite_eq_left hac]
        exact le_min ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_right _ _).trans (min_le_right _ _))
      · dsimp only [sameSignMin]; rw [ite_eq_right hbc]
        exact (min_le_right _ _).trans (sameSignMin_nonneg a c)
    · dsimp only [sameSignMin]; rw [ite_eq_right hab]
      exact (min_le_left _ _).trans (sameSignMin_nonneg a c)

private lemma gromovProduct_root_eq (u v : ThreeRayTree) :
    Metric.gromovProduct root u v = sameSignMin u.1.fst v.1.fst + sameSignMin u.1.snd v.1.snd := by
  have heq := Metric.gromovProduct_eq root u v
  have hdu : dist root u = |u.1.fst| + |u.1.snd| := by rw [dist_eq]; simp [root]
  have hdv : dist root v = |v.1.fst| + |v.1.snd| := by rw [dist_eq]; simp [root]
  rw [hdu, hdv, dist_eq] at heq
  linarith [two_mul_sameSignMin u.1.fst v.1.fst, two_mul_sameSignMin u.1.snd v.1.snd]

/-- `ThreeRayTree` is $0$-hyperbolic in the sense of Gromov. -/
theorem isGromovHyperbolicWith_zero : Metric.IsGromovHyperbolicWith 0 ThreeRayTree := by
  have h2 := Metric.IsGromovHyperbolicWith.of_basepoint (δ := 0) le_rfl root fun x y z ↦ by
    rw [sub_zero, gromovProduct_root_eq, gromovProduct_root_eq, gromovProduct_root_eq]
    rcases y.2.2 with hy0 | hy0
    · rw [show sameSignMin x.1.snd y.1.snd = 0 by simp [sameSignMin, hy0],
        show sameSignMin y.1.snd z.1.snd = 0 by simp [sameSignMin, hy0], add_zero, add_zero]
      exact (min_sameSignMin_le x.1.fst y.1.fst z.1.fst).trans
        (le_add_of_nonneg_right (sameSignMin_nonneg _ _))
    · rw [show sameSignMin x.1.fst y.1.fst = 0 by simp [sameSignMin, hy0],
        show sameSignMin y.1.fst z.1.fst = 0 by simp [sameSignMin, hy0], zero_add, zero_add]
      exact (min_sameSignMin_le x.1.snd y.1.snd z.1.snd).trans
        (le_add_of_nonneg_left (sameSignMin_nonneg _ _))
  simpa only [mul_zero] using h2

/-- Qualitative `Metric.IsGromovHyperbolic` instance on `ThreeRayTree`. -/
instance instIsGromovHyperbolic : Metric.IsGromovHyperbolic ThreeRayTree :=
  isGromovHyperbolicWith_zero.isGromovHyperbolic

private lemma isGromovSeq_of_gromovProduct_eq_min {u : ℕ → ThreeRayTree}
    (h : ∀ m n : ℕ, Metric.gromovProduct root (u m) (u n) = min (m : ℝ) (n : ℝ)) :
    Metric.IsGromovSeq root u := fun M ↦
  let ⟨N, hN⟩ := exists_nat_ge M
  ⟨N, fun m hm n hn ↦ (le_min (hN.trans (Nat.cast_le.mpr hm))
    (hN.trans (Nat.cast_le.mpr hn))).trans_eq (h m n).symm⟩

end ThreeRayTree

/-- Joint intended-domain instantiation on the complete geodesic $0$-hyperbolic branching tree
`ThreeRayTree`: its Gromov boundary and conformally deformed metric boundary each contain at least
three pairwise distinct points, `ConformalDeformation ThreeRayTree.root ε` is bounded and uniform,
and `boundaryUniformizationEquiv` is a bijective bi-Lipschitz quasi-isometry. -/
theorem threeRayTree_uniformization_witness :
    let h0 := ThreeRayTree.isGromovHyperbolicWith_zero
    let o := ThreeRayTree.root; let ε := uniformizationEps0 0
    have hε0 : 0 < ε := uniformizationEps0_pos 0
    have hεδ : ε * 0 < 1 / 5 := uniformizationEps0_mul_lt_one_fifth le_rfl
    let _ : MetricSpace (GromovBoundaryTheta o ε) := metricSpaceGromovBoundaryTheta h0 o hε0 hεδ
    (∃ ξ₁ ξ₂ ξ₃ : Metric.GromovBoundary o, ξ₁ ≠ ξ₂ ∧ ξ₁ ≠ ξ₃ ∧ ξ₂ ≠ ξ₃) ∧
      (∃ z₁ z₂ z₃ : DeformedMetricBoundary o ε, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃) ∧
      BoundedSpace (ConformalDeformation o ε) ∧
      IsUniformMetricSpace (uniformizationConst 0) (ConformalDeformation o ε) ∧
      IsBiLipschitzQuasiIsometry (boundaryQuasiIsometryConst 0 ε 0)
        (boundaryUniformizationEquiv h0 o o hε0 le_rfl) := by
  intro h0 o ε hε0 hεδ
  let _ : MetricSpace (GromovBoundaryTheta o ε) := metricSpaceGromovBoundaryTheta h0 o hε0 hεδ
  let u₁ : ℕ → ThreeRayTree := fun n ↦ ⟨WithLp.toLp 1 ((n : ℝ), 0), le_rfl, Or.inl rfl⟩
  let u₂ : ℕ → ThreeRayTree := fun n ↦ ⟨WithLp.toLp 1 (-(n : ℝ), 0), le_rfl, Or.inl rfl⟩
  let u₃ : ℕ → ThreeRayTree := fun n ↦ ⟨WithLp.toLp 1 (0, (n : ℝ)), Nat.cast_nonneg n, Or.inr rfl⟩
  have hu₁ := ThreeRayTree.isGromovSeq_of_gromovProduct_eq_min (u := u₁) fun m n ↦ by
    rw [ThreeRayTree.gromovProduct_root_eq]
    simp [u₁, ThreeRayTree.sameSignMin, mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (Nat.cast_nonneg (α := ℝ) n), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hu₂ := ThreeRayTree.isGromovSeq_of_gromovProduct_eq_min (u := u₂) fun m n ↦ by
    rw [ThreeRayTree.gromovProduct_root_eq]; simp only [u₂, WithLp.toLp_fst, WithLp.toLp_snd]
    have hnn : 0 ≤ -(m : ℝ) * -(n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    rw [ThreeRayTree.sameSignMin, ite_eq_left hnn, ThreeRayTree.sameSignMin,
      ite_eq_left (by norm_num)]
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hu₃ := ThreeRayTree.isGromovSeq_of_gromovProduct_eq_min (u := u₃) fun m n ↦ by
    rw [ThreeRayTree.gromovProduct_root_eq]
    simp [u₃, ThreeRayTree.sameSignMin, mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (Nat.cast_nonneg (α := ℝ) n), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  let ξ₁ := Metric.GromovBoundary.mk u₁ hu₁; let ξ₂ := Metric.GromovBoundary.mk u₂ hu₂
  let ξ₃ := Metric.GromovBoundary.mk u₃ hu₃
  have h12 : ξ₁ ≠ ξ₂ := fun heq ↦ by
    obtain ⟨N, hN⟩ := ((Metric.GromovBoundary.mk_eq_mk_iff hu₁ hu₂).mp heq) 1
    have hp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hneg : ¬ 0 ≤ ((N + 1 : ℕ) : ℝ) * -((N + 1 : ℕ) : ℝ) := by nlinarith
    have h0' : Metric.gromovProduct o (u₁ (N + 1)) (u₂ (N + 1)) = 0 := by
      rw [ThreeRayTree.gromovProduct_root_eq]; simp only [u₁, u₂, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [ThreeRayTree.sameSignMin, ite_eq_right hneg, ThreeRayTree.sameSignMin,
        ite_eq_left (by norm_num)]
      simp
    linarith [hN (N + 1) (Nat.le_succ N) (N + 1) (Nat.le_succ N)]
  have h13 : ξ₁ ≠ ξ₃ := fun heq ↦ by
    obtain ⟨N, hN⟩ := ((Metric.GromovBoundary.mk_eq_mk_iff hu₁ hu₃).mp heq) 1
    have h0' : Metric.gromovProduct o (u₁ N) (u₃ N) = 0 := by
      rw [ThreeRayTree.gromovProduct_root_eq]; simp [u₁, u₃, ThreeRayTree.sameSignMin]
    linarith [hN N le_rfl N le_rfl]
  have h23 : ξ₂ ≠ ξ₃ := fun heq ↦ by
    obtain ⟨N, hN⟩ := ((Metric.GromovBoundary.mk_eq_mk_iff hu₂ hu₃).mp heq) 1
    have h0' : Metric.gromovProduct o (u₂ N) (u₃ N) = 0 := by
      rw [ThreeRayTree.gromovProduct_root_eq]; simp [u₂, u₃, ThreeRayTree.sameSignMin]
    linarith [hN N le_rfl N le_rfl]
  let e := gromovToDeformedBoundaryEquiv h0 o hε0 le_rfl
  obtain ⟨hbdd, hunif⟩ := uniformization_of_intrinsic_hyperbolic_with h0 o ⟨ξ₁⟩ hε0 le_rfl
  have hqi := boundary_uniformization_quasiIsometry_with h0 o o hε0 le_rfl; rw [dist_self] at hqi
  exact ⟨⟨ξ₁, ξ₂, ξ₃, h12, h13, h23⟩,
    ⟨e ξ₁, e ξ₂, e ξ₃, e.injective.ne h12, e.injective.ne h13, e.injective.ne h23⟩,
    hbdd, hunif, hqi⟩

end IntendedDomainWitnesses

end Papers.arxiv_2411_00906
