module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain,
   "Pre-Schwarzian and Schwarzian norm Estimates for class of Ozaki Close-to-Convex functions",
   arXiv:2412.18284, https://arxiv.org/abs/2412.18284v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Papers.arxiv_2412_18284.PreSchwarzian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Harmonic Pre-Schwarzian Norm Estimates for the Ozaki–Umezawa Class

This module formalizes the planar harmonic mapping foundations (Section 1.2) and the sharp
harmonic pre-Schwarzian norm theorem for sense-preserving harmonic mappings with analytic part in
the Ozaki–Umezawa class $\mathcal{G}(\beta)$ (Section 3) of Ahamed and Hossain
(`arXiv:2412.18284`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_18284.harmonicMap`,
  `Papers.arxiv_2412_18284.IsNormalizedSensePreservingHarmonic`,
  `Papers.arxiv_2412_18284.secondComplexDilatation`,
  `Papers.arxiv_2412_18284.coanalyticOfDilatation`: canonical planar harmonic decomposition
  $f = h + \overline{g}$ on `Metric.ball (0 : ℂ) 1`, sense-preserving normalization, Lewy local
  injectivity, second complex dilatation $\omega = g' / h'$, and path-integral co-analytic recovery.
* `Papers.arxiv_2412_18284.harmonicPreSchwarzian`,
  `Papers.arxiv_2412_18284.harmonicSchwarzian`,
  `Papers.arxiv_2412_18284.harmonicPreSchwarzianNorm`: Hernández–Martín harmonic pre-Schwarzian
  $P_f = (\log J_f)_z$ and Schwarzian $S_f = (P_f)_z - \frac{1}{2} P_f^2$, Wirtinger logarithmic
  Jacobian differential identities, and hyperbolic pre-Schwarzian norm.
* `Papers.arxiv_2412_18284.IsOzakiUmezawaAnalytic`,
  `Papers.arxiv_2412_18284.ozakiUmezawaExtremalAnalytic`,
  `Papers.arxiv_2412_18284.exists_isOzakiUmezawaAnalytic_not_isSchlicht_of_one_lt`: the analytic
  Ozaki–Umezawa class $\mathcal{G}(\beta)$, automatic local univalence, subordination, pointwise
  pre-Schwarzian estimate, and non-univalence on the unit disk for every $\beta > 1$.
* `Papers.arxiv_2412_18284.IsHarmonicOzakiUmezawa`,
  `Papers.arxiv_2412_18284.IsHarmonicOzakiUmezawa.harmonicPreSchwarzianNorm_le`,
  `Papers.arxiv_2412_18284.ozakiUmezawaExtremalCoanalytic`,
  `Papers.arxiv_2412_18284.harmonicPreSchwarzianNorm_ozakiUmezawaExtremal`,
  `Papers.arxiv_2412_18284.isGreatest_harmonicPreSchwarzianNorm_isHarmonicOzakiUmezawa`: sharp
  upper bound $\|P_f\| \le 2\beta + 1$, exact attainment, limit as $t \to 1^-$, and class maximum.

## Source correspondence

In `main.tex`:
* Section 1.2 (lines 160–181): `harmonicMap`, `IsNormalizedSensePreservingHarmonic`,
  `IsNormalizedSensePreservingHarmonic.exists_mem_nhds_injOn`, `secondComplexDilatation`,
  `coanalyticOfDilatation`, `exists_coanalytic_of_dilatation`, `harmonicPreSchwarzian`,
  `IsNormalizedSensePreservingHarmonic.planarWirtingerDeriv_log_complexJacobian`,
  `harmonicSchwarzian`,
  `IsNormalizedSensePreservingHarmonic.harmonicSchwarzian_eq_planarWirtingerDeriv_sub`,
  `IsNormalizedSensePreservingHarmonic.harmonicSchwarzian_eq_log_complexJacobian`,
  `harmonicPreSchwarzianNormENNReal`, `harmonicPreSchwarzianNorm`,
  `HasFiniteHarmonicPreSchwarzianNorm`, `IsHarmonicPreSchwarzianBoundedBy`.
* Section 3, class $\mathcal{G}(\beta)$ and non-univalence for $\beta > 1$ (lines 500–506):
  `IsOzakiUmezawaAnalytic`, `IsOzakiUmezawaAnalytic.isLocallyUnivalent`,
  `ozakiUmezawaExtremalAnalytic`, `isOzakiUmezawaAnalytic_ozakiUmezawaExtremalAnalytic`,
  `not_injOn_ozakiUmezawaExtremalAnalytic_of_one_lt`,
  `exists_isOzakiUmezawaAnalytic_not_isSchlicht_of_one_lt`.
* Section 3, subordination and equation `(3.1)` (lines 511–518):
  `IsOzakiUmezawaAnalytic.isSubordinate`, `isOzakiUmezawaAnalytic_iff_isSubordinate`,
  `IsOzakiUmezawaAnalytic.norm_preSchwarzian_le`,
  `preSchwarzianNorm_ozakiUmezawaExtremalAnalytic`.
* Section 3, Theorem 3.1 and sharpness (lines 507–564): `IsHarmonicOzakiUmezawa`,
  `IsHarmonicOzakiUmezawa.one_sub_norm_sq_mul_norm_harmonicPreSchwarzian_le_add_norm_dilatation`,
  `IsHarmonicOzakiUmezawa.harmonicPreSchwarzianNorm_le`, `ozakiUmezawaExtremalDilatation`,
  `ozakiUmezawaExtremalCoanalytic`, `isHarmonicOzakiUmezawa_ozakiUmezawaExtremal`,
  `harmonicPreSchwarzianNorm_ozakiUmezawaExtremal`,
  `exists_isHarmonicOzakiUmezawa_harmonicPreSchwarzianNorm_eq`,
  `tendsto_harmonicPreSchwarzianNorm_ozakiUmezawaExtremal_nhdsLT_one`,
  `isGreatest_harmonicPreSchwarzianNorm_isHarmonicOzakiUmezawa`,
  `sSup_harmonicPreSchwarzianNorm_isHarmonicOzakiUmezawa`.

## Formalization Notes

In introductory background prose (Section 1.2, line 174), the displayed summary of
Hernández–Martín's harmonic Schwarzian omits the exponent $2$ on $((\log J_f)_z)^2$ and the prime
on $\omega'$ inside $\frac{h''}{h'}\omega' - \omega''$; `harmonicSchwarzian` formalizes the exact
Hernández–Martín formula $S_f = (P_f)_z - \frac{1}{2} P_f^2$. In the sharpness proof of
Theorem 3.1 (lines 525, 534, 538, 563), minor typographical slips appear in intermediate displays
(an undefined $\alpha$ in the piecewise range of $t$, a missing prime on $\omega_t'$ on line 534,
a dropped minus sign in $h_1''(z)/h_1'(z) = -\beta/(1 - z)$ on line 538, and $\lambda$ for $\beta$
on line 563), while Theorem 3.1 itself and the paper's extremal family hold unconditionally and
attain $\|P_{f_t}\| = 2\beta + 1$.
-/

@[expose] public section

namespace Papers.arxiv_2412_18284

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology

/-! ### Planar harmonic mappings, dilatation, and canonical co-analytic recovery -/

section HarmonicFoundations

/-- The planar harmonic mapping $f(z) = h(z) + \overline{g(z)}$. -/
def harmonicMap (h g : ℂ → ℂ) (z : ℂ) : ℂ := h z + conj (g z)
/-- Function-level unfolding of `harmonicMap`. -/
theorem harmonicMap_def (h g : ℂ → ℂ) : harmonicMap h g = fun z ↦ h z + conj (g z) := rfl
/-- Pointwise evaluation of `harmonicMap`. -/
@[simp, grind =]
theorem harmonicMap_apply (h g : ℂ → ℂ) (z : ℂ) : harmonicMap h g z = h z + conj (g z) := rfl
/-- When `g = 0`, `harmonicMap h 0` reduces pointwise to `h`. -/
theorem harmonicMap_zero_right (h : ℂ → ℂ) (z : ℂ) : harmonicMap h 0 z = h z := by
  simp [harmonicMap_apply]
/-- Normalized sense-preserving planar harmonic mappings $f = h + \overline{g}$ on
`Metric.ball (0 : ℂ) 1`: $h \in \mathcal{A}$, $g$ holomorphic on $B(0, 1)$ with $g(0) = 0$, and
$f$ sense-preserving on $B(0, 1)$. -/
def IsNormalizedSensePreservingHarmonic (h g : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic h ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 0 ∧
    Complex.IsSensePreservingOn (harmonicMap h g) (Metric.ball 0 1)
/-- Definitional formula for `IsNormalizedSensePreservingHarmonic`. -/
theorem isNormalizedSensePreservingHarmonic_def (h g : ℂ → ℂ) :
    IsNormalizedSensePreservingHarmonic h g ↔
      Complex.IsNormalizedAnalytic h ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 0 ∧
        Complex.IsSensePreservingOn (harmonicMap h g) (Metric.ball 0 1) := Iff.rfl
/-- Definitional characterization of `IsNormalizedSensePreservingHarmonic`. -/
@[simp, grind =]
theorem isNormalizedSensePreservingHarmonic_iff {h g : ℂ → ℂ} :
    IsNormalizedSensePreservingHarmonic h g ↔
      Complex.IsNormalizedAnalytic h ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 0 ∧
        Complex.IsSensePreservingOn (harmonicMap h g) (Metric.ball 0 1) := Iff.rfl
/-- Analytic-part projection `h ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedSensePreservingHarmonic.isNormalizedAnalytic_left {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) : Complex.IsNormalizedAnalytic h := hf.1
/-- Holomorphicity of `g` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.differentiableOn_right {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) : DifferentiableOn ℂ g (Metric.ball 0 1) :=
  hf.2.1
/-- Origin normalization `g 0 = 0`. -/
theorem IsNormalizedSensePreservingHarmonic.map_zero_right {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) : g 0 = 0 := hf.2.2.1
/-- Sense-preserving projection on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.isSensePreservingOn {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) :
    Complex.IsSensePreservingOn (harmonicMap h g) (Metric.ball 0 1) := hf.2.2.2
/-- Characterization of `IsNormalizedSensePreservingHarmonic` via `‖deriv g z‖ < ‖deriv h z‖`. -/
theorem isNormalizedSensePreservingHarmonic_iff_norm_deriv_lt {h g : ℂ → ℂ} :
    IsNormalizedSensePreservingHarmonic h g ↔
      Complex.IsNormalizedAnalytic h ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖ := by
  rw [isNormalizedSensePreservingHarmonic_iff]
  refine and_congr_right fun hh ↦ and_congr_right fun hg ↦ and_congr_right fun _ ↦ ?_
  exact Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
    (fun z hz ↦ hg.differentiableAt (isOpen_ball.mem_nhds hz))
/-- Strict derivative domination `‖deriv g z‖ < ‖deriv h z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.norm_deriv_lt {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv g z‖ < ‖deriv h z‖ :=
  (isNormalizedSensePreservingHarmonic_iff_norm_deriv_lt.mp hf).2.2.2 z hz
/-- Nonvanishing of `deriv h` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.deriv_left_ne_zero {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv h z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg (deriv g z)).trans_lt (hf.norm_deriv_lt hz))
/-- The analytic part `h` of a normalized sense-preserving harmonic mapping is locally univalent. -/
theorem IsNormalizedSensePreservingHarmonic.isLocallyUnivalent_left {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) : Complex.IsLocallyUnivalent h :=
  ⟨hf.1.differentiableOn, fun _ hz ↦ hf.deriv_left_ne_zero hz⟩
/-- Harmonicity of `harmonicMap h g` on neighborhoods of `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.harmonicOnNhd {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) :
    HarmonicOnNhd (harmonicMap h g) (Metric.ball 0 1) :=
  Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
    (hf.1.differentiableOn.analyticOnNhd isOpen_ball)
    (hf.differentiableOn_right.analyticOnNhd isOpen_ball)
/-- Strict positivity of `Complex.complexJacobian (harmonicMap h g)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.complexJacobian_pos {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < Complex.complexJacobian (harmonicMap h g) z :=
  Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hf.isSensePreservingOn z hz
/-- Lewy sufficiency: at every `z ∈ Metric.ball (0 : ℂ) 1`, `harmonicMap h g` is injective on an
open neighborhood of `z`. -/
theorem IsNormalizedSensePreservingHarmonic.exists_mem_nhds_injOn {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∃ U ∈ 𝓝 z, IsOpen U ∧ Set.InjOn (harmonicMap h g) U :=
  Complex.exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero (hf.harmonicOnNhd z hz)
    (hf.complexJacobian_pos hz).ne'
/-- With zero co-analytic part, `IsNormalizedSensePreservingHarmonic h 0` holds iff `h` is
normalized analytic and locally univalent. -/
theorem isNormalizedSensePreservingHarmonic_zero_right {h : ℂ → ℂ} :
    IsNormalizedSensePreservingHarmonic h 0 ↔
      Complex.IsNormalizedAnalytic h ∧ Complex.IsLocallyUnivalent h := by
  rw [isNormalizedSensePreservingHarmonic_iff_norm_deriv_lt, Complex.isLocallyUnivalent_iff]
  exact ⟨fun ⟨hh, _, _, hlt⟩ ↦ ⟨hh, hh.differentiableOn, fun z hz ↦
      norm_pos_iff.mp (by simpa using hlt z hz)⟩,
    fun ⟨hh, _, hne⟩ ↦ ⟨hh, differentiableOn_const 0, rfl, fun z hz ↦
      by simpa using norm_pos_iff.mpr (hne z hz)⟩⟩
/-- Positive witness: `(id, 0)` is a normalized sense-preserving harmonic mapping. -/
theorem isNormalizedSensePreservingHarmonic_id_zero :
    IsNormalizedSensePreservingHarmonic id 0 :=
  isNormalizedSensePreservingHarmonic_zero_right.mpr
    ⟨Complex.isNormalizedAnalytic_id, Complex.isLocallyUnivalent_id⟩
/-- Negative witness: `(id, id)` is not sense-preserving. -/
theorem not_isNormalizedSensePreservingHarmonic_id_id :
    ¬ IsNormalizedSensePreservingHarmonic id id := fun hf ↦ by
  simpa using hf.norm_deriv_lt (mem_ball_self one_pos)
/-- The second complex dilatation $\omega(z) = g'(z) / h'(z)$ of $f = h + \overline{g}$. -/
noncomputable def secondComplexDilatation (h g : ℂ → ℂ) (z : ℂ) : ℂ := deriv g z / deriv h z
/-- Function-level unfolding of `secondComplexDilatation`. -/
theorem secondComplexDilatation_def (h g : ℂ → ℂ) :
    secondComplexDilatation h g = fun z ↦ deriv g z / deriv h z := rfl
/-- Pointwise evaluation of `secondComplexDilatation`. -/
@[simp, grind =]
theorem secondComplexDilatation_apply (h g : ℂ → ℂ) (z : ℂ) :
    secondComplexDilatation h g z = deriv g z / deriv h z := rfl
/-- When `g = 0`, `secondComplexDilatation h 0` vanishes identically. -/
theorem secondComplexDilatation_zero_right (h : ℂ → ℂ) (z : ℂ) :
    secondComplexDilatation h 0 z = 0 := by
  simp [secondComplexDilatation_apply, show deriv (0 : ℂ → ℂ) z = 0 from deriv_const z (0 : ℂ)]
/-- Holomorphicity of `secondComplexDilatation h g` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.differentiableOn_secondComplexDilatation {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) :
    DifferentiableOn ℂ (secondComplexDilatation h g) (Metric.ball 0 1) :=
  (hf.differentiableOn_right.deriv isOpen_ball).div
    (hf.1.differentiableOn.deriv isOpen_ball) fun _ hz ↦ hf.deriv_left_ne_zero hz
/-- Strict unit-disk bound `‖secondComplexDilatation h g z‖ < 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.norm_secondComplexDilatation_lt_one {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖secondComplexDilatation h g z‖ < 1 := by
  rw [secondComplexDilatation_apply, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (hf.deriv_left_ne_zero hz))).mpr (hf.norm_deriv_lt hz)
/-- `secondComplexDilatation h g` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem IsNormalizedSensePreservingHarmonic.mapsTo_secondComplexDilatation {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) :
    MapsTo (secondComplexDilatation h g) (Metric.ball 0 1) (Metric.ball 0 1) :=
  fun _ hz ↦ mem_ball_zero_iff.mpr (hf.norm_secondComplexDilatation_lt_one hz)
/-- Jacobian factorization `J_f(z) = ‖deriv h z‖ ^ 2 * (1 - ‖secondComplexDilatation h g z‖ ^ 2)`.
-/
theorem IsNormalizedSensePreservingHarmonic.complexJacobian_eq_mul_one_sub_norm_sq {h g : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic h g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.complexJacobian (harmonicMap h g) z =
      ‖deriv h z‖ ^ 2 * (1 - ‖secondComplexDilatation h g z‖ ^ 2) := by
  have hh_at := hf.1.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have hg_at := hf.differentiableOn_right.differentiableAt (isOpen_ball.mem_nhds hz)
  have hne : ‖deriv h z‖ ≠ 0 := norm_ne_zero_iff.mpr (hf.deriv_left_ne_zero hz)
  rw [harmonicMap_def, Complex.complexJacobian_add_conj hh_at hg_at, secondComplexDilatation_apply,
    norm_div, div_pow]
  field_simp [hne]
/-- Radial path-integral construction $g(z) = \int_0^1 z h'(s z) \omega(s z)\,ds$ recovering the
unique normalized co-analytic part `g` (`g 0 = 0`) with dilatation `ω` relative to `h`. -/
noncomputable def coanalyticOfDilatation (h ω : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, z * deriv h ((s : ℂ) * z) * ω ((s : ℂ) * z)
/-- Function-level unfolding of `coanalyticOfDilatation`. -/
theorem coanalyticOfDilatation_def (h ω : ℂ → ℂ) :
    coanalyticOfDilatation h ω =
      fun z ↦ ∫ s in (0 : ℝ)..1, z * deriv h ((s : ℂ) * z) * ω ((s : ℂ) * z) := rfl
/-- Pointwise evaluation of `coanalyticOfDilatation`. -/
@[simp, grind =]
theorem coanalyticOfDilatation_apply (h ω : ℂ → ℂ) (z : ℂ) :
    coanalyticOfDilatation h ω z =
      ∫ s in (0 : ℝ)..1, z * deriv h ((s : ℂ) * z) * ω ((s : ℂ) * z) := rfl
/-- `coanalyticOfDilatation h ω` vanishes at `0`. -/
theorem coanalyticOfDilatation_map_zero (h ω : ℂ → ℂ) : coanalyticOfDilatation h ω 0 = 0 := by
  simp [coanalyticOfDilatation_apply]
/-- Holomorphic differentiation of `coanalyticOfDilatation h ω` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_coanalyticOfDilatation {h ω : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hω : DifferentiableOn ℂ ω (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (coanalyticOfDilatation h ω) (deriv h z * ω z) z := by
  let F : ℂ → ℂ := fun w ↦ deriv h w * ω w
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) := (hh.deriv isOpen_ball).mul hω
  obtain ⟨G, hG⟩ := hF.isExactOn_ball
  have heq : EqOn (coanalyticOfDilatation h ω) (fun w ↦ G w - G 0) (Metric.ball 0 1) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hmem : ∀ s ∈ uIcc (0 : ℝ) 1, (s : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt hw1
    have hstep : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ G ((t : ℂ) * w))
        (w * deriv h ((s : ℂ) * w) * ω ((s : ℂ) * w)) s := fun s hs ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w s := by
        simpa using ((hasDerivAt_id s).ofReal_comp).mul_const w
      refine ((hG _ (hmem s hs)).scomp s hlin).congr_deriv ?_
      dsimp only [F]; rw [smul_eq_mul]; ring
    have hcont : ContinuousOn (fun s : ℝ ↦ w * deriv h ((s : ℂ) * w) * ω ((s : ℂ) * w))
        (uIcc 0 1) := by
      have hc := (continuousOn_const (c := w)).mul
        (hF.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmem)
      exact hc.congr fun s _ ↦ by simp only [Pi.mul_apply, Function.comp_apply, F]; ring
    simpa [coanalyticOfDilatation_apply] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hstep hcont.intervalIntegrable
  exact ((hG z hz).sub_const (G 0)).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))
/-- `coanalyticOfDilatation h ω` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_coanalyticOfDilatation {h ω : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hω : DifferentiableOn ℂ ω (Metric.ball 0 1)) :
    DifferentiableOn ℂ (coanalyticOfDilatation h ω) (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_coanalyticOfDilatation hh hω hz).differentiableAt.differentiableWithinAt
/-- Derivative formula `deriv (coanalyticOfDilatation h ω) z = deriv h z * ω z` on the unit disk. -/
theorem deriv_coanalyticOfDilatation {h ω : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hω : DifferentiableOn ℂ ω (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (coanalyticOfDilatation h ω) z = deriv h z * ω z :=
  (hasDerivAt_coanalyticOfDilatation hh hω hz).deriv
/-- The second complex dilatation of `(h, coanalyticOfDilatation h ω)` equals `ω` on the unit disk.
-/
theorem secondComplexDilatation_coanalyticOfDilatation {h ω : ℂ → ℂ}
    (hh : Complex.IsLocallyUnivalent h) (hω : DifferentiableOn ℂ ω (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    secondComplexDilatation h (coanalyticOfDilatation h ω) z = ω z := by
  rw [secondComplexDilatation_apply, deriv_coanalyticOfDilatation hh.differentiableOn hω hz,
    mul_div_cancel_left₀ _ (hh.deriv_ne_zero hz)]
/-- Given normalized locally univalent `h` and a holomorphic self-map `ω` of `Metric.ball 0 1`,
`(h, coanalyticOfDilatation h ω)` is a normalized sense-preserving harmonic mapping. -/
theorem isNormalizedSensePreservingHarmonic_coanalyticOfDilatation {h ω : ℂ → ℂ}
    (hh : Complex.IsNormalizedAnalytic h) (hlu : Complex.IsLocallyUnivalent h)
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hmaps : MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1)) :
    IsNormalizedSensePreservingHarmonic h (coanalyticOfDilatation h ω) := by
  rw [isNormalizedSensePreservingHarmonic_iff_norm_deriv_lt]
  refine ⟨hh, differentiableOn_coanalyticOfDilatation hh.differentiableOn hω,
    coanalyticOfDilatation_map_zero h ω, fun z hz ↦ ?_⟩
  rw [deriv_coanalyticOfDilatation hh.differentiableOn hω hz, norm_mul]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (hlu.deriv_ne_zero hz))
    (mem_ball_zero_iff.mp (hmaps hz))
/-- Converse realization of prescribed dilatation `ω` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_coanalytic_of_dilatation {h ω : ℂ → ℂ}
    (hh : Complex.IsNormalizedAnalytic h) (hlu : Complex.IsLocallyUnivalent h)
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hmaps : MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1)) :
    ∃ g : ℂ → ℂ, IsNormalizedSensePreservingHarmonic h g ∧
      EqOn (secondComplexDilatation h g) ω (Metric.ball 0 1) :=
  ⟨coanalyticOfDilatation h ω,
    isNormalizedSensePreservingHarmonic_coanalyticOfDilatation hh hlu hω hmaps,
    fun _ hz ↦ secondComplexDilatation_coanalyticOfDilatation hlu hω hz⟩

end HarmonicFoundations

/-! ### Hernández–Martín harmonic pre-Schwarzian, Schwarzian, and hyperbolic norm -/

section HarmonicSchwarzianAndNorm

/-- The Hernández–Martín harmonic pre-Schwarzian derivative
$P_f(z) = P_h(z) - \omega'(z)\overline{\omega(z)} / (1 - |\omega(z)|^2)$ of $f = h + \overline{g}$.
-/
noncomputable def harmonicPreSchwarzian (h g : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.preSchwarzian h z -
    deriv (secondComplexDilatation h g) z * conj (secondComplexDilatation h g z) /
      (1 - (‖secondComplexDilatation h g z‖ : ℂ) ^ 2)
/-- Function-level unfolding of `harmonicPreSchwarzian`. -/
theorem harmonicPreSchwarzian_def (h g : ℂ → ℂ) :
    harmonicPreSchwarzian h g = fun z ↦
      Complex.preSchwarzian h z -
        deriv (secondComplexDilatation h g) z * conj (secondComplexDilatation h g z) /
          (1 - (‖secondComplexDilatation h g z‖ : ℂ) ^ 2) := rfl
/-- Pointwise evaluation of `harmonicPreSchwarzian`. -/
@[simp, grind =]
theorem harmonicPreSchwarzian_apply (h g : ℂ → ℂ) (z : ℂ) :
    harmonicPreSchwarzian h g z =
      Complex.preSchwarzian h z -
        deriv (secondComplexDilatation h g) z * conj (secondComplexDilatation h g z) /
          (1 - (‖secondComplexDilatation h g z‖ : ℂ) ^ 2) := rfl
/-- When `g = 0`, `harmonicPreSchwarzian h 0` coincides with `Complex.preSchwarzian h`. -/
theorem harmonicPreSchwarzian_zero_right (h : ℂ → ℂ) (z : ℂ) :
    harmonicPreSchwarzian h 0 z = Complex.preSchwarzian h z := by
  have hd : secondComplexDilatation h 0 = 0 := funext (secondComplexDilatation_zero_right h)
  simp [harmonicPreSchwarzian_apply, hd]
private lemma planarWirtingerDeriv_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    Complex.planarWirtingerDeriv (fun w ↦ f₁ w - f₂ w) z =
      Complex.planarWirtingerDeriv f₁ z - Complex.planarWirtingerDeriv f₂ z := by
  have hfn : (fun w ↦ f₁ w - f₂ w) = f₁ - f₂ := rfl
  rw [hfn, Complex.planarWirtingerDeriv_eq_fderiv, Complex.planarWirtingerDeriv_eq_fderiv,
    Complex.planarWirtingerDeriv_eq_fderiv, (h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv]
  simp only [sub_apply]; ring
private lemma planarWirtingerDeriv_mul {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    Complex.planarWirtingerDeriv (fun w ↦ f₁ w * f₂ w) z =
      Complex.planarWirtingerDeriv f₁ z * f₂ z + f₁ z * Complex.planarWirtingerDeriv f₂ z := by
  have hfn : (fun w ↦ f₁ w * f₂ w) = f₁ * f₂ := rfl
  rw [hfn, Complex.planarWirtingerDeriv_eq_fderiv, Complex.planarWirtingerDeriv_eq_fderiv,
    Complex.planarWirtingerDeriv_eq_fderiv, (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv]
  simp; ring
private lemma planarWirtingerDeriv_conj_comp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    Complex.planarWirtingerDeriv (fun w ↦ conj (f w)) z = 0 := by
  have hc : DifferentiableAt ℝ (conj : ℂ → ℂ) (f z) := Complex.conjCLE.differentiableAt
  have hcomp : (fun w ↦ conj (f w)) = (conj : ℂ → ℂ) ∘ f := rfl
  rw [hcomp, Complex.planarWirtingerDeriv_comp hc (hf.restrictScalars ℝ),
    Complex.planarWirtingerDeriv_conj, Complex.planarWirtingerDerivBar_of_differentiableAt hf,
    zero_mul, map_zero, mul_zero, add_zero]
private lemma planarWirtingerDeriv_mul_conj_self {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    Complex.planarWirtingerDeriv (fun w ↦ f w * conj (f w)) z = deriv f z * conj (f z) := by
  have hfc : DifferentiableAt ℝ (fun w ↦ conj (f w)) z :=
    Complex.conjCLE.differentiableAt.comp z (hf.restrictScalars ℝ)
  rw [planarWirtingerDeriv_mul (hf.restrictScalars ℝ) hfc,
    Complex.planarWirtingerDeriv_of_differentiableAt hf, planarWirtingerDeriv_conj_comp hf,
    mul_zero, add_zero]
private lemma ofReal_norm_sq_eq_mul_conj (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma differentiableAt_and_planarWirtingerDeriv_ofReal_log {φ : ℂ → ℝ} {Φ : ℂ → ℂ} {z : ℂ}
    (hΦ : DifferentiableAt ℝ Φ z) (heq : ∀ w, (φ w : ℂ) = Φ w) (hne : φ z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ (Real.log (φ w) : ℂ)) z ∧
      Complex.planarWirtingerDeriv (fun w ↦ (Real.log (φ w) : ℂ)) z =
        Complex.planarWirtingerDeriv Φ z / (φ z : ℂ) := by
  have hφ_eq : φ = fun w ↦ (Φ w).re := funext fun w ↦ by rw [← heq w, Complex.ofReal_re]
  have hφ : DifferentiableAt ℝ φ z := by rw [hφ_eq]; exact Complex.reCLM.differentiableAt.comp z hΦ
  have h1 : HasFDerivAt φ (fderiv ℝ φ z) z := hφ.hasFDerivAt
  have h3 : HasFDerivAt (fun w ↦ (Real.log (φ w) : ℂ))
      (Complex.ofRealCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℝ (φ z)⁻¹).comp (fderiv ℝ φ z))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ((Real.hasDerivAt_log hne).hasFDerivAt.comp z h1)
  have h4 : HasFDerivAt Φ (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z := by
    rw [← funext heq]; exact Complex.ofRealCLM.hasFDerivAt.comp z h1
  refine ⟨h3.differentiableAt, ?_⟩
  rw [Complex.planarWirtingerDeriv_eq_fderiv, Complex.planarWirtingerDeriv_eq_fderiv,
    h3.fderiv, h4.fderiv, div_eq_mul_inv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  ring
/-- **Wirtinger logarithmic-Jacobian identity:** for every normalized sense-preserving harmonic
mapping $f = h + \overline{g}$ and every $z \in B(0, 1)$, $\partial_z (\log J_f)(z) = P_f(z)$. -/
theorem IsNormalizedSensePreservingHarmonic.planarWirtingerDeriv_log_complexJacobian
    {h g : ℂ → ℂ} (hf : IsNormalizedSensePreservingHarmonic h g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.planarWirtingerDeriv
      (fun w ↦ (Real.log (Complex.complexJacobian (harmonicMap h g) w) : ℂ)) z =
      harmonicPreSchwarzian h g z := by
  let ω := secondComplexDilatation h g
  let φ₁ : ℂ → ℝ := fun w ↦ ‖deriv h w‖ ^ 2
  let φ₂ : ℂ → ℝ := fun w ↦ 1 - ‖ω w‖ ^ 2
  have hev : (fun w ↦ (Real.log (Complex.complexJacobian (harmonicMap h g) w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (Real.log (φ₁ w) : ℂ) + (Real.log (φ₂ w) : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hp₁ : 0 < φ₁ w := sq_pos_of_pos (norm_pos_iff.mpr (hf.deriv_left_ne_zero hw))
    have hp₂ : 0 < φ₂ w := by
      dsimp only [φ₂]; nlinarith [norm_nonneg (ω w), hf.norm_secondComplexDilatation_lt_one hw]
    rw [hf.complexJacobian_eq_mul_one_sub_norm_sq hw, Real.log_mul hp₁.ne' hp₂.ne',
      Complex.ofReal_add]
  have hdh_at : DifferentiableAt ℂ (deriv h) z :=
    (hf.1.differentiableOn.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
  have hω_at : DifferentiableAt ℂ ω z :=
    hf.differentiableOn_secondComplexDilatation.differentiableAt (isOpen_ball.mem_nhds hz)
  have hΦ₁ : DifferentiableAt ℝ (fun w ↦ deriv h w * conj (deriv h w)) z :=
    (hdh_at.restrictScalars ℝ).mul
      (Complex.conjCLE.differentiableAt.comp z (hdh_at.restrictScalars ℝ))
  have hωc : DifferentiableAt ℝ (fun w ↦ ω w * conj (ω w)) z :=
    (hω_at.restrictScalars ℝ).mul
      (Complex.conjCLE.differentiableAt.comp z (hω_at.restrictScalars ℝ))
  have h1c : DifferentiableAt ℝ (fun _ : ℂ ↦ (1 : ℂ)) z := differentiableAt_const 1
  have hΦ₂ : DifferentiableAt ℝ (fun w ↦ 1 - ω w * conj (ω w)) z := h1c.sub hωc
  have hp₁ : 0 < φ₁ z := sq_pos_of_pos (norm_pos_iff.mpr (hf.deriv_left_ne_zero hz))
  have hp₂ : 0 < φ₂ z := by
    dsimp only [φ₂]; nlinarith [norm_nonneg (ω z), hf.norm_secondComplexDilatation_lt_one hz]
  obtain ⟨hd₁, hw₁⟩ := differentiableAt_and_planarWirtingerDeriv_ofReal_log hΦ₁
    (fun w ↦ ofReal_norm_sq_eq_mul_conj (deriv h w)) hp₁.ne'
  obtain ⟨hd₂, hw₂⟩ := differentiableAt_and_planarWirtingerDeriv_ofReal_log hΦ₂
    (fun w ↦ by dsimp only [φ₂]; rw [Complex.ofReal_sub, Complex.ofReal_one,
      ofReal_norm_sq_eq_mul_conj]) hp₂.ne'
  rw [hev.planarWirtingerDeriv, Complex.planarWirtingerDeriv_add hd₁ hd₂, hw₁, hw₂,
    planarWirtingerDeriv_mul_conj_self hdh_at, planarWirtingerDeriv_sub h1c hωc,
    Complex.planarWirtingerDeriv_const, planarWirtingerDeriv_mul_conj_self hω_at, zero_sub]
  have hdh_ne : deriv h z ≠ 0 := hf.deriv_left_ne_zero hz
  have hcdh_ne : conj (deriv h z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hdh_ne
  have h₁_val : deriv (deriv h) z * conj (deriv h z) / (φ₁ z : ℂ) = Complex.preSchwarzian h z := by
    rw [show (φ₁ z : ℂ) = deriv h z * conj (deriv h z) from
      ofReal_norm_sq_eq_mul_conj (deriv h z), Complex.preSchwarzian_apply]
    field_simp [hdh_ne, hcdh_ne]
  have h₂_val : -(deriv ω z * conj (ω z)) / (φ₂ z : ℂ) =
      -(deriv ω z * conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2)) := by
    simp only [φ₂, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, neg_div]
  rw [h₁_val, h₂_val, ← sub_eq_add_neg, harmonicPreSchwarzian_apply]
/-- The Hernández–Martín harmonic Schwarzian derivative
$$S_f(z) = S_h(z) + \frac{\overline{\omega(z)}}{1 - |\omega(z)|^2}
  \bigl(P_h(z)\omega'(z) - \omega''(z)\bigr)
  - \frac{3}{2}\left(\frac{\omega'(z)\overline{\omega(z)}}{1 - |\omega(z)|^2}\right)^2$$
of $f = h + \overline{g}$ with second complex dilatation $\omega = g' / h'$. -/
noncomputable def harmonicSchwarzian (h g : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.schwarzian h z +
    conj (secondComplexDilatation h g z) / (1 - (‖secondComplexDilatation h g z‖ : ℂ) ^ 2) *
      (Complex.preSchwarzian h z * deriv (secondComplexDilatation h g) z -
        deriv (deriv (secondComplexDilatation h g)) z) -
    (3 / 2 : ℂ) *
      (deriv (secondComplexDilatation h g) z * conj (secondComplexDilatation h g z) /
        (1 - (‖secondComplexDilatation h g z‖ : ℂ) ^ 2)) ^ 2
/-- Function-level unfolding of `harmonicSchwarzian`. -/
theorem harmonicSchwarzian_def (h g : ℂ → ℂ) :
    harmonicSchwarzian h g = fun z ↦
      TauCeti.schwarzian h z +
        conj (secondComplexDilatation h g z) / (1 - (‖secondComplexDilatation h g z‖ : ℂ) ^ 2) *
          (Complex.preSchwarzian h z * deriv (secondComplexDilatation h g) z -
            deriv (deriv (secondComplexDilatation h g)) z) -
        (3 / 2 : ℂ) *
          (deriv (secondComplexDilatation h g) z * conj (secondComplexDilatation h g z) /
            (1 - (‖secondComplexDilatation h g z‖ : ℂ) ^ 2)) ^ 2 := rfl
/-- Pointwise evaluation of `harmonicSchwarzian`. -/
@[simp, grind =]
theorem harmonicSchwarzian_apply (h g : ℂ → ℂ) (z : ℂ) :
    harmonicSchwarzian h g z =
      TauCeti.schwarzian h z +
        conj (secondComplexDilatation h g z) / (1 - (‖secondComplexDilatation h g z‖ : ℂ) ^ 2) *
          (Complex.preSchwarzian h z * deriv (secondComplexDilatation h g) z -
            deriv (deriv (secondComplexDilatation h g)) z) -
        (3 / 2 : ℂ) *
          (deriv (secondComplexDilatation h g) z * conj (secondComplexDilatation h g z) /
            (1 - (‖secondComplexDilatation h g z‖ : ℂ) ^ 2)) ^ 2 := rfl
/-- When `g = 0`, `harmonicSchwarzian h 0` coincides with `TauCeti.schwarzian h`. -/
theorem harmonicSchwarzian_zero_right (h : ℂ → ℂ) (z : ℂ) :
    harmonicSchwarzian h 0 z = TauCeti.schwarzian h z := by
  have hd : secondComplexDilatation h 0 = 0 := funext (secondComplexDilatation_zero_right h)
  simp [harmonicSchwarzian_apply, hd]
/-- **Wirtinger Riccati identity for the harmonic Schwarzian:** on `Metric.ball (0 : ℂ) 1`,
$S_f(z) = \partial_z P_f(z) - \frac{1}{2} P_f(z)^2$. -/
theorem IsNormalizedSensePreservingHarmonic.harmonicSchwarzian_eq_planarWirtingerDeriv_sub
    {h g : ℂ → ℂ} (hf : IsNormalizedSensePreservingHarmonic h g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    harmonicSchwarzian h g z =
      Complex.planarWirtingerDeriv (harmonicPreSchwarzian h g) z -
        (1 / 2 : ℂ) * harmonicPreSchwarzian h g z ^ 2 := by
  let ω := secondComplexDilatation h g
  let u₁ : ℂ → ℂ := fun w ↦ deriv ω w * conj (ω w)
  let u₂ : ℂ → ℂ := fun w ↦ 1 - ω w * conj (ω w)
  have hh_an : AnalyticAt ℂ h z := hf.1.differentiableOn.analyticOnNhd isOpen_ball z hz
  have hPh_at : DifferentiableAt ℂ (Complex.preSchwarzian h) z :=
    hf.isLocallyUnivalent_left.differentiableOn_preSchwarzian.differentiableAt
      (isOpen_ball.mem_nhds hz)
  have hω_diff := hf.differentiableOn_secondComplexDilatation
  have hω_at : DifferentiableAt ℂ ω z := hω_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hdω_at : DifferentiableAt ℂ (deriv ω) z :=
    (hω_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
  have hcω_at : DifferentiableAt ℝ (fun w ↦ conj (ω w)) z :=
    Complex.conjCLE.differentiableAt.comp z (hω_at.restrictScalars ℝ)
  have hu₁_at : DifferentiableAt ℝ u₁ z := (hdω_at.restrictScalars ℝ).mul hcω_at
  have h1c : DifferentiableAt ℝ (fun _ : ℂ ↦ (1 : ℂ)) z := differentiableAt_const 1
  have hω_mul : DifferentiableAt ℝ (fun w ↦ ω w * conj (ω w)) z :=
    (hω_at.restrictScalars ℝ).mul hcω_at
  have hu₂_at : DifferentiableAt ℝ u₂ z := h1c.sub hω_mul
  have hu₂_eq : ∀ w, u₂ w = 1 - (‖ω w‖ : ℂ) ^ 2 := fun w ↦ by
    dsimp only [u₂]; rw [← ofReal_norm_sq_eq_mul_conj]; push_cast; rfl
  have hu₂_ne : u₂ z ≠ 0 := by
    rw [hu₂_eq z]
    have hpos : (0 : ℝ) < 1 - ‖ω z‖ ^ 2 := by
      nlinarith [norm_nonneg (ω z), hf.norm_secondComplexDilatation_lt_one hz]
    simpa using Complex.ofReal_ne_zero.mpr hpos.ne'
  have hinv_at : DifferentiableAt ℝ (fun w ↦ (u₂ w)⁻¹) z := hu₂_at.inv hu₂_ne
  have hprod_at : DifferentiableAt ℝ (fun w ↦ u₁ w * (u₂ w)⁻¹) z := hu₁_at.mul hinv_at
  have hPf_eq : harmonicPreSchwarzian h g = fun w ↦ Complex.preSchwarzian h w - u₁ w * (u₂ w)⁻¹ :=
    funext fun w ↦ by rw [harmonicPreSchwarzian_apply, div_eq_mul_inv, ← hu₂_eq w]
  have hdu₁ : Complex.planarWirtingerDeriv u₁ z = deriv (deriv ω) z * conj (ω z) := by
    rw [planarWirtingerDeriv_mul (hdω_at.restrictScalars ℝ) hcω_at,
      Complex.planarWirtingerDeriv_of_differentiableAt hdω_at,
      planarWirtingerDeriv_conj_comp hω_at, mul_zero, add_zero]
  have hdu₂ : Complex.planarWirtingerDeriv u₂ z = -(deriv ω z * conj (ω z)) := by
    dsimp only [u₂]
    rw [planarWirtingerDeriv_sub h1c hω_mul,
      Complex.planarWirtingerDeriv_const, planarWirtingerDeriv_mul_conj_self hω_at, zero_sub]
  have hdinv_u₂ : Complex.planarWirtingerDeriv (fun w ↦ (u₂ w)⁻¹) z =
      (deriv ω z * conj (ω z)) / u₂ z ^ 2 := by
    have hcinv : DifferentiableAt ℂ (fun x : ℂ ↦ x⁻¹) (u₂ z) := differentiableAt_id.inv hu₂_ne
    have hcomp : (fun w ↦ (u₂ w)⁻¹) = (fun x : ℂ ↦ x⁻¹) ∘ u₂ := rfl
    rw [hcomp, Complex.planarWirtingerDeriv_comp_of_differentiableAt_left hcinv hu₂_at,
      deriv_inv, hdu₂]
    field_simp [hu₂_ne]
  have hSh : TauCeti.schwarzian h z =
      deriv (Complex.preSchwarzian h) z - Complex.preSchwarzian h z ^ 2 / 2 := by
    have hlog : logDeriv (deriv h) = Complex.preSchwarzian h :=
      funext fun w ↦ by rw [logDeriv_apply, Complex.preSchwarzian_apply]
    simpa [hlog] using
      TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hh_an (hf.deriv_left_ne_zero hz)
  rw [hPf_eq, planarWirtingerDeriv_sub (hPh_at.restrictScalars ℝ) hprod_at,
    Complex.planarWirtingerDeriv_of_differentiableAt hPh_at,
    planarWirtingerDeriv_mul hu₁_at hinv_at, hdu₁, hdinv_u₂, harmonicSchwarzian_apply, hSh]
  have hden_ne : (1 : ℂ) - (‖ω z‖ : ℂ) ^ 2 ≠ 0 := by rwa [← hu₂_eq z]
  simp only [hu₂_eq z]
  dsimp only [u₁, ω] at hden_ne ⊢
  field_simp [hden_ne]; ring
/-- **Second-order Wirtinger logarithmic-Jacobian identity:** on `Metric.ball (0 : ℂ) 1`,
$S_f(z) = \partial_z(\partial_z (\log J_f))(z) - \frac{1}{2}(\partial_z (\log J_f)(z))^2$. -/
theorem IsNormalizedSensePreservingHarmonic.harmonicSchwarzian_eq_log_complexJacobian
    {h g : ℂ → ℂ} (hf : IsNormalizedSensePreservingHarmonic h g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    harmonicSchwarzian h g z =
      Complex.planarWirtingerDeriv
        (Complex.planarWirtingerDeriv
          (fun w ↦ (Real.log (Complex.complexJacobian (harmonicMap h g) w) : ℂ))) z -
        (1 / 2 : ℂ) *
          (Complex.planarWirtingerDeriv
            (fun w ↦ (Real.log (Complex.complexJacobian (harmonicMap h g) w) : ℂ)) z) ^ 2 := by
  have hev : Complex.planarWirtingerDeriv
      (fun w ↦ (Real.log (Complex.complexJacobian (harmonicMap h g) w) : ℂ)) =ᶠ[𝓝 z]
      harmonicPreSchwarzian h g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
      hf.planarWirtingerDeriv_log_complexJacobian hw
  rw [hev.planarWirtingerDeriv, hf.planarWirtingerDeriv_log_complexJacobian hz,
    hf.harmonicSchwarzian_eq_planarWirtingerDeriv_sub hz]
/-- Extended nonnegative real harmonic pre-Schwarzian norm on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def harmonicPreSchwarzianNormENNReal (h g : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z : Metric.ball (0 : ℂ) 1,
    ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖)
/-- Definitional formula for `harmonicPreSchwarzianNormENNReal`. -/
theorem harmonicPreSchwarzianNormENNReal_def (h g : ℂ → ℂ) :
    harmonicPreSchwarzianNormENNReal h g =
      ⨆ z : Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖) := rfl
/-- Reduction `harmonicPreSchwarzianNormENNReal h 0 = Complex.preSchwarzianNormENNReal h`. -/
@[simp]
theorem harmonicPreSchwarzianNormENNReal_zero_right (h : ℂ → ℂ) :
    harmonicPreSchwarzianNormENNReal h 0 = Complex.preSchwarzianNormENNReal h := by
  simp [harmonicPreSchwarzianNormENNReal_def, Complex.preSchwarzianNormENNReal_def]
/-- The hyperbolic harmonic pre-Schwarzian norm
`‖P_f‖ = sup_{z ∈ B(0, 1)} (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖`. -/
noncomputable def harmonicPreSchwarzianNorm (h g : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖) '' Metric.ball 0 1)
/-- Definitional formula for `harmonicPreSchwarzianNorm`. -/
theorem harmonicPreSchwarzianNorm_def (h g : ℂ → ℂ) :
    harmonicPreSchwarzianNorm h g =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖) '' Metric.ball 0 1) := rfl
/-- Reduction `harmonicPreSchwarzianNorm h 0 = Complex.preSchwarzianNorm h`. -/
@[simp]
theorem harmonicPreSchwarzianNorm_zero_right (h : ℂ → ℂ) :
    harmonicPreSchwarzianNorm h 0 = Complex.preSchwarzianNorm h := by
  simp [harmonicPreSchwarzianNorm_def, Complex.preSchwarzianNorm_def]
/-- `harmonicPreSchwarzianNorm` is always nonnegative. -/
theorem harmonicPreSchwarzianNorm_nonneg (h g : ℂ → ℂ) :
    0 ≤ harmonicPreSchwarzianNorm h g := by
  rw [harmonicPreSchwarzianNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact mul_nonneg (by nlinarith [norm_nonneg z]) (norm_nonneg _)
/-- Finiteness guard for the real supremum in `harmonicPreSchwarzianNorm`. -/
def HasFiniteHarmonicPreSchwarzianNorm (h g : ℂ → ℂ) : Prop :=
  BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖) '' Metric.ball 0 1)
/-- Definitional formula for `HasFiniteHarmonicPreSchwarzianNorm`. -/
theorem hasFiniteHarmonicPreSchwarzianNorm_def (h g : ℂ → ℂ) :
    HasFiniteHarmonicPreSchwarzianNorm h g ↔
      BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖) '' Metric.ball 0 1) :=
  Iff.rfl
/-- Definitional characterization of `HasFiniteHarmonicPreSchwarzianNorm`. -/
@[simp, grind =]
theorem hasFiniteHarmonicPreSchwarzianNorm_iff {h g : ℂ → ℂ} :
    HasFiniteHarmonicPreSchwarzianNorm h g ↔
      BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖) '' Metric.ball 0 1) :=
  Iff.rfl
/-- Reduction `HasFiniteHarmonicPreSchwarzianNorm h 0 ↔ Complex.HasFinitePreSchwarzianNorm h`. -/
theorem hasFiniteHarmonicPreSchwarzianNorm_zero_right {h : ℂ → ℂ} :
    HasFiniteHarmonicPreSchwarzianNorm h 0 ↔ Complex.HasFinitePreSchwarzianNorm h := by
  simp [hasFiniteHarmonicPreSchwarzianNorm_iff, Complex.hasFinitePreSchwarzianNorm_def]
/-- Pointwise harmonic pre-Schwarzian bound `(1 - ‖z‖ ^ 2) * ‖P_f(z)‖ ≤ A` on `Metric.ball 0 1`. -/
def IsHarmonicPreSchwarzianBoundedBy (h g : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖ ≤ A
/-- Definitional formula for `IsHarmonicPreSchwarzianBoundedBy`. -/
theorem isHarmonicPreSchwarzianBoundedBy_def (h g : ℂ → ℂ) (A : ℝ) :
    IsHarmonicPreSchwarzianBoundedBy h g A ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖ ≤ A := Iff.rfl
/-- Definitional characterization of `IsHarmonicPreSchwarzianBoundedBy`. -/
@[simp, grind =]
theorem isHarmonicPreSchwarzianBoundedBy_iff {h g : ℂ → ℂ} {A : ℝ} :
    IsHarmonicPreSchwarzianBoundedBy h g A ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖ ≤ A := Iff.rfl
/-- Reduction `IsHarmonicPreSchwarzianBoundedBy h 0 A ↔ Complex.IsPreSchwarzianBoundedBy h A`. -/
theorem isHarmonicPreSchwarzianBoundedBy_zero_right {h : ℂ → ℂ} {A : ℝ} :
    IsHarmonicPreSchwarzianBoundedBy h 0 A ↔ Complex.IsPreSchwarzianBoundedBy h A := by
  simp [isHarmonicPreSchwarzianBoundedBy_iff]
/-- Any harmonic pre-Schwarzian bound `A` is nonnegative. -/
theorem IsHarmonicPreSchwarzianBoundedBy.nonneg {h g : ℂ → ℂ} {A : ℝ}
    (hA : IsHarmonicPreSchwarzianBoundedBy h g A) : 0 ≤ A := by
  simpa using (norm_nonneg (harmonicPreSchwarzian h g 0)).trans
    (by simpa using hA 0 (mem_ball_self one_pos))
/-- `IsHarmonicPreSchwarzianBoundedBy h g A` holds iff `HasFiniteHarmonicPreSchwarzianNorm h g` and
`harmonicPreSchwarzianNorm h g ≤ A`. -/
theorem isHarmonicPreSchwarzianBoundedBy_iff_hasFiniteHarmonicPreSchwarzianNorm_and_le
    {h g : ℂ → ℂ} {A : ℝ} :
    IsHarmonicPreSchwarzianBoundedBy h g A ↔
      HasFiniteHarmonicPreSchwarzianNorm h g ∧ harmonicPreSchwarzianNorm h g ≤ A := by
  have hne :
      ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖) '' Metric.ball 0 1).Nonempty :=
    ⟨_, 0, mem_ball_self one_pos, rfl⟩
  rw [isHarmonicPreSchwarzianBoundedBy_iff, hasFiniteHarmonicPreSchwarzianNorm_iff,
    harmonicPreSchwarzianNorm_def]
  exact ⟨fun hA ↦ let hb : BddAbove _ := ⟨A, by rintro _ ⟨z, hz, rfl⟩; exact hA z hz⟩
      ⟨hb, csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hA z hz)⟩,
    fun ⟨hb, hle⟩ z hz ↦ (le_csSup hb ⟨z, hz, rfl⟩).trans hle⟩
/-- `HasFiniteHarmonicPreSchwarzianNorm h g` holds iff `harmonicPreSchwarzianNormENNReal h g < ⊤`.
-/
theorem hasFiniteHarmonicPreSchwarzianNorm_iff_lt_top {h g : ℂ → ℂ} :
    HasFiniteHarmonicPreSchwarzianNorm h g ↔ harmonicPreSchwarzianNormENNReal h g < ⊤ := by
  rw [hasFiniteHarmonicPreSchwarzianNorm_iff, bddAbove_def, harmonicPreSchwarzianNormENNReal_def]
  refine ⟨fun ⟨A, hA⟩ ↦ lt_of_le_of_lt
      (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hA _ ⟨z.1, z.2, rfl⟩))
      (ENNReal.ofReal_lt_top (r := A)),
    fun hlt ↦ ⟨(⨆ z : Metric.ball (0 : ℂ) 1,
      ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖)).toReal, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
    (le_iSup (fun w : Metric.ball (0 : ℂ) 1 ↦
      ENNReal.ofReal ((1 - ‖(w : ℂ)‖ ^ 2) * ‖harmonicPreSchwarzian h g w‖)) ⟨z, hz⟩)
/-- `IsHarmonicPreSchwarzianBoundedBy h g A` implies `HasFiniteHarmonicPreSchwarzianNorm h g`. -/
theorem IsHarmonicPreSchwarzianBoundedBy.hasFiniteHarmonicPreSchwarzianNorm {h g : ℂ → ℂ} {A : ℝ}
    (hA : IsHarmonicPreSchwarzianBoundedBy h g A) : HasFiniteHarmonicPreSchwarzianNorm h g :=
  (isHarmonicPreSchwarzianBoundedBy_iff_hasFiniteHarmonicPreSchwarzianNorm_and_le.mp hA).1
/-- `IsHarmonicPreSchwarzianBoundedBy h g A` implies `harmonicPreSchwarzianNorm h g ≤ A`. -/
theorem IsHarmonicPreSchwarzianBoundedBy.harmonicPreSchwarzianNorm_le {h g : ℂ → ℂ} {A : ℝ}
    (hA : IsHarmonicPreSchwarzianBoundedBy h g A) : harmonicPreSchwarzianNorm h g ≤ A :=
  (isHarmonicPreSchwarzianBoundedBy_iff_hasFiniteHarmonicPreSchwarzianNorm_and_le.mp hA).2

end HarmonicSchwarzianAndNorm

/-! ### Ozaki–Umezawa analytic class $\mathcal{G}(\beta)$ and $\beta > 1$ non-univalence -/

section OzakiUmezawaAnalytic

/-- The Ozaki–Umezawa analytic class $\mathcal{G}(\beta)$ (`0 < beta`) on `Metric.ball (0 : ℂ) 1`:
functions $h \in \mathcal{A}$ satisfying $\mathrm{Re}(1 + z h''(z) / h'(z)) < 1 + \beta / 2$ for
all $z \in B(0, 1)$. -/
def IsOzakiUmezawaAnalytic (beta : ℝ) (h : ℂ → ℂ) : Prop :=
  0 < beta ∧ Complex.IsNormalizedAnalytic h ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * Complex.preSchwarzian h z).re < 1 + beta / 2
/-- Definitional formula for `IsOzakiUmezawaAnalytic`. -/
theorem isOzakiUmezawaAnalytic_def (beta : ℝ) (h : ℂ → ℂ) :
    IsOzakiUmezawaAnalytic beta h ↔
      0 < beta ∧ Complex.IsNormalizedAnalytic h ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * Complex.preSchwarzian h z).re < 1 + beta / 2 :=
  Iff.rfl
/-- Definitional characterization of `IsOzakiUmezawaAnalytic`. -/
@[simp, grind =]
theorem isOzakiUmezawaAnalytic_iff {beta : ℝ} {h : ℂ → ℂ} :
    IsOzakiUmezawaAnalytic beta h ↔
      0 < beta ∧ Complex.IsNormalizedAnalytic h ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * Complex.preSchwarzian h z).re < 1 + beta / 2 :=
  Iff.rfl
/-- Strict positivity `0 < beta` for `IsOzakiUmezawaAnalytic beta h`. -/
theorem IsOzakiUmezawaAnalytic.beta_pos {beta : ℝ} {h : ℂ → ℂ}
    (hh : IsOzakiUmezawaAnalytic beta h) : 0 < beta := hh.1
/-- Membership in `Complex.IsNormalizedAnalytic` for `IsOzakiUmezawaAnalytic beta h`. -/
theorem IsOzakiUmezawaAnalytic.isNormalizedAnalytic {beta : ℝ} {h : ℂ → ℂ}
    (hh : IsOzakiUmezawaAnalytic beta h) : Complex.IsNormalizedAnalytic h := hh.2.1
/-- Pointwise real-part inequality `(1 + z * preSchwarzian h z).re < 1 + beta / 2` on the unit disk.
-/
theorem IsOzakiUmezawaAnalytic.re_one_add_mul_preSchwarzian_lt {beta : ℝ} {h : ℂ → ℂ}
    (hh : IsOzakiUmezawaAnalytic beta h) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z * Complex.preSchwarzian h z).re < 1 + beta / 2 := hh.2.2 z hz
/-- For every `0 < beta`, the identity map belongs to `IsOzakiUmezawaAnalytic beta`. -/
theorem isOzakiUmezawaAnalytic_id {beta : ℝ} (hbeta : 0 < beta) :
    IsOzakiUmezawaAnalytic beta id :=
  ⟨hbeta, Complex.isNormalizedAnalytic_id, fun z _ ↦ by
    rw [Complex.preSchwarzian_id, mul_zero, add_zero, Complex.one_re]; linarith⟩
/-- **Automatic local univalence of $\mathcal{G}(\beta)$:** every function
`h ∈ IsOzakiUmezawaAnalytic beta` has nonvanishing derivative throughout `Metric.ball (0 : ℂ) 1`
(by pole exclusion for `z ↦ z * deriv h z`), and hence belongs to `Complex.IsLocallyUnivalent`. -/
theorem IsOzakiUmezawaAnalytic.isLocallyUnivalent {beta : ℝ} {h : ℂ → ℂ}
    (hh : IsOzakiUmezawaAnalytic beta h) : Complex.IsLocallyUnivalent h := by
  let F : ℂ → ℂ := fun z ↦ z * deriv h z
  have hdh_diff : DifferentiableOn ℂ (deriv h) (Metric.ball 0 1) :=
    hh.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF_d0 : HasDerivAt F (deriv h 0) 0 := by
    simpa [F] using (hasDerivAt_id' (0 : ℂ)).fun_mul
      (hdh_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hF_norm : Complex.IsNormalizedAnalytic F :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨differentiableOn_id.mul hdh_diff, by simp [F],
        hF_d0.deriv.trans hh.isNormalizedAnalytic.deriv_zero⟩
  have hdslope : ∀ z : ℂ, dslope F 0 z = deriv h z := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [dslope_same, hF_d0.deriv]
    · rw [dslope_of_ne _ hz0, slope_def_field, show F 0 = 0 by simp [F], sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hz0]
  have hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → F z ≠ 0 →
      (z * deriv F z / F z).re < 1 + beta / 2 := fun z hz hz0 hFz ↦ by
    have hdh_ne : deriv h z ≠ 0 := fun h0 ↦ hFz (by simp [F, h0])
    have hdF : deriv F z = deriv h z + z * deriv (deriv h) z := by
      simpa [F] using ((hasDerivAt_id' z).fun_mul
        (hdh_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
    have hquot : z * deriv F z / F z = 1 + z * Complex.preSchwarzian h z := by
      rw [hdF, Complex.preSchwarzian_apply]; dsimp only [F]; field_simp [hz0, hdh_ne]
    rw [hquot]; exact hh.re_one_add_mul_preSchwarzian_lt hz
  have hdne := hF_norm.dslope_ne_zero_of_re_mul_deriv_div_lt hlt
  exact ⟨hh.isNormalizedAnalytic.differentiableOn, fun z hz ↦ by
    rw [← hdslope z]; exact hdne z hz⟩
private lemma normSq_sub_one_add_sub_normSq_sub_one (p : ℂ) (beta : ℝ) :
    Complex.normSq (p - (1 + (beta : ℂ))) - Complex.normSq (p - 1) =
      2 * beta * (1 + beta / 2 - p.re) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.one_re,
    Complex.ofReal_re, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, add_zero,
    sub_zero]
  ring
/-- **Subordination representation for $\mathcal{G}(\beta)$:** for every
`h ∈ IsOzakiUmezawaAnalytic beta`, `z ↦ 1 + z * Complex.preSchwarzian h z` is Lindelöf subordinate
to `z ↦ (1 - (1 + (beta : ℂ)) * z) / (1 - z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsOzakiUmezawaAnalytic.isSubordinate {beta : ℝ} {h : ℂ → ℂ}
    (hh : IsOzakiUmezawaAnalytic beta h) :
    Complex.IsSubordinate (fun z ↦ 1 + z * Complex.preSchwarzian h z)
      (fun z ↦ (1 - (1 + (beta : ℂ)) * z) / (1 - z)) := by
  let p : ℂ → ℂ := fun z ↦ 1 + z * Complex.preSchwarzian h z
  let ω : ℂ → ℂ := fun z ↦ (p z - 1) / (p z - (1 + (beta : ℂ)))
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (differentiableOn_const 1).add
      (differentiableOn_id.mul hh.isLocallyUnivalent.differentiableOn_preSchwarzian)
  have hdiff_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.normSq (p z - 1) < Complex.normSq (p z - (1 + (beta : ℂ))) := fun z hz ↦ by
    have hlt := hh.re_one_add_mul_preSchwarzian_lt hz
    have hpos : 0 < 2 * beta * (1 + beta / 2 - (p z).re) :=
      mul_pos (mul_pos zero_lt_two hh.beta_pos) (by dsimp only [p]; linarith)
    linarith [normSq_sub_one_add_sub_normSq_sub_one (p z) beta]
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z - (1 + (beta : ℂ)) ≠ 0 := fun z hz h0 ↦ by
    have hlt := hdiff_sq z hz; rw [h0, map_zero] at hlt
    exact not_lt_of_ge (Complex.normSq_nonneg _) hlt
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (hp_diff.sub (differentiableOn_const 1)).div (hp_diff.sub (differentiableOn_const _)) hden_ne
  have hω_maps : MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]; dsimp only [ω]; rw [norm_div]
    have hden_pos : 0 < ‖p z - (1 + (beta : ℂ))‖ := norm_pos_iff.mpr (hden_ne z hz)
    rw [div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact hdiff_sq z hz
  rw [Complex.isSubordinate_iff]
  refine ⟨ω, Complex.isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, by simp [ω, p]⟩, fun z hz ↦ ?_⟩
  simp only [Function.comp_apply]
  have h1ω : 1 - ω z ≠ 0 := fun h0 ↦ by
    have hlt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω_maps hz)
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hβ_ne : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.beta_pos.ne'
  dsimp only [ω] at h1ω ⊢
  field_simp [hden_ne z hz, h1ω, hβ_ne]; ring
/-- Subordination characterization of $\mathcal{G}(\beta)$ for `h ∈ Complex.IsNormalizedAnalytic`.
-/
theorem isOzakiUmezawaAnalytic_iff_isSubordinate {beta : ℝ} {h : ℂ → ℂ}
    (hbeta : 0 < beta) (hh : Complex.IsNormalizedAnalytic h) :
    IsOzakiUmezawaAnalytic beta h ↔
      Complex.IsSubordinate (fun z ↦ 1 + z * Complex.preSchwarzian h z)
        (fun z ↦ (1 - (1 + (beta : ℂ)) * z) / (1 - z)) := by
  refine ⟨IsOzakiUmezawaAnalytic.isSubordinate, fun hsub ↦ ⟨hbeta, hh, fun z hz ↦ ?_⟩⟩
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hsub
  have hz_eq : 1 + z * Complex.preSchwarzian h z =
      (1 - (1 + (beta : ℂ)) * ω z) / (1 - ω z) := heq hz
  rw [hz_eq]
  let w := ω z
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
  have h1w : 1 - w ≠ 0 := fun h0 ↦ by
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hw; exact lt_irrefl 1 hw
  let q : ℂ := (1 - (1 + (beta : ℂ)) * w) / (1 - w)
  have hq_sub1 : q - 1 = -(beta : ℂ) * w / (1 - w) := by dsimp only [q]; field_simp [h1w]; ring
  have hq_subβ : q - (1 + (beta : ℂ)) = -(beta : ℂ) / (1 - w) := by
    dsimp only [q]; field_simp [h1w]; ring
  have hlt_sq : Complex.normSq (q - 1) < Complex.normSq (q - (1 + (beta : ℂ))) := by
    rw [hq_sub1, hq_subβ, map_div₀, map_div₀, map_mul, Complex.normSq_neg, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq w]
    have hβ2 : 0 < beta * beta := mul_pos hbeta hbeta
    have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    exact div_lt_div_of_pos_right (by nlinarith) (Complex.normSq_pos.mpr h1w)
  have hid := normSq_sub_one_add_sub_normSq_sub_one q beta
  exact sub_pos.mp (pos_of_mul_pos_right (by linarith : 0 < 2 * beta * (1 + beta / 2 - q.re))
    (by positivity))
/-- **Pointwise pre-Schwarzian estimate on $\mathcal{G}(\beta)$:** for every
`h ∈ IsOzakiUmezawaAnalytic beta` and `z ∈ Metric.ball 0 1`,
`‖Complex.preSchwarzian h z‖ ≤ beta / (1 - ‖z‖)`. -/
theorem IsOzakiUmezawaAnalytic.norm_preSchwarzian_le {beta : ℝ} {h : ℂ → ℂ}
    (hh : IsOzakiUmezawaAnalytic beta h) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.preSchwarzian h z‖ ≤ beta / (1 - ‖z‖) := by
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hh.isSubordinate
  have h1ω_ne : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 - ω u ≠ 0 := fun u hu h0 ↦ by
    have hlt : ‖ω u‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hu)
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  let Φ : ℂ → ℂ := fun u ↦ -(beta : ℂ) * dslope ω 0 u / (1 - ω u)
  have hmul_eq : ∀ u ∈ Metric.ball (0 : ℂ) 1, u * Complex.preSchwarzian h u = u * Φ u := by
    intro u hu
    have hu_eq : 1 + u * Complex.preSchwarzian h u =
        (1 - (1 + (beta : ℂ)) * ω u) / (1 - ω u) := heq hu
    have hsub : u * Complex.preSchwarzian h u = -(beta : ℂ) * ω u / (1 - ω u) := by
      have h1 := congrArg (· - 1) hu_eq; rw [add_sub_cancel_left] at h1
      rw [h1]; field_simp [h1ω_ne u hu]; ring
    have hω_ds : ω u = u * dslope ω 0 u := by
      have hs := sub_smul_dslope ω 0 u
      rwa [sub_zero, smul_eq_mul, hω.map_zero, sub_zero, eq_comm] at hs
    calc
      u * Complex.preSchwarzian h u = -(beta : ℂ) * ω u / (1 - ω u) := hsub
      _ = -(beta : ℂ) * (u * dslope ω 0 u) / (1 - ω u) := by rw [← hω_ds]
      _ = u * Φ u := by dsimp only [Φ]; ring
  have hPh_eq : Complex.preSchwarzian h z = Φ z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hPh0 : DifferentiableAt ℂ (Complex.preSchwarzian h) 0 :=
        hh.isLocallyUnivalent.differentiableOn_preSchwarzian.differentiableAt
          (isOpen_ball.mem_nhds h0_mem)
      have hds_diff : DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) :=
        (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr
          hω.differentiableOn
      have hΦ0 : DifferentiableAt ℂ Φ 0 :=
        (((differentiableOn_const _).mul hds_diff).div
          ((differentiableOn_const 1).sub hω.differentiableOn) h1ω_ne).differentiableAt
          (isOpen_ball.mem_nhds h0_mem)
      have hd1 : HasDerivAt (fun u ↦ u * Complex.preSchwarzian h u) (Complex.preSchwarzian h 0) 0 :=
        by simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul hPh0.hasDerivAt
      have hd2 : HasDerivAt (fun u ↦ u * Φ u) (Φ 0) 0 :=
        by simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul hΦ0.hasDerivAt
      have hev : (fun u ↦ u * Complex.preSchwarzian h u) =ᶠ[𝓝 (0 : ℂ)] fun u ↦ u * Φ u :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) hmul_eq
      exact hd1.deriv.symm.trans (hev.deriv_eq.trans hd2.deriv)
    · exact mul_left_cancel₀ hz0 (hmul_eq z hz)
  rw [hPh_eq]; dsimp only [Φ]
  rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hh.beta_pos.le]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hden_ge : 1 - ‖z‖ ≤ ‖1 - ω z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (ω z); rw [norm_one] at htri
    linarith [hω.norm_le_norm hz]
  calc
    beta * ‖dslope ω 0 z‖ / ‖1 - ω z‖
        ≤ (beta * 1) / ‖1 - ω z‖ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hω.norm_dslope_le_one hz) hh.beta_pos.le) (norm_nonneg _)
    _ = beta / ‖1 - ω z‖ := by rw [mul_one]
    _ ≤ beta / (1 - ‖z‖) := div_le_div_of_nonneg_left hh.beta_pos.le hpos1 hden_ge
/-- Every `h ∈ IsOzakiUmezawaAnalytic beta` satisfies `Complex.IsPreSchwarzianBoundedBy h (2*beta)`.
-/
theorem IsOzakiUmezawaAnalytic.isPreSchwarzianBoundedBy {beta : ℝ} {h : ℂ → ℂ}
    (hh : IsOzakiUmezawaAnalytic beta h) :
    Complex.IsPreSchwarzianBoundedBy h (2 * beta) := fun z hz ↦ by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hpos2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  calc
    (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian h z‖
        ≤ (1 - ‖z‖ ^ 2) * (beta / (1 - ‖z‖)) :=
          mul_le_mul_of_nonneg_left (hh.norm_preSchwarzian_le hz) hpos2
    _ = beta * (1 + ‖z‖) := by
          rw [show 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring]; field_simp [hpos1.ne']
    _ ≤ 2 * beta := by nlinarith [hh.beta_pos]
/-- Every `h ∈ IsOzakiUmezawaAnalytic beta` satisfies `Complex.preSchwarzianNorm h ≤ 2 * beta`. -/
theorem IsOzakiUmezawaAnalytic.preSchwarzianNorm_le {beta : ℝ} {h : ℂ → ℂ}
    (hh : IsOzakiUmezawaAnalytic beta h) : Complex.preSchwarzianNorm h ≤ 2 * beta :=
  hh.isPreSchwarzianBoundedBy.preSchwarzianNorm_le
/-- The extremal analytic function $h_\beta(z) = (1 - (1 - z)^{\beta + 1}) / (\beta + 1)$ in
$\mathcal{G}(\beta)$. -/
noncomputable def ozakiUmezawaExtremalAnalytic (beta : ℝ) (z : ℂ) : ℂ :=
  (1 - (1 - z) ^ ((beta + 1 : ℝ) : ℂ)) / ((beta + 1 : ℝ) : ℂ)
/-- Function-level unfolding of `ozakiUmezawaExtremalAnalytic`. -/
theorem ozakiUmezawaExtremalAnalytic_def (beta : ℝ) :
    ozakiUmezawaExtremalAnalytic beta =
      fun z ↦ (1 - (1 - z) ^ ((beta + 1 : ℝ) : ℂ)) / ((beta + 1 : ℝ) : ℂ) := rfl
/-- Pointwise evaluation of `ozakiUmezawaExtremalAnalytic`. -/
@[simp, grind =]
theorem ozakiUmezawaExtremalAnalytic_apply (beta : ℝ) (z : ℂ) :
    ozakiUmezawaExtremalAnalytic beta z =
      (1 - (1 - z) ^ ((beta + 1 : ℝ) : ℂ)) / ((beta + 1 : ℝ) : ℂ) := rfl
private lemma hasDerivAt_ozakiUmezawaExtremalAnalytic {beta : ℝ} (hbeta : -1 < beta)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (ozakiUmezawaExtremalAnalytic beta) ((1 - z) ^ (beta : ℂ)) z := by
  have hslit : 1 - z ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hz)
  have hb_ne : ((beta + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hsub := ((hasDerivAt_id' z).const_sub 1).cpow_const (c := ((beta + 1 : ℝ) : ℂ)) hslit
  refine ((hsub.const_sub 1).div_const ((beta + 1 : ℝ) : ℂ)).congr_deriv ?_
  rw [show ((beta + 1 : ℝ) : ℂ) - 1 = (beta : ℂ) by push_cast; ring]
  field_simp [hb_ne]
/-- Derivative of `ozakiUmezawaExtremalAnalytic beta` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_ozakiUmezawaExtremalAnalytic {beta : ℝ} (hbeta : -1 < beta)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (ozakiUmezawaExtremalAnalytic beta) z = (1 - z) ^ (beta : ℂ) :=
  (hasDerivAt_ozakiUmezawaExtremalAnalytic hbeta hz).deriv
/-- Pre-Schwarzian derivative of `ozakiUmezawaExtremalAnalytic beta` on `Metric.ball (0 : ℂ) 1`. -/
theorem preSchwarzian_ozakiUmezawaExtremalAnalytic {beta : ℝ} (hbeta : -1 < beta)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.preSchwarzian (ozakiUmezawaExtremalAnalytic beta) z = -(beta : ℂ) / (1 - z) := by
  have hev : deriv (ozakiUmezawaExtremalAnalytic beta) =ᶠ[𝓝 z] fun w ↦ (1 - w) ^ (beta : ℂ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
      deriv_ozakiUmezawaExtremalAnalytic hbeta hw
  have hslit : 1 - z ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hz)
  have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd2 : HasDerivAt (fun w ↦ (1 - w) ^ (beta : ℂ))
      ((beta : ℂ) * (1 - z) ^ ((beta : ℂ) - 1) * -1) z :=
    ((hasDerivAt_id' z).const_sub 1).cpow_const hslit
  rw [Complex.preSchwarzian_apply, hev.deriv_eq, hd2.deriv,
    deriv_ozakiUmezawaExtremalAnalytic hbeta hz]
  have hcpow : (1 - z) ^ ((beta : ℂ) - 1) / (1 - z) ^ (beta : ℂ) = (1 - z)⁻¹ := by
    rw [← Complex.cpow_sub _ _ h1z_ne, sub_sub_cancel_left, Complex.cpow_neg_one]
  calc
    (beta : ℂ) * (1 - z) ^ ((beta : ℂ) - 1) * -1 / (1 - z) ^ (beta : ℂ)
        = -(beta : ℂ) * ((1 - z) ^ ((beta : ℂ) - 1) / (1 - z) ^ (beta : ℂ)) := by ring
    _ = -(beta : ℂ) / (1 - z) := by rw [hcpow, div_eq_mul_inv]
/-- For every `0 < beta`, `ozakiUmezawaExtremalAnalytic beta` belongs to
`IsOzakiUmezawaAnalytic beta`. -/
theorem isOzakiUmezawaAnalytic_ozakiUmezawaExtremalAnalytic {beta : ℝ} (hbeta : 0 < beta) :
    IsOzakiUmezawaAnalytic beta (ozakiUmezawaExtremalAnalytic beta) := by
  have hb1 : -1 < beta := by linarith
  have hnorm : Complex.IsNormalizedAnalytic (ozakiUmezawaExtremalAnalytic beta) :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hasDerivAt_ozakiUmezawaExtremalAnalytic hb1
          hz).differentiableAt.differentiableWithinAt,
        by simp [ozakiUmezawaExtremalAnalytic_apply],
        by rw [deriv_ozakiUmezawaExtremalAnalytic hb1 (mem_ball_self one_pos), sub_zero,
            Complex.one_cpow]⟩
  rw [isOzakiUmezawaAnalytic_iff_isSubordinate hbeta hnorm, Complex.isSubordinate_iff]
  refine ⟨id, Complex.isSchwarzMap_id, fun z hz ↦ ?_⟩
  simp only [Function.comp_apply, id_eq]
  have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero
    (Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hz))
  rw [preSchwarzian_ozakiUmezawaExtremalAnalytic hb1 hz]; field_simp [h1z_ne]; ring
/-- Exact analytic pre-Schwarzian norm evaluation: for `0 < beta`,
`Complex.preSchwarzianNorm (ozakiUmezawaExtremalAnalytic beta) = 2 * beta`. -/
theorem preSchwarzianNorm_ozakiUmezawaExtremalAnalytic {beta : ℝ} (hbeta : 0 < beta) :
    Complex.preSchwarzianNorm (ozakiUmezawaExtremalAnalytic beta) = 2 * beta := by
  have hh := isOzakiUmezawaAnalytic_ozakiUmezawaExtremalAnalytic hbeta
  refine le_antisymm hh.preSchwarzianNorm_le (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hbdd := hh.isPreSchwarzianBoundedBy.hasFinitePreSchwarzianNorm
  set δ : ℝ := min (ε / (2 * beta)) 1
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) one_pos
  have hδ_leε : δ ≤ ε / (2 * beta) := min_le_left _ _
  set r : ℝ := 1 - δ
  have hr_nn : 0 ≤ r := sub_nonneg.mpr (min_le_right _ _)
  have hr_lt1 : r < 1 := by linarith
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_nn]; exact hr_lt1
  have hle : (1 - ‖(r : ℂ)‖ ^ 2) *
      ‖Complex.preSchwarzian (ozakiUmezawaExtremalAnalytic beta) (r : ℂ)‖ ≤
      Complex.preSchwarzianNorm (ozakiUmezawaExtremalAnalytic beta) := by
    rw [Complex.preSchwarzianNorm_def]; exact le_csSup hbdd ⟨(r : ℂ), hz, rfl⟩
  have hval : (1 - ‖(r : ℂ)‖ ^ 2) *
      ‖Complex.preSchwarzian (ozakiUmezawaExtremalAnalytic beta) (r : ℂ)‖ = beta * (1 + r) := by
    rw [preSchwarzian_ozakiUmezawaExtremalAnalytic (by linarith) hz]
    have hnormr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_nn]
    have h1r : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.mpr hr_lt1).le]
    rw [hnormr, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hbeta.le, h1r]
    field_simp [(sub_pos.mpr hr_lt1).ne']; ring
  rw [hval] at hle
  have hmul : beta * δ ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hδ_leε hbeta.le
    have h2 : beta * (ε / (2 * beta)) = ε / 2 := by field_simp [hbeta.ne']
    linarith
  linarith
/-- **Non-injectivity of `ozakiUmezawaExtremalAnalytic beta` for `beta > 1`:** whenever `1 < beta`,
`ozakiUmezawaExtremalAnalytic beta` fails to be injective on `Metric.ball (0 : ℂ) 1`. -/
theorem not_injOn_ozakiUmezawaExtremalAnalytic_of_one_lt {beta : ℝ} (hbeta : 1 < beta) :
    ¬ Set.InjOn (ozakiUmezawaExtremalAnalytic beta) (Metric.ball 0 1) := by
  intro hinj
  let θ : ℝ := Real.pi / (beta + 1)
  have hb1_pos : 0 < beta + 1 := by linarith
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hb1_pos
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp only [θ]; rw [div_lt_div_iff₀ hb1_pos zero_lt_two]; nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  let ρ : ℝ := Real.cos θ
  let w₁ : ℂ := (Real.log ρ : ℂ) + (θ : ℂ) * Complex.I
  let z₁ : ℂ := 1 - Complex.exp w₁
  have hexp₁ : Complex.exp w₁ =
      ((ρ * Real.cos θ : ℝ) : ℂ) + ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    dsimp only [w₁, ρ]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hcos_pos, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hz₁_mem : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg z₁) zero_le_one, one_pow,
      ← Complex.normSq_eq_norm_sq]
    have hns : Complex.normSq z₁ = Real.sin θ ^ 2 := by
      dsimp only [z₁, ρ]; rw [hexp₁, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.sub_im,
        Complex.one_im, Complex.add_im, Complex.mul_im, mul_one, zero_sub]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hns]; nlinarith [sq_pos_of_pos hcos_pos, Real.sin_sq_add_cos_sq θ]
  have hz₂_mem : conj z₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.mp hz₁_mem
  have hw₁_im : w₁.im = θ := by simp [w₁, Complex.ofReal_im, Complex.ofReal_re]
  have hcw₁_im : (conj w₁).im = -θ := by simp [Complex.conj_im, hw₁_im]
  have hlog₁ : Complex.log (Complex.exp w₁) = w₁ :=
    Complex.log_exp (by rw [hw₁_im]; linarith [Real.pi_pos])
      (by rw [hw₁_im]; linarith [Real.pi_pos])
  have hlog₂ : Complex.log (Complex.exp (conj w₁)) = conj w₁ :=
    Complex.log_exp (by rw [hcw₁_im]; linarith [Real.pi_pos])
      (by rw [hcw₁_im]; linarith [Real.pi_pos])
  have h1z₁ : 1 - z₁ = Complex.exp w₁ := by dsimp only [z₁]; ring
  have h1z₂ : 1 - conj z₁ = Complex.exp (conj w₁) := by
    dsimp only [z₁]; rw [map_sub, map_one, ← Complex.exp_conj]; ring
  have hpow_eq : (1 - z₁) ^ ((beta + 1 : ℝ) : ℂ) = (1 - conj z₁) ^ ((beta + 1 : ℝ) : ℂ) := by
    rw [h1z₁, h1z₂, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero w₁),
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero (conj w₁)), hlog₁, hlog₂]
    have hc : (θ : ℂ) * ((beta + 1 : ℝ) : ℂ) = (Real.pi : ℂ) := by
      exact_mod_cast (div_mul_cancel₀ Real.pi hb1_pos.ne' : θ * (beta + 1) = Real.pi)
    have hdiff : w₁ * ((beta + 1 : ℝ) : ℂ) =
        conj w₁ * ((beta + 1 : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
      dsimp only [w₁]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination 2 * Complex.I * hc
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hfeq : ozakiUmezawaExtremalAnalytic beta z₁ = ozakiUmezawaExtremalAnalytic beta (conj z₁) :=
    by rw [ozakiUmezawaExtremalAnalytic_apply, ozakiUmezawaExtremalAnalytic_apply, hpow_eq]
  have him := congrArg Complex.im (hinj hz₁_mem hz₂_mem hfeq)
  rw [Complex.conj_im] at him
  have hz₁_im : z₁.im = -(ρ * Real.sin θ) := by
    dsimp only [z₁]; rw [hexp₁]
    simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub]
    ring
  linarith [mul_pos hcos_pos hsin_pos]
/-- Whenever `1 < beta`, `ozakiUmezawaExtremalAnalytic beta` is not in `Complex.IsSchlicht`. -/
theorem not_isSchlicht_ozakiUmezawaExtremalAnalytic_of_one_lt {beta : ℝ} (hbeta : 1 < beta) :
    ¬ Complex.IsSchlicht (ozakiUmezawaExtremalAnalytic beta) :=
  fun hs ↦ not_injOn_ozakiUmezawaExtremalAnalytic_of_one_lt hbeta hs.injOn
/-- **Non-univalence of $\mathcal{G}(\beta)$ for $\beta > 1$:** for every `1 < beta`, there exists
`h ∈ IsOzakiUmezawaAnalytic beta` that is not univalent (`¬ Complex.IsSchlicht h`) on the unit disk.
-/
theorem exists_isOzakiUmezawaAnalytic_not_isSchlicht_of_one_lt {beta : ℝ} (hbeta : 1 < beta) :
    ∃ h : ℂ → ℂ, IsOzakiUmezawaAnalytic beta h ∧ ¬ Complex.IsSchlicht h :=
  ⟨ozakiUmezawaExtremalAnalytic beta,
    isOzakiUmezawaAnalytic_ozakiUmezawaExtremalAnalytic (zero_lt_one.trans hbeta),
    not_isSchlicht_ozakiUmezawaExtremalAnalytic_of_one_lt hbeta⟩

end OzakiUmezawaAnalytic

/-! ### Harmonic Ozaki–Umezawa class and sharp pre-Schwarzian norm estimate -/

section HarmonicOzakiUmezawa

/-- Normalized sense-preserving harmonic mappings $f = h + \overline{g}$ on `Metric.ball (0 : ℂ) 1`
whose analytic part $h$ belongs to the Ozaki–Umezawa class $\mathcal{G}(\beta)$. -/
def IsHarmonicOzakiUmezawa (beta : ℝ) (h g : ℂ → ℂ) : Prop :=
  IsNormalizedSensePreservingHarmonic h g ∧ IsOzakiUmezawaAnalytic beta h
/-- Definitional formula for `IsHarmonicOzakiUmezawa`. -/
theorem isHarmonicOzakiUmezawa_def (beta : ℝ) (h g : ℂ → ℂ) :
    IsHarmonicOzakiUmezawa beta h g ↔
      IsNormalizedSensePreservingHarmonic h g ∧ IsOzakiUmezawaAnalytic beta h := Iff.rfl
/-- Definitional characterization of `IsHarmonicOzakiUmezawa`. -/
@[simp, grind =]
theorem isHarmonicOzakiUmezawa_iff {beta : ℝ} {h g : ℂ → ℂ} :
    IsHarmonicOzakiUmezawa beta h g ↔
      IsNormalizedSensePreservingHarmonic h g ∧ IsOzakiUmezawaAnalytic beta h := Iff.rfl
/-- Sense-preserving harmonic projection of `IsHarmonicOzakiUmezawa`. -/
theorem IsHarmonicOzakiUmezawa.isNormalizedSensePreservingHarmonic {beta : ℝ} {h g : ℂ → ℂ}
    (hf : IsHarmonicOzakiUmezawa beta h g) : IsNormalizedSensePreservingHarmonic h g := hf.1
/-- Ozaki–Umezawa analytic-part projection of `IsHarmonicOzakiUmezawa`. -/
theorem IsHarmonicOzakiUmezawa.isOzakiUmezawaAnalytic {beta : ℝ} {h g : ℂ → ℂ}
    (hf : IsHarmonicOzakiUmezawa beta h g) : IsOzakiUmezawaAnalytic beta h := hf.2
/-- Strict positivity `0 < beta` for `IsHarmonicOzakiUmezawa beta h g`. -/
theorem IsHarmonicOzakiUmezawa.beta_pos {beta : ℝ} {h g : ℂ → ℂ}
    (hf : IsHarmonicOzakiUmezawa beta h g) : 0 < beta := hf.2.beta_pos
/-- With zero co-analytic part, `IsHarmonicOzakiUmezawa beta h 0 ↔ IsOzakiUmezawaAnalytic beta h`.
-/
theorem isHarmonicOzakiUmezawa_zero_right {beta : ℝ} {h : ℂ → ℂ} :
    IsHarmonicOzakiUmezawa beta h 0 ↔ IsOzakiUmezawaAnalytic beta h := by
  rw [isHarmonicOzakiUmezawa_iff, isNormalizedSensePreservingHarmonic_zero_right]
  exact ⟨fun h1 ↦ h1.2, fun hh ↦ ⟨⟨hh.isNormalizedAnalytic, hh.isLocallyUnivalent⟩, hh⟩⟩
/-- **Pointwise radial-dilatation bound:** for every `(h, g)` satisfying
`IsHarmonicOzakiUmezawa beta h g` and every `z ∈ Metric.ball (0 : ℂ) 1`,
`(1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖` is at most
`beta * (1 + ‖z‖) + ‖secondComplexDilatation h g z‖`. -/
theorem IsHarmonicOzakiUmezawa.one_sub_norm_sq_mul_norm_harmonicPreSchwarzian_le_add_norm_dilatation
    {beta : ℝ} {h g : ℂ → ℂ} (hf : IsHarmonicOzakiUmezawa beta h g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖ ≤
      beta * (1 + ‖z‖) + ‖secondComplexDilatation h g z‖ := by
  let ω := secondComplexDilatation h g
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hpos2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hω1 : ‖ω z‖ < 1 := hf.1.norm_secondComplexDilatation_lt_one hz
  have hposω : 0 < 1 - ‖ω z‖ ^ 2 := by nlinarith [norm_nonneg (ω z)]
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le
    hf.1.differentiableOn_secondComplexDilatation hf.1.mapsTo_secondComplexDilatation hz
  have hsp_mul : (1 - ‖z‖ ^ 2) * (‖deriv ω z‖ / (1 - ‖ω z‖ ^ 2)) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hsp hpos2.le
    rwa [mul_one_div_cancel hpos2.ne'] at hmul
  have hden_norm : ‖(1 : ℂ) - (‖ω z‖ : ℂ) ^ 2‖ = 1 - ‖ω z‖ ^ 2 := by
    have hcast : (1 : ℂ) - (‖ω z‖ : ℂ) ^ 2 = ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hposω.le]
  have hterm2 : (1 - ‖z‖ ^ 2) * ‖deriv ω z * conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2)‖ ≤ ‖ω z‖ := by
    rw [norm_div, norm_mul, Complex.norm_conj, hden_norm,
      show (1 - ‖z‖ ^ 2) * (‖deriv ω z‖ * ‖ω z‖ / (1 - ‖ω z‖ ^ 2)) =
        ((1 - ‖z‖ ^ 2) * (‖deriv ω z‖ / (1 - ‖ω z‖ ^ 2))) * ‖ω z‖ by ring]
    exact mul_le_of_le_one_left (norm_nonneg _) hsp_mul
  have hterm1 : (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian h z‖ ≤ beta * (1 + ‖z‖) := by
    calc
      (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian h z‖
          ≤ (1 - ‖z‖ ^ 2) * (beta / (1 - ‖z‖)) :=
            mul_le_mul_of_nonneg_left (hf.2.norm_preSchwarzian_le hz) hpos2.le
      _ = beta * (1 + ‖z‖) := by
            rw [show 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring]; field_simp [hpos1.ne']
  have htri : ‖harmonicPreSchwarzian h g z‖ ≤
      ‖Complex.preSchwarzian h z‖ + ‖deriv ω z * conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2)‖ := by
    rw [harmonicPreSchwarzian_apply]; exact norm_sub_le _ _
  calc
    (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖
        ≤ (1 - ‖z‖ ^ 2) *
            (‖Complex.preSchwarzian h z‖ + ‖deriv ω z * conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2)‖) :=
          mul_le_mul_of_nonneg_left htri hpos2.le
    _ = (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian h z‖ +
          (1 - ‖z‖ ^ 2) * ‖deriv ω z * conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2)‖ := mul_add _ _ _
    _ ≤ beta * (1 + ‖z‖) + ‖ω z‖ := add_le_add hterm1 hterm2
/-- Pointwise strict bound `(1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖ < 2 * beta + 1` on
`Metric.ball (0 : ℂ) 1` for `IsHarmonicOzakiUmezawa beta h g`. -/
theorem IsHarmonicOzakiUmezawa.one_sub_norm_sq_mul_norm_harmonicPreSchwarzian_lt
    {beta : ℝ} {h g : ℂ → ℂ} (hf : IsHarmonicOzakiUmezawa beta h g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian h g z‖ < 2 * beta + 1 := by
  have hle := hf.one_sub_norm_sq_mul_norm_harmonicPreSchwarzian_le_add_norm_dilatation hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hω1 : ‖secondComplexDilatation h g z‖ < 1 := hf.1.norm_secondComplexDilatation_lt_one hz
  nlinarith [hf.beta_pos]
/-- Every `(h, g)` in `IsHarmonicOzakiUmezawa beta` has harmonic pre-Schwarzian bounded by
`2 * beta + 1`. -/
theorem IsHarmonicOzakiUmezawa.isHarmonicPreSchwarzianBoundedBy {beta : ℝ} {h g : ℂ → ℂ}
    (hf : IsHarmonicOzakiUmezawa beta h g) :
    IsHarmonicPreSchwarzianBoundedBy h g (2 * beta + 1) :=
  fun _ hz ↦ (hf.one_sub_norm_sq_mul_norm_harmonicPreSchwarzian_lt hz).le
/-- Every `(h, g)` in `IsHarmonicOzakiUmezawa beta` has finite harmonic pre-Schwarzian norm. -/
theorem IsHarmonicOzakiUmezawa.hasFiniteHarmonicPreSchwarzianNorm {beta : ℝ} {h g : ℂ → ℂ}
    (hf : IsHarmonicOzakiUmezawa beta h g) : HasFiniteHarmonicPreSchwarzianNorm h g :=
  hf.isHarmonicPreSchwarzianBoundedBy.hasFiniteHarmonicPreSchwarzianNorm
/-- **Harmonic pre-Schwarzian norm upper bound on $\mathcal{G}(\beta)$:** if `(h, g)` belongs to
`IsHarmonicOzakiUmezawa beta`, then `harmonicPreSchwarzianNorm h g ≤ 2 * beta + 1`. -/
theorem IsHarmonicOzakiUmezawa.harmonicPreSchwarzianNorm_le {beta : ℝ} {h g : ℂ → ℂ}
    (hf : IsHarmonicOzakiUmezawa beta h g) : harmonicPreSchwarzianNorm h g ≤ 2 * beta + 1 :=
  hf.isHarmonicPreSchwarzianBoundedBy.harmonicPreSchwarzianNorm_le
/-- The Möbius disk automorphism $\omega_t(z) = (z - t) / (1 - t z)$ used as the extremal second
complex dilatation for $t \in (-1, 1)$. -/
noncomputable def ozakiUmezawaExtremalDilatation (t : ℝ) (z : ℂ) : ℂ :=
  (z - (t : ℂ)) / (1 - (t : ℂ) * z)
/-- Function-level unfolding of `ozakiUmezawaExtremalDilatation`. -/
theorem ozakiUmezawaExtremalDilatation_def (t : ℝ) :
    ozakiUmezawaExtremalDilatation t = fun z ↦ (z - (t : ℂ)) / (1 - (t : ℂ) * z) := rfl
/-- Pointwise evaluation of `ozakiUmezawaExtremalDilatation`. -/
@[simp, grind =]
theorem ozakiUmezawaExtremalDilatation_apply (t : ℝ) (z : ℂ) :
    ozakiUmezawaExtremalDilatation t z = (z - (t : ℂ)) / (1 - (t : ℂ) * z) := rfl
private lemma normSq_one_sub_mul_sub_normSq_sub (t : ℝ) (z : ℂ) :
    Complex.normSq (1 - (t : ℂ) * z) - Complex.normSq (z - (t : ℂ)) =
      (1 - t ^ 2) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
    Complex.mul_im, add_zero, zero_sub]
  ring
private lemma one_sub_real_mul_ne_zero {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - (t : ℂ) * z ≠ 0 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hprod : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hz1.le (abs_nonneg t)).trans_lt (by linarith [abs_lt.mpr ht])
  intro h0
  rw [(sub_eq_zero.mp h0).symm, norm_one] at hprod; exact lt_irrefl 1 hprod
private lemma hasDerivAt_ozakiUmezawaExtremalDilatation {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (ozakiUmezawaExtremalDilatation t)
      (((1 - t ^ 2 : ℝ) : ℂ) / (1 - (t : ℂ) * z) ^ 2) z := by
  have hden_ne := one_sub_real_mul_ne_zero ht hz
  have hnum : HasDerivAt (fun w : ℂ ↦ w - (t : ℂ)) 1 z := (hasDerivAt_id z).sub_const (t : ℂ)
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub 1
  refine (hnum.div hden hden_ne).congr_deriv ?_
  push_cast; congr 1; ring
/-- For `t ∈ (-1, 1)`, `ozakiUmezawaExtremalDilatation t` is holomorphic on `Metric.ball 0 1`. -/
theorem differentiableOn_ozakiUmezawaExtremalDilatation {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableOn ℂ (ozakiUmezawaExtremalDilatation t) (Metric.ball 0 1) := fun _ hz ↦
  (hasDerivAt_ozakiUmezawaExtremalDilatation ht hz).differentiableAt.differentiableWithinAt
/-- For `t ∈ (-1, 1)`, `ozakiUmezawaExtremalDilatation t` maps `Metric.ball 0 1` into itself. -/
theorem mapsTo_ozakiUmezawaExtremalDilatation {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    MapsTo (ozakiUmezawaExtremalDilatation t) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, ozakiUmezawaExtremalDilatation_apply, norm_div]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_pos : 0 < ‖1 - (t : ℂ) * z‖ := norm_pos_iff.mpr (one_sub_real_mul_ne_zero ht hz)
  rw [div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hz2 : 0 < 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  linarith [normSq_one_sub_mul_sub_normSq_sub t z, mul_pos ht2 hz2]
/-- Complex derivative of `ozakiUmezawaExtremalDilatation t` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_ozakiUmezawaExtremalDilatation {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (ozakiUmezawaExtremalDilatation t) z =
      ((1 - t ^ 2 : ℝ) : ℂ) / (1 - (t : ℂ) * z) ^ 2 :=
  (hasDerivAt_ozakiUmezawaExtremalDilatation ht hz).deriv
/-- Exact Möbius-dilatation quotient identity on `Metric.ball (0 : ℂ) 1`:
$\omega_t'(z)\overline{\omega_t(z)} / (1 - |\omega_t(z)|^2)
  = (\overline{z} - t) / ((1 - t z)(1 - |z|^2))$. -/
theorem deriv_mul_conj_div_one_sub_norm_sq_ozakiUmezawaExtremalDilatation
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (ozakiUmezawaExtremalDilatation t) z * conj (ozakiUmezawaExtremalDilatation t z) /
        (1 - (‖ozakiUmezawaExtremalDilatation t z‖ : ℂ) ^ 2) =
      (conj z - (t : ℂ)) / ((1 - (t : ℂ) * z) * (1 - (‖z‖ : ℂ) ^ 2)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_ne := one_sub_real_mul_ne_zero ht hz
  have hcden_ne : conj (1 - (t : ℂ) * z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hden_ne
  have ht2_ne : ((1 - t ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [ht.1, ht.2])
  have hz2_ne : (1 : ℂ) - (‖z‖ : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    simpa using Complex.ofReal_ne_zero.mpr hpos.ne'
  have hdef : (1 : ℂ) - (‖ozakiUmezawaExtremalDilatation t z‖ : ℂ) ^ 2 =
      ((1 - t ^ 2 : ℝ) : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) /
        ((1 - (t : ℂ) * z) * conj (1 - (t : ℂ) * z)) := by
    have hns_den : Complex.normSq (1 - (t : ℂ) * z) ≠ 0 := (Complex.normSq_pos.mpr hden_ne).ne'
    have hreal : 1 - ‖ozakiUmezawaExtremalDilatation t z‖ ^ 2 =
        (1 - t ^ 2) * (1 - ‖z‖ ^ 2) / Complex.normSq (1 - (t : ℂ) * z) := by
      rw [ozakiUmezawaExtremalDilatation_apply, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq z, one_sub_div hns_den,
        normSq_one_sub_mul_sub_normSq_sub t z]
    have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hreal
    have hmulc : ((Complex.normSq (1 - (t : ℂ) * z) : ℝ) : ℂ) =
        (1 - (t : ℂ) * z) * conj (1 - (t : ℂ) * z) := (Complex.mul_conj _).symm
    exact (by push_cast at hcast ⊢; rw [hmulc] at hcast; exact hcast)
  rw [deriv_ozakiUmezawaExtremalDilatation ht hz, hdef, ozakiUmezawaExtremalDilatation_apply,
    map_div₀, map_sub, Complex.conj_ofReal]
  field_simp [hden_ne, hcden_ne, ht2_ne, hz2_ne]
/-- The extremal co-analytic part $g_{\beta, t}$ associated with `ozakiUmezawaExtremalAnalytic beta`
and dilatation `ozakiUmezawaExtremalDilatation t`. -/
noncomputable def ozakiUmezawaExtremalCoanalytic (beta t : ℝ) : ℂ → ℂ :=
  coanalyticOfDilatation (ozakiUmezawaExtremalAnalytic beta) (ozakiUmezawaExtremalDilatation t)
/-- Function-level unfolding of `ozakiUmezawaExtremalCoanalytic`. -/
theorem ozakiUmezawaExtremalCoanalytic_def (beta t : ℝ) :
    ozakiUmezawaExtremalCoanalytic beta t =
      coanalyticOfDilatation (ozakiUmezawaExtremalAnalytic beta)
        (ozakiUmezawaExtremalDilatation t) := rfl
/-- Pointwise evaluation of `ozakiUmezawaExtremalCoanalytic`. -/
@[simp, grind =]
theorem ozakiUmezawaExtremalCoanalytic_apply (beta t : ℝ) (z : ℂ) :
    ozakiUmezawaExtremalCoanalytic beta t z =
      coanalyticOfDilatation (ozakiUmezawaExtremalAnalytic beta)
        (ozakiUmezawaExtremalDilatation t) z := rfl
/-- For every `0 < beta` and `t ∈ (-1, 1)`, the extremal pair belongs to
`IsHarmonicOzakiUmezawa beta`. -/
theorem isHarmonicOzakiUmezawa_ozakiUmezawaExtremal {beta t : ℝ}
    (hbeta : 0 < beta) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    IsHarmonicOzakiUmezawa beta (ozakiUmezawaExtremalAnalytic beta)
      (ozakiUmezawaExtremalCoanalytic beta t) := by
  have hh := isOzakiUmezawaAnalytic_ozakiUmezawaExtremalAnalytic hbeta
  exact ⟨isNormalizedSensePreservingHarmonic_coanalyticOfDilatation
    hh.isNormalizedAnalytic hh.isLocallyUnivalent
    (differentiableOn_ozakiUmezawaExtremalDilatation ht)
    (mapsTo_ozakiUmezawaExtremalDilatation ht), hh⟩
/-- Closed-form harmonic pre-Schwarzian of the extremal family on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicPreSchwarzian_ozakiUmezawaExtremal {beta t : ℝ}
    (hbeta : 0 < beta) (ht : t ∈ Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    harmonicPreSchwarzian (ozakiUmezawaExtremalAnalytic beta)
        (ozakiUmezawaExtremalCoanalytic beta t) z =
      -(beta : ℂ) / (1 - z) - (conj z - (t : ℂ)) / ((1 - (t : ℂ) * z) * (1 - (‖z‖ : ℂ) ^ 2)) := by
  have hh := isOzakiUmezawaAnalytic_ozakiUmezawaExtremalAnalytic hbeta
  have hω_eq : EqOn (secondComplexDilatation (ozakiUmezawaExtremalAnalytic beta)
      (ozakiUmezawaExtremalCoanalytic beta t))
      (ozakiUmezawaExtremalDilatation t) (Metric.ball 0 1) :=
    fun _ hw ↦ secondComplexDilatation_coanalyticOfDilatation hh.isLocallyUnivalent
      (differentiableOn_ozakiUmezawaExtremalDilatation ht) hw
  rw [harmonicPreSchwarzian_apply,
    preSchwarzian_ozakiUmezawaExtremalAnalytic (by linarith) hz,
    hω_eq hz, (hω_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
    deriv_mul_conj_div_one_sub_norm_sq_ozakiUmezawaExtremalDilatation ht hz]
/-- **Exact harmonic pre-Schwarzian norm evaluation on the extremal family:** for every `0 < beta`
and every `t ∈ (-1, 1)`, the extremal harmonic mapping has pre-Schwarzian norm `2 * beta + 1`. -/
theorem harmonicPreSchwarzianNorm_ozakiUmezawaExtremal {beta t : ℝ}
    (hbeta : 0 < beta) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    harmonicPreSchwarzianNorm (ozakiUmezawaExtremalAnalytic beta)
      (ozakiUmezawaExtremalCoanalytic beta t) = 2 * beta + 1 := by
  have hf := isHarmonicOzakiUmezawa_ozakiUmezawaExtremal hbeta ht
  refine le_antisymm hf.harmonicPreSchwarzianNorm_le (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hbdd := hf.hasFiniteHarmonicPreSchwarzianNorm
  let ψ : ℝ → ℝ := fun r ↦ beta * (1 + r) + (r - t) / (1 - t * r)
  have hcont : ContinuousAt ψ 1 :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).add
      ((continuousAt_id.sub continuousAt_const).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by linarith [ht.2]))
  have hψ1 : ψ 1 = 2 * beta + 1 := by
    dsimp only [ψ]; field_simp [show 1 - t ≠ 0 by linarith [ht.2]]; ring
  have htend : Tendsto ψ (𝓝[<] 1) (𝓝 (2 * beta + 1)) := by
    rw [← hψ1]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_ball : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds one_pos), self_mem_nhdsWithin]
      with r hr0 hr1 using ⟨le_of_lt hr0, hr1⟩
  have hmem_gt : 2 * beta + 1 ∈ Ioi (2 * beta + 1 - ε) := mem_Ioi.mpr (by linarith)
  obtain ⟨r, ⟨hr0, hr1⟩, hgt⟩ :=
    (hev_ball.and (htend.eventually (isOpen_Ioi.mem_nhds hmem_gt))).exists
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have hcsup : (1 - ‖(r : ℂ)‖ ^ 2) *
      ‖harmonicPreSchwarzian (ozakiUmezawaExtremalAnalytic beta)
        (ozakiUmezawaExtremalCoanalytic beta t) (r : ℂ)‖ ≤
      harmonicPreSchwarzianNorm (ozakiUmezawaExtremalAnalytic beta)
        (ozakiUmezawaExtremalCoanalytic beta t) := by
    rw [harmonicPreSchwarzianNorm_def]; exact le_csSup hbdd ⟨(r : ℂ), hz, rfl⟩
  have hval : (1 - ‖(r : ℂ)‖ ^ 2) *
      ‖harmonicPreSchwarzian (ozakiUmezawaExtremalAnalytic beta)
        (ozakiUmezawaExtremalCoanalytic beta t) (r : ℂ)‖ = |ψ r| := by
    rw [harmonicPreSchwarzian_ozakiUmezawaExtremal hbeta ht hz]
    have hnormr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    have h1r2_ne : 1 - r ^ 2 ≠ 0 := by nlinarith
    have h1tr_pos : 0 < 1 - t * r := by
      have habs : |t * r| < 1 := by
        rw [abs_mul, abs_of_nonneg hr0]
        exact (mul_le_mul_of_nonneg_left hr1.le (abs_nonneg t)).trans_lt
          (by linarith [abs_lt.mpr ht])
      linarith [(abs_lt.mp habs).2]
    have hexpr : (-(beta : ℂ) / (1 - (r : ℂ)) -
        (conj (r : ℂ) - (t : ℂ)) / ((1 - (t : ℂ) * (r : ℂ)) * (1 - (‖(r : ℂ)‖ : ℂ) ^ 2))) =
        ((-ψ r / (1 - r ^ 2) : ℝ) : ℂ) := by
      rw [hnormr, Complex.conj_ofReal]; dsimp only [ψ]; push_cast
      have hc1 : (1 : ℂ) - (r : ℂ) ≠ 0 := by exact_mod_cast h1r_ne
      have hc2 : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1r2_ne
      have hc3 : (1 : ℂ) - (t : ℂ) * (r : ℂ) ≠ 0 := by exact_mod_cast h1tr_pos.ne'
      field_simp [hc1, hc2, hc3]; ring
    rw [hexpr, hnormr, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by nlinarith : 0 < 1 - r ^ 2)]
    field_simp [h1r2_ne]
  rw [hval] at hcsup
  linarith [le_abs_self (ψ r)]
/-- **Sharp attainment of the harmonic pre-Schwarzian bound:** for every `0 < beta`, there exists a
normalized sense-preserving harmonic mapping `(h, g)` in `IsHarmonicOzakiUmezawa beta` attaining
`harmonicPreSchwarzianNorm h g = 2 * beta + 1`. -/
theorem exists_isHarmonicOzakiUmezawa_harmonicPreSchwarzianNorm_eq {beta : ℝ} (hbeta : 0 < beta) :
    ∃ h g : ℂ → ℂ, IsHarmonicOzakiUmezawa beta h g ∧
      harmonicPreSchwarzianNorm h g = 2 * beta + 1 :=
  ⟨ozakiUmezawaExtremalAnalytic beta, ozakiUmezawaExtremalCoanalytic beta 0,
    isHarmonicOzakiUmezawa_ozakiUmezawaExtremal hbeta ⟨by norm_num, by norm_num⟩,
    harmonicPreSchwarzianNorm_ozakiUmezawaExtremal hbeta ⟨by norm_num, by norm_num⟩⟩
/-- Left-hand limit along the Möbius-dilatation extremal family as $t \to 1^-$:
$\lim_{t \to 1^-} \|P_{f_{\beta, t}}\| = 2\beta + 1$. -/
theorem tendsto_harmonicPreSchwarzianNorm_ozakiUmezawaExtremal_nhdsLT_one {beta : ℝ}
    (hbeta : 0 < beta) :
    Tendsto (fun t : ℝ ↦ harmonicPreSchwarzianNorm (ozakiUmezawaExtremalAnalytic beta)
      (ozakiUmezawaExtremalCoanalytic beta t)) (𝓝[<] 1) (𝓝 (2 * beta + 1)) := by
  refine tendsto_const_nhds.congr' ?_
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Ioi (-1 : ℝ), isOpen_Ioi.mem_nhds (by norm_num), fun t ht ↦ ⟨ht.1, ht.2⟩⟩
  filter_upwards [hmem] with t ht
  exact (harmonicPreSchwarzianNorm_ozakiUmezawaExtremal hbeta ht).symm
/-- **Class maximum characterization:** for every `0 < beta`, `2 * beta + 1` is the greatest value
of `harmonicPreSchwarzianNorm h g` over all `(h, g)` satisfying `IsHarmonicOzakiUmezawa beta h g`.
-/
theorem isGreatest_harmonicPreSchwarzianNorm_isHarmonicOzakiUmezawa {beta : ℝ} (hbeta : 0 < beta) :
    IsGreatest
      {x : ℝ | ∃ h g : ℂ → ℂ, IsHarmonicOzakiUmezawa beta h g ∧
        x = harmonicPreSchwarzianNorm h g}
      (2 * beta + 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h, g, hf, heq⟩ := exists_isHarmonicOzakiUmezawa_harmonicPreSchwarzianNorm_eq hbeta
    exact ⟨h, g, hf, heq.symm⟩
  · rintro _ ⟨h, g, hf, rfl⟩
    exact hf.harmonicPreSchwarzianNorm_le
/-- **Exact supremum over the harmonic Ozaki–Umezawa class:** for every `0 < beta`,
$\sup_{(h, g) \in \mathcal{G}_{\mathrm{harm}}(\beta)} \|P_{h + \overline{g}}\| = 2\beta + 1$. -/
theorem sSup_harmonicPreSchwarzianNorm_isHarmonicOzakiUmezawa {beta : ℝ} (hbeta : 0 < beta) :
    sSup {x : ℝ | ∃ h g : ℂ → ℂ, IsHarmonicOzakiUmezawa beta h g ∧
      x = harmonicPreSchwarzianNorm h g} = 2 * beta + 1 :=
  (isGreatest_harmonicPreSchwarzianNorm_isHarmonicOzakiUmezawa hbeta).csSup_eq

end HarmonicOzakiUmezawa

end Papers.arxiv_2412_18284
