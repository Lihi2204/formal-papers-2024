module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Alberto Reyes Peña, Olimpio Hiroshi
   Miyagaki, Rodrigo da Silva Rodrigues, "Nonexistence results for a degenerate Goursat type
   Problem", arXiv:2411.03970 (v1), https://arxiv.org/abs/2411.03970. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03970.Pohozaev
public import PaperLib.Analysis.Sobolev.Hardy.WeightedLebesgue

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Interval

/-!
# Hardy–Sobolev Reduction and Characteristic Boundary Positivity for `arXiv:2411.03970v1`

Formalizes Lemma 2 (`\label{HSI}`, Opic–Kufner Hardy–Sobolev inequality), the `1D` `(1 - τ) ^ c`
integration by parts and weighted Hardy–Sobolev inequality, Step 3 (`σ₁, σ₂` positivity via
`D`-starlikeness), and Steps 4–5 (`BC, BC'` boundary positivity) from `arXiv:2411.03970v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_03970.lemma2_hardy_sobolev`,
  `Papers.arxiv_2411_03970.lemma2_hardy_sobolev_l2`:
  Lemma 2 (`\label{HSI}`, Opic–Kufner 1990 Theorem 1.14) and its `L²` Bochner corollary.
* `Papers.arxiv_2411_03970.ibp_oneSub_pow_mul_deriv`,
  `Papers.arxiv_2411_03970.hardySupFunctional_oneSub_le`,
  `Papers.arxiv_2411_03970.hardy_oneSub_ineq`:
  `1D` `(1 - τ) ^ c` weighted integration by parts and quadratic Hardy–Sobolev lower bound.
* `Papers.arxiv_2411_03970.fluxFun_gellerstedtFlux_poly_arc`,
  `Papers.arxiv_2411_03970.pohozaev_poly_arc_oneSub_eq`,
  `Papers.arxiv_2411_03970.pohozaev_poly_arc_id_eq`:
  explicit tangential flux formulas on polynomial characteristic arcs `BC, BC', BC''`.
* `Papers.arxiv_2411_03970.domain1_sigma1_pohozaev_nonneg`,
  `Papers.arxiv_2411_03970.domain2_sigma2_pohozaev_nonneg`,
  `Papers.arxiv_2411_03970.domain1_BC_pohozaev_nonneg`,
  `Papers.arxiv_2411_03970.domain2_BC_pohozaev_nonneg`:
  nonnegativity of all nonvanishing boundary integrals on `Ω₁` and `Ω₂`.

## Source correspondence

* Section 4 (`\label{Sec4}`, `L821–1051`): Lemma 2, Step 3 on `σ₁, σ₂`, and
  Steps 4–5 on `BC, BC'`.

## Formalization notes

Uses the positive-base characteristic parametrizations documented in
`Papers/arxiv_2411_03970/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03970

open Complex Filter MeasureTheory Metric MixedTypePDE Set TauCeti TauCeti.Contour TauCeti.Green
open PaperLib.Green
open scoped ENNReal Topology

/-! ### 1. Lemma 2: Opic–Kufner Hardy–Sobolev Inequality -/

section Lemma2

/-- **Lemma 2**: Opic–Kufner weighted Hardy–Sobolev characterization on `(a, b)`
for `1 < p ≤ q < ∞` and positive weights `v, w`, including the sharp constant equivalence
`M_L ≤ C_L ≤ r(p, q) M_L`. -/
theorem lemma2_hardy_sobolev {p q a b : ℝ} (hab : a < b) (hp : 1 < p) (hpq : p ≤ q)
    {v w : ℝ → ℝ} (hv : IsPositiveWeightOn v a b) (hw : IsPositiveWeightOn w a b) :
    ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ φ : ℝ → ℝ, IsLocallyAbsContOnIoo φ a b →
        (∫⁻ x in Ioo a b, ENNReal.ofReal (|φ x| ^ q * w x)) ^ (1 / q) ≤
          C * (∫⁻ x in Ioo a b, ENNReal.ofReal (|deriv φ x| ^ p * v x)) ^ (1 / p)) ↔
        hardySobolevSupFunctional p q v w a b < ⊤) ∧
      (let S : Set ℝ≥0∞ := {C : ℝ≥0∞ | ∀ φ : ℝ → ℝ, IsLocallyAbsContOnIoo φ a b →
        (∫⁻ x in Ioo a b, ENNReal.ofReal (|φ x| ^ q * w x)) ^ (1 / q) ≤
          C * (∫⁻ x in Ioo a b, ENNReal.ofReal (|deriv φ x| ^ p * v x)) ^ (1 / p)}
      hardySobolevSupFunctional p q v w a b ≤ sInf S ∧
        sInf S ≤ ENNReal.ofReal (hardySobolevConstant p q) *
          hardySobolevSupFunctional p q v w a b) := by
  have hq : 0 < q := zero_lt_one.trans (hp.trans_le hpq)
  constructor
  · constructor
    · rintro ⟨C, hC_top, hC⟩
      exact (hardySobolevSupFunctional_le_of_lintegral_rpow_mul_le hab hp hq hv hw hC).trans_lt
        hC_top
    · intro hM
      refine ⟨ENNReal.ofReal (hardySobolevConstant p q) * hardySobolevSupFunctional p q v w a b,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM, fun φ hφ ↦ ?_⟩
      exact lintegral_rpow_mul_le_of_isLocallyAbsContOnIoo hab hp hpq hv hw hφ
  · dsimp only
    refine ⟨le_sInf fun C hC ↦
        hardySobolevSupFunctional_le_of_lintegral_rpow_mul_le hab hp hq hv hw hC,
      sInf_le fun φ hφ ↦ lintegral_rpow_mul_le_of_isLocallyAbsContOnIoo hab hp hpq hv hw hφ⟩

/-- Real Bochner `L²` corollary of Lemma 2 on `(a, b)`. -/
theorem lemma2_hardy_sobolev_l2 {a b : ℝ} (hab : a < b) {v w φ : ℝ → ℝ}
    (hv : IsPositiveWeightOn v a b) (hw : IsPositiveWeightOn w a b)
    (hφ : IsLocallyAbsContOnIoo φ a b) (hM : hardySobolevSupFunctional 2 2 v w a b ≠ ⊤)
    (hint : IntervalIntegrable (fun x ↦ |deriv φ x| ^ 2 * v x) volume a b) :
    Real.sqrt (∫ x in a..b, |φ x| ^ 2 * w x) ≤
      2 * (hardySobolevSupFunctional 2 2 v w a b).toReal *
        Real.sqrt (∫ x in a..b, |deriv φ x| ^ 2 * v x) :=
  integral_rpow_mul_le_of_isLocallyAbsContOnIoo_two hab hv hw hφ hM hint

end Lemma2

/-! ### 2. 1D Weighted `(1 - τ) ^ c` Integration by Parts and Hardy–Sobolev Inequality -/

section OneSubHardy

private lemma continuousOn_oneSub_rpow_of_nonneg {e a b : ℝ} (he : 0 ≤ e) :
    ContinuousOn (fun τ : ℝ ↦ (1 - τ) ^ e) (Icc a b) := by
  rcases he.eq_or_lt with rfl | he_pos
  · simpa only [Real.rpow_zero] using continuousOn_const
  · exact ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr he_pos.le).continuousOn

private lemma continuousOn_deriv_of_contDiffOn {V : Set ℝ} {φ : ℝ → ℝ} (hV : IsOpen V)
    (hφ : ContDiffOn ℝ 1 φ V) : ContinuousOn (deriv φ) V := by
  have hfd : ContinuousOn (fderiv ℝ φ) V := hφ.continuousOn_fderiv_of_isOpen hV le_rfl
  refine ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hfd).congr
    fun x hx ↦ ?_
  exact (((hφ x hx).contDiffAt
    (hV.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt.deriv

/-- Integration by parts for `(1 - τ) ^ c * φ τ * deriv φ τ` on `[0, 1]` when `1 ≤ c` and
`φ 0 = 0`. -/
theorem ibp_oneSub_pow_mul_deriv {c : ℝ} (hc : 1 ≤ c) {V : Set ℝ} {φ : ℝ → ℝ}
    (hV : IsOpen V) (hsub : Icc 0 1 ⊆ V) (hφ : ContDiffOn ℝ 1 φ V) (hφ0 : φ 0 = 0) :
    IntervalIntegrable (fun τ ↦ (1 - τ) ^ c * φ τ * deriv φ τ) volume 0 1 ∧
      IntervalIntegrable (fun τ ↦ (1 - τ) ^ (c - 1) * (φ τ) ^ 2) volume 0 1 ∧
      ∫ τ in (0 : ℝ)..1, (1 - τ) ^ c * φ τ * deriv φ τ =
        (c / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (c - 1) * (φ τ) ^ 2 := by
  have hφc : ContinuousOn φ (Icc 0 1) := hφ.continuousOn.mono hsub
  have hdφc : ContinuousOn (deriv φ) (Icc 0 1) := (continuousOn_deriv_of_contDiffOn hV hφ).mono hsub
  have hwc : ContinuousOn (fun τ : ℝ ↦ (1 - τ) ^ (c - 1)) (Icc 0 1) :=
    continuousOn_oneSub_rpow_of_nonneg (sub_nonneg.mpr hc)
  have hvc : ContinuousOn (fun τ : ℝ ↦ (1 - τ) ^ c) (Icc 0 1) :=
    continuousOn_oneSub_rpow_of_nonneg (zero_le_one.trans hc)
  have hint1 : IntervalIntegrable (fun τ ↦ (1 - τ) ^ c * φ τ * deriv φ τ) volume 0 1 :=
    ((hvc.mul hφc).mul hdφc).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun τ ↦ (1 - τ) ^ (c - 1) * (φ τ) ^ 2) volume 0 1 :=
    (hwc.mul (hφc.pow 2)).intervalIntegrable_of_Icc zero_le_one
  let g : ℝ → ℝ := fun τ ↦ (1 - τ) ^ c * (φ τ) ^ 2
  let g' : ℝ → ℝ := fun τ ↦
    -c * ((1 - τ) ^ (c - 1) * (φ τ) ^ 2) + 2 * ((1 - τ) ^ c * φ τ * deriv φ τ)
  have hg_cont : ContinuousOn g (Icc 0 1) := hvc.mul (hφc.pow 2)
  have hg_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
    have h1τ : (1 - τ : ℝ) ≠ 0 := sub_ne_zero.mpr hτ.2.ne'
    have hd1 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ c) (-c * (1 - τ) ^ (c - 1)) τ :=
      (((Real.hasDerivAt_rpow_const (Or.inl h1τ)).comp τ
        ((hasDerivAt_id τ).const_sub 1)).congr_deriv (by ring))
    have hφ_at : DifferentiableAt ℝ φ τ :=
      ((hφ _ (hsub (Ioo_subset_Icc_self hτ))).contDiffAt
        (hV.mem_nhds (hsub (Ioo_subset_Icc_self hτ)))).differentiableAt one_ne_zero
    have hd2 : HasDerivAt (fun r ↦ (φ r) ^ 2) (2 * φ τ * deriv φ τ) τ :=
      ((hasDerivAt_pow 2 (φ τ)).comp τ hφ_at.hasDerivAt).congr_deriv (by push_cast; ring)
    exact (hd1.mul hd2).congr_deriv (by dsimp [g']; ring)
  have hg'_int : IntervalIntegrable g' volume 0 1 :=
    (hint2.const_mul (-c)).add (hint1.const_mul 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hg_deriv
    hg'_int
  have hg1 : g 1 = 0 := by
    dsimp [g]; rw [sub_self, Real.zero_rpow (by linarith), zero_mul]
  have hg0 : g 0 = 0 := by dsimp [g]; rw [hφ0]; ring
  rw [hg1, hg0, sub_zero] at hftc
  have hsplit : ∫ τ in (0 : ℝ)..1, g' τ =
      -c * (∫ τ in (0 : ℝ)..1, (1 - τ) ^ (c - 1) * (φ τ) ^ 2) +
        2 * ∫ τ in (0 : ℝ)..1, (1 - τ) ^ c * φ τ * deriv φ τ := by
    dsimp [g']
    rw [intervalIntegral.integral_add (hint2.const_mul (-c)) (hint1.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine ⟨hint1, hint2, ?_⟩
  linarith [hftc, hsplit]

private lemma isPositiveWeightOn_oneSub_pow {e : ℝ} :
    IsPositiveWeightOn (fun τ : ℝ ↦ (1 - τ) ^ e) 0 1 := by
  rw [isPositiveWeightOn_iff]
  refine ⟨(measurable_const.sub measurable_id).pow_const e, ?_⟩
  have hne1 : ∀ᵐ τ ∂(volume.restrict (Icc (0 : ℝ) 1)), τ ≠ 1 := by
    rw [ae_iff]; simp only [ne_eq, not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne1] with τ hτ hτ1
  exact Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne hτ.2 hτ1)) e

private lemma lintegral_Ioo_oneSub_rpow_eq {c x : ℝ} (hc : 1 ≤ c) (hx1 : x ≤ 1) :
    ∫⁻ t in Ioo x 1, ENNReal.ofReal ((1 - t) ^ (c - 1)) =
      ENNReal.ofReal ((1 - x) ^ c / c) := by
  let w : ℝ → ℝ := fun t ↦ (1 - t) ^ (c - 1)
  have hwc : ContinuousOn w (Icc x 1) := continuousOn_oneSub_rpow_of_nonneg (sub_nonneg.mpr hc)
  have hint : IntegrableOn w (Ioo x 1) :=
    (hwc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioo x 1)), 0 ≤ w t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ Real.rpow_nonneg (by linarith [ht.2]) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx1]
  let G : ℝ → ℝ := fun t ↦ -((1 - t) ^ c / c)
  have hGc : ContinuousOn G (Icc x 1) :=
    (continuousOn_oneSub_rpow_of_nonneg (zero_le_one.trans hc)).div_const c |>.neg
  have hGd : ∀ t ∈ Ioo x 1, HasDerivAt G (w t) t := fun t ht ↦ by
    have h1t : (1 - t : ℝ) ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    refine ((((Real.hasDerivAt_rpow_const (Or.inl h1t)).comp t
      ((hasDerivAt_id t).const_sub 1)).div_const c).neg).congr_deriv ?_
    dsimp [w]; field_simp [(by linarith : c ≠ 0)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx1 hGc hGd
    (hwc.intervalIntegrable_of_Icc hx1)
  have hG1 : G 1 = 0 := by
    dsimp [G]; rw [sub_self, Real.zero_rpow (by linarith), zero_div, neg_zero]
  rw [hftc, hG1, zero_sub]; dsimp [G]; ring_nf

private lemma lintegral_Ioo_oneSub_neg_rpow_le {c x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫⁻ t in Ioo 0 x, ENNReal.ofReal (((1 - t) ^ (c + 1)) ^ (-1 : ℝ)) ≤
      ENNReal.ofReal ((1 - x) ^ (-c) / c) := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (-(c + 1))
  have heq : EqOn (fun t ↦ ((1 - t) ^ (c + 1)) ^ (-1 : ℝ)) g (Icc 0 x) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := by linarith [ht.2, hx1]
    dsimp only
    rw [← Real.rpow_mul h1t, show (c + 1) * (-1 : ℝ) = -(c + 1) by ring]
  have hgc : ContinuousOn g (Icc 0 x) := by
    refine ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn fun t ht ↦ ?_
    exact Or.inl (by linarith [ht.2, hx1])
  have hint : IntegrableOn g (Ioo 0 x) :=
    (hgc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioo 0 x)), 0 ≤ g t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ Real.rpow_nonneg (by linarith [ht.2, hx1]) _
  rw [setLIntegral_congr_fun measurableSet_Ioo
      (fun t ht ↦ congrArg ENNReal.ofReal (heq (Ioo_subset_Icc_self ht))),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx0]
  let G : ℝ → ℝ := fun t ↦ (1 - t) ^ (-c) / c
  have hGc : ContinuousOn G (Icc 0 x) := by
    refine (ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [ht.2, hx1])).div_const c
  have hGd : ∀ t ∈ Ioo 0 x, HasDerivAt G (g t) t := fun t ht ↦ by
    have h1t : (1 - t : ℝ) ≠ 0 := by linarith [ht.2, hx1]
    refine (((Real.hasDerivAt_rpow_const (Or.inl h1t)).comp t
      ((hasDerivAt_id t).const_sub 1)).div_const c).congr_deriv ?_
    dsimp [g]; field_simp [hc.ne']; ring_nf
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 hGc hGd
    (hgc.intervalIntegrable_of_Icc hx0)
  rw [hftc]; refine ENNReal.ofReal_le_ofReal ?_
  have hG0 : 0 ≤ G 0 := by dsimp [G]; norm_num; positivity
  linarith

/-- Sharp Opic–Kufner supremum functional bound on `(0, 1)` for weights `(1 - τ) ^ (c + 1)` and
`(1 - τ) ^ (c - 1)` when `1 ≤ c`. -/
theorem hardySupFunctional_oneSub_le {c : ℝ} (hc : 1 ≤ c) :
    hardySobolevSupFunctional 2 2 (fun τ : ℝ ↦ (1 - τ) ^ (c + 1)) (fun τ : ℝ ↦ (1 - τ) ^ (c - 1))
        0 1 ≤ ENNReal.ofReal (1 / c) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  rw [hardySobolevSupFunctional_def]
  refine iSup₂_le fun x hx ↦ ?_
  rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num,
    lintegral_Ioo_oneSub_rpow_eq hc hx.2.le]
  have h2 := ENNReal.rpow_le_rpow (lintegral_Ioo_oneSub_neg_rpow_le hc0 hx.1.le hx.2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine (mul_le_mul' le_rfl h2).trans ?_
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.mul_rpow (by positivity) (by positivity),
    show ((1 - x) ^ c / c) * ((1 - x) ^ (-c) / c) =
      ((1 - x) ^ c * (1 - x) ^ (-c)) * (1 / c) ^ 2 by ring,
    ← Real.rpow_add h1x, add_neg_cancel, Real.rpow_zero, one_mul,
    ← Real.rpow_natCast (1 / c) 2, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Quadratic `(1 - τ) ^ c` Hardy–Sobolev inequality on `[0, 1]` for `1 ≤ c` and `φ 0 = 0`:
`0 ≤ ∫ τ in 0..1, (2 (1 - τ)^(c+1) (φ' τ)² - c (1 - τ)^c φ τ φ' τ)`. -/
theorem hardy_oneSub_ineq {c : ℝ} (hc : 1 ≤ c) {V : Set ℝ} {φ : ℝ → ℝ}
    (hV : IsOpen V) (hsub : Icc 0 1 ⊆ V) (hφ : ContDiffOn ℝ 1 φ V) (hφ0 : φ 0 = 0) :
    0 ≤ ∫ τ in (0 : ℝ)..1,
      (2 * (1 - τ) ^ (c + 1) * (deriv φ τ) ^ 2 - c * (1 - τ) ^ c * φ τ * deriv φ τ) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  let v : ℝ → ℝ := fun τ ↦ (1 - τ) ^ (c + 1)
  let w : ℝ → ℝ := fun τ ↦ (1 - τ) ^ (c - 1)
  have hφc : ContinuousOn φ (Icc 0 1) := hφ.continuousOn.mono hsub
  have hdφc : ContinuousOn (deriv φ) (Icc 0 1) := (continuousOn_deriv_of_contDiffOn hV hφ).mono hsub
  have hvc : ContinuousOn v (Icc 0 1) := continuousOn_oneSub_rpow_of_nonneg (by linarith)
  have hint_deriv : IntervalIntegrable (fun τ ↦ |deriv φ τ| ^ 2 * v τ) volume 0 1 :=
    (((hdφc.norm.pow 2).congr fun _ _ ↦ by simp).mul hvc).intervalIntegrable_of_Icc zero_le_one
  have hφ_loc : IsLocallyAbsContOnIoo φ 0 1 := by
    rw [isLocallyAbsContOnIoo_iff]
    refine ⟨fun a b ha hab hb ↦ ?_, ?_⟩
    · refine (hφ.mono ?_).absolutelyContinuousOnInterval
      rw [uIcc_of_le hab]; exact (Icc_subset_Icc ha.le hb.le).trans hsub
    · have hc0' : ContinuousAt φ 0 :=
        hφ.continuousOn.continuousAt (hV.mem_nhds (hsub (left_mem_Icc.mpr zero_le_one)))
      simpa only [hφ0] using hc0'.tendsto.mono_left nhdsWithin_le_nhds
  have hM_le := hardySupFunctional_oneSub_le hc
  have hM_ne_top : hardySobolevSupFunctional 2 2 v w 0 1 ≠ ⊤ :=
    (hM_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hHS := lemma2_hardy_sobolev_l2 zero_lt_one isPositiveWeightOn_oneSub_pow
    isPositiveWeightOn_oneSub_pow hφ_loc hM_ne_top hint_deriv
  have hM_toReal : (hardySobolevSupFunctional 2 2 v w 0 1).toReal ≤ 1 / c := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at ht
  have hB_nn : 0 ≤ ∫ τ in (0 : ℝ)..1, |deriv φ τ| ^ 2 * v τ :=
    intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [hτ.2]) _)
  have hA_nn : 0 ≤ ∫ τ in (0 : ℝ)..1, |φ τ| ^ 2 * w τ :=
    intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [hτ.2]) _)
  have hHS2 : Real.sqrt (∫ τ in (0 : ℝ)..1, |φ τ| ^ 2 * w τ) ≤
      (2 / c) * Real.sqrt (∫ τ in (0 : ℝ)..1, |deriv φ τ| ^ 2 * v τ) := by
    refine hHS.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    dsimp [v, w] at hM_toReal
    exact (mul_le_mul_of_nonneg_left hM_toReal (by norm_num)).trans_eq (by ring)
  have hsq : ∫ τ in (0 : ℝ)..1, |φ τ| ^ 2 * w τ ≤
      (4 / c ^ 2) * ∫ τ in (0 : ℝ)..1, |deriv φ τ| ^ 2 * v τ := by
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hHS2 2
    rw [Real.sq_sqrt hA_nn, mul_pow, Real.sq_sqrt hB_nn] at hs
    calc _ ≤ (2 / c) ^ 2 * _ := hs
      _ = _ := by ring
  simp_rw [sq_abs] at hsq
  have hsq_comm : (∫ τ in (0 : ℝ)..1, w τ * (φ τ) ^ 2) ≤
      (4 / c ^ 2) * ∫ τ in (0 : ℝ)..1, v τ * (deriv φ τ) ^ 2 := by
    simpa only [mul_comm] using hsq
  obtain ⟨hint1, hint2, hibp⟩ := ibp_oneSub_pow_mul_deriv hc hV hsub hφ hφ0
  have hint_sq : IntervalIntegrable (fun τ ↦ 2 * (v τ * (deriv φ τ) ^ 2)) volume 0 1 :=
    ((hvc.mul (hdφc.pow 2)).const_mul 2).intervalIntegrable_of_Icc zero_le_one
  have h_eq_rhs : (fun τ ↦ 2 * (1 - τ) ^ (c + 1) * (deriv φ τ) ^ 2 -
      c * (1 - τ) ^ c * φ τ * deriv φ τ) = fun τ ↦
      2 * (v τ * (deriv φ τ) ^ 2) - c * ((1 - τ) ^ c * φ τ * deriv φ τ) :=
    funext fun τ ↦ by dsimp [v]; ring
  rw [h_eq_rhs, intervalIntegral.integral_sub hint_sq (hint1.const_mul c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp]
  have hmul : (c ^ 2 / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, w τ * (φ τ) ^ 2 ≤
      2 * ∫ τ in (0 : ℝ)..1, v τ * (deriv φ τ) ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left hsq_comm (by positivity : (0 : ℝ) ≤ c ^ 2 / 2)
    have hcalc : (c ^ 2 / 2 : ℝ) * ((4 / c ^ 2) * ∫ τ in (0 : ℝ)..1, v τ * (deriv φ τ) ^ 2) =
        2 * ∫ τ in (0 : ℝ)..1, v τ * (deriv φ τ) ^ 2 := by field_simp [hc0.ne']; ring
    linarith
  have hc_sq : c * ((c / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (c - 1) * (φ τ) ^ 2) =
      (c ^ 2 / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, w τ * (φ τ) ^ 2 := by
    dsimp [w]; ring
  linarith

end OneSubHardy

/-! ### 3. Step 3 (`σ₁, σ₂` Positivity) and Polynomial-Arc Flux Formulas -/

section BoundaryPositivity

private lemma intervalIntegral_fluxFun_comp_sub {X Y : ℂ → ℝ} {γ Γ : ℝ → ℂ} (c : ℝ)
    (hΓ : ContDiffOn ℝ 1 Γ (Icc 0 1)) (heq : EqOn γ (fun t ↦ Γ (t - c)) (Ioo c (c + 1))) :
    ∫ t in c..(c + 1), fluxFun X Y γ t = ∫ τ in (0 : ℝ)..1, fluxFun X Y Γ τ := by
  have heq_on : EqOn (fluxFun X Y γ) (fun t ↦ fluxFun X Y Γ (t - c)) (Ioo c (c + 1)) := by
    intro t ht
    have hs : t - c ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.1, sub_lt_iff_lt_add'.mpr ht.2⟩
    have hΓd : DifferentiableAt ℝ Γ (t - c) :=
      (hΓ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2)
    have hd : deriv γ t = deriv Γ (t - c) := by
      have h1 : HasDerivAt γ (deriv Γ (t - c)) t :=
        ((hΓd.hasDerivAt.scomp t ((hasDerivAt_id t).sub_const c)).congr_deriv
          (one_smul ℝ _)).congr_of_eventuallyEq (eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo c (c + 1), isOpen_Ioo.mem_nhds ht, fun s hs ↦ heq hs⟩)
      exact h1.deriv
    dsimp only
    rw [fluxFun_apply, fluxFun_apply, heq ht, hd]
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo heq_on, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  simpa only [sub_self, add_sub_cancel_left] using
    intervalIntegral.integral_comp_sub_right (fun τ ↦ fluxFun X Y Γ τ) c (a := c) (b := c + 1)

private lemma boundary_upperArc_pohozaevIntegrand1_nonneg {m₁ m₂ : ℕ} {γ : ℝ → ℂ} {U : Set ℂ}
    {u : ℂ → ℝ} (hC1 : IsPiecewiseC1On γ 0 3) (hclosed : γ 0 = γ 3) (hinj : InjOn γ (Ico 0 3))
    (hσ : jordanSign γ 0 3 = 1)
    (hstar : IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ)
      (filledHull (γ '' uIcc 0 3) \ (γ '' uIcc 0 3)))
    (hm₂ : Even m₂) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc 0 3) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (him : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im)
    (hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u (γ t) = 0) :
    0 ≤ ∫ t in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u γ t := by
  have hAC := hC1.absolutelyContinuousOnInterval
  have hsl := (isDStarlikeCurve_iff (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) γ 0 3 (jordanSign γ 0 3)).mp
    (isDStarlikeCurve_of_isDStarShaped (by norm_num : (0 : ℝ) < 3) hAC hclosed hinj hstar)
  have hsl01 := ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo_right (by norm_num : (1 : ℝ) ≤ 3)) hsl
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      t ∈ uIcc (0 : ℝ) 3 → DifferentiableAt ℝ γ t :=
    ae_restrict_of_ae hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ pohozaevIntegrand1 m₁ m₂ u γ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsl01, hdiff] with t ht hst hdt
    have ht3 : t ∈ uIcc (0 : ℝ) 3 :=
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ ⟨ht.1.le, by linarith [ht.2]⟩
    have hγd : DifferentiableAt ℝ γ t := hdt ht3
    have hmem : γ t ∈ U := hregion (subset_filledHull ⟨t, ht3, rfl⟩)
    have hud : DifferentiableAt ℝ u (γ t) :=
      ((hu _ hmem).contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)
    have hdir : deriv (u ∘ γ) t = 0 := by
      have hev : u ∘ γ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 1, isOpen_Ioo.mem_nhds ht, fun r hr ↦ hu_sigma r (Ioo_subset_Icc_self hr)⟩
      rw [hev.deriv_eq, deriv_const']
    have hQ : 0 ≤ gellerstedtQuadraticForm m₁ m₂ u (γ t) := by
      rw [gellerstedtQuadraticForm_apply]
      exact add_nonneg (mul_nonneg (pow_nonneg (him t ht).le _) (sq_nonneg _))
        (mul_nonneg (hm₂.pow_nonneg _) (sq_nonneg _))
    have hpos := dirichlet_pohozaev_boundary_integrand_nonneg hud hγd hdir hQ hst
    simpa only [pohozaevIntegrand1_apply, hσ, Int.cast_one, one_mul] using hpos
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_nonneg_of_ae hae

private lemma filledHull_subset_U_of_domain1 {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) {U : Set ℂ}
    (hregion : closure D.domain ⊆ U) :
    filledHull (D.boundaryLoop '' uIcc 0 3) ⊆ U := by
  have hC : IsJordanCurve (D.boundaryLoop '' uIcc 0 3) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    exact isJordanCurve_image_Icc (by norm_num)
      (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸
        D.boundaryLoop_isPiecewiseC1On.continuousOn)
      (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hx₀)
  have hcl : filledHull (D.boundaryLoop '' uIcc 0 3) = closure D.domain := by
    rw [D.domain_def, hC.closure_filledHull_sdiff]
  rwa [hcl]

private lemma filledHull_subset_U_of_domain2 {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain2 m₁ m₂ x₀) (hx₀ : 0 < x₀) {U : Set ℂ}
    (hregion : closure D.domain ⊆ U) :
    filledHull (D.boundaryLoop '' uIcc 0 3) ⊆ U := by
  have hC : IsJordanCurve (D.boundaryLoop '' uIcc 0 3) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    exact isJordanCurve_image_Icc (by norm_num)
      (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸
        D.boundaryLoop_isPiecewiseC1On.continuousOn)
      (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hx₀)
  have hcl : filledHull (D.boundaryLoop '' uIcc 0 3) = closure D.domain := by
    rw [D.domain_def, hC.closure_filledHull_sdiff]
  rwa [hcl]

/-- **Step 3 on `Ω₁`**: `0 ≤ ∫_{σ₁} ω₁` when `Ω₁` is `D`-star-shaped, `Even m₂`, and `u = 0` on
`σ₁`. -/
theorem domain1_sigma1_pohozaev_nonneg {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) (hm₂ : Even m₂)
    (hstar : IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) D.domain)
    {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U) (hregion : closure D.domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u (D.boundaryLoop t) = 0) :
    0 ≤ ∫ t in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t :=
  boundary_upperArc_pohozaevIntegrand1_nonneg D.boundaryLoop_isPiecewiseC1On
    (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hx₀)
    (D.jordanSign_boundaryLoop_eq_one hx₀) (D.domain_def ▸ hstar) hm₂ hU
    (filledHull_subset_U_of_domain1 D hx₀ hregion) hu
    (fun t ht ↦ by
      simpa only [D.boundaryLoop_def, ht.2.le, ↓reduceIte] using D.upperArc_im_pos t ht)
    hu_sigma

/-- **Step 3 on `Ω₂`**: `0 ≤ ∫_{σ₂} ω₁` when `Ω₂` is `D`-star-shaped, `Even m₂`, and `u = 0` on
`σ₂`. -/
theorem domain2_sigma2_pohozaev_nonneg {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain2 m₁ m₂ x₀) (hx₀ : 0 < x₀) (hm₂ : Even m₂)
    (hstar : IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) D.domain)
    {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U) (hregion : closure D.domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u (D.boundaryLoop t) = 0) :
    0 ≤ ∫ t in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t :=
  boundary_upperArc_pohozaevIntegrand1_nonneg D.boundaryLoop_isPiecewiseC1On
    (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hx₀)
    (D.jordanSign_boundaryLoop_eq_one hx₀) (D.domain_def ▸ hstar) hm₂ hU
    (filledHull_subset_U_of_domain2 D hx₀ hregion) hu
    (fun t ht ↦ by
      simpa only [D.boundaryLoop_def, ht.2.le, ↓reduceIte] using D.upperArc_im_pos t ht)
    hu_sigma

private lemma hasDerivAt_poly_arc {m₁ m₂ : ℕ} {A B dr τ : ℝ} {r : ℝ → ℝ} {γ : ℝ → ℂ}
    (hγ : ∀ s, γ s = ⟨A * r s ^ (m₁ + 2), B * r s ^ (m₂ + 2)⟩) (hr : HasDerivAt r dr τ) :
    HasDerivAt γ
      ⟨A * ((m₁ : ℝ) + 2) * r τ ^ (m₁ + 1) * dr, B * ((m₂ : ℝ) + 2) * r τ ^ (m₂ + 1) * dr⟩ τ := by
  have hx : HasDerivAt (fun s ↦ (γ s).re) (A * ((m₁ : ℝ) + 2) * r τ ^ (m₁ + 1) * dr) τ :=
    ((((hasDerivAt_pow (m₁ + 2) (r τ)).comp τ hr).const_mul A).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [hγ])).congr_deriv (by push_cast; ring)
  have hy : HasDerivAt (fun s ↦ (γ s).im) (B * ((m₂ : ℝ) + 2) * r τ ^ (m₂ + 1) * dr) τ :=
    ((((hasDerivAt_pow (m₂ + 2) (r τ)).comp τ hr).const_mul B).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [hγ])).congr_deriv (by push_cast; ring)
  have hcomb := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt τ (hx.prodMk hy)
  exact (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    Complex.ext (by simp [hγ]) (by simp [hγ]))).congr_deriv (Complex.ext (by simp) (by simp))

private lemma deriv_comp_poly_arc {m₁ m₂ : ℕ} {A B dr τ : ℝ} {r : ℝ → ℝ} {γ : ℝ → ℂ}
    {u : ℂ → ℝ} (hγ : ∀ s, γ s = ⟨A * r s ^ (m₁ + 2), B * r s ^ (m₂ + 2)⟩)
    (hr : HasDerivAt r dr τ) (hu : DifferentiableAt ℝ u (γ τ)) :
    deriv (u ∘ γ) τ =
      (A * ((m₁ : ℝ) + 2) * r τ ^ (m₁ + 1) * dr) * fderiv ℝ u (γ τ) 1 +
        (B * ((m₂ : ℝ) + 2) * r τ ^ (m₂ + 1) * dr) * fderiv ℝ u (γ τ) Complex.I := by
  have hγd := hasDerivAt_poly_arc hγ hr
  rw [(hu.hasFDerivAt.comp_hasDerivAt τ hγd).deriv]
  have hdec : (⟨A * ((m₁ : ℝ) + 2) * r τ ^ (m₁ + 1) * dr,
      B * ((m₂ : ℝ) + 2) * r τ ^ (m₂ + 1) * dr⟩ : ℂ) =
      (A * ((m₁ : ℝ) + 2) * r τ ^ (m₁ + 1) * dr) • (1 : ℂ) +
        (B * ((m₂ : ℝ) + 2) * r τ ^ (m₂ + 1) * dr) • Complex.I := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im] <;> ring
  rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Exact tangential flux identity for `gellerstedtFlux` along any polynomial characteristic curve
`γ s = (A r(s)^{m₁+2}, B r(s)^{m₂+2})`. -/
theorem fluxFun_gellerstedtFlux_poly_arc {m₁ m₂ : ℕ} {A B dr τ : ℝ} {r : ℝ → ℝ}
    {γ : ℝ → ℂ} {u : ℂ → ℝ}
    (hγ : ∀ s, γ s = ⟨A * r s ^ (m₁ + 2), B * r s ^ (m₂ + 2)⟩)
    (hr : HasDerivAt r dr τ) (hu : DifferentiableAt ℝ u (γ τ))
    (hbal : -(((m₂ : ℝ) + 2) ^ 2 * B ^ (m₁ + 2)) = ((m₁ : ℝ) + 2) ^ 2 * A ^ (m₂ + 2)) :
    ((m₁ : ℝ) + 2) * A *
        fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
          (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) γ τ =
      -((m₂ : ℝ) + 2) * B ^ (m₁ + 1) * r τ ^ (m₁ + m₂ + m₁ * m₂) * deriv (u ∘ γ) τ := by
  have hγd := hasDerivAt_poly_arc hγ hr
  have hdu := deriv_comp_poly_arc hγ hr hu
  have hre : (γ τ).re = A * r τ ^ (m₁ + 2) := by rw [hγ τ]
  have him : (γ τ).im = B * r τ ^ (m₂ + 2) := by rw [hγ τ]
  rw [fluxFun_apply, gellerstedtFlux_re, gellerstedtFlux_im, hγd.deriv, hre, him, hdu]
  have he1 : r τ ^ ((m₂ + 2) * m₁) * r τ ^ (m₂ + 1) =
      r τ ^ (m₁ + m₂ + m₁ * m₂) * r τ ^ (m₁ + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have he2 : r τ ^ ((m₁ + 2) * m₂) * r τ ^ (m₁ + 1) =
      r τ ^ (m₁ + m₂ + m₁ * m₂) * r τ ^ (m₂ + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  calc ((m₁ : ℝ) + 2) * A *
        (-((B * r τ ^ (m₂ + 2)) ^ m₁) * fderiv ℝ u (γ τ) 1 *
            (B * ((m₂ : ℝ) + 2) * r τ ^ (m₂ + 1) * dr) -
          -((A * r τ ^ (m₁ + 2)) ^ m₂) * fderiv ℝ u (γ τ) Complex.I *
            (A * ((m₁ : ℝ) + 2) * r τ ^ (m₁ + 1) * dr))
      = -((m₁ : ℝ) + 2) * A * ((m₂ : ℝ) + 2) * (B ^ m₁ * B) *
            (r τ ^ ((m₂ + 2) * m₁) * r τ ^ (m₂ + 1)) * dr * fderiv ℝ u (γ τ) 1 +
          ((m₁ : ℝ) + 2) ^ 2 * (A ^ m₂ * A ^ 2) *
            (r τ ^ ((m₁ + 2) * m₂) * r τ ^ (m₁ + 1)) * dr * fderiv ℝ u (γ τ) Complex.I := by
        simp only [mul_pow, ← pow_mul]; ring
    _ = -((m₁ : ℝ) + 2) * A * ((m₂ : ℝ) + 2) * B ^ (m₁ + 1) *
            (r τ ^ (m₁ + m₂ + m₁ * m₂) * r τ ^ (m₁ + 1)) * dr * fderiv ℝ u (γ τ) 1 +
          ((m₁ : ℝ) + 2) ^ 2 * A ^ (m₂ + 2) *
            (r τ ^ (m₁ + m₂ + m₁ * m₂) * r τ ^ (m₂ + 1)) * dr * fderiv ℝ u (γ τ) Complex.I := by
        rw [← pow_succ, ← pow_add A m₂ 2, he1, he2]
    _ = -((m₁ : ℝ) + 2) * A * ((m₂ : ℝ) + 2) * B ^ (m₁ + 1) *
            (r τ ^ (m₁ + m₂ + m₁ * m₂) * r τ ^ (m₁ + 1)) * dr * fderiv ℝ u (γ τ) 1 -
          ((m₂ : ℝ) + 2) ^ 2 * (B ^ (m₁ + 1) * B) *
            (r τ ^ (m₁ + m₂ + m₁ * m₂) * r τ ^ (m₂ + 1)) * dr * fderiv ℝ u (γ τ) Complex.I := by
        rw [← hbal, ← pow_succ B (m₁ + 1)]; ring
    _ = _ := by ring

private lemma fluxFun_eulerField_poly_arc {m₁ m₂ : ℕ} {A B dr τ : ℝ} {r : ℝ → ℝ}
    {γ : ℝ → ℂ} (hγ : ∀ s, γ s = ⟨A * r s ^ (m₁ + 2), B * r s ^ (m₂ + 2)⟩)
    (hr : HasDerivAt r dr τ) :
    fluxFun (fun w : ℂ ↦ -((m₁ + 2 : ℝ) * w.re))
      (fun w : ℂ ↦ -((m₂ + 2 : ℝ) * w.im)) γ τ = 0 := by
  have hγd := hasDerivAt_poly_arc hγ hr
  rw [fluxFun_apply, hγd.deriv, hγ τ]; dsimp only
  calc -((m₁ + 2 : ℝ) * (A * r τ ^ (m₁ + 2))) * (B * (m₂ + 2 : ℝ) * r τ ^ (m₂ + 1) * dr) -
        -((m₂ + 2 : ℝ) * (B * r τ ^ (m₂ + 2))) * (A * (m₁ + 2 : ℝ) * r τ ^ (m₁ + 1) * dr)
      = -((m₁ + 2 : ℝ) * (m₂ + 2 : ℝ) * A * B * dr) *
          (r τ ^ ((m₁ + 2) + (m₂ + 1)) - r τ ^ ((m₂ + 2) + (m₁ + 1))) := by
        rw [pow_add, pow_add]; ring
    _ = 0 := by rw [show (m₁ + 2) + (m₂ + 1) = (m₂ + 2) + (m₁ + 1) by omega, sub_self, mul_zero]

private lemma pohozaev_poly_arc_combo {m₁ m₂ : ℕ} {A B dr τ : ℝ} {r : ℝ → ℝ} {γ : ℝ → ℂ}
    {u : ℂ → ℝ} {F : ℝ → ℝ} (hγ : ∀ s, γ s = ⟨A * r s ^ (m₁ + 2), B * r s ^ (m₂ + 2)⟩)
    (hr : HasDerivAt r dr τ) :
    pohozaevIntegrand1 m₁ m₂ u γ τ + pohozaevIntegrand2 m₁ m₂ u F γ τ =
      (2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u (γ τ) -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) * u (γ τ)) *
        fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
          (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) γ τ := by
  have hE := fluxFun_eulerField_poly_arc hγ hr
  rw [fluxFun_apply] at hE
  rw [pohozaevIntegrand1_apply, pohozaevIntegrand2_apply, fluxFun_apply, fluxFun_apply,
    fluxFun_apply, gellerstedtPohozaevFlux_re, gellerstedtPohozaevFlux_im, pohozaevFlux2_apply]
  simp only [sub_re, sub_im, smul_re, smul_im, neg_mul, smul_eq_mul, mul_neg, neg_neg]
  linear_combination (gellerstedtQuadraticForm m₁ m₂ u (γ τ) - 2 * F (u (γ τ))) * hE

/-- Exact algebraic reduction of `ω₁ + ω₂` on a backward-parametrized characteristic arc
`γ s = (A (1 - s)^{m₁+2}, B (1 - s)^{m₂+2})`. -/
theorem pohozaev_poly_arc_oneSub_eq {m₁ m₂ : ℕ} {A B τ : ℝ} {γ : ℝ → ℂ} {u : ℂ → ℝ} {F : ℝ → ℝ}
    (hγ : ∀ s, γ s = ⟨A * (1 - s) ^ (m₁ + 2), B * (1 - s) ^ (m₂ + 2)⟩)
    (hA : A ≠ 0) (hu : DifferentiableAt ℝ u (γ τ))
    (hbal : -(((m₂ : ℝ) + 2) ^ 2 * B ^ (m₁ + 2)) = ((m₁ : ℝ) + 2) ^ 2 * A ^ (m₂ + 2)) :
    pohozaevIntegrand1 m₁ m₂ u γ τ + pohozaevIntegrand2 m₁ m₂ u F γ τ =
      (-(((m₂ : ℝ) + 2) * B ^ (m₁ + 1)) / (((m₁ : ℝ) + 2) * A)) *
        (2 * (1 - τ) ^ (m₁ + m₂ + m₁ * m₂ + 1) * (deriv (u ∘ γ) τ) ^ 2 -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) * (1 - τ) ^ (m₁ + m₂ + m₁ * m₂) *
            u (γ τ) * deriv (u ∘ γ) τ) := by
  have hr : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) τ := (hasDerivAt_id τ).const_sub 1
  have hflux := fluxFun_gellerstedtFlux_poly_arc hγ hr hu hbal
  have hm1 : ((m₁ : ℝ) + 2) * A ≠ 0 := mul_ne_zero (by positivity) hA
  have hflux_div : fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
      (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) γ τ =
      (-(((m₂ : ℝ) + 2) * B ^ (m₁ + 1)) / (((m₁ : ℝ) + 2) * A)) *
        (1 - τ) ^ (m₁ + m₂ + m₁ * m₂) * deriv (u ∘ γ) τ := by
    field_simp [hm1]
    linarith [hflux]
  have hDu : gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u (γ τ) =
      (1 - τ) * deriv (u ∘ γ) τ := by
    rw [deriv_comp_poly_arc hγ hr hu, gellerstedtEulerDeriv_apply, hγ τ]
    dsimp only
    rw [pow_succ (1 - τ) (m₁ + 1), pow_succ (1 - τ) (m₂ + 1)]
    ring
  rw [pohozaev_poly_arc_combo hγ hr, hflux_div, hDu, pow_succ (1 - τ) (m₁ + m₂ + m₁ * m₂)]
  ring

/-- Exact algebraic reduction of `ω₁ + ω₂` on a forward-parametrized characteristic arc
`γ s = (A s^{m₁+2}, B s^{m₂+2})`. -/
theorem pohozaev_poly_arc_id_eq {m₁ m₂ : ℕ} {A B τ : ℝ} {γ : ℝ → ℂ} {u : ℂ → ℝ} {F : ℝ → ℝ}
    (hγ : ∀ s, γ s = ⟨A * s ^ (m₁ + 2), B * s ^ (m₂ + 2)⟩)
    (hA : A ≠ 0) (hu : DifferentiableAt ℝ u (γ τ))
    (hbal : -(((m₂ : ℝ) + 2) ^ 2 * B ^ (m₁ + 2)) = ((m₁ : ℝ) + 2) ^ 2 * A ^ (m₂ + 2)) :
    pohozaevIntegrand1 m₁ m₂ u γ τ + pohozaevIntegrand2 m₁ m₂ u F γ τ =
      ((((m₂ : ℝ) + 2) * B ^ (m₁ + 1)) / (((m₁ : ℝ) + 2) * A)) *
        (2 * τ ^ (m₁ + m₂ + m₁ * m₂ + 1) * (deriv (u ∘ γ) τ) ^ 2 +
          ((m₁ : ℝ) + m₂ + m₁ * m₂) * τ ^ (m₁ + m₂ + m₁ * m₂) *
            u (γ τ) * deriv (u ∘ γ) τ) := by
  have hr : HasDerivAt (fun s : ℝ ↦ s) 1 τ := hasDerivAt_id τ
  have hflux := fluxFun_gellerstedtFlux_poly_arc hγ hr hu hbal
  have hm1 : ((m₁ : ℝ) + 2) * A ≠ 0 := mul_ne_zero (by positivity) hA
  have hflux_div : fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
      (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) γ τ =
      -((((m₂ : ℝ) + 2) * B ^ (m₁ + 1)) / (((m₁ : ℝ) + 2) * A)) *
        τ ^ (m₁ + m₂ + m₁ * m₂) * deriv (u ∘ γ) τ := by
    field_simp [hm1]
    linarith [hflux]
  have hDu : gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u (γ τ) =
      -τ * deriv (u ∘ γ) τ := by
    rw [deriv_comp_poly_arc hγ hr hu, gellerstedtEulerDeriv_apply, hγ τ]
    dsimp only
    rw [pow_succ τ (m₁ + 1), pow_succ τ (m₂ + 1)]
    ring
  rw [pohozaev_poly_arc_combo hγ hr, hflux_div, hDu, pow_succ τ (m₁ + m₂ + m₁ * m₂)]
  ring

private lemma vertex_pow_add_two (a : ℝ) (k : ℕ) :
    ((1 / 2 : ℝ) ^ ((2 : ℝ) / (k + 2)) * a) ^ (k + 2) = (1 / 4 : ℝ) * a ^ (k + 2) := by
  rw [mul_pow, ← Real.rpow_natCast _ (k + 2), ← Real.rpow_mul (by norm_num),
    show ((2 : ℝ) / (k + 2)) * ((k + 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by
      push_cast; field_simp [(by positivity : ((k : ℝ) + 2) ≠ 0)],
    Real.rpow_natCast]
  norm_num

private lemma domain1_BC_balance {m₁ m₂ : ℕ} {x₀ : ℝ} (hm₁ : Odd m₁) (hm₂ : Even m₂)
    (hx₀ : x₀ < 0) :
    -(((m₂ : ℝ) + 2) ^ 2 * vertexC1Y m₁ m₂ x₀ ^ (m₁ + 2)) =
      ((m₁ : ℝ) + 2) ^ 2 * vertexC1X m₂ x₀ ^ (m₂ + 2) := by
  have hx : 0 < -2 * x₀ := by linarith
  have hbase : 0 ≤ (1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) *
      (-2 * x₀) ^ (((m₂ : ℝ) + 2) / 2) := by positivity
  have hxy : -(vertexC1Y m₁ m₂ x₀ ^ (m₁ + 2)) =
      (1 / 4 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) ^ 2 * (-2 * x₀) ^ (m₂ + 2) := by
    rw [vertexC1Y_def, ← (hm₁.add_even even_two).neg_pow, neg_neg,
      ← Real.rpow_natCast _ (m₁ + 2), ← Real.rpow_mul hbase,
      show ((2 : ℝ) / ((m₁ : ℝ) + 2)) * ((m₁ + 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by
        push_cast; field_simp [(by positivity : ((m₁ : ℝ) + 2) ≠ 0)],
      Real.rpow_natCast, mul_pow, mul_pow,
      ← Real.rpow_natCast ((-2 * x₀) ^ _) 2, ← Real.rpow_mul hx.le,
      show (((m₂ : ℝ) + 2) / 2) * ((2 : ℕ) : ℝ) = ((m₂ + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    ring
  rw [← mul_neg, hxy, vertexC1X_def, vertex_pow_add_two (2 * x₀) m₂,
    show (2 * x₀ : ℝ) = -(-2 * x₀) by ring, (hm₂.add even_two).neg_pow]
  field_simp [(by positivity : ((m₂ : ℝ) + 2) ≠ 0)]

private lemma domain2_BC_balance {m₁ m₂ : ℕ} {x₀ : ℝ} (hm₁ : Odd m₁) (hx₀ : 0 < x₀) :
    -(((m₂ : ℝ) + 2) ^ 2 * vertexC2Y m₁ m₂ x₀ ^ (m₁ + 2)) =
      ((m₁ : ℝ) + 2) ^ 2 * vertexC2X m₂ x₀ ^ (m₂ + 2) := by
  have hx : 0 < 2 * x₀ := by linarith
  have hbase : 0 ≤ (1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) *
      (2 * x₀) ^ (((m₂ : ℝ) + 2) / 2) := by positivity
  have hxy : -(vertexC2Y m₁ m₂ x₀ ^ (m₁ + 2)) =
      (1 / 4 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) ^ 2 * (2 * x₀) ^ (m₂ + 2) := by
    rw [vertexC2Y_def, ← (hm₁.add_even even_two).neg_pow, neg_neg,
      ← Real.rpow_natCast _ (m₁ + 2), ← Real.rpow_mul hbase,
      show ((2 : ℝ) / ((m₁ : ℝ) + 2)) * ((m₁ + 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by
        push_cast; field_simp [(by positivity : ((m₁ : ℝ) + 2) ≠ 0)],
      Real.rpow_natCast, mul_pow, mul_pow,
      ← Real.rpow_natCast ((2 * x₀) ^ _) 2, ← Real.rpow_mul hx.le,
      show (((m₂ : ℝ) + 2) / 2) * ((2 : ℕ) : ℝ) = ((m₂ + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    ring
  rw [← mul_neg, hxy, vertexC2X_def, vertex_pow_add_two (2 * x₀) m₂]
  field_simp [(by positivity : ((m₂ : ℝ) + 2) ≠ 0)]

private lemma intervalIntegrable_fluxFun {X Y : ℂ → ℝ} {Γ : ℝ → ℂ} {U : Set ℂ} {a b : ℝ}
    (hab : a ≤ b) (hΓ : ContDiff ℝ 1 Γ) (hmaps : MapsTo Γ (Icc a b) U)
    (hX : ContinuousOn X U) (hY : ContinuousOn Y U) :
    IntervalIntegrable (fluxFun X Y Γ) volume a b := by
  have hd : Continuous (deriv Γ) := (contDiff_one_iff_deriv.mp hΓ).2
  have hc : ContinuousOn (fluxFun X Y Γ) (Icc a b) := by
    rw [show fluxFun X Y Γ = fun t ↦ X (Γ t) * (deriv Γ t).im - Y (Γ t) * (deriv Γ t).re from
      funext (fluxFun_apply X Y Γ)]
    exact ((hX.comp hΓ.continuous.continuousOn hmaps).mul
      (Complex.continuous_im.comp hd).continuousOn).sub
      ((hY.comp hΓ.continuous.continuousOn hmaps).mul
        (Complex.continuous_re.comp hd).continuousOn)
  exact hc.intervalIntegrable_of_Icc hab

private lemma continuousOn_pohozaev_fields {m₁ m₂ : ℕ} {U : Set ℂ} {u : ℂ → ℝ} {F : ℝ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hF : ContDiff ℝ 1 F) :
    ContinuousOn (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re) U ∧
      ContinuousOn (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) U ∧
      ContinuousOn (fun w ↦ (pohozaevFlux2 m₁ m₂ u F w).re) U ∧
      ContinuousOn (fun w ↦ (pohozaevFlux2 m₁ m₂ u F w).im) U := by
  have hfd : ContinuousOn (fderiv ℝ u) U :=
    (hu.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
  have hu1 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hfd
  have huI := (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hfd
  have hre : ContinuousOn (fun w : ℂ ↦ w.re) U := Complex.continuous_re.continuousOn
  have him : ContinuousOn (fun w : ℂ ↦ w.im) U := Complex.continuous_im.continuousOn
  have hFx : ContinuousOn (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) U :=
    (funext (gellerstedtFlux_re m₁ m₂ u)).symm ▸ ((him.pow m₁).neg).mul hu1
  have hFy : ContinuousOn (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) U :=
    (funext (gellerstedtFlux_im m₁ m₂ u)).symm ▸ ((hre.pow m₂).neg).mul huI
  have hQ : ContinuousOn (gellerstedtQuadraticForm m₁ m₂ u) U :=
    (funext (gellerstedtQuadraticForm_apply m₁ m₂ u)).symm ▸
      ((him.pow m₁).mul (hu1.pow 2)).add ((hre.pow m₂).mul (huI.pow 2))
  have hDu : ContinuousOn (gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u) U :=
    (funext (gellerstedtEulerDeriv_apply (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u)).symm ▸
      ((continuousOn_const.mul hre).mul hu1).sub ((continuousOn_const.mul him).mul huI)
  have hFu : ContinuousOn (fun w ↦ F (u w)) U :=
    hF.continuous.comp_continuousOn (hu.continuousOn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (funext (gellerstedtPohozaevFlux_re m₁ m₂ u)).symm ▸
      ((continuousOn_const.mul hDu).mul hFx).sub (hQ.mul (continuousOn_const.mul hre))
  · exact (funext (gellerstedtPohozaevFlux_im m₁ m₂ u)).symm ▸
      ((continuousOn_const.mul hDu).mul hFy).sub (hQ.mul (continuousOn_const.mul him))
  · have heq : (fun w ↦ (pohozaevFlux2 m₁ m₂ u F w).re) = fun w ↦
        -(2 * F (u w)) * -((m₁ + 2 : ℝ) * w.re) -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) * u w * (gellerstedtFlux m₁ m₂ u w).re := by
      ext w; simp [pohozaevFlux2_apply]
    rw [heq]
    exact ((continuousOn_const.mul hFu).neg.mul (continuousOn_const.mul hre).neg).sub
      ((continuousOn_const.mul hu.continuousOn).mul hFx)
  · have heq : (fun w ↦ (pohozaevFlux2 m₁ m₂ u F w).im) = fun w ↦
        -(2 * F (u w)) * -((m₂ + 2 : ℝ) * w.im) -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) * u w * (gellerstedtFlux m₁ m₂ u w).im := by
      ext w; simp [pohozaevFlux2_apply]
    rw [heq]
    exact ((continuousOn_const.mul hFu).neg.mul (continuousOn_const.mul him).neg).sub
      ((continuousOn_const.mul hu.continuousOn).mul hFy)

/-- **Steps 4–5 on `Ω₁`**: `0 ≤ ∫_{BC} (ω₁ + ω₂)` when `Odd m₁`, `Even m₂`, `x₀ < 0`, and `u = 0`
on `AC` (`Icc 1 2`, in particular at `C = boundaryLoop 2`). -/
theorem domain1_BC_pohozaev_nonneg {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) (hm₁ : Odd m₁) (hm₂ : Even m₂)
    {U : Set ℂ} {u : ℂ → ℝ} {F : ℝ → ℝ} (hU : IsOpen U) (hregion : closure D.domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hF : ContDiff ℝ 1 F)
    (hu_AC : ∀ t ∈ Icc (1 : ℝ) 2, u (D.boundaryLoop t) = 0) :
    0 ≤ (∫ t in (2 : ℝ)..3, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
      ∫ t in (2 : ℝ)..3, pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop t := by
  let Γ := paramBC1 m₁ m₂ x₀
  have hΓ_cd := contDiff_paramBC1 m₁ m₂ x₀
  have hmaps : MapsTo Γ (Icc 0 1) U := fun τ hτ ↦ by
    have hfh := filledHull_subset_U_of_domain1 D hx₀ hregion
    refine hfh (subset_filledHull ⟨τ + 2,
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩)
    rcases hτ.1.eq_or_lt with rfl | hpos
    · simp only [zero_add, D.boundaryLoop_def, show ¬((2 : ℝ) ≤ 1) by norm_num, le_rfl, ↓reduceIte,
        show (2 : ℝ) - 1 = 1 by norm_num, paramAC1_one, paramBC1_zero, Γ]
    · simp only [D.boundaryLoop_def, show ¬(τ + 2 ≤ 1) by linarith, show ¬(τ + 2 ≤ 2) by linarith,
        ↓reduceIte, add_sub_cancel_right, Γ]
  have heq : EqOn D.boundaryLoop (fun t ↦ Γ (t - 2)) (Ioo 2 (2 + 1)) := fun t ht ↦ by
    simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
      show ¬(t ≤ 2) by linarith [ht.1], ↓reduceIte, Γ]
  obtain ⟨h1x, h1y, h2x, h2y⟩ := continuousOn_pohozaev_fields (m₁ := m₁) (m₂ := m₂) hU hu hF
  have hi1 : IntervalIntegrable (pohozaevIntegrand1 m₁ m₂ u Γ) volume 0 1 := by
    rw [show pohozaevIntegrand1 m₁ m₂ u Γ = _ from funext (pohozaevIntegrand1_apply m₁ m₂ u Γ)]
    exact intervalIntegrable_fluxFun zero_le_one hΓ_cd hmaps h1x h1y
  have hi2 : IntervalIntegrable (pohozaevIntegrand2 m₁ m₂ u F Γ) volume 0 1 := by
    rw [show pohozaevIntegrand2 m₁ m₂ u F Γ = _ from funext (pohozaevIntegrand2_apply m₁ m₂ u F Γ)]
    exact intervalIntegrable_fluxFun zero_le_one hΓ_cd hmaps h2x h2y
  have hI1 : ∫ t in (2 : ℝ)..3, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t =
      ∫ τ in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u Γ τ := by
    simp_rw [pohozaevIntegrand1_apply]
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using
      intervalIntegral_fluxFun_comp_sub 2 hΓ_cd.contDiffOn heq
  have hI2 : ∫ t in (2 : ℝ)..3, pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop t =
      ∫ τ in (0 : ℝ)..1, pohozaevIntegrand2 m₁ m₂ u F Γ τ := by
    simp_rw [pohozaevIntegrand2_apply]
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using
      intervalIntegral_fluxFun_comp_sub 2 hΓ_cd.contDiffOn heq
  rw [hI1, hI2, ← intervalIntegral.integral_add hi1 hi2]
  let n : ℕ := m₁ + m₂ + m₁ * m₂
  let c : ℝ := (n : ℝ)
  have hc : 1 ≤ c := by
    have hm1_pos : 1 ≤ m₁ := hm₁.pos
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (by dsimp [n]; omega : 1 ≤ n)
  let κ : ℝ := -(((m₂ : ℝ) + 2) * vertexC1Y m₁ m₂ x₀ ^ (m₁ + 1)) /
    (((m₁ : ℝ) + 2) * vertexC1X m₂ x₀)
  have hκ_pos : 0 ≤ κ := by
    have hx_neg : vertexC1X m₂ x₀ < 0 := vertexC1X_neg hx₀
    have hy_neg : vertexC1Y m₁ m₂ x₀ < 0 := vertexC1Y_neg hx₀
    have hpow : 0 < vertexC1Y m₁ m₂ x₀ ^ (m₁ + 1) :=
      (hm₁.add_odd odd_one).pow_pos hy_neg.ne
    have hnum : -(((m₂ : ℝ) + 2) * vertexC1Y m₁ m₂ x₀ ^ (m₁ + 1)) < 0 := by nlinarith
    have hden : ((m₁ : ℝ) + 2) * vertexC1X m₂ x₀ < 0 := by nlinarith
    exact div_nonneg_of_nonpos hnum.le hden.le
  let V : Set ℝ := Γ ⁻¹' U
  have hV : IsOpen V := hU.preimage hΓ_cd.continuous
  have hφ : ContDiffOn ℝ 1 (u ∘ Γ) V :=
    (hu.of_le (by norm_num)).comp hΓ_cd.contDiffOn fun _ h ↦ h
  have hφ0 : (u ∘ Γ) 0 = 0 := by
    have hC : Γ 0 = D.boundaryLoop 2 := by
      simp only [Γ, paramBC1_zero, D.boundaryLoop_def, show ¬((2 : ℝ) ≤ 1) by norm_num, le_rfl,
        ↓reduceIte, show (2 : ℝ) - 1 = 1 by norm_num, paramAC1_one]
    change u (Γ 0) = 0
    rw [hC]
    exact hu_AC 2 (by norm_num)
  have hcongr : EqOn (fun τ ↦ pohozaevIntegrand1 m₁ m₂ u Γ τ + pohozaevIntegrand2 m₁ m₂ u F Γ τ)
      (fun τ ↦ κ * (2 * (1 - τ) ^ (c + 1) * (deriv (u ∘ Γ) τ) ^ 2 -
        c * (1 - τ) ^ c * (u ∘ Γ) τ * deriv (u ∘ Γ) τ)) (Ioo 0 1) := fun τ hτ ↦ by
    have hmem : Γ τ ∈ U := hmaps (Ioo_subset_Icc_self hτ)
    have hud : DifferentiableAt ℝ u (Γ τ) :=
      ((hu _ hmem).contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)
    dsimp only
    rw [pohozaev_poly_arc_oneSub_eq (paramBC1_apply m₁ m₂ x₀) (vertexC1X_neg hx₀).ne hud
      (domain1_BC_balance hm₁ hm₂ hx₀)]
    rw [show c + 1 = ((n + 1 : ℕ) : ℝ) by dsimp [c]; push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast]
    dsimp [κ, c, n]
    push_cast
    ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  exact mul_nonneg hκ_pos (hardy_oneSub_ineq hc hV hmaps hφ hφ0)

/-- **Steps 4–5 on `Ω₂`**: `0 ≤ ∫_{BC'} (ω₁ + ω₂)` when `Odd m₁`, `0 < x₀`, and `u = 0` on `AC'`
(`Icc 2 3`, in particular at `C' = boundaryLoop 2`). -/
theorem domain2_BC_pohozaev_nonneg {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain2 m₁ m₂ x₀) (hx₀ : 0 < x₀) (hm₁ : Odd m₁)
    {U : Set ℂ} {u : ℂ → ℝ} {F : ℝ → ℝ} (hU : IsOpen U) (hregion : closure D.domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hF : ContDiff ℝ 1 F)
    (hu_AC : ∀ t ∈ Icc (2 : ℝ) 3, u (D.boundaryLoop t) = 0) :
    0 ≤ (∫ t in (1 : ℝ)..2, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
      ∫ t in (1 : ℝ)..2, pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop t := by
  let Γ := paramBC2 m₁ m₂ x₀
  have hΓ_cd := contDiff_paramBC2 m₁ m₂ x₀
  have hmaps : MapsTo Γ (Icc 0 1) U := fun τ hτ ↦ by
    have hfh := filledHull_subset_U_of_domain2 D hx₀ hregion
    refine hfh (subset_filledHull ⟨τ + 1,
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩)
    rcases hτ.1.eq_or_lt with rfl | hpos
    · simp only [zero_add, D.boundaryLoop_def, le_rfl, ↓reduceIte, D.upperArc_one, paramBC2_zero,
        Γ]
    · simp only [D.boundaryLoop_def, show ¬(τ + 1 ≤ 1) by linarith,
        show τ + 1 ≤ 2 by linarith [hτ.2], ↓reduceIte, add_sub_cancel_right, Γ]
  have heq : EqOn D.boundaryLoop (fun t ↦ Γ (t - 1)) (Ioo 1 (1 + 1)) := fun t ht ↦ by
    simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
      show t ≤ 2 by linarith [ht.2], ↓reduceIte, Γ]
  obtain ⟨h1x, h1y, h2x, h2y⟩ := continuousOn_pohozaev_fields (m₁ := m₁) (m₂ := m₂) hU hu hF
  have hi1 : IntervalIntegrable (pohozaevIntegrand1 m₁ m₂ u Γ) volume 0 1 := by
    rw [show pohozaevIntegrand1 m₁ m₂ u Γ = _ from funext (pohozaevIntegrand1_apply m₁ m₂ u Γ)]
    exact intervalIntegrable_fluxFun zero_le_one hΓ_cd hmaps h1x h1y
  have hi2 : IntervalIntegrable (pohozaevIntegrand2 m₁ m₂ u F Γ) volume 0 1 := by
    rw [show pohozaevIntegrand2 m₁ m₂ u F Γ = _ from funext (pohozaevIntegrand2_apply m₁ m₂ u F Γ)]
    exact intervalIntegrable_fluxFun zero_le_one hΓ_cd hmaps h2x h2y
  have hI1 : ∫ t in (1 : ℝ)..2, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t =
      ∫ τ in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u Γ τ := by
    simp_rw [pohozaevIntegrand1_apply]
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
      intervalIntegral_fluxFun_comp_sub 1 hΓ_cd.contDiffOn heq
  have hI2 : ∫ t in (1 : ℝ)..2, pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop t =
      ∫ τ in (0 : ℝ)..1, pohozaevIntegrand2 m₁ m₂ u F Γ τ := by
    simp_rw [pohozaevIntegrand2_apply]
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
      intervalIntegral_fluxFun_comp_sub 1 hΓ_cd.contDiffOn heq
  rw [hI1, hI2, ← intervalIntegral.integral_add hi1 hi2]
  let n : ℕ := m₁ + m₂ + m₁ * m₂
  let c : ℝ := (n : ℝ)
  have hc : 1 ≤ c := by
    have hm1_pos : 1 ≤ m₁ := hm₁.pos
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (by dsimp [n]; omega : 1 ≤ n)
  let κ : ℝ := (((m₂ : ℝ) + 2) * vertexC2Y m₁ m₂ x₀ ^ (m₁ + 1)) /
    (((m₁ : ℝ) + 2) * vertexC2X m₂ x₀)
  have hκ_pos : 0 ≤ κ := by
    have hx_pos : 0 < vertexC2X m₂ x₀ := vertexC2X_pos hx₀
    have hy_neg : vertexC2Y m₁ m₂ x₀ < 0 := vertexC2Y_neg hx₀
    have hpow : 0 < vertexC2Y m₁ m₂ x₀ ^ (m₁ + 1) :=
      (hm₁.add_odd odd_one).pow_pos hy_neg.ne
    exact div_nonneg (by positivity) (by positivity)
  let ψ : ℝ → ℝ := fun s ↦ u (Γ (1 - s))
  let V : Set ℝ := (fun s : ℝ ↦ Γ (1 - s)) ⁻¹' U
  have hrev_cd : ContDiff ℝ 1 (fun s : ℝ ↦ Γ (1 - s)) :=
    hΓ_cd.comp (contDiff_const.sub contDiff_id)
  have hV : IsOpen V := hU.preimage hrev_cd.continuous
  have hsub : Icc 0 1 ⊆ V := fun s hs ↦ hmaps ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
  have hψ : ContDiffOn ℝ 1 ψ V := (hu.of_le (by norm_num)).comp hrev_cd.contDiffOn fun _ h ↦ h
  have hψ0 : ψ 0 = 0 := by
    have hC : Γ 1 = D.boundaryLoop 2 := by
      simp only [Γ, D.boundaryLoop_def, show ¬((2 : ℝ) ≤ 1) by norm_num, le_rfl, ↓reduceIte,
        show (2 : ℝ) - 1 = 1 by norm_num]
    dsimp [ψ]
    rw [sub_zero, hC]
    exact hu_AC 2 (by norm_num)
  have hsub_int : ∫ τ in (0 : ℝ)..1,
      (pohozaevIntegrand1 m₁ m₂ u Γ τ + pohozaevIntegrand2 m₁ m₂ u F Γ τ) =
      ∫ s in (0 : ℝ)..1,
        (pohozaevIntegrand1 m₁ m₂ u Γ (1 - s) + pohozaevIntegrand2 m₁ m₂ u F Γ (1 - s)) := by
    simpa only [sub_zero, sub_self] using
      (intervalIntegral.integral_comp_sub_left
        (fun τ ↦ pohozaevIntegrand1 m₁ m₂ u Γ τ + pohozaevIntegrand2 m₁ m₂ u F Γ τ)
        1 (a := 0) (b := 1)).symm
  have hcongr : EqOn (fun s ↦ pohozaevIntegrand1 m₁ m₂ u Γ (1 - s) +
        pohozaevIntegrand2 m₁ m₂ u F Γ (1 - s))
      (fun s ↦ κ * (2 * (1 - s) ^ (c + 1) * (deriv ψ s) ^ 2 -
        c * (1 - s) ^ c * ψ s * deriv ψ s)) (Ioo 0 1) := fun s hs ↦ by
    have h1s : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2.le, by linarith [hs.1]⟩
    have hmem : Γ (1 - s) ∈ U := hmaps h1s
    have hud : DifferentiableAt ℝ u (Γ (1 - s)) :=
      ((hu _ hmem).contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)
    have hΓ_at : DifferentiableAt ℝ Γ (1 - s) := hΓ_cd.differentiable one_ne_zero (1 - s)
    have huΓ_at : DifferentiableAt ℝ (u ∘ Γ) (1 - s) := hud.comp (1 - s) hΓ_at
    have hdψ : deriv ψ s = -deriv (u ∘ Γ) (1 - s) := by
      have hc' : HasDerivAt ψ (deriv (u ∘ Γ) (1 - s) * (-1)) s :=
        huΓ_at.hasDerivAt.comp s ((hasDerivAt_id s).const_sub 1)
      simpa using hc'.deriv
    dsimp only
    rw [pohozaev_poly_arc_id_eq (paramBC2_apply m₁ m₂ x₀) (vertexC2X_pos hx₀).ne' hud
      (domain2_BC_balance hm₁ hx₀),
      show deriv (u ∘ Γ) (1 - s) = -deriv ψ s by linarith [hdψ],
      show c + 1 = ((n + 1 : ℕ) : ℝ) by dsimp [c]; push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast]
    dsimp [κ, c, n, ψ]
    push_cast
    ring
  rw [hsub_int, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  exact mul_nonneg hκ_pos (hardy_oneSub_ineq hc hV hsub hψ hψ0)

end BoundaryPositivity

end Papers.arxiv_2411_03970
