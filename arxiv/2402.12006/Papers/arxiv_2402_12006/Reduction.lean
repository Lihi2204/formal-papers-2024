module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12006.NonlocalWeak

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Subcritical Nonlinearity Functional `G` and Fréchet Differentiability

This module formalizes the subcritical nonlinearity functional
`G(u) = (1 / q) ∫ g(x) |u(x)|^q dx` and its continuous Fréchet derivative `G' ∈ C¹(H^s(ℝ³), ℝ)`
for Shen, Squassina, and Zeng (`arXiv:2402.12006`, Section 2.1, lines 570–600). Weak sequential
continuity, the full Euler–Lagrange functional `φ`, and Definition 2.1 are built on top of this
module in `EnergyFunctional.lean`.

## Main declarations

* `Papers.arxiv_2402_12006.HasSubcritNonlinWeight`: unified subcritical weight hypothesis
  `1 < q < 2^*_s` and `g ∈ L^{q₀}(ℝ³)` implied by each of `(H₃)`, `(H₄)`, `(H₅)`.
* `Papers.arxiv_2402_12006.nonlinFunctional`, `Papers.arxiv_2402_12006.nonlinDeriv`,
  `Papers.arxiv_2402_12006.nonlinDerivCLM`: subcritical nonlinearity energy `G` and `G'`.
* `Papers.arxiv_2402_12006.exists_abs_nonlinFunctional_le_mul_specNorm`,
  `Papers.arxiv_2402_12006.exists_abs_nonlinDeriv_le_mul_specNorm`: Sobolev–Hölder estimates on
  `(X, ‖·‖_X)`.
* `Papers.arxiv_2402_12006.hasFDerivAt_nonlinFunctional`,
  `Papers.arxiv_2402_12006.contDiff_nonlinFunctional`: `C¹` Fréchet smoothness of `G`.

## Source correspondence

* `LMX24.tex` (`\subsection{Formulation of problem}`,
  lines 570–600):
  * Subcritical nonlinearity term in Eq. (13) (line 577): `nonlinFunctional`.
  * Nonlinearity derivative term (line 584): `nonlinDeriv`, `hasFDerivAt_nonlinFunctional`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2402_12006

/-! ### Subcritical Nonlinearity Assumption and Pointwise Power Bounds -/

section SubcriticalNonlinearity

/-- Unified subcritical nonlinearity assumption: `1 < q < 2^*_s` and
`g ∈ L^{nonlinExp s q}(ℝ³)`. -/
@[expose, nolint defsWithUnderscore]
def HasSubcritNonlinWeight (s q : ℝ) (g : R3 → ℝ) : Prop :=
  1 < q ∧ q < critExp s ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume

/-- Definitional unfolding of `HasSubcritNonlinWeight`. -/
theorem hasSubcritNonlinWeight_def (s q : ℝ) (g : R3 → ℝ) :
    HasSubcritNonlinWeight s q g ↔
      1 < q ∧ q < critExp s ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume := Iff.rfl

/-- Assumption `(H₃)` implies `HasSubcritNonlinWeight`. -/
theorem HasSublinearNonlinearity.hasSubcritNonlinWeight {s q : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) {g : R3 → ℝ} (hg : HasSublinearNonlinearity s q g) :
    HasSubcritNonlinWeight s q g :=
  ⟨hg.1, hg.2.1.trans (by linarith [four_lt_critExp hs₀ hs₁]), hg.2.2⟩

/-- Assumption `(H₄)` implies `HasSubcritNonlinWeight`. -/
theorem HasSubquadraticNegNonlinearity.hasSubcritNonlinWeight {s q : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) {g : R3 → ℝ} (hg : HasSubquadraticNegNonlinearity s q g) :
    HasSubcritNonlinWeight s q g :=
  ⟨by linarith [hg.1], hg.2.1.trans (by linarith [four_lt_critExp hs₀ hs₁]), hg.2.2.1⟩

/-- Assumption `(H₅)` implies `HasSubcritNonlinWeight`. -/
theorem HasSuperquadraticPosNonlinearity.hasSubcritNonlinWeight {s q : ℝ} {g : R3 → ℝ}
    (hg : HasSuperquadraticPosNonlinearity s q g) :
    HasSubcritNonlinWeight s q g :=
  ⟨by linarith [hg.1], hg.2.1, hg.2.2.1⟩

/-- Any of `(H₃)`–`(H₅)` implies `HasSubcritNonlinWeight`. -/
theorem HasNonlinearityAssumption.hasSubcritNonlinWeight {s q : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) {g : R3 → ℝ} (hg : HasNonlinearityAssumption s q g) :
    HasSubcritNonlinWeight s q g := by
  rcases hg with h3 | h4 | h5
  · exact h3.hasSubcritNonlinWeight hs₀ hs₁
  · exact h4.hasSubcritNonlinWeight hs₀ hs₁
  · exact h5.hasSubcritNonlinWeight

/-- The scalar power-nonlinearity derivative `|t|^{q-2} t`. -/
@[nolint defsWithUnderscore]
def pDeriv (q t : ℝ) : ℝ :=
  |t| ^ (q - 2) * t

/-- Definitional formula for `pDeriv`. -/
theorem pDeriv_def (q t : ℝ) : pDeriv q t = |t| ^ (q - 2) * t := by rfl

/-- Evaluation of `pDeriv` at `0`. -/
@[simp]
theorem pDeriv_zero (q : ℝ) : pDeriv q 0 = 0 := by
  simp [pDeriv]

/-- Oddness of `pDeriv` in the scalar variable. -/
theorem pDeriv_neg (q t : ℝ) : pDeriv q (-t) = -pDeriv q t := by
  simp [pDeriv, abs_neg]

private lemma pDeriv_eq_rpow_of_nonneg {q x : ℝ} (hq : 1 < q) (hx : 0 ≤ x) :
    pDeriv q x = x ^ (q - 1) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [pDeriv_zero, Real.zero_rpow (by linarith)]
  · rw [pDeriv_def, abs_of_pos hx_pos]
    conv_lhs => rhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx_pos]
    ring_nf

/-- Modulus identity `|pDeriv q t| = |t|^(q-1)` for `1 < q`. -/
theorem abs_pDeriv_eq {q : ℝ} (hq : 1 < q) (t : ℝ) : |pDeriv q t| = |t| ^ (q - 1) := by
  by_cases ht : t = 0
  · subst ht; rw [pDeriv_zero, abs_zero, Real.zero_rpow (by linarith)]
  · rw [pDeriv_def, abs_mul]
    have hpos : 0 < |t| := abs_pos.mpr ht
    rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    conv_lhs => rhs; rw [← Real.rpow_one |t|]
    rw [← Real.rpow_add hpos]
    ring_nf

/-- Euler identity `pDeriv q t * t = |t|^q` for `1 < q`. -/
theorem pDeriv_mul_self {q : ℝ} (hq : 1 < q) (t : ℝ) : pDeriv q t * t = |t| ^ q := by
  by_cases ht : t = 0
  · subst ht; rw [pDeriv_zero, zero_mul, abs_zero, Real.zero_rpow (by linarith)]
  · have hpos : 0 < |t| := abs_pos.mpr ht
    have hsq : t * t = |t| ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]; ring
    rw [pDeriv_def, mul_assoc, hsq, ← Real.rpow_add hpos]
    ring_nf

private lemma measurable_pDeriv (q : ℝ) : Measurable (pDeriv q) := by
  change Measurable fun t : ℝ ↦ |t| ^ (q - 2) * t
  exact (continuous_abs.measurable.pow_const _).mul measurable_id

/-- Pointwise Hölder difference bound for `pDeriv q` when `1 < q ≤ 2`. -/
theorem abs_pDeriv_sub_pDeriv_le_of_le_two {q : ℝ} (hq₁ : 1 < q) (hq₂ : q ≤ 2) (a b : ℝ) :
    |pDeriv q a - pDeriv q b| ≤ 2 * |a - b| ^ (q - 1) := by
  have h1 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |pDeriv q x - pDeriv q y| ≤ |x - y| ^ (q - 1) := by
    intro x y hx hy
    rw [pDeriv_eq_rpow_of_nonneg hq₁ hx, pDeriv_eq_rpow_of_nonneg hq₁ hy]
    exact Real.abs_rpow_sub_rpow_le hx hy (by linarith) (by linarith)
  have h2 : ∀ x y : ℝ, 0 ≤ x → y ≤ 0 →
      |pDeriv q x - pDeriv q y| ≤ 2 * |x - y| ^ (q - 1) := by
    intro x y hx hy
    have hny : 0 ≤ -y := neg_nonneg.mpr hy
    have hx_eq : pDeriv q x = x ^ (q - 1) := pDeriv_eq_rpow_of_nonneg hq₁ hx
    have hy_eq : pDeriv q y = -((-y) ^ (q - 1)) := by
      rw [← neg_neg y, pDeriv_neg, neg_neg, pDeriv_eq_rpow_of_nonneg hq₁ hny]
    rw [hx_eq, hy_eq, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hny _))]
    have hax : x ≤ |x - y| := (show x ≤ x - y by linarith).trans (le_abs_self _)
    have hay : -y ≤ |x - y| := (show -y ≤ x - y by linarith).trans (le_abs_self _)
    have hrx : x ^ (q - 1) ≤ |x - y| ^ (q - 1) := Real.rpow_le_rpow hx hax (by linarith)
    have hry : (-y) ^ (q - 1) ≤ |x - y| ^ (q - 1) := Real.rpow_le_rpow hny hay (by linarith)
    linarith
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · exact (h1 a b ha hb).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · exact h2 a b ha hb
  · rw [abs_sub_comm (pDeriv q a), abs_sub_comm a b]
    exact h2 b a hb ha
  · have hna : 0 ≤ -a := neg_nonneg.mpr ha
    have hnb : 0 ≤ -b := neg_nonneg.mpr hb
    have ha_neg : pDeriv q a = -pDeriv q (-a) := by rw [← pDeriv_neg, neg_neg]
    have hb_neg : pDeriv q b = -pDeriv q (-b) := by rw [← pDeriv_neg, neg_neg]
    rw [ha_neg, hb_neg, neg_sub_neg]
    have hab_eq : |a - b| = |(-b) - (-a)| := congrArg abs (by ring)
    rw [hab_eq]
    exact (h1 (-b) (-a) hnb hna).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- Differentiability of `pDeriv q` everywhere on `ℝ` when `2 ≤ q`. -/
theorem hasDerivAt_pDeriv_of_two_le {q : ℝ} (hq : 2 ≤ q) (t : ℝ) :
    HasDerivAt (pDeriv q) ((q - 1) * |t| ^ (q - 2)) t := by
  rcases hq.eq_or_lt with rfl | hq_lt
  · have hfn : pDeriv 2 = id := by ext x; simp [pDeriv]
    rw [hfn, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, mul_one]
    exact (hasDerivAt_id t).congr_deriv (by norm_num)
  · have h2q : 0 < q - 2 := by linarith
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have h_ev : pDeriv q =ᶠ[𝓝 t] fun x : ℝ ↦ -((-x) ^ (q - 1)) := by
        filter_upwards [Iio_mem_nhds ht_neg] with x hx
        have hnx : 0 ≤ -x := (neg_pos.mpr (Set.mem_Iio.mp hx)).le
        rw [show pDeriv q x = -pDeriv q (-x) by rw [← pDeriv_neg, neg_neg],
          pDeriv_eq_rpow_of_nonneg (by linarith) hnx]
      have hderiv := ((Real.hasDerivAt_rpow_const (p := q - 1)
        (Or.inl (neg_pos.mpr ht_neg).ne')).comp t (hasDerivAt_neg t)).neg
      refine (hderiv.congr_of_eventuallyEq h_ev).congr_deriv ?_
      rw [abs_of_neg ht_neg]
      ring_nf
    · have h0_eq : (q - 1) * |(0 : ℝ)| ^ (q - 2) = 0 := by
        rw [abs_zero, Real.zero_rpow h2q.ne', mul_zero]
      rw [h0_eq, hasDerivAt_iff_isLittleO_nhds_zero]
      have hrem : (fun h : ℝ ↦ pDeriv q (0 + h) - pDeriv q 0 - h • (0 : ℝ)) = pDeriv q := by
        ext h; simp
      rw [hrem, Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards with h hh
        rw [hh, pDeriv_zero])]
      have hc : Continuous (fun h : ℝ ↦ |h| ^ (q - 2)) :=
        (Real.continuous_rpow_const h2q.le).comp continuous_abs
      have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (q - 2)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa [abs_zero, Real.zero_rpow h2q.ne'] using (hc.continuousAt (x := (0 : ℝ))).tendsto
      rw [tendsto_zero_iff_norm_tendsto_zero] at hlim ⊢
      refine hlim.congr fun h ↦ ?_
      by_cases hh : h = 0
      · subst hh; simp [Real.zero_rpow h2q.ne']
      · have hpos : 0 < |h| := abs_pos.mpr hh
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pDeriv_eq (by linarith),
          abs_of_nonneg (Real.rpow_nonneg hpos.le _),
          show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one,
          mul_div_cancel_right₀ _ hpos.ne']
    · have h_ev : pDeriv q =ᶠ[𝓝 t] fun x : ℝ ↦ x ^ (q - 1) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with x hx
        exact pDeriv_eq_rpow_of_nonneg (by linarith) (Set.mem_Ioi.mp hx).le
      have hderiv := Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl ht_pos.ne')
      refine (hderiv.congr_of_eventuallyEq h_ev).congr_deriv ?_
      rw [abs_of_pos ht_pos]
      ring_nf

private lemma abs_sub_le_of_hasDerivAt_bound {F f' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt F (f' x) x) {M a b : ℝ}
    (hbd : ∀ c : ℝ, |c| ≤ |a| + |b| → |f' c| ≤ M) : |F a - F b| ≤ M * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (F a), abs_sub_comm a b]
    exact this (fun c hc ↦ hbd c (by linarith)) (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f' hlt
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) (fun x _ ↦ hderiv x)
  have hsub : F b - F a = f' c * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
  have hcab : |c| ≤ |a| + |b| := abs_le.mpr
    ⟨by linarith [hc.1.le, neg_abs_le a, abs_nonneg b],
      by linarith [hc.2.le, le_abs_self b, abs_nonneg a]⟩
  rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm b a]
  exact mul_le_mul_of_nonneg_right (hbd c hcab) (abs_nonneg _)

/-- Pointwise MVT difference bound for `pDeriv q` when `2 ≤ q`. -/
theorem abs_pDeriv_sub_pDeriv_le_of_two_le {q : ℝ} (hq : 2 ≤ q) (a b : ℝ) :
    |pDeriv q a - pDeriv q b| ≤ (q - 1) * (|a| + |b|) ^ (q - 2) * |a - b| :=
  abs_sub_le_of_hasDerivAt_bound (hasDerivAt_pDeriv_of_two_le hq)
    fun c hcab ↦ by
      rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hcab (by linarith))
        (by linarith)

/-- Derivative of `(1 / q) * |t|^q` everywhere on `ℝ` for `1 < q`. -/
theorem hasDerivAt_abs_rpow_div {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / q) * |x| ^ q) (pDeriv q t) t := by
  have h := (hasDerivAt_abs_rpow t hq).const_mul (1 / q)
  refine h.congr_deriv ?_
  rw [pDeriv_def]
  have hq0 : q ≠ 0 := by linarith
  field_simp

/-- Pointwise MVT difference bound for `(1 / q) * |t|^q` when `1 < q`. -/
theorem abs_div_rpow_sub_le {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    |(1 / q) * |a| ^ q - (1 / q) * |b| ^ q| ≤ (|a| + |b|) ^ (q - 1) * |a - b| :=
  abs_sub_le_of_hasDerivAt_bound (hasDerivAt_abs_rpow_div hq)
    fun c hcab ↦ by
      rw [abs_pDeriv_eq hq]
      exact Real.rpow_le_rpow (abs_nonneg _) hcab (by linarith)

end SubcriticalNonlinearity

/-! ### Subcritical Nonlinearity Functional `G`, Derivative `G'`, and `C¹` Smoothness -/

section NonlinearityEstimates

/-- The subcritical nonlinearity functional `G(u) = (1/q) ∫ g(x) |u(x)|^q dx` on `Hs s`. -/
@[nolint defsWithUnderscore]
def nonlinFunctional {s : ℝ} (q : ℝ) (g : R3 → ℝ) (u : Hs s) : ℝ :=
  (1 / q) * ∫ x : R3, g x * |u.toLp x| ^ q

/-- Definitional formula for `nonlinFunctional`. -/
theorem nonlinFunctional_def {s : ℝ} (q : ℝ) (g : R3 → ℝ) (u : Hs s) :
    nonlinFunctional q g u = (1 / q) * ∫ x : R3, g x * |u.toLp x| ^ q := by rfl

/-- Evaluation of `nonlinFunctional` at `0` for `q > 0`. -/
@[simp]
theorem nonlinFunctional_zero {s q : ℝ} (hq : 0 < q) (g : R3 → ℝ) :
    nonlinFunctional q g (0 : Hs s) = 0 := by
  rw [nonlinFunctional_def]
  have hz : (fun x : R3 ↦ g x * |(0 : Hs s).toLp x| ^ q) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure R3)] with x hx
    rw [PaperLib.RealFracSobolev.toLp_zero, hx, Pi.zero_apply, abs_zero,
      Real.zero_rpow hq.ne', mul_zero]
  rw [integral_congr_ae hz, integral_zero, mul_zero]

/-- Evenness `G(-u) = G(u)` of `nonlinFunctional`. -/
@[simp]
theorem nonlinFunctional_neg {s : ℝ} (q : ℝ) (g : R3 → ℝ) (u : Hs s) :
    nonlinFunctional q g (-u) = nonlinFunctional q g u := by
  rw [nonlinFunctional_def, nonlinFunctional_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg u.toLp] with x hx
  rw [PaperLib.RealFracSobolev.toLp_neg, hx, Pi.neg_apply, abs_neg]

/-- Sign of `nonlinFunctional` for a.e. nonnegative weight `g` (e.g. `(H₅)`). -/
theorem nonlinFunctional_nonneg_of_nonneg_ae {s q : ℝ} (hq : 0 ≤ q) {g : R3 → ℝ}
    (hg : 0 ≤ᵐ[volume] g) (u : Hs s) : 0 ≤ nonlinFunctional q g u := by
  rw [nonlinFunctional_def]
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [hg] with x hxg
  exact mul_nonneg hxg (Real.rpow_nonneg (abs_nonneg _) q)

/-- Sign of `nonlinFunctional` for a.e. nonpositive weight `g` (e.g. `(H₄)`). -/
theorem nonlinFunctional_nonpos_of_nonpos_ae {s q : ℝ} (hq : 0 ≤ q) {g : R3 → ℝ}
    (hg : ∀ᵐ x ∂volume, g x ≤ 0) (u : Hs s) : nonlinFunctional q g u ≤ 0 := by
  rw [nonlinFunctional_def]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (integral_nonpos_of_ae ?_)
  filter_upwards [hg] with x hxg
  exact mul_nonpos_of_nonpos_of_nonneg hxg (Real.rpow_nonneg (abs_nonneg _) q)

/-- The directional derivative `G'(u)[v] = ∫ g(x) |u(x)|^{q-2} u(x) v(x) dx` on `Hs s`. -/
@[nolint defsWithUnderscore]
def nonlinDeriv {s : ℝ} (q : ℝ) (g : R3 → ℝ) (u v : Hs s) : ℝ :=
  ∫ x : R3, g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)

/-- Definitional formula for `nonlinDeriv`. -/
theorem nonlinDeriv_def {s : ℝ} (q : ℝ) (g : R3 → ℝ) (u v : Hs s) :
    nonlinDeriv q g u v =
      ∫ x : R3, g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x) := by rfl

/-- Expression for `nonlinDeriv` in terms of `pDeriv`. -/
theorem nonlinDeriv_eq_pDeriv {s : ℝ} (q : ℝ) (g : R3 → ℝ) (u v : Hs s) :
    nonlinDeriv q g u v = ∫ x : R3, g x * (pDeriv q (u.toLp x) * v.toLp x) := by rfl

/-- Homogeneous pairing `G'(u)[u] = q * G(u)` for `1 < q`. -/
theorem nonlinDeriv_self {s q : ℝ} (hq : 1 < q) (g : R3 → ℝ) (u : Hs s) :
    nonlinDeriv q g u u = q * nonlinFunctional q g u := by
  rw [nonlinDeriv_eq_pDeriv, nonlinFunctional_def]
  have heq : (fun x : R3 ↦ g x * (pDeriv q (u.toLp x) * u.toLp x)) =
      fun x : R3 ↦ g x * |u.toLp x| ^ q := by
    ext x; rw [pDeriv_mul_self hq]
  rw [heq, ← mul_assoc, mul_one_div_cancel (by linarith), one_mul]

private lemma memLp_critExp_hs {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (u : Hs s) :
    MemLp u.toLp (ENNReal.ofReal (critExp s)) volume := by
  have hs_pos : 0 < s := by linarith
  have hN : 2 * s < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  rw [critExp_eq, ← PaperLib.RealFracSobolev.critExpENN_def]
  exact PaperLib.RealFracSobolev.memLp_critExp hs_pos hN u

private lemma exists_eLpNorm_critExp_le_mul_norm {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Hs s,
      (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ C * ‖u‖ := by
  have hs_pos : 0 < s := by linarith
  have hN : 2 * s < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  obtain ⟨C, hC_pos, hC⟩ := PaperLib.RealFracSobolev.exists_eLpNorm_le_mul_norm (E := R3)
    hs_pos hN (by linarith [two_lt_critExp hs₀ hs₁] : (2 : ℝ) ≤ critExp s) le_rfl
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hC u)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
    ENNReal.toReal_ofReal (norm_nonneg u)] at h'

private lemma holderTriple_rpow_critExp (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.HolderTriple
      ((ENNReal.ofReal r * (ENNReal.ofReal (critExp s))⁻¹)⁻¹)
      (ENNReal.ofReal (critExp s))
      ((ENNReal.ofReal (r + 1) * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) := by
  refine ⟨?_⟩
  rw [inv_inv, inv_inv]
  conv_lhs => rhs; rw [← one_mul (ENNReal.ofReal (critExp s))⁻¹]
  rw [← ENNReal.ofReal_one, ← add_mul, ← ENNReal.ofReal_add hr zero_le_one]

private lemma memLp_rpow_bound_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f u : α → ℝ} {p : ℝ} (r : ℝ) (hr : 0 ≤ r)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hu : AEStronglyMeasurable u μ)
    (hle : ∀ᵐ x ∂μ, |u x| ≤ |f x| ^ r) :
    MemLp u ((ENNReal.ofReal r * (ENNReal.ofReal p)⁻¹)⁻¹) μ ∧
      eLpNorm u ((ENNReal.ofReal r * (ENNReal.ofReal p)⁻¹)⁻¹) μ ≤
        eLpNorm f (ENNReal.ofReal p) μ ^ r := by
  have hnorm := TauCeti.eLpNorm_le_eLpNorm_rpow (E := ℝ) (F := ℝ) hr hu
    (inv_inv (ENNReal.ofReal r * (ENNReal.ofReal p)⁻¹))
    (by simpa [Real.norm_eq_abs] using hle)
  have hlt : eLpNorm u ((ENNReal.ofReal r * (ENNReal.ofReal p)⁻¹)⁻¹) μ < ⊤ :=
    hnorm.trans_lt (ENNReal.rpow_lt_top_of_nonneg hr hf.eLpNorm_lt_top.ne)
  exact ⟨hlt, hnorm⟩

private lemma holderConjugate_nonlinExp_critExpDiv {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₁ : 1 < q) (hqs : q < critExp s) :
    ENNReal.HolderConjugate (ENNReal.ofReal (nonlinExp s q))
      ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) := by
  have hq0_pos : 0 < nonlinExp s q := by linarith [one_lt_nonlinExp hs₀ hs₁ hq₁ hqs]
  have hcrit_pos : 0 < critExp s := by linarith [four_lt_critExp hs₀ hs₁]
  refine ⟨?_⟩
  rw [inv_inv, inv_one,
    ← ENNReal.ofReal_inv_of_pos hq0_pos, ← ENNReal.ofReal_inv_of_pos hcrit_pos,
    ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    inv_nonlinExp_add_mul_inv_critExp, ENNReal.ofReal_one]

private lemma integrable_and_abs_integral_mul_of_holder {μ : Measure R3} {p₁ p₂ : ℝ≥0∞}
    [ENNReal.HolderConjugate p₁ p₂] {f F : R3 → ℝ} (hf : MemLp f p₁ μ) (hF : MemLp F p₂ μ) :
    Integrable (fun x : R3 ↦ f x * F x) μ ∧
      |∫ x : R3, f x * F x ∂μ| ≤ (eLpNorm f p₁ μ).toReal * (eLpNorm F p₂ μ).toReal := by
  have hint : Integrable (fun x : R3 ↦ f x * F x) μ := hf.integrable_mul hF
  refine ⟨hint, ?_⟩
  have hmul_le : eLpNorm (fun x : R3 ↦ f x * F x) 1 μ ≤ eLpNorm f p₁ μ * eLpNorm F p₂ μ :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := F) one_pos
  have h_eq_norm : ∫ x : R3, ‖f x * F x‖ ∂μ =
      (eLpNorm (fun x : R3 ↦ f x * F x) 1 μ).toReal := by
    rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
  have htop : eLpNorm f p₁ μ * eLpNorm F p₂ μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hF.eLpNorm_lt_top.ne
  calc |∫ x : R3, f x * F x ∂μ|
      = ‖∫ x : R3, f x * F x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : R3, ‖f x * F x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x : R3 ↦ f x * F x) 1 μ).toReal := h_eq_norm
    _ ≤ (eLpNorm f p₁ μ * eLpNorm F p₂ μ).toReal := ENNReal.toReal_mono htop hmul_le
    _ = (eLpNorm f p₁ μ).toReal * (eLpNorm F p₂ μ).toReal := ENNReal.toReal_mul

private lemma integrable_and_abs_integral_mul_of_memLp {s q : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) (hq₁ : 1 < q) (hqs : q < critExp s) {g' F : R3 → ℝ}
    (hg' : MemLp g' (ENNReal.ofReal (nonlinExp s q)) volume)
    (hF : MemLp F ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) volume) :
    Integrable (fun x : R3 ↦ g' x * F x) volume ∧
      |∫ x : R3, g' x * F x| ≤
        (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
          (eLpNorm F ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) volume).toReal := by
  let _ := holderConjugate_nonlinExp_critExpDiv hs₀ hs₁ hq₁ hqs
  exact integrable_and_abs_integral_mul_of_holder hg' hF

private lemma eLpNorm_abs_eq {μ : Measure R3} (f : R3 → ℝ) (p : ℝ≥0∞)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ |f x|) p μ = eLpNorm f p μ := by
  simpa only [← Real.norm_eq_abs] using eLpNorm_norm f hf

private lemma memLp_rpow_mul_critExp {s r : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (hr : 0 ≤ r)
    {μ : Measure R3} {f b : R3 → ℝ}
    (hf : MemLp f ((ENNReal.ofReal r * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) μ)
    (hb : MemLp b (ENNReal.ofReal (critExp s)) μ) :
    MemLp (fun x : R3 ↦ f x * b x)
        ((ENNReal.ofReal (r + 1) * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) μ ∧
      eLpNorm (fun x : R3 ↦ f x * b x)
          ((ENNReal.ofReal (r + 1) * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) μ ≤
        eLpNorm f ((ENNReal.ofReal r * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) μ *
          eLpNorm b (ENNReal.ofReal (critExp s)) μ := by
  have hcrit_pos : 0 < critExp s := by linarith [four_lt_critExp hs₀ hs₁]
  let _ := holderTriple_rpow_critExp s hr
  have hpos : 0 < (ENNReal.ofReal (r + 1) * (ENNReal.ofReal (critExp s))⁻¹)⁻¹ := by
    rw [ENNReal.inv_pos]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcrit_pos).ne')
  exact ⟨hf.mul hb, eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := b) hpos⟩

private lemma memLp_prod_rpow_critExp {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₁ : 1 < q) {μ : Measure R3} {a b f : R3 → ℝ}
    (ha : MemLp a (ENNReal.ofReal (critExp s)) μ)
    (hb : MemLp b (ENNReal.ofReal (critExp s)) μ) (hf : AEStronglyMeasurable f μ)
    (hle : ∀ᵐ x ∂μ, |f x| ≤ |a x| ^ (q - 1)) :
    MemLp (fun x : R3 ↦ f x * b x) ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) μ ∧
      eLpNorm (fun x : R3 ↦ f x * b x) ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) μ ≤
        eLpNorm a (ENNReal.ofReal (critExp s)) μ ^ (q - 1) *
          eLpNorm b (ENNReal.ofReal (critExp s)) μ := by
  obtain ⟨hf_mem, hf_norm⟩ := memLp_rpow_bound_of_memLp (q - 1) (by linarith) ha hf hle
  obtain ⟨hmem, hnorm⟩ := memLp_rpow_mul_critExp hs₀ hs₁ (by linarith) hf_mem hb
  rw [show q - 1 + 1 = q by ring] at hmem hnorm
  exact ⟨hmem, hnorm.trans (by gcongr)⟩

private lemma memLp_triple_rpow_critExp {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₂ : 2 ≤ q) {μ : Measure R3} {a d b f : R3 → ℝ}
    (ha : MemLp a (ENNReal.ofReal (critExp s)) μ)
    (hd : MemLp d (ENNReal.ofReal (critExp s)) μ)
    (hb : MemLp b (ENNReal.ofReal (critExp s)) μ) (hf : AEStronglyMeasurable f μ)
    (hle : ∀ᵐ x ∂μ, |f x| ≤ |a x| ^ (q - 2) * |d x|) :
    MemLp (fun x : R3 ↦ f x * b x) ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) μ ∧
      eLpNorm (fun x : R3 ↦ f x * b x) ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) μ ≤
        eLpNorm a (ENNReal.ofReal (critExp s)) μ ^ (q - 2) *
          eLpNorm d (ENNReal.ofReal (critExp s)) μ *
          eLpNorm b (ENNReal.ofReal (critExp s)) μ := by
  have hmeas_a : AEStronglyMeasurable (fun x : R3 ↦ |a x| ^ (q - 2)) μ :=
    ((Real.continuous_rpow_const (by linarith)).comp continuous_abs).comp_aestronglyMeasurable
      ha.aestronglyMeasurable
  obtain ⟨ha_mem, ha_norm⟩ := memLp_rpow_bound_of_memLp (q - 2) (by linarith) ha hmeas_a
    (.of_forall fun x ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
  obtain ⟨hmid_mem, hmid_norm⟩ := memLp_rpow_mul_critExp hs₀ hs₁ (by linarith)
    (b := fun x : R3 ↦ |d x|) ha_mem hd.abs
  rw [show q - 2 + 1 = q - 1 by ring] at hmid_mem hmid_norm
  rw [eLpNorm_abs_eq _ _ hd.aestronglyMeasurable] at hmid_norm
  have hle_norm : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖|a x| ^ (q - 2) * |d x|‖ := by
    filter_upwards [hle] with x hx
    simp only [Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  have hf_mem : MemLp f ((ENNReal.ofReal (q - 1) * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) μ :=
    hmid_mem.of_le_mul (c := 1) hf (by simpa only [one_mul] using hle_norm)
  have hf_norm : eLpNorm f ((ENNReal.ofReal (q - 1) * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) μ ≤
      eLpNorm a (ENNReal.ofReal (critExp s)) μ ^ (q - 2) *
        eLpNorm d (ENNReal.ofReal (critExp s)) μ :=
    (eLpNorm_mono_ae hf hle_norm).trans
      (hmid_norm.trans (mul_le_mul_of_nonneg_right ha_norm zero_le))
  obtain ⟨hmem, hnorm⟩ := memLp_rpow_mul_critExp hs₀ hs₁ (by linarith) hf_mem hb
  rw [show q - 1 + 1 = q by ring] at hmem hnorm
  exact ⟨hmem, hnorm.trans (by gcongr)⟩

private lemma integrable_and_abs_integral_mul_abs_rpow_le {s q : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) (hq₁ : 1 < q) (hqs : q < critExp s) {g' : R3 → ℝ}
    (hg' : MemLp g' (ENNReal.ofReal (nonlinExp s q)) volume) (u : Hs s) :
    Integrable (fun x : R3 ↦ g' x * |u.toLp x| ^ q) volume ∧
      |∫ x : R3, g' x * |u.toLp x| ^ q| ≤
        (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
          (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ q := by
  have hu_crit := memLp_critExp_hs hs₀ hs₁ u
  have hmeas : AEStronglyMeasurable (fun x : R3 ↦ |u.toLp x| ^ q) volume :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ q)).comp
      continuous_abs).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.toLp)
  obtain ⟨huq_mem, huq_norm⟩ := memLp_rpow_bound_of_memLp q (by linarith) hu_crit hmeas
    (.of_forall fun x ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)])
  obtain ⟨hint, hbd⟩ := integrable_and_abs_integral_mul_of_memLp hs₀ hs₁ hq₁ hqs hg' huq_mem
  refine ⟨hint, hbd.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have htop : eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume ^ q ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) hu_crit.eLpNorm_lt_top.ne).ne
  calc (eLpNorm (fun x : R3 ↦ |u.toLp x| ^ q)
        ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) volume).toReal
      ≤ (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume ^ q).toReal :=
        ENNReal.toReal_mono htop huq_norm
    _ = (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ q := by
        rw [ENNReal.toReal_rpow]

/-- Integrability of the subcritical nonlinearity integrand `g(x) |u(x)|^q`. -/
theorem integrable_nonlinFunctional {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) (u : Hs s) :
    Integrable (fun x : R3 ↦ g x * |u.toLp x| ^ q) volume :=
  (integrable_and_abs_integral_mul_abs_rpow_le hs₀ hs₁ hq.1 hq.2.1 hq.2.2 u).1

/-- Hölder bound `|G(u)| ≤ (1/q) ‖g‖_{L^{q₀}} ‖u‖_{L^{2^*_s}}^q`. -/
theorem abs_nonlinFunctional_le_mul_eLpNorm {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) (u : Hs s) :
    |nonlinFunctional q g u| ≤
      (1 / q) * (eLpNorm g (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
        (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ q := by
  have h1q : 0 ≤ 1 / q := by positivity [hq.1]
  rw [nonlinFunctional_def, abs_mul, abs_of_nonneg h1q, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (integrable_and_abs_integral_mul_abs_rpow_le hs₀ hs₁ hq.1 hq.2.1 hq.2.2 u).2 h1q

private lemma rpow_sub_one_mul_self {a q : ℝ} (ha : 0 < a) : a ^ (q - 1) * a = a ^ q := by
  conv_lhs => rhs; rw [← Real.rpow_one a]
  rw [← Real.rpow_add ha]; ring_nf

/-- Sobolev bound `|G(u)| ≤ C ‖u‖_{H^s}^q` on `Hs s`. -/
theorem exists_abs_nonlinFunctional_le_mul_norm {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Hs s, |nonlinFunctional q g u| ≤ C * ‖u‖ ^ q := by
  obtain ⟨S, hS_pos, hS⟩ := exists_eLpNorm_critExp_le_mul_norm hs₀ hs₁
  set Mg := (eLpNorm g (ENNReal.ofReal (nonlinExp s q)) volume).toReal
  refine ⟨max ((1 / q) * Mg * S ^ q) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u ↦ ?_⟩
  have hpow : (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ q ≤
      S ^ q * ‖u‖ ^ q := by
    rw [← Real.mul_rpow hS_pos.le (norm_nonneg u)]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hS u) (by linarith [hq.1])
  exact (abs_nonlinFunctional_le_mul_eLpNorm hs₀ hs₁ hq u).trans
    ((mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity [hq.1])
      ENNReal.toReal_nonneg)).trans (by
      rw [show (1 / q) * Mg * (S ^ q * ‖u‖ ^ q) = ((1 / q) * Mg * S ^ q) * ‖u‖ ^ q by ring]
      gcongr; exact le_max_left _ _))

/-- Sobolev bound `|G(u)| ≤ C ‖u‖_X^q` with respect to the spectral norm `specNorm`. -/
theorem exists_abs_nonlinFunctional_le_mul_specNorm {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) {g : R3 → ℝ}
    (hq : HasSubcritNonlinWeight s q g) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Hs s, |nonlinFunctional q g u| ≤ C * specNorm s V u ^ q := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_nonlinFunctional_le_mul_norm hs₀ hs₁ hq
  obtain ⟨c₁, _, hc₁_pos, _, h_equiv⟩ := exists_specNorm_equiv hV
  refine ⟨C / c₁ ^ q, div_pos hC_pos (Real.rpow_pos_of_pos hc₁_pos q), fun u ↦ ?_⟩
  have hle : ‖u‖ ≤ specNorm s V u / c₁ := (le_div_iff₀' hc₁_pos).mpr (h_equiv u).1
  refine (hC u).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg u) hle (by linarith [hq.1])) hC_pos.le).trans_eq ?_)
  rw [Real.div_rpow (specNorm_nonneg s V u) hc₁_pos.le]; ring

private lemma integrable_and_abs_integral_mul_pDeriv_mul_le {s q : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) (hq₁ : 1 < q) (hqs : q < critExp s) {g' : R3 → ℝ}
    (hg' : MemLp g' (ENNReal.ofReal (nonlinExp s q)) volume) (u v : Hs s) :
    Integrable (fun x : R3 ↦ g' x * (pDeriv q (u.toLp x) * v.toLp x)) volume ∧
      |∫ x : R3, g' x * (pDeriv q (u.toLp x) * v.toLp x)| ≤
        (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
          (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ (q - 1) *
          (eLpNorm v.toLp (ENNReal.ofReal (critExp s)) volume).toReal := by
  have hu_crit := memLp_critExp_hs hs₀ hs₁ u
  have hv_crit := memLp_critExp_hs hs₀ hs₁ v
  have hmeas_u : AEStronglyMeasurable (fun x : R3 ↦ pDeriv q (u.toLp x)) volume :=
    ((measurable_pDeriv q).comp_aemeasurable
      (Lp.aestronglyMeasurable u.toLp).aemeasurable).aestronglyMeasurable
  obtain ⟨hF_mem, hF_norm⟩ := memLp_prod_rpow_critExp hs₀ hs₁ hq₁ hu_crit hv_crit hmeas_u
    (.of_forall fun x ↦ by rw [abs_pDeriv_eq hq₁])
  obtain ⟨hint, hbd⟩ := integrable_and_abs_integral_mul_of_memLp hs₀ hs₁ hq₁ hqs hg' hF_mem
  refine ⟨hint, hbd.trans ?_⟩
  have htop : eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume ^ (q - 1) *
      eLpNorm v.toLp (ENNReal.ofReal (critExp s)) volume ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hu_crit.eLpNorm_lt_top.ne).ne
      hv_crit.eLpNorm_lt_top.ne
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono htop hF_norm).trans_eq ?_)
    ENNReal.toReal_nonneg
  rw [ENNReal.toReal_mul, ENNReal.toReal_rpow]

/-- Integrability of the nonlinearity derivative integrand `g(x) |u(x)|^{q-2} u(x) v(x)`. -/
theorem integrable_nonlinDeriv {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) (u v : Hs s) :
    Integrable (fun x : R3 ↦ g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)) volume :=
  (integrable_and_abs_integral_mul_pDeriv_mul_le hs₀ hs₁ hq.1 hq.2.1 hq.2.2 u v).1

/-- Hölder bound `|G'(u)[v]| ≤ ‖g‖_{L^{q₀}} ‖u‖_{L^{2^*_s}}^{q-1} ‖v‖_{L^{2^*_s}}`. -/
theorem abs_nonlinDeriv_le_mul_eLpNorm {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) (u v : Hs s) :
    |nonlinDeriv q g u v| ≤
      (eLpNorm g (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
        (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ (q - 1) *
        (eLpNorm v.toLp (ENNReal.ofReal (critExp s)) volume).toReal :=
  (integrable_and_abs_integral_mul_pDeriv_mul_le hs₀ hs₁ hq.1 hq.2.1 hq.2.2 u v).2

/-- Sobolev bound `|G'(u)[v]| ≤ C ‖u‖_{H^s}^{q-1} ‖v‖_{H^s}` on `Hs s`. -/
theorem exists_abs_nonlinDeriv_le_mul_norm {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Hs s, |nonlinDeriv q g u v| ≤ C * ‖u‖ ^ (q - 1) * ‖v‖ := by
  obtain ⟨S, hS_pos, hS⟩ := exists_eLpNorm_critExp_le_mul_norm hs₀ hs₁
  set Mg := (eLpNorm g (ENNReal.ofReal (nonlinExp s q)) volume).toReal
  refine ⟨max (Mg * S ^ q) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u v ↦ ?_⟩
  have hpow : (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ (q - 1) ≤
      S ^ (q - 1) * ‖u‖ ^ (q - 1) := by
    rw [← Real.mul_rpow hS_pos.le (norm_nonneg u)]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hS u) (by linarith [hq.1])
  refine (abs_nonlinDeriv_le_mul_eLpNorm hs₀ hs₁ hq u v).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg) (hS v)
    ENNReal.toReal_nonneg (by positivity)).trans ?_
  rw [show Mg * (S ^ (q - 1) * ‖u‖ ^ (q - 1)) * (S * ‖v‖) =
    (Mg * (S ^ (q - 1) * S)) * ‖u‖ ^ (q - 1) * ‖v‖ by ring, rpow_sub_one_mul_self hS_pos]
  gcongr; exact le_max_left _ _

/-- Sobolev bound `|G'(u)[v]| ≤ C ‖u‖_X^{q-1} ‖v‖_X` with respect to `specNorm`. -/
theorem exists_abs_nonlinDeriv_le_mul_specNorm {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) {g : R3 → ℝ}
    (hq : HasSubcritNonlinWeight s q g) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Hs s,
      |nonlinDeriv q g u v| ≤ C * specNorm s V u ^ (q - 1) * specNorm s V v := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_nonlinDeriv_le_mul_norm hs₀ hs₁ hq
  obtain ⟨c₁, _, hc₁_pos, _, h_equiv⟩ := exists_specNorm_equiv hV
  refine ⟨C / c₁ ^ q, div_pos hC_pos (Real.rpow_pos_of_pos hc₁_pos q), fun u v ↦ ?_⟩
  have hu : ‖u‖ ≤ specNorm s V u / c₁ := (le_div_iff₀' hc₁_pos).mpr (h_equiv u).1
  have hv : ‖v‖ ≤ specNorm s V v / c₁ := (le_div_iff₀' hc₁_pos).mpr (h_equiv v).1
  have hpow : ‖u‖ ^ (q - 1) ≤ (specNorm s V u / c₁) ^ (q - 1) :=
    Real.rpow_le_rpow (norm_nonneg u) hu (by linarith [hq.1])
  refine (hC u v).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hpow hC_pos.le) hv
    (norm_nonneg v) (mul_nonneg hC_pos.le
      (Real.rpow_nonneg (div_nonneg (specNorm_nonneg s V u) hc₁_pos.le) _))).trans_eq ?_)
  rw [Real.div_rpow (specNorm_nonneg s V u) hc₁_pos.le,
    show C * (specNorm s V u ^ (q - 1) / c₁ ^ (q - 1)) * (specNorm s V v / c₁) =
      C / (c₁ ^ (q - 1) * c₁) * specNorm s V u ^ (q - 1) * specNorm s V v by ring,
    rpow_sub_one_mul_self hc₁_pos]

/-- Additivity in the test vector for `nonlinDeriv`. -/
theorem nonlinDeriv_add_right {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) (u v₁ v₂ : Hs s) :
    nonlinDeriv q g u (v₁ + v₂) = nonlinDeriv q g u v₁ + nonlinDeriv q g u v₂ := by
  simp only [nonlinDeriv_def]
  have hadd : (fun x : R3 ↦ g x * (|u.toLp x| ^ (q - 2) * u.toLp x * (v₁ + v₂).toLp x)) =ᵐ[volume]
      fun x : R3 ↦ g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v₁.toLp x) +
        g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v₂.toLp x) := by
    filter_upwards [Lp.coeFn_add v₁.toLp v₂.toLp] with x hx
    rw [PaperLib.RealFracSobolev.toLp_add, hx, Pi.add_apply]; ring
  rw [integral_congr_ae hadd,
    integral_add (integrable_nonlinDeriv hs₀ hs₁ hq u v₁)
      (integrable_nonlinDeriv hs₀ hs₁ hq u v₂)]

/-- Scalar linearity in the test vector for `nonlinDeriv`. -/
theorem nonlinDeriv_smul_right {s q : ℝ} {g : R3 → ℝ} (c : ℝ) (u v : Hs s) :
    nonlinDeriv q g u (c • v) = c * nonlinDeriv q g u v := by
  simp only [nonlinDeriv_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c v.toLp] with x hx
  rw [PaperLib.RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul]; ring

/-- Continuous linear functional representation of `G'(u)` in `(H^s(ℝ³))^*`. -/
@[nolint defsWithUnderscore]
def nonlinDerivCLM {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) {g : R3 → ℝ}
    (hq : HasSubcritNonlinWeight s q g) (u : Hs s) : StrongDual ℝ (Hs s) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ nonlinDeriv q g u v
      map_add' := nonlinDeriv_add_right hs₀ hs₁ hq u
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, nonlinDeriv_smul_right] }
    ((exists_abs_nonlinDeriv_le_mul_norm hs₀ hs₁ hq).choose * ‖u‖ ^ (q - 1))
    (fun v ↦ by
      rw [Real.norm_eq_abs]
      exact (exists_abs_nonlinDeriv_le_mul_norm hs₀ hs₁ hq).choose_spec.2 u v)

/-- Evaluation formula for `nonlinDerivCLM`. -/
@[simp]
theorem nonlinDerivCLM_apply {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) {g : R3 → ℝ}
    (hq : HasSubcritNonlinWeight s q g) (u v : Hs s) :
    nonlinDerivCLM hs₀ hs₁ hq u v = nonlinDeriv q g u v := by rfl

/-- Operator-norm growth bound `‖nonlinDerivCLM u‖ ≤ C ‖u‖^{q-1}`. -/
theorem exists_norm_nonlinDerivCLM_le {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Hs s, ‖nonlinDerivCLM hs₀ hs₁ hq u‖ ≤ C * ‖u‖ ^ (q - 1) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_nonlinDeriv_le_mul_norm hs₀ hs₁ hq
  refine ⟨C, hC_pos, fun u ↦ ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC_pos.le (Real.rpow_nonneg (norm_nonneg u) _)) fun v ↦ ?_⟩
  rw [nonlinDerivCLM_apply, Real.norm_eq_abs]
  exact hC u v

private lemma abs_integral_mul_le_of_ae_le {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₁ : 1 < q) (hqs : q < critExp s) {g' rem F : R3 → ℝ}
    (hg' : MemLp g' (ENNReal.ofReal (nonlinExp s q)) volume)
    (hint_rem : Integrable (fun x : R3 ↦ g' x * rem x) volume)
    (hF : MemLp F ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) volume)
    (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (hle : ∀ᵐ x ∂volume, |rem x| ≤ c₀ * F x) :
    |∫ x : R3, g' x * rem x| ≤
      c₀ * (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
        (eLpNorm F ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) volume).toReal := by
  obtain ⟨hint_bd, hbd⟩ := integrable_and_abs_integral_mul_of_memLp hs₀ hs₁ hq₁ hqs hg'.abs hF
  have hint_mono : ∫ x : R3, ‖g' x * rem x‖ ≤ c₀ * ∫ x : R3, |g' x| * F x := by
    rw [← integral_const_mul]
    refine integral_mono_ae hint_rem.norm (hint_bd.const_mul c₀) ?_
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_eq (by ring)
  have hle_abs : ∫ x : R3, |g' x| * F x ≤ |∫ x : R3, |g' x| * F x| := le_abs_self _
  calc |∫ x : R3, g' x * rem x| = ‖∫ x : R3, g' x * rem x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : R3, ‖g' x * rem x‖ := norm_integral_le_integral_norm _
    _ ≤ c₀ * ∫ x : R3, |g' x| * F x := hint_mono
    _ ≤ c₀ * |∫ x : R3, |g' x| * F x| := mul_le_mul_of_nonneg_left hle_abs hc₀
    _ ≤ c₀ * ((eLpNorm (fun x ↦ |g' x|) (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
          (eLpNorm F ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) volume).toReal) :=
        mul_le_mul_of_nonneg_left hbd hc₀
    _ = _ := by rw [eLpNorm_abs_eq _ _ hg'.aestronglyMeasurable]; ring

private lemma abs_integral_mul_norm_of_rpow_bound {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₁ : 1 < q) (hqs : q < critExp s) {g' rem : R3 → ℝ}
    (hg' : MemLp g' (ENNReal.ofReal (nonlinExp s q)) volume)
    (hint_rem : Integrable (fun x : R3 ↦ g' x * rem x) volume)
    {S : ℝ} (hS_pos : 0 < S)
    (hS : ∀ u : Hs s, (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ S * ‖u‖)
    (d w : Hs s) (c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (hle : ∀ᵐ x ∂volume, |rem x| ≤ c₀ * (|d.toLp x| ^ (q - 1) * |w.toLp x|)) :
    |∫ x : R3, g' x * rem x| ≤
      c₀ * (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal * S ^ q *
        ‖d‖ ^ (q - 1) * ‖w‖ := by
  have hd_crit := memLp_critExp_hs hs₀ hs₁ d
  have hw_crit := memLp_critExp_hs hs₀ hs₁ w
  let f : R3 → ℝ := fun x ↦ |d.toLp x| ^ (q - 1)
  have hf_meas : AEStronglyMeasurable f volume :=
    ((Real.continuous_rpow_const (by linarith)).comp
      continuous_abs).comp_aestronglyMeasurable (Lp.aestronglyMeasurable d.toLp)
  obtain ⟨hprod_mem, hprod_norm⟩ := memLp_prod_rpow_critExp hs₀ hs₁ hq₁ hd_crit hw_crit.abs
    hf_meas (.of_forall fun _ ↦ by rw [abs_of_nonneg (by positivity)])
  have hbd := abs_integral_mul_le_of_ae_le hs₀ hs₁ hq₁ hqs hg' hint_rem hprod_mem c₀ hc₀ hle
  have htop : eLpNorm d.toLp (ENNReal.ofReal (critExp s)) volume ^ (q - 1) *
      eLpNorm (fun x : R3 ↦ |w.toLp x|) (ENNReal.ofReal (critExp s)) volume ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hd_crit.eLpNorm_lt_top.ne).ne
      hw_crit.abs.eLpNorm_lt_top.ne
  have hnorm_toReal : (eLpNorm (fun x : R3 ↦ f x * |w.toLp x|)
      ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) volume).toReal ≤
      (S ^ (q - 1) * ‖d‖ ^ (q - 1)) * (S * ‖w‖) := by
    have h1 := ENNReal.toReal_mono htop hprod_norm
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      eLpNorm_abs_eq _ _ (Lp.aestronglyMeasurable w.toLp)] at h1
    have hpow : (eLpNorm d.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ (q - 1) ≤
        S ^ (q - 1) * ‖d‖ ^ (q - 1) := by
      rw [← Real.mul_rpow hS_pos.le (norm_nonneg _)]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hS d) (by linarith)
    exact h1.trans (mul_le_mul hpow (hS w) ENNReal.toReal_nonneg (by positivity))
  refine hbd.trans ((mul_le_mul_of_nonneg_left hnorm_toReal (by positivity)).trans_eq ?_)
  rw [show c₀ * (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
      (S ^ (q - 1) * ‖d‖ ^ (q - 1) * (S * ‖w‖)) =
    c₀ * (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
      (S ^ (q - 1) * S) * ‖d‖ ^ (q - 1) * ‖w‖ by ring, rpow_sub_one_mul_self hS_pos]

private lemma abs_integral_mul_norm_of_triple_bound {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₂ : 2 ≤ q) (hqs : q < critExp s) {g' rem : R3 → ℝ}
    (hg' : MemLp g' (ENNReal.ofReal (nonlinExp s q)) volume)
    (hint_rem : Integrable (fun x : R3 ↦ g' x * rem x) volume)
    {S : ℝ} (hS_pos : 0 < S)
    (hS : ∀ u : Hs s, (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ S * ‖u‖)
    (a₁ a₂ d w : Hs s) (c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (hle : ∀ᵐ x ∂volume, |rem x| ≤
      c₀ * ((|a₁.toLp x| + |a₂.toLp x|) ^ (q - 2) * |d.toLp x| * |w.toLp x|)) :
    |∫ x : R3, g' x * rem x| ≤
      c₀ * (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal * S ^ q *
        (‖a₁‖ + ‖a₂‖) ^ (q - 2) * ‖d‖ * ‖w‖ := by
  have ha1 := memLp_critExp_hs hs₀ hs₁ a₁
  have ha2 := memLp_critExp_hs hs₀ hs₁ a₂
  have hd_crit := memLp_critExp_hs hs₀ hs₁ d
  have hw_crit := memLp_critExp_hs hs₀ hs₁ w
  let a : R3 → ℝ := fun x ↦ |a₁.toLp x| + |a₂.toLp x|
  have ha_mem : MemLp a (ENNReal.ofReal (critExp s)) volume := ha1.abs.add ha2.abs
  have ha_norm : eLpNorm a (ENNReal.ofReal (critExp s)) volume ≤
      eLpNorm a₁.toLp (ENNReal.ofReal (critExp s)) volume +
        eLpNorm a₂.toLp (ENNReal.ofReal (critExp s)) volume := by
    refine (eLpNorm_add_le (μ := (volume : Measure R3))
      (f := fun x : R3 ↦ |a₁.toLp x|) (g := fun x : R3 ↦ |a₂.toLp x|)
      (ENNReal.one_le_ofReal.mpr (by linarith [four_lt_critExp hs₀ hs₁]))).trans ?_
    rw [eLpNorm_abs_eq _ _ (Lp.aestronglyMeasurable a₁.toLp),
      eLpNorm_abs_eq _ _ (Lp.aestronglyMeasurable a₂.toLp)]
  let f : R3 → ℝ := fun x ↦ a x ^ (q - 2) * |d.toLp x|
  have hf_meas : AEStronglyMeasurable f volume :=
    ((Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
      ha_mem.aestronglyMeasurable).mul
      (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable d.toLp))
  have hf_le : ∀ᵐ x ∂volume, |f x| ≤ |a x| ^ (q - 2) * |d.toLp x| := .of_forall fun x ↦ by
    have ha_nn : 0 ≤ a x := add_nonneg (abs_nonneg _) (abs_nonneg _)
    simp only [f, abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg ha_nn _),
      abs_of_nonneg ha_nn, le_rfl]
  obtain ⟨hprod_mem, hprod_norm⟩ := memLp_triple_rpow_critExp hs₀ hs₁ hq₂ ha_mem hd_crit
    hw_crit.abs hf_meas hf_le
  have hbd := abs_integral_mul_le_of_ae_le hs₀ hs₁ (by linarith) hqs hg' hint_rem hprod_mem
    c₀ hc₀ (by filter_upwards [hle] with x hx; exact hx)
  have htop_prod : eLpNorm a (ENNReal.ofReal (critExp s)) volume ^ (q - 2) *
      eLpNorm d.toLp (ENNReal.ofReal (critExp s)) volume *
      eLpNorm (fun x : R3 ↦ |w.toLp x|) (ENNReal.ofReal (critExp s)) volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) ha_mem.eLpNorm_lt_top.ne).ne
      hd_crit.eLpNorm_lt_top.ne) hw_crit.abs.eLpNorm_lt_top.ne
  have ha_toReal : (eLpNorm a (ENNReal.ofReal (critExp s)) volume).toReal ≤ S * (‖a₁‖ + ‖a₂‖) := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ha1.eLpNorm_lt_top.ne, ha2.eLpNorm_lt_top.ne⟩) ha_norm
    rw [ENNReal.toReal_add ha1.eLpNorm_lt_top.ne ha2.eLpNorm_lt_top.ne] at h
    linarith [hS a₁, hS a₂]
  have hpow : (eLpNorm a (ENNReal.ofReal (critExp s)) volume).toReal ^ (q - 2) ≤
      S ^ (q - 2) * (‖a₁‖ + ‖a₂‖) ^ (q - 2) := by
    rw [← Real.mul_rpow hS_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg ha_toReal (by linarith)
  have hnorm_toReal : (eLpNorm (fun x : R3 ↦ f x * |w.toLp x|)
      ((ENNReal.ofReal q * (ENNReal.ofReal (critExp s))⁻¹)⁻¹) volume).toReal ≤
      S ^ (q - 2) * (‖a₁‖ + ‖a₂‖) ^ (q - 2) * (S * ‖d‖) * (S * ‖w‖) := by
    have h1 := ENNReal.toReal_mono htop_prod hprod_norm
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      eLpNorm_abs_eq _ _ (Lp.aestronglyMeasurable w.toLp)] at h1
    exact h1.trans (mul_le_mul (mul_le_mul hpow (hS d) ENNReal.toReal_nonneg (by positivity))
      (hS w) ENNReal.toReal_nonneg (by positivity))
  have hSq : S ^ (q - 2) * S * S = S ^ q := by
    calc S ^ (q - 2) * S * S = S ^ (q - 2) * S ^ (1 : ℝ) * S ^ (1 : ℝ) := by simp [Real.rpow_one]
      _ = S ^ q := by rw [← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]; ring_nf
  refine hbd.trans ((mul_le_mul_of_nonneg_left hnorm_toReal (by positivity)).trans_eq ?_)
  rw [show c₀ * (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
      (S ^ (q - 2) * (‖a₁‖ + ‖a₂‖) ^ (q - 2) * (S * ‖d‖) * (S * ‖w‖)) =
    c₀ * (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
      (S ^ (q - 2) * S * S) * (‖a₁‖ + ‖a₂‖) ^ (q - 2) * ‖d‖ * ‖w‖ by ring, hSq]

private lemma nonlinDeriv_sub_eq_integral {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) (u v w : Hs s) :
    nonlinDeriv q g u w - nonlinDeriv q g v w =
      ∫ x : R3, g x * ((pDeriv q (u.toLp x) - pDeriv q (v.toLp x)) * w.toLp x) := by
  rw [nonlinDeriv_def, nonlinDeriv_def,
    ← integral_sub (integrable_nonlinDeriv hs₀ hs₁ hq u w) (integrable_nonlinDeriv hs₀ hs₁ hq v w)]
  refine integral_congr_ae (.of_forall fun x ↦ by simp only [pDeriv_def]; ring)

private lemma integrable_pDeriv_sub_mul {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g' : R3 → ℝ} (hq₁ : 1 < q) (hqs : q < critExp s)
    (hg' : MemLp g' (ENNReal.ofReal (nonlinExp s q)) volume) (u v w : Hs s) :
    Integrable (fun x : R3 ↦ g' x * ((pDeriv q (u.toLp x) - pDeriv q (v.toLp x)) * w.toLp x))
      volume :=
  ((integrable_and_abs_integral_mul_pDeriv_mul_le hs₀ hs₁ hq₁ hqs hg' u w).1.sub
    (integrable_and_abs_integral_mul_pDeriv_mul_le hs₀ hs₁ hq₁ hqs hg' v w).1).congr
    (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)

/-- Operator-norm Hölder continuity of `G'` when `1 < q ≤ 2`. -/
theorem exists_norm_nonlinDerivCLM_sub_le_of_le_two {s q : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) (hq₂ : q ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Hs s,
      ‖nonlinDerivCLM hs₀ hs₁ hq u - nonlinDerivCLM hs₀ hs₁ hq v‖ ≤ C * ‖u - v‖ ^ (q - 1) := by
  obtain ⟨S, hS_pos, hS⟩ := exists_eLpNorm_critExp_le_mul_norm hs₀ hs₁
  set Mg := (eLpNorm g (ENNReal.ofReal (nonlinExp s q)) volume).toReal
  refine ⟨max (2 * Mg * S ^ q) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_⟩
  rw [sub_apply, nonlinDerivCLM_apply, nonlinDerivCLM_apply, Real.norm_eq_abs,
    nonlinDeriv_sub_eq_integral hs₀ hs₁ hq u v w]
  have hle : ∀ᵐ x ∂volume, |(pDeriv q (u.toLp x) - pDeriv q (v.toLp x)) * w.toLp x| ≤
      2 * (|(u - v).toLp x| ^ (q - 1) * |w.toLp x|) := by
    filter_upwards [Lp.coeFn_sub u.toLp v.toLp] with x hx
    rw [abs_mul, PaperLib.RealFracSobolev.toLp_sub, hx, Pi.sub_apply, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (abs_pDeriv_sub_pDeriv_le_of_le_two hq.1 hq₂ (u.toLp x) (v.toLp x)) (abs_nonneg _)
  exact (abs_integral_mul_norm_of_rpow_bound hs₀ hs₁ hq.1 hq.2.1 hq.2.2
    (integrable_pDeriv_sub_mul hs₀ hs₁ hq.1 hq.2.1 hq.2.2 u v w) hS_pos hS
    (u - v) w 2 (by norm_num) hle).trans (by gcongr; exact le_max_left _ _)

/-- Operator-norm Lipschitz bound for `G'` on bounded sets when `2 ≤ q`. -/
theorem exists_norm_nonlinDerivCLM_sub_le_of_two_le {s q : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) (hq₂ : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Hs s,
      ‖nonlinDerivCLM hs₀ hs₁ hq u - nonlinDerivCLM hs₀ hs₁ hq v‖ ≤
        C * (‖u‖ + ‖v‖) ^ (q - 2) * ‖u - v‖ := by
  obtain ⟨S, hS_pos, hS⟩ := exists_eLpNorm_critExp_le_mul_norm hs₀ hs₁
  set Mg := (eLpNorm g (ENNReal.ofReal (nonlinExp s q)) volume).toReal
  refine ⟨max ((q - 1) * Mg * S ^ q) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _))
      (norm_nonneg _)) fun w ↦ ?_⟩
  rw [sub_apply, nonlinDerivCLM_apply, nonlinDerivCLM_apply, Real.norm_eq_abs,
    nonlinDeriv_sub_eq_integral hs₀ hs₁ hq u v w]
  have hle : ∀ᵐ x ∂volume, |(pDeriv q (u.toLp x) - pDeriv q (v.toLp x)) * w.toLp x| ≤
      (q - 1) * ((|u.toLp x| + |v.toLp x|) ^ (q - 2) * |(u - v).toLp x| * |w.toLp x|) := by
    filter_upwards [Lp.coeFn_sub u.toLp v.toLp] with x hx
    rw [abs_mul, PaperLib.RealFracSobolev.toLp_sub, hx, Pi.sub_apply, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (abs_pDeriv_sub_pDeriv_le_of_two_le hq₂ (u.toLp x) (v.toLp x)) (abs_nonneg _)
  exact (abs_integral_mul_norm_of_triple_bound hs₀ hs₁ hq₂ hq.2.1 hq.2.2
    (integrable_pDeriv_sub_mul hs₀ hs₁ hq.1 hq.2.1 hq.2.2 u v w) hS_pos hS
    u v (u - v) w (q - 1) (by linarith) hle).trans (by gcongr; exact le_max_left _ _)

/-- Continuity of `u ↦ nonlinDerivCLM ... u` into `(H^s(ℝ³))^*`. -/
theorem continuous_nonlinDerivCLM {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) :
    Continuous (nonlinDerivCLM hs₀ hs₁ hq) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  rcases le_or_gt q 2 with hq₂ | hq₂
  · obtain ⟨C, _, hC⟩ := exists_norm_nonlinDerivCLM_sub_le_of_le_two hs₀ hs₁ hq hq₂
    have hc : Continuous fun u : Hs s ↦ C * ‖u - u₀‖ ^ (q - 1) :=
      continuous_const.mul ((Real.continuous_rpow_const (by linarith [hq.1])).comp
        (continuous_norm.comp (continuous_id.sub continuous_const)))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ hC u u₀)
      (by simpa [Real.zero_rpow (by linarith [hq.1] : q - 1 ≠ 0)] using
        (hc.continuousAt (x := u₀)).tendsto)
  · obtain ⟨C, _, hC⟩ := exists_norm_nonlinDerivCLM_sub_le_of_two_le hs₀ hs₁ hq hq₂.le
    have hc : Continuous fun u : Hs s ↦ C * (‖u‖ + ‖u₀‖) ^ (q - 2) * ‖u - u₀‖ :=
      (continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp
        (continuous_norm.add continuous_const))).mul
        (continuous_norm.comp (continuous_id.sub continuous_const))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ hC u u₀)
      (by simpa using (hc.continuousAt (x := u₀)).tendsto)

private lemma exists_div_rpow_sub_eq_pDeriv_sub {q : ℝ} (hq₁ : 1 < q) (a b : ℝ) :
    ∃ c : ℝ, |c - a| ≤ |b| ∧ |c| ≤ |a| + |b| ∧
      (1 / q) * |a + b| ^ q - (1 / q) * |a| ^ q - pDeriv q a * b =
        (pDeriv q c - pDeriv q a) * b := by
  let F : ℝ → ℝ := fun x ↦ (1 / q) * |x| ^ q
  have hFc : ∀ x y : ℝ, ContinuousOn F (Icc x y) := fun _ _ z _ ↦
    (hasDerivAt_abs_rpow_div hq₁ z).continuousAt.continuousWithinAt
  have hFd : ∀ x y : ℝ, ∀ z ∈ Ioo x y, HasDerivAt F (pDeriv q z) z := fun _ _ z _ ↦
    hasDerivAt_abs_rpow_div hq₁ z
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (pDeriv q) (by linarith : a + b < a)
      (hFc _ _) (hFd _ _)
    have hsub : F a - F (a + b) = pDeriv q c * (-b) := by
      rw [hslope, show a - (a + b) = -b by ring, div_mul_cancel₀ _ (by linarith)]
    refine ⟨c, abs_le.mpr ⟨by linarith [hc.1, abs_of_neg hb_neg], by linarith [hc.2, abs_nonneg b]⟩,
      abs_le.mpr ⟨by linarith [hc.1, neg_abs_le a, neg_abs_le b],
        by linarith [hc.2, le_abs_self a, abs_nonneg b]⟩, ?_⟩
    dsimp only [F] at hsub; linarith
  · exact ⟨a, by simp, by simp, by simp⟩
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (pDeriv q) (by linarith : a < a + b)
      (hFc _ _) (hFd _ _)
    have hsub : F (a + b) - F a = pDeriv q c * b := by
      rw [hslope, show a + b - a = b by ring, div_mul_cancel₀ _ hb_pos.ne']
    refine ⟨c, abs_le.mpr ⟨by linarith [hc.1, abs_nonneg b], by linarith [hc.2, le_abs_self b]⟩,
      abs_le.mpr ⟨by linarith [hc.1, neg_abs_le a, abs_nonneg b],
        by linarith [hc.2, le_abs_self a, le_abs_self b]⟩, ?_⟩
    dsimp only [F] at hsub; linarith

private lemma abs_div_rpow_taylor_le_of_le_two {q : ℝ} (hq₁ : 1 < q) (hq₂ : q ≤ 2) (a b : ℝ) :
    |(1 / q) * |a + b| ^ q - (1 / q) * |a| ^ q - pDeriv q a * b| ≤ 2 * |b| ^ q := by
  obtain ⟨c, hca, _, heq⟩ := exists_div_rpow_sub_eq_pDeriv_sub hq₁ a b
  rw [heq, abs_mul]
  have h1 := (abs_pDeriv_sub_pDeriv_le_of_le_two hq₁ hq₂ c a).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hca (by linarith)) (by norm_num))
  refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq ?_
  by_cases hb : b = 0
  · subst hb; simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · rw [mul_assoc, rpow_sub_one_mul_self (abs_pos.mpr hb)]

private lemma abs_div_rpow_taylor_le_of_two_le {q : ℝ} (hq₂ : 2 ≤ q) (a b : ℝ) :
    |(1 / q) * |a + b| ^ q - (1 / q) * |a| ^ q - pDeriv q a * b| ≤
      (q - 1) * 2 ^ (q - 2) * (|a| + |b|) ^ (q - 2) * |b| ^ 2 := by
  obtain ⟨c, hca, _, heq⟩ := exists_div_rpow_sub_eq_pDeriv_sub (by linarith) a b
  rw [heq, abs_mul]
  have hpow : (|c| + |a|) ^ (q - 2) ≤ 2 ^ (q - 2) * (|a| + |b|) ^ (q - 2) := by
    rw [← Real.mul_rpow (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (by linarith [abs_nonneg b]) (by linarith)
  have h1 : |pDeriv q c - pDeriv q a| ≤ (q - 1) * (2 ^ (q - 2) * (|a| + |b|) ^ (q - 2)) * |b| :=
    (abs_pDeriv_sub_pDeriv_le_of_two_le hq₂ c a).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hpow (by linarith)) hca (abs_nonneg _)
      (mul_nonneg (by linarith) (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _))))
  exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (by ring)

/-- Fréchet differentiability `HasFDerivAt G (nonlinDerivCLM u) u` of `nonlinFunctional`. -/
theorem hasFDerivAt_nonlinFunctional {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) (u : Hs s) :
    HasFDerivAt (nonlinFunctional q g) (nonlinDerivCLM hs₀ hs₁ hq u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  obtain ⟨S, hS_pos, hS⟩ := exists_eLpNorm_critExp_le_mul_norm hs₀ hs₁
  set Mg := (eLpNorm g (ENNReal.ofReal (nonlinExp s q)) volume).toReal
  have hrem_eq : ∀ h : Hs s,
      nonlinFunctional q g (u + h) - nonlinFunctional q g u - nonlinDerivCLM hs₀ hs₁ hq u h =
        ∫ x : R3, g x * ((1 / q) * |(u + h).toLp x| ^ q - (1 / q) * |u.toLp x| ^ q -
          pDeriv q (u.toLp x) * h.toLp x) := fun h ↦ by
    have i1 := (integrable_nonlinFunctional hs₀ hs₁ hq (u + h)).const_mul (1 / q)
    have i2 := (integrable_nonlinFunctional hs₀ hs₁ hq u).const_mul (1 / q)
    have i3 := integrable_nonlinDeriv hs₀ hs₁ hq u h
    have hsub12 : (∫ x : R3, (1 / q) * (g x * |(u + h).toLp x| ^ q)) -
        (∫ x : R3, (1 / q) * (g x * |u.toLp x| ^ q)) =
        ∫ x : R3, ((1 / q) * (g x * |(u + h).toLp x| ^ q) -
          (1 / q) * (g x * |u.toLp x| ^ q)) :=
      (integral_sub i1 i2).symm
    have i12 : Integrable (fun x : R3 ↦ (1 / q) * (g x * |(u + h).toLp x| ^ q) -
        (1 / q) * (g x * |u.toLp x| ^ q)) volume := i1.sub i2
    have hsub123 : (∫ x : R3, ((1 / q) * (g x * |(u + h).toLp x| ^ q) -
          (1 / q) * (g x * |u.toLp x| ^ q))) -
        (∫ x : R3, g x * (|u.toLp x| ^ (q - 2) * u.toLp x * h.toLp x)) =
        ∫ x : R3, (((1 / q) * (g x * |(u + h).toLp x| ^ q) -
            (1 / q) * (g x * |u.toLp x| ^ q)) -
          g x * (|u.toLp x| ^ (q - 2) * u.toLp x * h.toLp x)) :=
      (integral_sub i12 i3).symm
    rw [nonlinFunctional_def, nonlinFunctional_def, nonlinDerivCLM_apply, nonlinDeriv_def,
      ← integral_const_mul, ← integral_const_mul, hsub12, hsub123]
    refine integral_congr_ae (.of_forall fun x ↦ by simp only [pDeriv_def]; ring)
  have hint_rem : ∀ h : Hs s, Integrable (fun x : R3 ↦ g x * ((1 / q) * |(u + h).toLp x| ^ q -
      (1 / q) * |u.toLp x| ^ q - pDeriv q (u.toLp x) * h.toLp x)) volume := fun h ↦
    (((integrable_nonlinFunctional hs₀ hs₁ hq (u + h)).const_mul (1 / q)).sub
      ((integrable_nonlinFunctional hs₀ hs₁ hq u).const_mul (1 / q))).sub
      (integrable_nonlinDeriv hs₀ hs₁ hq u h) |>.congr
      (.of_forall fun x ↦ by simp only [Pi.sub_apply, pDeriv_def]; ring)
  intro c hc_pos
  rcases le_or_gt q 2 with hq₂ | hq₂
  · have hc_cont : Continuous fun h : Hs s ↦ (2 * Mg * S ^ q) * ‖h‖ ^ (q - 1) :=
      continuous_const.mul ((Real.continuous_rpow_const (by linarith [hq.1])).comp continuous_norm)
    have hlim : Tendsto (fun h : Hs s ↦ (2 * Mg * S ^ q) * ‖h‖ ^ (q - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith [hq.1] : q - 1 ≠ 0)] using
        (hc_cont.continuousAt (x := (0 : Hs s))).tendsto
    filter_upwards [hlim (Iio_mem_nhds hc_pos)] with h hh_lt
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh_lt.le (norm_nonneg _))
    rw [Real.norm_eq_abs, hrem_eq h]
    refine abs_integral_mul_norm_of_rpow_bound hs₀ hs₁ hq.1 hq.2.1 hq.2.2 (hint_rem h)
      hS_pos hS h h 2 (by norm_num) ?_
    filter_upwards [Lp.coeFn_add u.toLp h.toLp] with x hx
    rw [PaperLib.RealFracSobolev.toLp_add, hx, Pi.add_apply]
    refine (abs_div_rpow_taylor_le_of_le_two hq.1 hq₂ (u.toLp x) (h.toLp x)).trans_eq ?_
    by_cases hx0 : h.toLp x = 0
    · simp [hx0, Real.zero_rpow (by linarith [hq.1] : q ≠ 0)]
    · rw [rpow_sub_one_mul_self (abs_pos.mpr hx0)]
  · let c₀ : ℝ := (q - 1) * 2 ^ (q - 2)
    have hc_cont : Continuous fun h : Hs s ↦ c₀ * Mg * S ^ q * (‖u‖ + ‖h‖) ^ (q - 2) * ‖h‖ :=
      (continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp
        (continuous_const.add continuous_norm))).mul continuous_norm
    have hlim : Tendsto
        (fun h : Hs s ↦ c₀ * Mg * S ^ q * (‖u‖ + ‖h‖) ^ (q - 2) * ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa using (hc_cont.continuousAt (x := (0 : Hs s))).tendsto
    filter_upwards [hlim (Iio_mem_nhds hc_pos)] with h hh_lt
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh_lt.le (norm_nonneg _))
    rw [Real.norm_eq_abs, hrem_eq h]
    refine abs_integral_mul_norm_of_triple_bound hs₀ hs₁ hq₂.le hq.2.1 hq.2.2 (hint_rem h)
      hS_pos hS u h h h c₀ (mul_nonneg (by linarith) (by positivity)) ?_
    filter_upwards [Lp.coeFn_add u.toLp h.toLp] with x hx
    rw [PaperLib.RealFracSobolev.toLp_add, hx, Pi.add_apply]
    exact (abs_div_rpow_taylor_le_of_two_le hq₂.le (u.toLp x) (h.toLp x)).trans_eq
      (by dsimp only [c₀]; rw [sq]; ring)

/-- Continuous Fréchet differentiability `G ∈ C¹(H^s(ℝ³), ℝ)` of `nonlinFunctional`. -/
theorem contDiff_nonlinFunctional {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) :
    ContDiff ℝ 1 (nonlinFunctional (s := s) q g) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨nonlinDerivCLM hs₀ hs₁ hq, continuous_nonlinDerivCLM hs₀ hs₁ hq,
      hasFDerivAt_nonlinFunctional hs₀ hs₁ hq⟩

end NonlinearityEstimates

end Papers.arxiv_2402_12006
