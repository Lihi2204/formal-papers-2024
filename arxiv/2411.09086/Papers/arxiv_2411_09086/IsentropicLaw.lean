module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_09086.ConservationLaw

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isentropic Gas Dynamics: Pressure Laws and Lagrangian Conservation Law

Barotropic pressure-volume relations, acoustic impedance, Riemann coordinates, polytropic and
isothermal $\gamma$-law gases, and the strictly hyperbolic $2 \times 2$ Lagrangian $p$-system from
Section 9.1 of Manas Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front tracking
scheme* (`arXiv:2411.09086`), formalized on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

* `pairVec`, `norm_pairVec`, `IsentropicPressureLaw`, `IsentropicPressureLaw.ofIntegralZero`,
  `IsentropicPressureLaw.impedance`, `IsentropicPressureLaw.riemannCoord_sub_eq_integral`,
  `IsentropicPressureLaw.specVol_sub_eq_integral`.
* `gammaPressureLaw`, `isothermalPressureLaw`, `deriv_deriv_impedance_gammaPressureLaw_neg`,
  `deriv_deriv_impedance_isothermalPressureLaw`.
* `isentropicConservationLaw`, `charNonlinearity_isentropicConservationLaw`,
  `isGenuinelyNonlinear_isentropicConservationLaw`, `hasPureFieldTypes_isentropicConservationLaw`,
  `hasExtendedLax_isentropicConservationLaw`.

## Source correspondence

* Lagrangian $p$-system (`\eqref{psys}`), acoustic impedance $c(p) = \sqrt{-1 / v'(p)}$, and
  Riemann coordinate (`\eqref{zdef}`): `IsentropicPressureLaw`, `IsentropicPressureLaw.impedance`,
  `IsentropicPressureLaw.ofIntegralZero`, `isentropicConservationLaw`,
  `charNonlinearity_isentropicConservationLaw`, `isGenuinelyNonlinear_isentropicConservationLaw`,
  `hasPureFieldTypes_isentropicConservationLaw`, `hasExtendedLax_isentropicConservationLaw`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory intervalIntegral
open scoped Topology InnerProductSpace ContDiff

/-- Two-component Euclidean vector $(x, y)^\top \in \mathbb{R}^2$. -/
@[expose]
noncomputable def pairVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

@[simp] theorem pairVec_zero (x y : ℝ) : pairVec x y 0 = x := by rfl
@[simp] theorem pairVec_one (x y : ℝ) : pairVec x y 1 = y := by rfl

/-- Euclidean norm formula $\|(x, y)^\top\| = \sqrt{x^2 + y^2}$ for `pairVec`. -/
theorem norm_pairVec (x y : ℝ) : ‖pairVec x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Euclidean inner product formula $\langle (x_1, y_1)^\top, (x_2, y_2)^\top \rangle$ for
`pairVec`. -/
@[simp] theorem inner_pairVec (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪pairVec x₁ y₁, pairVec x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [pairVec]; ring

/-- Barotropic pressure law $v = v(p)$ on $(0, \infty)$ for Lagrangian isentropic gas dynamics:
$v \in C^3(0, \infty)$ satisfies $v(p) > 0$, $v'(p) < 0$, and $v''(p) > 0$, equipped with a
Riemann coordinate $z$ satisfying $z'(p) = 1 / \sqrt{-1 / v'(p)}$ on $(0, \infty)$. -/
structure IsentropicPressureLaw where
  /-- Specific volume $v(p)$ as a function of pressure $p > 0$. -/
  specVol : ℝ → ℝ
  /-- $C^3$ regularity of $v$ on $(0, \infty)$. -/
  contDiffOn_specVol : ContDiffOn ℝ 3 specVol (Ioi 0)
  /-- Positivity $v(p) > 0$ for $p > 0$. -/
  specVol_pos : ∀ p > 0, 0 < specVol p
  /-- Strict compressibility $v'(p) < 0$ for $p > 0$. -/
  deriv_specVol_neg : ∀ p > 0, deriv specVol p < 0
  /-- Strict convexity $v''(p) > 0$ for $p > 0$, equivalent to genuine nonlinearity $c'(p) > 0$. -/
  deriv_deriv_specVol_pos : ∀ p > 0, 0 < deriv (deriv specVol) p
  /-- Riemann coordinate $z(p)$ on $(0, \infty)$. -/
  riemannCoord : ℝ → ℝ
  /-- Differential relation $z'(p) = 1 / c(p)$ for $p > 0$. -/
  hasDerivAt_riemannCoord :
    ∀ p > 0, HasDerivAt riemannCoord (1 / Real.sqrt (-1 / deriv specVol p)) p

namespace IsentropicPressureLaw

/-- Constructor building `riemannCoord` directly from $z(p) := \int_0^p \frac{dq}{c(q)}$ when
$1 / c$ is integrable on $[0, p]$ for every $p > 0$. -/
noncomputable def ofIntegralZero (v : ℝ → ℝ) (hv : ContDiffOn ℝ 3 v (Ioi 0))
    (hpos : ∀ p > 0, 0 < v p) (hneg : ∀ p > 0, deriv v p < 0)
    (hconv : ∀ p > 0, 0 < deriv (deriv v) p)
    (hint : ∀ p > 0, IntervalIntegrable (fun q ↦ 1 / Real.sqrt (-1 / deriv v q)) volume 0 p) :
    IsentropicPressureLaw where
  specVol := v; contDiffOn_specVol := hv; specVol_pos := hpos
  deriv_specVol_neg := hneg; deriv_deriv_specVol_pos := hconv
  riemannCoord p := ∫ q in (0 : ℝ)..p, 1 / Real.sqrt (-1 / deriv v q)
  hasDerivAt_riemannCoord p hp := by
    have hcd1 : ContDiffOn ℝ 2 (deriv v) (Ioi 0) := hv.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hc : ContinuousOn (fun q ↦ 1 / Real.sqrt (-1 / deriv v q)) (Ioi 0) :=
      continuousOn_const.div
        ((continuousOn_const.div hcd1.continuousOn fun q hq ↦ (hneg q hq).ne).sqrt)
        fun q hq ↦ (Real.sqrt_pos.mpr (div_pos_of_neg_of_neg neg_one_lt_zero (hneg q hq))).ne'
    exact (integral_hasStrictDerivAt_right (hint p hp)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi p hp)
      (hc.continuousAt (isOpen_Ioi.mem_nhds hp))).hasDerivAt

@[simp] theorem specVol_ofIntegralZero (v : ℝ → ℝ) (hv : ContDiffOn ℝ 3 v (Ioi 0))
    (hpos : ∀ p > 0, 0 < v p) (hneg : ∀ p > 0, deriv v p < 0)
    (hconv : ∀ p > 0, 0 < deriv (deriv v) p)
    (hint : ∀ p > 0, IntervalIntegrable (fun q ↦ 1 / Real.sqrt (-1 / deriv v q)) volume 0 p) :
    (ofIntegralZero v hv hpos hneg hconv hint).specVol = v := by rfl

@[simp] theorem riemannCoord_ofIntegralZero (v : ℝ → ℝ) (hv : ContDiffOn ℝ 3 v (Ioi 0))
    (hpos : ∀ p > 0, 0 < v p) (hneg : ∀ p > 0, deriv v p < 0)
    (hconv : ∀ p > 0, 0 < deriv (deriv v) p)
    (hint : ∀ p > 0, IntervalIntegrable (fun q ↦ 1 / Real.sqrt (-1 / deriv v q)) volume 0 p)
    (p : ℝ) : (ofIntegralZero v hv hpos hneg hconv hint).riemannCoord p =
      ∫ q in (0 : ℝ)..p, 1 / Real.sqrt (-1 / deriv v q) := by rfl

variable (P : IsentropicPressureLaw)

/-- Acoustic impedance $c(p) := \sqrt{-1 / v'(p)}$ of `P`. -/
@[expose]
noncomputable def impedance (p : ℝ) : ℝ := Real.sqrt (-1 / deriv P.specVol p)

theorem impedance_def (p : ℝ) : P.impedance p = Real.sqrt (-1 / deriv P.specVol p) := by rfl

/-- Positivity $c(p) > 0$ of the acoustic impedance for $p > 0$. -/
theorem impedance_pos {p : ℝ} (hp : 0 < p) : 0 < P.impedance p :=
  Real.sqrt_pos.mpr (div_pos_of_neg_of_neg neg_one_lt_zero (P.deriv_specVol_neg p hp))

/-- Squared impedance identity $c(p)^2 = -1 / v'(p)$ for $p > 0$. -/
theorem sq_impedance {p : ℝ} (hp : 0 < p) : P.impedance p ^ 2 = -1 / deriv P.specVol p :=
  Real.sq_sqrt (div_pos_of_neg_of_neg neg_one_lt_zero (P.deriv_specVol_neg p hp)).le

/-- Specific-volume derivative formula $v'(p) = -1 / c(p)^2$ for $p > 0$. -/
theorem deriv_specVol_eq {p : ℝ} (hp : 0 < p) : deriv P.specVol p = -1 / P.impedance p ^ 2 := by
  rw [P.sq_impedance hp]; have hne : deriv P.specVol p ≠ 0 := (P.deriv_specVol_neg p hp).ne
  field_simp

/-- `HasDerivAt` form $v'(p) = -1 / c(p)^2$ for $p > 0$. -/
theorem hasDerivAt_specVol {p : ℝ} (hp : 0 < p) :
    HasDerivAt P.specVol (-1 / P.impedance p ^ 2) p := by
  have hd := ((P.contDiffOn_specVol p hp).contDiffAt
    (isOpen_Ioi.mem_nhds hp)).differentiableAt (by norm_num)
  rw [← P.deriv_specVol_eq hp]; exact hd.hasDerivAt

/-- $C^2$ regularity of the acoustic impedance $c$ on $(0, \infty)$. -/
theorem contDiffOn_impedance : ContDiffOn ℝ 2 P.impedance (Ioi 0) :=
  (contDiffOn_const.div (P.contDiffOn_specVol.deriv_of_isOpen isOpen_Ioi (by norm_num))
    fun p hp ↦ (P.deriv_specVol_neg p hp).ne).sqrt
    fun p hp ↦ (div_pos_of_neg_of_neg neg_one_lt_zero (P.deriv_specVol_neg p hp)).ne'

/-- Derivative formula $c'(p) = \frac{1}{2} v''(p) c(p)^3$ for $p > 0$. -/
theorem hasDerivAt_impedance {p : ℝ} (hp : 0 < p) :
    HasDerivAt P.impedance (deriv (deriv P.specVol) p * P.impedance p ^ 3 / 2) p := by
  have hdv1 : ContDiffOn ℝ 2 (deriv P.specVol) (Ioi 0) :=
    P.contDiffOn_specVol.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdv : HasDerivAt (deriv P.specVol) (deriv (deriv P.specVol) p) p :=
    ((hdv1 p hp).contDiffAt (isOpen_Ioi.mem_nhds hp)).differentiableAt (by norm_num) |>.hasDerivAt
  have hq : HasDerivAt (fun q ↦ -1 / deriv P.specVol q)
      (deriv (deriv P.specVol) p / deriv P.specVol p ^ 2) p := by
    convert (hasDerivAt_const p (-1 : ℝ)).div hdv (P.deriv_specVol_neg p hp).ne using 1; ring
  change HasDerivAt (fun q ↦ Real.sqrt (-1 / deriv P.specVol q)) _ p
  convert hq.sqrt (div_pos_of_neg_of_neg neg_one_lt_zero (P.deriv_specVol_neg p hp)).ne' using 1
  have hc : P.impedance p ≠ 0 := (P.impedance_pos hp).ne'
  rw [← P.impedance_def, P.deriv_specVol_eq hp]; field_simp

/-- Genuine nonlinearity $c'(p) > 0$ of the acoustic impedance for $p > 0$. -/
theorem deriv_impedance_pos {p : ℝ} (hp : 0 < p) : 0 < deriv P.impedance p := by
  rw [(P.hasDerivAt_impedance hp).deriv]
  exact div_pos (mul_pos (P.deriv_deriv_specVol_pos p hp) (pow_pos (P.impedance_pos hp) 3))
    zero_lt_two

/-- Strict monotonicity of the acoustic impedance $c$ on $(0, \infty)$. -/
theorem strictMonoOn_impedance : StrictMonoOn P.impedance (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) P.contDiffOn_impedance.continuousOn
    fun _ hp ↦ P.deriv_impedance_pos (by rwa [interior_Ioi] at hp)

/-- Strict antitonicity of the specific volume $v$ on $(0, \infty)$. -/
theorem strictAntiOn_specVol : StrictAntiOn P.specVol (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) P.contDiffOn_specVol.continuousOn
    fun _ hp ↦ P.deriv_specVol_neg _ (by rwa [interior_Ioi] at hp)

/-- Differential relation $z'(p) = 1 / c(p)$ in terms of `P.impedance` for $p > 0$. -/
theorem hasDerivAt_riemannCoord_impedance {p : ℝ} (hp : 0 < p) :
    HasDerivAt P.riemannCoord (1 / P.impedance p) p := P.hasDerivAt_riemannCoord p hp

/-- Continuity of the Riemann coordinate $z$ on $(0, \infty)$. -/
theorem continuousOn_riemannCoord : ContinuousOn P.riemannCoord (Ioi 0) :=
  fun p hp ↦ (P.hasDerivAt_riemannCoord p hp).continuousAt.continuousWithinAt

/-- Strict monotonicity of the Riemann coordinate $z$ on $(0, \infty)$. -/
theorem strictMonoOn_riemannCoord : StrictMonoOn P.riemannCoord (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) P.continuousOn_riemannCoord fun _ hp ↦ by
    rw [interior_Ioi] at hp; rw [(P.hasDerivAt_riemannCoord_impedance hp).deriv]
    exact one_div_pos.mpr (P.impedance_pos hp)

/-- Continuity of $q \mapsto 1 / c(q)$ on any subset $s \subseteq (0, \infty)$. -/
theorem continuousOn_one_div_impedance {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ContinuousOn (fun q ↦ 1 / P.impedance q) s :=
  continuousOn_const.div (P.contDiffOn_impedance.continuousOn.mono hs)
    fun _ hq ↦ (P.impedance_pos (hs hq)).ne'

/-- Continuity of $q \mapsto 1 / c(q)^2$ on any subset $s \subseteq (0, \infty)$. -/
theorem continuousOn_one_div_sq_impedance {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ContinuousOn (fun q ↦ 1 / P.impedance q ^ 2) s :=
  continuousOn_const.div ((P.contDiffOn_impedance.continuousOn.pow 2).mono hs)
    fun _ hq ↦ pow_ne_zero 2 (P.impedance_pos (hs hq)).ne'

/-- Integral representation $z(p_2) - z(p_1) = \int_{p_1}^{p_2} \frac{dq}{c(q)}$ on
$(0, \infty)$. -/
theorem riemannCoord_sub_eq_integral {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    P.riemannCoord p₂ - P.riemannCoord p₁ = ∫ q in p₁..p₂, 1 / P.impedance q :=
  have hsub : uIcc p₁ p₂ ⊆ Ioi 0 := ordConnected_Ioi.uIcc_subset hp₁ hp₂
  (integral_eq_sub_of_hasDerivAt (fun _ hq ↦ P.hasDerivAt_riemannCoord_impedance (hsub hq))
    (P.continuousOn_one_div_impedance hsub).intervalIntegrable).symm

/-- Integral representation $v(p_1) - v(p_2) = \int_{p_1}^{p_2} \frac{dq}{c(q)^2}$ on
$(0, \infty)$. -/
theorem specVol_sub_eq_integral {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    P.specVol p₁ - P.specVol p₂ = ∫ q in p₁..p₂, 1 / P.impedance q ^ 2 := by
  have hsub : uIcc p₁ p₂ ⊆ Ioi 0 := ordConnected_Ioi.uIcc_subset hp₁ hp₂
  have hc : ContinuousOn (fun q ↦ -1 / P.impedance q ^ 2) (uIcc p₁ p₂) :=
    continuousOn_const.div ((P.contDiffOn_impedance.continuousOn.pow 2).mono hsub)
      fun _ hq ↦ pow_ne_zero 2 (P.impedance_pos (hsub hq)).ne'
  have hi := integral_eq_sub_of_hasDerivAt
    (fun _ hq ↦ P.hasDerivAt_specVol (hsub hq)) hc.intervalIntegrable
  have hn : (∫ q in p₁..p₂, -1 / P.impedance q ^ 2) = -(∫ q in p₁..p₂, 1 / P.impedance q ^ 2) := by
    simp only [neg_div, intervalIntegral.integral_neg]
  linarith

private lemma chord_integral_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let m := (P.impedance b - P.impedance a) / (b - a)
    ∫ q in a..b, 1 / (P.impedance a + m * (q - a)) ^ 2 =
      (b - a) / (P.impedance a * P.impedance b) := by
  intro m; have hb := ha.trans hab; have hba := sub_pos.mpr hab
  have hca := P.impedance_pos ha; have hcb := P.impedance_pos hb
  have hm : 0 < m := div_pos (sub_pos.mpr (P.strictMonoOn_impedance ha hb hab)) hba
  have hLp : ∀ q ∈ Icc a b, 0 < P.impedance a + m * (q - a) := fun _ hq ↦ by nlinarith [hq.1]
  have hcontL : ContinuousOn (fun q ↦ 1 / (P.impedance a + m * (q - a)) ^ 2) (Icc a b) :=
    continuousOn_const.div ((continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).pow 2)
      fun q hq ↦ pow_ne_zero 2 (hLp q hq).ne'
  have hd : ∀ q ∈ uIcc a b, HasDerivAt (fun x ↦ -1 / (m * (P.impedance a + m * (x - a))))
      (1 / (P.impedance a + m * (q - a)) ^ 2) q := by
    intro q hq; rw [uIcc_of_le hab.le] at hq
    have hLq : P.impedance a + m * (q - a) ≠ 0 := (hLp q hq).ne'
    have hL' : HasDerivAt (fun x ↦ P.impedance a + m * (x - a)) m q :=
      (((hasDerivAt_id q).sub_const a).const_mul m |>.const_add (P.impedance a)).congr_deriv
        (by ring)
    have hdL : HasDerivAt (fun x ↦ m * (P.impedance a + m * (x - a))) (m ^ 2) q :=
      (hL'.const_mul m).congr_deriv (by ring)
    refine ((hasDerivAt_const q (-1 : ℝ)).div hdL (mul_ne_zero hm.ne' hLq)).congr_deriv ?_
    have : m ≠ 0 := hm.ne'; field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hcontL.integrableOn_Icc)]
  have hLb : P.impedance a + m * (b - a) = P.impedance b := by dsimp [m]; field_simp; ring
  have hLa : P.impedance a + m * (a - a) = P.impedance a := by ring
  rw [hLb, hLa]; dsimp [m]
  have h1 := (sub_pos.mpr (P.strictMonoOn_impedance ha hb hab)).ne'
  have h2 := hba.ne'; have h3 := hca.ne'; have h4 := hcb.ne'; field_simp; ring

/-- Secant-chord upper bounds $v(a) - v(b) \le \frac{b - a}{c(a) c(b)}$ (under $c'' \le 0$) and
$v(a) - v(b) < \frac{b - a}{c(a) c(b)}$ (under $c'' < 0$) for $0 < a < b$. -/
theorem specVol_sub_chord_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ((∀ p > 0, deriv (deriv P.impedance) p ≤ 0) →
      P.specVol a - P.specVol b ≤ (b - a) / (P.impedance a * P.impedance b)) ∧
    ((∀ p > 0, deriv (deriv P.impedance) p < 0) →
      P.specVol a - P.specVol b < (b - a) / (P.impedance a * P.impedance b)) := by
  have hb := ha.trans hab; have hba := sub_pos.mpr hab
  have hcd1 : ContDiffOn ℝ 1 (deriv P.impedance) (Ioi 0) :=
    P.contDiffOn_impedance.deriv_of_isOpen isOpen_Ioi (by norm_num)
  let m := (P.impedance b - P.impedance a) / (b - a)
  have hm : 0 < m := div_pos (sub_pos.mpr (P.strictMonoOn_impedance ha hb hab)) hba
  have hLp : ∀ q ∈ Icc a b, 0 < P.impedance a + m * (q - a) := fun _ hq ↦ by
    have := P.impedance_pos ha; nlinarith [hq.1]
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hq ↦ ha.trans_le hq.1
  have hc1 := P.continuousOn_one_div_sq_impedance hsub
  have hcL : ContinuousOn (fun q ↦ 1 / (P.impedance a + m * (q - a)) ^ 2) (Icc a b) :=
    continuousOn_const.div ((continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).pow 2)
      fun q hq ↦ pow_ne_zero 2 (hLp q hq).ne'
  have hchord (hc : ConcaveOn ℝ (Ioi 0) P.impedance) :
      ∀ q ∈ Icc a b, P.impedance a + m * (q - a) ≤ P.impedance q := fun q hq ↦ by
    let t := (q - a) / (b - a)
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hba).mpr (by linarith [hq.2]))
    have ht2 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq.1) hba.le
    have h1 := hc.2 ha hb ht1 ht2 (show (1 - t) + t = 1 by ring)
    have hqeq : (1 - t) * a + t * b = q := by dsimp [t]; field_simp; ring
    have hLeq : (1 - t) * P.impedance a + t * P.impedance b = P.impedance a + m * (q - a) := by
      dsimp [t, m]; field_simp; ring
    simp only [smul_eq_mul, hqeq, hLeq] at h1; exact h1
  have hi1 : IntervalIntegrable (fun q ↦ 1 / P.impedance q ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hc1.integrableOn_Icc
  have hiL : IntervalIntegrable (fun q ↦ 1 / (P.impedance a + m * (q - a)) ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hcL.integrableOn_Icc
  constructor
  · intro hconc
    have hanti : AntitoneOn (deriv P.impedance) (Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcd1.continuousOn
        ((hcd1.differentiableOn one_ne_zero).mono interior_subset)
        fun p hp ↦ hconc p (by rwa [interior_Ioi] at hp)
    have hL_le := hchord ((hanti.mono interior_subset).concaveOn_of_deriv (convex_Ioi 0)
      P.contDiffOn_impedance.continuousOn
      ((P.contDiffOn_impedance.differentiableOn (by norm_num)).mono interior_subset))
    rw [P.specVol_sub_eq_integral ha hb, ← P.chord_integral_eq ha hab]
    exact integral_mono_on hab.le hi1 hiL fun q hq ↦
      one_div_le_one_div_of_le (sq_pos_of_pos (hLp q hq))
        (pow_le_pow_left₀ (hLp q hq).le (hL_le q hq) 2)
  · intro hconc
    have hsc : StrictConcaveOn ℝ (Ioi 0) P.impedance :=
      ((strictAntiOn_of_deriv_neg (convex_Ioi 0) hcd1.continuousOn
        fun p hp ↦ hconc p (by rwa [interior_Ioi] at hp)).mono
        interior_subset).strictConcaveOn_of_deriv
        (convex_Ioi 0) P.contDiffOn_impedance.continuousOn
    have hL_le := hchord hsc.concaveOn
    have hmid : P.impedance a + m * ((a + b) / 2 - a) < P.impedance ((a + b) / 2) := by
      have hc := hsc.2 ha hb hab.ne (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹)
        (by norm_num)
      have h1 : (2⁻¹ : ℝ) * a + (2⁻¹ : ℝ) * b = (a + b) / 2 := by ring
      have h2 : (2⁻¹ : ℝ) * P.impedance a + (2⁻¹ : ℝ) * P.impedance b =
          P.impedance a + m * ((a + b) / 2 - a) := by dsimp [m]; field_simp; ring
      simpa only [smul_eq_mul, h1, h2] using hc
    have hpos : 0 < ∫ q in a..b, (1 / (P.impedance a + m * (q - a)) ^ 2 - 1 / P.impedance q ^ 2) :=
      intervalIntegral.integral_pos hab (hcL.sub hc1) (fun q hq ↦
        sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos (hLp q ⟨hq.1.le, hq.2⟩))
          (pow_le_pow_left₀ (hLp q ⟨hq.1.le, hq.2⟩).le (hL_le q ⟨hq.1.le, hq.2⟩) 2)))
        ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, sub_pos.mpr (one_div_lt_one_div_of_lt
          (sq_pos_of_pos (hLp _ ⟨by linarith, by linarith⟩))
          (pow_lt_pow_left₀ hmid (hLp _ ⟨by linarith, by linarith⟩).le two_ne_zero))⟩
    rw [integral_sub hiL hi1, P.chord_integral_eq ha hab, ← P.specVol_sub_eq_integral ha hb] at hpos
    linarith

end IsentropicPressureLaw

private lemma rpow_impedance_aux {γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p) :
    Real.sqrt (-1 / deriv (fun q : ℝ ↦ q ^ (-1 / γ)) p) =
      Real.sqrt γ * p ^ ((γ + 1) / (2 * γ)) := by
  rw [(Real.hasDerivAt_rpow_const (Or.inl hp.ne')).deriv]
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have h1 : p ^ (-1 / γ - 1) = (p ^ ((γ + 1) / γ))⁻¹ := by
    rw [← Real.rpow_neg hp.le]; congr 1; field_simp; ring
  have h2 : p ^ ((γ + 1) / γ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have h3 : -1 / (-1 / γ * p ^ (-1 / γ - 1)) = γ * p ^ ((γ + 1) / γ) := by rw [h1]; field_simp
  rw [h3, Real.sqrt_mul hγ.le]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; congr 1; ring

/-- Polytropic $\gamma$-law pressure relation $v(p) = p^{-1/\gamma}$ for $\gamma > 0$, with
Riemann coordinate $z(p) = \frac{2\sqrt{\gamma}}{\gamma - 1} p^{(\gamma - 1)/(2\gamma)}$ for
$\gamma \ne 1$ and $z(p) = \log p$ for $\gamma = 1$. -/
noncomputable def gammaPressureLaw (γ : ℝ) (hγ : 0 < γ) : IsentropicPressureLaw where
  specVol p := p ^ (-1 / γ)
  contDiffOn_specVol := contDiffOn_id.rpow_const_of_ne fun _ hp ↦ ne_of_gt hp
  specVol_pos _ hp := Real.rpow_pos_of_pos hp _
  deriv_specVol_neg p hp := by
    rw [(Real.hasDerivAt_rpow_const (Or.inl hp.ne')).deriv]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos neg_one_lt_zero hγ)
      (Real.rpow_pos_of_pos hp _)
  deriv_deriv_specVol_pos p hp := by
    have hcongr : deriv (fun q : ℝ ↦ q ^ (-1 / γ)) =ᶠ[𝓝 p] fun q ↦ (-1 / γ) * q ^ (-1 / γ - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hp] with q hq
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hq))).deriv
    rw [hcongr.deriv_eq,
      ((Real.hasDerivAt_rpow_const (Or.inl hp.ne')).const_mul (-1 / γ)).deriv, ← mul_assoc]
    exact mul_pos (mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos neg_one_lt_zero hγ)
      (by linarith [div_neg_of_neg_of_pos neg_one_lt_zero hγ])) (Real.rpow_pos_of_pos hp _)
  riemannCoord p :=
    if γ = 1 then Real.log p else (2 * Real.sqrt γ / (γ - 1)) * p ^ ((γ - 1) / (2 * γ))
  hasDerivAt_riemannCoord p hp := by
    rw [rpow_impedance_aux hγ hp]
    split_ifs with hγ1
    · subst hγ1; convert Real.hasDerivAt_log hp.ne' using 1; norm_num
    · have hsub_ne : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
      have hγ_ne : γ ≠ 0 := hγ.ne'
      have hsq_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
      have hsq : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
      convert (Real.hasDerivAt_rpow_const (p := (γ - 1) / (2 * γ)) (Or.inl hp.ne')).const_mul
        (2 * Real.sqrt γ / (γ - 1)) using 1
      have hexp : (γ - 1) / (2 * γ) - 1 = -((γ + 1) / (2 * γ)) := by field_simp; ring
      rw [hexp, Real.rpow_neg hp.le]
      have hp_ne : p ^ ((γ + 1) / (2 * γ)) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
      field_simp; nlinarith [hsq]

/-- Isothermal pressure law ($\gamma = 1$): $v(p) = p^{-1}$, $c(p) = p$, and $z(p) = \log p$. -/
noncomputable def isothermalPressureLaw : IsentropicPressureLaw := gammaPressureLaw 1 zero_lt_one

@[simp] theorem specVol_gammaPressureLaw (γ : ℝ) (hγ : 0 < γ) (p : ℝ) :
    (gammaPressureLaw γ hγ).specVol p = p ^ (-1 / γ) := by rfl

/-- Acoustic impedance $c(p) = \sqrt{\gamma}\,p^{(\gamma + 1)/(2\gamma)}$ of `gammaPressureLaw`. -/
theorem impedance_gammaPressureLaw (γ : ℝ) (hγ : 0 < γ) {p : ℝ} (hp : 0 < p) :
    (gammaPressureLaw γ hγ).impedance p = Real.sqrt γ * p ^ ((γ + 1) / (2 * γ)) :=
  rpow_impedance_aux hγ hp

/-- Riemann coordinate formula for `gammaPressureLaw` when $\gamma \ne 1$. -/
theorem riemannCoord_gammaPressureLaw_of_ne_one {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) (p : ℝ) :
    (gammaPressureLaw γ hγ).riemannCoord p =
      (2 * Real.sqrt γ / (γ - 1)) * p ^ ((γ - 1) / (2 * γ)) := by
  simp [gammaPressureLaw, hγ1]

/-- Strict concavity $c''(p) < 0$ of the acoustic impedance for every polytropic law with
$\gamma > 1$. -/
theorem deriv_deriv_impedance_gammaPressureLaw_neg {γ : ℝ} (hγ1 : 1 < γ) {p : ℝ} (hp : 0 < p) :
    deriv (deriv (gammaPressureLaw γ (zero_lt_one.trans hγ1)).impedance) p < 0 := by
  have hγ : 0 < γ := zero_lt_one.trans hγ1
  have h2 : deriv (gammaPressureLaw γ hγ).impedance =ᶠ[𝓝 p]
      fun q ↦ Real.sqrt γ * (((γ + 1) / (2 * γ)) * q ^ ((1 - γ) / (2 * γ))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hp] with q hq
    have hdq : (gammaPressureLaw γ hγ).impedance =ᶠ[𝓝 q]
        fun r ↦ Real.sqrt γ * r ^ ((γ + 1) / (2 * γ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hq] with r hr
      exact impedance_gammaPressureLaw γ hγ hr
    rw [hdq.deriv_eq,
      ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hq))).const_mul (Real.sqrt γ)).deriv]
    have hexp : (γ + 1) / (2 * γ) - 1 = (1 - γ) / (2 * γ) := by
      have : γ ≠ 0 := hγ.ne'; field_simp; ring
    rw [hexp]
  rw [h2.deriv_eq,
    (((Real.hasDerivAt_rpow_const (Or.inl hp.ne')).const_mul
      ((γ + 1) / (2 * γ))).const_mul (Real.sqrt γ)).deriv]
  have h1 := mul_pos (Real.sqrt_pos.mpr hγ)
    (div_pos (by linarith : 0 < γ + 1) (by linarith : 0 < 2 * γ))
  have h3 := mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (by linarith : 1 - γ < 0) (by linarith : 0 < 2 * γ))
    (Real.rpow_pos_of_pos hp ((1 - γ) / (2 * γ) - 1))
  nlinarith

@[simp] theorem specVol_isothermalPressureLaw {p : ℝ} :
    isothermalPressureLaw.specVol p = p⁻¹ := by simp [isothermalPressureLaw, Real.rpow_neg_one]

@[simp] theorem riemannCoord_isothermalPressureLaw (p : ℝ) :
    isothermalPressureLaw.riemannCoord p = Real.log p := by
  simp [isothermalPressureLaw, gammaPressureLaw]

/-- Linear acoustic impedance $c(p) = p$ of the isothermal pressure law on $(0, \infty)$. -/
theorem impedance_isothermalPressureLaw {p : ℝ} (hp : 0 < p) :
    isothermalPressureLaw.impedance p = p := by
  rw [isothermalPressureLaw, impedance_gammaPressureLaw 1 zero_lt_one hp]; norm_num

/-- Vanishing second derivative $c''(p) = 0$ of the isothermal acoustic impedance on
$(0, \infty)$. -/
theorem deriv_deriv_impedance_isothermalPressureLaw {p : ℝ} (hp : 0 < p) :
    deriv (deriv isothermalPressureLaw.impedance) p = 0 := by
  have hd1 : deriv isothermalPressureLaw.impedance =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hp] with q hq
    have hdq : isothermalPressureLaw.impedance =ᶠ[𝓝 q] id := by
      filter_upwards [isOpen_Ioi.mem_nhds hq] with r hr
      exact impedance_isothermalPressureLaw hr
    rw [hdq.deriv_eq, deriv_id]
  rw [hd1.deriv_eq, deriv_const]

/-! ### Strictly Hyperbolic Conservation Law Instance -/

private noncomputable def isentropicProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private noncomputable def isentropicFluxCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (isentropicProj 0).smulRight (pairVec 0 1) + (isentropicProj 1).smulRight (pairVec 1 0)

private lemma isentropicFluxCLM_apply (w : EuclideanSpace ℝ (Fin 2)) :
    isentropicFluxCLM w = pairVec (w 1) (w 0) := by
  ext i; fin_cases i <;> simp [isentropicFluxCLM, isentropicProj, pairVec]

private noncomputable def isentropicConservedMap (P : IsentropicPressureLaw)
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-P.specVol (w 0)) • pairVec 1 0 + (w 1) • pairVec 0 1

private lemma isentropicConservedMap_eq (P : IsentropicPressureLaw)
    (w : EuclideanSpace ℝ (Fin 2)) :
    isentropicConservedMap P w = pairVec (-P.specVol (w 0)) (w 1) := by
  ext i; fin_cases i <;> simp [isentropicConservedMap, pairVec]

private lemma hasFDerivAt_isentropicConservedMap (P : IsentropicPressureLaw)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : 0 < w 0) :
    HasFDerivAt (isentropicConservedMap P)
      ((-deriv P.specVol (w 0)) • (isentropicProj 0).smulRight (pairVec 1 0) +
        (isentropicProj 1).smulRight (pairVec 0 1)) w := by
  have hv : HasDerivAt (fun x ↦ -P.specVol x) (-deriv P.specVol (w 0)) (w 0) := by
    rw [P.deriv_specVol_eq hw]; exact (P.hasDerivAt_specVol hw).neg
  have h1 : HasFDerivAt ((fun x ↦ -P.specVol x) ∘ ⇑(isentropicProj 0))
      ((-deriv P.specVol (w 0)) • isentropicProj 0) w :=
    hv.comp_hasFDerivAt w (isentropicProj 0).hasFDerivAt
  have hsmul : ((-deriv P.specVol (w 0)) • isentropicProj 0).smulRight (pairVec 1 0) =
      (-deriv P.specVol (w 0)) • (isentropicProj 0).smulRight (pairVec 1 0) := by
    ext v i; simp [smul_smul]
  have h1' : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (-P.specVol (u 0)) • pairVec 1 0)
      ((-deriv P.specVol (w 0)) • (isentropicProj 0).smulRight (pairVec 1 0)) w :=
    hsmul ▸ h1.smul_const (pairVec 1 0)
  exact h1'.add ((isentropicProj 1).hasFDerivAt.smul_const (pairVec 0 1))

/-- Strictly hyperbolic $2 \times 2$ Lagrangian $p$-system `(-v(p))_t + u_x = 0`, `u_t + p_x = 0`
on $\{w = (p, u) \in \mathbb{R}^2 \mid p > 0\}$ associated to `P`. -/
noncomputable def isentropicConservationLaw (P : IsentropicPressureLaw) : ConservationLaw 2 where
  domain := {w | 0 < w 0}
  isOpen_domain := isOpen_lt continuous_const (isentropicProj 0).continuous
  conserved := fun w ↦ pairVec (-P.specVol (w 0)) (w 1)
  flux := fun w ↦ pairVec (w 1) (w 0)
  contDiffOn_conserved := by
    have hq : (fun w ↦ pairVec (-P.specVol (w 0)) (w 1)) = isentropicConservedMap P :=
      funext fun w ↦ (isentropicConservedMap_eq P w).symm
    rw [hq]
    have h0 : ContDiffOn ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ -P.specVol (w 0)) {w | 0 < w 0} :=
      ((P.contDiffOn_specVol.of_le (by norm_num)).comp (isentropicProj 0).contDiff.contDiffOn
        fun _ hw ↦ hw).neg
    exact (h0.smul contDiffOn_const).add
      ((isentropicProj 1).contDiff.contDiffOn.smul contDiffOn_const)
  contDiffOn_flux := by
    have hf : (fun w ↦ pairVec (w 1) (w 0)) = ⇑isentropicFluxCLM :=
      funext fun w ↦ (isentropicFluxCLM_apply w).symm
    rw [hf]; exact isentropicFluxCLM.contDiff.contDiffOn
  det_fderiv_conserved_ne_zero := fun w hw ↦ by
    have hq : (fun u ↦ pairVec (-P.specVol (u 0)) (u 1)) = isentropicConservedMap P :=
      funext fun u ↦ (isentropicConservedMap_eq P u).symm
    rw [hq, (hasFDerivAt_isentropicConservedMap P hw).fderiv]
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    change LinearMap.det _ ≠ 0; rw [← LinearMap.det_toMatrix e]
    have hmat : LinearMap.toMatrix e e
        (((-deriv P.specVol (w 0)) • (isentropicProj 0).smulRight (pairVec 1 0) +
          (isentropicProj 1).smulRight (pairVec 0 1)).toLinearMap) =
        Matrix.of ![![-deriv P.specVol (w 0), 0], ![0, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [e, LinearMap.toMatrix_apply, isentropicProj, pairVec, EuclideanSpace.basisFun_apply]
    rw [hmat, Matrix.det_fin_two_of]; linarith [P.deriv_specVol_neg (w 0) hw]
  eigenval := fun k w ↦ if k = 0 then -P.impedance (w 0) else P.impedance (w 0)
  eigenvec := fun k w ↦
    if k = 0 then pairVec (-1) (1 / P.impedance (w 0)) else pairVec 1 (1 / P.impedance (w 0))
  contDiffOn_eigenval := fun k ↦ by
    have hc1 : ContDiffOn ℝ 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ P.impedance (w 0))
        {w | 0 < w 0} :=
      (P.contDiffOn_impedance.of_le (by norm_num)).comp (isentropicProj 0).contDiff.contDiffOn
        fun _ hw ↦ hw
    fin_cases k
    · simpa using hc1.neg
    · simpa using hc1
  contDiffOn_eigenvec := fun k ↦ by
    have hc1 : ContDiffOn ℝ 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 / P.impedance (w 0))
        {w | 0 < w 0} :=
      contDiffOn_const.div
        ((P.contDiffOn_impedance.of_le (by norm_num)).comp (isentropicProj 0).contDiff.contDiffOn
          fun _ hw ↦ hw) fun _ hw ↦ (P.impedance_pos hw).ne'
    have hvec (s : ℝ) : ContDiffOn ℝ 1
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ pairVec s (1 / P.impedance (w 0))) {w | 0 < w 0} := by
      have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ pairVec s (1 / P.impedance (w 0))) =
          fun w ↦ s • pairVec 1 0 + (1 / P.impedance (w 0)) • pairVec 0 1 := by
        ext w i; fin_cases i <;> simp [pairVec]
      rw [heq]; exact contDiffOn_const.add (hc1.smul contDiffOn_const)
    fin_cases k
    · simpa using hvec (-1)
    · simpa using hvec 1
  eigenvec_ne_zero := fun k _ _ h0 ↦ by
    have h := congr_fun (congr_arg WithLp.ofLp h0) 0; fin_cases k <;> simp [pairVec] at h
  generalized_eigenvalue := fun k w hw ↦ by
    have hq : (fun u ↦ pairVec (-P.specVol (u 0)) (u 1)) = isentropicConservedMap P :=
      funext fun u ↦ (isentropicConservedMap_eq P u).symm
    have hf : (fun u ↦ pairVec (u 1) (u 0)) = ⇑isentropicFluxCLM :=
      funext fun u ↦ (isentropicFluxCLM_apply u).symm
    rw [hq, hf, (hasFDerivAt_isentropicConservedMap P hw).fderiv,
      isentropicFluxCLM.fderiv, P.deriv_specVol_eq hw]
    have hc : P.impedance (w 0) ≠ 0 := (P.impedance_pos hw).ne'
    have hq_eval (v : EuclideanSpace ℝ (Fin 2)) :
        ((-(-1 / P.impedance (w 0) ^ 2)) • (isentropicProj 0).smulRight (pairVec 1 0) +
          (isentropicProj 1).smulRight (pairVec 0 1)) v =
          pairVec (v 0 / P.impedance (w 0) ^ 2) (v 1) := by
      ext i; fin_cases i
      · simp [isentropicProj, pairVec]; ring
      · simp [isentropicProj, pairVec]
    rw [isentropicFluxCLM_apply, hq_eval]
    ext i; fin_cases k <;> fin_cases i <;> simp [pairVec] <;> field_simp
  strictly_hyperbolic := fun w hw i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all; linarith [P.impedance_pos (p := w 0) hw]

@[simp] theorem domain_isentropicConservationLaw (P : IsentropicPressureLaw) :
    (isentropicConservationLaw P).domain = {w | 0 < w 0} := by rfl

@[simp] theorem conserved_isentropicConservationLaw (P : IsentropicPressureLaw)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (isentropicConservationLaw P).conserved w = pairVec (-P.specVol (w 0)) (w 1) := by rfl

@[simp] theorem flux_isentropicConservationLaw (P : IsentropicPressureLaw)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (isentropicConservationLaw P).flux w = pairVec (w 1) (w 0) := by rfl

@[simp] theorem eigenval_isentropicConservationLaw_zero (P : IsentropicPressureLaw)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (isentropicConservationLaw P).eigenval 0 w = -P.impedance (w 0) := by rfl

@[simp] theorem eigenval_isentropicConservationLaw_one (P : IsentropicPressureLaw)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (isentropicConservationLaw P).eigenval 1 w = P.impedance (w 0) := by rfl

@[simp] theorem eigenvec_isentropicConservationLaw_zero (P : IsentropicPressureLaw)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (isentropicConservationLaw P).eigenvec 0 w = pairVec (-1) (1 / P.impedance (w 0)) := by rfl

@[simp] theorem eigenvec_isentropicConservationLaw_one (P : IsentropicPressureLaw)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (isentropicConservationLaw P).eigenvec 1 w = pairVec 1 (1 / P.impedance (w 0)) := by rfl

/-- Both characteristic families of `isentropicConservationLaw P` are genuinely nonlinear, with
$r_k(w) \cdot \nabla \lambda_k(w) = c'(p) > 0$. -/
theorem charNonlinearity_isentropicConservationLaw (P : IsentropicPressureLaw) (k : Fin 2)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ (isentropicConservationLaw P).domain) :
    (isentropicConservationLaw P).charNonlinearity k w = deriv P.impedance (w 0) := by
  have hda : HasDerivAt P.impedance (deriv P.impedance (w 0)) (w 0) :=
    (P.hasDerivAt_impedance hw).deriv ▸ P.hasDerivAt_impedance hw
  have hc : HasFDerivAt (P.impedance ∘ ⇑(isentropicProj 0))
      (deriv P.impedance (w 0) • isentropicProj 0) w :=
    hda.comp_hasFDerivAt w (isentropicProj 0).hasFDerivAt
  rw [ConservationLaw.charNonlinearity_def]
  fin_cases k
  · change fderiv ℝ (-(P.impedance ∘ ⇑(isentropicProj 0))) w
      (pairVec (-1) (1 / P.impedance (w 0))) = deriv P.impedance (w 0)
    rw [hc.neg.fderiv]; simp [isentropicProj, pairVec]
  · change fderiv ℝ (P.impedance ∘ ⇑(isentropicProj 0)) w
      (pairVec 1 (1 / P.impedance (w 0))) = deriv P.impedance (w 0)
    rw [hc.fderiv]; simp [isentropicProj, pairVec]

/-- Both characteristic families of `isentropicConservationLaw P` satisfy `IsGenuinelyNonlinear`. -/
theorem isGenuinelyNonlinear_isentropicConservationLaw (P : IsentropicPressureLaw) (k : Fin 2) :
    (isentropicConservationLaw P).IsGenuinelyNonlinear k := fun w hw ↦ by
  rw [charNonlinearity_isentropicConservationLaw P k hw]; exact P.deriv_impedance_pos hw

/-- `isentropicConservationLaw P` has pure (genuinely nonlinear) characteristic fields. -/
theorem hasPureFieldTypes_isentropicConservationLaw (P : IsentropicPressureLaw) :
    (isentropicConservationLaw P).HasPureFieldTypes :=
  fun k ↦ Or.inl (isGenuinelyNonlinear_isentropicConservationLaw P k)

/-- `isentropicConservationLaw P` satisfies the extended Lax shock condition `HasExtendedLax`. -/
theorem hasExtendedLax_isentropicConservationLaw (P : IsentropicPressureLaw) :
    (isentropicConservationLaw P).HasExtendedLax := by
  intro _ _ k k' hkk' u_l u_r σ₁ σ₂ h₁ h₂
  have hk0 : k = 0 := by omega
  have hk1 : k' = 1 := by omega
  subst hk0 hk1
  have h1 : σ₁ < -P.impedance (u_l 0) := h₁.2.2.1
  have h2 : P.impedance (u_r 0) < σ₂ := h₂.2.1
  linarith [P.impedance_pos (p := u_l 0) h₁.1.1, P.impedance_pos (p := u_r 0) h₂.1.2.1]

end Papers.arxiv_2411_09086
