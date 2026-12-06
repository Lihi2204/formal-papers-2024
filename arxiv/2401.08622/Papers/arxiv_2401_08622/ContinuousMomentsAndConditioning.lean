module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v1),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.BivariateDensity
public import PaperLib.Probability.Kernel.ConditionalDensity
public import PaperLib.Probability.Kernel.ProcessCondDensity
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2401_08622.DerivedDistributions
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Density

/-!
# Continuous Moments, Covariance, Conditional Expectation, and Total Variance

Formalization of `dist.tex` (lines 2240–2389; figures
`JMPDF-01.png`, `CPDF-CEXP-01.png`) under standard Lean axioms:

* **Expectation, LOTUS, variance, and covariance**: expected value rule (`g(X)`), variance
  identities, $2 \times 2$ variance–covariance matrix `covMatrix2`, and `th:indrvexp-01`
  ($E(XY) = E(X)E(Y)$ and $\mathrm{Cov}(X, Y) = 0$ under independence).
* **Conditional expectation and worked densities**: conditioning on events and continuous RVs,
  the `simplexTriangle` density example (`simplexTrianglePDF`, `simplexTriangleMeasure`), the
  law of iterated expectation (countable partition and continuous density forms), the law of
  total variance via cross-term cancellation, and the `[BT08]` stick-breaking example
  (`stickBreakingPDF`, `stickBreakingMeasure`).
* **Erratum**: `simplexTriangle_condPDF_erratum` documenting the missing support restriction and
  axis-label error in `dist.tex:2329` and `CPDF-CEXP-01.png`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2401_08622

/-! ### 4. Expectation, Variance, Covariance, Conditional Expectation, and Total Variance -/

section MomentsAndConditionalExpectation

private lemma integral_cond_mul_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) (A : Set Ω) :
    (∫ ω, X ω ∂P[|A]) * P.real A = ∫ ω in A, X ω ∂P := by
  have h := Measure.toNNReal_smul_integral_cond_eq_setIntegral P A X (measure_ne_top P A)
  rw [NNReal.smul_def, smul_eq_mul, mul_comm] at h; exact h

private lemma ae_mem_withDensity_of_eq_zero_compl {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {S : Set α} (hf : Measurable f) (hS : MeasurableSet S) (h0 : ∀ x ∉ S, f x = 0) :
    ∀ᵐ x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (f x)), x ∈ S := by
  rw [ae_iff, show {x | x ∉ S} = Sᶜ from rfl, withDensity_apply _ hS.compl,
    setLIntegral_eq_zero_iff' hS.compl hf.ennreal_ofReal.aemeasurable]
  exact Eventually.of_forall fun x hx ↦ by simp [h0 x hx]

private lemma lintegral_ofReal_Icc_const {a c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((Icc (0 : ℝ) a).indicator (fun _ ↦ c) x) =
      ENNReal.ofReal (c * a) := by
  rw [show (fun x : ℝ ↦ ENNReal.ofReal ((Icc (0 : ℝ) a).indicator (fun _ ↦ c) x)) =
      (Icc (0 : ℝ) a).indicator (fun _ ↦ ENNReal.ofReal c) from by
        ext x; by_cases hx : x ∈ Icc (0 : ℝ) a <;> simp [hx],
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_mul hc]

private lemma integral_mul_Icc_indicator {a c : ℝ} (ha : 0 ≤ a) :
    ∫ x, x * (Icc (0 : ℝ) a).indicator (fun _ ↦ c) x = a ^ 2 * c / 2 := by
  rw [show (fun x ↦ x * (Icc (0 : ℝ) a).indicator (fun _ ↦ c) x) =
      (Icc (0 : ℝ) a).indicator fun x ↦ x * c from by
        ext x; by_cases hx : x ∈ Icc (0 : ℝ) a <;> simp [hx],
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_mul_const, integral_id]
  ring

private lemma hasBivariatePDF_self_withDensity {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hnn : ∀ x y, 0 ≤ f x y)
    {μ : Measure (ℝ × ℝ)}
    (hμ : μ = volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) :
    HasBivariatePDF Prod.fst Prod.snd μ f :=
  hasBivariatePDF_iff.mpr ⟨measurable_fst, measurable_snd, hf, hnn,
    by change Measure.map id _ = _; rw [Measure.map_id, hμ]⟩

/-- Expectation and expected value rule (LOTUS, `dist.tex:2241-2254`): for a continuous RV $X$
with PDF $f_X$, $E(X) = \int x f_X(x)\,dx$, and for $Y = g(X)$ (with optional PDF $f_Y$),
$E(g(X)) = \int y f_Y(y)\,dy = \int g(x) f_X(x)\,dx$. -/
theorem continuous_expectation_and_lotus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {fX : ℝ → ℝ} (hX : IsMarginalDensity P X fX) :
    (Integrable X P → ∫ ω, X ω ∂P = ∫ x, x * fX x) ∧
      (∀ {g : ℝ → ℝ}, Measurable g →
        (Integrable (g ∘ X) P ↔ Integrable (fun x ↦ g x * fX x) volume) ∧
        (Integrable (g ∘ X) P → ∫ ω, g (X ω) ∂P = ∫ x, g x * fX x)) ∧
      (∀ {g fY : ℝ → ℝ}, Measurable g → IsMarginalDensity P (g ∘ X) fY →
        Integrable (g ∘ X) P →
        ∫ y, y * fY y = ∫ ω, g (X ω) ∂P ∧ ∫ ω, g (X ω) ∂P = ∫ x, g x * fX x) :=
  ⟨fun hXi ↦ hX.integral_comp_eq measurable_id hXi,
    fun hg ↦ ⟨hX.integrable_comp_iff hg, hX.integral_comp_eq hg⟩,
    fun hg hY hint ↦ ⟨(hY.integral_comp_eq measurable_id hint).symm, hX.integral_comp_eq hg hint⟩⟩

/-- $2 \times 2$ variance–covariance matrix $C_{X,Y}$ (`dist.tex:2274-2281`). -/
noncomputable def covMatrix2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Var[X; P], cov[X, Y; P]; cov[X, Y; P], Var[Y; P]]

/-- Definitional unfolding of `covMatrix2`. -/
theorem covMatrix2_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    covMatrix2 P X Y = !![Var[X; P], cov[X, Y; P]; cov[X, Y; P], Var[Y; P]] := by rfl

/-- Pointwise entry evaluation of `covMatrix2`. -/
@[simp]
theorem covMatrix2_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (i j : Fin 2) :
    covMatrix2 P X Y i j =
      if i = 0 then (if j = 0 then Var[X; P] else cov[X, Y; P])
      else (if j = 0 then cov[X, Y; P] else Var[Y; P]) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Variance of a continuous RV (`dist.tex:2258-2266`):
$\mathrm{Var}(X) = E((X - E(X))^2) = E(X^2) - (E(X))^2$ and the corresponding PDF integrals. -/
theorem continuous_variance_formulas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {fX : ℝ → ℝ} (hX : IsMarginalDensity P X fX)
    (hX2 : MemLp X 2 P) :
    Var[X; P] = ∫ ω, (X ω - ∫ t, X t ∂P) ^ 2 ∂P ∧
      Var[X; P] = ∫ ω, X ω ^ 2 ∂P - (∫ ω, X ω ∂P) ^ 2 ∧
      Var[X; P] = ∫ x, (x - ∫ t, t * fX t) ^ 2 * fX x ∧
      Var[X; P] = (∫ x, x ^ 2 * fX x) - (∫ x, x * fX x) ^ 2 := by
  have hEX : ∫ ω, X ω ∂P = ∫ x, x * fX x :=
    hX.integral_comp_eq measurable_id (hX2.integrable one_le_two)
  refine ⟨variance_eq_integral hX.aemeasurable, variance_eq_sub hX2, ?_, ?_⟩
  · rw [variance_eq_integral hX.aemeasurable, ← hEX]
    exact hX.integral_comp_eq (g := fun x ↦ (x - ∫ t, X t ∂P) ^ 2) (by fun_prop)
      (hX2.sub (memLp_const _)).integrable_sq
  · rw [variance_eq_sub hX2, hEX]; simp only [Pi.pow_apply]
    rw [hX.integral_comp_eq (g := fun x ↦ x ^ 2) (by fun_prop) hX2.integrable_sq]

/-- Covariance and $2 \times 2$ variance–covariance matrix of jointly continuous RVs
(`dist.tex:2268-2281`). -/
theorem continuous_covariance_and_matrix_formulas {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fXY : ℝ → ℝ → ℝ}
    (hXY : HasBivariatePDF X Y P fXY) (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P) :
    cov[X, Y; P] = ∫ ω, (X ω - ∫ t, X t ∂P) * (Y ω - ∫ t, Y t ∂P) ∂P ∧
      cov[X, Y; P] = ∫ ω, X ω * Y ω ∂P - (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P ∧
      cov[X, Y; P] = ∫ x, ∫ y, (x - ∫ t, X t ∂P) * (y - ∫ t, Y t ∂P) * fXY x y ∧
      cov[X, Y; P] = (∫ x, ∫ y, x * y * fXY x y) -
        (∫ x, x * ∫ y, fXY x y) * ∫ y, y * ∫ x, fXY x y ∧
      (covMatrix2 P X Y).IsSymm ∧
      covMatrix2 P X Y 0 0 = Var[X; P] ∧ covMatrix2 P X Y 0 1 = cov[X, Y; P] ∧
      covMatrix2 P X Y 1 0 = cov[Y, X; P] ∧ covMatrix2 P X Y 1 1 = Var[Y; P] := by
  have hEX : ∫ ω, X ω ∂P = ∫ x, x * ∫ y, fXY x y := by
    simpa using hXY.isMarginalDensity_fst.integral_comp_eq measurable_id
      (hX2.integrable one_le_two)
  have hEY : ∫ ω, Y ω ∂P = ∫ y, y * ∫ x, fXY x y := by
    simpa using hXY.isMarginalDensity_snd.integral_comp_eq measurable_id
      (hY2.integrable one_le_two)
  refine ⟨rfl, covariance_eq_sub hX2 hY2, ?_, ?_, ?_, rfl, rfl, covariance_comm X Y, rfl⟩
  · exact hXY.integral_comp_eq (φ := fun x y ↦ (x - ∫ t, X t ∂P) * (y - ∫ t, Y t ∂P))
      (by fun_prop) ((hX2.sub (memLp_const _)).integrable_mul (hY2.sub (memLp_const _)))
  · rw [covariance_eq_sub hX2 hY2, hEX, hEY]; simp only [Pi.mul_apply]
    rw [hXY.integral_comp_eq (φ := fun x y ↦ x * y) (by fun_prop) (hX2.integrable_mul hY2)]
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Theorem `th:indrvexp-01` (`dist.tex:2283-2288`): if $X$ and $Y$ are independent jointly
continuous RVs whose expectations exist, then $E(XY) = E(X)E(Y)$ and $\mathrm{Cov}(X, Y) = 0$. -/
theorem indepFun_continuous_exp_mul_and_cov_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fXY : ℝ → ℝ → ℝ} (hXY_pdf : HasBivariatePDF X Y P fXY)
    (hXY : IndepFun X Y P) (hXint : Integrable X P) (hYint : Integrable Y P) :
    Integrable (fun ω ↦ X ω * Y ω) P ∧
      ∫ ω, X ω * Y ω ∂P = (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P ∧
      cov[X, Y; P] = 0 ∧
      (∫ x, ∫ y, x * y * fXY x y) = (∫ x, x * ∫ y, fXY x y) * ∫ y, y * ∫ x, fXY x y := by
  have hprod : Integrable (fun ω ↦ X ω * Y ω) P := hXY.integrable_mul hXint hYint
  have hmul : ∫ ω, X ω * Y ω ∂P = (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P :=
    hXY.integral_mul_eq_mul_integral hXint.aestronglyMeasurable hYint.aestronglyMeasurable
  have hcov : cov[X, Y; P] = 0 := by
    have hsub : (fun ω ↦ X ω - ∫ t, X t ∂P) ⟂ᵢ[P] (fun ω ↦ Y ω - ∫ t, Y t ∂P) :=
      hXY.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
    have h0X : ∫ ω, (X ω - ∫ t, X t ∂P) ∂P = 0 := by
      rw [integral_sub hXint (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    change ∫ ω, ((fun t ↦ X t - ∫ s, X s ∂P) * (fun t ↦ Y t - ∫ s, Y s ∂P)) ω ∂P = 0
    rw [hsub.integral_mul_eq_mul_integral (hXint.sub (integrable_const _)).aestronglyMeasurable
        (hYint.sub (integrable_const _)).aestronglyMeasurable, h0X, zero_mul]
  refine ⟨hprod, hmul, hcov, ?_⟩
  have hEX : ∫ ω, X ω ∂P = ∫ x, x * ∫ y, fXY x y := by
    simpa using hXY_pdf.isMarginalDensity_fst.integral_comp_eq measurable_id hXint
  have hEY : ∫ ω, Y ω ∂P = ∫ y, y * ∫ x, fXY x y := by
    simpa using hXY_pdf.isMarginalDensity_snd.integral_comp_eq measurable_id hYint
  rw [← hXY_pdf.integral_comp_eq (φ := fun x y ↦ x * y) (by fun_prop) hprod,
    ← hEX, ← hEY, hmul]

/-- Conditional expectation given an event $A$ and given $Y = y$ (`dist.tex:2290-2303`):
$E(X \mid A) = P(A)^{-1} \int_A X\,dP$ (with conditional density $f_{X \mid X \in S}$ on events
$X^{-1}(S)$), and $E(X \mid Y = y) = \int x f_{X \mid Y}(x \mid y)\,dx$ with
$E(X \mid Y) = g(Y)$ a.e. -/
theorem continuous_condExp_event_and_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fXY : ℝ → ℝ → ℝ} (hXY : HasBivariatePDF X Y P fXY)
    (hXint : Integrable X P) :
    (∀ {A : Set Ω}, P A ≠ 0 → ∫ ω, X ω ∂P[|A] = (P.real A)⁻¹ * ∫ ω in A, X ω ∂P) ∧
      (∀ {S : Set ℝ}, MeasurableSet S → P (X ⁻¹' S) ≠ 0 →
        let fX : ℝ → ℝ := fun x ↦ ∫ y, fXY x y
        let fCond : ℝ → ℝ := S.indicator fun x ↦ fX x / P.real (X ⁻¹' S)
        IsMarginalDensity P[|X ⁻¹' S] X fCond ∧ ∫ ω, X ω ∂P[|X ⁻¹' S] = ∫ x, x * fCond x) ∧
      (∀ᵐ y ∂(P.map Y), ∫ x, x ∂(condDistrib X Y P y) =
        ∫ x, x * condPDF (fun y' x' ↦ fXY x' y') y x) ∧
      (P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun ω ↦ ∫ x, x * condPDF (fun y' x' ↦ fXY x' y') (Y ω) x) := by
  refine ⟨fun {A} hPA ↦ by
      rw [← integral_cond_mul_measureReal X A, mul_comm, mul_assoc,
        mul_inv_cancel₀ (show P.real A ≠ 0 from
          ENNReal.toReal_ne_zero.mpr ⟨hPA, measure_ne_top P A⟩), mul_one],
    fun {S} hS hPS ↦ ?_, hXY.swap.integral_condDistrib_ae_eq.mono fun y hy ↦ hy id,
    hXY.swap.condExp_comp_ae_eq_integral_condPDF measurable_id hXint⟩
  intro fX fCond
  have _ : IsProbabilityMeasure P[|X ⁻¹' S] := cond_isProbabilityMeasure hPS
  have hfX_meas : Measurable fX :=
    hXY.measurable_uncurry.stronglyMeasurable.integral_prod_right.measurable
  have hfX_nn : ∀ x, 0 ≤ fX x := fun x ↦ integral_nonneg fun y ↦ hXY.nonneg x y
  have hpos : 0 < P.real (X ⁻¹' S) := ENNReal.toReal_pos hPS (measure_ne_top P _)
  have hmap : P[|X ⁻¹' S].map X = volume.withDensity fun x ↦ ENNReal.ofReal (fCond x) := by
    rw [ProbabilityTheory.cond, Measure.map_smul _ hXY.measurable_left.aemeasurable,
      ← Measure.restrict_map hXY.measurable_left hS, hXY.map_fst_eq_withDensity,
      restrict_withDensity hS, ← withDensity_indicator hS,
      ← withDensity_smul _ (hfX_meas.ennreal_ofReal.indicator hS)]
    congr 1; ext x; by_cases hx : x ∈ S
    · simp only [Pi.smul_apply, smul_eq_mul, indicator_of_mem hx, fCond, div_eq_mul_inv]
      rw [ENNReal.ofReal_mul (hfX_nn x), ENNReal.ofReal_inv_of_pos hpos, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top P _), mul_comm]
    · simp [fCond, hx]
  have hmd : IsMarginalDensity P[|X ⁻¹' S] X fCond :=
    (isMarginalDensity_iff_map_eq_withDensity
      (fun x ↦ indicator_nonneg (fun t _ ↦ div_nonneg (hfX_nn t) hpos.le) x)
      ((hfX_meas.div_const _).indicator hS).aemeasurable).mpr ⟨inferInstance, hmap⟩
  exact ⟨hmd, hmd.integral_comp_eq measurable_id (by
    rw [ProbabilityTheory.cond]; exact hXint.restrict.smul_measure (ENNReal.inv_ne_top.mpr hPS))⟩

/-- Simplex triangle joint PDF $f_{X,Y}(x, y) = 2$ on $\{x \ge 0, y \ge 0, x + y \le 1\}$
(`dist.tex:2305-2348`, `JMPDF-01.png`). -/
noncomputable def simplexTrianglePDF (x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 then 2 else 0

/-- Definitional unfolding of `simplexTrianglePDF`. -/
theorem simplexTrianglePDF_def :
    simplexTrianglePDF = fun x y : ℝ ↦ if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 then 2 else 0 := by rfl

/-- Pointwise evaluation of `simplexTrianglePDF`. -/
@[simp]
theorem simplexTrianglePDF_apply (x y : ℝ) :
    simplexTrianglePDF x y = if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 then 2 else 0 := by rfl

/-- Probability measure on $\mathbb{R}^2$ with joint PDF `simplexTrianglePDF`. -/
noncomputable def simplexTriangleMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (simplexTrianglePDF p.1 p.2)

/-- Definitional unfolding of `simplexTriangleMeasure`. -/
theorem simplexTriangleMeasure_def :
    simplexTriangleMeasure =
      volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (simplexTrianglePDF p.1 p.2) := by rfl

private lemma measurableSet_simplexTriangle :
    MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

private lemma measurable_simplexTrianglePDF : Measurable (Function.uncurry simplexTrianglePDF) :=
  measurable_const.ite measurableSet_simplexTriangle measurable_const

private lemma simplexTrianglePDF_slice (y : ℝ) :
    (fun x ↦ simplexTrianglePDF x y) =
      if y ∈ Icc (0 : ℝ) 1 then (Icc (0 : ℝ) (1 - y)).indicator fun _ ↦ (2 : ℝ) else fun _ ↦ 0 := by
  ext x; by_cases hy : y ∈ Icc (0 : ℝ) 1
  · simp only [hy, ite_true, simplexTrianglePDF_apply]; by_cases hx : x ∈ Icc (0 : ℝ) (1 - y)
    · rw [indicator_of_mem hx,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hy.1, by linarith [hx.2]⟩ h]
    · rw [indicator_of_notMem hx, ite_eq_right_iff]
      exact fun h ↦ absurd ⟨h.1, by linarith [h.2.2]⟩ hx
  · simp only [hy, ite_false, simplexTrianglePDF_apply]; rw [ite_eq_right_iff]
    exact fun h ↦ absurd ⟨h.2.1, by linarith [h.1, h.2.2]⟩ hy

/-- `simplexTriangleMeasure` is a probability measure on $\mathbb{R}^2$. -/
instance instIsProbabilityMeasureSimplexTriangleMeasure :
    IsProbabilityMeasure simplexTriangleMeasure := by
  refine ⟨?_⟩
  rw [simplexTriangleMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    Measure.volume_eq_prod, lintegral_prod_symm (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (simplexTrianglePDF p.1 p.2))
      measurable_simplexTrianglePDF.ennreal_ofReal.aemeasurable]
  have hinner : ∀ y : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal (simplexTrianglePDF x y)) =
      (Icc (0 : ℝ) 1).indicator (fun y ↦ ENNReal.ofReal (2 * (1 - y))) y := fun y ↦ by
    simp_rw [congrFun (simplexTrianglePDF_slice y)]
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · simp only [hy, ite_true, indicator_of_mem hy]; exact lintegral_ofReal_Icc_const two_pos.le
    · simp [hy]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun y : ℝ ↦ 2 * (1 - y)).continuousOn.integrableOn_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ by
        change 0 ≤ 2 * (1 - y); linarith [hy.2]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun y : ℝ ↦ y).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- Example (`dist.tex:2305-2348`, `JMPDF-01.png`, `CPDF-CEXP-01.png`): for
$f_{X,Y}(x, y) = 2$ on $\{x \ge 0, y \ge 0, x + y \le 1\}$, $f_Y(y) = 2(1 - y)$ on $[0, 1]$,
$f_{X \mid Y}(x \mid y) = (1 - y)^{-1} \mathbf{1}_{[0, 1 - y]}(x)$ for $y \in [0, 1)$,
$E(X \mid Y = y) = (1 - y)/2$, $E(X \mid Y) = (1 - Y)/2$ a.e., and $E(X) = E(Y) = 1/3$. -/
theorem simplexTriangle_condExp_and_mean :
    HasBivariatePDF Prod.fst Prod.snd simplexTriangleMeasure simplexTrianglePDF ∧
      (∀ y : ℝ, ∫ x, simplexTrianglePDF x y = if y ∈ Icc (0 : ℝ) 1 then 2 * (1 - y) else 0) ∧
      (∀ y ∈ Ico (0 : ℝ) 1, ∀ x : ℝ,
        condPDF (fun y' x' ↦ simplexTrianglePDF x' y') y x =
          if x ∈ Icc (0 : ℝ) (1 - y) then (1 - y)⁻¹ else 0) ∧
      (∀ y ∈ Ico (0 : ℝ) 1,
        ∫ x, x * condPDF (fun y' x' ↦ simplexTrianglePDF x' y') y x = (1 - y) / 2) ∧
      Integrable Prod.fst simplexTriangleMeasure ∧
      Integrable Prod.snd simplexTriangleMeasure ∧
      (simplexTriangleMeasure[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance]
        =ᵐ[simplexTriangleMeasure] fun p ↦ (1 - p.2) / 2) ∧
      ∫ p, p.2 ∂simplexTriangleMeasure = 1 / 3 ∧
      ∫ p, p.1 ∂simplexTriangleMeasure = 1 / 3 := by
  have hbiv : HasBivariatePDF Prod.fst Prod.snd simplexTriangleMeasure simplexTrianglePDF :=
    hasBivariatePDF_self_withDensity measurable_simplexTrianglePDF
      (fun x y ↦ by rw [simplexTrianglePDF_apply]; split_ifs <;> norm_num)
      simplexTriangleMeasure_def
  have hmarg : ∀ y : ℝ, ∫ x, simplexTrianglePDF x y =
      if y ∈ Icc (0 : ℝ) 1 then 2 * (1 - y) else 0 := fun y ↦ by
    rw [simplexTrianglePDF_slice y]; by_cases hy : y ∈ Icc (0 : ℝ) 1
    · simp only [hy, ite_true, integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le (sub_nonneg.mpr hy.2), smul_eq_mul, sub_zero]; ring
    · simp [hy]
  have hcpdf : ∀ y ∈ Ico (0 : ℝ) 1, ∀ x : ℝ,
      condPDF (fun y' x' ↦ simplexTrianglePDF x' y') y x =
        if x ∈ Icc (0 : ℝ) (1 - y) then (1 - y)⁻¹ else 0 := fun y hy x ↦ by
    have hint : Integrable (fun t ↦ simplexTrianglePDF t y) volume := by
      rw [simplexTrianglePDF_slice y, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy.1, hy.2.le⟩ h]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hne : ∫ t, simplexTrianglePDF t y ≠ 0 := by
      rw [hmarg y, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy.1, hy.2.le⟩ h]; linarith [hy.2]
    rw [condPDF_of_integrable_of_integral_ne_zero hint hne x, hmarg y,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy.1, hy.2.le⟩ h, simplexTrianglePDF_apply]
    by_cases hx : x ∈ Icc (0 : ℝ) (1 - y)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hy.1, by linarith [hx.2]⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hx h]; field_simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, by linarith [h.2.2]⟩ hx,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx, zero_div]
  have hcexp_pt : ∀ y ∈ Ico (0 : ℝ) 1,
      ∫ x, x * condPDF (fun y' x' ↦ simplexTrianglePDF x' y') y x = (1 - y) / 2 := fun y hy ↦ by
    have hpos : 0 < 1 - y := sub_pos.mpr hy.2
    rw [show (fun x ↦ x * condPDF (fun y' x' ↦ simplexTrianglePDF x' y') y x) =
        fun x ↦ x * (Icc (0 : ℝ) (1 - y)).indicator (fun _ ↦ (1 - y)⁻¹) x from by
          ext x; rw [hcpdf y hy x]; by_cases hx : x ∈ Icc (0 : ℝ) (1 - y) <;> simp [hx],
      integral_mul_Icc_indicator hpos.le]; field_simp [hpos.ne']
  have hae_supp : ∀ᵐ p : ℝ × ℝ ∂simplexTriangleMeasure, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := by
    rw [simplexTriangleMeasure_def]
    exact ae_mem_withDensity_of_eq_zero_compl measurable_simplexTrianglePDF
      measurableSet_simplexTriangle fun p hp ↦ by
        dsimp only [Function.uncurry]
        rw [simplexTrianglePDF_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hp
  have hfst_int : Integrable Prod.fst simplexTriangleMeasure :=
    Integrable.of_bound measurable_fst.aestronglyMeasurable 1 (hae_supp.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; linarith [hp.2.1, hp.2.2])
  have hsnd_int : Integrable Prod.snd simplexTriangleMeasure :=
    Integrable.of_bound measurable_snd.aestronglyMeasurable 1 (hae_supp.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hp.2.1]; linarith [hp.1, hp.2.2])
  have hae_y : ∀ᵐ p : ℝ × ℝ ∂simplexTriangleMeasure, p.2 ∈ Ico (0 : ℝ) 1 := by
    have hy1 : ∀ᵐ p : ℝ × ℝ ∂simplexTriangleMeasure, p.2 ≠ 1 := ae_iff.mpr <| by
      rw [show {p : ℝ × ℝ | ¬ p.2 ≠ 1} = Prod.snd ⁻¹' {1} from by ext; simp,
        ← Measure.map_apply measurable_snd (measurableSet_singleton 1), hbiv.map_snd_eq_withDensity,
        withDensity_apply _ (measurableSet_singleton 1),
        Measure.restrict_eq_zero.mpr Real.volume_singleton]; simp
    filter_upwards [hae_supp, hy1] with p hp hne
    exact ⟨hp.2.1, lt_of_le_of_ne (by linarith [hp.1, hp.2.2]) hne⟩
  have hcexp_rv : simplexTriangleMeasure[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance]
      =ᵐ[simplexTriangleMeasure] fun p ↦ (1 - p.2) / 2 :=
    (hbiv.swap.condExp_comp_ae_eq_integral_condPDF measurable_id hfst_int).trans
      (hae_y.mono fun p hp ↦ hcexp_pt p.2 hp)
  have hEY : ∫ p, p.2 ∂simplexTriangleMeasure = 1 / 3 := by
    rw [show (∫ p, p.2 ∂simplexTriangleMeasure) = ∫ y, y * ∫ x, simplexTrianglePDF x y from
      hbiv.isMarginalDensity_snd.integral_comp_eq measurable_id hsnd_int,
      show (fun y ↦ y * ∫ x, simplexTrianglePDF x y) =
        (Icc (0 : ℝ) 1).indicator fun y ↦ 2 * y - 2 * y ^ 2 from by
          ext y; rw [hmarg y]; by_cases hy : y ∈ Icc (0 : ℝ) 1
          · rw [indicator_of_mem hy, ite_eq_left_iff.mpr fun h ↦ absurd hy h]; ring
          · simp [hy],
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y : ℝ ↦ 2 * y).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y : ℝ ↦ 2 * y ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]; norm_num
  have hEX : ∫ p, p.1 ∂simplexTriangleMeasure = 1 / 3 := by
    rw [← integral_condExp measurable_snd.comap_le, integral_congr_ae hcexp_rv, integral_div,
      integral_sub (integrable_const 1) hsnd_int, integral_const, probReal_univ, one_smul, hEY]
    norm_num
  exact ⟨hbiv, hmarg, hcpdf, hcexp_pt, hfst_int, hsnd_int, hcexp_rv, hEY, hEX⟩

/-- Erratum (`dist.tex:2329`, `CPDF-CEXP-01.png`): line 2329 writes $f_{X \mid Y}(x \mid y) =
(1 - y)^{-1}$ for $0 \le y \le 1$ without restricting $0 \le x \le 1 - y$ (violated e.g. at
$x = 1/2, y = 3/4$ where $f_{X \mid Y} = 0 \ne 4$, and at $y = 1$ where $f_Y(1) = 0$), and the
right panel of `CPDF-CEXP-01.png` labels $(1 - y)/2$ as $f_Y(y)$ instead of $E(X \mid Y = y)$
(integrating to $1/4 \ne 1$). -/
theorem simplexTriangle_condPDF_erratum :
    condPDF (fun y' x' ↦ simplexTrianglePDF x' y') (3 / 4) (1 / 2) = 0 ∧
      ((1 - (3 / 4 : ℝ))⁻¹ ≠ condPDF (fun y' x' ↦ simplexTrianglePDF x' y') (3 / 4) (1 / 2)) ∧
      (∫ x, simplexTrianglePDF x 1 = 0) ∧
      (∀ y ∈ Ico (0 : ℝ) 1, (1 - y) / 2 ≠ 2 * (1 - y)) ∧
      (∫ y in Icc (0 : ℝ) 1, (1 - y) / 2 = 1 / 4) := by
  have h := simplexTriangle_condExp_and_mean
  have h34 : condPDF (fun y' x' ↦ simplexTrianglePDF x' y') (3 / 4) (1 / 2) = 0 := by
    rw [h.2.2.1 (3 / 4) (by norm_num) (1 / 2), ite_eq_right_iff]; intro hx; linarith [hx.2]
  refine ⟨h34, by rw [h34]; norm_num, by rw [h.2.1 1]; norm_num,
    fun y hy heq ↦ by linarith [hy.2], ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]; norm_num

/-- Law of iterated expectation, countable partition form (`dist.tex:2350-2354`):
$E(X) = \sum_{i} E(X \mid B_i)\,P(B_i)$ for a measurable countable partition $\{B_i\}$ of
$\Omega$. -/
theorem law_of_iterated_expectation_partition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {B : ℕ → Set Ω}
    (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B)) (hBc : ⋃ i, B i = univ) :
    HasSum (fun i ↦ (∫ ω, X ω ∂P[|B i]) * P.real (B i)) (∫ ω, X ω ∂P) ∧
      ∫ ω, X ω ∂P = ∑' i, (∫ ω, X ω ∂P[|B i]) * P.real (B i) := by
  have hsum : HasSum (fun i ↦ (∫ ω, X ω ∂P[|B i]) * P.real (B i)) (∫ ω, X ω ∂P) := by
    simp_rw [integral_cond_mul_measureReal X]
    simpa [hBc] using hasSum_integral_iUnion hBm hBd (by rw [hBc]; exact hX.integrableOn)
  exact ⟨hsum, hsum.tsum_eq.symm⟩

/-- Law of iterated expectation, continuous density and measure-theoretic forms
(`dist.tex:2355-2359`): $E(X) = E(E(X \mid Y)) = \int E(X \mid Y = y)\,f_Y(y)\,dy$. -/
theorem law_of_iterated_expectation_continuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fXY : ℝ → ℝ → ℝ} (hXY : HasBivariatePDF X Y P fXY)
    (hX : Integrable X P) :
    let fY : ℝ → ℝ := fun y ↦ ∫ x, fXY x y
    let g : ℝ → ℝ := fun y ↦ ∫ x, x * condPDF (fun y' x' ↦ fXY x' y') y x
    ∫ ω, X ω ∂P = ∫ ω, P[X | MeasurableSpace.comap Y inferInstance] ω ∂P ∧
      ∫ ω, X ω ∂P = ∫ y, g y * fY y := by
  intro fY g
  refine ⟨(integral_condExp hXY.measurable_right.comap_le).symm, ?_⟩
  rw [hXY.swap.integral_comp_eq (φ := fun _ x ↦ x) measurable_snd hX]
  refine integral_congr_ae (hXY.swap.ae_integrable_right.mono fun y hint ↦ ?_)
  dsimp only; by_cases hfY : fY y = 0
  · have hae0 : (fun x ↦ fXY x y) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ hXY.nonneg x y) hint).mp hfY
    rw [hfY, mul_zero, integral_congr_ae (hae0.mono fun x hx ↦
      show x * fXY x y = 0 by rw [show fXY x y = 0 from hx, mul_zero]), integral_zero]
  · rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [condPDF_of_integrable_of_integral_ne_zero hint (hfY : ∫ t, fXY t y ≠ 0) x]
    change x * fXY x y = x * (fXY x y / fY y) * fY y; field_simp [hfY]

/-- Law of total variance (`dist.tex:2361-2375`): faithful cross-term cancellation
$E((X - E(X \mid m))(E(X \mid m) - E(X))) = 0$, variance decomposition, and
$\mathrm{Var}(X) = \mathrm{Var}(E(X \mid m)) + E(\mathrm{Var}(X \mid m))$. -/
theorem law_of_total_variance {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    (∫ ω, (X ω - P[X | m] ω) * (P[X | m] ω - ∫ t, X t ∂P) ∂P = 0) ∧
      Var[X; P] =
        ∫ ω, (X ω - P[X | m] ω) ^ 2 ∂P + ∫ ω, (P[X | m] ω - ∫ t, X t ∂P) ^ 2 ∂P ∧
      Var[X; P] = Var[P[X | m]; P] + ∫ ω, Var[X; P | m] ω ∂P := by
  let Z : Ω → ℝ := P[X | m]
  let μX : ℝ := ∫ t, X t ∂P
  have hX1 : Integrable X P := hX.integrable one_le_two
  have hZ2 : MemLp Z 2 P := hX.condExp one_le_two
  have hZ1 : Integrable Z P := hZ2.integrable one_le_two
  let D : Ω → ℝ := fun ω ↦ X ω - Z ω
  let W : Ω → ℝ := fun ω ↦ Z ω - μX
  have hD2 : MemLp D 2 P := hX.sub hZ2
  have hW2 : MemLp W 2 P := hZ2.sub (memLp_const μX)
  have hDW : Integrable (fun ω ↦ D ω * W ω) P := hD2.integrable_mul hW2
  have hcross : ∫ ω, D ω * W ω ∂P = 0 := by
    have hpull : P[D * W | m] =ᵐ[P] P[D | m] * W :=
      condExp_mul_of_stronglyMeasurable_right
        (stronglyMeasurable_condExp.sub stronglyMeasurable_const) hDW (hX1.sub hZ1)
    have hD0 : P[D | m] =ᵐ[P] 0 := by
      filter_upwards [condExp_sub hX1 hZ1 m] with ω hω
      change P[X - Z | m] ω = 0
      rw [hω, Pi.sub_apply, condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp hZ1,
        sub_self]
    have hE : ∫ ω, D ω * W ω ∂P = ∫ ω, (D * W) ω ∂P := rfl
    rw [hE, ← integral_condExp hm, integral_congr_ae hpull,
      integral_congr_ae (hD0.mono fun ω hω ↦ show (P[D | m] * W) ω = 0 by
        simp [Pi.mul_apply, hω]), integral_zero]
  have hDsq : Integrable (fun ω ↦ D ω ^ 2) P := hD2.integrable_sq
  have hWsq : Integrable (fun ω ↦ W ω ^ 2) P := hW2.integrable_sq
  have hDsq_add : Integrable (fun ω ↦ D ω ^ 2 + 2 * (D ω * W ω)) P :=
    hDsq.add (hDW.const_mul 2)
  have hsplit : Var[X; P] = ∫ ω, D ω ^ 2 ∂P + ∫ ω, W ω ^ 2 ∂P := by
    rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable,
      show (fun ω ↦ (X ω - μX) ^ 2) = fun ω ↦
        (D ω ^ 2 + 2 * (D ω * W ω)) + W ω ^ 2 from by ext ω; dsimp [D, W]; ring,
      integral_add hDsq_add hWsq, integral_add hDsq (hDW.const_mul 2),
      integral_const_mul, hcross, mul_zero, add_zero]
  exact ⟨hcross, hsplit, by
    rw [hsplit, variance_eq_integral hZ2.aestronglyMeasurable.aemeasurable, integral_condExp hm,
      show ∫ ω, Var[X; P | m] ω ∂P = ∫ ω, D ω ^ 2 ∂P from integral_condExp hm, add_comm]⟩

/-- Stick-breaking joint PDF $f_{X,Y}(x, y) = (\ell y)^{-1}$ on $\{0 \le x \le y \le \ell, y > 0\}$
for $Y \sim \mathrm{Unif}(0, \ell)$ and $X \mid Y \sim \mathrm{Unif}(0, Y)$ (`dist.tex:2377-2384`).
-/
noncomputable def stickBreakingPDF (ℓ x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ y ∧ y ≤ ℓ ∧ 0 < y then (ℓ * y)⁻¹ else 0

/-- Definitional unfolding of `stickBreakingPDF`. -/
theorem stickBreakingPDF_def :
    stickBreakingPDF = fun ℓ x y : ℝ ↦
      if 0 ≤ x ∧ x ≤ y ∧ y ≤ ℓ ∧ 0 < y then (ℓ * y)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `stickBreakingPDF`. -/
@[simp]
theorem stickBreakingPDF_apply (ℓ x y : ℝ) :
    stickBreakingPDF ℓ x y = if 0 ≤ x ∧ x ≤ y ∧ y ≤ ℓ ∧ 0 < y then (ℓ * y)⁻¹ else 0 := by rfl

/-- Joint probability measure of the two-stage stick-breaking experiment (`dist.tex:2377-2384`). -/
noncomputable def stickBreakingMeasure (ℓ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (stickBreakingPDF ℓ p.1 p.2)

/-- Definitional unfolding of `stickBreakingMeasure`. -/
theorem stickBreakingMeasure_def (ℓ : ℝ) :
    stickBreakingMeasure ℓ =
      volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (stickBreakingPDF ℓ p.1 p.2) := by rfl

private lemma measurableSet_stickBreaking (ℓ : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ℓ ∧ 0 < p.2} :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd)))

private lemma measurable_stickBreakingPDF (ℓ : ℝ) :
    Measurable (Function.uncurry (stickBreakingPDF ℓ)) :=
  (measurable_const.mul measurable_snd).inv.ite (measurableSet_stickBreaking ℓ) measurable_const

private lemma stickBreakingPDF_slice (ℓ y : ℝ) :
    (fun x ↦ stickBreakingPDF ℓ x y) =
      if y ∈ Ioc (0 : ℝ) ℓ then (Icc (0 : ℝ) y).indicator fun _ ↦ (ℓ * y)⁻¹ else fun _ ↦ 0 := by
  ext x; by_cases hy : y ∈ Ioc (0 : ℝ) ℓ
  · simp only [hy, ite_true, stickBreakingPDF_apply]; by_cases hx : x ∈ Icc (0 : ℝ) y
    · rw [indicator_of_mem hx, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2, hy.2, hy.1⟩ h]
    · rw [indicator_of_notMem hx, ite_eq_right_iff]; exact fun h ↦ absurd ⟨h.1, h.2.1⟩ hx
  · simp only [hy, ite_false, stickBreakingPDF_apply]; rw [ite_eq_right_iff]
    exact fun h ↦ absurd ⟨h.2.2.2, h.2.2.1⟩ hy

/-- For stick length $\ell > 0$, `stickBreakingMeasure ℓ` is a probability measure. -/
theorem isProbabilityMeasure_stickBreakingMeasure {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsProbabilityMeasure (stickBreakingMeasure ℓ) := by
  refine ⟨?_⟩
  rw [stickBreakingMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    Measure.volume_eq_prod, lintegral_prod_symm (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (stickBreakingPDF ℓ p.1 p.2))
      (measurable_stickBreakingPDF ℓ).ennreal_ofReal.aemeasurable]
  have hinner : ∀ y : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal (stickBreakingPDF ℓ x y)) =
      (Ioc (0 : ℝ) ℓ).indicator (fun _ ↦ ENNReal.ofReal ℓ⁻¹) y := fun y ↦ by
    simp_rw [congrFun (stickBreakingPDF_slice ℓ y)]
    by_cases hy : y ∈ Ioc (0 : ℝ) ℓ
    · simp only [hy, ite_true, indicator_of_mem hy]
      rw [lintegral_ofReal_Icc_const (inv_nonneg.mpr (mul_pos hℓ hy.1).le)]
      congr 1; field_simp [hℓ.ne', hy.1.ne']
    · simp [hy]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hℓ.le), inv_mul_cancel₀ hℓ.ne', ENNReal.ofReal_one]

/-- Example (`[BT08]`, `dist.tex:2377-2384`): breaking a stick of length $\ell > 0$ twice uniformly
at random gives $Y \sim \mathrm{Unif}(0, \ell)$, $X \mid Y \sim \mathrm{Unif}(0, Y)$,
$E(X \mid Y) = Y/2$ a.e., $E(Y) = \ell/2$, and $E(X) = E(E(X \mid Y)) = \ell/4$. -/
theorem stickBreaking_iterated_expectation {ℓ : ℝ} (hℓ : 0 < ℓ) :
    have _ : IsProbabilityMeasure (stickBreakingMeasure ℓ) :=
      isProbabilityMeasure_stickBreakingMeasure hℓ
    HasBivariatePDF Prod.fst Prod.snd (stickBreakingMeasure ℓ) (stickBreakingPDF ℓ) ∧
      HasLaw Prod.snd (uniformMeasure 0 ℓ) (stickBreakingMeasure ℓ) ∧
      (∀ y ∈ Ioc (0 : ℝ) ℓ, ∀ x : ℝ,
        condPDF (fun y' x' ↦ stickBreakingPDF ℓ x' y') y x =
          (Icc (0 : ℝ) y).indicator (fun _ ↦ y⁻¹) x) ∧
      (∀ y ∈ Ioc (0 : ℝ) ℓ,
        ∫ x, x * condPDF (fun y' x' ↦ stickBreakingPDF ℓ x' y') y x = y / 2) ∧
      Integrable Prod.fst (stickBreakingMeasure ℓ) ∧
      Integrable Prod.snd (stickBreakingMeasure ℓ) ∧
      ((stickBreakingMeasure ℓ)[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance]
        =ᵐ[stickBreakingMeasure ℓ] fun p ↦ p.2 / 2) ∧
      ∫ p, p.2 ∂stickBreakingMeasure ℓ = ℓ / 2 ∧
      ∫ p, p.1 ∂stickBreakingMeasure ℓ = ℓ / 4 := by
  have _ : IsProbabilityMeasure (stickBreakingMeasure ℓ) :=
    isProbabilityMeasure_stickBreakingMeasure hℓ
  have hbiv := hasBivariatePDF_self_withDensity (measurable_stickBreakingPDF ℓ)
    (fun x y ↦ by
      rw [stickBreakingPDF_apply]; split_ifs with h
      · exact inv_nonneg.mpr (mul_pos hℓ h.2.2.2).le
      · exact le_rfl) (stickBreakingMeasure_def ℓ)
  have hmarg : ∀ y : ℝ, ∫ x, stickBreakingPDF ℓ x y = uniformPDFReal 0 ℓ y := fun y ↦ by
    rw [stickBreakingPDF_slice ℓ y]; by_cases hy : y ∈ Ioc (0 : ℝ) ℓ
    · simp only [hy, ite_true, integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le hy.1.le, smul_eq_mul, sub_zero, uniformPDFReal_of_mem hy]
      field_simp [hℓ.ne', hy.1.ne']
    · simp [hy]
  have hlawY : HasLaw Prod.snd (uniformMeasure 0 ℓ) (stickBreakingMeasure ℓ) :=
    ⟨measurable_snd.aemeasurable, by
      rw [hbiv.map_snd_eq_withDensity, uniformMeasure_eq_withDensity]
      congr 1; ext y; rw [hmarg y, ← uniformPDF_eq_ofReal_uniformPDFReal]⟩
  have hcpdf : ∀ y ∈ Ioc (0 : ℝ) ℓ, ∀ x : ℝ,
      condPDF (fun y' x' ↦ stickBreakingPDF ℓ x' y') y x =
        (Icc (0 : ℝ) y).indicator (fun _ ↦ y⁻¹) x := fun y hy x ↦ by
    have hint : Integrable (fun t ↦ stickBreakingPDF ℓ t y) volume := by
      rw [stickBreakingPDF_slice ℓ y, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hne : ∫ t, stickBreakingPDF ℓ t y ≠ 0 := by
      rw [hmarg y, uniformPDFReal_of_mem hy, sub_zero]; exact inv_ne_zero hℓ.ne'
    rw [condPDF_of_integrable_of_integral_ne_zero hint hne x, hmarg y, uniformPDFReal_of_mem hy,
      sub_zero, stickBreakingPDF_apply]
    by_cases hx : x ∈ Icc (0 : ℝ) y
    · rw [indicator_of_mem hx, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2, hy.2, hy.1⟩ h]
      field_simp [hℓ.ne', hy.1.ne']
    · rw [indicator_of_notMem hx, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx, zero_div]
  have hcexp_pt : ∀ y ∈ Ioc (0 : ℝ) ℓ,
      ∫ x, x * condPDF (fun y' x' ↦ stickBreakingPDF ℓ x' y') y x = y / 2 := fun y hy ↦ by
    simp_rw [hcpdf y hy]; rw [integral_mul_Icc_indicator hy.1.le]; field_simp [hy.1.ne']
  have hae_supp : ∀ᵐ p : ℝ × ℝ ∂stickBreakingMeasure ℓ,
      0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ℓ ∧ 0 < p.2 := by
    rw [stickBreakingMeasure_def]
    exact ae_mem_withDensity_of_eq_zero_compl (measurable_stickBreakingPDF ℓ)
      (measurableSet_stickBreaking ℓ) fun p hp ↦ by
        dsimp only [Function.uncurry]
        rw [stickBreakingPDF_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hp
  have hfst_int : Integrable Prod.fst (stickBreakingMeasure ℓ) :=
    Integrable.of_bound measurable_fst.aestronglyMeasurable ℓ (hae_supp.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2.1.trans hp.2.2.1)
  have hsnd_int : Integrable Prod.snd (stickBreakingMeasure ℓ) :=
    Integrable.of_bound measurable_snd.aestronglyMeasurable ℓ (hae_supp.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hp.2.2.2.le]; exact hp.2.2.1)
  have hcexp_rv : (stickBreakingMeasure ℓ)[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance]
      =ᵐ[stickBreakingMeasure ℓ] fun p ↦ p.2 / 2 :=
    (hbiv.swap.condExp_comp_ae_eq_integral_condPDF measurable_id hfst_int).trans
      (hae_supp.mono fun p hp ↦ hcexp_pt p.2 ⟨hp.2.2.2, hp.2.2.1⟩)
  have hEY : ∫ p, p.2 ∂stickBreakingMeasure ℓ = ℓ / 2 := by
    have h := hlawY.integral_eq; rw [integral_id_uniformMeasure hℓ, zero_add] at h; exact h
  have hEX : ∫ p, p.1 ∂stickBreakingMeasure ℓ = ℓ / 4 := by
    rw [← integral_condExp measurable_snd.comap_le, integral_congr_ae hcexp_rv, integral_div, hEY]
    ring
  exact ⟨hbiv, hlawY, hcpdf, hcexp_pt, hfst_int, hsnd_int, hcexp_rv, hEY, hEX⟩

end MomentsAndConditionalExpectation

end Papers.arxiv_2401_08622
