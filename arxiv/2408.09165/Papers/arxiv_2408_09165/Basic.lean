module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Wang, Jizheng Huang, Yu Liu,
   "Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz
   spaces", arXiv:2408.09165, https://arxiv.org/abs/2408.09165. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_09165/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Levy.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Levy.CharFun
import TauCeti.Probability.Distributions.Levy.Moments
import TauCeti.Probability.Distributions.Levy.Transforms

/-!
# Laguerre Measure, Multivariate Laguerre Basis, and 1/2-Stable Subordinator Density

Foundational carriers and identities for the formalization of `arXiv:2408.09165`:

* **Domain and Laguerre measure**: `posOrthant d = (0, ∞)^d`, the multivariate Laguerre
  probability measure `laguerreMeasureMulti α` built from `ProbabilityTheory.gammaMeasure`, and
  its mutual absolute continuity with `volume.restrict (posOrthant d)`.
* **Multivariate Laguerre polynomials and operator**: `laguerrePolyMulti`,
  `orthoLaguerrePolyMulti`, the Laguerre differential operator `laguerreOp` (`ℒ^α`) with
  eigenfunction identity `ℒ^α L_k^α = |k| L_k^α` (`eqq1`), and the complete orthonormal
  Hilbert basis `orthoLaguerreHilbertBasisMulti` of `Lp ℝ 2 (laguerreMeasureMulti α)`.
* **One-sided 1/2-stable density**: `subordinatorDensity` `g(t, s)` and `subordinatorMeasure t`
  via `TauCeti.Probability.levyMeasure`, Laplace transform `e^{-t √a}`, convolution semigroup law,
  iterated `t`-derivative bounds `∫_0^∞ |∂_t^k g(t, s)| ds ≤ C_k t^{-k}`, and the heat equation
  `∂_t^2 g(t, s) = ∂_s g(t, s)`.

## Main declarations

* `Papers.arxiv_2408_09165.posOrthant`, `Papers.arxiv_2408_09165.laguerreMeasureMulti`,
  `Papers.arxiv_2408_09165.laguerreDensityMulti`,
  `Papers.arxiv_2408_09165.laguerreMeasureMulti_eq_withDensity`,
  `Papers.arxiv_2408_09165.eLpNorm_top_laguerreMeasureMulti_eq`.
* `Papers.arxiv_2408_09165.laguerrePolyMulti`,
  `Papers.arxiv_2408_09165.orthoLaguerrePolyMulti`,
  `Papers.arxiv_2408_09165.laguerreOp`,
  `Papers.arxiv_2408_09165.laguerreOp_laguerrePolyMulti`,
  `Papers.arxiv_2408_09165.orthoLaguerreHilbertBasisMulti`.
* `Papers.arxiv_2408_09165.subordinatorMeasure`,
  `Papers.arxiv_2408_09165.subordinatorDensity`,
  `Papers.arxiv_2408_09165.integral_subordinatorDensity_mul_exp`,
  `Papers.arxiv_2408_09165.subordinatorMeasure_conv`,
  `Papers.arxiv_2408_09165.exists_bound_iteratedDeriv_subordinatorDensity`,
  `Papers.arxiv_2408_09165.integral_abs_iteratedDeriv_subordinatorDensity_le`.

## Source correspondence

* Section 1 (`main.tex:104-142`): `\label{eqq1}` (`ℒ^α L_k^α`).
* Section 2 (`main.tex:223-230, 349-372`): 1/2-stable density
  `g(t, s)` and `L^1` derivative scaling.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2408_09165

/-! ### 1. Positive Orthant and Multivariate Laguerre Measure -/

/-- The positive orthant `ℝ₊^d = (0, ∞)^d`. -/
def posOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioi 0

/-- Membership characterization for `posOrthant`. -/
@[simp]
theorem mem_posOrthant_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ posOrthant d ↔ ∀ i, 0 < x i := by
  simp [posOrthant]

/-- `posOrthant d` is measurable. -/
theorem measurableSet_posOrthant (d : ℕ) : MeasurableSet (posOrthant d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

/-- The `d`-dimensional Laguerre probability measure `μ_α` on `ℝ^d`, supported on `(0, ∞)^d`. -/
def laguerreMeasureMulti {d : ℕ} (α : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun i ↦ gammaMeasure (α i + 1) 1

/-- Definitional unfolding of `laguerreMeasureMulti`. -/
theorem laguerreMeasureMulti_def {d : ℕ} (α : Fin d → ℝ) :
    laguerreMeasureMulti α = Measure.pi fun i ↦ gammaMeasure (α i + 1) 1 := by
  rfl

/-- `laguerreMeasureMulti α` is a probability measure whenever `∀ i, -1 < α i`. -/
theorem isProbabilityMeasure_laguerreMeasureMulti {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) : IsProbabilityMeasure (laguerreMeasureMulti α) := by
  have _ : ∀ i, IsProbabilityMeasure (gammaMeasure (α i + 1) 1) := fun i ↦
    isProbabilityMeasure_gammaMeasure (by linarith [hα i]) one_pos
  rw [laguerreMeasureMulti_def]
  infer_instance

/-- `laguerreMeasureMulti α` is almost everywhere supported on `(0, ∞)^d`. -/
theorem ae_mem_posOrthant_laguerreMeasureMulti {d : ℕ} (α : Fin d → ℝ) :
    ∀ᵐ x ∂laguerreMeasureMulti α, x ∈ posOrthant d := by
  rw [laguerreMeasureMulti_def]
  filter_upwards [TauCeti.Probability.ae_pos_pi_gammaMeasure (fun i ↦ α i + 1) (fun _ ↦ 1)]
    with x hx
  exact mem_posOrthant_iff.mpr hx

/-- The Lebesgue density of `laguerreMeasureMulti α` on `(0, ∞)^d`:
`∏ i, x_i^{α_i} exp (-x_i) / Γ(α_i + 1)`. -/
def laguerreDensityMulti {d : ℕ} (α : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (x i ^ α i * Real.exp (-x i) / Real.Gamma (α i + 1))

/-- Definitional unfolding of `laguerreDensityMulti`. -/
theorem laguerreDensityMulti_def {d : ℕ} (α : Fin d → ℝ) (x : Fin d → ℝ) :
    laguerreDensityMulti α x =
      ∏ i : Fin d, (x i ^ α i * Real.exp (-x i) / Real.Gamma (α i + 1)) := by
  rfl

/-- Strict positivity of `laguerreDensityMulti α` on `(0, ∞)^d` when `∀ i, -1 < α i`. -/
theorem laguerreDensityMulti_pos {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    0 < laguerreDensityMulti α x := by
  rw [laguerreDensityMulti_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hxi : 0 < x i := (mem_posOrthant_iff.mp hx) i
  have hΓ : 0 < Real.Gamma (α i + 1) := Real.Gamma_pos_of_pos (by linarith [hα i])
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hxi _) (Real.exp_pos _)) hΓ

/-- Nonnegativity of `laguerreDensityMulti α` on `(0, ∞)^d` when `∀ i, -1 < α i`. -/
theorem laguerreDensityMulti_nonneg {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    0 ≤ laguerreDensityMulti α x :=
  (laguerreDensityMulti_pos hα hx).le

/-- Measurability of `laguerreDensityMulti α`. -/
@[fun_prop]
theorem measurable_laguerreDensityMulti {d : ℕ} (α : Fin d → ℝ) :
    Measurable (laguerreDensityMulti α) := by
  unfold laguerreDensityMulti
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have h1 : Measurable fun x : Fin d → ℝ ↦ x i ^ α i := (measurable_pi_apply i).pow_const _
  have h2 : Measurable fun x : Fin d → ℝ ↦ Real.exp (-x i) :=
    (Real.continuous_exp.comp continuous_neg).measurable.comp (measurable_pi_apply i)
  exact (h1.mul h2).div_const _

/-- Density of `laguerreMeasureMulti α` against `volume.restrict (posOrthant d)`. -/
theorem laguerreMeasureMulti_eq_withDensity {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) :
    laguerreMeasureMulti α =
      (volume.restrict (posOrthant d)).withDensity
        fun x ↦ ENNReal.ofReal (laguerreDensityMulti α x) := by
  have hae := ae_mem_posOrthant_laguerreMeasureMulti α
  rw [← Measure.restrict_eq_self_of_ae_mem hae, laguerreMeasureMulti_def,
    TauCeti.Probability.pi_gammaMeasure_eq_withDensity,
    restrict_withDensity (measurableSet_posOrthant d)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with x hx
  rw [laguerreDensityMulti_def, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ ?_)]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hxi : 0 < x i := (mem_posOrthant_iff.mp hx) i
    rw [gammaPDF_of_nonneg hxi.le, Real.one_rpow, one_mul, add_sub_cancel_right]
    congr 1
    ring
  · have hxi : 0 < x i := (mem_posOrthant_iff.mp hx) i
    have hΓ : 0 < Real.Gamma (α i + 1) := Real.Gamma_pos_of_pos (by linarith [hα i])
    positivity

/-- `laguerreMeasureMulti α` is absolutely continuous with respect to
`volume.restrict (posOrthant d)`. -/
theorem laguerreMeasureMulti_absolutelyContinuous {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) :
    laguerreMeasureMulti α ≪ volume.restrict (posOrthant d) := by
  rw [laguerreMeasureMulti_eq_withDensity hα]
  exact withDensity_absolutelyContinuous _ _

/-- `volume.restrict (posOrthant d)` is absolutely continuous with respect to
`laguerreMeasureMulti α`. -/
theorem volume_posOrthant_absolutelyContinuous {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) :
    volume.restrict (posOrthant d) ≪ laguerreMeasureMulti α := by
  rw [laguerreMeasureMulti_eq_withDensity hα]
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [withDensity_apply _ hs,
    setLIntegral_eq_zero_iff' hs (measurable_laguerreDensityMulti α).ennreal_ofReal.aemeasurable]
      at hs0
  have hcompl : {x : Fin d → ℝ | ¬ x ∉ s ∩ posOrthant d} = s ∩ posOrthant d := by ext; simp
  rw [Measure.restrict_apply hs, ← hcompl, ← ae_iff]
  have hpos : ∀ x ∈ s ∩ posOrthant d, ENNReal.ofReal (laguerreDensityMulti α x) ≠ 0 :=
    fun x ⟨_, hx⟩ ↦ (ENNReal.ofReal_pos.mpr (laguerreDensityMulti_pos hα hx)).ne'
  have hae : ∀ᵐ x ∂volume, x ∈ posOrthant d → x ∈ s →
      ENNReal.ofReal (laguerreDensityMulti α x) = 0 :=
    (ae_restrict_iff' (measurableSet_posOrthant d)).mp hs0
  filter_upwards [hae] with x hx
  intro ⟨hxs, hxpos⟩
  exact hpos x ⟨hxs, hxpos⟩ (hx hxpos hxs)

/-- Almost-everywhere equivalence between `laguerreMeasureMulti α` and
`volume.restrict (posOrthant d)`. -/
theorem ae_laguerreMeasureMulti_iff_ae_posOrthant {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {P : (Fin d → ℝ) → Prop} :
    (∀ᵐ x ∂laguerreMeasureMulti α, P x) ↔ (∀ᵐ x ∂volume.restrict (posOrthant d), P x) :=
  ⟨fun h ↦ (volume_posOrthant_absolutelyContinuous hα).ae_le h,
   fun h ↦ (laguerreMeasureMulti_absolutelyContinuous hα).ae_le h⟩

/-- Equality of `L^∞` essential suprema under `laguerreMeasureMulti α` and
`volume.restrict (posOrthant d)`. -/
theorem eLpNormEssSup_laguerreMeasureMulti_eq {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {E : Type*} [NormedAddCommGroup E] (f : (Fin d → ℝ) → E) :
    eLpNormEssSup f (laguerreMeasureMulti α) = eLpNormEssSup f (volume.restrict (posOrthant d)) :=
  le_antisymm
    (eLpNormEssSup_mono_measure f (laguerreMeasureMulti_absolutelyContinuous hα))
    (eLpNormEssSup_mono_measure f (volume_posOrthant_absolutelyContinuous hα))

/-- Equality of `L^∞` seminorms under `laguerreMeasureMulti α` and
`volume.restrict (posOrthant d)`. -/
theorem eLpNorm_top_laguerreMeasureMulti_eq {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {E : Type*} [NormedAddCommGroup E] (f : (Fin d → ℝ) → E) :
    eLpNorm f ⊤ (laguerreMeasureMulti α) = eLpNorm f ⊤ (volume.restrict (posOrthant d)) := by
  by_cases hm : AEStronglyMeasurable f (laguerreMeasureMulti α)
  · have hm' : AEStronglyMeasurable f (volume.restrict (posOrthant d)) :=
      hm.mono_ac (volume_posOrthant_absolutelyContinuous hα)
    rw [eLpNorm_exponent_top hm, eLpNorm_exponent_top hm']
    exact eLpNormEssSup_laguerreMeasureMulti_eq hα f
  · have hm' : ¬ AEStronglyMeasurable f (volume.restrict (posOrthant d)) :=
      fun h ↦ hm (h.mono_ac (laguerreMeasureMulti_absolutelyContinuous hα))
    rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable hm']

/-- Integrability under `laguerreMeasureMulti α` expressed on `(0, ∞)^d`. -/
theorem integrable_laguerreMeasureMulti_iff {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin d → ℝ) → E} :
    Integrable f (laguerreMeasureMulti α) ↔
      IntegrableOn (fun x ↦ laguerreDensityMulti α x • f x) (posOrthant d) := by
  rw [laguerreMeasureMulti_eq_withDensity hα,
    integrable_withDensity_iff_integrable_smul'
      (measurable_laguerreDensityMulti α).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  constructor
  · intro h
    refine h.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with x hx
    rw [ENNReal.toReal_ofReal (laguerreDensityMulti_nonneg hα hx)]
  · intro h
    refine h.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with x hx
    rw [ENNReal.toReal_ofReal (laguerreDensityMulti_nonneg hα hx)]

/-- Integral against `laguerreMeasureMulti α` expressed as a Lebesgue integral over `(0, ∞)^d`. -/
theorem integral_laguerreMeasureMulti_eq_setIntegral {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin d → ℝ) → E) :
    ∫ x, f x ∂laguerreMeasureMulti α =
      ∫ x in posOrthant d, laguerreDensityMulti α x • f x := by
  rw [laguerreMeasureMulti_eq_withDensity hα,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_laguerreDensityMulti α).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_posOrthant d) fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (laguerreDensityMulti_nonneg hα hx)]

/-! ### 2. Multivariate Laguerre Polynomials, Differential Operator, and Hilbert Basis -/

/-- Multivariate Laguerre polynomial `L_k^α(x) = ∏_{i=1}^d L_{k_i}^{α_i}(x_i)`. -/
def laguerrePolyMulti {d : ℕ} (α : Fin d → ℝ) (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (Polynomial.genLaguerre ℝ (α i) (k i)).eval (x i)

/-- Definitional unfolding of `laguerrePolyMulti`. -/
theorem laguerrePolyMulti_def {d : ℕ} (α : Fin d → ℝ) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    laguerrePolyMulti α k x =
      ∏ i : Fin d, (Polynomial.genLaguerre ℝ (α i) (k i)).eval (x i) := by
  rfl

/-- Continuous in `x` for `laguerrePolyMulti α k`. -/
@[fun_prop]
theorem continuous_laguerrePolyMulti {d : ℕ} (α : Fin d → ℝ) (k : Fin d → ℕ) :
    Continuous (laguerrePolyMulti α k) := by
  unfold laguerrePolyMulti
  refine Finset.univ.induction_on (by simp [continuous_const]) fun i s hi hs ↦ ?_
  simp_rw [Finset.prod_insert hi]
  exact ((Polynomial.genLaguerre ℝ (α i) (k i)).continuous.comp (continuous_apply i)).mul hs

/-- Orthonormal multivariate Laguerre polynomial for `laguerreMeasureMulti α`:
`Q_k^α(x) = ∏_{i=1}^d Q_{k_i}^{(α_i + 1, 1)}(x_i)`. -/
def orthoLaguerrePolyMulti {d : ℕ} (α : Fin d → ℝ) (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (k i)).eval (x i)

/-- Definitional unfolding of `orthoLaguerrePolyMulti`. -/
theorem orthoLaguerrePolyMulti_def {d : ℕ} (α : Fin d → ℝ) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    orthoLaguerrePolyMulti α k x =
      ∏ i : Fin d, (Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (k i)).eval (x i) := by
  rfl

/-- Relation between `orthoLaguerrePolyMulti` and `laguerrePolyMulti`. -/
theorem orthoLaguerrePolyMulti_eq_smul_laguerrePolyMulti {d : ℕ} (α : Fin d → ℝ)
    (k : Fin d → ℕ) (x : Fin d → ℝ) :
    orthoLaguerrePolyMulti α k x =
      (∏ i : Fin d, (-1 : ℝ) ^ k i /
          Real.sqrt (Ring.choose ((k i : ℝ) + (α i + 1) - 1) (k i))) *
        laguerrePolyMulti α k x := by
  rw [orthoLaguerrePolyMulti_def, laguerrePolyMulti_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Polynomial.orthonormalLaguerrePoly_def]

/-- The Laguerre differential operator
`ℒ^α f(x) = -∑_{i=1}^d [x_i ∂_i^2 f(x) + (α_i + 1 - x_i) ∂_i f(x)]`. -/
def laguerreOp {d : ℕ} (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -∑ i : Fin d,
    (x i * iteratedDeriv 2 (fun s : ℝ ↦ f (Function.update x i s)) (x i) +
      (α i + 1 - x i) * deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i))

/-- Definitional unfolding of `laguerreOp`. -/
theorem laguerreOp_def {d : ℕ} (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laguerreOp α f x = -∑ i : Fin d,
      (x i * iteratedDeriv 2 (fun s : ℝ ↦ f (Function.update x i s)) (x i) +
        (α i + 1 - x i) * deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i)) := by
  rfl

private lemma update_laguerrePolyMulti {d : ℕ} (α : Fin d → ℝ) (k : Fin d → ℕ)
    (x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    laguerrePolyMulti α k (Function.update x i s) =
      (∏ j ∈ Finset.univ.erase i, (Polynomial.genLaguerre ℝ (α j) (k j)).eval (x j)) *
        (Polynomial.genLaguerre ℝ (α i) (k i)).eval s := by
  rw [laguerrePolyMulti_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Eigenfunction equation** (`eqq1` in `main.tex:133`):
`ℒ^α L_k^α(x) = |k| L_k^α(x)`. -/
theorem laguerreOp_laguerrePolyMulti {d : ℕ} (α : Fin d → ℝ) (k : Fin d → ℕ)
    (x : Fin d → ℝ) :
    laguerreOp α (laguerrePolyMulti α k) x =
      ((∑ i : Fin d, k i : ℕ) : ℝ) * laguerrePolyMulti α k x := by
  rw [laguerreOp_def]
  have hterm (i : Fin d) :
      x i * iteratedDeriv 2 (fun s : ℝ ↦ laguerrePolyMulti α k (Function.update x i s)) (x i) +
        (α i + 1 - x i) * deriv (fun s : ℝ ↦ laguerrePolyMulti α k (Function.update x i s)) (x i) =
        -((k i : ℝ) * laguerrePolyMulti α k x) := by
    let c : ℝ := ∏ j ∈ Finset.univ.erase i, (Polynomial.genLaguerre ℝ (α j) (k j)).eval (x j)
    let p := Polynomial.genLaguerre ℝ (α i) (k i)
    have hfun : (fun s : ℝ ↦ laguerrePolyMulti α k (Function.update x i s)) =
        fun s ↦ c * p.eval s := funext fun s ↦ update_laguerrePolyMulti α k x i s
    have h1 : deriv (fun s : ℝ ↦ c * p.eval s) (x i) = c * p.derivative.eval (x i) := by
      rw [deriv_const_mul _ (Polynomial.differentiableAt p), Polynomial.deriv]
    have h2 : iteratedDeriv 2 (fun s : ℝ ↦ c * p.eval s) (x i) =
        c * p.derivative.derivative.eval (x i) := by
      rw [iteratedDeriv_succ, show iteratedDeriv 1 (fun s : ℝ ↦ c * p.eval s) =
        fun s ↦ c * p.derivative.eval s by
          ext s; rw [iteratedDeriv_one, deriv_const_mul _ (Polynomial.differentiableAt p),
            Polynomial.deriv]]
      rw [deriv_const_mul _ (Polynomial.differentiableAt p.derivative), Polynomial.deriv]
    have hode := congrArg (Polynomial.eval (x i)) (Polynomial.genLaguerre_ode ℝ (α i) (k i))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero] at hode
    rw [hfun, h1, h2]
    have hprod : c * p.eval (x i) = laguerrePolyMulti α k x := by
      rw [← update_laguerrePolyMulti α k x i (x i), Function.update_eq_self]
    calc x i * (c * p.derivative.derivative.eval (x i)) +
          (α i + 1 - x i) * (c * p.derivative.eval (x i))
        = c * (x i * p.derivative.derivative.eval (x i) +
            (α i + 1 - x i) * p.derivative.eval (x i)) := by ring
      _ = c * -((k i : ℝ) * p.eval (x i)) := by rw [show x i * p.derivative.derivative.eval (x i) +
            (α i + 1 - x i) * p.derivative.eval (x i) = -((k i : ℝ) * p.eval (x i)) by linarith]
      _ = -((k i : ℝ) * (c * p.eval (x i))) := by ring
      _ = -((k i : ℝ) * laguerrePolyMulti α k x) := by rw [hprod]
  simp_rw [hterm, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul, Nat.cast_sum]

/-- Continuous in `x` for `orthoLaguerrePolyMulti α k`. -/
@[fun_prop]
theorem continuous_orthoLaguerrePolyMulti {d : ℕ} (α : Fin d → ℝ) (k : Fin d → ℕ) :
    Continuous (orthoLaguerrePolyMulti α k) := by
  unfold orthoLaguerrePolyMulti
  refine Finset.univ.induction_on (by simp [continuous_const]) fun i s hi hs ↦ ?_
  simp_rw [Finset.prod_insert hi]
  exact ((Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (k i)).continuous.comp
    (continuous_apply i)).mul hs

private lemma memLp_orthonormal_gamma {α : ℝ} (hα : -1 < α) (k : ℕ) :
    MemLp (fun t : ℝ ↦ (Polynomial.orthonormalLaguerrePoly (α + 1) 1 k).eval t) 2
      (gammaMeasure (α + 1) 1) := by
  have hmem : MemLp (⇑(Polynomial.laguerreHilbertBasis ℝ (r := α + 1) (by linarith) one_pos k)) 2
      (gammaMeasure (α + 1) 1) := Lp.memLp _
  exact hmem.ae_eq (Polynomial.coeFn_laguerreHilbertBasis ℝ (r := α + 1) (by linarith) one_pos k)

/-- `orthoLaguerrePolyMulti α k` belongs to `L²(laguerreMeasureMulti α)`. -/
theorem memLp_orthoLaguerrePolyMulti {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (k : Fin d → ℕ) :
    MemLp (orthoLaguerrePolyMulti α k) 2 (laguerreMeasureMulti α) := by
  have _ (i : Fin d) : SigmaFinite (gammaMeasure (α i + 1) 1) := inferInstance
  rw [memLp_two_iff_integrable_sq (continuous_orthoLaguerrePolyMulti α k).aestronglyMeasurable,
    laguerreMeasureMulti_def]
  have heq : (fun x : Fin d → ℝ ↦ orthoLaguerrePolyMulti α k x ^ 2) =
      fun x ↦ ∏ i : Fin d,
        ((Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (k i)).eval (x i)) ^ 2 := by
    ext x
    rw [orthoLaguerrePolyMulti_def, Finset.prod_pow]
  rw [heq]
  refine Integrable.fin_nat_prod (𝕜 := ℝ) (E := fun _ ↦ ℝ)
    (μ := fun i ↦ gammaMeasure (α i + 1) 1)
    (f := fun i t ↦ ((Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (k i)).eval t) ^ 2)
    fun i ↦ ?_
  have hmi := (memLp_orthonormal_gamma (hα i) (k i)).integrable_sq
  exact hmi.congr (.of_forall fun t ↦ by simp [sq])

/-- Orthonormality of `orthoLaguerrePolyMulti α` with respect to `laguerreMeasureMulti α`. -/
theorem integral_orthoLaguerrePolyMulti_mul {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (j k : Fin d → ℕ) :
    ∫ x, orthoLaguerrePolyMulti α j x * orthoLaguerrePolyMulti α k x
        ∂laguerreMeasureMulti α =
      if j = k then 1 else 0 := by
  have _ (i : Fin d) : SigmaFinite (gammaMeasure (α i + 1) 1) := inferInstance
  have heq : (fun x : Fin d → ℝ ↦
      orthoLaguerrePolyMulti α j x * orthoLaguerrePolyMulti α k x) =
      fun x ↦ ∏ i : Fin d,
        ((Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (j i)).eval (x i) *
          (Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (k i)).eval (x i)) := by
    ext x
    simp only [orthoLaguerrePolyMulti_def, Finset.prod_mul_distrib]
  rw [laguerreMeasureMulti_def, heq,
    integral_fin_nat_prod_eq_prod (E := fun _ ↦ ℝ) (μ := fun i ↦ gammaMeasure (α i + 1) 1)
      (fun i t ↦ (Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (j i)).eval t *
        (Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (k i)).eval t)]
  simp_rw [fun i ↦ Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure
    (r := α i + 1) (by linarith [hα i]) one_pos (j i) (k i)]
  split_ifs with hjk
  · subst hjk; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hjk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Canonical `L²(laguerreMeasureMulti α)` element representing `orthoLaguerrePolyMulti α k`. -/
def orthoLaguerreLpMulti {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) (k : Fin d → ℕ) :
    Lp ℝ 2 (laguerreMeasureMulti α) :=
  (memLp_orthoLaguerrePolyMulti hα k).toLp _

/-- Almost-everywhere evaluation of `orthoLaguerreLpMulti`. -/
theorem coeFn_orthoLaguerreLpMulti {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (k : Fin d → ℕ) :
    ⇑(orthoLaguerreLpMulti hα k) =ᵐ[laguerreMeasureMulti α] orthoLaguerrePolyMulti α k :=
  (memLp_orthoLaguerrePolyMulti hα k).coeFn_toLp

private lemma inner_orthoLaguerreLpMulti_eq {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (j k : Fin d → ℕ) :
    inner ℝ (orthoLaguerreLpMulti hα j) (orthoLaguerreLpMulti hα k) = if j = k then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ inner ℝ (orthoLaguerreLpMulti hα j x) (orthoLaguerreLpMulti hα k x))
      =ᵐ[laguerreMeasureMulti α]
      fun x ↦ orthoLaguerrePolyMulti α j x * orthoLaguerrePolyMulti α k x := by
    filter_upwards [coeFn_orthoLaguerreLpMulti hα j, coeFn_orthoLaguerreLpMulti hα k]
      with x hj hk
    rw [hj, hk, Real.inner_apply]
  rw [integral_congr_ae hae, integral_orthoLaguerrePolyMulti_mul hα j k]

private lemma orthonormal_orthoLaguerreLpMulti {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) :
    Orthonormal ℝ (orthoLaguerreLpMulti hα) :=
  orthonormal_iff_ite.mpr (inner_orthoLaguerreLpMulti_eq hα)

private lemma ae_zero_of_ortho_all : ∀ (d : ℕ) (α : Fin d → ℝ), (∀ i, -1 < α i) →
    ∀ {f : (Fin d → ℝ) → ℝ}, MemLp f 2 (laguerreMeasureMulti α) →
    (∀ k : Fin d → ℕ, ∫ x, orthoLaguerrePolyMulti α k x * f x ∂laguerreMeasureMulti α = 0) →
    f =ᵐ[laguerreMeasureMulti α] 0
  | 0, α, hα, f, hf, horth => by
      have hk := horth 0
      have h0 : orthoLaguerrePolyMulti α 0 = fun _ ↦ 1 := by
        ext x; simp [orthoLaguerrePolyMulti_def]
      rw [h0] at hk
      simp only [one_mul] at hk
      have hc : ∀ x y : Fin 0 → ℝ, x = y := fun x y ↦ Subsingleton.elim x y
      have _ : IsProbabilityMeasure (laguerreMeasureMulti α) :=
        isProbabilityMeasure_laguerreMeasureMulti hα
      have hconst : f = fun _ ↦ f default := funext fun x ↦ by rw [hc x default]
      rw [hconst, integral_const, smul_eq_mul] at hk
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hk
      exact .of_forall fun x ↦ by rw [hconst, hk]; rfl
  | d + 1, α, hα, f, hf, horth => by
      let μ₀ : Measure ℝ := gammaMeasure (α 0 + 1) 1
      let α' : Fin d → ℝ := fun i ↦ α i.succ
      let hα' : ∀ i, -1 < α' i := fun i ↦ hα i.succ
      let μ' : Measure (Fin d → ℝ) := laguerreMeasureMulti α'
      have _ : IsProbabilityMeasure μ₀ :=
        isProbabilityMeasure_gammaMeasure (by linarith [hα 0]) one_pos
      have _ : IsProbabilityMeasure μ' := isProbabilityMeasure_laguerreMeasureMulti hα'
      have _ : ∀ i : Fin (d + 1), IsProbabilityMeasure (gammaMeasure (α i + 1) 1) :=
        fun i ↦ isProbabilityMeasure_gammaMeasure (by linarith [hα i]) one_pos
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
      have hmp : MeasurePreserving e (μ₀.prod μ') (laguerreMeasureMulti α) :=
        (measurePreserving_piFinSuccAbove (fun i ↦ gammaMeasure (α i + 1) 1) 0).symm
      let F : ℝ × (Fin d → ℝ) → ℝ := f ∘ e
      have hF_mem : MemLp F 2 (μ₀.prod μ') := hf.comp_measurePreserving hmp
      have hF_sq : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ F p ^ 2) (μ₀.prod μ') :=
        (memLp_two_iff_integrable_sq hF_mem.aestronglyMeasurable).mp hF_mem
      have hslice_int : ∀ᵐ x₀ ∂μ₀, Integrable (fun x' : Fin d → ℝ ↦ F (x₀, x') ^ 2) μ' :=
        hF_sq.prod_right_ae
      let Fmk := hF_mem.aestronglyMeasurable.mk F
      have hFmk_str : StronglyMeasurable Fmk := hF_mem.aestronglyMeasurable.stronglyMeasurable_mk
      have hFFmk : F =ᵐ[μ₀.prod μ'] Fmk := hF_mem.aestronglyMeasurable.ae_eq_mk
      have hslice_mem : ∀ᵐ x₀ ∂μ₀, MemLp (fun x' : Fin d → ℝ ↦ F (x₀, x')) 2 μ' := by
        filter_upwards [Measure.ae_ae_of_ae_prod hFFmk, hslice_int] with x₀ hmk hs
        have hm : AEStronglyMeasurable (fun x' : Fin d → ℝ ↦ F (x₀, x')) μ' :=
          (hFmk_str.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            |>.congr (Filter.EventuallyEq.symm hmk)
        exact (memLp_two_iff_integrable_sq hm).mpr hs
      have hslice_orth (k' : Fin d → ℕ) :
          ∀ᵐ x₀ ∂μ₀, ∫ x', orthoLaguerrePolyMulti α' k' x' * F (x₀, x') ∂μ' = 0 := by
        let Q' := orthoLaguerrePolyMulti α' k'
        let g : ℝ → ℝ := fun x₀ ↦ ∫ x', Q' x' * F (x₀, x') ∂μ'
        have hQ'_mem : MemLp Q' 2 μ' := memLp_orthoLaguerrePolyMulti hα' k'
        have hg_meas : AEStronglyMeasurable g μ₀ := by
          have hm : AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ Q' p.2 * F p) (μ₀.prod μ') :=
            (hQ'_mem.aestronglyMeasurable.comp_snd).mul hF_mem.aestronglyMeasurable
          exact hm.integral_prod_right'
        have hg_sq_le : ∀ᵐ x₀ ∂μ₀, g x₀ ^ 2 ≤ ∫ x', F (x₀, x') ^ 2 ∂μ' := by
          filter_upwards [hslice_mem] with x₀ hx₀
          let u : Lp ℝ 2 μ' := hQ'_mem.toLp Q'
          let v : Lp ℝ 2 μ' := hx₀.toLp (fun x' ↦ F (x₀, x'))
          have hu_sq : ‖u‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have hae : (fun x' ↦ inner ℝ (u x') (u x')) =ᵐ[μ'] fun x' ↦ Q' x' * Q' x' := by
              filter_upwards [hQ'_mem.coeFn_toLp] with x' hx'; rw [hx', Real.inner_apply]
            rw [integral_congr_ae hae, integral_orthoLaguerrePolyMulti_mul hα' k' k',
              ite_eq_left rfl]
          have hv_sq : ‖v‖ ^ 2 = ∫ x', F (x₀, x') ^ 2 ∂μ' := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have hae : (fun x' ↦ inner ℝ (v x') (v x')) =ᵐ[μ'] fun x' ↦ F (x₀, x') ^ 2 := by
              filter_upwards [hx₀.coeFn_toLp] with x' hx'; rw [hx', Real.inner_apply, sq]
            rw [integral_congr_ae hae]
          have hgin : g x₀ = inner ℝ u v := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hQ'_mem.coeFn_toLp, hx₀.coeFn_toLp] with x' hx₁ hx₂
            rw [hx₁, hx₂, Real.inner_apply]
          rw [hgin, ← hv_sq]
          calc (inner ℝ u v) ^ 2
              = |inner ℝ u v| ^ 2 := (sq_abs (inner ℝ u v)).symm
            _ ≤ (‖u‖ * ‖v‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
            _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
            _ = ‖v‖ ^ 2 := by rw [hu_sq, one_mul]
        have hF_norm_int : Integrable (fun x₀ ↦ ∫ x', F (x₀, x') ^ 2 ∂μ') μ₀ :=
          hF_sq.integral_prod_left
        have hg_mem : MemLp g 2 μ₀ := by
          rw [memLp_two_iff_integrable_sq hg_meas]
          refine hF_norm_int.mono' (hg_meas.pow 2) ?_
          filter_upwards [hg_sq_le] with x₀ hx₀
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hx₀
        let G : Lp ℝ 2 μ₀ := hg_mem.toLp g
        have hG_orth (k₀ : ℕ) :
            inner ℝ (Polynomial.laguerreHilbertBasis ℝ (r := α 0 + 1)
              (by linarith [hα 0]) one_pos k₀) G = 0 := by
          rw [L2.inner_def]
          have hae1 : (fun x₀ ↦ inner ℝ
              (Polynomial.laguerreHilbertBasis ℝ (r := α 0 + 1)
                (by linarith [hα 0]) one_pos k₀ x₀) (G x₀))
              =ᵐ[μ₀]
              fun x₀ ↦ (Polynomial.orthonormalLaguerrePoly (α 0 + 1) 1 k₀).eval x₀ * g x₀ := by
            filter_upwards [Polynomial.coeFn_laguerreHilbertBasis ℝ (r := α 0 + 1)
                (by linarith [hα 0]) one_pos k₀,
              hg_mem.coeFn_toLp] with x₀ h1 h2
            rw [h1, h2, Real.inner_apply]
            rfl
          rw [integral_congr_ae hae1]
          let k : Fin (d + 1) → ℕ := Fin.cons k₀ k'
          have hcons : ∀ x₀ x',
              orthoLaguerrePolyMulti α k (e (x₀, x')) =
                (Polynomial.orthonormalLaguerrePoly (α 0 + 1) 1 k₀).eval x₀ * Q' x' := by
            intro x₀ x'
            simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
              Equiv.coe_fn_mk, orthoLaguerrePolyMulti_def, Fin.prod_univ_succ,
              Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
            rfl
          have hQ0 : MemLp (fun p : ℝ × (Fin d → ℝ) ↦
              (Polynomial.orthonormalLaguerrePoly (α 0 + 1) 1 k₀).eval p.1 * Q' p.2) 2
              (μ₀.prod μ') := by
            have hcmp := (memLp_orthoLaguerrePolyMulti hα k).comp_measurePreserving hmp
            exact MemLp.ae_eq (.of_forall fun p ↦ hcons p.1 p.2) hcmp
          have hprod_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
              (Polynomial.orthonormalLaguerrePoly (α 0 + 1) 1 k₀).eval p.1 *
                (Q' p.2 * F p)) (μ₀.prod μ') := by
            have := hQ0.integrable_mul hF_mem
            exact this.congr (.of_forall fun p ↦ by simp only [Pi.mul_apply]; ring)
          have hint_eq : ∫ x₀, (Polynomial.orthonormalLaguerrePoly (α 0 + 1) 1 k₀).eval x₀ *
                g x₀ ∂μ₀ =
              ∫ p : ℝ × (Fin d → ℝ),
                orthoLaguerrePolyMulti α k (e p) * F p ∂(μ₀.prod μ') := by
            calc ∫ x₀, (Polynomial.orthonormalLaguerrePoly (α 0 + 1) 1 k₀).eval x₀ *
                    (∫ x', Q' x' * F (x₀, x') ∂μ') ∂μ₀
                = ∫ x₀, ∫ x', (Polynomial.orthonormalLaguerrePoly (α 0 + 1) 1 k₀).eval x₀ *
                    (Q' x' * F (x₀, x')) ∂μ' ∂μ₀ := by
                  refine integral_congr_ae (.of_forall fun x₀ ↦ ?_)
                  dsimp only
                  rw [integral_const_mul]
              _ = ∫ p : ℝ × (Fin d → ℝ),
                    (Polynomial.orthonormalLaguerrePoly (α 0 + 1) 1 k₀).eval p.1 *
                      (Q' p.2 * F p) ∂(μ₀.prod μ') := (integral_prod _ hprod_int).symm
              _ = ∫ p : ℝ × (Fin d → ℝ),
                    orthoLaguerrePolyMulti α k (e p) * F p ∂(μ₀.prod μ') := by
                  refine integral_congr_ae (.of_forall fun p ↦ ?_)
                  dsimp only
                  rw [hcons p.1 p.2]; ring
          rw [hint_eq]
          change ∫ p, (fun x ↦ orthoLaguerrePolyMulti α k x * f x) (e p) ∂(μ₀.prod μ') = 0
          rw [hmp.integral_comp' (fun x ↦ orthoLaguerrePolyMulti α k x * f x)]
          exact horth k
        have hG0 : G = 0 := by
          have hrepr : (Polynomial.laguerreHilbertBasis ℝ (r := α 0 + 1)
              (by linarith [hα 0]) one_pos).repr G = 0 := by
            ext k₀
            rw [HilbertBasis.repr_apply_apply, hG_orth k₀]
            rfl
          exact (Polynomial.laguerreHilbertBasis ℝ (r := α 0 + 1)
            (by linarith [hα 0]) one_pos).repr.injective (by simp [hrepr])
        have hGae : (G : ℝ → ℝ) =ᵐ[μ₀] 0 := by rw [hG0]; exact Lp.coeFn_zero ℝ 2 μ₀
        exact hg_mem.coeFn_toLp.symm.trans hGae
      have hae_all : ∀ᵐ x₀ ∂μ₀, MemLp (fun x' : Fin d → ℝ ↦ F (x₀, x')) 2 μ' ∧
          ∀ k' : Fin d → ℕ, ∫ x', orthoLaguerrePolyMulti α' k' x' * F (x₀, x') ∂μ' = 0 :=
        hslice_mem.and (ae_all_iff.mpr hslice_orth)
      have hae_slice : ∀ᵐ x₀ ∂μ₀, ∀ᵐ x' ∂μ', F (x₀, x') = 0 := by
        filter_upwards [hae_all] with x₀ ⟨hm, ho⟩
        exact ae_zero_of_ortho_all d α' hα' hm ho
      have hae_slice_mk : ∀ᵐ x₀ ∂μ₀, ∀ᵐ x' ∂μ', Fmk (x₀, x') = 0 := by
        filter_upwards [hae_slice, Measure.ae_ae_of_ae_prod hFFmk] with x₀ h0 hmk
        filter_upwards [h0, hmk] with x' hx0 hxmk
        rw [← hxmk, hx0]
      have hae_prod_mk : ∀ᵐ p ∂(μ₀.prod μ'), Fmk p = 0 :=
        (Measure.ae_prod_iff_ae_ae (hFmk_str.measurable (measurableSet_singleton 0))).mpr
          hae_slice_mk
      have hae_prod : ∀ᵐ p ∂(μ₀.prod μ'), F p = 0 :=
        hFFmk.trans hae_prod_mk
      let fmk := hf.aestronglyMeasurable.mk f
      have hfmk_str : StronglyMeasurable fmk := hf.aestronglyMeasurable.stronglyMeasurable_mk
      have hffmk : f =ᵐ[laguerreMeasureMulti α] fmk := hf.aestronglyMeasurable.ae_eq_mk
      have hfmk_comp : (fun p ↦ fmk (e p)) =ᵐ[μ₀.prod μ'] 0 := by
        have hcomp := hmp.quasiMeasurePreserving.ae hffmk
        filter_upwards [hae_prod, hcomp] with p hp hc
        rw [← hc]; exact hp
      have hae_fmk : ∀ᵐ x ∂laguerreMeasureMulti α, fmk x = 0 := by
        rw [← hmp.map_eq]
        exact (ae_map_iff hmp.measurable.aemeasurable
          (hfmk_str.measurable (measurableSet_singleton 0))).mpr hfmk_comp
      exact hffmk.trans hae_fmk

private lemma orthogonal_span_range_orthoLaguerreLpMulti_eq_bot {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) :
    (Submodule.span ℝ (Set.range (orthoLaguerreLpMulti hα)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ k : Fin d → ℕ,
      ∫ x, orthoLaguerrePolyMulti α k x * f x ∂laguerreMeasureMulti α = 0 := by
    intro k
    have h0 := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self k)) hf
    rw [L2.inner_def] at h0
    have hae : (fun x ↦ inner ℝ (orthoLaguerreLpMulti hα k x) (f x)) =ᵐ[laguerreMeasureMulti α]
        fun x ↦ orthoLaguerrePolyMulti α k x * f x := by
      filter_upwards [coeFn_orthoLaguerreLpMulti hα k] with x hx
      rw [hx, Real.inner_apply]
    rwa [integral_congr_ae hae] at h0
  have hae0 : (f : (Fin d → ℝ) → ℝ) =ᵐ[laguerreMeasureMulti α] 0 :=
    ae_zero_of_ortho_all d α hα (Lp.memLp f) horth
  exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- **Complete orthonormal Hilbert basis of `L²(laguerreMeasureMulti α)`** formed by the
tensor-product Laguerre polynomials `orthoLaguerrePolyMulti α k` for `∀ i, -1 < α i`. -/
def orthoLaguerreHilbertBasisMulti {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, -1 < α i) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (laguerreMeasureMulti α)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_orthoLaguerreLpMulti hα)
    (orthogonal_span_range_orthoLaguerreLpMulti_eq_bot hα)

/-- Element-level characterization of `orthoLaguerreHilbertBasisMulti`. -/
theorem coeFn_orthoLaguerreHilbertBasisMulti {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (k : Fin d → ℕ) :
    ⇑(orthoLaguerreHilbertBasisMulti α hα k) =ᵐ[laguerreMeasureMulti α]
      orthoLaguerrePolyMulti α k := by
  have h : orthoLaguerreHilbertBasisMulti α hα k = orthoLaguerreLpMulti hα k := by
    rw [orthoLaguerreHilbertBasisMulti, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [h]
  exact coeFn_orthoLaguerreLpMulti hα k

/-- Inner product against `orthoLaguerreHilbertBasisMulti α hα k` as a `μ_α`-integral. -/
theorem inner_orthoLaguerreHilbertBasisMulti_eq_integral {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (f : Lp ℝ 2 (laguerreMeasureMulti α)) (k : Fin d → ℕ) :
    inner ℝ (orthoLaguerreHilbertBasisMulti α hα k) f =
      ∫ x, orthoLaguerrePolyMulti α k x * f x ∂laguerreMeasureMulti α := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_orthoLaguerreHilbertBasisMulti hα k] with x hx
  rw [hx, Real.inner_apply]

/-! ### 3. One-Sided 1/2-Stable Subordinator Measure and Density -/

/-- The one-sided 1/2-stable subordinator measure `μ_t^{(1/2)}` on `(0, ∞)`, realized as
`TauCeti.Probability.levyMeasure 0 (t ^ 2 / 2)`. -/
def subordinatorMeasure (t : ℝ) : Measure ℝ :=
  TauCeti.Probability.levyMeasure 0 (t ^ 2 / 2)

/-- Definitional unfolding of `subordinatorMeasure`. -/
theorem subordinatorMeasure_def (t : ℝ) :
    subordinatorMeasure t = TauCeti.Probability.levyMeasure 0 (t ^ 2 / 2) := by
  rfl

/-- The one-sided 1/2-stable subordinator density
`g(t, s) = (t / (2 √π)) * s^{-3/2} * exp (-t^2 / (4s))` for `t, s > 0` (`main.tex:229`). -/
def subordinatorDensity (t s : ℝ) : ℝ :=
  TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s

/-- Definitional unfolding of `subordinatorDensity`. -/
theorem subordinatorDensity_def (t s : ℝ) :
    subordinatorDensity t s = TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s := by
  rfl

/-- Closed-form formula for `subordinatorDensity t s` when `0 < t` and `0 < s`. -/
theorem subordinatorDensity_eq_of_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    subordinatorDensity t s =
      t / (2 * Real.sqrt Real.pi) * s ^ (-(3 / 2 : ℝ)) * Real.exp (-t ^ 2 / (4 * s)) := by
  rw [subordinatorDensity_def, TauCeti.Probability.levyPDFReal_of_lt hs]
  have h1 : Real.sqrt (t ^ 2 / 2 / (2 * Real.pi)) = t / (2 * Real.sqrt Real.pi) := by
    rw [div_div, show 2 * (2 * Real.pi) = 4 * Real.pi by ring,
      Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.le,
      show 4 * Real.pi = 2 ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2 : s - 0 = s := sub_zero s
  have h3 : -(t ^ 2 / 2) / (2 * s) = -t ^ 2 / (4 * s) := by ring
  rw [h1, h2, h3]

/-- Nonnegativity of `subordinatorDensity t s`. -/
theorem subordinatorDensity_nonneg (t s : ℝ) : 0 ≤ subordinatorDensity t s :=
  TauCeti.Probability.levyPDFReal_nonneg _ _ _

/-- Strict positivity of `subordinatorDensity t s` for `0 < t` and `0 < s`. -/
theorem subordinatorDensity_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 < subordinatorDensity t s := by
  rw [subordinatorDensity_eq_of_pos ht hs]
  positivity

/-- Measurability of `subordinatorDensity t`. -/
@[fun_prop]
theorem measurable_subordinatorDensity (t : ℝ) : Measurable (subordinatorDensity t) :=
  TauCeti.Probability.measurable_levyPDFReal 0 (t ^ 2 / 2)

/-- `subordinatorMeasure t` is a probability measure for `0 < t`. -/
theorem isProbabilityMeasure_subordinatorMeasure {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (subordinatorMeasure t) :=
  TauCeti.Probability.isProbabilityMeasure_levyMeasure (by positivity) 0

/-- `subordinatorMeasure t` is almost everywhere supported on `(0, ∞)`. -/
theorem ae_pos_subordinatorMeasure (t : ℝ) : ∀ᵐ s ∂subordinatorMeasure t, 0 < s :=
  TauCeti.Probability.ae_lt_levyMeasure 0 (t ^ 2 / 2)

/-- Normalization of `subordinatorDensity t` on `(0, ∞)` for `0 < t`. -/
theorem integral_subordinatorDensity_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s = 1 := by
  have h1 : ∫ s : ℝ, subordinatorDensity t s = 1 :=
    TauCeti.Probability.integral_levyPDFReal_eq_one (by positivity) 0
  rw [← h1, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  by_cases hs : 0 < s
  · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hs)]
  · simp [Set.indicator_of_notMem (show s ∉ Set.Ioi 0 by simpa using hs),
      subordinatorDensity_def, TauCeti.Probability.levyPDFReal_of_le (not_lt.mp hs)]

/-- Integral against `subordinatorMeasure t` on `(0, ∞)` against `subordinatorDensity t`. -/
theorem integral_subordinatorMeasure_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) (f : ℝ → E) :
    ∫ s, f s ∂subordinatorMeasure t =
      ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s • f s := by
  rw [subordinatorMeasure_def, TauCeti.Probability.levyMeasure_eq_withDensity,
    funext (TauCeti.Probability.levyPDF_eq_ofReal 0 (t ^ 2 / 2)),
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_levyPDFReal 0 (t ^ 2 / 2)).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  by_cases hs : 0 < s
  · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hs), subordinatorDensity_def,
      ENNReal.toReal_ofReal (TauCeti.Probability.levyPDFReal_nonneg _ _ _)]
  · simp [Set.indicator_of_notMem (show s ∉ Set.Ioi 0 by simpa using hs),
      TauCeti.Probability.levyPDFReal_of_le (not_lt.mp hs)]

/-- Integrability against `subordinatorMeasure t` transferred to `Ioi 0`. -/
theorem integrable_subordinatorMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) {f : ℝ → E} :
    Integrable f (subordinatorMeasure t) ↔
      IntegrableOn (fun s ↦ subordinatorDensity t s • f s) (Set.Ioi 0) := by
  rw [subordinatorMeasure_def, TauCeti.Probability.levyMeasure_eq_withDensity,
    funext (TauCeti.Probability.levyPDF_eq_ofReal 0 (t ^ 2 / 2)),
    integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_levyPDFReal 0 (t ^ 2 / 2)).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun s : ℝ ↦
        (ENNReal.ofReal (TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s)).toReal • f s) =
      (Set.Ioi (0 : ℝ)).indicator (fun s ↦ subordinatorDensity t s • f s) := by
    ext s
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
        ENNReal.toReal_ofReal (TauCeti.Probability.levyPDFReal_nonneg _ _ _),
        subordinatorDensity_def]
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi 0 by simpa using hs),
        TauCeti.Probability.levyPDFReal_of_le (not_lt.mp hs)]
      simp
  rw [heq, integrable_indicator_iff measurableSet_Ioi]

/-- **Laplace transform of the 1/2-stable density**: for `0 < t` and `0 ≤ a`,
`∫_0^∞ g(t, s) exp (-a * s) ds = exp (-t √a)`. -/
theorem integral_subordinatorDensity_mul_exp {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * Real.exp (-a * s) =
      Real.exp (-t * Real.sqrt a) := by
  have hmgf := TauCeti.Probability.mgf_id_levyMeasure (c := t ^ 2 / 2) (by positivity) 0
    (t := -a) (neg_nonpos.mpr ha)
  rw [mgf, ← subordinatorMeasure_def, integral_subordinatorMeasure_eq_setIntegral] at hmgf
  simp only [id_eq, smul_eq_mul, zero_mul, zero_sub] at hmgf
  have hsqrt : Real.sqrt (-2 * (t ^ 2 / 2) * -a) = t * Real.sqrt a := by
    rw [show -2 * (t ^ 2 / 2) * -a = t ^ 2 * a by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [hsqrt] at hmgf
  simpa only [← neg_mul] using hmgf

private lemma csqrt_of_nonneg_mul_eq {t : ℝ} (ht : 0 < t) (w : ℂ) :
    Complex.sqrt ((t : ℂ) ^ 2 * w) = (t : ℂ) * Complex.sqrt w := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite]
  have hsq : ((t : ℂ) ^ 2 * w) = ((t ^ 2 : ℝ) : ℂ) * w := by push_cast; rfl
  have hnorm : ‖(t : ℂ) ^ 2 * w‖ = t ^ 2 * ‖w‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hre : ((t : ℂ) ^ 2 * w).re = t ^ 2 * w.re := by rw [hsq, Complex.re_ofReal_mul]
  have him : ((t : ℂ) ^ 2 * w).im = t ^ 2 * w.im := by rw [hsq, Complex.im_ofReal_mul]
  have hplus : Real.sqrt ((t ^ 2 * ‖w‖ + t ^ 2 * w.re) / 2) =
      t * Real.sqrt ((‖w‖ + w.re) / 2) := by
    rw [show (t ^ 2 * ‖w‖ + t ^ 2 * w.re) / 2 = t ^ 2 * ((‖w‖ + w.re) / 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hminus : Real.sqrt ((t ^ 2 * ‖w‖ - t ^ 2 * w.re) / 2) =
      t * Real.sqrt ((‖w‖ - w.re) / 2) := by
    rw [show (t ^ 2 * ‖w‖ - t ^ 2 * w.re) / 2 = t ^ 2 * ((‖w‖ - w.re) / 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have him_iff : (0 ≤ t ^ 2 * w.im) ↔ (0 ≤ w.im) :=
    mul_nonneg_iff_of_pos_left (sq_pos_of_pos ht)
  rw [hnorm, hre, him, hplus, hminus]
  simp only [him_iff]
  push_cast
  ring

/-- **Convolution semigroup law for the 1/2-stable subordinator**:
for `0 < s` and `0 < t`,
`subordinatorMeasure s ∗ subordinatorMeasure t = subordinatorMeasure (s + t)`. -/
theorem subordinatorMeasure_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    subordinatorMeasure s ∗ subordinatorMeasure t = subordinatorMeasure (s + t) := by
  have _ := isProbabilityMeasure_subordinatorMeasure hs
  have _ := isProbabilityMeasure_subordinatorMeasure ht
  have _ := isProbabilityMeasure_subordinatorMeasure (add_pos hs ht)
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_conv, subordinatorMeasure_def, subordinatorMeasure_def, subordinatorMeasure_def,
    TauCeti.Probability.charFun_levyMeasure (by positivity),
    TauCeti.Probability.charFun_levyMeasure (by positivity),
    TauCeti.Probability.charFun_levyMeasure (by positivity)]
  simp only [zero_mul, Complex.ofReal_zero, zero_sub]
  rw [← Complex.exp_add]
  congr 1
  have harg (r : ℝ) : -2 * Complex.I * (((r ^ 2 / 2 : ℝ) : ℂ)) * (u : ℂ) =
      (r : ℂ) ^ 2 * (-Complex.I * (u : ℂ)) := by push_cast; ring
  rw [harg s, harg t, harg (s + t),
    csqrt_of_nonneg_mul_eq hs, csqrt_of_nonneg_mul_eq ht,
    csqrt_of_nonneg_mul_eq (add_pos hs ht)]
  push_cast
  ring

private def subordProfile (u : ℝ) : ℝ :=
  u * Real.exp (-u ^ 2 / 4)

private lemma contDiff_subordProfile : ContDiff ℝ ⊤ subordProfile := by
  unfold subordProfile
  fun_prop

private lemma exists_poly_iteratedDeriv_subordProfile (k : ℕ) :
    ∃ P : Polynomial ℝ, ∀ u : ℝ,
      iteratedDeriv k subordProfile u = P.eval u * Real.exp (-u ^ 2 / 4) := by
  induction k with
  | zero =>
    refine ⟨Polynomial.X, fun u ↦ by simp [subordProfile]⟩
  | succ k ih =>
    rcases ih with ⟨P, hP⟩
    let Q := P.derivative - Polynomial.C (1 / 2 : ℝ) * Polynomial.X * P
    refine ⟨Q, fun u ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k subordProfile = fun v ↦ P.eval v * Real.exp (-v ^ 2 / 4) :=
      funext hP
    have hderiv : HasDerivAt (fun v : ℝ ↦ P.eval v * Real.exp (-v ^ 2 / 4))
        (Q.eval u * Real.exp (-u ^ 2 / 4)) u := by
      have hp := Polynomial.hasDerivAt P u
      have he1 : HasDerivAt (fun v : ℝ ↦ -v ^ 2 / 4) (-(u / 2)) u := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_pow 2 u).neg.div_const 4).congr_deriv (by ring)
      have he := he1.exp
      convert hp.mul he using 1
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hfun, hderiv.deriv]

private lemma exists_poly_exp_bound (P : Polynomial ℝ) :
    ∃ M > 0, ∀ u : ℝ, |P.eval u| * Real.exp (-u ^ 2 / 4) ≤ M * Real.exp (-u ^ 2 / 8) := by
  let M : ℝ := 1 + ∑ i ∈ Finset.range (P.natDegree + 1),
    |P.coeff i| * (1 + (i ! : ℝ) * (8 : ℝ) ^ i)
  have hM : 0 < M := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
        |P.coeff i| * (1 + (i ! : ℝ) * (8 : ℝ) ^ i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (by positivity)
    linarith
  refine ⟨M, hM, fun u ↦ ?_⟩
  have hsplit : Real.exp (-u ^ 2 / 4) = Real.exp (-u ^ 2 / 8) * Real.exp (-u ^ 2 / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow (i : ℕ) : |u| ^ i * Real.exp (-u ^ 2 / 8) ≤ 1 + (i ! : ℝ) * (8 : ℝ) ^ i := by
    have h1 : (u ^ 2 / 8) ^ i / (i ! : ℝ) ≤ Real.exp (u ^ 2 / 8) :=
      Real.pow_div_factorial_le_exp (u ^ 2 / 8) (by positivity) i
    have hfac : 0 < (i ! : ℝ) := Nat.cast_pos.mpr i.factorial_pos
    have h1' : (u ^ 2 / 8) ^ i ≤ (i ! : ℝ) * Real.exp (u ^ 2 / 8) :=
      (div_le_iff₀ hfac).mp h1 |>.trans_eq (mul_comm _ _)
    have h2 : (u ^ 2) ^ i ≤ (i ! : ℝ) * (8 : ℝ) ^ i * Real.exp (u ^ 2 / 8) := by
      have hmul := mul_le_mul_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ i)
      rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)] at hmul
      nlinarith [hmul]
    have h3 : |u| ^ i ≤ 1 + (u ^ 2) ^ i := by
      rcases le_total |u| 1 with hu | hu
      · linarith [pow_le_one₀ (abs_nonneg u) hu (n := i),
          pow_nonneg (sq_nonneg u) i]
      · have hsq : |u| ^ i ≤ (|u| ^ i) ^ 2 := by
          have hpow1 : 1 ≤ |u| ^ i := one_le_pow₀ hu
          nlinarith
        have hpow_sq : (|u| ^ i) ^ 2 = (u ^ 2) ^ i := by
          rw [← pow_mul, mul_comm i 2, pow_mul, sq_abs]
        linarith [hsq, hpow_sq]
    have hexp_ge : 1 ≤ Real.exp (u ^ 2 / 8) := Real.one_le_exp (by positivity)
    have h4 : |u| ^ i ≤ (1 + (i ! : ℝ) * (8 : ℝ) ^ i) * Real.exp (u ^ 2 / 8) := by
      nlinarith [h2, h3, hexp_ge]
    calc |u| ^ i * Real.exp (-u ^ 2 / 8)
        ≤ ((1 + (i ! : ℝ) * (8 : ℝ) ^ i) * Real.exp (u ^ 2 / 8)) * Real.exp (-u ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = 1 + (i ! : ℝ) * (8 : ℝ) ^ i := by
          rw [mul_assoc, ← Real.exp_add, show u ^ 2 / 8 + -u ^ 2 / 8 = 0 by ring,
            Real.exp_zero, mul_one]
  calc |P.eval u| * Real.exp (-u ^ 2 / 4)
      = (|P.eval u| * Real.exp (-u ^ 2 / 8)) * Real.exp (-u ^ 2 / 8) := by
        rw [hsplit]; ring
    _ ≤ M * Real.exp (-u ^ 2 / 8) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [Polynomial.eval_eq_sum_range]
        have htri : |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * u ^ i| ≤
            ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * |u| ^ i := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_pow]
        calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * u ^ i| * Real.exp (-u ^ 2 / 8)
            ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * |u| ^ i) *
                Real.exp (-u ^ 2 / 8) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = ∑ i ∈ Finset.range (P.natDegree + 1),
                |P.coeff i| * (|u| ^ i * Real.exp (-u ^ 2 / 8)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
                |P.coeff i| * (1 + (i ! : ℝ) * (8 : ℝ) ^ i) := by
              refine Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hpow i) (abs_nonneg _)
          _ ≤ M := by dsimp only [M]; linarith

private def subordSmooth (s t : ℝ) : ℝ :=
  (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) * Real.sqrt s * subordProfile (t / Real.sqrt s)

private lemma subordSmooth_eq_subordinatorDensity {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    subordSmooth s t = subordinatorDensity t s := by
  rw [subordinatorDensity_eq_of_pos ht hs, subordSmooth, subordProfile]
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hpow : -(t / Real.sqrt s) ^ 2 / 4 = -t ^ 2 / (4 * s) := by
    rw [div_pow, Real.sq_sqrt hs.le]
    field_simp [hs.ne']
  rw [hpow]
  field_simp [hsq]

private lemma contDiff_subordSmooth {s : ℝ} : ContDiff ℝ ⊤ (subordSmooth s) := by
  unfold subordSmooth
  exact ContDiff.mul contDiff_const (contDiff_subordProfile.comp (contDiff_id.div_const _))

private lemma rpow_factor_subordSmooth {s : ℝ} (hs : 0 < s) (k : ℕ) :
    s ^ (-(3 / 2 : ℝ)) * Real.sqrt s * (Real.sqrt s)⁻¹ ^ k =
      s ^ (-((k : ℝ) / 2 + 1)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, ← Real.rpow_natCast (s ^ (-(1 / 2 : ℝ))) k,
    ← Real.rpow_mul hs.le, ← Real.rpow_add hs, ← Real.rpow_add hs]
  congr 1
  ring

/-- Smoothness of `t ↦ subordinatorDensity t s` on `(0, ∞)` for fixed `0 < s`. -/
theorem contDiffOn_subordinatorDensity_left {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ⊤ (fun t ↦ subordinatorDensity t s) (Set.Ioi 0) :=
  (contDiff_subordSmooth.contDiffOn).congr fun _ ht ↦
    (subordSmooth_eq_subordinatorDensity ht hs).symm

/-- Exact scaling formula for `∂_t^k g(t, s)` (`0 < t`, `0 < s`). -/
theorem exists_poly_iteratedDeriv_subordinatorDensity (k : ℕ) :
    ∃ P : Polynomial ℝ, ∀ {t s : ℝ}, 0 < t → 0 < s →
      iteratedDeriv k (fun u ↦ subordinatorDensity u s) t =
        (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-((k : ℝ) / 2 + 1)) *
          P.eval (t / Real.sqrt s) * Real.exp (-t ^ 2 / (4 * s)) := by
  obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_subordProfile k
  refine ⟨P, fun {t s} ht hs ↦ ?_⟩
  have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
  have heq : (fun u ↦ subordinatorDensity u s) =ᶠ[𝓝 t] subordSmooth s := by
    filter_upwards [hnhds] with u hu
    exact (subordSmooth_eq_subordinatorDensity hu hs).symm
  rw [heq.iteratedDeriv_eq]
  have hsm : subordSmooth s =
      fun u ↦ ((2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) * Real.sqrt s) *
        subordProfile ((Real.sqrt s)⁻¹ * u) := by
    ext u
    simp only [subordSmooth, div_eq_inv_mul]
  rw [hsm, iteratedDeriv_const_mul_field
      (f := fun u ↦ subordProfile ((Real.sqrt s)⁻¹ * u)),
    iteratedDeriv_comp_const_mul (contDiff_subordProfile.of_le (by simp))]
  dsimp only
  rw [hP ((Real.sqrt s)⁻¹ * t),
    show t / Real.sqrt s = (Real.sqrt s)⁻¹ * t by rw [div_eq_inv_mul, mul_comm]]
  have hpow : -((Real.sqrt s)⁻¹ * t) ^ 2 / 4 = -t ^ 2 / (4 * s) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hs.le]
    field_simp [hs.ne']
  have hfac : (2 * Real.sqrt Real.pi)⁻¹ *
      (s ^ (-(3 / 2 : ℝ)) * Real.sqrt s * (Real.sqrt s)⁻¹ ^ k) =
      (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-((k : ℝ) / 2 + 1)) := by
    rw [rpow_factor_subordSmooth hs k]
  rw [hpow]
  calc (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) * Real.sqrt s *
        ((Real.sqrt s)⁻¹ ^ k * (P.eval ((Real.sqrt s)⁻¹ * t) * Real.exp (-t ^ 2 / (4 * s))))
      = ((2 * Real.sqrt Real.pi)⁻¹ *
          (s ^ (-(3 / 2 : ℝ)) * Real.sqrt s * (Real.sqrt s)⁻¹ ^ k)) *
          P.eval ((Real.sqrt s)⁻¹ * t) * Real.exp (-t ^ 2 / (4 * s)) := by ring
    _ = _ := by rw [hfac]

/-- **Pointwise Gaussian bound on `∂_t^k g(t, s)`** for all `k : ℕ`, `0 < t`, `0 < s`:
`|∂_t^k g(t, s)| ≤ C_k * s^{-(k/2 + 1)} * exp (-t^2 / (8 * s))`. -/
theorem exists_bound_iteratedDeriv_subordinatorDensity (k : ℕ) :
    ∃ C > 0, ∀ {t s : ℝ}, 0 < t → 0 < s →
      |iteratedDeriv k (fun u ↦ subordinatorDensity u s) t| ≤
        C * s ^ (-((k : ℝ) / 2 + 1)) * Real.exp (-t ^ 2 / (8 * s)) := by
  obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_subordinatorDensity k
  obtain ⟨M, hM, hPM⟩ := exists_poly_exp_bound P
  refine ⟨(2 * Real.sqrt Real.pi)⁻¹ * M, by positivity, fun {t s} ht hs ↦ ?_⟩
  rw [hP ht hs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < (2 * Real.sqrt Real.pi)⁻¹),
    abs_of_pos (Real.rpow_pos_of_pos hs _),
    abs_of_pos (Real.exp_pos _)]
  have harg : -t ^ 2 / (4 * s) = -(t / Real.sqrt s) ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt hs.le]
    field_simp [hs.ne']
  have harg8 : -(t / Real.sqrt s) ^ 2 / 8 = -t ^ 2 / (8 * s) := by
    rw [div_pow, Real.sq_sqrt hs.le]
    field_simp [hs.ne']
  have hbd := hPM (t / Real.sqrt s)
  rw [← harg, harg8] at hbd
  calc (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-((k : ℝ) / 2 + 1)) *
        |P.eval (t / Real.sqrt s)| * Real.exp (-t ^ 2 / (4 * s))
      = ((2 * Real.sqrt Real.pi)⁻¹ * s ^ (-((k : ℝ) / 2 + 1))) *
          (|P.eval (t / Real.sqrt s)| * Real.exp (-t ^ 2 / (4 * s))) := by ring
    _ ≤ ((2 * Real.sqrt Real.pi)⁻¹ * s ^ (-((k : ℝ) / 2 + 1))) *
          (M * Real.exp (-t ^ 2 / (8 * s))) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ((2 * Real.sqrt Real.pi)⁻¹ * M) * s ^ (-((k : ℝ) / 2 + 1)) *
          Real.exp (-t ^ 2 / (8 * s)) := by ring

/-- **`L^1((0, ∞))` scaling bound for `∂_t^k g(t, s)`** (`main.tex:349-372`):
for every `k ≥ 1`, there exists `C > 0` such that
`∫_0^∞ |∂_t^k g(t, s)| ds ≤ C / t^k` for all `t > 0`. -/
theorem exists_bound_integral_abs_iteratedDeriv_subordinatorDensity {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      IntegrableOn (fun s ↦ iteratedDeriv k (fun u ↦ subordinatorDensity u s) t)
        (Set.Ioi 0) ∧
      ∫ s in Set.Ioi (0 : ℝ), |iteratedDeriv k (fun u ↦ subordinatorDensity u s) t| ≤
        C / t ^ k := by
  obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_subordinatorDensity k
  obtain ⟨M, hM, hbd⟩ := exists_bound_iteratedDeriv_subordinatorDensity k
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  refine ⟨M * (8 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2),
    mul_pos (mul_pos hM (by positivity)) (Real.Gamma_pos_of_pos hk_pos), fun {t} ht ↦ ?_⟩
  have hdom_int : IntegrableOn
      (fun s : ℝ ↦ M * (s ^ (-((k : ℝ) / 2 + 1)) * Real.exp (-(t ^ 2 / 8 / s))))
      (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi hk_pos
      (by positivity : 0 < t ^ 2 / 8)).const_mul M
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ iteratedDeriv k (fun u ↦ subordinatorDensity u s) t)
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn
        (fun s : ℝ ↦ (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-((k : ℝ) / 2 + 1)) *
          P.eval (t / Real.sqrt s) * Real.exp (-t ^ 2 / (4 * s))) (Set.Ioi 0) := by
      intro s hs
      have hs0 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
      have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      refine (((ContinuousAt.mul (ContinuousAt.mul continuousAt_const
        (ContinuousAt.rpow_const continuousAt_id (Or.inl hs0)))
        (P.continuous.continuousAt.comp (continuousAt_const.div continuousAt_id.sqrt hsq))).mul
        (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
            (mul_ne_zero (by norm_num) hs0))))).continuousWithinAt
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hP ht hs).symm)
  have hint_main : IntegrableOn
      (fun s ↦ iteratedDeriv k (fun u ↦ subordinatorDensity u s) t) (Set.Ioi 0) := by
    refine hdom_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]
    have h1 := hbd ht hs
    have hexp : -t ^ 2 / (8 * s) = -(t ^ 2 / 8 / s) := by ring
    rw [hexp] at h1
    linarith [h1]
  refine ⟨hint_main, ?_⟩
  have hval := TauCeti.integral_rpow_mul_exp_neg_div_Ioi hk_pos (by positivity : 0 < t ^ 2 / 8)
  have hrhs : (1 / (t ^ 2 / 8)) ^ ((k : ℝ) / 2) = (8 : ℝ) ^ ((k : ℝ) / 2) / t ^ k := by
    rw [one_div_div, div_rpow (by norm_num) (sq_nonneg t), ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht.le, ← Real.rpow_natCast t k]
    congr 2
    ring
  calc ∫ s in Set.Ioi (0 : ℝ), |iteratedDeriv k (fun u ↦ subordinatorDensity u s) t|
      ≤ ∫ s in Set.Ioi (0 : ℝ),
          M * (s ^ (-((k : ℝ) / 2 + 1)) * Real.exp (-(t ^ 2 / 8 / s))) := by
        refine setIntegral_mono_on hint_main.abs hdom_int measurableSet_Ioi fun s hs ↦ ?_
        have h1 := hbd ht hs
        have hexp : -t ^ 2 / (8 * s) = -(t ^ 2 / 8 / s) := by ring
        rw [hexp] at h1
        linarith [h1]
    _ = M * ((8 : ℝ) ^ ((k : ℝ) / 2) / t ^ k * Real.Gamma ((k : ℝ) / 2)) := by
        rw [integral_const_mul, hval, hrhs]
    _ = M * (8 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) / t ^ k := by ring

/-- **Heat equation identity** for the 1/2-stable density:
`∂_t^2 g(t, s) = ∂_s g(t, s)` for `0 < t` and `0 < s`. -/
theorem hasDerivAt_subordinatorDensity_right {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ subordinatorDensity t r)
      (iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t) s := by
  have hnhds_r : (fun r ↦ subordinatorDensity t r) =ᶠ[𝓝 s]
      fun r ↦ (t / (2 * Real.sqrt Real.pi)) * r ^ (-(3 / 2 : ℝ)) * Real.exp (-t ^ 2 / (4 * r)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
    exact subordinatorDensity_eq_of_pos ht hr
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ) - 1)) s :=
    hasDerivAt_rpow_const (Or.inl hs.ne')
  have hexp_arg : HasDerivAt (fun r : ℝ ↦ -t ^ 2 / (4 * r)) (t ^ 2 / (4 * s ^ 2)) s := by
    have := ((hasDerivAt_inv hs.ne').const_mul (-t ^ 2 / 4))
    refine this.congr_of_eventuallyEq (.of_forall fun r ↦ ?_) |>.congr_deriv ?_
    · simp [div_eq_mul_inv]; ring
    · simp; ring
  have hexp := hexp_arg.exp
  have hderiv_s : HasDerivAt
      (fun r : ℝ ↦ (t / (2 * Real.sqrt Real.pi)) * r ^ (-(3 / 2 : ℝ)) * Real.exp (-t ^ 2 / (4 * r)))
      ((t / (2 * Real.sqrt Real.pi)) * (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ))) *
          Real.exp (-t ^ 2 / (4 * s)) +
        (t / (2 * Real.sqrt Real.pi)) * s ^ (-(3 / 2 : ℝ)) *
          ((t ^ 2 / (4 * s ^ 2)) * Real.exp (-t ^ 2 / (4 * s)))) s := by
    have hmul := (hpow.const_mul (t / (2 * Real.sqrt Real.pi))).mul hexp
    refine hmul.congr_deriv ?_
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
    ring
  have h2_t : iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t =
      (t / (2 * Real.sqrt Real.pi)) * (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ))) *
          Real.exp (-t ^ 2 / (4 * s)) +
        (t / (2 * Real.sqrt Real.pi)) * s ^ (-(3 / 2 : ℝ)) *
          ((t ^ 2 / (4 * s ^ 2)) * Real.exp (-t ^ 2 / (4 * s))) := by
    have hnhds_l : (fun u ↦ subordinatorDensity u s) =ᶠ[𝓝 t] subordSmooth s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      exact (subordSmooth_eq_subordinatorDensity hu hs).symm
    rw [hnhds_l.iteratedDeriv_eq]
    have hsm : subordSmooth s =
        fun u ↦ ((2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) * Real.sqrt s) *
          subordProfile ((Real.sqrt s)⁻¹ * u) := by
      ext u
      simp only [subordSmooth, div_eq_inv_mul]
    rw [hsm, iteratedDeriv_const_mul_field
        (f := fun u ↦ subordProfile ((Real.sqrt s)⁻¹ * u)),
      iteratedDeriv_comp_const_mul (contDiff_subordProfile.of_le (by simp))]
    dsimp only
    have hprof1 : deriv subordProfile = fun u : ℝ ↦ (1 - u ^ 2 / 2) * Real.exp (-u ^ 2 / 4) := by
      ext u
      have hd1 : HasDerivAt (fun v : ℝ ↦ v * Real.exp (-v ^ 2 / 4))
          (1 * Real.exp (-u ^ 2 / 4) + u * (-(u / 2) * Real.exp (-u ^ 2 / 4))) u := by
        have he1 : HasDerivAt (fun v : ℝ ↦ -v ^ 2 / 4) (-(u / 2)) u := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_pow 2 u).neg.div_const 4).congr_deriv (by ring)
        exact ((hasDerivAt_id u).mul he1.exp).congr_deriv (by dsimp only [id_eq]; ring)
      rw [show subordProfile = fun v ↦ v * Real.exp (-v ^ 2 / 4) by rfl, hd1.deriv]
      ring
    have hprof2 : iteratedDeriv 2 subordProfile ((Real.sqrt s)⁻¹ * t) =
        (-(3 / 2 : ℝ) * ((Real.sqrt s)⁻¹ * t) + ((Real.sqrt s)⁻¹ * t) ^ 3 / 4) *
          Real.exp (-((Real.sqrt s)⁻¹ * t) ^ 2 / 4) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hprof1]
      set u0 : ℝ := (Real.sqrt s)⁻¹ * t
      have hd2 : HasDerivAt (fun v : ℝ ↦ (1 - v ^ 2 / 2) * Real.exp (-v ^ 2 / 4))
          ((-u0) * Real.exp (-u0 ^ 2 / 4) +
            (1 - u0 ^ 2 / 2) * (-(u0 / 2) * Real.exp (-u0 ^ 2 / 4))) u0 := by
        have hp : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2 / 2) (-u0) u0 := by
          simpa [div_eq_mul_inv] using (((hasDerivAt_pow 2 u0).div_const 2).const_sub 1).congr_deriv
            (by ring)
        have he1 : HasDerivAt (fun v : ℝ ↦ -v ^ 2 / 4) (-(u0 / 2)) u0 := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_pow 2 u0).neg.div_const 4).congr_deriv (by ring)
        exact (hp.mul he1.exp).congr_deriv (by ring)
      rw [hd2.deriv]
      ring
    rw [hprof2]
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have hinv_s : (Real.sqrt s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, hsq]
    have hpow_exp : -((Real.sqrt s)⁻¹ * t) ^ 2 / 4 = -t ^ 2 / (4 * s) := by
      rw [mul_pow, hinv_s]; field_simp [hs.ne']
    have hs52 : s ^ (-(5 / 2 : ℝ)) = s ^ (-(3 / 2 : ℝ)) * s⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; congr 1; norm_num
    rw [hpow_exp, hs52]
    have h2' : (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) * Real.sqrt s *
        ((Real.sqrt s)⁻¹ ^ 2 *
          ((-(3 / 2 : ℝ) * ((Real.sqrt s)⁻¹ * t) + ((Real.sqrt s)⁻¹ * t) ^ 3 / 4) *
          Real.exp (-t ^ 2 / (4 * s)))) =
        (2 * Real.sqrt Real.pi)⁻¹ * (s ^ (-(3 / 2 : ℝ)) * (Real.sqrt s * (Real.sqrt s)⁻¹)) *
          ((Real.sqrt s)⁻¹ ^ 2 *
            (-(3 / 2 : ℝ) * t + ((Real.sqrt s)⁻¹ ^ 2 * t ^ 3) / 4)) *
          Real.exp (-t ^ 2 / (4 * s)) := by
      ring
    have hcancel : Real.sqrt s * (Real.sqrt s)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne'
    rw [h2', hcancel, mul_one, hinv_s]
    field_simp [hs.ne']
  rw [h2_t]
  exact hderiv_s.congr_of_eventuallyEq hnhds_r

end Papers.arxiv_2408_09165

