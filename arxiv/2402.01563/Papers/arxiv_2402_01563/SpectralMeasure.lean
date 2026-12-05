module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2402_01563.Denominator
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Analysis.Bochner.DiscreteGroup
import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Spectral Measure and Spectral Density Relation for Planar Random Fields

Spatial lag operators $L_x$ and $L_y$, operator form of the first-order planar autoregressive
equation, Bochner's spectral measure and Fourier--Stieltjes uniqueness on the half-open
fundamental frequency box $(-1/2, 1/2]^2$, and the Radon--Nikodym and spectral density transfer
relations between a stationary planar field $X$ and its autoregressive residual field $\epsilon$
under standard Lean axioms.

## Main declarations

- `planarShiftX`, `planarShiftY`, `planarShiftX_comm_planarShiftY`, `isPlanarARSol_iff_shift`:
  horizontal and vertical lag operators $L_x, L_y$ and operator form of the planar AR(1)
  equation.
- `IsPlanarStationary.isPositiveDefiniteSub_planarAutocov`: positive definiteness of the
  autocovariance function on $\mathbb{Z}^2$.
- `ext_of_forall_planarFourier_eq`, `ae_eq_of_forall_planarFourier_integral_eq`:
  Fourier--Stieltjes uniqueness for finite measures on $(-1/2, 1/2]^2$ and almost-everywhere
  uniqueness of integrable spectral densities on $[-1/2, 1/2]^2$.
- `exists_unique_planarSpectralMeasure`, `IsPlanarStationary.spectralMeasure`: existence and
  uniqueness of the planar spectral measure on $(-1/2, 1/2]^2$.
- `planarSpectralMeasure_ar_eq_withDensity`, `hasPlanarSpectralDensity_ar_relation`:
  Radon--Nikodym relation $d\lambda_\epsilon = g \, d\lambda_X$ and spectral density relation
  $f_\epsilon = g f_X$ for solutions of the planar AR(1) equation.
- `IsPlanarWhiteNoise.hasPlanarSpectralDensity`, `IsPlanarWhiteNoise.spectralMeasure_eq`:
  constant spectral density $\sigma^2$ and Lebesgue-weighted spectral measure of planar white
  noise.

## Source correspondence

- `\label{eq:defLxLy}`, `\label{eq:difeq1a}`: `planarShiftX`, `planarShiftY`,
  `planarShiftX_comm_planarShiftY`, `isPlanarARSol_iff_shift`.
- `\label{eq:def-sd-1}`, `\label{eq:fepsfX}`: `exists_unique_planarSpectralMeasure`,
  `IsPlanarStationary.spectralMeasure`, `ext_of_forall_planarFourier_eq`,
  `ae_eq_of_forall_planarFourier_integral_eq`, `planarSpectralMeasure_ar_eq_withDensity`,
  `hasPlanarSpectralDensity_ar_relation`, `IsPlanarWhiteNoise.hasPlanarSpectralDensity`,
  `IsPlanarWhiteNoise.spectralMeasure_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Spatial shift operators and operator AR(1) equation -/

/-- Horizontal backward shift operator $(L_x X)_{i,j}(\omega) = X_{i-1, j}(\omega)$ on planar
random fields. -/
def planarShiftX {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) : ℝ :=
  X (p.1 - 1, p.2) ω

lemma planarShiftX_def {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) :
    planarShiftX X = fun p ω ↦ X (p.1 - 1, p.2) ω := by rfl

@[simp, grind =]
lemma planarShiftX_apply {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarShiftX X p ω = X (p.1 - 1, p.2) ω := by rfl

/-- Vertical backward shift operator $(L_y X)_{i,j}(\omega) = X_{i, j-1}(\omega)$ on planar
random fields. -/
def planarShiftY {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) : ℝ :=
  X (p.1, p.2 - 1) ω

lemma planarShiftY_def {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) :
    planarShiftY X = fun p ω ↦ X (p.1, p.2 - 1) ω := by rfl

@[simp, grind =]
lemma planarShiftY_apply {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarShiftY X p ω = X (p.1, p.2 - 1) ω := by rfl

/-- The horizontal and vertical shift operators $L_x$ and $L_y$ commute. -/
theorem planarShiftX_comm_planarShiftY {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) :
    planarShiftX (planarShiftY X) = planarShiftY (planarShiftX X) := by rfl

/-- Equivalence between `IsPlanarARSol` and the shift-operator form
$X - a L_x X - b L_y X - c L_x L_y X = \epsilon$ almost everywhere at each lattice site. -/
theorem isPlanarARSol_iff_shift {Ω : Type*} [MeasurableSpace Ω] {a b c : ℝ}
    {ε X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} :
    IsPlanarARSol a b c ε X P ↔
      ∀ p : ℤ × ℤ, ∀ᵐ ω ∂P,
        X p ω - a * planarShiftX X p ω - b * planarShiftY X p ω -
          c * planarShiftX (planarShiftY X) p ω = ε p ω := by
  rw [isPlanarARSol_iff]
  constructor
  · intro h p
    filter_upwards [h p.1 p.2] with ω hω
    simp only [planarShiftX_apply, planarShiftY_apply]
    linarith
  · intro h i j
    filter_upwards [h (i, j)] with ω hω
    simp only [planarShiftX_apply, planarShiftY_apply] at hω
    linarith

/-! ### Frequency-box measure geometry and positive definiteness -/

/-- Measurability of the half-open fundamental frequency box $(-1/2, 1/2]^2$. -/
@[measurability]
theorem measurableSet_planarFreqBox : MeasurableSet planarFreqBox := by
  rw [planarFreqBox_def]
  exact measurableSet_Ioc.prod measurableSet_Ioc

/-- Lebesgue measure restricted to $[-1/2, 1/2]^2$ coincides with Lebesgue measure restricted to
the half-open box $(-1/2, 1/2]^2$. -/
theorem volume_restrict_Icc_prod_eq_planarFreqBox :
    volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) =
      volume.restrict planarFreqBox := by
  rw [planarFreqBox_def, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    ← Measure.prod_restrict, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-- The fundamental frequency box $(-1/2, 1/2]^2$ has unit two-dimensional Lebesgue measure. -/
@[simp]
theorem volume_planarFreqBox : volume planarFreqBox = 1 := by
  rw [planarFreqBox_def, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc,
    show (1 / 2 : ℝ) - (-1 / 2) = 1 by ring, ENNReal.ofReal_one, mul_one]

private lemma sum_mul_planarAutocov_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) {n : ℕ} (a : Fin n → ℝ) (v : Fin n → ℤ × ℤ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * planarAutocov X P (v i - v j) := by
  have hm : MemLp (fun ω ↦ ∑ i : Fin n, a i * X (v i) ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hX.memLp (v i)).const_mul (a i)
  have hvar : 0 ≤ Var[fun ω ↦ ∑ i : Fin n, a i * X (v i) ω; P] := variance_nonneg _ P
  rw [← covariance_self hm.aemeasurable,
    covariance_fun_sum_fun_sum (fun i ↦ (hX.memLp (v i)).const_mul (a i))
      (fun j ↦ (hX.memLp (v j)).const_mul (a j))] at hvar
  refine hvar.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, hX.cov_eq_planarAutocov]
  ring

/-- The complexified autocovariance function $h \mapsto \gamma_X(h)$ of a wide-sense stationary
planar random field is positive definite on the additive group $\mathbb{Z}^2$. -/
theorem IsPlanarStationary.isPositiveDefiniteSub_planarAutocov {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) :
    TauCeti.IsPositiveDefiniteSub (fun h : ℤ × ℤ ↦ ((planarAutocov X P h : ℝ) : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hsymm (i j : Fin n) :
      planarAutocov X P (v j - v i) = planarAutocov X P (v i - v j) := by
    rw [show v j - v i = -(v i - v j) by abel, hX.planarAutocov_neg]
  have him_zero :
      (∑ i : Fin n, ∑ j : Fin n,
        ((c i).im * (c j).re - (c i).re * (c j).im) * planarAutocov X P (v i - v j)) = 0 := by
    set S := ∑ i : Fin n, ∑ j : Fin n,
      ((c i).im * (c j).re - (c i).re * (c j).im) * planarAutocov X P (v i - v j)
    have hS : S = -S := by
      calc S
          = ∑ j : Fin n, ∑ i : Fin n,
              ((c i).im * (c j).re - (c i).re * (c j).im) * planarAutocov X P (v i - v j) :=
            Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n,
              -(((c i).im * (c j).re - (c i).re * (c j).im) * planarAutocov X P (v i - v j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hsymm j i]
            ring
        _ = -S := by simp [S, Finset.sum_neg_distrib]
    linarith
  have hsum_eq :
      (∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) * ((planarAutocov X P (v i - v j) : ℝ) : ℂ)) =
      (((∑ i : Fin n, ∑ j : Fin n, (c i).re * (c j).re * planarAutocov X P (v i - v j)) +
        ∑ i : Fin n, ∑ j : Fin n, (c i).im * (c j).im * planarAutocov X P (v i - v j) : ℝ) :
        ℂ) := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_im, mul_zero, sub_zero, mul_neg, sub_neg_eq_add,
        add_mul, Finset.sum_add_distrib]
    · simp only [Complex.im_sum, Complex.ofReal_im, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, mul_zero, zero_add]
      rw [← him_zero]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq, Complex.zero_le_real]
  exact add_nonneg (sum_mul_planarAutocov_nonneg hX (fun i ↦ (c i).re) v)
    (sum_mul_planarAutocov_nonneg hX (fun i ↦ (c i).im) v)

/-! ### Pontryagin dual equivalence and Fourier--Stieltjes uniqueness on `planarFreqBox` -/

private noncomputable def circleProdEquivPontryaginDualIntProd :
    Circle × Circle ≃ₜ PontryaginDual (Multiplicative (ℤ × ℤ)) where
  toFun z :=
    (⟨{ toFun := fun g ↦ z.1 ^ g.toAdd.1 * z.2 ^ g.toAdd.2
        map_one' := by simp
        map_mul' := fun g h ↦ by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
          exact mul_mul_mul_comm _ _ _ _ },
      continuous_of_discreteTopology⟩ : Multiplicative (ℤ × ℤ) →ₜ* Circle)
  invFun χ := (χ (Multiplicative.ofAdd (1, 0)), χ (Multiplicative.ofAdd (0, 1)))
  left_inv z := by
    refine Prod.ext ?_ ?_
    · change z.1 ^ (1 : ℤ) * z.2 ^ (0 : ℤ) = z.1
      simp
    · change z.1 ^ (0 : ℤ) * z.2 ^ (1 : ℤ) = z.2
      simp
  right_inv χ := PontryaginDual.ext fun g ↦ by
    have hg :
        g = Multiplicative.ofAdd (1, 0) ^ g.toAdd.1 *
          Multiplicative.ofAdd (0, 1) ^ g.toAdd.2 := by
      apply Multiplicative.toAdd.injective
      simp
    change χ (Multiplicative.ofAdd (1, 0)) ^ g.toAdd.1 *
      χ (Multiplicative.ofAdd (0, 1)) ^ g.toAdd.2 = χ g
    conv_rhs => rw [hg]
    simp [map_mul, map_zpow]
  continuous_toFun :=
    ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
      continuous_prod_of_discrete_right.mpr fun g ↦
        ((continuous_zpow g.toAdd.1).comp continuous_fst).mul
          ((continuous_zpow g.toAdd.2).comp continuous_snd)
  continuous_invFun :=
    (continuous_eval_const (F := Multiplicative (ℤ × ℤ) →ₜ* Circle)
      (Multiplicative.ofAdd (1, 0))).prodMk
      (continuous_eval_const (F := Multiplicative (ℤ × ℤ) →ₜ* Circle)
        (Multiplicative.ofAdd (0, 1)))

private noncomputable def addCircleProdHomeomorphDual :
    AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ≃ₜ PontryaginDual (Multiplicative (ℤ × ℤ)) :=
  ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).prodCongr
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0))).trans
    circleProdEquivPontryaginDualIntProd

private noncomputable def iocMeasurableEquivAddCircle :
    ↥(Set.Ioc (-1 / 2 : ℝ) (1 / 2)) ≃ᵐ AddCircle (1 : ℝ) :=
  have hset : Set.Ioc (-1 / 2 : ℝ) (1 / 2) = Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    congr 1; ring
  ({ toEquiv :=
       { toFun := fun x ↦ ⟨x.1, hset ▸ x.2⟩
         invFun := fun x ↦ ⟨x.1, hset.symm ▸ x.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl }
     measurable_toFun := measurable_id.subtype_map fun _ hx ↦ hset ▸ hx
     measurable_invFun := measurable_id.subtype_map fun _ hx ↦ hset.symm ▸ hx } :
    ↥(Set.Ioc (-1 / 2 : ℝ) (1 / 2)) ≃ᵐ ↥(Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1))).trans
    { toEquiv := (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ)).symm
      measurable_toFun := AddCircle.measurable_mk'.comp measurable_subtype_coe
      measurable_invFun :=
        (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := (-1 / 2 : ℝ))).measurable }

private noncomputable def planarFreqBoxMeasurableEquivAddCircleProd :
    ↥planarFreqBox ≃ᵐ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  (MeasurableEquiv.Set.prod (Set.Ioc (-1 / 2 : ℝ) (1 / 2))
    (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).trans
    (iocMeasurableEquivAddCircle.prodCongr iocMeasurableEquivAddCircle)

private lemma addCircleProdHomeomorphDual_eval (ν : ↥planarFreqBox) (h : ℤ × ℤ) :
    (addCircleProdHomeomorphDual (planarFreqBoxMeasurableEquivAddCircleProd ν)
      (Multiplicative.ofAdd h) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (h.1 * ν.1.1 + h.2 * ν.1.2)) := by
  have hfst :
      (planarFreqBoxMeasurableEquivAddCircleProd ν).1 = (ν.1.1 : AddCircle (1 : ℝ)) := rfl
  have hsnd :
      (planarFreqBoxMeasurableEquivAddCircleProd ν).2 = (ν.1.2 : AddCircle (1 : ℝ)) := rfl
  have heq :
      addCircleProdHomeomorphDual (planarFreqBoxMeasurableEquivAddCircleProd ν)
        (Multiplicative.ofAdd h) =
        Circle.exp (2 * Real.pi * ν.1.1) ^ h.1 * Circle.exp (2 * Real.pi * ν.1.2) ^ h.2 := by
    change
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
          (planarFreqBoxMeasurableEquivAddCircleProd ν).1) ^ h.1 *
        (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
          (planarFreqBoxMeasurableEquivAddCircleProd ν).2) ^ h.2 = _
    rw [hfst, hsnd, AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk]
    simp only [div_one]
  rw [heq, Circle.coe_mul, Circle.coe_zpow, Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp,
    ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma map_subtype_comap_eq_self {μ : Measure (ℝ × ℝ)}
    (hμ : μ planarFreqBoxᶜ = 0) :
    (μ.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ)).map Subtype.val = μ := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_planarFreqBox).map_comap,
    Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)

private lemma isFiniteMeasure_comap_planarFreqBox (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ)) := by
  refine ⟨?_⟩
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ measurableSet_planarFreqBox.subtype_image hs) _ MeasurableSet.univ]
  exact measure_lt_top μ _

private lemma withDensity_planarFreqBox_compl_eq_zero (u : ℝ × ℝ → ℝ≥0∞) :
    ((volume.restrict planarFreqBox).withDensity u) planarFreqBoxᶜ = 0 := by
  rw [withDensity_apply _ measurableSet_planarFreqBox.compl,
    Measure.restrict_restrict measurableSet_planarFreqBox.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- **Fourier--Stieltjes uniqueness on `planarFreqBox`.** Two finite Borel measures on
$\mathbb{R}^2$ concentrated on $(-1/2, 1/2]^2$ that have identical trigonometric moments at all
integer frequencies $(h_1, h_2) \in \mathbb{Z}^2$ are equal. -/
theorem ext_of_forall_planarFourier_eq {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ planarFreqBoxᶜ = 0) (hμ₂ : μ₂ planarFreqBoxᶜ = 0)
    (hmom : ∀ h₁ h₂ : ℤ,
      ∫ ν, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) ∂μ₁ =
        ∫ ν, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) ∂μ₂) :
    μ₁ = μ₂ := by
  borelize (PontryaginDual (Multiplicative (ℤ × ℤ)))
  let e : ↥planarFreqBox ≃ᵐ PontryaginDual (Multiplicative (ℤ × ℤ)) :=
    planarFreqBoxMeasurableEquivAddCircleProd.trans addCircleProdHomeomorphDual.toMeasurableEquiv
  have hfin1 := isFiniteMeasure_comap_planarFreqBox μ₁
  have hfin2 := isFiniteMeasure_comap_planarFreqBox μ₂
  let ν₁ : Measure (PontryaginDual (Multiplicative (ℤ × ℤ))) :=
    (μ₁.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ)).map e
  let ν₂ : Measure (PontryaginDual (Multiplicative (ℤ × ℤ))) :=
    (μ₂.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ)).map e
  have hν₁_fin : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
  have hν₂_fin : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ _
  let P₁ : FiniteMeasure (PontryaginDual (Multiplicative (ℤ × ℤ))) := ⟨ν₁, hν₁_fin⟩
  let P₂ : FiniteMeasure (PontryaginDual (Multiplicative (ℤ × ℤ))) := ⟨ν₂, hν₂_fin⟩
  have htrans (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (hμ : μ planarFreqBoxᶜ = 0)
      (Pμ : FiniteMeasure (PontryaginDual (Multiplicative (ℤ × ℤ))))
      (hPμ : Pμ.toMeasure = (μ.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ)).map e)
      (g : ℤ × ℤ) :
      Pμ.pontryaginMeasureTransform g =
        ∫ x, Complex.exp (2 * Real.pi * Complex.I * (g.1 * x.1 + g.2 * x.2)) ∂μ := by
    have hcont_eval :
        Continuous (fun χ : PontryaginDual (Multiplicative (ℤ × ℤ)) ↦
          (χ (Multiplicative.ofAdd g) : ℂ)) :=
      continuous_subtype_val.comp
        (continuous_eval_const (F := Multiplicative (ℤ × ℤ) →ₜ* Circle) (Multiplicative.ofAdd g))
    have hcont_exp :
        Continuous (fun x : ℝ × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (g.1 * x.1 + g.2 * x.2))) := by fun_prop
    rw [FiniteMeasure.pontryaginMeasureTransform_apply, hPμ,
      integral_map e.measurable.aemeasurable hcont_eval.aestronglyMeasurable]
    conv_rhs =>
      rw [← map_subtype_comap_eq_self hμ,
        integral_map measurable_subtype_coe.aemeasurable hcont_exp.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
    exact addCircleProdHomeomorphDual_eval ν g
  have hP_eq : P₁ = P₂ := by
    refine FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq fun g ↦ ?_
    rw [htrans μ₁ hμ₁ P₁ rfl g, htrans μ₂ hμ₂ P₂ rfl g]
    exact hmom g.1 g.2
  have hν_eq : ν₁ = ν₂ := congrArg FiniteMeasure.toMeasure hP_eq
  have hcomap_eq :
      μ₁.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ) =
        μ₂.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ) := by
    calc μ₁.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ)
        = ν₁.map e.symm := by simp [ν₁, Measure.map_map e.symm.measurable e.measurable]
      _ = ν₂.map e.symm := by rw [hν_eq]
      _ = μ₂.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ) := by
          simp [ν₂, Measure.map_map e.symm.measurable e.measurable]
  calc μ₁
      = (μ₁.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ)).map Subtype.val :=
        (map_subtype_comap_eq_self hμ₁).symm
    _ = (μ₂.comap (Subtype.val : ↥planarFreqBox → ℝ × ℝ)).map Subtype.val := by rw [hcomap_eq]
    _ = μ₂ := map_subtype_comap_eq_self hμ₂

/-- Set-integral variant of `ext_of_forall_planarFourier_eq` for finite measures concentrated on
`planarFreqBox`. -/
theorem ext_of_forall_setIntegral_planarFourier_eq {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ planarFreqBoxᶜ = 0) (hμ₂ : μ₂ planarFreqBoxᶜ = 0)
    (hmom : ∀ h₁ h₂ : ℤ,
      ∫ ν in planarFreqBox,
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) ∂μ₁ =
        ∫ ν in planarFreqBox,
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) ∂μ₂) :
    μ₁ = μ₂ := by
  have hr₁ : μ₁.restrict planarFreqBox = μ₁ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ₁)
  have hr₂ : μ₂.restrict planarFreqBox = μ₂ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ₂)
  refine ext_of_forall_planarFourier_eq hμ₁ hμ₂ fun h₁ h₂ ↦ ?_
  simpa only [hr₁, hr₂] using hmom h₁ h₂

private lemma isFiniteMeasure_withDensity_planarFreqBox {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g planarFreqBox volume) :
    IsFiniteMeasure ((volume.restrict planarFreqBox).withDensity (fun ν ↦ ENNReal.ofReal (g ν))) :=
  isFiniteMeasure_withDensity <|
    ((lintegral_mono fun ν ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self (g ν))).trans_lt hg.hasFiniteIntegral).ne

private lemma integral_exp_withDensity_of_nonneg {g : ℝ × ℝ → ℝ}
    (hg_int : IntegrableOn g planarFreqBox volume)
    (hg_nn : ∀ ν, 0 ≤ g ν) (h₁ h₂ : ℤ) :
    ∫ ν, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2))
        ∂((volume.restrict planarFreqBox).withDensity (fun ν ↦ ENNReal.ofReal (g ν))) =
      ∫ ν in planarFreqBox,
        Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (g ν : ℂ) := by
  have hmeas : AEMeasurable (fun ν ↦ ENNReal.ofReal (g ν)) (volume.restrict planarFreqBox) :=
    hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nn ν), Complex.real_smul, mul_comm]

/-- Almost-everywhere uniqueness of real integrable densities on $[-1/2, 1/2]^2$ from equality of
all two-dimensional Fourier moments. -/
theorem ae_eq_of_forall_planarFourier_integral_eq {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hf₂ : IntegrableOn f₂ (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hmom : ∀ h₁ h₂ : ℤ,
      ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f₁ ν : ℂ) =
        ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f₂ ν : ℂ)) :
    f₁ =ᵐ[volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))] f₂ := by
  rw [volume_restrict_Icc_prod_eq_planarFreqBox]
  have hf₁' : IntegrableOn f₁ planarFreqBox volume := by
    rwa [IntegrableOn, ← volume_restrict_Icc_prod_eq_planarFreqBox]
  have hf₂' : IntegrableOn f₂ planarFreqBox volume := by
    rwa [IntegrableOn, ← volume_restrict_Icc_prod_eq_planarFreqBox]
  let gpos : ℝ × ℝ → ℝ := fun ν ↦ max (f₁ ν - f₂ ν) 0
  let gneg : ℝ × ℝ → ℝ := fun ν ↦ max (f₂ ν - f₁ ν) 0
  have hgpos_int : IntegrableOn gpos planarFreqBox volume := (hf₁'.sub hf₂').pos_part
  have hgneg_int : IntegrableOn gneg planarFreqBox volume := (hf₂'.sub hf₁').pos_part
  let μpos := (volume.restrict planarFreqBox).withDensity (fun ν ↦ ENNReal.ofReal (gpos ν))
  let μneg := (volume.restrict planarFreqBox).withDensity (fun ν ↦ ENNReal.ofReal (gneg ν))
  have : IsFiniteMeasure μpos := isFiniteMeasure_withDensity_planarFreqBox hgpos_int
  have : IsFiniteMeasure μneg := isFiniteMeasure_withDensity_planarFreqBox hgneg_int
  have hexp_int {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g planarFreqBox volume) (h₁ h₂ : ℤ) :
      IntegrableOn
        (fun ν : ℝ × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (g ν : ℂ))
        planarFreqBox volume := by
    refine Integrable.bdd_mul (c := 1) hg.ofReal
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun ν ↦ ?_)
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((h₁ : ℂ) * ν.1 + (h₂ : ℂ) * ν.2) =
      (((2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hμ_eq : μpos = μneg := by
    refine ext_of_forall_planarFourier_eq
      (withDensity_planarFreqBox_compl_eq_zero _)
      (withDensity_planarFreqBox_compl_eq_zero _) fun h₁ h₂ ↦ ?_
    rw [integral_exp_withDensity_of_nonneg hgpos_int (fun _ ↦ le_max_right _ _) h₁ h₂,
      integral_exp_withDensity_of_nonneg hgneg_int (fun _ ↦ le_max_right _ _) h₁ h₂]
    have hdiff_zero :
        ∫ ν in planarFreqBox,
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) *
            ((f₁ ν - f₂ ν : ℝ) : ℂ) = 0 := by
      have h12 := hmom h₁ h₂
      simp only [volume_restrict_Icc_prod_eq_planarFreqBox] at h12
      rw [← sub_eq_zero, ← integral_sub (hexp_int hf₁' h₁ h₂) (hexp_int hf₂' h₁ h₂)] at h12
      refine (integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)).trans h12
      push_cast; ring
    have hsplit :
        (fun ν : ℝ × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) *
            ((f₁ ν - f₂ ν : ℝ) : ℂ)) =
        fun ν ↦
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (gpos ν : ℂ) -
            Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (gneg ν : ℂ) := by
      ext ν
      have hreal : f₁ ν - f₂ ν = gpos ν - gneg ν := by
        dsimp only [gpos, gneg]
        rcases le_total 0 (f₁ ν - f₂ ν) with hle | hle
        · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
        · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
      rw [hreal]; push_cast; ring
    rw [hsplit, integral_sub (hexp_int hgpos_int h₁ h₂) (hexp_int hgneg_int h₁ h₂),
      sub_eq_zero] at hdiff_zero
    exact hdiff_zero
  have hae_ennreal :
      (fun ν ↦ ENNReal.ofReal (gpos ν)) =ᵐ[volume.restrict planarFreqBox]
        fun ν ↦ ENNReal.ofReal (gneg ν) :=
    (withDensity_eq_iff_of_sigmaFinite
      hgpos_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      hgneg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mp hμ_eq
  filter_upwards [hae_ennreal] with ν hν
  have hreal : gpos ν = gneg ν := by
    have htr := congrArg ENNReal.toReal hν
    rwa [ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _)] at htr
  dsimp only [gpos, gneg] at hreal
  rcases le_total 0 (f₁ ν - f₂ ν) with hle | hle
  · rw [max_eq_left hle, max_eq_right (by linarith)] at hreal; linarith
  · rw [max_eq_right hle, max_eq_left (by linarith)] at hreal; linarith

/-- Any two spectral densities of the same planar random field $X$ agree almost everywhere on
$[-1/2, 1/2]^2$. -/
theorem HasPlanarSpectralDensity.ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {f₁ f₂ : ℝ × ℝ → ℝ} {P : Measure Ω}
    (hf₁ : HasPlanarSpectralDensity X f₁ P) (hf₂ : HasPlanarSpectralDensity X f₂ P) :
    f₁ =ᵐ[volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))] f₂ :=
  ae_eq_of_forall_planarFourier_integral_eq hf₁.1 hf₂.1 fun h₁ h₂ ↦
    (hf₁.2 h₁ h₂).symm.trans (hf₂.2 h₁ h₂)

/-! ### Existence and uniqueness of the planar Bochner spectral measure -/

/-- **Bochner's theorem for wide-sense stationary planar random fields.** Every wide-sense
stationary planar field $X$ admits a unique finite Borel measure $\mu$ on $\mathbb{R}^2$
concentrated on $(-1/2, 1/2]^2$ whose Fourier--Stieltjes moments equal the autocovariances
$\gamma_X(h_1, h_2)$. -/
theorem exists_unique_planarSpectralMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) :
    ∃! μ : Measure (ℝ × ℝ),
      IsFiniteMeasure μ ∧ μ planarFreqBoxᶜ = 0 ∧
        ∀ h₁ h₂ : ℤ,
          ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
            ∫ ν, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) ∂μ := by
  borelize (PontryaginDual (Multiplicative (ℤ × ℤ)))
  obtain ⟨μDual, _, hμDual⟩ :=
    (TauCeti.isPositiveDefiniteSub_iff_exists_pontryaginMeasureTransform_eq
      (fun h : ℤ × ℤ ↦ ((planarAutocov X P h : ℝ) : ℂ))).mp
      hX.isPositiveDefiniteSub_planarAutocov
  let e : ↥planarFreqBox ≃ᵐ PontryaginDual (Multiplicative (ℤ × ℤ)) :=
    planarFreqBoxMeasurableEquivAddCircleProd.trans addCircleProdHomeomorphDual.toMeasurableEquiv
  let μ₀ : Measure ↥planarFreqBox := μDual.toMeasure.map e.symm
  let μ : Measure (ℝ × ℝ) := μ₀.map Subtype.val
  have hfin₀ : IsFiniteMeasure μ₀ := Measure.isFiniteMeasure_map _ _
  have hfin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hcompl : μ planarFreqBoxᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe measurableSet_planarFreqBox.compl,
      show (Subtype.val : ↥planarFreqBox → ℝ × ℝ) ⁻¹' planarFreqBoxᶜ = ∅ by
        ext x; exact ⟨fun hx ↦ hx x.2, False.elim⟩,
      measure_empty]
  have hmom (h₁ h₂ : ℤ) :
      ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
        ∫ ν, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) ∂μ := by
    have heq_dual :
        ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
          μDual.pontryaginMeasureTransform (h₁, h₂) := (congrFun hμDual (h₁, h₂)).symm
    rw [heq_dual, FiniteMeasure.pontryaginMeasureTransform_apply]
    have hcont_exp :
        Continuous (fun ν : ℝ × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2))) := by fun_prop
    have hcont_sub :
        Continuous (fun ν : ↥planarFreqBox ↦
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1.1 + h₂ * ν.1.2))) :=
      hcont_exp.comp continuous_subtype_val
    rw [integral_map measurable_subtype_coe.aemeasurable hcont_exp.aestronglyMeasurable,
      integral_map e.symm.measurable.aemeasurable hcont_sub.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun χ ↦ ?_)
    have hχ := addCircleProdHomeomorphDual_eval (e.symm χ) (h₁, h₂)
    have he_inv :
        addCircleProdHomeomorphDual (planarFreqBoxMeasurableEquivAddCircleProd (e.symm χ)) = χ :=
      e.apply_symm_apply χ
    simpa only [he_inv] using hχ
  refine ⟨μ, ⟨hfin, hcompl, hmom⟩, ?_⟩
  rintro μ' ⟨hfin', hcompl', hmom'⟩
  exact ext_of_forall_planarFourier_eq hcompl' hcompl fun h₁ h₂ ↦
    (hmom' h₁ h₂).symm.trans (hmom h₁ h₂)

/-- Canonical Bochner spectral measure $\lambda_X$ on $\mathbb{R}^2$, concentrated on
$(-1/2, 1/2]^2$, of a wide-sense stationary planar random field $X$. -/
noncomputable def IsPlanarStationary.spectralMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) : Measure (ℝ × ℝ) :=
  (exists_unique_planarSpectralMeasure hX).choose

lemma IsPlanarStationary.spectralMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) :
    hX.spectralMeasure = (exists_unique_planarSpectralMeasure hX).choose := by rfl

instance IsPlanarStationary.instIsFiniteMeasureSpectralMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) : IsFiniteMeasure hX.spectralMeasure :=
  (exists_unique_planarSpectralMeasure hX).choose_spec.1.1

/-- `hX.spectralMeasure` assigns zero mass to the complement of $(-1/2, 1/2]^2$. -/
@[simp, grind =]
theorem IsPlanarStationary.spectralMeasure_compl_planarFreqBox {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) :
    hX.spectralMeasure planarFreqBoxᶜ = 0 :=
  (exists_unique_planarSpectralMeasure hX).choose_spec.1.2.1

/-- Restricting `hX.spectralMeasure` to `planarFreqBox` leaves it unchanged. -/
@[simp, grind =]
theorem IsPlanarStationary.restrict_planarFreqBox_spectralMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) :
    hX.spectralMeasure.restrict planarFreqBox = hX.spectralMeasure :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hX.spectralMeasure_compl_planarFreqBox)

/-- Fourier--Stieltjes representation of `planarAutocov X P` via `hX.spectralMeasure`. -/
theorem IsPlanarStationary.planarAutocov_eq_integral_spectralMeasure {Ω : Type*}
    [MeasurableSpace Ω] {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) (h₁ h₂ : ℤ) :
    ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
      ∫ ν, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) ∂hX.spectralMeasure :=
  (exists_unique_planarSpectralMeasure hX).choose_spec.1.2.2 h₁ h₂

/-- Set-integral Fourier--Stieltjes representation of `planarAutocov X P` over `planarFreqBox`. -/
theorem IsPlanarStationary.planarAutocov_eq_setIntegral_spectralMeasure {Ω : Type*}
    [MeasurableSpace Ω] {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) (h₁ h₂ : ℤ) :
    ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
      ∫ ν in planarFreqBox,
        Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) ∂hX.spectralMeasure := by
  rw [hX.restrict_planarFreqBox_spectralMeasure]
  exact hX.planarAutocov_eq_integral_spectralMeasure h₁ h₂

/-- Uniqueness characterization of `hX.spectralMeasure` among finite measures on `planarFreqBox`. -/
theorem IsPlanarStationary.spectralMeasure_eq_of_forall_planarFourier_eq {Ω : Type*}
    [MeasurableSpace Ω] {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ_compl : μ planarFreqBoxᶜ = 0)
    (hmom : ∀ h₁ h₂ : ℤ,
      ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
        ∫ ν, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) ∂μ) :
    hX.spectralMeasure = μ :=
  ((exists_unique_planarSpectralMeasure hX).choose_spec.2 μ ⟨inferInstance, hμ_compl, hmom⟩).symm

/-- If $X$ has a nonnegative spectral density $f$ on $[-1/2, 1/2]^2$, then its spectral measure
equals `(volume.restrict planarFreqBox).withDensity (ENNReal.ofReal ∘ f)`. -/
theorem IsPlanarStationary.spectralMeasure_eq_withDensity_of_hasPlanarSpectralDensity
    {Ω : Type*} [MeasurableSpace Ω] {X : ℤ × ℤ → Ω → ℝ} {f : ℝ × ℝ → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsPlanarStationary X P)
    (hf : HasPlanarSpectralDensity X f P)
    (hnn : ∀ᵐ ν ∂(volume.restrict planarFreqBox), 0 ≤ f ν) :
    hX.spectralMeasure =
      (volume.restrict planarFreqBox).withDensity (fun ν ↦ ENNReal.ofReal (f ν)) := by
  have hf_box : IntegrableOn f planarFreqBox volume := by
    have := hf.1
    rwa [IntegrableOn, volume_restrict_Icc_prod_eq_planarFreqBox] at this
  let μ := (volume.restrict planarFreqBox).withDensity (fun ν ↦ ENNReal.ofReal (f ν))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_planarFreqBox hf_box
  refine hX.spectralMeasure_eq_of_forall_planarFourier_eq
    (withDensity_planarFreqBox_compl_eq_zero _) fun h₁ h₂ ↦ ?_
  have hmeas : AEMeasurable (fun ν ↦ ENNReal.ofReal (f ν)) (volume.restrict planarFreqBox) :=
    hf_box.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [hf.2 h₁ h₂, volume_restrict_Icc_prod_eq_planarFreqBox,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hnn] with ν hν
  rw [ENNReal.toReal_ofReal hν, Complex.real_smul, mul_comm]

/-- Conversely, if `hX.spectralMeasure` is given by `withDensity (ENNReal.ofReal ∘ f)` on
`planarFreqBox` for an a.e. measurable, a.e. nonnegative function $f$, then $f$ is a spectral
density of $X$. -/
theorem IsPlanarStationary.hasPlanarSpectralDensity_of_spectralMeasure_eq_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {X : ℤ × ℤ → Ω → ℝ} {f : ℝ × ℝ → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsPlanarStationary X P)
    (hf_meas : AEStronglyMeasurable f (volume.restrict planarFreqBox))
    (hnn : ∀ᵐ ν ∂(volume.restrict planarFreqBox), 0 ≤ f ν)
    (hμ : hX.spectralMeasure =
      (volume.restrict planarFreqBox).withDensity (fun ν ↦ ENNReal.ofReal (f ν))) :
    HasPlanarSpectralDensity X f P := by
  have hlin_lt : ∫⁻ ν in planarFreqBox, ENNReal.ofReal (f ν) < ⊤ := by
    have huniv : hX.spectralMeasure Set.univ < ⊤ := measure_lt_top _ _
    rwa [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have hf_int_box : IntegrableOn f planarFreqBox volume := by
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr :
        (∫⁻ ν in planarFreqBox, ‖f ν‖ₑ) = ∫⁻ ν in planarFreqBox, ENNReal.ofReal (f ν) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hnn] with ν hν
      rw [Real.eNorm_eq_ofReal hν]
    rwa [hcongr]
  have hf_int :
      IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume := by
    rwa [IntegrableOn, volume_restrict_Icc_prod_eq_planarFreqBox]
  refine ⟨hf_int, fun h₁ h₂ ↦ ?_⟩
  rw [hX.planarAutocov_eq_integral_spectralMeasure h₁ h₂, hμ,
    volume_restrict_Icc_prod_eq_planarFreqBox,
    integral_withDensity_eq_integral_toReal_smul₀ hf_meas.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hnn] with ν hν
  rw [ENNReal.toReal_ofReal hν, Complex.real_smul, mul_comm]

/-! ### Autoregressive spectral measure and spectral density relations -/

private def planarARStencil (a b c : ℝ) : Fin 4 → (ℤ × ℤ) × ℝ
  | 0 => ((0, 0), 1)
  | 1 => ((1, 0), -a)
  | 2 => ((0, 1), -b)
  | 3 => ((1, 1), -c)

private lemma ae_eq_sum_planarARStencil {Ω : Type*} [MeasurableSpace Ω] {a b c : ℝ}
    {ε X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} (hsol : IsPlanarARSol a b c ε X P) (p : ℤ × ℤ) :
    ε p =ᵐ[P] fun ω ↦ ∑ r : Fin 4, (planarARStencil a b c r).2 *
      X (p - (planarARStencil a b c r).1) ω := by
  filter_upwards [(isPlanarARSol_iff_shift.mp hsol) p] with ω hω
  rw [← hω, Fin.sum_univ_four]
  simp only [planarARStencil, planarShiftX_apply, planarShiftY_apply]
  have h0 : p - (0, 0) = p := sub_zero p
  have h1 : p - (1, 0) = (p.1 - 1, p.2) := by ext <;> simp
  have h2 : p - (0, 1) = (p.1, p.2 - 1) := by ext <;> simp
  have h3 : p - (1, 1) = (p.1 - 1, p.2 - 1) := by ext <;> simp
  rw [h0, h1, h2, h3]
  ring

private lemma sum_planarARStencil_exp (a b c : ℝ) (ν : ℝ × ℝ) :
    (∑ r : Fin 4, ((planarARStencil a b c r).2 : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((planarARStencil a b c r).1.1 : ℝ) * ν.1 +
          ((planarARStencil a b c r).1.2 : ℝ) * ν.2))) =
      planarCharPoly a b c ν := by
  rw [Fin.sum_univ_four, planarCharPoly_apply]
  dsimp only [planarARStencil]
  have he0 :
      Complex.exp (2 * Real.pi * Complex.I * (((0 : ℤ) : ℝ) * ν.1 + ((0 : ℤ) : ℝ) * ν.2)) = 1 := by
    rw [show (2 * (Real.pi : ℂ) * Complex.I * (((0 : ℤ) : ℝ) * ν.1 + ((0 : ℤ) : ℝ) * ν.2)) = 0 by
      push_cast; ring, Complex.exp_zero]
  have he1 :
      Complex.exp (2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * ν.1 + ((0 : ℤ) : ℝ) * ν.2)) =
        Complex.exp (2 * Real.pi * Complex.I * ν.1) := by
    congr 1; push_cast; ring
  have he2 :
      Complex.exp (2 * Real.pi * Complex.I * (((0 : ℤ) : ℝ) * ν.1 + ((1 : ℤ) : ℝ) * ν.2)) =
        Complex.exp (2 * Real.pi * Complex.I * ν.2) := by
    congr 1; push_cast; ring
  have he3 :
      Complex.exp (2 * Real.pi * Complex.I * (((1 : ℤ) : ℝ) * ν.1 + ((1 : ℤ) : ℝ) * ν.2)) =
        Complex.exp (2 * Real.pi * Complex.I * (ν.1 + ν.2)) := by
    congr 1; push_cast; ring
  rw [he0, he1, he2, he3]
  push_cast
  ring

private lemma sum_planarARStencil_exp_eq_exp_mul_planarDenom (a b c : ℝ) (h₁ h₂ : ℤ)
    (ν : ℝ × ℝ) :
    (∑ r : Fin 4, ∑ s : Fin 4, ((planarARStencil a b c r).2 : ℂ) *
      ((planarARStencil a b c s).2 : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) * ν.1 +
          (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) * ν.2))) =
    Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) *
      (planarDenom a b c ν : ℂ) := by
  rw [planarDenom_apply, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    conj_planarCharPoly, mul_comm (planarCharPoly a b c ν),
    ← sum_planarARStencil_exp a b c (-ν), ← sum_planarARStencil_exp a b c ν,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Prod.fst_neg,
    Prod.snd_neg, Int.cast_add, Int.cast_sub]
  conv_rhs =>
    rw [mul_mul_mul_comm ((planarARStencil a b c r).2 : ℂ), ← Complex.exp_add,
      mul_comm, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (hX : X₁ =ᵐ[P] X₂) (hY : Y₁ =ᵐ[P] Y₂) :
    cov[X₁, Y₁; P] = cov[X₂, Y₂; P] := by
  simp only [covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hx hy
  rw [hx, hy]

private lemma isPlanarStationary_and_stencil_cov {Ω : Type*} [MeasurableSpace Ω]
    {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    IsPlanarStationary ε P ∧
      ∀ h : ℤ × ℤ,
        planarAutocov ε P h =
          ∑ r : Fin 4, ∑ s : Fin 4,
            (planarARStencil a b c r).2 * (planarARStencil a b c s).2 *
              planarAutocov X P (h - (planarARStencil a b c r).1 +
                (planarARStencil a b c s).1) := by
  have hmem (p : ℤ × ℤ) : MemLp (ε p) 2 P :=
    (memLp_finsetSum Finset.univ fun r _ ↦ (hX.memLp _).const_mul _).ae_eq
      (ae_eq_sum_planarARStencil hsol p).symm
  have hcov (p q : ℤ × ℤ) :
      cov[ε p, ε q; P] =
        ∑ r : Fin 4, ∑ s : Fin 4,
          (planarARStencil a b c r).2 * (planarARStencil a b c s).2 *
            planarAutocov X P ((p - q) - (planarARStencil a b c r).1 +
              (planarARStencil a b c s).1) := by
    rw [covariance_congr_ae (ae_eq_sum_planarARStencil hsol p) (ae_eq_sum_planarARStencil hsol q),
      covariance_fun_sum_fun_sum (fun r ↦ (hX.memLp _).const_mul _)
        (fun s ↦ (hX.memLp _).const_mul _)]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hX.cov_eq_planarAutocov]
    have hlag :
        (p - (planarARStencil a b c r).1) - (q - (planarARStencil a b c s).1) =
          (p - q) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1 := by abel
    rw [hlag]; ring
  have hsub0 (h : ℤ × ℤ) : h - ((0, 0) : ℤ × ℤ) = h := sub_zero h
  refine ⟨⟨hmem, fun p ↦ ?_, fun p h ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [integral_congr_ae (ae_eq_sum_planarARStencil hsol p),
      integral_congr_ae (ae_eq_sum_planarARStencil hsol (0, 0)),
      integral_finsetSum Finset.univ (fun r _ ↦ ((hX.memLp _).integrable one_le_two).const_mul _),
      integral_finsetSum Finset.univ (fun r _ ↦ ((hX.memLp _).integrable one_le_two).const_mul _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, integral_const_mul,
      hX.integral_eq (p - (planarARStencil a b c r).1),
      hX.integral_eq ((0, 0) - (planarARStencil a b c r).1)]
  · rw [hcov p (p - h), hcov h (0, 0), sub_sub_cancel, hsub0 h]
  · rw [planarAutocov_apply, hcov h (0, 0), hsub0 h]

/-- Wide-sense stationarity of the AR(1) residual field $\epsilon$ induced by a wide-sense
stationary field $X$. -/
theorem IsPlanarARSol.isPlanarStationary_noise {Ω : Type*} [MeasurableSpace Ω]
    {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    IsPlanarStationary ε P :=
  (isPlanarStationary_and_stencil_cov hX hsol).1

/-- Fourier--Stieltjes moment identity $\gamma_\epsilon(h_1, h_2) = \int e^{2\pi \mathrm{i}(h_1
\nu_1 + h_2 \nu_2)} g(\nu) \, d\lambda_X(\nu)$ for solutions of the planar AR(1) equation. -/
theorem planarAutocov_ar_eq_integral_planarDenom_mul {Ω : Type*} [MeasurableSpace Ω]
    {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₁ h₂ : ℤ) :
    ((planarAutocov ε P (h₁, h₂) : ℝ) : ℂ) =
      ∫ ν, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) *
        (planarDenom a b c ν : ℂ) ∂hX.spectralMeasure := by
  rw [(isPlanarStationary_and_stencil_cov hX hsol).2 (h₁, h₂)]
  push_cast
  have hterm (r s : Fin 4) :
      ((planarARStencil a b c r).2 : ℂ) * ((planarARStencil a b c s).2 : ℂ) *
        ((planarAutocov X P
          ((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1) : ℝ) : ℂ) =
      ∫ ν, ((planarARStencil a b c r).2 : ℂ) * ((planarARStencil a b c s).2 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) * ν.1 +
            (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) * ν.2))
        ∂hX.spectralMeasure := by
    rw [hX.planarAutocov_eq_integral_spectralMeasure, ← integral_const_mul]
    simp only [Complex.ofReal_intCast]
  have hint (r s : Fin 4) :
      Integrable (fun ν : ℝ × ℝ ↦
        ((planarARStencil a b c r).2 : ℂ) * ((planarARStencil a b c s).2 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) * ν.1 +
              (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) *
                ν.2))) hX.spectralMeasure := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      ‖((planarARStencil a b c r).2 : ℂ) * ((planarARStencil a b c s).2 : ℂ)‖
      (Filter.Eventually.of_forall fun ν ↦ ?_)
    rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * _ =
      (((2 * Real.pi *
        ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) * ν.1 +
          (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) * ν.2) :
        ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hterm]
  have hswap1 :
      (∑ r : Fin 4, ∑ s : Fin 4, ∫ ν, ((planarARStencil a b c r).2 : ℂ) *
        ((planarARStencil a b c s).2 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) * ν.1 +
            (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) * ν.2))
        ∂hX.spectralMeasure) =
      ∑ r : Fin 4, ∫ ν, ∑ s : Fin 4, ((planarARStencil a b c r).2 : ℂ) *
        ((planarARStencil a b c s).2 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) * ν.1 +
            (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) * ν.2))
        ∂hX.spectralMeasure :=
    Finset.sum_congr rfl fun r _ ↦ (integral_finsetSum Finset.univ fun s _ ↦ hint r s).symm
  rw [hswap1, ← integral_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun s _ ↦ hint r s]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
  dsimp only
  exact sum_planarARStencil_exp_eq_exp_mul_planarDenom a b c h₁ h₂ ν

/-- **Radon--Nikodym spectral measure relation for the planar AR(1) equation.** If $X$ and
$\epsilon$ are wide-sense stationary fields satisfying `IsPlanarARSol a b c ε X P`, then
$\lambda_\epsilon = g \cdot \lambda_X$, i.e., `hε.spectralMeasure` equals `hX.spectralMeasure`
weighted by `planarDenom a b c`. -/
theorem planarSpectralMeasure_ar_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPlanarStationary X P) (hε : IsPlanarStationary ε P)
    (hsol : IsPlanarARSol a b c ε X P) :
    hε.spectralMeasure =
      hX.spectralMeasure.withDensity (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν)) := by
  let μ := hX.spectralMeasure.withDensity (fun ν ↦ ENNReal.ofReal (planarDenom a b c ν))
  have hbdd (ν : ℝ × ℝ) : planarDenom a b c ν ≤ (1 + |a| + |b| + |c|) ^ 2 := by
    rw [planarDenom_apply]
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ 1 + |a| + |b| + |c|), planarCharPoly_apply]
    have hexp (θ : ℝ) : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
        ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h1 := norm_sub_le (1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.1) -
      (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2))
      ((c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ν.1 + ν.2)))
    have h2 := norm_sub_le (1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.1))
      ((b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2))
    have h3 := norm_sub_le (1 : ℂ) ((a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.1))
    have h1' :
        ‖1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.1) -
          (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2) -
          (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ν.1 + ν.2))‖ ≤
        ‖1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.1) -
          (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2)‖ + |c| := by
      have hc_norm :
          ‖(c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ν.1 : ℂ) + (ν.2 : ℂ)))‖ = |c| := by
        rw [← Complex.ofReal_add ν.1 ν.2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          hexp (ν.1 + ν.2), mul_one]
      linarith [hc_norm]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one, hexp, mul_one] at h2 h3
    linarith
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ ν, ENNReal.ofReal (planarDenom a b c ν) ∂hX.spectralMeasure
        ≤ ∫⁻ _, ENNReal.ofReal ((1 + |a| + |b| + |c|) ^ 2) ∂hX.spectralMeasure :=
          lintegral_mono fun ν ↦ ENNReal.ofReal_le_ofReal (hbdd ν)
      _ = ENNReal.ofReal ((1 + |a| + |b| + |c|) ^ 2) * hX.spectralMeasure Set.univ :=
          lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hcompl : μ planarFreqBoxᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_planarFreqBox.compl,
      Measure.restrict_eq_zero.mpr hX.spectralMeasure_compl_planarFreqBox, lintegral_zero_measure]
  refine hε.spectralMeasure_eq_of_forall_planarFourier_eq hcompl fun h₁ h₂ ↦ ?_
  rw [planarAutocov_ar_eq_integral_planarDenom_mul hX hsol h₁ h₂,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_planarDenom a b c).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (planarDenom_nonneg a b c ν), Complex.real_smul, mul_comm]

/-- **Spectral density transfer relation.** If a wide-sense stationary field $X$ has spectral
density $f_X$ and satisfies `IsPlanarARSol a b c ε X P`, then $\epsilon$ has spectral density
$\nu \mapsto g(\nu) f_X(\nu)$; and any spectral density $f_\epsilon$ of $\epsilon$ satisfies
$f_\epsilon(\nu) = g(\nu) f_X(\nu)$ almost everywhere on $[-1/2, 1/2]^2$. -/
theorem hasPlanarSpectralDensity_ar_relation {Ω : Type*} [MeasurableSpace Ω]
    {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ} {fX : ℝ × ℝ → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) (hfX : HasPlanarSpectralDensity X fX P) :
    HasPlanarSpectralDensity ε (fun ν ↦ planarDenom a b c ν * fX ν) P ∧
      ∀ fε : ℝ × ℝ → ℝ, HasPlanarSpectralDensity ε fε P →
        fε =ᵐ[volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))]
          fun ν ↦ planarDenom a b c ν * fX ν := by
  let S := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hg_int : IntegrableOn (fun ν ↦ planarDenom a b c ν * fX ν) S volume := by
    have hcont : ContinuousOn (planarDenom a b c) S := (continuous_planarDenom a b c).continuousOn
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    exact Integrable.bdd_mul (c := C) hfX.1 (hcont.aestronglyMeasurable hS_meas)
      ((ae_restrict_mem hS_meas).mono fun ν hν ↦ hC ν hν)
  have hsd : HasPlanarSpectralDensity ε (fun ν ↦ planarDenom a b c ν * fX ν) P := by
    refine ⟨hg_int, fun h₁ h₂ ↦ ?_⟩
    rw [(isPlanarStationary_and_stencil_cov hX hsol).2 (h₁, h₂)]
    push_cast
    have hterm (r s : Fin 4) :
        ((planarARStencil a b c r).2 : ℂ) * ((planarARStencil a b c s).2 : ℂ) *
          ((planarAutocov X P
            ((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1) : ℝ) : ℂ) =
        ∫ ν in S, ((planarARStencil a b c r).2 : ℂ) * ((planarARStencil a b c s).2 : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I *
            ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) *
              ν.1 +
              (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) *
                ν.2)) * (fX ν : ℂ)) := by
      rw [hfX.2, ← integral_const_mul]
      simp only [S, Complex.ofReal_intCast]
    have hint (r s : Fin 4) :
        IntegrableOn (fun ν : ℝ × ℝ ↦
          ((planarARStencil a b c r).2 : ℂ) * ((planarARStencil a b c s).2 : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I *
              ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) *
                ν.1 +
                (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) *
                  ν.2)) * (fX ν : ℂ))) S volume := by
      refine (Integrable.bdd_mul (c := 1) hfX.1.ofReal
        (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun ν ↦ ?_)).const_mul _
      rw [show 2 * (Real.pi : ℂ) * Complex.I * _ =
        (((2 * Real.pi *
          ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) * ν.1 +
            (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) *
              ν.2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp_rw [hterm]
    have hswap1 :
        (∑ r : Fin 4, ∑ s : Fin 4, ∫ ν in S, ((planarARStencil a b c r).2 : ℂ) *
          ((planarARStencil a b c s).2 : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I *
            ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) *
              ν.1 +
              (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) *
                ν.2)) * (fX ν : ℂ))) =
        ∑ r : Fin 4, ∫ ν in S, ∑ s : Fin 4, ((planarARStencil a b c r).2 : ℂ) *
          ((planarARStencil a b c s).2 : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I *
            ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) *
              ν.1 +
              (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) *
                ν.2)) * (fX ν : ℂ)) :=
      Finset.sum_congr rfl fun r _ ↦ (integral_finsetSum Finset.univ fun s _ ↦ hint r s).symm
    rw [hswap1, ← integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hint r s]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
    dsimp only
    have hpulled :
        (∑ r : Fin 4, ∑ s : Fin 4, ((planarARStencil a b c r).2 : ℂ) *
          ((planarARStencil a b c s).2 : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I *
            ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) *
              ν.1 +
              (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) *
                ν.2)) * (fX ν : ℂ))) =
        (∑ r : Fin 4, ∑ s : Fin 4, ((planarARStencil a b c r).2 : ℂ) *
          ((planarARStencil a b c s).2 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).1 : ℝ) *
              ν.1 +
              (((h₁, h₂) - (planarARStencil a b c r).1 + (planarARStencil a b c s).1).2 : ℝ) *
                ν.2))) * (fX ν : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hpulled, sum_planarARStencil_exp_eq_exp_mul_planarDenom a b c h₁ h₂ ν]
    ring
  exact ⟨hsd, fun fε hfε ↦ hfε.ae_eq hsd⟩

/-! ### White-noise spectral density and spectral measure -/

private lemma integral_exp_planarFreqBox (h₁ h₂ : ℤ) :
    ∫ ν in planarFreqBox,
      Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) =
      if (h₁, h₂) = (0, 0) then 1 else 0 := by
  have hint1d (n : ℤ) :
      ∫ x in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * n * x) = if n = 0 then 1 else 0 := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    split_ifs with hn
    · subst hn; simp; norm_num
    · have hc : (2 * Real.pi * Complex.I * n : ℂ) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero)
          (Int.cast_ne_zero.mpr hn)
      have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt
            (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t) /
              (2 * Real.pi * Complex.I * n))
            (Complex.exp (2 * Real.pi * Complex.I * n * x)) x := fun x _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * Complex.I * n : ℂ) * t)
            (2 * Real.pi * Complex.I * n) x := by
          simpa [mul_one] using ((hasDerivAt_id x).ofReal_comp).const_mul
            (2 * Real.pi * Complex.I * n : ℂ)
        exact (hlin.cexp.div_const (2 * Real.pi * Complex.I * n)).congr_deriv
          (mul_div_cancel_right₀ _ hc)
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t)) volume (-1 / 2) (1 / 2) :=
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * n * t)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hend :
          Complex.exp (2 * Real.pi * Complex.I * n * ((1 / 2 : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * n * ((-1 / 2 : ℝ) : ℂ)) := by
        have hsplit :
            (2 * Real.pi * Complex.I * n * ((1 / 2 : ℝ) : ℂ)) =
              (2 * Real.pi * Complex.I * n * ((-1 / 2 : ℝ) : ℂ)) +
                (n : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hend, sub_self]
  have hint_box :
      IntegrableOn
        (fun ν : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)))
        planarFreqBox volume := by
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc ∫⁻ ν in planarFreqBox,
          ‖Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2))‖ₑ
        ≤ ∫⁻ _ in planarFreqBox, 1 := lintegral_mono fun ν ↦ by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * ((h₁ : ℂ) * ν.1 + (h₂ : ℂ) * ν.2) =
            (((2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            ← eNorm_norm, Complex.norm_exp_ofReal_mul_I, eNorm_one]
      _ = volume planarFreqBox := by simp
      _ < ⊤ := by simp
  rw [planarFreqBox_def, Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod _ (by rwa [← Measure.volume_eq_prod ℝ ℝ, ← planarFreqBox_def])]
  have hsplit_exp :
      (∫ x in Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∫ y in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (h₁ * x + h₂ * y))) =
      (∫ x in Set.Ioc (-1 / 2 : ℝ) (1 / 2), Complex.exp (2 * Real.pi * Complex.I * h₁ * x)) *
        ∫ y in Set.Ioc (-1 / 2 : ℝ) (1 / 2), Complex.exp (2 * Real.pi * Complex.I * h₂ * y) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1; ring
  rw [hsplit_exp, hint1d h₁, hint1d h₂]
  by_cases hh₁ : h₁ = 0 <;> by_cases hh₂ : h₂ = 0 <;> simp [hh₁, hh₂]

/-- Nonnegativity $\sigma^2 \ge 0$ of the variance parameter of planar white noise. -/
theorem IsPlanarWhiteNoise.nonneg {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    (hε : IsPlanarWhiteNoise ε σSq P) : 0 ≤ σSq := by
  rw [← hε.variance_eq (0, 0)]
  exact variance_nonneg _ _

/-- Planar white noise with variance $\sigma^2$ has constant spectral density
$f_\epsilon(\nu) = \sigma^2$. -/
theorem IsPlanarWhiteNoise.hasPlanarSpectralDensity {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    (hε : IsPlanarWhiteNoise ε σSq P) :
    HasPlanarSpectralDensity ε (fun _ ↦ σSq) P := by
  refine ⟨integrableOn_const (by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)), fun h₁ h₂ ↦ ?_⟩
  rw [volume_restrict_Icc_prod_eq_planarFreqBox, integral_mul_const, integral_exp_planarFreqBox,
    hε.planarAutocov_eq]
  split_ifs <;> simp

/-- For planar white noise with variance $\sigma^2$, the Bochner spectral measure on
$(-1/2, 1/2]^2$ equals `(volume.restrict planarFreqBox).withDensity (fun _ ↦ ENNReal.ofReal σSq)`
and `ENNReal.ofReal σSq • volume.restrict planarFreqBox`. -/
theorem IsPlanarWhiteNoise.spectralMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : IsPlanarWhiteNoise ε σSq P) :
    hε.isPlanarStationary.spectralMeasure =
      (volume.restrict planarFreqBox).withDensity (fun _ ↦ ENNReal.ofReal σSq) ∧
      hε.isPlanarStationary.spectralMeasure =
        ENNReal.ofReal σSq • volume.restrict planarFreqBox := by
  have h1 := hε.isPlanarStationary.spectralMeasure_eq_withDensity_of_hasPlanarSpectralDensity
    hε.hasPlanarSpectralDensity (Filter.Eventually.of_forall fun _ ↦ hε.nonneg)
  refine ⟨h1, ?_⟩
  rw [h1, withDensity_const]

/-- Conversely, a zero-mean wide-sense stationary planar field with constant spectral density
$\sigma^2$ is a planar white noise field with variance $\sigma^2$. -/
theorem isPlanarWhiteNoise_of_integral_eq_zero_of_hasPlanarSpectralDensity_const
    {Ω : Type*} [MeasurableSpace Ω] {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    (hstat : IsPlanarStationary ε P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, ε p ω ∂P = 0)
    (hsd : HasPlanarSpectralDensity ε (fun _ ↦ σSq) P) :
    IsPlanarWhiteNoise ε σSq P := by
  have hcov (h₁ h₂ : ℤ) :
      planarAutocov ε P (h₁, h₂) = if (h₁, h₂) = (0, 0) then σSq else 0 := by
    apply Complex.ofReal_inj.mp
    rw [hsd.2 h₁ h₂, volume_restrict_Icc_prod_eq_planarFreqBox, integral_mul_const,
      integral_exp_planarFreqBox]
    split_ifs <;> simp
  refine ⟨hstat.memLp, hmean, fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [← hstat.planarAutocov_zero_eq_variance p, hcov 0 0]
    simp
  · rw [hstat.cov_eq_planarAutocov p q, show p - q = ((p - q).1, (p - q).2) from rfl,
      hcov (p - q).1 (p - q).2, ite_eq_right_iff]
    intro hzero
    exact (hpq (sub_eq_zero.mp (Prod.ext (Prod.mk.inj hzero).1 (Prod.mk.inj hzero).2))).elim

end Papers.arxiv_2402_01563
