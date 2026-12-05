module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10873.NonlocalApplications
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# 1D Box-Kernel Nonlocal Hamiltonian Model and Short-Time Escape Mass

This module constructs the 1D nonlocal convolution model `boxJ(z) = 1_{[-2, 2]}(z) / 2`,
`boxK(x, y) = boxJ(x - y)` on `L²(ℝ)` (`EuclideanSpace ℝ (Fin 1)`), together with coordinate
interval `L²` indicators (`coordLp`), spatial restriction maps (`cutLp`), translation equivariance
of the free Stone propagator (`freePropagator_translateLp`), and the short-time exterior mass
lower bound (`tailWitness_lower_bound`) used to refute linear-RHS `(locEstL2)` and `(tailEst)` in
`ErrataWitnessesTail.lean` for Jingxuan Zhang, *"Spectral localization estimates for abstract
linear Schrödinger equations"*, `arXiv:2409.10873v1`, in Lean with standard axioms.

## Main declarations

* **1D coordinate intervals, shifts, and `L²` cutoffs:**
  `coordIcc`, `mem_coordIcc_iff`, `measurableSet_coordIcc`, `volume_coordIcc`,
  `volumeReal_coordIcc`, `volume_coordIcc_ne_top`, `norm_euclidOne`, `centerVec`,
  `centerVec_apply`, `centerVec_zero`, `closedBall_centerVec_eq_coordIcc`, `coordLp`,
  `coeFn_coordLp`, `norm_coordLp`, `cutLp`, `norm_cutLp`, `cutLp_zero`, `cutLp_add`, `cutLp_sum`.
* **Box convolution model, translation equivariance, and escape mass:**
  `boxJ`, `boxJ_eq`, `boxK`, `boxK_eq`, `boxJ_moments`, `boxJ_moment_one_le`,
  `aestronglyMeasurable_boxK`, `boxK_symm`, `boxK_schur_row`, `boxK_schur_col`,
  `nonlocalPMap_proof_indep`, `freePropagator_eq_of_eq`, `freePropagator_translateLp`,
  `tailWitness_lower_bound`.

## Source correspondence

* Supports Erratum #7 (`MVENonLoc7.tex`, Section 1, Eqs. `(locEstL2)` and `(tailEst)`,
  lines 475–490).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal ContDiff BigOperators Interval

/-! ### 1. Shared 1D Euclidean Helpers, Cutoffs, and Kernel Inner-Product Lower Bound -/

section TailHelpers

private def euclidOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volumePreserving_euclidOneEquiv :
    MeasurePreserving euclidOneEquiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- Coordinate slab `{x : ℝ¹ | x 0 ∈ [a, b]}` in `EuclideanSpace ℝ (Fin 1)`. -/
def coordIcc (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc a b}

@[simp] theorem mem_coordIcc_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ coordIcc a b ↔ x 0 ∈ Set.Icc a b := Iff.rfl

/-- `coordIcc a b` is measurable in `EuclideanSpace ℝ (Fin 1)`. -/
theorem measurableSet_coordIcc (a b : ℝ) : MeasurableSet (coordIcc a b) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Icc

private lemma coordIcc_eq_preimage (a b : ℝ) :
    coordIcc a b = euclidOneEquiv ⁻¹' Set.Icc a b := by
  ext x
  simp [coordIcc, euclidOneEquiv, MeasurableEquiv.funUnique]

/-- Lebesgue measure of `coordIcc a b` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem volume_coordIcc (a b : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (coordIcc a b) = ENNReal.ofReal (b - a) := by
  rw [coordIcc_eq_preimage,
    volumePreserving_euclidOneEquiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc]

/-- Real-valued Lebesgue measure of `coordIcc a b` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem volumeReal_coordIcc (a b : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (coordIcc a b) =
      (ENNReal.ofReal (b - a)).toReal := by
  rw [Measure.real_def, volume_coordIcc]

/-- Every coordinate interval `coordIcc a b` has finite Lebesgue measure. -/
theorem volume_coordIcc_ne_top (a b : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (coordIcc a b) ≠ ⊤ := by
  rw [volume_coordIcc]
  exact ENNReal.ofReal_ne_top

/-- Euclidean norm on `EuclideanSpace ℝ (Fin 1)` equals `|x 0|`. -/
theorem norm_euclidOne (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.sqrt_sq_eq_abs]

/-- Vector in `EuclideanSpace ℝ (Fin 1)` with coordinate `r`. -/
@[expose] def centerVec (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

@[simp] theorem centerVec_apply (r : ℝ) (i : Fin 1) : centerVec r i = r := rfl

@[simp] theorem centerVec_zero : centerVec 0 = 0 := by
  ext i; simp [centerVec]

/-- Closed ball centered at `centerVec r` with radius `s` equals `coordIcc (r - s) (r + s)`. -/
theorem closedBall_centerVec_eq_coordIcc (r s : ℝ) :
    Metric.closedBall (centerVec r) s = coordIcc (r - s) (r + s) := by
  ext x
  rw [Metric.mem_closedBall, dist_eq_norm, norm_euclidOne]
  change |x 0 - r| ≤ s ↔ x 0 ∈ Set.Icc (r - s) (r + s)
  rw [abs_sub_le_iff, Set.mem_Icc]
  constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- Unit `L²(ℝ)` indicator function of `coordIcc a b`. -/
def coordLp (a b : ℝ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  indicatorConstLp (s := coordIcc a b) 2 (measurableSet_coordIcc a b)
    (volume_coordIcc_ne_top a b) (1 : ℂ)

/-- Almost-everywhere evaluation of `coordLp a b`. -/
theorem coeFn_coordLp (a b : ℝ) :
    (coordLp a b : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
      (coordIcc a b).indicator (fun _ ↦ (1 : ℂ)) :=
  indicatorConstLp_coeFn

/-- `L²` norm of `coordLp a b` when `a ≤ b`. -/
theorem norm_coordLp {a b : ℝ} (hab : a ≤ b) : ‖coordLp a b‖ = Real.sqrt (b - a) := by
  dsimp only [coordLp]
  rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul,
    volumeReal_coordIcc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofNat,
    Real.sqrt_eq_rpow]

/-- Indicator truncation of an `L²(ℝ)` element to a measurable set `S`. -/
def cutLp (S : Set (EuclideanSpace ℝ (Fin 1))) (hS : MeasurableSet S)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  ((Lp.memLp g).indicator hS.nullMeasurableSet).toLp (S.indicator g)

/-- Squared `L²` norm of `cutLp S hS g` equals the set integral `∫_S ‖g(x)‖² dx`. -/
theorem norm_cutLp (S : Set (EuclideanSpace ℝ (Fin 1))) (hS : MeasurableSet S)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    ‖cutLp S hS g‖ ^ 2 = ∫ x in S, ‖(g : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume :=
  norm_sq_indicatorLp_eq_setIntegral volume hS g

@[simp] theorem cutLp_zero (S : Set (EuclideanSpace ℝ (Fin 1))) (hS : MeasurableSet S) :
    cutLp S hS 0 = 0 := by
  refine Lp.ext ?_
  filter_upwards [((Lp.memLp (0 : Lp ℂ 2 volume)).indicator hS.nullMeasurableSet).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))] with x hx h0
  conv_lhs => dsimp only [cutLp]
  rw [hx, h0, Pi.zero_apply]
  by_cases hmem : x ∈ S
  · rw [Set.indicator_of_mem hmem, h0]; rfl
  · rw [Set.indicator_of_notMem hmem]

/-- Additivity of spatial truncation `cutLp S hS`. -/
theorem cutLp_add (S : Set (EuclideanSpace ℝ (Fin 1))) (hS : MeasurableSet S)
    (u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    cutLp S hS (u + v) = cutLp S hS u + cutLp S hS v := by
  refine Lp.ext ?_
  filter_upwards [((Lp.memLp (u + v)).indicator hS.nullMeasurableSet).coeFn_toLp,
    Lp.coeFn_add (cutLp S hS u) (cutLp S hS v),
    ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
    ((Lp.memLp v).indicator hS.nullMeasurableSet).coeFn_toLp,
    Lp.coeFn_add u v] with x huv hsum hu hv huv'
  conv_lhs => dsimp only [cutLp]
  rw [huv, hsum, Pi.add_apply]
  dsimp only [cutLp]
  rw [hu, hv]
  by_cases hmem : x ∈ S
  · simp only [Set.indicator_of_mem hmem]
    exact huv'
  · simp only [Set.indicator_of_notMem hmem, add_zero]

/-- Finite-sum compatibility of spatial truncation `cutLp S hS`. -/
theorem cutLp_sum {ι : Type*} (s : Finset ι) (S : Set (EuclideanSpace ℝ (Fin 1)))
    (hS : MeasurableSet S) (g : ι → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    cutLp S hS (∑ i ∈ s, g i) = ∑ i ∈ s, cutLp S hS (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [cutLp_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cutLp_add, ih]

private lemma re_inner_coordLp_scalarKernelCLM_ge
    {K' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ}
    (hK' : AEStronglyMeasurable (uncurry K') (volume.prod volume)) {A B : ℝ≥0}
    (hA' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ y, ‖K' x y‖ₑ ∂volume ≤ A)
    (hB' : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ x, ‖K' x y‖ₑ ∂volume ≤ B)
    {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' c : ℝ}
    (ha₁ : a₁ ≤ a₁') (ha₁' : a₁' ≤ b₁') (hb₁ : b₁' ≤ b₁)
    (ha₂ : a₂ ≤ a₂') (ha₂' : a₂' ≤ b₂') (hb₂ : b₂' ≤ b₂)
    (hnonneg : ∀ x ∈ coordIcc a₁ b₁, ∀ y ∈ coordIcc a₂ b₂,
      (K' x y).im = 0 ∧ 0 ≤ (K' x y).re)
    (hlower : ∀ x ∈ coordIcc a₁' b₁', ∀ y ∈ coordIcc a₂' b₂', c ≤ (K' x y).re) :
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    c * (b₁' - a₁') * (b₂' - a₂') ≤
      (⟪coordLp a₁ b₁, scalarKernelCLM K' 2 hK' hA' hB' (coordLp a₂ b₂)⟫_ℂ).re := by
  intro _
  set T := scalarKernelCLM K' 2 hK' hA' hB'
  rw [L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := (coordIcc a₁ b₁).indicator fun x ↦
    ∫ y, (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re ∂volume
  have h_ae : (fun x ↦ Complex.reCLM ⟪(coordLp a₁ b₁ : _ → ℂ) x, (T (coordLp a₂ b₂) : _ → ℂ) x⟫_ℂ)
      =ᵐ[volume] F := by
    filter_upwards [coeFn_scalarKernelCLM (hK := hK') (hA := hA') (hB := hB') (coordLp a₂ b₂),
      ae_integrable_scalarKernel_mul hK' hA' hB' (coordLp a₂ b₂),
      coeFn_coordLp a₁ b₁] with x hTx hint hx1
    rw [Complex.reCLM_apply, RCLike.inner_apply, hx1]
    dsimp only [F]
    by_cases hmem : x ∈ coordIcc a₁ b₁
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, map_one, mul_one, hTx,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
      rfl
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, map_zero, mul_zero,
        Complex.zero_re]
  have hF_int : Integrable F volume :=
    (Complex.reCLM.integrable_comp (L2.integrable_inner _ _)).congr h_ae
  rw [integral_congr_ae h_ae]
  have hF_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), 0 ≤ F x := by
    refine .of_forall fun x ↦ ?_
    dsimp only [F]
    by_cases hmem : x ∈ coordIcc a₁ b₁
    · rw [Set.indicator_of_mem hmem]
      refine integral_nonneg_of_ae (show ∀ᵐ y ∂volume,
          0 ≤ (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re from ?_)
      filter_upwards [coeFn_coordLp a₂ b₂] with y hy
      rw [hy]
      by_cases hym : y ∈ coordIcc a₂ b₂
      · rw [Set.indicator_of_mem hym, mul_one]
        exact (hnonneg x hmem y hym).2
      · rw [Set.indicator_of_notMem hym, mul_zero, Complex.zero_re]
    · rw [Set.indicator_of_notMem hmem]
  have hF_ae : ∀ᵐ x ∂(volume.restrict (coordIcc a₁' b₁')), c * (b₂' - a₂') ≤ F x := by
    rw [ae_restrict_iff' (measurableSet_coordIcc a₁' b₁')]
    filter_upwards [ae_integrable_scalarKernel_mul hK' hA' hB' (coordLp a₂ b₂)] with x hint_c hx
    have hmem1 : x ∈ coordIcc a₁ b₁ := ⟨ha₁.trans hx.1, hx.2.trans hb₁⟩
    dsimp only [F]
    rw [Set.indicator_of_mem hmem1]
    have hint_y : Integrable (fun y ↦ (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re) volume :=
      Complex.reCLM.integrable_comp hint_c
    have hsub : coordIcc a₂' b₂' ⊆ coordIcc a₂ b₂ := fun y hy ↦ ⟨ha₂.trans hy.1, hy.2.trans hb₂⟩
    have hy_nonneg : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        0 ≤ (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re := by
      filter_upwards [coeFn_coordLp a₂ b₂] with y hy
      rw [hy]
      by_cases hym : y ∈ coordIcc a₂ b₂
      · rw [Set.indicator_of_mem hym, mul_one]
        exact (hnonneg x hmem1 y hym).2
      · rw [Set.indicator_of_notMem hym, mul_zero, Complex.zero_re]
    have hmono1 : ∫ y in coordIcc a₂' b₂',
          (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re ∂volume ≤
        ∫ y, (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re ∂volume :=
      setIntegral_le_integral hint_y hy_nonneg
    have hconst : ∫ _ in coordIcc a₂' b₂', c ∂volume = c * (b₂' - a₂') := by
      rw [setIntegral_const, smul_eq_mul, volumeReal_coordIcc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ha₂'), mul_comm]
    have hmono2 : ∫ _ in coordIcc a₂' b₂', c ∂volume ≤
        ∫ y in coordIcc a₂' b₂', (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re ∂volume := by
      refine setIntegral_mono_ae_restrict
        (integrableOn_const (volume_coordIcc_ne_top a₂' b₂') eNorm_ne_top) hint_y.integrableOn ?_
      change ∀ᵐ y ∂(volume.restrict (coordIcc a₂' b₂')),
        c ≤ (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re
      rw [ae_restrict_iff' (measurableSet_coordIcc a₂' b₂')]
      filter_upwards [coeFn_coordLp a₂ b₂] with y hy hym'
      rw [hy, Set.indicator_of_mem (hsub hym'), mul_one]
      exact hlower x hx y hym'
    linarith
  calc c * (b₁' - a₁') * (b₂' - a₂')
      = ∫ _ in coordIcc a₁' b₁', (c * (b₂' - a₂')) ∂volume := by
        rw [setIntegral_const, smul_eq_mul, volumeReal_coordIcc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ha₁')]
        ring
    _ ≤ ∫ x in coordIcc a₁' b₁', F x ∂volume :=
        setIntegral_mono_ae_restrict
          (integrableOn_const (volume_coordIcc_ne_top a₁' b₁') eNorm_ne_top)
          hF_int.integrableOn hF_ae
    _ ≤ ∫ x, F x ∂volume := setIntegral_le_integral hF_int hF_nonneg

end TailHelpers

/-! ### 2. Concrete Kernel Model `J`, Translation Equivariance, and Short-Time Escape Mass -/

section TailModel

/-- Box radial convolution profile `J(z) = 1_{[-2, 2]}(z) / 2` on `ℝ¹`. -/
@[expose] def boxJ (z : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  if |z 0| ≤ 2 then ((1 / 2 : ℝ) : ℂ) else 0

/-- Definitional formula for `boxJ`. -/
theorem boxJ_eq :
    boxJ = fun z : EuclideanSpace ℝ (Fin 1) ↦ if |z 0| ≤ 2 then ((1 / 2 : ℝ) : ℂ) else 0 :=
  rfl

/-- Difference convolution kernel `boxK x y = boxJ (x - y)` on `ℝ¹`. -/
@[expose] def boxK (x y : EuclideanSpace ℝ (Fin 1)) : ℂ := boxJ (x - y)

/-- Definitional formula for `boxK`. -/
theorem boxK_eq :
    boxK = fun x y : EuclideanSpace ℝ (Fin 1) ↦ boxJ (x - y) :=
  rfl

private lemma boxJ_eq_indicator :
    boxJ = (coordIcc (-2) 2).indicator (fun _ ↦ ((1 / 2 : ℝ) : ℂ)) := by
  ext z
  by_cases hz : |z 0| ≤ 2
  · rw [Set.indicator_of_mem (abs_le.mp hz)]
    simp [boxJ, hz]
  · rw [Set.indicator_of_notMem (fun hm ↦ hz (abs_le.mpr hm))]
    simp [boxJ, hz]

private lemma aestronglyMeasurable_boxJ : AEStronglyMeasurable boxJ volume := by
  rw [boxJ_eq_indicator]
  exact aestronglyMeasurable_const.indicator (measurableSet_coordIcc (-2) 2)

/-- Polynomial moments `‖z‖ ^ m * ‖boxJ z‖` are integrable for `0 ≤ m ≤ 2`. -/
theorem boxJ_moments :
    ∀ m ∈ Finset.Icc 0 (1 + 1),
      Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ m * ‖boxJ z‖) volume := by
  intro m _
  have hdom : Integrable ((coordIcc (-2) 2).indicator
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) ^ m / 2)) volume :=
    (integrableOn_const (volume_coordIcc_ne_top (-2) 2) eNorm_ne_top).integrable_indicator
      (measurableSet_coordIcc (-2) 2)
  refine hdom.mono' ((continuous_norm.aestronglyMeasurable.pow m).mul
      aestronglyMeasurable_boxJ.norm) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_euclidOne]
  by_cases hz : |z 0| ≤ 2
  · rw [Set.indicator_of_mem (abs_le.mp hz)]
    have hJz : ‖boxJ z‖ = 1 / 2 := by simp [boxJ, hz]
    rw [hJz, one_div, ← div_eq_mul_inv]
    gcongr
  · rw [Set.indicator_of_notMem (fun hm ↦ hz (abs_le.mpr hm))]
    have hJz : ‖boxJ z‖ = 0 := by simp [boxJ, hz]
    simp [hJz]

private lemma boxJ_moment_zero :
    ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 0 * ‖boxJ z‖ ∂volume = 2 := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 0 * ‖boxJ z‖) =
      (coordIcc (-2) 2).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
    ext z
    by_cases hz : |z 0| ≤ 2
    · rw [Set.indicator_of_mem (abs_le.mp hz), pow_zero, one_mul]
      simp [boxJ, hz]
    · rw [Set.indicator_of_notMem (fun hm ↦ hz (abs_le.mpr hm)), pow_zero, one_mul]
      simp [boxJ, hz]
  rw [heq, integral_indicator (measurableSet_coordIcc (-2) 2), setIntegral_const, smul_eq_mul,
    volumeReal_coordIcc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- First moment `∫ ‖z‖¹ ‖boxJ z‖ dz ≤ 4`. -/
theorem boxJ_moment_one_le :
    ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 1 * ‖boxJ z‖ ∂volume ≤ 4 := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 1 * ‖boxJ z‖) volume :=
    boxJ_moments 1 (by simp)
  have hdom : Integrable ((coordIcc (-2) 2).indicator
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))) volume :=
    (integrableOn_const (volume_coordIcc_ne_top (-2) 2) eNorm_ne_top).integrable_indicator
      (measurableSet_coordIcc (-2) 2)
  have hval : ∫ z : EuclideanSpace ℝ (Fin 1),
      (coordIcc (-2) 2).indicator (fun _ ↦ (1 : ℝ)) z ∂volume = 4 := by
    rw [integral_indicator (measurableSet_coordIcc (-2) 2), setIntegral_const, smul_eq_mul,
      volumeReal_coordIcc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [← hval]
  refine integral_mono hint hdom fun z ↦ ?_
  rw [pow_one, norm_euclidOne]
  by_cases hz : |z 0| ≤ 2
  · rw [Set.indicator_of_mem (abs_le.mp hz)]
    have hJz : ‖boxJ z‖ = 1 / 2 := by simp [boxJ, hz]
    rw [hJz]
    linarith
  · rw [Set.indicator_of_notMem (fun hm ↦ hz (abs_le.mpr hm))]
    have hJz : ‖boxJ z‖ = 0 := by simp [boxJ, hz]
    simp [hJz]

/-- Product-measurability of `uncurry boxK`. -/
theorem aestronglyMeasurable_boxK :
    AEStronglyMeasurable (uncurry boxK) (volume.prod volume) :=
  aestronglyMeasurable_sub_kernel aestronglyMeasurable_boxJ

/-- Conjugate symmetry `boxK y x = conj (boxK x y)`. -/
theorem boxK_symm :
    ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin 1))).prod volume),
      boxK p.2 p.1 = starRingEnd ℂ (boxK p.1 p.2) := .of_forall fun p ↦ by
  change boxJ (p.2 - p.1) = starRingEnd ℂ (boxJ (p.1 - p.2))
  by_cases h : |p.1 0 - p.2 0| ≤ 2
  · have h' : |p.2 0 - p.1 0| ≤ 2 := by rwa [abs_sub_comm]
    simp only [boxJ, PiLp.sub_apply, h, h', ↓reduceIte]
    exact (Complex.conj_ofReal _).symm
  · have h' : ¬ |p.2 0 - p.1 0| ≤ 2 := by rwa [abs_sub_comm]
    simp [boxJ, h, h']

/-- Row Schur bound `∫⁻ y, ‖boxK x y‖ₑ dy ≤ 2`. -/
theorem boxK_schur_row :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ y, ‖boxK x y‖ₑ ∂volume ≤ (2 : ℝ≥0) := by
  have hr := (radialConvolution_moment_schur boxJ_moments).1
  simpa only [boxK, boxJ_moment_zero, Real.toNNReal_ofNat] using hr

/-- Column Schur bound `∫⁻ x, ‖boxK x y‖ₑ dx ≤ 2`. -/
theorem boxK_schur_col :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ x, ‖boxK x y‖ₑ ∂volume ≤ (2 : ℝ≥0) := by
  have hc := (radialConvolution_moment_schur boxJ_moments).2.1
  simpa only [boxK, boxJ_moment_zero, Real.toNNReal_ofNat] using hc

/-- Proof irrelevance of measurability and Schur witnesses in `nonlocalPMap W K`. -/
theorem nonlocalPMap_proof_indep {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] (W : Lp ℂ ∞ μ) (K : α → α → ℂ)
    {hK₁ hK₂ : AEStronglyMeasurable (uncurry K) (μ.prod μ)}
    {A₁ B₁ A₂ B₂ : ℝ≥0}
    {hA₁ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A₁} {hB₁ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B₁}
    {hA₂ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A₂} {hB₂ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B₂} :
    nonlocalPMap W K hK₁ hA₁ hB₁ = nonlocalPMap W K hK₂ hA₂ hB₂ := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hclm : scalarKernelCLM K 2 hK₁ hA₁ hB₁ = scalarKernelCLM K 2 hK₂ hA₂ hB₂ := by
    ext1 u
    rw [scalarKernelCLM_eq_iff]
    exact (coeFn_scalarKernelCLM u).symm
  change (Lp.mulOp (E := ℂ) (p := 2) W - scalarKernelCLM K 2 hK₁ hA₁ hB₁).toLinearMap.toPMap ⊤ =
    (Lp.mulOp (E := ℂ) (p := 2) W - scalarKernelCLM K 2 hK₂ hA₂ hB₂).toLinearMap.toPMap ⊤
  rw [hclm]

/-- Congruence of `LinearPMap.freePropagator` under operator equality. -/
theorem freePropagator_eq_of_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B : H →ₗ.[ℂ] H) (hAB : A = B)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    LinearPMap.freePropagator A hA = LinearPMap.freePropagator B hB := by
  subst hAB; rfl

private lemma nonlocalOp_zero_norm_le :
    ‖nonlocalOp (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
      aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col‖ ≤ 2 := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h0 : Lp.mulOp (E := ℂ) (p := 2)
      (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) = 0 := by ext1 u; simp
  change ‖Lp.mulOp (E := ℂ) (p := 2)
      (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) -
    scalarKernelCLM boxK 2 aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col‖ ≤ 2
  rw [h0, zero_sub, norm_neg]
  exact norm_scalarKernelCLM_le_max.trans (by norm_num)

private lemma translateLp_complex_smul (h : EuclideanSpace ℝ (Fin 1)) (c : ℂ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    Measure.translateLp volume 2 h (c • u) = c • Measure.translateLp volume 2 h u := by
  refine Lp.ext ?_
  have hc1 := Measure.coeFn_translateLp (mu := volume) (p := 2) h (c • u)
  have hc2 := Measure.coeFn_translateLp (mu := volume) (p := 2) h u
  have hsm1 := Lp.coeFn_smul c u
  have hsm2 := Lp.coeFn_smul c (Measure.translateLp volume 2 h u)
  have hq : ((fun x ↦ (c • u : _ → ℂ) (x + h)) =ᵐ[volume]
      fun x ↦ c * (u : _ → ℂ) (x + h)) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hsm1
  filter_upwards [hc1, hc2, hq, hsm2] with x hx1 hx2 hqx hs2
  rw [hx1, Function.comp_apply, hqx, hs2, Pi.smul_apply, smul_eq_mul, hx2, Function.comp_apply]

private lemma translateLp_nonlocalOp (h : EuclideanSpace ℝ (Fin 1))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    let T := nonlocalOp (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
      aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col
    Measure.translateLp volume 2 h (T u) = T (Measure.translateLp volume 2 h u) := by
  intro T
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h0 : Lp.mulOp (E := ℂ) (p := 2)
      (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) = 0 := by ext1 v; simp
  have hT_eq (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
      T v = -(scalarKernelCLM boxK 2 aestronglyMeasurable_boxK
        boxK_schur_row boxK_schur_col v) := by
    change (Lp.mulOp (E := ℂ) (p := 2)
        (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) - _) v = _
    rw [sub_apply, h0, zero_apply, zero_sub]
  rw [hT_eq u, hT_eq (Measure.translateLp volume 2 h u)]
  refine Lp.ext ?_
  have htr_sub := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
    (coeFn_scalarKernelCLM (hK := aestronglyMeasurable_boxK)
      (hA := boxK_schur_row) (hB := boxK_schur_col) u)
  filter_upwards [Measure.coeFn_translateLp h (-(scalarKernelCLM boxK 2 aestronglyMeasurable_boxK
      boxK_schur_row boxK_schur_col u)),
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_neg (scalarKernelCLM boxK 2 aestronglyMeasurable_boxK
        boxK_schur_row boxK_schur_col u)),
    htr_sub,
    Lp.coeFn_neg (scalarKernelCLM boxK 2 aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col
      (Measure.translateLp volume 2 h u)),
    coeFn_scalarKernelCLM (hK := aestronglyMeasurable_boxK)
      (hA := boxK_schur_row) (hB := boxK_schur_col) (Measure.translateLp volume 2 h u)] with
    x hx1 hqn hts hxneg hsc
  rw [hx1, hqn, Function.comp_apply, Pi.neg_apply, hxneg, Pi.neg_apply, hsc]
  congr 1
  have hts' : (scalarKernelCLM boxK 2 aestronglyMeasurable_boxK
      boxK_schur_row boxK_schur_col u : _ → ℂ) (x + h) =
      ∫ y, boxK (x + h) y * (u : _ → ℂ) y ∂volume := hts
  rw [hts']
  have hshift : ∫ y, boxK (x + h) y * (u : _ → ℂ) y ∂volume =
      ∫ y, boxK (x + h) (y + h) * (u : _ → ℂ) (y + h) ∂volume :=
    (integral_add_right_eq_self (fun y ↦ boxK (x + h) y * (u : _ → ℂ) y) h).symm
  rw [hshift]
  refine integral_congr_ae ?_
  filter_upwards [Measure.coeFn_translateLp h u] with y hy
  have hker : boxK (x + h) (y + h) = boxK x y := by simp [boxK]
  rw [hker, hy, Function.comp_apply]

/-- Translation equivariance of `LinearPMap.freePropagator` for the box convolution Hamiltonian
`H₀ = nonlocalPMap 0 boxK`. -/
theorem freePropagator_translateLp (t : ℝ) (h : EuclideanSpace ℝ (Fin 1))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    let H₀ := nonlocalPMap (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
      aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col
    let hH₀ : IsSelfAdjoint H₀ := isSelfAdjoint_nonlocalPMap (by simp)
      aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col boxK_symm
    LinearPMap.freePropagator H₀ hH₀ t (Measure.translateLp volume 2 h g) =
      Measure.translateLp volume 2 h (LinearPMap.freePropagator H₀ hH₀ t g) := by
  intro H₀ hH₀
  let T := nonlocalOp (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
    aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col
  let V0 : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := 0
  have hVs : ∀ z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      Continuous (fun τ : ℝ ↦ V0 τ z) := fun _ ↦ continuous_const
  have hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V0 τ‖ ≤ M :=
    fun _ _ ↦ ⟨0, fun _ _ ↦ by simp [V0]⟩
  let ψ : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    fun τ ↦ Measure.translateLp volume 2 h (LinearPMap.freePropagator H₀ hH₀ τ g)
  have hderiv : ∀ τ : ℝ,
      HasDerivAt ψ (-Complex.I • (H₀ ⟨ψ τ, trivial⟩ + V0 τ (ψ τ))) τ := by
    intro τ
    have hd_free := LinearPMap.hasDerivAt_freePropagator H₀ hH₀ ⟨g, trivial⟩ τ
    have hd_tr := (Measure.translateLp (F := ℂ) volume 2
      h).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ hd_free
    refine hd_tr.congr_deriv ?_
    change Measure.translateLp volume 2 h
        (-Complex.I • T (LinearPMap.freePropagator H₀ hH₀ τ g)) =
      -Complex.I • (T (ψ τ) + 0)
    rw [add_zero, translateLp_complex_smul, translateLp_nonlocalOp]
  have huniq := LinearPMap.eq_interactionTimeDepPropagator_apply_of_weak H₀ hH₀ hVs hVb
    (s := 0) (fun _ ↦ trivial) hderiv t
  have hprop0 : LinearPMap.interactionTimeDepPropagator H₀ hH₀ V0 hVs hVb t 0 (ψ 0) =
      LinearPMap.freePropagator H₀ hH₀ t (Measure.translateLp volume 2 h g) := by
    change LinearPMap.interactionTimeDepPropagator H₀ hH₀ 0 _ _ t 0 (ψ 0) = _
    rw [LinearPMap.interactionTimeDepPropagator_zero, sub_zero]
    simp [ψ]
  exact (huniq.trans hprop0).symm

/-- Quantitative short-time exterior escape mass for `freePropagator H₀ (1 / 100) (coordLp (-1) 1)`
on `coordIcc (5 / 4) (3 / 2)`: `10⁻⁶ < ∫_{[5/4, 3/2]} |U₀(1/100) 1_{[-1, 1]}(x)|² dx`. -/
theorem tailWitness_lower_bound :
    let H₀ := nonlocalPMap (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
      aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col
    let hH₀ : IsSelfAdjoint H₀ := isSelfAdjoint_nonlocalPMap (by simp)
      aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col boxK_symm
    let ψ₁ := coordLp (-1) 1
    let t₀ : ℝ := 1 / 100
    (1 / 1000000 : ℝ) <
      ∫ x in coordIcc (5 / 4) (3 / 2),
        ‖(LinearPMap.freePropagator H₀ hH₀ t₀ ψ₁ :
          EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume := by
  intro H₀ hH₀ ψ₁ t₀
  let T := nonlocalOp (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
    aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col
  let U := fun τ : ℝ ↦ LinearPMap.freePropagator H₀ hH₀ τ ψ₁
  have hU_cont : Continuous U := LinearPMap.continuous_freePropagator_apply H₀ hH₀ ψ₁
  have hU_deriv : ∀ τ : ℝ, HasDerivAt U (-Complex.I • T (U τ)) τ := fun τ ↦
    LinearPMap.hasDerivAt_freePropagator H₀ hH₀ ⟨ψ₁, trivial⟩ τ
  have hU_ftc (τ : ℝ) : U τ - ψ₁ = ∫ s in (0 : ℝ)..τ, (-Complex.I • T (U s)) := by
    have hcont_int : Continuous (fun s : ℝ ↦ -Complex.I • T (U s)) :=
      (continuous_const (y := (-Complex.I : ℂ))).smul (T.continuous.comp hU_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hU_deriv s) (hcont_int.intervalIntegrable 0 τ)
    have hU0 : U 0 = ψ₁ := by simp [U]
    rw [hU0] at hftc
    exact hftc.symm
  have hT_bd : ‖T‖ ≤ 2 := nonlocalOp_zero_norm_le
  have hU_diff_bd (τ : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ t₀) :
      ‖U τ - ψ₁‖ ≤ 2 * t₀ * ‖ψ₁‖ := by
    rw [hU_ftc τ]
    have hbd_s : ∀ s ∈ Ι (0 : ℝ) τ, ‖-Complex.I • T (U s)‖ ≤ 2 * ‖ψ₁‖ := fun s _ ↦ by
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      calc ‖T (U s)‖ ≤ ‖T‖ * ‖U s‖ := T.le_opNorm _
        _ ≤ 2 * ‖ψ₁‖ := by
          have hUs : ‖U s‖ = ‖ψ₁‖ := LinearPMap.norm_freePropagator_apply H₀ hH₀ s ψ₁
          rw [hUs]; exact mul_le_mul_of_nonneg_right hT_bd (norm_nonneg _)
    calc ‖∫ s in (0 : ℝ)..τ, (-Complex.I • T (U s))‖
        ≤ (2 * ‖ψ₁‖) * |τ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
      _ = 2 * τ * ‖ψ₁‖ := by rw [sub_zero, abs_of_nonneg hτ]; ring
      _ ≤ 2 * t₀ * ‖ψ₁‖ := by gcongr
  have hrem_bd : ‖U t₀ - ψ₁ - (-Complex.I * (t₀ : ℂ)) • T ψ₁‖ ≤ 4 * t₀ ^ 2 * ‖ψ₁‖ := by
    have hcont_int : Continuous (fun τ : ℝ ↦ -Complex.I • T (U τ)) :=
      (continuous_const (y := (-Complex.I : ℂ))).smul (T.continuous.comp hU_cont)
    have hconst : (-Complex.I * (t₀ : ℂ)) • T ψ₁ =
        ∫ _ in (0 : ℝ)..t₀, (-Complex.I • T ψ₁) := by
      rw [intervalIntegral.integral_const, sub_zero, ← smul_assoc, Complex.real_smul, mul_comm]
    rw [hU_ftc t₀, hconst, ← intervalIntegral.integral_sub (hcont_int.intervalIntegrable 0 t₀)
      (continuous_const.intervalIntegrable 0 t₀)]
    have heq_integrand : (fun τ : ℝ ↦ -Complex.I • T (U τ) - (-Complex.I • T ψ₁)) =
        fun τ ↦ -Complex.I • T (U τ - ψ₁) := by
      ext τ; rw [← smul_sub, ← ContinuousLinearMap.map_sub]
    rw [heq_integrand]
    have hbd_τ : ∀ τ ∈ Ι (0 : ℝ) t₀, ‖-Complex.I • T (U τ - ψ₁)‖ ≤ 4 * t₀ * ‖ψ₁‖ := fun τ hτ ↦ by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ t₀), Set.mem_Ioc] at hτ
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      calc ‖T (U τ - ψ₁)‖ ≤ ‖T‖ * ‖U τ - ψ₁‖ := T.le_opNorm _
        _ ≤ 2 * (2 * t₀ * ‖ψ₁‖) := by
          gcongr; exact hU_diff_bd τ hτ.1.le hτ.2
        _ = 4 * t₀ * ‖ψ₁‖ := by ring
    calc ‖∫ τ in (0 : ℝ)..t₀, (-Complex.I • T (U τ - ψ₁))‖
        ≤ (4 * t₀ * ‖ψ₁‖) * |t₀ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd_τ
      _ = 4 * t₀ ^ 2 * ‖ψ₁‖ := by
        rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ t₀)]; ring
  let w := coordLp (5 / 4) (3 / 2)
  have hw_norm : ‖w‖ = 1 / 2 := by
    dsimp only [w]
    rw [norm_coordLp (by norm_num : (5 / 4 : ℝ) ≤ 3 / 2),
      show (3 / 2 - 5 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hψ₁_norm : ‖ψ₁‖ = Real.sqrt 2 := by
    dsimp only [ψ₁]
    rw [norm_coordLp (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have hdisj : ⟪w, ψ₁⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_coordLp (5 / 4) (3 / 2), coeFn_coordLp (-1) 1] with x hwx hψx
    rw [Pi.zero_apply, RCLike.inner_apply, hwx, hψx]
    by_cases hm1 : x ∈ coordIcc (5 / 4) (3 / 2)
    · have hm2 : x ∉ coordIcc (-1) 1 := fun h ↦ by linarith [hm1.1, h.2]
      rw [Set.indicator_of_notMem hm2, zero_mul]
    · rw [Set.indicator_of_notMem hm1, map_zero, mul_zero]
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h0 : Lp.mulOp (E := ℂ) (p := 2)
      (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) = 0 := by ext1 v; simp
  have hT_eq : T = -scalarKernelCLM boxK 2 aestronglyMeasurable_boxK
      boxK_schur_row boxK_schur_col := by
    change Lp.mulOp (E := ℂ) (p := 2)
        (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) - _ = _
    rw [h0, zero_sub]
  have hre_ge : (1 / 2 : ℝ) * (3 / 2 - 5 / 4) * (1 - 0) ≤
      (⟪w, scalarKernelCLM boxK 2 aestronglyMeasurable_boxK
        boxK_schur_row boxK_schur_col ψ₁⟫_ℂ).re := by
    refine re_inner_coordLp_scalarKernelCLM_ge
      aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col
      (le_refl (5 / 4)) (by norm_num) (le_refl (3 / 2)) (by norm_num) (by norm_num) (le_refl 1)
      (fun x _ y _ ↦ ?_) (fun x hx y hy ↦ ?_)
    · change (boxJ (x - y)).im = 0 ∧ 0 ≤ (boxJ (x - y)).re
      dsimp only [boxJ]
      split_ifs <;> simp
    · have hab : |x 0 - y 0| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      change (1 / 2 : ℝ) ≤ (boxJ (x - y)).re
      simp only [boxJ, PiLp.sub_apply, hab, ↓reduceIte, Complex.ofReal_re, le_rfl]
  have hT_ge : (1 / 800 : ℝ) ≤ ‖⟪w, (-Complex.I * (t₀ : ℂ)) • T ψ₁⟫_ℂ‖ := by
    have hnorm : (1 / 8 : ℝ) ≤ ‖⟪w, T ψ₁⟫_ℂ‖ := by
      have hre : (1 / 8 : ℝ) ≤ (-⟪w, T ψ₁⟫_ℂ).re := by
        rw [hT_eq, neg_apply, inner_neg_right, neg_neg]
        linarith
      calc (1 / 8 : ℝ) ≤ (-⟪w, T ψ₁⟫_ℂ).re := hre
        _ ≤ ‖-⟪w, T ψ₁⟫_ℂ‖ := Complex.re_le_norm _
        _ = ‖⟪w, T ψ₁⟫_ℂ‖ := norm_neg _
    rw [inner_smul_right, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ t₀)]
    calc (1 / 800 : ℝ) = t₀ * (1 / 8) := by norm_num [t₀]
      _ ≤ t₀ * ‖⟪w, T ψ₁⟫_ℂ‖ := by gcongr
  have hrem_inner : ‖⟪w, U t₀ - ψ₁ - (-Complex.I * (t₀ : ℂ)) • T ψ₁⟫_ℂ‖ ≤ 3 / 10000 := by
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 :=
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    calc ‖⟪w, U t₀ - ψ₁ - (-Complex.I * (t₀ : ℂ)) • T ψ₁⟫_ℂ‖
        ≤ ‖w‖ * ‖U t₀ - ψ₁ - (-Complex.I * (t₀ : ℂ)) • T ψ₁‖ := norm_inner_le_norm _ _
      _ ≤ (1 / 2 : ℝ) * (4 * t₀ ^ 2 * Real.sqrt 2) := by
        rw [hw_norm, ← hψ₁_norm]; gcongr
      _ ≤ (1 / 2 : ℝ) * (4 * t₀ ^ 2 * (3 / 2)) := by gcongr
      _ = 3 / 10000 := by norm_num [t₀]
  have hU_inner : (1 / 2000 : ℝ) < ‖⟪w, U t₀⟫_ℂ‖ := by
    have hsplit : (-Complex.I * (t₀ : ℂ)) • T ψ₁ =
        U t₀ - ψ₁ - (U t₀ - ψ₁ - (-Complex.I * (t₀ : ℂ)) • T ψ₁) := by abel
    have htri : ‖⟪w, (-Complex.I * (t₀ : ℂ)) • T ψ₁⟫_ℂ‖ ≤
        ‖⟪w, U t₀⟫_ℂ‖ + ‖⟪w, U t₀ - ψ₁ - (-Complex.I * (t₀ : ℂ)) • T ψ₁⟫_ℂ‖ := by
      conv_lhs => rw [hsplit, inner_sub_right, inner_sub_right, hdisj, sub_zero]
      exact norm_sub_le _ _
    linarith
  let g_cut : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    cutLp (coordIcc (5 / 4) (3 / 2)) (measurableSet_coordIcc (5 / 4) (3 / 2)) (U t₀)
  have hinner_cut : ⟪w, U t₀⟫_ℂ = ⟪w, g_cut⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_coordLp (5 / 4) (3 / 2),
      ((Lp.memLp (U t₀)).indicator
        (measurableSet_coordIcc (5 / 4) (3 / 2)).nullMeasurableSet).coeFn_toLp]
      with x hwx hgx
    have hgx' : (g_cut : EuclideanSpace ℝ (Fin 1) → ℂ) x =
        (coordIcc (5 / 4) (3 / 2)).indicator (U t₀ : _ → ℂ) x := hgx
    rw [RCLike.inner_apply, RCLike.inner_apply, hwx, hgx']
    by_cases hm : x ∈ coordIcc (5 / 4) (3 / 2)
    · simp only [Set.indicator_of_mem hm]
    · simp only [Set.indicator_of_notMem hm, map_zero, mul_zero]
  have hcs : (1 / 2000 : ℝ) < (1 / 2 : ℝ) * ‖g_cut‖ := by
    calc (1 / 2000 : ℝ) < ‖⟪w, U t₀⟫_ℂ‖ := hU_inner
      _ = ‖⟪w, g_cut⟫_ℂ‖ := by rw [hinner_cut]
      _ ≤ ‖w‖ * ‖g_cut‖ := norm_inner_le_norm _ _
      _ = (1 / 2 : ℝ) * ‖g_cut‖ := by rw [hw_norm]
  have hnorm_gt : (1 / 1000 : ℝ) < ‖g_cut‖ := by linarith
  have hsq : (1 / 1000000 : ℝ) < ‖g_cut‖ ^ 2 := by nlinarith [norm_nonneg g_cut]
  simpa only [g_cut, norm_cutLp] using hsq

end TailModel

end Papers.arxiv_2409_10873

end
