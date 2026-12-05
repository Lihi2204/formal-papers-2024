module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Smooth Density Bounds, Carathéodory Regularity, and Young-Measure Moment Bounds

This module derives preliminary compactness and integrability bounds needed for the Section 4.1
relative energy inequality comparing a dissipative measure-valued solution `[\nu, \mathcal{D}]`
with a smooth classical solution `(r, \mathbf{U})` of the Euler alignment system on
`(0, T) \times \mathbb{T}^d`, including:
- compactness bounds `0 < r_{\min} \le r \le r_{\max}` and `IsC1SpaceTime` test regularity of
  `\frac{1}{2}|\mathbf{U}|^2` and `P'(r)`,
- time FTC for the smooth spatial pressure integral and uniform `alignmentForcePV` bounds,
- Young-measure Carathéodory moment bounds and space-time integrability of `youngPairing` and
  binary-tensor kernel pairings, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».exists_r_min_max_of_isSmooth`: positive density bounds on
  `[0, T] \times \mathbb{T}^d`.
- `Papers.«arxiv-2412.09590».isC1SpaceTime_half_norm_sq`,
  `Papers.«arxiv-2412.09590».isC1SpaceTime_pressurePotentialDeriv`,
  `Papers.«arxiv-2412.09590».spaceTimeDt_pressurePotentialDeriv`,
  `Papers.«arxiv-2412.09590».torusGrad_pressurePotentialDeriv`,
  `Papers.«arxiv-2412.09590».integral_pressure_sub_eq`: test-function regularity and time FTC for
  the smooth pressure.
- `Papers.«arxiv-2412.09590».exists_norm_alignmentForcePV_le`,
  `Papers.«arxiv-2412.09590».integrableOn_youngPairing_of_bound`,
  `Papers.«arxiv-2412.09590».integrableOn_binaryTensor_mul_kernel_of_bound`: uniform forcing
  bounds and space-time Young-measure integrability criteria.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 4.1
  (`\eqref{RE1}`–`\eqref{RE7}`, `\eqref{today0001}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Smooth density compactness bounds and test-function regularity -/

/-- A smooth Euler alignment solution attains positive minimum and maximum densities
$0 < r_{\min} \le r_{\max}$ on the compact space-time domain $[0, T] \times \mathbb{T}^d$. -/
theorem exists_r_min_max_of_isSmooth {d : ℕ} {T lam γ : ℝ} (hT : 0 < T)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    ∃ r_min r_max : ℝ, 0 < r_min ∧ r_min ≤ r_max ∧
      ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, r t x ∈ Icc r_min r_max := by
  let K : Set (ℝ × PeriodicTorus d) := Icc 0 T ×ˢ univ
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, hT.le⟩, mem_univ _⟩⟩
  have hcont : ContinuousOn (uncurry r) K := hsmooth.r_c1.continuousOn
  obtain ⟨p_min, hp_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
  obtain ⟨p_max, hp_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  refine ⟨r p_min.1 p_min.2, r p_max.1 p_max.2,
    hsmooth.r_pos p_min.1 hp_min.1 p_min.2, hmin hp_max, fun t ht x ↦ ?_⟩
  exact ⟨hmin (⟨ht, mem_univ x⟩ : (t, x) ∈ K), hmax (⟨ht, mem_univ x⟩ : (t, x) ∈ K)⟩
lemma isC1SpaceTime_congr_Icc {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {f g : ℝ → PeriodicTorus d → E} (hf : IsC1SpaceTime T f)
    (hfg : ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, f t x = g t x) :
    IsC1SpaceTime T g := by
  rcases isC1SpaceTime_iff.mp hf with ⟨Ψ, hΨ, hpΨ, heΨ⟩
  exact isC1SpaceTime_iff.mpr
    ⟨Ψ, hΨ, hpΨ, fun t ht x ↦ (hfg t ht (torusQuot x)).symm.trans (heΨ t ht x)⟩

/-- Space-time $C^1([0, T] \times \mathbb{T}^d)$ regularity of $\frac{1}{2}|\mathbf{U}|^2$. -/
theorem isC1SpaceTime_half_norm_sq {d : ℕ} {T : ℝ}
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hU : IsC1SpaceTime T U) :
    IsC1SpaceTime T (fun t x ↦ (1 / 2 : ℝ) * ‖U t x‖ ^ 2) := by
  simpa only [smul_eq_mul] using (isC1SpaceTime_const T (1 / 2 : ℝ)).smul hU.norm_sq

/-- Space-time $C^1([0, T] \times \mathbb{T}^d)$ regularity of $P'(r)$ when $r \ge r_{\min} > 0$
on $[0, T] \times \mathbb{T}^d$. -/
theorem isC1SpaceTime_pressurePotentialDeriv {d : ℕ} {T γ r_min : ℝ} (hγ : 1 < γ)
    (hr_min : 0 < r_min) {r : ℝ → PeriodicTorus d → ℝ} (hr : IsC1SpaceTime T r)
    (hr_lo : ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, r_min ≤ r t x) :
    IsC1SpaceTime T (fun t x ↦ pressurePotentialDeriv γ (r t x)) :=
  isC1SpaceTime_congr_Icc (hr.comp_contDiff (contDiff_posPressurePotentialDeriv hγ hr_min))
    fun t ht x ↦ posPressurePotentialDeriv_of_le (hr_lo t ht x)

/-- Time derivative $\partial_t (P'(r)) = \frac{p'(r)}{r} \partial_t r$ on
$(0, T) \times \mathbb{T}^d$. -/
theorem spaceTimeDt_pressurePotentialDeriv {d : ℕ} {T γ : ℝ} (hγ : 1 < γ)
    {r : ℝ → PeriodicTorus d → ℝ} (hr : IsC1SpaceTime T r)
    (hr_pos : ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, 0 < r t x)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : PeriodicTorus d) :
    spaceTimeDt T (fun s y ↦ pressurePotentialDeriv γ (r s y)) t x =
      (pressureDeriv γ (r t x) / r t x) * spaceTimeDt T r t x := by
  have hrx : 0 < r t x := hr_pos t (Ioo_subset_Icc_self ht) x
  rw [spaceTimeDt_comp_scalar hr ht x (differentiableAt_pressurePotentialDeriv hγ hrx),
    deriv_pressurePotentialDeriv hγ hrx]

/-- Spatial gradient $\nabla (P'(r)) = \frac{p'(r)}{r} \nabla r$ on
$[0, T] \times \mathbb{T}^d$. -/
theorem torusGrad_pressurePotentialDeriv {d : ℕ} {T γ : ℝ} (hγ : 1 < γ)
    {r : ℝ → PeriodicTorus d → ℝ} (hr : IsC1SpaceTime T r)
    (hr_pos : ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, 0 < r t x)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : PeriodicTorus d) :
    torusGrad (fun y ↦ pressurePotentialDeriv γ (r t y)) x =
      (pressureDeriv γ (r t x) / r t x) • torusGrad (r t) x := by
  have hrx : 0 < r t x := hr_pos t ht x
  rw [torusGrad_comp_scalar (hr.isC1Torus ht) (differentiableAt_pressurePotentialDeriv hγ hrx),
    deriv_pressurePotentialDeriv hγ hrx]

/-- Time fundamental theorem of calculus for the smooth spatial pressure integral
$\int_{\mathbb{T}^d} p(r(\tau, x))\,dx - \int_{\mathbb{T}^d} p(r(0, x))\,dx$. -/
theorem integral_pressure_sub_eq {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 1 < γ)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    (∫ x : PeriodicTorus d, pressure γ (r τ x)) -
        (∫ x : PeriodicTorus d, pressure γ (r 0 x)) =
      ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d, pressureDeriv γ (r t x) * spaceTimeDt T r t x := by
  have hp_c1 : IsC1SpaceTime T (fun t x ↦ pressure γ (r t x)) :=
    hsmooth.r_c1.comp_contDiff (contDiff_pressure hγ)
  have hdt_cont : ContinuousOn (uncurry (spaceTimeDt T (fun t x ↦ pressure γ (r t x))))
      (Icc 0 T ×ˢ univ) := hp_c1.continuousOn_spaceTimeDt
  have hK_comp : IsCompact (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))) :=
    isCompact_Icc.prod isCompact_univ
  have hK_ne : (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, hT.le⟩, mem_univ _⟩⟩
  obtain ⟨M, hM⟩ := (hK_comp.image_of_continuousOn hdt_cont.norm).bddAbove
  have hmeas : AEStronglyMeasurable (uncurry (spaceTimeDt T (fun t x ↦ pressure γ (r t x))))
      ((volume.restrict (Ioo 0 τ)).prod (volume : Measure (PeriodicTorus d))) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    have hsub : Ioo 0 τ ×ˢ (univ : Set (PeriodicTorus d)) ⊆ Icc 0 T ×ˢ univ :=
      prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)) Subset.rfl
    exact (hdt_cont.mono hsub).aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hint : Integrable (uncurry (spaceTimeDt T (fun t x ↦ pressure γ (r t x))))
      ((volume.restrict (Ioo 0 τ)).prod (volume : Measure (PeriodicTorus d))) := by
    refine (integrable_const M).mono' hmeas ?_
    rw [Measure.restrict_prod_eq_prod_univ,
      ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)]
    refine Eventually.of_forall fun p hp ↦ ?_
    exact hM ⟨p, ⟨⟨hp.1.1.le, hp.1.2.le.trans hτ.2⟩, mem_univ _⟩, rfl⟩
  have hpt : ∀ x : PeriodicTorus d,
      pressure γ (r τ x) - pressure γ (r 0 x) =
        ∫ t in Ioo 0 τ, spaceTimeDt T (fun s y ↦ pressure γ (r s y)) t x := fun x ↦
    (integral_Ioo_spaceTimeDt hp_c1 hτ.1 hτ.2 x).symm
  have hp_cont : ∀ s ∈ Icc 0 T, Continuous (fun x : PeriodicTorus d ↦ pressure γ (r s x)) :=
    fun s hs ↦ (hp_c1.isC1Torus hs).continuous
  have hτ_int : Integrable (fun x : PeriodicTorus d ↦ pressure γ (r τ x)) volume :=
    (hp_cont τ hτ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0_int : Integrable (fun x : PeriodicTorus d ↦ pressure γ (r 0 x)) volume :=
    (hp_cont 0 ⟨le_rfl, hT.le⟩).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hτ_int h0_int]
  simp_rw [hpt]
  rw [← integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le hτ.2⟩
  have hrx : 0 < r t x := hsmooth.r_pos t (Ioo_subset_Icc_self htT) x
  rw [spaceTimeDt_comp_scalar hsmooth.r_c1 htT x (differentiableAt_pressure hrx),
    deriv_pressure hrx]

/-- Spatial integration-by-parts identity on $\mathbb{T}^d$ for $\partial_t r$ from the
smooth continuity equation `\eqref{RE6}`. -/
lemma integral_pressureDeriv_mul_spaceTimeDt {d : ℕ} {T lam γ : ℝ} (hγ : 1 < γ)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∫ x : PeriodicTorus d, pressureDeriv γ (r t x) * spaceTimeDt T r t x =
      ∫ x : PeriodicTorus d,
        (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x := by
  have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hr_c1 : IsC1Torus (r t) := hsmooth.r_c1.isC1Torus ht_cc
  have hU_c1 : IsC1Torus (U t) := hsmooth.U_c1.isC1Torus ht_cc
  have hp_c1 : IsC1Torus (fun y ↦ pressure γ (r t y)) :=
    (hsmooth.r_c1.comp_contDiff (contDiff_pressure hγ)).isC1Torus ht_cc
  have hibp : ∫ x : PeriodicTorus d, torusDiv (fun y ↦ pressure γ (r t y) • U t y) x = 0 :=
    integral_torusDiv_eq_zero (hp_c1.smul hU_c1)
  have hdiv_p : ∀ x : PeriodicTorus d,
      torusDiv (fun y ↦ pressure γ (r t y) • U t y) x =
        pressureDeriv γ (r t x) * ⟪torusGrad (r t) x, U t x⟫ +
          pressure γ (r t x) * torusDiv (U t) x := fun x ↦ by
    rw [torusDiv_smul hp_c1 hU_c1 x,
      torusGrad_comp_scalar hr_c1 (differentiableAt_pressure (hsmooth.r_pos t ht_cc x)),
      deriv_pressure (hsmooth.r_pos t ht_cc x), real_inner_smul_left]
  have hpt : ∀ x : PeriodicTorus d,
      pressureDeriv γ (r t x) * spaceTimeDt T r t x =
        - (torusDiv (fun y ↦ pressure γ (r t y) • U t y) x) +
          (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x := fun x ↦ by
    have hcont_eq := hsmooth.continuity_eq t ht_cc x
    have hdt : spaceTimeDt T r t x =
        - (⟪torusGrad (r t) x, U t x⟫ + r t x * torusDiv (U t) x) := by
      rw [← torusDiv_smul hr_c1 hU_c1 x]; linarith
    rw [hdt, hdiv_p x]; ring
  simp_rw [hpt]
  have hdiv_cont : Continuous (torusDiv (fun y ↦ pressure γ (r t y) • U t y)) :=
    ((hsmooth.r_c1.comp_contDiff (contDiff_pressure hγ)).smul
      hsmooth.U_c1).continuousOn_torusDiv.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨ht_cc, mem_univ _⟩
  have hi1 : Integrable (fun x : PeriodicTorus d ↦
      - torusDiv (fun y ↦ pressure γ (r t y) • U t y) x) volume :=
    hdiv_cont.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdivU_cont : Continuous (torusDiv (U t)) :=
    hsmooth.U_c1.continuousOn_torusDiv.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨ht_cc, mem_univ _⟩
  have hi2 : Integrable (fun x : PeriodicTorus d ↦
      (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x) volume :=
    (((hp_c1.continuous.sub (hr_c1.continuous.mul
      ((continuous_pressureDeriv hγ.le).comp hr_c1.continuous))).mul
      hdivU_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi1 hi2, integral_neg, hibp, neg_zero, zero_add]

/-! ### 2. Measurability, Carathéodory extensions, and Young-measure moment bounds -/

private lemma measurable_indicator_of_continuousOn {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [Zero E] {S : Set X} (hS : MeasurableSet S) {g : X → E}
    (hg : ContinuousOn g S) : Measurable (S.indicator g) := by
  classical
  intro A hA
  have hsub : Measurable (fun q : S ↦ g q.1) := hg.domRestrict.measurable
  have him : S.indicator g ⁻¹' A =
      (Subtype.val '' ((fun q : S ↦ g q.1) ⁻¹' A)) ∪ (if (0 : E) ∈ A then Sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · by_cases h0 : (0 : E) ∈ A <;> simp [hx, h0]
  rw [him]
  refine MeasurableSet.union
    ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr (hsub hA)) ?_
  split_ifs
  · exact hS.compl
  · exact MeasurableSet.empty
lemma measurable_indicator_Icc_of_continuousOn {d : ℕ} {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [Zero E] {T : ℝ} {f : ℝ → PeriodicTorus d → E}
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    Measurable ((Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))).indicator (uncurry f)) :=
  measurable_indicator_of_continuousOn (measurableSet_Icc.prod MeasurableSet.univ) hf

/-- Growth weight `1 + s^γ + s ‖v‖^2` controlling state-space integrands on `StateSpace d`. -/
noncomputable def stateGrowth {d : ℕ} (γ : ℝ) (z : StateSpace d) : ℝ :=
  1 + stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2
lemma stateGrowth_def {d : ℕ} (γ : ℝ) (z : StateSpace d) :
    stateGrowth γ z = 1 + stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 := by rfl
lemma stateGrowth_nonneg {d : ℕ} (γ : ℝ) (z : StateSpace d) : 0 ≤ stateGrowth γ z := by
  have hs := stateDensity_nonneg z
  dsimp [stateGrowth]; linarith [Real.rpow_nonneg hs γ, mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
lemma continuous_stateGrowth {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) : Continuous (@stateGrowth d γ) :=
  (continuous_const.add ((continuous_stateDensity d).rpow_const fun _ ↦ Or.inr hγ)).add
    ((continuous_stateDensity d).mul ((continuous_stateVel d).norm.pow 2))

lemma integrable_stateGrowth_of_energy {d : ℕ} {γ : ℝ} {μ : Measure (StateSpace d)}
    [IsFiniteMeasure μ]
    (hE : Integrable (fun z : StateSpace d ↦
      stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ) :
    Integrable (@stateGrowth d γ) μ :=
  Integrable.congr (Integrable.add (integrable_const (1 : ℝ)) hE)
    (Eventually.of_forall fun z ↦ by simp [stateGrowth, Pi.add_apply, add_assoc])

/-- Quadratic-displacement weighted fractional kernel `‖torusCenteredRep z‖^2 * K_λ(z)`. -/
noncomputable def torusKerSq {d : ℕ} (lam : ℝ) (z : PeriodicTorus d) : ℝ :=
  ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z
lemma torusKerSq_def {d : ℕ} (lam : ℝ) (z : PeriodicTorus d) :
    torusKerSq lam z = ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z := by rfl

lemma torusKerSq_nonneg {d : ℕ} (lam : ℝ) (z : PeriodicTorus d) : 0 ≤ torusKerSq lam z :=
  mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg lam z)

lemma torusKerSq_neg {d : ℕ} (lam : ℝ) (z : PeriodicTorus d) :
    torusKerSq lam (-z) = torusKerSq lam z := by
  simp [torusKerSq]

lemma measurable_torusKerSq {d : ℕ} (lam : ℝ) : Measurable (@torusKerSq d lam) :=
  (measurable_torusCenteredRep.norm.pow_const 2).mul (measurable_periodicFracKernel lam)

private lemma alignmentForce_coeff_le {d : ℕ} {T lam γ : ℝ} (hT : 0 ≤ T)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    ∃ C₀ ≥ 0, ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusC1Norm (r t) * torusC2Bound (U t) +
        torusC1Norm (r t) * torusC1Norm (U t) ≤ C₀ := by
  obtain ⟨Mr, hMr0, hMr⟩ := hsmooth.r_c1.torusC1Norm_bdd hT
  obtain ⟨MU, _, hMU⟩ := hsmooth.U_c1.torusC1Norm_bdd hT
  obtain ⟨MU2, _, hMU2⟩ := hsmooth.U_c2_bdd
  refine ⟨(1 / 2 : ℝ) * Mr * MU2 + Mr * MU, by positivity, fun t ht ↦ ?_⟩
  have h1 := hMr t ht
  have h2 := hMU t ht
  have h3 := hMU2 t ht
  have hU20 := torusC2Bound_nonneg (hsmooth.U_c2 t ht)
  have hU10 := torusC1Norm_nonneg (hsmooth.U_c1.isC1Torus ht)
  refine add_le_add ?_ (mul_le_mul h1 h2 hU10 hMr0)
  rw [mul_assoc, mul_assoc (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 hU20 hMr0) (by positivity)

/-- Uniform bound on `alignmentForcePV` over $[0, T] \times \mathbb{T}^d$
(`\eqref{today0001}`). -/
theorem exists_norm_alignmentForcePV_le {d : ℕ} [NeZero d] {T lam γ : ℝ} (hT : 0 ≤ T)
    (hlam : lam ∈ Ioo 0 1) {r : ℝ → PeriodicTorus d → ℝ}
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d,
      ‖alignmentForcePV lam (r t) (U t) x‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbd⟩ := alignmentForce_coeff_le hT hsmooth
  set I : ℝ := ∫ z : PeriodicTorus d, torusKerSq lam z
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ torusKerSq_nonneg lam z
  refine ⟨C₀ * I, mul_nonneg hC₀ hI0, fun t ht x ↦ ?_⟩
  exact (norm_alignmentForcePV_le hlam.1 hlam.2 (hsmooth.r_c1.isC1Torus ht)
    (hsmooth.U_c2 t ht) x).trans (mul_le_mul_of_nonneg_right (hbd t ht) hI0)

lemma exists_norm_alignmentForceTrunc_le {d : ℕ} [NeZero d] {T lam γ : ℝ} (hT : 0 ≤ T)
    (hlam : lam ∈ Ioo 0 1) {r : ℝ → PeriodicTorus d → ℝ}
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    ∃ C ≥ 0, ∀ δ > 0, ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d,
      ‖alignmentForceTrunc lam δ (r t) (U t) x‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbd⟩ := alignmentForce_coeff_le hT hsmooth
  set I : ℝ := ∫ z : PeriodicTorus d, torusKerSq lam z
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ torusKerSq_nonneg lam z
  refine ⟨C₀ * I, mul_nonneg hC₀ hI0, fun δ hδ t ht x ↦ ?_⟩
  exact (norm_alignmentForceTrunc_le hlam.1 hlam.2 hδ (hsmooth.r_c1.isC1Torus ht)
    (hsmooth.U_c2 t ht) x).trans (mul_le_mul_of_nonneg_right (hbd t ht) hI0)

lemma isCaratheodoryIntegrand_finset_sum {α E ι : Type*} [MeasurableSpace α]
    [TopologicalSpace E] (s : Finset ι) {f : ι → α → E → ℝ}
    (hf : ∀ i ∈ s, IsCaratheodoryIntegrand (f i)) :
    IsCaratheodoryIntegrand (fun q z ↦ ∑ i ∈ s, f i q z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (isCaratheodoryIntegrand_iff.mpr ⟨fun _ ↦ measurable_const, fun _ ↦ continuous_const⟩ :
        IsCaratheodoryIntegrand (fun (_ : α) (_ : E) ↦ (0 : ℝ)))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma isCaratheodoryIntegrand_inner_left {d : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {g : StateSpace d → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) :
    IsCaratheodoryIntegrand (fun q z ↦ ⟪f q, g z⟫) :=
  ⟨fun _z ↦ (Continuous.inner continuous_id continuous_const).measurable.comp hf,
    fun _ ↦ Continuous.inner continuous_const hg⟩

lemma stateDensity_mul_norm_stateVel_le {d : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) (z : StateSpace d) :
    stateDensity z * ‖stateVel z‖ ≤ (1 / 2 : ℝ) * stateGrowth γ z := by
  have hs := stateDensity_nonneg z
  have h1 : 2 * (stateDensity z * ‖stateVel z‖) ≤
      stateDensity z + stateDensity z * ‖stateVel z‖ ^ 2 := by
    nlinarith [sq_nonneg (1 - ‖stateVel z‖)]
  have h2 := self_le_one_add_rpow hγ hs
  dsimp [stateGrowth]; linarith

lemma stateGrowth_le_one_add_energyIntegrand {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (z : StateSpace d) :
    stateGrowth γ z ≤ 1 + max (2 : ℝ) (γ - 1) * energyIntegrand γ z := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hs := stateDensity_nonneg z
  have hp := pressurePotential_nonneg hγ (stateDensity z)
  have hk : 0 ≤ (1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) hs) (sq_nonneg _)
  have h1 : stateDensity z ^ γ = (γ - 1) * pressurePotential γ (stateDensity z) := by
    rw [pressurePotential_of_nonneg hs]; field_simp [hγ1.ne']
  have h2 : stateDensity z * ‖stateVel z‖ ^ 2 =
      2 * ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2) := by ring
  rw [stateGrowth, energyIntegrand_def, h1, h2]
  nlinarith [le_max_left (2 : ℝ) (γ - 1), le_max_right (2 : ℝ) (γ - 1)]

lemma integrable_state_moments_of_energy {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ)
    {μ : Measure (StateSpace d)} [IsProbabilityMeasure μ]
    (hE : Integrable (fun z : StateSpace d ↦
      stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ) :
    Integrable (@stateGrowth d γ) μ ∧
      Integrable (fun z : StateSpace d ↦ stateDensity z) μ ∧
      Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) μ ∧
      Integrable (energyIntegrand γ) μ := by
  have hγ1 : 1 < γ := by linarith
  have hB : Integrable (@stateGrowth d γ) μ := integrable_stateGrowth_of_energy hE
  have hs : Integrable (fun z : StateSpace d ↦ stateDensity z) μ := by
    refine hB.mono' (continuous_stateDensity d).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (stateDensity_nonneg z)]
    have h1 := self_le_one_add_rpow (by linarith : 1 ≤ γ) (stateDensity_nonneg z)
    have hk := mul_nonneg (stateDensity_nonneg z) (sq_nonneg ‖stateVel z‖)
    dsimp [stateGrowth]; linarith
  have hsv : Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) μ := by
    refine (Integrable.const_mul hB (1 / 2 : ℝ)).mono'
      ((continuous_stateDensity d).smul (continuous_stateVel d)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (stateDensity_nonneg z)]
    exact stateDensity_mul_norm_stateVel_le (by linarith) z
  have he : Integrable (energyIntegrand γ) μ := by
    set C : ℝ := max (1 / 2 : ℝ) (γ - 1)⁻¹
    refine (Integrable.const_mul hE C).mono'
      (continuous_energyIntegrand (by linarith)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (energyIntegrand_nonneg hγ1 z), energyIntegrand_def,
      pressurePotential_of_nonneg (stateDensity_nonneg z)]
    have hp := Real.rpow_nonneg (stateDensity_nonneg z) γ
    have hk := mul_nonneg (stateDensity_nonneg z) (sq_nonneg ‖stateVel z‖)
    have h1 : (1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2 ≤
        C * (stateDensity z * ‖stateVel z‖ ^ 2) := by
      have := le_max_left (1 / 2 : ℝ) (γ - 1)⁻¹; nlinarith
    have h2 : stateDensity z ^ γ / (γ - 1) ≤ C * stateDensity z ^ γ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp
    linarith
  exact ⟨hB, hs, hsv, he⟩

lemma integrable_of_state_bound {d : ℕ} {μ : Measure (StateSpace d)}
    [IsProbabilityMeasure μ] {γ : ℝ} (_hγ : 0 ≤ γ)
    (hE : Integrable (fun z : StateSpace d ↦
      stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ)
    (hV : Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) μ)
    {f : StateSpace d → ℝ} (hf : Continuous f) {C₁ C₂ : ℝ} (_hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hbd : ∀ z : StateSpace d, |f z| ≤ C₁ * stateGrowth γ z + C₂ * ‖stateVel z‖ ^ 2) :
    Integrable f μ :=
  (Integrable.add (Integrable.const_mul (integrable_stateGrowth_of_energy hE) C₁)
    (Integrable.const_mul hV C₂)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      simpa only [Pi.add_apply, Real.norm_eq_abs] using hbd z)

lemma integrableOn_youngPairing_of_bound {d : ℕ} {T lam γ : ℝ} (_hT : 0 < T) (hγ : 0 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {F : ℝ → PeriodicTorus d → StateSpace d → ℝ}
    {F_ext : ℝ × PeriodicTorus d → StateSpace d → ℝ}
    (hF_car : IsCaratheodoryIntegrand F_ext)
    (hF_eq : ∀ t ∈ Icc 0 T, ∀ x z, F t x z = F_ext (t, x) z)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hF_bd : ∀ t ∈ Icc 0 T, ∀ x z,
      |F t x z| ≤ C₁ * stateGrowth γ z + C₂ * ‖stateVel z‖ ^ 2) :
    ∃ K ≥ 0,
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (∀ᵐ x ∂volume, Integrable (F t x) (ν (t, x))) ∧
        Integrable (fun x : PeriodicTorus d ↦ youngPairing (ν (t, x)) (F t x)) volume ∧
        ∫ x : PeriodicTorus d, ‖youngPairing (ν (t, x)) (F t x)‖ ≤ K) ∧
      IntegrableOn (uncurry fun t x ↦ youngPairing (ν (t, x)) (F t x))
        (Ioo 0 T ×ˢ univ) volume := by
  obtain ⟨M_E, hM_E0, hbdd_E⟩ := hsol.energy_bdd
  obtain ⟨M_v, hM_v0, hbdd_v⟩ := hsol.vel_sq_bdd
  set K : ℝ := C₁ * ((2 * Real.pi) ^ d + M_E) + C₂ * M_v
  have hK0 : 0 ≤ K := by positivity
  have hmeas_ext : StronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦
      youngPairing (ν q) (F_ext q)) :=
    hsol.young_ν.stronglyMeasurable_youngPairing_caratheodory hF_car
  have hmeas_prod : AEStronglyMeasurable
      (uncurry fun t x ↦ youngPairing (ν (t, x)) (F t x))
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (PeriodicTorus d))) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    refine hmeas_ext.aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)]
      with ⟨t, x⟩ ⟨ht, _⟩
    change youngPairing (ν (t, x)) (F_ext (t, x)) = youngPairing (ν (t, x)) (F t x)
    congr 1; funext z; exact (hF_eq t (Ioo_subset_Icc_self ht) x z).symm
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∀ᵐ x ∂volume, Integrable (F t x) (ν (t, x))) ∧
      Integrable (fun x : PeriodicTorus d ↦ youngPairing (ν (t, x)) (F t x)) volume ∧
      ∫ x : PeriodicTorus d, ‖youngPairing (ν (t, x)) (F t x)‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hbdd_E, hbdd_v] with
      t ht ⟨htE_z, htE_x, htE_le⟩ ⟨htV_z, htV_x, htV_le⟩
    have ht_cc := Ioo_subset_Icc_self ht
    have hz_int : ∀ᵐ x ∂volume, Integrable (F t x) (ν (t, x)) := by
      filter_upwards [htE_z, htV_z] with x hxE hxV
      have := hsol.young_ν.isProbabilityMeasure (t, x)
      exact integrable_of_state_bound hγ hxE hxV
        ((hF_car.continuous_snd (t, x)).congr fun z ↦ (hF_eq t ht_cc x z).symm)
        hC₁ hC₂ (hF_bd t ht_cc x)
    have hx_meas : AEStronglyMeasurable
        (fun x : PeriodicTorus d ↦ youngPairing (ν (t, x)) (F t x)) volume := by
      refine (hmeas_ext.comp_measurable
        (measurable_const (a := t).prodMk measurable_id)).aestronglyMeasurable.congr
        (Eventually.of_forall fun x ↦ ?_)
      change youngPairing (ν (t, x)) (F_ext (t, x)) = youngPairing (ν (t, x)) (F t x)
      congr 1; funext z; exact (hF_eq t ht_cc x z).symm
    have hdom_x : Integrable (fun x : PeriodicTorus d ↦
        C₁ * (1 + youngPairing (ν (t, x)) (fun z ↦
          stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)) +
        C₂ * youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2)) volume :=
      (((integrable_const (1 : ℝ)).add htE_x).const_mul C₁).add (htV_x.const_mul C₂)
    have hx_ae_bd : ∀ᵐ x ∂volume,
        ‖youngPairing (ν (t, x)) (F t x)‖ ≤
          C₁ * (1 + youngPairing (ν (t, x)) (fun z ↦
            stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)) +
          C₂ * youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) := by
      filter_upwards [htE_z, htV_z, hz_int] with x hxE hxV hxF
      have := hsol.young_ν.isProbabilityMeasure (t, x)
      rw [Real.norm_eq_abs, youngPairing_apply]
      have hB : Integrable (@stateGrowth d γ) (ν (t, x)) := integrable_stateGrowth_of_energy hxE
      calc |∫ z, F t x z ∂ν (t, x)|
          ≤ ∫ z, |F t x z| ∂ν (t, x) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := ν (t, x)) (F t x)
        _ ≤ ∫ z, (C₁ * stateGrowth γ z + C₂ * ‖stateVel z‖ ^ 2) ∂ν (t, x) :=
            integral_mono hxF.abs ((Integrable.const_mul hB C₁).add (Integrable.const_mul hxV C₂))
              (hF_bd t ht_cc x)
        _ = C₁ * (1 + youngPairing (ν (t, x)) (fun z ↦
              stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)) +
            C₂ * youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) := by
            rw [integral_add (Integrable.const_mul hB C₁) (Integrable.const_mul hxV C₂),
              integral_const_mul, integral_const_mul]
            have heq : @stateGrowth d γ =
                fun z ↦ (1 : ℝ) + (stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) :=
              funext fun z ↦ by simp [stateGrowth, add_assoc]
            rw [heq, integral_add (integrable_const 1) hxE, integral_const]
            simp [youngPairing_apply]
    have hx_int := hdom_x.mono' hx_meas hx_ae_bd
    have hnorm_le : ∫ x : PeriodicTorus d, ‖youngPairing (ν (t, x)) (F t x)‖ ≤ K := by
      calc ∫ x : PeriodicTorus d, ‖youngPairing (ν (t, x)) (F t x)‖
          ≤ ∫ x : PeriodicTorus d,
              (C₁ * (1 + youngPairing (ν (t, x)) (fun z ↦
                stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)) +
              C₂ * youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2)) :=
            integral_mono_ae hx_int.norm hdom_x hx_ae_bd
        _ = C₁ * ((2 * Real.pi) ^ d + ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
                stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)) +
              C₂ * ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) := by
            have h1x : Integrable (fun x : PeriodicTorus d ↦
                1 + youngPairing (ν (t, x)) (fun z ↦
                  stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)) volume :=
              (integrable_const (1 : ℝ)).add htE_x
            rw [integral_add (h1x.const_mul C₁) (htV_x.const_mul C₂),
              integral_const_mul, integral_const_mul,
              integral_add (integrable_const (1 : ℝ)) htE_x, integral_const,
              volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
        _ ≤ K := add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl htE_le) hC₁)
            (mul_le_mul_of_nonneg_left htV_le hC₂)
    exact ⟨hz_int, hx_int, hnorm_le⟩
  have hint_prod : Integrable (uncurry fun t x ↦ youngPairing (ν (t, x)) (F t x))
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (PeriodicTorus d))) := by
    rw [integrable_prod_iff hmeas_prod]
    have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
    refine ⟨hslice.mono fun _ h ↦ h.2.1,
      (integrable_const K).mono' hmeas_prod.norm.integral_prod_right' ?_⟩
    filter_upwards [hslice] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact ht.2.2
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  exact ⟨K, hK0, hslice, hint_prod⟩

lemma integrable_torus_fst_mul_torusKerSq {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {g : PeriodicTorus d → ℝ} (hg : Integrable g volume) :
    Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ g p.1 * torusKerSq lam (p.1 - p.2))
      volume := by
  have hint : Integrable (@torusKerSq d lam) volume :=
    integrable_norm_sq_mul_periodicFracKernel hlam0 hlam1
  have hmeas : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      g p.1 * torusKerSq lam (p.1 - p.2)) (volume.prod volume) :=
    (hg.aestronglyMeasurable.comp_fst).mul
      ((measurable_torusKerSq lam).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  change Integrable _ (volume.prod volume)
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · simp_rw [← neg_sub _ x, torusKerSq_neg]
    exact Integrable.const_mul (hint.comp_sub_right x) (g x)
  · set I : ℝ := ∫ z : PeriodicTorus d, torusKerSq lam z
    refine (hg.norm.mul_const I).congr (Eventually.of_forall fun x ↦ ?_)
    have hnorm : (fun y : PeriodicTorus d ↦ ‖g x * torusKerSq lam (x - y)‖) =
        fun y ↦ ‖g x‖ * torusKerSq lam (y - x) := by
      ext y; rw [norm_mul, Real.norm_of_nonneg (torusKerSq_nonneg lam _),
        ← neg_sub y x, torusKerSq_neg]
    dsimp only; rw [hnorm, integral_const_mul, integral_sub_right_eq_self _ x]

lemma integrable_torus_snd_mul_torusKerSq {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {g : PeriodicTorus d → ℝ} (hg : Integrable g volume) :
    Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ g p.2 * torusKerSq lam (p.1 - p.2))
      volume := by
  have h1 := integrable_torus_fst_mul_torusKerSq hlam0 hlam1 hg
  have heq : (fun p : PeriodicTorus d × PeriodicTorus d ↦ g p.2 * torusKerSq lam (p.1 - p.2)) =
      (fun p : PeriodicTorus d × PeriodicTorus d ↦ g p.1 * torusKerSq lam (p.1 - p.2)) ∘
        Prod.swap := by
    ext ⟨x, y⟩; simp only [Function.comp_apply, Prod.swap_prod_mk]
    rw [← neg_sub x y, torusKerSq_neg]
  rw [heq, Measure.volume_eq_prod]
  exact h1.swap

lemma integrable_binaryTensor_moments {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ)
    {μ₁ μ₂ : Measure (StateSpace d)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hE₁ : Integrable (fun z : StateSpace d ↦
      stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ₁)
    (hE₂ : Integrable (fun z : StateSpace d ↦
      stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ₂)
    (hV₁ : Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) μ₁)
    (hV₂ : Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) μ₂) :
    Integrable (fun w : StateSpace d × StateSpace d ↦ stateDensity w.1 * stateDensity w.2)
        (μ₁.prod μ₂) ∧
      Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2)
        (μ₁.prod μ₂) ∧
      Integrable (fun w : StateSpace d × StateSpace d ↦
        ‖stateVel w.1‖ ^ 2 + ‖stateVel w.2‖ ^ 2) (μ₁.prod μ₂) := by
  obtain ⟨_, hs₁, _, _⟩ := integrable_state_moments_of_energy hγ hE₁
  obtain ⟨_, hs₂, _, _⟩ := integrable_state_moments_of_energy hγ hE₂
  have hkin : ∀ {μ : Measure (StateSpace d)},
      Integrable (fun z : StateSpace d ↦
        stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ →
      Integrable (fun z : StateSpace d ↦ stateDensity z * ‖stateVel z‖ ^ 2) μ := fun hE ↦
    hE.mono' ((continuous_stateDensity d).mul
      ((continuous_stateVel d).norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _))]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (stateDensity_nonneg z) γ))
  have hss : Integrable (fun w : StateSpace d × StateSpace d ↦
      stateDensity w.1 * stateDensity w.2) (μ₁.prod μ₂) := hs₁.mul_prod hs₂
  have hk₁ : Integrable (fun w : StateSpace d × StateSpace d ↦
      (stateDensity w.1 * ‖stateVel w.1‖ ^ 2) * stateDensity w.2) (μ₁.prod μ₂) :=
    (hkin hE₁).mul_prod hs₂
  have hk₂ : Integrable (fun w : StateSpace d × StateSpace d ↦
      stateDensity w.1 * (stateDensity w.2 * ‖stateVel w.2‖ ^ 2)) (μ₁.prod μ₂) :=
    hs₁.mul_prod (hkin hE₂)
  have hdv_cont : Continuous (fun w : StateSpace d × StateSpace d ↦
      stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) :=
    (((continuous_stateDensity d).comp continuous_fst).mul
      ((continuous_stateDensity d).comp continuous_snd)).mul
      ((((continuous_stateVel d).comp continuous_fst).sub
        ((continuous_stateVel d).comp continuous_snd)).norm.pow 2)
  have hdv : Integrable (fun w : StateSpace d × StateSpace d ↦
      stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) (μ₁.prod μ₂) := by
    refine ((hk₁.add hk₂).const_mul 2).mono' hdv_cont.aestronglyMeasurable
      (Eventually.of_forall fun w ↦ ?_)
    have hs1 := stateDensity_nonneg w.1
    have hs2 := stateDensity_nonneg w.2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hs1 hs2) (sq_nonneg _))]
    have hnorm : ‖stateVel w.1 - stateVel w.2‖ ^ 2 ≤
        2 * ‖stateVel w.1‖ ^ 2 + 2 * ‖stateVel w.2‖ ^ 2 := by
      have htri := norm_sub_le (stateVel w.1) (stateVel w.2)
      nlinarith [sq_nonneg (‖stateVel w.1‖ - ‖stateVel w.2‖), norm_nonneg (stateVel w.1),
        norm_nonneg (stateVel w.2), norm_nonneg (stateVel w.1 - stateVel w.2)]
    rw [Pi.add_apply]
    calc stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2
        ≤ stateDensity w.1 * stateDensity w.2 *
            (2 * ‖stateVel w.1‖ ^ 2 + 2 * ‖stateVel w.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (mul_nonneg hs1 hs2)
      _ = 2 * ((stateDensity w.1 * ‖stateVel w.1‖ ^ 2) * stateDensity w.2 +
            stateDensity w.1 * (stateDensity w.2 * ‖stateVel w.2‖ ^ 2)) := by ring
  have hvv : Integrable (fun w : StateSpace d × StateSpace d ↦
      ‖stateVel w.1‖ ^ 2 + ‖stateVel w.2‖ ^ 2) (μ₁.prod μ₂) :=
    ((hV₁.mul_prod (integrable_const (1 : ℝ))).add
      ((integrable_const (1 : ℝ)).mul_prod hV₂)).congr
      (Eventually.of_forall fun w ↦ by simp [Pi.add_apply])
  exact ⟨hss, hdv, hvv⟩

private lemma integrableOn_binaryTensor_U_diff_sq_mul_kernel {d : ℕ} [NeZero d]
    {T lam γ : ℝ} (hT : 0 < T) (hlam : lam ∈ Ioo 0 1) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ}
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume := by
  obtain ⟨M_E, _, hbdd_E⟩ := hsol.energy_bdd
  obtain ⟨MU, _, hMU⟩ := hsmooth.U_c1.torusC1Norm_bdd hT.le
  set I : ℝ := ∫ z : PeriodicTorus d, torusKerSq lam z
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ torusKerSq_nonneg lam z
  let U_ext := (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))).indicator (uncurry U)
  have hU_meas := measurable_indicator_Icc_of_continuousOn hsmooth.U_c1.continuousOn
  let G_ext : ℝ × PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ :=
    fun q w ↦ stateDensity w.1 * stateDensity w.2 * ‖U_ext (q.1, q.2.1) - U_ext (q.1, q.2.2)‖ ^ 2
  have hG_car : IsCaratheodoryIntegrand G_ext := by
    refine ⟨fun w ↦ (measurable_const (a := stateDensity w.1 * stateDensity w.2)).mul ((
      (hU_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (hU_meas.comp (measurable_fst.prodMk
        (measurable_snd.comp measurable_snd)))).norm.pow_const 2),
      fun _ ↦ (((continuous_stateDensity d).comp continuous_fst).mul
        ((continuous_stateDensity d).comp continuous_snd)).mul continuous_const⟩
  have hG_eq : ∀ t ∈ Icc 0 T, ∀ p : PeriodicTorus d × PeriodicTorus d, ∀ w,
      stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2 = G_ext (t, p) w := by
    intro t ht p w
    dsimp only [G_ext, U_ext]
    rw [indicator_of_mem (⟨ht, mem_univ _⟩ : (t, p.1) ∈ Icc 0 T ×ˢ univ),
      indicator_of_mem (⟨ht, mem_univ _⟩ : (t, p.2) ∈ Icc 0 T ×ˢ univ)]
    rfl
  have hmeas_pair :=
    hsol.young_ν.fiberBinaryTensorMeasure.stronglyMeasurable_youngPairing_caratheodory hG_car
  have hmeas_prod : AEStronglyMeasurable (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2))
      ((volume.restrict (Ioo 0 T)).prod
        (volume : Measure (PeriodicTorus d × PeriodicTorus d))) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    refine (hmeas_pair.aestronglyMeasurable.mul
      ((measurable_periodicFracKernel lam).comp
        ((measurable_fst.sub measurable_snd).comp measurable_snd)).aestronglyMeasurable
      ).restrict.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)]
      with ⟨t, p⟩ ⟨ht, _⟩
    have hfn : G_ext (t, p) = fun w ↦
        stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2 :=
      funext fun w ↦ (hG_eq t (Ioo_subset_Icc_self ht) p w).symm
    dsimp only [uncurry, Function.comp_def]
    rw [Pi.mul_apply, binaryTensorYoungMeasure_def, hfn]
    rfl
  set K : ℝ := MU ^ 2 * I * ((2 * Real.pi) ^ d + M_E)
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) volume ∧
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hbdd_E] with t ht ⟨htE_z, htE_x, htE_le⟩
    have ht_cc := Ioo_subset_Icc_self ht
    let g : PeriodicTorus d → ℝ := fun x ↦
      1 + youngPairing (ν (t, x)) (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)
    have hg_int : Integrable g volume := (integrable_const (1 : ℝ)).add htE_x
    have hdom_p : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        (MU ^ 2 / 2 : ℝ) * (g p.1 * torusKerSq lam (p.1 - p.2) +
          g p.2 * torusKerSq lam (p.1 - p.2))) volume :=
      ((integrable_torus_fst_mul_torusKerSq hlam.1 hlam.2 hg_int).add
        (integrable_torus_snd_mul_torusKerSq hlam.1 hlam.2 hg_int)).const_mul _
    have hmeas_p : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) volume := by
      refine ((hmeas_pair.comp_measurable
        (measurable_const (a := t).prodMk measurable_id)).aestronglyMeasurable.mul
        ((measurable_periodicFracKernel lam).comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable).congr
        (Eventually.of_forall fun p ↦ ?_)
      have hfn : G_ext (t, p) = fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2 :=
        funext fun w ↦ (hG_eq t ht_cc p w).symm
      rw [Pi.mul_apply, binaryTensorYoungMeasure_def]
      dsimp only [Function.comp_def, id_eq]
      rw [hfn]; rfl
    have hfst_z : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        Integrable (fun z : StateSpace d ↦
          stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) (ν (t, p.1)) :=
      Measure.quasiMeasurePreserving_fst.ae htE_z
    have hsnd_z : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        Integrable (fun z : StateSpace d ↦
          stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) (ν (t, p.2)) :=
      Measure.quasiMeasurePreserving_snd.ae htE_z
    have hss_pt : ∀ w : StateSpace d × StateSpace d,
        stateDensity w.1 * stateDensity w.2 ≤
          (1 / 2 : ℝ) * (stateGrowth γ w.1 + stateGrowth γ w.2) :=
      fun w ↦ by
        have hs1 := sq_le_one_add_rpow hγ (stateDensity_nonneg w.1)
        have hs2 := sq_le_one_add_rpow hγ (stateDensity_nonneg w.2)
        have hk1 := mul_nonneg (stateDensity_nonneg w.1) (sq_nonneg ‖stateVel w.1‖)
        have hk2 := mul_nonneg (stateDensity_nonneg w.2) (sq_nonneg ‖stateVel w.2‖)
        dsimp [stateGrowth]; nlinarith [sq_nonneg (stateDensity w.1 - stateDensity w.2)]
    have hae_bd : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)‖ ≤
          (MU ^ 2 / 2 : ℝ) * (g p.1 * torusKerSq lam (p.1 - p.2) +
            g p.2 * torusKerSq lam (p.1 - p.2)) := by
      filter_upwards [hfst_z, hsnd_z] with p hp1 hp2
      have := hsol.young_ν.isProbabilityMeasure (t, p.1)
      have := hsol.young_ν.isProbabilityMeasure (t, p.2)
      have := hsol.young_ν.fiberBinaryTensorMeasure.isProbabilityMeasure (t, p)
      have hnn_p : 0 ≤ youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) := by
        rw [youngPairing_apply]
        exact integral_nonneg fun w ↦ mul_nonneg (mul_nonneg (stateDensity_nonneg w.1)
          (stateDensity_nonneg w.2)) (sq_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg hnn_p (periodicFracKernel_nonneg lam _))]
      have hB1 : Integrable (@stateGrowth d γ) (ν (t, p.1)) := integrable_stateGrowth_of_energy hp1
      have hB2 : Integrable (@stateGrowth d γ) (ν (t, p.2)) := integrable_stateGrowth_of_energy hp2
      have hprod1 : Integrable (fun w : StateSpace d × StateSpace d ↦ stateGrowth γ w.1 * (1 : ℝ))
          (binaryTensorYoungMeasure ν (t, p)) := by
        rw [binaryTensorYoungMeasure_apply]; exact hB1.mul_prod (integrable_const (1 : ℝ))
      have hprod2 : Integrable (fun w : StateSpace d × StateSpace d ↦ (1 : ℝ) * stateGrowth γ w.2)
          (binaryTensorYoungMeasure ν (t, p)) := by
        rw [binaryTensorYoungMeasure_apply]; exact (integrable_const (1 : ℝ)).mul_prod hB2
      have hdom_w : Integrable (fun w : StateSpace d × StateSpace d ↦
          (1 / 2 : ℝ) * (stateGrowth γ w.1 + stateGrowth γ w.2))
          (binaryTensorYoungMeasure ν (t, p)) :=
        Integrable.congr ((hprod1.add hprod2).const_mul (1 / 2 : ℝ))
          (Eventually.of_forall fun w ↦ by simp [Pi.add_apply])
      have hw_cont : Continuous (fun w : StateSpace d × StateSpace d ↦
          stateDensity w.1 * stateDensity w.2) :=
        ((continuous_stateDensity d).comp continuous_fst).mul
          ((continuous_stateDensity d).comp continuous_snd)
      have hss_int : Integrable (fun w : StateSpace d × StateSpace d ↦
          stateDensity w.1 * stateDensity w.2) (binaryTensorYoungMeasure ν (t, p)) := by
        refine hdom_w.mono' hw_cont.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2))]
        exact hss_pt w
      have hg_pair : ∀ (x : PeriodicTorus d)
          (hx : Integrable (fun z : StateSpace d ↦
            stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) (ν (t, x))),
          youngPairing (ν (t, x)) (stateGrowth γ) = g x := fun x hx ↦ by
        have := hsol.young_ν.isProbabilityMeasure (t, x)
        have heq : @stateGrowth d γ = fun z ↦ (1 : ℝ) +
            (stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) := by
          ext z; simp [stateGrowth, add_assoc]
        rw [heq, youngPairing_add (integrable_const 1) hx, youngPairing_const]
      have hss_le : youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2) ≤ (1 / 2 : ℝ) * (g p.1 + g p.2) := by
        have h1 : Integrable (fun w : StateSpace d × StateSpace d ↦ stateGrowth γ w.1)
            (binaryTensorYoungMeasure ν (t, p)) := by simpa only [mul_one] using hprod1
        have h2 : Integrable (fun w : StateSpace d × StateSpace d ↦ stateGrowth γ w.2)
            (binaryTensorYoungMeasure ν (t, p)) := by simpa only [one_mul] using hprod2
        have hf1 : youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateGrowth γ w.1) = g p.1 := by
          rw [binaryTensorYoungMeasure_def,
            youngPairing_fiberBinaryTensorMeasure_fst hsol.young_ν t p.1 p.2, hg_pair p.1 hp1]
        have hf2 : youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateGrowth γ w.2) = g p.2 := by
          rw [binaryTensorYoungMeasure_def,
            youngPairing_fiberBinaryTensorMeasure_snd hsol.young_ν t p.1 p.2, hg_pair p.2 hp2]
        calc youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
              stateDensity w.1 * stateDensity w.2)
            ≤ youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
                (1 / 2 : ℝ) * (stateGrowth γ w.1 + stateGrowth γ w.2)) :=
              youngPairing_mono_ae hss_int hdom_w (Eventually.of_forall hss_pt)
          _ = (1 / 2 : ℝ) * (g p.1 + g p.2) := by
              rw [youngPairing_const_mul, youngPairing_add h1 h2, hf1, hf2]
      have hU_lip : ‖U t p.1 - U t p.2‖ ^ 2 ≤ MU ^ 2 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 := by
        have h1 := (norm_sub_le_of_isC1Torus (hsmooth.U_c1.isC1Torus ht_cc) p.1 p.2).trans
          (mul_le_mul_of_nonneg_right (hMU t ht_cc) (norm_nonneg _))
        calc ‖U t p.1 - U t p.2‖ ^ 2
            ≤ (MU * ‖torusCenteredRep (p.1 - p.2)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = MU ^ 2 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 := by ring
      have hg_nn : ∀ x : PeriodicTorus d, 0 ≤ g x := fun x ↦ add_nonneg zero_le_one (by
        rw [youngPairing_apply]
        exact integral_nonneg fun z ↦ add_nonneg (Real.rpow_nonneg (stateDensity_nonneg z) γ)
          (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)))
      rw [youngPairing_mul_const]
      calc youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
              stateDensity w.1 * stateDensity w.2) * ‖U t p.1 - U t p.2‖ ^ 2 *
            periodicFracKernel lam (p.1 - p.2)
          ≤ ((1 / 2 : ℝ) * (g p.1 + g p.2)) *
              (MU ^ 2 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2) *
              periodicFracKernel lam (p.1 - p.2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hss_le hU_lip (sq_nonneg _)
              (mul_nonneg (by positivity) (add_nonneg (hg_nn p.1) (hg_nn p.2))))
              (periodicFracKernel_nonneg lam _)
        _ = (MU ^ 2 / 2 : ℝ) * (g p.1 * torusKerSq lam (p.1 - p.2) +
              g p.2 * torusKerSq lam (p.1 - p.2)) := by
            simp only [torusKerSq]; ring
    have hp_int := hdom_p.mono' hmeas_p hae_bd
    have hint_g : ∫ x : PeriodicTorus d, g x ≤ (2 * Real.pi) ^ d + M_E := by
      rw [show g = fun x ↦ (1 : ℝ) + youngPairing (ν (t, x))
          (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) from rfl,
        integral_add (integrable_const (1 : ℝ)) htE_x, integral_const,
        volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
      exact add_le_add le_rfl htE_le
    have hK_le : ∫ p : PeriodicTorus d × PeriodicTorus d,
        ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)‖ ≤ K := by
      have hi1 := integrable_torus_fst_mul_torusKerSq hlam.1 hlam.2 hg_int
      have hi2 := integrable_torus_snd_mul_torusKerSq hlam.1 hlam.2 hg_int
      have hk1 : ∫ p : PeriodicTorus d × PeriodicTorus d, g p.1 * torusKerSq lam (p.1 - p.2) =
          (∫ x : PeriodicTorus d, g x) * I := by
        change ∫ p : PeriodicTorus d × PeriodicTorus d, _ ∂(volume.prod volume) = _
        rw [integral_prod _ hi1, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [integral_const_mul]; congr 1
        simp_rw [← neg_sub _ x, torusKerSq_neg]
        exact integral_sub_right_eq_self _ x
      have hk2 : ∫ p : PeriodicTorus d × PeriodicTorus d, g p.2 * torusKerSq lam (p.1 - p.2) =
          (∫ x : PeriodicTorus d, g x) * I := by
        change ∫ p : PeriodicTorus d × PeriodicTorus d, _ ∂(volume.prod volume) = _
        rw [integral_prod_symm _ hi2, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [integral_const_mul]; congr 1
        exact integral_sub_right_eq_self _ y
      calc ∫ p : PeriodicTorus d × PeriodicTorus d,
            ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
              stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
              periodicFracKernel lam (p.1 - p.2)‖
          ≤ ∫ p : PeriodicTorus d × PeriodicTorus d,
              (MU ^ 2 / 2 : ℝ) * (g p.1 * torusKerSq lam (p.1 - p.2) +
                g p.2 * torusKerSq lam (p.1 - p.2)) :=
            integral_mono_ae hp_int.norm hdom_p hae_bd
        _ = (MU ^ 2 / 2 : ℝ) * ((∫ x : PeriodicTorus d, g x) * I +
              (∫ x : PeriodicTorus d, g x) * I) := by
            rw [integral_const_mul, integral_add hi1 hi2, hk1, hk2]
        _ = (MU ^ 2 * I) * ∫ x : PeriodicTorus d, g x := by ring
        _ ≤ K := mul_le_mul_of_nonneg_left hint_g (mul_nonneg (sq_nonneg _) hI0)
    exact ⟨hp_int, hK_le⟩
  have hint_prod : Integrable (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2))
      ((volume.restrict (Ioo 0 T)).prod
        (volume : Measure (PeriodicTorus d × PeriodicTorus d))) := by
    rw [integrable_prod_iff hmeas_prod]
    have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
    refine ⟨hslice.mono fun _ h ↦ h.1,
      (integrable_const K).mono' hmeas_prod.norm.integral_prod_right' ?_⟩
    filter_upwards [hslice] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact ht.2
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  exact hint_prod

lemma integrableOn_binaryTensor_mul_kernel_of_bound {d : ℕ} [NeZero d]
    {T lam γ : ℝ} (hT : 0 < T) (hlam : lam ∈ Ioo 0 1) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ}
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U)
    {G : ℝ → PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ}
    {G_ext : ℝ × PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ}
    (hG_car : IsCaratheodoryIntegrand G_ext)
    (hG_eq : ∀ t ∈ Icc 0 T, ∀ p w, G t p w = G_ext (t, p) w)
    (hG_int : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
      Integrable (G t p) (binaryTensorYoungMeasure ν (t, p)))
    {C_diss C_lip : ℝ} (_hC_diss : 0 ≤ C_diss) (_hC_lip : 0 ≤ C_lip)
    (hG_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
      ∀ᵐ w ∂binaryTensorYoungMeasure ν (t, p),
        |G t p w| ≤
          C_diss * (stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
          C_lip * (stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2)) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (G t p) *
        periodicFracKernel lam (p.1 - p.2)) volume) ∧
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (G t p) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume := by
  obtain ⟨_, _, hbdd_E⟩ := hsol.energy_bdd
  obtain ⟨_, _, hbdd_v⟩ := hsol.vel_sq_bdd
  have hD_prod : Integrable (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2))
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]; exact hsol.nonlocal_diss_integrable
  have hL_prod : Integrable (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2))
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact integrableOn_binaryTensor_U_diff_sq_mul_kernel hT hlam hγ hsol hsmooth
  obtain ⟨hD_slice, hD_t⟩ := (integrable_prod_iff hD_prod.aestronglyMeasurable).mp hD_prod
  obtain ⟨hL_slice, hL_t⟩ := (integrable_prod_iff hL_prod.aestronglyMeasurable).mp hL_prod
  have hmeas_pair :=
    hsol.young_ν.fiberBinaryTensorMeasure.stronglyMeasurable_youngPairing_caratheodory hG_car
  have hmeas_prod : AEStronglyMeasurable (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (G t p) *
        periodicFracKernel lam (p.1 - p.2))
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    refine (hmeas_pair.aestronglyMeasurable.mul
      ((measurable_periodicFracKernel lam).comp
        ((measurable_fst.sub measurable_snd).comp measurable_snd)).aestronglyMeasurable
      ).restrict.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)]
      with ⟨t, p⟩ ⟨ht, _⟩
    have hfn : G_ext (t, p) = G t p := funext fun w ↦ (hG_eq t (Ioo_subset_Icc_self ht) p w).symm
    rw [Pi.mul_apply, binaryTensorYoungMeasure_def]
    dsimp only [uncurry, Function.comp_def]
    rw [hfn]; rfl
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν (t, p)) (G t p) *
          periodicFracKernel lam (p.1 - p.2)) volume ∧
      ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (G t p) *
          periodicFracKernel lam (p.1 - p.2)‖ ≤
          C_diss * (youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) +
          C_lip * (youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hbdd_E, hbdd_v, hD_slice, hL_slice,
      hG_int, hG_bd] with t ht ⟨htE_z, _, _⟩ ⟨htV_z, _, _⟩ htD htL htG_int htG_bd
    have ht_cc := Ioo_subset_Icc_self ht
    have hmeas_p : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν (t, p)) (G t p) *
          periodicFracKernel lam (p.1 - p.2)) volume := by
      refine ((hmeas_pair.comp_measurable
        (measurable_const (a := t).prodMk measurable_id)).aestronglyMeasurable.mul
        ((measurable_periodicFracKernel lam).comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable).congr
        (Eventually.of_forall fun p ↦ ?_)
      have hfn : G_ext (t, p) = G t p := funext fun w ↦ (hG_eq t ht_cc p w).symm
      rw [Pi.mul_apply, binaryTensorYoungMeasure_def]
      dsimp only [Function.comp_def, id_eq]
      rw [hfn]; rfl
    have hfstE : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        Integrable (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)
          (ν (t, p.1)) := Measure.quasiMeasurePreserving_fst.ae htE_z
    have hsndE : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        Integrable (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)
          (ν (t, p.2)) := Measure.quasiMeasurePreserving_snd.ae htE_z
    have hfstV : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        Integrable (fun z ↦ ‖stateVel z‖ ^ 2) (ν (t, p.1)) :=
      Measure.quasiMeasurePreserving_fst.ae htV_z
    have hsndV : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        Integrable (fun z ↦ ‖stateVel z‖ ^ 2) (ν (t, p.2)) :=
      Measure.quasiMeasurePreserving_snd.ae htV_z
    have hae_p : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (G t p) *
          periodicFracKernel lam (p.1 - p.2)‖ ≤
          C_diss * (youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) +
          C_lip * (youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) := by
      filter_upwards [hfstE, hsndE, hfstV, hsndV, htG_int, htG_bd] with
        p hpE1 hpE2 hpV1 hpV2 hpG hpbd
      have := hsol.young_ν.isProbabilityMeasure (t, p.1)
      have := hsol.young_ν.isProbabilityMeasure (t, p.2)
      obtain ⟨hss, hdv, _⟩ := integrable_binaryTensor_moments hγ hpE1 hpE2 hpV1 hpV2
      have hdv' : Integrable (fun w : StateSpace d × StateSpace d ↦
          stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2)
          (binaryTensorYoungMeasure ν (t, p)) := by
        rw [binaryTensorYoungMeasure_apply]; exact hdv
      have hlip_int : Integrable (fun w : StateSpace d × StateSpace d ↦
          stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2)
          (binaryTensorYoungMeasure ν (t, p)) := by
        rw [binaryTensorYoungMeasure_apply]; exact hss.mul_const _
      rw [norm_mul, Real.norm_of_nonneg (periodicFracKernel_nonneg lam _), Real.norm_eq_abs,
        youngPairing_apply]
      have hpair_bd : |∫ w, G t p w ∂binaryTensorYoungMeasure ν (t, p)| ≤
          C_diss * youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
          C_lip * youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) := by
        calc |∫ w, G t p w ∂binaryTensorYoungMeasure ν (t, p)|
            ≤ ∫ w, |G t p w| ∂binaryTensorYoungMeasure ν (t, p) := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := binaryTensorYoungMeasure ν (t, p)) (G t p)
          _ ≤ ∫ w, (C_diss * (stateDensity w.1 * stateDensity w.2 *
                ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
              C_lip * (stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2))
              ∂binaryTensorYoungMeasure ν (t, p) :=
              integral_mono_ae hpG.abs
                ((hdv'.const_mul C_diss).add (hlip_int.const_mul C_lip)) hpbd
          _ = C_diss * youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
                stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
              C_lip * youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
                stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) := by
              rw [integral_add (hdv'.const_mul C_diss) (hlip_int.const_mul C_lip),
                integral_const_mul, integral_const_mul]
              simp only [youngPairing_apply]
      calc |∫ w, G t p w ∂binaryTensorYoungMeasure ν (t, p)| * periodicFracKernel lam (p.1 - p.2)
          ≤ (C_diss * youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
                stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
              C_lip * youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
                stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2)) *
              periodicFracKernel lam (p.1 - p.2) :=
            mul_le_mul_of_nonneg_right hpair_bd (periodicFracKernel_nonneg lam _)
        _ = _ := by ring
    exact ⟨((htD.const_mul C_diss).add (htL.const_mul C_lip)).mono' hmeas_p hae_p, hae_p⟩
  refine ⟨hslice.mono fun _ h ↦ h.1, ?_⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
    integrable_prod_iff hmeas_prod]
  refine ⟨hslice.mono fun _ h ↦ h.1, ?_⟩
  have hdom_t : Integrable (fun t ↦
      C_diss * (∫ p : PeriodicTorus d × PeriodicTorus d,
        ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)‖) +
      C_lip * (∫ p : PeriodicTorus d × PeriodicTorus d,
        ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)‖)) (volume.restrict (Ioo 0 T)) :=
    (hD_t.const_mul C_diss).add (hL_t.const_mul C_lip)
  refine hdom_t.mono' hmeas_prod.norm.integral_prod_right' ?_
  filter_upwards [hslice, hD_slice, hL_slice] with t ⟨htG, ht_ae⟩ htD htL
  dsimp only [uncurry] at htD htL
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hnn_int : ∀ {F : PeriodicTorus d × PeriodicTorus d → ℝ},
      (∀ p, 0 ≤ F p) → (∫ p, F p) = ∫ p, ‖F p‖ := fun hF ↦
    integral_congr_ae (Eventually.of_forall fun p ↦ (Real.norm_of_nonneg (hF p)).symm)
  have hnn_p : ∀ (g : PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ),
      (∀ p w, 0 ≤ g p w) →
      ∀ p, 0 ≤ youngPairing (binaryTensorYoungMeasure ν (t, p)) (g p) *
        periodicFracKernel lam (p.1 - p.2) := fun g hg p ↦
    mul_nonneg (by rw [youngPairing_apply]; exact integral_nonneg (hg p))
      (periodicFracKernel_nonneg lam _)
  calc ∫ p : PeriodicTorus d × PeriodicTorus d,
        ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (G t p) *
          periodicFracKernel lam (p.1 - p.2)‖
      ≤ ∫ p : PeriodicTorus d × PeriodicTorus d,
          (C_diss * (youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) +
          C_lip * (youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2))) :=
        integral_mono_ae htG.norm ((htD.const_mul C_diss).add (htL.const_mul C_lip)) ht_ae
    _ = C_diss * (∫ p, youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) +
        C_lip * (∫ p, youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) := by
        rw [integral_add (htD.const_mul C_diss) (htL.const_mul C_lip),
          integral_const_mul, integral_const_mul]
    _ = C_diss * (∫ p : PeriodicTorus d × PeriodicTorus d,
          ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)‖) +
        C_lip * (∫ p : PeriodicTorus d × PeriodicTorus d,
          ‖youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)‖) := by
        rw [hnn_int (hnn_p _ fun _ w ↦ mul_nonneg
            (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _)),
          hnn_int (hnn_p _ fun _ w ↦ mul_nonneg
            (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _))]

/-! ### 3. Mean-velocity integrability and principal-value symmetrization -/

lemma integrable_stateVel_of_sq {d : ℕ} {μ : Measure (StateSpace d)} [IsProbabilityMeasure μ]
    (hV : Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) μ) :
    Integrable (@stateVel d) μ ∧
      ‖youngMeanVel μ‖ ≤ 1 + youngPairing μ (fun z ↦ ‖stateVel z‖ ^ 2) := by
  have hv : Integrable (@stateVel d) μ := by
    refine ((integrable_const (1 : ℝ)).add hV).mono' (continuous_stateVel d).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Pi.add_apply]
    nlinarith [sq_nonneg (1 - ‖stateVel z‖), norm_nonneg (stateVel z)]
  refine ⟨hv, ?_⟩
  rw [youngMeanVel_def, youngVecPairing_def]
  calc ‖∫ z, stateVel z ∂μ‖
      ≤ ∫ z, ‖stateVel z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ((1 : ℝ) + ‖stateVel z‖ ^ 2) ∂μ :=
        integral_mono hv.norm ((integrable_const 1).add hV) fun z ↦ by
          nlinarith [sq_nonneg (1 - ‖stateVel z‖), norm_nonneg (stateVel z)]
    _ = 1 + youngPairing μ (fun z ↦ ‖stateVel z‖ ^ 2) := by
        rw [integral_add (integrable_const 1) hV, integral_const]
        simp [youngPairing_apply]

lemma integrable_youngMeanVel_of_vel_sq {d : ℕ}
    {ν_slice : PeriodicTorus d → Measure (StateSpace d)} (hν : IsYoungMeasure ν_slice)
    (hV_z : ∀ᵐ x ∂volume, Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) (ν_slice x))
    (hV_x : Integrable (fun x : PeriodicTorus d ↦
      youngPairing (ν_slice x) (fun z ↦ ‖stateVel z‖ ^ 2)) volume) :
    Integrable (fun x : PeriodicTorus d ↦ youngMeanVel (ν_slice x)) volume := by
  have hm : StronglyMeasurable fun x : PeriodicTorus d ↦
      ∑ i : Fin d, youngPairing (ν_slice x)
        (fun z ↦ ⟪stateVel z, EuclideanSpace.single i (1 : ℝ)⟫) •
        EuclideanSpace.single i (1 : ℝ) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin d))
      (by simp [stronglyMeasurable_const]) fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact ((hν.stronglyMeasurable_youngPairing
      (Continuous.inner (𝕜 := ℝ) (continuous_stateVel d)
        (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
        ).stronglyMeasurable).smul_const (EuclideanSpace.single i (1 : ℝ))).add ih
  have hae_eq : (fun x : PeriodicTorus d ↦
      ∑ i : Fin d, youngPairing (ν_slice x)
        (fun z ↦ ⟪stateVel z, EuclideanSpace.single i (1 : ℝ)⟫) •
        EuclideanSpace.single i (1 : ℝ)) =ᵐ[volume]
      fun x ↦ youngMeanVel (ν_slice x) := by
    filter_upwards [hV_z] with x hxV
    have := hν.isProbabilityMeasure x
    obtain ⟨hvel, _⟩ := integrable_stateVel_of_sq hxV
    have hcoord : ∀ i : Fin d,
        youngPairing (ν_slice x) (fun z ↦ ⟪stateVel z, EuclideanSpace.single i (1 : ℝ)⟫) =
          youngMeanVel (ν_slice x) i := fun i ↦ by
      have hin := inner_youngVecPairing hvel (EuclideanSpace.single i (1 : ℝ))
      rw [youngMeanVel_def] at *; simpa [EuclideanSpace.inner_single_right] using hin.symm
    simp_rw [hcoord]
    ext j; simp [Pi.single_apply]
  refine ((integrable_const (1 : ℝ)).add hV_x).mono' (hm.aestronglyMeasurable.congr hae_eq) ?_
  filter_upwards [hV_z] with x hxV
  have := hν.isProbabilityMeasure x
  dsimp only [Pi.add_apply]
  exact (integrable_stateVel_of_sq hxV).2

/-- Principal-value symmetrization identity (`\eqref{today 001}`–`\eqref{today 003}`) on a
time slice $t \in [0, T]$. -/
theorem pv_symmetrization_slice {d : ℕ} [NeZero d] {T lam γ : ℝ} (hlam : lam ∈ Ioo 0 1)
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} (hν : IsYoungMeasure ν)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) {t : ℝ} (ht_cc : t ∈ Icc 0 T)
    (htV_z : ∀ᵐ x : PeriodicTorus d ∂volume,
      Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) (ν (t, x)))
    (htV_x : Integrable (fun x : PeriodicTorus d ↦
      youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2)) volume)
    (ht_rr : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        r t p.1 * r t p.2 * ⟪U t p.1 - U t p.2,
          (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
        periodicFracKernel lam (p.1 - p.2)) volume) :
    (∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
      r t x * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫)) =
    (1 / 2 : ℝ) * ∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        r t p.1 * r t p.2 * ⟪U t p.1 - U t p.2,
          (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
        periodicFracKernel lam (p.1 - p.2) := by
  have hT0 : 0 ≤ T := ht_cc.1.trans ht_cc.2
  have hr_c1 := hsmooth.r_c1.isC1Torus ht_cc
  have hU_c2 := hsmooth.U_c2 t ht_cc
  have hU_c1 := hU_c2.isC1Torus
  have hνt : IsYoungMeasure (fun x : PeriodicTorus d ↦ ν (t, x)) :=
    hν.comp_measurable (measurable_const.prodMk measurable_id)
  let w : PeriodicTorus d → EuclideanSpace ℝ (Fin d) := fun x ↦ youngMeanVel (ν (t, x))
  have hw_int : Integrable w volume := integrable_youngMeanVel_of_vel_sq hνt htV_z htV_x
  have hUw_int : Integrable (fun x : PeriodicTorus d ↦ U t x - w x) volume :=
    (hU_c1.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).sub hw_int
  have hlhs_eq : (∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
      r t x * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫)) =
      ∫ x : PeriodicTorus d, r t x * ⟪U t x - w x, alignmentForcePV lam (r t) (U t) x⟫ := by
    refine integral_congr_ae (htV_z.mono fun x hxV ↦ ?_)
    dsimp only
    have := hν.isProbabilityMeasure (t, x)
    obtain ⟨hvel, _⟩ := integrable_stateVel_of_sq hxV
    set A := alignmentForcePV lam (r t) (U t) x
    have h1 : Integrable (fun z : StateSpace d ↦ U t x - stateVel z) (ν (t, x)) :=
      (integrable_const (U t x)).sub hvel
    rw [youngPairing_const_mul, ← inner_youngVecPairing h1 A, youngVecPairing_def,
      integral_sub (integrable_const _) hvel, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul, ← youngVecPairing_def, ← youngMeanVel_def]
  rw [hlhs_eq]
  obtain ⟨C_tr, hC_tr0, hC_tr⟩ := exists_norm_alignmentForceTrunc_le hT0 hlam hsmooth
  obtain ⟨Mr, hMr0, hMr⟩ := hsmooth.r_c1.torusC1Norm_bdd hT0
  obtain ⟨MU, hMU0, hMU⟩ := hsmooth.U_c1.torusC1Norm_bdd hT0
  have hr_bd : ∀ z : PeriodicTorus d, |r t z| ≤ Mr := fun z ↦ by
    simpa [Real.norm_eq_abs] using (norm_le_torusC1Norm hr_c1 z).trans (hMr t ht_cc)
  have hU_bd : ∀ y z : PeriodicTorus d, ‖U t y - U t z‖ ≤ 2 * MU := fun y z ↦
    (norm_sub_le _ _).trans <| (add_le_add ((norm_le_torusC1Norm hU_c1 y).trans (hMU t ht_cc))
      ((norm_le_torusC1Norm hU_c1 z).trans (hMU t ht_cc))).trans_eq (by ring)
  let G : PeriodicTorus d × PeriodicTorus d → ℝ := fun p ↦
    youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun q ↦
      r t p.1 * r t p.2 * ⟪U t p.1 - U t p.2,
        (stateVel q.1 - stateVel q.2) - (U t p.1 - U t p.2)⟫) *
      periodicFracKernel lam (p.1 - p.2)
  let S : ℝ → Set (PeriodicTorus d × PeriodicTorus d) :=
    fun δ ↦ {p | δ ≤ ‖torusCenteredRep (p.1 - p.2)‖}
  have hS_ms : ∀ δ : ℝ, MeasurableSet (S δ) := fun δ ↦
    measurableSet_le measurable_const
      ((measurable_torusCenteredRep.comp (measurable_fst.sub measurable_snd)).norm)
  have hlhs_lim : Tendsto (fun δ : ℝ ↦ ∫ x : PeriodicTorus d,
      r t x * ⟪U t x - w x, alignmentForceTrunc lam δ (r t) (U t) x⟫) (𝓝[>] 0)
      (𝓝 (∫ x : PeriodicTorus d,
        r t x * ⟪U t x - w x, alignmentForcePV lam (r t) (U t) x⟫)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ Mr * C_tr * ‖U t x - w x‖) ?_ ?_ ((hUw_int.norm).const_mul (Mr * C_tr)) ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hAtr_cont : Continuous (fun x ↦ alignmentForceTrunc lam δ (r t) (U t) x) := by
        have hms_z : MeasurableSet {z : PeriodicTorus d | δ ≤ ‖torusCenteredRep z‖} :=
          measurableSet_le measurable_const measurable_torusCenteredRep.norm
        have hfn : (fun x ↦ alignmentForceTrunc lam δ (r t) (U t) x) = fun x ↦
            ∫ z : PeriodicTorus d, {z | δ ≤ ‖torusCenteredRep z‖}.indicator
              (alignmentForceSymIntegrand lam (r t) (U t) x) z := by
          ext x
          rw [alignmentForceTrunc_eq_setIntegral_sym hlam.1 hδ hr_c1.continuous hU_c1.continuous x,
            integral_indicator hms_z]
        rw [hfn]
        set C_s : ℝ := (1 / 2 : ℝ) * Mr * torusC2Bound (U t) + Mr * MU
        refine continuous_of_dominated
          (bound := fun z ↦ C_s * (‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z))
          (fun x ↦ (integrable_alignmentForceSymIntegrand hlam.1 hlam.2 hr_c1 hU_c2
            x).aestronglyMeasurable.indicator hms_z)
          (fun x ↦ Eventually.of_forall fun z ↦ (norm_indicator_le_norm_self _ z).trans <|
            (norm_alignmentForceSymIntegrand_le hr_c1 hU_c2 x z).trans <|
              mul_le_mul_of_nonneg_right (add_le_add
                (by
                  rw [mul_assoc, mul_assoc (1 / 2 : ℝ)]
                  exact mul_le_mul_of_nonneg_left (mul_le_mul (hMr t ht_cc) le_rfl
                    (torusC2Bound_nonneg hU_c2) hMr0) (by positivity))
                (mul_le_mul (hMr t ht_cc) (hMU t ht_cc) (torusC1Norm_nonneg hU_c1) hMr0))
                (mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg _ _)))
          ((integrable_norm_sq_mul_periodicFracKernel hlam.1 hlam.2).const_mul C_s)
          (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ {z : PeriodicTorus d | δ ≤ ‖torusCenteredRep z‖}
        · simp only [indicator_of_mem hz, alignmentForceSymIntegrand_def]
          exact (continuous_const (y := (1 / 2 : ℝ) * periodicFracKernel lam z)).smul
            (((hr_c1.continuous.comp (continuous_id.add continuous_const)).smul
              ((hU_c1.continuous.comp (continuous_id.add continuous_const)).sub hU_c1.continuous)
              ).add
              ((hr_c1.continuous.comp (continuous_id.sub continuous_const)).smul
                ((hU_c1.continuous.comp (continuous_id.sub continuous_const)).sub
                  hU_c1.continuous)))
        · simp [indicator_of_notMem hz, continuous_const]
      exact hr_c1.continuous.aestronglyMeasurable.mul
        ((Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd).comp_aestronglyMeasurable
          (hUw_int.aestronglyMeasurable.prodMk hAtr_cont.aestronglyMeasurable))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hr_bd x) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hC_tr δ hδ t ht_cc x) (norm_nonneg _)))
        (abs_nonneg _) hMr0).trans_eq (by ring)
    · exact Eventually.of_forall fun x ↦ tendsto_const_nhds.mul <|
        Filter.Tendsto.inner tendsto_const_nhds
          (tendsto_alignmentForceTrunc_alignmentForcePV hlam.1 hlam.2 hr_c1 hU_c2 x)
  have hrhs_lim : Tendsto (fun δ : ℝ ↦ (1 / 2 : ℝ) * ∫ p, (S δ).indicator G p) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * ∫ p, G p)) := by
    refine Filter.Tendsto.const_mul (1 / 2 : ℝ) <|
      tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖G p‖)
        (Eventually.of_forall fun δ ↦ ht_rr.aestronglyMeasurable.indicator (hS_ms δ))
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun p ↦ norm_indicator_le_norm_self _ p)
        ht_rr.norm ?_
    have hae_ne : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume, p.1 ≠ p.2 := by
      rw [ae_iff]; simpa [Classical.not_not] using volume_diag_periodicTorus_eq_zero (d := d)
    filter_upwards [hae_ne] with p hp
    refine tendsto_const_nhds.congr' ?_
    have hpos : 0 < ‖torusCenteredRep (p.1 - p.2)‖ :=
      norm_pos_iff.mpr (mt torusCenteredRep_eq_zero_iff.mp (sub_ne_zero.mpr hp))
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    exact (indicator_of_mem (s := S δ) (show p ∈ S δ from hδ.2.le) G).symm
  have htrunc_eq : (fun δ : ℝ ↦ ∫ x : PeriodicTorus d,
      r t x * ⟪U t x - w x, alignmentForceTrunc lam δ (r t) (U t) x⟫) =ᶠ[𝓝[>] 0]
      fun δ : ℝ ↦ (1 / 2 : ℝ) * ∫ p, (S δ).indicator G p := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨C_k, hC_k0, hC_k⟩ := exists_periodicFracKernel_le_of_le_norm hlam.1 hδ
    let F0 : PeriodicTorus d × PeriodicTorus d → ℝ := (S δ).indicator fun p ↦
      r t p.1 * r t p.2 * ⟪U t p.1 - w p.1, U t p.2 - U t p.1⟫ * periodicFracKernel lam (p.1 - p.2)
    have hF0_meas : AEStronglyMeasurable F0 (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
          r t p.1 * r t p.2) (volume.prod volume) :=
        ((hr_c1.continuous.comp continuous_fst).mul
          (hr_c1.continuous.comp continuous_snd)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
          ⟪U t p.1 - w p.1, U t p.2 - U t p.1⟫) (volume.prod volume) :=
        (Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd).comp_aestronglyMeasurable
          ((hUw_int.aestronglyMeasurable.comp_fst).prodMk
            ((hU_c1.continuous.comp continuous_snd).sub
              (hU_c1.continuous.comp continuous_fst)).aestronglyMeasurable)
      exact ((hm1.mul hm2).mul
        ((measurable_periodicFracKernel lam).comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable).indicator (hS_ms δ)
    have hF0_int : Integrable F0 (volume.prod volume) := by
      have hdom : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
          (Mr ^ 2 * (2 * MU) * C_k) * ‖U t p.1 - w p.1‖) (volume.prod volume) := by
        simpa [Function.comp_def] using
          ((hUw_int.norm).const_mul (Mr ^ 2 * (2 * MU) * C_k)).comp_fst
            (ν := (volume : Measure (PeriodicTorus d)))
      refine hdom.mono' hF0_meas (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ S δ
      · simp only [F0, indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
        have hk : |periodicFracKernel lam (p.1 - p.2)| ≤ C_k := by
          rw [abs_of_nonneg (periodicFracKernel_nonneg lam _)]; exact hC_k _ hp
        have hrr : |r t p.1| * |r t p.2| ≤ Mr ^ 2 := by
          nlinarith [hr_bd p.1, hr_bd p.2, abs_nonneg (r t p.1), abs_nonneg (r t p.2)]
        have hin : |⟪U t p.1 - w p.1, U t p.2 - U t p.1⟫| ≤ (2 * MU) * ‖U t p.1 - w p.1‖ :=
          (abs_real_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_left (hU_bd p.2 p.1) (norm_nonneg _)).trans_eq (by ring)
        exact (mul_le_mul (mul_le_mul hrr hin (abs_nonneg _) (sq_nonneg _)) hk
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [show F0 p = 0 from indicator_of_notMem hp _, norm_zero]; positivity
    have hiter : (∫ x : PeriodicTorus d,
        r t x * ⟪U t x - w x, alignmentForceTrunc lam δ (r t) (U t) x⟫) =
        ∫ p, F0 p ∂(volume.prod volume) := by
      rw [integral_prod F0 hF0_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hSy : MeasurableSet {y : PeriodicTorus d | δ ≤ ‖torusCenteredRep (x - y)‖} :=
        measurableSet_le measurable_const
          (measurable_torusCenteredRep.comp (measurable_const.sub measurable_id)).norm
      have hv_int : IntegrableOn (fun y : PeriodicTorus d ↦
          (periodicFracKernel lam (x - y) * r t y) • (U t y - U t x))
          {y | δ ≤ ‖torusCenteredRep (x - y)‖} volume := by
        rw [← integrable_indicator_iff hSy]
        refine (integrable_const (C_k * Mr * (2 * MU))).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
        · exact (((measurable_periodicFracKernel lam).comp
              (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            hr_c1.continuous.aestronglyMeasurable |>.smul
            (hU_c1.continuous.sub continuous_const).aestronglyMeasurable).indicator hSy
        · by_cases hy : δ ≤ ‖torusCenteredRep (x - y)‖
          · simp only [mem_ofPred_eq, hy, indicator_of_mem, norm_smul,
              Real.norm_eq_abs, abs_mul, abs_of_nonneg (periodicFracKernel_nonneg lam _)]
            exact mul_le_mul (mul_le_mul (hC_k _ hy) (hr_bd y) (abs_nonneg _) hC_k0)
              (hU_bd y x) (norm_nonneg _) (mul_nonneg hC_k0 hMr0)
          · rw [indicator_of_notMem (by simpa using hy), norm_zero]; positivity
      rw [alignmentForceTrunc_def]
      change r t x * innerSL ℝ (U t x - w x) _ = _
      rw [← (innerSL ℝ (U t x - w x)).integral_comp_comm hv_int, ← integral_const_mul,
        ← integral_indicator hSy]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : δ ≤ ‖torusCenteredRep (x - y)‖
      · simp only [F0, S, mem_ofPred_eq, hy, indicator_of_mem, innerSL_apply_apply,
          real_inner_smul_right]
        ring
      · simp [F0, S, hy]
    have hF0_swap_int : Integrable (F0 ∘ Prod.swap) (volume.prod volume) :=
      (Measure.measurePreserving_swap (μ := (volume : Measure (PeriodicTorus d)))
        (ν := volume)).integrable_comp_of_integrable hF0_int
    have hswap_eq : ∫ p, (F0 ∘ Prod.swap) p ∂(volume.prod volume) =
        ∫ p, F0 p ∂(volume.prod volume) := by
      rw [integral_prod (F0 ∘ Prod.swap) hF0_swap_int, integral_prod_symm F0 hF0_int]
      rfl
    have hhalf : ∫ p, F0 p ∂(volume.prod volume) =
        (1 / 2 : ℝ) * ∫ p, (F0 p + (F0 ∘ Prod.swap) p) ∂(volume.prod volume) := by
      rw [integral_add hF0_int hF0_swap_int, hswap_eq]; ring
    rw [hiter, hhalf, Measure.volume_eq_prod]
    congr 1
    have hfstV : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂(volume.prod volume),
        Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) (ν (t, p.1)) :=
      Measure.quasiMeasurePreserving_fst.ae htV_z
    have hsndV : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂(volume.prod volume),
        Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) (ν (t, p.2)) :=
      Measure.quasiMeasurePreserving_snd.ae htV_z
    refine integral_congr_ae (hfstV.mp (hsndV.mono fun p hp2 hp1 ↦ ?_))
    dsimp only [Function.comp_apply]
    have hswap_mem : Prod.swap p ∈ S δ ↔ p ∈ S δ := by
      simp only [S, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
      rw [show p.2 - p.1 = -(p.1 - p.2) by abel, norm_torusCenteredRep_neg]
    by_cases hp : p ∈ S δ
    · have hp' : Prod.swap p ∈ S δ := hswap_mem.mpr hp
      simp only [F0, G, hp, hp', indicator_of_mem, Prod.fst_swap, Prod.snd_swap]
      rw [show periodicFracKernel lam (p.2 - p.1) = periodicFracKernel lam (p.1 - p.2) by
        rw [show p.2 - p.1 = -(p.1 - p.2) by abel, periodicFracKernel_neg]]
      have := hν.isProbabilityMeasure (t, p.1)
      have := hν.isProbabilityMeasure (t, p.2)
      obtain ⟨hv1, _⟩ := integrable_stateVel_of_sq hp1
      obtain ⟨hv2, _⟩ := integrable_stateVel_of_sq hp2
      set ΔU := U t p.1 - U t p.2
      have hi1 : Integrable (fun q : StateSpace d × StateSpace d ↦ ⟪ΔU, stateVel q.1⟫)
          (binaryTensorYoungMeasure ν (t, p)) := by
        rw [binaryTensorYoungMeasure_apply]
        exact (((innerSL ℝ ΔU).integrable_comp hv1).congr (Eventually.of_forall fun _ ↦ rfl)
          ).comp_fst (ν := ν (t, p.2))
      have hi2 : Integrable (fun q : StateSpace d × StateSpace d ↦ ⟪ΔU, stateVel q.2⟫)
          (binaryTensorYoungMeasure ν (t, p)) := by
        rw [binaryTensorYoungMeasure_apply]
        exact (((innerSL ℝ ΔU).integrable_comp hv2).congr (Eventually.of_forall fun _ ↦ rfl)
          ).comp_snd (μ := ν (t, p.1))
      have hpair : youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun q ↦
          r t p.1 * r t p.2 * ⟪ΔU, (stateVel q.1 - stateVel q.2) - ΔU⟫) =
          r t p.1 * r t p.2 * ⟪ΔU, (w p.1 - w p.2) - ΔU⟫ := by
        have hlin : (fun q : StateSpace d × StateSpace d ↦
            r t p.1 * r t p.2 * ⟪ΔU, (stateVel q.1 - stateVel q.2) - ΔU⟫) =
            fun q ↦ (r t p.1 * r t p.2) *
              ((⟪ΔU, stateVel q.1⟫ - ⟪ΔU, stateVel q.2⟫) - ⟪ΔU, ΔU⟫) := by
          ext q; simp [inner_sub_right]
        have : IsProbabilityMeasure (binaryTensorYoungMeasure ν (t, p)) := by
          rw [binaryTensorYoungMeasure_def]
          exact (hν.fiberBinaryTensorMeasure).isProbabilityMeasure (t, p)
        have hi12 : Integrable
            (fun q : StateSpace d × StateSpace d ↦ ⟪ΔU, stateVel q.1⟫ - ⟪ΔU, stateVel q.2⟫)
            (binaryTensorYoungMeasure ν (t, p)) := hi1.sub hi2
        rw [hlin, youngPairing_const_mul, youngPairing_sub hi12 (integrable_const _),
          youngPairing_sub hi1 hi2, youngPairing_const, binaryTensorYoungMeasure_def,
          youngPairing_fiberBinaryTensorMeasure_fst hν t p.1 p.2 (fun z ↦ ⟪ΔU, stateVel z⟫),
          youngPairing_fiberBinaryTensorMeasure_snd hν t p.1 p.2 (fun z ↦ ⟪ΔU, stateVel z⟫)]
        have hw1 : youngPairing (ν (t, p.1)) (fun z ↦ ⟪ΔU, stateVel z⟫) = ⟪ΔU, w p.1⟫ := by
          simpa [w, youngMeanVel_def, real_inner_comm] using (inner_youngVecPairing hv1 ΔU).symm
        have hw2 : youngPairing (ν (t, p.2)) (fun z ↦ ⟪ΔU, stateVel z⟫) = ⟪ΔU, w p.2⟫ := by
          simpa [w, youngMeanVel_def, real_inner_comm] using (inner_youngVecPairing hv2 ΔU).symm
        rw [hw1, hw2]; simp [inner_sub_right]
      rw [hpair]
      have hU21 : U t p.2 - U t p.1 = -ΔU := by simp [ΔU]
      have hvec : -(U t p.1 - w p.1) + (U t p.2 - w p.2) = (w p.1 - w p.2) - ΔU := by
        simp [ΔU]; abel
      have hinner_alg : ⟪U t p.1 - w p.1, U t p.2 - U t p.1⟫ +
          ⟪U t p.2 - w p.2, U t p.1 - U t p.2⟫ = ⟪ΔU, (w p.1 - w p.2) - ΔU⟫ := by
        have hU12 : U t p.1 - U t p.2 = ΔU := rfl
        rw [hU21, hU12, inner_neg_right, real_inner_comm ΔU (U t p.1 - w p.1),
          real_inner_comm ΔU (U t p.2 - w p.2), ← inner_neg_right, ← inner_add_right, hvec]
      calc r t p.1 * r t p.2 * ⟪U t p.1 - w p.1, U t p.2 - U t p.1⟫ *
            periodicFracKernel lam (p.1 - p.2) +
          r t p.2 * r t p.1 * ⟪U t p.2 - w p.2, U t p.1 - U t p.2⟫ *
            periodicFracKernel lam (p.1 - p.2)
          = r t p.1 * r t p.2 * (⟪U t p.1 - w p.1, U t p.2 - U t p.1⟫ +
              ⟪U t p.2 - w p.2, U t p.1 - U t p.2⟫) *
              periodicFracKernel lam (p.1 - p.2) := by ring
        _ = _ := by rw [hinner_alg]
    · have hp' : Prod.swap p ∉ S δ := mt hswap_mem.mp hp
      simp [F0, hp, hp']
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' htrunc_eq.symm)

end Papers.arxiv_2412_09590
