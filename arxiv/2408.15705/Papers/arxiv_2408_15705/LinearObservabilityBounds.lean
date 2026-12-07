module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.LinearEstimates

import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Symmetric Morawetz, Time-Weighted Spatial Energy, and Delay Transport Estimates

This module establishes the observability estimates for the linearized delayed Hirota–Satsuma
system (`arXiv:2408.15705v2`, Section 3.2, `\eqref{eq:trace1}`, `\eqref{eq:Kato.time}`,
`\eqref{eq:Kato.delay}`, and `\eqref{eq:Obs.2}`):

1. **Symmetric Morawetz identity and `\eqref{eq:trace1}`**: proves
   `symmetric_morawetz_identity_of_mem_domain` with multipliers $x u$ and $(L - x) v$ and
   deduces `norm_sq_linearTraceVx0_le_symmetric`.
2. **Time-weighted spatial energy identity (`\eqref{eq:Kato.time}`)**: proves
   `time_weighted_spatial_energy_identity` for all initial states $U_0 \in H$ by differentiating
   $(T - t)(\|u(t)\|_{L^2}^2 + \|v(t)\|_{L^2}^2)$ on $D(A)$ and extending by continuity.
3. **Delay transport identity (`\eqref{eq:Kato.delay}`) and $T > h$ delay capture**: proves
   `transport_energy_identity` and `norm_z_sq_le_of_delay` for all $T > 0$, together with
   `norm_z_end_sq_le_of_lt` and `norm_z_sq_le_traces_of_lt` for $T > h$ via a $C^1$ shifted
   characteristic cutoff $\varphi(t - h\rho)$.

## Main declarations

* `Papers.«arxiv-2408.15705».symmetric_morawetz_identity_of_mem_domain`,
  `Papers.«arxiv-2408.15705».norm_sq_linearTraceVx0_le_symmetric`: symmetric Morawetz identity and
  left-endpoint trace estimate `\eqref{eq:trace1}`.
* `Papers.«arxiv-2408.15705».time_weighted_spatial_energy_identity`: time-weighted spatial energy
  identity `\eqref{eq:Kato.time}` on $H$.
* `Papers.«arxiv-2408.15705».transport_energy_identity`,
  `Papers.«arxiv-2408.15705».norm_z_sq_le_of_delay`,
  `Papers.«arxiv-2408.15705».norm_z_end_sq_le_of_lt`,
  `Papers.«arxiv-2408.15705».norm_z_sq_le_traces_of_lt`: transport energy conservation, delay
  estimate `\eqref{eq:Kato.delay}`, and $T > h$ delay capture estimates.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v2`):
  * Section 3.2 (`\label{eq:trace1}`): `symmetric_morawetz_identity_of_mem_domain` and
    `norm_sq_linearTraceVx0_le_symmetric`.
  * Section 3.2 (`\label{eq:Kato.time}`): `time_weighted_spatial_energy_identity`.
  * Section 3.2 (`\label{eq:Kato.delay}` and proof of `\label{eq:Obs.1}`):
    `transport_energy_identity`, `norm_z_sq_le_of_delay`, `norm_z_end_sq_le_of_lt`, and
    `norm_z_sq_le_traces_of_lt`.

## Source notes

* In `arXiv:2408.15705v2` (`main.tex:707`), the transport identity writes `u_x^2(t, 0)` on the
  left-hand side; since `z(t, 0) = u_x(t, L)`, the exact boundary term is `z(t, 0)^2 = u_x(t, L)^2`,
  as formalized in `transport_energy_identity`.
* In `arXiv:2408.15705v2` (`main.tex:686`), the symmetric Morawetz trace constant uses the
  unweighted constant from `\eqref{eq:Katotr0}`; here `norm_sq_linearTraceVx0_le_symmetric` uses
  the exact `katoSmoothingConst L α β`.
-/

public section

noncomputable section

open Filter IntervalSobolev MeasureTheory Set TauCeti TauCeti.Semigroups TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2408_15705

private lemma integrableOn_Ioo_of_continuous {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioo a b) volume :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma norm_sq_toLp_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    ‖hf.toLp f‖ ^ 2 = ∫ t in Ioo a b, (f t) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht, Real.norm_eq_abs, sq_abs]

private lemma hasDerivAt_realOperator_mem_domain
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
        (U₀ : HirotaSatsumaState L β h))
      (hsGenerator L α β h
        ⟨(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
          (U₀ : HirotaSatsumaState L β h),
          hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t⟩) t := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  let U₀' : S.domain := ⟨(U₀ : HirotaSatsumaState L β h),
    (hsSemigroup_domain L α β h hcond).symm ▸ U₀.2⟩
  have horbit := (S.realOperator_hasDerivWithinAt_Ici U₀' ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hgen_eq : S.generator ⟨S.realOperator t (U₀' : HirotaSatsumaState L β h),
      by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property⟩ =
      hsGenerator L α β h ⟨S.realOperator t (U₀ : HirotaSatsumaState L β h), hUt⟩ :=
    LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
      (by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property) hUt
  rwa [hgen_eq] at horbit

private lemma hasDerivAt_realOperator_z
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
        (U₀ : HirotaSatsumaState L β h)).z)
      (-(1 / h) • W1p.gradient
        (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))) t := by
  simpa only [Function.comp_def, HirotaSatsumaState.zCLM_apply, hsGenerator_z] using
    HirotaSatsumaState.zCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_realOperator_mem_domain hcond U₀ ht)

private lemma continuous_orbit_u
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (W : HirotaSatsumaState L β h) :
    Continuous fun t : ℝ ↦
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W).u := by
  simpa only [Function.comp_def, HirotaSatsumaState.uCLM_apply] using
    HirotaSatsumaState.uCLM.continuous.comp
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.continuous_realOperator_apply W)

private lemma continuous_orbit_v
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (W : HirotaSatsumaState L β h) :
    Continuous fun t : ℝ ↦
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W).v := by
  simpa only [Function.comp_def, HirotaSatsumaState.vCLM_apply] using
    HirotaSatsumaState.vCLM.continuous.comp
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.continuous_realOperator_apply W)

private lemma continuous_orbit_z
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (W : HirotaSatsumaState L β h) :
    Continuous fun t : ℝ ↦
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W).z := by
  simpa only [Function.comp_def, HirotaSatsumaState.zCLM_apply] using
    HirotaSatsumaState.zCLM.continuous.comp
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.continuous_realOperator_apply W)

/-! ### Symmetric Morawetz Identity and Left Boundary Trace Estimate `\eqref{eq:trace1}` -/

section SymmetricMorawetz

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

/-- **Symmetric Morawetz multiplier identity on `hsGeneratorDomain L α β h` (`main.tex:677–680`)**:
pairing $u_t - \frac{1}{2} u_{xxx} = 0$ with $x u$ and $v_t + v_{xxx} = 0$ with $(L - x) v$ on
$(0, T) \times (0, L)$ isolates the positive boundary trace integrals
$\frac{L}{4} \int_0^T u_x(t, L)^2\,dt + \frac{L}{2} \int_0^T v_x(t, 0)^2\,dt$. -/
theorem symmetric_morawetz_identity_of_mem_domain
    (U₀ : hsGeneratorDomain L α β h) {T : ℝ} (hT : 0 ≤ T) :
    let hL : 0 < L := Fact.out
    let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
    let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
    (0 : ℝ) =
      ((1 / 2 : ℝ) * ∫ x in Ioo 0 L,
        (x * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2 -
            ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
          (L - x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2 -
            ((U₀ : HirotaSatsumaState L β h).v x) ^ 2))) -
        ((3 / 4 : ℝ) * ∫ t in Ioo 0 T,
          ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU (hUt t)))‖ ^ 2) -
        ((3 / 2 : ℝ) * ∫ t in Ioo 0 T,
          ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2) +
        ((L / 4 : ℝ) * ∫ t in Ioo 0 T,
          (derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2) +
        (L / 2 : ℝ) * ∫ t in Ioo 0 T,
          (derivRepH3L hL (hsLiftV (hUt t)) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2 := by
  have hcombo := morawetz_affine_combo_identity hcond U₀ 0 1 L (-1) hT
  dsimp only
  have hsp_eq : (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
      (x * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U₀ : HirotaSatsumaState L β h)).u x ^ 2 - ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
        (L - x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U₀ : HirotaSatsumaState L β h)).v x ^ 2 - ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) =
      (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
        ((0 + 1 * x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U₀ : HirotaSatsumaState L β h)).u x ^ 2 - ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
        (L + -1 * x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U₀ : HirotaSatsumaState L β h)).v x ^ 2 -
            ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) := by
    congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [← sub_eq_zero, hsp_eq, hcombo]; ring

/-- **Left boundary trace estimate `\eqref{eq:trace1}` (`main.tex:660`, `684–688`)**:
derived from `symmetric_morawetz_identity_of_mem_domain` and `morawetz_identity_of_mem_domain`
and extended continuously to all initial states $U_0 \in H$. -/
theorem norm_sq_linearTraceVx0_le_symmetric (T : ℝ) [Fact (0 < T)]
    (U₀ : HirotaSatsumaState L β h) :
    ‖linearTraceVx0RCLM L α β h hcond T U₀‖ ^ 2 ≤
      (2 / L) * ((3 / 4) * katoSmoothingConst L α β + L / 2) * ‖U₀‖ ^ 2 := by
  let hL : 0 < L := Fact.out; let hT : 0 < T := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀ ?_ fun U ↦ ?_
  · refine isClosed_le ?_ (continuous_const.mul (continuous_norm.pow 2))
    exact (linearTraceVx0RCLM L α β h hcond T).continuous.norm.pow 2
  · rw [linearTraceVx0RCLM_apply_coe, norm_sq_toLp_Ioo]
    let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U.2 t
    have hsym := symmetric_morawetz_identity_of_mem_domain L α β h hcond U hT.le
    dsimp only at hsym
    have hgrad := weighted_morawetz_grad_sum_le_of_mem_domain L α β h hcond U hT.le
    have hsp_le := weighted_spatial_diff_le_half_L
      (fun x : ℝ ↦ x) (fun x ↦ L - x) (by fun_prop) (by fun_prop)
      (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) (fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (U : HirotaSatsumaState L β h) (S.realOperator T (U : HirotaSatsumaState L β h))
    have htrU_nn : 0 ≤ (L / 4 : ℝ) * ∫ t in Ioo 0 T,
        (derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
    have hL2_le : (L / 2 : ℝ) * ∫ t in Ioo 0 T,
        (derivRepH3L hL (hsLiftV (hUt t)) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2 ≤
        ((3 / 4 : ℝ) * katoSmoothingConst L α β + L / 2) *
          ‖(U : HirotaSatsumaState L β h)‖ ^ 2 := by
      calc (L / 2 : ℝ) * ∫ t in Ioo 0 T,
            (derivRepH3L hL (hsLiftV (hUt t)) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2
          ≤ ((L / 2 : ℝ) * ∫ t in Ioo 0 T,
              (derivRepH3L hL (hsLiftV (hUt t)) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2) +
            ((L / 4 : ℝ) * ∫ t in Ioo 0 T,
              (derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2) :=
            le_add_of_nonneg_right htrU_nn
        _ = (-(1 / 2 : ℝ) * ∫ x in Ioo 0 L,
              (x * (((S.realOperator T (U : HirotaSatsumaState L β h)).u x) ^ 2 -
                  ((U : HirotaSatsumaState L β h).u x) ^ 2) +
                (L - x) * (((S.realOperator T (U : HirotaSatsumaState L β h)).v x) ^ 2 -
                  ((U : HirotaSatsumaState L β h).v x) ^ 2))) +
            (((3 / 4 : ℝ) * ∫ t in Ioo 0 T,
              ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU (hUt t)))‖ ^ 2) +
            ((3 / 2 : ℝ) * ∫ t in Ioo 0 T,
              ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2)) := by
            linarith [hsym]
        _ ≤ (L / 2 : ℝ) * ‖(U : HirotaSatsumaState L β h)‖ ^ 2 +
            (3 / 4 : ℝ) * katoSmoothingConst L α β * ‖(U : HirotaSatsumaState L β h)‖ ^ 2 :=
            add_le_add hsp_le hgrad
        _ = ((3 / 4 : ℝ) * katoSmoothingConst L α β + L / 2) *
            ‖(U : HirotaSatsumaState L β h)‖ ^ 2 := by ring
    calc ∫ t in Ioo 0 T, (derivRepH3L hL (hsLiftV (hUt t)) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2
        = (2 / L) * ((L / 2 : ℝ) * ∫ t in Ioo 0 T,
            (derivRepH3L hL (hsLiftV (hUt t)) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2) := by
          field_simp [hL.ne']
      _ ≤ (2 / L) * (((3 / 4 : ℝ) * katoSmoothingConst L α β + L / 2) *
            ‖(U : HirotaSatsumaState L β h)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hL2_le (by positivity)
      _ = (2 / L) * ((3 / 4) * katoSmoothingConst L α β + L / 2) *
            ‖(U : HirotaSatsumaState L β h)‖ ^ 2 := by ring

end SymmetricMorawetz

/-! ### Time-Weighted Spatial Energy Identity `\eqref{eq:Kato.time}` -/

section TimeWeightedEnergy

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β) (T : ℝ) [Fact (0 < T)]

private def timeWeightBilinear :
    Lp ℝ 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) →L[ℝ] ℝ :=
  weightedL2Bilinear (fun t ↦ T - t) T (Fact.out : 0 < T).le (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      rw [Real.norm_of_nonneg (by linarith [ht.2])]; linarith [ht.1])

private lemma timeWeightBilinear_apply (f g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    timeWeightBilinear T f g = ∫ t in Ioo 0 T, (T - t) * f t * g t :=
  weightedL2Bilinear_apply (fun t ↦ T - t) T _ _ _ f g

private lemma isClosed_time_weighted_energy :
    IsClosed {W : HirotaSatsumaState L β h |
      T * (‖W.u‖ ^ 2 + ‖W.v‖ ^ 2) =
        ‖contToLpSpatialPairCLM L T (linearKatoCLM L α β h hcond T W).traj‖ ^ 2 +
          (1 / 2 : ℝ) * timeWeightBilinear T
            (linearTraceUxRCLM L α β h hcond T W) (linearTraceUxRCLM L α β h hcond T W) -
          timeWeightBilinear T
            ((α • linearTraceUxRCLM L α β h hcond T +
              β • linearTraceZ1RCLM L α β h hcond T) W)
            ((α • linearTraceUxRCLM L α β h hcond T +
              β • linearTraceZ1RCLM L α β h hcond T) W) +
          timeWeightBilinear T
            (linearTraceVx0RCLM L α β h hcond T W) (linearTraceVx0RCLM L α β h hcond T W)} := by
  refine isClosed_eq ?_ ?_
  · have hcu : Continuous fun W : HirotaSatsumaState L β h ↦
        ‖(HirotaSatsumaState.uCLM (L := L) (β := β) (h := h)) W‖ ^ 2 :=
      (HirotaSatsumaState.uCLM (L := L) (β := β) (h := h)).continuous.norm.pow 2
    have hcv : Continuous fun W : HirotaSatsumaState L β h ↦
        ‖(HirotaSatsumaState.vCLM (L := L) (β := β) (h := h)) W‖ ^ 2 :=
      (HirotaSatsumaState.vCLM (L := L) (β := β) (h := h)).continuous.norm.pow 2
    have hu : Continuous fun W : HirotaSatsumaState L β h ↦ ‖W.u‖ ^ 2 := by
      simpa only [HirotaSatsumaState.uCLM_apply] using hcu
    have hv : Continuous fun W : HirotaSatsumaState L β h ↦ ‖W.v‖ ^ 2 := by
      simpa only [HirotaSatsumaState.vCLM_apply] using hcv
    exact continuous_const.mul (hu.add hv)
  · have hct : Continuous fun W : HirotaSatsumaState L β h ↦
        ‖(contToLpSpatialPairCLM L T)
          ((KatoSpace.trajCLM (L := L) (T := T)) ((linearKatoCLM L α β h hcond T) W))‖ ^ 2 :=
      ((contToLpSpatialPairCLM L T).continuous.comp
        ((KatoSpace.trajCLM (L := L) (T := T)).continuous.comp
          (linearKatoCLM L α β h hcond T).continuous)).norm.pow 2
    have htraj : Continuous fun W : HirotaSatsumaState L β h ↦
        ‖contToLpSpatialPairCLM L T (linearKatoCLM L α β h hcond T W).traj‖ ^ 2 := by
      simpa only [KatoSpace.trajCLM_apply] using hct
    have h1 : Continuous fun W : HirotaSatsumaState L β h ↦
        (1 / 2 : ℝ) * timeWeightBilinear T
          (linearTraceUxRCLM L α β h hcond T W) (linearTraceUxRCLM L α β h hcond T W) :=
      continuous_const.mul ((timeWeightBilinear T).isBoundedBilinearMap.continuous.comp
        ((linearTraceUxRCLM L α β h hcond T).continuous.prodMk
          (linearTraceUxRCLM L α β h hcond T).continuous))
    let trComb := α • linearTraceUxRCLM L α β h hcond T + β • linearTraceZ1RCLM L α β h hcond T
    have h2 : Continuous fun W : HirotaSatsumaState L β h ↦
        timeWeightBilinear T (trComb W) (trComb W) :=
      (timeWeightBilinear T).isBoundedBilinearMap.continuous.comp
        (trComb.continuous.prodMk trComb.continuous)
    have h3 : Continuous fun W : HirotaSatsumaState L β h ↦
        timeWeightBilinear T
          (linearTraceVx0RCLM L α β h hcond T W) (linearTraceVx0RCLM L α β h hcond T W) :=
      (timeWeightBilinear T).isBoundedBilinearMap.continuous.comp
        ((linearTraceVx0RCLM L α β h hcond T).continuous.prodMk
          (linearTraceVx0RCLM L α β h hcond T).continuous)
    exact ((htraj.add h1).sub h2).add h3

private lemma hasDerivAt_half_spatial_norm_sq (U₀ : hsGeneratorDomain L α β h)
    {t : ℝ} (ht : 0 < t) :
    let hL : 0 < L := Fact.out
    let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
    let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) *
        (‖(S.realOperator s (U₀ : HirotaSatsumaState L β h)).u‖ ^ 2 +
          ‖(S.realOperator s (U₀ : HirotaSatsumaState L β h)).v‖ ^ 2))
      (-(1 / 4 : ℝ) * (derivRepH3L hL (hsLiftU hUt) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 +
        (1 / 2 : ℝ) * (α * derivRepH3L hL (hsLiftU hUt) ⟨L, right_mem_Icc.2 hL.le⟩ +
          β * W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hUt)
            ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 -
        (1 / 2 : ℝ) * (derivRepH3L hL (hsLiftV hUt) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2) t := by
  let hL : 0 < L := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  have hu := hasDerivAt_half_affine_u hcond U₀ 1 0 ht
  have hv := hasDerivAt_half_affine_v hcond U₀ 1 0 ht
  have hsum := hu.add hv
  have hfn : ((fun s : ℝ ↦
      (1 / 2 : ℝ) * affineWeightBilinear L 1 0
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
          (U₀ : HirotaSatsumaState L β h)).u
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
          (U₀ : HirotaSatsumaState L β h)).u) +
      fun s : ℝ ↦
      (1 / 2 : ℝ) * affineWeightBilinear L 1 0
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
          (U₀ : HirotaSatsumaState L β h)).v
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
          (U₀ : HirotaSatsumaState L β h)).v) =
      fun s ↦ (1 / 2 : ℝ) *
        (‖(S.realOperator s (U₀ : HirotaSatsumaState L β h)).u‖ ^ 2 +
          ‖(S.realOperator s (U₀ : HirotaSatsumaState L β h)).v‖ ^ 2) := by
    ext s; simp only [Pi.add_apply, affineWeightBilinear_apply, zero_mul, add_zero, one_mul, ← sq,
      setIntegral_sq_eq_norm_sq]; ring
  rw [hfn] at hsum
  convert hsum using 1
  rw [derivRep_hsLiftV_right hUt]; ring

/-- **Time-weighted spatial energy identity (`\eqref{eq:Kato.time}`, `main.tex:666`)**: for
every $U_0 \in H$ and $T > 0$,
`T * (‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2) = ∫₀ᵀ (‖u(t)‖² + ‖v(t)‖²) dt + (1/2) ∫₀ᵀ (T - t) u_x(t, L)² dt`
`- ∫₀ᵀ (T - t) (α u_x(t, L) + β z(t, 1))² dt + ∫₀ᵀ (T - t) v_x(t, 0)² dt`. -/
theorem time_weighted_spatial_energy_identity (U₀ : HirotaSatsumaState L β h) :
    let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
    T * (‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2) =
      (∫ t in Ioo 0 T, (‖(S.realOperator t U₀).u‖ ^ 2 + ‖(S.realOperator t U₀).v‖ ^ 2)) +
        ((1 / 2 : ℝ) * ∫ t in Ioo 0 T, (T - t) * (linearTraceUxRCLM L α β h hcond T U₀ t) ^ 2) -
        (∫ t in Ioo 0 T,
          (T - t) * (α * linearTraceUxRCLM L α β h hcond T U₀ t +
            β * linearTraceZ1RCLM L α β h hcond T U₀ t) ^ 2) +
        ∫ t in Ioo 0 T, (T - t) * (linearTraceVx0RCLM L α β h hcond T U₀ t) ^ 2 := by
  let hL : 0 < L := Fact.out; let hT : 0 < T := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let BT := timeWeightBilinear T
  let trUx := linearTraceUxRCLM L α β h hcond T
  let trZ1 := linearTraceZ1RCLM L α β h hcond T
  let trVx := linearTraceVx0RCLM L α β h hcond T
  let trComb := α • trUx + β • trZ1
  have htr_eq : ∀ W : HirotaSatsumaState L β h,
      (∫ t in Ioo 0 T, (T - t) * (trUx W t) ^ 2 = BT (trUx W) (trUx W)) ∧
      (∫ t in Ioo 0 T, (T - t) * (trComb W t) ^ 2 = BT (trComb W) (trComb W)) ∧
      (∫ t in Ioo 0 T, (T - t) * (trVx W t) ^ 2 = BT (trVx W) (trVx W)) := fun W ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [timeWeightBilinear_apply]; exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
  have hcomb_ae : ∀ W : HirotaSatsumaState L β h,
      (fun t ↦ (T - t) * (α * trUx W t + β * trZ1 W t) ^ 2) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ (T - t) * (trComb W t) ^ 2 := fun W ↦ by
    filter_upwards [Lp.coeFn_add (α • trUx W) (β • trZ1 W),
      Lp.coeFn_smul α (trUx W), Lp.coeFn_smul β (trZ1 W)] with t hadd h1 h2
    have hc : trComb W t = α * trUx W t + β * trZ1 W t := by
      change (α • trUx W + β • trZ1 W) t = _
      rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hc]
  have hboch_eq : ∀ W : HirotaSatsumaState L β h,
      (∫ t in Ioo 0 T, (‖(S.realOperator t W).u‖ ^ 2 + ‖(S.realOperator t W).v‖ ^ 2)) =
        ‖contToLpSpatialPairCLM L T (linearKatoCLM L α β h hcond T W).traj‖ ^ 2 := fun W ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [contToLpSpatialPairCLM_apply_ae L T (linearKatoCLM L α β h hcond T W).traj,
      ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht, Set.projIcc_of_mem hT.le (Ioo_subset_Icc_self htIoo), linearKatoCLM_traj_apply,
      HirotaSatsumaState.spatialPairCLM_apply, SpatialPairL2.norm_sq_mkPair]
  have hrew : ∀ W : HirotaSatsumaState L β h,
      (∫ t in Ioo 0 T, (‖(S.realOperator t W).u‖ ^ 2 + ‖(S.realOperator t W).v‖ ^ 2)) +
        ((1 / 2 : ℝ) * ∫ t in Ioo 0 T, (T - t) * (trUx W t) ^ 2) -
        (∫ t in Ioo 0 T, (T - t) * (α * trUx W t + β * trZ1 W t) ^ 2) +
        ∫ t in Ioo 0 T, (T - t) * (trVx W t) ^ 2 =
      ‖contToLpSpatialPairCLM L T (linearKatoCLM L α β h hcond T W).traj‖ ^ 2 +
        (1 / 2 : ℝ) * BT (trUx W) (trUx W) - BT (trComb W) (trComb W) +
        BT (trVx W) (trVx W) := fun W ↦ by
    have h1 := (htr_eq W).1
    have h4 : (∫ t in Ioo 0 T, (T - t) * (α * trUx W t + β * trZ1 W t) ^ 2) =
        BT (trComb W) (trComb W) :=
      (integral_congr_ae (hcomb_ae W)).trans (htr_eq W).2.1
    have h3 := (htr_eq W).2.2
    have h5 := hboch_eq W
    linarith [h1, h4, h3, h5]
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀ ?_ fun U ↦ ?_
  · have hset : {W : HirotaSatsumaState L β h | T * (‖W.u‖ ^ 2 + ‖W.v‖ ^ 2) =
        (∫ t in Ioo 0 T, (‖(S.realOperator t W).u‖ ^ 2 + ‖(S.realOperator t W).v‖ ^ 2)) +
          ((1 / 2 : ℝ) * ∫ t in Ioo 0 T, (T - t) * (trUx W t) ^ 2) -
          (∫ t in Ioo 0 T, (T - t) * (α * trUx W t + β * trZ1 W t) ^ 2) +
          ∫ t in Ioo 0 T, (T - t) * (trVx W t) ^ 2} =
      {W : HirotaSatsumaState L β h | T * (‖W.u‖ ^ 2 + ‖W.v‖ ^ 2) =
        ‖contToLpSpatialPairCLM L T (linearKatoCLM L α β h hcond T W).traj‖ ^ 2 +
          (1 / 2 : ℝ) * BT (trUx W) (trUx W) - BT (trComb W) (trComb W) +
          BT (trVx W) (trVx W)} := by
      ext W
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun hW ↦ hW.trans (hrew W), fun hW ↦ hW.trans (hrew W).symm⟩
    rw [hset]
    exact isClosed_time_weighted_energy L α β h hcond T
  · suffices hU_goal : T * (‖(U : HirotaSatsumaState L β h).u‖ ^ 2 +
          ‖(U : HirotaSatsumaState L β h).v‖ ^ 2) =
        (∫ t in Ioo 0 T,
          (‖(S.realOperator t (U : HirotaSatsumaState L β h)).u‖ ^ 2 +
            ‖(S.realOperator t (U : HirotaSatsumaState L β h)).v‖ ^ 2)) +
          ((1 / 2 : ℝ) * ∫ t in Ioo 0 T, (T - t) * (trUx (U : HirotaSatsumaState L β h) t) ^ 2) -
          (∫ t in Ioo 0 T, (T - t) *
            (α * trUx (U : HirotaSatsumaState L β h) t +
              β * trZ1 (U : HirotaSatsumaState L β h) t) ^ 2) +
          ∫ t in Ioo 0 T, (T - t) * (trVx (U : HirotaSatsumaState L β h) t) ^ 2 by
      have hrewU := hrew (U : HirotaSatsumaState L β h)
      dsimp only [S] at hU_goal hrewU
      linarith [hU_goal, hrewU]
    let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U.2 t
    let Euv : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) *
      (‖(S.realOperator t (U : HirotaSatsumaState L β h)).u‖ ^ 2 +
        ‖(S.realOperator t (U : HirotaSatsumaState L β h)).v‖ ^ 2)
    let uxL : ℝ → ℝ := fun t ↦
      derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩
    let z1 : ℝ → ℝ := fun t ↦
      W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t)) ⟨1, right_mem_Icc.2 zero_le_one⟩
    let vx0 : ℝ → ℝ := fun t ↦
      derivRepH3L hL (hsLiftV (hUt t)) ⟨0, left_mem_Icc.2 hL.le⟩
    let F : ℝ → ℝ := fun t ↦ (T - t) * Euv t
    let F' : ℝ → ℝ := fun t ↦ -Euv t + (T - t) * (-(1 / 4 : ℝ) * (uxL t) ^ 2 +
      (1 / 2 : ℝ) * (α * uxL t + β * z1 t) ^ 2 - (1 / 2 : ℝ) * (vx0 t) ^ 2)
    have hEuv_cont : Continuous Euv := by
      have hu := continuous_orbit_u hcond (U : HirotaSatsumaState L β h)
      have hv := continuous_orbit_v hcond (U : HirotaSatsumaState L β h)
      dsimp only [Euv, S]; fun_prop
    have := continuous_uxL_orbit hcond U; have := continuous_z1_orbit hcond U
    have := continuous_vx0_orbit hcond U
    have hF_cont : Continuous F := (continuous_const.sub continuous_id).mul hEuv_cont
    have hF'_cont : Continuous F' := by dsimp only [F']; fun_prop
    have hF_der : ∀ t ∈ Ioo 0 T, HasDerivAt F (F' t) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub T
      have hm := h1.mul (hasDerivAt_half_spatial_norm_sq L α β h hcond U ht.1)
      convert hm using 1; dsimp only [F', Euv, uxL, z1, vx0]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cont.continuousOn
      hF_der (hF'_cont.intervalIntegrable 0 T)
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hftc
    have hi0 : IntegrableOn (fun t ↦ -(1 / 2 : ℝ) *
        (‖(S.realOperator t (U : HirotaSatsumaState L β h)).u‖ ^ 2 +
          ‖(S.realOperator t (U : HirotaSatsumaState L β h)).v‖ ^ 2)) (Ioo 0 T) volume :=
      integrableOn_Ioo_of_continuous (by
        have hu := continuous_orbit_u hcond (U : HirotaSatsumaState L β h)
        have hv := continuous_orbit_v hcond (U : HirotaSatsumaState L β h)
        dsimp only [S]; fun_prop)
    have hi1 := (integrableOn_Ioo_of_continuous (a := 0) (b := T) (show Continuous fun t ↦
      (T - t) * (uxL t) ^ 2 by dsimp only [uxL]; fun_prop)).const_mul (1 / 4 : ℝ)
    have hi2 := (integrableOn_Ioo_of_continuous (a := 0) (b := T) (show Continuous fun t ↦
      (T - t) * (α * uxL t + β * z1 t) ^ 2 by dsimp only [uxL, z1]; fun_prop)).const_mul (1 / 2 : ℝ)
    have hi3 := (integrableOn_Ioo_of_continuous (a := 0) (b := T) (show Continuous fun t ↦
      (T - t) * (vx0 t) ^ 2 by dsimp only [vx0]; fun_prop)).const_mul (1 / 2 : ℝ)
    have hsplit : ∫ t in Ioo 0 T, F' t =
        -(1 / 2 : ℝ) * (∫ t in Ioo 0 T,
          (‖(S.realOperator t (U : HirotaSatsumaState L β h)).u‖ ^ 2 +
            ‖(S.realOperator t (U : HirotaSatsumaState L β h)).v‖ ^ 2)) -
        (1 / 4 : ℝ) * (∫ t in Ioo 0 T, (T - t) * (uxL t) ^ 2) +
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T, (T - t) * (α * uxL t + β * z1 t) ^ 2) -
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T, (T - t) * (vx0 t) ^ 2) := by
      have hF'_eq : F' = fun t ↦
          ((-(1 / 2 : ℝ) *
            (‖(S.realOperator t (U : HirotaSatsumaState L β h)).u‖ ^ 2 +
              ‖(S.realOperator t (U : HirotaSatsumaState L β h)).v‖ ^ 2)) -
            (1 / 4 : ℝ) * ((T - t) * (uxL t) ^ 2)) +
          (1 / 2 : ℝ) * ((T - t) * (α * uxL t + β * z1 t) ^ 2) -
          (1 / 2 : ℝ) * ((T - t) * (vx0 t) ^ 2) := by
        ext t; dsimp only [F', Euv]; ring
      have hs1 := integral_sub hi0 hi1
      have hs2 := integral_add (hi0.sub hi1) hi2
      have hs3 := integral_sub ((hi0.sub hi1).add hi2) hi3
      simp only [Pi.sub_apply, Pi.add_apply, MeasureTheory.integral_const_mul] at hs1 hs2 hs3
      rw [hF'_eq]
      dsimp only
      linarith
    have hF0 : F 0 = (1 / 2 : ℝ) * T *
        (‖(U : HirotaSatsumaState L β h).u‖ ^ 2 + ‖(U : HirotaSatsumaState L β h).v‖ ^ 2) := by
      dsimp only [F, Euv]; rw [S.realOperator_zero_apply]; ring
    have hFT : F T = 0 := by dsimp only [F]; ring
    have hux_ae : (linearTraceUxRCLM L α β h hcond T (U : HirotaSatsumaState L β h) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 T)] uxL := by
      rw [linearTraceUxRCLM_apply_coe]; exact MemLp.coeFn_toLp _
    have hvx_ae : (linearTraceVx0RCLM L α β h hcond T (U : HirotaSatsumaState L β h) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 T)] vx0 := by
      rw [linearTraceVx0RCLM_apply_coe]; exact MemLp.coeFn_toLp _
    have hz1_ae : (linearTraceZ1RCLM L α β h hcond T (U : HirotaSatsumaState L β h) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 T)] z1 := by
      rw [linearTraceZ1RCLM_apply_coe]; exact MemLp.coeFn_toLp _
    have hcongr_ux : ∫ t in Ioo 0 T, (T - t) * (trUx (U : HirotaSatsumaState L β h) t) ^ 2 =
        ∫ t in Ioo 0 T, (T - t) * (uxL t) ^ 2 := by
      dsimp only [trUx]
      refine integral_congr_ae ?_
      filter_upwards [hux_ae] with t ht
      rw [ht]
    have hcongr_vx : ∫ t in Ioo 0 T, (T - t) * (trVx (U : HirotaSatsumaState L β h) t) ^ 2 =
        ∫ t in Ioo 0 T, (T - t) * (vx0 t) ^ 2 := by
      dsimp only [trVx]
      refine integral_congr_ae ?_
      filter_upwards [hvx_ae] with t ht
      rw [ht]
    have hcongr_comb : ∫ t in Ioo 0 T,
        (T - t) * (α * trUx (U : HirotaSatsumaState L β h) t +
          β * trZ1 (U : HirotaSatsumaState L β h) t) ^ 2 =
        ∫ t in Ioo 0 T, (T - t) * (α * uxL t + β * z1 t) ^ 2 := by
      dsimp only [trUx, trZ1]
      refine integral_congr_ae ?_
      filter_upwards [hux_ae, hz1_ae] with t htx htz
      rw [htx, htz]
    rw [hF0, hFT, hsplit] at hftc
    rw [hcongr_ux, hcongr_vx, hcongr_comb]
    linarith [hftc]

end TimeWeightedEnergy

/-! ### Delay Transport Identities and $T > h$ Delay Capture (`\eqref{eq:Kato.delay}`) -/

section DelayTransport

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

private def smoothStep (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if 1 ≤ r then 1 else 3 * r ^ 2 - 2 * r ^ 3

private def smoothStepDeriv (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if 1 ≤ r then 0 else 6 * r - 6 * r ^ 2

private lemma smoothStep_nonneg (r : ℝ) : 0 ≤ smoothStep r := by
  dsimp only [smoothStep]
  split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · push Not at h0 h1; nlinarith [sq_nonneg r]

private lemma smoothStep_le_one (r : ℝ) : smoothStep r ≤ 1 := by
  dsimp only [smoothStep]
  split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · push Not at h0 h1; nlinarith [sq_nonneg (1 - r)]

private lemma smoothStep_of_nonpos {r : ℝ} (hr : r ≤ 0) : smoothStep r = 0 := by
  dsimp only [smoothStep]; split_ifs; rfl

private lemma smoothStep_of_one_le {r : ℝ} (hr : 1 ≤ r) : smoothStep r = 1 := by
  dsimp only [smoothStep]
  split_ifs with h0
  · linarith
  · rfl

private lemma continuous_smoothStepDeriv : Continuous smoothStepDeriv := by
  have h1 : ContinuousOn smoothStepDeriv (Iic 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
      simp only [smoothStepDeriv, show x ≤ 0 from hx, ↓reduceIte]
  have h2 : ContinuousOn smoothStepDeriv (Icc 0 1) := by
    refine (((continuous_const (y := (6 : ℝ))).mul continuous_id).sub
      ((continuous_const (y := (6 : ℝ))).mul (continuous_id.pow 2))).continuousOn.congr
      fun x hx ↦ ?_
    simp only [smoothStepDeriv, Pi.sub_apply, Pi.mul_apply, id_eq, Pi.pow_apply]
    split_ifs with h0 h1
    · have : x = 0 := le_antisymm h0 hx.1; subst this; norm_num
    · have : x = 1 := le_antisymm hx.2 h1; subst this; norm_num
    · rfl
  have h3 : ContinuousOn smoothStepDeriv (Ici 1) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    dsimp only [smoothStepDeriv]; split_ifs with h0 h1
    · linarith [hx.out]
    · rfl
    · exfalso; exact h1 hx.out
  have h12 : ContinuousOn smoothStepDeriv (Iic 1) := by
    rw [show (Iic (1 : ℝ)) = Iic 0 ∪ Icc 0 1 by ext x; simp]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 1 ∪ Ici 1 by ext x; simp]
  exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici

private lemma hasDerivAt_smoothStep (r : ℝ) : HasDerivAt smoothStep (smoothStepDeriv r) r := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * x - 6 * x ^ 2) x :=
    fun x ↦ by
      convert (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)) using 1
      push_cast; ring
  have hEqIcc : EqOn smoothStep (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (Icc 0 1) := fun x hx ↦ by
    dsimp only [smoothStep]; split_ifs with h0 h1
    · have : x = 0 := le_antisymm h0 hx.1; subst this; ring
    · have : x = 1 := le_antisymm hx.2 h1; subst this; ring
    · rfl
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · have hcongr : smoothStep =ᶠ[𝓝 r] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hr0) fun s hs ↦ smoothStep_of_nonpos (le_of_lt hs)
    have hd : smoothStepDeriv r = 0 := by dsimp only [smoothStepDeriv]; split_ifs <;> linarith
    rw [hd]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hcongr
  · have hleft : HasDerivWithinAt smoothStep 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun _ hs ↦ smoothStep_of_nonpos hs) (smoothStep_of_nonpos le_rfl)
    have hright : HasDerivWithinAt smoothStep 0 (Icc 0 1) 0 := by
      have hp : HasDerivWithinAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) 0 (Icc 0 1) 0 := by
        convert (hpoly 0).hasDerivWithinAt using 1; ring
      exact hp.congr hEqIcc (hEqIcc ⟨le_rfl, zero_le_one⟩)
    have hright' : HasDerivWithinAt smoothStep 0 (Ioi 0) 0 := by
      rw [← hasDerivWithinAt_inter' (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))]
      exact hright.mono fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
    have hderiv0 : smoothStepDeriv 0 = 0 := by
      dsimp only [smoothStepDeriv]; split_ifs with h0 h1
      · rfl
      · exfalso; exact h0 le_rfl
      · exfalso; exact h0 le_rfl
    rw [hderiv0]; simpa only [Iic_union_Ioi, hasDerivWithinAt_univ] using hleft.union hright'
  · rcases lt_trichotomy r 1 with hr1 | rfl | hr1
    · have hcongr : smoothStep =ᶠ[𝓝 r] fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr0 hr1) fun s hs ↦ hEqIcc (Ioo_subset_Icc_self hs)
      have hd : smoothStepDeriv r = 6 * r - 6 * r ^ 2 := by
        dsimp only [smoothStepDeriv]; split_ifs <;> linarith
      rw [hd]; exact (hpoly r).congr_of_eventuallyEq hcongr
    · have hleft : HasDerivWithinAt smoothStep 0 (Icc 0 1) 1 := by
        have hp : HasDerivWithinAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) 0 (Icc 0 1) 1 := by
          convert (hpoly 1).hasDerivWithinAt using 1; ring
        exact hp.congr hEqIcc (hEqIcc ⟨zero_le_one, le_rfl⟩)
      have hleft' : HasDerivWithinAt smoothStep 0 (Iio 1) 1 := by
        rw [← hasDerivWithinAt_inter'
          (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))]
        exact hleft.mono fun x hx ↦ ⟨hx.2.le, hx.1.le⟩
      have hright : HasDerivWithinAt smoothStep 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
          (fun _ hs ↦ smoothStep_of_one_le hs) (smoothStep_of_one_le le_rfl)
      have hderiv1 : smoothStepDeriv 1 = 0 := by
        dsimp only [smoothStepDeriv]; split_ifs <;> linarith
      rw [hderiv1]; simpa only [Iio_union_Ici, hasDerivWithinAt_univ] using hleft'.union hright
    · have hcongr : smoothStep =ᶠ[𝓝 r] fun _ : ℝ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr1) fun s hs ↦ smoothStep_of_one_le (le_of_lt hs)
      have hd : smoothStepDeriv r = 0 := by dsimp only [smoothStepDeriv]; split_ifs <;> linarith
      rw [hd]; exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hcongr

private lemma contDiff_smoothStep : ContDiff ℝ 1 smoothStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_smoothStep r).differentiableAt, ?_⟩
  have hderiv : deriv smoothStep = smoothStepDeriv := funext fun r ↦ (hasDerivAt_smoothStep r).deriv
  rw [hderiv]; exact continuous_smoothStepDeriv

private lemma contDiff_smoothStep_div (ε : ℝ) :
    ContDiff ℝ 1 (fun s : ℝ ↦ smoothStep (s / ε)) :=
  contDiff_smoothStep.comp (contDiff_id.div_const ε)

private lemma exists_bound_Icc_zero_one {w : ℝ → ℝ} (hw : Continuous w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ ∈ Ioo (0 : ℝ) 1, ‖w ρ‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hw.continuousOn
  exact ⟨max M 0, le_max_right _ _,
    fun ρ hρ ↦ (hM ρ (Ioo_subset_Icc_self hρ)).trans (le_max_left _ _)⟩

private def delayWeightBilinear (w : ℝ → ℝ) (hw : Continuous w) :
    DelayL2 →L[ℝ] DelayL2 →L[ℝ] ℝ :=
  weightedL2Bilinear w (exists_bound_Icc_zero_one hw).choose
    (exists_bound_Icc_zero_one hw).choose_spec.1 hw.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (exists_bound_Icc_zero_one hw).choose_spec.2)

private lemma delayWeightBilinear_apply (w : ℝ → ℝ) (hw : Continuous w) (f g : DelayL2) :
    delayWeightBilinear w hw f g = ∫ ρ in Ioo (0 : ℝ) 1, w ρ * f ρ * g ρ :=
  weightedL2Bilinear_apply w _ _ _ _ f g

private lemma delayWeightBilinear_symm (w : ℝ → ℝ) (hw : Continuous w) (f g : DelayL2) :
    delayWeightBilinear w hw f g = delayWeightBilinear w hw g f :=
  weightedL2Bilinear_symm w (exists_bound_Icc_zero_one hw).choose
    (exists_bound_Icc_zero_one hw).choose_spec.1 hw.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (exists_bound_Icc_zero_one hw).choose_spec.2) f g

private lemma integrable_delayWeight_mul (w : ℝ → ℝ) (hw : Continuous w) (f g : DelayL2) :
    Integrable (fun ρ ↦ w ρ * f ρ * g ρ) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨M, -, hM⟩ := exists_bound_Icc_zero_one hw
  exact integrable_weighted_mul w M hw.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo hM) f g

private lemma tendsto_setIntegral_diff_mul_sq {ι : Type*} {l : Filter ι}
    (d : ι → ℝ → ℝ) (z : ι → DelayL2) (C : ℝ) (hC : 0 < C)
    (hd_cont : ∀ i, Continuous (d i))
    (hz_bound : ∀ᶠ i in l, ‖z i‖ ^ 2 ≤ C)
    (hd_unif : ∀ ε > 0, ∀ᶠ i in l, ∀ ρ ∈ Ioo (0 : ℝ) 1, |d i ρ| ≤ ε) :
    Tendsto (fun i ↦ ∫ ρ in Ioo (0 : ℝ) 1, d i ρ * (z i ρ) ^ 2) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hz_bound, hd_unif (ε / (2 * C)) (div_pos hε (by positivity))] with i hzi hdi
  obtain ⟨Mi, _, hMi⟩ := exists_bound_Icc_zero_one (hd_cont i)
  have hint_dom : Integrable (fun ρ ↦ (ε / (2 * C)) * (z i ρ) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := (Lp.memLp (z i)).integrable_sq.const_mul _
  have hint_lhs : Integrable (fun ρ ↦ d i ρ * (z i ρ) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ((Lp.memLp (z i)).integrable_sq.norm.const_mul Mi).mono'
      ((hd_cont i).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (z i)).pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hMi ρ hρ) (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  calc ‖∫ ρ in Ioo (0 : ℝ) 1, d i ρ * (z i ρ) ^ 2‖
      ≤ ∫ ρ in Ioo (0 : ℝ) 1, ‖d i ρ * (z i ρ) ^ 2‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ρ in Ioo (0 : ℝ) 1, (ε / (2 * C)) * (z i ρ) ^ 2 := by
        refine setIntegral_mono_on hint_lhs.norm hint_dom measurableSet_Ioo fun ρ hρ ↦ ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]
        exact mul_le_mul_of_nonneg_right (hdi ρ hρ) (sq_nonneg _)
    _ = (ε / (2 * C)) * ‖z i‖ ^ 2 := by
        rw [MeasureTheory.integral_const_mul, setIntegral_sq_eq_norm_sq]
    _ ≤ (ε / (2 * C)) * C := mul_le_mul_of_nonneg_left hzi (by positivity)
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := half_lt_self hε

private lemma hasDerivAt_shiftedDelayIntegral
    (U₀ : hsGeneratorDomain L α β h) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {t : ℝ} (ht : 0 < t) :
    let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
    let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
    HasDerivAt
      (fun s ↦ ∫ ρ in Ioo (0 : ℝ) 1,
        φ (s - h * ρ) * ((S.realOperator s (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2)
      ((∫ ρ in Ioo (0 : ℝ) 1,
          deriv φ (t - h * ρ) * ((S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2) +
        2 * ∫ ρ in Ioo (0 : ℝ) 1,
          φ (t - h * ρ) * (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ *
            (-(1 / h) • W1p.gradient (hsLiftZ hUt)) ρ) t := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  let z : ℝ → DelayL2 := fun s ↦ (S.realOperator s (U₀ : HirotaSatsumaState L β h)).z
  let z' : DelayL2 := -(1 / h) • W1p.gradient (hsLiftZ hUt)
  have hz_der : HasDerivAt z z' t := hasDerivAt_realOperator_z hcond U₀ ht
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  let B₀ := delayWeightBilinear (fun ρ ↦ φ (t - h * ρ)) (by fun_prop)
  let B₁ := delayWeightBilinear (fun ρ ↦ deriv φ (t - h * ρ)) (by fun_prop)
  have hB₀_der : HasDerivAt (fun s ↦ B₀ (z s) (z s)) (2 * B₀ (z t) z') t := by
    have hd := hasDerivAt_half_weighted_sq B₀ (delayWeightBilinear_symm _ _) hz_der
    simpa only [one_div, mul_inv_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)] using hd.const_mul 2
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  rw [hasDerivAt_iff_tendsto_slope_zero] at hB₀_der
  have hcont_z : Tendsto (fun r : ℝ ↦ ‖z (t + r)‖ ^ 2) (𝓝 0) (𝓝 (‖z t‖ ^ 2)) := by
    simpa [Function.comp_def] using
      ((hz_der.continuousAt.norm.pow 2).comp_of_eq
        (continuousAt_id.const_add t) (add_zero t)).tendsto
  have hcont_B₁ : Tendsto (fun r : ℝ ↦ B₁ (z (t + r)) (z (t + r))) (𝓝 0) (𝓝 (B₁ (z t) (z t))) := by
    have hc : ContinuousAt (fun s ↦ B₁ (z s) (z s)) t :=
      (B₁.isBoundedBilinearMap.continuous.continuousAt.comp
        (hz_der.continuousAt.prodMk hz_der.continuousAt) :
        ContinuousAt (fun s ↦ B₁ (z s) (z s)) t)
    simpa [Function.comp_def] using
      (hc.comp_of_eq (continuousAt_id.const_add t) (add_zero t)).tendsto
  have hK_unif : UniformContinuousOn (deriv φ) (Icc (t - |h| - 1) (t + |h| + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ'_cont.continuousOn
  have hrem1 : Tendsto (fun r : ℝ ↦ ∫ ρ in Ioo (0 : ℝ) 1,
      (r⁻¹ * (φ (t + r - h * ρ) - φ (t - h * ρ)) - deriv φ (t - h * ρ)) *
        (z (t + r) ρ) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_setIntegral_diff_mul_sq
      (fun r ρ ↦ r⁻¹ * (φ (t + r - h * ρ) - φ (t - h * ρ)) - deriv φ (t - h * ρ))
      (fun r ↦ z (t + r)) (‖z t‖ ^ 2 + 1) (by positivity) (fun r ↦ by fun_prop) ?_ ?_
    · filter_upwards [(Metric.tendsto_nhds.mp hcont_z 1 zero_lt_one).filter_mono
        nhdsWithin_le_nhds] with r hr
      rw [Real.dist_eq, abs_lt] at hr; linarith [hr.2]
    · intro ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp hK_unif ε hε
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₁ zero_lt_one))]
        with r hr0 hr ρ hρ
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hr
      have hρabs : |h * ρ| ≤ |h| := by
        rw [abs_mul, abs_of_pos hρ.1]; exact mul_le_of_le_one_right (abs_nonneg _) hρ.2.le
      have hx_mem : t - h * ρ ∈ Icc (t - |h| - 1) (t + |h| + 1) := by
        have := abs_le.mp hρabs; constructor <;> linarith
      have hy_mem : t + r - h * ρ ∈ Icc (t - |h| - 1) (t + |h| + 1) := by
        have := abs_le.mp hρabs; have := abs_le.mp (lt_of_lt_of_le hr (min_le_right _ _)).le
        constructor <;> linarith
      have hr_lt : |r| < δ₁ := lt_of_lt_of_le hr (min_le_left _ _)
      have hslope_bound : ∀ a b : ℝ, a < b → a ∈ Icc (t - |h| - 1) (t + |h| + 1) →
          b ∈ Icc (t - |h| - 1) (t + |h| + 1) →
          |a - (t - h * ρ)| < δ₁ → |b - (t - h * ρ)| < δ₁ →
          |((φ b - φ a) / (b - a)) - deriv φ (t - h * ρ)| ≤ ε := by
        intro a b hab ha hb ha_lt hb_lt
        obtain ⟨ξ, hξIoo, hξeq⟩ := exists_deriv_eq_slope φ hab hφ_cont.continuousOn
          (fun x _ ↦ (hφ.differentiable one_ne_zero x).differentiableWithinAt)
        have hξ_mem : ξ ∈ Icc (t - |h| - 1) (t + |h| + 1) :=
          ⟨le_trans ha.1 hξIoo.1.le, le_trans hξIoo.2.le hb.2⟩
        have hdist : dist ξ (t - h * ρ) < δ₁ := by
          rw [Real.dist_eq, abs_lt]
          have := abs_lt.mp ha_lt; have := abs_lt.mp hb_lt
          constructor <;> linarith [hξIoo.1, hξIoo.2]
        rw [← hξeq]; exact (hδ₁_spec ξ hξ_mem (t - h * ρ) hx_mem hdist).le
      rcases lt_or_gt_of_ne hr0 with hrneg | hrpos
      · have ha_lt : |(t + r - h * ρ) - (t - h * ρ)| < δ₁ := by
          simpa only [add_sub_cancel_left, show t + r - h * ρ - (t - h * ρ) = r by ring] using hr_lt
        have hb_lt : |(t - h * ρ) - (t - h * ρ)| < δ₁ := by
          simpa only [sub_self, abs_zero] using hδ₁
        have hsb := hslope_bound (t + r - h * ρ) (t - h * ρ) (by linarith) hy_mem hx_mem ha_lt hb_lt
        have hquot : (φ (t - h * ρ) - φ (t + r - h * ρ)) / ((t - h * ρ) - (t + r - h * ρ)) =
            r⁻¹ * (φ (t + r - h * ρ) - φ (t - h * ρ)) := by
          rw [show (t - h * ρ) - (t + r - h * ρ) = -r by ring]; field_simp [hr0]; ring
        rwa [hquot] at hsb
      · have ha_lt : |(t - h * ρ) - (t - h * ρ)| < δ₁ := by
          simpa only [sub_self, abs_zero] using hδ₁
        have hb_lt : |(t + r - h * ρ) - (t - h * ρ)| < δ₁ := by
          simpa only [show t + r - h * ρ - (t - h * ρ) = r by ring] using hr_lt
        have hsb := hslope_bound (t - h * ρ) (t + r - h * ρ) (by linarith) hx_mem hy_mem ha_lt hb_lt
        have hquot : (φ (t + r - h * ρ) - φ (t - h * ρ)) / ((t + r - h * ρ) - (t - h * ρ)) =
            r⁻¹ * (φ (t + r - h * ρ) - φ (t - h * ρ)) := by
          rw [show (t + r - h * ρ) - (t - h * ρ) = r by ring, div_eq_inv_mul]
        rwa [hquot] at hsb
  have hrem2 : Tendsto (fun r : ℝ ↦ B₁ (z (t + r)) (z (t + r)) - B₁ (z t) (z t))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_self] using (hcont_B₁.mono_left nhdsWithin_le_nhds).sub_const (B₁ (z t) (z t))
  have hrem3 : Tendsto (fun r : ℝ ↦
      r⁻¹ • (B₀ (z (t + r)) (z (t + r)) - B₀ (z t) (z t)) - 2 * B₀ (z t) z') (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_self] using hB₀_der.sub_const (2 * B₀ (z t) z')
  have htot := (hrem1.add hrem2).add hrem3
  rw [zero_add, zero_add] at htot; refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hint_a := integrable_delayWeight_mul
    (fun ρ ↦ φ (t + r - h * ρ)) (by fun_prop) (z (t + r)) (z (t + r))
  have hint_b := integrable_delayWeight_mul
    (fun ρ ↦ φ (t - h * ρ)) (by fun_prop) (z (t + r)) (z (t + r))
  have hint_c := integrable_delayWeight_mul
    (fun ρ ↦ deriv φ (t - h * ρ)) (by fun_prop) (z (t + r)) (z (t + r))
  have h1 : (∫ ρ in Ioo (0 : ℝ) 1,
      (r⁻¹ * (φ (t + r - h * ρ) - φ (t - h * ρ)) - deriv φ (t - h * ρ)) * (z (t + r) ρ) ^ 2) =
      r⁻¹ * ((∫ ρ in Ioo (0 : ℝ) 1, φ (t + r - h * ρ) * (z (t + r) ρ) ^ 2) -
        (∫ ρ in Ioo (0 : ℝ) 1, φ (t - h * ρ) * (z (t + r) ρ) ^ 2)) -
      ∫ ρ in Ioo (0 : ℝ) 1, deriv φ (t - h * ρ) * (z (t + r) ρ) ^ 2 := by
    have hsub_eq : (∫ ρ in Ioo (0 : ℝ) 1,
        (r⁻¹ * (φ (t + r - h * ρ) - φ (t - h * ρ)) - deriv φ (t - h * ρ)) * (z (t + r) ρ) ^ 2) =
        ∫ ρ in Ioo (0 : ℝ) 1,
          (r⁻¹ * (φ (t + r - h * ρ) * z (t + r) ρ * z (t + r) ρ -
            φ (t - h * ρ) * z (t + r) ρ * z (t + r) ρ) -
            deriv φ (t - h * ρ) * z (t + r) ρ * z (t + r) ρ) :=
      integral_congr_ae (ae_of_all _ fun ρ ↦ by ring)
    rw [hsub_eq, MeasureTheory.integral_sub, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub]
    · congr 2
      · congr 1 <;> exact integral_congr_ae (ae_of_all _ fun ρ ↦ by ring)
      · funext ρ; ring
    · exact hint_a
    · exact hint_b
    · exact (hint_a.sub hint_b).const_mul r⁻¹
    · exact hint_c
  rw [h1, delayWeightBilinear_apply, delayWeightBilinear_apply, delayWeightBilinear_apply,
    delayWeightBilinear_apply, delayWeightBilinear_apply]
  dsimp only [z, z', S]
  simp only [smul_eq_mul]
  ring

private lemma continuous_shiftedDelayIntegral
    (U₀ : hsGeneratorDomain L α β h) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous fun t : ℝ ↦ ∫ ρ in Ioo (0 : ℝ) 1,
      φ (t - h * ρ) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
        (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2 := by
  let z : ℝ → DelayL2 := fun s ↦
    ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
      (U₀ : HirotaSatsumaState L β h)).z
  have hz : Continuous z := continuous_orbit_z hcond (U₀ : HirotaSatsumaState L β h)
  let B : ℝ → DelayL2 →L[ℝ] DelayL2 →L[ℝ] ℝ := fun t ↦
    delayWeightBilinear (fun ρ ↦ φ (t - h * ρ)) (hφ.comp (by fun_prop))
  have hB : Continuous fun t : ℝ ↦ B t (z t) (z t) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hK_unif : UniformContinuousOn φ (Icc (t₀ - |h| - 1) (t₀ + |h| + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn
    have hB_t₀ : Tendsto (fun t : ℝ ↦ B t (z t) (z t) - B t₀ (z t) (z t)) (𝓝 t₀) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let c := ε / (2 * (‖z t₀‖ ^ 2 + 1))
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp hK_unif c
        (div_pos hε (by positivity))
      have hz_nhds : ∀ᶠ t in 𝓝 t₀, ‖z t‖ ^ 2 ≤ ‖z t₀‖ ^ 2 + 1 :=
        (hz.norm.pow 2).continuousAt.eventually
          (ge_mem_nhds (by dsimp only [Pi.pow_apply]; linarith))
      filter_upwards [Metric.ball_mem_nhds t₀ (lt_min hδ₁ zero_lt_one), hz_nhds] with t ht hzt
      rw [Real.dist_eq, sub_zero, delayWeightBilinear_apply, delayWeightBilinear_apply,
        ← integral_sub
          (integrable_delayWeight_mul (fun ρ ↦ φ (t - h * ρ)) (hφ.comp (by fun_prop)) _ _)
          (integrable_delayWeight_mul (fun ρ ↦ φ (t₀ - h * ρ)) (hφ.comp (by fun_prop)) _ _)]
      have hsub : ∫ ρ in Ioo (0 : ℝ) 1,
          (φ (t - h * ρ) * z t ρ * z t ρ - φ (t₀ - h * ρ) * z t ρ * z t ρ) =
          ∫ ρ in Ioo (0 : ℝ) 1, (φ (t - h * ρ) - φ (t₀ - h * ρ)) * (z t ρ) ^ 2 :=
        integral_congr_ae (ae_of_all _ fun ρ ↦ by ring)
      rw [hsub]
      have hpt : ∀ ρ ∈ Ioo (0 : ℝ) 1,
          ‖(φ (t - h * ρ) - φ (t₀ - h * ρ)) * (z t ρ) ^ 2‖ ≤ c * (z t ρ) ^ 2 := by
        intro ρ hρ
        rw [Real.norm_eq_abs, abs_mul, abs_sq]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hρabs : |h * ρ| ≤ |h| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [hρ.1], hρ.2.le⟩)
        have ht_lt := Metric.mem_ball.mp ht
        rw [Real.dist_eq] at ht_lt
        have hx1 : t - h * ρ ∈ Icc (t₀ - |h| - 1) (t₀ + |h| + 1) := by
          have := abs_le.mp hρabs; have := abs_lt.mp (lt_of_lt_of_le ht_lt (min_le_right _ _))
          constructor <;> linarith
        have hx2 : t₀ - h * ρ ∈ Icc (t₀ - |h| - 1) (t₀ + |h| + 1) := by
          have := abs_le.mp hρabs; constructor <;> linarith
        have hdist : dist (t - h * ρ) (t₀ - h * ρ) < δ₁ := by
          rw [Real.dist_eq, show (t - h * ρ) - (t₀ - h * ρ) = t - t₀ by ring]
          exact lt_of_lt_of_le ht_lt (min_le_left _ _)
        exact (hδ₁_spec (t - h * ρ) hx1 (t₀ - h * ρ) hx2 hdist).le
      calc |∫ ρ in Ioo (0 : ℝ) 1, (φ (t - h * ρ) - φ (t₀ - h * ρ)) * (z t ρ) ^ 2|
        _ ≤ ∫ ρ in Ioo (0 : ℝ) 1, c * (z t ρ) ^ 2 :=
            norm_integral_le_of_norm_le ((Lp.memLp (z t)).integrable_sq.const_mul c)
              (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
        _ = c * ‖z t‖ ^ 2 := by
            rw [MeasureTheory.integral_const_mul, setIntegral_sq_eq_norm_sq]
        _ ≤ c * (‖z t₀‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hzt (by positivity)
        _ = ε / 2 := by dsimp only [c]; field_simp
        _ < ε := half_lt_self hε
    have hB_z : Tendsto (fun t : ℝ ↦ B t₀ (z t) (z t)) (𝓝 t₀) (𝓝 (B t₀ (z t₀) (z t₀))) :=
      (((B t₀).isBoundedBilinearMap.continuous.comp (hz.prodMk hz)).continuousAt)
    have hsum := hB_t₀.add hB_z
    rw [zero_add] at hsum
    have hcongr : (fun t : ℝ ↦ (B t (z t) (z t) - B t₀ (z t) (z t)) + B t₀ (z t) (z t)) =
        fun t : ℝ ↦ B t (z t) (z t) := funext fun _ ↦ sub_add_cancel _ _
    rw [hcongr] at hsum; exact hsum
  have hcongr : (fun t : ℝ ↦ B t (z t) (z t)) =
      fun t : ℝ ↦ ∫ ρ in Ioo (0 : ℝ) 1, φ (t - h * ρ) * (z t ρ) ^ 2 := by
    ext t; rw [delayWeightBilinear_apply]; exact integral_congr_ae (ae_of_all _ fun ρ ↦ by ring)
  rw [← hcongr]; exact hB

private lemma shifted_transport_identity_of_mem_domain
    (U₀ : hsGeneratorDomain L α β h) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {T : ℝ} (hT : 0 ≤ T) :
    let hL : 0 < L := Fact.out
    let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
    let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
    ((h / 2 : ℝ) * ∫ ρ in Ioo (0 : ℝ) 1,
        φ (T - h * ρ) * ((S.realOperator T (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2) -
      ((h / 2 : ℝ) * ∫ ρ in Ioo (0 : ℝ) 1,
        φ (-h * ρ) * ((U₀ : HirotaSatsumaState L β h).z ρ) ^ 2) =
      ((1 / 2 : ℝ) * ∫ t in Ioo 0 T,
        φ t * (derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2) -
      ((1 / 2 : ℝ) * ∫ t in Ioo 0 T,
        φ (t - h) * (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2) := by
  let hL : 0 < L := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  let I : ℝ → ℝ := fun t ↦ (h / 2 : ℝ) * ∫ ρ in Ioo (0 : ℝ) 1,
    φ (t - h * ρ) * ((S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2
  let trUx : ℝ → ℝ := fun t ↦
    φ t * (derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2
  let trZ1 : ℝ → ℝ := fun t ↦
    φ (t - h) * (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
      ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2
  let I' : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * trUx t - (1 / 2 : ℝ) * trZ1 t
  have hI_cont : Continuous I :=
    continuous_const.mul (continuous_shiftedDelayIntegral L α β h hcond U₀ hφ.continuous)
  have hI'_cont : Continuous I' := by
    have := continuous_uxL_orbit hcond U₀; have := continuous_z1_orbit hcond U₀
    have := hφ.continuous; dsimp only [I', trUx, trZ1]; fun_prop
  have hI_der : ∀ t ∈ Ioo 0 T, HasDerivAt I (I' t) t := by
    intro t ht
    have hd := (hasDerivAt_shiftedDelayIntegral L α β h hcond U₀ hφ ht.1).const_mul (h / 2)
    have hh0 : h ≠ 0 := (Fact.out : 0 < h).ne'
    let zHat := hsLiftZ (hUt t)
    set w : ℝ → ℝ := fun ρ ↦
      W1p.intervalRepresentativeL zero_lt_one zHat (projIcc 0 1 zero_le_one ρ)
    have hw_ac : AbsolutelyContinuousOnInterval w 0 1 :=
      W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one zHat
    have hw_der : ∀ᵐ ρ, ρ ∈ uIoc (0 : ℝ) 1 → HasDerivAt w (W1p.gradient zHat ρ) ρ :=
      W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one zHat
    let P : ℝ × ℝ → ℝ := fun p ↦ φ (t - h * p.1) * p.2 ^ 2
    have hP : ContDiff ℝ 1 P :=
      (hφ.comp ((contDiff_const.sub (contDiff_const.mul contDiff_id)).comp contDiff_fst)).mul
        (contDiff_snd.pow 2)
    have hid_ac : AbsolutelyContinuousOnInterval (fun ρ : ℝ ↦ ρ) 0 1 :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    have hΨ_ac : AbsolutelyContinuousOnInterval (fun ρ : ℝ ↦ P (ρ, w ρ)) 0 1 :=
      AbsolutelyContinuousOnInterval.comp_of_contDiffAt (hid_ac.prodMk hw_ac) (φ := P)
        fun _ _ ↦ hP.contDiffAt
    have hΨ_der : ∀ᵐ ρ, ρ ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (fun ρ : ℝ ↦ P (ρ, w ρ))
          (-h * deriv φ (t - h * ρ) * w ρ ^ 2 +
            2 * φ (t - h * ρ) * w ρ * W1p.gradient zHat ρ) ρ := by
      filter_upwards [hw_der] with ρ hρ hmem
      have hd1 : HasDerivAt (fun s : ℝ ↦ φ (t - h * s)) (-h * deriv φ (t - h * ρ)) ρ := by
        have hlin : HasDerivAt (fun s : ℝ ↦ t - h * s) (-h) ρ := by
          simpa using ((hasDerivAt_id ρ).const_mul h).const_sub t
        have hcomp := (hφ.differentiable one_ne_zero (t - h * ρ)).hasDerivAt.comp ρ hlin
        simpa [Function.comp_def, mul_comm] using hcomp
      have hd2 : HasDerivAt (fun s : ℝ ↦ w s ^ 2) (2 * w ρ * W1p.gradient zHat ρ) ρ := by
        convert (hρ hmem).pow 2 using 1; push_cast; ring
      convert hd1.mul hd2 using 1; ring
    have hftc_ρ := hΨ_ac.integral_eq_sub_of_ae_hasDerivAt hΨ_der
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc_ρ
    have hw0 : w 0 = derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩ := by
      dsimp only [w, zHat]; rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one),
        intervalRepresentativeL_hsLiftZ_left]
    have hw1 : w 1 = W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
        ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
      dsimp only [w, zHat]; rw [projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]
    have hP_diff : P (1, w 1) - P (0, w 0) = trZ1 t - trUx t := by
      dsimp only [P, trZ1, trUx]; rw [hw0, hw1]; ring
    rw [hP_diff] at hftc_ρ
    have hcongr_ρ : ∫ ρ in Ioo (0 : ℝ) 1,
        (-h * deriv φ (t - h * ρ) * w ρ ^ 2 +
          2 * φ (t - h * ρ) * w ρ * W1p.gradient zHat ρ) =
        ∫ ρ in Ioo (0 : ℝ) 1,
          (-h * deriv φ (t - h * ρ) *
              ((S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2 +
            2 * φ (t - h * ρ) *
              (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ *
              (W1p.gradient zHat ρ)) := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one zHat] with ρ hval
      have hz_eq : (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ = w ρ := by
        rw [← value_hsLiftZ (hUt t)]; exact hval
      rw [hz_eq]
    rw [hcongr_ρ] at hftc_ρ
    have ha := integrable_delayWeight_mul (fun ρ ↦ deriv φ (t - h * ρ))
      (hφ.continuous_deriv le_rfl |>.comp (by fun_prop))
      (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z
      (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z
    have ha' : Integrable (fun ρ ↦ deriv φ (t - h * ρ) *
        ((S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simpa only [sq, mul_assoc] using ha
    have hb := integrable_delayWeight_mul (fun ρ ↦ φ (t - h * ρ))
      (hφ.continuous.comp (by fun_prop))
      (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z (W1p.gradient zHat)
    have hcongr2 : ∫ ρ in Ioo (0 : ℝ) 1,
        φ (t - h * ρ) * (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ *
          (-(1 / h) • W1p.gradient (hsLiftZ (hUt t))) ρ =
        -(1 / h) * ∫ ρ in Ioo (0 : ℝ) 1,
          φ (t - h * ρ) * (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ *
            (W1p.gradient zHat ρ) := by
      rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (-(1 / h)) (W1p.gradient zHat)] with ρ hsmul
      change _ = -(1 / h) * _; rw [hsmul, Pi.smul_apply, smul_eq_mul]; ring
    have hrate_eq : (h / 2 : ℝ) * ((∫ ρ in Ioo (0 : ℝ) 1,
          deriv φ (t - h * ρ) * ((S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2) +
        2 * ∫ ρ in Ioo (0 : ℝ) 1,
          φ (t - h * ρ) * (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ *
            (-(1 / h) • W1p.gradient (hsLiftZ (hUt t))) ρ) =
        -(1 / 2 : ℝ) * ∫ ρ in Ioo (0 : ℝ) 1,
          (-h * deriv φ (t - h * ρ) *
              ((S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2 +
            2 * φ (t - h * ρ) *
              (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ *
              (W1p.gradient zHat ρ)) := by
      have hcongr_rhs : ∫ ρ in Ioo (0 : ℝ) 1,
          (-h * deriv φ (t - h * ρ) *
              ((S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2 +
            2 * φ (t - h * ρ) *
              (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ *
              (W1p.gradient zHat ρ)) =
          ∫ ρ in Ioo (0 : ℝ) 1,
            (-h * (deriv φ (t - h * ρ) *
                ((S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2) +
              2 * (φ (t - h * ρ) *
                (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ *
                (W1p.gradient zHat ρ))) :=
        integral_congr_ae (ae_of_all _ fun ρ ↦ by ring)
      have hm1 : ∫ ρ in Ioo (0 : ℝ) 1,
          -h * (deriv φ (t - h * ρ) *
            ((S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2) =
          -h * ∫ ρ in Ioo (0 : ℝ) 1,
            deriv φ (t - h * ρ) * ((S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ) ^ 2 :=
        MeasureTheory.integral_const_mul _ _
      have hm2 : ∫ ρ in Ioo (0 : ℝ) 1,
          (2 : ℝ) * (φ (t - h * ρ) * (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ *
            (W1p.gradient zHat ρ)) =
          2 * ∫ ρ in Ioo (0 : ℝ) 1,
            φ (t - h * ρ) * (S.realOperator t (U₀ : HirotaSatsumaState L β h)).z ρ *
              (W1p.gradient zHat ρ) :=
        MeasureTheory.integral_const_mul _ _
      rw [hcongr2, hcongr_rhs,
        MeasureTheory.integral_add (ha'.const_mul (-h)) (hb.const_mul 2), hm1, hm2]
      field_simp [hh0]; ring
    rw [hrate_eq, hftc_ρ] at hd
    have hrate : -(1 / 2 : ℝ) * (trZ1 t - trUx t) = I' t := by dsimp only [I']; ring
    rwa [hrate] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hI_cont.continuousOn
    hI_der (hI'_cont.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] at hftc
  have hI0 : I 0 = (h / 2 : ℝ) * ∫ ρ in Ioo (0 : ℝ) 1,
      φ (-h * ρ) * ((U₀ : HirotaSatsumaState L β h).z ρ) ^ 2 := by
    dsimp only [I]; rw [S.realOperator_zero_apply]
    congr 1; exact integral_congr_ae (ae_of_all _ fun ρ ↦ by ring)
  have hsplit : ∫ t in Ioo 0 T, I' t =
      ((1 / 2 : ℝ) * ∫ t in Ioo 0 T, trUx t) - ((1 / 2 : ℝ) * ∫ t in Ioo 0 T, trZ1 t) := by
    have := continuous_uxL_orbit hcond U₀; have := continuous_z1_orbit hcond U₀
    have := hφ.continuous
    have h1 := (integrableOn_Ioo_of_continuous (a := 0) (b := T) (show Continuous trUx by
      dsimp only [trUx]; fun_prop)).const_mul (1 / 2 : ℝ)
    have h2 := (integrableOn_Ioo_of_continuous (a := 0) (b := T) (show Continuous trZ1 by
      dsimp only [trZ1]; fun_prop)).const_mul (1 / 2 : ℝ)
    rw [show I' = fun t ↦ (1 / 2 : ℝ) * trUx t - (1 / 2 : ℝ) * trZ1 t by rfl,
      integral_sub h1 h2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hI0, hsplit] at hftc
  dsimp only [I, trUx, trZ1] at hftc
  exact hftc.symm

private lemma isClosed_transport_energy (T : ℝ) [Fact (0 < T)] :
    IsClosed {W : HirotaSatsumaState L β h |
      ‖linearTraceUxRCLM L α β h hcond T W‖ ^ 2 + h * ‖W.z‖ ^ 2 =
        ‖linearTraceZ1RCLM L α β h hcond T W‖ ^ 2 +
          h * ‖((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
            W).z‖ ^ 2} := by
  have hcz : Continuous fun W : HirotaSatsumaState L β h ↦
      ‖(HirotaSatsumaState.zCLM (L := L) (β := β) (h := h)) W‖ ^ 2 :=
    (HirotaSatsumaState.zCLM (L := L) (β := β) (h := h)).continuous.norm.pow 2
  have hz : Continuous fun W : HirotaSatsumaState L β h ↦ ‖W.z‖ ^ 2 := by
    simpa only [HirotaSatsumaState.zCLM_apply] using hcz
  refine isClosed_eq ?_ ?_
  · exact ((linearTraceUxRCLM L α β h hcond T).continuous.norm.pow 2).add (continuous_const.mul hz)
  · have hzT : Continuous fun W : HirotaSatsumaState L β h ↦
        ‖((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T W).z‖ ^ 2 :=
      hz.comp ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T).continuous
    exact ((linearTraceZ1RCLM L α β h hcond T).continuous.norm.pow 2).add (continuous_const.mul hzT)

/-- **Transport energy conservation identity (`main.tex:707`)**: for every $U_0 \in H$ and
$T > 0$,
`‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2 + h * ‖U₀.z‖ ^ 2 =`
`‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2 + h * ‖(S(T) U₀).z‖ ^ 2`.
(In `arXiv:2408.15705v2` `main.tex:707`, the left boundary term is printed with a typographical
`u_x^2(t, 0)` in place of `z(t, 0)^2 = u_x(t, L)^2`.) -/
theorem transport_energy_identity (T : ℝ) [Fact (0 < T)] (U₀ : HirotaSatsumaState L β h) :
    ‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2 + h * ‖U₀.z‖ ^ 2 =
      ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2 +
        h * ‖((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          U₀).z‖ ^ 2 := by
  let hT : 0 < T := Fact.out
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀
    (isClosed_transport_energy L α β h hcond T) fun U ↦ ?_
  have hid := shifted_transport_identity_of_mem_domain L α β h hcond U
    (contDiff_const : ContDiff ℝ 1 fun _ : ℝ ↦ (1 : ℝ)) hT.le
  simp only [one_mul] at hid
  rw [setIntegral_sq_eq_norm_sq, setIntegral_sq_eq_norm_sq] at hid
  rw [linearTraceUxRCLM_apply_coe, norm_sq_toLp_Ioo,
    linearTraceZ1RCLM_apply_coe, norm_sq_toLp_Ioo]
  linarith [hid]

/-- **Delay energy estimate (`\eqref{eq:Kato.delay}`, `main.tex:671`)**: for every $U_0 \in H$
and $T > 0$,
`‖U₀.z‖ ^ 2 ≤ ‖(S(T) U₀).z‖ ^ 2 + (1 / h) * ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2`. -/
theorem norm_z_sq_le_of_delay (T : ℝ) [Fact (0 < T)] (U₀ : HirotaSatsumaState L β h) :
    ‖U₀.z‖ ^ 2 ≤
      ‖((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T U₀).z‖ ^ 2 +
        (1 / h) * ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2 := by
  have hh : 0 < h := Fact.out
  have hid := transport_energy_identity L α β h hcond T U₀
  have hle : h * ‖U₀.z‖ ^ 2 ≤
      h * (‖((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T U₀).z‖ ^ 2 +
        (1 / h) * ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2) := by
    have hcancel : h * ((1 / h) * ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2) =
        ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2 := by field_simp [hh.ne']
    linarith [hid, sq_nonneg ‖linearTraceUxRCLM L α β h hcond T U₀‖, hcancel]
  exact le_of_mul_le_mul_left hle hh

private lemma isClosed_delay_end_bound (T : ℝ) [Fact (0 < T)] :
    IsClosed {U₀ : HirotaSatsumaState L β h |
      ‖((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T U₀).z‖ ^ 2 ≤
        (1 / h) * ‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2} := by
  have hcz : Continuous fun W : HirotaSatsumaState L β h ↦
      ‖(HirotaSatsumaState.zCLM (L := L) (β := β) (h := h)) W‖ ^ 2 :=
    (HirotaSatsumaState.zCLM (L := L) (β := β) (h := h)).continuous.norm.pow 2
  have hz : Continuous fun W : HirotaSatsumaState L β h ↦ ‖W.z‖ ^ 2 := by
    simpa only [HirotaSatsumaState.zCLM_apply] using hcz
  refine isClosed_le ?_
    (continuous_const.mul ((linearTraceUxRCLM L α β h hcond T).continuous.norm.pow 2))
  exact hz.comp
    ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T).continuous

/-- **Terminal delay capture estimate for $T > h$ (`main.tex:732`)**: when $h < T$, the terminal
delay history $z(T, \cdot) \in L^2(0, 1)$ is bounded solely by the boundary trace $u_x(\cdot, L)$:
`‖(S(T) U₀).z‖ ^ 2 ≤ (1 / h) * ‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2`. -/
theorem norm_z_end_sq_le_of_lt (T : ℝ) [Fact (0 < T)] (hhT : h < T)
    (U₀ : HirotaSatsumaState L β h) :
    ‖((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T U₀).z‖ ^ 2 ≤
      (1 / h) * ‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2 := by
  let hh : 0 < h := Fact.out; let hT : 0 < T := Fact.out
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀
    (isClosed_delay_end_bound L α β h hcond T) fun U ↦ ?_
  have hε : 0 < T - h := sub_pos.2 hhT
  have hφ : ContDiff ℝ 1 (fun s : ℝ ↦ smoothStep (s / (T - h))) :=
    contDiff_smoothStep_div (T - h)
  have hid := shifted_transport_identity_of_mem_domain L α β h hcond U hφ hT.le
  dsimp only at hid
  have hT_eq : ∫ ρ in Ioo (0 : ℝ) 1,
      smoothStep ((T - h * ρ) / (T - h)) *
        (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U : HirotaSatsumaState L β h)).z ρ) ^ 2 =
      ‖((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
        (U : HirotaSatsumaState L β h)).z‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have hge : 1 ≤ (T - h * ρ) / (T - h) := by rw [le_div_iff₀ hε]; nlinarith [hρ.2]
    rw [smoothStep_of_one_le hge, one_mul, Real.norm_eq_abs, sq_abs]
  have h0_eq : ∫ ρ in Ioo (0 : ℝ) 1,
      smoothStep ((-h * ρ) / (T - h)) * ((U : HirotaSatsumaState L β h).z ρ) ^ 2 = 0 := by
    have hz : (fun ρ ↦ smoothStep ((-h * ρ) / (T - h)) *
        ((U : HirotaSatsumaState L β h).z ρ) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hle : (-h * ρ) / (T - h) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [hρ.1]) hε.le
      rw [smoothStep_of_nonpos hle, zero_mul]
    rw [integral_congr_ae hz, integral_zero]
  have hux_le : ∫ t in Ioo 0 T,
      smoothStep (t / (T - h)) * (derivRepH3L (Fact.out : 0 < L)
        (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U.2 t))
        ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩) ^ 2 ≤
      ‖linearTraceUxRCLM L α β h hcond T (U : HirotaSatsumaState L β h)‖ ^ 2 := by
    rw [linearTraceUxRCLM_apply_coe, norm_sq_toLp_Ioo]
    have hux_cont := continuous_uxL_orbit hcond U
    refine setIntegral_mono_on
      (integrableOn_Ioo_of_continuous (hφ.continuous.mul (hux_cont.pow 2)))
      (integrableOn_Ioo_of_continuous (hux_cont.pow 2)) measurableSet_Ioo fun t _ ↦ ?_
    exact mul_le_of_le_one_left (sq_nonneg _) (smoothStep_le_one _)
  have hz1_nn : 0 ≤ (1 / 2 : ℝ) * ∫ t in Ioo 0 T,
      smoothStep ((t - h) / (T - h)) * (W1p.intervalRepresentativeL zero_lt_one
        (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U.2 t))
        ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 := by
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ ?_)
    exact mul_nonneg (smoothStep_nonneg _) (sq_nonneg _)
  rw [hT_eq, h0_eq] at hid
  have hle : h * ‖((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
      (U : HirotaSatsumaState L β h)).z‖ ^ 2 ≤
      h * ((1 / h) * ‖linearTraceUxRCLM L α β h hcond T (U : HirotaSatsumaState L β h)‖ ^ 2) := by
    have hcancel : h * ((1 / h) *
        ‖linearTraceUxRCLM L α β h hcond T (U : HirotaSatsumaState L β h)‖ ^ 2) =
        ‖linearTraceUxRCLM L α β h hcond T (U : HirotaSatsumaState L β h)‖ ^ 2 := by
      field_simp [hh.ne']
    linarith [hid, hux_le, hz1_nn, hcancel]
  exact le_of_mul_le_mul_left hle hh

/-- **Initial delay recovery bound for $T > h$ (`main.tex:734`)**: combining
`norm_z_sq_le_of_delay` and `norm_z_end_sq_le_of_lt` yields
`‖U₀.z‖ ^ 2 ≤ (1 / h) * (‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2 +
‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2)`. -/
theorem norm_z_sq_le_traces_of_lt (T : ℝ) [Fact (0 < T)] (hhT : h < T)
    (U₀ : HirotaSatsumaState L β h) :
    ‖U₀.z‖ ^ 2 ≤ (1 / h) * (‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2 +
      ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2) := by
  linarith [norm_z_sq_le_of_delay L α β h hcond T U₀,
    norm_z_end_sq_le_of_lt L α β h hcond T hhT U₀]

end DelayTransport

end Papers.arxiv_2408_15705

end
