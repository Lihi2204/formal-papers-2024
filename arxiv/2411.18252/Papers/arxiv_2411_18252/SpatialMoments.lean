module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Target Tracking: Statistics
   of Successive Successful Target Detection in Automotive Radar Networks", arXiv:2411.18252
   (v1), https://arxiv.org/abs/2411.18252. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18252.PLCPModel
public import Papers.arxiv_2411_18252.SignalDetection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Spatial Conditional Detection Probability and Moments (`arXiv:2411.18252`)

Totalized attenuation kernels, the spatial conditional detection probability on `SpatialOmega`,
consistency with the finite-interferer conditional detection probability under finite Dirac
configurations, genuine integrability of all spatial moment integrals for arbitrary path-loss
exponent $\alpha \in \mathbb{R}$, positivity/strict-unit-interval bounds and summability of the
moments, and the zero-smuggling derivation of the $l$-th conditional detection moment via the
Laplace functionals of the ego-street PPP and oriented 2D PLCP, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2411_18252

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Totalized Nonnegative Attenuation Kernels and Double-Conic Shot-Noise Test -/

private lemma measurable_egoStreetKernel (γ R α : ℝ) : Measurable (egoStreetKernel γ R α) := by
  have heq : egoStreetKernel γ R α = fun z ↦ R ^ (-2 * α) / (R ^ (-2 * α) + γ * z ^ (-α)) :=
    funext (egoStreetKernel_apply γ R α)
  rw [heq]
  exact measurable_const.div
    (measurable_const.add (measurable_const.mul (measurable_id.pow_const (-α))))

/-- Totalized 1D ego-street attenuation kernel agreeing with `egoStreetKernel γ R α z` for
$z > 0$ and defaulting to $1$ for $z \le 0$. -/
noncomputable def egoInterfKernel (γ R α z : ℝ) : ℝ :=
  if 0 < z then egoStreetKernel γ R α z else 1
theorem egoInterfKernel_def (γ R α : ℝ) :
    egoInterfKernel γ R α = fun z ↦ if 0 < z then egoStreetKernel γ R α z else 1 := by rfl
@[simp, grind =] theorem egoInterfKernel_apply (γ R α z : ℝ) :
    egoInterfKernel γ R α z = if 0 < z then egoStreetKernel γ R α z else 1 := by rfl
theorem egoInterfKernel_eq_of_pos {γ R α z : ℝ} (hz : 0 < z) :
    egoInterfKernel γ R α z = egoStreetKernel γ R α z := by simp [egoInterfKernel_apply, hz]
@[fun_prop] theorem measurable_egoInterfKernel (γ R α : ℝ) :
    Measurable (egoInterfKernel γ R α) := by
  rw [egoInterfKernel_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_egoStreetKernel γ R α) measurable_const
/-- For $\gamma \ge 0$ and $R > 0$, `egoInterfKernel γ R α z` lies in $(0, 1]$ for all $z$. -/
theorem egoInterfKernel_pos_and_le_one {γ R α : ℝ} (hγ : 0 ≤ γ) (hR : 0 < R) (z : ℝ) :
    0 < egoInterfKernel γ R α z ∧ egoInterfKernel γ R α z ≤ 1 := by
  by_cases hz : 0 < z
  · rw [egoInterfKernel_eq_of_pos hz]; exact egoStreetKernel_pos_and_le_one hγ hR hz
  · simp [egoInterfKernel_apply, hz]

/-- Totalized planar attenuation kernel agreeing with `egoStreetKernel γ R α ‖w‖` for
`‖w‖ > 0` and defaulting to `1` at `w = 0`. -/
noncomputable def spatialInterfKernel (γ R α : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < ‖w‖ then egoStreetKernel γ R α ‖w‖ else 1
theorem spatialInterfKernel_def (γ R α : ℝ) :
    spatialInterfKernel γ R α =
      fun w ↦ if 0 < ‖w‖ then egoStreetKernel γ R α ‖w‖ else 1 := by rfl
@[simp, grind =] theorem spatialInterfKernel_apply (γ R α : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    spatialInterfKernel γ R α w = if 0 < ‖w‖ then egoStreetKernel γ R α ‖w‖ else 1 := by rfl
theorem spatialInterfKernel_eq_egoInterfKernel (γ R α : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    spatialInterfKernel γ R α w = egoInterfKernel γ R α ‖w‖ := by rfl
@[fun_prop] theorem measurable_spatialInterfKernel (γ R α : ℝ) :
    Measurable (spatialInterfKernel γ R α) := by
  rw [show spatialInterfKernel γ R α = fun w ↦ egoInterfKernel γ R α ‖w‖ from rfl]
  exact (measurable_egoInterfKernel γ R α).comp continuous_norm.measurable
/-- For $\gamma \ge 0$ and $R > 0$, `spatialInterfKernel γ R α w` lies in $(0, 1]$ for all
$w \in \mathbb{R}^2$. -/
theorem spatialInterfKernel_pos_and_le_one {γ R α : ℝ} (hγ : 0 ≤ γ) (hR : 0 < R)
    (w : EuclideanSpace ℝ (Fin 2)) :
    0 < spatialInterfKernel γ R α w ∧ spatialInterfKernel γ R α w ≤ 1 :=
  egoInterfKernel_pos_and_le_one hγ hR ‖w‖

/-- Double-conic restricted shot-noise test function on marked point configurations
`(w, θ) ∈ EuclideanSpace ℝ (Fin 2) × ℝ`, vanishing outside `doubleConicRegion 0 θ Ω R`. -/
noncomputable def shotNoiseTestDC (γ R α Ω : ℝ) (l : ℕ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ≥0∞ :=
  (doubleConicRegion 0 q.2 Ω R).indicator (shotNoiseTest (spatialInterfKernel γ R α) l) q.1
theorem shotNoiseTestDC_def (γ R α Ω : ℝ) (l : ℕ) :
    shotNoiseTestDC γ R α Ω l = fun q ↦
      (doubleConicRegion 0 q.2 Ω R).indicator
        (shotNoiseTest (spatialInterfKernel γ R α) l) q.1 := by rfl
@[simp, grind =] theorem shotNoiseTestDC_apply (γ R α Ω : ℝ) (l : ℕ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    shotNoiseTestDC γ R α Ω l q =
      (doubleConicRegion 0 q.2 Ω R).indicator
        (shotNoiseTest (spatialInterfKernel γ R α) l) q.1 := by rfl
theorem shotNoiseTestDC_of_mem {γ R α Ω : ℝ} {l : ℕ} {q : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hq : q.1 ∈ doubleConicRegion 0 q.2 Ω R) :
    shotNoiseTestDC γ R α Ω l q = shotNoiseTest (spatialInterfKernel γ R α) l q.1 := by
  rw [shotNoiseTestDC_apply, Set.indicator_of_mem hq]
theorem shotNoiseTestDC_of_notMem {γ R α Ω : ℝ} {l : ℕ} {q : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hq : q.1 ∉ doubleConicRegion 0 q.2 Ω R) :
    shotNoiseTestDC γ R α Ω l q = 0 := by
  rw [shotNoiseTestDC_apply, Set.indicator_of_notMem hq]
private lemma shotNoiseTestDC_eq_indicator (γ R α Ω : ℝ) (l : ℕ) :
    shotNoiseTestDC γ R α Ω l =
      ({q : EuclideanSpace ℝ (Fin 2) × ℝ | q.1 ∈ doubleConicRegion 0 q.2 Ω R}).indicator
        (fun q ↦ shotNoiseTest (spatialInterfKernel γ R α) l q.1) := by
  let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {q | q.1 ∈ doubleConicRegion 0 q.2 Ω R}
  ext q; by_cases hq : q.1 ∈ doubleConicRegion 0 q.2 Ω R
  · rw [shotNoiseTestDC_of_mem hq]; symm; exact Set.indicator_of_mem (hq : q ∈ S) _
  · rw [shotNoiseTestDC_of_notMem hq]; symm; exact Set.indicator_of_notMem (hq : q ∉ S) _

@[fun_prop] theorem measurable_shotNoiseTestDC (γ R α Ω : ℝ) (l : ℕ) :
    Measurable (shotNoiseTestDC γ R α Ω l) := by
  rw [shotNoiseTestDC_eq_indicator]
  exact ((measurable_shotNoiseTest (measurable_spatialInterfKernel γ R α) l).comp
    measurable_fst).indicator (measurableSet_doubleConicRegion_prod 0 Ω R)
theorem shotNoiseTestDC_eq_natCast_mul (γ R α Ω : ℝ) (l : ℕ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    shotNoiseTestDC γ R α Ω l q = (l : ℝ≥0∞) * shotNoiseTestDC γ R α Ω 1 q := by
  by_cases hq : q.1 ∈ doubleConicRegion 0 q.2 Ω R
  · rw [shotNoiseTestDC_of_mem hq, shotNoiseTestDC_of_mem hq, shotNoiseTest_eq_natCast_mul]
  · rw [shotNoiseTestDC_of_notMem hq, shotNoiseTestDC_of_notMem hq, mul_zero]
theorem one_sub_expNeg_shotNoiseTestDC_eq {γ R α Ω : ℝ} (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    1 - (ENNReal.expNeg (shotNoiseTestDC γ R α Ω l q) : ℝ≥0∞) =
      (doubleConicRegion 0 q.2 Ω R).indicator
        (fun w ↦ ENNReal.ofReal (1 - spatialInterfKernel γ R α w ^ l)) q.1 := by
  by_cases hq : q.1 ∈ doubleConicRegion 0 q.2 Ω R
  · obtain ⟨hpos, hle⟩ := spatialInterfKernel_pos_and_le_one (α := α) hγ hR q.1
    rw [shotNoiseTestDC_of_mem hq, Set.indicator_of_mem hq,
      one_sub_expNeg_shotNoiseTest_eq _ l q.1 hpos hle]
  · rw [shotNoiseTestDC_of_notMem hq, Set.indicator_of_notMem hq,
      ENNReal.expNeg_zero, ENNReal.coe_one, tsub_self]

/-! ### 2. Spatial Conditional Detection Probability on `SpatialOmega` -/

/-- Spatial conditional detection probability $P_{\mathrm{d}}(\omega)$ on `SpatialOmega`,
multiplying the thermal-noise factor by the ego-street PPP and oriented double-conic PLCP
shot-noise interference products. -/
noncomputable def spatialCondDetectionProb (γ ξ_0 R α Ω : ℝ) (ω : SpatialOmega) : ℝ :=
  noiseLimitedDetectionProb γ ξ_0 R α *
    ((ENNReal.expNeg (∫⁻ z, shotNoiseTest (egoInterfKernel γ R α) 1 z ∂ω.1) : ℝ≥0∞).toReal *
      (ENNReal.expNeg (∫⁻ q, shotNoiseTestDC γ R α Ω 1 q ∂ω.2.2) : ℝ≥0∞).toReal)
theorem spatialCondDetectionProb_def (γ ξ_0 R α Ω : ℝ) :
    spatialCondDetectionProb γ ξ_0 R α Ω = fun ω ↦ noiseLimitedDetectionProb γ ξ_0 R α *
      ((ENNReal.expNeg (∫⁻ z, shotNoiseTest (egoInterfKernel γ R α) 1 z ∂ω.1) : ℝ≥0∞).toReal *
        (ENNReal.expNeg (∫⁻ q, shotNoiseTestDC γ R α Ω 1 q ∂ω.2.2) : ℝ≥0∞).toReal) := by rfl
@[simp, grind =] theorem spatialCondDetectionProb_apply (γ ξ_0 R α Ω : ℝ) (ω : SpatialOmega) :
    spatialCondDetectionProb γ ξ_0 R α Ω ω = noiseLimitedDetectionProb γ ξ_0 R α *
      ((ENNReal.expNeg (∫⁻ z, shotNoiseTest (egoInterfKernel γ R α) 1 z ∂ω.1) : ℝ≥0∞).toReal *
        (ENNReal.expNeg (∫⁻ q, shotNoiseTestDC γ R α Ω 1 q ∂ω.2.2) : ℝ≥0∞).toReal) := by rfl
@[fun_prop] theorem measurable_spatialCondDetectionProb (γ ξ_0 R α Ω : ℝ) :
    Measurable (spatialCondDetectionProb γ ξ_0 R α Ω) := by
  rw [spatialCondDetectionProb_def]
  exact measurable_const.mul
    ((ENNReal.measurable_toReal.comp ((Measure.measurable_expNeg_lintegral measurable_id
      (measurable_shotNoiseTest (measurable_egoInterfKernel γ R α) 1)).comp measurable_fst)).mul
      (ENNReal.measurable_toReal.comp ((Measure.measurable_expNeg_lintegral measurable_id
        (measurable_shotNoiseTestDC γ R α Ω 1)).comp (measurable_snd.comp measurable_snd))))

private lemma noiseLimitedDetectionProb_pos_and_le_one {γ ξ_0 R α : ℝ}
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) :
    0 < noiseLimitedDetectionProb γ ξ_0 R α ∧ noiseLimitedDetectionProb γ ξ_0 R α ≤ 1 := by
  rw [noiseLimitedDetectionProb_apply]
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ)
    (mul_pos hξ (Real.rpow_pos_of_pos hR _)).le
private lemma toReal_coe_expNeg_le_one (x : ℝ≥0∞) : (ENNReal.expNeg x : ℝ≥0∞).toReal ≤ 1 := by
  rw [ENNReal.coe_toReal]; exact_mod_cast ENNReal.expNeg_le_one x

/-- For $\gamma \ge 0$, $\xi_0 > 0$, and $R > 0$, `spatialCondDetectionProb` lies in
`[0, noiseLimitedDetectionProb γ ξ_0 R α]` and `noiseLimitedDetectionProb γ ξ_0 R α ≤ 1`. -/
theorem spatialCondDetectionProb_nonneg_and_le {γ ξ_0 R α Ω : ℝ}
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (ω : SpatialOmega) :
    0 ≤ spatialCondDetectionProb γ ξ_0 R α Ω ω ∧
      spatialCondDetectionProb γ ξ_0 R α Ω ω ≤ noiseLimitedDetectionProb γ ξ_0 R α ∧
      noiseLimitedDetectionProb γ ξ_0 R α ≤ 1 := by
  rw [spatialCondDetectionProb_apply]
  have ⟨hnp, hnle⟩ := noiseLimitedDetectionProb_pos_and_le_one (α := α) hγ hξ hR
  have hprod : (ENNReal.expNeg
      (∫⁻ z, shotNoiseTest (egoInterfKernel γ R α) 1 z ∂ω.1) : ℝ≥0∞).toReal *
      (ENNReal.expNeg (∫⁻ q, shotNoiseTestDC γ R α Ω 1 q ∂ω.2.2) : ℝ≥0∞).toReal ≤ 1 :=
    (mul_le_of_le_one_left ENNReal.toReal_nonneg (toReal_coe_expNeg_le_one _)).trans
      (toReal_coe_expNeg_le_one _)
  exact ⟨mul_nonneg hnp.le (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    mul_le_of_le_one_right hnp.le hprod, hnle⟩
theorem spatialCondDetectionProb_le_one {γ ξ_0 R α Ω : ℝ}
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (ω : SpatialOmega) :
    spatialCondDetectionProb γ ξ_0 R α Ω ω ≤ 1 :=
  let h := spatialCondDetectionProb_nonneg_and_le (α := α) (Ω := Ω) hγ hξ hR ω
  h.2.1.trans h.2.2
theorem integrable_spatialCondDetectionProb_pow {lam_L lam_v δ γ ξ_0 R α Ω : ℝ}
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (l : ℕ) :
    Integrable (fun ω ↦ spatialCondDetectionProb γ ξ_0 R α Ω ω ^ l)
      (spatialProb lam_L lam_v δ R) := by
  refine Integrable.of_mem_Icc 0 1
    ((measurable_spatialCondDetectionProb γ ξ_0 R α Ω).pow_const l).aemeasurable
    (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨h0, h1, h2⟩ := spatialCondDetectionProb_nonneg_and_le (α := α) (Ω := Ω) hγ hξ hR ω
  exact ⟨pow_nonneg h0 l, pow_le_one₀ h0 (h1.trans h2)⟩

private lemma lintegral_finset_sum_dirac {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (x : ι → X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_dirac' (x a) hf, ih,
      Finset.sum_insert ha]

/-- Under finite Dirac realizations on the ego street and inside the double-conic region,
`spatialCondDetectionProb` reduces to the finite product of `interfererLaplaceFactor` terms. -/
theorem spatialCondDetectionProb_eq_mul_prod_of_sum_dirac {ι₁ ι₂ : Type*}
    {s₁ : Finset ι₁} {s₂ : Finset ι₂} {d₁ : ι₁ → ℝ} {q₂ : ι₂ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {γ ξ_0 R α Ω : ℝ} {ω : SpatialOmega} (hγ : 0 ≤ γ) (hR : 0 < R)
    (hd₁ : ∀ i ∈ s₁, 0 < d₁ i)
    (hq₂ : ∀ j ∈ s₂, q₂ j ∈ {q : EuclideanSpace ℝ (Fin 2) × ℝ |
      q.1 ∈ doubleConicRegion 0 q.2 Ω R} ∧ 0 < ‖(q₂ j).1‖)
    (hω₁ : ω.1 = ∑ i ∈ s₁, Measure.dirac (d₁ i))
    (hω₂ : ω.2.2.restrict {q | q.1 ∈ doubleConicRegion 0 q.2 Ω R} =
      ∑ j ∈ s₂, Measure.dirac (q₂ j)) :
    spatialCondDetectionProb γ ξ_0 R α Ω ω =
      noiseLimitedDetectionProb γ ξ_0 R α *
        (∏ i ∈ s₁, interfererLaplaceFactor γ R α (d₁ i)) *
        (∏ j ∈ s₂, interfererLaplaceFactor γ R α ‖(q₂ j).1‖) := by
  have h1_prod : (ENNReal.expNeg
      (∫⁻ z, shotNoiseTest (egoInterfKernel γ R α) 1 z ∂ω.1) : ℝ≥0∞).toReal =
        ∏ i ∈ s₁, interfererLaplaceFactor γ R α (d₁ i) := by
    rw [hω₁, lintegral_finset_sum_dirac s₁ d₁
        (measurable_shotNoiseTest (measurable_egoInterfKernel γ R α) 1),
      ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    obtain ⟨hpos, hle⟩ := egoInterfKernel_pos_and_le_one (α := α) hγ hR (d₁ i)
    rw [expNeg_shotNoiseTest_eq_ofReal_pow _ 1 (d₁ i) hpos hle,
      ENNReal.toReal_ofReal (pow_nonneg hpos.le 1), pow_one,
      egoInterfKernel_eq_of_pos (hd₁ i hi), ← interfererLaplaceFactor_eq_egoStreetKernel hR]
  have h2_prod : (ENNReal.expNeg
      (∫⁻ q, shotNoiseTestDC γ R α Ω 1 q ∂ω.2.2) : ℝ≥0∞).toReal =
        ∏ j ∈ s₂, interfererLaplaceFactor γ R α ‖(q₂ j).1‖ := by
    rw [shotNoiseTestDC_eq_indicator,
      lintegral_indicator (measurableSet_doubleConicRegion_prod 0 Ω R), hω₂,
      lintegral_finset_sum_dirac s₂ q₂
        (f := fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          shotNoiseTest (spatialInterfKernel γ R α) 1 q.1) (by fun_prop),
      ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨hpos, hle⟩ := spatialInterfKernel_pos_and_le_one (α := α) hγ hR (q₂ j).1
    rw [expNeg_shotNoiseTest_eq_ofReal_pow _ 1 (q₂ j).1 hpos hle,
      ENNReal.toReal_ofReal (pow_nonneg hpos.le 1), pow_one,
      spatialInterfKernel_eq_egoInterfKernel, egoInterfKernel_eq_of_pos (hq₂ j hj).2,
      ← interfererLaplaceFactor_eq_egoStreetKernel hR]
  rw [spatialCondDetectionProb_apply, h1_prod, h2_prod, mul_assoc]

/-- Finite Dirac consistency with Lemma 2 (`condDetectionProb`): `spatialCondDetectionProb` on a
finite Dirac ego/PLCP realization equals `condDetectionProb` over the disjoint union `ι₁ ⊕ ι₂`.
-/
theorem spatialCondDetectionProb_eq_condDetectionProb_of_sum_dirac
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {s₁ : Finset ι₁} {s₂ : Finset ι₂} {d₁ : ι₁ → ℝ} {q₂ : ι₂ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {γ ξ_0 R α Ω : ℝ} {ω : SpatialOmega} (hγ : 0 ≤ γ) (hR : 0 < R)
    (hd₁ : ∀ i ∈ s₁, 0 < d₁ i)
    (hq₂ : ∀ j ∈ s₂, q₂ j ∈ {q : EuclideanSpace ℝ (Fin 2) × ℝ |
      q.1 ∈ doubleConicRegion 0 q.2 Ω R} ∧ 0 < ‖(q₂ j).1‖)
    (hω₁ : ω.1 = ∑ i ∈ s₁, Measure.dirac (d₁ i))
    (hω₂ : ω.2.2.restrict {q | q.1 ∈ doubleConicRegion 0 q.2 Ω R} =
      ∑ j ∈ s₂, Measure.dirac (q₂ j)) :
    spatialCondDetectionProb γ ξ_0 R α Ω ω =
      condDetectionProb
        (s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s₂.map ⟨Sum.inr, Sum.inr_injective⟩)
        γ ξ_0 R α (Sum.elim d₁ (fun j ↦ ‖(q₂ j).1‖)) := by
  rw [spatialCondDetectionProb_eq_mul_prod_of_sum_dirac hγ hR hd₁ hq₂ hω₁ hω₂]
  have hdisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  rw [condDetectionProb_eq_noiseLimited_mul_interferenceDominated,
    interferenceDominatedDetectionProb_apply, Finset.prod_union hdisj,
    Finset.prod_map, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, mul_assoc]

/-! ### 3. True Spatial Moment Factors and Integrability for All $\alpha \in \mathbb{R}$ -/

/-- Exact 1D ego-street $l$-th moment factor on $(0, R]$. -/
noncomputable def trueEgoStreetMomentFactor (lam_v δ γ R α : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-lam_v * δ * ∫ z in Set.Ioc 0 R, (1 - egoStreetKernel γ R α z ^ l))
theorem trueEgoStreetMomentFactor_def (lam_v δ γ R α : ℝ) :
    trueEgoStreetMomentFactor lam_v δ γ R α = fun l ↦
      Real.exp (-lam_v * δ * ∫ z in Set.Ioc 0 R, (1 - egoStreetKernel γ R α z ^ l)) := by rfl
@[simp, grind =] theorem trueEgoStreetMomentFactor_apply (lam_v δ γ R α : ℝ) (l : ℕ) :
    trueEgoStreetMomentFactor lam_v δ γ R α l =
      Real.exp (-lam_v * δ * ∫ z in Set.Ioc 0 R, (1 - egoStreetKernel γ R α z ^ l)) := by rfl

/-- Inner line integral along a street parameterized by $(\theta, r)$ restricted to
`doubleConicRegion 0 θ Ω R`. -/
noncomputable def truePlcpLineInnerInt (γ R α Ω θ r : ℝ) (l : ℕ) : ℝ :=
  ∫ v : ℝ, (doubleConicRegion 0 θ Ω R).indicator
    (fun w ↦ 1 - spatialInterfKernel γ R α w ^ l) (planarLineParam θ r v)
theorem truePlcpLineInnerInt_def (γ R α Ω θ r : ℝ) :
    truePlcpLineInnerInt γ R α Ω θ r = fun l ↦
      ∫ v : ℝ, (doubleConicRegion 0 θ Ω R).indicator
        (fun w ↦ 1 - spatialInterfKernel γ R α w ^ l) (planarLineParam θ r v) := by rfl
@[simp, grind =] theorem truePlcpLineInnerInt_apply (γ R α Ω θ r : ℝ) (l : ℕ) :
    truePlcpLineInnerInt γ R α Ω θ r l =
      ∫ v : ℝ, (doubleConicRegion 0 θ Ω R).indicator
        (fun w ↦ 1 - spatialInterfKernel γ R α w ^ l) (planarLineParam θ r v) := by rfl

/-- Exact 2D oriented PLCP $l$-th moment factor over $(\theta, r) \in [0, 2\pi) \times (0, R]$. -/
noncomputable def truePlcpStreetMomentFactor (lam_L lam_v δ γ R α Ω : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-lam_L * ∫ θ in Set.Ico 0 (2 * Real.pi),
    ∫ r in Set.Ioc 0 R, (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l)))
theorem truePlcpStreetMomentFactor_def (lam_L lam_v δ γ R α Ω : ℝ) :
    truePlcpStreetMomentFactor lam_L lam_v δ γ R α Ω = fun l ↦ Real.exp (-lam_L *
      ∫ θ in Set.Ico 0 (2 * Real.pi), ∫ r in Set.Ioc 0 R,
        (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l))) := by rfl
@[simp, grind =] theorem truePlcpStreetMomentFactor_apply (lam_L lam_v δ γ R α Ω : ℝ) (l : ℕ) :
    truePlcpStreetMomentFactor lam_L lam_v δ γ R α Ω l = Real.exp (-lam_L *
      ∫ θ in Set.Ico 0 (2 * Real.pi), ∫ r in Set.Ioc 0 R,
        (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l))) := by rfl

/-- Exact $l$-th moment $\zeta(l) = \mathbb{E}[P_{\mathrm{d}}^l]$ derived from the spatial
model on `SpatialOmega`. -/
noncomputable def trueCondDetectionMoment (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (l : ℕ) : ℝ :=
  noiseMomentFactor γ ξ_0 R α l * trueEgoStreetMomentFactor lam_v δ γ R α l *
    truePlcpStreetMomentFactor lam_L lam_v δ γ R α Ω l
theorem trueCondDetectionMoment_def (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) :
    trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω = fun l ↦ noiseMomentFactor γ ξ_0 R α l *
      trueEgoStreetMomentFactor lam_v δ γ R α l *
      truePlcpStreetMomentFactor lam_L lam_v δ γ R α Ω l := by rfl
@[simp, grind =] theorem trueCondDetectionMoment_apply (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (l : ℕ) :
    trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l = noiseMomentFactor γ ξ_0 R α l *
      trueEgoStreetMomentFactor lam_v δ γ R α l *
      truePlcpStreetMomentFactor lam_L lam_v δ γ R α Ω l := by rfl

private lemma isFiniteMeasure_volume_Ioc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
private lemma isFiniteMeasure_volume_Ico (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ico a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma one_sub_egoStreetKernel_pow_mem_Icc {γ R α z : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 < R) (hz : 0 < z) (l : ℕ) :
    1 - egoStreetKernel γ R α z ^ l ∈ Set.Icc 0 1 := by
  obtain ⟨hpos, hle⟩ := egoStreetKernel_pos_and_le_one (α := α) hγ hR hz
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hpos.le hle), sub_le_self _ (pow_nonneg hpos.le l)⟩

/-- The ego-street integrand `1 - egoStreetKernel γ R α z ^ l` is `IntegrableOn` `(0, R]` for
every real path-loss exponent $\alpha \in \mathbb{R}$. -/
theorem integrableOn_one_sub_egoStreetKernel_pow {γ R : ℝ} (α : ℝ)
    (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    IntegrableOn (fun z ↦ 1 - egoStreetKernel γ R α z ^ l) (Set.Ioc 0 R) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 R)) := isFiniteMeasure_volume_Ioc 0 R
  exact Integrable.of_mem_Icc 0 1
    (measurable_const.sub ((measurable_egoStreetKernel γ R α).pow_const l)).aemeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦
      one_sub_egoStreetKernel_pow_mem_Icc hγ hR hz.1 l)

private lemma mem_Icc_of_planarLineParam_mem_doubleConicRegion {θ r v Ω R : ℝ}
    (hR : 0 ≤ R) (hmem : planarLineParam θ r v ∈ doubleConicRegion 0 θ Ω R) :
    v ∈ Set.Icc (-R) R := by
  have hsq : r ^ 2 + v ^ 2 ≤ R ^ 2 := by
    rw [← norm_sq_planarLineParam θ r v]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_mem_doubleConicRegion_zero hmem) 2
  have hv_sq : v ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg r]
  rw [sq_le_sq, abs_of_nonneg hR] at hv_sq; exact abs_le.mp hv_sq

private lemma notMem_doubleConicRegion_of_lt {θ r v Ω R : ℝ} (hr : R < r) :
    planarLineParam θ r v ∉ doubleConicRegion 0 θ Ω R := by
  intro hmem
  have hnorm : ‖planarLineParam θ r v‖ ≤ R := norm_le_of_mem_doubleConicRegion_zero hmem
  have hsq : r ^ 2 + v ^ 2 ≤ R ^ 2 := by
    rw [← norm_sq_planarLineParam θ r v]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hR_nn : 0 ≤ R := (norm_nonneg (planarLineParam θ r v)).trans hnorm
  nlinarith [sq_nonneg v]

private lemma measurable_plcpInnerIntegrand (γ R α Ω : ℝ) (l : ℕ) :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦ (doubleConicRegion 0 q.1.1 Ω R).indicator
      (fun w ↦ 1 - spatialInterfKernel γ R α w ^ l) (planarLineParam q.1.1 q.1.2 q.2) := by
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {q | planarLineParam q.1.1 q.1.2 q.2 ∈ doubleConicRegion 0 q.1.1 Ω R}
  have hmap : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (planarLineParam q.1.1 q.1.2 q.2, q.1.1) :=
    (measurable_planarLineParam.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).prodMk
      (measurable_fst.comp measurable_fst)
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ (doubleConicRegion 0 q.1.1 Ω R).indicator
      (fun w ↦ 1 - spatialInterfKernel γ R α w ^ l) (planarLineParam q.1.1 q.1.2 q.2)) =
      S.indicator (fun q ↦ 1 -
        spatialInterfKernel γ R α (planarLineParam q.1.1 q.1.2 q.2) ^ l) := by
    ext q; by_cases hq : planarLineParam q.1.1 q.1.2 q.2 ∈ doubleConicRegion 0 q.1.1 Ω R
    · have hqS : q ∈ S := hq
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem hqS]
    · have hqS : q ∉ S := hq
      rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hqS]
  rw [heq]
  exact (measurable_const.sub (((measurable_spatialInterfKernel γ R α).comp
    (measurable_fst.comp hmap)).pow_const l)).indicator
    ((measurableSet_doubleConicRegion_prod 0 Ω R).preimage hmap)

private lemma plcpInnerIntegrand_bounds {γ R α Ω θ r v : ℝ} (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    0 ≤ (doubleConicRegion 0 θ Ω R).indicator
        (fun w ↦ 1 - spatialInterfKernel γ R α w ^ l) (planarLineParam θ r v) ∧
      (doubleConicRegion 0 θ Ω R).indicator
        (fun w ↦ 1 - spatialInterfKernel γ R α w ^ l) (planarLineParam θ r v) ≤
        (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) v := by
  by_cases hmem : planarLineParam θ r v ∈ doubleConicRegion 0 θ Ω R
  · obtain ⟨hpos, hle⟩ := spatialInterfKernel_pos_and_le_one (α := α) hγ hR (planarLineParam θ r v)
    rw [Set.indicator_of_mem hmem,
      Set.indicator_of_mem (mem_Icc_of_planarLineParam_mem_doubleConicRegion hR.le hmem)]
    exact ⟨sub_nonneg.mpr (pow_le_one₀ hpos.le hle), sub_le_self _ (pow_nonneg hpos.le l)⟩
  · rw [Set.indicator_of_notMem hmem]
    exact ⟨le_rfl, Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v⟩

private lemma integrable_Icc_indicator_one (R : ℝ) :
    Integrable ((Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ))) :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

/-- For every $(\theta, r) \in \mathbb{R}^2$ and every $\alpha \in \mathbb{R}$, the inner PLCP
line integrand is `Integrable` on $\mathbb{R}$. -/
theorem integrable_truePlcpLineInnerInt_integrand {γ R : ℝ} (α Ω θ r : ℝ)
    (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    Integrable fun v : ℝ ↦ (doubleConicRegion 0 θ Ω R).indicator
      (fun w ↦ 1 - spatialInterfKernel γ R α w ^ l) (planarLineParam θ r v) := by
  have hm := (measurable_plcpInnerIntegrand γ R α Ω l).comp
    (Measurable.prodMk (f := fun _ : ℝ ↦ (θ, r)) measurable_const measurable_id)
  refine (integrable_Icc_indicator_one R).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (plcpInnerIntegrand_bounds (α := α) hγ hR l).1]
  exact (plcpInnerIntegrand_bounds hγ hR l).2

theorem truePlcpLineInnerInt_nonneg {γ R : ℝ} (α Ω θ r : ℝ)
    (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) : 0 ≤ truePlcpLineInnerInt γ R α Ω θ r l := by
  rw [truePlcpLineInnerInt_apply]
  exact integral_nonneg fun v ↦ (plcpInnerIntegrand_bounds hγ hR l).1

theorem truePlcpLineInnerInt_le {γ R : ℝ} (α Ω θ r : ℝ)
    (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) : truePlcpLineInnerInt γ R α Ω θ r l ≤ 2 * R := by
  rw [truePlcpLineInnerInt_apply]
  refine (integral_mono (integrable_truePlcpLineInnerInt_integrand α Ω θ r hγ hR l)
    (integrable_Icc_indicator_one R) fun v ↦ (plcpInnerIntegrand_bounds hγ hR l).2).trans_eq ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem truePlcpLineInnerInt_eq_zero_of_lt {γ R : ℝ} (α Ω θ r : ℝ)
    (hr : R < r) (l : ℕ) : truePlcpLineInnerInt γ R α Ω θ r l = 0 := by
  rw [truePlcpLineInnerInt_apply]
  simp [Set.indicator_of_notMem (notMem_doubleConicRegion_of_lt hr)]

@[fun_prop] theorem measurable_truePlcpLineInnerInt (γ R α Ω : ℝ) (l : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ truePlcpLineInnerInt γ R α Ω p.1 p.2 l :=
  (measurable_plcpInnerIntegrand γ R α Ω l).stronglyMeasurable.integral_prod_right'.measurable

private lemma one_sub_exp_inner_mem_Icc {lam_v δ γ R : ℝ} (α Ω θ r : ℝ)
    (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l) ∈ Set.Icc 0 1 := by
  have hinner := truePlcpLineInnerInt_nonneg α Ω θ r hγ hR l
  have hexp_le : Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hδ hlamv]
  exact ⟨sub_nonneg.mpr hexp_le, sub_le_self _ (Real.exp_pos _).le⟩

/-- The radial PLCP integrand `1 - exp(-δ * lam_v * truePlcpLineInnerInt ...)` is `IntegrableOn`
`(0, R]` for every $\theta \in \mathbb{R}$ and every $\alpha \in \mathbb{R}$. -/
theorem integrableOn_truePlcpStreet_inner {lam_v δ γ R : ℝ} (α Ω θ : ℝ)
    (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    IntegrableOn (fun r ↦ 1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l))
      (Set.Ioc 0 R) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 R)) := isFiniteMeasure_volume_Ioc 0 R
  have hm : Measurable fun r ↦ 1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l) :=
    measurable_const.sub ((measurable_const.mul ((measurable_truePlcpLineInnerInt γ R α Ω l).comp
      (Measurable.prodMk (f := fun _ : ℝ ↦ θ) measurable_const measurable_id))).exp)
  exact Integrable.of_mem_Icc 0 1 hm.aemeasurable
    (ae_of_all _ fun r ↦ one_sub_exp_inner_mem_Icc α Ω θ r hlamv hδ hγ hR l)

/-- The angular outer PLCP integrand is `IntegrableOn` `[0, 2π)` for all $\alpha \in \mathbb{R}$. -/
theorem integrableOn_truePlcpStreet_outer {lam_v δ γ R : ℝ} (α Ω : ℝ)
    (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    IntegrableOn (fun θ ↦ ∫ r in Set.Ioc 0 R,
      (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l)))
      (Set.Ico 0 (2 * Real.pi)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico 0 (2 * Real.pi))) :=
    isFiniteMeasure_volume_Ico 0 (2 * Real.pi)
  have hm_outer : Measurable fun θ ↦ ∫ r in Set.Ioc 0 R,
      (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l)) :=
    ((measurable_const.sub ((measurable_const.mul
      (measurable_truePlcpLineInnerInt γ R α Ω l)).exp)).stronglyMeasurable.integral_prod_right'
      ).measurable
  refine Integrable.of_mem_Icc 0 R hm_outer.aemeasurable (ae_of_all _ fun θ ↦ ⟨
    setIntegral_nonneg measurableSet_Ioc fun r _ ↦
      (one_sub_exp_inner_mem_Icc α Ω θ r hlamv hδ hγ hR l).1,
    (setIntegral_mono_on (integrableOn_truePlcpStreet_inner α Ω θ hlamv hδ hγ hR l)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun r _ ↦ (one_sub_exp_inner_mem_Icc α Ω θ r hlamv hδ hγ hR l).2).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hR.le, sub_zero])⟩)

/-! ### 4. Positivity, Bounds, and Summability of True Spatial Moments -/

theorem trueEgoStreetMomentFactor_zero (lam_v δ γ R α : ℝ) :
    trueEgoStreetMomentFactor lam_v δ γ R α 0 = 1 := by simp [trueEgoStreetMomentFactor_apply]
theorem trueEgoStreetMomentFactor_pos_and_le_one {lam_v δ γ R α : ℝ}
    (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    0 < trueEgoStreetMomentFactor lam_v δ γ R α l ∧
      trueEgoStreetMomentFactor lam_v δ γ R α l ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [trueEgoStreetMomentFactor_apply, Real.exp_le_one_iff]
  have hint_nn : 0 ≤ ∫ z in Set.Ioc 0 R, (1 - egoStreetKernel γ R α z ^ l) :=
    setIntegral_nonneg measurableSet_Ioc fun z hz ↦
      (one_sub_egoStreetKernel_pow_mem_Icc hγ hR hz.1 l).1
  nlinarith [mul_nonneg hlamv hδ]
theorem trueEgoStreetMomentFactor_le_one {lam_v δ γ R α : ℝ}
    (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    trueEgoStreetMomentFactor lam_v δ γ R α l ≤ 1 :=
  (trueEgoStreetMomentFactor_pos_and_le_one hlamv hδ hγ hR l).2

theorem truePlcpStreetMomentFactor_zero (lam_L lam_v δ γ R α Ω : ℝ) :
    truePlcpStreetMomentFactor lam_L lam_v δ γ R α Ω 0 = 1 := by
  simp [truePlcpStreetMomentFactor_apply, truePlcpLineInnerInt_apply]
theorem truePlcpStreetMomentFactor_pos_and_le_one {lam_L lam_v δ γ R α Ω : ℝ}
    (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    0 < truePlcpStreetMomentFactor lam_L lam_v δ γ R α Ω l ∧
      truePlcpStreetMomentFactor lam_L lam_v δ γ R α Ω l ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [truePlcpStreetMomentFactor_apply, Real.exp_le_one_iff]
  have hint_nn : 0 ≤ ∫ θ in Set.Ico 0 (2 * Real.pi),
      ∫ r in Set.Ioc 0 R, (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l)) :=
    setIntegral_nonneg measurableSet_Ico fun θ _ ↦ setIntegral_nonneg measurableSet_Ioc fun r _ ↦
      (one_sub_exp_inner_mem_Icc α Ω θ r hlamv hδ hγ hR l).1
  nlinarith
theorem truePlcpStreetMomentFactor_le_one {lam_L lam_v δ γ R α Ω : ℝ}
    (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    truePlcpStreetMomentFactor lam_L lam_v δ γ R α Ω l ≤ 1 :=
  (truePlcpStreetMomentFactor_pos_and_le_one hlamL hlamv hδ hγ hR l).2

theorem trueCondDetectionMoment_zero (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) :
    trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω 0 = 1 := by
  rw [trueCondDetectionMoment_apply, noiseMomentFactor_zero, trueEgoStreetMomentFactor_zero,
    truePlcpStreetMomentFactor_zero, one_mul, mul_one]
theorem trueCondDetectionMoment_pos_and_le_one {lam_L lam_v δ γ ξ_0 R α Ω : ℝ}
    (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hξ : 0 < ξ_0) (hR : 0 < R) (l : ℕ) :
    0 < trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l ∧
      trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l ≤ 1 := by
  rw [trueCondDetectionMoment_apply]
  have hn := noiseMomentFactor_pos_and_le_one (α := α) hγ hξ hR l
  have he := trueEgoStreetMomentFactor_pos_and_le_one (α := α) hlamv hδ hγ hR l
  have hp := truePlcpStreetMomentFactor_pos_and_le_one (α := α) (Ω := Ω) hlamL hlamv hδ hγ hR l
  exact ⟨mul_pos (mul_pos hn.1 he.1) hp.1,
    (mul_le_of_le_one_right (mul_nonneg hn.1.le he.1.le) hp.2).trans
      ((mul_le_of_le_one_right hn.1.le he.2).trans hn.2)⟩
theorem trueCondDetectionMoment_le_pow {lam_L lam_v δ γ ξ_0 R α Ω : ℝ}
    (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hξ : 0 < ξ_0) (hR : 0 < R) (l : ℕ) :
    trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l ≤
      (noiseLimitedDetectionProb γ ξ_0 R α) ^ l := by
  rw [trueCondDetectionMoment_apply, ← noiseMomentFactor_eq_pow]
  have hn := (noiseMomentFactor_pos_and_le_one (α := α) hγ hξ hR l).1
  have he := trueEgoStreetMomentFactor_pos_and_le_one (α := α) hlamv hδ hγ hR l
  exact (mul_le_of_le_one_right (mul_nonneg hn.le he.1.le)
    (truePlcpStreetMomentFactor_le_one hlamL hlamv hδ hγ hR l)).trans
    (mul_le_of_le_one_right hn.le he.2)
theorem trueCondDetectionMoment_le_one {lam_L lam_v δ γ ξ_0 R α Ω : ℝ}
    (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hξ : 0 < ξ_0) (hR : 0 < R) (l : ℕ) :
    trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l ≤ 1 :=
  (trueCondDetectionMoment_le_pow hlamL hlamv hδ hγ hξ hR l).trans
    ((noiseMomentFactor_eq_pow γ ξ_0 R α l).symm ▸ noiseMomentFactor_le_one hγ hξ hR l)

private lemma noiseLimitedDetectionProb_lt_one {γ ξ_0 R α : ℝ}
    (hγ : 0 < γ) (hξ : 0 < ξ_0) (hR : 0 < R) : noiseLimitedDetectionProb γ ξ_0 R α < 1 := by
  rw [noiseLimitedDetectionProb_apply, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hγ) (mul_pos hξ (Real.rpow_pos_of_pos hR _))
theorem trueCondDetectionMoment_lt_one {lam_L lam_v δ γ ξ_0 R α Ω : ℝ}
    (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hξ : 0 < ξ_0) (hR : 0 < R) {l : ℕ} (hl : 1 ≤ l) :
    trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l < 1 :=
  (trueCondDetectionMoment_le_pow hlamL hlamv hδ hγ.le hξ hR l).trans_lt
    (pow_lt_one₀ (noiseLimitedDetectionProb_pos_and_le_one (α := α) hγ.le hξ hR).1.le
      (noiseLimitedDetectionProb_lt_one hγ hξ hR) (by omega))
theorem summable_trueCondDetectionMoment {lam_L lam_v δ γ ξ_0 R α Ω : ℝ}
    (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hξ : 0 < ξ_0) (hR : 0 < R) :
    Summable (trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω) :=
  Summable.of_nonneg_of_le
    (fun l ↦ (trueCondDetectionMoment_pos_and_le_one hlamL hlamv hδ hγ.le hξ hR l).1.le)
    (fun l ↦ trueCondDetectionMoment_le_pow hlamL hlamv hδ hγ.le hξ hR l)
    (summable_geometric_of_lt_one
      (noiseLimitedDetectionProb_pos_and_le_one (α := α) hγ.le hξ hR).1.le
      (noiseLimitedDetectionProb_lt_one hγ hξ hR))

/-! ### 5. Zero-Smuggling Derivation of Lemma 3 -/

private lemma coe_expNeg_ofReal {c : ℝ} (hc : 0 ≤ c) :
    (ENNReal.expNeg (ENNReal.ofReal c) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-c)) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hc, ENNReal.expNeg_coe,
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_pos _).le]
private lemma toReal_coe_expNeg_ofReal {c : ℝ} (hc : 0 ≤ c) :
    (ENNReal.expNeg (ENNReal.ofReal c) : ℝ≥0∞).toReal = Real.exp (-c) := by
  rw [coe_expNeg_ofReal hc, ENNReal.toReal_ofReal (Real.exp_pos _).le]
private lemma one_sub_coe_expNeg_ofReal {c : ℝ} (hc : 0 ≤ c) :
    1 - (ENNReal.expNeg (ENNReal.ofReal c) : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-c)) := by
  rw [coe_expNeg_ofReal hc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]

private lemma integral_egoFactor_pow_eq {lam_v δ γ R α : ℝ}
    (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    (∫ ω_ego, (ENNReal.expNeg
        (∫⁻ z, shotNoiseTest (egoInterfKernel γ R α) l z ∂ω_ego) : ℝ≥0∞).toReal
        ∂egoPPPMeasure lam_v δ R) = trueEgoStreetMomentFactor lam_v δ γ R α l := by
  have hm := measurable_shotNoiseTest (measurable_egoInterfKernel γ R α) l
  have hF_meas : Measurable fun ω_ego : Measure ℝ ↦
      (ENNReal.expNeg (∫⁻ z, shotNoiseTest (egoInterfKernel γ R α) l z ∂ω_ego) : ℝ≥0∞) :=
    Measure.measurable_expNeg_lintegral measurable_id hm
  have hlpf : (∫⁻ ω_ego, (ENNReal.expNeg (∫⁻ z, shotNoiseTest (egoInterfKernel γ R α) l z
        ∂ω_ego) : ℝ≥0∞) ∂egoPPPMeasure lam_v δ R) =
      (egoPPPMeasure lam_v δ R).laplaceFunctional id (shotNoiseTest (egoInterfKernel γ R α) l) := by
    rw [Measure.laplaceFunctional_def]; rfl
  rw [integral_toReal hF_meas.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top), hlpf,
    laplaceFunctional_egoPPPMeasure lam_v δ R hm]
  have hcongr : (∫⁻ z in Set.Ioc 0 R, 1 - (ENNReal.expNeg
        (shotNoiseTest (egoInterfKernel γ R α) l z) : ℝ≥0∞)) =
      ∫⁻ z in Set.Ioc 0 R, ENNReal.ofReal (1 - egoStreetKernel γ R α z ^ l) :=
    setLIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by
      obtain ⟨hpos, hle⟩ := egoInterfKernel_pos_and_le_one (α := α) hγ hR z
      rw [one_sub_expNeg_shotNoiseTest_eq _ l z hpos hle, egoInterfKernel_eq_of_pos hz.1]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_one_sub_egoStreetKernel_pow α hγ hR l)
      ((ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦
        (one_sub_egoStreetKernel_pow_mem_Icc hγ hR hz.1 l).1),
    ← ENNReal.ofReal_mul (mul_nonneg hδ hlamv),
    toReal_coe_expNeg_ofReal (mul_nonneg (mul_nonneg hδ hlamv)
      (setIntegral_nonneg measurableSet_Ioc fun z hz ↦
        (one_sub_egoStreetKernel_pow_mem_Icc hγ hR hz.1 l).1)),
    trueEgoStreetMomentFactor_apply]
  congr 1; ring

private lemma lintegral_one_sub_shotNoiseTestDC_line {γ R α Ω θ r : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    (∫⁻ v : ℝ, 1 - (ENNReal.expNeg
        (shotNoiseTestDC γ R α Ω l (planarLineParam θ r v, θ)) : ℝ≥0∞)) =
      ENNReal.ofReal (truePlcpLineInnerInt γ R α Ω θ r l) := by
  have hpt (v : ℝ) : 1 - (ENNReal.expNeg
      (shotNoiseTestDC γ R α Ω l (planarLineParam θ r v, θ)) : ℝ≥0∞) =
      ENNReal.ofReal ((doubleConicRegion 0 θ Ω R).indicator
        (fun w ↦ 1 - spatialInterfKernel γ R α w ^ l) (planarLineParam θ r v)) := by
    rw [one_sub_expNeg_shotNoiseTestDC_eq hγ hR l]
    by_cases hmem : planarLineParam θ r v ∈ doubleConicRegion 0 θ Ω R
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, ENNReal.ofReal_zero]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_truePlcpLineInnerInt_integrand α Ω θ r hγ hR l)
      (ae_of_all _ fun v ↦ (plcpInnerIntegrand_bounds hγ hR l).1),
    truePlcpLineInnerInt_apply]

private lemma integral_plcpFactor_pow_eq {lam_L lam_v δ γ R α Ω : ℝ}
    (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    (∫ ω_plcp, (ENNReal.expNeg (∫⁻ q, shotNoiseTestDC γ R α Ω l q ∂ω_plcp.2) : ℝ≥0∞).toReal
        ∂spatialPLCPMeasure lam_L (δ * lam_v)) =
      truePlcpStreetMomentFactor lam_L lam_v δ γ R α Ω l := by
  have hm := measurable_shotNoiseTestDC γ R α Ω l
  have hF_meas : Measurable fun ω_plcp : Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      (ENNReal.expNeg (∫⁻ q, shotNoiseTestDC γ R α Ω l q ∂ω_plcp.2) : ℝ≥0∞) :=
    (Measure.measurable_expNeg_lintegral measurable_id hm).comp measurable_snd
  rw [integral_toReal hF_meas.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top),
    ← Measure.laplaceFunctional_def (spatialPLCPMeasure lam_L (δ * lam_v)) Prod.snd
      (shotNoiseTestDC γ R α Ω l),
    laplaceFunctional_spatialPLCPMeasure lam_L (δ * lam_v) hm]
  have hinner_r (θ : ℝ) : (∫⁻ r in Set.Ioi 0, 1 - (ENNReal.expNeg (ENNReal.ofReal (δ * lam_v) *
      ∫⁻ v : ℝ, 1 - (ENNReal.expNeg
        (shotNoiseTestDC γ R α Ω l (planarLineParam θ r v, θ)) : ℝ≥0∞)) : ℝ≥0∞)) =
      ENNReal.ofReal (∫ r in Set.Ioc 0 R,
        (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l))) := by
    have hpt (r : ℝ) : 1 - (ENNReal.expNeg (ENNReal.ofReal (δ * lam_v) *
        ∫⁻ v : ℝ, 1 - (ENNReal.expNeg
          (shotNoiseTestDC γ R α Ω l (planarLineParam θ r v, θ)) : ℝ≥0∞)) : ℝ≥0∞) =
        ENNReal.ofReal (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l)) := by
      rw [lintegral_one_sub_shotNoiseTestDC_line hγ hR l,
        ← ENNReal.ofReal_mul (mul_nonneg hδ hlamv),
        one_sub_coe_expNeg_ofReal
          (mul_nonneg (mul_nonneg hδ hlamv) (truePlcpLineInnerInt_nonneg α Ω θ r hγ hR l))]
      congr 2; ring
    simp_rw [hpt]
    have htrunc : (∫⁻ r in Set.Ioi 0,
        ENNReal.ofReal (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l))) =
        ∫⁻ r in Set.Ioc 0 R,
          ENNReal.ofReal (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Set.Ioc 0 R
      · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr.1]
      · rw [Set.indicator_of_notMem hr]; by_cases hr0 : (0 : ℝ) < r
        · rw [Set.indicator_of_mem hr0, truePlcpLineInnerInt_eq_zero_of_lt α Ω θ r
            (lt_of_not_ge fun hle ↦ hr ⟨hr0, hle⟩) l, mul_zero, Real.exp_zero, sub_self,
            ENNReal.ofReal_zero]
        · rw [Set.indicator_of_notMem hr0]
    rw [htrunc, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_truePlcpStreet_inner α Ω θ hlamv hδ hγ hR l)
      (ae_of_all _ fun r ↦ (one_sub_exp_inner_mem_Icc α Ω θ r hlamv hδ hγ hR l).1)]
  simp_rw [hinner_r]
  have houter_nn : ∀ θ : ℝ, 0 ≤ ∫ r in Set.Ioc 0 R,
      (1 - Real.exp (-δ * lam_v * truePlcpLineInnerInt γ R α Ω θ r l)) := fun θ ↦
    setIntegral_nonneg measurableSet_Ioc fun r _ ↦
      (one_sub_exp_inner_mem_Icc α Ω θ r hlamv hδ hγ hR l).1
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_truePlcpStreet_outer α Ω hlamv hδ hγ hR l) (ae_of_all _ houter_nn),
    ← ENNReal.ofReal_mul hlamL, toReal_coe_expNeg_ofReal (mul_nonneg hlamL
      (setIntegral_nonneg measurableSet_Ico fun θ _ ↦ houter_nn θ)),
    truePlcpStreetMomentFactor_apply]
  congr 1; ring

/-- Zero-smuggling Lemma 3 derivation: the $l$-th spatial moment of `spatialCondDetectionProb`
under `spatialProb lam_L lam_v δ R` equals `trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l`
for all real path-loss exponents $\alpha \in \mathbb{R}$. -/
theorem integral_spatialCondDetectionProb_pow_eq
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (l : ℕ) :
    (∫ ω, spatialCondDetectionProb γ ξ_0 R α Ω ω ^ l ∂spatialProb lam_L lam_v δ R) =
      trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l := by
  let g_ego := fun ω_ego : Measure ℝ ↦
    (ENNReal.expNeg (∫⁻ z, shotNoiseTest (egoInterfKernel γ R α) l z ∂ω_ego) : ℝ≥0∞).toReal
  let g_plcp := fun ω_plcp : Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
    (ENNReal.expNeg (∫⁻ q, shotNoiseTestDC γ R α Ω l q ∂ω_plcp.2) : ℝ≥0∞).toReal
  have hpow : ∀ ω : SpatialOmega, spatialCondDetectionProb γ ξ_0 R α Ω ω ^ l =
      noiseMomentFactor γ ξ_0 R α l * (g_ego ω.1 * g_plcp ω.2) := by
    intro ω; rw [spatialCondDetectionProb_apply, mul_pow, mul_pow, noiseMomentFactor_eq_pow]
    congr 1; congr 1
    · rw [← ENNReal.toReal_pow, ← ENNReal.coe_pow, ← ENNReal.expNeg_mul_natCast, mul_comm,
        ← lintegral_const_mul _ (measurable_shotNoiseTest (measurable_egoInterfKernel γ R α) 1),
        lintegral_congr fun z ↦ (shotNoiseTest_eq_natCast_mul _ l z).symm]
    · rw [← ENNReal.toReal_pow, ← ENNReal.coe_pow, ← ENNReal.expNeg_mul_natCast, mul_comm,
        ← lintegral_const_mul _ (measurable_shotNoiseTestDC γ R α Ω 1),
        lintegral_congr fun q ↦ (shotNoiseTestDC_eq_natCast_mul γ R α Ω l q).symm]
  have hint := integrable_spatialCondDetectionProb_pow (lam_L := lam_L) (lam_v := lam_v)
    (δ := δ) (α := α) (Ω := Ω) hγ hξ hR l
  simp_rw [hpow] at hint ⊢
  rw [spatialProb_def] at hint ⊢
  rw [MeasureTheory.integral_prod _ hint]
  simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  rw [integral_egoFactor_pow_eq hlamv hδ hγ hR l,
    integral_plcpFactor_pow_eq hlamL hlamv hδ hγ hR l, trueCondDetectionMoment_apply, mul_assoc]

/-- Specialization of `integral_spatialCondDetectionProb_pow_eq` to $l = 1$. -/
theorem integral_spatialCondDetectionProb_eq_trueCondDetectionMoment_one
    {lam_L lam_v δ γ ξ_0 R α Ω : ℝ} (hlamL : 0 ≤ lam_L) (hlamv : 0 ≤ lam_v)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) :
    (∫ ω, spatialCondDetectionProb γ ξ_0 R α Ω ω ∂spatialProb lam_L lam_v δ R) =
      trueCondDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω 1 := by
  simpa only [pow_one] using
    integral_spatialCondDetectionProb_pow_eq (α := α) (Ω := Ω) hlamL hlamv hδ hγ hξ hR 1

end Papers.arxiv_2411_18252

end
