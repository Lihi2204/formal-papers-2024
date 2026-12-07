module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Obuchi, Toshiyuki Tanaka, "When
   resampling/reweighting improves feature learning in imbalanced classification?: A toy-model
   study", arXiv:2409.05598 (v2), https://arxiv.org/abs/2409.05598v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05598.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Zero-Temperature Limit and Equations of State for `arxiv-2409.05598`

Rigorous zero-temperature limits `β → ∞`: convergence of the finite-size free energy `φ` to
`H_min / N` on the sphere (`tendsto_freeEnergy_atTop`, §2.3), the `β → ∞` scaling limit of the
replica-symmetric (RS) free energy functional (Eqs. 29–33), saddle-point existence/uniqueness/
stationarity (Eq. 35), derivation of the Equations of State (EOS, Eqs. 34a–34d and repaired
Eq. 34e) from stationarity of `rsZeroTempFunctional`, a closed-form counterexample
(`printed_eq34e_disproof`) refuting the literal printed Eq. (34e) (`IsPrintedEq34e`, where `σ_y^2`
appears in place of `χ⁻¹`, equivalently `IsEOSSolution.chitilde_eq`; see `README.md`), and the
`γ → ∞` limit of the smoothed zero-one loss (Eq. 36).

## Source correspondence

- `paper_ver1_submitarXiv_finalver_20250423.tex`: Section 2.3 (lines 337–356, Eqs. 10–11) and
  Section 3.2 (lines 650–792, Eqs. 28–36).
-/

public section

namespace Papers.arxiv_2409_05598

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

private lemma tendsto_inv_mul_log_zero : Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log β) atTop (𝓝 0) :=
  (by simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero :
    Tendsto (fun β : ℝ ↦ Real.log β / β) atTop (𝓝 0)).congr'
    (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma tendsto_const_mul_inv (c : ℝ) : Tendsto (fun β : ℝ ↦ c * β⁻¹) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero

/-! ### Section 2.3: Zero-temperature limit of finite-size free energy (§2.3, lines 349–350) -/

private lemma sphereTrace_open_pos {N : ℕ} [NeZero N]
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N))}
    (hU : IsOpen U) (hUne : U.Nonempty) : 0 < sphereTrace N U := by
  obtain ⟨w, hw⟩ := hUne
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hw_norm : ‖(w : EuclideanSpace ℝ (Fin N))‖ = Real.sqrt N :=
    (dist_zero_right _).symm.trans (Metric.mem_sphere.mp w.prop)
  have hu_norm : dist ((Real.sqrt N)⁻¹ • (w : EuclideanSpace ℝ (Fin N))) 0 = 1 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le), hw_norm,
      inv_mul_cancel₀ hsqrt.ne']
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    ⟨(Real.sqrt N)⁻¹ • (w : EuclideanSpace ℝ (Fin N)), hu_norm⟩
  have hscale : scaleUnitSphere N u = w := by
    ext i
    simp [coe_scaleUnitSphere, u, smul_smul, mul_inv_cancel₀ hsqrt.ne']
  have h1 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      Real.sqrt N • (x : EuclideanSpace ℝ (Fin N)) :=
    continuous_subtype_val.const_smul (Real.sqrt N)
  have hcont : Continuous (scaleUnitSphere N) := continuous_induced_rng.mpr
    (h1.congr fun x ↦ (coe_scaleUnitSphere x).symm)
  have hopen_pre : IsOpen ((scaleUnitSphere N) ⁻¹' U) := hU.preimage hcont
  have hu_pre : u ∈ (scaleUnitSphere N) ⁻¹' U := by simpa [Set.mem_preimage, hscale] using hw
  have hsup :
      u ∈ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).support := by
    rw [TauCeti.Probability.support_uniformSphereMeasure]; trivial
  rw [Measure.support_eq_forall_isOpen] at hsup
  rw [sphereTrace_def, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_scaleUnitSphere N) hU.measurableSet]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sphereShellVolume_pos N)).ne'
    (hsup ((scaleUnitSphere N) ⁻¹' U) hu_pre hopen_pre).ne'

/-- At zero loss `ℓ ≡ 0`, the partition function equals the unnormalized Dirac-shell volume
`sphereShellVolume N`. -/
theorem partitionFunction_zero_loss {N M : ℕ} [NeZero N] (β b s : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    partitionFunction (fun _ _ ↦ 0) β b s D = sphereShellVolume N := by
  rw [partitionFunction_def]
  simp only [reweightedEmpiricalLoss_def, mul_zero, Finset.sum_const_zero, Real.exp_zero,
    integral_const, sphereTrace_real_univ, smul_eq_mul, mul_one]

/-- Section 2.3 (lines 349–350): in the zero-temperature limit `β → ∞`, the finite-size free
energy `φ = -(β N)⁻¹ log Z` converges to `min_{‖w‖² = N} H(w | D^M; b, s) / N`. -/
theorem tendsto_freeEnergy_atTop {N M : ℕ} [NeZero N] {ℓ : ℝ → Bool → ℝ}
    (hℓ : ∀ y, Continuous fun h ↦ ℓ h y) (b s : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    Tendsto (fun β : ℝ ↦ freeEnergy ℓ β b s D) atTop
      (𝓝 ((⨅ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N),
        reweightedEmpiricalLoss ℓ b s (w : EuclideanSpace ℝ (Fin N)) D) / N)) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N)
  let H : S → ℝ := fun w ↦ reweightedEmpiricalLoss ℓ b s (w : EuclideanSpace ℝ (Fin N)) D
  have hH_cont : Continuous H :=
    (continuous_reweightedEmpiricalLoss hℓ b s D).comp continuous_subtype_val
  have hne : (Set.univ : Set S).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : sphereTrace N Set.univ = ENNReal.ofReal (sphereShellVolume N) := sphereTrace_univ N
    rw [h, measure_empty] at h1
    exact (ENNReal.ofReal_pos.mpr (sphereShellVolume_pos N)).ne h1
  obtain ⟨w₀, _, hw₀⟩ := isCompact_univ.exists_isMinOn hne hH_cont.continuousOn
  have hw₀_le : ∀ w : S, H w₀ ≤ H w := fun w ↦ hw₀ (Set.mem_univ w)
  have : Nonempty S := ⟨w₀⟩
  have hinf : (⨅ w : S, H w) = H w₀ :=
    le_antisymm (ciInf_le ⟨H w₀, fun y ⟨w, hw⟩ ↦ hw ▸ hw₀_le w⟩ w₀) (le_ciInf hw₀_le)
  rw [hinf]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hV_pos : 0 < sphereShellVolume N := sphereShellVolume_pos N
  rw [Metric.tendsto_nhds]; intro ε hε
  let U : Set S := {w : S | H w < H w₀ + (N : ℝ) * ε / 2}
  have hU_open : IsOpen U := isOpen_lt hH_cont continuous_const
  have hw₀_U : w₀ ∈ U := by
    change H w₀ < H w₀ + (N : ℝ) * ε / 2; linarith [mul_pos hN_pos hε]
  have hp_pos_meas : 0 < sphereTrace N U := sphereTrace_open_pos hU_open ⟨w₀, hw₀_U⟩
  let p : ℝ := (sphereTrace N).real U
  have hp_pos : 0 < p := ENNReal.toReal_pos hp_pos_meas.ne' (measure_ne_top _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_const_mul_inv (-(Real.log p / N))).eventually
      (Metric.ball_mem_nhds 0 (half_pos hε)),
    (tendsto_const_mul_inv (Real.log (sphereShellVolume N) / N)).eventually
      (Metric.ball_mem_nhds 0 hε)] with β hβ_pos hβ_log hβ_vol
  have hZ_pos : 0 < partitionFunction ℓ β b s D := partitionFunction_pos_of_continuous hℓ β b s D
  have hZ_int : Integrable (fun w : S ↦ Real.exp (-β * H w)) (sphereTrace N) :=
    integrable_exp_reweightedEmpiricalLoss_of_continuous hℓ β b s D
  have hZ_le : partitionFunction ℓ β b s D ≤ sphereShellVolume N * Real.exp (-β * H w₀) := by
    rw [partitionFunction_def]
    calc ∫ w : S, Real.exp (-β * H w) ∂sphereTrace N
        ≤ ∫ _ : S, Real.exp (-β * H w₀) ∂sphereTrace N :=
          integral_mono hZ_int (integrable_const _) fun w ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hw₀_le w) (neg_nonpos.mpr hβ_pos.le))
      _ = sphereShellVolume N * Real.exp (-β * H w₀) := by
          rw [integral_const, sphereTrace_real_univ, smul_eq_mul]
  have hZ_ge : p * Real.exp (-β * (H w₀ + (N : ℝ) * ε / 2)) ≤ partitionFunction ℓ β b s D := by
    rw [partitionFunction_def]
    calc p * Real.exp (-β * (H w₀ + (N : ℝ) * ε / 2))
        = ∫ _ in U, Real.exp (-β * (H w₀ + (N : ℝ) * ε / 2)) ∂sphereTrace N := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ w in U, Real.exp (-β * H w) ∂sphereTrace N :=
          setIntegral_mono_on (integrable_const _).integrableOn hZ_int.integrableOn
            hU_open.measurableSet fun w hw ↦
              Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw.le (neg_nonpos.mpr hβ_pos.le))
      _ ≤ ∫ w : S, Real.exp (-β * H w) ∂sphereTrace N :=
          setIntegral_le_integral hZ_int (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hlow : H w₀ / N - (Real.log (sphereShellVolume N) / N) * β⁻¹ ≤
      freeEnergy ℓ β b s D := by
    rw [freeEnergy_def]
    have hlog := Real.log_le_log hZ_pos hZ_le
    rw [Real.log_mul hV_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog
      (neg_nonpos.mpr (inv_nonneg.mpr (mul_pos hβ_pos hN_pos).le))
    refine hmul.trans_eq' ?_
    field_simp [hβ_pos.ne', hN_pos.ne']; ring
  have hhigh : freeEnergy ℓ β b s D ≤
      H w₀ / N + ε / 2 + -(Real.log p / N) * β⁻¹ := by
    rw [freeEnergy_def]
    have hlog := Real.log_le_log (mul_pos hp_pos (Real.exp_pos _)) hZ_ge
    rw [Real.log_mul hp_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog
      (neg_nonpos.mpr (inv_nonneg.mpr (mul_pos hβ_pos hN_pos).le))
    refine hmul.trans_eq ?_
    field_simp [hβ_pos.ne', hN_pos.ne']; ring
  rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hβ_log hβ_vol
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Section 3.2: Zero-temperature scaling ansatz `β → ∞` (Eqs. 29–33) -/

/-- Algebraic substitution of the `β → ∞` scaling ansatz (Eq. 29) in Eq. (28). -/
theorem rsFreeEnergy_scaling_algebra {β Qtilde chitilde mtilde χ m : ℝ}
    (hβ : β ≠ 0) (hQ : 0 < Qtilde) :
    let q := 1 - χ / β; let Qhat := -β ^ 2 * chitilde + β * Qtilde;
    let qhat := β ^ 2 * chitilde; let mhat := β * mtilde;
    -β⁻¹ * (Qhat / 2 + qhat * q / 2 - mhat * m + (mhat ^ 2 + qhat) / (2 * (Qhat + qhat))) =
      -Qtilde / 2 + chitilde * χ / 2 + mtilde * m - (mtilde ^ 2 + chitilde) / (2 * Qtilde) := by
  dsimp only; rw [show -β ^ 2 * chitilde + β * Qtilde + β ^ 2 * chitilde = β * Qtilde by ring]
  field_simp [hβ, hQ.ne']; ring

/-- Exact decomposition of `rsFreeEnergyFunctional` under the scaling ansatz (Eq. 29). -/
theorem rsFreeEnergyFunctional_scaling_eq (ℓ : ℝ → ℝ)
    {β α b s r σPos σNeg Qtilde chitilde mtilde χ m : ℝ} (hβ : β ≠ 0) (hQ : 0 < Qtilde) :
    rsFreeEnergyFunctional ℓ β α b s r σPos σNeg
        (-β ^ 2 * chitilde + β * Qtilde) (β ^ 2 * chitilde) (β * mtilde) (1 - χ / β) m =
      (-Qtilde / 2 + chitilde * χ / 2 + mtilde * m - (mtilde ^ 2 + chitilde) / (2 * Qtilde)) +
        (-β⁻¹ * (Real.log (2 * Real.pi) / 2 - Real.log (β * Qtilde) / 2)) +
        α * ∑ y : Bool, classPriorProb r y * ∫ z : ℝ, (-β⁻¹ * Real.log
          (∫ t : ℝ, Real.exp (-β * reweightFactor s y * ℓ (rsField t z 1 (1 - χ / β) m
            (classStd σPos σNeg y) (labelSign y * b))) ∂gaussianReal 0 1))
          ∂gaussianReal 0 1 := by
  rw [rsFreeEnergyFunctional_def]
  have halg := @rsFreeEnergy_scaling_algebra β Qtilde chitilde mtilde χ m hβ hQ
  have hQsum : -β ^ 2 * chitilde + β * Qtilde + β ^ 2 * chitilde = β * Qtilde := by ring
  dsimp only at halg; rw [hQsum] at halg ⊢; simp only [mul_add, Finset.mul_sum]
  rw [show ∀ f : Bool → ℝ, ∑ y : Bool, -β⁻¹ * (α * (classPriorProb r y * f y)) =
      ∑ y : Bool, α * (classPriorProb r y * (-β⁻¹ * f y)) from
    fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp_rw [← integral_const_mul (-β⁻¹)]; linarith

/-- The logarithmic determinant term `-β⁻¹ * (log(2π)/2 - log(β * Qtilde)/2)` vanishes as
`β → ∞`. -/
theorem tendsto_log_factor_zero {Qtilde : ℝ} (hQ : 0 < Qtilde) :
    Tendsto (fun β : ℝ ↦ -β⁻¹ * (Real.log (2 * Real.pi) / 2 - Real.log (β * Qtilde) / 2))
      atTop (𝓝 0) := by
  refine Tendsto.congr' (f₁ := fun β : ℝ ↦ (-(Real.log (2 * Real.pi) / 2) +
      Real.log Qtilde / 2) * β⁻¹ + (1 / 2 : ℝ) * (β⁻¹ * Real.log β)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; rw [Real.log_mul hβ.ne' hQ.ne']; ring
  · simpa using (tendsto_const_mul_inv _).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_inv_mul_log_zero)

private lemma supG_eq_of_isMaxOn {ℓ : ℝ → ℝ} {s σ χ z m b v : ℝ}
    (hv : IsMaxOn (fun u ↦ saddleG ℓ s u (rsZeroTempField σ χ u z m b)) Set.univ v) :
    rsZeroTempSupG ℓ s σ χ z m b = saddleG ℓ s v (rsZeroTempField σ χ v z m b) :=
  rsZeroTempSupG_def ℓ s σ χ z m b ▸ ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun u ↦ hv (Set.mem_univ u)) fun _ h ↦ ⟨v, h⟩

/-- Global maximizer existence for `v ↦ saddleG ℓ s v (rsZeroTempField σ χ v z m b)` when `ℓ` is
continuous, bounded below, and `0 ≤ s`. -/
theorem saddleG_exists_maximizer {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {C s σ χ z m b : ℝ}
    (hC : ∀ h, C ≤ ℓ h) (hs : 0 ≤ s) :
    ∃ v₀ : ℝ, IsMaxOn (fun v ↦ saddleG ℓ s v (rsZeroTempField σ χ v z m b)) Set.univ v₀ ∧
      rsZeroTempSupG ℓ s σ χ z m b = saddleG ℓ s v₀ (rsZeroTempField σ χ v₀ z m b) := by
  let g : ℝ → ℝ := fun v ↦ saddleG ℓ s v (rsZeroTempField σ χ v z m b)
  let R : ℝ := Real.sqrt (2 * max 0 (-s * C - g 0) + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * max 0 (-s * C - g 0) + 1 := Real.sq_sqrt (by positivity)
  have hg : Continuous g := by simp only [g, saddleG_def, rsZeroTempField_def]; fun_prop
  obtain ⟨v₀, _, hv₀_max⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMaxOn
    ⟨0, ⟨neg_nonpos.mpr hR_pos.le, hR_pos.le⟩⟩ hg.continuousOn
  have hv₀_univ : IsMaxOn g Set.univ v₀ := fun v _ ↦ by
    by_cases hv : v ∈ Set.Icc (-R) R; · exact hv₀_max hv
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
    have hv_sq : R ^ 2 < v ^ 2 := hv.elim (fun h ↦ by nlinarith) (fun h ↦ by nlinarith)
    have h1 : g v ≤ -(1 / 2 : ℝ) * v ^ 2 - s * C := by
      simp only [g, saddleG_def]
      linarith [mul_le_mul_of_nonneg_left (hC (rsZeroTempField σ χ v z m b)) hs]
    exact (by nlinarith [le_max_right 0 (-s * C - g 0)] : g v ≤ g 0).trans
      (hv₀_max ⟨neg_nonpos.mpr hR_pos.le, hR_pos.le⟩)
  exact ⟨v₀, hv₀_univ, supG_eq_of_isMaxOn hv₀_univ⟩

/-- First-order condition Eq. (35) at any maximizer of `saddleG` where `ℓ` is differentiable. -/
theorem saddleG_maximizer_eq35 {ℓ : ℝ → ℝ} {s σ χ z m b v₀ : ℝ}
    (hv₀ : IsMaxOn (fun v ↦ saddleG ℓ s v (rsZeroTempField σ χ v z m b)) Set.univ v₀)
    (hdiff : DifferentiableAt ℝ ℓ (rsZeroTempField σ χ v₀ z m b)) :
    v₀ = s * σ * Real.sqrt χ * (-deriv ℓ (rsZeroTempField σ χ v₀ z m b)) := by
  have h0 := (hv₀.isLocalMax Filter.univ_mem).deriv_eq_zero
  have hf : HasDerivAt (fun v ↦ rsZeroTempField σ χ v z m b) (σ * Real.sqrt χ) v₀ := by
    rw [show (fun v ↦ rsZeroTempField σ χ v z m b) = fun v ↦ (σ * Real.sqrt χ) * v +
      (σ * z + m + b) by ext v; simp [rsZeroTempField_def]; ring]
    simpa using ((hasDerivAt_id' v₀).const_mul (σ * Real.sqrt χ)).add_const (σ * z + m + b)
  have hell : HasDerivAt (fun v ↦ ℓ (rsZeroTempField σ χ v z m b))
      (deriv ℓ (rsZeroTempField σ χ v₀ z m b) * (σ * Real.sqrt χ)) v₀ :=
    hdiff.hasDerivAt.comp v₀ hf
  have hsq : HasDerivAt (fun v : ℝ ↦ -(1 / 2 : ℝ) * v ^ 2) (-v₀) v₀ := by
    convert ((hasDerivAt_pow 2 v₀).const_mul (-(1 / 2 : ℝ))) using 1; ring
  rw [(by simpa only [saddleG_def] using hsq.fun_sub (hell.const_mul s) :
    HasDerivAt (fun v ↦ saddleG ℓ s v (rsZeroTempField σ χ v z m b)) _ v₀).deriv] at h0; linarith

/-- Strong concavity of `v ↦ saddleG ℓ s v (rsZeroTempField σ χ v z m b)` when `ℓ` is convex and
`0 ≤ s`. -/
theorem saddleG_strong_concavity {ℓ : ℝ → ℝ} (hℓ : ConvexOn ℝ Set.univ ℓ)
    {s σ χ z m b v₀ : ℝ} (hs : 0 ≤ s)
    (hv₀ : IsMaxOn (fun v ↦ saddleG ℓ s v (rsZeroTempField σ χ v z m b)) Set.univ v₀) (v : ℝ) :
    saddleG ℓ s v (rsZeroTempField σ χ v z m b) ≤
      saddleG ℓ s v₀ (rsZeroTempField σ χ v₀ z m b) - (v - v₀) ^ 2 / 4 := by
  let mid : ℝ := (1 / 2 : ℝ) * v + (1 / 2 : ℝ) * v₀
  have hconv : ℓ (rsZeroTempField σ χ mid z m b) ≤ (1 / 2 : ℝ) * ℓ (rsZeroTempField σ χ v z m b) +
      (1 / 2 : ℝ) * ℓ (rsZeroTempField σ χ v₀ z m b) := by
    rw [show rsZeroTempField σ χ mid z m b = (1 / 2 : ℝ) * rsZeroTempField σ χ v z m b +
      (1 / 2 : ℝ) * rsZeroTempField σ χ v₀ z m b by simp only [rsZeroTempField_def, mid]; ring]
    exact hℓ.2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num) (by norm_num)
  have hmax_mid : saddleG ℓ s mid (rsZeroTempField σ χ mid z m b) ≤
      saddleG ℓ s v₀ (rsZeroTempField σ χ v₀ z m b) := hv₀ (Set.mem_univ mid)
  simp only [saddleG_def, mid] at hmax_mid ⊢; nlinarith [mul_le_mul_of_nonneg_left hconv hs]

/-- Uniqueness of the maximizer of `saddleG` when `ℓ` is convex and `0 ≤ s`. -/
theorem saddleG_maximizer_unique_of_convex {ℓ : ℝ → ℝ} (hℓ : ConvexOn ℝ Set.univ ℓ)
    {s σ χ z m b v₁ v₂ : ℝ} (hs : 0 ≤ s)
    (hv₁ : IsMaxOn (fun v ↦ saddleG ℓ s v (rsZeroTempField σ χ v z m b)) Set.univ v₁)
    (hv₂ : IsMaxOn (fun v ↦ saddleG ℓ s v (rsZeroTempField σ χ v z m b)) Set.univ v₂) :
    v₁ = v₂ := by
  have h1 := saddleG_strong_concavity hℓ hs hv₂ v₁
  have h2 : saddleG ℓ s v₂ (rsZeroTempField σ χ v₂ z m b) ≤
      saddleG ℓ s v₁ (rsZeroTempField σ χ v₁ z m b) := hv₁ (Set.mem_univ v₂)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

private lemma integrable_exp_saddleG {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {C s σ χ z m b β : ℝ}
    (hC : ∀ h, C ≤ ℓ h) (hs : 0 ≤ s) (hβ : 0 < β) :
    Integrable (fun v : ℝ ↦ Real.exp (β * saddleG ℓ s v (rsZeroTempField σ χ v z m b))) := by
  have hc : Continuous (fun v ↦ Real.exp (β * saddleG ℓ s v (rsZeroTempField σ χ v z m b))) := by
    simp only [saddleG_def, rsZeroTempField_def]; fun_prop
  refine ((integrable_exp_neg_mul_sq (half_pos hβ)).const_mul (Real.exp (-β * s * C))).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left (hC (rsZeroTempField σ χ v z m b)) hs
  simp only [saddleG_def]; nlinarith

private lemma tendsto_inv_mul_log_sqrt_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun β : ℝ ↦ -β⁻¹ * Real.log (Real.sqrt β * c)) atTop (𝓝 0) := by
  refine Tendsto.congr' (f₁ := fun β : ℝ ↦ (-Real.log c) * β⁻¹ +
      (-(1 / 2 : ℝ)) * (β⁻¹ * Real.log β)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [Real.log_mul (Real.sqrt_pos.mpr hβ).ne' hc.ne', Real.sqrt_eq_rpow, Real.log_rpow hβ]; ring
  · simpa using (tendsto_const_mul_inv (-Real.log c)).add
      ((tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul tendsto_inv_mul_log_zero)

private lemma saddle_gaussian_change_of_vars (ℓ : ℝ → ℝ) {s σ χ z m b : ℝ} (hχ : 0 < χ) :
    ∀ᶠ β : ℝ in atTop, (∫ t : ℝ, Real.exp (-β * s * ℓ (rsField t z 1 (1 - χ / β) m σ b))
        ∂gaussianReal 0 1) = Real.sqrt β * (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ v : ℝ, Real.exp (β * saddleG ℓ s v
            (rsZeroTempField σ χ v (Real.sqrt (1 - χ / β) * z) m b)) := by
  filter_upwards [eventually_gt_atTop (max χ 0)] with β hβ
  have hβ_pos : 0 < β := lt_of_le_of_lt (le_max_right _ _) hβ
  have hsqrt_pos := Real.sqrt_pos.mpr hβ_pos; let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left (fun t : ℝ ↦ c₀ * Real.exp (-t ^ 2 / 2)
    * Real.exp (-β * s * ℓ (rsField t z 1 (1 - χ / β) m σ b))) (Real.sqrt β)
  rw [abs_of_pos (inv_pos.mpr hsqrt_pos), smul_eq_mul] at hcomp
  have hinv : ∫ t : ℝ, c₀ * Real.exp (-t ^ 2 / 2) *
        Real.exp (-β * s * ℓ (rsField t z 1 (1 - χ / β) m σ b)) =
      Real.sqrt β * ∫ v : ℝ, c₀ * Real.exp (-(Real.sqrt β * v) ^ 2 / 2) *
        Real.exp (-β * s * ℓ (rsField (Real.sqrt β * v) z 1 (1 - χ / β) m σ b)) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  rw [hinv, show (fun v : ℝ ↦ c₀ * Real.exp (-(Real.sqrt β * v) ^ 2 / 2) *
        Real.exp (-β * s * ℓ (rsField (Real.sqrt β * v) z 1 (1 - χ / β) m σ b))) =
      fun v : ℝ ↦ c₀ * Real.exp (β * saddleG ℓ s v
        (rsZeroTempField σ χ v (Real.sqrt (1 - χ / β) * z) m b)) from funext fun v ↦ by
      rw [show rsField (Real.sqrt β * v) z 1 (1 - χ / β) m σ b =
          rsZeroTempField σ χ v (Real.sqrt (1 - χ / β) * z) m b by
        simp only [rsField_def, rsZeroTempField_def]
        rw [show 1 - (1 - χ / β) = χ / β by ring, Real.sqrt_div hχ.le]; field_simp [hsqrt_pos.ne'],
        mul_assoc, ← Real.exp_add]; congr 2
      simp only [saddleG_def, mul_pow, Real.sq_sqrt hβ_pos.le]; ring, integral_const_mul]; ring

private lemma setIntegral_const_Icc (a b c : ℝ) (hab : a ≤ b) :
    ∫ _ in Set.Icc a b, c = (b - a) * c := by
  rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

/-- Rigorous Laplace saddle-point evaluation of the 1D Gaussian inner integral in Eq. (28) ->
Eq. (30) as `β → ∞`. -/
theorem tendsto_zeroTemp_saddle_logIntegral {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {C s σ χ z m b : ℝ} (hC : ∀ h, C ≤ ℓ h) (hs : 0 ≤ s) (hχ : 0 < χ) :
    Tendsto (fun β : ℝ ↦ -β⁻¹ * Real.log (∫ t : ℝ, Real.exp (-β * s *
        ℓ (rsField t z 1 (1 - χ / β) m σ b)) ∂gaussianReal 0 1))
      atTop (𝓝 (-rsZeroTempSupG ℓ s σ χ z m b)) := by
  let S : ℝ := rsZeroTempSupG ℓ s σ χ z m b
  obtain ⟨v₀, hv₀_max, hS_eq⟩ :=
    saddleG_exists_maximizer hℓ hC hs (σ := σ) (χ := χ) (z := z) (m := m) (b := b)
  have hG_le (v : ℝ) : saddleG ℓ s v (rsZeroTempField σ χ v z m b) ≤ S := by
    dsimp only [S]; exact hS_eq ▸ hv₀_max (Set.mem_univ v)
  let zβ : ℝ → ℝ := fun β ↦ Real.sqrt (1 - χ / β) * z
  let Gβ : ℝ → ℝ → ℝ := fun β v ↦ saddleG ℓ s v (rsZeroTempField σ χ v (zβ β) m b)
  let J : ℝ → ℝ := fun β ↦ ∫ v : ℝ, Real.exp (β * Gβ β v)
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹; have hc₀_pos : 0 < c₀ := by positivity
  have hzβ_tend : Tendsto (fun β : ℝ ↦ σ * (zβ β - z)) atTop (𝓝 0) := by
    have hq : Tendsto (fun β : ℝ ↦ 1 - χ / β) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)
    simpa [zβ, Real.sqrt_one] using tendsto_const_nhds.mul ((hq.sqrt.mul_const z).sub_const z)
  rw [Metric.tendsto_nhds]; intro ε hε
  have hp_cont : Continuous (fun p : ℝ × ℝ ↦
      saddleG ℓ s p.1 (rsZeroTempField σ χ p.1 z m b + p.2)) := by
    simp only [saddleG_def, rsZeroTempField_def]; fun_prop
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hp_cont.continuousAt (ε / 4) (by linarith)
  let r : ℝ := δ₁ / 2; let R : ℝ := Real.sqrt (2 * max 0 (-s * C - S) + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * max 0 (-s * C - S) + 1 := Real.sq_sqrt (by positivity)
  let h0 : ℝ → ℝ := fun v ↦ rsZeroTempField σ χ v z m b
  have hh0_cont : Continuous h0 := by simp only [h0, rsZeroTempField_def]; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hh0_cont.abs.continuousOn
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -(M + 1)) (b := M + 1)).uniformContinuousOn_of_continuous
      hℓ.continuousOn) (ε / (4 * (s + 1))) (by positivity)
  let Ktail : ℝ := Real.exp (-S - s * C) * ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2)
  have hKtail_pos : 0 < Ktail := mul_pos (Real.exp_pos _)
    (by rw [integral_gaussian (1 / 2)]; exact Real.sqrt_pos.mpr (by positivity))
  let a : ℝ := 2 * r; let b_const : ℝ := 2 * R + Ktail; have hε4 : 0 < ε / 4 := by positivity
  have ha_pos : 0 < a := mul_pos two_pos (half_pos hδ₁_pos)
  have hb_pos : 0 < b_const := add_pos (mul_pos two_pos hR_pos) hKtail_pos
  filter_upwards [saddle_gaussian_change_of_vars ℓ hχ (s := s) (σ := σ) (z := z) (m := m) (b := b),
    (tendsto_inv_mul_log_sqrt_zero hc₀_pos).eventually (Metric.ball_mem_nhds 0 (half_pos hε)),
    hzβ_tend.eventually (Metric.ball_mem_nhds 0 (half_pos hδ₁_pos)),
    hzβ_tend.eventually (Metric.ball_mem_nhds 0 (lt_min hδ₂_pos zero_lt_one)),
    (tendsto_const_mul_inv (Real.log a)).eventually (Metric.ball_mem_nhds 0 hε4),
    (tendsto_const_mul_inv (Real.log b_const)).eventually (Metric.ball_mem_nhds 0 hε4),
    eventually_ge_atTop (1 : ℝ)] with β hβ_I hβ_pre hβ_low hβ_high hβ_a hβ_b hβ_ge1
  have hβ_pos : 0 < β := by linarith
  have hJ_int := integrable_exp_saddleG hℓ hC hs (σ := σ) (χ := χ) (z := zβ β) (m := m)
    (b := b) hβ_pos
  have hshift (v : ℝ) : rsZeroTempField σ χ v (zβ β) m b = h0 v + σ * (zβ β - z) := by
    simp only [h0, rsZeroTempField_def]; ring
  have hJ_low : a * Real.exp (β * (S - ε / 4)) ≤ J β := by
    have hlow_pt : ∀ v ∈ Set.Icc (v₀ - r) (v₀ + r),
        Real.exp (β * (S - ε / 4)) ≤ Real.exp (β * Gβ β v) := fun v hv ↦ by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβ_pos.le)
      have hdist : dist (v, σ * (zβ β - z)) (v₀, 0) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]; dsimp only [r] at hv
        exact ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩,
          lt_trans (by simpa [Real.dist_eq] using hβ_low) (half_lt_self hδ₁_pos)⟩
      have hval := abs_lt.mp (by simpa [Real.dist_eq, ← hS_eq] using hδ₁ hdist)
      simpa only [Gβ, hshift v] using (by linarith [hval.1] : S - ε / 4 ≤ saddleG ℓ s v _)
    exact ((setIntegral_const_Icc (v₀ - r) (v₀ + r) (Real.exp (β * (S - ε / 4)))
      (by dsimp [r]; linarith)).trans (by rw [show v₀ + r - (v₀ - r) = a by dsimp [a]; ring]) ▸
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hJ_int.integrableOn measurableSet_Icc hlow_pt).trans
      (setIntegral_le_integral hJ_int (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
  have hJ_pos : 0 < J β := lt_of_lt_of_le (mul_pos ha_pos (Real.exp_pos _)) hJ_low
  have hhigh_in : ∫ v in Set.Icc (-R) R, Real.exp (β * Gβ β v) ≤
      (2 * R) * Real.exp (β * (S + ε / 4)) := by
    have hpt : ∀ v ∈ Set.Icc (-R) R, Real.exp (β * Gβ β v) ≤ Real.exp (β * (S + ε / 4)) :=
      fun v hv ↦ Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (by
        have hv_M := abs_le.mp (hM ⟨v, hv, rfl⟩)
        have hδ_lt : |σ * (zβ β - z)| < min δ₂ 1 := by simpa [Real.dist_eq] using hβ_high
        have hlt1 := abs_lt.mp (lt_of_lt_of_le hδ_lt (min_le_right _ _))
        have hdiff := hδ₂ (h0 v + σ * (zβ β - z)) ⟨by linarith, by linarith⟩ (h0 v)
          ⟨by linarith, by linarith⟩
          (by simpa [Real.dist_eq] using hδ_lt.trans_le (min_le_left _ _))
        have h1 : s * (ℓ (h0 v) - ℓ (h0 v + σ * (zβ β - z))) ≤ ε / 4 := by
          rw [dist_comm, Real.dist_eq] at hdiff
          exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdiff.le) hs).trans
            ((mul_le_mul_of_nonneg_right (by linarith : s ≤ s + 1) (by positivity)).trans_eq
              (by field_simp))
        have hGβ_le : Gβ β v ≤ saddleG ℓ s v (h0 v) + ε / 4 := by
          dsimp only [Gβ]; rw [hshift v]; simp only [saddleG_def]; linarith
        linarith [hG_le v]) hβ_pos.le
    exact ((setIntegral_const_Icc (-R) R (Real.exp (β * (S + ε / 4))) (by linarith)).trans
      (by rw [show R - -R = 2 * R by ring]) ▸ setIntegral_mono_on hJ_int.integrableOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt)
  have hhigh_out : ∫ v in (Set.Icc (-R) R)ᶜ, Real.exp (β * Gβ β v) ≤
      Ktail * Real.exp (β * (S + ε / 4)) := by
    have htail_pt : ∀ v ∈ (Set.Icc (-R) R)ᶜ, Real.exp (β * Gβ β v) ≤
          Real.exp ((β - 1) * S - s * C) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := fun v hv ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hv
      have hv_sq : R ^ 2 < v ^ 2 := hv.elim (fun h ↦ by nlinarith) (fun h ↦ by nlinarith)
      have hS_bound : -(1 / 2 : ℝ) * v ^ 2 - s * C ≤ S := by linarith [le_max_right 0 (-s * C - S)]
      have hGβ_bound : Gβ β v ≤ -(1 / 2 : ℝ) * v ^ 2 - s * C := by
        simp only [Gβ, saddleG_def]
        linarith [mul_le_mul_of_nonneg_left (hC (rsZeroTempField σ χ v (zβ β) m b)) hs]
      linarith [mul_le_mul_of_nonneg_left hGβ_bound hβ_pos.le,
        mul_le_mul_of_nonneg_left hS_bound (sub_nonneg.mpr hβ_ge1)]
    have hdom_int : Integrable (fun v : ℝ ↦ Real.exp ((β - 1) * S - s * C) *
        Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    have hfull_eq : ∫ v : ℝ, Real.exp ((β - 1) * S - s * C) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) =
        Ktail * Real.exp (β * S) := by
      rw [integral_const_mul]; dsimp [Ktail]; rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    exact ((setIntegral_mono_on hJ_int.integrableOn hdom_int.integrableOn measurableSet_Icc.compl
      htail_pt).trans (setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))).trans
      (hfull_eq ▸ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hKtail_pos.le)
  have hJ_high : J β ≤ b_const * Real.exp (β * (S + ε / 4)) := by
    dsimp only [J]; rw [(integral_add_compl measurableSet_Icc hJ_int).symm]
    simpa [b_const, add_mul] using add_le_add hhigh_in hhigh_out
  have hr1 := mul_le_mul_of_nonneg_left (Real.log_le_log hJ_pos hJ_high) (inv_nonneg.mpr hβ_pos.le)
  have hr2 := mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos ha_pos (Real.exp_pos _)) hJ_low)
    (inv_nonneg.mpr hβ_pos.le)
  rw [Real.log_mul hb_pos.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
    show β⁻¹ * (β * (S + ε / 4)) = S + ε / 4 by field_simp, mul_comm β⁻¹] at hr1
  rw [Real.log_mul ha_pos.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
    show β⁻¹ * (β * (S - ε / 4)) = S - ε / 4 by field_simp, mul_comm β⁻¹] at hr2
  simp only [Real.dist_eq, sub_zero, abs_lt] at hβ_a hβ_b hβ_pre
  rw [Real.dist_eq, hβ_I, Real.log_mul (mul_pos (Real.sqrt_pos.mpr hβ_pos) hc₀_pos).ne'
    hJ_pos.ne', mul_add]
  change |-β⁻¹ * Real.log (Real.sqrt β * c₀) + -β⁻¹ * Real.log (J β) - -S| < ε
  rw [abs_lt]; constructor <;> linarith

/-! ### Section 3.2: Derivation of the Equations of State from Eq. (30) -/

private noncomputable def rsZeroTempSupSum (ℓ : ℝ → ℝ) (α b s r σPos σNeg χ m : ℝ) : ℝ :=
  α * ∑ y : Bool, classPriorProb r y * ∫ z : ℝ,
    rsZeroTempSupG ℓ (reweightFactor s y) (classStd σPos σNeg y) χ z m (labelSign y * b)
    ∂gaussianReal 0 1

/-- Partial derivative of `rsZeroTempFunctional` with respect to `Qtilde`. -/
theorem hasDerivAt_rsZeroTempFunctional_Qtilde (ℓ : ℝ → ℝ)
    (α b s r σPos σNeg Qtilde chitilde mtilde χ m : ℝ) (hQ : Qtilde ≠ 0) :
    HasDerivAt (fun Q' ↦ rsZeroTempFunctional ℓ α b s r σPos σNeg Q' chitilde mtilde χ m)
      (-1 / 2 + (mtilde ^ 2 + chitilde) / (2 * Qtilde ^ 2)) Qtilde := by
  let C := chitilde * χ / 2 + mtilde * m - rsZeroTempSupSum ℓ α b s r σPos σNeg χ m
  rw [show (fun Q' ↦ rsZeroTempFunctional ℓ α b s r σPos σNeg Q' chitilde mtilde χ m) = fun Q' ↦
    (-1 / 2 : ℝ) * Q' - ((mtilde ^ 2 + chitilde) / 2) * Q'⁻¹ + C by
      ext; simp only [rsZeroTempFunctional_def, rsZeroTempSupSum, C]; ring]
  convert (((hasDerivAt_id' Qtilde).const_mul (-1 / 2 : ℝ)).fun_sub
    ((hasDerivAt_inv hQ).const_mul ((mtilde ^ 2 + chitilde) / 2))).add_const C using 1; ring

/-- Partial derivative of `rsZeroTempFunctional` with respect to `mtilde`. -/
theorem hasDerivAt_rsZeroTempFunctional_mtilde (ℓ : ℝ → ℝ)
    (α b s r σPos σNeg Qtilde chitilde mtilde χ m : ℝ) (hQ : Qtilde ≠ 0) :
    HasDerivAt (fun m' ↦ rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde chitilde m' χ m)
      (m - mtilde / Qtilde) mtilde := by
  let C := -Qtilde / 2 + chitilde * χ / 2 - chitilde / (2 * Qtilde) -
    rsZeroTempSupSum ℓ α b s r σPos σNeg χ m
  rw [show (fun m' ↦ rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde chitilde m' χ m) = fun m' ↦
    m * m' - (1 / (2 * Qtilde)) * m' ^ 2 + C by
      ext; simp only [rsZeroTempFunctional_def, rsZeroTempSupSum, C]; ring]
  convert (((hasDerivAt_id' mtilde).const_mul m).fun_sub
    ((hasDerivAt_pow 2 mtilde).const_mul (1 / (2 * Qtilde)))).add_const C using 1; field_simp; ring

/-- Partial derivative of `rsZeroTempFunctional` with respect to `chitilde`. -/
theorem hasDerivAt_rsZeroTempFunctional_chitilde (ℓ : ℝ → ℝ)
    (α b s r σPos σNeg Qtilde chitilde mtilde χ m : ℝ) (_hQ : Qtilde ≠ 0) :
    HasDerivAt (fun c' ↦ rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde c' mtilde χ m)
      (χ / 2 - 1 / (2 * Qtilde)) chitilde := by
  let C := -Qtilde / 2 + mtilde * m - mtilde ^ 2 / (2 * Qtilde) -
    rsZeroTempSupSum ℓ α b s r σPos σNeg χ m
  rw [show (fun c' ↦ rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde c' mtilde χ m) = fun c' ↦
    (χ / 2 - 1 / (2 * Qtilde)) * c' + C by
      ext; simp only [rsZeroTempFunctional_def, rsZeroTempSupSum, C]; ring]
  simpa using ((hasDerivAt_id' chitilde).const_mul (χ / 2 - 1 / (2 * Qtilde))).add_const C

private lemma aesm_supG_of_max {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {sy σy χ m b : ℝ} {v : ℝ → ℝ}
    (hv : AEStronglyMeasurable v (gaussianReal 0 1))
    (hmax : ∀ z, IsMaxOn (fun u ↦ saddleG ℓ sy u (rsZeroTempField σy χ u z m b)) Set.univ (v z)) :
    AEStronglyMeasurable (fun z ↦ rsZeroTempSupG ℓ sy σy χ z m b) (gaussianReal 0 1) := by
  rw [show (fun z ↦ rsZeroTempSupG ℓ sy σy χ z m b) = fun z ↦ saddleG ℓ sy (v z)
    (rsZeroTempField σy χ (v z) z m b) from funext fun z ↦ supG_eq_of_isMaxOn (hmax z)]
  simp only [saddleG_def, rsZeroTempField_def]
  exact ((hv.pow 2).const_mul (-(1 / 2 : ℝ))).fun_sub ((hℓ.comp_aestronglyMeasurable
    (((((hv.const_mul (Real.sqrt χ)).fun_add measurable_id.aestronglyMeasurable).const_mul
      σy).add_const m).add_const b)).const_mul sy)

private lemma hasDerivAt_integral_supG {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {x₀ δ sy σy : ℝ} (hδ : 0 < δ) {χf mf : ℝ → ℝ} {bf : ℝ} {v_f : ℝ → ℝ → ℝ}
    (F' : ℝ → ℝ → ℝ) {B : ℝ → ℝ}
    (hmax : ∀ z, ∀ x ∈ Metric.ball x₀ δ, IsMaxOn (fun u ↦ saddleG ℓ sy u
      (rsZeroTempField σy (χf x) u z (mf x) bf)) Set.univ (v_f x z))
    (hmeas : ∀ x ∈ Metric.ball x₀ δ, AEStronglyMeasurable (v_f x) (gaussianReal 0 1))
    (h_int : Integrable (fun z ↦ rsZeroTempSupG ℓ sy σy (χf x₀) z (mf x₀) bf) (gaussianReal 0 1))
    (hF'_meas : AEStronglyMeasurable (F' x₀) (gaussianReal 0 1))
    (hB_int : Integrable B (gaussianReal 0 1))
    (h_bound : ∀ᵐ z ∂gaussianReal 0 1, ∀ x ∈ Metric.ball x₀ δ, ‖F' x z‖ ≤ B z)
    (h_diff : ∀ᵐ z ∂gaussianReal 0 1, ∀ x ∈ Metric.ball x₀ δ,
      HasDerivAt (fun t ↦ rsZeroTempSupG ℓ sy σy (χf t) z (mf t) bf) (F' x z) x) :
    HasDerivAt (fun x ↦ ∫ z : ℝ, rsZeroTempSupG ℓ sy σy (χf x) z (mf x) bf ∂gaussianReal 0 1)
      (∫ z : ℝ, F' x₀ z ∂gaussianReal 0 1) x₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ hδ)
    (Filter.Eventually.mono (Metric.ball_mem_nhds x₀ hδ) fun x hx ↦
      aesm_supG_of_max hℓ (hmeas x hx) (fun z ↦ hmax z x hx))
    h_int hF'_meas h_bound hB_int h_diff).2

private lemma hasDerivAt_supG_m {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 1 ℓ) {s σ χ z m₀ b δ : ℝ}
    {v_m : ℝ → ℝ} (hmax : ∀ m' ∈ Metric.ball m₀ δ,
      IsMaxOn (fun u ↦ saddleG ℓ s u (rsZeroTempField σ χ u z m' b)) Set.univ (v_m m'))
    (hdiff_v : ∀ m' ∈ Metric.ball m₀ δ, DifferentiableAt ℝ v_m m')
    {m' : ℝ} (hm' : m' ∈ Metric.ball m₀ δ) :
    HasDerivAt (fun x ↦ rsZeroTempSupG ℓ s σ χ z x b)
      (-s * deriv ℓ (rsZeroTempField σ χ (v_m m') z m' b)) m' := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.mono
    (Metric.isOpen_ball.mem_nhds hm') fun x hx ↦ supG_eq_of_isMaxOn (hmax x hx))
  have hv_da := hdiff_v m' hm'; have hℓ_da : Differentiable ℝ ℓ := hℓ.differentiable (by norm_num)
  have hfield_da : HasDerivAt (fun x ↦ rsZeroTempField σ χ (v_m x) z x b)
      (σ * Real.sqrt χ * deriv v_m m' + 1) m' := by
    rw [show (fun x ↦ rsZeroTempField σ χ (v_m x) z x b) = fun x ↦ (σ * Real.sqrt χ) * v_m x +
      x + (σ * z + b) by ext x; simp [rsZeroTempField_def]; ring]
    simpa using ((hv_da.hasDerivAt.const_mul (σ * Real.sqrt χ)).fun_add
      (hasDerivAt_id' m')).add_const (σ * z + b)
  have hcomp : HasDerivAt (fun x ↦ ℓ (rsZeroTempField σ χ (v_m x) z x b))
      (deriv ℓ (rsZeroTempField σ χ (v_m m') z m' b) * (σ * Real.sqrt χ * deriv v_m m' + 1)) m' :=
    (hℓ_da _).hasDerivAt.comp m' hfield_da
  have hsq : HasDerivAt (fun x ↦ -(1 / 2 : ℝ) * (v_m x) ^ 2) (-(v_m m') * deriv v_m m') m' := by
    convert ((hv_da.hasDerivAt.pow 2).const_mul (-(1 / 2 : ℝ))) using 1; ring
  simpa only [saddleG_def] using (hsq.fun_sub (hcomp.const_mul s)).congr_deriv
    (by linear_combination -(deriv v_m m') * saddleG_maximizer_eq35 (hmax m' hm') (hℓ_da _))

private lemma hasDerivAt_supG_chi {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 1 ℓ)
    {s σ χ₀ z m b δ : ℝ} (hball_pos : Metric.ball χ₀ δ ⊆ Set.Ioi 0) {v_χ : ℝ → ℝ}
    (hmax : ∀ χ' ∈ Metric.ball χ₀ δ,
      IsMaxOn (fun u ↦ saddleG ℓ s u (rsZeroTempField σ χ' u z m b)) Set.univ (v_χ χ'))
    (hdiff_v : ∀ χ' ∈ Metric.ball χ₀ δ, DifferentiableAt ℝ v_χ χ')
    {χ' : ℝ} (hχ' : χ' ∈ Metric.ball χ₀ δ) :
    HasDerivAt (fun x ↦ rsZeroTempSupG ℓ s σ x z m b) ((v_χ χ') ^ 2 / (2 * χ')) χ' := by
  have hχ'_pos : 0 < χ' := hball_pos hχ'
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.mono
    (Metric.isOpen_ball.mem_nhds hχ') fun x hx ↦ supG_eq_of_isMaxOn (hmax x hx))
  have hv_da := hdiff_v χ' hχ'; have hℓ_da : Differentiable ℝ ℓ := hℓ.differentiable (by norm_num)
  have hsqrt_da : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt χ')) χ' := by
    simpa [one_div] using Real.hasDerivAt_sqrt hχ'_pos.ne'
  have hfield_da : HasDerivAt (fun x ↦ rsZeroTempField σ x (v_χ x) z m b)
      (σ * ((1 / (2 * Real.sqrt χ')) * v_χ χ' + Real.sqrt χ' * deriv v_χ χ')) χ' := by
    rw [show (fun x ↦ rsZeroTempField σ x (v_χ x) z m b) = fun x ↦ σ * (Real.sqrt x * v_χ x) +
      (σ * z + m + b) by ext x; simp [rsZeroTempField_def]; ring]
    exact ((hsqrt_da.fun_mul hv_da.hasDerivAt).const_mul σ).add_const _
  have hcomp : HasDerivAt (fun x ↦ ℓ (rsZeroTempField σ x (v_χ x) z m b))
      (deriv ℓ (rsZeroTempField σ χ' (v_χ χ') z m b) *
        (σ * ((1 / (2 * Real.sqrt χ')) * v_χ χ' + Real.sqrt χ' * deriv v_χ χ'))) χ' :=
    (hℓ_da _).hasDerivAt.comp χ' hfield_da
  have hsq : HasDerivAt (fun x ↦ -(1 / 2 : ℝ) * (v_χ x) ^ 2) (-(v_χ χ') * deriv v_χ χ') χ' := by
    convert ((hv_da.hasDerivAt.pow 2).const_mul (-(1 / 2 : ℝ))) using 1; ring
  have heq35 := saddleG_maximizer_eq35 (hmax χ' hχ') (hℓ_da _)
  have h1 : (v_χ χ') ^ 2 / (2 * χ') = (v_χ χ' * (s * σ * Real.sqrt χ' *
      (-deriv ℓ (rsZeroTempField σ χ' (v_χ χ') z m b)))) / (2 * Real.sqrt χ' ^ 2) := by
    rw [sq, Real.sq_sqrt hχ'_pos.le]; conv_lhs => lhs; rhs; rw [heq35]
  refine (by simpa only [saddleG_def] using hsq.fun_sub (hcomp.const_mul s) : HasDerivAt
    (fun x ↦ saddleG ℓ s (v_χ x) (rsZeroTempField σ x (v_χ x) z m b)) _ χ').congr_deriv ?_
  rw [h1]; field_simp [(Real.sqrt_pos.mpr hχ'_pos).ne']
  linear_combination -(2 * Real.sqrt χ' * deriv v_χ χ') * heq35

private lemma hasDerivAt_functional_of_supG (α : ℝ) {r k x₀ C0 d : ℝ}
    {f : ℝ → ℝ} {I : Bool → ℝ → ℝ} (I' : Bool → ℝ)
    (hf : ∀ x, f x = C0 + k * x - α * ∑ y : Bool, classPriorProb r y * I y x)
    (hI : ∀ y : Bool, HasDerivAt (I y) (I' y) x₀)
    (hd : d = k - α * ∑ y : Bool, classPriorProb r y * I' y) : HasDerivAt f d x₀ := by
  rw [funext hf, hd]
  have h2 : HasDerivAt (fun x ↦ ∑ y : Bool, classPriorProb r y * I y x)
      (∑ y : Bool, classPriorProb r y * I' y) x₀ := by
    convert HasDerivAt.sum fun y (_ : y ∈ (Finset.univ : Finset Bool)) ↦
      (hI y).const_mul (classPriorProb r y); simp
  exact (by simpa using ((hasDerivAt_id' x₀).const_mul k).const_add C0 :
    HasDerivAt (fun x ↦ C0 + k * x) k x₀).fun_sub (h2.const_mul α)

/-- Partial derivative of `rsZeroTempFunctional` with respect to `m` via the envelope theorem. -/
theorem hasDerivAt_rsZeroTempFunctional_m {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 1 ℓ)
    (α b s r σPos σNeg Qtilde chitilde mtilde χ m : ℝ) {δ : ℝ} (hχ_pos : 0 < χ)
    (hσPos : σPos ≠ 0) (hσNeg : σNeg ≠ 0) (hδ : 0 < δ) {vFam : Bool → ℝ → ℝ → ℝ → ℝ}
    (hmax_m : ∀ y z, ∀ m' ∈ Metric.ball m δ, IsMaxOn (fun u ↦ saddleG ℓ (reweightFactor s y) u
      (rsZeroTempField (classStd σPos σNeg y) χ u z m' (labelSign y * b)))
      Set.univ (vFam y χ m' z))
    (hdiff_m : ∀ y z, ∀ m' ∈ Metric.ball m δ, DifferentiableAt ℝ (fun m'' ↦ vFam y χ m'' z) m')
    (hmeas_m : ∀ y, ∀ m' ∈ Metric.ball m δ,
      AEStronglyMeasurable (fun z ↦ vFam y χ m' z) (gaussianReal 0 1))
    (hsup_int : ∀ y, Integrable (fun z ↦ rsZeroTempSupG ℓ (reweightFactor s y)
      (classStd σPos σNeg y) χ z m (labelSign y * b)) (gaussianReal 0 1))
    {B : Bool → ℝ → ℝ} (hB_int : ∀ y, Integrable (B y) (gaussianReal 0 1))
    (hB_bound : ∀ y, ∀ᵐ z ∂gaussianReal 0 1, ∀ m' ∈ Metric.ball m δ, (vFam y χ m' z) ^ 2 ≤ B y z) :
    HasDerivAt (fun m' ↦ rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde chitilde mtilde χ m')
      (mtilde - α / Real.sqrt χ * ∑ y : Bool, classPriorProb r y / classStd σPos σNeg y *
        ∫ z : ℝ, vFam y χ m z ∂gaussianReal 0 1) m := by
  have hσ_ne : ∀ y : Bool, classStd σPos σNeg y ≠ 0 := fun y ↦ by cases y <;> simp [hσPos, hσNeg]
  refine hasDerivAt_functional_of_supG α
    (fun y ↦ ∫ z : ℝ, vFam y χ m z / (classStd σPos σNeg y * Real.sqrt χ) ∂gaussianReal 0 1)
    (C0 := -Qtilde / 2 + chitilde * χ / 2 - (mtilde ^ 2 + chitilde) / (2 * Qtilde)) (k := mtilde)
    (fun m' ↦ by simp only [rsZeroTempFunctional_def]; ring) (fun y ↦ ?_) ?_
  · let σy := classStd σPos σNeg y; let sy := reweightFactor s y
    refine hasDerivAt_integral_supG hℓ.continuous hδ (fun m' z ↦ vFam y χ m' z / (σy * Real.sqrt χ))
      (hmax_m y) (hmeas_m y) (hsup_int y) ((hmeas_m y m (Metric.mem_ball_self hδ)).mul_const _)
      (((integrable_const (1 : ℝ)).add (hB_int y)).div_const (|σy| * Real.sqrt χ)) ?_ ?_
    · filter_upwards [hB_bound y] with z hz m' hm'
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hχ_pos)]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      rw [Pi.add_apply]
      nlinarith [sq_abs (vFam y χ m' z), sq_nonneg (|vFam y χ m' z| - 1), hz m' hm']
    · exact Filter.Eventually.of_forall fun z m' hm' ↦
        (hasDerivAt_supG_m hℓ (hmax_m y z) (hdiff_m y z) hm').congr_deriv (by
          conv_rhs => rw [saddleG_maximizer_eq35 (hmax_m y z m' hm')
            (hℓ.differentiable (by norm_num) _)]
          dsimp only [sy, σy]; field_simp [hσ_ne y, (Real.sqrt_pos.mpr hχ_pos).ne'])
  · simp_rw [integral_div, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Partial derivative of `rsZeroTempFunctional` with respect to `χ` via the envelope theorem. -/
theorem hasDerivAt_rsZeroTempFunctional_chi {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 1 ℓ)
    (α b s r σPos σNeg Qtilde chitilde mtilde χ m : ℝ) {δ : ℝ} (hχ_pos : 0 < χ) (hδ : 0 < δ)
    {vFam : Bool → ℝ → ℝ → ℝ → ℝ}
    (hmax_chi : ∀ y z, ∀ χ' ∈ Metric.ball χ δ, IsMaxOn (fun u ↦ saddleG ℓ (reweightFactor s y) u
      (rsZeroTempField (classStd σPos σNeg y) χ' u z m (labelSign y * b)))
      Set.univ (vFam y χ' m z))
    (hdiff_chi : ∀ y z, ∀ χ' ∈ Metric.ball χ δ, DifferentiableAt ℝ (fun χ'' ↦ vFam y χ'' m z) χ')
    (hmeas_chi : ∀ y, ∀ χ' ∈ Metric.ball χ δ,
      AEStronglyMeasurable (fun z ↦ vFam y χ' m z) (gaussianReal 0 1))
    (hsup_int : ∀ y, Integrable (fun z ↦ rsZeroTempSupG ℓ (reweightFactor s y)
      (classStd σPos σNeg y) χ z m (labelSign y * b)) (gaussianReal 0 1))
    {B : Bool → ℝ → ℝ} (hB_int : ∀ y, Integrable (B y) (gaussianReal 0 1))
    (hB_bound : ∀ y, ∀ᵐ z ∂gaussianReal 0 1, ∀ χ' ∈ Metric.ball χ δ, (vFam y χ' m z) ^ 2 ≤ B y z) :
    HasDerivAt (fun χ' ↦ rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde chitilde mtilde χ' m)
      (chitilde / 2 - α / (2 * χ) * ∑ y : Bool, classPriorProb r y *
        ∫ z : ℝ, (vFam y χ m z) ^ 2 ∂gaussianReal 0 1) χ := by
  let δ' : ℝ := min δ (χ / 2); have hδ' : 0 < δ' := lt_min hδ (half_pos hχ_pos)
  have hball_sub := Metric.ball_subset_ball (x := χ) (min_le_left δ (χ / 2))
  have hball_pos : Metric.ball χ δ' ⊆ Set.Ioi 0 := fun χ' hχ' ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hχ'
    change 0 < χ'; linarith [min_le_right δ (χ / 2)]
  refine hasDerivAt_functional_of_supG α (fun y ↦ ∫ z : ℝ, (vFam y χ m z) ^ 2 / (2 * χ)
      ∂gaussianReal 0 1) (C0 := -Qtilde / 2 + mtilde * m - (mtilde ^ 2 + chitilde) / (2 * Qtilde))
    (k := chitilde / 2) (fun χ' ↦ by simp only [rsZeroTempFunctional_def]; ring) (fun y ↦ ?_) ?_
  · refine hasDerivAt_integral_supG hℓ.continuous hδ' (fun χ' z ↦ (vFam y χ' m z) ^ 2 / (2 * χ'))
      (fun z x hx ↦ hmax_chi y z x (hball_sub hx)) (fun x hx ↦ hmeas_chi y x (hball_sub hx))
      (hsup_int y) (((hmeas_chi y χ (Metric.mem_ball_self hδ)).pow 2).mul_const _)
      ((hB_int y).div_const χ) ?_ ?_
    · filter_upwards [hB_bound y] with z hz χ' hχ'
      have hχ'_pos : 0 < χ' := hball_pos hχ'; have hnum := hz χ' (hball_sub hχ')
      have hχ'_half : χ / 2 < χ' := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hχ'; linarith [min_le_right δ (χ / 2)]
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left ((sq_nonneg _).trans hnum) hχ_pos (by linarith))
    · exact Filter.Eventually.of_forall fun z χ' hχ' ↦ hasDerivAt_supG_chi hℓ hball_pos
        (fun x hx ↦ hmax_chi y z x (hball_sub hx)) (fun x hx ↦ hdiff_chi y z x (hball_sub hx)) hχ'
  · simp_rw [integral_div, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Equivalent derivative-squared representation of the repaired Eq. (34e) from Eq. (35). -/
theorem chitilde_eq_deriv_form_of_eos {ℓ : ℝ → ℝ}
    {α b s r σPos σNeg Qtilde chitilde mtilde χ m : ℝ} {v : Bool → ℝ → ℝ}
    (hEOS : IsEOSSolution ℓ α b s r σPos σNeg Qtilde chitilde mtilde χ m v) :
    chitilde = α * ∑ y : Bool, classPriorProb r y * classStd σPos σNeg y ^ 2 *
      reweightFactor s y ^ 2 * ∫ z : ℝ, (-deriv ℓ (rsZeroTempField
        (classStd σPos σNeg y) χ (v y z) z m (labelSign y * b))) ^ 2 ∂gaussianReal 0 1 := by
  have hchi_pos := hEOS.chi_pos; rw [hEOS.chitilde_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show (fun z : ℝ ↦ (v y z) ^ 2) = fun z : ℝ ↦ (reweightFactor s y ^ 2 *
      classStd σPos σNeg y ^ 2 * χ) * (-deriv ℓ (rsZeroTempField (classStd σPos σNeg y) χ
        (v y z) z m (labelSign y * b))) ^ 2 from funext fun z ↦ by
      conv_lhs => rw [hEOS.saddle_v y z]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hchi_pos.le], integral_const_mul]
  field_simp [hchi_pos.ne']

/-- Derivation of the full EOS system (`IsEOSSolution`, Eqs. 34a–34d, Eq. 35, and repaired
Eq. 34e) from the vanishing of all five partial derivatives of `rsZeroTempFunctional`. -/
theorem eos_of_zeroTemp_stationary {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 1 ℓ)
    {α b s r σPos σNeg Qtilde chitilde mtilde χ m δ : ℝ} (hQ_pos : 0 < Qtilde) (hχ_pos : 0 < χ)
    (hσPos : σPos ≠ 0) (hσNeg : σNeg ≠ 0) (hδ : 0 < δ) {vFam : Bool → ℝ → ℝ → ℝ → ℝ}
    (hmax_m : ∀ y z, ∀ m' ∈ Metric.ball m δ, IsMaxOn (fun u ↦ saddleG ℓ (reweightFactor s y) u
      (rsZeroTempField (classStd σPos σNeg y) χ u z m' (labelSign y * b)))
      Set.univ (vFam y χ m' z))
    (hmax_chi : ∀ y z, ∀ χ' ∈ Metric.ball χ δ, IsMaxOn (fun u ↦ saddleG ℓ (reweightFactor s y) u
      (rsZeroTempField (classStd σPos σNeg y) χ' u z m (labelSign y * b)))
      Set.univ (vFam y χ' m z))
    (hdiff_m : ∀ y z, ∀ m' ∈ Metric.ball m δ, DifferentiableAt ℝ (fun m'' ↦ vFam y χ m'' z) m')
    (hdiff_chi : ∀ y z, ∀ χ' ∈ Metric.ball χ δ, DifferentiableAt ℝ (fun χ'' ↦ vFam y χ'' m z) χ')
    (hmeas_m : ∀ y, ∀ m' ∈ Metric.ball m δ,
      AEStronglyMeasurable (fun z ↦ vFam y χ m' z) (gaussianReal 0 1))
    (hmeas_chi : ∀ y, ∀ χ' ∈ Metric.ball χ δ,
      AEStronglyMeasurable (fun z ↦ vFam y χ' m z) (gaussianReal 0 1))
    (hsup_int : ∀ y, Integrable (fun z ↦ rsZeroTempSupG ℓ (reweightFactor s y)
      (classStd σPos σNeg y) χ z m (labelSign y * b)) (gaussianReal 0 1))
    {B : Bool → ℝ → ℝ} (hB_int : ∀ y, Integrable (B y) (gaussianReal 0 1))
    (hB_bound : ∀ y, ∀ᵐ z ∂gaussianReal 0 1, (∀ m' ∈ Metric.ball m δ, (vFam y χ m' z) ^ 2 ≤ B y z)
      ∧ (∀ χ' ∈ Metric.ball χ δ, (vFam y χ' m z) ^ 2 ≤ B y z))
    (hQ_stat : deriv (fun Q' ↦
      rsZeroTempFunctional ℓ α b s r σPos σNeg Q' chitilde mtilde χ m) Qtilde = 0)
    (hmt_stat : deriv (fun m' ↦
      rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde chitilde m' χ m) mtilde = 0)
    (hct_stat : deriv (fun c' ↦
      rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde c' mtilde χ m) chitilde = 0)
    (hm_stat : deriv (fun m' ↦
      rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde chitilde mtilde χ m') m = 0)
    (hchi_stat : deriv (fun χ' ↦
      rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde chitilde mtilde χ' m) χ = 0) :
    IsEOSSolution ℓ α b s r σPos σNeg Qtilde chitilde mtilde χ m (fun y z ↦ vFam y χ m z) ∧
      chitilde = α * ∑ y : Bool, classPriorProb r y * classStd σPos σNeg y ^ 2 *
        reweightFactor s y ^ 2 * ∫ z : ℝ, (-deriv ℓ (rsZeroTempField (classStd σPos σNeg y) χ
          (vFam y χ m z) z m (labelSign y * b))) ^ 2 ∂gaussianReal 0 1 := by
  rw [(hasDerivAt_rsZeroTempFunctional_Qtilde _ _ _ _ _ _ _ _ _ _ _ _ hQ_pos.ne').deriv] at hQ_stat
  rw [(hasDerivAt_rsZeroTempFunctional_mtilde _ _ _ _ _ _ _ _ _ _ _ _ hQ_pos.ne').deriv]
    at hmt_stat
  rw [(hasDerivAt_rsZeroTempFunctional_chitilde _ _ _ _ _ _ _ _ _ _ _ _ hQ_pos.ne').deriv]
    at hct_stat
  rw [(hasDerivAt_rsZeroTempFunctional_m hℓ α b s r σPos σNeg Qtilde chitilde mtilde χ m hχ_pos
    hσPos hσNeg hδ hmax_m hdiff_m hmeas_m hsup_int hB_int
    (fun y ↦ (hB_bound y).mono fun _ hz ↦ hz.1)).deriv] at hm_stat
  rw [(hasDerivAt_rsZeroTempFunctional_chi hℓ α b s r σPos σNeg Qtilde chitilde mtilde χ m hχ_pos
    hδ hmax_chi hdiff_chi hmeas_chi hsup_int hB_int
    (fun y ↦ (hB_bound y).mono fun _ hz ↦ hz.2)).deriv] at hchi_stat
  have hQ_sq : Qtilde ^ 2 = mtilde ^ 2 + chitilde := by field_simp [hQ_pos.ne'] at hQ_stat; linarith
  have hchi_eq : χ = Qtilde⁻¹ := by field_simp [hQ_pos.ne'] at hct_stat ⊢; linarith
  have hEOS : IsEOSSolution ℓ α b s r σPos σNeg Qtilde chitilde mtilde χ m
      (fun y z ↦ vFam y χ m z) := ⟨hQ_pos, hχ_pos, hQ_sq, by linarith, hchi_eq, fun y z ↦
    saddleG_maximizer_eq35 (hmax_m y z m (Metric.mem_ball_self hδ))
      (hℓ.differentiable (by norm_num) _), by linarith,
    by field_simp [hχ_pos.ne'] at hchi_stat ⊢; linarith⟩
  exact ⟨hEOS, chitilde_eq_deriv_form_of_eos hEOS⟩

/-! ### Section 3.2: Counterexample to printed Eq. (34e) and Eq. (36) -/

/-- For any EOS solution with equal noise std `σ`, `α ≠ 0`, `χ * σ^2 ≠ 1`, and nonvanishing
second moment `∑_y r_y ∫ v_y^2 ≠ 0`, the literal printed Eq. (34e) (`IsPrintedEq34e`) fails. -/
theorem not_isPrintedEq34e_of_isEOSSolution {ℓ : ℝ → ℝ}
    {α b s r σ Qtilde chitilde mtilde χ m : ℝ} {v : Bool → ℝ → ℝ}
    (hEOS : IsEOSSolution ℓ α b s r σ σ Qtilde chitilde mtilde χ m v)
    (hα : α ≠ 0) (hχσ : χ * σ ^ 2 ≠ 1)
    (hS : ∑ y : Bool, classPriorProb r y * ∫ z : ℝ, (v y z) ^ 2 ∂gaussianReal 0 1 ≠ 0) :
    ¬ IsPrintedEq34e r σ σ chitilde α v := by
  intro hprint
  have hprint_eq : chitilde = α * ∑ y : Bool, classPriorProb r y *
    classStd σ σ y ^ 2 * ∫ z : ℝ, (v y z) ^ 2 ∂gaussianReal 0 1 :=
    (isPrintedEq34e_iff _ _ _ _ _ _).mp hprint
  rw [show ∑ y : Bool, classPriorProb r y * classStd σ σ y ^ 2 *
        ∫ z : ℝ, (v y z) ^ 2 ∂gaussianReal 0 1 = σ ^ 2 * ∑ y : Bool, classPriorProb r y *
        ∫ z : ℝ, (v y z) ^ 2 ∂gaussianReal 0 1 from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by cases y <;> simp <;> ring,
    hEOS.chitilde_eq] at hprint_eq
  have hdiff : χ⁻¹ - σ ^ 2 ≠ 0 :=
    fun h0 ↦ hχσ <| by rw [← sub_eq_zero.mp h0, mul_inv_cancel₀ hEOS.chi_pos.ne']
  exact (mul_eq_zero.mp (by linear_combination hprint_eq : α * (χ⁻¹ - σ ^ 2) *
    ∑ y : Bool, classPriorProb r y * ∫ z : ℝ, (v y z) ^ 2 ∂gaussianReal 0 1 = 0)).elim
    (fun h1 ↦ (mul_eq_zero.mp h1).elim hα hdiff) hS

private lemma integral_sq_stdGaussian : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hdef : Var[(id : ℝ → ℝ); gaussianReal 0 1] =
      ∫ z : ℝ, (z - ∫ x : ℝ, x ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 :=
    ProbabilityTheory.variance_eq_integral (Measurable.aemeasurable measurable_id)
  rw [ProbabilityTheory.integral_id_gaussianReal] at hdef
  simpa [hdef] using ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))

private lemma integral_affine_sq_stdGaussian (a c : ℝ) :
    ∫ z : ℝ, (a * (c - z)) ^ 2 ∂gaussianReal 0 1 = a ^ 2 * (c ^ 2 + 1) := by
  have h1 : Integrable (fun _ : ℝ ↦ c ^ 2) (gaussianReal 0 1) := integrable_const _
  have h2 : Integrable (fun z : ℝ ↦ 2 * c * z) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).const_mul _
  have h12 : Integrable (fun z : ℝ ↦ c ^ 2 - 2 * c * z) (gaussianReal 0 1) := h1.sub h2
  have h3 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  rw [show (fun z : ℝ ↦ (a * (c - z)) ^ 2) = fun z : ℝ ↦ a ^ 2 * (c ^ 2 - 2 * c * z + z ^ 2) by
    ext z; ring, integral_const_mul, integral_add h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const, integral_id_gaussianReal, integral_sq_stdGaussian]; simp

/-- Concrete closed-form counterexample refuting the literal printed Eq. (34e) on the
quadratic loss `ℓ(h) = (1 - h)^2 / 2` with `α = 5/3`, `b = 0`, `s = 1/2`, `r = 1/2`,
`σPos = σNeg = 1`, `Qtilde = 1/3`, `chitilde = 1/12`, `mtilde = 1/6`, `χ = 3`, `m = 1/2`. -/
theorem printed_eq34e_disproof :
    let ℓ : ℝ → ℝ := fun h ↦ (1 - h) ^ 2 / 2;
    let v : Bool → ℝ → ℝ := fun _ z ↦ (Real.sqrt 3 / 5) * (1 / 2 - z);
    IsEOSSolution ℓ (5 / 3) 0 (1 / 2) (1 / 2) 1 1 (1 / 3) (1 / 12) (1 / 6) 3 (1 / 2) v ∧
      (∀ y z, IsMaxOn (fun u ↦ saddleG ℓ (reweightFactor (1 / 2) y) u
        (rsZeroTempField (classStd 1 1 y) 3 u z (1 / 2) (labelSign y * 0))) Set.univ (v y z)) ∧
      ¬ IsPrintedEq34e (1 / 2) 1 1 (1 / 12) (5 / 3) v := by
  dsimp only; let ℓ : ℝ → ℝ := fun h ↦ (1 - h) ^ 2 / 2
  let v : Bool → ℝ → ℝ := fun _ z ↦ (Real.sqrt 3 / 5) * (1 / 2 - z)
  have hsq2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq4 : Real.sqrt 3 ^ 4 = 9 := by linear_combination (Real.sqrt 3 ^ 2 + 3) * hsq2
  have hsq3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq2]
  have hs_half (y : Bool) : reweightFactor (1 / 2) y = 1 / 2 := by cases y <;> norm_num
  have hσ_one (y : Bool) : classStd 1 1 y = 1 := by cases y <;> simp
  have hderiv (h : ℝ) : deriv ℓ h = h - 1 := by
    refine (?_ : HasDerivAt ℓ (h - 1) h).deriv
    convert (((hasDerivAt_const h (1 : ℝ)).fun_sub (hasDerivAt_id' h)).pow 2).div_const 2
      using 1; norm_num; ring
  have hmax : ∀ y z, IsMaxOn (fun u ↦ saddleG ℓ (reweightFactor (1 / 2) y) u
      (rsZeroTempField (classStd 1 1 y) 3 u z (1 / 2) (labelSign y * 0)))
      Set.univ (v y z) := fun y z u _ ↦ by
    change _ ≤ _
    simp only [saddleG_def, rsZeroTempField_def, hs_half y, hσ_one y, mul_zero, add_zero, ℓ, v]
    rw [← sub_nonneg, show (-(1 / 2 : ℝ) * (Real.sqrt 3 / 5 * (1 / 2 - z)) ^ 2 - 1 / 2 * ((1 -
        (1 * (Real.sqrt 3 * (Real.sqrt 3 / 5 * (1 / 2 - z)) + z) + 1 / 2)) ^ 2 / 2)) -
        (-(1 / 2 : ℝ) * u ^ 2 - 1 / 2 * ((1 - (1 * (Real.sqrt 3 * u + z) + 1 / 2)) ^ 2 / 2)) =
      (5 / 4 : ℝ) * (u - Real.sqrt 3 / 5 * (1 / 2 - z)) ^ 2 by
        ring_nf; simp only [hsq2, hsq4]; ring]; positivity
  have hsaddle : ∀ y z, v y z = reweightFactor (1 / 2) y * classStd 1 1 y * Real.sqrt 3 *
      (-deriv ℓ (rsZeroTempField (classStd 1 1 y) 3 (v y z) z (1 / 2) (labelSign y * 0))) := by
    intro y z; rw [hderiv, hs_half y, hσ_one y]
    simp only [rsZeroTempField_def, v, mul_zero, add_zero]; ring_nf; simp only [hsq3]; ring
  have hint_v : ∀ y : Bool, ∫ z : ℝ, v y z ∂gaussianReal 0 1 = Real.sqrt 3 / 10 := fun y ↦ by
    have hz : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    rw [show (fun z : ℝ ↦ v y z) = fun z : ℝ ↦ Real.sqrt 3 / 5 * (1 / 2 - z) from rfl,
      integral_const_mul, integral_sub (integrable_const _) hz, integral_const,
      integral_id_gaussianReal]; simp; ring
  have hint_v2 : ∫ z : ℝ, (Real.sqrt 3 / 5 * (1 / 2 - z)) ^ 2 ∂gaussianReal 0 1 = 3 / 20 := by
    rw [integral_affine_sq_stdGaussian]; linear_combination (5 / 100 : ℝ) * hsq2
  have hEOS :
      IsEOSSolution ℓ (5 / 3) 0 (1 / 2) (1 / 2) 1 1 (1 / 3) (1 / 12) (1 / 6) 3 (1 / 2) v := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hsaddle, ?_, ?_⟩
    · simp_rw [hint_v]; rw [Fintype.sum_bool]; simp
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; norm_num
    · rw [Fintype.sum_bool]; simp only [v]; rw [hint_v2]; simp; norm_num
  refine ⟨hEOS, hmax, not_isPrintedEq34e_of_isEOSSolution hEOS (by norm_num) (by norm_num) ?_⟩
  rw [Fintype.sum_bool, hint_v2]; simp; norm_num

/-- On the logistic cross-entropy loss (`crossEntropyLogisticLoss`), any measurable EOS solution
with `α > 0`, `r ∈ (0, 1)`, `s ∈ (0, 1)`, `σPos = σNeg = σ > 0`, and `χ * σ^2 ≠ 1` violates the
literal printed Eq. (34e). -/
theorem not_isPrintedEq34e_logistic_of_isEOSSolution
    {α b s r σ Qtilde chitilde mtilde χ m : ℝ} {v : Bool → ℝ → ℝ}
    (hEOS : IsEOSSolution (singleArgLoss crossEntropyLogisticLoss)
      α b s r σ σ Qtilde chitilde mtilde χ m v)
    (hα : 0 < α) (hs : s ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1) (hσ : 0 < σ)
    (hχσ : χ * σ ^ 2 ≠ 1) (hmeas : ∀ y, AEStronglyMeasurable (v y) (gaussianReal 0 1)) :
    ¬ IsPrintedEq34e r σ σ chitilde α v := by
  refine not_isPrintedEq34e_of_isEOSSolution hEOS hα.ne' hχσ ?_
  have hv_bnd : ∀ y z, 0 < v y z ∧
      v y z ≤ 2 * reweightFactor s y * classStd σ σ y * Real.sqrt χ := fun y z ↦ by
    rw [hEOS.saddle_v y z, deriv_singleArg_crossEntropyLogistic]
    have ht := abs_lt.mp (Real.abs_tanh_lt_one (rsZeroTempField (classStd σ σ y) χ
      (v y z) z m (labelSign y * b)))
    have hfac : 0 < reweightFactor s y * classStd σ σ y * Real.sqrt χ := mul_pos
      (mul_pos (by cases y <;> simp <;> linarith [hs.1, hs.2]) (by cases y <;> simp [hσ]))
      (Real.sqrt_pos.mpr hEOS.chi_pos)
    exact ⟨mul_pos hfac (by linarith [ht.2]), by nlinarith [ht.1]⟩
  have hint_pos : ∀ y : Bool, 0 < ∫ z : ℝ, (v y z) ^ 2 ∂gaussianReal 0 1 := fun y ↦ by
    have hint_sq : Integrable (fun z : ℝ ↦ (v y z) ^ 2) (gaussianReal 0 1) :=
      (integrable_const ((2 * reweightFactor s y * classStd σ σ y * Real.sqrt χ) ^ 2)).mono'
        ((hmeas y).pow 2) (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [(hv_bnd y z).1, (hv_bnd y z).2]) (hv_bnd y z).2)
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_sq, show Function.support (fun z : ℝ ↦ (v y z) ^ 2) = Set.univ from Set.ext fun z ↦
      by simp [Function.mem_support, (hv_bnd y z).1.ne'], measure_univ]; exact zero_lt_one
  refine ne_of_gt ?_; rw [Fintype.sum_bool]
  exact add_pos (mul_pos (classPriorProb_pos hr true) (hint_pos true))
    (mul_pos (classPriorProb_pos hr false) (hint_pos false))

/-- Pointwise `γ → ∞` limit of the smoothed zero-one loss Eq. (36) on all three sign branches
`h < 0`, `h = 0`, and `0 < h`. -/
theorem tendsto_smoothedZeroOneLoss (h : ℝ) :
    Tendsto (fun γ : ℝ ↦ smoothedZeroOneLoss γ h) atTop (𝓝 (zeroOnePerceptronLoss h true)) := by
  simp only [smoothedZeroOneLoss_def, zeroOnePerceptronLoss_def, labelSign_true, one_mul]
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · rw [Real.sign_of_neg hh]; simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_tanh_atBot.comp (tendsto_id.atTop_mul_const_of_neg hh))).div_const 2
  · simp [Real.sign_zero, Real.tanh_zero]
  · rw [Real.sign_of_pos hh]; simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const hh))).div_const 2

end Papers.arxiv_2409_05598
