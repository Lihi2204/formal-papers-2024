module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Barski, Rafał Łochowski, "On the reducibility of affine models with dependent Lévy
factors", arXiv:2407.21425 (v1), https://arxiv.org/abs/2407.21425. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_21425.DensityReducibility
public import Papers.arxiv_2407_21425.DensityWitness
public import Papers.arxiv_2407_21425.Reducibility

/-!
# Intended-Domain Non-Vacuity Witnesses and Compiling Source Discrepancy Counterexamples

1. **Joint Bivariate Non-Vacuity Witness (`witnessTwo_satisfies_reducibility`,
   `witnessTwo_reducibility_applies`)**: constructs an explicit non-degenerate bivariate (`d = 2`)
   infinite-variation `(3/2)`-stable affine model driven by jumps along `e₀, e₁ ∈ 𝕊^1` with
   volatility `G(x) = (max 0 x)^{2/3} e₀`, verifying that every hypothesis of Theorem 3.1
   (`reducibility_alphaStable_mu`), Corollary 3.2 (`wiener_part_vanishes_of_reducibility`),
   Corollary 3.3 (`generator_reducibility_of_spherical`), and the infinite-variation branch
   (`reducibility_of_spherical_infiniteVariation`) holds jointly.
2. **Joint 3D Jump-Density Non-Vacuity Witness (`witnessThree_satisfies_density_reducibility`,
   `witnessThree_reducibility_applies`)**: constructs an explicit three-dimensional (`d = 3`)
   `(3/2)`-stable jump density `g(x) = ‖x‖^{-9/2}` supported on the positive octant `[0, ∞)^3 \ {0}`
   with regular-closed directional support `𝒢 = 𝕊^2_+` and volatility `G(x) = (max 0 x)^{2/3} e₀`,
   verifying that every hypothesis of the repaired Theorem 3.7 (`reducibility_of_jump_density`)
   holds jointly in `d = 3`.
3. **Counterexamples for verified source notes**: `erratum_remark_laplace_gaussian_factor`,
   `erratum_infiniteVariation_G_zero_ne_zero`, `erratum_polar_weight_vanishing_at_pole`, and
   `erratum_surfaceDirectionSet_support_ne`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2407_21425

/-! ### Part 1: Non-Degenerate Bivariate `(3/2)`-Stable Infinite-Variation Witness -/

section NonVacuityWitness

/-- First standard unit vector `e₀` on `𝕊^1 ⊂ ℝ^2`. -/
def unitSphereTwoE0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp⟩

/-- Second standard unit vector `e₁` on `𝕊^1 ⊂ ℝ^2`. -/
def unitSphereTwoE1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ), by simp⟩

/-- Spherical measure `λ = δ_{e₀} + δ_{e₁}` on `𝕊^1`. -/
def witnessSphereMeasureTwo : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Measure.dirac unitSphereTwoE0 + Measure.dirac unitSphereTwoE1

/-- Radial `(3/2)`-stable Lévy measure `μ₀ = alphaStableLevyMeasure (3 / 2) 1` on `ℝ`. -/
def witnessRadialStableMeasure : Measure ℝ :=
  ProbabilityTheory.alphaStableLevyMeasure (3 / 2 : ℝ) 1

/-- Bivariate Lévy measure `ν` supported on the two positive coordinate rays `ℝ_+ e₀ ∪ ℝ_+ e₁`
with `(3/2)`-stable radial marginal `witnessRadialStableMeasure`. -/
def witnessJumpMeasureTwo : Measure (EuclideanSpace ℝ (Fin 2)) :=
  witnessRadialStableMeasure.map (fun r : ℝ ↦ r • (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2))) +
  witnessRadialStableMeasure.map (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2)))

/-- Volatility curve `G(x) = (max 0 x) ^ (2 / 3) • e₀` in `ℝ^2`. -/
def witnessVolatilityTwo (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (max 0 x) ^ ((2 : ℝ) / 3) • (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2))

private lemma unitSphereTwoE0_ne_E1 : unitSphereTwoE0 ≠ unitSphereTwoE1 := by
  intro h
  have h0 := congrArg (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
    (ξ : EuclideanSpace ℝ (Fin 2)) 0) h
  simp [unitSphereTwoE0, unitSphereTwoE1] at h0

private lemma lintegral_Ioo_rpow_eq_top {p : ℝ} (hp : p ≤ -1) :
    ∫⁻ v in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ p) = ⊤ := by
  by_contra hne
  have hae : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun v ↦ v ^ p :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ Real.rpow_nonneg hv.1.le _
  have hint : IntegrableOn (fun v : ℝ ↦ v ^ p) (Set.Ioo (0 : ℝ) 1) :=
    ⟨(by fun_prop : Measurable fun v : ℝ ↦ v ^ p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hae).mpr (lt_top_iff_ne_top.mpr hne)⟩
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint
  linarith

private lemma witnessRadialStableMeasure_sFinite :
    SFinite witnessRadialStableMeasure := by
  have hsmul : ProbabilityTheory.alphaStableLevyMeasure (3 / 2 : ℝ) 1 =
      (Real.toNNReal (1 * Real.pi / (2 * Real.Gamma (1 + (3 / 2 : ℝ)) *
        Real.sin (Real.pi * (3 / 2 : ℝ) / 2)))) •
        TauCeti.Probability.stableLevyMeasure (3 / 2 : ℝ) 1 := by
    rw [ProbabilityTheory.alphaStableLevyMeasure_eq_smul_stableLevyMeasure
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) zero_lt_one]
    rfl
  rw [witnessRadialStableMeasure, hsmul, TauCeti.Probability.stableLevyMeasure_def]
  infer_instance

private lemma witnessRadialStableMeasure_isRadial :
    IsRadialLevyMeasure witnessRadialStableMeasure := by
  have hsmul : ProbabilityTheory.alphaStableLevyMeasure (3 / 2 : ℝ) 1 =
      ENNReal.ofReal (1 * Real.pi / (2 * Real.Gamma (1 + (3 / 2 : ℝ)) *
        Real.sin (Real.pi * (3 / 2 : ℝ) / 2))) •
        TauCeti.Probability.stableLevyMeasure (3 / 2 : ℝ) 1 :=
    ProbabilityTheory.alphaStableLevyMeasure_eq_smul_stableLevyMeasure
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) zero_lt_one
  have h1 := isRadialLevyMeasure_stableLevyMeasure_one
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  rw [witnessRadialStableMeasure, hsmul]
  refine ⟨by simp [h1.1], ?_⟩
  rw [IntegrableOn, Measure.restrict_smul]
  exact h1.2.smul_measure ENNReal.ofReal_ne_top

private lemma witnessRadialStableMeasure_Ioc_top :
    ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂witnessRadialStableMeasure = ⊤ := by
  have hα02 : (3 / 2 : ℝ) ∈ Set.Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have hsin_pos : 0 < Real.sin (Real.pi * (3 / 2 : ℝ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hΓ1 : 0 < Real.Gamma (1 + (3 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  let c₀ := Real.pi / (2 * Real.Gamma (1 + (3 / 2 : ℝ)) * Real.sin (Real.pi * (3 / 2 : ℝ) / 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hsmul : ProbabilityTheory.alphaStableLevyMeasure (3 / 2 : ℝ) 1 =
      ENNReal.ofReal (1 * c₀) • TauCeti.Probability.stableLevyMeasure (3 / 2 : ℝ) 1 := by
    convert ProbabilityTheory.alphaStableLevyMeasure_eq_smul_stableLevyMeasure
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) zero_lt_one using 3
    dsimp [c₀]; ring
  let d_nn : ℝ → ℝ≥0 := fun v ↦
    ⟨TauCeti.Probability.stableLevyDensity (3 / 2 : ℝ) 1 v,
      TauCeti.Probability.stableLevyDensity_nonneg (3 / 2 : ℝ) 1 v⟩
  have hd_nn_meas : Measurable d_nn :=
    (TauCeti.Probability.measurable_stableLevyDensity_apply (3 / 2 : ℝ) 1).subtype_mk
  have hd_ofReal :
      (fun v ↦ ENNReal.ofReal (TauCeti.Probability.stableLevyDensity (3 / 2 : ℝ) 1 v)) =
      fun v ↦ (d_nn v : ℝ≥0∞) := by
    ext v; change ENNReal.ofReal (d_nn v : ℝ) = (d_nn v : ℝ≥0∞); exact ENNReal.ofReal_coe_nnreal
  rw [witnessRadialStableMeasure, hsmul, Measure.restrict_smul, lintegral_smul_measure,
    TauCeti.Probability.stableLevyMeasure_def, restrict_withDensity measurableSet_Ioc, hd_ofReal,
    lintegral_withDensity_eq_lintegral_mul _
      hd_nn_meas.coe_nnreal_ennreal ENNReal.measurable_ofReal,
    smul_eq_mul, ENNReal.mul_eq_top]
  left
  refine ⟨(ENNReal.ofReal_pos.mpr (by positivity)).ne', ?_⟩
  let C₁ := Real.Gamma (1 + (3 / 2 : ℝ)) * Real.sin (Real.pi * (3 / 2 : ℝ) / 2) / Real.pi * (1 + 1)
  have hC₁_pos : 0 < C₁ := by positivity
  have heq : ∫⁻ v in Set.Ioc (0 : ℝ) 1, (d_nn v : ℝ≥0∞) * ENNReal.ofReal v =
      ENNReal.ofReal C₁ * ∫⁻ v in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (v ^ (-(3 / 2 : ℝ))) := by
    rw [← lintegral_const_mul _
      (by fun_prop : Measurable fun v : ℝ ↦ ENNReal.ofReal (v ^ (-(3 / 2 : ℝ))))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    rw [← congrFun hd_ofReal v]
    have hterm_nn : 0 ≤ Real.Gamma (1 + 3 / 2) * Real.sin (Real.pi * (3 / 2) / 2) / Real.pi *
        (1 + 1) * v ^ (-((3 / 2 : ℝ) + 1)) := by
      have h1 :
          0 ≤ Real.Gamma (1 + 3 / 2) * Real.sin (Real.pi * (3 / 2) / 2) / Real.pi * (1 + 1) := by
        positivity
      exact mul_nonneg h1 (Real.rpow_nonneg hv.1.le _)
    rw [TauCeti.Probability.stableLevyDensity_of_ne_zero hα02 (by norm_num) hv.1.ne',
      ite_eq_left_iff.mpr (fun h ↦ absurd hv.1 h), abs_of_pos hv.1,
      ← ENNReal.ofReal_mul hterm_nn, ← ENNReal.ofReal_mul hC₁_pos.le]
    congr 1
    have hpow : v ^ (-((3 / 2 : ℝ) + 1)) * v = v ^ (-(3 / 2 : ℝ)) := by
      calc v ^ (-((3 / 2 : ℝ) + 1)) * v = v ^ (-((3 / 2 : ℝ) + 1)) * v ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = v ^ (-((3 / 2 : ℝ) + 1) + 1) := (Real.rpow_add hv.1 _ _).symm
        _ = v ^ (-(3 / 2 : ℝ)) := by congr 1; ring
    dsimp [C₁]; rw [div_eq_mul_inv, mul_assoc _ (v ^ (-((3 / 2 : ℝ) + 1))), hpow]
  have hae_ioo : (Set.Ioc (0 : ℝ) 1) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 :=
    ae_eq_set.mpr
      ⟨measure_mono_null
        (fun x hx ↦ by
          simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, not_and, not_lt] at hx
          exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 (hx.2 hx.1.1)))
        (measure_singleton 1),
       measure_mono_null
        (fun x hx ↦ by
          simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, not_and] at hx
          exact absurd (le_of_lt hx.1.2) (hx.2 hx.1.1))
        measure_empty⟩
  simp only [Pi.mul_apply] at heq ⊢
  rw [heq, ENNReal.mul_eq_top]
  left
  refine ⟨(ENNReal.ofReal_pos.mpr hC₁_pos).ne', ?_⟩
  rw [setLIntegral_congr hae_ioo]
  exact lintegral_Ioo_rpow_eq_top (by norm_num)

private lemma witnessRadialStableMeasure_Ioi_ne_zero :
    witnessRadialStableMeasure (Set.Ioi 0) ≠ 0 := by
  intro h0
  have htop := witnessRadialStableMeasure_Ioc_top
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null Set.Ioc_subset_Ioi_self h0),
    lintegral_zero_measure] at htop
  exact absurd htop (by simp)

private lemma witnessRadialStableMeasure_scale (x : ℝ) (hx : 0 < x) :
    (witnessRadialStableMeasure.map (fun r : ℝ ↦ x ^ ((2 : ℝ) / 3) * r)).restrict (Set.Ioi 0) =
      ENNReal.ofReal x • witnessRadialStableMeasure.restrict (Set.Ioi 0) := by
  have hα02 : (3 / 2 : ℝ) ∈ Set.Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have hsin_pos : 0 < Real.sin (Real.pi * (3 / 2 : ℝ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hΓ1 : 0 < Real.Gamma (1 + (3 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  let c₀ := Real.pi / (2 * Real.Gamma (1 + (3 / 2 : ℝ)) * Real.sin (Real.pi * (3 / 2 : ℝ) / 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hsmul : ProbabilityTheory.alphaStableLevyMeasure (3 / 2 : ℝ) 1 =
      ENNReal.ofReal (1 * c₀) • TauCeti.Probability.stableLevyMeasure (3 / 2 : ℝ) 1 := by
    convert ProbabilityTheory.alphaStableLevyMeasure_eq_smul_stableLevyMeasure
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) zero_lt_one using 3
    dsimp [c₀]; ring
  let s : ℝ := x ^ ((2 : ℝ) / 3)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hx _
  let C₁ := Real.Gamma (1 + (3 / 2 : ℝ)) * Real.sin (Real.pi * (3 / 2 : ℝ) / 2) / Real.pi * (1 + 1)
  ext A hA
  rw [Measure.restrict_apply hA, Measure.map_apply (measurable_const_mul s)
    (hA.inter measurableSet_Ioi), smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  rw [witnessRadialStableMeasure, hsmul, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, TauCeti.Probability.stableLevyMeasure_def,
    withDensity_apply _ ((hA.inter measurableSet_Ioi).preimage (measurable_const_mul s)),
    withDensity_apply _ (hA.inter measurableSet_Ioi)]
  rw [← lintegral_indicator ((hA.inter measurableSet_Ioi).preimage (measurable_const_mul s)),
    ← lintegral_indicator (hA.inter measurableSet_Ioi)]
  let G_fn : ℝ → ℝ≥0∞ := ((fun r : ℝ ↦ s * r) ⁻¹' (A ∩ Set.Ioi 0)).indicator
    fun r : ℝ ↦ ENNReal.ofReal (TauCeti.Probability.stableLevyDensity (3 / 2 : ℝ) 1 r)
  have hG_meas : Measurable G_fn :=
    (ENNReal.measurable_ofReal.comp
      (TauCeti.Probability.measurable_stableLevyDensity_apply (3 / 2 : ℝ) 1)).indicator
      ((hA.inter measurableSet_Ioi).preimage (measurable_const_mul s))
  have hmap_vol : volume.map (fun r : ℝ ↦ s⁻¹ * r) = ENNReal.ofReal s • volume := by
    rw [Real.map_volume_mul_left (inv_ne_zero hs_pos.ne'), inv_inv, abs_of_pos hs_pos]
  have hinv_eq : ∫⁻ r : ℝ, G_fn r = ENNReal.ofReal s⁻¹ * ∫⁻ u : ℝ, G_fn (s⁻¹ * u) := by
    rw [← lintegral_map hG_meas (measurable_const_mul s⁻¹), hmap_vol, lintegral_smul_measure,
      smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs_pos.le),
      inv_mul_cancel₀ hs_pos.ne', ENNReal.ofReal_one, one_mul]
  have hG_comp : Measurable fun u : ℝ ↦ G_fn (s⁻¹ * u) :=
    hG_meas.comp (measurable_const_mul s⁻¹)
  rw [hinv_eq, ← lintegral_const_mul _ hG_comp,
    ← mul_assoc, mul_comm (ENNReal.ofReal x) (ENNReal.ofReal (1 * c₀)), mul_assoc]
  congr 1
  have hRHS_meas : Measurable ((A ∩ Set.Ioi 0).indicator
      fun a : ℝ ↦ ENNReal.ofReal (TauCeti.Probability.stableLevyDensity (3 / 2 : ℝ) 1 a)) :=
    (ENNReal.measurable_ofReal.comp
      (TauCeti.Probability.measurable_stableLevyDensity_apply (3 / 2 : ℝ) 1)).indicator
      (hA.inter measurableSet_Ioi)
  rw [← lintegral_const_mul _ hRHS_meas]
  refine lintegral_congr fun u ↦ ?_
  dsimp only [G_fn]
  have hmem_iff : s⁻¹ * u ∈ (fun r : ℝ ↦ s * r) ⁻¹' (A ∩ Set.Ioi 0) ↔ u ∈ A ∩ Set.Ioi 0 := by
    simp only [Set.mem_preimage, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  by_cases hu : u ∈ A ∩ Set.Ioi 0
  · have hr_pos : 0 < s⁻¹ * u := mul_pos (inv_pos.mpr hs_pos) hu.2
    have hu_pos : 0 < u := hu.2
    rw [Set.indicator_of_mem (hmem_iff.mpr hu), Set.indicator_of_mem hu,
      TauCeti.Probability.stableLevyDensity_of_ne_zero hα02 (by norm_num) hr_pos.ne',
      TauCeti.Probability.stableLevyDensity_of_ne_zero hα02 (by norm_num) hu_pos.ne',
      ite_eq_left_iff.mpr (fun h ↦ absurd hr_pos h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hu_pos h),
      abs_of_pos hr_pos, abs_of_pos hu_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hs_pos.le), ← ENNReal.ofReal_mul hx.le]
    congr 1
    rw [Real.mul_rpow (inv_nonneg.mpr hs_pos.le) hu.2.le, Real.inv_rpow hs_pos.le,
      ← Real.rpow_neg hs_pos.le, neg_neg]
    have hspow : s⁻¹ * s ^ ((3 / 2 : ℝ) + 1) = x := by
      have hs1 : s⁻¹ = s ^ (-1 : ℝ) := (Real.rpow_neg_one s).symm
      calc s⁻¹ * s ^ ((3 / 2 : ℝ) + 1)
          = s ^ (-1 : ℝ) * s ^ ((3 / 2 : ℝ) + 1) := by rw [hs1]
        _ = s ^ (-1 + ((3 / 2 : ℝ) + 1)) := (Real.rpow_add hs_pos _ _).symm
        _ = (x ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by dsimp [s]; congr 1; norm_num
        _ = x ^ (((2 : ℝ) / 3) * ((3 : ℝ) / 2)) := (Real.rpow_mul hx.le _ _).symm
        _ = x := by norm_num
    calc s⁻¹ * (C₁ * (s ^ ((3 / 2 : ℝ) + 1) * u ^ (-((3 / 2 : ℝ) + 1))))
        = (s⁻¹ * s ^ ((3 / 2 : ℝ) + 1)) * (C₁ * u ^ (-((3 / 2 : ℝ) + 1))) := by ring
      _ = x * (C₁ * u ^ (-((3 / 2 : ℝ) + 1))) := by rw [hspow]
  · rw [Set.indicator_of_notMem (fun hm ↦ hu (hmem_iff.mp hm)), Set.indicator_of_notMem hu,
      mul_zero, mul_zero]

/-- **Joint Non-Vacuity Theorem**: the bivariate `(3/2)`-stable model
`(Q = 0, ν = witnessJumpMeasureTwo, F(x) = -x + 1, G = witnessVolatilityTwo, a = -1, b = 1, c = 0,
μ = witnessRadialStableMeasure)` with spherical decomposition
`(witnessSphereMeasureTwo, fun _ ↦ witnessRadialStableMeasure)` satisfies **every** hypothesis of
Theorem 3.1 (`reducibility_alphaStable_mu`), Corollary 3.2
(`wiener_part_vanishes_of_reducibility`), Corollary 3.3 (`generator_reducibility_of_spherical`), and
the infinite-variation branch (`reducibility_of_spherical_infiniteVariation`). -/
theorem witnessTwo_satisfies_reducibility :
    IsLevyMartingaleMeasure witnessJumpMeasureTwo ∧
    IsAffineGeneratingModel (0 : Matrix (Fin 2) (Fin 2) ℝ) witnessJumpMeasureTwo
      (fun x ↦ -x + 1) witnessVolatilityTwo (-1) 1 0 witnessRadialStableMeasure ∧
    HasSphericalDecomposition witnessJumpMeasureTwo witnessSphereMeasureTwo
      (fun _ ↦ witnessRadialStableMeasure) ∧
    (∀ ξ ∈ witnessSphereMeasureTwo.support, IsRadialLevyMeasure witnessRadialStableMeasure) ∧
    HasUniformRadialLaplaceComparability witnessSphereMeasureTwo
      (fun _ ↦ witnessRadialStableMeasure) 1 ∧
    (infiniteVariationDirections witnessSphereMeasureTwo (fun _ ↦ witnessRadialStableMeasure) ⊆
      (witnessSphereMeasureTwo.restrict
        (infiniteVariationDirections witnessSphereMeasureTwo
          (fun _ ↦ witnessRadialStableMeasure))).support) ∧
    Submodule.span ℝ ((↑) '' infiniteVariationDirections witnessSphereMeasureTwo
      (fun _ ↦ witnessRadialStableMeasure) : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ ∧
    ContinuousOn witnessVolatilityTwo (Set.Ici 0) ∧
    ‖(unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
    Tendsto (fun x : ℝ ↦ ‖witnessVolatilityTwo x‖⁻¹ • witnessVolatilityTwo x)
      (𝓝[>] 0) (𝓝 (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2))) ∧
    witnessRadialStableMeasure (Set.Ioi 0) ≠ 0 := by
  have hrad := witnessRadialStableMeasure_isRadial
  have hmeas_ray (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      Measurable (fun r : ℝ ↦ r • (ξ : EuclideanSpace ℝ (Fin 2))) :=
    measurable_id.smul measurable_const
  have hsupp_eq : witnessSphereMeasureTwo.support = {unitSphereTwoE0, unitSphereTwoE1} := by
    ext ξ
    simp only [witnessSphereMeasureTwo, Measure.mem_support_iff, add_apply,
      Measure.dirac_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      have hopen : IsOpen ({unitSphereTwoE0, unitSphereTwoE1}ᶜ :
          Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
        (isClosed_singleton.union isClosed_singleton).isOpen_compl
      exact hne (Filter.eventually_smallSets.mpr
        ⟨{unitSphereTwoE0, unitSphereTwoE1}ᶜ, hopen.mem_nhds (by simp [hnot]),
          fun u hu ↦ not_lt_of_ge (by
            have h0 : ¬ (unitSphereTwoE0 ∈ u) := fun hm ↦ (hu hm) (Or.inl rfl)
            have h1 : ¬ (unitSphereTwoE1 ∈ u) := fun hm ↦ (hu hm) (Or.inr rfl)
            simp [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1])⟩)
    · rintro (rfl | rfl) h_ev
      · obtain ⟨U, hU_nhds, hU_zero⟩ := Filter.eventually_smallSets.mp h_ev
        have hmem := mem_of_mem_nhds hU_nhds
        have hlt := hU_zero U Subset.rfl
        simp [Set.indicator_of_mem hmem] at hlt
      · obtain ⟨U, hU_nhds, hU_zero⟩ := Filter.eventually_smallSets.mp h_ev
        have hmem := mem_of_mem_nhds hU_nhds
        have hlt := hU_zero U Subset.rfl
        simp [Set.indicator_of_mem hmem] at hlt
  have hinf_eq :
      infiniteVariationDirections witnessSphereMeasureTwo (fun _ ↦ witnessRadialStableMeasure) =
        {unitSphereTwoE0, unitSphereTwoE1} := by
    ext ξ
    simp only [mem_infiniteVariationDirections, hsupp_eq, witnessRadialStableMeasure_Ioc_top,
      and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, witnessRadialStableMeasure_Ioi_ne_zero⟩
  · -- 1. `IsLevyMartingaleMeasure witnessJumpMeasureTwo`
    refine ⟨?_, ?_⟩
    · simp only [witnessJumpMeasureTwo, add_apply,
        Measure.map_apply (hmeas_ray _) (measurableSet_singleton 0)]
      have hpre (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
          (fun r : ℝ ↦ r • (ξ : EuclideanSpace ℝ (Fin 2))) ⁻¹' {0} ⊆ Set.Iic 0 := by
        intro r hr; simp only [Set.mem_preimage, Set.mem_singleton_iff, smul_eq_zero] at hr
        rcases hr with rfl | hξ0
        · exact le_rfl
        · exfalso; have h1 := mem_sphere_zero_iff_norm.mp ξ.2; simp [hξ0] at h1
      rw [measure_mono_null (hpre _) hrad.1, measure_mono_null (hpre _) hrad.1, add_zero]
    · have hint_full : Integrable (fun r : ℝ ↦ min (r ^ 2) r) witnessRadialStableMeasure := by
        rw [← Measure.restrict_compl_add_restrict
              (μ := witnessRadialStableMeasure) measurableSet_Ioi,
          Set.compl_Ioi, Measure.restrict_eq_zero.mpr hrad.1, zero_add]
        exact hrad.2
      have hint_ray (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
          Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ min (‖y‖ ^ 2) ‖y‖)
            (witnessRadialStableMeasure.map (fun r : ℝ ↦ r • (ξ : EuclideanSpace ℝ (Fin 2)))) := by
        rw [integrable_map_measure (by fun_prop) (hmeas_ray ξ).aemeasurable]
        have hcongr : (fun r : ℝ ↦ min (‖r • (ξ : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
            ‖r • (ξ : EuclideanSpace ℝ (Fin 2))‖) =ᵐ[witnessRadialStableMeasure]
            fun r : ℝ ↦ min (r ^ 2) r := by
          rw [Filter.EventuallyEq, ae_iff]
          refine measure_mono_null (fun r hr ↦ ?_) hrad.1
          by_contra hgt; simp only [Set.mem_Iic, not_le] at hgt
          apply hr
          simp [norm_smul, Real.norm_of_nonneg hgt.le, mem_sphere_zero_iff_norm.mp ξ.2]
        exact (hint_full.congr hcongr.symm).mono' (by fun_prop) (Eventually.of_forall fun r ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (norm_nonneg _))])
      exact (hint_ray _).add_measure (hint_ray _)
  · -- 2. `IsAffineGeneratingModel`
    have hG0 : witnessVolatilityTwo 0 = 0 := by simp [witnessVolatilityTwo]
    have hG0_Ioi :
        (projectedJumpMeasure witnessJumpMeasureTwo (witnessVolatilityTwo 0)).restrict
          (Set.Ioi 0) = 0 := by
      rw [hG0, projectedJumpMeasure_def]
      ext A hA
      rw [Measure.restrict_apply hA, Measure.map_apply (by fun_prop) (hA.inter measurableSet_Ioi)]
      have hemp : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ⟪(0 : EuclideanSpace ℝ (Fin 2)), y⟫) ⁻¹' (A ∩ Set.Ioi 0) = ∅ := by
        ext y; simp [inner_zero_left]
      rw [hemp, measure_empty]; simp
    have hG0_Ioi1 :
        (projectedJumpMeasure witnessJumpMeasureTwo (witnessVolatilityTwo 0)).restrict
          (Set.Ioi 1) = 0 := by
      rw [← Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi zero_le_one), hG0_Ioi,
        Measure.restrict_zero]
    refine ⟨fun _ _ ↦ by ring, ?_, ?_, le_rfl, fun _ _ ↦ by simp, ?_, ?_, hrad, ?_⟩
    · rw [IntegrableOn, hG0_Ioi1]; exact integrable_zero_measure
    · rw [hG0_Ioi1, integral_zero_measure]; exact zero_le_one
    · intro x hx
      have hGx_nn : ∀ i : Fin 2, 0 ≤ witnessVolatilityTwo x i := fun i ↦ by
        dsimp [witnessVolatilityTwo, unitSphereTwoE0]
        fin_cases i <;> simp [Real.rpow_nonneg (le_max_left 0 x)]
      have hy_nn : ∀ᵐ y ∂witnessJumpMeasureTwo, ∀ i : Fin 2, 0 ≤ y i := by
        rw [ae_iff]
        have hmeas_nonneg :
            MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | ¬ ∀ i : Fin 2, 0 ≤ y i} := by
          have heq : {y : EuclideanSpace ℝ (Fin 2) | ¬ ∀ i : Fin 2, 0 ≤ y i} =
              (⋂ i : Fin 2, {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y i})ᶜ := by
            ext y; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Set.mem_compl_iff,
              Set.mem_iInter, not_and, not_le]
          rw [heq]
          exact (MeasurableSet.iInter fun i : Fin 2 ↦
            measurableSet_le (by fun_prop) (by fun_prop)).compl
        have hray (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
            (hξ_nn : ∀ i : Fin 2, 0 ≤ (ξ : EuclideanSpace ℝ (Fin 2)) i) :
            (witnessRadialStableMeasure.map
              (fun r : ℝ ↦ r • (ξ : EuclideanSpace ℝ (Fin 2))))
              {y | ¬ ∀ i : Fin 2, 0 ≤ y i} = 0 := by
          rw [Measure.map_apply (hmeas_ray ξ) hmeas_nonneg]
          refine measure_mono_null (fun r hr ↦ ?_) hrad.1
          by_contra hgt; simp only [Set.mem_Iic, not_le] at hgt
          exact hr fun i ↦ mul_nonneg hgt.le (hξ_nn i)
        simp only [witnessJumpMeasureTwo, add_apply]
        rw [hray unitSphereTwoE0 (fun i ↦ by fin_cases i <;> simp [unitSphereTwoE0]),
          hray unitSphereTwoE1 (fun i ↦ by fin_cases i <;> simp [unitSphereTwoE1]), add_zero]
      rw [ae_iff] at hy_nn
      refine measure_mono_null (fun y (hy : ⟪witnessVolatilityTwo x, y⟫ < 0) ↦ ?_) hy_nn
      intro hy_all
      have hge : 0 ≤ ⟪witnessVolatilityTwo x, y⟫ := by
        rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy_all i) (hGx_nn i)
      linarith
    · rw [IntegrableOn, hG0_Ioi]; exact integrable_zero_measure
    · intro x hx
      rw [hG0_Ioi, zero_add]
      rcases hx.eq_or_lt with rfl | hx_pos
      · rw [hG0_Ioi, ENNReal.ofReal_zero, zero_smul]
      · have hproj_eq :
            (projectedJumpMeasure witnessJumpMeasureTwo (witnessVolatilityTwo x)).restrict
              (Set.Ioi 0) =
            (witnessRadialStableMeasure.map
              (fun r : ℝ ↦ x ^ ((2 : ℝ) / 3) * r)).restrict (Set.Ioi 0) := by
          ext A hA
          rw [Measure.restrict_apply hA, Measure.restrict_apply hA, projectedJumpMeasure_def,
            Measure.map_apply (by fun_prop) (hA.inter measurableSet_Ioi),
            Measure.map_apply (measurable_const_mul _) (hA.inter measurableSet_Ioi),
            witnessJumpMeasureTwo, add_apply,
            Measure.map_apply (hmeas_ray _)
              ((hA.inter measurableSet_Ioi).preimage (by fun_prop)),
            Measure.map_apply (hmeas_ray _)
              ((hA.inter measurableSet_Ioi).preimage (by fun_prop))]
          have hpre0 : (fun r : ℝ ↦ r • (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2))) ⁻¹'
              ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪witnessVolatilityTwo x, y⟫) ⁻¹'
                (A ∩ Set.Ioi 0)) =
              (fun r : ℝ ↦ x ^ ((2 : ℝ) / 3) * r) ⁻¹' (A ∩ Set.Ioi 0) := by
            ext r; simp [witnessVolatilityTwo, unitSphereTwoE0, max_eq_right hx_pos.le,
              PiLp.inner_apply, mul_comm]
          have hpre1 : (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) ⁻¹'
              ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪witnessVolatilityTwo x, y⟫) ⁻¹'
                (A ∩ Set.Ioi 0)) = ∅ := by
            ext r; simp [witnessVolatilityTwo, unitSphereTwoE0, unitSphereTwoE1, PiLp.inner_apply]
          rw [hpre0, hpre1, measure_empty, add_zero]
        rw [hproj_eq, witnessRadialStableMeasure_scale x hx_pos]
  · -- 3. `HasSphericalDecomposition`
    have : SFinite witnessRadialStableMeasure := witnessRadialStableMeasure_sFinite
    have hmeas_ray_int {h : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hh : Measurable h) :
        Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ∫⁻ r in Set.Ioi (0 : ℝ),
            h (r • (ξ : EuclideanSpace ℝ (Fin 2))) ∂witnessRadialStableMeasure :=
      Measurable.lintegral_prod_right'
        (f := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
          h (p.2 • (p.1 : EuclideanSpace ℝ (Fin 2))))
        (hh.comp ((continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable))
    refine ⟨by dsimp [witnessSphereMeasureTwo]; infer_instance, fun _ ↦ hrad.1,
      fun _ _ ↦ witnessRadialStableMeasure_Ioi_ne_zero,
      fun _ hh ↦ hmeas_ray_int hh, fun f hf ↦ ?_⟩
    simp only [witnessJumpMeasureTwo, witnessSphereMeasureTwo, lintegral_add_measure,
      lintegral_dirac, lintegral_map hf (hmeas_ray _)]
    have hray_int (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        ∫⁻ r, f (r • (ξ : EuclideanSpace ℝ (Fin 2))) ∂witnessRadialStableMeasure =
        ∫⁻ r in Set.Ioi (0 : ℝ), f (r • (ξ : EuclideanSpace ℝ (Fin 2)))
          ∂witnessRadialStableMeasure := by
      rw [← lintegral_add_compl (fun r : ℝ ↦ f (r • (ξ : EuclideanSpace ℝ (Fin 2))))
            measurableSet_Ioi,
        Set.compl_Ioi, Measure.restrict_eq_zero.mpr hrad.1, lintegral_zero_measure, add_zero]
    rw [hray_int unitSphereTwoE0, hray_int unitSphereTwoE1]
  · -- 4. `∀ ξ ∈ supp(λ), IsRadialLevyMeasure (γ ξ)`
    exact fun _ _ ↦ hrad
  · -- 5. `HasUniformRadialLaplaceComparability` with `K = 1`
    exact ⟨le_rfl, fun b _ _ _ _ _ ↦ by rw [one_mul]⟩
  · -- 6. `Γ_λ ⊆ supp(λ|_{Γ_λ})`
    have hres : witnessSphereMeasureTwo.restrict {unitSphereTwoE0, unitSphereTwoE1} =
        witnessSphereMeasureTwo :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
        simp [witnessSphereMeasureTwo, unitSphereTwoE0_ne_E1, unitSphereTwoE0_ne_E1.symm]))
    rw [hinf_eq, hres, hsupp_eq]
  · -- 7. `span(Γ_λ) = ℝ^2`
    rw [hinf_eq, eq_top_iff]
    intro y _
    have hy : y = y 0 • (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2)) +
        y 1 • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2)) := by
      ext i; fin_cases i <;> simp [unitSphereTwoE0, unitSphereTwoE1]
    rw [hy]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨unitSphereTwoE0, Or.inl rfl, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨unitSphereTwoE1, Or.inr rfl, rfl⟩))
  · -- 8. `ContinuousOn witnessVolatilityTwo [0, ∞)`
    unfold witnessVolatilityTwo; fun_prop
  · -- 9. `‖e₀‖ = 1`
    exact mem_sphere_zero_iff_norm.mp unitSphereTwoE0.2
  · -- 10. `‖G(x)‖⁻¹ • G(x) → e₀` as `x → 0+`
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hs_pos : 0 < (max 0 x) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le hx (le_max_right 0 x)) _
    have hnorm : ‖witnessVolatilityTwo x‖ = (max 0 x) ^ ((2 : ℝ) / 3) := by
      dsimp [witnessVolatilityTwo]
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le,
        mem_sphere_zero_iff_norm.mp unitSphereTwoE0.2, mul_one]
    rw [hnorm]
    dsimp [witnessVolatilityTwo]
    rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]

/-- Direct instantiation of `reducibility_of_spherical_infiniteVariation` on the bivariate
`(3/2)`-stable witness. -/
theorem witnessTwo_reducibility_applies :
    ∃ α : ℝ, 1 < α ∧ α < 2 ∧ ∃ σ : ℝ, 0 < σ ∧
      witnessRadialStableMeasure.restrict (Set.Ioi 0) =
        (ProbabilityTheory.alphaStableLevyMeasure α σ).restrict (Set.Ioi 0) := by
  obtain ⟨hν, hgen, hsph, hrad, hcomp, _, hspan, hG_cont, hG0_norm, hG_lim, _⟩ :=
    witnessTwo_satisfies_reducibility
  exact (reducibility_of_spherical_infiniteVariation hν hgen hsph hrad hcomp hspan hG_cont
    hG0_norm hG_lim).2.2

end NonVacuityWitness

/-! ### Part 2: Compiling Counterexamples for Verified Source Discrepancies -/

section SourceErrataCounterexamples

private lemma unitSphereTwoE0_mem_closure_open_quadrant :
    unitSphereTwoE0 ∈ closure
      {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        0 < (ξ : EuclideanSpace ℝ (Fin 2)) 0 ∧ 0 < (ξ : EuclideanSpace ℝ (Fin 2)) 1} := by
  let v_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2)) +
      ((n : ℝ) + 1)⁻¹ • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))
  have hv0 : ∀ n : ℕ, v_seq n 0 = 1 := fun n ↦ by
    simp [v_seq, unitSphereTwoE0, unitSphereTwoE1]
  have hv1 : ∀ n : ℕ, v_seq n 1 = ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    simp [v_seq, unitSphereTwoE0, unitSphereTwoE1]
  have hv_ne : ∀ n : ℕ, v_seq n ≠ 0 := fun n h0 ↦ by
    have := hv0 n; simp [h0] at this
  let ξ_seq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun n ↦
    ⟨‖v_seq n‖⁻¹ • v_seq n, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne n))]⟩
  have hξ_in : ∀ n : ℕ,
      0 < (ξ_seq n : EuclideanSpace ℝ (Fin 2)) 0 ∧
      0 < (ξ_seq n : EuclideanSpace ℝ (Fin 2)) 1 := fun n ↦ by
    have hn_pos : 0 < ‖v_seq n‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hv_ne n))
    simp only [ξ_seq, PiLp.smul_apply, smul_eq_mul, hv0 n, hv1 n, mul_one]
    exact ⟨hn_pos, mul_pos hn_pos (inv_pos.mpr (by positivity))⟩
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hv_tendsto : Tendsto v_seq atTop (𝓝 (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2))) := by
    simpa [v_seq] using
      tendsto_const_nhds.add (hinv_tendsto.smul_const (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2)))
  have hnorm_tendsto : Tendsto (fun n : ℕ ↦ ‖v_seq n‖) atTop (𝓝 1) := by
    rw [← mem_sphere_zero_iff_norm.mp unitSphereTwoE0.2]
    exact hv_tendsto.norm
  have hseq_tendsto : Tendsto ξ_seq atTop (𝓝 unitSphereTwoE0) := by
    rw [tendsto_subtype_rng]
    simpa using (hnorm_tendsto.inv₀ one_ne_zero).smul hv_tendsto
  exact mem_closure_of_tendsto hseq_tendsto (Eventually.of_forall hξ_in)

private lemma unitSphereTwoE0_mem_support_restrict_of_quadrant
    (τ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [τ.IsOpenPosMeasure]
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hS : {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      0 < (ξ : EuclideanSpace ℝ (Fin 2)) 0 ∧ 0 < (ξ : EuclideanSpace ℝ (Fin 2)) 1} ⊆ S) :
    unitSphereTwoE0 ∈ (τ.restrict S).support := by
  let U_q : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {ξ | 0 < (ξ : EuclideanSpace ℝ (Fin 2)) 0 ∧ 0 < (ξ : EuclideanSpace ℝ (Fin 2)) 1}
  have hU_open : IsOpen U_q := by
    have heq : U_q =
        {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          0 < (ξ : EuclideanSpace ℝ (Fin 2)) 0} ∩
        {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          0 < (ξ : EuclideanSpace ℝ (Fin 2)) 1} := rfl
    rw [heq]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  rw [MeasureTheory.Measure.mem_support_iff]
  intro h_ev
  obtain ⟨W, hW_nhds, hW_zero⟩ := Filter.eventually_smallSets.mp h_ev
  obtain ⟨V, hV_sub, hV_open, h0_V⟩ := _root_.mem_nhds_iff.mp hW_nhds
  obtain ⟨η, hη_V, hη_U⟩ :=
    mem_closure_iff.mp unitSphereTwoE0_mem_closure_open_quadrant V hV_open h0_V
  let O : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := V ∩ U_q
  have hO_open : IsOpen O := hV_open.inter hU_open
  have hO_sub_S : O ⊆ S := Set.inter_subset_right.trans hS
  have hO_sub_W : O ⊆ W := Set.inter_subset_left.trans hV_sub
  have hO_pos : 0 < (τ.restrict S) O := by
    rw [Measure.restrict_apply hO_open.measurableSet, Set.inter_eq_left.mpr hO_sub_S,
      pos_iff_ne_zero]
    exact hO_open.measure_ne_zero τ ⟨η, hη_V, hη_U⟩
  exact lt_irrefl _ (hO_pos.trans_le (not_lt.mp (hW_zero O hO_sub_W)))

/-- **Counterexample to Remark 2.1 (`\label{rem o rownaniu dla Laplasuf}`, eq.
`\label{wqrunek z Laplacami}`)**: for the 1D Brownian CIR generating model
`dR(t) = (-R(t) + 1) dt + √(2 R(t)) dW(t)` (`d = 1`, `Q = 1`, `ν = 0`, `c = 1`, `μ = 0`),
`IsAffineGeneratingModel` holds, and at `x = 2`, `b' = 1` we have
`J_Z(b' G(x)) = c x b'^2 = 2 ≠ 1 = c b'^2`. -/
theorem erratum_remark_laplace_gaussian_factor :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := 0
    let G : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ Real.sqrt (2 * max 0 x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    IsAffineGeneratingModel Q ν (fun x ↦ -x + 1) G (-1) 1 1 0 ∧
    levyMartingaleLaplaceExponent Q ν ((1 : ℝ) • G 2) = 2 ∧
    (1 : ℝ) * (1 : ℝ) ^ 2 = 1 := by
  dsimp only
  refine ⟨⟨fun _ _ ↦ by ring, ?_, ?_, zero_le_one, fun x hx ↦ ?_, fun _ _ ↦ by simp,
      ?_, ⟨by simp, by rw [IntegrableOn, Measure.restrict_zero]; exact integrable_zero_measure⟩,
      fun _ _ ↦ by simp [projectedJumpMeasure_def]⟩, ?_, by norm_num⟩
  · rw [IntegrableOn, projectedJumpMeasure_def]; simp
  · rw [projectedJumpMeasure_def]; simp
  · simp only [Fin.sum_univ_one, Matrix.one_apply_eq, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, one_mul, max_eq_right hx]
    have hsq : Real.sqrt (2 * x) * Real.sqrt (2 * x) = 2 * x := Real.mul_self_sqrt (by linarith)
    rw [hsq]; linarith
  · rw [IntegrableOn, projectedJumpMeasure_def]; simp
  · simp only [levyMartingaleLaplaceExponent_def, jumpLaplaceExponent_def, integral_zero_measure,
      add_zero, Fin.sum_univ_one, Matrix.one_apply_eq, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, one_mul]
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : Real.sqrt (2 * 2) * Real.sqrt (2 * 2) = 2 * 2 := Real.mul_self_sqrt (by norm_num)
    rw [hsq]; linarith

/-- **Counterexample to Section 3.1.1 (`main.tex:827`)**: in dimension `d = 3` at the north pole
`ξ = e₀ = EuclideanSpace.single 0 1` with radial density
`g(x) = if x = 0 then 0 else ‖x‖ ^ (-4 : ℝ)`,
`∫_{(0, 1]} r^3 g(r e₀) dr = +∞` while `∫_{(0, 1]} r γ_{e₀}(dr) = 0 ≠ +∞` because
`spherePolarWeight e₀ = 0`. -/
theorem erratum_polar_weight_vanishing_at_pole :
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ if x = 0 then 0 else ‖x‖ ^ (-4 : ℝ)
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
    (∫⁻ r in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (r ^ 3 * g (r • (e₀ : EuclideanSpace ℝ (Fin 3)))) = ⊤) ∧
    (∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂polarRadialMeasure g e₀ = 0) := by
  dsimp only
  have hg_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      if x = 0 then (0 : ℝ) else ‖x‖ ^ (-4 : ℝ)) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_norm.pow_const _)
  have hg_nn : ∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ if x = 0 then (0 : ℝ) else ‖x‖ ^ (-4 : ℝ) := by
    intro x; split_ifs with h0
    · exact le_rfl
    · exact Real.rpow_nonneg (norm_nonneg x) _
  refine ⟨?_, ?_⟩
  · have hcongr : ∫⁻ r in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (r ^ 3 * (if r • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0
          then (0 : ℝ) else ‖r • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ ^ (-4 : ℝ))) =
        ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-1 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hne : r • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := by
        rw [smul_ne_zero_iff]; refine ⟨hr.1.ne', ?_⟩
        intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0; simp at this
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), norm_smul, Real.norm_of_nonneg hr.1.le,
        PiLp.norm_single, norm_one, mul_one]
      congr 1
      calc r ^ 3 * r ^ (-4 : ℝ) = r ^ (3 : ℝ) * r ^ (-4 : ℝ) := by norm_cast
        _ = r ^ ((3 : ℝ) + (-4 : ℝ)) := (Real.rpow_add hr.1 _ _).symm
        _ = r ^ (-1 : ℝ) := by congr 1; norm_num
    have hae_ioo : (Set.Ioc (0 : ℝ) 1) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 :=
      ae_eq_set.mpr
        ⟨measure_mono_null
          (fun x hx ↦ by
            simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, not_and, not_lt] at hx
            exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 (hx.2 hx.1.1)))
          (measure_singleton 1),
         measure_mono_null
          (fun x hx ↦ by
            simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, not_and] at hx
            exact absurd (le_of_lt hx.1.2) (hx.2 hx.1.1))
          measure_empty⟩
    rw [hcongr, setLIntegral_congr hae_ioo]
    exact lintegral_Ioo_rpow_eq_top le_rfl
  · rw [setLIntegral_Ioc_polarRadialMeasure_ofReal (by omega : 2 ≤ 3) hg_meas hg_nn,
      spherePolarWeight_single_zero (by omega : 3 ≤ 3)]
    simp

/-- **Counterexample to Section 3 intro (`main.tex:502–527`)**: in dimension `d = 2`, conditions
`(3.4)`, `(3.8)` (`span(Γ_λ) = ℝ^2`), and `(3.7)` (`λ(Γ_λ) > 0`) on a spherical decomposition of
an affine generating Lévy martingale model do **not** alone imply `G(0) = 0` prior to imposing
`(3.12)` (`HasUniformRadialLaplaceComparability`) or `Γ_λ ⊆ supp(λ|_{Γ_λ})`. -/
theorem erratum_infiniteVariation_G_zero_ne_zero :
    let hd : 2 ≤ 2 := le_rfl
    let Q₁ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      {ξ | 0 ≤ (ξ : EuclideanSpace ℝ (Fin 2)) 0 ∧ 0 ≤ (ξ : EuclideanSpace ℝ (Fin 2)) 1}
    let S_pair : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      {unitSphereTwoE0, unitSphereTwoE1}
    let lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      Measure.dirac unitSphereTwoE1 + (sphericalSurfaceMeasure 2 hd).restrict Q₁
    let γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Measure ℝ :=
      fun ξ ↦ S_pair.indicator (fun _ ↦ witnessRadialStableMeasure) ξ +
        S_pairᶜ.indicator (fun _ ↦ Measure.dirac 1) ξ
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      witnessRadialStableMeasure.map
        (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) +
      ((sphericalSurfaceMeasure 2 hd).restrict Q₁).map Subtype.val
    let G : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2))
    IsLevyMartingaleMeasure ν ∧
    IsAffineGeneratingModel (0 : Matrix (Fin 2) (Fin 2) ℝ) ν (fun _ ↦ 1) G 0 1 0 0 ∧
    HasSphericalDecomposition ν lam γ ∧
    (∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ)) ∧
    Submodule.span ℝ
      ((↑) '' infiniteVariationDirections lam γ : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ ∧
    0 < lam (infiniteVariationDirections lam γ) ∧
    G 0 ≠ 0 := by
  dsimp only
  have hd : 2 ≤ 2 := le_rfl
  let Q₁ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {ξ | 0 ≤ (ξ : EuclideanSpace ℝ (Fin 2)) 0 ∧ 0 ≤ (ξ : EuclideanSpace ℝ (Fin 2)) 1}
  let S_pair : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {unitSphereTwoE0, unitSphereTwoE1}
  let σ₁ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (sphericalSurfaceMeasure 2 hd).restrict Q₁
  let lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Measure.dirac unitSphereTwoE1 + σ₁
  let γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Measure ℝ :=
    fun ξ ↦ S_pair.indicator (fun _ ↦ witnessRadialStableMeasure) ξ +
      S_pairᶜ.indicator (fun _ ↦ Measure.dirac 1) ξ
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    witnessRadialStableMeasure.map
      (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) +
    σ₁.map Subtype.val
  let G : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2))
  have hγ_mem {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} (h : ξ ∈ S_pair) :
      γ ξ = witnessRadialStableMeasure := by
    dsimp [γ]
    rw [Set.indicator_of_mem h, Set.indicator_of_notMem (show ξ ∉ S_pairᶜ by simp [h]), add_zero]
  have hγ_nmem {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} (h : ξ ∉ S_pair) :
      γ ξ = Measure.dirac 1 := by
    dsimp [γ]
    rw [Set.indicator_of_notMem h, Set.indicator_of_mem h, zero_add]
  have hrad := witnessRadialStableMeasure_isRadial
  have hmeas_ray1 : Measurable (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) :=
    measurable_id.smul measurable_const
  have hdirac_rad : IsRadialLevyMeasure (Measure.dirac (1 : ℝ)) :=
    ⟨by simp, (integrable_dirac (a := (1 : ℝ)) (f := fun r : ℝ ↦ min (r ^ 2) r)
      (by simp)).integrableOn⟩
  have hσ₁_pair_zero : σ₁ {unitSphereTwoE0, unitSphereTwoE1} = 0 := by
    have hsing_zero (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        {w : EuclideanSpace ℝ (Fin 2)}
        (hw : w ∉ Submodule.span ℝ {(η : EuclideanSpace ℝ (Fin 2))}) :
        sphericalSurfaceMeasure 2 hd {η} = 0 := by
      have hne_top : Submodule.span ℝ {(η : EuclideanSpace ℝ (Fin 2))} ≠ ⊤ := fun htop ↦
        hw (htop.symm ▸ Submodule.mem_top)
      refine measure_mono_null (fun ξ hξ ↦ ?_)
        (sphericalSurfaceMeasure_subspace_inter_eq_zero hd hne_top)
      rw [Set.mem_singleton_iff.mp hξ]
      exact Submodule.subset_span (Set.mem_singleton _)
    have h0_zero : sphericalSurfaceMeasure 2 hd {unitSphereTwoE0} = 0 := by
      refine hsing_zero unitSphereTwoE0 (w := (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) ?_
      rw [Submodule.mem_span_singleton]
      rintro ⟨c, hc⟩
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
      simp [unitSphereTwoE0, unitSphereTwoE1] at h1
    have h1_zero : sphericalSurfaceMeasure 2 hd {unitSphereTwoE1} = 0 := by
      refine hsing_zero unitSphereTwoE1 (w := (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2))) ?_
      rw [Submodule.mem_span_singleton]
      rintro ⟨c, hc⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
      simp [unitSphereTwoE0, unitSphereTwoE1] at h0
    have hunion : ({unitSphereTwoE0, unitSphereTwoE1} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
        {unitSphereTwoE0} ∪ {unitSphereTwoE1} := rfl
    dsimp [σ₁]
    rw [hunion, Measure.restrict_apply
      ((isClosed_singleton.union isClosed_singleton).measurableSet)]
    exact measure_mono_null Set.inter_subset_left (measure_union_null h0_zero h1_zero)
  have he0_supp : unitSphereTwoE0 ∈ lam.support := by
    have hsub : σ₁.support ⊆ lam.support := by
      intro ξ hξ
      rw [MeasureTheory.Measure.mem_support_iff] at hξ ⊢
      intro hev
      exact hξ (hev.mono fun u hu hpos ↦ hu (lt_of_lt_of_le hpos (le_add_left le_rfl)))
    exact hsub (unitSphereTwoE0_mem_support_restrict_of_quadrant
      (sphericalSurfaceMeasure 2 hd) fun ξ hξ ↦ ⟨hξ.1.le, hξ.2.le⟩)
  have he1_supp : unitSphereTwoE1 ∈ lam.support := by
    rw [MeasureTheory.Measure.mem_support_iff]
    intro hev
    obtain ⟨W, hW_nhds, hW_zero⟩ := Filter.eventually_smallSets.mp hev
    have hmem : unitSphereTwoE1 ∈ W := mem_of_mem_nhds hW_nhds
    have hlt := hW_zero W Subset.rfl
    simp [lam, Set.indicator_of_mem hmem] at hlt
  have he0_inf : unitSphereTwoE0 ∈ infiniteVariationDirections lam γ := by
    refine ⟨he0_supp, ?_⟩
    rw [hγ_mem (Or.inl rfl)]
    exact witnessRadialStableMeasure_Ioc_top
  have he1_inf : unitSphereTwoE1 ∈ infiniteVariationDirections lam γ := by
    refine ⟨he1_supp, ?_⟩
    rw [hγ_mem (Or.inr rfl)]
    exact witnessRadialStableMeasure_Ioc_top
  change IsLevyMartingaleMeasure ν ∧
    IsAffineGeneratingModel (0 : Matrix (Fin 2) (Fin 2) ℝ) ν (fun _ ↦ 1) G 0 1 0 0 ∧
    HasSphericalDecomposition ν lam γ ∧
    (∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ)) ∧
    Submodule.span ℝ
      ((↑) '' infiniteVariationDirections lam γ : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ ∧
    0 < lam (infiniteVariationDirections lam γ) ∧
    G 0 ≠ 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `IsLevyMartingaleMeasure ν`
    refine ⟨?_, ?_⟩
    · dsimp [ν]
      rw [add_apply,
        Measure.map_apply hmeas_ray1 (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))),
        Measure.map_apply measurable_subtype_coe
          (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2)))]
      have hpre1 : (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) ⁻¹' {0} ⊆
          Set.Iic 0 := by
        intro r hr; simp only [Set.mem_preimage, Set.mem_singleton_iff, smul_eq_zero] at hr
        rcases hr with rfl | h0
        · exact le_rfl
        · exfalso; have h1 := mem_sphere_zero_iff_norm.mp unitSphereTwoE1.2; simp [h0] at h1
      have hpre2 : (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          EuclideanSpace ℝ (Fin 2)) ⁻¹' {0} = ∅ := by
        ext ξ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro h0; have h1 := mem_sphere_zero_iff_norm.mp ξ.2; simp [h0] at h1
      rw [measure_mono_null hpre1 hrad.1, hpre2, measure_empty, add_zero]
    · have hint_full : Integrable (fun r : ℝ ↦ min (r ^ 2) r) witnessRadialStableMeasure := by
        rw [← Measure.restrict_compl_add_restrict
              (μ := witnessRadialStableMeasure) measurableSet_Ioi,
          Set.compl_Ioi, Measure.restrict_eq_zero.mpr hrad.1, zero_add]
        exact hrad.2
      have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ min (‖y‖ ^ 2) ‖y‖)
          (witnessRadialStableMeasure.map
            (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2)))) := by
        rw [integrable_map_measure (by fun_prop) hmeas_ray1.aemeasurable]
        have hcongr : (fun r : ℝ ↦ min (‖r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
            ‖r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))‖) =ᵐ[witnessRadialStableMeasure]
            fun r : ℝ ↦ min (r ^ 2) r := by
          rw [Filter.EventuallyEq, ae_iff]
          refine measure_mono_null (fun r hr ↦ ?_) hrad.1
          by_contra hgt; simp only [Set.mem_Iic, not_le] at hgt
          apply hr
          simp [norm_smul, Real.norm_of_nonneg hgt.le,
            mem_sphere_zero_iff_norm.mp unitSphereTwoE1.2]
        exact (hint_full.congr hcongr.symm).mono' (by fun_prop) (Eventually.of_forall fun r ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (norm_nonneg _))])
      have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ min (‖y‖ ^ 2) ‖y‖)
          (σ₁.map Subtype.val) := by
        have : IsFiniteMeasure σ₁ := by dsimp [σ₁]; infer_instance
        rw [integrable_map_measure (by fun_prop) measurable_subtype_coe.aemeasurable]
        refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [mem_sphere_zero_iff_norm.mp ξ.2]; norm_num
      exact hint1.add_measure hint2
  · -- 2. `IsAffineGeneratingModel`
    have hmeas_G0 : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫ := by fun_prop
    have hproj_Ioi1 : (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 1) = 0 := by
      ext A hA
      rw [Measure.restrict_apply hA, FunLike.coe_zero, Pi.zero_apply, projectedJumpMeasure_def,
        Measure.map_apply hmeas_G0 (hA.inter measurableSet_Ioi)]
      change (witnessRadialStableMeasure.map
        (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) + σ₁.map Subtype.val)
        ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫) ⁻¹' (A ∩ Set.Ioi 1)) = 0
      rw [add_apply,
        Measure.map_apply hmeas_ray1 ((hA.inter measurableSet_Ioi).preimage hmeas_G0),
        Measure.map_apply measurable_subtype_coe
          ((hA.inter measurableSet_Ioi).preimage hmeas_G0)]
      have hp1 : (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) ⁻¹'
          ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫) ⁻¹' (A ∩ Set.Ioi 1)) = ∅ := by
        ext r; simp [G, unitSphereTwoE0, unitSphereTwoE1, PiLp.inner_apply]
      have hp2 : (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          EuclideanSpace ℝ (Fin 2)) ⁻¹'
          ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫) ⁻¹' (A ∩ Set.Ioi 1)) = ∅ := by
        ext ξ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hgt
        have hle : ⟪G 0, (ξ : EuclideanSpace ℝ (Fin 2))⟫ ≤ 1 := by
          calc ⟪G 0, (ξ : EuclideanSpace ℝ (Fin 2))⟫
              ≤ ‖G 0‖ * ‖(ξ : EuclideanSpace ℝ (Fin 2))‖ := real_inner_le_norm _ _
            _ = 1 := by
              dsimp [G]
              rw [mem_sphere_zero_iff_norm.mp unitSphereTwoE0.2,
                mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
        linarith
      rw [hp1, hp2, measure_empty, measure_empty, add_zero]
    refine ⟨fun _ _ ↦ by ring, ?_, ?_, le_rfl, fun _ _ ↦ by simp, ?_, ?_,
      ⟨by simp, by rw [IntegrableOn, Measure.restrict_zero]; exact integrable_zero_measure⟩,
      fun _ _ ↦ by dsimp [G]; simp⟩
    · rw [IntegrableOn, hproj_Ioi1]; exact integrable_zero_measure
    · rw [hproj_Ioi1, integral_zero_measure]; exact zero_le_one
    · intro x _
      have hneg_meas : MeasurableSet
          {y : EuclideanSpace ℝ (Fin 2) | ⟪G x, y⟫ < 0} :=
        measurableSet_lt (by fun_prop) measurable_const
      dsimp [ν]
      rw [add_apply, Measure.map_apply hmeas_ray1 hneg_meas,
        Measure.map_apply measurable_subtype_coe hneg_meas]
      have hn1 : (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) ⁻¹'
          {y : EuclideanSpace ℝ (Fin 2) | ⟪G x, y⟫ < 0} = ∅ := by
        ext r; simp [G, unitSphereTwoE0, unitSphereTwoE1, PiLp.inner_apply]
      have hn2 : σ₁ ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          EuclideanSpace ℝ (Fin 2)) ⁻¹'
          {y : EuclideanSpace ℝ (Fin 2) | ⟪G x, y⟫ < 0}) = 0 := by
        dsimp [σ₁]
        change ((sphericalSurfaceMeasure 2 hd).restrict Q₁)
          (Subtype.val ⁻¹' {y : EuclideanSpace ℝ (Fin 2) | ⟪G x, y⟫ < 0}) = 0
        rw [Measure.restrict_apply (hneg_meas.preimage measurable_subtype_coe)]
        have hemp : ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
            EuclideanSpace ℝ (Fin 2)) ⁻¹'
            {y : EuclideanSpace ℝ (Fin 2) | ⟪G x, y⟫ < 0}) ∩ Q₁ = ∅ := by
          ext ξ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hlt hQ
          have hge : 0 ≤ ⟪G x, (ξ : EuclideanSpace ℝ (Fin 2))⟫ := by
            dsimp [G, unitSphereTwoE0]
            rw [PiLp.inner_apply, Fin.sum_univ_two]
            simp [hQ.1]
          linarith
        rw [hemp, measure_empty]
      rw [hn1, measure_empty, hn2, add_zero]
    · -- `IntegrableOn (fun v ↦ v) (Ioi 0) (projectedJumpMeasure ν (G 0))`
      have hproj_eq : (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0) =
          ((σ₁.map Subtype.val).map (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫)).restrict
            (Set.Ioi 0) := by
        ext A hA
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA, projectedJumpMeasure_def,
          Measure.map_apply hmeas_G0 (hA.inter measurableSet_Ioi),
          Measure.map_apply hmeas_G0 (hA.inter measurableSet_Ioi)]
        change (witnessRadialStableMeasure.map
          (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) + σ₁.map Subtype.val)
          ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫) ⁻¹' (A ∩ Set.Ioi 0)) = _
        rw [add_apply,
          Measure.map_apply hmeas_ray1 ((hA.inter measurableSet_Ioi).preimage hmeas_G0)]
        have hp1 : (fun r : ℝ ↦ r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))) ⁻¹'
            ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫) ⁻¹' (A ∩ Set.Ioi 0)) = ∅ := by
          ext r; simp [G, unitSphereTwoE0, unitSphereTwoE1, PiLp.inner_apply]
        rw [hp1, measure_empty, zero_add]
      rw [IntegrableOn, hproj_eq]
      have : IsFiniteMeasure σ₁ := by dsimp [σ₁]; infer_instance
      have : IsFiniteMeasure ((σ₁.map Subtype.val).map
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫)) :=
        Measure.isFiniteMeasure_map _ _
      have : IsFiniteMeasure (((σ₁.map Subtype.val).map
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫)).restrict (Set.Ioi 0)) :=
        inferInstance
      refine Integrable.of_bound (by fun_prop) 1 ?_
      have hcompl_zero : (((σ₁.map Subtype.val).map
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫)).restrict (Set.Ioi 0))
          (Set.Ioc 0 1)ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioc.compl,
          Measure.map_apply (by fun_prop) (measurableSet_Ioc.compl.inter measurableSet_Ioi),
          Measure.map_apply measurable_subtype_coe
            ((measurableSet_Ioc.compl.inter measurableSet_Ioi).preimage (by fun_prop))]
        have hemp : (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
            EuclideanSpace ℝ (Fin 2)) ⁻¹'
            ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪G 0, y⟫) ⁻¹'
              ((Set.Ioc 0 1)ᶜ ∩ Set.Ioi 0)) = ∅ := by
          ext ξ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioc,
            Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and]
          intro hnot hpos
          have hle : ⟪G 0, (ξ : EuclideanSpace ℝ (Fin 2))⟫ ≤ 1 := by
            calc ⟪G 0, (ξ : EuclideanSpace ℝ (Fin 2))⟫
                ≤ ‖G 0‖ * ‖(ξ : EuclideanSpace ℝ (Fin 2))‖ := real_inner_le_norm _ _
              _ = 1 := by
                dsimp [G]
                rw [mem_sphere_zero_iff_norm.mp unitSphereTwoE0.2,
                  mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
          exact hnot hpos hle
        rw [hemp, measure_empty]
      filter_upwards [compl_mem_ae_iff.mpr hcompl_zero] with r hr
      have hr' : r ∈ Set.Ioc 0 1 := not_not.mp hr
      rw [Real.norm_eq_abs, abs_of_nonneg hr'.1.le]
      exact hr'.2
  · -- 3. `HasSphericalDecomposition ν lam γ`
    have : SFinite witnessRadialStableMeasure := witnessRadialStableMeasure_sFinite
    have : IsFiniteMeasure σ₁ := by dsimp [σ₁]; infer_instance
    have : IsFiniteMeasure lam := by dsimp [lam]; infer_instance
    have hpair_meas : MeasurableSet S_pair := by
      have hunion : S_pair = {unitSphereTwoE0} ∪ {unitSphereTwoE1} := rfl
      rw [hunion]
      exact (isClosed_singleton.union isClosed_singleton).measurableSet
    refine ⟨inferInstance, fun ξ ↦ ?_, fun ξ _ ↦ ?_, fun h hh ↦ ?_, fun f hf ↦ ?_⟩
    · by_cases hc : ξ ∈ S_pair
      · rw [hγ_mem hc]; exact hrad.1
      · rw [hγ_nmem hc]; simp
    · by_cases hc : ξ ∈ S_pair
      · rw [hγ_mem hc]; exact witnessRadialStableMeasure_Ioi_ne_zero
      · rw [hγ_nmem hc]; simp
    · have hfun_eq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ∫⁻ r in Set.Ioi (0 : ℝ), h (r • (ξ : EuclideanSpace ℝ (Fin 2))) ∂(γ ξ)) =
          S_pair.indicator (fun ξ ↦ ∫⁻ r in Set.Ioi (0 : ℝ),
            h (r • (ξ : EuclideanSpace ℝ (Fin 2))) ∂witnessRadialStableMeasure) +
          S_pairᶜ.indicator (fun ξ ↦ h (ξ : EuclideanSpace ℝ (Fin 2))) := by
        ext ξ; simp only [Pi.add_apply]
        by_cases hc : ξ ∈ S_pair
        · rw [hγ_mem hc, Set.indicator_of_mem hc,
            Set.indicator_of_notMem (show ξ ∉ S_pairᶜ by simp [hc]), add_zero]
        · rw [hγ_nmem hc, Set.indicator_of_notMem hc, Set.indicator_of_mem hc, zero_add,
            ← lintegral_indicator measurableSet_Ioi, lintegral_dirac,
            Set.indicator_of_mem (Set.mem_Ioi.mpr zero_lt_one), one_smul]
      rw [hfun_eq]
      refine Measurable.add ?_ ((hh.comp measurable_subtype_coe).indicator hpair_meas.compl)
      exact (Measurable.lintegral_prod_right'
        (f := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
          h (p.2 • (p.1 : EuclideanSpace ℝ (Fin 2))))
        (hh.comp ((continuous_snd.smul
          (continuous_subtype_val.comp continuous_fst)).measurable))).indicator hpair_meas
    · dsimp [ν, lam]
      simp only [lintegral_add_measure, lintegral_dirac,
        lintegral_map hf hmeas_ray1, lintegral_map hf measurable_subtype_coe]
      congr 1
      · rw [hγ_mem (Or.inr rfl),
          ← lintegral_add_compl
            (fun r : ℝ ↦ f (r • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2))))
            measurableSet_Ioi,
          Set.compl_Ioi, Measure.restrict_eq_zero.mpr hrad.1, lintegral_zero_measure, add_zero]
      · refine (lintegral_congr_ae ?_).symm
        filter_upwards [compl_mem_ae_iff.mpr hσ₁_pair_zero] with ξ hξ
        rw [hγ_nmem hξ, ← lintegral_indicator measurableSet_Ioi, lintegral_dirac,
          Set.indicator_of_mem (Set.mem_Ioi.mpr zero_lt_one), one_smul]
  · -- 4. `∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ)`
    intro ξ _
    by_cases hc : ξ ∈ S_pair
    · rw [hγ_mem hc]; exact hrad
    · rw [hγ_nmem hc]; exact hdirac_rad
  · -- 5. `span(Γ_λ) = ℝ^2`
    rw [eq_top_iff]
    intro y _
    have hy : y = y 0 • (unitSphereTwoE0 : EuclideanSpace ℝ (Fin 2)) +
        y 1 • (unitSphereTwoE1 : EuclideanSpace ℝ (Fin 2)) := by
      ext i; fin_cases i <;> simp [unitSphereTwoE0, unitSphereTwoE1]
    rw [hy]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨unitSphereTwoE0, he0_inf, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨unitSphereTwoE1, he1_inf, rfl⟩))
  · -- 6. `0 < lam (Γ_λ)`
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = (Measure.dirac unitSphereTwoE1) {unitSphereTwoE1} := by simp
      _ ≤ lam {unitSphereTwoE1} := le_self_add
      _ ≤ lam (infiniteVariationDirections lam γ) :=
          measure_mono (Set.singleton_subset_iff.mpr he1_inf)
  · -- 7. `G 0 ≠ 0`
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    dsimp [G] at h
    simp [unitSphereTwoE0] at h

/-- **Counterexample to Section 3.1.1 (`main.tex:817`)**: in dimension `d = 2` for the open upper
half-plane indicator density `g(x) = if 0 < x 1 then 1 else 0`, the directional set
`𝒢 = surfaceDirectionSet g` is the open upper semicircle `{ξ ∈ 𝕊^1 : 0 < ξ_1}`, which is not
regular-closed (`e₀ = (1, 0) ∈ supp(σ|_𝒢) \ 𝒢`), so `supp(σ|_𝒢) ≠ 𝒢`. -/
theorem erratum_surfaceDirectionSet_support_ne :
    let hd : 2 ≤ 2 := le_rfl
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if 0 < x 1 then 1 else 0
    ((sphericalSurfaceMeasure 2 hd).restrict (surfaceDirectionSet g)).support ≠
      surfaceDirectionSet g := by
  dsimp only
  have hd : 2 ≤ 2 := le_rfl
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if 0 < x 1 then 1 else 0
  have hS_eq : surfaceDirectionSet g =
      {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        0 < (ξ : EuclideanSpace ℝ (Fin 2)) 1} := by
    ext ξ; simp only [surfaceDirectionSet_def, Set.mem_ofPred_eq]
    by_cases hξ : 0 < (ξ : EuclideanSpace ℝ (Fin 2)) 1
    · simp only [hξ, iff_true]
      intro h0
      have hge : (1 : ℝ≥0∞) ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin 2))) * r ^ (2 - 1)) := by
        calc (1 : ℝ≥0∞) = volume (Set.Ioo (1 : ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
          _ = ∫⁻ _ in Set.Ioo (1 : ℝ) 2, (1 : ℝ≥0∞) := by simp
          _ ≤ ∫⁻ r in Set.Ioo (1 : ℝ) 2,
                ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin 2))) * r ^ (2 - 1)) := by
              refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
              have hr_pos : 0 < r := zero_lt_one.trans hr.1
              have hrξ : 0 < (r • (ξ : EuclideanSpace ℝ (Fin 2))) 1 := by
                simp only [PiLp.smul_apply, smul_eq_mul]
                exact mul_pos hr_pos hξ
              change 1 ≤ ENNReal.ofReal
                ((if 0 < (r • (ξ : EuclideanSpace ℝ (Fin 2))) 1 then (1 : ℝ) else 0) * r ^ 1)
              rw [pow_one, ite_eq_left_iff.mpr (fun hn ↦ absurd hrξ hn), one_mul]
              exact ENNReal.one_le_ofReal.mpr hr.1.le
          _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin 2))) * r ^ (2 - 1)) :=
              lintegral_mono_set (fun _ hr ↦ zero_lt_one.trans hr.1)
      rw [h0] at hge
      exact absurd hge (by simp)
    · simp only [hξ, iff_false, not_not]
      have hg_meas : Measurable g :=
        Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
          measurable_const measurable_const
      refine (setLIntegral_eq_zero_iff measurableSet_Ioi
        (((hg_meas.comp (measurable_id.smul measurable_const)).mul
          (measurable_id.pow_const 1)).ennreal_ofReal)).mpr ?_
      filter_upwards [] with r (hr : 0 < r)
      have hnot : ¬ (0 < (r • (ξ : EuclideanSpace ℝ (Fin 2))) 1) := by
        change ¬ (0 < r * (ξ : EuclideanSpace ℝ (Fin 2)) 1)
        exact fun hpos ↦ hξ ((mul_pos_iff_of_pos_left hr).mp hpos)
      change ENNReal.ofReal
        ((if 0 < (r • (ξ : EuclideanSpace ℝ (Fin 2))) 1 then (1 : ℝ) else 0) * r ^ 1) = 0
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), zero_mul, ENNReal.ofReal_zero]
  intro heq
  have he0_mem : unitSphereTwoE0 ∈
      ((sphericalSurfaceMeasure 2 hd).restrict (surfaceDirectionSet g)).support := by
    rw [hS_eq]
    exact unitSphereTwoE0_mem_support_restrict_of_quadrant
      (sphericalSurfaceMeasure 2 hd) fun _ h ↦ h.2
  rw [heq, hS_eq] at he0_mem
  simp [unitSphereTwoE0] at he0_mem

end SourceErrataCounterexamples

end Papers.arxiv_2407_21425
