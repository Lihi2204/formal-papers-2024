module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.CriticalLattice

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates

/-!
# Counterexamples to Lemma 10 and Lemma 11 (`arXiv:2412.21094v2`)

Formalization of the punctured critical-lattice counterexamples at `α = π`, `ν = 0`,
`Z' = vertStripLattice 0 1 \ {(0 : ℂ)} = {i k : k ∈ ℤ \ {0}}`:
1. `criticalLatticePunctured` is interpolating (`IsCylinderFockInterpolatingSet Real.pi 0 Z'`)
   with a unique (up to scalar multiple) nonzero vanishing element `criticalExtremalFun ∈
   CylinderFockSpace Real.pi 0`, giving the exact extremal distance formula
   `cylinderInterpDist Real.pi 0 Z' z = ‖criticalExtremalFun z‖ * exp (-(π / 2) ‖z‖²) /
   ‖criticalExtremalFun‖` and non-vanishing outside `cylinderLift Z'`.
2. Because `criticalExtremalFun ∈ CylinderFockSpace Real.pi 0`, its Bargmann–Fock weight decays
   uniformly to `0` as `|Im z| → ∞`. Evaluating along `z_n = 1 / 2 + i n` (which satisfies
   `1 / 2 ≤ infDist z_n (cylinderLift Z')`) refutes the uniform lower bound of Lemma 10
   (`not_lemma10_uniform_interpDist_lower_bound`).
3. Via local analytic order bounds and planar polar coordinates,
   `log (cylinderInterpDist Real.pi 0 Z' z)` is Bochner-integrable on every unit square
   `Q_n = [0, 1] × [n, n + 1]` (`n ≥ 1`), and its integral tends to `-∞` as `n → ∞`, refuting the
   square-average lower bound of Lemma 11 (`not_lemma11_integral_log_interpDist_lower_bound`).

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Lemma 10 counterexample (`L1476`–`L1525`): `not_lemma10_uniform_interpDist_lower_bound`.
- Lemma 11 counterexample (`L1529`–`L1537`, `\label{lowerInt}`):
  `integrableOn_log_interpDist_unitImSquare`, `not_lemma11_integral_log_interpDist_lower_bound`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex Gabor
open scoped Real ENNReal NNReal ComplexConjugate Pointwise lp

namespace Papers.arxiv_2412_21094

/-! ### 1. Punctured Critical Lattice and Its Unique Extremal Function -/

/-- Punctured critical vertical lattice `Z' = {i k : k ∈ ℤ \ {0}}`. -/
@[expose] def criticalLatticePunctured : Set ℂ := vertStripLattice 0 1 \ {(0 : ℂ)}

theorem criticalLatticePunctured_def :
    criticalLatticePunctured = vertStripLattice 0 1 \ {(0 : ℂ)} := rfl

@[simp]
theorem mem_criticalLatticePunctured_iff {z : ℂ} :
    z ∈ criticalLatticePunctured ↔ z ∈ vertStripLattice 0 1 ∧ z ≠ 0 := Iff.rfl

/-- `criticalLatticePunctured` is an interpolating set for `CylinderFockSpace Real.pi 0`. -/
theorem criticalLatticePunctured_isCylinderFockInterpolatingSet :
    @IsCylinderFockInterpolatingSet Real.pi 0 ⟨Real.pi_pos⟩ criticalLatticePunctured := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  exact @IsCylinderFockInterpolatingSet.subset Real.pi 0 instPi
    criticalLatticePunctured (vertStripLattice 0 1) sdiff_subset
    criticalLattice_isCylinderFockInterpolatingSet

/-- The unique (up to scaling) extremal function `G₀ ∈ CylinderFockSpace Real.pi 0` vanishing
on `criticalLatticePunctured`, defined by `ℬ^π (M_θ⁻¹ e_{0,0})`. -/
def criticalExtremalFun : @CylinderFockSpace Real.pi 0 :=
  @cylinderBargmannPi 0 (criticalLatticeMult.symm (quasiPeriodicModeBasis 0 0))

private lemma inner_thetaGabor_criticalExtremal_pre (k : ℤ) :
    ⟪thetaGaborFamily 0 (vertStripLattice 0 1)
        ⟨(k : ℂ) * Complex.I, mem_vertStripLattice_iff.mpr ⟨k, by simp⟩⟩,
      criticalLatticeMult.symm (quasiPeriodicModeBasis 0 0)⟫_ℂ =
      if k = 0 then 1 else 0 := by
  rw [← criticalLatticeMult_quasiPeriodicModeBasis k, inner_criticalLatticeMult_left,
    ContinuousLinearEquiv.apply_symm_apply]
  exact orthonormal_iff_ite.mp (quasiPeriodicModeBasis 0).orthonormal k 0

/-- `criticalExtremalFun 0 ≠ 0`, and in fact `‖criticalExtremalFun 0‖ = 1`. -/
theorem norm_criticalExtremalFun_zero : ‖criticalExtremalFun 0‖ = 1 := by
  let _instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hnorm := @norm_inner_thetaGaborFamily_eq 0 (vertStripLattice 0 1)
    ⟨((0 : ℤ) : ℂ) * Complex.I, mem_vertStripLattice_iff.mpr ⟨0, by simp⟩⟩
    (criticalLatticeMult.symm (quasiPeriodicModeBasis 0 0))
  have hin := inner_thetaGabor_criticalExtremal_pre 0
  simp only [↓reduceIte] at hin
  rw [hin, norm_one] at hnorm
  simpa [criticalExtremalFun] using hnorm.symm

/-- `criticalExtremalFun` is nonzero as a vector in `CylinderFockSpace Real.pi 0`. -/
theorem criticalExtremalFun_ne_zero : criticalExtremalFun ≠ 0 := by
  let _instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  intro h0
  have hz : criticalExtremalFun 0 = 0 := by rw [h0, RKHS.coe_zero, Pi.zero_apply]
  have hn := norm_criticalExtremalFun_zero
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

/-- `(criticalExtremalFun : ℂ → ℂ)` is nonzero. -/
theorem criticalExtremalFun_coe_ne_zero : (criticalExtremalFun : ℂ → ℂ) ≠ 0 := by
  intro h0
  have hn := norm_criticalExtremalFun_zero
  rw [congrFun h0 0, Pi.zero_apply, norm_zero] at hn
  exact zero_ne_one hn

/-- `criticalExtremalFun` vanishes on every point of `criticalLatticePunctured`. -/
theorem criticalExtremalFun_eq_zero_on (ζ : ℂ) (hζ : ζ ∈ criticalLatticePunctured) :
    criticalExtremalFun ζ = 0 := by
  let _instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  obtain ⟨hlat, hne0⟩ := mem_criticalLatticePunctured_iff.mp hζ
  obtain ⟨k, hk⟩ := mem_vertStripLattice_iff.mp hlat
  have hζ_eq : ζ = (k : ℂ) * Complex.I := by simpa using hk
  have hk_ne : k ≠ 0 := fun hk0 ↦ hne0 (by simp [hζ_eq, hk0])
  have hnorm := @norm_inner_thetaGaborFamily_eq 0 (vertStripLattice 0 1)
    ⟨((-k : ℤ) : ℂ) * Complex.I, mem_vertStripLattice_iff.mpr ⟨-k, by simp⟩⟩
    (criticalLatticeMult.symm (quasiPeriodicModeBasis 0 0))
  have hin := inner_thetaGabor_criticalExtremal_pre (-k)
  simp only [neg_eq_zero, hk_ne, ↓reduceIte] at hin
  rw [hin, norm_zero] at hnorm
  have hstar : star (((-k : ℤ) : ℂ) * Complex.I) = ζ := by
    rw [hζ_eq]; simp [Complex.conj_I]
  rw [hstar] at hnorm
  have hexp_pos : 0 < Real.exp (-(Real.pi / 2) * ‖ζ‖ ^ 2) := Real.exp_pos _
  change 0 = ‖criticalExtremalFun ζ‖ * Real.exp (-(Real.pi / 2) * ‖ζ‖ ^ 2) at hnorm
  exact norm_eq_zero.mp (eq_zero_of_ne_zero_of_mul_right_eq_zero hexp_pos.ne' hnorm.symm)

/-- Every `F : CylinderFockSpace Real.pi 0` vanishing on `criticalLatticePunctured` is a scalar
multiple of `criticalExtremalFun`. -/
theorem forall_eq_smul_criticalExtremalFun (F : @CylinderFockSpace Real.pi 0)
    (hFZ : ∀ ζ ∈ criticalLatticePunctured, F ζ = 0) :
    ∃ c : ℂ, F = c • criticalExtremalFun := by
  let _instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let f : QuasiPeriodicL2 0 := (@cylinderBargmannPi 0).symm F
  let h : QuasiPeriodicL2 0 := criticalLatticeMult f
  have hrepr : ∀ k : ℤ, k ≠ 0 → (quasiPeriodicModeBasis 0).repr h k = 0 := fun k hk ↦ by
    have hinner : (quasiPeriodicModeBasis 0).repr h k = ⟪quasiPeriodicModeBasis 0 k, h⟫_ℂ :=
      (quasiPeriodicModeBasis 0).repr_apply_apply h k
    rw [hinner]
    change ⟪quasiPeriodicModeBasis 0 k, criticalLatticeMult f⟫_ℂ = 0
    rw [← inner_criticalLatticeMult_left, criticalLatticeMult_quasiPeriodicModeBasis k]
    have hnorm := @norm_inner_thetaGaborFamily_eq 0 (vertStripLattice 0 1)
      ⟨(k : ℂ) * Complex.I, mem_vertStripLattice_iff.mpr ⟨k, by simp⟩⟩ f
    have hstar_mem : star ((k : ℂ) * Complex.I) ∈ criticalLatticePunctured := by
      refine mem_criticalLatticePunctured_iff.mpr
        ⟨mem_vertStripLattice_iff.mpr ⟨-k, by simp [Complex.conj_I]⟩, fun h0 ↦ hk ?_⟩
      have him := congrArg Complex.im h0
      simpa [Complex.conj_I] using him
    have hFg : (@cylinderBargmannPi 0 f : ℂ → ℂ) (star ((k : ℂ) * Complex.I)) = 0 := by
      rw [(@cylinderBargmannPi 0).apply_symm_apply F]
      exact hFZ _ hstar_mem
    rw [hFg, norm_zero, zero_mul] at hnorm
    exact norm_eq_zero.mp hnorm
  have hsum := (quasiPeriodicModeBasis 0).hasSum_repr h
  have hsingle : HasSum (fun k : ℤ ↦ ((quasiPeriodicModeBasis 0).repr h k) •
      quasiPeriodicModeBasis 0 k)
      (((quasiPeriodicModeBasis 0).repr h 0) • quasiPeriodicModeBasis 0 0) :=
    hasSum_single (0 : ℤ) fun k hk ↦ by rw [hrepr k hk, zero_smul]
  have hh_eq : h = ((quasiPeriodicModeBasis 0).repr h 0) • quasiPeriodicModeBasis 0 0 :=
    hsum.unique hsingle
  refine ⟨(quasiPeriodicModeBasis 0).repr h 0, ?_⟩
  have hf_eq : f = ((quasiPeriodicModeBasis 0).repr h 0) •
      criticalLatticeMult.symm (quasiPeriodicModeBasis 0 0) := by
    calc f = criticalLatticeMult.symm h := (criticalLatticeMult.symm_apply_apply f).symm
      _ = criticalLatticeMult.symm
            (((quasiPeriodicModeBasis 0).repr h 0) • quasiPeriodicModeBasis 0 0) :=
          congrArg criticalLatticeMult.symm hh_eq
      _ = ((quasiPeriodicModeBasis 0).repr h 0) •
            criticalLatticeMult.symm (quasiPeriodicModeBasis 0 0) := map_smul _ _ _
  calc F = @cylinderBargmannPi 0 f := ((@cylinderBargmannPi 0).apply_symm_apply F).symm
    _ = ((quasiPeriodicModeBasis 0).repr h 0) • criticalExtremalFun := by
        rw [hf_eq, map_smul]; rfl

/-- Exact formula for `cylinderInterpDist Real.pi 0 criticalLatticePunctured z`. -/
theorem cylinderInterpDist_criticalLatticePunctured (z : ℂ) :
    @cylinderInterpDist Real.pi 0 ⟨Real.pi_pos⟩ criticalLatticePunctured z =
      ‖criticalExtremalFun z‖ * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) / ‖criticalExtremalFun‖ := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hnorm_pos : 0 < ‖criticalExtremalFun‖ := norm_pos_iff.mpr criticalExtremalFun_ne_zero
  let val : ℝ :=
    ‖criticalExtremalFun z‖ * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) / ‖criticalExtremalFun‖
  have hub : ∀ r ∈ {r : ℝ | ∃ F : @CylinderFockSpace Real.pi 0,
      (∀ ζ ∈ criticalLatticePunctured, F ζ = 0) ∧ ‖F‖ ≤ 1 ∧
        r = ‖F z‖ * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2)}, r ≤ val := by
    rintro _ ⟨F, hFZ, hF1, rfl⟩
    obtain ⟨c, rfl⟩ := forall_eq_smul_criticalExtremalFun F hFZ
    have hc_le : ‖c‖ ≤ ‖criticalExtremalFun‖⁻¹ := by
      rw [norm_smul] at hF1
      rw [← one_div, le_div_iff₀ hnorm_pos]
      exact hF1
    rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    calc (‖c‖ * ‖criticalExtremalFun z‖) * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2)
        = ‖c‖ * (‖criticalExtremalFun z‖ * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2)) := by ring
      _ ≤ ‖criticalExtremalFun‖⁻¹ *
            (‖criticalExtremalFun z‖ * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = val := by dsimp only [val]; ring
  have hmem : val ∈ {r : ℝ | ∃ F : @CylinderFockSpace Real.pi 0,
      (∀ ζ ∈ criticalLatticePunctured, F ζ = 0) ∧ ‖F‖ ≤ 1 ∧
        r = ‖F z‖ * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2)} := by
    let F₀ : @CylinderFockSpace Real.pi 0 :=
      ((‖criticalExtremalFun‖⁻¹ : ℝ) : ℂ) • criticalExtremalFun
    refine ⟨F₀, fun ζ hζ ↦ ?_, ?_, ?_⟩
    · dsimp only [F₀]; rw [RKHS.coe_smul, Pi.smul_apply, criticalExtremalFun_eq_zero_on ζ hζ,
        smul_zero]
    · dsimp only [F₀]; rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
    · dsimp only [F₀, val]
      rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
      ring
  rw [@cylinderInterpDist_def Real.pi 0 instPi]
  exact le_antisymm (csSup_le ⟨val, hmem⟩ hub) (le_csSup ⟨val, hub⟩ hmem)

/-- Outside the integer horizontal lift `cylinderLift criticalLatticePunctured`,
`criticalExtremalFun z ≠ 0`. -/
theorem criticalExtremalFun_ne_zero_of_notMem_cylinderLift {z : ℂ}
    (hz : z ∉ cylinderLift criticalLatticePunctured) : criticalExtremalFun z ≠ 0 := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hpos : 0 < @cylinderInterpDist Real.pi 0 instPi criticalLatticePunctured z :=
    @cylinderInterpDist_pos_of_exists_ne_zero_eq_zero_on Real.pi 0 instPi
      criticalLatticePunctured criticalExtremalFun criticalExtremalFun_coe_ne_zero
      criticalExtremalFun_eq_zero_on z hz
  rw [cylinderInterpDist_criticalLatticePunctured z] at hpos
  intro hz0
  simp [hz0] at hpos

/-! ### 2. Uniform Vertical Decay and Refutation of Lemma 10 (`L1476`–`L1525`) -/

private lemma integrableOn_criticalExtremal_strip :
    IntegrableOn (fun w : ℂ ↦ Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖criticalExtremalFun w‖ ^ 2)
      cylinderStrip volume := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hint := (@integrable_cylinderGaussianMeasure_iff ℝ _ _ Real.pi
    (fun w : ℂ ↦ ‖criticalExtremalFun w‖ ^ 2)).mp
    (CylinderFockSpace.integrable_norm_sq criticalExtremalFun)
  simpa only [smul_eq_mul] using hint

private lemma tendsto_tail_integral_criticalExtremal :
    Tendsto (fun R : ℕ ↦ ∫ w in {w ∈ cylinderStrip | (R : ℝ) ≤ |w.im|},
        Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖criticalExtremalFun w‖ ^ 2) atTop (𝓝 0) := by
  let f : ℂ → ℝ := fun w ↦ Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖criticalExtremalFun w‖ ^ 2
  let seq : ℕ → ℂ → ℝ := fun R ↦ ({w : ℂ | (R : ℝ) ≤ |w.im|}).indicator f
  have hmeas_set : ∀ R : ℕ, MeasurableSet {w : ℂ | (R : ℝ) ≤ |w.im|} := fun R ↦
    measurableSet_le measurable_const continuous_im.abs.measurable
  have hrew : ∀ R : ℕ, (∫ w in {w ∈ cylinderStrip | (R : ℝ) ≤ |w.im|}, f w) =
      ∫ w in cylinderStrip, seq R w := fun R ↦ by
    have hinter : {w ∈ cylinderStrip | (R : ℝ) ≤ |w.im|} =
        cylinderStrip ∩ {w : ℂ | (R : ℝ) ≤ |w.im|} := rfl
    rw [hinter, ← setIntegral_indicator (hmeas_set R)]
  change Tendsto (fun R : ℕ ↦ ∫ w in {w ∈ cylinderStrip | (R : ℝ) ≤ |w.im|}, f w)
    atTop (𝓝 0)
  simp_rw [hrew]
  have hconv : Tendsto (fun R : ℕ ↦ ∫ w in cylinderStrip, seq R w) atTop
      (𝓝 (∫ _ in cylinderStrip, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := seq) (bound := f)
      (μ := volume.restrict cylinderStrip) (l := atTop) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun R ↦
        (integrableOn_criticalExtremal_strip.aestronglyMeasurable.indicator (hmeas_set R))
    · exact Eventually.of_forall fun R ↦ Eventually.of_forall fun w ↦ by
        dsimp only [seq]
        by_cases hw : (R : ℝ) ≤ |w.im|
        · rw [Set.indicator_of_mem hw, Real.norm_of_nonneg (by dsimp only [f]; positivity)]
        · rw [Set.indicator_of_notMem hw, norm_zero]
          dsimp only [f]; positivity
    · exact integrableOn_criticalExtremal_strip
    · exact Eventually.of_forall fun w ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |w.im|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with R hR
        have hlt : |w.im| < (R : ℝ) := hN.trans_le (Nat.cast_le.mpr hR)
        exact (Set.indicator_of_notMem (not_le.mpr hlt) f).symm
  simpa only [integral_zero] using hconv

private lemma lintegral_tail_shift_eq (R : ℝ) (k : ℤ) (H : ℂ → ℝ≥0∞)
    (hH_per : ∀ w : ℂ, H (w + 1) = H w) :
    ∫⁻ w in (fun u : ℂ ↦ u + (k : ℂ)) '' {u ∈ cylinderStrip | R ≤ |u.im|}, H w =
      ∫⁻ u in {u ∈ cylinderStrip | R ≤ |u.im|}, H u := by
  have hper_k : ∀ u : ℂ, H (u + (k : ℂ)) = H u := by
    intro u
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
        rw [Int.cast_add, Int.cast_one, ← add_assoc, hH_per, ih]
    | pred m ih =>
        rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]
        have h1 := hH_per (u + (-m : ℤ) - 1)
        rw [sub_add_cancel] at h1
        rw [← h1, ih]
  have hmp := measurePreserving_add_right (volume : Measure ℂ) (k : ℂ)
  have hemb := (Homeomorph.addRight (k : ℂ)).measurableEmbedding
  rw [← hmp.setLIntegral_comp_preimage_emb hemb H
    ((fun u : ℂ ↦ u + (k : ℂ)) '' {u ∈ cylinderStrip | R ≤ |u.im|}),
    preimage_image_eq _ (add_left_injective (k : ℂ))]
  exact setLIntegral_congr_fun
    (measurableSet_cylinderStrip.inter
      (measurableSet_le measurable_const continuous_im.abs.measurable))
    fun u _ ↦ hper_k u

private lemma norm_criticalExtremalFun_mul_exp_le_tail (R : ℕ) {z : ℂ}
    (hz : (R : ℝ) + 1 ≤ |z.im|) :
    ‖criticalExtremalFun z‖ * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) ≤
      Real.sqrt (12 / Real.pi * Real.exp Real.pi) *
        Real.sqrt (∫ w in {w ∈ cylinderStrip | (R : ℝ) ≤ |w.im|},
          Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖criticalExtremalFun w‖ ^ 2) := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let tailSet : Set ℂ := {w ∈ cylinderStrip | (R : ℝ) ≤ |w.im|}
  have htail_meas : MeasurableSet tailSet :=
    measurableSet_cylinderStrip.inter
      (measurableSet_le measurable_const continuous_im.abs.measurable)
  let F : ℂ → ℂ := criticalExtremalFun
  have hFd : Differentiable ℂ F := criticalExtremalFun.differentiable
  have hFq : IsCylinderQuasiPeriodic Real.pi 0 F := criticalExtremalFun.isCylinderQuasiPeriodic
  have hFc : Continuous F := hFd.continuous
  let U : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  let h : ℂ → ℂ := fun η ↦
    F (η + z) * Complex.exp (-(Real.pi : ℂ) * conj z * η) *
      Complex.exp (-((Real.pi / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))
  have hh_diff : Differentiable ℂ h := by fun_prop
  let H : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp (-Real.pi * ‖w‖ ^ 2)) * ‖F w‖ₑ ^ (2 : ℝ)
  have hH_eq : ∀ w : ℂ, H w = ENNReal.ofReal (Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖F w‖ ^ 2) :=
    fun w ↦ by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        ← ENNReal.rpow_two]
  have hH_per : ∀ w : ℂ, H (w + 1) = H w := fun w ↦ by
    have hform : ∀ x : ℂ, ENNReal.ofReal ((‖F x‖ * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) ^ 2) =
        H x := fun x ↦ by
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
        show (2 : ℝ) * (-(Real.pi / 2) * ‖x‖ ^ 2) = -Real.pi * ‖x‖ ^ 2 by ring,
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        ← ENNReal.rpow_two, mul_comm]
    have hsq := congrArg (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2))
      (norm_mul_exp_add_int_of_isCylinderQuasiPeriodic hFq w 1)
    simpa only [Int.cast_one, hform] using hsq
  let S : ℤ → Set ℂ := fun k ↦ (fun w : ℂ ↦ w + (k : ℂ)) '' tailSet
  let k₀ : ℤ := ⌊z.re - 1⌋
  have hsub : ball z 1 ⊆ S k₀ ∪ S (k₀ + 1) ∪ S (k₀ + 2) := fun w hw ↦ by
    have hdist_w : ‖w - z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hw1 : |w.re - z.re| < 1 := (Complex.abs_re_le_norm (w - z)).trans_lt hdist_w
    have hw2 : |w.im - z.im| < 1 := (Complex.abs_im_le_norm (w - z)).trans_lt hdist_w
    rw [abs_lt] at hw1 hw2
    have hfl_low : k₀ ≤ ⌊w.re⌋ := Int.floor_mono (by linarith)
    have hfl_up : ⌊w.re⌋ ≤ k₀ + 2 := Int.le_of_lt_add_one (by
      exact_mod_cast (by push_cast [k₀]; linarith [Int.floor_le w.re,
        Int.lt_floor_add_one (z.re - 1)] : (⌊w.re⌋ : ℝ) < (k₀ + 2 + 1 : ℤ)))
    have hw_im : (R : ℝ) ≤ |w.im| := by
      rcases le_total 0 z.im with hzim | hzim
      · rw [abs_of_nonneg hzim] at hz
        have : (R : ℝ) ≤ w.im := by linarith
        exact this.trans (le_abs_self w.im)
      · rw [abs_of_nonpos hzim] at hz
        have : (R : ℝ) ≤ -w.im := by linarith
        exact this.trans (neg_le_abs w.im)
    have hmem : w ∈ S ⌊w.re⌋ := ⟨w - (⌊w.re⌋ : ℂ),
      ⟨⟨by simp only [sub_re, intCast_re]; linarith [Int.floor_le w.re],
        by simp only [sub_re, intCast_re]; linarith [Int.lt_floor_add_one w.re]⟩,
       by simpa [sub_im, intCast_im] using hw_im⟩, by ring⟩
    rcases (show ⌊w.re⌋ = k₀ ∨ ⌊w.re⌋ = k₀ + 1 ∨ ⌊w.re⌋ = k₀ + 2 by omega) with h0 | h1 | h2
    · exact Or.inl (Or.inl (h0 ▸ hmem))
    · exact Or.inl (Or.inr (h1 ▸ hmem))
    · exact Or.inr (h2 ▸ hmem)
  have hunion : ∀ A B : Set ℂ,
      ∫⁻ w in A ∪ B, H w ≤ (∫⁻ w in A, H w) + ∫⁻ w in B, H w := fun A B ↦ by
    rw [← lintegral_add_measure]
    exact lintegral_mono' (Measure.restrict_union_le _ _) fun _ ↦ le_rfl
  let tailInt : ℝ := ∫ w in tailSet, Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖F w‖ ^ 2
  have htailInt_nn : 0 ≤ tailInt := integral_nonneg fun _ ↦ by positivity
  have htail_lint : ∫⁻ w in tailSet, H w = ENNReal.ofReal tailInt := by
    have hint_tail : IntegrableOn (fun w : ℂ ↦ Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖F w‖ ^ 2)
        tailSet volume := integrableOn_criticalExtremal_strip.mono_set (fun _ hw ↦ hw.1)
    rw [show (∫⁻ w in tailSet, H w) =
        ∫⁻ w in tailSet, ENNReal.ofReal (Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖F w‖ ^ 2) from
      setLIntegral_congr_fun htail_meas fun w _ ↦ hH_eq w]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_tail
      (Eventually.of_forall fun _ ↦ by positivity)).symm
  have hbd : ∫⁻ w in ball z 1, H w ≤ 3 * ENNReal.ofReal tailInt := by
    have hshift : ∀ k : ℤ, ∫⁻ w in S k, H w = ENNReal.ofReal tailInt := fun k ↦ by
      dsimp only [S, tailSet]
      exact (lintegral_tail_shift_eq (R : ℝ) k H hH_per).trans htail_lint
    calc ∫⁻ w in ball z 1, H w
        ≤ ∫⁻ w in S k₀ ∪ S (k₀ + 1) ∪ S (k₀ + 2), H w := lintegral_mono_set hsub
      _ ≤ (∫⁻ w in S k₀ ∪ S (k₀ + 1), H w) + ∫⁻ w in S (k₀ + 2), H w := hunion _ _
      _ ≤ ((∫⁻ w in S k₀, H w) + ∫⁻ w in S (k₀ + 1), H w) + ∫⁻ w in S (k₀ + 2), H w :=
          add_le_add (hunion _ _) le_rfl
      _ = 3 * ENNReal.ofReal tailInt := by
          rw [hshift, hshift, hshift]; ring
  have hpt : ∀ η ∈ ball (0 : ℂ) 1,
      ‖h η‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (Real.exp Real.pi) * H (η + z) := fun η hη ↦ by
    have hη_sq : ‖η‖ ^ 2 ≤ 1 := by
      have hη1 : ‖η‖ < 1 := by simpa [mem_ball_zero_iff] using hη
      nlinarith [norm_nonneg η]
    have hid : 2 * (-(Real.pi : ℂ) * conj z * η).re - Real.pi * ‖z‖ ^ 2 =
        Real.pi * ‖η‖ ^ 2 + (-Real.pi * ‖η + z‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
    have hnorm : ‖h η‖ ^ 2 ≤
        Real.exp Real.pi * (Real.exp (-Real.pi * ‖η + z‖ ^ 2) * ‖F (η + z)‖ ^ 2) := by
      dsimp only [h]
      rw [mul_assoc, norm_mul, Complex.norm_mul, Complex.norm_exp, Complex.norm_exp,
        mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat]
      have hexp : Real.exp (2 * (-(Real.pi : ℂ) * conj z * η).re) *
            Real.exp (2 * (-((Real.pi / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)).re) =
          Real.exp (Real.pi * ‖η‖ ^ 2) * Real.exp (-Real.pi * ‖η + z‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        simp only [Complex.ofReal_re, Complex.neg_re]; linarith [hid]
      calc ‖F (η + z)‖ ^ 2 * _
          = (Real.exp (Real.pi * ‖η‖ ^ 2) * Real.exp (-Real.pi * ‖η + z‖ ^ 2)) *
              ‖F (η + z)‖ ^ 2 := by rw [hexp, mul_comm]
        _ ≤ _ := by rw [← mul_assoc]; gcongr; nlinarith [Real.pi_pos]
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_two]
  have hshift : ∫⁻ η in ball (0 : ℂ) 1, H (η + z) = ∫⁻ w in ball z 1, H w := by
    have he := (Homeomorph.addRight z).measurableEmbedding
    rw [← (measurePreserving_add_right (volume : Measure ℂ) z).setLIntegral_comp_preimage_emb he H]
    congr 1; ext w; simp [add_comm]
  have hlint : ∫⁻ η in ball (0 : ℂ) 1, ‖h η‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (3 * Real.exp Real.pi * tailInt) := by
    calc ∫⁻ η in ball (0 : ℂ) 1, ‖h η‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (Real.exp Real.pi) * ∫⁻ w in ball z 1, H w := by
            rw [← hshift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_ball hpt
      _ ≤ ENNReal.ofReal (Real.exp Real.pi) * (3 * ENNReal.ofReal tailInt) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = ENNReal.ofReal (3 * Real.exp Real.pi * tailInt) := by
            rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  have hle : eLpNorm h 2 (volume.restrict (U : Set ℂ)) ≤
      ENNReal.ofReal (3 * Real.exp Real.pi * tailInt) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hh_diff.continuous.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_le_rpow hlint (by positivity)
  have hh_mem : MemLp h 2 (volume.restrict (U : Set ℂ)) :=
    hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hball : closedBall (0 : ℂ) (1 / 2) ⊆ (U : Set ℂ) := fun η hη ↦ by
    have hη' : ‖η‖ ≤ 1 / 2 := by simpa only [mem_closedBall_zero_iff] using hη
    change η ∈ ball 0 1; rw [mem_ball_zero_iff]; linarith
  have hlp := TauCeti.HolomorphicFunctions.norm_le_Lp_norm hh_diff.differentiableOn
    hh_mem.coeFn_toLp (by norm_num : (0 : ℝ) < 1 / 2) hball
  have hvol : (volume.real (ball (0 : ℂ) (1 / 2)))⁻¹ *
      ((volume (ball (0 : ℂ) (1 / 2))) ^ (1 / 2 : ℝ)).toReal = Real.sqrt (4 / Real.pi) := by
    have hvb : volume (ball (0 : ℂ) (1 / 2)) = ENNReal.ofReal (Real.pi / 4) := by
      rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [Measure.real_def, hvb, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow, ← sq_eq_sq₀ (by positivity)
      (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  have hnorm_h : ‖hh_mem.toLp h‖ ≤ Real.sqrt (3 * Real.exp Real.pi * tailInt) := by
    have htr := ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) hle
    rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow,
      ← Lp.norm_toLp h hh_mem] at htr
  have hh0 : ‖h 0‖ = ‖F z‖ * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) := by
    simp only [h, zero_add, mul_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_re]
    ring_nf
  rw [hvol, hh0] at hlp
  refine hlp.trans ((mul_le_mul_of_nonneg_left hnorm_h (by positivity)).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 3 * Real.exp Real.pi), ← mul_assoc,
    ← Real.sqrt_mul (by positivity)]
  congr 2; ring

/-- Uniform vertical decay: `cylinderInterpDist Real.pi 0 criticalLatticePunctured z → 0`
as `|z.im| → ∞`. -/
theorem eventually_cylinderInterpDist_criticalLatticePunctured_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ |z.im| →
      @cylinderInterpDist Real.pi 0 ⟨Real.pi_pos⟩ criticalLatticePunctured z < ε := by
  have hnorm_pos : 0 < ‖criticalExtremalFun‖ := norm_pos_iff.mpr criticalExtremalFun_ne_zero
  let C₀ : ℝ := Real.sqrt (12 / Real.pi * Real.exp Real.pi) / ‖criticalExtremalFun‖
  have hC₀ : 0 < C₀ := div_pos (Real.sqrt_pos.mpr (by positivity)) hnorm_pos
  have hlim := tendsto_tail_integral_criticalExtremal
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ((ε / C₀) ^ 2) (by positivity)
  refine ⟨(N : ℝ) + 1, by positivity, fun z hz ↦ ?_⟩
  have hbd := norm_criticalExtremalFun_mul_exp_le_tail N hz
  have htail_lt : ∫ w in {w ∈ cylinderStrip | (N : ℝ) ≤ |w.im|},
      Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖criticalExtremalFun w‖ ^ 2 < (ε / C₀) ^ 2 := by
    have hnn : 0 ≤ ∫ w in {w ∈ cylinderStrip | (N : ℝ) ≤ |w.im|},
        Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖criticalExtremalFun w‖ ^ 2 :=
      integral_nonneg fun _ ↦ by positivity
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    exact hdist
  have hsqrt_lt : Real.sqrt (∫ w in {w ∈ cylinderStrip | (N : ℝ) ≤ |w.im|},
      Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖criticalExtremalFun w‖ ^ 2) < ε / C₀ :=
    (Real.sqrt_lt' (div_pos hε hC₀)).mpr htail_lt
  rw [cylinderInterpDist_criticalLatticePunctured z]
  calc ‖criticalExtremalFun z‖ * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) / ‖criticalExtremalFun‖
      ≤ (Real.sqrt (12 / Real.pi * Real.exp Real.pi) *
          Real.sqrt (∫ w in {w ∈ cylinderStrip | (N : ℝ) ≤ |w.im|},
            Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖criticalExtremalFun w‖ ^ 2)) /
          ‖criticalExtremalFun‖ :=
        div_le_div_of_nonneg_right hbd hnorm_pos.le
    _ = C₀ * Real.sqrt (∫ w in {w ∈ cylinderStrip | (N : ℝ) ≤ |w.im|},
          Real.exp (-Real.pi * ‖w‖ ^ 2) * ‖criticalExtremalFun w‖ ^ 2) := by
        dsimp only [C₀]; ring
    _ < C₀ * (ε / C₀) := mul_lt_mul_of_pos_left hsqrt_lt hC₀
    _ = ε := mul_div_cancel₀ _ hC₀.ne'

/-- **Source erratum counterexample (`L1476`–`L1525`)**: Lemma 10's uniform lower bound on
`ϱ₂(z, Z)` fails at `α = π`, `ν = 0`, `Z' = criticalLatticePunctured`, `z_n = 1 / 2 + i n`,
for which `N₂(Z') < ∞` and `d(z_n, cylinderLift Z') ≥ 1 / 2`, yet `ϱ₂(z_n, Z') → 0`. -/
theorem not_lemma10_uniform_interpDist_lower_bound :
    ¬ (∀ (δ₀ ℓ₀ α : ℝ) [Fact (0 < α)], 0 < δ₀ → 0 < ℓ₀ →
        ∃ C > 0, ∀ (Z : Set ℂ) (z : ℂ),
          IsCylinderFockInterpolatingSet α 0 Z →
          cylinderInterpolatingConst α 0 Z ≤ ℓ₀ →
          z ∈ cylinderStrip →
          δ₀ ≤ Metric.infDist z (cylinderLift Z) →
          C ≤ cylinderInterpDist α 0 Z z) := by
  intro hall
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let Z' : Set ℂ := criticalLatticePunctured
  let ℓ₀ : ℝ := max (@cylinderInterpolatingConst Real.pi 0 instPi Z') 1
  obtain ⟨C, hC_pos, hC_bd⟩ := @hall (1 / 2) ℓ₀ Real.pi instPi
    (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  obtain ⟨R, _, hR⟩ := eventually_cylinderInterpDist_criticalLatticePunctured_lt hC_pos
  obtain ⟨N, hN⟩ := exists_nat_ge R
  let z : ℂ := (1 / 2 : ℂ) + (N : ℂ) * Complex.I
  have hz_strip : z ∈ cylinderStrip := mem_cylinderStrip_iff.mpr (by simp [z]; norm_num)
  have hlift_ne : (cylinderLift Z').Nonempty :=
    ⟨Complex.I, subset_cylinderLift Z' (mem_criticalLatticePunctured_iff.mpr
      ⟨mem_vertStripLattice_iff.mpr ⟨1, by simp⟩, Complex.I_ne_zero⟩)⟩
  have hinf_ge : (1 / 2 : ℝ) ≤ Metric.infDist z (cylinderLift Z') := by
    refine (Metric.le_infDist hlift_ne).mpr fun w hw ↦ ?_
    obtain ⟨ζ, hζ, k, rfl⟩ := mem_cylinderLift_iff.mp hw
    obtain ⟨m, hm⟩ := mem_vertStripLattice_iff.mp (mem_criticalLatticePunctured_iff.mp hζ).1
    have hre_ζ : ζ.re = 0 := by simpa using congrArg Complex.re hm
    have hre : (z - (ζ + (k : ℂ))).re = (1 / 2 : ℝ) - (k : ℝ) := by
      simp [z, hre_ζ]
    have hhalf_le : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - (k : ℝ)| := by
      rcases le_or_gt k 0 with hk0 | hk1
      · have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [dist_eq_norm]
    exact hhalf_le.trans (hre ▸ Complex.abs_re_le_norm _)
  have hge := hC_bd Z' z criticalLatticePunctured_isCylinderFockInterpolatingSet
    (le_max_left _ _) hz_strip hinf_ge
  have hzim : R ≤ |z.im| := by
    have him : z.im = (N : ℝ) := by simp [z]
    rw [him, abs_of_nonneg (Nat.cast_nonneg N)]
    exact hN
  have hlt := hR z hzim
  linarith

/-! ### 3. Planar Log Integrability and Refutation of Lemma 11 (`L1529`–`L1537`) -/

private lemma integrableOn_log_norm_closedBall_zero {R : ℝ} (_hR : 0 < R) :
    IntegrableOn (fun z : ℂ ↦ Real.log ‖z‖) (Metric.closedBall (0 : ℂ) R) volume := by
  refine ⟨(Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable, ?_⟩
  change ∫⁻ z in Metric.closedBall (0 : ℂ) R, ‖Real.log ‖z‖‖ₑ < ⊤
  have hcont : ContinuousOn (fun r : ℝ ↦ ‖r * Real.log r‖) (Icc 0 R) :=
    (Real.continuous_mul_log.norm).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hM'_bd : ∀ r ∈ Icc (0 : ℝ) R, ‖r * Real.log r‖ ≤ M' := fun r hr ↦
    (hM (mem_image_of_mem _ hr)).trans (le_max_left M 0)
  have hind : (∫⁻ z in Metric.closedBall (0 : ℂ) R, ‖Real.log ‖z‖‖ₑ) =
      ∫⁻ z : ℂ, (Metric.closedBall (0 : ℂ) R).indicator (fun z ↦ ‖Real.log ‖z‖‖ₑ) z :=
    (lintegral_indicator measurableSet_closedBall _).symm
  rw [hind, ← Complex.lintegral_comp_polarCoord_symm]
  let box : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc (-Real.pi) Real.pi
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hbox_lt : volume box < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hpt : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 • (Metric.closedBall (0 : ℂ) R).indicator
        (fun z ↦ ‖Real.log ‖z‖‖ₑ) (Complex.polarCoord.symm p) ≤
        box.indicator (fun _ ↦ ENNReal.ofReal M') p := fun p hp ↦ by
    have hp1 : 0 < p.1 := hp.1
    have hp2 : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
    have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases hpR : p.1 ≤ R
    · have hp_box : p ∈ box := ⟨⟨hp1.le, hpR⟩, ⟨hp2.1.le, hp2.2.le⟩⟩
      have hp_ball : Complex.polarCoord.symm p ∈ Metric.closedBall (0 : ℂ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm_p]; exact hpR
      have hle_pt : p.1 * ‖Real.log p.1‖ ≤ M' := by
        have h := hM'_bd p.1 ⟨hp1.le, hpR⟩
        rwa [norm_mul, Real.norm_eq_abs, abs_of_pos hp1] at h
      rw [Set.indicator_of_mem hp_ball, Set.indicator_of_mem hp_box, hnorm_p, smul_eq_mul,
        ← ofReal_norm, ← ENNReal.ofReal_mul hp1.le]
      exact ENNReal.ofReal_le_ofReal hle_pt
    · have hp_ball : Complex.polarCoord.symm p ∉ Metric.closedBall (0 : ℂ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm_p]; exact hpR
      rw [Set.indicator_of_notMem hp_ball, smul_eq_mul, mul_zero]
      exact zero_le
  have hle : ∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 • (Metric.closedBall (0 : ℂ) R).indicator
        (fun z ↦ ‖Real.log ‖z‖‖ₑ) (Complex.polarCoord.symm p) ≤
      ENNReal.ofReal M' * volume box := by
    calc _ ≤ ∫⁻ p in Complex.polarCoord.target, box.indicator (fun _ ↦ ENNReal.ofReal M') p :=
            setLIntegral_mono_ae' (Complex.polarCoord.open_target.measurableSet)
              (.of_forall hpt)
      _ ≤ ∫⁻ p : ℝ × ℝ, box.indicator (fun _ ↦ ENNReal.ofReal M') p := by
            simpa only [setLIntegral_univ] using lintegral_mono_set
              (μ := (volume : Measure (ℝ × ℝ))) (subset_univ Complex.polarCoord.target)
              (f := box.indicator fun _ ↦ ENNReal.ofReal M')
      _ = ENNReal.ofReal M' * volume box := by
            rw [lintegral_indicator hbox_meas]; simp
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbox_lt)

private lemma integrableOn_log_norm_closedBall (w : ℂ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℂ ↦ Real.log ‖z - w‖) (Metric.closedBall w R) volume := by
  have he := (Homeomorph.subRight w).measurableEmbedding
  have hpre : (fun z : ℂ ↦ z - w) ⁻¹' Metric.closedBall 0 R = Metric.closedBall w R := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [← hpre]
  exact ((measurePreserving_sub_right (volume : Measure ℂ) w).integrableOn_comp_preimage he).mpr
    (integrableOn_log_norm_closedBall_zero hR)

/-- Closed unit square `[0, 1] × [n, n + 1]` in `ℂ`. -/
@[expose] def unitImSquare (n : ℕ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ (n : ℝ) ≤ z.im ∧ z.im ≤ (n : ℝ) + 1}

private lemma isCompact_unitImSquare (n : ℕ) : IsCompact (unitImSquare n) := by
  have heq : unitImSquare n =
      Complex.equivRealProdCLM.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (n : ℝ) ((n : ℝ) + 1)) := by
    ext z; simp only [unitImSquare, mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨z.re, z.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.ext rfl rfl⟩, ?_⟩
    rintro ⟨x, y, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    simp [Complex.equivRealProdCLM_symm_apply, h1, h2, h3, h4]
  rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

private lemma volume_unitImSquare (n : ℕ) : volume (unitImSquare n) = 1 := by
  have he := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' unitImSquare n =
      Icc (0 : ℝ) 1 ×ˢ Icc (n : ℝ) ((n : ℝ) + 1) := by
    ext p; simp [unitImSquare, Prod.le_def]; tauto
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).measure_preimage
      (isCompact_unitImSquare n).measurableSet.nullMeasurableSet,
    hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num

private noncomputable def unitImSquareCorners (n : ℕ) : Finset ℂ :=
  {((n : ℝ) : ℂ) * Complex.I, ((n + 1 : ℕ) : ℝ) * Complex.I,
   1 + ((n : ℝ) : ℂ) * Complex.I, 1 + ((n + 1 : ℕ) : ℝ) * Complex.I}

private lemma inter_cylinderLift_punctured_subset_corners {n : ℕ} (hn : 1 ≤ n) :
    unitImSquare n ∩ cylinderLift criticalLatticePunctured ⊆ (unitImSquareCorners n : Set ℂ) := by
  intro z ⟨hz_sq, hz_lift⟩
  obtain ⟨hz_re0, hz_re1, hz_im0, hz_im1⟩ := hz_sq
  obtain ⟨ζ, hζ, k, rfl⟩ := mem_cylinderLift_iff.mp hz_lift
  obtain ⟨m, hm⟩ := mem_vertStripLattice_iff.mp (mem_criticalLatticePunctured_iff.mp hζ).1
  have hζ_eq : ζ = (m : ℂ) * Complex.I := by simpa using hm
  rw [hζ_eq] at hz_re0 hz_re1 hz_im0 hz_im1 ⊢
  simp only [add_re, mul_re, intCast_re, I_re, mul_zero, intCast_im, I_im, mul_one, sub_zero,
    zero_add] at hz_re0 hz_re1
  simp only [add_im, mul_im, intCast_re, I_im, mul_one, intCast_im, I_re, mul_zero,
    add_zero] at hz_im0 hz_im1
  have hk_cases : k = 0 ∨ k = 1 := by
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hz_re0
    have hk1 : k ≤ 1 := by exact_mod_cast hz_re1
    omega
  have hm_cases : m = (n : ℤ) ∨ m = ((n + 1 : ℕ) : ℤ) := by
    have hm0 : (n : ℤ) ≤ m := by exact_mod_cast hz_im0
    have hm1 : m ≤ (n + 1 : ℤ) := by exact_mod_cast hz_im1
    omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [unitImSquareCorners, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff]
  rcases hk_cases with rfl | rfl <;> rcases hm_cases with rfl | rfl
  · left; simp
  · right; left; simp
  · right; right; left; simp [add_comm]
  · right; right; right; simp [add_comm]

/-- On every closed unit square `unitImSquare n` (`n ≥ 1`), the function
`z ↦ Real.log (cylinderInterpDist Real.pi 0 criticalLatticePunctured z)` is Lebesgue-integrable.
-/
theorem integrableOn_log_interpDist_unitImSquare {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun z : ℂ ↦
      Real.log (@cylinderInterpDist Real.pi 0 ⟨Real.pi_pos⟩ criticalLatticePunctured z))
      (unitImSquare n) volume := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let ϱ : ℂ → ℝ := @cylinderInterpDist Real.pi 0 instPi criticalLatticePunctured
  have hϱ_cont : Continuous ϱ := @continuous_cylinderInterpDist Real.pi 0 instPi _
  have hϱ_nn : ∀ z : ℂ, 0 ≤ ϱ z := @cylinderInterpDist_nonneg Real.pi 0 instPi _
  let Btop : ℝ := Real.log (max 1 (cylinderFockPointwiseConst Real.pi))
  have hBtop_nn : 0 ≤ Btop := Real.log_nonneg (le_max_left _ _)
  have hϱ_ub : ∀ z : ℂ, ϱ z ≤ max 1 (cylinderFockPointwiseConst Real.pi) := fun z ↦
    (@cylinderInterpDist_le_cylinderFockPointwiseConst Real.pi 0 instPi _ z).trans
      (le_max_right _ _)
  have hG₀_an : ∀ w : ℂ, AnalyticAt ℂ (criticalExtremalFun : ℂ → ℂ) w :=
    criticalExtremalFun.differentiable.analyticAt
  have hcorner : ∀ w : ℂ, ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
      ∀ z ∈ Metric.closedBall w r,
        Real.log (c * ‖z - w‖ ^ analyticOrderNatAt (criticalExtremalFun : ℂ → ℂ) w *
          Real.exp (-(Real.pi / 2) * (‖w‖ + r) ^ 2) / ‖criticalExtremalFun‖) ≤
          Real.log (ϱ z) ∧
        Real.log (ϱ z) ≤ Btop := by
    intro w
    have htop : analyticOrderAt (criticalExtremalFun : ℂ → ℂ) w ≠ ⊤ :=
      mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w hG₀_an).mp
        criticalExtremalFun_coe_ne_zero
    obtain ⟨C, hC_pos, hbo⟩ := ((hG₀_an w).isTheta_pow_sub htop).symm.isBigO.exists_pos
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hbo.bound
    let r : ℝ := r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    refine ⟨C⁻¹, r, inv_pos.mpr hC_pos, hr_pos, fun z hz ↦ ?_⟩
    have hz_ball : dist z w < r₀ := by
      have hdist : dist z w ≤ r₀ / 2 := Metric.mem_closedBall.mp hz
      linarith
    have hnorm_G : C⁻¹ * ‖z - w‖ ^ analyticOrderNatAt (criticalExtremalFun : ℂ → ℂ) w ≤
        ‖criticalExtremalFun z‖ := by
      have h1 : ‖(z - w) ^ analyticOrderNatAt (criticalExtremalFun : ℂ → ℂ) w‖ ≤
          C * ‖criticalExtremalFun z‖ := hr₀ hz_ball
      rw [norm_pow] at h1
      exact (inv_mul_le_iff₀ hC_pos).mpr h1
    have hz_norm : ‖z‖ ≤ ‖w‖ + r := by
      have hzw_le : ‖z - w‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      calc ‖z‖ = ‖w + (z - w)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
        _ ≤ ‖w‖ + r := by linarith
    have hexp_le : Real.exp (-(Real.pi / 2) * (‖w‖ + r) ^ 2) ≤
        Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hz_sq : ‖z‖ ^ 2 ≤ (‖w‖ + r) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
      nlinarith [Real.pi_pos]
    have hnorm_pos : 0 < ‖criticalExtremalFun‖ := norm_pos_iff.mpr criticalExtremalFun_ne_zero
    have hlog_ub : Real.log (ϱ z) ≤ Btop := by
      by_cases h0 : ϱ z = 0
      · rw [h0, Real.log_zero]; exact hBtop_nn
      · exact Real.log_le_log (lt_of_le_of_ne (hϱ_nn z) (Ne.symm h0)) (hϱ_ub z)
    refine ⟨?_, hlog_ub⟩
    by_cases hzw : z = w
    · subst hzw
      have hm0 : analyticOrderNatAt (criticalExtremalFun : ℂ → ℂ) z = 0 ∨
          0 < analyticOrderNatAt (criticalExtremalFun : ℂ → ℂ) z := Nat.eq_zero_or_pos _
      rcases hm0 with hm | hm
      · rw [hm, sub_self, norm_zero, pow_zero, mul_one]
        have hpos_G : 0 < ‖criticalExtremalFun z‖ := by
          rw [hm, sub_self, norm_zero, pow_zero, mul_one] at hnorm_G
          exact lt_of_lt_of_le (inv_pos.mpr hC_pos) hnorm_G
        refine Real.log_le_log (by positivity) ?_
        dsimp only [ϱ]
        rw [cylinderInterpDist_criticalLatticePunctured]
        gcongr
        simpa [hm] using hnorm_G
      · rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero, zero_mul, zero_div, Real.log_zero]
        by_cases h0 : ϱ z = 0
        · rw [h0, Real.log_zero]
        · have hm_ne : analyticOrderAt (criticalExtremalFun : ℂ → ℂ) z ≠ 0 := by
            intro hord0
            have : analyticOrderNatAt (criticalExtremalFun : ℂ → ℂ) z = 0 := by
              simp [analyticOrderNatAt, hord0]
            omega
          have hG0 : criticalExtremalFun z = 0 :=
            apply_eq_zero_of_analyticOrderAt_ne_zero hm_ne
          have hϱ0 : ϱ z = 0 := by
            dsimp only [ϱ]; rw [cylinderInterpDist_criticalLatticePunctured, hG0, norm_zero,
              zero_mul, zero_div]
          exact absurd hϱ0 h0
    · have hzw_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
      refine Real.log_le_log (by positivity) ?_
      dsimp only [ϱ]
      rw [cylinderInterpDist_criticalLatticePunctured]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hnorm_G hexp_le (by positivity) (norm_nonneg _)) hnorm_pos.le
  choose c_fn r_fn hc_pos hr_pos hc_bd using hcorner
  have hint_ball : ∀ w : ℂ, IntegrableOn (fun z : ℂ ↦ Real.log (ϱ z))
      (Metric.closedBall w (r_fn w)) volume := fun w ↦ by
    let m : ℕ := analyticOrderNatAt (criticalExtremalFun : ℂ → ℂ) w
    have hnorm_pos : 0 < ‖criticalExtremalFun‖ := norm_pos_iff.mpr criticalExtremalFun_ne_zero
    let A₀ : ℝ :=
      c_fn w * Real.exp (-(Real.pi / 2) * (‖w‖ + r_fn w) ^ 2) / ‖criticalExtremalFun‖
    have hA₀_pos : 0 < A₀ := by
      dsimp only [A₀]; exact div_pos (mul_pos (hc_pos w) (Real.exp_pos _)) hnorm_pos
    let K₀ : ℝ := |Real.log A₀| + Btop
    have hK₀_nn : 0 ≤ K₀ := add_nonneg (abs_nonneg _) hBtop_nn
    let dom : ℂ → ℝ := fun z ↦ K₀ + (m : ℝ) * ‖Real.log ‖z - w‖‖
    have hdom_int : IntegrableOn dom (Metric.closedBall w (r_fn w)) volume := by
      have hint_const : IntegrableOn (fun _ : ℂ ↦ K₀) (Metric.closedBall w (r_fn w)) volume :=
        integrableOn_const (hs := measure_closedBall_lt_top.ne)
      have hint_log : IntegrableOn (fun z : ℂ ↦ (m : ℝ) * ‖Real.log ‖z - w‖‖)
          (Metric.closedBall w (r_fn w)) volume :=
        ((integrableOn_log_norm_closedBall w (hr_pos w)).norm).const_mul (m : ℝ)
      exact hint_const.add hint_log
    refine hdom_int.mono' (Real.measurable_log.comp hϱ_cont.measurable).aestronglyMeasurable ?_
    have hae_ne : ∀ᵐ z ∂volume, z ≠ w :=
      ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hae_ne] with
      z hz_ball hzw
    have hzw_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    have hbd_z := hc_bd w z hz_ball
    have hlog_eq : Real.log (c_fn w * ‖z - w‖ ^ m *
        Real.exp (-(Real.pi / 2) * (‖w‖ + r_fn w) ^ 2) / ‖criticalExtremalFun‖) =
        Real.log A₀ + (m : ℝ) * Real.log ‖z - w‖ := by
      rw [show c_fn w * ‖z - w‖ ^ m * Real.exp (-(Real.pi / 2) * (‖w‖ + r_fn w) ^ 2) /
          ‖criticalExtremalFun‖ = A₀ * ‖z - w‖ ^ m by dsimp only [A₀]; ring,
        Real.log_mul hA₀_pos.ne' (pow_ne_zero m hzw_pos.ne'), Real.log_pow]
    have hlb : -(K₀ + (m : ℝ) * ‖Real.log ‖z - w‖‖) ≤ Real.log (ϱ z) := by
      have h1 :
          -(K₀ + (m : ℝ) * ‖Real.log ‖z - w‖‖) ≤ Real.log A₀ + (m : ℝ) * Real.log ‖z - w‖ := by
        have hA : -|Real.log A₀| ≤ Real.log A₀ := neg_abs_le _
        have hL : -‖Real.log ‖z - w‖‖ ≤ Real.log ‖z - w‖ := neg_abs_le _
        have hmL : -((m : ℝ) * ‖Real.log ‖z - w‖‖) ≤ (m : ℝ) * Real.log ‖z - w‖ := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg m)
        dsimp only [K₀]; linarith
      exact h1.trans (hlog_eq ▸ hbd_z.1)
    have hub : Real.log (ϱ z) ≤ K₀ + (m : ℝ) * ‖Real.log ‖z - w‖‖ := by
      have hm_nn : 0 ≤ (m : ℝ) * ‖Real.log ‖z - w‖‖ :=
        mul_nonneg (Nat.cast_nonneg m) (norm_nonneg _)
      exact hbd_z.2.trans (by dsimp only [K₀]; linarith [abs_nonneg (Real.log A₀)])
    have hdom_nn : 0 ≤ K₀ + (m : ℝ) * ‖Real.log ‖z - w‖‖ :=
      add_nonneg hK₀_nn (mul_nonneg (Nat.cast_nonneg m) (norm_nonneg _))
    dsimp only [dom] at *
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hlb, hub⟩
  let U : Set ℂ := ⋃ w ∈ unitImSquareCorners n, Metric.ball w (r_fn w)
  let B : Set ℂ := ⋃ w ∈ unitImSquareCorners n, Metric.closedBall w (r_fn w)
  let K : Set ℂ := unitImSquare n \ U
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hK_compact : IsCompact K := (isCompact_unitImSquare n).diff hU_open
  have hϱ_pos_K : ∀ z ∈ K, 0 < ϱ z := fun z ⟨hz_sq, hz_nU⟩ ↦ by
    have hz_nc : z ∉ (unitImSquareCorners n : Set ℂ) := fun hzc ↦ hz_nU <|
      mem_biUnion (Finset.mem_coe.mp hzc) (Metric.mem_ball_self (hr_pos z))
    have hz_nlift : z ∉ cylinderLift criticalLatticePunctured := fun hzl ↦
      hz_nc (inter_cylinderLift_punctured_subset_corners hn ⟨hz_sq, hzl⟩)
    exact @cylinderInterpDist_pos_of_exists_ne_zero_eq_zero_on Real.pi 0 instPi
      criticalLatticePunctured criticalExtremalFun criticalExtremalFun_coe_ne_zero
      criticalExtremalFun_eq_zero_on z hz_nlift
  have hint_K : IntegrableOn (fun z : ℂ ↦ Real.log (ϱ z)) K volume :=
    (ContinuousOn.log hϱ_cont.continuousOn fun z hz ↦ (hϱ_pos_K z hz).ne').integrableOn_compact
      hK_compact
  have hint_B : IntegrableOn (fun z : ℂ ↦ Real.log (ϱ z)) B volume := by
    change IntegrableOn (fun z : ℂ ↦ Real.log (ϱ z))
      (⋃ w ∈ (unitImSquareCorners n : Finset ℂ), Metric.closedBall w (r_fn w)) volume
    induction unitImSquareCorners n using Finset.induction with
    | empty => simp [integrableOn_empty]
    | @insert w s _ ih =>
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
        exact (hint_ball w).union ih
  have hcov : unitImSquare n ⊆ K ∪ B := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · right
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp hzU
      exact mem_iUnion₂.mpr ⟨w, hw, Metric.ball_subset_closedBall hzw⟩
    · exact Or.inl ⟨hz, hzU⟩
  exact (hint_K.union hint_B).mono_set hcov

/-- **Source erratum counterexample (`L1529`–`L1537`, `\label{lowerInt}`)**: Lemma 11's
square-average lower bound `∬_Q log ϱ₂(z, Z) dx dy ≥ -C |Q|^2` fails at `α = π`, `ν = 0`,
`Z' = criticalLatticePunctured`, on the unit squares `Q_n = [0, 1] × [n, n + 1]`. -/
theorem not_lemma11_integral_log_interpDist_lower_bound :
    ¬ (∀ (ℓ₀ α : ℝ) [Fact (0 < α)], 0 < ℓ₀ →
        ∃ C > 0, ∀ (Z : Set ℂ),
          IsCylinderFockInterpolatingSet α 0 Z →
          cylinderInterpolatingConst α 0 Z ≤ ℓ₀ →
          ∀ (a b s : ℝ), 1 ≤ s →
            let Q : Set ℂ := {z : ℂ | a ≤ z.re ∧ z.re ≤ a + s ∧ b ≤ z.im ∧ z.im ≤ b + s}
            IntegrableOn (fun z : ℂ ↦ Real.log (cylinderInterpDist α 0 Z z)) Q volume →
              -C * (volume.real Q) ^ 2 ≤ ∫ z in Q, Real.log (cylinderInterpDist α 0 Z z)) := by
  intro hall
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let Z' : Set ℂ := criticalLatticePunctured
  let ℓ₀ : ℝ := max (@cylinderInterpolatingConst Real.pi 0 instPi Z') 1
  obtain ⟨C, _, hC_bd⟩ := @hall ℓ₀ Real.pi instPi
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  obtain ⟨R, _, hR⟩ :=
    eventually_cylinderInterpDist_criticalLatticePunctured_lt (Real.exp_pos (-(C + 1)))
  let n : ℕ := max 1 ⌈R⌉₊
  have hn : 1 ≤ n := le_max_left _ _
  have hnR : R ≤ (n : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_max_right 1 ⌈R⌉₊)
  have hQ_eq : {z : ℂ | (0 : ℝ) ≤ z.re ∧ z.re ≤ 0 + 1 ∧ (n : ℝ) ≤ z.im ∧ z.im ≤ (n : ℝ) + 1} =
      unitImSquare n := by
    ext z; simp [unitImSquare]
  have hint := integrableOn_log_interpDist_unitImSquare hn
  have hge := hC_bd Z' criticalLatticePunctured_isCylinderFockInterpolatingSet
    (le_max_left _ _) 0 (n : ℝ) 1 le_rfl (hQ_eq ▸ hint)
  rw [hQ_eq, Measure.real_def, volume_unitImSquare n, ENNReal.toReal_one] at hge
  have hzero_corners : volume (unitImSquareCorners n : Set ℂ) = 0 :=
    (unitImSquareCorners n).finite_toSet.measure_zero volume
  have hae_not_corner : ∀ᵐ z ∂volume, z ∉ (unitImSquareCorners n : Set ℂ) :=
    ae_iff.mpr (by simpa using hzero_corners)
  have hae_le : ∀ᵐ z ∂volume.restrict (unitImSquare n),
      Real.log (@cylinderInterpDist Real.pi 0 instPi Z' z) ≤ -(C + 1) := by
    filter_upwards [ae_restrict_mem (isCompact_unitImSquare n).measurableSet,
      ae_restrict_of_ae hae_not_corner] with z hz_sq hz_nc
    have hz_nlift : z ∉ cylinderLift Z' := fun hzl ↦
      hz_nc (inter_cylinderLift_punctured_subset_corners hn ⟨hz_sq, hzl⟩)
    have hpos : 0 < @cylinderInterpDist Real.pi 0 instPi Z' z :=
      @cylinderInterpDist_pos_of_exists_ne_zero_eq_zero_on Real.pi 0 instPi Z'
        criticalExtremalFun criticalExtremalFun_coe_ne_zero criticalExtremalFun_eq_zero_on z
        hz_nlift
    have hzim : R ≤ |z.im| := hnR.trans (hz_sq.2.2.1.trans (le_abs_self z.im))
    have hlt := hR z hzim
    exact (Real.log_le_log hpos hlt.le).trans_eq (Real.log_exp _)
  have hint_const : IntegrableOn (fun _ : ℂ ↦ -(C + 1)) (unitImSquare n) volume :=
    integrableOn_const (hs := by simp [volume_unitImSquare])
  have hle : ∫ z in unitImSquare n, Real.log (@cylinderInterpDist Real.pi 0 instPi Z' z) ≤
      -(C + 1) := by
    calc ∫ z in unitImSquare n, Real.log (@cylinderInterpDist Real.pi 0 instPi Z' z)
        ≤ ∫ _ in unitImSquare n, -(C + 1) := integral_mono_ae hint hint_const hae_le
      _ = -(C + 1) := by
          rw [setIntegral_const, Measure.real_def, volume_unitImSquare n, ENNReal.toReal_one,
            one_smul]
  linarith

end Papers.arxiv_2412_21094
