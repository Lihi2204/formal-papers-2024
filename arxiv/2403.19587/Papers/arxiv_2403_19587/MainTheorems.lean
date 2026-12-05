module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.CoordDiscretization
public import Papers.arxiv_2403_19587.Ergodicity
public import Papers.arxiv_2403_19587.UniformDiscretization

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global `W₂` and `L²` Error Bounds for `tIPLAu` and `tIPLAc` (`Theorems 1–2`)

Three-term `2`-Wasserstein global error decomposition (`\eqref{eq:31}`), main non-asymptotic
convergence theorems for `tIPLAu` (`Theorem 1`, repaired per Erratum 3) and `tIPLAc` (`Theorem 2`,
under both `HasCoordDissipativity` and `HasCoupledCoordDissipativity`, repaired per Errata 4–5),
and an asymmetric coupled quartic counterexample falsifying the unamended `Theorem 1` variance
denominator (`Erratum 3`), for Tim Johnston, Nikolaos Makras, and Sotirios Sabanis, *Taming the
Interacting Particle Langevin Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.w2_global_error_decomposition`,
  `Papers.arxiv_2403_19587.w2_global_error_decomposition_real`.
* `Papers.arxiv_2403_19587.thm1_tIPLAu_global_error_wasserstein`,
  `Papers.arxiv_2403_19587.thm1_tIPLAu_global_error_explicit`,
  `Papers.arxiv_2403_19587.thm1_tIPLAu_global_error`.
* `Papers.arxiv_2403_19587.asymQuarticPot`,
  `Papers.arxiv_2403_19587.erratum3_thm1_unrepaired_false`.
* `Papers.arxiv_2403_19587.thm2_tIPLAc_coordDissip_global_error_wasserstein`,
  `Papers.arxiv_2403_19587.thm2_tIPLAc_coordDissip_global_error_explicit`,
  `Papers.arxiv_2403_19587.thm2_tIPLAc_coordDissip_global_error`,
  `Papers.arxiv_2403_19587.thm2_tIPLAc_coupledCoordDissip_global_error_wasserstein`,
  `Papers.arxiv_2403_19587.thm2_tIPLAc_coupledCoordDissip_global_error_explicit`,
  `Papers.arxiv_2403_19587.thm2_tIPLAc_coupledCoordDissip_global_error`.

## Source correspondence & errata

* `tIPLA_arxiv.tex`:
  * Section 3.4, `\eqref{eq:31}` (lines 307–309): `w2_global_error_decomposition*`.
  * Section 3.4, `Theorem 1` (`\label{theorem:1}`, lines 299–311): `thm1_tIPLAu_*` and
    `erratum3_thm1_unrepaired_false` (repaired denominator `μ * N` replacing spurious
    `μ * N ^ (2 * (ℓ + 1))`; note `erratum3QuarticPot` satisfies the unamended Theorem 1 bound
    due to symmetry `θ* = (z*)_θ = 0`, whereas `asymQuarticPot` has `θ* ≠ (z*)_θ = 0` and refutes
    the unamended `N ^ (2 * (ℓ + 1))` bound at `n = 0` for large `N` and small `λ`).
  * Section 3.4, `Theorem 2` (`\label{theorem:2}`, lines 312–320): `thm2_tIPLAc_*` (with
    `HasUniformParticleInitialMoment` per Erratum 5 and real-exponent moments per Erratum 4).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))

/-! ### Part 1: Three-term `W₂` global error decomposition (`\eqref{eq:31}`) -/

section GlobalDecomposition

/-- Three-term `2`-Wasserstein triangle inequality (`\eqref{eq:31}`) in `ℝ≥0∞`. -/
theorem w2_global_error_decomposition {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : E) (π_Θ : Measure E) [IsProbabilityMeasure π_Θ]
    {ϑ θ_alg : Ω → E} (hϑ : Measurable ϑ) :
    TauCeti.wassersteinEDist 2 (Measure.dirac c) (P.map θ_alg) ≤
      TauCeti.wassersteinEDist 2 (Measure.dirac c) π_Θ +
        TauCeti.wassersteinEDist 2 π_Θ (P.map ϑ) +
        TauCeti.wassersteinEDist 2 (P.map ϑ) (P.map θ_alg) := by
  have : IsProbabilityMeasure (P.map ϑ) :=
    ⟨by rw [Measure.map_apply hϑ .univ, preimage_univ, measure_univ]⟩
  have h1 := TauCeti.wassersteinEDist_triangle continuous_edist.measurable one_le_two
    (Measure.dirac c) π_Θ (P.map θ_alg)
  have h2 := TauCeti.wassersteinEDist_triangle continuous_edist.measurable one_le_two
    π_Θ (P.map ϑ) (P.map θ_alg)
  exact h1.trans ((add_le_add le_rfl h2).trans_eq (add_assoc _ _ _).symm)

/-- Real-valued three-term `W₂` / `L²` decomposition (`\eqref{eq:31}`) when `π_Θ` has finite
second moment and `ϑ, θ_alg ∈ L²(P)`. -/
theorem w2_global_error_decomposition_real {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : E) (π_Θ : Measure E) [IsProbabilityMeasure π_Θ]
    (hπ : TauCeti.HasFiniteMoment 2 π_Θ) {ϑ θ_alg : Ω → E} (hϑ_meas : Measurable ϑ)
    (hθ_meas : Measurable θ_alg) (hϑ_mem : MemLp ϑ 2 P) (hθ_mem : MemLp θ_alg 2 P) :
    Real.sqrt (∫ ω, ‖c - θ_alg ω‖ ^ 2 ∂P) =
        (TauCeti.wassersteinEDist 2 (Measure.dirac c) (P.map θ_alg)).toReal ∧
      Real.sqrt (∫ ω, ‖c - θ_alg ω‖ ^ 2 ∂P) ≤
        (TauCeti.wassersteinEDist 2 (Measure.dirac c) π_Θ).toReal +
          (TauCeti.wassersteinEDist 2 π_Θ (P.map ϑ)).toReal +
          (TauCeti.wassersteinEDist 2 (P.map ϑ) (P.map θ_alg)).toReal := by
  have : IsProbabilityMeasure (P.map ϑ) :=
    ⟨by rw [Measure.map_apply hϑ_meas .univ, preimage_univ, measure_univ]⟩
  have hθ_int : Integrable (fun ω ↦ ‖c - θ_alg ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (measurable_const.sub hθ_meas).aestronglyMeasurable).mp
      ((memLp_const c).sub hθ_mem)
  have heq : TauCeti.wassersteinEDist 2 (Measure.dirac c) (P.map θ_alg) =
      ENNReal.ofReal (Real.sqrt (∫ ω, ‖c - θ_alg ω‖ ^ 2 ∂P)) :=
    wassersteinEDist_dirac_map_eq_sqrt_integral_sq c hθ_meas hθ_int
  have hreal : Real.sqrt (∫ ω, ‖c - θ_alg ω‖ ^ 2 ∂P) =
      (TauCeti.wassersteinEDist 2 (Measure.dirac c) (P.map θ_alg)).toReal := by
    rw [heq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  refine ⟨hreal, ?_⟩
  have h1_ne : TauCeti.wassersteinEDist 2 (Measure.dirac c) π_Θ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top
      continuous_edist.measurable c π_Θ).mp hπ
  have hϑ0_int : Integrable (fun ω ↦ ‖(0 : E) - ϑ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (measurable_const.sub hϑ_meas).aestronglyMeasurable).mp
      ((memLp_const 0).sub hϑ_mem)
  have hϑ_fm : TauCeti.HasFiniteMoment 2 (P.map ϑ) :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top
      continuous_edist.measurable 0 (P.map ϑ)).mpr (by
        rw [wassersteinEDist_dirac_map_eq_sqrt_integral_sq 0 hϑ_meas hϑ0_int]
        exact ENNReal.ofReal_ne_top)
  have h2_ne : TauCeti.wassersteinEDist 2 π_Θ (P.map ϑ) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      continuous_edist.measurable hπ).mp hϑ_fm
  have hdiff_int : Integrable (fun ω ↦ ‖ϑ ω - θ_alg ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hϑ_meas.sub hθ_meas).aestronglyMeasurable).mp
      (hϑ_mem.sub hθ_mem)
  have h3_ne : TauCeti.wassersteinEDist 2 (P.map ϑ) (P.map θ_alg) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (wassersteinEDist_map_le_sqrt_integral_sq hϑ_meas hθ_meas hdiff_int)
  have htri := w2_global_error_decomposition (P := P) c π_Θ hϑ_meas (θ_alg := θ_alg)
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1_ne, h2_ne⟩,
    h3_ne⟩) htri
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1_ne, h2_ne⟩) h3_ne,
    ENNReal.toReal_add h1_ne h2_ne] at hle
  exact hreal ▸ hle

private lemma l2_root_le_of_wassersteinEDist_dirac_le {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c : E} {g : Ω → E}
    (hg : Measurable g) {R : ℝ} (hR : 0 ≤ R)
    (hw : TauCeti.wassersteinEDist 2 (Measure.dirac c) (P.map g) ≤ ENNReal.ofReal R) :
    Real.sqrt (∫ ω, ‖c - g ω‖ ^ 2 ∂P) ≤ R := by
  have : IsProbabilityMeasure (P.map g) :=
    ⟨by rw [Measure.map_apply hg .univ, preimage_univ, measure_univ]⟩
  have hfm : TauCeti.HasFiniteMoment 2 (P.map g) :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top
      continuous_edist.measurable c (P.map g)).mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw)
  have hg_mem : MemLp g 2 P := TauCeti.memLp_of_hasFiniteMoment_map hg.aemeasurable hfm
  have hint : Integrable (fun ω ↦ ‖c - g ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (measurable_const.sub hg).aestronglyMeasurable).mp
      ((memLp_const c).sub hg_mem)
  rw [wassersteinEDist_dirac_map_eq_sqrt_integral_sq c hg hint, ENNReal.ofReal_le_ofReal_iff hR]
    at hw
  exact hw

end GlobalDecomposition

/-! ### Part 2: `Theorem 1` for `tIPLAu` -/

section TheoremOne

variable {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {L ℓ μ lam : ℝ} {U : tPair(dθ, dx) → ℝ}
variable {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}

/-- **Theorem 1 (`tIPLAu`, `W₂` explicit-constant form, repaired per Erratum 3)**:
under `A1`, `A2`, `A4`, `0 < N`, and `0 < lam < N ^ (2 * ℓ + 1) / (4 * μ)`. -/
theorem thm1_tIPLAu_global_error_wasserstein
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (2 * ℓ + 1) / (4 * μ)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
        (P.map fun ω ↦ tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)) ≤
      ENNReal.ofReal (Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) +
        Real.sqrt lam * tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
          (tIplaDissipConst μ U) ℓ L * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) +
        Real.exp (-μ * (n : ℝ) * lam / (N : ℝ) ^ (2 * ℓ + 1)) *
          (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
            Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ))))) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have : IsProbabilityMeasure (tIplaThetaMarginal (dθ := dθ) (dx := dx) N U) :=
    isProbabilityMeasure_tIplaThetaMarginal hN hU_sc.strongConvexOn hU_sc.2.1
  have hℓ : 0 < ℓ := hU_lip.2.2.1
  have hz₀_mem : MemLp z₀ 2 P := hz₀_fin.memLp_two hℓ.le
  obtain ⟨Z, hZ⟩ :=
    exists_solvesUContIPS hN hU_lip hU_sc hz₀_meas hz₀_mem hzB hB (tIplaExponent ℓ)
  have hϑ_meas : Measurable (fun ω ↦ tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) :=
    measurable_tIplaStateTheta.comp
      ((tIplaUnrescale N).continuous.measurable.comp (hZ.measurable_eval (lam * (n : ℝ))))
  have htri := w2_global_error_decomposition (P := P) (marginalMaximizer U)
    (tIplaThetaMarginal (dθ := dθ) (dx := dx) N U) hϑ_meas
    (θ_alg := fun ω ↦ tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n))
  have h1 := prop2_dirac_thetaMarginal_wasserstein (N := N) hN hU_sc
  have h2_raw := prop3_uCont_ergodicity hN hU_lip hU_sc hB hz₀_meas hz₀_mem hZ
    (mul_nonneg hlam.1.le (Nat.cast_nonneg n))
  have h2 : TauCeti.wassersteinEDist 2 (tIplaThetaMarginal (dθ := dθ) (dx := dx) N U)
      (P.map fun ω ↦ tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) ≤
      ENNReal.ofReal (Real.exp (-μ * (n : ℝ) * lam / (N : ℝ) ^ (2 * ℓ + 1)) *
        (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ))))) := by
    rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable]
    simp_rw [tIplaStateTheta_tIplaUnrescale]
    refine h2_raw.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [tIplaExponent_def]; congr 2; ring
  have hlam' : lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ)) := by
    simpa only [tIplaExponent_def] using hlam
  have h3 := prop5_tIPLAu_discretization_wasserstein hU_lip hU_sc hN hlam' hz₀_fin hz₀_meas hB hzB
    hZ n
  rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable] at h3
  refine (htri.trans (add_le_add (add_le_add h1 h2) h3)).trans ?_
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hM_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg (z₀ ω)) (4 * (ℓ + 1))
  have hC_pos := tIplaUDiscretizationConst_pos (ℓ := ℓ) (L := L) hμ hb_nn hM_nn
  have hR1 : 0 ≤ Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) := Real.sqrt_nonneg _
  have hR2 : 0 ≤ Real.exp (-μ * (n : ℝ) * lam / (N : ℝ) ^ (2 * ℓ + 1)) *
      (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hR3 : 0 ≤ Real.sqrt lam * tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
      (tIplaDissipConst μ U) ℓ L * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC_pos.le) (by positivity)
  rw [← ENNReal.ofReal_add hR1 hR2, ← ENNReal.ofReal_add (add_nonneg hR1 hR2) hR3]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **Theorem 1 (`tIPLAu`, `L²` explicit-constant form, repaired per Erratum 3)**. -/
theorem thm1_tIPLAu_global_error_explicit
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (2 * ℓ + 1) / (4 * μ)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤
      Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) +
        Real.sqrt lam * tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
          (tIplaDissipConst μ U) ℓ L * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) +
        Real.exp (-μ * (n : ℝ) * lam / (N : ℝ) ^ (2 * ℓ + 1)) *
          (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
            Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hW := isStandardBrownianVec_tIplaScaledBM hlam.1 hB
  have hg_meas : Measurable (fun ω ↦ tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)) :=
    measurable_tIplaStateTheta.comp (measurable_tIplaUIter μ lam (tIplaExponent ℓ) N U
      (measurable_tIplaBMIncrement hW) ((tIplaUnrescale N).continuous.measurable.comp hz₀_meas) n)
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hM_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg (z₀ ω)) (4 * (ℓ + 1))
  have hC_pos := tIplaUDiscretizationConst_pos (ℓ := ℓ) (L := L) hμ hb_nn hM_nn
  have hR_nn : 0 ≤ Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) +
      Real.sqrt lam * tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
        (tIplaDissipConst μ U) ℓ L * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) +
      Real.exp (-μ * (n : ℝ) * lam / (N : ℝ) ^ (2 * ℓ + 1)) *
        (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      hC_pos.le) (by positivity))) (mul_nonneg (Real.exp_pos _).le (add_nonneg
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  exact l2_root_le_of_wassersteinEDist_dirac_le hg_meas hR_nn
    (thm1_tIPLAu_global_error_wasserstein hU_lip hU_sc hN hlam hz₀_fin hz₀_meas hB hzB n)

/-- **Theorem 1 (`tIPLAu`, existential-`C` form, repaired per Erratum 3)**:
for every `lam₀ < N ^ (2 * ℓ + 1) / (4 * μ)`, there exists `C > 0` independent of `N, n, lam, dθ,
dx` (depending only on `∫ ‖z₀‖ ^ (4 * (ℓ + 1))`, `μ`, `U`, `ℓ`, `L`) such that for all `lam ∈
(0, lam₀)` and `n : ℕ`, the global `L²` and `W₂` error bound holds. -/
theorem thm1_tIPLAu_global_error
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    {lam₀ : ℝ} (hlam₀ : lam₀ < (N : ℝ) ^ (2 * ℓ + 1) / (4 * μ)) :
    ∃ C > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ n : ℕ,
      Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ)
          N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤
        Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) +
          Real.sqrt lam * C * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) +
          Real.exp (-μ * (n : ℝ) * lam / (N : ℝ) ^ (2 * ℓ + 1)) *
            (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
              Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) := by
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hM_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg (z₀ ω)) (4 * (ℓ + 1))
  refine ⟨tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
      (tIplaDissipConst μ U) ℓ L,
    tIplaUDiscretizationConst_pos hμ hb_nn hM_nn,
    fun lam hlam n ↦ thm1_tIPLAu_global_error_explicit hU_lip hU_sc hN
      ⟨hlam.1, hlam.2.trans hlam₀⟩ hz₀_fin hz₀_meas hB hzB n⟩

end TheoremOne

/-! ### Part 3: Erratum 3 Counterexample to Unamended `Theorem 1` -/

section Erratum3Theorem1Counterexample

/-- Asymmetric coupled quartic potential on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`:
`2 θ² - θ x + 2 x² + (1 / 2) x³ + (1 / 4) x⁴`. Its unique joint minimizer is `0`, while
skewness in `x` shifts its marginal maximizer away from `0` (`θ* ≠ 0`), falsifying the
unamended `N ^ (2 * (ℓ + 1))` denominator of `Theorem 1`. -/
@[expose] def asymQuarticPot (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  2 * v (Sum.inl 0) ^ 2 - v (Sum.inl 0) * v (Sum.inr 0) + 2 * v (Sum.inr 0) ^ 2 +
    (1 / 2 : ℝ) * v (Sum.inr 0) ^ 3 + (1 / 4 : ℝ) * v (Sum.inr 0) ^ 4

/-- Definitional formula for `asymQuarticPot`. -/
theorem asymQuarticPot_def (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    asymQuarticPot v =
      2 * v (Sum.inl 0) ^ 2 - v (Sum.inl 0) * v (Sum.inr 0) + 2 * v (Sum.inr 0) ^ 2 +
        (1 / 2 : ℝ) * v (Sum.inr 0) ^ 3 + (1 / 4 : ℝ) * v (Sum.inr 0) ^ 4 := rfl

private lemma asymQuarticPot_contDiff : ContDiff ℝ 1 asymQuarticPot := by
  have h1 : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inl 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inl 0)).contDiff
  have h2 : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inr 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inr 0)).contDiff
  rw [show asymQuarticPot = fun v ↦
      2 * v (Sum.inl 0) ^ 2 - v (Sum.inl 0) * v (Sum.inr 0) + 2 * v (Sum.inr 0) ^ 2 +
        (1 / 2 : ℝ) * v (Sum.inr 0) ^ 3 + (1 / 4 : ℝ) * v (Sum.inr 0) ^ 4 from
    funext asymQuarticPot_def]
  exact (((((contDiff_const.mul (h1.pow 2)).sub (h1.mul h2)).add
    (contDiff_const.mul (h2.pow 2))).add (contDiff_const.mul (h2.pow 3))).add
    (contDiff_const.mul (h2.pow 4)))

private lemma asymQuarticPot_grad (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    gradient asymQuarticPot v =
      tIplaPair (WithLp.toLp 2 fun _ : Fin 1 ↦ 4 * v (Sum.inl 0) - v (Sum.inr 0))
        (WithLp.toLp 2 fun _ : Fin 1 ↦
          -v (Sum.inl 0) + 4 * v (Sum.inr 0) + (3 / 2 : ℝ) * v (Sum.inr 0) ^ 2 +
            v (Sum.inr 0) ^ 3) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inl 0)).hasFDerivAt (x := v)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inr 0)).hasFDerivAt (x := v)
  have hp12 := ((hasDerivAt_pow 2 (v (Sum.inl 0))).comp_hasFDerivAt v h1).const_mul 2
  have hp12' := (h1.mul h2)
  have hp22 := ((hasDerivAt_pow 2 (v (Sum.inr 0))).comp_hasFDerivAt v h2).const_mul 2
  have hp23 := ((hasDerivAt_pow 3 (v (Sum.inr 0))).comp_hasFDerivAt v h2).const_mul (1 / 2 : ℝ)
  have hp24 := ((hasDerivAt_pow 4 (v (Sum.inr 0))).comp_hasFDerivAt v h2).const_mul (1 / 4 : ℝ)
  have hfd := (((hp12.sub hp12').add hp22).add hp23).add hp24
  rw [show asymQuarticPot = fun w ↦
      2 * w (Sum.inl 0) ^ 2 - w (Sum.inl 0) * w (Sum.inr 0) + 2 * w (Sum.inr 0) ^ 2 +
        (1 / 2 : ℝ) * w (Sum.inr 0) ^ 3 + (1 / 4 : ℝ) * w (Sum.inr 0) ^ 4 from
    funext asymQuarticPot_def]
  refine hfd.congr_fderiv ?_; ext h
  simp only [add_apply, sub_apply, smul_apply, EuclideanSpace.coe_proj,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fintype.sum_sum_type,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, tIplaPair_apply_inl,
    tIplaPair_apply_inr, Real.inner_apply, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- `asymQuarticPot` satisfies `HasPolyLipGrad 14 2`. -/
theorem hasPolyLipGrad_asymQuarticPot : HasPolyLipGrad 14 2 asymQuarticPot := by
  refine ⟨asymQuarticPot_contDiff, by norm_num, by norm_num, fun v v' ↦ ?_⟩
  let θ := v (Sum.inl 0); let x := v (Sum.inr 0)
  let θ' := v' (Sum.inl 0); let x' := v' (Sum.inr 0)
  have hnorm_v : ‖v‖ ^ 2 = θ ^ 2 + x ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, θ, x]
  have hnorm_v' : ‖v'‖ ^ 2 = θ' ^ 2 + x' ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, θ', x']
  have hnorm_d : ‖v - v'‖ ^ 2 = (θ - θ') ^ 2 + (x - x') ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, θ, x, θ', x']
  have hx1 : |x| ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hnorm_v]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hx'1 : |x'| ≤ ‖v'‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hnorm_v']
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hg : ‖gradient asymQuarticPot v - gradient asymQuarticPot v'‖ ^ 2 =
      (4 * (θ - θ') - (x - x')) ^ 2 +
        (-(θ - θ') + (4 + (3 / 2 : ℝ) * (x + x') +
          (x ^ 2 + x * x' + x' ^ 2)) * (x - x')) ^ 2 := by
    rw [asymQuarticPot_grad, asymQuarticPot_grad, ← tIplaPair_sub, norm_sq_tIplaPair,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply]
    congr 1 <;> ring
  have hc1 : |4 * (θ - θ') - (x - x')| ≤ 5 * ‖v - v'‖ := by
    have hsq : (4 * (θ - θ') - (x - x')) ^ 2 ≤ 25 * ‖v - v'‖ ^ 2 := by
      rw [hnorm_d]; nlinarith [sq_nonneg (3 * (θ - θ') + 4 * (x - x'))]
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow]
    exact hsq.trans_eq (by norm_num)
  have hcoef_bd : |4 + (3 / 2 : ℝ) * (x + x') + (x ^ 2 + x * x' + x' ^ 2)| ≤
      (11 / 2 : ℝ) + (3 : ℝ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) := by
    have hq1 : x ^ 2 + x * x' + x' ^ 2 ≤ (3 / 2 : ℝ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) := by
      rw [hnorm_v, hnorm_v']; nlinarith [sq_nonneg (x - x'), sq_nonneg θ, sq_nonneg θ']
    have hq_nn : 0 ≤ x ^ 2 + x * x' + x' ^ 2 := by
      nlinarith [sq_nonneg (x + x' / 2), sq_nonneg x']
    have hq2 : (3 / 2 : ℝ) * |x + x'| ≤ (3 / 2 : ℝ) + (3 / 2 : ℝ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) := by
      have ha : |x + x'| ≤ ‖v‖ + ‖v'‖ := (abs_add_le x x').trans (add_le_add hx1 hx'1)
      nlinarith [sq_nonneg (‖v‖ - 1), sq_nonneg (‖v'‖ - 1)]
    have htri := (abs_add_le (4 + (3 / 2 : ℝ) * (x + x')) (x ^ 2 + x * x' + x' ^ 2)).trans
      (add_le_add (abs_add_le 4 ((3 / 2 : ℝ) * (x + x'))) (le_of_eq (abs_of_nonneg hq_nn)))
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at htri
    linarith
  have hdθ : |θ - θ'| ≤ ‖v - v'‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hnorm_d]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hdx : |x - x'| ≤ ‖v - v'‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hnorm_d]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hc2 : |-(θ - θ') + (4 + (3 / 2 : ℝ) * (x + x') +
        (x ^ 2 + x * x' + x' ^ 2)) * (x - x')| ≤
      (8 + 3 * (‖v‖ ^ 2 + ‖v'‖ ^ 2)) * ‖v - v'‖ := by
    let c2 : ℝ := 4 + (3 / 2 : ℝ) * (x + x') + (x ^ 2 + x * x' + x' ^ 2)
    have hmul : |c2 * (x - x')| ≤ (11 / 2 + 3 * (‖v‖ ^ 2 + ‖v'‖ ^ 2)) * ‖v - v'‖ := by
      rw [abs_mul]; exact mul_le_mul hcoef_bd hdx (abs_nonneg _) (by positivity)
    have hdθ_neg : |-(θ - θ')| ≤ ‖v - v'‖ := by simpa only [abs_neg] using hdθ
    have htri := (abs_add_le (-(θ - θ')) (c2 * (x - x'))).trans (add_le_add hdθ_neg hmul)
    linarith [norm_nonneg (v - v')]
  have hsum_sq : ‖gradient asymQuarticPot v - gradient asymQuarticPot v'‖ ^ 2 ≤
      (14 * (1 + ‖v‖ ^ 2 + ‖v'‖ ^ 2) * ‖v - v'‖) ^ 2 := by
    have h1s : (4 * (θ - θ') - (x - x')) ^ 2 ≤ (5 * ‖v - v'‖) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc1 2
    have h2s : (-(θ - θ') + (4 + (3 / 2 : ℝ) * (x + x') +
        (x ^ 2 + x * x' + x' ^ 2)) * (x - x')) ^ 2 ≤
        ((8 + 3 * (‖v‖ ^ 2 + ‖v'‖ ^ 2)) * ‖v - v'‖) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc2 2
    let s : ℝ := ‖v‖ ^ 2 + ‖v'‖ ^ 2
    have hs : 0 ≤ s := by positivity
    have hA_aux : ∀ t : ℝ, 0 ≤ t → 5 ^ 2 + (8 + 3 * t) ^ 2 ≤ (14 * (1 + t)) ^ 2 := fun t ht ↦ by
      have htsq : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    have hA : 5 ^ 2 + (8 + 3 * s) ^ 2 ≤ (14 * (1 + s)) ^ 2 := hA_aux s hs
    have hadd : (4 * (θ - θ') - (x - x')) ^ 2 +
        (-(θ - θ') + (4 + (3 / 2 : ℝ) * (x + x') +
          (x ^ 2 + x * x' + x' ^ 2)) * (x - x')) ^ 2 ≤
        (5 ^ 2 + (8 + 3 * s) ^ 2) * ‖v - v'‖ ^ 2 := by
      have hh := add_le_add h1s h2s
      exact hh.trans_eq (by dsimp [s]; ring)
    have hmul : (5 ^ 2 + (8 + 3 * s) ^ 2) * ‖v - v'‖ ^ 2 ≤
        (14 * (1 + s) * ‖v - v'‖) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hA (sq_nonneg _)
    rw [hg]
    exact (hadd.trans hmul).trans_eq (by dsimp [s]; ring_nf)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsum_sq

/-- `asymQuarticPot` is `1`-strongly convex (`HasStrongConvexGrad 1`). -/
theorem hasStrongConvexGrad_asymQuarticPot : HasStrongConvexGrad 1 asymQuarticPot := by
  refine ⟨asymQuarticPot_contDiff, one_pos, fun v v' ↦ ?_⟩
  let θ := v (Sum.inl 0); let x := v (Sum.inr 0)
  let θ' := v' (Sum.inl 0); let x' := v' (Sum.inr 0)
  have hnorm_d : ‖v - v'‖ ^ 2 = (θ - θ') ^ 2 + (x - x') ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, θ, x, θ', x']
  have hinn : ⟪v - v', gradient asymQuarticPot v - gradient asymQuarticPot v'⟫_ℝ =
      (4 * (θ - θ') ^ 2 - 2 * (θ - θ') * (x - x') + 2 * (x - x') ^ 2) +
        (x - x') ^ 2 * (2 + (3 / 2 : ℝ) * (x + x') + (x ^ 2 + x * x' + x' ^ 2)) := by
    rw [asymQuarticPot_grad, asymQuarticPot_grad, ← tIplaPair_sub,
      inner_eq_tIplaPairTheta_add_tIplaPairX, tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair,
      PiLp.inner_apply, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.sum_singleton]
    simp only [tIplaPairTheta_apply, tIplaPairX_apply, PiLp.sub_apply, Real.inner_apply]
    dsimp only [θ, x, θ', x']
    ring
  have hq : 0 ≤ 2 + (3 / 2 : ℝ) * (x + x') + (x ^ 2 + x * x' + x' ^ 2) := by
    nlinarith [sq_nonneg (x - x'), sq_nonneg (x + x' + 1)]
  rw [one_mul, hnorm_d, hinn]
  nlinarith [sq_nonneg ((θ - θ') - (x - x')), mul_nonneg (sq_nonneg (x - x')) hq]

/-- Unique joint minimizer and rescaled joint minimizer of `asymQuarticPot` are `0`. -/
theorem rescaledJointMinimizer_asymQuarticPot (N : ℕ) :
    rescaledJointMinimizer N asymQuarticPot = 0 := by
  have hsc := hasStrongConvexGrad_asymQuarticPot.strongConvexOn
  have hmin : jointMinimizer asymQuarticPot = 0 :=
    (eq_jointMinimizer_of_isMinOn hsc one_pos fun v _ ↦ by
      change asymQuarticPot 0 ≤ asymQuarticPot v
      rw [asymQuarticPot_def, asymQuarticPot_def]
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_self, add_zero]
      have hsq1 : 0 ≤ (2 * v (Sum.inl 0) - v (Sum.inr 0)) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (v (Sum.inr 0) * (v (Sum.inr 0) + 1)) ^ 2 := sq_nonneg _
      linarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inr 0))]).symm
  rw [rescaledJointMinimizer_def, hmin, tIplaPairTheta_zero, tIplaPairX_zero,
    show (fun _ : Fin N ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 from rfl, tIplaState_zero, map_zero]

private noncomputable def finOneProdEquivMain :
    EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ × (Fin 0 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0)

private lemma measurePreserving_finOneProdEquivMain :
    MeasurePreserving finOneProdEquivMain volume (volume.prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0)

private lemma marginalLikelihood_asymQuarticPot_eq (t : ℝ) :
    marginalLikelihood asymQuarticPot (WithLp.toLp 2 fun _ : Fin 1 ↦ t) =
      ∫ x : ℝ, Real.exp (-(2 * t ^ 2 - t * x + 2 * x ^ 2 +
        (1 / 2 : ℝ) * x ^ 3 + (1 / 4 : ℝ) * x ^ 4)) := by
  have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
    ⟨by rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp⟩
  have heq : ∀ x : EuclideanSpace ℝ (Fin 1),
      Real.exp (-asymQuarticPot (tIplaPair (WithLp.toLp 2 fun _ : Fin 1 ↦ t) x)) =
        Real.exp (-(2 * t ^ 2 - t * (finOneProdEquivMain x).1 +
          2 * (finOneProdEquivMain x).1 ^ 2 + (1 / 2 : ℝ) * (finOneProdEquivMain x).1 ^ 3 +
          (1 / 4 : ℝ) * (finOneProdEquivMain x).1 ^ 4)) := fun x ↦ by
    rw [asymQuarticPot_def]; simp [finOneProdEquivMain]
  rw [marginalLikelihood_def]
  simp_rw [heq]
  have hf_int : Integrable (fun p : ℝ × (Fin 0 → ℝ) ↦ Real.exp (-(2 * t ^ 2 - t * p.1 +
      2 * p.1 ^ 2 + (1 / 2 : ℝ) * p.1 ^ 3 + (1 / 4 : ℝ) * p.1 ^ 4)))
      (volume.prod (volume : Measure (Fin 0 → ℝ))) :=
    (measurePreserving_finOneProdEquivMain.integrable_comp_emb
      finOneProdEquivMain.measurableEmbedding).mp (by
        simpa only [Function.comp_def, ← heq] using
          integrable_exp_neg_tIplaPair hasStrongConvexGrad_asymQuarticPot.strongConvexOn one_pos
            (WithLp.toLp 2 fun _ : Fin 1 ↦ t))
  calc ∫ x : EuclideanSpace ℝ (Fin 1), _ ∂volume
      = ∫ p : ℝ × (Fin 0 → ℝ), Real.exp (-(2 * t ^ 2 - t * p.1 + 2 * p.1 ^ 2 +
          (1 / 2 : ℝ) * p.1 ^ 3 + (1 / 4 : ℝ) * p.1 ^ 4)) ∂(volume.prod volume) :=
        measurePreserving_finOneProdEquivMain.integral_comp'
          (fun p : ℝ × (Fin 0 → ℝ) ↦ Real.exp (-(2 * t ^ 2 - t * p.1 + 2 * p.1 ^ 2 +
            (1 / 2 : ℝ) * p.1 ^ 3 + (1 / 4 : ℝ) * p.1 ^ 4)))
    _ = ∫ x : ℝ, _ := by rw [integral_prod _ hf_int]; simp [integral_const]

/-- Strict positivity of `‖marginalMaximizer asymQuarticPot‖` (`θ* ≠ 0 = (z*)_θ`). -/
theorem marginalMaximizer_asymQuarticPot_ne_zero :
    marginalMaximizer asymQuarticPot ≠ 0 := by
  intro h0
  have hsc := hasStrongConvexGrad_asymQuarticPot.strongConvexOn
  have hmax : IsLocalMax (fun t : ℝ ↦ marginalLikelihood asymQuarticPot
      (WithLp.toLp 2 fun _ : Fin 1 ↦ t)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), _
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hm := isMaxOn_marginalMaximizer hsc one_pos (mem_univ (WithLp.toLp 2 fun _ : Fin 1 ↦ t))
    dsimp only [Set.mem_ofPred_eq] at hm
    rwa [h0, show (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ) from rfl]
      at hm
  let V : ℝ → ℝ := fun x ↦ 2 * x ^ 2 + (1 / 2 : ℝ) * x ^ 3 + (1 / 4 : ℝ) * x ^ 4
  let F : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-(2 * t ^ 2 - t * x + V x))
  let F' : ℝ → ℝ → ℝ := fun t x ↦ (x - 4 * t) * F t x
  let bd : ℝ → ℝ := fun x ↦ (x ^ 2 + 5) * Real.exp (1 / 2) * Real.exp (-x ^ 2)
  have hV_low (x : ℝ) : (3 / 2 : ℝ) * x ^ 2 ≤ V x := by
    dsimp [V]; nlinarith [sq_nonneg (x * (x + 1))]
  have hF_bd {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) 1) (x : ℝ) :
      F t x ≤ Real.exp (1 / 2) * Real.exp (-x ^ 2) := by
    have ht1 : |t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have htsq : t ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have htx : t * x ≤ (1 / 2 : ℝ) * x ^ 2 + 1 / 2 := by nlinarith [sq_nonneg (t - x), htsq]
    have hexp_le : -(2 * t ^ 2 - t * x + V x) ≤ 1 / 2 + -x ^ 2 := by
      linarith [hV_low x, sq_nonneg t]
    exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_add _ _)
  have hbd_int : Integrable bd volume := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
      convert integrable_exp_neg_mul_sq zero_lt_one using 2 with u; rw [neg_one_mul]
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2)) volume := by
      convert integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (s := 2) (by norm_num) using 2 with u
      rw [Real.rpow_two, neg_one_mul]
    have hcomb := (h2.add (h1.const_mul 5)).const_mul (Real.exp (1 / 2))
    refine hcomb.congr (.of_forall fun x ↦ ?_)
    dsimp only [bd, Pi.add_apply]; ring
  have hlin_bd (x : ℝ) : |x| + 4 ≤ x ^ 2 + 5 := by
    nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x]
  have hF0_int : Integrable (F 0) volume := by
    refine hbd_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1x : (1 : ℝ) ≤ x ^ 2 + 5 := by nlinarith [sq_nonneg x]
    have hle := (hF_bd (Metric.mem_ball_self zero_lt_one) x).trans
      (le_mul_of_one_le_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) h1x)
    exact hle.trans_eq (by dsimp [bd]; ring)
  have hF'0_int : Integrable (F' 0) volume := by
    refine hbd_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ ?_)
    have hle := hF_bd (Metric.mem_ball_self zero_lt_one) x
    dsimp only [F', bd]; rw [mul_zero, sub_zero, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc |x| * F 0 x
        ≤ (x ^ 2 + 5) * F 0 x := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [hlin_bd x]
      _ ≤ (x ^ 2 + 5) * (Real.exp (1 / 2) * Real.exp (-x ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  have hderiv : HasDerivAt (fun t : ℝ ↦ marginalLikelihood asymQuarticPot
      (WithLp.toLp 2 fun _ : Fin 1 ↦ t)) (∫ x : ℝ, F' 0 x) 0 := by
    rw [show (fun t : ℝ ↦ marginalLikelihood asymQuarticPot (WithLp.toLp 2 fun _ : Fin 1 ↦ t)) =
        fun t ↦ ∫ x : ℝ, F t x from funext fun t ↦ by
      rw [marginalLikelihood_asymQuarticPot_eq]; congr 1; ext x; dsimp [F, V]; ring_nf]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable (by fun_prop)) hF0_int
      (Continuous.aestronglyMeasurable (by fun_prop) : AEStronglyMeasurable (F' 0) volume)
      (.of_forall fun x t ht ↦ ?_) hbd_int (.of_forall fun x t _ ↦ ?_)).2
    · have ht1 : |t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
      have hxt : |x - 4 * t| ≤ x ^ 2 + 5 := by
        have h1 : |x - 4 * t| ≤ |x| + 4 * |t| :=
          (abs_sub x (4 * t)).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)])
        linarith [hlin_bd x]
      dsimp only [F', bd]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul hxt (hF_bd ht x) (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
    · have hd_in : HasDerivAt (fun s : ℝ ↦ -(2 * s ^ 2 - s * x + V x)) (x - 4 * t) t := by
        have h := (((hasDerivAt_pow 2 t).const_mul 2).sub ((hasDerivAt_id t).mul_const x)).add
          (hasDerivAt_const t (V x))
        exact h.neg.congr_deriv (by simp; ring)
      exact (hd_in.exp).congr_deriv (by dsimp [F']; ring)
  have hzero : ∫ x : ℝ, F' 0 x = 0 := hmax.hasDerivAt_eq_zero hderiv
  have hneg : ∫ x : ℝ, F' 0 x < 0 := by
    let g : ℝ → ℝ := fun x ↦ -(F' 0 x + F' 0 (-x))
    have hF'neg : Integrable (fun x : ℝ ↦ F' 0 (-x)) volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
        (Homeomorph.neg ℝ).measurableEmbedding |>.mpr hF'0_int
    have hsum_eq : 2 * ∫ x : ℝ, F' 0 x = -∫ x : ℝ, g x := by
      have hneg_eq : ∫ x : ℝ, F' 0 (-x) = ∫ x : ℝ, F' 0 x :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
          (Homeomorph.neg ℝ).measurableEmbedding (F' 0)
      dsimp only [g]; rw [integral_neg, integral_add hF'0_int hF'neg, hneg_eq]; ring
    have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
      have h0 : F' 0 x + F' 0 (-x) = x * (Real.exp (-V x) - Real.exp (-V (-x))) := by
        dsimp [F', F]; simp; ring
      have hg_eq : g x = x * (Real.exp (-V (-x)) - Real.exp (-V x)) := by dsimp [g]; linarith
      rw [hg_eq]
      rcases le_total 0 x with hx | hx
      · refine mul_nonneg hx (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
        dsimp [V]; linarith [pow_nonneg hx 3]
      · refine mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.mpr (Real.exp_le_exp.mpr ?_))
        dsimp [V]; have hcube : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
        linarith
    have hg_int : Integrable g volume := (hF'0_int.add hF'neg).neg
    have hbox : Real.exp (-12) * (1 - Real.exp (-1)) ≤ ∫ x : ℝ, g x := by
      let c : ℝ := Real.exp (-12) * (1 - Real.exp (-1))
      have hc_le : ∀ x ∈ Icc (1 : ℝ) 2, c ≤ g x := fun x ⟨hx1, hx2⟩ ↦ by
        have h0 : F' 0 x + F' 0 (-x) = x * (Real.exp (-V x) - Real.exp (-V (-x))) := by
          dsimp [F', F]; simp; ring
        have hg_eq : g x = x * (Real.exp (-V (-x)) - Real.exp (-V x)) := by dsimp [g]; linarith
        have hV_diff : V (-x) ≤ 12 := by
          dsimp [V]; nlinarith [pow_le_pow_left₀ (by linarith) hx2 2,
            pow_le_pow_left₀ (by linarith) hx2 4, pow_nonneg (by linarith : 0 ≤ x) 3]
        have hxsq : 1 ≤ x ^ 2 := by nlinarith
        have hcube : 1 ≤ x ^ 3 := by nlinarith
        have hfact : Real.exp (-V (-x)) - Real.exp (-V x) =
            Real.exp (-V (-x)) * (1 - Real.exp (-(x ^ 3))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; dsimp [V]; ring
        have he1 : Real.exp (-12) ≤ Real.exp (-V (-x)) := Real.exp_le_exp.mpr (by linarith)
        have he2 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(x ^ 3)) :=
          sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
        rw [hg_eq, hfact]
        have hc1 : c ≤ Real.exp (-V (-x)) * (1 - Real.exp (-(x ^ 3))) :=
          mul_le_mul he1 he2 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
            (Real.exp_pos _).le
        exact hc1.trans (le_mul_of_one_le_left (mul_nonneg (Real.exp_pos _).le
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))) hx1)
      have hset : ∫ _x in Icc (1 : ℝ) 2, c = c := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
      have hm1 : ∫ _x in Icc (1 : ℝ) 2, c ≤ ∫ x in Icc (1 : ℝ) 2, g x :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          hg_int.integrableOn measurableSet_Icc hc_le
      have hm2 : ∫ x in Icc (1 : ℝ) 2, g x ≤ ∫ x : ℝ, g x :=
        setIntegral_le_integral hg_int (.of_forall hg_nn)
      linarith
    have hc_pos : 0 < Real.exp (-12) * (1 - Real.exp (-1)) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
    linarith
  linarith

/-- **Erratum 3 counterexample (`Theorem 1`)**: for `asymQuarticPot` (`L = 14, ℓ = 2, p = 5, μ = 1`)
with `z₀ = 0`, for sufficiently large `N` and small `λ > 0`, the unamended `Theorem 1` RHS (with
spurious denominator `μ * N ^ (2 * (ℓ + 1))` in the last term) is strictly smaller than
`√(E[‖θ* - θ_0^{λ,u}‖²]) = ‖θ*‖` at `n = 0`. -/
theorem erratum3_thm1_unrepaired_false :
    ∃ (N : ℕ) (_ : 0 < N) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ → Ω → EuclideanSpace ℝ (Fin 1 ⊕ (Fin N × Fin 1))),
      IsStandardBrownianVec (tIplaVecToFinBM B) P ∧
      HasPolyLipGrad 14 2 asymQuarticPot ∧
      HasStrongConvexGrad 1 asymQuarticPot ∧
      HasFiniteInitialMoment (dθ := 1) (dx := 1) (N := N) 2 P (fun _ ↦ 0) ∧
      ¬ (∃ C > 0, ∀ lam ∈ Ioo 0 ((N : ℝ) ^ (2 * (2 : ℝ) + 1) / (8 * 1)), ∀ n : ℕ,
        Real.sqrt (∫ ω, ‖marginalMaximizer asymQuarticPot -
            tIplaStateTheta (tIplaUIter 1 lam (tIplaExponent 2) N asymQuarticPot
              (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
              (tIplaUnrescale N (0 : EuclideanSpace ℝ (Fin 1 ⊕ (Fin N × Fin 1)))) n)‖ ^ 2 ∂P) ≤
          Real.sqrt ((1 : ℝ) / (1 * (N : ℝ))) +
            Real.sqrt lam * C * (1 + (1 : ℝ) / (N : ℝ) + (1 : ℝ)) ^ ((2 : ℝ) + 1) +
            Real.exp (-1 * (n : ℝ) * lam / (N : ℝ) ^ (2 * (2 : ℝ) + 1)) *
              (Real.sqrt (∫ _ω, ‖(0 : EuclideanSpace ℝ (Fin 1 ⊕ (Fin N × Fin 1))) -
                  rescaledJointMinimizer N asymQuarticPot‖ ^ 2 ∂P) +
                Real.sqrt (((1 : ℝ) * N + 1) / (1 * (N : ℝ) ^ (2 * ((2 : ℝ) + 1)))))) := by
  have hθ_pos : 0 < ‖marginalMaximizer asymQuarticPot‖ :=
    norm_pos_iff.mpr marginalMaximizer_asymQuarticPot_ne_zero
  obtain ⟨N0, hN0⟩ := exists_nat_gt (16 / ‖marginalMaximizer asymQuarticPot‖ ^ 2)
  let N : ℕ := max 1 N0
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N0)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_gt : 16 / ‖marginalMaximizer asymQuarticPot‖ ^ 2 < (N : ℝ) :=
    lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_right 1 N0))
  obtain ⟨Ω, hΩ, P, B_fin, hB_fin⟩ := exists_isStandardBrownianVec (1 + N * 1)
  have : IsProbabilityMeasure P := hB_fin.isProbabilityMeasure
  let B := tIplaFinToVecBM (dθ := 1) (dx := 1) (N := N) B_fin
  have hB : IsStandardBrownianVec (tIplaVecToFinBM B) P := by
    have hB_eq : tIplaVecToFinBM B = B_fin :=
      funext fun t ↦ funext fun ω ↦ tIplaVecToFinBM_tIplaFinToVecBM B_fin t ω
    exact hB_eq ▸ hB_fin
  let z₀ : Ω → tState(1, 1, N) := fun _ ↦ 0
  have hz_fin : HasFiniteInitialMoment (dθ := 1) (dx := 1) (N := N) 2 P z₀ :=
    (hasFiniteInitialMoment_iff 2 P z₀).mpr ⟨aestronglyMeasurable_const, by
      simp only [z₀, norm_zero, Real.zero_rpow (by positivity : 4 * ((2 : ℝ) + 1) ≠ 0)]
      exact integrable_zero Ω ℝ P⟩
  refine ⟨N, hN, Ω, hΩ, P, B, hB, hasPolyLipGrad_asymQuarticPot,
    hasStrongConvexGrad_asymQuarticPot, hz_fin, ?_⟩
  rintro ⟨C, hC, hbd⟩
  let lam_max : ℝ := (N : ℝ) ^ (2 * (2 : ℝ) + 1) / (8 * 1)
  have hlam_max : 0 < lam_max := by positivity
  let lam : ℝ := min (lam_max / 2) ((‖marginalMaximizer asymQuarticPot‖ / (8 * C * 27)) ^ 2)
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_lt : lam < lam_max := (min_le_left _ _).trans_lt (by linarith)
  have h0 := hbd lam ⟨hlam_pos, hlam_lt⟩ 0
  have hsqrt1 : Real.sqrt ((1 : ℝ) / (1 * (N : ℝ))) < ‖marginalMaximizer asymQuarticPot‖ / 4 := by
    refine Real.sqrt_lt' (by positivity) |>.mpr ?_
    rw [one_mul, div_pow, div_lt_iff₀ hN_pos, mul_comm, ← div_lt_iff₀ (by positivity)]
    exact hN_gt.trans_eq' (by ring)
  have hsqrt2 : Real.sqrt (((1 : ℝ) * N + 1) / (1 * (N : ℝ) ^ (2 * ((2 : ℝ) + 1)))) <
      ‖marginalMaximizer asymQuarticPot‖ / 2 := by
    refine Real.sqrt_lt' (by positivity) |>.mpr ?_
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hpow : (N : ℝ) ≤ (N : ℝ) ^ 5 :=
      le_self_pow₀ hN1 (by norm_num : 5 ≠ 0)
    have hle1 : ((1 : ℝ) * N + 1) / (1 * (N : ℝ) ^ (2 * ((2 : ℝ) + 1))) ≤ 2 / (N : ℝ) := by
      rw [show (2 * ((2 : ℝ) + 1) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      calc (1 * (N : ℝ) + 1) * N ≤ (2 * N) * N := by nlinarith
        _ = 2 * N ^ 2 := by ring
        _ ≤ 2 * (1 * N ^ 6) := by nlinarith [hpow]
    have hlt2 : 2 / (N : ℝ) < (‖marginalMaximizer asymQuarticPot‖ / 2) ^ 2 := by
      have hdiv : 2 / (‖marginalMaximizer asymQuarticPot‖ / 2) ^ 2 =
          8 / ‖marginalMaximizer asymQuarticPot‖ ^ 2 := by ring
      rw [div_lt_iff₀ hN_pos, mul_comm, ← div_lt_iff₀ (by positivity), hdiv]
      have h8lt16 : 8 / ‖marginalMaximizer asymQuarticPot‖ ^ 2 <
          16 / ‖marginalMaximizer asymQuarticPot‖ ^ 2 := by
        rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num
      linarith [hN_gt, h8lt16]
    exact hle1.trans_lt hlt2
  have hsqrt3 : Real.sqrt lam * C * (1 + (1 : ℝ) / (N : ℝ) + (1 : ℝ)) ^ ((2 : ℝ) + 1) ≤
      ‖marginalMaximizer asymQuarticPot‖ / 8 := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hdim : (1 + (1 : ℝ) / (N : ℝ) + (1 : ℝ)) ^ ((2 : ℝ) + 1) ≤ 27 := by
      rw [show ((2 : ℝ) + 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hbase : 1 + (1 : ℝ) / (N : ℝ) + 1 ≤ 3 := by
        linarith [div_le_one_of_le₀ hN1 hN_pos.le]
      exact (pow_le_pow_left₀ (by positivity) hbase 3).trans_eq (by norm_num)
    have hsl : Real.sqrt lam ≤ ‖marginalMaximizer asymQuarticPot‖ / (8 * C * 27) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, (min_le_right _ _).trans_eq (by rfl)⟩
    calc Real.sqrt lam * C * (1 + (1 : ℝ) / (N : ℝ) + 1) ^ ((2 : ℝ) + 1)
        ≤ (‖marginalMaximizer asymQuarticPot‖ / (8 * C * 27)) * C * 27 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsl hC.le) hdim (by positivity) (by positivity)
      _ = ‖marginalMaximizer asymQuarticPot‖ / 8 := by field_simp [hC.ne']
  have hlhs : Real.sqrt (∫ ω, ‖marginalMaximizer asymQuarticPot -
      tIplaStateTheta (tIplaUIter 1 lam (tIplaExponent 2) N asymQuarticPot
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale N (0 : EuclideanSpace ℝ (Fin 1 ⊕ (Fin N × Fin 1)))) 0)‖ ^ 2 ∂P) =
      ‖marginalMaximizer asymQuarticPot‖ := by
    simp [tIplaUIter_zero, integral_const, probReal_univ, Real.sqrt_sq (norm_nonneg _)]
  rw [hlhs, rescaledJointMinimizer_asymQuarticPot] at h0
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero, one_mul, sub_self,
    norm_zero, zero_pow two_ne_zero, integral_zero, Real.sqrt_zero, zero_add] at h0
  simp only [one_mul] at hsqrt1 hsqrt2
  linarith

end Erratum3Theorem1Counterexample

/-! ### Part 4: `Theorem 2` for `tIPLAc` -/

section TheoremTwo

variable {dθ dx d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {L ℓ μ ρ M₀ lam : ℝ}

/-- **Theorem 2 (`tIPLAc`, decoupled `A3-i`, `W₂` explicit-constant form, repaired per
Errata 4–5)**. -/
theorem thm2_tIPLAc_coordDissip_global_error_wasserstein {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N) (hlam : lam ∈ Ioo 0 (1 / (4 * μ)))
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
        (P.map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)) ≤
      ENNReal.ofReal (Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) +
        Real.exp (-μ * (n : ℝ) * lam) *
          (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
            Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) +
        Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
          (1 + (dθ : ℝ) + (dx : ℝ)) ^ (ℓ + 1)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have : IsProbabilityMeasure (tIplaThetaMarginal (dθ := dθ) (dx := dx) N U) :=
    isProbabilityMeasure_tIplaThetaMarginal hN hU_sc.strongConvexOn hU_sc.2.1
  have hℓ : 0 < ℓ := hU_lip.2.2.1
  have hz₀_mem : MemLp z₀ 2 P := (hz₀.hasFiniteInitialMoment hN (by linarith)).memLp_two hℓ.le
  obtain ⟨Z, hZ⟩ := exists_solvesCContIPS hN hU_lip hU_sc hz₀_meas hz₀_mem hzB hB
  have hϑ_meas : Measurable (fun ω ↦ tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) :=
    measurable_tIplaStateTheta.comp
      ((tIplaUnrescale N).continuous.measurable.comp (hZ.measurable_eval (lam * (n : ℝ))))
  have htri := w2_global_error_decomposition (P := P) (marginalMaximizer U)
    (tIplaThetaMarginal (dθ := dθ) (dx := dx) N U) hϑ_meas
    (θ_alg := fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n))
  have h1 := prop2_dirac_thetaMarginal_wasserstein (N := N) hN hU_sc
  have h2_raw := prop4_cCont_ergodicity hN hU_lip hU_sc hB hz₀_meas hz₀_mem hZ
    (mul_nonneg hlam.1.le (Nat.cast_nonneg n))
  have h2 : TauCeti.wassersteinEDist 2 (tIplaThetaMarginal (dθ := dθ) (dx := dx) N U)
      (P.map fun ω ↦ tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) ≤
      ENNReal.ofReal (Real.exp (-μ * (n : ℝ) * lam) *
        (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ))))) := by
    rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable]
    simp_rw [tIplaStateTheta_tIplaUnrescale]
    refine h2_raw.trans_eq (congrArg ENNReal.ofReal ?_); congr 2; ring
  have h3 := prop6_tIPLAc_coordDissip_discretization_wasserstein hU_lip hU_sc hU_cd hN hlam hz₀ hB
    hzB hZ n
  rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable] at h3
  refine (htri.trans (add_le_add (add_le_add h1 h2) h3)).trans ?_
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hC_pos := tIplaCDiscretizationConst_pos (ℓ := ℓ) (L := L) hμ hb_nn hz₀.2.1
  have hR1 : 0 ≤ Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) := Real.sqrt_nonneg _
  have hR2 : 0 ≤ Real.exp (-μ * (n : ℝ) * lam) *
      (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hR3 : 0 ≤ Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
      (1 + (dθ : ℝ) + (dx : ℝ)) ^ (ℓ + 1) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC_pos.le) (by positivity)
  rw [← ENNReal.ofReal_add hR1 hR2, ← ENNReal.ofReal_add (add_nonneg hR1 hR2) hR3]

/-- **Theorem 2 (`tIPLAc`, decoupled `A3-i`, `L²` explicit-constant form)**. -/
theorem thm2_tIPLAc_coordDissip_global_error_explicit {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N) (hlam : lam ∈ Ioo 0 (1 / (4 * μ)))
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤
      Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) +
        Real.exp (-μ * (n : ℝ) * lam) *
          (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
            Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) +
        Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
          (1 + (dθ : ℝ) + (dx : ℝ)) ^ (ℓ + 1) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hW := isStandardBrownianVec_tIplaScaledBM hlam.1 hB
  have hg_meas : Measurable (fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)) :=
    measurable_tIplaStateTheta.comp (measurable_tIplaCIter μ lam N U
      (measurable_tIplaBMIncrement hW) ((tIplaUnrescale N).continuous.measurable.comp hz₀_meas) n)
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hC_pos := tIplaCDiscretizationConst_pos (ℓ := ℓ) (L := L) hμ hb_nn hz₀.2.1
  have hR_nn : 0 ≤ Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) +
      Real.exp (-μ * (n : ℝ) * lam) *
        (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) +
      Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (dθ : ℝ) + (dx : ℝ)) ^ (ℓ + 1) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le (add_nonneg
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        hC_pos.le) (by positivity))
  exact l2_root_le_of_wassersteinEDist_dirac_le hg_meas hR_nn
    (thm2_tIPLAc_coordDissip_global_error_wasserstein hU_lip hU_sc hU_cd hN hlam hz₀ hz₀_meas hB
      hzB n)

/-- **Theorem 2 (`tIPLAc`, decoupled `A3-i`, existential-`C` form)**:
valid for every `lam₀ < 1 / (4 * μ)`, all `lam ∈ (0, lam₀)`, and all `n : ℕ`. -/
theorem thm2_tIPLAc_coordDissip_global_error {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N)
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    {lam₀ : ℝ} (hlam₀ : lam₀ < 1 / (4 * μ)) :
    ∃ C > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ n : ℕ,
      Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤
        Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) +
          Real.exp (-μ * (n : ℝ) * lam) *
            (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
              Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) +
          Real.sqrt lam * C * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (ℓ + 1) := by
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  exact ⟨tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L,
    tIplaCDiscretizationConst_pos hμ hb_nn hz₀.2.1,
    fun lam hlam n ↦ thm2_tIPLAc_coordDissip_global_error_explicit hU_lip hU_sc hU_cd hN
      ⟨hlam.1, hlam.2.trans hlam₀⟩ hz₀ hz₀_meas hB hzB n⟩

/-- **Theorem 2 (`tIPLAc`, coupled `A3-ii`, `W₂` explicit-constant form, repaired per
Errata 4–5)**. -/
theorem thm2_tIPLAc_coupledCoordDissip_global_error_wasserstein {U : tPair(d, d) → ℝ}
    {z₀ : Ω → tState(d, d, N)} {B : ℝ → Ω → tState(d, d, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam : lam ∈ Ioo 0 (1 / (8 * μ)))
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
        (P.map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)) ≤
      ENNReal.ofReal (Real.sqrt ((d : ℝ) / (μ * (N : ℝ))) +
        Real.exp (-μ * (n : ℝ) * lam) *
          (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
            Real.sqrt (((d : ℝ) * N + d) / (μ * (N : ℝ)))) +
        Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
          (1 + (d : ℝ) + (d : ℝ)) ^ (ℓ + 1)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have : IsProbabilityMeasure (tIplaThetaMarginal (dθ := d) (dx := d) N U) :=
    isProbabilityMeasure_tIplaThetaMarginal hN hU_sc.strongConvexOn hU_sc.2.1
  have hℓ : 0 < ℓ := hU_lip.2.2.1
  have hz₀_mem : MemLp z₀ 2 P := (hz₀.hasFiniteInitialMoment hN (by linarith)).memLp_two hℓ.le
  obtain ⟨Z, hZ⟩ := exists_solvesCContIPS hN hU_lip hU_sc hz₀_meas hz₀_mem hzB hB
  have hϑ_meas : Measurable (fun ω ↦ tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) :=
    measurable_tIplaStateTheta.comp
      ((tIplaUnrescale N).continuous.measurable.comp (hZ.measurable_eval (lam * (n : ℝ))))
  have htri := w2_global_error_decomposition (P := P) (marginalMaximizer U)
    (tIplaThetaMarginal (dθ := d) (dx := d) N U) hϑ_meas
    (θ_alg := fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n))
  have h1 := prop2_dirac_thetaMarginal_wasserstein (N := N) hN hU_sc
  have h2_raw := prop4_cCont_ergodicity hN hU_lip hU_sc hB hz₀_meas hz₀_mem hZ
    (mul_nonneg hlam.1.le (Nat.cast_nonneg n))
  have h2 : TauCeti.wassersteinEDist 2 (tIplaThetaMarginal (dθ := d) (dx := d) N U)
      (P.map fun ω ↦ tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) ≤
      ENNReal.ofReal (Real.exp (-μ * (n : ℝ) * lam) *
        (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((d : ℝ) * N + d) / (μ * (N : ℝ))))) := by
    rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable]
    simp_rw [tIplaStateTheta_tIplaUnrescale]
    refine h2_raw.trans_eq (congrArg ENNReal.ofReal ?_); congr 2; ring
  have h3 := prop6_tIPLAc_coupledCoordDissip_discretization_wasserstein hU_lip hU_sc hU_ccd hN hlam
    hz₀ hB hzB hZ n
  rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable] at h3
  refine (htri.trans (add_le_add (add_le_add h1 h2) h3)).trans ?_
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hC_pos := tIplaCDiscretizationConst_pos (ℓ := ℓ) (L := L) hμ hb_nn hz₀.2.1
  have hR1 : 0 ≤ Real.sqrt ((d : ℝ) / (μ * (N : ℝ))) := Real.sqrt_nonneg _
  have hR2 : 0 ≤ Real.exp (-μ * (n : ℝ) * lam) *
      (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt (((d : ℝ) * N + d) / (μ * (N : ℝ)))) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hR3 : 0 ≤ Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
      (1 + (d : ℝ) + (d : ℝ)) ^ (ℓ + 1) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC_pos.le) (by positivity)
  rw [← ENNReal.ofReal_add hR1 hR2, ← ENNReal.ofReal_add (add_nonneg hR1 hR2) hR3]

/-- **Theorem 2 (`tIPLAc`, coupled `A3-ii`, `L²` explicit-constant form)**. -/
theorem thm2_tIPLAc_coupledCoordDissip_global_error_explicit {U : tPair(d, d) → ℝ}
    {z₀ : Ω → tState(d, d, N)} {B : ℝ → Ω → tState(d, d, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam : lam ∈ Ioo 0 (1 / (8 * μ)))
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤
      Real.sqrt ((d : ℝ) / (μ * (N : ℝ))) +
        Real.exp (-μ * (n : ℝ) * lam) *
          (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
            Real.sqrt (((d : ℝ) * N + d) / (μ * (N : ℝ)))) +
        Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
          (1 + (d : ℝ) + (d : ℝ)) ^ (ℓ + 1) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hW := isStandardBrownianVec_tIplaScaledBM hlam.1 hB
  have hg_meas : Measurable (fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)) :=
    measurable_tIplaStateTheta.comp (measurable_tIplaCIter μ lam N U
      (measurable_tIplaBMIncrement hW) ((tIplaUnrescale N).continuous.measurable.comp hz₀_meas) n)
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hC_pos := tIplaCDiscretizationConst_pos (ℓ := ℓ) (L := L) hμ hb_nn hz₀.2.1
  have hR_nn : 0 ≤ Real.sqrt ((d : ℝ) / (μ * (N : ℝ))) +
      Real.exp (-μ * (n : ℝ) * lam) *
        (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((d : ℝ) * N + d) / (μ * (N : ℝ)))) +
      Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (d : ℝ) + (d : ℝ)) ^ (ℓ + 1) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le (add_nonneg
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        hC_pos.le) (by positivity))
  exact l2_root_le_of_wassersteinEDist_dirac_le hg_meas hR_nn
    (thm2_tIPLAc_coupledCoordDissip_global_error_wasserstein hU_lip hU_sc hU_ccd hN hlam hz₀
      hz₀_meas hB hzB n)

/-- **Theorem 2 (`tIPLAc`, coupled `A3-ii`, existential-`C` form)**:
valid for every `lam₀ < 1 / (8 * μ)`, all `lam ∈ (0, lam₀)`, and all `n : ℕ`. -/
theorem thm2_tIPLAc_coupledCoordDissip_global_error {U : tPair(d, d) → ℝ}
    {z₀ : Ω → tState(d, d, N)} {B : ℝ → Ω → tState(d, d, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N)
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    {lam₀ : ℝ} (hlam₀ : lam₀ < 1 / (8 * μ)) :
    ∃ C > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ n : ℕ,
      Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤
        Real.sqrt ((d : ℝ) / (μ * (N : ℝ))) +
          Real.exp (-μ * (n : ℝ) * lam) *
            (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
              Real.sqrt (((d : ℝ) * N + d) / (μ * (N : ℝ)))) +
          Real.sqrt lam * C * (1 + (d : ℝ) + (d : ℝ)) ^ (ℓ + 1) := by
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  exact ⟨tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L,
    tIplaCDiscretizationConst_pos hμ hb_nn hz₀.2.1,
    fun lam hlam n ↦ thm2_tIPLAc_coupledCoordDissip_global_error_explicit hU_lip hU_sc hU_ccd hN
      ⟨hlam.1, hlam.2.trans hlam₀⟩ hz₀ hz₀_meas hB hzB n⟩

end TheoremTwo

end Papers.arxiv_2403_19587

end
end
