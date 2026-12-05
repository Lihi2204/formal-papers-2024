module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.LQCost

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Controlled Mean-Field Forward System and Cost Functional `(FLQ_λ)`

This module formalizes the controlled mean-field forward system `\eqref{eq. Fstate}`, the
forward quadratic cost `\eqref{eq. Fcost}`, Problem `(FLQ_\lambda)`, and the foundational energy
and bilinear bounds used in Section 3.1 (`lines 374–405`) of Wencan Wang and Huanjun Zhang,
*Indefinite linear quadratic control of mean-field backward stochastic differential equation*
(`arXiv:2412.20650v1`).

## Main declarations

- **Forward state system (`\eqref{eq. Fstate}`, `lines 376–382`)**:
  `Papers.arxiv_2412_20650.forwardStateInhomog`,
  `Papers.arxiv_2412_20650.IsForwardStateSol`,
  `Papers.arxiv_2412_20650.forwardStateX`,
  `Papers.arxiv_2412_20650.isForwardStateSol_forwardStateX`,
  `Papers.arxiv_2412_20650.exists_sSup_bound_isForwardStateSol`,
  `Papers.arxiv_2412_20650.IsForwardStateSol.isStateBSDESol`.
- **Forward cost & Problem `(FLQ_λ)` (`\eqref{eq. Fcost}`, `lines 384–402`)**:
  `Papers.arxiv_2412_20650.forwardCostBilinOfQuad`,
  `Papers.arxiv_2412_20650.forwardCostOfTriple`,
  `Papers.arxiv_2412_20650.forwardCostFunctional`,
  `Papers.arxiv_2412_20650.IsForwardOptimalControl`,
  `Papers.arxiv_2412_20650.forwardValueFunction`,
  `Papers.arxiv_2412_20650.exists_forwardCostBilinOfQuad_bound`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`): Section 3.1 (`lines 374–405`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace

section ForwardState

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
/-! ### 1. Controlled Mean-Field Forward SDE `\eqref{eq. Fstate}` -/

/-- Control-and-diffusion drift contribution
$B u + \widehat{B} \mathbb{E}[u] + C v + \widehat{C} \mathbb{E}[v]$ in `\eqref{eq. Fstate}`
(`lines 376–382` of `main.tex`). -/
def forwardStateInhomog (P : Measure Ω) (c : MeanFieldCoeffs n m)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  matVecMul (c.B (t : ℝ)) (u t ω) + matVecMul (c.BHat (t : ℝ)) (expectedProcess P u t) +
    matVecMul (c.C (t : ℝ)) (v t ω) + matVecMul (c.CHat (t : ℝ)) (expectedProcess P v t)

/-- Definitional expansion of `forwardStateInhomog`. -/
theorem forwardStateInhomog_def (P : Measure Ω) (c : MeanFieldCoeffs n m)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    forwardStateInhomog P c u v = fun (t : ℝ≥0) (ω : Ω) ↦
      matVecMul (c.B (t : ℝ)) (u t ω) + matVecMul (c.BHat (t : ℝ)) (expectedProcess P u t) +
        matVecMul (c.C (t : ℝ)) (v t ω) + matVecMul (c.CHat (t : ℝ)) (expectedProcess P v t) :=
  by rfl

/-- Pointwise evaluation of `forwardStateInhomog`. -/
@[simp, grind =] theorem forwardStateInhomog_apply (P : Measure Ω) (c : MeanFieldCoeffs n m)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ≥0) (ω : Ω) : forwardStateInhomog P c u v t ω =
      matVecMul (c.B (t : ℝ)) (u t ω) + matVecMul (c.BHat (t : ℝ)) (expectedProcess P u t) +
        matVecMul (c.C (t : ℝ)) (v t ω) + matVecMul (c.CHat (t : ℝ)) (expectedProcess P v t) :=
  by rfl

/-- `forwardStateInhomog` belongs to `MemProgressiveL2` under bounded coefficients and admissible
controls `(u, v)`. -/
theorem memProgressiveL2_forwardStateInhomog [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c)
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    MemProgressiveL2 ℱ P T (forwardStateInhomog P c u v) :=
  (((hu.matVecMul hc.2.2.1).add (hu.expectedProcess.matVecMul hc.2.2.2.1)).add
    (hv.matVecMul hc.2.2.2.2.1)).add (hv.expectedProcess.matVecMul hc.2.2.2.2.2)

/-- Solution predicate on `[0, T]` for the controlled mean-field forward system `\eqref{eq. Fstate}`
(`lines 376–382` of `main.tex`). -/
@[expose] def IsForwardStateSol (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (ξ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMeanFieldLinearSDESol hW T c.A c.AHat 0 0 ξ (forwardStateInhomog P c u v) v X

/-- Definitional expansion of `IsForwardStateSol`. -/
theorem isForwardStateSol_def (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (ξ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsForwardStateSol hW T c ξ u v X =
      IsMeanFieldLinearSDESol hW T c.A c.AHat 0 0 ξ (forwardStateInhomog P c u v) v X := by rfl

/-- Characterization of `IsForwardStateSol`. -/
@[simp, grind =] theorem isForwardStateSol_iff (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (ξ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsForwardStateSol hW T c ξ u v X ↔
      IsMeanFieldLinearSDESol hW T c.A c.AHat 0 0 ξ (forwardStateInhomog P c u v) v X := by rfl

/-- Existence of a solution to `\eqref{eq. Fstate}` under bounded coefficients. -/
theorem exists_isForwardStateSol (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hξ : MemAtTimeL2 ℱ P 0 ξ) (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    ∃ X, IsForwardStateSol hSW.isFilteredPreBrownian T c ξ u v X :=
  have := hSW.isProbabilityMeasure
  exists_isMeanFieldLinearSDESol hSW.isFilteredPreBrownian hSW.ae_continuous hc.1 hc.2.1
    (memDetLinfty_zero T) (memDetLinfty_zero T) hξ (memProgressiveL2_forwardStateInhomog hc hu hv)
    hv

/-- Canonical chosen state process `X` solving `\eqref{eq. Fstate}` for `(c, ξ, u, v)`. -/
def forwardStateX (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (ξ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : IsBoundedCoeffs T c ∧ MemAtTimeL2 ℱ P 0 ξ ∧
      MemProgressiveL2 ℱ P T u ∧ MemProgressiveL2 ℱ P T v then
    (exists_isForwardStateSol hSW h.1 h.2.1 h.2.2.1 h.2.2.2).choose else 0

/-- Definitional expansion of `forwardStateX`. -/
theorem forwardStateX_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (ξ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    forwardStateX hSW T c ξ u v = by
      classical
      exact if h : IsBoundedCoeffs T c ∧ MemAtTimeL2 ℱ P 0 ξ ∧
          MemProgressiveL2 ℱ P T u ∧ MemProgressiveL2 ℱ P T v then
        (exists_isForwardStateSol hSW h.1 h.2.1 h.2.2.1 h.2.2.2).choose else 0 := by rfl

/-- Specification theorem for `forwardStateX`. -/
theorem isForwardStateSol_forwardStateX (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hξ : MemAtTimeL2 ℱ P 0 ξ) (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    IsForwardStateSol hSW.isFilteredPreBrownian T c ξ u v (forwardStateX hSW T c ξ u v) := by
  classical
  rw [forwardStateX_def, dite_eq_left ⟨hc, hξ, hu, hv⟩]
  exact (exists_isForwardStateSol hSW hc hξ hu hv).choose_spec

/-- `forwardStateX` belongs to `MemContinuousL2 ℱ P T`. -/
theorem memContinuousL2_forwardStateX (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hξ : MemAtTimeL2 ℱ P 0 ξ) (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    MemContinuousL2 ℱ P T (forwardStateX hSW T c ξ u v) :=
  (isForwardStateSol_forwardStateX hSW hc hξ hu hv).1

/-- `forwardStateX` belongs to `MemProgressiveL2 ℱ P T`. -/
theorem memProgressiveL2_forwardStateX (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hξ : MemAtTimeL2 ℱ P 0 ξ) (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    MemProgressiveL2 ℱ P T (forwardStateX hSW T c ξ u v) :=
  have := hSW.isProbabilityMeasure
  (memContinuousL2_forwardStateX hSW hc hξ hu hv).memProgressiveL2

/-- Terminal state `forwardStateX ... T` belongs to `MemAtTimeL2 ℱ P T`. -/
theorem memAtTimeL2_forwardStateX_T (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hξ : MemAtTimeL2 ℱ P 0 ξ) (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    MemAtTimeL2 ℱ P T (forwardStateX hSW T c ξ u v T) :=
  (memContinuousL2_forwardStateX hSW hc hξ hu hv).memAtTimeL2 le_rfl

/-- A priori `𝒮²` and space-time `L²` energy bound for any solution to `\eqref{eq. Fstate}`. -/
theorem exists_sSup_bound_isForwardStateSol {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) :
    ∃ K > 0, ∀ {hW : IsFilteredPreBrownianReal ℱ W P},
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) →
      ∀ {ξ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
        {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)},
        MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
        IsForwardStateSol hW T c ξ u v X →
        (∫ ω, (sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) ^ 2 ∂P + expectedTimeEnergy P T X +
            ∫ ω, ‖X T ω‖ ^ 2 ∂P ≤
          K * (∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T u + expectedTimeEnergy P T v)) := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_sSup_bound_isMeanFieldLinearSDESol (ℱ := ℱ) (P := P)
    hc.1 hc.2.1 (memDetLinfty_zero T) (memDetLinfty_zero T)
  obtain ⟨c₁, _, hc₁⟩ := hc.2.2.1.exists_ae_norm_le
  obtain ⟨c₂, _, hc₂⟩ := hc.2.2.2.1.exists_ae_norm_le
  obtain ⟨c₃, _, hc₃⟩ := hc.2.2.2.2.1.exists_ae_norm_le
  obtain ⟨c₄, _, hc₄⟩ := hc.2.2.2.2.2.exists_ae_norm_le
  let L_B : ℝ := max (max c₁ c₂) (max c₃ c₄)
  have hBL : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖c.B (t : ℝ)‖ ≤ L_B :=
    (ae_timeMeasure_norm_le_of_memDetLinfty hc₁).mono fun _ h ↦
      h.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBHatL : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖c.BHat (t : ℝ)‖ ≤ L_B :=
    (ae_timeMeasure_norm_le_of_memDetLinfty hc₂).mono fun _ h ↦
      h.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCL : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖c.C (t : ℝ)‖ ≤ L_B :=
    (ae_timeMeasure_norm_le_of_memDetLinfty hc₃).mono fun _ h ↦
      h.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCHatL : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖c.CHat (t : ℝ)‖ ≤ L_B :=
    (ae_timeMeasure_norm_le_of_memDetLinfty hc₄).mono fun _ h ↦
      h.trans ((le_max_right _ _).trans (le_max_right _ _))
  let K : ℝ := (2 + (T : ℝ)) * K₀ * max 1 (8 * L_B ^ 2 + 1)
  refine ⟨K, by positivity, fun {hW} hcont {ξ u v X} hu hv hsol ↦ ?_⟩
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hinh_bd : expectedTimeEnergy P T (forwardStateInhomog P c u v) ≤
      8 * L_B ^ 2 * expectedTimeEnergy P T u + 8 * L_B ^ 2 * expectedTimeEnergy P T v := by
    have hadd := integral_exp_add_norm_sq_le 0
      ((hu.matVecMul hc.2.2.1).add (hu.expectedProcess.matVecMul hc.2.2.2.1))
      ((hv.matVecMul hc.2.2.2.2.1).add (hv.expectedProcess.matVecMul hc.2.2.2.2.2))
    have hmU := integral_exp_matVecMul_mean_sq_le 0 hc.2.2.1 hc.2.2.2.1 hBL hBHatL hu
    have hmV := integral_exp_matVecMul_mean_sq_le 0 hc.2.2.2.2.1 hc.2.2.2.2.2 hCL hCHatL hv
    simp only [zero_mul, Real.exp_zero, one_mul, Pi.add_apply] at hadd hmU hmV
    simp only [expectedTimeEnergy_apply, forwardStateInhomog_apply]
    have hae : ∀ p : ℝ≥0 × Ω,
        ‖matVecMul (c.B (p.1 : ℝ)) (u p.1 p.2) +
            matVecMul (c.BHat (p.1 : ℝ)) (expectedProcess P u p.1) +
            matVecMul (c.C (p.1 : ℝ)) (v p.1 p.2) +
            matVecMul (c.CHat (p.1 : ℝ)) (expectedProcess P v p.1)‖ ^ 2 =
          ‖(matVecMul (c.B (p.1 : ℝ)) (u p.1 p.2) +
              matVecMul (c.BHat (p.1 : ℝ)) (expectedProcess P u p.1)) +
            (matVecMul (c.C (p.1 : ℝ)) (v p.1 p.2) +
              matVecMul (c.CHat (p.1 : ℝ)) (expectedProcess P v p.1))‖ ^ 2 :=
      fun _ ↦ by simp only [add_assoc]
    simp_rw [hae]; linarith
  have hsSup := hK hcont (memProgressiveL2_forwardStateInhomog hc hu hv) hv hsol
  let SX : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)
  have hX_en : expectedTimeEnergy P T X ≤ (T : ℝ) * ∫ ω, SX ω ^ 2 ∂P := by
    have hX_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
      simpa [Function.uncurry] using memLp_one_iff_integrable.mp
        (hsol.1.memProgressiveL2.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
    have hSX_prod : Integrable (fun p : ℝ≥0 × Ω ↦ SX p.2 ^ 2) ((timeMeasure T).prod P) :=
      (hsol.1.2.2.comp_snd (timeMeasure T)).integrable_sq
    have hae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ‖X p.1 p.2‖ ^ 2 ≤ SX p.2 ^ 2 := by
      filter_upwards [ae_prod_le_of_timeMeasure P T,
        Measure.quasiMeasurePreserving_snd.ae hsol.1.2.1] with p hpT hcX
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact le_csSup (isCompact_Icc.image_of_continuousOn hcX.norm).bddAbove
        ⟨p.1, ⟨zero_le, hpT⟩, rfl⟩
    calc expectedTimeEnergy P T X
        = ∫ p : ℝ≥0 × Ω, ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := expectedTimeEnergy_def P T X
      _ ≤ ∫ p : ℝ≥0 × Ω, SX p.2 ^ 2 ∂((timeMeasure T).prod P) :=
          integral_mono_ae hX_int hSX_prod hae
      _ = ∫ _ : ℝ≥0, (∫ ω, SX ω ^ 2 ∂P) ∂(timeMeasure T) := integral_prod _ hSX_prod
      _ = (T : ℝ) * ∫ ω, SX ω ^ 2 ∂P := by
          simp only [integral_const, Measure.real, timeMeasure_univ, ENNReal.coe_toReal,
            smul_eq_mul]
  have hXT_bd : ∫ ω, ‖X T ω‖ ^ 2 ∂P ≤ ∫ ω, SX ω ^ 2 ∂P := by
    refine integral_mono_ae ((hsol.1.memAtTimeL2 le_rfl).2.norm.integrable_sq)
      hsol.1.2.2.integrable_sq (hsol.1.2.1.mono fun ω hcX ↦ ?_)
    exact pow_le_pow_left₀ (norm_nonneg _)
      (le_csSup (isCompact_Icc.image_of_continuousOn hcX.norm).bddAbove
        ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩) 2
  have hξ_nn : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hu_nn := expectedTimeEnergy_nonneg P T u
  have hv_nn := expectedTimeEnergy_nonneg P T v
  have hinh_nn := expectedTimeEnergy_nonneg P T (forwardStateInhomog P c u v)
  have h1 : 8 * L_B ^ 2 * expectedTimeEnergy P T u + 8 * L_B ^ 2 * expectedTimeEnergy P T v ≤
      max 1 (8 * L_B ^ 2 + 1) * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) := by
    nlinarith [le_max_right (1 : ℝ) (8 * L_B ^ 2 + 1)]
  have h2 : ∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T (forwardStateInhomog P c u v) +
        expectedTimeEnergy P T v ≤
      max 1 (8 * L_B ^ 2 + 1) *
        (∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T u + expectedTimeEnergy P T v) := by
    nlinarith [le_max_left (1 : ℝ) (8 * L_B ^ 2 + 1), le_max_right (1 : ℝ) (8 * L_B ^ 2 + 1)]
  have h3 : (2 + (T : ℝ)) * ∫ ω, SX ω ^ 2 ∂P ≤
      K * (∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T u + expectedTimeEnergy P T v) := by
    calc (2 + (T : ℝ)) * ∫ ω, SX ω ^ 2 ∂P
        ≤ (2 + (T : ℝ)) * (K₀ * (∫ ω, ‖ξ ω‖ ^ 2 ∂P +
            expectedTimeEnergy P T (forwardStateInhomog P c u v) + expectedTimeEnergy P T v)) :=
          mul_le_mul_of_nonneg_left hsSup (by positivity)
      _ ≤ (2 + (T : ℝ)) * (K₀ * (max 1 (8 * L_B ^ 2 + 1) *
            (∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T u + expectedTimeEnergy P T v))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK₀.le) (by positivity)
      _ = K * (∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T u + expectedTimeEnergy P T v) := by
          dsimp only [K]; ring
  change ∫ ω, SX ω ^ 2 ∂P + expectedTimeEnergy P T X + ∫ ω, ‖X T ω‖ ^ 2 ∂P ≤ _
  linarith

private lemma memProgressiveL2_meanFieldSDEDrift' [IsProbabilityMeasure P] {T : ℝ≥0}
    {A AHat : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    {b X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hb : MemProgressiveL2 ℱ P T b)
    (hX : MemProgressiveL2 ℱ P T X) :
    MemProgressiveL2 ℱ P T (meanFieldSDEDrift P A AHat b X) := by
  have h1 := ((hX.matVecMul hA).add (hX.expectedProcess.matVecMul hAHat)).add hb
  have heq : meanFieldSDEDrift P A AHat b X =
      ((fun (t : ℝ≥0) ω ↦ matVecMul (A (t : ℝ)) (X t ω)) +
        fun (t : ℝ≥0) ω ↦ matVecMul (AHat (t : ℝ)) (expectedProcess P X t)) + b := by
    funext t ω; exact meanFieldSDEDrift_apply P A AHat b X t ω
  simpa only [heq] using h1

private lemma memProgressiveL2_meanFieldSDEDiff' [IsProbabilityMeasure P] {T : ℝ≥0}
    {C CHat : ℝ → Matrix (Fin n) (Fin n) ℝ} (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hσ : MemProgressiveL2 ℱ P T σ)
    (hX : MemProgressiveL2 ℱ P T X) :
    MemProgressiveL2 ℱ P T (meanFieldSDEDiff P C CHat σ X) := by
  have h1 := ((hX.matVecMul hC).add (hX.expectedProcess.matVecMul hCHat)).add hσ
  have heq : meanFieldSDEDiff P C CHat σ X =
      ((fun (t : ℝ≥0) ω ↦ matVecMul (C (t : ℝ)) (X t ω)) +
        fun (t : ℝ≥0) ω ↦ matVecMul (CHat (t : ℝ)) (expectedProcess P X t)) + σ := by
    funext t ω; exact meanFieldSDEDiff_apply P C CHat σ X t ω
  simpa only [heq] using h1

namespace IsForwardStateSol

/-- Zero solves the homogeneous controlled mean-field forward SDE. -/
theorem zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) (c : MeanFieldCoeffs n m) :
    IsForwardStateSol hW T c 0 0 0 0 := by
  have h0 : forwardStateInhomog P c (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) 0 = 0 := by
    ext t ω i; simp [forwardStateInhomog_apply, expectedProcess_apply]
  rw [isForwardStateSol_iff, h0]
  exact isMeanFieldLinearSDESol_zero hW hc T c.A c.AHat 0 0

/-- Uniqueness up to indistinguishability on `[0, T]` for `IsForwardStateSol`. -/
theorem ae_eq_on_Icc {hW : IsFilteredPreBrownianReal ℱ W P}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (h₁ : IsForwardStateSol hW T c ξ u v X₁) (h₂ : IsForwardStateSol hW T c ξ u v X₂) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X₁ t ω = X₂ t ω :=
  IsMeanFieldLinearSDESol.ae_eq_on_Icc hcont hc.1 hc.2.1 (memDetLinfty_zero T)
    (memDetLinfty_zero T) h₁ h₂

/-- Addition of solutions to `\eqref{eq. Fstate}`. -/
theorem add {hW : IsFilteredPreBrownianReal ℱ W P}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {v₁ v₂ X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : MemProgressiveL2 ℱ P T u₁) (hv₁ : MemProgressiveL2 ℱ P T v₁)
    (hu₂ : MemProgressiveL2 ℱ P T u₂) (hv₂ : MemProgressiveL2 ℱ P T v₂)
    (h₁ : IsForwardStateSol hW T c ξ₁ u₁ v₁ X₁) (h₂ : IsForwardStateSol hW T c ξ₂ u₂ v₂ X₂) :
    IsForwardStateSol hW T c (ξ₁ + ξ₂) (u₁ + u₂) (v₁ + v₂) (X₁ + X₂) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsum := IsMeanFieldLinearSDESol.add hcont hc.1 hc.2.1 (memDetLinfty_zero T)
    (memDetLinfty_zero T) (memProgressiveL2_forwardStateInhomog hc hu₁ hv₁) hv₁
    (memProgressiveL2_forwardStateInhomog hc hu₂ hv₂) hv₂ h₁ h₂
  have heu := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_add_ae_time hu₁ hu₂)
  have hev := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_add_ae_time hv₁ hv₂)
  have hXsum := hsum.1.memProgressiveL2
  have hdrift := memProgressiveL2_meanFieldSDEDrift' hc.1 hc.2.1
    (memProgressiveL2_forwardStateInhomog hc (hu₁.add hu₂) (hv₁.add hv₂)) hXsum
  have hdiff := memProgressiveL2_meanFieldSDEDiff' (memDetLinfty_zero T) (memDetLinfty_zero T)
    (hv₁.add hv₂) hXsum
  refine ⟨hsum.1, hsum.2.congr hsum.2.memAtTimeL2_init .rfl hdrift ?_ hdiff
    (.of_forall fun p ↦ by simp [Function.uncurry, meanFieldSDEDiff_apply])
    hsum.1.1 hsum.1.2.1 fun _ _ ↦ .rfl⟩
  filter_upwards [heu, hev] with p hpu hpv
  simp only [Function.uncurry, Pi.add_apply, meanFieldSDEDrift_apply,
    forwardStateInhomog_apply, hpu, hpv, matVecMul_add]; abel

/-- Scalar multiplication of solutions to `\eqref{eq. Fstate}`. -/
theorem smul {hW : IsFilteredPreBrownianReal ℱ W P}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) (r : ℝ) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v)
    (h : IsForwardStateSol hW T c ξ u v X) :
    IsForwardStateSol hW T c (fun ω ↦ r • ξ ω) (fun t ω ↦ r • u t ω)
      (fun t ω ↦ r • v t ω) (fun t ω ↦ r • X t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsc := IsMeanFieldLinearSDESol.smul hcont hc.1 hc.2.1 (memDetLinfty_zero T)
    (memDetLinfty_zero T) r (memProgressiveL2_forwardStateInhomog hc hu hv) hv h
  have hXsc := hsc.1.memProgressiveL2
  have hdrift := memProgressiveL2_meanFieldSDEDrift' hc.1 hc.2.1
    (memProgressiveL2_forwardStateInhomog hc (hu.smul r) (hv.smul r)) hXsc
  have hdiff := memProgressiveL2_meanFieldSDEDiff' (memDetLinfty_zero T) (memDetLinfty_zero T)
    (hv.smul r) hXsc
  refine ⟨hsc.1, hsc.2.congr hsc.2.memAtTimeL2_init .rfl hdrift
    (.of_forall fun p ↦ by
      simp [Function.uncurry, meanFieldSDEDrift_apply, forwardStateInhomog_apply,
        expectedProcess_apply, integral_smul, matVecMul_smul, smul_add])
    hdiff (.of_forall fun p ↦ by simp [Function.uncurry, meanFieldSDEDiff_apply])
    hsc.1.1 hsc.1.2.1 fun _ _ ↦ .rfl⟩

/-- Viewing a forward state solution `X` of `\eqref{eq. Fstate}` as a solution `(X, v)` to the
controlled state BSDE `\label{station 1}` with `f = 0` and terminal condition `X(T)`
(`lines 413–420` of `main.tex`). -/
theorem isStateBSDESol {hW : IsFilteredPreBrownianReal ℱ W P} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v)
    (hsol : IsForwardStateSol hW T c ξ u v X) :
    IsStateBSDESol hW T c 0 (X T) u X v := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc0 : IsAssumptionA1 ℱ P T c 0 := ⟨hc, memProgressiveL2_zero ℱ P T⟩
  refine ⟨hsol.1, hv, .rfl, ξ, hsol.2.congr hsol.2.memAtTimeL2_init .rfl
    (memProgressiveL2_meanFieldBSDEDrift hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
      (memProgressiveL2_stateBSDEInhomog hc0 hu) hsol.1.memProgressiveL2 hv)
    (.of_forall fun p ↦ by
      simp only [Function.uncurry, meanFieldSDEDrift_apply, forwardStateInhomog_apply,
        meanFieldBSDEDrift_apply, stateBSDEInhomog_apply, Pi.zero_apply, add_zero]; abel)
    hv (.of_forall fun p ↦ by simp [Function.uncurry, meanFieldSDEDiff_apply])
    hsol.1.1 hsol.1.2.1 fun _ _ ↦ .rfl⟩

end IsForwardStateSol

/-- Affine-shift decomposition `X^ε = X^* + ε δX` on `[0, T]` for `forwardStateX`. -/
theorem forwardStateX_add_smul_ae_eq_on_Icc (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {vStar v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemAtTimeL2 ℱ P 0 ξ)
    (huStar : MemProgressiveL2 ℱ P T uStar) (hvStar : MemProgressiveL2 ℱ P T vStar)
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) (ε : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      forwardStateX hSW T c ξ (uStar + fun s ω' ↦ ε • u s ω')
          (vStar + fun s ω' ↦ ε • v s ω') t ω =
        forwardStateX hSW T c ξ uStar vStar t ω + ε • forwardStateX hSW T c 0 u v t ω := by
  have h1 := isForwardStateSol_forwardStateX hSW hc hξ
    (huStar.add (hu.smul ε)) (hvStar.add (hv.smul ε))
  have h2 := isForwardStateSol_forwardStateX hSW hc hξ huStar hvStar
  have h3 := (isForwardStateSol_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu hv).smul
    hSW.ae_continuous hc ε hu hv
  have hadd := h2.add hSW.ae_continuous hc huStar hvStar (hu.smul ε) (hv.smul ε) h3
  rw [show (ξ + fun ω ↦ ε • (0 : Ω → EuclideanSpace ℝ (Fin n)) ω) = ξ by funext ω; simp] at hadd
  exact h1.ae_eq_on_Icc hSW.ae_continuous hc hadd

/-! ### 2. Forward Quadratic Cost Functional `\eqref{eq. Fcost}` and Problem `(FLQ_\lambda)` -/

/-- Symmetric bilinear form associated with `2 * forwardCostOfTriple`. -/
def forwardCostBilinOfQuad (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m) (lam : ℝ)
    (X₁ v₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X₂ v₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  lam * ∫ ω, ⟪X₁ T ω, X₂ T ω⟫_ℝ ∂P +
    quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } X₁ v₁ u₁ X₂ v₂ u₂

/-- Definitional expansion of `forwardCostBilinOfQuad`. -/
theorem forwardCostBilinOfQuad_def (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m) (lam : ℝ)
    (X₁ v₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X₂ v₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    forwardCostBilinOfQuad P T w lam X₁ v₁ u₁ X₂ v₂ u₂ =
      lam * ∫ ω, ⟪X₁ T ω, X₂ T ω⟫_ℝ ∂P +
        quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } X₁ v₁ u₁ X₂ v₂ u₂ := by rfl

/-- Quadratic cost functional `\eqref{eq. Fcost}` (`lines 385–397` of `main.tex`) evaluated on an
arbitrary triple `(X, v, u)`. -/
def forwardCostOfTriple (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m) (lam : ℝ)
    (X v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * (lam * ∫ ω, ⟪X T ω, X T ω⟫_ℝ ∂P +
    ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
      (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (X p.1 p.2) (v p.1 p.2) (u p.1 p.2)
      ∂((timeMeasure T).prod P) +
    ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
      (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P X t)
      (expectedProcess P v t) (expectedProcess P u t) ∂(timeMeasure T))

/-- Definitional expansion of `forwardCostOfTriple`. -/
theorem forwardCostOfTriple_def (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m) (lam : ℝ)
    (X v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    forwardCostOfTriple P T w lam X v u =
      (1 / 2 : ℝ) * (lam * ∫ ω, ⟪X T ω, X T ω⟫_ℝ ∂P +
        ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
          (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (X p.1 p.2) (v p.1 p.2) (u p.1 p.2)
          ∂((timeMeasure T).prod P) +
        ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
          (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P X t)
          (expectedProcess P v t) (expectedProcess P u t) ∂(timeMeasure T)) := by rfl

/-- Decomposition of `forwardCostOfTriple` via `quadraticCostOfTriple` with `G = GHat = 0`. -/
theorem forwardCostOfTriple_eq_terminal_add_quadraticCost (P : Measure Ω) (T : ℝ≥0)
    (w : MeanFieldWeights n m) (lam : ℝ)
    (X v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    forwardCostOfTriple P T w lam X v u =
      (1 / 2 : ℝ) * lam * ∫ ω, ⟪X T ω, X T ω⟫_ℝ ∂P +
        quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 X v u := by
  simp only [forwardCostOfTriple_def, quadraticCostOfTriple_def, zero_matVecMul, inner_zero_left,
    integral_zero, NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
    NonhomogTerms.zero_rho2, Pi.zero_apply, add_zero, mul_zero, zero_add]
  ring

/-- Zeroing `(G, GHat)` preserves `IsBoundedSymmWeights`. -/
theorem isBoundedSymmWeights_zeroG {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) :
    IsBoundedSymmWeights T { w with G := 0, GHat := 0 } :=
  ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, hw.2.2⟩

/-- Congruence of `forwardCostOfTriple` under pathwise indistinguishability of `X` on `[0, T]` and
product-measure a.e. equality of `(v, u)`. -/
theorem forwardCostOfTriple_congr_on_Icc [SFinite P] {T : ℝ≥0} {w : MeanFieldWeights n m}
    {lam : ℝ} {X₁ v₁ X₂ v₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X₁ t ω = X₂ t ω)
    (hv : Function.uncurry v₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry v₂)
    (hu : Function.uncurry u₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry u₂) :
    forwardCostOfTriple P T w lam X₁ v₁ u₁ = forwardCostOfTriple P T w lam X₂ v₂ u₂ := by
  have hT : ∫ ω, ⟪X₁ T ω, X₁ T ω⟫_ℝ ∂P = ∫ ω, ⟪X₂ T ω, X₂ T ω⟫_ℝ ∂P :=
    integral_congr_ae (hX.mono fun ω hω ↦ by dsimp only; rw [hω T ⟨zero_le, le_rfl⟩])
  rw [forwardCostOfTriple_eq_terminal_add_quadraticCost,
    forwardCostOfTriple_eq_terminal_add_quadraticCost, hT,
    quadraticCostOfTriple_congr_on_Icc hX hv hu]

/-- Exact quadratic expansion of `forwardCostOfTriple` along
`(X₁, v₁, u₁) + ε • (X₂, v₂, u₂)`. -/
theorem forwardCostOfTriple_add_smul [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w) (lam : ℝ)
    {X₁ v₁ X₂ v₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX₁0 : MemAtTimeL2 ℱ P 0 (X₁ 0)) (hX₂0 : MemAtTimeL2 ℱ P 0 (X₂ 0))
    (hX₁T : MemAtTimeL2 ℱ P T (X₁ T)) (hX₂T : MemAtTimeL2 ℱ P T (X₂ T))
    (hX₁ : MemProgressiveL2 ℱ P T X₁) (hv₁ : MemProgressiveL2 ℱ P T v₁)
    (hu₁ : MemProgressiveL2 ℱ P T u₁) (hX₂ : MemProgressiveL2 ℱ P T X₂)
    (hv₂ : MemProgressiveL2 ℱ P T v₂) (hu₂ : MemProgressiveL2 ℱ P T u₂) (ε : ℝ) :
    forwardCostOfTriple P T w lam (X₁ + fun t ω ↦ ε • X₂ t ω) (v₁ + fun t ω ↦ ε • v₂ t ω)
        (u₁ + fun t ω ↦ ε • u₂ t ω) - forwardCostOfTriple P T w lam X₁ v₁ u₁ =
      ε * forwardCostBilinOfQuad P T w lam X₂ v₂ u₂ X₁ v₁ u₁ +
        ε ^ 2 * forwardCostOfTriple P T w lam X₂ v₂ u₂ := by
  have hq := quadraticCostOfTriple_add_smul ((isBoundedSymmWeights_zeroG hw).isAssumptionA2_zero_nh
    ℱ P (Ω := Ω)) hX₁0 hX₂0 hX₁ hv₁ hu₁ hX₂ hv₂ hu₂ ε
  have h1 := hX₁T.2.integrable_inner (𝕜 := ℝ) hX₁T.2
  have h2 := (hX₂T.2.integrable_inner (𝕜 := ℝ) hX₁T.2).const_mul (2 * ε)
  have h3 := (hX₂T.2.integrable_inner (𝕜 := ℝ) hX₂T.2).const_mul (ε ^ 2)
  have heq : (fun ω ↦ ⟪(X₁ + fun t ω ↦ ε • X₂ t ω) T ω,
        (X₁ + fun t ω ↦ ε • X₂ t ω) T ω⟫_ℝ) =
      fun ω ↦ (⟪X₁ T ω, X₁ T ω⟫_ℝ + 2 * ε * ⟪X₂ T ω, X₁ T ω⟫_ℝ) +
        ε ^ 2 * ⟪X₂ T ω, X₂ T ω⟫_ℝ := by
    funext ω; simp only [Pi.add_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (X₁ T ω) (X₂ T ω)]; ring
  have hT : ∫ ω, ⟪(X₁ + fun t ω ↦ ε • X₂ t ω) T ω,
        (X₁ + fun t ω ↦ ε • X₂ t ω) T ω⟫_ℝ ∂P =
      ∫ ω, ⟪X₁ T ω, X₁ T ω⟫_ℝ ∂P + 2 * ε * ∫ ω, ⟪X₂ T ω, X₁ T ω⟫_ℝ ∂P +
        ε ^ 2 * ∫ ω, ⟪X₂ T ω, X₂ T ω⟫_ℝ ∂P := by
    refine (congrArg (fun f ↦ ∫ ω, f ω ∂P) heq).trans ((integral_add (h1.add h2) h3).trans ?_)
    dsimp only [Pi.add_apply]; rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  rw [forwardCostOfTriple_eq_terminal_add_quadraticCost,
    forwardCostOfTriple_eq_terminal_add_quadraticCost,
    forwardCostOfTriple_eq_terminal_add_quadraticCost, hT]
  rw [costFirstVariation_def, costLinearOfTriple_zero, add_zero] at hq
  rw [show quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 (X₁ + fun t ω ↦ ε • X₂ t ω)
      (v₁ + fun t ω ↦ ε • v₂ t ω) (u₁ + fun t ω ↦ ε • u₂ t ω) =
    quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 X₁ v₁ u₁ +
      (ε * quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } X₂ v₂ u₂ X₁ v₁ u₁ +
        ε ^ 2 * quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 X₂ v₂ u₂) by linarith]
  dsimp only [forwardCostBilinOfQuad]; ring

/-- Forward quadratic cost functional $\mathcal{J}_\lambda(\xi; u, v)$ of Problem
`(FLQ_\lambda)` (`\eqref{eq. Fcost}`, `lines 385–397` of `main.tex`). -/
def forwardCostFunctional (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (lam : ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  forwardCostOfTriple P T w lam (forwardStateX hSW T c ξ u v) v u

/-- Definitional expansion of `forwardCostFunctional`. -/
theorem forwardCostFunctional_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (lam : ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    forwardCostFunctional hSW T c w lam ξ u v =
      forwardCostOfTriple P T w lam (forwardStateX hSW T c ξ u v) v u := by rfl

/-- Exact variational expansion of `forwardCostFunctional` along `(u*, v*) + ε • (u, v)`. -/
theorem forwardCostFunctional_add_smul (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) (lam : ℝ) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {vStar v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemAtTimeL2 ℱ P 0 ξ)
    (huStar : MemProgressiveL2 ℱ P T uStar) (hvStar : MemProgressiveL2 ℱ P T vStar)
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) (ε : ℝ) :
    forwardCostFunctional hSW T c w lam ξ (uStar + fun t ω ↦ ε • u t ω)
        (vStar + fun t ω ↦ ε • v t ω) - forwardCostFunctional hSW T c w lam ξ uStar vStar =
      ε * forwardCostBilinOfQuad P T w lam (forwardStateX hSW T c 0 u v) v u
          (forwardStateX hSW T c ξ uStar vStar) vStar uStar +
        ε ^ 2 * forwardCostFunctional hSW T c w lam 0 u v := by
  have := hSW.isProbabilityMeasure
  have hξ0 := memAtTimeL2_zero ℱ P 0 (E := EuclideanSpace ℝ (Fin n))
  simp only [forwardCostFunctional_def]
  rw [forwardCostOfTriple_congr_on_Icc (lam := lam) (w := w)
    (forwardStateX_add_smul_ae_eq_on_Icc hSW hc hξ huStar hvStar hu hv ε) .rfl .rfl]
  have hX1 := memContinuousL2_forwardStateX hSW hc hξ huStar hvStar
  have hX2 := memContinuousL2_forwardStateX hSW hc hξ0 hu hv
  exact forwardCostOfTriple_add_smul hw lam (hX1.memAtTimeL2 zero_le) (hX2.memAtTimeL2 zero_le)
    (hX1.memAtTimeL2 le_rfl) (hX2.memAtTimeL2 le_rfl) hX1.memProgressiveL2 hvStar huStar
    hX2.memProgressiveL2 hv hu ε

/-- Parallelogram identity for `forwardCostFunctional` with respect to `(u, v)`. -/
theorem forwardCostFunctional_parallelogram (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) (lam : ℝ) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {v₁ v₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemAtTimeL2 ℱ P 0 ξ)
    (hu₁ : MemProgressiveL2 ℱ P T u₁) (hv₁ : MemProgressiveL2 ℱ P T v₁)
    (hu₂ : MemProgressiveL2 ℱ P T u₂) (hv₂ : MemProgressiveL2 ℱ P T v₂) :
    forwardCostFunctional hSW T c w lam ξ u₁ v₁ + forwardCostFunctional hSW T c w lam ξ u₂ v₂ =
      2 * forwardCostFunctional hSW T c w lam ξ
          (fun t ω ↦ (1 / 2 : ℝ) • (u₁ t ω + u₂ t ω))
          (fun t ω ↦ (1 / 2 : ℝ) • (v₁ t ω + v₂ t ω)) +
        2 * forwardCostFunctional hSW T c w lam 0
          (fun t ω ↦ (1 / 2 : ℝ) • (u₁ t ω - u₂ t ω))
          (fun t ω ↦ (1 / 2 : ℝ) • (v₁ t ω - v₂ t ω)) := by
  let uBar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun t ω ↦ (1 / 2 : ℝ) • (u₁ t ω + u₂ t ω)
  let vBar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ (1 / 2 : ℝ) • (v₁ t ω + v₂ t ω)
  let du : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun t ω ↦ (1 / 2 : ℝ) • (u₁ t ω - u₂ t ω)
  let dv : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ (1 / 2 : ℝ) • (v₁ t ω - v₂ t ω)
  have huBar : MemProgressiveL2 ℱ P T uBar := (hu₁.add hu₂).smul (1 / 2 : ℝ)
  have hvBar : MemProgressiveL2 ℱ P T vBar := (hv₁.add hv₂).smul (1 / 2 : ℝ)
  have hdu : MemProgressiveL2 ℱ P T du := (hu₁.sub hu₂).smul (1 / 2 : ℝ)
  have hdv : MemProgressiveL2 ℱ P T dv := (hv₁.sub hv₂).smul (1 / 2 : ℝ)
  have hu_p : uBar + (fun t ω ↦ (1 : ℝ) • du t ω) = u₁ := by
    funext t ω; simp only [Pi.add_apply, uBar, du, one_smul]; module
  have hv_p : vBar + (fun t ω ↦ (1 : ℝ) • dv t ω) = v₁ := by
    funext t ω; simp only [Pi.add_apply, vBar, dv, one_smul]; module
  have hu_m : uBar + (fun t ω ↦ (-1 : ℝ) • du t ω) = u₂ := by
    funext t ω; simp only [Pi.add_apply, uBar, du, neg_smul, one_smul]; module
  have hv_m : vBar + (fun t ω ↦ (-1 : ℝ) • dv t ω) = v₂ := by
    funext t ω; simp only [Pi.add_apply, vBar, dv, neg_smul, one_smul]; module
  have hp := forwardCostFunctional_add_smul hSW hc hw lam hξ huBar hvBar hdu hdv 1
  have hm := forwardCostFunctional_add_smul hSW hc hw lam hξ huBar hvBar hdu hdv (-1)
  rw [hu_p, hv_p] at hp; rw [hu_m, hv_m] at hm; linarith

/-- Optimality predicate for Problem `(FLQ_\lambda)` (`lines 398–402` of `main.tex`). -/
@[expose] def IsForwardOptimalControl (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (lam : ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin n)) (uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (vStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemProgressiveL2 ℱ P T uStar ∧ MemProgressiveL2 ℱ P T vStar ∧
    ∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
      forwardCostFunctional hSW T c w lam ξ uStar vStar ≤
        forwardCostFunctional hSW T c w lam ξ u v

/-- Definitional expansion of `IsForwardOptimalControl`. -/
theorem isForwardOptimalControl_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (lam : ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin n)) (uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (vStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsForwardOptimalControl hSW T c w lam ξ uStar vStar =
      (MemProgressiveL2 ℱ P T uStar ∧ MemProgressiveL2 ℱ P T vStar ∧
        ∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
          forwardCostFunctional hSW T c w lam ξ uStar vStar ≤
            forwardCostFunctional hSW T c w lam ξ u v) := by rfl

/-- Characterization of `IsForwardOptimalControl`. -/
@[simp, grind =] theorem isForwardOptimalControl_iff (hSW : IsStandardWienerFiltration ℱ W P)
    (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (lam : ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin n)) (uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (vStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsForwardOptimalControl hSW T c w lam ξ uStar vStar ↔
      MemProgressiveL2 ℱ P T uStar ∧ MemProgressiveL2 ℱ P T vStar ∧
        ∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
          forwardCostFunctional hSW T c w lam ξ uStar vStar ≤
            forwardCostFunctional hSW T c w lam ξ u v := by rfl

/-- Value function $\mathcal{V}_\lambda(\xi) = \inf_{(u, v)} \mathcal{J}_\lambda(\xi; u, v)$
of Problem `(FLQ_\lambda)` (`lines 400–402` of `main.tex`). -/
def forwardValueFunction (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (lam : ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ u v, MemProgressiveL2 ℱ P T u ∧ MemProgressiveL2 ℱ P T v ∧
    r = forwardCostFunctional hSW T c w lam ξ u v}

/-- Definitional expansion of `forwardValueFunction`. -/
theorem forwardValueFunction_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (lam : ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin n)) :
    forwardValueFunction hSW T c w lam ξ =
      sInf {r : ℝ | ∃ u v, MemProgressiveL2 ℱ P T u ∧ MemProgressiveL2 ℱ P T v ∧
        r = forwardCostFunctional hSW T c w lam ξ u v} := by rfl

/-- When `(uStar, vStar)` is optimal for Problem `(FLQ_\lambda)`, `forwardValueFunction` equals
`forwardCostFunctional ... uStar vStar`. -/
theorem forwardValueFunction_eq_of_isForwardOptimalControl
    {hSW : IsStandardWienerFiltration ℱ W P} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam : ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {vStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hopt : IsForwardOptimalControl hSW T c w lam ξ uStar vStar) :
    forwardValueFunction hSW T c w lam ξ =
      forwardCostFunctional hSW T c w lam ξ uStar vStar := by
  refine IsLeast.csInf_eq ⟨⟨uStar, vStar, hopt.1, hopt.2.1, rfl⟩, ?_⟩
  rintro _ ⟨u, v, hu, hv, rfl⟩; exact hopt.2.2 u v hu hv

/-! ### 3. Boundedness & Coercivity Helpers -/

private lemma runningBilinForm_abs_le {Q S1 : Matrix (Fin n) (Fin n) ℝ}
    {S2 : Matrix (Fin n) (Fin m) ℝ} {R11 : Matrix (Fin n) (Fin n) ℝ}
    {R12 : Matrix (Fin n) (Fin m) ℝ} {R22 : Matrix (Fin m) (Fin m) ℝ} {M : ℝ}
    (hQ : ‖Q‖ ≤ M) (hS1 : ‖S1‖ ≤ M) (hS2 : ‖S2‖ ≤ M) (hR11 : ‖R11‖ ≤ M)
    (hR12 : ‖R12‖ ≤ M) (hR22 : ‖R22‖ ≤ M)
    (y₁ z₁ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m))
    (y₂ z₂ : EuclideanSpace ℝ (Fin n)) (u₂ : EuclideanSpace ℝ (Fin m)) :
    |runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ y₂ z₂ u₂| ≤
      M * (‖y₁‖ + ‖z₁‖ + ‖u₁‖) * (‖y₂‖ + ‖z₂‖ + ‖u₂‖) := by
  have hb {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (hA : ‖A‖ ≤ M)
      (a : EuclideanSpace ℝ (Fin q)) (b : EuclideanSpace ℝ (Fin p)) :
      |⟪matVecMul A a, b⟫_ℝ| ≤ M * ‖a‖ * ‖b‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_matVecMul_le A a).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg a)))
      (norm_nonneg b))
  have hb' {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (hA : ‖A‖ ≤ M)
      (a : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin q)) :
      |⟪a, matVecMul A b⟫_ℝ| ≤ M * ‖a‖ * ‖b‖ := by
    rw [real_inner_comm]; exact (hb A hA b a).trans_eq (by ring)
  rw [runningBilinForm_def]
  have t1 := hb Q hQ y₁ y₂; have t2 := hb S1 hS1 z₁ y₂; have t3 := hb S2 hS2 u₁ y₂
  have t4 := hb' S1 hS1 y₁ z₂; have t5 := hb R11 hR11 z₁ z₂; have t6 := hb R12 hR12 u₁ z₂
  have t7 := hb' S2 hS2 y₁ u₂; have t8 := hb' R12 hR12 z₁ u₂; have t9 := hb R22 hR22 u₁ u₂
  have htri : |⟪matVecMul Q y₁, y₂⟫_ℝ + ⟪matVecMul S1 z₁, y₂⟫_ℝ + ⟪matVecMul S2 u₁, y₂⟫_ℝ +
      ⟪y₁, matVecMul S1 z₂⟫_ℝ + ⟪matVecMul R11 z₁, z₂⟫_ℝ + ⟪matVecMul R12 u₁, z₂⟫_ℝ +
      ⟪y₁, matVecMul S2 u₂⟫_ℝ + ⟪z₁, matVecMul R12 u₂⟫_ℝ + ⟪matVecMul R22 u₁, u₂⟫_ℝ| ≤
      |⟪matVecMul Q y₁, y₂⟫_ℝ| + |⟪matVecMul S1 z₁, y₂⟫_ℝ| + |⟪matVecMul S2 u₁, y₂⟫_ℝ| +
      |⟪y₁, matVecMul S1 z₂⟫_ℝ| + |⟪matVecMul R11 z₁, z₂⟫_ℝ| + |⟪matVecMul R12 u₁, z₂⟫_ℝ| +
      |⟪y₁, matVecMul S2 u₂⟫_ℝ| + |⟪z₁, matVecMul R12 u₂⟫_ℝ| + |⟪matVecMul R22 u₁, u₂⟫_ℝ| := by
    linarith [abs_add_le (⟪matVecMul Q y₁, y₂⟫_ℝ + ⟪matVecMul S1 z₁, y₂⟫_ℝ +
        ⟪matVecMul S2 u₁, y₂⟫_ℝ + ⟪y₁, matVecMul S1 z₂⟫_ℝ + ⟪matVecMul R11 z₁, z₂⟫_ℝ +
        ⟪matVecMul R12 u₁, z₂⟫_ℝ + ⟪y₁, matVecMul S2 u₂⟫_ℝ + ⟪z₁, matVecMul R12 u₂⟫_ℝ)
      ⟪matVecMul R22 u₁, u₂⟫_ℝ,
      abs_add_le (⟪matVecMul Q y₁, y₂⟫_ℝ + ⟪matVecMul S1 z₁, y₂⟫_ℝ +
        ⟪matVecMul S2 u₁, y₂⟫_ℝ + ⟪y₁, matVecMul S1 z₂⟫_ℝ + ⟪matVecMul R11 z₁, z₂⟫_ℝ +
        ⟪matVecMul R12 u₁, z₂⟫_ℝ + ⟪y₁, matVecMul S2 u₂⟫_ℝ) ⟪z₁, matVecMul R12 u₂⟫_ℝ,
      abs_add_le (⟪matVecMul Q y₁, y₂⟫_ℝ + ⟪matVecMul S1 z₁, y₂⟫_ℝ +
        ⟪matVecMul S2 u₁, y₂⟫_ℝ + ⟪y₁, matVecMul S1 z₂⟫_ℝ + ⟪matVecMul R11 z₁, z₂⟫_ℝ +
        ⟪matVecMul R12 u₁, z₂⟫_ℝ) ⟪y₁, matVecMul S2 u₂⟫_ℝ,
      abs_add_le (⟪matVecMul Q y₁, y₂⟫_ℝ + ⟪matVecMul S1 z₁, y₂⟫_ℝ +
        ⟪matVecMul S2 u₁, y₂⟫_ℝ + ⟪y₁, matVecMul S1 z₂⟫_ℝ + ⟪matVecMul R11 z₁, z₂⟫_ℝ)
        ⟪matVecMul R12 u₁, z₂⟫_ℝ,
      abs_add_le (⟪matVecMul Q y₁, y₂⟫_ℝ + ⟪matVecMul S1 z₁, y₂⟫_ℝ +
        ⟪matVecMul S2 u₁, y₂⟫_ℝ + ⟪y₁, matVecMul S1 z₂⟫_ℝ) ⟪matVecMul R11 z₁, z₂⟫_ℝ,
      abs_add_le (⟪matVecMul Q y₁, y₂⟫_ℝ + ⟪matVecMul S1 z₁, y₂⟫_ℝ +
        ⟪matVecMul S2 u₁, y₂⟫_ℝ) ⟪y₁, matVecMul S1 z₂⟫_ℝ,
      abs_add_le (⟪matVecMul Q y₁, y₂⟫_ℝ + ⟪matVecMul S1 z₁, y₂⟫_ℝ) ⟪matVecMul S2 u₁, y₂⟫_ℝ,
      abs_add_le ⟪matVecMul Q y₁, y₂⟫_ℝ ⟪matVecMul S1 z₁, y₂⟫_ℝ]
  linarith [show M * (‖y₁‖ + ‖z₁‖ + ‖u₁‖) * (‖y₂‖ + ‖z₂‖ + ‖u₂‖) =
    M * ‖y₁‖ * ‖y₂‖ + M * ‖z₁‖ * ‖y₂‖ + M * ‖u₁‖ * ‖y₂‖ + M * ‖y₁‖ * ‖z₂‖ +
    M * ‖z₁‖ * ‖z₂‖ + M * ‖u₁‖ * ‖z₂‖ + M * ‖y₁‖ * ‖u₂‖ + M * ‖z₁‖ * ‖u₂‖ +
    M * ‖u₁‖ * ‖u₂‖ by ring]

/-- Young-inequality pointwise bound for `runningBilinForm`. -/
theorem runningBilinForm_young_bound {Q S1 : Matrix (Fin n) (Fin n) ℝ}
    {S2 : Matrix (Fin n) (Fin m) ℝ} {R11 : Matrix (Fin n) (Fin n) ℝ}
    {R12 : Matrix (Fin n) (Fin m) ℝ} {R22 : Matrix (Fin m) (Fin m) ℝ} {M r : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hQ : ‖Q‖ ≤ M) (hS1 : ‖S1‖ ≤ M) (hS2 : ‖S2‖ ≤ M)
    (hR11 : ‖R11‖ ≤ M) (hR12 : ‖R12‖ ≤ M) (hR22 : ‖R22‖ ≤ M)
    (y₁ z₁ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m))
    (y₂ z₂ : EuclideanSpace ℝ (Fin n)) (u₂ : EuclideanSpace ℝ (Fin m)) :
    |runningBilinForm Q S1 S2 R11 R12 R22 y₁ z₁ u₁ y₂ z₂ u₂| ≤
      3 * M * ((r / 2) * (‖y₁‖ ^ 2 + ‖z₁‖ ^ 2 + ‖u₁‖ ^ 2) +
        (1 / (2 * r)) * (‖y₂‖ ^ 2 + ‖z₂‖ ^ 2 + ‖u₂‖ ^ 2)) := by
  have h1 := runningBilinForm_abs_le hQ hS1 hS2 hR11 hR12 hR22 y₁ z₁ u₁ y₂ z₂ u₂
  set a := ‖y₁‖ + ‖z₁‖ + ‖u₁‖
  set b := ‖y₂‖ + ‖z₂‖ + ‖u₂‖
  have hy₁ : a * b ≤ (r / 2) * a ^ 2 + (1 / (2 * r)) * b ^ 2 := by
    have hsq : 0 ≤ (r * a - b) ^ 2 := sq_nonneg _
    have hdiv := div_le_div_of_nonneg_right (show 2 * r * (a * b) ≤ r ^ 2 * a ^ 2 + b ^ 2 by
      nlinarith) (show 0 ≤ 2 * r by positivity)
    have hL : 2 * r * (a * b) / (2 * r) = a * b := by field_simp [hr.ne']
    have hR : (r ^ 2 * a ^ 2 + b ^ 2) / (2 * r) = (r / 2) * a ^ 2 + (1 / (2 * r)) * b ^ 2 := by
      field_simp [hr.ne']
    linarith
  have ha2 : a ^ 2 ≤ 3 * (‖y₁‖ ^ 2 + ‖z₁‖ ^ 2 + ‖u₁‖ ^ 2) := by
    dsimp only [a]; nlinarith [sq_nonneg (‖y₁‖ - ‖z₁‖), sq_nonneg (‖y₁‖ - ‖u₁‖),
      sq_nonneg (‖z₁‖ - ‖u₁‖)]
  have hb2 : b ^ 2 ≤ 3 * (‖y₂‖ ^ 2 + ‖z₂‖ ^ 2 + ‖u₂‖ ^ 2) := by
    dsimp only [b]; nlinarith [sq_nonneg (‖y₂‖ - ‖z₂‖), sq_nonneg (‖y₂‖ - ‖u₂‖),
      sq_nonneg (‖z₂‖ - ‖u₂‖)]
  have hm := mul_le_mul_of_nonneg_left (hy₁.trans (add_le_add
    (mul_le_mul_of_nonneg_left ha2 (by positivity))
    (mul_le_mul_of_nonneg_left hb2 (by positivity)))) hM
  linarith

/-- Existence of a common essential bound `M ≥ 1` on all weight matrices over `[0, T]`. -/
theorem exists_common_weights_bound {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) :
    ∃ M ≥ (1 : ℝ),
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        ‖w.Q t‖ ≤ M ∧ ‖w.S1 t‖ ≤ M ∧ ‖w.S2 t‖ ≤ M ∧
          ‖w.R11 t‖ ≤ M ∧ ‖w.R12 t‖ ≤ M ∧ ‖w.R22 t‖ ≤ M) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        ‖w.QHat t‖ ≤ M ∧ ‖w.S1Hat t‖ ≤ M ∧ ‖w.S2Hat t‖ ≤ M ∧
          ‖w.R11Hat t‖ ≤ M ∧ ‖w.R12Hat t‖ ≤ M ∧ ‖w.R22Hat t‖ ≤ M) := by
  obtain ⟨c1, _, hc1⟩ := hw.memDetLinfty_Q.exists_ae_norm_le
  obtain ⟨c2, _, hc2⟩ := hw.memDetLinfty_S1.exists_ae_norm_le
  obtain ⟨c3, _, hc3⟩ := hw.memDetLinfty_S2.exists_ae_norm_le
  obtain ⟨c4, _, hc4⟩ := hw.memDetLinfty_R11.exists_ae_norm_le
  obtain ⟨c5, _, hc5⟩ := hw.memDetLinfty_R12.exists_ae_norm_le
  obtain ⟨c6, _, hc6⟩ := hw.memDetLinfty_R22.exists_ae_norm_le
  obtain ⟨d1, _, hd1⟩ := hw.memDetLinfty_QHat.exists_ae_norm_le
  obtain ⟨d2, _, hd2⟩ := hw.memDetLinfty_S1Hat.exists_ae_norm_le
  obtain ⟨d3, _, hd3⟩ := hw.memDetLinfty_S2Hat.exists_ae_norm_le
  obtain ⟨d4, _, hd4⟩ := hw.memDetLinfty_R11Hat.exists_ae_norm_le
  obtain ⟨d5, _, hd5⟩ := hw.memDetLinfty_R12Hat.exists_ae_norm_le
  obtain ⟨d6, _, hd6⟩ := hw.memDetLinfty_R22Hat.exists_ae_norm_le
  let M₁ : ℝ := max (max c1 c2) (max c3 c4)
  let M₂ : ℝ := max c5 c6
  let M₃ : ℝ := max (max d1 d2) (max d3 d4)
  let M₄ : ℝ := max d5 d6
  let M₀ : ℝ := max (max M₁ M₂) (max M₃ M₄)
  let M : ℝ := max 1 M₀
  have hM0 : M₀ ≤ M := le_max_right _ _
  have hL : max M₁ M₂ ≤ M := (le_max_left _ _).trans hM0
  have hR : max M₃ M₄ ≤ M := (le_max_right _ _).trans hM0
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hL
  have hM2 : M₂ ≤ M := (le_max_right _ _).trans hL
  have hM3 : M₃ ≤ M := (le_max_left _ _).trans hR
  have hM4 : M₄ ≤ M := (le_max_right _ _).trans hR
  refine ⟨M, le_max_left _ _, ?_, ?_⟩
  · filter_upwards [hc1, hc2, hc3, hc4, hc5, hc6] with t h1 h2 h3 h4 h5 h6
    exact ⟨h1.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hM1),
      h2.trans (((le_max_right _ _).trans (le_max_left _ _)).trans hM1),
      h3.trans (((le_max_left _ _).trans (le_max_right _ _)).trans hM1),
      h4.trans (((le_max_right _ _).trans (le_max_right _ _)).trans hM1),
      h5.trans ((le_max_left _ _).trans hM2),
      h6.trans ((le_max_right _ _).trans hM2)⟩
  · filter_upwards [hd1, hd2, hd3, hd4, hd5, hd6] with t h1 h2 h3 h4 h5 h6
    exact ⟨h1.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hM3),
      h2.trans (((le_max_right _ _).trans (le_max_left _ _)).trans hM3),
      h3.trans (((le_max_left _ _).trans (le_max_right _ _)).trans hM3),
      h4.trans (((le_max_right _ _).trans (le_max_right _ _)).trans hM3),
      h5.trans ((le_max_left _ _).trans hM4),
      h6.trans ((le_max_right _ _).trans hM4)⟩

/-- Jensen's inequality on space-time energy: `‖E[v]‖²` integrates below
`expectedTimeEnergy P T v`. -/
theorem expectedTimeEnergy_expectedProcess_le [IsProbabilityMeasure P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ≥0} {v : ℝ≥0 → Ω → E}
    (hv : MemProgressiveL2 ℱ P T v) :
    ∫ t, ‖expectedProcess P v t‖ ^ 2 ∂(timeMeasure T) ≤ expectedTimeEnergy P T v := by
  have hv_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖v p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
    simpa [Function.uncurry] using
      memLp_one_iff_integrable.mp (hv.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  have he_int : Integrable (fun t : ℝ≥0 ↦ ‖expectedProcess P v t‖ ^ 2) (timeMeasure T) := by
    have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ ‖expectedProcess P v p.1‖ ^ 2)
        ((timeMeasure T).prod P) := by
      simpa [Function.uncurry] using memLp_one_iff_integrable.mp
        (hv.expectedProcess.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h1.integral_prod_left
  rw [expectedTimeEnergy_def, integral_prod _ hv_int]
  refine integral_mono_ae he_int hv_int.integral_prod_left ?_
  filter_upwards [(memLp_one_iff_integrable.mp (hv.2.mono_exponent one_le_two)).prod_right_ae,
    hv_int.prod_right_ae] with t ht1 ht2
  rw [expectedProcess_apply]
  have hsq : (fun ω ↦ ‖v t ω‖ ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (fun ω ↦ ‖v t ω‖) := rfl
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
    ((convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (.of_forall fun ω ↦ norm_nonneg (v t ω)) ht1.norm (hsq ▸ ht2))

/-- Space-time integrability of `‖v‖²` for `v ∈ MemProgressiveL2 ℱ P T`. -/
theorem integrable_norm_sq_prod {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    {v : ℝ≥0 → Ω → E} (hv : MemProgressiveL2 ℱ P T v) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ‖v p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
  simpa [Function.uncurry] using
    memLp_one_iff_integrable.mp (hv.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)

/-- Product-space integrability of `runningBilinForm` on admissible triples. -/
theorem integrable_runningBilinForm_prod {T : ℝ≥0}
    {Q S1 : ℝ → Matrix (Fin n) (Fin n) ℝ} {S2 : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {R11 : ℝ → Matrix (Fin n) (Fin n) ℝ} {R12 : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {R22 : ℝ → Matrix (Fin m) (Fin m) ℝ} (hQ : MemDetLinfty T Q) (hS1 : MemDetLinfty T S1)
    (hS2 : MemDetLinfty T S2) (hR11 : MemDetLinfty T R11) (hR12 : MemDetLinfty T R12)
    (hR22 : MemDetLinfty T R22) {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hY₁ : MemProgressiveL2 ℱ P T Y₁)
    (hZ₁ : MemProgressiveL2 ℱ P T Z₁) (hu₁ : MemProgressiveL2 ℱ P T u₁)
    (hY₂ : MemProgressiveL2 ℱ P T Y₂) (hZ₂ : MemProgressiveL2 ℱ P T Z₂)
    (hu₂ : MemProgressiveL2 ℱ P T u₂) :
    Integrable (fun p : ℝ≥0 × Ω ↦ runningBilinForm (Q (p.1 : ℝ)) (S1 (p.1 : ℝ)) (S2 (p.1 : ℝ))
      (R11 (p.1 : ℝ)) (R12 (p.1 : ℝ)) (R22 (p.1 : ℝ)) (Y₁ p.1 p.2) (Z₁ p.1 p.2) (u₁ p.1 p.2)
      (Y₂ p.1 p.2) (Z₂ p.1 p.2) (u₂ p.1 p.2)) ((timeMeasure T).prod P) :=
  (((((((((((hY₁.matVecMul hQ).2.integrable_inner hY₂.2).add
    ((hZ₁.matVecMul hS1).2.integrable_inner hY₂.2)).add
    ((hu₁.matVecMul hS2).2.integrable_inner hY₂.2)).add
    (hY₁.2.integrable_inner (hZ₂.matVecMul hS1).2)).add
    ((hZ₁.matVecMul hR11).2.integrable_inner hZ₂.2)).add
    ((hu₁.matVecMul hR12).2.integrable_inner hZ₂.2)).add
    (hY₁.2.integrable_inner (hu₂.matVecMul hS2).2)).add
    (hZ₁.2.integrable_inner (hu₂.matVecMul hR12).2)).add
    ((hu₁.matVecMul hR22).2.integrable_inner hu₂.2))).congr
    (.of_forall fun _ ↦ (runningBilinForm_def _ _ _ _ _ _ _ _ _ _ _ _).symm)

/-- Time-measure integrability of `runningBilinForm` evaluated along expected processes. -/
theorem integrable_runningBilinForm_hat_time [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w)
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hY₁ : MemProgressiveL2 ℱ P T Y₁)
    (hZ₁ : MemProgressiveL2 ℱ P T Z₁) (hu₁ : MemProgressiveL2 ℱ P T u₁)
    (hY₂ : MemProgressiveL2 ℱ P T Y₂) (hZ₂ : MemProgressiveL2 ℱ P T Z₂)
    (hu₂ : MemProgressiveL2 ℱ P T u₂) :
    Integrable (fun t : ℝ≥0 ↦ runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ))
      (w.S2Hat (t : ℝ)) (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ))
      (expectedProcess P Y₁ t) (expectedProcess P Z₁ t) (expectedProcess P u₁ t)
      (expectedProcess P Y₂ t) (expectedProcess P Z₂ t) (expectedProcess P u₂ t))
      (timeMeasure T) := by
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
    (integrable_runningBilinForm_prod hw.memDetLinfty_QHat hw.memDetLinfty_S1Hat
      hw.memDetLinfty_S2Hat hw.memDetLinfty_R11Hat hw.memDetLinfty_R12Hat hw.memDetLinfty_R22Hat
      hY₁.expectedProcess hZ₁.expectedProcess hu₁.expectedProcess hY₂.expectedProcess
      hZ₂.expectedProcess hu₂.expectedProcess).integral_prod_left

/-- Bilinear Young-inequality bound for `forwardCostBilinOfQuad`. -/
theorem exists_forwardCostBilinOfQuad_bound {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) (lam : ℝ) :
    ∃ C > 0, ∀ [IsProbabilityMeasure P], ∀ {X₁ v₁ X₂ v₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
      {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)},
      MemAtTimeL2 ℱ P T (X₁ T) → MemAtTimeL2 ℱ P T (X₂ T) →
      MemProgressiveL2 ℱ P T X₁ → MemProgressiveL2 ℱ P T v₁ → MemProgressiveL2 ℱ P T u₁ →
      MemProgressiveL2 ℱ P T X₂ → MemProgressiveL2 ℱ P T v₂ → MemProgressiveL2 ℱ P T u₂ →
      ∀ r > 0, |forwardCostBilinOfQuad P T w lam X₁ v₁ u₁ X₂ v₂ u₂| ≤
        C * ((r / 2) * (∫ ω, ‖X₁ T ω‖ ^ 2 ∂P + expectedTimeEnergy P T X₁ +
            expectedTimeEnergy P T v₁ + expectedTimeEnergy P T u₁) +
          (1 / (2 * r)) * (∫ ω, ‖X₂ T ω‖ ^ 2 ∂P + expectedTimeEnergy P T X₂ +
            expectedTimeEnergy P T v₂ + expectedTimeEnergy P T u₂)) := by
  obtain ⟨M, hM1, hM, hMHat⟩ := exists_common_weights_bound hw
  refine ⟨|lam| + 6 * M + 1, by positivity,
    fun [IsProbabilityMeasure P] {X₁ v₁ X₂ v₂ u₁ u₂} hX₁T hX₂T hX₁ hv₁ hu₁ hX₂ hv₂ hu₂ r hr ↦ ?_⟩
  have hT_bd : |lam * ∫ ω, ⟪X₁ T ω, X₂ T ω⟫_ℝ ∂P| ≤
      |lam| * ((r / 2) * ∫ ω, ‖X₁ T ω‖ ^ 2 ∂P + (1 / (2 * r)) * ∫ ω, ‖X₂ T ω‖ ^ 2 ∂P) := by
    rw [abs_mul, ← Real.norm_eq_abs (∫ ω, ⟪X₁ T ω, X₂ T ω⟫_ℝ ∂P)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (abs_nonneg _)
    have hpt : ∀ ω, ‖⟪X₁ T ω, X₂ T ω⟫_ℝ‖ ≤
        (r / 2) * ‖X₁ T ω‖ ^ 2 + (1 / (2 * r)) * ‖X₂ T ω‖ ^ 2 := fun ω ↦ by
      have h1 : ‖⟪X₁ T ω, X₂ T ω⟫_ℝ‖ ≤ ‖X₁ T ω‖ * ‖X₂ T ω‖ :=
        (Real.norm_eq_abs _).symm ▸ abs_real_inner_le_norm _ _
      have hsq : 0 ≤ (r * ‖X₁ T ω‖ - ‖X₂ T ω‖) ^ 2 := sq_nonneg _
      have hdiv := div_le_div_of_nonneg_right
        (show 2 * r * (‖X₁ T ω‖ * ‖X₂ T ω‖) ≤ r ^ 2 * ‖X₁ T ω‖ ^ 2 + ‖X₂ T ω‖ ^ 2 by
          nlinarith) (show 0 ≤ 2 * r by positivity)
      have hL : 2 * r * (‖X₁ T ω‖ * ‖X₂ T ω‖) / (2 * r) = ‖X₁ T ω‖ * ‖X₂ T ω‖ := by
        field_simp [hr.ne']
      have hR : (r ^ 2 * ‖X₁ T ω‖ ^ 2 + ‖X₂ T ω‖ ^ 2) / (2 * r) =
          (r / 2) * ‖X₁ T ω‖ ^ 2 + (1 / (2 * r)) * ‖X₂ T ω‖ ^ 2 := by
        field_simp [hr.ne']
      linarith
    have hi1 := hX₁T.2.norm.integrable_sq.const_mul (r / 2)
    have hi2 := hX₂T.2.norm.integrable_sq.const_mul (1 / (2 * r))
    refine (integral_mono (hX₁T.2.integrable_inner (𝕜 := ℝ) hX₂T.2).norm (hi1.add hi2) hpt).trans_eq
      ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  have hQ_prod : |∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (X₁ p.1 p.2) (v₁ p.1 p.2)
        (u₁ p.1 p.2) (X₂ p.1 p.2) (v₂ p.1 p.2) (u₂ p.1 p.2) ∂((timeMeasure T).prod P)| ≤
      3 * M * ((r / 2) * (expectedTimeEnergy P T X₁ + expectedTimeEnergy P T v₁ +
          expectedTimeEnergy P T u₁) +
        (1 / (2 * r)) * (expectedTimeEnergy P T X₂ + expectedTimeEnergy P T v₂ +
          expectedTimeEnergy P T u₂)) := by
    have hbi := integrable_runningBilinForm_prod hw.memDetLinfty_Q hw.memDetLinfty_S1
      hw.memDetLinfty_S2 hw.memDetLinfty_R11 hw.memDetLinfty_R12 hw.memDetLinfty_R22
      hX₁ hv₁ hu₁ hX₂ hv₂ hu₂
    have iX₁ := integrable_norm_sq_prod hX₁; have iv₁ := integrable_norm_sq_prod hv₁
    have iu₁ := integrable_norm_sq_prod hu₁; have iX₂ := integrable_norm_sq_prod hX₂
    have iv₂ := integrable_norm_sq_prod hv₂; have iu₂ := integrable_norm_sq_prod hu₂
    have i12 : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X₁ p.1 p.2‖ ^ 2 + ‖v₁ p.1 p.2‖ ^ 2)
        ((timeMeasure T).prod P) := iX₁.add iv₁
    have i22 : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X₂ p.1 p.2‖ ^ 2 + ‖v₂ p.1 p.2‖ ^ 2)
        ((timeMeasure T).prod P) := iX₂.add iv₂
    have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ 3 * M * (r / 2) *
        (‖X₁ p.1 p.2‖ ^ 2 + ‖v₁ p.1 p.2‖ ^ 2 + ‖u₁ p.1 p.2‖ ^ 2)) ((timeMeasure T).prod P) :=
      (i12.add iu₁).const_mul (3 * M * (r / 2))
    have h2 : Integrable (fun p : ℝ≥0 × Ω ↦ 3 * M * (1 / (2 * r)) *
        (‖X₂ p.1 p.2‖ ^ 2 + ‖v₂ p.1 p.2‖ ^ 2 + ‖u₂ p.1 p.2‖ ^ 2)) ((timeMeasure T).prod P) :=
      (i22.add iu₂).const_mul (3 * M * (1 / (2 * r)))
    have hae := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
      (ae_timeMeasure_of_ae_Icc hM)
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hbi.norm (h1.add h2) ?_).trans_eq ?_)
    · filter_upwards [hae] with p ⟨hq, hs1, hs2, hr11, hr12, hr22⟩
      rw [Real.norm_eq_abs]
      refine (runningBilinForm_young_bound (by positivity) hr hq hs1 hs2 hr11 hr12 hr22
        (X₁ p.1 p.2) (v₁ p.1 p.2) (u₁ p.1 p.2) (X₂ p.1 p.2) (v₂ p.1 p.2) (u₂ p.1 p.2)).trans_eq ?_
      dsimp only [Pi.add_apply]; ring
    · dsimp only [Pi.add_apply]
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
        integral_add i12 iu₁, integral_add iX₁ iv₁, integral_add i22 iu₂, integral_add iX₂ iv₂]
      simp only [← expectedTimeEnergy_apply]; ring
  have hQ_hat : |∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P X₁ t)
        (expectedProcess P v₁ t) (expectedProcess P u₁ t) (expectedProcess P X₂ t)
        (expectedProcess P v₂ t) (expectedProcess P u₂ t) ∂(timeMeasure T)| ≤
      3 * M * ((r / 2) * (expectedTimeEnergy P T X₁ + expectedTimeEnergy P T v₁ +
          expectedTimeEnergy P T u₁) +
        (1 / (2 * r)) * (expectedTimeEnergy P T X₂ + expectedTimeEnergy P T v₂ +
          expectedTimeEnergy P T u₂)) := by
    have hbi := integrable_runningBilinForm_hat_time hw hX₁ hv₁ hu₁ hX₂ hv₂ hu₂
    have he_int {k : ℕ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
        (hv : MemProgressiveL2 ℱ P T v) :
        Integrable (fun t : ℝ≥0 ↦ ‖expectedProcess P v t‖ ^ 2) (timeMeasure T) := by
      have h1 := integrable_norm_sq_prod hv.expectedProcess
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h1.integral_prod_left
    have iX₁ := he_int hX₁; have iv₁ := he_int hv₁; have iu₁ := he_int hu₁
    have iX₂ := he_int hX₂; have iv₂ := he_int hv₂; have iu₂ := he_int hu₂
    have i12 : Integrable (fun t : ℝ≥0 ↦
        ‖expectedProcess P X₁ t‖ ^ 2 + ‖expectedProcess P v₁ t‖ ^ 2) (timeMeasure T) :=
      iX₁.add iv₁
    have i22 : Integrable (fun t : ℝ≥0 ↦
        ‖expectedProcess P X₂ t‖ ^ 2 + ‖expectedProcess P v₂ t‖ ^ 2) (timeMeasure T) :=
      iX₂.add iv₂
    have h1 : Integrable (fun t : ℝ≥0 ↦ 3 * M * (r / 2) *
        (‖expectedProcess P X₁ t‖ ^ 2 + ‖expectedProcess P v₁ t‖ ^ 2 +
          ‖expectedProcess P u₁ t‖ ^ 2)) (timeMeasure T) :=
      (i12.add iu₁).const_mul (3 * M * (r / 2))
    have h2 : Integrable (fun t : ℝ≥0 ↦ 3 * M * (1 / (2 * r)) *
        (‖expectedProcess P X₂ t‖ ^ 2 + ‖expectedProcess P v₂ t‖ ^ 2 +
          ‖expectedProcess P u₂ t‖ ^ 2)) (timeMeasure T) :=
      (i22.add iu₂).const_mul (3 * M * (1 / (2 * r)))
    have hle := (norm_integral_le_integral_norm _).trans (integral_mono_ae hbi.norm (h1.add h2) ?_)
    · dsimp only [Pi.add_apply] at hle
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
        integral_add i12 iu₁, integral_add iX₁ iv₁, integral_add i22 iu₂, integral_add iX₂ iv₂]
        at hle
      have e1 := expectedTimeEnergy_expectedProcess_le hX₁
      have e2 := expectedTimeEnergy_expectedProcess_le hv₁
      have e3 := expectedTimeEnergy_expectedProcess_le hu₁
      have e4 := expectedTimeEnergy_expectedProcess_le hX₂
      have e5 := expectedTimeEnergy_expectedProcess_le hv₂
      have e6 := expectedTimeEnergy_expectedProcess_le hu₂
      have h_mul1 : 0 ≤ 3 * M * (r / 2) := by positivity
      have h_mul2 : 0 ≤ 3 * M * (1 / (2 * r)) := by positivity
      rw [Real.norm_eq_abs] at hle
      nlinarith
    · filter_upwards [ae_timeMeasure_of_ae_Icc hMHat] with t ⟨hq, hs1, hs2, hr11, hr12, hr22⟩
      rw [Real.norm_eq_abs]
      refine (runningBilinForm_young_bound (by positivity) hr hq hs1 hs2 hr11 hr12 hr22
        (expectedProcess P X₁ t) (expectedProcess P v₁ t) (expectedProcess P u₁ t)
        (expectedProcess P X₂ t) (expectedProcess P v₂ t) (expectedProcess P u₂ t)).trans_eq ?_
      dsimp only [Pi.add_apply]; ring
  have hsum : |forwardCostBilinOfQuad P T w lam X₁ v₁ u₁ X₂ v₂ u₂| ≤
      |lam * ∫ ω, ⟪X₁ T ω, X₂ T ω⟫_ℝ ∂P| +
        |∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
          (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (X₁ p.1 p.2) (v₁ p.1 p.2) (u₁ p.1 p.2)
          (X₂ p.1 p.2) (v₂ p.1 p.2) (u₂ p.1 p.2) ∂((timeMeasure T).prod P)| +
        |∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
          (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P X₁ t)
          (expectedProcess P v₁ t) (expectedProcess P u₁ t) (expectedProcess P X₂ t)
          (expectedProcess P v₂ t) (expectedProcess P u₂ t) ∂(timeMeasure T)| := by
    rw [forwardCostBilinOfQuad, quadraticCostBilinOfTriple_def]
    simp only [zero_matVecMul, inner_zero_left, integral_zero, zero_add]
    have htri :
        |lam * ∫ ω, ⟪X₁ T ω, X₂ T ω⟫_ℝ ∂P +
            (∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
              (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (X₁ p.1 p.2) (v₁ p.1 p.2)
              (u₁ p.1 p.2) (X₂ p.1 p.2) (v₂ p.1 p.2) (u₂ p.1 p.2) ∂((timeMeasure T).prod P) +
            ∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
              (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P X₁ t)
              (expectedProcess P v₁ t) (expectedProcess P u₁ t) (expectedProcess P X₂ t)
              (expectedProcess P v₂ t) (expectedProcess P u₂ t) ∂(timeMeasure T))| ≤
          |lam * ∫ ω, ⟪X₁ T ω, X₂ T ω⟫_ℝ ∂P| +
            (|∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
              (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (X₁ p.1 p.2) (v₁ p.1 p.2)
              (u₁ p.1 p.2) (X₂ p.1 p.2) (v₂ p.1 p.2) (u₂ p.1 p.2) ∂((timeMeasure T).prod P)| +
            |∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
              (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P X₁ t)
              (expectedProcess P v₁ t) (expectedProcess P u₁ t) (expectedProcess P X₂ t)
              (expectedProcess P v₂ t) (expectedProcess P u₂ t) ∂(timeMeasure T)|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    linarith
  have hE1 : 0 ≤ ∫ ω, ‖X₁ T ω‖ ^ 2 ∂P + expectedTimeEnergy P T X₁ + expectedTimeEnergy P T v₁ +
      expectedTimeEnergy P T u₁ := by
    refine add_nonneg (add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (expectedTimeEnergy_nonneg _ _ _)) (expectedTimeEnergy_nonneg _ _ _))
      (expectedTimeEnergy_nonneg _ _ _)
  have hE2 : 0 ≤ ∫ ω, ‖X₂ T ω‖ ^ 2 ∂P + expectedTimeEnergy P T X₂ + expectedTimeEnergy P T v₂ +
      expectedTimeEnergy P T u₂ := by
    refine add_nonneg (add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (expectedTimeEnergy_nonneg _ _ _)) (expectedTimeEnergy_nonneg _ _ _))
      (expectedTimeEnergy_nonneg _ _ _)
  have hl_nn : 0 ≤ |lam| := abs_nonneg _
  nlinarith [show 0 ≤ (r / 2) * ∫ ω, ‖X₁ T ω‖ ^ 2 ∂P by positivity,
    show 0 ≤ (1 / (2 * r)) * ∫ ω, ‖X₂ T ω‖ ^ 2 ∂P by positivity,
    show 0 ≤ (r / 2) * (expectedTimeEnergy P T X₁ + expectedTimeEnergy P T v₁ +
      expectedTimeEnergy P T u₁) by
      exact mul_nonneg (by positivity) (add_nonneg (add_nonneg (expectedTimeEnergy_nonneg _ _ _)
        (expectedTimeEnergy_nonneg _ _ _)) (expectedTimeEnergy_nonneg _ _ _)),
    show 0 ≤ (1 / (2 * r)) * (expectedTimeEnergy P T X₂ + expectedTimeEnergy P T v₂ +
      expectedTimeEnergy P T u₂) by
      exact mul_nonneg (by positivity) (add_nonneg (add_nonneg (expectedTimeEnergy_nonneg _ _ _)
        (expectedTimeEnergy_nonneg _ _ _)) (expectedTimeEnergy_nonneg _ _ _))]


end ForwardState

end Papers.arxiv_2412_20650

end
