module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Ginder, Karel Svadlenka, Takuma
   Muramatsu, "Approximation and application of minimizing movements for surface PDE",
   arXiv:2409.03139 (v1), https://arxiv.org/abs/2409.03139v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03139.ClosestPoint
public import Papers.arxiv_2409_03139.MinimizingMovements
public import Papers.arxiv_2409_03139.SurfaceSDVF
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Regularized Phase Volumes, Area-Constrained Multiphase MBO/HMBO, and Tubular Volume

`C²` regularized Heaviside phase-volume functionals, narrow-band quadrature bounds, concrete
ambient multiphase regions and signed boundary distances, coupled area-penalized surface MBO and
HMBO minimizing-movement functionals with `O(1 / √ρ)` phase-volume error convergence, and exact
tubular volume-to-surface-area asymptotics on `S² ⊂ ℝ³`, verified under standard Lean axioms.

## Main declarations and source correspondence (`arXiv:2409.03139v1`)
- `\label{cons_param_mbo}` (`main.tex:1156-1169, 2465-2470`): `regHeaviside`,
  `contDiff_regHeaviside`, `approxPhaseVolume`, `approxPhaseVolume_bounds`,
  `discreteApproxPhaseVolume`, `discreteApproxPhaseVolume_bounds`,
  `discreteApproxPhaseVolume_add_neg`, `areaPreservationError`, `ambientPhaseRegion`,
  `ambientPhaseSignedDist`, `consPhaseVolume`, `consPhaseVolume_bounds`.
- `\label{mboF}`, `\label{mboF_3}` (`main.tex:1148-1364, 2248-2266, 2456-2463`):
  `mboFidelityDensity`, `hmboFidelityDensity`, `areaPenaltyTerm`, `vectorDirichletDensity`,
  `multiphaseMBOFunctional`, `multiphaseHMBOFunctional`, `multiphaseMBOFunctional_zero_penalty`,
  `multiphaseHMBOFunctional_zero_penalty`, `mbo_areaPreservationError_le_of_minimizer`,
  `tendsto_mbo_areaPreservationError_zero`, `hmbo_areaPreservationError_le_of_minimizer`,
  `tendsto_hmbo_areaPreservationError_zero`.
- `\label{2alambda}` (`main.tex:2280-2297`): `sphereTubularExtension`,
  `volumeReal_sphereTubularExtension`, `abs_volumeReal_sphereTubularExtension_sub_two_mul`,
  `tendsto_volumeReal_sphereTubularExtension_div_two_mul`,
  `cpmBandwidth_three_three_zero_point_zero_five`.

## Formalization Notes
None.
-/
public section
noncomputable section
namespace Papers.arxiv_2409_03139
open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Topology
/-! ### `C²` regularized Heaviside profile -/
section RegularizedHeaviside
variable {ε : ℝ}
/-- Regularized Heaviside profile with trigonometric transition on `[-ε, ε]`. -/
def regHeaviside (ε u : ℝ) : ℝ := if ε < u then 1 else if -ε ≤ u
  then 1 / 2 + u / (2 * ε) + (1 / (2 * Real.pi)) * Real.sin (Real.pi * u / ε) else 0
/-- Definitional unfolding of `regHeaviside`. -/
theorem regHeaviside_def (ε u : ℝ) : regHeaviside ε u = if ε < u then 1 else if -ε ≤ u
    then 1 / 2 + u / (2 * ε) + (1 / (2 * Real.pi)) * Real.sin (Real.pi * u / ε) else 0 := by rfl
/-- Pointwise evaluation of `regHeaviside`. -/
@[simp] theorem regHeaviside_apply (ε u : ℝ) : regHeaviside ε u = if ε < u then 1 else if -ε ≤ u
    then 1 / 2 + u / (2 * ε) + (1 / (2 * Real.pi)) * Real.sin (Real.pi * u / ε) else 0 := by rfl
/-- At `u = 0`, `regHeaviside ε 0 = 1 / 2` for every `0 < ε`. -/
theorem regHeaviside_zero (hε : 0 < ε) : regHeaviside ε 0 = 1 / 2 := by
  simp [regHeaviside_apply, not_lt.mpr hε.le, show -ε ≤ 0 by linarith]
/-- For `0 < ε` and `u ≤ -ε`, `regHeaviside ε u = 0` (including `u = -ε`). -/
theorem regHeaviside_of_le_neg (hε : 0 < ε) {u : ℝ} (hu : u ≤ -ε) : regHeaviside ε u = 0 := by
  rcases hu.lt_or_eq with hlt | rfl
  · simp [regHeaviside_apply, show ¬ ε < u by linarith, not_le.mpr hlt]
  · rw [regHeaviside_apply, show Real.pi * -ε / ε = -Real.pi by field_simp]
    simp only [show ¬ ε < -ε by linarith, le_rfl, ↓reduceIte, Real.sin_neg, Real.sin_pi]
    field_simp [hε.ne']; ring
/-- For `0 < ε` and `ε ≤ u`, `regHeaviside ε u = 1` (including `u = ε`). -/
theorem regHeaviside_of_ge (hε : 0 < ε) {u : ℝ} (hu : ε ≤ u) : regHeaviside ε u = 1 := by
  rcases hu.eq_or_lt with heq | hgt
  · rw [← heq, regHeaviside_apply, show Real.pi * ε / ε = Real.pi by field_simp]
    simp only [lt_irrefl, show -ε ≤ ε by linarith, ↓reduceIte, Real.sin_pi]
    field_simp [hε.ne']; ring
  · simp [regHeaviside_apply, hgt]
/-- Reflection symmetry `regHeaviside ε (-u) = 1 - regHeaviside ε u` for `0 < ε`. -/
theorem regHeaviside_neg (hε : 0 < ε) (u : ℝ) : regHeaviside ε (-u) = 1 - regHeaviside ε u := by
  rcases le_total u (-ε) with hle | hgt
  · rw [regHeaviside_of_le_neg hε hle, regHeaviside_of_ge hε (by linarith)]; ring
  · rcases le_total ε u with hge | hlt
    · rw [regHeaviside_of_ge hε hge, regHeaviside_of_le_neg hε (by linarith)]; ring
    · simp only [regHeaviside_apply, not_lt.mpr hlt, hgt, not_lt.mpr (show -u ≤ ε by linarith),
        show -ε ≤ -u by linarith, ↓reduceIte,
        show Real.pi * -u / ε = -(Real.pi * u / ε) by ring, Real.sin_neg]; ring
private def extendZeroIcc (a b : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  if a ≤ u then if u ≤ b then g u else 0 else 0
private lemma hasDerivAt_extendZeroIcc {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (cL cR : ℝ)
    (g g' : ℝ → ℝ) (hL : ∀ u ≤ a, f u = cL) (hM : ∀ u ∈ Icc a b, f u = g u)
    (hR : ∀ u ≥ b, f u = cR) (hg : ∀ u ∈ Icc a b, HasDerivAt g (g' u) u)
    (hga : g' a = 0) (hgb : g' b = 0) (u : ℝ) : HasDerivAt f (extendZeroIcc a b g' u) u := by
  have hjoin {w} (h1 : HasDerivWithinAt f 0 (Iic w) w) (h2 : HasDerivWithinAt f 0 (Ici w) w) :=
    hasDerivWithinAt_univ.mp ((Iic_union_Ici (a := w)) ▸ HasFDerivWithinAt.union h1 h2)
  rcases lt_trichotomy u a with hua | rfl | hau
  · simp only [extendZeroIcc, not_le.mpr hua, ↓reduceIte]
    exact (hasDerivAt_const u cL).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hua] with x hx using hL x hx.le)
  · simp only [extendZeroIcc, le_rfl, hab.le, ↓reduceIte, hga]
    refine hjoin ((hasDerivAt_const u cL).hasDerivWithinAt.congr hL (hL u le_rfl)) ((hga ▸
      hg u ⟨le_rfl, hab.le⟩).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hM u ⟨le_rfl, hab.le⟩))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab)]
      with x h1 h2 using hM x ⟨h1, h2.le⟩
  · rcases lt_trichotomy u b with hub | rfl | hbu
    · simp only [extendZeroIcc, hau.le, hub.le, ↓reduceIte]
      exact (hg u ⟨hau.le, hub.le⟩).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds hau hub] with x hx using hM x ⟨hx.1.le, hx.2.le⟩)
    · simp only [extendZeroIcc, hab.le, le_rfl, ↓reduceIte, hgb]
      refine hjoin ((hgb ▸ hg u ⟨hab.le, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (hM u ⟨hab.le, le_rfl⟩)) ((hasDerivAt_const u cR).hasDerivWithinAt.congr hR (hR u le_rfl))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hab)]
        with x h1 h2 using hM x ⟨h2.le, h1⟩
    · simp only [extendZeroIcc, hau.le, not_le.mpr hbu, ↓reduceIte]
      exact (hasDerivAt_const u cR).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hbu] with x hx using hR x hx.le)
private lemma hasDerivAt_pi_div (ε x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.pi * y / ε) (Real.pi / ε) x := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul Real.pi).div_const ε
private lemma hasDerivAt_regHeaviside_aux (hε : 0 < ε) (u : ℝ) : HasDerivAt (regHeaviside ε)
    (extendZeroIcc (-ε) ε (fun y ↦ (1 + Real.cos (Real.pi * y / ε)) / (2 * ε)) u) u := by
  refine hasDerivAt_extendZeroIcc (by linarith) (regHeaviside ε) 0 1
    (fun y ↦ 1 / 2 + y / (2 * ε) + 1 / (2 * Real.pi) * Real.sin (Real.pi * y / ε)) _
    (fun _ hx ↦ regHeaviside_of_le_neg hε hx)
    (fun _ hx ↦ by simp only [regHeaviside_apply, not_lt.mpr hx.2, hx.1, ↓reduceIte])
    (fun _ hx ↦ regHeaviside_of_ge hε hx) (fun x _ ↦ ?_)
    (by rw [show Real.pi * -ε / ε = -Real.pi by field_simp]; simp)
    (by rw [show Real.pi * ε / ε = Real.pi by field_simp]; simp) u
  refine (((hasDerivAt_const x (1 / 2 : ℝ)).add ((hasDerivAt_id x).div_const (2 * ε))).add
    (((Real.hasDerivAt_sin _).comp x (hasDerivAt_pi_div ε x)).const_mul
      (1 / (2 * Real.pi)))).congr_deriv (by field_simp [Real.pi_ne_zero, hε.ne']; ring)
/-- For `0 < ε`, `regHeaviside ε` is monotone on `ℝ`. -/
theorem monotone_regHeaviside (hε : 0 < ε) : Monotone (regHeaviside ε) :=
  monotone_of_deriv_nonneg (fun u ↦ (hasDerivAt_regHeaviside_aux hε u).differentiableAt)
    fun u ↦ by
      rw [(hasDerivAt_regHeaviside_aux hε u).deriv]; simp only [extendZeroIcc]
      split_ifs <;> [exact div_nonneg (by linarith [Real.neg_one_le_cos (Real.pi * u / ε)])
        (by positivity); exact le_rfl; exact le_rfl]
/-- For `0 < ε`, `regHeaviside ε u` lies in `[0, 1]` for every `u : ℝ`. -/
theorem regHeaviside_bounds (hε : 0 < ε) (u : ℝ) :
    0 ≤ regHeaviside ε u ∧ regHeaviside ε u ≤ 1 := by
  rcases le_total u (-ε) with hle | hgt
  · rw [regHeaviside_of_le_neg hε hle]; exact ⟨le_rfl, zero_le_one⟩
  · rcases le_total ε u with hge | hlt
    · rw [regHeaviside_of_ge hε hge]; exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨by simpa only [regHeaviside_of_le_neg hε le_rfl] using monotone_regHeaviside hε hgt,
        by simpa only [regHeaviside_of_ge hε le_rfl] using monotone_regHeaviside hε hlt⟩
/-- For `0 < ε`, `regHeaviside ε` is globally `C²` (`ContDiff ℝ 2`) on `ℝ`. -/
theorem contDiff_regHeaviside (hε : 0 < ε) : ContDiff ℝ 2 (regHeaviside ε) := by
  let g₁ : ℝ → ℝ := fun y ↦ (1 + Real.cos (Real.pi * y / ε)) / (2 * ε)
  let g₂ : ℝ → ℝ := fun y ↦ -(Real.pi / (2 * ε ^ 2)) * Real.sin (Real.pi * y / ε)
  have hpi : Real.pi * -ε / ε = -Real.pi ∧ Real.pi * ε / ε = Real.pi :=
    ⟨by field_simp, by field_simp⟩
  have hg₁ : g₁ (-ε) = 0 ∧ g₁ ε = 0 :=
    ⟨by dsimp only [g₁]; rw [hpi.1]; simp, by dsimp only [g₁]; rw [hpi.2]; simp⟩
  have hg₂ : g₂ (-ε) = 0 ∧ g₂ ε = 0 :=
    ⟨by dsimp only [g₂]; rw [hpi.1]; simp, by dsimp only [g₂]; rw [hpi.2]; simp⟩
  have hd2_at : ∀ u : ℝ, HasDerivAt (extendZeroIcc (-ε) ε g₁) (extendZeroIcc (-ε) ε g₂ u) u :=
    hasDerivAt_extendZeroIcc (by linarith) _ 0 0 g₁ g₂
      (fun x hx ↦ hx.lt_or_eq.elim (fun h ↦ by simp [extendZeroIcc, not_le.mpr h])
        fun h ↦ by rw [h]; simp [extendZeroIcc, show -ε ≤ ε by linarith, hg₁.1])
      (fun x hx ↦ by simp [extendZeroIcc, hx.1, hx.2])
      (fun x hx ↦ hx.eq_or_lt.elim
        (fun h ↦ by rw [← h]; simp [extendZeroIcc, show -ε ≤ ε by linarith, hg₁.2])
        fun h ↦ by simp [extendZeroIcc, show -ε ≤ x by linarith, not_le.mpr h])
      (fun x _ ↦ (((hasDerivAt_const x (1 : ℝ)).add ((Real.hasDerivAt_cos _).comp x
        (hasDerivAt_pi_div ε x))).div_const (2 * ε)).congr_deriv
          (by dsimp only [g₂]; field_simp [hε.ne']; ring)) hg₂.1 hg₂.2
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun u ↦ (hasDerivAt_regHeaviside_aux hε u).differentiableAt, by simp,
    (funext fun u ↦ (hasDerivAt_regHeaviside_aux hε u).deriv) ▸ contDiff_one_iff_deriv.mpr
      ⟨fun u ↦ (hd2_at u).differentiableAt, (funext fun u ↦ (hd2_at u).deriv) ▸
        continuous_if_le continuous_const continuous_id
          (continuous_if_le continuous_id continuous_const (by fun_prop) continuousOn_const
            fun u hu ↦ by rw [show u = ε from hu]; exact hg₂.2).continuousOn continuousOn_const
          fun u hu ↦ by simp [← hu, show -ε ≤ ε by linarith, hg₂.1]⟩⟩
end RegularizedHeaviside
/-! ### Phase-volume functionals, ambient multiphase regions, and area-penalized MM -/
section MultiphaseFunctionals
variable {F : Type*} {d K : ℕ}
local notation "E_d" => EuclideanSpace ℝ (Fin d)
/-- Regularized phase volume `∫ x in Ω, regHeaviside ε (φ x) ∂μ` inside `Ω`. -/
def approxPhaseVolume [MeasurableSpace F] (Ω : Set F) (ε : ℝ) (φ : F → ℝ)
    (μ : Measure F := by volume_tac) : ℝ := ∫ x in Ω, regHeaviside ε (φ x) ∂μ
/-- Definitional unfolding of `approxPhaseVolume`. -/
theorem approxPhaseVolume_def [MeasurableSpace F] (Ω : Set F) (ε : ℝ) (φ : F → ℝ)
    (μ : Measure F) : approxPhaseVolume Ω ε φ μ = ∫ x in Ω, regHeaviside ε (φ x) ∂μ := by rfl
/-- For `0 < ε` and `μ Ω ≠ ⊤`, `approxPhaseVolume Ω ε φ μ` lies in `[0, μ.real Ω]`. -/
theorem approxPhaseVolume_bounds [MeasurableSpace F] (Ω : Set F) {ε : ℝ} (hε : 0 < ε)
    (φ : F → ℝ) {μ : Measure F} (hΩ : μ Ω ≠ ⊤) :
    0 ≤ approxPhaseVolume Ω ε φ μ ∧ approxPhaseVolume Ω ε φ μ ≤ μ.real Ω := by
  rw [approxPhaseVolume_def]
  refine ⟨integral_nonneg fun x ↦ (regHeaviside_bounds hε (φ x)).1, ?_⟩
  by_cases hint : IntegrableOn (fun x ↦ regHeaviside ε (φ x)) Ω μ
  · simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      integral_mono hint (integrableOn_const (hs := hΩ)) fun x ↦ (regHeaviside_bounds hε (φ x)).2
  · rw [IntegrableOn] at hint; rw [integral_undef hint]; exact measureReal_nonneg
/-- Discrete quadrature `dx ^ 3 * ∑ idx ∈ band, regHeaviside ε (φ idx)` on a narrow-band grid. -/
def discreteApproxPhaseVolume (dx ε : ℝ) (band : Finset (ℤ × ℤ × ℤ))
    (φ : (ℤ × ℤ × ℤ) → ℝ) : ℝ := dx ^ 3 * ∑ idx ∈ band, regHeaviside ε (φ idx)
/-- Definitional unfolding of `discreteApproxPhaseVolume`. -/
theorem discreteApproxPhaseVolume_def (dx ε : ℝ) (band : Finset (ℤ × ℤ × ℤ))
    (φ : (ℤ × ℤ × ℤ) → ℝ) : discreteApproxPhaseVolume dx ε band φ =
      dx ^ 3 * ∑ idx ∈ band, regHeaviside ε (φ idx) := by rfl
/-- For `0 ≤ dx` and `0 < ε`, `discreteApproxPhaseVolume dx ε band φ` lies in
`[0, dx ^ 3 * band.card]`. -/
theorem discreteApproxPhaseVolume_bounds {dx ε : ℝ} (hdx : 0 ≤ dx) (hε : 0 < ε)
    (band : Finset (ℤ × ℤ × ℤ)) (φ : (ℤ × ℤ × ℤ) → ℝ) :
    0 ≤ discreteApproxPhaseVolume dx ε band φ ∧
      discreteApproxPhaseVolume dx ε band φ ≤ dx ^ 3 * (band.card : ℝ) := by
  rw [discreteApproxPhaseVolume_def]; refine ⟨mul_nonneg (pow_nonneg hdx 3)
    (Finset.sum_nonneg fun idx _ ↦ (regHeaviside_bounds hε (φ idx)).1), ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hdx 3)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum fun idx (_ : idx ∈ band) ↦ (regHeaviside_bounds hε (φ idx)).2
/-- Partition-of-unity sum `V(φ) + V(-φ) = dx ^ 3 * band.card` for `discreteApproxPhaseVolume`
when `0 < ε`. -/
theorem discreteApproxPhaseVolume_add_neg (dx : ℝ) {ε : ℝ} (hε : 0 < ε)
    (band : Finset (ℤ × ℤ × ℤ)) (φ : (ℤ × ℤ × ℤ) → ℝ) :
    discreteApproxPhaseVolume dx ε band φ + discreteApproxPhaseVolume dx ε band (-φ) =
      dx ^ 3 * (band.card : ℝ) := by
  rw [discreteApproxPhaseVolume_def, discreteApproxPhaseVolume_def, ← mul_add,
    ← Finset.sum_add_distrib]
  have h1 : ∀ idx : ℤ × ℤ × ℤ, regHeaviside ε (φ idx) + regHeaviside ε ((-φ) idx) = 1 :=
    fun idx ↦ by rw [Pi.neg_apply, regHeaviside_neg hε (φ idx)]; ring
  simp only [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
/-- Absolute area-preservation error `|V₀ - Vτ|` between initial and evolved phase volumes. -/
def areaPreservationError (V₀ Vτ : ℝ) : ℝ := |V₀ - Vτ|
/-- Definitional unfolding of `areaPreservationError`. -/
theorem areaPreservationError_def (V₀ Vτ : ℝ) : areaPreservationError V₀ Vτ = |V₀ - Vτ| := by rfl
/-- Zero self-error `areaPreservationError V V = 0`. -/
@[simp] theorem areaPreservationError_self (V : ℝ) : areaPreservationError V V = 0 := by
  simp [areaPreservationError_def]
/-- Symmetry `areaPreservationError V₁ V₂ = areaPreservationError V₂ V₁`. -/
theorem areaPreservationError_comm (V₁ V₂ : ℝ) :
    areaPreservationError V₁ V₂ = areaPreservationError V₂ V₁ := by
  rw [areaPreservationError_def, areaPreservationError_def, abs_sub_comm]
/-- Nonnegativity `0 ≤ areaPreservationError V₀ Vτ`. -/
theorem areaPreservationError_nonneg (V₀ Vτ : ℝ) : 0 ≤ areaPreservationError V₀ Vτ := by
  rw [areaPreservationError_def]; exact abs_nonneg _
/-- Triangle inequality for `areaPreservationError`. -/
theorem areaPreservationError_triangle (V₁ V₂ V₃ : ℝ) :
    areaPreservationError V₁ V₃ ≤ areaPreservationError V₁ V₂ + areaPreservationError V₂ V₃ := by
  rw [areaPreservationError_def, areaPreservationError_def, areaPreservationError_def]
  exact abs_sub_le V₁ V₂ V₃
/-- Ambient reconstructed region `Q^i_w = Ω ∩ reconstructPhase p w i` of phase `i` inside `Ω`. -/
def ambientPhaseRegion (Ω : Set F) (p : Fin K → E_d) (w : F → E_d) (i : Fin K) : Set F :=
  Ω ∩ reconstructPhase p w i
/-- Definitional unfolding of `ambientPhaseRegion`. -/
theorem ambientPhaseRegion_def (Ω : Set F) (p : Fin K → E_d) (w : F → E_d) (i : Fin K) :
    ambientPhaseRegion Ω p w i = Ω ∩ reconstructPhase p w i := by rfl
/-- Membership characterization for `ambientPhaseRegion`. -/
@[simp] theorem mem_ambientPhaseRegion {Ω : Set F} {p : Fin K → E_d} {w : F → E_d} {i : Fin K}
    {x : F} : x ∈ ambientPhaseRegion Ω p w i ↔
      x ∈ Ω ∧ ∀ j : Fin K, ⟪w x, p j⟫_ℝ ≤ ⟪w x, p i⟫_ℝ := by
  rw [ambientPhaseRegion_def, mem_inter_iff, mem_reconstructPhase]
/-- Whenever `1 ≤ K`, the ambient phase regions `ambientPhaseRegion Ω p w i` cover `Ω`. -/
theorem iUnion_ambientPhaseRegion (hK : 1 ≤ K) (Ω : Set F) (p : Fin K → E_d) (w : F → E_d) :
    ⋃ i : Fin K, ambientPhaseRegion Ω p w i = Ω := by
  simp_rw [ambientPhaseRegion_def, ← inter_iUnion, iUnion_reconstructPhase hK p w, inter_univ]

section AmbientSignedDist
variable [PseudoMetricSpace F]
/-- Ambient signed boundary distance `φ^i_w` to `frontier Q`: equals
`±Metric.infDist x (frontier Q)` when `(frontier Q).Nonempty`, and falls back to `+(ε + 1)` on `Q`
and `-(ε + 1)` outside `Q` when `frontier Q = ∅` so `regHeaviside ε` is `1` on `Set.univ` and `0`
on `∅` for `0 < ε`. -/
def ambientPhaseSignedDist (ε : ℝ) (Q : Set F) (x : F) : ℝ := by
  classical exact if (frontier Q).Nonempty then
    (if x ∈ Q then Metric.infDist x (frontier Q) else -Metric.infDist x (frontier Q))
  else (if x ∈ Q then ε + 1 else -(ε + 1))
/-- Definitional unfolding of `ambientPhaseSignedDist`. -/
theorem ambientPhaseSignedDist_def (ε : ℝ) (Q : Set F) (x : F) :
    ambientPhaseSignedDist ε Q x = by
      classical exact if (frontier Q).Nonempty then
        (if x ∈ Q then Metric.infDist x (frontier Q) else -Metric.infDist x (frontier Q))
      else (if x ∈ Q then ε + 1 else -(ε + 1)) := by rfl
/-- When `(frontier Q).Nonempty`, `ambientPhaseSignedDist ε Q x` equals the signed metric distance
`±Metric.infDist x (frontier Q)`. -/
theorem ambientPhaseSignedDist_of_frontier_nonempty (ε : ℝ) {Q : Set F}
    (hQ : (frontier Q).Nonempty) (x : F) : ambientPhaseSignedDist ε Q x = by
      classical exact if x ∈ Q then Metric.infDist x (frontier Q)
        else -Metric.infDist x (frontier Q) := by
  rw [ambientPhaseSignedDist_def]; simp only [hQ, ↓reduceIte]
/-- On the empty region `∅`, `ambientPhaseSignedDist ε ∅ x = -(ε + 1)`. -/
@[simp] theorem ambientPhaseSignedDist_empty (ε : ℝ) (x : F) :
    ambientPhaseSignedDist ε (∅ : Set F) x = -(ε + 1) := by rw [ambientPhaseSignedDist_def]; simp
/-- On the full ambient space `Set.univ`, `ambientPhaseSignedDist ε Set.univ x = ε + 1`. -/
@[simp] theorem ambientPhaseSignedDist_univ (ε : ℝ) (x : F) :
    ambientPhaseSignedDist ε (Set.univ : Set F) x = ε + 1 := by
  rw [ambientPhaseSignedDist_def]; simp
/-- Complement antisymmetry `ambientPhaseSignedDist ε Qᶜ x = -ambientPhaseSignedDist ε Q x`. -/
theorem ambientPhaseSignedDist_compl (ε : ℝ) (Q : Set F) (x : F) :
    ambientPhaseSignedDist ε Qᶜ x = -ambientPhaseSignedDist ε Q x := by
  rw [ambientPhaseSignedDist_def, ambientPhaseSignedDist_def, frontier_compl]
  by_cases hQ : (frontier Q).Nonempty <;> by_cases hx : x ∈ Q <;> simp [hQ, hx]
/-- Concrete regularized phase volume `V^i_w = ∫ x in Ω, H^ε(φ^i_w(x)) ∂μ` in the constrained
multiphase MBO and HMBO schemes. -/
def consPhaseVolume [MeasurableSpace F] (Ω : Set F) (ε : ℝ) (p : Fin K → E_d) (w : F → E_d)
    (μ : Measure F := by volume_tac) (i : Fin K) : ℝ :=
  approxPhaseVolume Ω ε (ambientPhaseSignedDist ε (ambientPhaseRegion Ω p w i)) μ
/-- Definitional unfolding of `consPhaseVolume`. -/
theorem consPhaseVolume_def [MeasurableSpace F] (Ω : Set F) (ε : ℝ) (p : Fin K → E_d)
    (w : F → E_d) (μ : Measure F) (i : Fin K) : consPhaseVolume Ω ε p w μ i =
      approxPhaseVolume Ω ε (ambientPhaseSignedDist ε (ambientPhaseRegion Ω p w i)) μ := by rfl
/-- For `0 < ε` and `μ Ω ≠ ⊤`, `consPhaseVolume Ω ε p w μ i` lies in `[0, μ.real Ω]`. -/
theorem consPhaseVolume_bounds [MeasurableSpace F] (Ω : Set F) {ε : ℝ} (hε : 0 < ε)
    (p : Fin K → E_d) (w : F → E_d) {μ : Measure F} (hΩ : μ Ω ≠ ⊤) (i : Fin K) :
    0 ≤ consPhaseVolume Ω ε p w μ i ∧ consPhaseVolume Ω ε p w μ i ≤ μ.real Ω :=
  approxPhaseVolume_bounds Ω hε _ hΩ
/-- When `ambientPhaseRegion Ω p w i = ∅` and `0 < ε`, `consPhaseVolume Ω ε p w μ i = 0`. -/
theorem consPhaseVolume_eq_zero_of_region_empty [MeasurableSpace F] (Ω : Set F) {ε : ℝ}
    (hε : 0 < ε) (p : Fin K → E_d) (w : F → E_d) (μ : Measure F) {i : Fin K}
    (hemp : ambientPhaseRegion Ω p w i = ∅) : consPhaseVolume Ω ε p w μ i = 0 := by
  rw [consPhaseVolume_def, approxPhaseVolume_def, hemp]
  simp only [ambientPhaseSignedDist_empty,
    regHeaviside_of_le_neg hε (by linarith : -(ε + 1) ≤ -ε), integral_zero]
end AmbientSignedDist
/-- Vector-valued MBO fidelity density `‖w x - wPrev x‖ ^ 2 / (2 * h)` at sub-step size `h`. -/
def mboFidelityDensity (h : ℝ) (w wPrev : F → E_d) (x : F) : ℝ := ‖w x - wPrev x‖ ^ 2 / (2 * h)
/-- Definitional unfolding of `mboFidelityDensity`. -/
theorem mboFidelityDensity_def (h : ℝ) (w wPrev : F → E_d) (x : F) :
    mboFidelityDensity h w wPrev x = ‖w x - wPrev x‖ ^ 2 / (2 * h) := by rfl
/-- Pointwise evaluation of `mboFidelityDensity`. -/
@[simp] theorem mboFidelityDensity_apply (h : ℝ) (w wPrev : F → E_d) (x : F) :
    mboFidelityDensity h w wPrev x = ‖w x - wPrev x‖ ^ 2 / (2 * h) := by rfl
/-- HMBO wave fidelity density `‖w x - 2 • wPrev x + wPrev2 x‖ ^ 2 / (2 * h ^ 2)`. -/
def hmboFidelityDensity (h : ℝ) (w wPrev wPrev2 : F → E_d) (x : F) : ℝ :=
  ‖w x - (2 : ℝ) • wPrev x + wPrev2 x‖ ^ 2 / (2 * h ^ 2)
/-- Definitional unfolding of `hmboFidelityDensity`. -/
theorem hmboFidelityDensity_def (h : ℝ) (w wPrev wPrev2 : F → E_d) (x : F) :
    hmboFidelityDensity h w wPrev wPrev2 x =
      ‖w x - (2 : ℝ) • wPrev x + wPrev2 x‖ ^ 2 / (2 * h ^ 2) := by rfl
/-- Pointwise evaluation of `hmboFidelityDensity`. -/
@[simp] theorem hmboFidelityDensity_apply (h : ℝ) (w wPrev wPrev2 : F → E_d) (x : F) :
    hmboFidelityDensity h w wPrev wPrev2 x =
      ‖w x - (2 : ℝ) • wPrev x + wPrev2 x‖ ^ 2 / (2 * h ^ 2) := by rfl
/-- Quadratic multiphase area-preservation penalty `ρ * ∑ i : Fin K, (A i - V_w i) ^ 2`. -/
def areaPenaltyTerm (ρ : ℝ) (A V_w : Fin K → ℝ) : ℝ := ρ * ∑ i : Fin K, (A i - V_w i) ^ 2
/-- Definitional unfolding of `areaPenaltyTerm`. -/
theorem areaPenaltyTerm_def (ρ : ℝ) (A V_w : Fin K → ℝ) :
    areaPenaltyTerm ρ A V_w = ρ * ∑ i : Fin K, (A i - V_w i) ^ 2 := by rfl
/-- Evaluation of `areaPenaltyTerm`. -/
@[simp] theorem areaPenaltyTerm_apply (ρ : ℝ) (A V_w : Fin K → ℝ) :
    areaPenaltyTerm ρ A V_w = ρ * ∑ i : Fin K, (A i - V_w i) ^ 2 := by rfl
section VectorFunctionals
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Dirichlet energy density `(α / 2) * ∑ l : Fin d, ‖∇ (fun y ↦ w y l) x‖ ^ 2` of `w`. -/
def vectorDirichletDensity (α : ℝ) (w : F → E_d) (x : F) : ℝ :=
  (α / 2) * ∑ l : Fin d, ‖∇ (fun y ↦ w y l) x‖ ^ 2
/-- Definitional unfolding of `vectorDirichletDensity`. -/
theorem vectorDirichletDensity_def (α : ℝ) (w : F → E_d) (x : F) :
    vectorDirichletDensity α w x = (α / 2) * ∑ l : Fin d, ‖∇ (fun y ↦ w y l) x‖ ^ 2 := by rfl
/-- Pointwise evaluation of `vectorDirichletDensity`. -/
@[simp] theorem vectorDirichletDensity_apply (α : ℝ) (w : F → E_d) (x : F) :
    vectorDirichletDensity α w x = (α / 2) * ∑ l : Fin d, ‖∇ (fun y ↦ w y l) x‖ ^ 2 := by rfl
variable [MeasurableSpace F]
/-- Coupled multiphase area-constrained surface MBO minimizing-movement functional penalizing
mismatch between prescribed target volumes `A` and `consPhaseVolume Ω ε p w μ`. -/
def multiphaseMBOFunctional (Ω : Set F) (ε h α ρ : ℝ) (p : Fin K → E_d) (A : Fin K → ℝ)
    (wPrev w : F → E_d) (μ : Measure F := by volume_tac) : ℝ :=
  (∫ x in Ω, (mboFidelityDensity h w wPrev x + vectorDirichletDensity α w x) ∂μ) +
    areaPenaltyTerm ρ A (consPhaseVolume Ω ε p w μ)
/-- Definitional unfolding of `multiphaseMBOFunctional`. -/
theorem multiphaseMBOFunctional_def (Ω : Set F) (ε h α ρ : ℝ) (p : Fin K → E_d) (A : Fin K → ℝ)
    (wPrev w : F → E_d) (μ : Measure F) : multiphaseMBOFunctional Ω ε h α ρ p A wPrev w μ =
      (∫ x in Ω, (mboFidelityDensity h w wPrev x + vectorDirichletDensity α w x) ∂μ) +
        areaPenaltyTerm ρ A (consPhaseVolume Ω ε p w μ) := by rfl
/-- Coupled multiphase area-constrained surface HMBO minimizing-movement functional penalizing
mismatch between prescribed target volumes `A` and `consPhaseVolume Ω ε p w μ`. -/
def multiphaseHMBOFunctional (Ω : Set F) (ε h α ρ : ℝ) (p : Fin K → E_d) (A : Fin K → ℝ)
    (wPrev wPrev2 w : F → E_d) (μ : Measure F := by volume_tac) : ℝ :=
  (∫ x in Ω, (hmboFidelityDensity h w wPrev wPrev2 x + vectorDirichletDensity α w x) ∂μ) +
    areaPenaltyTerm ρ A (consPhaseVolume Ω ε p w μ)
/-- Definitional unfolding of `multiphaseHMBOFunctional`. -/
theorem multiphaseHMBOFunctional_def (Ω : Set F) (ε h α ρ : ℝ) (p : Fin K → E_d) (A : Fin K → ℝ)
    (wPrev wPrev2 w : F → E_d) (μ : Measure F) :
    multiphaseHMBOFunctional Ω ε h α ρ p A wPrev wPrev2 w μ =
      (∫ x in Ω, (hmboFidelityDensity h w wPrev wPrev2 x + vectorDirichletDensity α w x) ∂μ) +
        areaPenaltyTerm ρ A (consPhaseVolume Ω ε p w μ) := by rfl
/-- At `ρ = 0`, `multiphaseMBOFunctional` splits into `d` scalar `flatHeatMMFunctional`s. -/
theorem multiphaseMBOFunctional_zero_penalty (Ω : Set F) (ε h α : ℝ) (p : Fin K → E_d)
    (A : Fin K → ℝ) (wPrev w : F → E_d) (μ : Measure F) (hint : ∀ l : Fin d, IntegrableOn
      (fun x ↦ (w x l - wPrev x l) ^ 2 / (2 * h) + α * ‖∇ (fun y ↦ w y l) x‖ ^ 2 / 2) Ω μ) :
    multiphaseMBOFunctional Ω ε h α 0 p A wPrev w μ =
      ∑ l : Fin d, flatHeatMMFunctional Ω h α (fun x ↦ wPrev x l) (fun x ↦ w x l) μ := by
  simp only [multiphaseMBOFunctional_def, areaPenaltyTerm_apply, zero_mul, add_zero,
    flatHeatMMFunctional_def]
  refine (congrArg (fun g ↦ ∫ x in Ω, g x ∂μ) (funext fun x ↦ ?_)).trans
    (integral_finsetSum Finset.univ fun l _ ↦ hint l)
  rw [mboFidelityDensity_apply, vectorDirichletDensity_apply, EuclideanSpace.norm_sq_eq,
    Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦
    (by simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring)
/-- At `ρ = 0`, `multiphaseHMBOFunctional` splits into `d` scalar `flatWaveMMFunctional`s. -/
theorem multiphaseHMBOFunctional_zero_penalty (Ω : Set F) (ε h α : ℝ) (p : Fin K → E_d)
    (A : Fin K → ℝ) (wPrev wPrev2 w : F → E_d) (μ : Measure F) (hint : ∀ l : Fin d,
      IntegrableOn (fun x ↦ (w x l - 2 * wPrev x l + wPrev2 x l) ^ 2 / (2 * h ^ 2) +
        α * ‖∇ (fun y ↦ w y l) x‖ ^ 2 / 2) Ω μ) :
    multiphaseHMBOFunctional Ω ε h α 0 p A wPrev wPrev2 w μ = ∑ l : Fin d,
      flatWaveMMFunctional Ω h α (fun x ↦ wPrev x l) (fun x ↦ wPrev2 x l) (fun x ↦ w x l) μ := by
  simp only [multiphaseHMBOFunctional_def, areaPenaltyTerm_apply, zero_mul, add_zero,
    flatWaveMMFunctional_def]
  refine (congrArg (fun g ↦ ∫ x in Ω, g x ∂μ) (funext fun x ↦ ?_)).trans
    (integral_finsetSum Finset.univ fun l _ ↦ hint l)
  rw [hmboFidelityDensity_apply, vectorDirichletDensity_apply, EuclideanSpace.norm_sq_eq,
    Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ (by
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs]; ring)
private lemma single_error_le_sqrt_of_sum_sq_le {A V : Fin K → ℝ} {B : ℝ}
    (hsum : ∑ i : Fin K, (A i - V i) ^ 2 ≤ B) (i : Fin K) :
    areaPreservationError (A i) (V i) ≤ Real.sqrt B := by
  rw [areaPreservationError_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun j ↦ (A j - V j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum)
private lemma tendsto_sqrt_inv_mul_zero (C : ℝ) :
    Tendsto (fun ρ : ℝ ↦ Real.sqrt ((1 / ρ) * C)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun ρ : ℝ ↦ (1 / ρ) * C) atTop (𝓝 0) := by
    simpa only [id_eq, zero_mul] using (tendsto_const_nhds.div_atTop tendsto_id).mul_const C
  simpa only [Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
/-- For `A = consPhaseVolume Ω ε p z₀Ext μ` and any candidate `wStar` improving upon `z₀Ext` in
`multiphaseMBOFunctional` (`0 < h`, `0 ≤ α`, `0 < ρ`), the squared phase-volume mismatch is at
most `(1 / ρ) * ∫ x in Ω, vectorDirichletDensity α z₀Ext x ∂μ`, bounding every per-phase
`areaPreservationError` by `O(1 / √ρ)`. -/
theorem mbo_areaPreservationError_le_of_minimizer (Ω : Set F) (ε : ℝ) {h α ρ : ℝ} (hh : 0 < h)
    (hα : 0 ≤ α) (hρ : 0 < ρ) (p : Fin K → E_d) (z₀Ext wStar : F → E_d) (μ : Measure F)
    (hmin : multiphaseMBOFunctional Ω ε h α ρ p (consPhaseVolume Ω ε p z₀Ext μ) z₀Ext wStar μ ≤
      multiphaseMBOFunctional Ω ε h α ρ p (consPhaseVolume Ω ε p z₀Ext μ) z₀Ext z₀Ext μ) :
    ∑ i : Fin K, (consPhaseVolume Ω ε p z₀Ext μ i - consPhaseVolume Ω ε p wStar μ i) ^ 2 ≤
      (1 / ρ) * ∫ x in Ω, vectorDirichletDensity α z₀Ext x ∂μ ∧
    ∀ i : Fin K,
      areaPreservationError (consPhaseVolume Ω ε p z₀Ext μ i) (consPhaseVolume Ω ε p wStar μ i) ≤
        Real.sqrt ((1 / ρ) * ∫ x in Ω, vectorDirichletDensity α z₀Ext x ∂μ) := by
  simp only [multiphaseMBOFunctional_def, mboFidelityDensity_apply, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add, areaPenaltyTerm_apply,
    Finset.sum_const_zero, mul_zero, add_zero] at hmin
  have hnn : 0 ≤ ∫ x in Ω, (‖wStar x - z₀Ext x‖ ^ 2 / (2 * h) +
      vectorDirichletDensity α wStar x) ∂μ := integral_nonneg fun x ↦ by
    rw [vectorDirichletDensity_apply]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hsum : ∑ i : Fin K,
      (consPhaseVolume Ω ε p z₀Ext μ i - consPhaseVolume Ω ε p wStar μ i) ^ 2 ≤
        (1 / ρ) * ∫ x in Ω, vectorDirichletDensity α z₀Ext x ∂μ := by
    simpa only [one_div, inv_mul_cancel_left₀ hρ.ne'] using mul_le_mul_of_nonneg_left
      (by linarith : ρ * ∑ i : Fin K, _ ≤ _) (one_div_nonneg.mpr hρ.le)
  exact ⟨hsum, single_error_le_sqrt_of_sum_sq_le hsum⟩
/-- As `ρ → ∞`, the `O(1 / √ρ)` Dirichlet upper bound and every per-phase `areaPreservationError`
of `multiphaseMBOFunctional` minimizers converge to `0`. -/
theorem tendsto_mbo_areaPreservationError_zero (Ω : Set F) (ε : ℝ) {h α : ℝ} (hh : 0 < h)
    (hα : 0 ≤ α) (p : Fin K → E_d) (z₀Ext : F → E_d) (wStar : ℝ → F → E_d) (μ : Measure F)
    (hmin : ∀ {ρ : ℝ}, 0 < ρ →
      multiphaseMBOFunctional Ω ε h α ρ p (consPhaseVolume Ω ε p z₀Ext μ) z₀Ext (wStar ρ) μ ≤
        multiphaseMBOFunctional Ω ε h α ρ p (consPhaseVolume Ω ε p z₀Ext μ) z₀Ext z₀Ext μ) :
    Tendsto (fun ρ : ℝ ↦ Real.sqrt ((1 / ρ) * ∫ x in Ω, vectorDirichletDensity α z₀Ext x ∂μ))
      atTop (𝓝 0) ∧
    ∀ i : Fin K, Tendsto (fun ρ : ℝ ↦
      areaPreservationError (consPhaseVolume Ω ε p z₀Ext μ i)
        (consPhaseVolume Ω ε p (wStar ρ) μ i)) atTop (𝓝 0) := by
  have hbnd := tendsto_sqrt_inv_mul_zero (∫ x in Ω, vectorDirichletDensity α z₀Ext x ∂μ)
  refine ⟨hbnd, fun i ↦ squeeze_zero'
    (Eventually.of_forall fun _ ↦ areaPreservationError_nonneg _ _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦
      (mbo_areaPreservationError_le_of_minimizer Ω ε hh hα hρ p z₀Ext (wStar ρ) μ (hmin hρ)).2 i)
    hbnd⟩
/-- For `A = consPhaseVolume Ω ε p z₀Ext μ`, extrapolated initial wave field
`w₀ = hmboInitialWaveField z₁Ext z₀Ext`, and any candidate `wStar` improving upon `z₀Ext` in
`multiphaseHMBOFunctional` (`0 < h`, `0 ≤ α`, `0 < ρ`), the squared phase-volume mismatch and
every per-phase `areaPreservationError` satisfy an explicit `O(1 / √ρ)` bound. -/
theorem hmbo_areaPreservationError_le_of_minimizer (Ω : Set F) (ε : ℝ) {h α ρ : ℝ} (hh : 0 < h)
    (hα : 0 ≤ α) (hρ : 0 < ρ) (p : Fin K → E_d) (z₀Ext z₁Ext wStar : F → E_d) (μ : Measure F)
    (hmin : multiphaseHMBOFunctional Ω ε h α ρ p (consPhaseVolume Ω ε p z₀Ext μ)
        (hmboInitialWaveField z₁Ext z₀Ext) (hmboInitialWaveField z₁Ext z₀Ext) wStar μ ≤
      multiphaseHMBOFunctional Ω ε h α ρ p (consPhaseVolume Ω ε p z₀Ext μ)
        (hmboInitialWaveField z₁Ext z₀Ext) (hmboInitialWaveField z₁Ext z₀Ext) z₀Ext μ) :
    ∑ i : Fin K, (consPhaseVolume Ω ε p z₀Ext μ i - consPhaseVolume Ω ε p wStar μ i) ^ 2 ≤
      (1 / ρ) * ∫ x in Ω,
        (hmboFidelityDensity h z₀Ext (hmboInitialWaveField z₁Ext z₀Ext)
          (hmboInitialWaveField z₁Ext z₀Ext) x + vectorDirichletDensity α z₀Ext x) ∂μ ∧
    ∀ i : Fin K,
      areaPreservationError (consPhaseVolume Ω ε p z₀Ext μ i) (consPhaseVolume Ω ε p wStar μ i) ≤
        Real.sqrt ((1 / ρ) * ∫ x in Ω,
          (hmboFidelityDensity h z₀Ext (hmboInitialWaveField z₁Ext z₀Ext)
            (hmboInitialWaveField z₁Ext z₀Ext) x + vectorDirichletDensity α z₀Ext x) ∂μ) := by
  let w₀ := hmboInitialWaveField z₁Ext z₀Ext
  change multiphaseHMBOFunctional Ω ε h α ρ p (consPhaseVolume Ω ε p z₀Ext μ) w₀ w₀ wStar μ ≤
    multiphaseHMBOFunctional Ω ε h α ρ p (consPhaseVolume Ω ε p z₀Ext μ) w₀ w₀ z₀Ext μ at hmin
  simp only [multiphaseHMBOFunctional_def, areaPenaltyTerm_apply, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero,
    add_zero] at hmin
  have hnn : 0 ≤ ∫ x in Ω, (hmboFidelityDensity h wStar w₀ w₀ x +
      vectorDirichletDensity α wStar x) ∂μ := integral_nonneg fun x ↦ by
    rw [hmboFidelityDensity_apply, vectorDirichletDensity_apply]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hsum : ∑ i : Fin K,
      (consPhaseVolume Ω ε p z₀Ext μ i - consPhaseVolume Ω ε p wStar μ i) ^ 2 ≤
        (1 / ρ) * ∫ x in Ω, (hmboFidelityDensity h z₀Ext w₀ w₀ x +
          vectorDirichletDensity α z₀Ext x) ∂μ := by
    simpa only [one_div, inv_mul_cancel_left₀ hρ.ne'] using mul_le_mul_of_nonneg_left
      (by linarith : ρ * ∑ i : Fin K, _ ≤ _) (one_div_nonneg.mpr hρ.le)
  exact ⟨hsum, single_error_le_sqrt_of_sum_sq_le hsum⟩
/-- As `ρ → ∞`, the `O(1 / √ρ)` wave-energy upper bound and every per-phase
`areaPreservationError` of `multiphaseHMBOFunctional` minimizers converge to `0`. -/
theorem tendsto_hmbo_areaPreservationError_zero (Ω : Set F) (ε : ℝ) {h α : ℝ} (hh : 0 < h)
    (hα : 0 ≤ α) (p : Fin K → E_d) (z₀Ext z₁Ext : F → E_d) (wStar : ℝ → F → E_d) (μ : Measure F)
    (hmin : ∀ {ρ : ℝ}, 0 < ρ →
      multiphaseHMBOFunctional Ω ε h α ρ p (consPhaseVolume Ω ε p z₀Ext μ)
        (hmboInitialWaveField z₁Ext z₀Ext) (hmboInitialWaveField z₁Ext z₀Ext) (wStar ρ) μ ≤
      multiphaseHMBOFunctional Ω ε h α ρ p (consPhaseVolume Ω ε p z₀Ext μ)
        (hmboInitialWaveField z₁Ext z₀Ext) (hmboInitialWaveField z₁Ext z₀Ext) z₀Ext μ) :
    Tendsto (fun ρ : ℝ ↦ Real.sqrt ((1 / ρ) * ∫ x in Ω,
      (hmboFidelityDensity h z₀Ext (hmboInitialWaveField z₁Ext z₀Ext)
        (hmboInitialWaveField z₁Ext z₀Ext) x + vectorDirichletDensity α z₀Ext x) ∂μ))
      atTop (𝓝 0) ∧
    ∀ i : Fin K, Tendsto (fun ρ : ℝ ↦
      areaPreservationError (consPhaseVolume Ω ε p z₀Ext μ i)
        (consPhaseVolume Ω ε p (wStar ρ) μ i)) atTop (𝓝 0) := by
  have hbnd := tendsto_sqrt_inv_mul_zero (∫ x in Ω,
    (hmboFidelityDensity h z₀Ext (hmboInitialWaveField z₁Ext z₀Ext)
      (hmboInitialWaveField z₁Ext z₀Ext) x + vectorDirichletDensity α z₀Ext x) ∂μ)
  refine ⟨hbnd, fun i ↦ squeeze_zero'
    (Eventually.of_forall fun _ ↦ areaPreservationError_nonneg _ _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦ (hmbo_areaPreservationError_le_of_minimizer
      Ω ε hh hα hρ p z₀Ext z₁Ext (wStar ρ) μ (hmin hρ)).2 i) hbnd⟩
end VectorFunctionals
end MultiphaseFunctionals
/-! ### Tubular volume-to-surface-area theorem on `S² ⊂ ℝ³` -/
section TubularVolumeToSphereArea
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- Normal tubular extension of `Q ⊆ S²` inside the continuous narrow band of radius `lam`. -/
def sphereTubularExtension (p₀ : S₂) (lam : ℝ) (Q : Set S₂) : Set E₃ :=
  {x ∈ continuousBand Set.univ (sphereClosestPoint p₀) lam | sphereClosestPointSub p₀ x ∈ Q}
/-- Definitional unfolding of `sphereTubularExtension`. -/
theorem sphereTubularExtension_def (p₀ : S₂) (lam : ℝ) (Q : Set S₂) :
    sphereTubularExtension p₀ lam Q =
      {x ∈ continuousBand Set.univ (sphereClosestPoint p₀) lam |
        sphereClosestPointSub p₀ x ∈ Q} := by rfl
/-- Membership characterization for `sphereTubularExtension`. -/
@[simp] theorem mem_sphereTubularExtension {p₀ : S₂} {lam : ℝ} {Q : Set S₂} {x : E₃} :
    x ∈ sphereTubularExtension p₀ lam Q ↔
      ‖x - sphereClosestPoint p₀ x‖ ≤ lam ∧ sphereClosestPointSub p₀ x ∈ Q := by
  simp [sphereTubularExtension_def]
private lemma measurableSet_tubular (p₀ : S₂) {lam : ℝ} (hlam1 : lam < 1) {Q : Set S₂}
    (hQ : MeasurableSet Q) : MeasurableSet (sphereTubularExtension p₀ lam Q) := by
  let g : ({0}ᶜ : Set E₃) → S₂ := fun y ↦ sphereClosestPointSub p₀ (y : E₃)
  have hg_cont : Continuous g := Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
    (show (Subtype.val : S₂ → E₃) ∘ g = fun y : ({0}ᶜ : Set E₃) ↦ ‖(y : E₃)‖⁻¹ • (y : E₃) by
      ext y : 1; dsimp [g]; rw [sphereClosestPointSub_of_ne_zero p₀ y.2])
      ▸ (continuous_subtype_val.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr y.2).smul
        continuous_subtype_val
  have heq_set : sphereTubularExtension p₀ lam Q =
      {x : E₃ | |‖x‖ - 1| ≤ lam} ∩ (Subtype.val '' (g ⁻¹' Q)) := by
    ext x; rw [mem_sphereTubularExtension, norm_sub_sphereClosestPoint]; constructor
    · exact fun ⟨hb, hq⟩ ↦
        ⟨hb, ⟨⟨x, fun h0 ↦ by rw [h0] at hb; norm_num at hb; linarith⟩, hq, rfl⟩⟩
    · rintro ⟨hb, ⟨_, hq, rfl⟩⟩; exact ⟨hb, hq⟩
  exact heq_set ▸ ((isClosed_Iic.preimage
    ((continuous_norm.sub continuous_const).abs)).measurableSet).inter
    ((MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E₃)).compl)
      |>.measurableSet_image.mpr (hg_cont.measurable hQ))
private lemma ray_mem_tubular_iff (p₀ u : S₂) {lam r : ℝ} (hr : 0 < r) {Q : Set S₂} :
    r • (u : E₃) ∈ sphereTubularExtension p₀ lam Q ↔ u ∈ Q ∧ r ∈ Icc (1 - lam) (1 + lam) := by
  have hu1 : ‖(u : E₃)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hru0 : r • (u : E₃) ≠ 0 := smul_ne_zero hr.ne' fun h0 ↦ by simp [h0] at hu1
  have hnorm : ‖r • (u : E₃)‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hu1, mul_one]
  have hsub : sphereClosestPointSub p₀ (r • (u : E₃)) = u := Subtype.ext (by
    rw [sphereClosestPointSub_of_ne_zero p₀ hru0]; dsimp only
    rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul])
  rw [mem_sphereTubularExtension, norm_sub_sphereClosestPoint, hnorm, hsub, abs_sub_le_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, hq⟩ ↦ ⟨hq, ⟨by linarith, by linarith⟩⟩,
    fun ⟨hq, ⟨h1, h2⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, hq⟩⟩
/-- Exact tubular volume `(2 * lam + (2 / 3) * lam ^ 3) * volume.toSphere.real Q` on `S² ⊂ ℝ³`. -/
theorem volumeReal_sphereTubularExtension (p₀ : S₂) {lam : ℝ} (hlam : lam ∈ Ioo 0 1) {Q : Set S₂}
    (hQ : MeasurableSet Q) : volume.real (sphereTubularExtension p₀ lam Q) =
      (2 * lam + (2 / 3) * lam ^ 3) * volume.toSphere.real Q := by
  set R := sphereTubularExtension p₀ lam Q; have hR := measurableSet_tubular p₀ hlam.2 hQ
  have hsub_ioi : Icc (1 - lam) (1 + lam) ⊆ Ioi 0 := fun _ h ↦ (sub_pos.mpr hlam.2).trans_le h.1
  have hrad_lint : ∫⁻ r in Icc (1 - lam) (1 + lam), ENNReal.ofReal (r ^ 2) =
      ENNReal.ofReal (2 * lam + (2 / 3) * lam ^ 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((continuous_pow 2).continuousOn.integrableOn_Icc)
      (ae_of_all _ fun _ ↦ sq_nonneg _), MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hlam.1] : 1 - lam ≤ 1 + lam),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring))
        ((continuous_pow 2).intervalIntegrable _ _)]; exact congrArg ENNReal.ofReal (by ring)
  have hinner : ∀ u : S₂,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * R.indicator 1 (r • (u : E₃))) =
        Q.indicator (fun _ ↦ ENNReal.ofReal (2 * lam + (2 / 3) * lam ^ 3)) u := fun u ↦ by
    by_cases hu : u ∈ Q
    · rw [indicator_of_mem hu, ← hrad_lint, setLIntegral_congr_fun measurableSet_Ioi
        (g := (Icc (1 - lam) (1 + lam)).indicator fun s ↦ ENNReal.ofReal (s ^ 2)) fun r hr ↦ by
          by_cases hm : r ∈ Icc (1 - lam) (1 + lam)
          · rw [indicator_of_mem ((ray_mem_tubular_iff p₀ u hr).mpr ⟨hu, hm⟩),
              indicator_of_mem hm, Pi.one_apply, mul_one]
          · rw [indicator_of_notMem fun h ↦ hm ((ray_mem_tubular_iff p₀ u hr).mp h).2,
              indicator_of_notMem hm, mul_zero],
        lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left hsub_ioi]
    · rw [indicator_of_notMem hu, setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)
        fun r (hr : 0 < r) ↦ by
          rw [indicator_of_notMem fun hm ↦ hu ((ray_mem_tubular_iff p₀ u hr).mp hm).1, mul_zero]]
      simp
  rw [measureReal_def, measureReal_def, ← lintegral_indicator_one hR,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume)
      (measurable_one.indicator hR), finrank_euclideanSpace_fin, show 3 - 1 = 2 from rfl,
    lintegral_congr hinner, lintegral_indicator hQ, setLIntegral_const, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity [hlam.1])]
/-- Cubic error identity `(2 / 3) * volume.toSphere.real Q * lam ^ 3` on `S²`. -/
theorem abs_volumeReal_sphereTubularExtension_sub_two_mul (p₀ : S₂) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {Q : Set S₂} (hQ : MeasurableSet Q) :
    |volume.real (sphereTubularExtension p₀ lam Q) - 2 * volume.toSphere.real Q * lam| =
      (2 / 3) * volume.toSphere.real Q * lam ^ 3 := by
  rw [volumeReal_sphereTubularExtension p₀ hlam hQ,
    show (2 * lam + (2 / 3) * lam ^ 3) * volume.toSphere.real Q -
      2 * volume.toSphere.real Q * lam = (2 / 3) * volume.toSphere.real Q * lam ^ 3 by ring]
  exact abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg)
    (pow_nonneg hlam.1.le 3))
/-- Small-bandwidth limit `volume.real (sphereTubularExtension p₀ lam Q) / (2 * lam) → A`. -/
theorem tendsto_volumeReal_sphereTubularExtension_div_two_mul (p₀ : S₂) {Q : Set S₂}
    (hQ : MeasurableSet Q) : Tendsto (fun lam ↦
      volume.real (sphereTubularExtension p₀ lam Q) / (2 * lam))
      (𝓝[>] 0) (𝓝 (volume.toSphere.real Q)) := by
  have h0 : Continuous fun x : ℝ ↦ (1 + (1 / 3) * x ^ 2) * volume.toSphere.real Q := by fun_prop
  have h0' : Tendsto (fun lam : ℝ ↦ (1 + (1 / 3) * lam ^ 2) * volume.toSphere.real Q)
      (𝓝[>] 0) (𝓝 (volume.toSphere.real Q)) := by
    simpa using (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine h0'.congr' ?_; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with lam hlam
  rw [volumeReal_sphereTubularExtension p₀ hlam hQ]; field_simp [hlam.1.ne']
/-- Narrow-band width check for `d = 3`, `p = 3`, `dx = 0.05`: `|λ - 0.2| < 0.007`. -/
theorem cpmBandwidth_three_three_zero_point_zero_five :
    cpmBandwidth 3 3 (0.05 : ℝ) = Real.sqrt 17 * 0.05 ∧
      |cpmBandwidth 3 3 (0.05 : ℝ) - 0.2| < 0.007 := by
  rw [cpmBandwidth_three_three]; refine ⟨rfl, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (4 : ℝ) ^ 2 < 17)]
  · linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (17 : ℝ) < 4.14 ^ 2)]
end TubularVolumeToSphereArea
end Papers.arxiv_2409_03139
