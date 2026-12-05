module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import PaperLib.Analysis.Fourier.IdempotentMeasure.BohrCompactification
public import PaperLib.Analysis.TranslationalTiling.CosetRingStructure
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2411_07190.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Order.Disjointed

/-!
# Meyer's Quasicrystal Theorem and Arithmetic-Progression Decomposition

Under standard Lean axioms, this module formalizes Meyer's theorem on quasicrystals and
Rosenthal's arithmetic-progression decomposition for locally finite sets in the coset ring of `ℝ`,
as used in S. Yu. Favorov, *Application of Meyer's theorem on quasicrystals to exponential
polynomials and Dirichlet series* (`arXiv:2411.07190`):

1. **Fourier measures of linear growth**:
   `HasFourierMeasureLinearGrowth`.
2. **Meyer's theorem on quasicrystals**:
   `meyer_quasicrystal_mem_addCosetRing` proves that if `c : ℝ → ℂ` is supported on a locally
   finite set `Λ ⊆ ℝ` (`ProbabilityTheory.IsLocallyFiniteSet Λ`), takes only finitely many values,
   and has a tempered Fourier transform represented by `u · ρ` with `‖u ξ‖ ≤ 1` and
   `ρ.real (-r, r) ≤ A * (r + 1)`, then every nonzero level set `{t : ℝ | c t = s}` belongs to
   `AddSubgroup.cosetRing ℝ`.
3. **Rosenthal's arithmetic-progression decomposition**:
   `meyer_quasicrystal_arithProg_decomp` proves that every nonzero level set `{t : ℝ | c t = s}`
   agrees up to a finite symmetric difference with a finite union of pairwise distinct two-sided
   arithmetic progressions `MeasureTheory.arithProgSet (a m) (b m)` (`0 < a m`) any two of which
   intersect in at most one point.

## Main declarations

* `Papers.arxiv_2411_07190.HasFourierMeasureLinearGrowth`,
  `Papers.arxiv_2411_07190.hasFourierMeasureLinearGrowth_def`,
  `Papers.arxiv_2411_07190.hasFourierMeasureLinearGrowth_iff`
* `Papers.arxiv_2411_07190.meyer_quasicrystal_mem_addCosetRing`,
  `Papers.arxiv_2411_07190.meyer_quasicrystal_support_mem_addCosetRing`
* `Papers.arxiv_2411_07190.meyer_quasicrystal_arithProg_decomp`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* Meyer's theorem (lines 255–262): `meyer_quasicrystal_mem_addCosetRing`,
  `meyer_quasicrystal_support_mem_addCosetRing`
* Rosenthal's arithmetic-progression decomposition (`\label{p}`, lines 263–270):
  `meyer_quasicrystal_arithProg_decomp`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped FourierTransform Pointwise SchwartzMap

namespace Papers.arxiv_2411_07190

/-! ### 1. Fourier Measures of Linear Growth -/

/-- A complex weight function `c : ℝ → ℂ` supported on `Λ ⊆ ℝ` has a tempered Fourier transform
given by a locally finite measure of linear growth if there exist a locally finite measure `ρ`
on `ℝ`, a bounded function `u : ℝ → ℂ` (`‖u ξ‖ ≤ 1`), and `A ≥ 0` with
`ρ.real (-r, r) ≤ A * (r + 1)` for all `r > 0` such that
`∑' x : Λ, c x * (𝓕 φ) x = ∫ ξ, φ ξ * u ξ ∂ρ` for every Schwartz function `φ : 𝓢(ℝ, ℂ)`. -/
def HasFourierMeasureLinearGrowth (Λ : Set ℝ) (c : ℝ → ℂ) : Prop :=
  ∃ (ρ : MeasureTheory.Measure ℝ) (_ : MeasureTheory.IsLocallyFiniteMeasure ρ)
      (u : ℝ → ℂ) (A : ℝ),
    0 ≤ A ∧ (∀ ξ : ℝ, ‖u ξ‖ ≤ 1) ∧
    (∀ r : ℝ, 0 < r → ρ.real (Set.Ioo (-r) r) ≤ A * (r + 1)) ∧
    ∀ φ : 𝓢(ℝ, ℂ),
      Summable (fun x : Λ ↦ c x * (𝓕 (φ : ℝ → ℂ)) x) ∧
      (∑' x : Λ, c x * (𝓕 (φ : ℝ → ℂ)) x) = ∫ ξ : ℝ, φ ξ * u ξ ∂ρ

/-- Definitional unfolding of `HasFourierMeasureLinearGrowth`. -/
theorem hasFourierMeasureLinearGrowth_def (Λ : Set ℝ) (c : ℝ → ℂ) :
    HasFourierMeasureLinearGrowth Λ c =
      ∃ (ρ : MeasureTheory.Measure ℝ) (_ : MeasureTheory.IsLocallyFiniteMeasure ρ)
          (u : ℝ → ℂ) (A : ℝ),
        0 ≤ A ∧ (∀ ξ : ℝ, ‖u ξ‖ ≤ 1) ∧
        (∀ r : ℝ, 0 < r → ρ.real (Set.Ioo (-r) r) ≤ A * (r + 1)) ∧
        ∀ φ : 𝓢(ℝ, ℂ),
          Summable (fun x : Λ ↦ c x * (𝓕 (φ : ℝ → ℂ)) x) ∧
          (∑' x : Λ, c x * (𝓕 (φ : ℝ → ℂ)) x) = ∫ ξ : ℝ, φ ξ * u ξ ∂ρ :=
  rfl

/-- Characterization of `HasFourierMeasureLinearGrowth`. -/
@[simp, grind =]
theorem hasFourierMeasureLinearGrowth_iff {Λ : Set ℝ} {c : ℝ → ℂ} :
    HasFourierMeasureLinearGrowth Λ c ↔
      ∃ (ρ : MeasureTheory.Measure ℝ) (_ : MeasureTheory.IsLocallyFiniteMeasure ρ)
          (u : ℝ → ℂ) (A : ℝ),
        0 ≤ A ∧ (∀ ξ : ℝ, ‖u ξ‖ ≤ 1) ∧
        (∀ r : ℝ, 0 < r → ρ.real (Set.Ioo (-r) r) ≤ A * (r + 1)) ∧
        ∀ φ : 𝓢(ℝ, ℂ),
          Summable (fun x : Λ ↦ c x * (𝓕 (φ : ℝ → ℂ)) x) ∧
          (∑' x : Λ, c x * (𝓕 (φ : ℝ → ℂ)) x) = ∫ ξ : ℝ, φ ξ * u ξ ∂ρ :=
  Iff.rfl

/-! ### 2. Smooth Bump Rescalings and Uniform Trigonometric-Polynomial Bounds -/

private def stdBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def stdBumpSchwartz : 𝓢(ℝ, ℂ) :=
  (stdBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp stdBump.contDiff)

private lemma stdBumpSchwartz_apply (x : ℝ) : stdBumpSchwartz x = (stdBump x : ℂ) :=
  rfl

private lemma stdBump_zero : stdBump 0 = 1 :=
  stdBump.one_of_mem_closedBall (by simp [stdBump])

private lemma stdBump_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : stdBump x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support stdBump := Function.mem_support.mpr hne
  rw [stdBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  exact not_lt_of_ge hx hmem

private def rescaledBumpSchwartz {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x : ℝ ↦ (t - x) / ε)
    (by
      simpa only [div_eq_mul_inv] using
        (by fun_prop : (fun x : ℝ ↦ (t - x) * ε⁻¹).HasTemperateGrowth))
    (AntilipschitzWith.of_le_mul_dist (K := ⟨ε, hε.le⟩) fun x y ↦ by
      have hsub_div : (t - x) / ε - (t - y) / ε = (y - x) / ε := by
        rw [sub_div, sub_div]
        ring
      rw [Real.dist_eq, Real.dist_eq, hsub_div, abs_div, abs_sub_comm, abs_of_pos hε]
      exact (mul_div_cancel₀ _ hε.ne').symm.le)
    stdBumpSchwartz

private lemma rescaledBumpSchwartz_apply {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    rescaledBumpSchwartz hε t x = (stdBump ((t - x) / ε) : ℂ) :=
  rfl

private lemma fourierInv_rescaledBumpSchwartz_apply {ε : ℝ} (hε : 0 < ε) (t ξ : ℝ) :
    ((𝓕⁻ (rescaledBumpSchwartz hε t) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ =
      (ε : ℂ) * (Real.fourierChar (ξ * t) : ℂ) * (𝓕 stdBumpSchwartz) (ε * ξ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hsub : (∫ x : ℝ, Real.fourierChar (inner ℝ x ξ) • rescaledBumpSchwartz hε t x) =
      ∫ x : ℝ, Real.fourierChar ((t - x) * ξ) • stdBumpSchwartz (x / ε) := by
    have h1 := MeasureTheory.integral_sub_left_eq_self
      (fun x : ℝ ↦ Real.fourierChar ((t - x) * ξ) • stdBumpSchwartz (x / ε)) volume t
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h1
    rw [RCLike.inner_apply, conj_trivial, mul_comm ξ x, rescaledBumpSchwartz_apply,
      stdBumpSchwartz_apply, sub_sub_cancel]
  rw [hsub]
  have hdiv : (∫ x : ℝ, Real.fourierChar ((t - x) * ξ) • stdBumpSchwartz (x / ε)) =
      ε • ∫ y : ℝ, Real.fourierChar ((t - ε * y) * ξ) • stdBumpSchwartz y := by
    have h2 := MeasureTheory.Measure.integral_comp_div
      (fun y : ℝ ↦ Real.fourierChar ((t - ε * y) * ξ) • stdBumpSchwartz y) ε
    simpa only [mul_div_cancel₀ _ hε.ne', abs_of_pos hε] using h2
  rw [hdiv, Complex.real_smul, SchwartzMap.fourier_coe, Real.fourier_eq, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have harg : (t - ε * y) * ξ = ξ * t + -(inner ℝ y (ε * ξ)) := by
    rw [RCLike.inner_apply, conj_trivial]
    ring
  change (Real.fourierChar ((t - ε * y) * ξ) : ℂ) * stdBumpSchwartz y =
    (Real.fourierChar (ξ * t) : ℂ) *
      ((Real.fourierChar (-(inner ℝ y (ε * ξ))) : ℂ) * stdBumpSchwartz y)
  rw [harg, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]

private lemma lintegral_fourier_stdBump_bound
    {ρ : MeasureTheory.Measure ℝ} [MeasureTheory.IsLocallyFiniteMeasure ρ]
    {A : ℝ} (hA : 0 ≤ A) (hρ : ∀ r : ℝ, 0 < r → ρ.real (Set.Ioo (-r) r) ≤ A * (r + 1)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ENNReal.ofReal ε * ∫⁻ ξ : ℝ, ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ ∂ρ ≤ ENNReal.ofReal M₀ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := (𝓕 stdBumpSchwartz).decay 0 0
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := (𝓕 stdBumpSchwartz).decay 3 0
  have hC₀' : ∀ y : ℝ, ‖(𝓕 stdBumpSchwartz) y‖ ≤ C₀ := fun y ↦ by
    simpa [norm_iteratedFDeriv_zero] using hC₀ y
  have hC₃' : ∀ y : ℝ, |y| ^ 3 * ‖(𝓕 stdBumpSchwartz) y‖ ≤ C₃ := fun y ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC₃ y
  let S_p : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  have hsum_p : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
    have h0 := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [Nat.cast_add_one] using h0
  refine ⟨16 * A * (C₀ + C₃) * S_p,
    mul_nonneg (by positivity) (tsum_nonneg fun k ↦ by positivity), fun ε hε hε1 ↦ ?_⟩
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioo (-((k : ℝ) + 1) / ε) (((k : ℝ) + 1) / ε)
  have hI_mono : Monotone I := fun m n hmn ↦ by
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact Set.Ioo_subset_Ioo (div_le_div_of_nonneg_right (by linarith) hε.le)
      (div_le_div_of_nonneg_right (by linarith) hε.le)
  have hI_union : (⋃ k : ℕ, I k) = Set.univ := by
    refine Set.eq_univ_of_forall fun ξ ↦ Set.mem_iUnion.mpr ⟨⌊|ξ| * ε⌋₊, ?_⟩
    have hlt : |ξ| * ε < (⌊|ξ| * ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs : |ξ| < ((⌊|ξ| * ε⌋₊ : ℝ) + 1) / ε := (lt_div_iff₀ hε).mpr hlt
    rw [abs_lt] at habs
    exact ⟨by linarith [neg_div ε ((⌊|ξ| * ε⌋₊ : ℝ) + 1)], habs.2⟩
  let D : ℕ → Set ℝ := disjointed I
  have hD_meas : ∀ k : ℕ, MeasurableSet (D k) :=
    MeasurableSet.disjointed fun _ ↦ measurableSet_Ioo
  have hD_union : (⋃ k : ℕ, D k) = Set.univ := iUnion_disjointed.trans hI_union
  have hstep : ∀ k : ℕ,
      ENNReal.ofReal ε * ∫⁻ ξ in D k, ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ ∂ρ ≤
        ENNReal.ofReal (16 * A * (C₀ + C₃) * (1 / ((k : ℝ) + 1) ^ 2)) := by
    intro k
    have hpt : ∀ ξ ∈ D k,
        ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ ≤ 8 * (C₀ + C₃) / ((k : ℝ) + 1) ^ 3 := by
      intro ξ hξ
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_add, one_pow, div_one]
        exact (hC₀' _).trans (by linarith)
      | succ m =>
        have hnot : ξ ∉ I m := by
          change ξ ∈ disjointed I (Order.succ m) at hξ
          rw [disjointed_succ I (not_isMax m)] at hξ
          exact fun hIm ↦ hξ.2 (le_partialSups I m hIm)
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have habs_ge : ((m : ℝ) + 1) / ε ≤ |ξ| := by
          by_contra hlt; push Not at hlt
          rw [abs_lt] at hlt
          exact hnot ⟨by linarith [neg_div ε ((m : ℝ) + 1)], hlt.2⟩
        have heps_ge : (m : ℝ) + 1 ≤ |ε * ξ| := by
          rw [abs_mul, abs_of_pos hε]
          exact (div_le_iff₀' hε).mp habs_ge
        have hcube : ((m : ℝ) + 1) ^ 3 * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ ≤ C₃ :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm_pos.le heps_ge 3)
            (norm_nonneg _)).trans (hC₃' _)
        have hdiv1 : ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ ≤ C₃ / ((m : ℝ) + 1) ^ 3 :=
          (le_div_iff₀' (by positivity)).mpr hcube
        have hden_le : (((m + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ 8 * ((m : ℝ) + 1) ^ 3 := by
          rw [Nat.cast_add_one]; nlinarith [sq_nonneg ((m : ℝ) + 1)]
        calc ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ ≤ C₃ / ((m : ℝ) + 1) ^ 3 := hdiv1
          _ ≤ 8 * (C₀ + C₃) / (((m + 1 : ℕ) : ℝ) + 1) ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc C₃ * (((m + 1 : ℕ) : ℝ) + 1) ^ 3
                ≤ C₃ * (8 * ((m : ℝ) + 1) ^ 3) :=
                  mul_le_mul_of_nonneg_left hden_le hC₃_pos.le
              _ ≤ 8 * (C₀ + C₃) * ((m : ℝ) + 1) ^ 3 := by
                  have hnonneg : 0 ≤ 8 * C₀ * ((m : ℝ) + 1) ^ 3 := by positivity
                  linarith
    have hsub_Ik : D k ⊆ I k := disjointed_subset I k
    have hr_pos : 0 < ((k : ℝ) + 1) / ε := div_pos (by positivity) hε
    have hρ_Ik_lt : ρ (I k) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.Ioo_subset_Icc_self) measure_Icc_lt_top
    have hρ_Dk_real : ρ.real (D k) ≤ A * (2 * ((k : ℝ) + 1) / ε) := by
      have hmono : ρ.real (D k) ≤ ρ.real (I k) :=
        ENNReal.toReal_mono hρ_Ik_lt.ne (measure_mono hsub_Ik)
      have hIk_bd : ρ.real (I k) ≤ A * (((k : ℝ) + 1) / ε + 1) := by
        simpa only [I, neg_div] using hρ (((k : ℝ) + 1) / ε) hr_pos
      have h1_le : (1 : ℝ) ≤ ((k : ℝ) + 1) / ε := by
        rw [le_div_iff₀ hε]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2_le : ((k : ℝ) + 1) / ε + 1 ≤ 2 * ((k : ℝ) + 1) / ε := by
        have htwice : 2 * ((k : ℝ) + 1) / ε = ((k : ℝ) + 1) / ε + ((k : ℝ) + 1) / ε := by ring
        linarith
      exact hmono.trans (hIk_bd.trans (mul_le_mul_of_nonneg_left h2_le hA))
    have hρ_Dk_eq : ρ (D k) = ENNReal.ofReal (ρ.real (D k)) :=
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top hρ_Ik_lt.ne (measure_mono hsub_Ik))).symm
    have hlint_le : (∫⁻ ξ in D k, ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ ∂ρ) ≤
        ∫⁻ _ξ in D k, ENNReal.ofReal (8 * (C₀ + C₃) / ((k : ℝ) + 1) ^ 3) ∂ρ := by
      refine setLIntegral_mono' (hD_meas k) fun ξ hξ ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hpt ξ hξ)
    calc ENNReal.ofReal ε * ∫⁻ ξ in D k, ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ ∂ρ
        ≤ ENNReal.ofReal ε *
            ∫⁻ _ξ in D k, ENNReal.ofReal (8 * (C₀ + C₃) / ((k : ℝ) + 1) ^ 3) ∂ρ := by
          gcongr
      _ = ENNReal.ofReal ε *
            (ENNReal.ofReal (8 * (C₀ + C₃) / ((k : ℝ) + 1) ^ 3) * ρ (D k)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (ε * ((8 * (C₀ + C₃) / ((k : ℝ) + 1) ^ 3) * ρ.real (D k))) := by
          rw [hρ_Dk_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hε.le]
      _ ≤ ENNReal.ofReal (16 * A * (C₀ + C₃) * (1 / ((k : ℝ) + 1) ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ε * ((8 * (C₀ + C₃) / ((k : ℝ) + 1) ^ 3) * ρ.real (D k))
              ≤ ε * ((8 * (C₀ + C₃) / ((k : ℝ) + 1) ^ 3) * (A * (2 * ((k : ℝ) + 1) / ε))) := by
                gcongr
            _ = 16 * A * (C₀ + C₃) * (1 / ((k : ℝ) + 1) ^ 2) := by
                have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
                field_simp [hε.ne', hk_ne]
                ring
  have hdecomp : (∫⁻ ξ : ℝ, ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ ∂ρ) =
      ∑' k : ℕ, ∫⁻ ξ in D k, ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ ∂ρ := by
    rw [← setLIntegral_univ, ← hD_union, lintegral_iUnion hD_meas (disjoint_disjointed I)]
  calc ENNReal.ofReal ε * ∫⁻ ξ : ℝ, ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ ∂ρ
      = ∑' k : ℕ, ENNReal.ofReal ε * ∫⁻ ξ in D k, ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ ∂ρ := by
        rw [hdecomp, ENNReal.tsum_mul_left]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (16 * A * (C₀ + C₃) * (1 / ((k : ℝ) + 1) ^ 2)) :=
        tsum_le_tsum hstep
    _ = ENNReal.ofReal (∑' k : ℕ, 16 * A * (C₀ + C₃) * (1 / ((k : ℝ) + 1) ^ 2)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hsum_p.mul_left _)]
    _ = ENNReal.ofReal (16 * A * (C₀ + C₃) * S_p) := by
        rw [tsum_mul_left]

private lemma exists_uniform_eberlein_bound
    {Λ : Set ℝ} {c : ℝ → ℂ} (hgrowth : HasFourierMeasureLinearGrowth Λ c) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ a : ℝ →₀ ℂ,
      ‖∑ t ∈ a.support, a t *
          ∑' x : Λ, c x * (stdBump ((t - (x : ℝ)) / ε) : ℂ)‖ ≤
        M₀ * ⨆ ξ : ℝ, ‖∑ t ∈ a.support, a t * (Real.fourierChar (ξ * t) : ℂ)‖ := by
  obtain ⟨ρ, hρ_lf, u, A, hA, hu, hρ_bd, hrep⟩ := hgrowth
  obtain ⟨M₀, hM₀, hlint⟩ := lintegral_fourier_stdBump_bound hA hρ_bd
  refine ⟨M₀, hM₀, fun {ε} hε hε1 a ↦ ?_⟩
  let S : ℝ := ⨆ ξ : ℝ, ‖∑ t ∈ a.support, a t * (Real.fourierChar (ξ * t) : ℂ)‖
  have hS_bdd : BddAbove (Set.range fun ξ : ℝ ↦
      ‖∑ t ∈ a.support, a t * (Real.fourierChar (ξ * t) : ℂ)‖) := by
    refine ⟨∑ t ∈ a.support, ‖a t‖, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hS_nonneg : 0 ≤ S :=
    (norm_nonneg _).trans (le_ciSup hS_bdd 0)
  have hF_eq : ∀ t : ℝ,
      (∑' x : Λ, c x * (stdBump ((t - (x : ℝ)) / ε) : ℂ)) =
        ∫ ξ : ℝ, ((𝓕⁻ (rescaledBumpSchwartz hε t) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ * u ξ ∂ρ := by
    intro t
    have hinv : (𝓕 ((𝓕⁻ (rescaledBumpSchwartz hε t) : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) =
        (rescaledBumpSchwartz hε t : ℝ → ℂ) := by
      rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    have h1 := (hrep (𝓕⁻ (rescaledBumpSchwartz hε t))).2
    rw [hinv] at h1
    simpa only [rescaledBumpSchwartz_apply] using h1
  let g₀ : ℝ → ℂ := fun ξ ↦ (ε : ℂ) * (𝓕 stdBumpSchwartz) (ε * ξ) * u ξ
  have h_all_eq : ∀ t : ℝ, ∀ ξ : ℝ,
      ((𝓕⁻ (rescaledBumpSchwartz hε t) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ * u ξ =
        (Real.fourierChar (ξ * t) : ℂ) * g₀ ξ := fun t ξ ↦ by
    rw [fourierInv_rescaledBumpSchwartz_apply]
    dsimp only [g₀]
    ring
  have hchar_cont : ∀ t : ℝ, Continuous fun ξ : ℝ ↦ (Real.fourierChar (ξ * t) : ℂ) := fun t ↦
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_id.mul continuous_const))
  by_cases hg₀_meas : AEStronglyMeasurable g₀ ρ
  · have hlint_eq : (∫⁻ ξ : ℝ, ‖ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖‖ₑ ∂ρ) =
        ENNReal.ofReal ε * ∫⁻ ξ : ℝ, ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ ∂ρ := by
      have hfn : (fun ξ : ℝ ↦ ‖ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖‖ₑ) =
          fun ξ : ℝ ↦ ENNReal.ofReal ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ := by
        ext ξ
        rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hε.le (norm_nonneg _)),
          ENNReal.ofReal_mul hε.le, ofReal_norm]
      rw [hfn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hbase_int : Integrable (fun ξ : ℝ ↦ ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖) ρ := by
      have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖) ρ :=
        (continuous_const.mul ((𝓕 stdBumpSchwartz).continuous.comp
          (continuous_const.mul continuous_id)).norm).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      change ∫⁻ ξ : ℝ, ‖ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖‖ₑ ∂ρ < ⊤
      rw [hlint_eq]
      exact lt_of_le_of_lt (hlint ε hε hε1) ENNReal.ofReal_lt_top
    have hg₀_norm : ∀ ξ : ℝ, ‖g₀ ξ‖ ≤ ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ := fun ξ ↦ by
      dsimp only [g₀]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact (mul_le_mul_of_nonneg_left (hu ξ) (by positivity)).trans_eq (mul_one _)
    have hint_t : ∀ t : ℝ,
        Integrable (fun ξ : ℝ ↦ a t * (((𝓕⁻ (rescaledBumpSchwartz hε t) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ *
          u ξ)) ρ := by
      intro t
      have hmeas_t : AEStronglyMeasurable
          (fun ξ : ℝ ↦ a t * (((𝓕⁻ (rescaledBumpSchwartz hε t) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ * u ξ)) ρ :=
        (continuous_const.aestronglyMeasurable.mul
          ((hchar_cont t).aestronglyMeasurable.mul hg₀_meas)).congr
          (ae_of_all _ fun ξ ↦ by
            change a t * ((Real.fourierChar (ξ * t) : ℂ) * g₀ ξ) = _
            rw [← h_all_eq t ξ])
      refine (hbase_int.const_mul ‖a t‖).mono' hmeas_t (ae_of_all _ fun ξ ↦ ?_)
      rw [h_all_eq t ξ, norm_mul, norm_mul, Circle.norm_coe, one_mul]
      exact mul_le_mul_of_nonneg_left (hg₀_norm ξ) (norm_nonneg _)
    have hsum_int :
        (∑ t ∈ a.support, a t * ∑' x : Λ, c x * (stdBump ((t - (x : ℝ)) / ε) : ℂ)) =
          ∫ ξ : ℝ, (∑ t ∈ a.support, a t * (Real.fourierChar (ξ * t) : ℂ)) * g₀ ξ ∂ρ := by
      simp_rw [hF_eq, ← integral_const_mul]
      rw [← integral_finsetSum _ fun t _ ↦ hint_t t]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp_rw [h_all_eq, Finset.sum_mul, mul_assoc]
    rw [hsum_int]
    have hprod_meas : AEStronglyMeasurable
        (fun ξ : ℝ ↦ ‖(∑ t ∈ a.support, a t * (Real.fourierChar (ξ * t) : ℂ)) * g₀ ξ‖) ρ :=
      ((Finset.aestronglyMeasurable_fun_sum a.support fun t _ ↦
        continuous_const.aestronglyMeasurable.mul (hchar_cont t).aestronglyMeasurable).mul
        hg₀_meas).norm
    calc ‖∫ ξ : ℝ, (∑ t ∈ a.support, a t * (Real.fourierChar (ξ * t) : ℂ)) * g₀ ξ ∂ρ‖
        ≤ ∫ ξ : ℝ, ‖(∑ t ∈ a.support, a t * (Real.fourierChar (ξ * t) : ℂ)) * g₀ ξ‖ ∂ρ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, S * (ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖) ∂ρ := by
          refine integral_mono ((hbase_int.const_mul S).mono' hprod_meas (ae_of_all _ fun ξ ↦ ?_))
            (hbase_int.const_mul S) fun ξ ↦ ?_
          · rw [norm_norm, norm_mul]
            exact mul_le_mul (le_ciSup hS_bdd ξ) (hg₀_norm ξ) (norm_nonneg _) hS_nonneg
          · rw [norm_mul]
            exact mul_le_mul (le_ciSup hS_bdd ξ) (hg₀_norm ξ) (norm_nonneg _) hS_nonneg
      _ = S * ∫ ξ : ℝ, ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ ∂ρ := integral_const_mul S _
      _ ≤ M₀ * S := by
          rw [mul_comm S _]
          refine mul_le_mul_of_nonneg_right ?_ hS_nonneg
          have hlint_eq2 :
              (∫⁻ a : ℝ, ENNReal.ofReal (ε * ‖(𝓕 stdBumpSchwartz) (ε * a)‖) ∂ρ) =
                ∫⁻ ξ : ℝ, ‖ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖‖ₑ ∂ρ := by
            congr 1; ext ξ
            rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hε.le (norm_nonneg _))]
          have heq : (∫ ξ : ℝ, ε * ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ ∂ρ) =
              (ENNReal.ofReal ε * ∫⁻ ξ : ℝ, ‖(𝓕 stdBumpSchwartz) (ε * ξ)‖ₑ ∂ρ).toReal := by
            rw [integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun ξ ↦ mul_nonneg hε.le (norm_nonneg _)) hbase_int.1,
              hlint_eq2, hlint_eq]
          rw [heq]
          exact ENNReal.toReal_le_of_le_ofReal hM₀ (hlint ε hε hε1)
  · have hzero : ∀ t : ℝ,
        (∑' x : Λ, c x * (stdBump ((t - (x : ℝ)) / ε) : ℂ)) = 0 := by
      intro t
      rw [hF_eq t]
      refine integral_undef fun hint ↦ hg₀_meas ?_
      have heq : g₀ = fun ξ : ℝ ↦ (Real.fourierChar (-(ξ * t)) : ℂ) *
          (((𝓕⁻ (rescaledBumpSchwartz hε t) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ * u ξ) := by
        ext ξ
        rw [h_all_eq t ξ, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
          neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
      rw [heq]
      exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.mul continuous_const).neg)).aestronglyMeasurable.mul hint.1
    simp_rw [hzero, mul_zero, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg hM₀ hS_nonneg

/-! ### 3. Pointwise Convergence of Bump Approximants on Locally Finite Sets -/

private lemma eventually_tsum_bump_eq
    {Λ : Set ℝ} (hΛ : ProbabilityTheory.IsLocallyFiniteSet Λ) {c : ℝ → ℂ}
    (hsupp : Function.support c ⊆ Λ) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (∑' x : Λ, c x * (stdBump ((t - (x : ℝ)) / (((n : ℝ) + 1)⁻¹)) : ℂ)) = c t := by
  let S : Set ℝ := Λ ∩ Set.Icc (t - 1) (t + 1)
  have hS_fin : S.Finite :=
    ProbabilityTheory.isLocallyFiniteSet_iff.mp hΛ (Metric.isBounded_Icc _ _)
  let F : Finset ℝ := (hS_fin.toFinset).erase t
  let δ : ℝ := if hF : F.Nonempty then min 1 (F.inf' hF fun y ↦ |t - y|) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hF
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff hF).mpr fun y hy ↦ ?_)
      have hne : y ≠ t := (Finset.mem_erase.mp hy).1
      exact abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    · exact zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  filter_upwards [eventually_ge_atTop N] with n hn
  let ε : ℝ := ((n : ℝ) + 1)⁻¹
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_lt_δ : ε < δ := by
    have hn' : δ⁻¹ < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    exact (inv_lt_comm₀ hδ_pos (by positivity)).mp hn'
  have hterm : ∀ x : Λ,
      c x * (stdBump ((t - (x : ℝ)) / ε) : ℂ) = if (x : ℝ) = t then c t else 0 := by
    intro x
    by_cases hxt : (x : ℝ) = t
    · simp [hxt, stdBump_zero]
    · rw [ite_eq_right hxt]
      by_cases habs : 1 ≤ |(t - (x : ℝ)) / ε|
      · simp [stdBump_eq_zero_of_one_le_abs habs]
      · exfalso
        push Not at habs
        rw [abs_div, abs_of_pos hε_pos, div_lt_one hε_pos] at habs
        have hxS : (x : ℝ) ∈ S := by
          refine ⟨x.2, ?_⟩
          rw [abs_lt] at habs
          exact ⟨by linarith, by linarith⟩
        have hxF : (x : ℝ) ∈ F :=
          Finset.mem_erase.mpr ⟨hxt, hS_fin.mem_toFinset.mpr hxS⟩
        have hδ_le : δ ≤ |t - (x : ℝ)| := by
          dsimp only [δ]
          rw [dite_eq_left ⟨x, hxF⟩]
          exact (min_le_right _ _).trans (Finset.inf'_le _ hxF)
        linarith
  have hsum_congr :
      (∑' x : Λ, c x * (stdBump ((t - (x : ℝ)) / ε) : ℂ)) =
        ∑' x : Λ, if (x : ℝ) = t then c t else 0 := by
    congr 1; ext x; exact hterm x
  rw [hsum_congr]
  by_cases htΛ : t ∈ Λ
  · have heq : (fun x : Λ ↦ if (x : ℝ) = t then c t else 0) =
        fun x : Λ ↦ if x = ⟨t, htΛ⟩ then c t else 0 := by
      ext x
      by_cases h : x = ⟨t, htΛ⟩
      · simp [h]
      · have hne : (x : ℝ) ≠ t := fun hxt ↦ h (Subtype.ext hxt)
        simp [h, hne]
    rw [heq, tsum_ite_eq]
  · have hzero : ∀ x : Λ, (if (x : ℝ) = t then c t else 0) = 0 := fun x ↦
      ite_eq_right fun (h : (x : ℝ) = t) ↦ htΛ (h ▸ x.2)
    simp_rw [hzero]
    rw [tsum_zero]
    exact (Function.notMem_support.mp fun hmem ↦ htΛ (hsupp hmem)).symm

/-! ### 4. Convolution Algebra on `StrongDual ℂ C(BohrReal, ℂ)` and Lagrange Interpolation -/

private def leftTranslateBohr (χ : BohrReal) (f : C(BohrReal, ℂ)) : C(BohrReal, ℂ) where
  toFun ψ := f (χ * ψ)
  continuous_toFun := f.continuous.comp (continuous_const.mul continuous_id)

private lemma norm_leftTranslateBohr_le (χ : BohrReal) (f : C(BohrReal, ℂ)) :
    ‖leftTranslateBohr χ f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ψ ↦ f.norm_coe_le_norm (χ * ψ)

private lemma continuous_leftTranslateBohr (f : C(BohrReal, ℂ)) :
    Continuous fun χ : BohrReal ↦ leftTranslateBohr χ f := by
  rw [continuous_iff_continuousAt]
  intro χ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let W : Set (BohrReal × BohrReal) :=
    {p : BohrReal × BohrReal | dist (f (p.1 * p.2)) (f (χ₀ * p.2)) < ε / 2}
  have hW_open : IsOpen W :=
    isOpen_lt ((f.continuous.comp continuous_mul).dist
      (f.continuous.comp (continuous_const.mul continuous_snd))) continuous_const
  have hW_sub : ({χ₀} : Set BohrReal) ×ˢ Set.univ ⊆ W := by
    rintro ⟨χ, ψ⟩ ⟨rfl, -⟩
    simp [W, half_pos hε]
  obtain ⟨U, V, hU_open, _, hχ₀U, hunivV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hW_sub
  filter_upwards [hU_open.mem_nhds (hχ₀U rfl)] with χ hχU
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun ψ ↦ ?_)
    (half_lt_self hε)
  have hmem : (χ, ψ) ∈ W := hUV ⟨hχU, hunivV (Set.mem_univ ψ)⟩
  change dist (f (χ * ψ)) (f (χ₀ * ψ)) < ε / 2 at hmem
  rw [dist_eq_norm] at hmem
  exact hmem.le

private def convAuxBohr (ν : StrongDual ℂ C(BohrReal, ℂ)) (f : C(BohrReal, ℂ)) :
    C(BohrReal, ℂ) where
  toFun χ := ν (leftTranslateBohr χ f)
  continuous_toFun := ν.continuous.comp (continuous_leftTranslateBohr f)

private def convMeasureBohr (μ ν : StrongDual ℂ C(BohrReal, ℂ)) :
    StrongDual ℂ C(BohrReal, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ μ (convAuxBohr ν f)
      map_add' := fun f g ↦ by
        have hfg : convAuxBohr ν (f + g) = convAuxBohr ν f + convAuxBohr ν g := by
          ext χ
          have hl : leftTranslateBohr χ (f + g) =
              leftTranslateBohr χ f + leftTranslateBohr χ g := rfl
          simp [convAuxBohr, hl]
        rw [hfg, map_add]
      map_smul' := fun c f ↦ by
        have hcf : convAuxBohr ν (c • f) = c • convAuxBohr ν f := by
          ext χ
          have hl : leftTranslateBohr χ (c • f) = c • leftTranslateBohr χ f := rfl
          simp [convAuxBohr, hl]
        rw [hcf, map_smul, RingHom.id_apply] }
    (‖μ‖ * ‖ν‖)
    (fun f ↦ by
      have hconv_le : ‖convAuxBohr ν f‖ ≤ ‖ν‖ * ‖f‖ :=
        (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun χ ↦
          (ν.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_leftTranslateBohr_le χ f) (norm_nonneg _))
      calc ‖μ (convAuxBohr ν f)‖ ≤ ‖μ‖ * ‖convAuxBohr ν f‖ := μ.le_opNorm _
        _ ≤ ‖μ‖ * (‖ν‖ * ‖f‖) := mul_le_mul_of_nonneg_left hconv_le (norm_nonneg _)
        _ = ‖μ‖ * ‖ν‖ * ‖f‖ := by ring)

private lemma fourierStieltjes_convMeasureBohr
    (μ ν : StrongDual ℂ C(BohrReal, ℂ)) (γ : PontryaginDual BohrReal) :
    MeasureTheory.fourierStieltjes (convMeasureBohr μ ν) γ =
      MeasureTheory.fourierStieltjes μ γ * MeasureTheory.fourierStieltjes ν γ := by
  have hconv : convAuxBohr ν (PontryaginDual.toContinuousMapℂ γ⁻¹) =
      MeasureTheory.fourierStieltjes ν γ • PontryaginDual.toContinuousMapℂ γ⁻¹ := by
    ext χ
    have hl : leftTranslateBohr χ (PontryaginDual.toContinuousMapℂ γ⁻¹) =
        (γ⁻¹ χ : ℂ) • PontryaginDual.toContinuousMapℂ γ⁻¹ := by
      ext ψ
      change (γ⁻¹ (χ * ψ) : ℂ) = (γ⁻¹ χ : ℂ) * (γ⁻¹ ψ : ℂ)
      rw [_root_.map_mul, Circle.coe_mul]
    change ν (leftTranslateBohr χ (PontryaginDual.toContinuousMapℂ γ⁻¹)) =
      MeasureTheory.fourierStieltjes ν γ * (γ⁻¹ χ : ℂ)
    rw [hl, map_smul, smul_eq_mul, MeasureTheory.fourierStieltjes_apply, mul_comm]
  change μ (convAuxBohr ν (PontryaginDual.toContinuousMapℂ γ⁻¹)) = _
  rw [hconv, map_smul, smul_eq_mul, ← MeasureTheory.fourierStieltjes_apply, mul_comm]

private def diracOneBohr : StrongDual ℂ C(BohrReal, ℂ) :=
  ContinuousMap.evalCLM ℂ (1 : BohrReal)

private lemma fourierStieltjes_diracOneBohr (γ : PontryaginDual BohrReal) :
    MeasureTheory.fourierStieltjes diracOneBohr γ = 1 := by
  rw [MeasureTheory.fourierStieltjes_apply]; simp [diracOneBohr]

private def prodLinearConvBohr (L : List ℂ) (s : ℂ) (σ : StrongDual ℂ C(BohrReal, ℂ)) :
    StrongDual ℂ C(BohrReal, ℂ) :=
  match L with
  | [] => diracOneBohr
  | v :: vs => convMeasureBohr ((s - v)⁻¹ • (σ - v • diracOneBohr)) (prodLinearConvBohr vs s σ)

private lemma fourierStieltjes_prodLinearConvBohr
    (L : List ℂ) (s : ℂ) (σ : StrongDual ℂ C(BohrReal, ℂ)) (γ : PontryaginDual BohrReal) :
    MeasureTheory.fourierStieltjes (prodLinearConvBohr L s σ) γ =
      (L.map fun v ↦ (s - v)⁻¹ * (MeasureTheory.fourierStieltjes σ γ - v)).prod := by
  induction L with
  | nil =>
    change MeasureTheory.fourierStieltjes diracOneBohr γ = 1
    exact fourierStieltjes_diracOneBohr γ
  | cons v vs ih =>
    simp only [prodLinearConvBohr, fourierStieltjes_convMeasureBohr,
      MeasureTheory.fourierStieltjes_smul, MeasureTheory.fourierStieltjes_sub,
      fourierStieltjes_diracOneBohr, ih, List.map_cons, List.prod_cons, mul_one]

/-! ### 5. Meyer's Theorem on Quasicrystals -/

/-- **Meyer's theorem on quasicrystals.** If `c : ℝ → ℂ` is supported on a locally finite subset
`Λ ⊆ ℝ`, takes only finitely many values, and admits a tempered Fourier transform represented by
`u · ρ` with `‖u ξ‖ ≤ 1` and `ρ.real (-r, r) ≤ A * (r + 1)` (`r > 0`), then for every `s : ℂ`,
the level set `{t : ℝ | c t = s}` belongs to `AddSubgroup.cosetRing ℝ`. -/
theorem meyer_quasicrystal_mem_addCosetRing {Λ : Set ℝ}
    (hΛ : ProbabilityTheory.IsLocallyFiniteSet Λ)
    {c : ℝ → ℂ} (hsupp : Function.support c ⊆ Λ) (hfin : (Set.range c).Finite)
    (hgrowth : HasFourierMeasureLinearGrowth Λ c) (s : ℂ) :
    {t : ℝ | c t = s} ∈ AddSubgroup.cosetRing ℝ := by
  classical
  obtain ⟨M₀, hM₀, hbound⟩ := exists_uniform_eberlein_bound hgrowth
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_le1 : ∀ n : ℕ, ε n ≤ 1 := fun n ↦ by
    dsimp only [ε]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let F : ℕ → ℝ → ℂ := fun n t ↦ ∑' x : Λ, c x * (stdBump ((t - (x : ℝ)) / ε n) : ℂ)
  have hex_σ : ∀ n : ℕ, ∃ σ_n : StrongDual ℂ C(BohrReal, ℂ),
      ‖σ_n‖ ≤ M₀ ∧ ∀ t : ℝ, MeasureTheory.fourierStieltjes σ_n (BohrReal.bohrEvalChar t) = F n t :=
    fun n ↦ (BohrReal.exists_strongDual_fourierStieltjes_eq_iff_iSup_real hM₀).mpr
      (hbound (hε_pos n) (hε_le1 n))
  choose σ_seq hσ_norm hσ_fs using hex_σ
  let K : Set (WeakDual ℂ C(BohrReal, ℂ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ C(BohrReal, ℂ)) M₀
  have hK_cpt : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℂ C(BohrReal, ℂ)) M₀
  let u_seq : ℕ → WeakDual ℂ C(BohrReal, ℂ) := fun n ↦ StrongDual.toWeakDual (σ_seq n)
  have hmem_K : ∀ n : ℕ, u_seq n ∈ K := fun n ↦ by
    change σ_seq n ∈ Metric.closedBall (0 : StrongDual ℂ C(BohrReal, ℂ)) M₀
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hσ_norm n
  have hne_bot : Filter.NeBot (Filter.map u_seq atTop) := Filter.map_neBot
  have hev_K : ∀ᶠ n : ℕ in atTop, u_seq n ∈ K := Filter.Eventually.of_forall hmem_K
  have hmap_le : Filter.map u_seq atTop ≤ 𝓟 K := Filter.le_principal_iff.mpr hev_K
  obtain ⟨w, _, hw_cl⟩ := hK_cpt.exists_clusterPt hmap_le
  let σ : StrongDual ℂ C(BohrReal, ℂ) := WeakDual.toStrongDual w
  have hσ_eq : ∀ t : ℝ, MeasureTheory.fourierStieltjes σ (BohrReal.bohrEvalChar t) = c t := by
    intro t
    let f_t : C(BohrReal, ℂ) := PontryaginDual.toContinuousMapℂ (BohrReal.bohrEvalChar t)⁻¹
    have hcl_t : ClusterPt (MeasureTheory.fourierStieltjes σ (BohrReal.bohrEvalChar t))
        (Filter.map (fun n : ℕ ↦ F n t) atTop) := by
      have hmap_eq : (fun n : ℕ ↦ F n t) =
          (fun u : WeakDual ℂ C(BohrReal, ℂ) ↦ u f_t) ∘ u_seq := by
        ext n
        change F n t = σ_seq n f_t
        rw [← hσ_fs n t, MeasureTheory.fourierStieltjes_apply]
      rw [hmap_eq, ← Filter.map_map]
      exact hw_cl.map (WeakDual.eval_continuous f_t).continuousAt tendsto_map
    have hlim2 : Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 (c t)) :=
      tendsto_nhds_of_eventually_eq (eventually_tsum_bump_eq hΛ hsupp t)
    by_contra hne
    obtain ⟨U, V, hU, hV, hzU, hyV, hdisj⟩ := t2_separation hne
    have h1 : ∀ᶠ n in atTop, F n t ∈ V := hlim2 (hV.mem_nhds hyV)
    have h2 : ∃ᶠ n in atTop, F n t ∈ U := hcl_t.frequently (hU.mem_nhds hzU)
    obtain ⟨n, hnU, hnV⟩ := (h2.and_eventually h1).exists
    exact Set.disjoint_left.mp hdisj hnU hnV
  let V : Finset ℂ := hfin.toFinset.erase s
  let τ : StrongDual ℂ C(BohrReal, ℂ) := prodLinearConvBohr V.toList s σ
  refine BohrReal.mem_addCosetRing_of_fourierStieltjes_indicator (μ := τ) fun t ↦ ?_
  rw [fourierStieltjes_prodLinearConvBohr, hσ_eq t]
  by_cases hct : t ∈ {t : ℝ | c t = s}
  · rw [ite_eq_left hct]
    have hct' : c t = s := hct
    refine List.prod_eq_one fun z hz ↦ ?_
    rw [List.mem_map] at hz
    obtain ⟨v, hvL, rfl⟩ := hz
    have hv_ne : s - v ≠ 0 :=
      sub_ne_zero.mpr (Finset.mem_erase.mp (Finset.mem_toList.mp hvL)).1.symm
    rw [hct', inv_mul_cancel₀ hv_ne]
  · rw [ite_eq_right hct]
    have hct' : c t ≠ s := hct
    refine List.prod_eq_zero (List.mem_map.mpr ⟨c t, Finset.mem_toList.mpr ?_, by simp⟩)
    exact Finset.mem_erase.mpr ⟨hct', hfin.mem_toFinset.mpr ⟨t, rfl⟩⟩

/-- Support-restricted form of Meyer's theorem (`Λ_s = {λ ∈ supp μ : μ(λ) = s}`, line 260 of
`main.tex`): for every `s : ℂ`, `{t ∈ Function.support c | c t = s}` belongs to
`AddSubgroup.cosetRing ℝ`. -/
theorem meyer_quasicrystal_support_mem_addCosetRing {Λ : Set ℝ}
    (hΛ : ProbabilityTheory.IsLocallyFiniteSet Λ)
    {c : ℝ → ℂ} (hsupp : Function.support c ⊆ Λ) (hfin : (Set.range c).Finite)
    (hgrowth : HasFourierMeasureLinearGrowth Λ c) (s : ℂ) :
    {t ∈ Function.support c | c t = s} ∈ AddSubgroup.cosetRing ℝ := by
  by_cases hs : s = 0
  · subst hs
    have hemp : {t ∈ Function.support c | c t = 0} = ∅ := by
      ext t; simp [Function.mem_support]
    rw [hemp]
    exact AddSubgroup.empty_mem_cosetRing
  · have heq : {t ∈ Function.support c | c t = s} = {t : ℝ | c t = s} := by
      ext t; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hs, h⟩⟩
    rw [heq]
    exact meyer_quasicrystal_mem_addCosetRing hΛ hsupp hfin hgrowth s

/-! ### 6. Rosenthal's Arithmetic-Progression Decomposition -/

private lemma exists_comm_arithProg_block
    (I_comm : Finset (ℝ × ℝ)) (p₀ : ℝ × ℝ) (hp₀_pos : 0 < p₀.1)
    (hpos_comm : ∀ p ∈ I_comm, 0 < p.1)
    (hcomm : ∀ p ∈ I_comm, ∃ q : ℚ, (q : ℝ) = p.1 / p₀.1) :
    ∃ (P : ℕ) (A : ℝ) (B₀ : Finset ℝ), 0 < P ∧ A = p₀.1 * (P : ℝ) ∧ 0 < A ∧
      (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, b₁ ≠ b₂ →
        Disjoint (MeasureTheory.arithProgSet A b₁) (MeasureTheory.arithProgSet A b₂)) ∧
      (⋃ p ∈ I_comm, MeasureTheory.arithProgSet p.1 p.2) =
        ⋃ b ∈ B₀, MeasureTheory.arithProgSet A b := by
  let qf : (p : I_comm) → ℚ := fun p ↦ (hcomm p.1 p.2).choose
  have hqf (p : I_comm) : ((qf p : ℚ) : ℝ) = p.1.1 / p₀.1 := (hcomm p.1 p.2).choose_spec
  have hqf_pos (p : I_comm) : 0 < qf p := by
    exact_mod_cast (hqf p).symm ▸ div_pos (hpos_comm p.1 p.2) hp₀_pos
  let numf : I_comm → ℕ := fun p ↦ (qf p).num.natAbs
  let denf : I_comm → ℕ := fun p ↦ (qf p).den
  have hnum_pos (p : I_comm) : 0 < numf p :=
    Int.natAbs_pos.mpr (Rat.num_pos.mpr (hqf_pos p)).ne'
  have hrel (p : I_comm) : p.1.1 * (denf p : ℝ) = p₀.1 * (numf p : ℝ) := by
    have hnum : ((qf p).num : ℝ) = (numf p : ℝ) := by
      dsimp only [numf]
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr (hqf_pos p)).le]
    have hden_ne : (denf p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qf p).pos.ne'
    calc p.1.1 * (denf p : ℝ) = (p.1.1 / p₀.1) * p₀.1 * (denf p : ℝ) := by
          rw [div_mul_cancel₀ _ hp₀_pos.ne']
      _ = ((numf p : ℝ) / (denf p : ℝ)) * p₀.1 * (denf p : ℝ) := by
          rw [← hqf p, Rat.cast_def, hnum]
      _ = p₀.1 * (numf p : ℝ) := by field_simp
  let P : ℕ := ∏ p : I_comm, numf p
  have hP_pos : 0 < P := Finset.prod_pos fun p _ ↦ hnum_pos p
  let A : ℝ := p₀.1 * (P : ℝ)
  have hA_pos : 0 < A := mul_pos hp₀_pos (Nat.cast_pos.mpr hP_pos)
  have hmult (p : I_comm) : ∃ M : ℕ, 0 < M ∧ A = p.1.1 * (M : ℝ) := by
    obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem numf (Finset.mem_univ p)
    have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦
      hP_pos.ne' (by dsimp only [P]; rw [hQ, h0, mul_zero])
    refine ⟨denf p * Q, Nat.mul_pos (qf p).pos hQ_pos, ?_⟩
    calc A = (p₀.1 * (numf p : ℝ)) * (Q : ℝ) := by dsimp only [A, P]; rw [hQ]; push_cast; ring
      _ = p.1.1 * ((denf p * Q : ℕ) : ℝ) := by rw [← hrel p]; push_cast; ring
  choose M hM_pos hMA using hmult
  let rawB : Finset ℝ :=
    Finset.univ.biUnion fun p : I_comm ↦
      (Finset.range (M p)).image fun k : ℕ ↦ p.1.1 * (k : ℝ) + p.1.2
  let red : ℝ → ℝ := fun t ↦ t - A * (⌊t / A⌋ : ℝ)
  have hred_bd (t : ℝ) : 0 ≤ red t ∧ red t < A :=
    ⟨by dsimp only [red]; linarith [(le_div_iff₀ hA_pos).mp (Int.floor_le (t / A))],
     by dsimp only [red]; linarith [(div_lt_iff₀ hA_pos).mp (Int.lt_floor_add_one (t / A))]⟩
  let B₀ : Finset ℝ := rawB.image red
  refine ⟨P, A, B₀, hP_pos, rfl, hA_pos, ?_, ?_⟩
  · intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨t₂, -, rfl⟩ := Finset.mem_image.mp hb₂
    rw [Set.disjoint_left]; rintro x ⟨k₁, rfl⟩ ⟨k₂, hx₂⟩
    have hdiff : red t₁ - red t₂ = A * ((k₂ - k₁ : ℤ) : ℝ) := by push_cast; linarith
    have hk_hi : k₂ - k₁ < 1 := by
      exact_mod_cast lt_of_mul_lt_mul_left (a := A)
        (by linarith [(hred_bd t₁).2, (hred_bd t₂).1] : A * (k₂ - k₁ : ℤ) < A * 1) hA_pos.le
    have hk_lo : -1 < k₂ - k₁ := by
      exact_mod_cast lt_of_mul_lt_mul_left (a := A)
        (by linarith [(hred_bd t₁).1, (hred_bd t₂).2] :
          A * (-1 : ℝ) < A * (k₂ - k₁ : ℤ)) hA_pos.le
    have hk0 : k₂ - k₁ = 0 := by omega
    exact hne (sub_eq_zero.mp (by rw [hdiff, hk0]; simp))
  · ext x
    simp only [Set.mem_iUnion, MeasureTheory.mem_arithProgSet_iff, B₀, rawB, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨p, hp, k, rfl⟩
      let p' : I_comm := ⟨p, hp⟩
      have hMp : (0 : ℤ) < (M p' : ℤ) := Nat.cast_pos.mpr (hM_pos p')
      let rk : ℤ := k % (M p' : ℤ)
      have hn_eq : ((rk.toNat : ℕ) : ℤ) = rk := Int.toNat_of_nonneg (Int.emod_nonneg k hMp.ne')
      have hn_lt : rk.toNat < M p' := by
        exact_mod_cast hn_eq.trans_lt (Int.emod_lt_of_pos k hMp)
      have hk_eq : (k : ℝ) = (M p' : ℝ) * ((k / (M p' : ℤ) : ℤ) : ℝ) + (rk.toNat : ℝ) := by
        exact_mod_cast (by rw [hn_eq, Int.mul_ediv_add_emod] :
          k = (M p' : ℤ) * (k / (M p' : ℤ)) + ((rk.toNat : ℕ) : ℤ))
      let t : ℝ := p.1 * (rk.toNat : ℝ) + p.2
      refine ⟨red t, ⟨t, ⟨p', rk.toNat, hn_lt, rfl⟩, rfl⟩, k / (M p' : ℤ) + ⌊t / A⌋, ?_⟩
      dsimp only [red, t]; push_cast; rw [hk_eq, hMA p']; ring
    · rintro ⟨_, ⟨t, ⟨p', m, -, rfl⟩, rfl⟩, k, rfl⟩
      refine ⟨p'.1, p'.2, (M p' : ℤ) * (k - ⌊(p'.1.1 * (m : ℝ) + p'.1.2) / A⌋) + (m : ℤ), ?_⟩
      dsimp only [red]; push_cast; rw [hMA p']; ring

private lemma exists_incomm_arithProg_decomp :
    ∀ (n : ℕ) (I : Finset (ℝ × ℝ)), I.card ≤ n → (∀ p ∈ I, 0 < p.1) →
      ∃ (R : ℕ) (a : Fin R → ℝ) (B : Fin R → Finset ℝ),
        (∀ r, 0 < a r) ∧
        Pairwise (fun r s ↦ ∀ q : ℚ, (q : ℝ) ≠ a r / a s) ∧
        (∀ r, ∀ b₁ ∈ B r, ∀ b₂ ∈ B r, b₁ ≠ b₂ →
          Disjoint (MeasureTheory.arithProgSet (a r) b₁)
            (MeasureTheory.arithProgSet (a r) b₂)) ∧
        (∀ r, ∃ p ∈ I, ∃ q : ℚ, (q : ℝ) = a r / p.1) ∧
        (⋃ p ∈ I, MeasureTheory.arithProgSet p.1 p.2) =
          ⋃ r : Fin R, ⋃ b ∈ B r, MeasureTheory.arithProgSet (a r) b := by
  classical
  intro n
  induction n with
  | zero =>
    intro I hcard _
    have hI0 : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hI0
    exact ⟨0, Fin.elim0, Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0,
      fun r ↦ r.elim0, by simp⟩
  | succ n ih =>
    intro I hcard hpos
    by_cases hI : I.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hI
      have hp₀_pos : 0 < p₀.1 := hpos p₀ hp₀
      let I_comm : Finset (ℝ × ℝ) := I.filter fun p ↦ ∃ q : ℚ, (q : ℝ) = p.1 / p₀.1
      let I_rest : Finset (ℝ × ℝ) := I.filter fun p ↦ ¬ ∃ q : ℚ, (q : ℝ) = p.1 / p₀.1
      have hrest_lt : I_rest.card ≤ n := by
        have hlt : I_rest.card < I.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ I,
            fun heq ↦ (Finset.mem_filter.mp (by rw [heq]; exact hp₀ : p₀ ∈ I_rest)).2
              ⟨1, by simp [div_self hp₀_pos.ne']⟩⟩)
        omega
      obtain ⟨R', a', B', ha'_pos, ha'_pair, hB'_disj, ha'_comm, hrest_eq⟩ :=
        ih I_rest hrest_lt (fun p hp ↦ hpos p (Finset.mem_filter.mp hp).1)
      obtain ⟨P, A, B₀, hP_pos, hA_eq, hA_pos, hB₀_disj, hcomm_eq⟩ :=
        exists_comm_arithProg_block I_comm p₀ hp₀_pos
          (fun p hp ↦ hpos p (Finset.mem_filter.mp hp).1)
          (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      have hA_incomm (r : Fin R') : ∀ q : ℚ, (q : ℝ) ≠ A / a' r := fun q hq ↦ by
        obtain ⟨p, hp_rest, q', hq'⟩ := ha'_comm r
        have hp_pos : 0 < p.1 := hpos p (Finset.mem_filter.mp hp_rest).1
        have hq_ne : q ≠ 0 := fun h0 ↦ (div_pos hA_pos (ha'_pos r)).ne' (by rw [← hq, h0]; simp)
        have hq'_ne : q' ≠ 0 := fun h0 ↦ (div_pos (ha'_pos r) hp_pos).ne' (by rw [← hq', h0]; simp)
        refine (Finset.mem_filter.mp hp_rest).2 ⟨(P : ℚ) / (q * q'), ?_⟩
        have hqr : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
        have hqr' : (q' : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq'_ne
        have ha'_ne : a' r ≠ 0 := (ha'_pos r).ne'
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, hq, hq', hA_eq]
        field_simp [hqr, hqr', ha'_ne, hp₀_pos.ne']
      let a : Fin (R' + 1) → ℝ := Fin.cases A a'
      let B : Fin (R' + 1) → Finset ℝ := Fin.cases B₀ B'
      refine ⟨R' + 1, a, B, Fin.cases hA_pos ha'_pos, ?_, Fin.cases hB₀_disj hB'_disj, ?_, ?_⟩
      · intro r s hrs
        cases r using Fin.cases with
        | zero =>
          cases s using Fin.cases with
          | zero => exact (hrs rfl).elim
          | succ s => exact hA_incomm s
        | succ r =>
          cases s using Fin.cases with
          | zero =>
            intro q hq
            refine hA_incomm r q⁻¹ ?_
            rw [Rat.cast_inv, hq]
            change ((a' r) / A)⁻¹ = A / a' r
            rw [inv_div]
          | succ s => exact ha'_pair fun h ↦ hrs (congrArg Fin.succ h)
      · intro r
        cases r using Fin.cases with
        | zero => exact ⟨p₀, hp₀, (P : ℚ), by
            simp [a, hA_eq, mul_comm, div_eq_mul_inv, hp₀_pos.ne']⟩
        | succ r =>
          obtain ⟨p, hp_rest, q, hq⟩ := ha'_comm r
          exact ⟨p, (Finset.mem_filter.mp hp_rest).1, q, hq⟩
      · have hsplit : (⋃ p ∈ I, MeasureTheory.arithProgSet p.1 p.2) =
            (⋃ p ∈ I_comm, MeasureTheory.arithProgSet p.1 p.2) ∪
              (⋃ p ∈ I_rest, MeasureTheory.arithProgSet p.1 p.2) := by
          ext x; simp only [Set.mem_union, Set.mem_iUnion, I_comm, I_rest, Finset.mem_filter]
          refine ⟨fun ⟨p, hp, hx⟩ ↦ ?_,
            fun h ↦ h.elim (fun ⟨p, ⟨hp, _⟩, hx⟩ ↦ ⟨p, hp, hx⟩) fun ⟨p, ⟨hp, _⟩, hx⟩ ↦ ⟨p, hp, hx⟩⟩
          by_cases h : ∃ q : ℚ, (q : ℝ) = p.1 / p₀.1
          · exact Or.inl ⟨p, ⟨hp, h⟩, hx⟩
          · exact Or.inr ⟨p, ⟨hp, h⟩, hx⟩
        rw [hsplit, hcomm_eq, hrest_eq]
        ext x; simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ, a, B,
          Fin.cases_zero, Fin.cases_succ]
    · rw [Finset.not_nonempty_iff_eq_empty] at hI; subst hI
      exact ⟨0, Fin.elim0, Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0,
        fun r ↦ r.elim0, by simp⟩

/-- **Rosenthal's arithmetic-progression decomposition for quasicrystal level sets.** Under the
hypotheses of Meyer's theorem, for every `s ≠ 0`, the level set `{t : ℝ | c t = s}` agrees up to a
finite symmetric difference with a finite union of pairwise distinct two-sided arithmetic
progressions `MeasureTheory.arithProgSet (a m) (b m)` with `0 < a m` and any two distinct
progressions intersecting in at most one point. -/
theorem meyer_quasicrystal_arithProg_decomp {Λ : Set ℝ}
    (hΛ : ProbabilityTheory.IsLocallyFiniteSet Λ)
    {c : ℝ → ℂ} (hsupp : Function.support c ⊆ Λ) (hfin : (Set.range c).Finite)
    (hgrowth : HasFourierMeasureLinearGrowth Λ c) {s : ℂ} (hs : s ≠ 0) :
    ∃ (M : ℕ) (a b : Fin M → ℝ),
      (∀ m : Fin M, 0 < a m) ∧
      Pairwise (fun m₁ m₂ : Fin M ↦
        (MeasureTheory.arithProgSet (a m₁) (b m₁) ∩
          MeasureTheory.arithProgSet (a m₂) (b m₂)).Subsingleton ∧
        MeasureTheory.arithProgSet (a m₁) (b m₁) ≠
          MeasureTheory.arithProgSet (a m₂) (b m₂)) ∧
      (symmDiff {t : ℝ | c t = s}
        (⋃ m : Fin M, MeasureTheory.arithProgSet (a m) (b m))).Finite := by
  classical
  let T : Set ℝ := {t : ℝ | c t = s}
  have hT_sub_Λ : T ⊆ Λ := fun t ht ↦ hsupp (Function.mem_support.mpr (ht ▸ hs))
  have hT_lf : ∀ x : ℝ, (T ∩ Set.Icc x (x + 1)).Finite := fun x ↦
    (ProbabilityTheory.isLocallyFiniteSet_iff.mp hΛ (Metric.isBounded_Icc _ _)).subset
      (Set.inter_subset_inter_left (Set.Icc x (x + 1)) hT_sub_Λ)
  have hT_bool : MeasureTheory.IsBoolCombAddCosets T :=
    MeasureTheory.isBoolCombAddCosets_iff_mem_cosetRing.mpr
      (meyer_quasicrystal_mem_addCosetRing hΛ hsupp hfin hgrowth s)
  obtain ⟨R, a₀, B₀, ha₀_pos, hsymm₀⟩ :=
    MeasureTheory.exists_symmDiff_finite_arithProg_of_isBoolCombAddCosets hT_bool hT_lf
  let I : Finset (ℝ × ℝ) := Finset.univ.biUnion fun r : Fin R ↦ (B₀ r).image fun b ↦ (a₀ r, b)
  have hI_pos : ∀ p ∈ I, 0 < p.1 := fun p hp ↦ by
    obtain ⟨r, -, hpr⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hpr
    exact ha₀_pos r
  obtain ⟨R', a', B', ha'_pos, ha'_pair, hB'_disj, -, hI_eq⟩ :=
    exists_incomm_arithProg_decomp I.card I le_rfl hI_pos
  let pairs : Finset (Fin R' × ℝ) :=
    Finset.univ.biUnion fun r : Fin R' ↦ (B' r).image fun b ↦ (r, b)
  let e : Fin pairs.card ≃ pairs := pairs.equivFin.symm
  refine ⟨pairs.card, fun m ↦ a' (e m).1.1, fun m ↦ (e m).1.2,
    fun m ↦ ha'_pos (e m).1.1, ?_, ?_⟩
  · intro m₁ m₂ hm
    have hne : e m₁ ≠ e m₂ := e.injective.ne hm
    let p₁ := (e m₁).1; let p₂ := (e m₂).1
    have hp_ne : p₁ ≠ p₂ := Subtype.coe_injective.ne hne
    have hp_mem_B : ∀ p : pairs, p.1.2 ∈ B' p.1.1 := by
      rintro ⟨⟨r₀, b₀⟩, hp⟩
      obtain ⟨r, -, hmem⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hmem
      have hr : r = r₀ := (Prod.mk.inj heq).1
      have hb' : b = b₀ := (Prod.mk.inj heq).2
      change b₀ ∈ B' r₀
      exact hb' ▸ hr ▸ hb
    have hsub : (MeasureTheory.arithProgSet (a' p₁.1) p₁.2 ∩
        MeasureTheory.arithProgSet (a' p₂.1) p₂.2).Subsingleton := by
      by_cases hr : p₁.1 = p₂.1
      · have hb_ne : p₁.2 ≠ p₂.2 := fun hb ↦ hp_ne (Prod.ext hr hb)
        have hp₁B : p₁.2 ∈ B' p₁.1 := hp_mem_B (e m₁)
        have hp₂B : p₂.2 ∈ B' p₁.1 := by rw [hr]; exact hp_mem_B (e m₂)
        rw [← hr]
        exact (Set.disjoint_iff_inter_eq_empty.mp (hB'_disj p₁.1 p₁.2 hp₁B p₂.2 hp₂B hb_ne)) ▸
          Set.subsingleton_empty
      · intro x ⟨⟨k₁, hx₁⟩, ⟨l₁, hx₁'⟩⟩ y ⟨⟨k₂, hy₂⟩, ⟨l₂, hy₂'⟩⟩
        have hdiff : a' p₁.1 * ((k₁ - k₂ : ℤ) : ℝ) = a' p₂.1 * ((l₁ - l₂ : ℤ) : ℝ) := by
          push_cast; linarith
        by_cases hl : l₁ - l₂ = 0
        · have hk : k₁ - k₂ = 0 := by
            have : a' p₁.1 * ((k₁ - k₂ : ℤ) : ℝ) = 0 := by rw [hdiff, hl]; simp
            exact_mod_cast (mul_eq_zero.mp this).resolve_left (ha'_pos p₁.1).ne'
          rw [hx₁, hy₂, sub_eq_zero.mp hk]
        · exfalso
          have hne_l : ((l₁ - l₂ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
          refine ha'_pair hr ((l₁ - l₂ : ℚ) / (k₁ - k₂ : ℚ)) ?_
          have hk : ((k₁ - k₂ : ℤ) : ℝ) ≠ 0 := fun h0 ↦
            hne_l ((mul_eq_zero.mp (by rw [← hdiff, h0, mul_zero])).resolve_left (ha'_pos p₂.1).ne')
          push_cast at hdiff hk ⊢
          rw [div_eq_div_iff hk (ha'_pos p₂.1).ne']
          linarith
    refine ⟨hsub, fun hset ↦ ?_⟩
    have hinf : (MeasureTheory.arithProgSet (a' p₁.1) p₁.2).Infinite := by
      refine Set.infinite_of_injective_forall_mem
        (f := fun k : ℤ ↦ a' p₁.1 * (k : ℝ) + p₁.2) (fun k₁ k₂ hk ↦ ?_) (fun k ↦ ⟨k, rfl⟩)
      exact Int.cast_injective (mul_left_cancel₀ (ha'_pos p₁.1).ne' (by linarith))
    have hset' : MeasureTheory.arithProgSet (a' p₁.1) p₁.2 =
        MeasureTheory.arithProgSet (a' p₂.1) p₂.2 := hset
    have hself_sub : (MeasureTheory.arithProgSet (a' p₁.1) p₁.2).Subsingleton := by
      have hinter : MeasureTheory.arithProgSet (a' p₁.1) p₁.2 ∩
          MeasureTheory.arithProgSet (a' p₂.1) p₂.2 =
          MeasureTheory.arithProgSet (a' p₁.1) p₁.2 := by
        rw [← hset', Set.inter_self]
      rwa [← hinter]
    exact hinf hself_sub.finite
  · have hU_eq : (⋃ m : Fin pairs.card,
        MeasureTheory.arithProgSet (a' (e m).1.1) (e m).1.2) =
        ⋃ r : Fin R, ⋃ b ∈ B₀ r, {x : ℝ | ∃ k : ℤ, x = a₀ r * (k : ℝ) + b} := by
      have h1 : (⋃ m : Fin pairs.card, MeasureTheory.arithProgSet (a' (e m).1.1) (e m).1.2) =
          ⋃ r : Fin R', ⋃ b ∈ B' r, MeasureTheory.arithProgSet (a' r) b := by
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨m, hxm⟩
          obtain ⟨r, -, hmem⟩ := Finset.mem_biUnion.mp (e m).2
          obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hmem
          refine ⟨r, b, hb, ?_⟩
          have hr : r = (e m).1.1 := congrArg Prod.fst heq
          have hb' : b = (e m).1.2 := congrArg Prod.snd heq
          rwa [hr, hb']
        · rintro ⟨r, b, hb, hxm⟩
          have hmem : (r, b) ∈ pairs := Finset.mem_biUnion.mpr
            ⟨r, Finset.mem_univ r, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
          refine ⟨e.symm ⟨(r, b), hmem⟩, ?_⟩
          simpa using hxm
      have h2 : (⋃ p ∈ I, MeasureTheory.arithProgSet p.1 p.2) =
          ⋃ r : Fin R, ⋃ b ∈ B₀ r, MeasureTheory.arithProgSet (a₀ r) b := by
        ext x
        simp only [I, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image]
        exact ⟨fun ⟨_, ⟨r, b, hb, rfl⟩, hx⟩ ↦ ⟨r, b, hb, hx⟩,
          fun ⟨r, b, hb, hx⟩ ↦ ⟨(a₀ r, b), ⟨r, b, hb, rfl⟩, hx⟩⟩
      simpa only [MeasureTheory.arithProgSet_def] using h1.trans (hI_eq.symm.trans h2)
    exact hU_eq ▸ hsymm₀

end Papers.arxiv_2411_07190
