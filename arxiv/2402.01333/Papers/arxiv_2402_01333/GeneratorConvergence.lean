module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Frank den Hollander, Adrian
   Röllin, "The Moran model with random resampling rates", arXiv:2402.01333 (v1),
   https://arxiv.org/abs/2402.01333, DOI: https://doi.org/10.1214/25-aap2159. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.FisherWrightProcess
public import PaperLib.Probability.MarkovProcess.FellerConvergence
public import Papers.arxiv_2402_01333.LyapunovContraction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Drift-Aligned Martingale, Generator Taylor Approximation, and Dynkin Convergence

This module formalizes the generator and martingale part of Section 3.5 of
*The Moran model with random resampling rates* (`arXiv:2402.01333v1`) under standard Lean axioms:

1. **Lemma 3.2 and initial-law sharpness**: Ethier–Kurtz generator-to-fidi convergence on
   `unitInterval` (`lemma_3_2_fidi_convergence` and `lemma_3_2_fidi_convergence_L1`, supplying the
   initial-distribution convergence hypothesis omitted in Lemma 3.2), paired with a genuine-carrier
   Moran counterexample `exists_counterexample_lemma_3_2_missing_init`.
2. **`unitInterval`-valued drift-aligned process, harmonicity, and `L²`-increment bound**:
   `driftAlignedScalarIcc`, `driftAlignedProcessIcc`, càdlàg/right-continuous paths, exact
   harmonicity `(moranGenerator N R *ᵥ š) = 0`, mean conservation, quadratic generator identity,
   and `𝔼[(Š^N(t) - Š^N(s))^2] ≤ 2 D^N |t - s|`.
3. **Generator expansion `(3.33)`–`(3.45)` and quenched `L¹` convergence**: drift cancellation on
   `transformedProj`, algebraic identities `(3.35)`–`(3.39)`, jump bound `D^N / (N r_k) ≤ 1`,
   `C³` Taylor error bound `(3.42)`, Lyapunov expectation bound `(3.43)`, `(3.44)`–`(3.45)`, and
   almost-sure pointwise-in-`(0, ∞)` and `[0, T]`-integrated `L¹` generator convergence.

## Main declarations

* `Papers.arxiv_2402_01333.lemma_3_2_fidi_convergence`,
  `Papers.arxiv_2402_01333.lemma_3_2_fidi_convergence_L1`,
  `Papers.arxiv_2402_01333.exists_counterexample_lemma_3_2_missing_init`.
* `Papers.arxiv_2402_01333.driftAlignedScalarIcc`,
  `Papers.arxiv_2402_01333.driftAlignedProcessIcc`,
  `Papers.arxiv_2402_01333.moranGenerator_mulVec_driftAlignedScalar`,
  `Papers.arxiv_2402_01333.macroGenerator_driftAlignedScalar_sq`,
  `Papers.arxiv_2402_01333.integral_sq_sub_driftAlignedProcess_le`.
* `Papers.arxiv_2402_01333.totalMass_eq_driftAlignedScalar_sub`,
  `Papers.arxiv_2402_01333.quadratic_driftAligned_rate_sum_eq`,
  `Papers.arxiv_2402_01333.abs_macroGenerator_comp_transformedProj_sub_le`,
  `Papers.arxiv_2402_01333.abs_macroGenerator_comp_driftAlignedScalar_sub_le`,
  `Papers.arxiv_2402_01333.integral_abs_macroGenerator_sub_fwGen_le`,
  `Papers.arxiv_2402_01333.ae_tendsto_generator_error_pos`,
  `Papers.arxiv_2402_01333.ae_tendsto_intervalIntegral_generator_error`.

## Source correspondence

`main.tex`, Section 3.5 (`\label{sec:L4}`, lines 992–1115):
`\label{101a}`, and Eqs. `(3.31)`–`(3.45)`.

## Formalization notes

In `arXiv:2402.01333v1`, Lemma 3.2 (Section 3.5, lines 992–1009, citing Ethier–Kurtz Chapter 4,
Corollary 8.4) omits weak convergence of the initial distributions `η_N(Y_N(0))` to `X(0)`.
`exists_counterexample_lemma_3_2_missing_init` gives a genuine-carrier Moran counterexample
(`D = 1`, all-type-`0` Moran configurations vs. `δ_1`-started Fisher–Wright diffusion) satisfying
`(3.31)`–`(3.32)` at all `t ≥ 0` with zero generator discrepancy while failing finite-dimensional
convergence, and `lemma_3_2_fidi_convergence` supplies the sharp initial-law hypothesis.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Semigroups
open scoped ENNReal NNReal Topology Matrix

/-! ### 1. Lemma 3.2: Ethier–Kurtz generator-to-fidi convergence on `unitInterval` -/

section LemmaThreeTwo

/-- **Lemma 3.2 (pointwise-in-`(0, T]` `L¹` Dynkin approximation on `unitInterval`)**:
if initial laws of `η_N (Y_N 0)` converge weakly to `ν₀` and every core observable `ψ ∈ D` admits
approximate Dynkin pairs `(ψ_N, g_N)` satisfying uniform `[0, T]` `L¹` boundedness `(3.31)` and
pointwise `(0, T]` `L¹` convergence `(3.32)`, then finite-dimensional expectations converge to
`semigroupFidiExpect S ν₀`. -/
theorem lemma_3_2_fidi_convergence
    {Ω E_N : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (Y : ∀ N, ℝ≥0 → Ω N → E_N N) (η : ∀ N, E_N N → unitInterval)
    (hη_meas : ∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ η N (Y N p.1 p.2)))
    (S : ContractionSemigroup C(unitInterval, ℝ)) {D : Submodule ℝ C(unitInterval, ℝ)}
    (hcore : S.toStronglyContinuousSemigroup.generator.HasCore D)
    (ν₀ : ProbabilityMeasure unitInterval)
    (hinit : ∀ f : C(unitInterval, ℝ),
      Tendsto (fun N ↦ ∫ ω, f (η N (Y N 0 ω)) ∂P N) atTop
        (𝓝 (∫ x, f x ∂(ν₀ : Measure unitInterval))))
    (hdynkin_pt : ∀ (ψ : C(unitInterval, ℝ)) (hψ : ψ ∈ D) (T : ℝ≥0),
      ∃ (ψ_N g_N : ∀ N, E_N N → ℝ) (M_g : ℝ),
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ ψ_N N (Y N u ω)) (P N)) ∧
        (∀ u ∈ Icc (0 : ℝ≥0) T,
          Tendsto (fun N ↦ ∫ ω, |ψ_N N (Y N u ω) - ψ (η N (Y N u ω))| ∂P N) atTop (𝓝 0)) ∧
        (∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ g_N N (Y N p.1 p.2))) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ g_N N (Y N u ω)) (P N)) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, (∫ ω, |g_N N (Y N u ω)| ∂P N) ≤ M_g) ∧
        (∀ u ∈ Ioc (0 : ℝ≥0) T,
          Tendsto (fun N ↦ ∫ ω, |g_N N (Y N u ω) -
            S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain hψ⟩
              (η N (Y N u ω))| ∂P N) atTop (𝓝 0)) ∧
        ∀ (k : ℕ) (r : Fin k → ℝ≥0) (s₁ s₂ : ℝ≥0),
          (∀ i, r i ≤ s₁) → s₁ ≤ s₂ → s₂ ≤ T → ∀ f : Fin k → C(unitInterval, ℝ),
            Tendsto (fun N ↦ ∫ ω, (∏ i, f i (η N (Y N (r i) ω))) *
              (ψ_N N (Y N s₂ ω) - ψ_N N (Y N s₁ ω) -
                ∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N N (Y N u.toNNReal ω)) ∂P N) atTop (𝓝 0))
    (m : ℕ) (t : Fin m → ℝ≥0) (ht : Monotone t) (h : Fin m → C(unitInterval, ℝ)) :
    Tendsto (fun N ↦ ∫ ω, (∏ i, h i (η N (Y N (t i) ω))) ∂P N)
      atTop (𝓝 (semigroupFidiExpect S ν₀ m t h)) :=
  tendsto_fidi_of_dynkin_pointwise_approx P Y η hη_meas S hcore ν₀ hinit hdynkin_pt m t ht h

/-- **Lemma 3.2 (`[0, T]`-integrated `L¹` Dynkin approximation for arbitrary time tuples)**:
under Ethier–Kurtz Chapter 4, Corollary 8.4 Eq. `(8.12)` on `unitInterval`, finite-dimensional
expectations at any tuple `t : Fin m → ℝ≥0` converge along `Tuple.sort t`. -/
theorem lemma_3_2_fidi_convergence_L1
    {Ω E_N : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (Y : ∀ N, ℝ≥0 → Ω N → E_N N) (η : ∀ N, E_N N → unitInterval)
    (hη_meas : ∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ η N (Y N p.1 p.2)))
    (S : ContractionSemigroup C(unitInterval, ℝ)) {D : Submodule ℝ C(unitInterval, ℝ)}
    (hcore : S.toStronglyContinuousSemigroup.generator.HasCore D)
    (ν₀ : ProbabilityMeasure unitInterval)
    (hinit : ∀ f : C(unitInterval, ℝ),
      Tendsto (fun N ↦ ∫ ω, f (η N (Y N 0 ω)) ∂P N) atTop
        (𝓝 (∫ x, f x ∂(ν₀ : Measure unitInterval))))
    (hdynkin : ∀ (ψ : C(unitInterval, ℝ)) (hψ : ψ ∈ D) (T : ℝ≥0),
      ∃ (ψ_N g_N : ∀ N, E_N N → ℝ) (M_g : ℝ),
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ ψ_N N (Y N u ω)) (P N)) ∧
        (∀ u ∈ Icc (0 : ℝ≥0) T,
          Tendsto (fun N ↦ ∫ ω, |ψ_N N (Y N u ω) - ψ (η N (Y N u ω))| ∂P N) atTop (𝓝 0)) ∧
        (∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ g_N N (Y N p.1 p.2))) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ g_N N (Y N u ω)) (P N)) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, (∫ ω, |g_N N (Y N u ω)| ∂P N) ≤ M_g) ∧
        Tendsto (fun N ↦ ∫ u in (0 : ℝ)..(T : ℝ),
          ∫ ω, |g_N N (Y N u.toNNReal ω) -
            S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain hψ⟩
              (η N (Y N u.toNNReal ω))| ∂P N) atTop (𝓝 0) ∧
        ∀ (k : ℕ) (r : Fin k → ℝ≥0) (s₁ s₂ : ℝ≥0),
          (∀ i, r i ≤ s₁) → s₁ ≤ s₂ → s₂ ≤ T → ∀ f : Fin k → C(unitInterval, ℝ),
            Tendsto (fun N ↦ ∫ ω, (∏ i, f i (η N (Y N (r i) ω))) *
              (ψ_N N (Y N s₂ ω) - ψ_N N (Y N s₁ ω) -
                ∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N N (Y N u.toNNReal ω)) ∂P N) atTop (𝓝 0))
    (m : ℕ) (t : Fin m → ℝ≥0) (h : Fin m → C(unitInterval, ℝ)) :
    Tendsto (fun N ↦ ∫ ω, (∏ i, h i (η N (Y N (t i) ω))) ∂P N) atTop
      (𝓝 (semigroupFidiExpect S ν₀ m (t ∘ Tuple.sort t) (h ∘ Tuple.sort t))) :=
  tendsto_fidi_of_dynkin_L1_approx_nonmonotone P Y η hη_meas S hcore ν₀ hinit hdynkin m t h

end LemmaThreeTwo

/-! ### 2. `unitInterval`-valued drift-aligned process, harmonicity, and `L²`-increment bound -/

section DriftAlignedUnitInterval

/-- Clamped `[0, 1]`-valued drift-aligned macroscopic observable `š^N(y) ∈ unitInterval`. -/
def driftAlignedScalarIcc (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) : unitInterval :=
  ⟨max 0 (min 1 (driftAlignedScalar r N R y)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-- Definitional expansion of `driftAlignedScalarIcc`. -/
theorem driftAlignedScalarIcc_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    driftAlignedScalarIcc r N R y =
      ⟨max 0 (min 1 (driftAlignedScalar r N R y)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ := by rfl

/-- Real coercion of `driftAlignedScalarIcc`. -/
theorem coe_driftAlignedScalarIcc (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    (driftAlignedScalarIcc r N R y : ℝ) = max 0 (min 1 (driftAlignedScalar r N R y)) := by rfl

private lemma driftAlignedScalar_mem_Icc_of_inStateBox {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    driftAlignedScalar r N R y ∈ Icc (0 : ℝ) 1 := by
  rw [inStateBox_def] at hy
  exact driftAlignedScalar_mem_Icc hr_pos hr_inj hN hR (fun k _ ↦ (hy k).1) (fun k _ ↦ (hy k).2)

/-- On `inStateBox` (`N ≥ 1`), `driftAlignedScalarIcc r N R y` coerces to `driftAlignedScalar`. -/
theorem coe_driftAlignedScalarIcc_of_inStateBox {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    (driftAlignedScalarIcc r N R y : ℝ) = driftAlignedScalar r N R y := by
  have hs := driftAlignedScalar_mem_Icc_of_inStateBox hr_pos hr_inj hN hR hy
  rw [coe_driftAlignedScalarIcc, min_eq_right hs.2, max_eq_right hs.1]

/-- `unitInterval`-valued drift-aligned process `Š^N(t)`. -/
def driftAlignedProcessIcc (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) : unitInterval :=
  driftAlignedScalarIcc r N R (moranCoordProcess r N R t ω)

/-- Definitional expansion of `driftAlignedProcessIcc`. -/
theorem driftAlignedProcessIcc_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    driftAlignedProcessIcc r N R t ω =
      driftAlignedScalarIcc r N R (moranCoordProcess r N R t ω) := by rfl

/-- Initial value of `driftAlignedProcessIcc` at `t = 0`. -/
@[simp, grind =]
theorem driftAlignedProcessIcc_zero (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    driftAlignedProcessIcc r N R 0 ω = driftAlignedScalarIcc r N R (configCoord r N R (ω.2 0)) := by
  rw [driftAlignedProcessIcc_def, moranCoordProcess_zero]

/-- For `N ≥ 1`, `(driftAlignedProcessIcc r N R t ω : ℝ) = driftAlignedProcess r N R t ω`. -/
@[simp]
theorem coe_driftAlignedProcessIcc {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (t : ℝ≥0) (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    (driftAlignedProcessIcc r N R t ω : ℝ) = driftAlignedProcess r N R t ω := by
  rw [driftAlignedProcessIcc_def, driftAlignedProcess_def]
  exact coe_driftAlignedScalarIcc_of_inStateBox hr_pos hr_inj hN hR
    (inStateBox_moranCoordProcess r N R t ω)

/-- Every sample path of `driftAlignedProcessIcc` is càdlàg. -/
theorem isCadlag_driftAlignedProcessIcc (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    IsCadlag (fun t : ℝ≥0 ↦ driftAlignedProcessIcc r N R t ω) := by
  simpa only [driftAlignedProcessIcc_def, moranCoordProcess_def] using
    isCadlag_comp_moranPath N (fun σ ↦ driftAlignedScalarIcc r N R (configCoord r N R σ)) ω

/-- Every sample path of `driftAlignedProcessIcc` is right-continuous. -/
theorem isRightContinuous_driftAlignedProcessIcc (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    IsRightContinuous (fun t : ℝ≥0 ↦ driftAlignedProcessIcc r N R t ω) := by
  simpa only [driftAlignedProcessIcc_def, moranCoordProcess_def, moranPath_def] using
    isRightContinuous_comp_uniformizedCTMC
      (fun σ ↦ driftAlignedScalarIcc r N R (configCoord r N R σ)) ω

/-- Joint measurability of `Function.uncurry (driftAlignedProcessIcc r N R)`. -/
theorem measurable_driftAlignedProcessIcc (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    Measurable (Function.uncurry (driftAlignedProcessIcc r N R)) := by
  change Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) ↦
    driftAlignedProcessIcc r N R p.1 p.2)
  simp_rw [driftAlignedProcessIcc_def, moranCoordProcess_def]
  exact (Measurable.of_discrete
    (f := fun σ ↦ driftAlignedScalarIcc r N R (configCoord r N R σ))).comp (measurable_moranPath N)

/-- Fixed-time measurability of `ω ↦ driftAlignedProcessIcc r N R t ω`. -/
theorem measurable_driftAlignedProcessIcc_eval (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0) :
    Measurable (driftAlignedProcessIcc r N R t) :=
  (measurable_driftAlignedProcessIcc r N R).comp (measurable_const.prodMk measurable_id)

/-- Exact microscopic harmonicity of the drift-aligned observable under `moranGenerator`. -/
theorem moranGenerator_mulVec_driftAlignedScalar {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) :
    (moranGenerator N R *ᵥ fun σ ↦ driftAlignedScalar r N R (configCoord r N R σ)) = 0 := by
  funext σ
  rw [moranGenerator_mulVec_comp_configCoord hr_inj hN hR,
    macroGenerator_driftAlignedScalar_eq_zero hr_pos hr_inj hN hR, Pi.zero_apply]

/-- Mean conservation `𝔼[Š^N(t)] = 𝔼[Š^N(0)]` under `moranLaw`. -/
theorem integral_driftAlignedProcess_eq_zero_time {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    (t : ℝ≥0) :
    ∫ ω, driftAlignedProcess r N R t ω ∂(moranLaw N R μ₀) =
      ∫ ω, driftAlignedProcess r N R 0 ω ∂(moranLaw N R μ₀) := by
  have hR_nn : ∀ i < N, 0 ≤ R i := fun i hi ↦ let ⟨k, hk⟩ := hR i hi; hk ▸ (hr_pos k).le
  let f : MoranConfig N → ℝ := fun σ ↦ driftAlignedScalar r N R (configCoord r N R σ)
  have hdyn := integral_mul_dynkin_uniformizedCTMC_eq_zero (moranGenerator N R)
    (isMarkovGenerator_moranGenerator hR_nn) μ₀ (m := 0) Fin.elim0 (s := 0) (t := t)
    (fun i ↦ i.elim0) (zero_le : (0 : ℝ≥0) ≤ t) Fin.elim0 f
  rw [show moranGenerator N R *ᵥ f = 0 from
    moranGenerator_mulVec_driftAlignedScalar hr_pos hr_inj hN hR] at hdyn
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Pi.zero_apply,
    intervalIntegral.integral_zero, sub_zero, ← moranLaw_of_nonneg hR_nn μ₀, ← moranPath_def]
    at hdyn
  simp_rw [driftAlignedProcess_def, moranCoordProcess_def]
  change ∫ ω, f (moranPath N t ω) ∂(moranLaw N R μ₀) =
    ∫ ω, f (moranPath N 0 ω) ∂(moranLaw N R μ₀)
  rw [integral_sub (integrable_comp_moranPath hR_nn μ₀ f t)
    (integrable_comp_moranPath hR_nn μ₀ f 0)] at hdyn
  linarith

/-- Active-support sum identity `∑_{k ∈ N_R} ž_k(y) = ∑_{l ∈ N_R} y_l / r_l`. -/
theorem sum_transformedProj_eq_sum_div_rate {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    ∑ k ∈ activeSupport r N R, transformedProj r N R y k =
      ∑ l ∈ activeSupport r N R, y l / r l := by
  simpa only [totalMass_def] using totalMass_transformedProj hr_inj hN hR y

/-- Inverse-rate deviation sum `∑_{k ∈ N_R} Δ^N_k(y) / r_k = ∑ y_k / r_k - (D^N)⁻¹ s(y)`. -/
theorem sum_coordDev_div_rate (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    ∑ k ∈ activeSupport r N R, coordDev r N R y k / r k =
      (∑ k ∈ activeSupport r N R, y k / r k) -
        empInvDiffusionConst r N R * totalMass r N R y := by
  simp_rw [coordDev_def, sub_div, Finset.sum_sub_distrib, empInvDiffusionConst_def]
  congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact mass-vs-drift decomposition `(3.37)`:
`totalMass r N R y = driftAlignedScalar r N R y - D^N ∑_{k ∈ N_R} Δ^N_k(y) / r_k`. -/
theorem totalMass_eq_driftAlignedScalar_sub {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    totalMass r N R y =
      driftAlignedScalar r N R y -
        empDiffusionConst r N R * ∑ k ∈ activeSupport r N R, coordDev r N R y k / r k := by
  have hinv_ne := (empInvDiffusionConst_pos hr_pos hr_inj hN hR).ne'
  rw [sum_coordDev_div_rate, driftAlignedScalar_def, empDiffusionConst_def]
  field_simp [hinv_ne]; ring

/-- Exact quadratic variance-rate identity behind `(3.38)`–`(3.39)` for `driftAlignedScalar`. -/
theorem quadratic_driftAligned_rate_sum_eq {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    (1 / 2) * (empDiffusionConst r N R) ^ 2 *
        (∑ k ∈ activeSupport r N R,
          (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k) =
      empDiffusionConst r N R * driftAlignedScalar r N R y *
          (1 - driftAlignedScalar r N R y) -
        (1 / 2) * (empDiffusionConst r N R) ^ 2 * (1 - 2 * driftAlignedScalar r N R y) *
          ∑ k ∈ activeSupport r N R, coordDev r N R y k / r k := by
  have hDN_pos := empDiffusionConst_pos hr_pos hr_inj hN hR
  have hinv : empInvDiffusionConst r N R = (empDiffusionConst r N R)⁻¹ := by
    rw [empDiffusionConst_def, inv_inv]
  have hQ : ∑ k ∈ activeSupport r N R,
        (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k =
      (∑ k ∈ activeSupport r N R, y k / r k) -
        2 * totalMass r N R y * (∑ k ∈ activeSupport r N R, y k / r k) +
        empInvDiffusionConst r N R * totalMass r N R y := by
    have hpt (k : ℕ) :
        (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k =
        y k / r k - 2 * totalMass r N R y * (y k / r k) +
          (empWeight r N R k * (r k)⁻¹) * totalMass r N R y := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← empInvDiffusionConst_def]
  have hs_eq := totalMass_eq_driftAlignedScalar_sub hr_pos hr_inj hN hR y
  have hu_eq : ∑ k ∈ activeSupport r N R, y k / r k =
      (empDiffusionConst r N R)⁻¹ * driftAlignedScalar r N R y := by
    rw [driftAlignedScalar_def]; field_simp [hDN_pos.ne']
  rw [hQ, hinv, hu_eq, hs_eq]; field_simp [hDN_pos.ne']; ring

private lemma quadratic_driftAligned_symm_eq {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    (1 / 2) * (empDiffusionConst r N R) ^ 2 *
        (∑ k ∈ activeSupport r N R,
          (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k) =
      (1 / 2) * empDiffusionConst r N R *
        (driftAlignedScalar r N R y * (1 - totalMass r N R y) +
          totalMass r N R y * (1 - driftAlignedScalar r N R y)) := by
  rw [quadratic_driftAligned_rate_sum_eq hr_pos hr_inj hN hR y,
    totalMass_eq_driftAlignedScalar_sub hr_pos hr_inj hN hR y]; ring

/-- Exact macroscopic generator action on `(driftAlignedScalar r N R y) ^ 2`. -/
theorem macroGenerator_driftAlignedScalar_sq {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    macroGenerator r N R (fun z ↦ (driftAlignedScalar r N R z) ^ 2) y =
      (empDiffusionConst r N R) ^ 2 *
        ∑ k ∈ activeSupport r N R,
          (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [macroGenerator_def]
  set sCheck := driftAlignedScalar r N R y
  set D := empDiffusionConst r N R
  have hterm (k : ℕ) (hk : k ∈ activeSupport r N R) :
      (rateUp r N R k y * ((driftAlignedScalar r N R (shiftCoord N k 1 y)) ^ 2 - sCheck ^ 2) +
        rateDown r N R k y *
          ((driftAlignedScalar r N R (shiftCoord N k (-1) y)) ^ 2 - sCheck ^ 2)) * (N : ℝ) ^ 2 =
        -2 * (N : ℝ) * D * sCheck * coordDev r N R y k +
          D ^ 2 *
            ((y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k) :=
    by
    have hrk0 : r k ≠ 0 := (hr_pos k).ne'
    rw [driftAlignedScalar_shiftCoord hk 1 y, driftAlignedScalar_shiftCoord hk (-1) y]
    have hstep :
        (rateUp r N R k y * ((sCheck + D * 1 / ((N : ℝ) * r k)) ^ 2 - sCheck ^ 2) +
          rateDown r N R k y *
            ((sCheck + D * (-1) / ((N : ℝ) * r k)) ^ 2 - sCheck ^ 2)) * (N : ℝ) ^ 2 =
        2 * (N : ℝ) * sCheck * (D / r k) * (rateUp r N R k y - rateDown r N R k y) +
          (D / r k) ^ 2 * (rateUp r N R k y + rateDown r N R k y) := by
      field_simp [hN0, hrk0]; ring
    rw [hstep, rateUp_sub_rateDown, rateUp_add_rateDown]; field_simp [hrk0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_coordDev_activeSupport hr_inj hN hR y, mul_zero, zero_add, ← Finset.mul_sum]

/-- Nonnegativity of `macroGenerator` on `(driftAlignedScalar)^2` over `inStateBox`. -/
theorem macroGenerator_driftAlignedScalar_sq_nonneg {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    0 ≤ macroGenerator r N R (fun z ↦ (driftAlignedScalar r N R z) ^ 2) y := by
  have hsym := quadratic_driftAligned_symm_eq hr_pos hr_inj hN hR y
  rw [macroGenerator_driftAlignedScalar_sq hr_pos hr_inj hN hR y]
  have hs := totalMass_mem_Icc_of_inStateBox hr_inj hN hR hy
  have hsCheck := driftAlignedScalar_mem_Icc_of_inStateBox hr_pos hr_inj hN hR hy
  have hD := (empDiffusionConst_pos hr_pos hr_inj hN hR).le
  have hmid : 0 ≤ driftAlignedScalar r N R y * (1 - totalMass r N R y) +
      totalMass r N R y * (1 - driftAlignedScalar r N R y) := by
    nlinarith [hs.1, hs.2, hsCheck.1, hsCheck.2]
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hD) hmid]

/-- Upper bound `macroGenerator ((š^N)^2) y ≤ 2 * empDiffusionConst r N R` on `inStateBox`. -/
theorem macroGenerator_driftAlignedScalar_sq_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    macroGenerator r N R (fun z ↦ (driftAlignedScalar r N R z) ^ 2) y ≤
      2 * empDiffusionConst r N R := by
  have hsym := quadratic_driftAligned_symm_eq hr_pos hr_inj hN hR y
  rw [macroGenerator_driftAlignedScalar_sq hr_pos hr_inj hN hR y]
  have hs := totalMass_mem_Icc_of_inStateBox hr_inj hN hR hy
  have hsCheck := driftAlignedScalar_mem_Icc_of_inStateBox hr_pos hr_inj hN hR hy
  have hD := (empDiffusionConst_pos hr_pos hr_inj hN hR).le
  have hmid : driftAlignedScalar r N R y * (1 - totalMass r N R y) +
      totalMass r N R y * (1 - driftAlignedScalar r N R y) ≤ 2 := by
    nlinarith [hs.1, hs.2, hsCheck.1, hsCheck.2]
  linarith [mul_le_mul_of_nonneg_left hmid (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hD)]

private lemma integral_sq_sub_driftAlignedProcess_le_of_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (driftAlignedProcess r N R t ω - driftAlignedProcess r N R s ω) ^ 2
        ∂(moranLaw N R μ₀) ≤
      2 * empDiffusionConst r N R * ((t : ℝ) - (s : ℝ)) := by
  have hR_nn : ∀ i < N, 0 ≤ R i := fun i hi ↦ let ⟨k, hk⟩ := hR i hi; hk ▸ (hr_pos k).le
  have _ : IsProbabilityMeasure (moranLaw N R μ₀) := isProbabilityMeasure_moranLaw hR_nn μ₀
  set Q := moranGenerator N R
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_moranGenerator hR_nn
  set P := uniformizedCTMCLaw Q hQ μ₀
  have hlaw : moranLaw N R μ₀ = P := moranLaw_of_nonneg hR_nn μ₀
  have _ : IsProbabilityMeasure P := hlaw ▸ inferInstance
  let f : MoranConfig N → ℝ := fun σ ↦ driftAlignedScalar r N R (configCoord r N R σ)
  have hvar := integral_sq_sub_uniformizedCTMC_eq_of_mulVec_eq_zero Q hQ μ₀ hst
    (moranGenerator_mulVec_driftAlignedScalar hr_pos hr_inj hN hR)
  simp_rw [driftAlignedProcess_def, moranCoordProcess_def, moranPath_def]
  change ∫ ω, (f (uniformizedCTMC t ω) - f (uniformizedCTMC s ω)) ^ 2 ∂(moranLaw N R μ₀) ≤ _
  rw [hlaw, hvar]
  have hstR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hpt_u (u : ℝ) :
      ∫ ω, (Q *ᵥ fun σ ↦ f σ ^ 2) (uniformizedCTMC u.toNNReal ω) ∂P ≤
        2 * empDiffusionConst r N R := by
    have hint : Integrable (fun ω ↦ (Q *ᵥ fun σ ↦ f σ ^ 2) (uniformizedCTMC u.toNNReal ω)) P := by
      simpa only [← hlaw, moranPath_def] using
        integrable_comp_moranPath hR_nn μ₀ (Q *ᵥ fun σ ↦ f σ ^ 2) u.toNNReal
    refine (integral_mono hint (integrable_const _) fun ω ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    rw [moranGenerator_mulVec_comp_configCoord hr_inj hN hR
      (fun z ↦ (driftAlignedScalar r N R z) ^ 2)]
    exact macroGenerator_driftAlignedScalar_sq_le hr_pos hr_inj hN hR
      (inStateBox_configCoord r N R _)
  have hint_u := ((continuousOn_integral_uniformizedCTMC Q hQ μ₀ (Q *ᵥ fun σ ↦ f σ ^ 2)).mono
    (fun u (hu : u ∈ Icc (s : ℝ) (t : ℝ)) ↦ le_trans s.coe_nonneg hu.1)).intervalIntegrable_of_Icc
    (μ := volume) hstR
  calc ∫ u in (s : ℝ)..(t : ℝ),
        ∫ ω, (Q *ᵥ fun σ ↦ f σ ^ 2) (uniformizedCTMC u.toNNReal ω) ∂P
      ≤ ∫ _ in (s : ℝ)..(t : ℝ), 2 * empDiffusionConst r N R :=
        intervalIntegral.integral_mono_on hstR hint_u intervalIntegrable_const fun u _ ↦ hpt_u u
    _ = 2 * empDiffusionConst r N R * ((t : ℝ) - (s : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Two-time `L²` increment bound `𝔼[(Š^N(t) - Š^N(s))^2] ≤ 2 D^N |t - s|`. -/
theorem integral_sq_sub_driftAlignedProcess_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    (s t : ℝ≥0) :
    ∫ ω, (driftAlignedProcess r N R t ω - driftAlignedProcess r N R s ω) ^ 2
        ∂(moranLaw N R μ₀) ≤
      2 * empDiffusionConst r N R * |(t : ℝ) - (s : ℝ)| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    exact integral_sq_sub_driftAlignedProcess_le_of_le hr_pos hr_inj hN hR μ₀ hst
  · rw [show (fun ω ↦ (driftAlignedProcess r N R t ω - driftAlignedProcess r N R s ω) ^ 2) =
        fun ω ↦ (driftAlignedProcess r N R s ω - driftAlignedProcess r N R t ω) ^ 2 from
        funext fun _ ↦ by ring,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
    exact integral_sq_sub_driftAlignedProcess_le_of_le hr_pos hr_inj hN hR μ₀ hts

/-- Two-time `L²` increment bound for `driftAlignedProcessIcc`. -/
theorem integral_sq_sub_driftAlignedProcessIcc_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    (s t : ℝ≥0) :
    ∫ ω, ((driftAlignedProcessIcc r N R t ω : ℝ) - (driftAlignedProcessIcc r N R s ω : ℝ)) ^ 2
        ∂(moranLaw N R μ₀) ≤
      2 * empDiffusionConst r N R * |(t : ℝ) - (s : ℝ)| := by
  simp_rw [coe_driftAlignedProcessIcc hr_pos hr_inj hN hR]
  exact integral_sq_sub_driftAlignedProcess_le hr_pos hr_inj hN hR μ₀ s t

end DriftAlignedUnitInterval

/-! ### 3. Generator expansion `(3.33)`–`(3.45)`, `L¹` convergence, and Lemma 3.2 counterexample -/

section GeneratorTaylorConvergence

/-- Active jump-size bound `0 ≤ D^N / (N r_k) ≤ 1` for `k ∈ activeSupport r N R` (`N ≥ 1`). -/
theorem empDiffusionConst_div_mul_rate_le_one {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N k : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (hk : k ∈ activeSupport r N R) :
    0 ≤ empDiffusionConst r N R / ((N : ℝ) * r k) ∧
      empDiffusionConst r N R / ((N : ℝ) * r k) ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrk := hr_pos k
  refine ⟨div_nonneg (empDiffusionConst_pos hr_pos hr_inj hN hR).le (mul_pos hNpos hrk).le, ?_⟩
  rw [div_le_one (mul_pos hNpos hrk)]
  have hcnt : (1 : ℝ) ≤ (empCount r N R k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt ((mem_activeSupport_iff hr_inj N R k).mp hk)
  have hinv_ge : 1 / ((N : ℝ) * r k) ≤ empInvDiffusionConst r N R := by
    calc 1 / ((N : ℝ) * r k)
        = (1 / (N : ℝ)) * (r k)⁻¹ := by ring
      _ ≤ empWeight r N R k * (r k)⁻¹ := by
          rw [empWeight_def]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcnt hNpos.le)
            (inv_nonneg.mpr hrk.le)
      _ ≤ empInvDiffusionConst r N R := by
          rw [empInvDiffusionConst_def]
          exact Finset.single_le_sum
            (fun l _ ↦ mul_nonneg (empWeight_nonneg r N R l) (inv_nonneg.mpr (hr_pos l).le)) hk
  have hle := inv_anti₀ (div_pos one_pos (mul_pos hNpos hrk)) hinv_ge
  rw [one_div, inv_inv, ← empDiffusionConst_def] at hle
  exact hle

private lemma abs_macroGenerator_comp_weighted_sum_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {c B₃ : ℝ} (hc : 0 ≤ c) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ)
    {y : ℕ → ℝ} (hy : inStateBox r N R y)
    (hB₃ : ∀ k ∈ activeSupport r N R,
      ∀ t ∈ Icc (c * (∑ l ∈ activeSupport r N R, y l / r l) - c / ((N : ℝ) * r k))
                (c * (∑ l ∈ activeSupport r N R, y l / r l) + c / ((N : ℝ) * r k)),
        |iteratedDeriv 3 φ t| ≤ B₃) :
    let u₀ := c * ∑ l ∈ activeSupport r N R, y l / r l
    |macroGenerator r N R (fun z ↦ φ (c * ∑ l ∈ activeSupport r N R, z l / r l)) y -
        (1 / 2) * c ^ 2 *
          (∑ k ∈ activeSupport r N R,
            (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k) *
          deriv (deriv φ) u₀| ≤
      (c ^ 3 * B₃ / (3 * (N : ℝ))) * sumInvSqRate r N R := by
  dsimp only
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  set u₀ := c * ∑ l ∈ activeSupport r N R, y l / r l
  have hdrift : -(N : ℝ) * c * deriv φ u₀ * ∑ k ∈ activeSupport r N R, coordDev r N R y k = 0 := by
    rw [sum_coordDev_activeSupport hr_inj hN hR y, mul_zero]
  have hdrift_sum : -(N : ℝ) * c * deriv φ u₀ * ∑ k ∈ activeSupport r N R, coordDev r N R y k =
      ∑ k ∈ activeSupport r N R, -(N : ℝ) * c * deriv φ u₀ * coordDev r N R y k :=
    Finset.mul_sum _ _ _
  have hquad_sum : (1 / 2) * c ^ 2 *
        (∑ k ∈ activeSupport r N R,
          (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k) *
        deriv (deriv φ) u₀ =
      ∑ k ∈ activeSupport r N R,
        (1 / 2) * c ^ 2 *
          ((y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k) *
          deriv (deriv φ) u₀ := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [macroGenerator_def, ← zero_add ((1 / 2) * c ^ 2 * _ * _), ← hdrift, hdrift_sum,
    hquad_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, sumInvSqRate_def,
    Finset.mul_sum (activeSupport r N R) (fun k ↦ (r k)⁻¹ ^ 2) (c ^ 3 * B₃ / (3 * (N : ℝ)))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hrk := hr_pos k
  have hrk0 := hrk.ne'
  set δ := c / ((N : ℝ) * r k)
  have hδ : 0 ≤ δ := div_nonneg hc (mul_pos hNpos hrk).le
  have hB₃_nn : 0 ≤ B₃ := (abs_nonneg _).trans (hB₃ k hk u₀ ⟨by linarith, by linarith⟩)
  have hshift (s : ℝ) :
      c * (∑ l ∈ activeSupport r N R, shiftCoord N k s y l / r l) = u₀ + s * δ := by
    classical
    dsimp only [u₀, δ]
    rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase (activeSupport r N R) _ hk,
      shiftCoord_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [Finset.sum_congr rfl fun l hl ↦ by
      rw [shiftCoord_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hl).1],
      add_div]
    field_simp [hN0, hrk0]; ring
  rw [hshift 1, one_mul, hshift (-1), neg_one_mul, ← sub_eq_add_neg]
  set E_pos := φ (u₀ + δ) - taylorWithinEval φ 2 univ u₀ (u₀ + δ)
  set E_neg := φ (u₀ - δ) - taylorWithinEval φ 2 univ u₀ (u₀ - δ)
  have hE_pos : |E_pos| ≤ B₃ * δ ^ 3 / 6 := by
    have hb := TauCeti.abs_sub_taylorWithinEval_le (f := φ) (n := 2) (M := B₃)
      (x₀ := u₀) (x := u₀ + δ) (fun t _ ↦ hφ.contDiffAt) fun t ht ↦
        hB₃ k hk t (by rw [uIoo_of_le (by linarith)] at ht; exact ⟨by linarith [ht.1], ht.2.le⟩)
    rw [add_sub_cancel_left, abs_of_nonneg hδ,
      show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num] at hb
    exact hb
  have hE_neg : |E_neg| ≤ B₃ * δ ^ 3 / 6 := by
    have hb := TauCeti.abs_sub_taylorWithinEval_le (f := φ) (n := 2) (M := B₃)
      (x₀ := u₀) (x := u₀ - δ) (fun t _ ↦ hφ.contDiffAt) fun t ht ↦
        hB₃ k hk t (by rw [uIoo_of_ge (by linarith)] at ht; exact ⟨ht.1.le, by linarith [ht.2]⟩)
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hδ,
      show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num] at hb
    exact hb
  have h1 : φ (u₀ + δ) - φ u₀ =
      deriv φ u₀ * δ + 1 / 2 * deriv (deriv φ) u₀ * δ ^ 2 + E_pos := by
    dsimp only [E_pos]; rw [TauCeti.taylorWithinEval_univ_two]; ring
  have h2 : φ (u₀ - δ) - φ u₀ =
      -deriv φ u₀ * δ + 1 / 2 * deriv (deriv φ) u₀ * δ ^ 2 + E_neg := by
    dsimp only [E_neg]; rw [TauCeti.taylorWithinEval_univ_two]; ring
  have hterm :
      (rateUp r N R k y * (φ (u₀ + δ) - φ u₀) + rateDown r N R k y * (φ (u₀ - δ) - φ u₀)) *
          (N : ℝ) ^ 2 -
        (-(N : ℝ) * c * deriv φ u₀ * coordDev r N R y k +
          1 / 2 * c ^ 2 *
            ((y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k) *
            deriv (deriv φ) u₀) =
      (rateUp r N R k y * E_pos + rateDown r N R k y * E_neg) * (N : ℝ) ^ 2 := by
    have hstep :
        (rateUp r N R k y * (deriv φ u₀ * δ + 1 / 2 * deriv (deriv φ) u₀ * δ ^ 2 + E_pos) +
          rateDown r N R k y * (-deriv φ u₀ * δ + 1 / 2 * deriv (deriv φ) u₀ * δ ^ 2 + E_neg)) *
            (N : ℝ) ^ 2 =
        (rateUp r N R k y - rateDown r N R k y) * ((N : ℝ) * c / r k) * deriv φ u₀ +
          (1 / 2) * (rateUp r N R k y + rateDown r N R k y) * (c ^ 2 / (r k) ^ 2) *
            deriv (deriv φ) u₀ +
          (rateUp r N R k y * E_pos + rateDown r N R k y * E_neg) * (N : ℝ) ^ 2 := by
      dsimp only [δ]; field_simp [hN0, hrk0]; ring
    rw [h1, h2, hstep, rateUp_sub_rateDown, rateUp_add_rateDown]; field_simp [hrk0]; ring
  change |(rateUp r N R k y * (φ (u₀ + δ) - φ u₀) + rateDown r N R k y * (φ (u₀ - δ) - φ u₀)) *
      (N : ℝ) ^ 2 - _| ≤ _
  rw [hterm, abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
  have hup_nn := rateUp_nonneg_of_inStateBox hrk.le hy
  have hdn_nn := rateDown_nonneg_of_inStateBox hr_inj hrk.le hN hR hy
  have habs_comb : |rateUp r N R k y * E_pos + rateDown r N R k y * E_neg| ≤
      (rateUp r N R k y + rateDown r N R k y) * (B₃ * δ ^ 3 / 6) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hup_nn, abs_mul, abs_of_nonneg hdn_nn]
    nlinarith [mul_le_mul_of_nonneg_left hE_pos hup_nn, mul_le_mul_of_nonneg_left hE_neg hdn_nn]
  calc |rateUp r N R k y * E_pos + rateDown r N R k y * E_neg| * (N : ℝ) ^ 2
      ≤ (2 * r k) * (B₃ * δ ^ 3 / 6) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (habs_comb.trans (mul_le_mul_of_nonneg_right
          (rateUp_add_rateDown_le_two_mul hr_inj hrk.le hN hR hy) (by positivity))) (sq_nonneg _)
    _ = c ^ 3 * B₃ / (3 * (N : ℝ)) * (r k)⁻¹ ^ 2 := by dsimp only [δ]; field_simp [hN0, hrk0]; ring

/-- **Equations `(3.34)` and `(3.38)`**: `macroGenerator` on
`y ↦ F (transformedProj r N R y)` cancels the `O(N)` drift identically. -/
theorem abs_macroGenerator_comp_transformedProj_sub_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {F : (ℕ → ℝ) → ℝ} {B₃ : ℝ}
    (hC3 : ContDiff ℝ 3 (fun u : ℝ ↦ F (u • empWeight r N R)))
    (hB₃ : ∀ u : ℝ, |iteratedDeriv 3 (fun v : ℝ ↦ F (v • empWeight r N R)) u| ≤ B₃)
    {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    let zSum := ∑ k ∈ activeSupport r N R, transformedProj r N R y k
    |macroGenerator r N R (fun z ↦ F (transformedProj r N R z)) y -
        (zSum * (1 - empDiffusionConst r N R * zSum) -
            (1 / 2) * (1 - 2 * empDiffusionConst r N R * zSum) *
              ∑ k ∈ activeSupport r N R, coordDev r N R y k / r k) *
          deriv (deriv (fun u : ℝ ↦ F (u • empWeight r N R)))
            (∑ l ∈ activeSupport r N R, y l / r l)| ≤
      (B₃ / (3 * (N : ℝ))) * sumInvSqRate r N R := by
  dsimp only
  have hDN_ne := (empDiffusionConst_pos hr_pos hr_inj hN hR).ne'
  have ht := abs_macroGenerator_comp_weighted_sum_le hr_pos hr_inj hN hR zero_le_one hC3 hy
    fun _ _ t _ ↦ hB₃ t
  rw [sum_transformedProj_eq_sum_div_rate hr_inj hN hR y]
  simp only [one_mul, one_pow, transformedProj_def] at ht ⊢
  have hq := quadratic_driftAligned_rate_sum_eq hr_pos hr_inj hN hR y
  rw [driftAlignedScalar_def] at hq
  have hcoeff : (1 / 2) * 1 * (∑ k ∈ activeSupport r N R,
        (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) / r k) =
      (∑ l ∈ activeSupport r N R, y l / r l) *
          (1 - empDiffusionConst r N R * ∑ l ∈ activeSupport r N R, y l / r l) -
        (1 / 2) * (1 - 2 * empDiffusionConst r N R * ∑ l ∈ activeSupport r N R, y l / r l) *
          ∑ k ∈ activeSupport r N R, coordDev r N R y k / r k :=
    mul_left_cancel₀ (pow_ne_zero 2 hDN_ne) (by linarith [hq])
  rwa [hcoeff] at ht

/-- Exact `C³` Taylor approximation of `macroGenerator` on `g ∘ driftAlignedScalar` (`(3.39)`),
requiring `|g'''| ≤ B₃` only on `[-1, 2]`. -/
theorem abs_macroGenerator_comp_driftAlignedScalar_taylor_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {B₃ : ℝ}
    (hB₃ : ∀ x ∈ Icc (-1 : ℝ) 2, |iteratedDeriv 3 g x| ≤ B₃)
    {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    let sCheck := driftAlignedScalar r N R y
    |macroGenerator r N R (fun z ↦ g (driftAlignedScalar r N R z)) y -
        (empDiffusionConst r N R * sCheck * (1 - sCheck) -
            (1 / 2) * (empDiffusionConst r N R) ^ 2 * (1 - 2 * sCheck) *
              ∑ k ∈ activeSupport r N R, coordDev r N R y k / r k) *
          deriv (deriv g) sCheck| ≤
      ((empDiffusionConst r N R) ^ 3 * B₃ / (3 * (N : ℝ))) * sumInvSqRate r N R := by
  dsimp only
  have hs := driftAlignedScalar_mem_Icc_of_inStateBox hr_pos hr_inj hN hR hy
  have ht := abs_macroGenerator_comp_weighted_sum_le hr_pos hr_inj hN hR
    (empDiffusionConst_pos hr_pos hr_inj hN hR).le hg hy fun k hk t ht_mem ↦ by
      have hstep := (empDiffusionConst_div_mul_rate_le_one hr_pos hr_inj hN hR hk).2
      rw [← driftAlignedScalar_def] at ht_mem
      exact hB₃ t ⟨by linarith [hs.1, ht_mem.1], by linarith [hs.2, ht_mem.2]⟩
  simp_rw [← driftAlignedScalar_def] at ht
  rwa [quadratic_driftAligned_rate_sum_eq hr_pos hr_inj hN hR y] at ht

/-- **Pointwise generator error bound `(3.42)`** on `inStateBox`. -/
theorem abs_macroGenerator_comp_driftAlignedScalar_sub_le (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {B₂ B₃ : ℝ}
    (hB₂ : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (deriv g) x| ≤ B₂)
    (hB₃ : ∀ x ∈ Icc (-1 : ℝ) 2, |iteratedDeriv 3 g x| ≤ B₃)
    {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    let sCheck := driftAlignedScalar r N R y
    |macroGenerator r N R (fun z ↦ g (driftAlignedScalar r N R z)) y -
        diffusionConst μ r * sCheck * (1 - sCheck) * deriv (deriv g) sCheck| ≤
      |empDiffusionConst r N R - diffusionConst μ r| * B₂ +
        (1 / 2) * B₂ * (empDiffusionConst r N R) ^ 2 *
          (∑ k ∈ activeSupport r N R, |coordDev r N R y k| / r k) +
        ((empDiffusionConst r N R) ^ 3 * B₃ / (3 * (N : ℝ))) * sumInvSqRate r N R := by
  dsimp only
  set sCheck := driftAlignedScalar r N R y
  set D_N := empDiffusionConst r N R
  set D := diffusionConst μ r
  have hs := driftAlignedScalar_mem_Icc_of_inStateBox hr_pos hr_inj hN hR hy
  have hB₂_s : |deriv (deriv g) sCheck| ≤ B₂ := hB₂ sCheck hs
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans hB₂_s
  have ht := abs_macroGenerator_comp_driftAlignedScalar_taylor_le hr_pos hr_inj hN hR hg hB₃ hy
  set T_mid := (D_N * sCheck * (1 - sCheck) -
    (1 / 2) * D_N ^ 2 * (1 - 2 * sCheck) * ∑ k ∈ activeSupport r N R, coordDev r N R y k / r k) *
    deriv (deriv g) sCheck
  have hs_prod : |sCheck * (1 - sCheck)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))]; nlinarith [hs.1, hs.2]
  have h1m2s : |1 - 2 * sCheck| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsum_abs : |∑ k ∈ activeSupport r N R, coordDev r N R y k / r k| ≤
      ∑ k ∈ activeSupport r N R, |coordDev r N R y k| / r k :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
      Finset.sum_congr rfl fun k _ ↦ by rw [abs_div, abs_of_pos (hr_pos k)]
  have hsum_nn : 0 ≤ ∑ k ∈ activeSupport r N R, |coordDev r N R y k| / r k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (hr_pos k).le
  have hmid_diff : |T_mid - D * sCheck * (1 - sCheck) * deriv (deriv g) sCheck| ≤
      |D_N - D| * B₂ +
        (1 / 2) * B₂ * D_N ^ 2 * ∑ k ∈ activeSupport r N R, |coordDev r N R y k| / r k := by
    rw [show T_mid - D * sCheck * (1 - sCheck) * deriv (deriv g) sCheck =
        (D_N - D) * (sCheck * (1 - sCheck)) * deriv (deriv g) sCheck -
          (1 / 2) * D_N ^ 2 * (1 - 2 * sCheck) *
            (∑ k ∈ activeSupport r N R, coordDev r N R y k / r k) * deriv (deriv g) sCheck by
      dsimp only [T_mid]; ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hs_prod (abs_nonneg _)) hB₂_s (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg D_N)]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1m2s (by positivity)) hsum_abs
        (abs_nonneg _) (by positivity)) hB₂_s
        (abs_nonneg _) (mul_nonneg (by positivity) hsum_nn)).trans_eq (by ring)
  linarith [abs_sub_le (macroGenerator r N R (fun z ↦ g (driftAlignedScalar r N R z)) y) T_mid
    (D * sCheck * (1 - sCheck) * deriv (deriv g) sCheck), ht, hmid_diff]

/-- Uniform state-box bound `(3.45)` on `|macroGenerator (g ∘ š^N) y|` valid at all `t ≥ 0`. -/
theorem abs_macroGenerator_comp_driftAlignedScalar_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {B₂ B₃ : ℝ}
    (hB₂ : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (deriv g) x| ≤ B₂)
    (hB₃ : ∀ x ∈ Icc (-1 : ℝ) 2, |iteratedDeriv 3 g x| ≤ B₃)
    {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    |macroGenerator r N R (fun z ↦ g (driftAlignedScalar r N R z)) y| ≤
      empDiffusionConst r N R * B₂ +
        ((empDiffusionConst r N R) ^ 3 * B₃ / (3 * (N : ℝ))) * sumInvSqRate r N R := by
  have hs := totalMass_mem_Icc_of_inStateBox hr_inj hN hR hy
  have hsCheck := driftAlignedScalar_mem_Icc_of_inStateBox hr_pos hr_inj hN hR hy
  have hDN := (empDiffusionConst_pos hr_pos hr_inj hN hR).le
  have ht := abs_macroGenerator_comp_driftAlignedScalar_taylor_le hr_pos hr_inj hN hR hg hB₃ hy
  dsimp only at ht
  set sCheck := driftAlignedScalar r N R y
  have hcoeff_eq :
      empDiffusionConst r N R * sCheck * (1 - sCheck) -
        (1 / 2) * (empDiffusionConst r N R) ^ 2 * (1 - 2 * sCheck) *
          ∑ k ∈ activeSupport r N R, coordDev r N R y k / r k =
      (1 / 2) * empDiffusionConst r N R *
        (sCheck * (1 - totalMass r N R y) + totalMass r N R y * (1 - sCheck)) := by
    rw [← quadratic_driftAligned_rate_sum_eq hr_pos hr_inj hN hR y,
      quadratic_driftAligned_symm_eq hr_pos hr_inj hN hR y]
  have hcoeff_abs : |(1 / 2) * empDiffusionConst r N R *
      (sCheck * (1 - totalMass r N R y) + totalMass r N R y * (1 - sCheck)) *
        deriv (deriv g) sCheck| ≤ empDiffusionConst r N R * B₂ := by
    have hmid_nn : 0 ≤ sCheck * (1 - totalMass r N R y) + totalMass r N R y * (1 - sCheck) := by
      nlinarith [hs.1, hs.2, hsCheck.1, hsCheck.2]
    have hmid_le : sCheck * (1 - totalMass r N R y) + totalMass r N R y * (1 - sCheck) ≤ 2 := by
      nlinarith [hs.1, hs.2, hsCheck.1, hsCheck.2]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hDN) hmid_nn)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hmid_le (by positivity)) (hB₂ sCheck hsCheck)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hcoeff_eq] at ht
  set Mid := (1 / 2) * empDiffusionConst r N R *
    (sCheck * (1 - totalMass r N R y) + totalMass r N R y * (1 - sCheck)) *
      deriv (deriv g) sCheck
  have htri := abs_add_le
    (macroGenerator r N R (fun z ↦ g (driftAlignedScalar r N R z)) y - Mid) Mid
  rw [sub_add_cancel] at htri
  linarith [htri, ht, hcoeff_abs]

private lemma sum_abs_coordDev_div_rate_le_sqrt_lyapunov {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    ∑ k ∈ activeSupport r N R, |coordDev r N R y k| / r k ≤
      Real.sqrt (sumInvSqRate r N R) * Real.sqrt (lyapunovFun r N R y) := by
  have hcs : (∑ k ∈ activeSupport r N R, (r k)⁻¹ * |coordDev r N R y k|) ^ 2 ≤
      sumInvSqRate r N R * ∑ k ∈ activeSupport r N R, (coordDev r N R y k) ^ 2 := by
    rw [sumInvSqRate_def]
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (activeSupport r N R)
      (fun k ↦ (r k)⁻¹) (fun k ↦ |coordDev r N R y k|)
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (hr_pos k).le),
    ← Real.sqrt_mul (sumInvSqRate_nonneg r N R)]
  refine Real.sqrt_le_sqrt ?_
  rw [show (∑ k ∈ activeSupport r N R, |coordDev r N R y k| / r k) =
      ∑ k ∈ activeSupport r N R, (r k)⁻¹ * |coordDev r N R y k| from
    Finset.sum_congr rfl fun _ _ ↦ div_eq_inv_mul _ _]
  exact hcs.trans (mul_le_mul_of_nonneg_left (sum_coordDev_sq_le_lyapunovFun hr_inj N R y)
    (sumInvSqRate_nonneg r N R))

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ_nn : ∀ ω, 0 ≤ φ ω) (hφ : Integrable φ P)
    (hsqrt : Integrable (fun ω ↦ Real.sqrt (φ ω)) P) :
    ∫ ω, Real.sqrt (φ ω) ∂P ≤ Real.sqrt (∫ ω, φ ω ∂P) := by
  apply Real.le_sqrt_of_sq_le
  set m : ℝ := ∫ ω, Real.sqrt (φ ω) ∂P
  have hnn : 0 ≤ ∫ ω, (Real.sqrt (φ ω) - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (Real.sqrt (φ ω) - m) ^ 2) =
      fun ω ↦ (φ ω - 2 * m * Real.sqrt (φ ω)) + m ^ 2 :=
    funext fun ω ↦ by have := Real.sq_sqrt (hφ_nn ω); nlinarith
  have hsub : Integrable (fun ω ↦ φ ω - 2 * m * Real.sqrt (φ ω)) P :=
    hφ.sub (hsqrt.const_mul (2 * m))
  rw [hexp, integral_add hsub (integrable_const (m ^ 2)),
    integral_sub hφ (hsqrt.const_mul (2 * m)), integral_const_mul, integral_const, probReal_univ,
    one_smul] at hnn
  change m ^ 2 ≤ ∫ ω, φ ω ∂P; nlinarith

/-- **Expected generator error bound `(3.43)`** under `moranLaw`. -/
theorem integral_abs_macroGenerator_sub_fwGen_le (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {B₂ B₃ : ℝ}
    (hB₂ : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (deriv g) x| ≤ B₂)
    (hB₃ : ∀ x ∈ Icc (-1 : ℝ) 2, |iteratedDeriv 3 g x| ≤ B₃) (t : ℝ≥0) :
    ∫ ω, |macroGenerator r N R (fun z ↦ g (driftAlignedScalar r N R z))
            (moranCoordProcess r N R t ω) -
          diffusionConst μ r * driftAlignedProcess r N R t ω *
            (1 - driftAlignedProcess r N R t ω) *
            deriv (deriv g) (driftAlignedProcess r N R t ω)|
        ∂(moranLaw N R μ₀) ≤
      |empDiffusionConst r N R - diffusionConst μ r| * B₂ +
        (1 / 2) * B₂ * (empDiffusionConst r N R) ^ 2 *
          Real.sqrt (assumptionRatio r N R +
            sumInvSqRate r N R * Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ))) +
        ((empDiffusionConst r N R) ^ 3 * B₃ / (3 * (N : ℝ))) * sumInvSqRate r N R := by
  have hR_nn : ∀ i < N, 0 ≤ R i := fun i hi ↦ let ⟨k, hk⟩ := hR i hi; hk ▸ (hr_pos k).le
  have _ : IsProbabilityMeasure (moranLaw N R μ₀) := isProbabilityMeasure_moranLaw hR_nn μ₀
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0 ⟨le_rfl, zero_le_one⟩)
  set C₀ : ℝ := |empDiffusionConst r N R - diffusionConst μ r| * B₂ +
    ((empDiffusionConst r N R) ^ 3 * B₃ / (3 * (N : ℝ))) * sumInvSqRate r N R
  set C₁ : ℝ := (1 / 2) * B₂ * (empDiffusionConst r N R) ^ 2 * Real.sqrt (sumInvSqRate r N R)
  let err : MoranConfig N → ℝ := fun σ ↦
    |macroGenerator r N R (fun z ↦ g (driftAlignedScalar r N R z)) (configCoord r N R σ) -
      diffusionConst μ r * driftAlignedScalar r N R (configCoord r N R σ) *
        (1 - driftAlignedScalar r N R (configCoord r N R σ)) *
        deriv (deriv g) (driftAlignedScalar r N R (configCoord r N R σ))|
  let sqL : MoranConfig N → ℝ := fun σ ↦ Real.sqrt (lyapunovFun r N R (configCoord r N R σ))
  have herr_int := integrable_comp_moranPath hR_nn μ₀ err t
  have hsqL_int := integrable_comp_moranPath hR_nn μ₀ sqL t
  have hL_int := integrable_comp_moranPath hR_nn μ₀
    (fun σ ↦ lyapunovFun r N R (configCoord r N R σ)) t
  have hpt (σ : MoranConfig N) : err σ ≤ C₀ + C₁ * sqL σ := by
    have h1 := abs_macroGenerator_comp_driftAlignedScalar_sub_le μ hr_pos hr_inj hN hR hg hB₂ hB₃
      (inStateBox_configCoord r N R σ)
    have hmul := mul_le_mul_of_nonneg_left
      (sum_abs_coordDev_div_rate_le_sqrt_lyapunov hr_pos hr_inj N R (configCoord r N R σ))
      (show 0 ≤ (1 / 2) * B₂ * (empDiffusionConst r N R) ^ 2 by positivity)
    dsimp only [err, C₀, C₁, sqL] at h1 ⊢; linarith
  have hint_le : ∫ ω, err (moranPath N t ω) ∂(moranLaw N R μ₀) ≤
      C₀ + C₁ * ∫ ω, sqL (moranPath N t ω) ∂(moranLaw N R μ₀) := by
    refine (integral_mono herr_int ((integrable_const C₀).add (hsqL_int.const_mul C₁))
      fun ω ↦ hpt (moranPath N t ω)).trans_eq ?_
    change ∫ ω, C₀ + C₁ * sqL (moranPath N t ω) ∂(moranLaw N R μ₀) = _
    rw [integral_add (integrable_const C₀) (hsqL_int.const_mul C₁), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hsqrt_le := integral_sqrt_le_sqrt_integral (fun _ ↦ lyapunovFun_nonneg r N R _) hL_int
    hsqL_int
  have hcomb : Real.sqrt (sumInvSqRate r N R) *
        Real.sqrt (∫ ω, lyapunovFun r N R (moranCoordProcess r N R t ω) ∂(moranLaw N R μ₀)) ≤
      Real.sqrt (assumptionRatio r N R +
        sumInvSqRate r N R * Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ))) := by
    rw [← Real.sqrt_mul (sumInvSqRate_nonneg r N R)]
    refine Real.sqrt_le_sqrt ?_
    refine (mul_le_mul_of_nonneg_left
      (integral_lyapunovFun_moranCoordProcess_le_add_exp hr_pos hr_inj hN hR μ₀ t)
      (sumInvSqRate_nonneg r N R)).trans_eq ?_
    rw [assumptionRatio_def]; ring
  simp_rw [moranCoordProcess_def] at hcomb
  simp_rw [driftAlignedProcess_def, moranCoordProcess_def]
  change ∫ ω, err (moranPath N t ω) ∂(moranLaw N R μ₀) ≤ _
  have hstep : C₁ * ∫ ω, sqL (moranPath N t ω) ∂(moranLaw N R μ₀) ≤
      (1 / 2) * B₂ * (empDiffusionConst r N R) ^ 2 *
        Real.sqrt (assumptionRatio r N R +
          sumInvSqRate r N R * Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ))) :=
    (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans
      ((by dsimp only [C₁]; ring : C₁ * _ = _).le.trans
        (mul_le_mul_of_nonneg_left hcomb (by positivity)))
  dsimp only [C₀] at hint_le; linarith

/-- Deterministic comparison `M_N^{(-2)} / N ≤ assumptionRatio` (paired with `(3.44)`) for `N ≥ 1`.
-/
theorem sumInvSqRate_div_nat_le_assumptionRatio {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) :
    sumInvSqRate r N R / (N : ℝ) ≤ assumptionRatio r N R := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_pos : 0 < minRate r N R := minRate_pos hr_pos hN hR
  calc sumInvSqRate r N R / (N : ℝ)
      = (minRate r N R * sumInvSqRate r N R) / ((N : ℝ) * minRate r N R) := by
          field_simp [hNpos.ne', hm_pos.ne']
    _ ≤ (sumRate r N R * sumInvSqRate r N R) / ((N : ℝ) * minRate r N R) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (minRate_le_sumRate (fun k ↦ (hr_pos k).le) N R)
            (sumInvSqRate_nonneg r N R)) (mul_pos hNpos hm_pos).le
    _ = assumptionRatio r N R := (assumptionRatio_def r N R).symm

/-- Under `AssumptionOne μ r`, `sumInvSqRate r N R / (N : ℝ) → 0` almost surely. -/
theorem ae_tendsto_sumInvSqRate_div_nat {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r, Tendsto (fun N : ℕ ↦ sumInvSqRate r N R / (N : ℝ)) atTop (𝓝 0) := by
  filter_upwards [ae_mem_range_disorderLaw μ r, (assumptionOne_iff.mp h).2.2.2]
    with R hR_range hratio
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio
    (Eventually.of_forall fun N ↦ div_nonneg (sumInvSqRate_nonneg r N R) (Nat.cast_nonneg N))
    (by filter_upwards [eventually_ge_atTop 1] with N hN
        exact sumInvSqRate_div_nat_le_assumptionRatio h.pos hN (fun i _ ↦ hR_range i))

private lemma exists_contDiff_three_bounds {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) :
    ∃ B₂ ≥ 0, ∃ B₃ ≥ 0, (∀ x ∈ Icc (0 : ℝ) 1, |deriv (deriv g) x| ≤ B₂) ∧
      (∀ x ∈ Icc (-1 : ℝ) 2, |iteratedDeriv 3 g x| ≤ B₃) := by
  have hd2_cont : Continuous (deriv (deriv g)) := by
    have h2 := hg.continuous_iteratedDeriv 2 (by decide)
    rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hd3_cont : Continuous (iteratedDeriv 3 g) := hg.continuous_iteratedDeriv 3 (by decide)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont.continuousOn
  obtain ⟨B₃, hB₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hd3_cont.continuousOn
  exact ⟨max B₂ 0, le_max_right _ _, max B₃ 0, le_max_right _ _,
    fun x hx ↦ (Real.norm_eq_abs _ ▸ hB₂ x hx).trans (le_max_left _ _),
    fun x hx ↦ (Real.norm_eq_abs _ ▸ hB₃ x hx).trans (le_max_left _ _)⟩

/-- **Pointwise-in-`(0, ∞)` `L¹` generator convergence (`(3.32)` via `(3.43)`)**. -/
theorem ae_tendsto_generator_error_pos {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        {g : ℝ → ℝ}, ContDiff ℝ 3 g → ∀ {t : ℝ≥0}, 0 < t →
        Tendsto (fun N ↦
          ∫ ω, |macroGenerator r N R (fun z ↦ g (driftAlignedScalar r N R z))
                  (moranCoordProcess r N R t ω) -
                diffusionConst μ r * driftAlignedProcess r N R t ω *
                  (1 - driftAlignedProcess r N R t ω) *
                  deriv (deriv g) (driftAlignedProcess r N R t ω)|
              ∂(moranLaw N R (μ₀ N))) atTop (𝓝 0) := by
  have hr_pos := h.pos
  have hr_inj := h.injective
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_empDiffusionConst h,
    (assumptionOne_iff.mp h).2.2.2, ae_tendsto_sumInvSqRate_div_nat h]
    with R hR_range hDN hratio hinv_div
  intro μ₀ _ g hg t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  obtain ⟨k₀, hk₀⟩ := hR_range 0
  have hR0_pos : 0 < R 0 := hk₀ ▸ hr_pos k₀
  obtain ⟨B₂, hB₂_nn, B₃, _, hB₂, hB₃⟩ := exists_contDiff_three_bounds hg
  set U : ℕ → ℝ := fun N ↦
    |empDiffusionConst r N R - diffusionConst μ r| * B₂ +
      (1 / 2) * B₂ * (empDiffusionConst r N R) ^ 2 *
        Real.sqrt ((1 + (2 * R 0 * (t : ℝ))⁻¹) * assumptionRatio r N R) +
      ((empDiffusionConst r N R) ^ 3 * B₃ / 3) * (sumInvSqRate r N R / (N : ℝ))
  have hU_tend : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ |empDiffusionConst r N R - diffusionConst μ r| * B₂)
        atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_mul] using
        ((hDN.sub_const (diffusionConst μ r)).abs).mul_const B₂
    have hc_rat : Tendsto (fun N ↦ (1 + (2 * R 0 * (t : ℝ))⁻¹) * assumptionRatio r N R)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hratio.const_mul (1 + (2 * R 0 * (t : ℝ))⁻¹)
    have hsq : Tendsto (fun N ↦
        Real.sqrt ((1 + (2 * R 0 * (t : ℝ))⁻¹) * assumptionRatio r N R)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp hc_rat
    have h2 : Tendsto (fun N ↦ (1 / 2) * B₂ * (empDiffusionConst r N R) ^ 2 *
        Real.sqrt ((1 + (2 * R 0 * (t : ℝ))⁻¹) * assumptionRatio r N R)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (((hDN.pow 2).const_mul ((1 / 2) * B₂)).mul hsq)
    have h3 : Tendsto (fun N ↦ ((empDiffusionConst r N R) ^ 3 * B₃ / 3) *
        (sumInvSqRate r N R / (N : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((((hDN.pow 3).mul_const B₃).div_const 3).mul hinv_div)
    simpa only [add_zero] using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_tend
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hR_N : ∀ i < N, R i ∈ Set.range r := fun i _ ↦ hR_range i
  have hm_pos := minRate_pos hr_pos hN hR_N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_ge : R 0 ≤ sumRate r N R := by
    rw [← hk₀, sumRate_def]
    exact Finset.single_le_sum (fun k _ ↦ (hr_pos k).le)
      (mem_activeSupport_of_eq hr_inj hN hk₀.symm)
  have hsum_pos : 0 < sumRate r N R := lt_of_lt_of_le hR0_pos hsum_ge
  have hexp_inv : Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ)) ≤
      (2 * ((N : ℝ) * minRate r N R) * (t : ℝ))⁻¹ := by
    rw [show -2 * (N : ℝ) * minRate r N R * (t : ℝ) =
        -(2 * ((N : ℝ) * minRate r N R) * (t : ℝ)) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity)
      (by linarith [Real.add_one_le_exp (2 * ((N : ℝ) * minRate r N R) * (t : ℝ))])
  have hexp_le : sumInvSqRate r N R * Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ)) ≤
      (2 * R 0 * (t : ℝ))⁻¹ * assumptionRatio r N R := by
    calc sumInvSqRate r N R * Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ))
        ≤ sumInvSqRate r N R * (2 * ((N : ℝ) * minRate r N R) * (t : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_inv (sumInvSqRate_nonneg r N R)
      _ = (2 * sumRate r N R * (t : ℝ))⁻¹ * assumptionRatio r N R := by
          rw [assumptionRatio_def]; field_simp [hsum_pos.ne', hN_pos.ne', hm_pos.ne', ht_pos.ne']
      _ ≤ (2 * R 0 * (t : ℝ))⁻¹ * assumptionRatio r N R := by
          refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by nlinarith)) ?_
          rw [assumptionRatio_def]
          exact div_nonneg (mul_nonneg hsum_pos.le (sumInvSqRate_nonneg r N R)) (by positivity)
  refine (integral_abs_macroGenerator_sub_fwGen_le μ hr_pos hr_inj hN hR_N (μ₀ N) hg
    hB₂ hB₃ t).trans ?_
  have hsqrt_mono : Real.sqrt (assumptionRatio r N R +
        sumInvSqRate r N R * Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ))) ≤
      Real.sqrt ((1 + (2 * R 0 * (t : ℝ))⁻¹) * assumptionRatio r N R) :=
    Real.sqrt_le_sqrt (by linarith)
  dsimp only [U]
  rw [show ((empDiffusionConst r N R) ^ 3 * B₃ / (3 * (N : ℝ))) * sumInvSqRate r N R =
      ((empDiffusionConst r N R) ^ 3 * B₃ / 3) * (sumInvSqRate r N R / (N : ℝ)) by ring]
  linarith [mul_le_mul_of_nonneg_left hsqrt_mono
    (show 0 ≤ (1 / 2) * B₂ * (empDiffusionConst r N R) ^ 2 by positivity)]

/-- **`[0, T]`-integrated `L¹` generator convergence** under `AssumptionOne μ r`. -/
theorem ae_tendsto_intervalIntegral_generator_error {μ : PMF ℕ} {r : ℕ → ℝ}
    (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        {g : ℝ → ℝ}, ContDiff ℝ 3 g → ∀ (T : ℝ≥0),
        Tendsto (fun N ↦ ∫ u in (0 : ℝ)..(T : ℝ),
          ∫ ω, |macroGenerator r N R (fun z ↦ g (driftAlignedScalar r N R z))
                  (moranCoordProcess r N R u.toNNReal ω) -
                diffusionConst μ r * driftAlignedProcess r N R u.toNNReal ω *
                  (1 - driftAlignedProcess r N R u.toNNReal ω) *
                  deriv (deriv g) (driftAlignedProcess r N R u.toNNReal ω)|
              ∂(moranLaw N R (μ₀ N))) atTop (𝓝 0) := by
  have hr_pos := h.pos
  have hr_inj := h.injective
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_empDiffusionConst h,
    ae_tendsto_sumInvSqRate_div_nat h, ae_tendsto_generator_error_pos h]
    with R hR_range hDN hinv_div hpt_pos
  intro μ₀ _ g hg T
  obtain ⟨B₂, hB₂_nn, B₃, hB₃_nn, hB₂, hB₃⟩ := exists_contDiff_three_bounds hg
  obtain ⟨M_D, hM_D⟩ := (hDN.abs.bddAbove_range).exists_ge 0
  obtain ⟨M_J, hM_J⟩ := (hinv_div.abs.bddAbove_range).exists_ge 0
  set C_dom : ℝ := M_D * B₂ + (M_D ^ 3 * B₃ / 3) * M_J + diffusionConst μ r * B₂
  let errCfg (N : ℕ) (σ : MoranConfig (N + 1)) : ℝ :=
    |macroGenerator r (N + 1) R (fun z ↦ g (driftAlignedScalar r (N + 1) R z))
        (configCoord r (N + 1) R σ) -
      diffusionConst μ r * driftAlignedScalar r (N + 1) R (configCoord r (N + 1) R σ) *
        (1 - driftAlignedScalar r (N + 1) R (configCoord r (N + 1) R σ)) *
        deriv (deriv g) (driftAlignedScalar r (N + 1) R (configCoord r (N + 1) R σ))|
  suffices hshift : Tendsto (fun N ↦ ∫ u in (0 : ℝ)..(T : ℝ),
      ∫ ω, errCfg N (moranPath (N + 1) u.toNNReal ω) ∂(moranLaw (N + 1) R (μ₀ (N + 1))))
      atTop (𝓝 (∫ _ in (0 : ℝ)..(T : ℝ), (0 : ℝ))) by
    simp_rw [driftAlignedProcess_def, moranCoordProcess_def]
    dsimp only [errCfg] at hshift
    rw [intervalIntegral.integral_zero] at hshift
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ C_dom) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun N ↦ ?_
    have hR_nn : ∀ i < N + 1, 0 ≤ R i := fun i _ ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (hr_pos k).le
    have _ : IsProbabilityMeasure (moranLaw (N + 1) R (μ₀ (N + 1))) :=
      isProbabilityMeasure_moranLaw hR_nn (μ₀ (N + 1))
    have hm_joint : Measurable (fun p : ℝ × ((ℕ → ℝ≥0) × (ℕ → MoranConfig (N + 1))) ↦
        errCfg N (moranPath (N + 1) p.1.toNNReal p.2)) :=
      (Measurable.of_discrete (f := errCfg N)).comp ((measurable_moranPath (N + 1)).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
    exact hm_joint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · refine Eventually.of_forall fun N ↦ Eventually.of_forall fun u _ ↦ ?_
    have hR_N : ∀ i < N + 1, R i ∈ Set.range r := fun i _ ↦ hR_range i
    have hR_nn : ∀ i < N + 1, 0 ≤ R i := fun i _ ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (hr_pos k).le
    have _ : IsProbabilityMeasure (moranLaw (N + 1) R (μ₀ (N + 1))) :=
      isProbabilityMeasure_moranLaw hR_nn (μ₀ (N + 1))
    have hDN_le : empDiffusionConst r (N + 1) R ≤ M_D :=
      (le_abs_self _).trans (hM_D.2 _ ⟨N + 1, rfl⟩)
    have hDN_nn := empDiffusionConst_nonneg (fun k ↦ (hr_pos k).le) (N + 1) R
    have hJ_le : sumInvSqRate r (N + 1) R / ((N + 1 : ℕ) : ℝ) ≤ M_J :=
      (le_abs_self _).trans (hM_J.2 _ ⟨N + 1, rfl⟩)
    have hM_D0 : 0 ≤ M_D := hM_D.1
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    refine (integral_mono (integrable_comp_moranPath hR_nn (μ₀ (N + 1)) (errCfg N) u.toNNReal)
      (integrable_const C_dom) fun ω ↦ ?_).trans_eq (by simp)
    have h1 := abs_macroGenerator_comp_driftAlignedScalar_le hr_pos hr_inj (by omega) hR_N
      hg hB₂ hB₃ (inStateBox_configCoord r (N + 1) R (moranPath (N + 1) u.toNNReal ω))
    have hs := driftAlignedScalar_mem_Icc_of_inStateBox hr_pos hr_inj (by omega) hR_N
      (inStateBox_configCoord r (N + 1) R (moranPath (N + 1) u.toNNReal ω))
    have hD_nn := (diffusionConst_pos h).le
    set sVal := driftAlignedScalar r (N + 1) R
      (configCoord r (N + 1) R (moranPath (N + 1) u.toNNReal ω))
    have h2 : |diffusionConst μ r * sVal * (1 - sVal) * deriv (deriv g) sVal| ≤
        diffusionConst μ r * B₂ := by
      rw [mul_assoc (diffusionConst μ r) sVal (1 - sVal), abs_mul,
        abs_of_nonneg (mul_nonneg hD_nn (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)))]
      exact (mul_le_mul (mul_le_of_le_one_right hD_nn (by nlinarith [hs.1, hs.2]))
        (hB₂ sVal hs) (abs_nonneg _) hD_nn).trans_eq (by ring)
    have hrem : ((empDiffusionConst r (N + 1) R) ^ 3 * B₃ / (3 * ((N + 1 : ℕ) : ℝ))) *
        sumInvSqRate r (N + 1) R ≤ (M_D ^ 3 * B₃ / 3) * M_J := by
      rw [show ((empDiffusionConst r (N + 1) R) ^ 3 * B₃ / (3 * ((N + 1 : ℕ) : ℝ))) *
          sumInvSqRate r (N + 1) R =
        ((empDiffusionConst r (N + 1) R) ^ 3 * B₃ / 3) *
          (sumInvSqRate r (N + 1) R / ((N + 1 : ℕ) : ℝ)) by ring]
      exact mul_le_mul
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hDN_nn hDN_le 3) hB₃_nn) (by norm_num))
        hJ_le (div_nonneg (sumInvSqRate_nonneg _ _ _) (Nat.cast_nonneg _)) (by positivity)
    have hg1 : empDiffusionConst r (N + 1) R * B₂ ≤ M_D * B₂ :=
      mul_le_mul_of_nonneg_right hDN_le hB₂_nn
    dsimp only [errCfg, C_dom]
    linarith [abs_sub
      (macroGenerator r (N + 1) R (fun z ↦ g (driftAlignedScalar r (N + 1) R z))
        (configCoord r (N + 1) R (moranPath (N + 1) u.toNNReal ω)))
      (diffusionConst μ r * sVal * (1 - sVal) * deriv (deriv g) sVal), h1, h2, hrem, hg1]
  · refine Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le T.coe_nonneg] at hu
    have hlim := (tendsto_add_atTop_iff_nat 1).mpr (hpt_pos μ₀ hg (Real.toNNReal_pos.mpr hu.1))
    simpa only [driftAlignedProcess_def, moranCoordProcess_def] using hlim

/-- **Genuine-carrier counterexample to Lemma 3.2 without initial-distribution convergence**:
starting the quenched Moran model of size `N + 1` (`R_i ≡ 1`, `D = 1`) at all-type-`0`
configurations (`σ_N ≡ false`) while comparing against the `δ_1`-started Fisher–Wright semigroup
and process (`D = 1`) satisfies `(3.31)`–`(3.32)` at **all** `t ≥ 0` with identically zero
generator discrepancy and exact Dynkin martingales, yet fails one-time fidi convergence (`0 ≠
  1`). -/
theorem exists_counterexample_lemma_3_2_missing_init :
    let r : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let R : ℕ → ℝ := fun _ ↦ 1
    let P : ∀ N, Measure ((ℕ → ℝ≥0) × (ℕ → MoranConfig (N + 1))) :=
      fun N ↦ moranLawDirac (N + 1) R (fun _ ↦ false)
    let Y : ∀ N, ℝ≥0 → ((ℕ → ℝ≥0) × (ℕ → MoranConfig (N + 1))) → (ℕ → ℝ) :=
      fun N ↦ moranCoordProcess r (N + 1) R
    let η : ℕ → (ℕ → ℝ) → unitInterval := fun N ↦ driftAlignedScalarIcc r (N + 1) R
    let S : ContractionSemigroup C(unitInterval, ℝ) := fwSemigroup (zero_le_one : (0 : ℝ) ≤ 1)
    let hcore := hasCore_fwSemigroup_poly (zero_le_one : (0 : ℝ) ≤ 1)
    let ν₀ : ProbabilityMeasure unitInterval := diracProba (1 : unitInterval)
    (∀ N, IsProbabilityMeasure (P N)) ∧
    (∀ N, Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → MoranConfig (N + 1))) ↦
      η N (Y N p.1 p.2))) ∧
    (∀ (ψ : C(unitInterval, ℝ)) (hψ : ψ ∈ unitIntervalPolySubmodule) (T : ℝ≥0),
      ∃ (ψ_N g_N : ℕ → (ℕ → ℝ) → ℝ) (M_g : ℝ),
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ ψ_N N (Y N u ω)) (P N)) ∧
        (∀ u ∈ Icc (0 : ℝ≥0) T,
          Tendsto (fun N ↦ ∫ ω, |ψ_N N (Y N u ω) - ψ (η N (Y N u ω))| ∂P N) atTop (𝓝 0)) ∧
        (∀ N, Measurable
          (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → MoranConfig (N + 1))) ↦ g_N N (Y N p.1 p.2))) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ g_N N (Y N u ω)) (P N)) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, (∫ ω, |g_N N (Y N u ω)| ∂P N) ≤ M_g) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T,
          ∫ ω, |g_N N (Y N u ω) -
            S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain hψ⟩
              (η N (Y N u ω))| ∂P N = 0) ∧
        ∀ (N k : ℕ) (ts : Fin k → ℝ≥0) (s₁ s₂ : ℝ≥0),
          (∀ i, ts i ≤ s₁) → s₁ ≤ s₂ → s₂ ≤ T → ∀ f : Fin k → C(unitInterval, ℝ),
            ∫ ω, (∏ i, f i (η N (Y N (ts i) ω))) *
              (ψ_N N (Y N s₂ ω) - ψ_N N (Y N s₁ ω) -
                ∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N N (Y N u.toNNReal ω)) ∂P N = 0) ∧
    (∃ h : Fin 1 → C(unitInterval, ℝ),
      ¬ Tendsto (fun N ↦ ∫ ω, (∏ i, h i (η N (Y N 0 ω))) ∂P N) atTop
          (𝓝 (semigroupFidiExpect S ν₀ 1 (fun _ ↦ 0) h)) ∧
      ¬ Tendsto (fun N ↦ ∫ ω, (∏ i, h i (η N (Y N 0 ω))) ∂P N) atTop
          (𝓝 (∫ ω, (∏ i, h i (fwProcess (zero_le_one : (0 : ℝ) ≤ 1) ν₀ 0 ω))
            ∂(fwPathLaw (zero_le_one : (0 : ℝ) ≤ 1) ν₀)))) := by
  intro r R P Y η S hcore ν₀
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp only [r]; positivity
  have hr_inj : Function.Injective r := fun j k hjk ↦ by
    dsimp only [r] at hjk; exact_mod_cast add_right_cancel hjk
  have hR_nn : ∀ N, ∀ i < N + 1, 0 ≤ R i := fun _ _ _ ↦ zero_le_one
  have hR_range : ∀ N, ∀ i < N + 1, R i ∈ Set.range r := fun _ _ _ ↦ ⟨0, by simp [r, R]⟩
  have hP_prob : ∀ N, IsProbabilityMeasure (P N) := fun N ↦
    isProbabilityMeasure_moranLawDirac (hR_nn N) _
  have hσ0 : ∀ N, configCoord r (N + 1) R (fun _ : Fin (N + 1) ↦ false) = 0 := fun N ↦ by
    funext k; simp [configCoord_def]
  have h0_exp : ∀ N, ∫ ω, driftAlignedProcess r (N + 1) R 0 ω ∂P N = 0 := fun N ↦ by
    dsimp only [P]
    simp_rw [driftAlignedProcess_def, moranCoordProcess_def, moranPath_def]
    rw [moranLawDirac_of_nonneg (hR_nn N), integral_uniformizedCTMC_eq_exp_smul_mulVec _ _ _ 0
      (fun σ ↦ driftAlignedScalar r (N + 1) R (configCoord r (N + 1) R σ))]
    simp [hσ0 N, driftAlignedScalar_def]
  have hae_zero : ∀ N (u : ℝ≥0), ∀ᵐ ω ∂P N,
      driftAlignedProcess r (N + 1) R u ω = 0 ∧ Y N u ω = 0 := by
    intro N u
    have _ := hP_prob N
    have hmean : ∫ ω, driftAlignedProcess r (N + 1) R u ω ∂P N = 0 := by
      have h0' := h0_exp N; dsimp only [P] at h0' ⊢; rw [moranLawDirac_def] at h0' ⊢
      exact (integral_driftAlignedProcess_eq_zero_time hr_pos hr_inj (by omega) (hR_range N) _
        u).trans h0'
    have hint : Integrable (fun ω ↦ driftAlignedProcess r (N + 1) R u ω) (P N) := by
      simpa only [P, moranLawDirac_def, driftAlignedProcess_def, moranCoordProcess_def] using
        integrable_comp_moranPath (hR_nn N) (Measure.dirac _)
          (fun σ ↦ driftAlignedScalar r (N + 1) R (configCoord r (N + 1) R σ)) u
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω ↦
        (driftAlignedProcess_mem_Icc hr_pos hr_inj (by omega) (hR_range N) u ω).1) hint).mp hmean
    filter_upwards [hae0] with ω hω0
    refine ⟨hω0, funext fun k ↦ ?_⟩
    dsimp only [Y]; rw [moranCoordProcess_def, Pi.zero_apply]
    by_cases hk : k ∈ activeSupport r (N + 1) R
    · have hsum0 : ∑ l ∈ activeSupport r (N + 1) R,
          configCoord r (N + 1) R (moranPath (N + 1) u ω) l / r l = 0 := by
        have hD := (empDiffusionConst_pos hr_pos hr_inj (by omega) (hR_range N)).ne'
        rw [driftAlignedProcess_def, moranCoordProcess_def, driftAlignedScalar_def] at hω0
        exact (mul_eq_zero.mp hω0).resolve_left hD
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        div_nonneg (configCoord_nonneg r (N + 1) R _ l) (hr_pos l).le).mp hsum0 k hk
      exact (div_eq_zero_iff.mp hterm0).resolve_right (hr_pos k).ne'
    · exact configCoord_eq_zero_of_not_mem_activeSupport hr_inj _ hk
  refine ⟨hP_prob, fun N ↦ measurable_driftAlignedProcessIcc r (N + 1) R, fun ψ hψ T ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := (mem_unitIntervalPolySubmodule_iff ψ).mp hψ
    let ψ_N : ℕ → (ℕ → ℝ) → ℝ := fun N y ↦ p.eval (driftAlignedScalar r (N + 1) R y)
    let g_N : ℕ → (ℕ → ℝ) → ℝ := fun N y ↦ macroGenerator r (N + 1) R (ψ_N N) y
    have hψ_N_eq : ∀ N u ω, ψ_N N (Y N u ω) =
        (p.toContinuousMapOn unitInterval) (η N (Y N u ω)) := fun N u ω ↦ by
      dsimp only [ψ_N, Y, η]
      rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        coe_driftAlignedScalarIcc_of_inStateBox hr_pos hr_inj (by omega) (hR_range N)
          (inStateBox_moranCoordProcess r (N + 1) R u ω)]
    have hg_ae0 : ∀ N u, ∀ᵐ ω ∂P N, g_N N (Y N u ω) = 0 ∧
        S.toStronglyContinuousSemigroup.generator ⟨p.toContinuousMapOn unitInterval,
          hcore.le_domain hψ⟩ (η N (Y N u ω)) = 0 := by
      intro N u
      filter_upwards [hae_zero N u] with ω ⟨hω0, hy0⟩
      have hm0 : g_N N (Y N u ω) = 0 := by
        dsimp only [g_N]; rw [hy0, macroGenerator_def]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [rateUp_def, rateDown_def]
      have hη0 : (η N (Y N u ω) : ℝ) = 0 := by
        dsimp only [Y, η]
        rw [← driftAlignedProcessIcc_def,
          coe_driftAlignedProcessIcc hr_pos hr_inj (by omega) (hR_range N), hω0]
      have hdom : S.toStronglyContinuousSemigroup.generator
          ⟨p.toContinuousMapOn unitInterval, hcore.le_domain hψ⟩ =
          S.toStronglyContinuousSemigroup.generator
          ⟨p.toContinuousMapOn unitInterval,
            poly_mem_domain_fwSemigroup (zero_le_one : (0 : ℝ) ≤ 1) p⟩ := rfl
      exact ⟨hm0, by rw [hdom, generator_fwSemigroup_poly (zero_le_one : (0 : ℝ) ≤ 1) p, hη0]; ring⟩
    refine ⟨ψ_N, g_N, 0,
      fun N u _ ↦ by
        simpa only [P, Y, moranLawDirac_def, moranCoordProcess_def] using
          integrable_comp_moranPath (hR_nn N) (Measure.dirac _)
            (fun σ ↦ ψ_N N (configCoord r (N + 1) R σ)) u,
      fun u _ ↦ by simp [hψ_N_eq],
      fun N ↦ by
        simpa only [Y, moranCoordProcess_def, Function.comp_def] using
          (Measurable.of_discrete
            (f := fun σ ↦ g_N N (configCoord r (N + 1) R σ))).comp (measurable_moranPath (N + 1)),
      fun N u _ ↦ by
        simpa only [P, Y, moranLawDirac_def, moranCoordProcess_def] using
          integrable_comp_moranPath (hR_nn N) (Measure.dirac _)
            (fun σ ↦ g_N N (configCoord r (N + 1) R σ)) u,
      fun N u _ ↦ by
        have h0 : ∫ ω, |g_N N (Y N u ω)| ∂P N = 0 :=
          integral_eq_zero_of_ae ((hg_ae0 N u).mono fun _ hω ↦ by simp [hω.1])
        linarith,
      fun N u _ ↦ integral_eq_zero_of_ae ((hg_ae0 N u).mono fun _ hω ↦ by simp [hω.1, hω.2]),
      fun N k ts s₁ s₂ hts hs₁₂ _ f ↦ ?_⟩
    have hdyn := integral_mul_dynkin_uniformizedCTMC_eq_zero (moranGenerator (N + 1) R)
      (isMarkovGenerator_moranGenerator (hR_nn N)) (Measure.dirac (fun _ : Fin (N + 1) ↦ false))
      ts hts hs₁₂ (fun i σ ↦ f i (η N (configCoord r (N + 1) R σ)))
      (fun σ ↦ ψ_N N (configCoord r (N + 1) R σ))
    rw [funext (moranGenerator_mulVec_comp_configCoord hr_inj (by omega)
      (hR_range N) (ψ_N N))] at hdyn
    simpa only [P, Y, moranLawDirac_def, moranLaw_of_nonneg (hR_nn N), moranCoordProcess_def,
      moranPath_def] using hdyn
  · let h : Fin 1 → C(unitInterval, ℝ) := fun _ ↦ ⟨Subtype.val, continuous_subtype_val⟩
    have hL : (fun N ↦ ∫ ω, (∏ i, h i (η N (Y N 0 ω))) ∂P N) = fun _ ↦ (0 : ℝ) := by
      funext N
      simp only [Fin.prod_univ_one, h, ContinuousMap.coe_mk, Y, η, ← driftAlignedProcessIcc_def,
        coe_driftAlignedProcessIcc hr_pos hr_inj (by omega) (hR_range N)]
      exact h0_exp N
    refine ⟨h, fun hlim ↦ ?_, fun hlim ↦ ?_⟩
    · have hR_val : semigroupFidiExpect S ν₀ 1 (fun _ ↦ 0) h = 1 := by
        rw [semigroupFidiExpect_succ]
        simp [List.ofFn_zero, S, fwSemigroup_apply, fwOp_zero, ν₀, diracProba, h]
      rw [hL, hR_val] at hlim
      exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)
    · have hR_val : ∫ ω, (∏ i, h i (fwProcess (zero_le_one : (0 : ℝ) ≤ 1) ν₀ 0 ω))
          ∂(fwPathLaw (zero_le_one : (0 : ℝ) ≤ 1) ν₀) = 1 := by
        simp only [Fin.prod_univ_one]; rw [integral_fwProcess_one_time]
        simp [fwOp_zero, ν₀, diracProba, h]
      rw [hL, hR_val] at hlim
      exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

end GeneratorTaylorConvergence

end Papers.arxiv_2402_01333
