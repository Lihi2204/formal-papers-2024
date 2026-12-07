module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v3 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08535.TravellingWave
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Arctangent Growth Law, Analytical Wave-Speed Formula, and Baseline Configurations

Concrete arctangent pressure-regulated growth function, wave-speed inversion identity on segregated
travelling waves, and full admissibility and non-vacuous travelling-wave existence and uniqueness
for the three-phenotype (`I = 3`) and four-phenotype (`I = 4`) baseline parameter sets under
standard Lean axioms.

## Main declarations

- `arctanGrowth`: concrete net growth function `arctan ((1 / 10) * (1 - p / pbar))` with
  differentiability, negative derivative on `[0, ∞)`, strict antitonicity, homeostatic sign
  transition at `pbar`, and global uniform bound.
- `IsSegregatedTravellingWave.waveSpeed_eq_sq_div`: analytical wave-speed formula
  `c = (p 0)^2 / (2 * ∑_{j > 0} (ω j / μ j) * M j)` for any segregated travelling wave.
- `segregated_travelling_wave_exists_arctanGrowth`,
  `segregated_travelling_wave_unique_arctanGrowth`: specialization of the main existence and
  uniqueness theorems to `arctanGrowth pbar`.
- `baselinePbar`, `baselineTau`, `baselineDeltaX`, `baselineAlpha3`, `baselineMu3`,
  `baselineOmega3`, `baselineGamma3`, `baselineAlpha4`, `baselineMu4`, `baselineOmega4`,
  `baselineGamma4`: baseline model and grid parameters for `I = 3` and `I = 4`.
- `baseline_ibm_admissible_three`, `baseline_ibm_admissible_four`: full verification of sensitivity
  ordering, continuum-scaling identity, branching probability bounds on `ℝ`, and movement
  probability bounds on `[0, baselinePbar]`.
- `baseline_segregated_travelling_wave_three`, `baseline_segregated_travelling_wave_four`,
  `exists_baseline_segregated_travelling_wave_three_unitMass`,
  `exists_baseline_segregated_travelling_wave_four_unitMass`: concrete intended-domain
  instantiations of segregated travelling-wave existence and uniqueness for `I = 3` and `I = 4`.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v3`):
- Section 4.1: `\label{eq:DefGrowth}`, and `\label{def:gammasim}`.
- Section 4.3 (`\label{sec:section5p4}`, line 723): analytical wave-speed relation from `p(0)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Real Set Topology
open scoped BigOperators

namespace Papers.arxiv_2412_08535

/-! ### 1. Arctangent Growth Function and Standing Growth Hypotheses -/

/-- Concrete pressure-regulated net growth rate `G(p) = arctan ((1 / 10) * (1 - p / pbar))` with
homeostatic pressure `pbar`. -/
def arctanGrowth (pbar p : ℝ) : ℝ :=
  Real.arctan ((1 / 10) * (1 - p / pbar))

/-- Definitional unfolding of `arctanGrowth`. -/
theorem arctanGrowth_def (pbar p : ℝ) :
    arctanGrowth pbar p = Real.arctan ((1 / 10) * (1 - p / pbar)) := by
  rw [arctanGrowth]

/-- At the homeostatic pressure `pbar ≠ 0`, net growth vanishes (`G(pbar) = 0`). -/
@[simp, grind =]
theorem arctanGrowth_self {pbar : ℝ} (hpbar : pbar ≠ 0) :
    arctanGrowth pbar pbar = 0 := by
  rw [arctanGrowth_def, div_self hpbar, sub_self, mul_zero, Real.arctan_zero]

/-- At zero pressure, `arctanGrowth pbar 0 = arctan (1 / 10)`. -/
@[simp, grind =]
theorem arctanGrowth_zero (pbar : ℝ) :
    arctanGrowth pbar 0 = Real.arctan (1 / 10) := by
  rw [arctanGrowth_def, zero_div, sub_zero, mul_one]

/-- Exact pointwise derivative of `arctanGrowth pbar` on `ℝ` when `pbar ≠ 0`. -/
theorem hasDerivAt_arctanGrowth {pbar : ℝ} (hpbar : pbar ≠ 0) (p : ℝ) :
    HasDerivAt (arctanGrowth pbar)
      (-(1 / (10 * pbar)) / (1 + ((1 / 10) * (1 - p / pbar)) ^ 2)) p := by
  have hinner : HasDerivAt (fun q : ℝ ↦ (1 / 10) * (1 - q / pbar)) (-(1 / (10 * pbar))) p := by
    have hq : HasDerivAt (fun q : ℝ ↦ 1 - q / pbar) (-(1 / pbar)) p :=
      (((hasDerivAt_id p).div_const pbar).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact (hq.const_mul (1 / 10)).congr_deriv (by field_simp [hpbar])
  have hcomp := (Real.hasDerivAt_arctan ((1 / 10) * (1 - p / pbar))).comp p hinner
  have heq : arctanGrowth pbar =
      Real.arctan ∘ fun q : ℝ ↦ (1 / 10) * (1 - q / pbar) := funext (arctanGrowth_def pbar)
  rw [heq]
  exact hcomp.congr_deriv (by ring)

/-- `arctanGrowth pbar` is everywhere differentiable on `ℝ` when `pbar ≠ 0`. -/
theorem differentiable_arctanGrowth {pbar : ℝ} (hpbar : pbar ≠ 0) :
    Differentiable ℝ (arctanGrowth pbar) :=
  fun p ↦ (hasDerivAt_arctanGrowth hpbar p).differentiableAt

/-- `arctanGrowth pbar` is differentiable on `[0, ∞)` when `pbar ≠ 0`. -/
theorem differentiableOn_arctanGrowth {pbar : ℝ} (hpbar : pbar ≠ 0) :
    DifferentiableOn ℝ (arctanGrowth pbar) (Ici 0) :=
  (differentiable_arctanGrowth hpbar).differentiableOn

/-- For `0 < pbar`, the derivative of `arctanGrowth pbar` is strictly negative at every `p : ℝ`. -/
theorem deriv_arctanGrowth_neg {pbar : ℝ} (hpbar : 0 < pbar) (p : ℝ) :
    deriv (arctanGrowth pbar) p < 0 := by
  rw [(hasDerivAt_arctanGrowth hpbar.ne' p).deriv]
  have hnum : -(1 / (10 * pbar)) < 0 := neg_neg_of_pos (by positivity)
  have hden : 0 < 1 + ((1 / 10) * (1 - p / pbar)) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- For `0 < pbar`, `derivWithin (arctanGrowth pbar) (Ici 0) p < 0` for all `p ∈ [0, ∞)`. -/
theorem derivWithin_arctanGrowth_Ici_neg {pbar : ℝ} (hpbar : 0 < pbar)
    {p : ℝ} (hp : p ∈ Ici 0) :
    derivWithin (arctanGrowth pbar) (Ici 0) p < 0 := by
  rw [((hasDerivAt_arctanGrowth hpbar.ne' p).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ici 0 p hp)]
  have hnum : -(1 / (10 * pbar)) < 0 := neg_neg_of_pos (by positivity)
  have hden : 0 < 1 + ((1 / 10) * (1 - p / pbar)) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- For `0 < pbar`, `arctanGrowth pbar` is strictly decreasing on `ℝ`. -/
theorem strictAnti_arctanGrowth {pbar : ℝ} (hpbar : 0 < pbar) :
    StrictAnti (arctanGrowth pbar) :=
  strictAnti_of_deriv_neg (deriv_arctanGrowth_neg hpbar)

/-- Below homeostatic pressure (`p < pbar`), net growth is strictly positive. -/
theorem arctanGrowth_pos_of_lt {pbar p : ℝ} (hpbar : 0 < pbar) (hp : p < pbar) :
    0 < arctanGrowth pbar p := by
  rw [← arctanGrowth_self hpbar.ne']
  exact strictAnti_arctanGrowth hpbar hp

/-- Above homeostatic pressure (`pbar < p`), net growth is strictly negative. -/
theorem arctanGrowth_neg_of_gt {pbar p : ℝ} (hpbar : 0 < pbar) (hp : pbar < p) :
    arctanGrowth pbar p < 0 := by
  rw [← arctanGrowth_self hpbar.ne']
  exact strictAnti_arctanGrowth hpbar hp

/-- Uniform bound `|arctanGrowth pbar p| < π / 2` for all `pbar, p : ℝ`. -/
theorem abs_arctanGrowth_lt_pi_div_two (pbar p : ℝ) :
    |arctanGrowth pbar p| < Real.pi / 2 := by
  rw [arctanGrowth_def]
  exact Real.abs_arctan_lt_pi_div_two _

/-- Rational uniform bound `|arctanGrowth pbar p| < 2` for all `pbar, p : ℝ`. -/
theorem abs_arctanGrowth_lt_two (pbar p : ℝ) :
    |arctanGrowth pbar p| < 2 :=
  (abs_arctanGrowth_lt_pi_div_two pbar p).trans (by linarith [Real.pi_lt_four])

/-! ### 2. Analytical Wave-Speed Formula and Arctangent Travelling Waves -/

/-- For any segregated travelling-wave solution `(c, z, n, p)` with positive parameters and
positive conserved masses `M_i` (`i > 0`), the wave speed satisfies the analytical inversion
formula `c = (p 0)^2 / (2 * ∑_{j > 0} (ω j / μ j) * M j)`. -/
theorem IsSegregatedTravellingWave.waveSpeed_eq_sq_div {I : ℕ} {hI : 2 ≤ I}
    {ω μ α M : Fin I → ℝ} {pbar : ℝ} {G : ℝ → ℝ}
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i) (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0)
    (hα0 : 0 < α ⟨0, by omega⟩)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    {c : ℝ} {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hsol : IsSegregatedTravellingWave hI ω μ α G pbar M c z n p) :
    c = (p 0) ^ 2 /
      (2 * ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ 0 < j.val), (ω j / μ j) * M j) := by
  have huniq := segregated_travelling_wave_unique hI hω hμ hpbar
    hG_diff hG_deriv hG_pbar hα0 hM hsol
  obtain ⟨hc_eq, _, hp_eq, _, _⟩ := huniq
  have hp0 : p 0 = interfacePressure ω μ M c ⟨0, by omega⟩ := by
    rw [hp_eq, (travellingWavePressure_zero hI hα0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar).2,
      ← hc_eq, interfacePressure_def, tailMassSum_def]
    congr 2
  have hinv := Papers.arxiv_2412_08535.waveSpeed_eq_sq_div hI hsol.1.le
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM
  rw [totalRightWeightedMass_def, tailMassSum_def] at hinv
  refine hinv.trans ?_
  rw [hp0]
  congr 2

/-- Existence and kink structure of segregated travelling waves under the concrete `arctanGrowth`
pressure-response law. -/
theorem segregated_travelling_wave_exists_arctanGrowth {I : ℕ} (hI : 2 ≤ I)
    {ω μ α M : Fin I → ℝ} {pbar : ℝ}
    (hω : ∀ i : Fin I, 0 < ω i) (hpbar : 0 < pbar)
    (hα0 : 0 < α ⟨0, by omega⟩) (hα_zero : ∀ i : Fin I, 0 < i.val → α i = 0)
    (hμ0 : 0 < μ ⟨0, by omega⟩) (hμ_mono : StrictMono μ)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i) :
    ∃ (z : Fin I → ℝ) (c : ℝ) (n : Fin I → ℝ → ℝ) (p : ℝ → ℝ),
      (∀ i : Fin I, 0 < i.val → 0 < z i) ∧
      IsSegregatedTravellingWave hI ω μ α (arctanGrowth pbar) pbar M c z n p ∧
      IsTravellingWaveODESolution ω μ α (arctanGrowth pbar) c (univ \ range z) n p ∧
      p 0 = √(2 * c * ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ 0 < j.val), (ω j / μ j) * M j) ∧
      HasPressureKinks c μ z p ∧
      (∀ (i : Fin I) (hi : i.val + 1 < I),
        -μ ⟨i.val + 1, hi⟩ * derivWithin p (Ioi (z i)) (z i) = c ∧
        -μ i * derivWithin p (Iio (z i)) (z i) = c ∧
        ¬ DifferentiableAt ℝ p (z i) ∧
        |derivWithin p (Ioi (z i)) (z i)| < |derivWithin p (Iio (z i)) (z i)|) :=
  segregated_travelling_wave_exists hI hω hpbar
    (differentiableOn_arctanGrowth hpbar.ne')
    (fun _ hq ↦ derivWithin_arctanGrowth_Ici_neg hpbar hq)
    (arctanGrowth_self hpbar.ne')
    hα0 hα_zero hμ0 hμ_mono hM

/-- Uniqueness of segregated travelling waves under `arctanGrowth pbar`. -/
theorem segregated_travelling_wave_unique_arctanGrowth {I : ℕ} (hI : 2 ≤ I)
    {ω μ α M : Fin I → ℝ} {pbar : ℝ}
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i) (hpbar : 0 < pbar)
    (hα0 : 0 < α ⟨0, by omega⟩) (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    {c : ℝ} {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hsol : IsSegregatedTravellingWave hI ω μ α (arctanGrowth pbar) pbar M c z n p) :
    let α₁ := α ⟨0, by omega⟩
    c = travellingWaveSpeed hI ω μ M α₁ pbar (arctanGrowth pbar) ∧
    z = travellingWaveInterfaces hI ω μ M α₁ pbar (arctanGrowth pbar) ∧
    p = travellingWavePressure hI ω μ M α₁ pbar (arctanGrowth pbar) ∧
    (∀ i : Fin I, EqOn (n i) (travellingWaveDensity hI ω μ M α₁ pbar (arctanGrowth pbar) i)
      (segOpenInterval z i)) ∧
    (∀ ζ ∉ range z, ∀ i : Fin I,
      n i ζ = travellingWaveDensity hI ω μ M α₁ pbar (arctanGrowth pbar) i ζ) :=
  segregated_travelling_wave_unique hI hω hμ hpbar
    (differentiableOn_arctanGrowth hpbar.ne')
    (fun _ hq ↦ derivWithin_arctanGrowth_Ici_neg hpbar hq)
    (arctanGrowth_self hpbar.ne')
    hα0 hM hsol

/-! ### 3. Baseline Parameters (`I = 3` and `I = 4`) and Non-Vacuous Instantiations -/

/-- Baseline homeostatic pressure `pbar = 4 * 10^4`. -/
def baselinePbar : ℝ := 4 * 10 ^ 4

/-- Baseline lattice time step `τ = 10⁻⁴`. -/
def baselineTau : ℝ := 10⁻¹ ^ 4

/-- Baseline lattice space step `Δx = 1 / 10`. -/
def baselineDeltaX : ℝ := 1 / 10

/-- Baseline proliferation rates `![10, 0, 0]` for `I = 3`. -/
def baselineAlpha3 : Fin 3 → ℝ := ![10, 0, 0]

/-- Baseline mobilities `![10⁻⁴, 2 * 10⁻⁴, 3 * 10⁻⁴]` for `I = 3`. -/
def baselineMu3 : Fin 3 → ℝ := ![10⁻¹ ^ 4, 2 * 10⁻¹ ^ 4, 3 * 10⁻¹ ^ 4]

/-- Baseline pressure weights `![1, 2, 3]` for `I = 3`. -/
def baselineOmega3 : Fin 3 → ℝ := ![1, 2, 3]

/-- Calibrated IBM pressure sensitivities `γ_i = (2 * τ * pbar / Δx^2) * μ_i` for `I = 3`. -/
def baselineGamma3 (i : Fin 3) : ℝ :=
  gammaFromMobility baselineTau baselineDeltaX baselinePbar (baselineMu3 i)

/-- Baseline proliferation rates `![10, 0, 0, 0]` for `I = 4`. -/
def baselineAlpha4 : Fin 4 → ℝ := ![10, 0, 0, 0]

/-- Baseline mobilities `![10⁻⁴, 2 * 10⁻⁴, 3 * 10⁻⁴, 4 * 10⁻⁴]` for `I = 4`. -/
def baselineMu4 : Fin 4 → ℝ := ![10⁻¹ ^ 4, 2 * 10⁻¹ ^ 4, 3 * 10⁻¹ ^ 4, 4 * 10⁻¹ ^ 4]

/-- Baseline pressure weights `![1, 2, 3, 4]` for `I = 4`. -/
def baselineOmega4 : Fin 4 → ℝ := ![1, 2, 3, 4]

/-- Calibrated IBM pressure sensitivities `γ_i = (2 * τ * pbar / Δx^2) * μ_i` for `I = 4`. -/
def baselineGamma4 (i : Fin 4) : ℝ :=
  gammaFromMobility baselineTau baselineDeltaX baselinePbar (baselineMu4 i)

private lemma baselinePbar_pos : 0 < baselinePbar := by unfold baselinePbar; norm_num
private lemma baselineTau_pos : 0 < baselineTau := by unfold baselineTau; norm_num
private lemma baselineDeltaX_pos : 0 < baselineDeltaX := by unfold baselineDeltaX; norm_num

private lemma baselineMu3_strictMono : StrictMono baselineMu3 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [baselineMu3] at hij ⊢; norm_num

private lemma baselineMu4_strictMono : StrictMono baselineMu4 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [baselineMu4] at hij ⊢ <;> norm_num

private lemma moveProb_sum_lt_one_of_gamma_lt_one {γ pbar pL pC pR : ℝ}
    (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hpbar : 0 < pbar)
    (hpL : pL ∈ Icc 0 pbar) (hpC : pC ∈ Icc 0 pbar) (hpR : pR ∈ Icc 0 pbar) :
    moveProb γ pbar (pC - pL) + moveProb γ pbar (pC - pR) < 1 := by
  have hposL : (pC - pL)⁺ ≤ pbar := by
    rw [posPart_def]; exact max_le (by linarith [hpC.2, hpL.1]) hpbar.le
  have hposR : (pC - pR)⁺ ≤ pbar := by
    rw [posPart_def]; exact max_le (by linarith [hpC.2, hpR.1]) hpbar.le
  rw [moveProb_def, moveProb_def]
  have hsum : γ * (pC - pL)⁺ / (2 * pbar) + γ * (pC - pR)⁺ / (2 * pbar) ≤
      γ * pbar / (2 * pbar) + γ * pbar / (2 * pbar) := by
    gcongr
  have heq : γ * pbar / (2 * pbar) + γ * pbar / (2 * pbar) = γ := by
    field_simp [hpbar.ne']; ring
  linarith

/-- Full individual-based model admissibility for the `I = 3` baseline parameter set: positive
strictly increasing sensitivities `γ`, exact continuum-scaling identity, branching probabilities in
`[0, 1]` for all pressures `p : ℝ`, and movement/stationary probabilities in `[0, 1)` / `(0, 1]`
for all lattice pressures `pL, pC, pR ∈ [0, baselinePbar]`. -/
theorem baseline_ibm_admissible_three :
    0 < baselineGamma3 0 ∧
    StrictMono baselineGamma3 ∧
    (∀ i : Fin 3,
      baselineGamma3 i * baselineDeltaX ^ 2 / (2 * baselineTau * baselinePbar) = baselineMu3 i) ∧
    (∀ (i : Fin 3) (p : ℝ),
      let g := baselineAlpha3 i * arctanGrowth baselinePbar p
      divisionProb baselineTau g ∈ Icc 0 1 ∧
      deathProb baselineTau g ∈ Icc 0 1 ∧
      quiescenceProb baselineTau g ∈ Icc 0 1) ∧
    (∀ (i : Fin 3) {pL pC pR : ℝ},
      pL ∈ Icc 0 baselinePbar → pC ∈ Icc 0 baselinePbar → pR ∈ Icc 0 baselinePbar →
      moveProb (baselineGamma3 i) baselinePbar (pC - pL) ∈ Ico 0 1 ∧
      moveProb (baselineGamma3 i) baselinePbar (pC - pR) ∈ Ico 0 1 ∧
      (moveProb (baselineGamma3 i) baselinePbar (pC - pL) +
        moveProb (baselineGamma3 i) baselinePbar (pC - pR)) ∈ Ico 0 1 ∧
      stayProb (baselineGamma3 i) baselinePbar (pC - pL) (pC - pR) ∈ Ioc 0 1) := by
  refine ⟨gammaFromMobility_pos baselineTau_pos baselineDeltaX_pos baselinePbar_pos
      (by simp [baselineMu3]),
    strictMono_gammaFromMobility baselineTau_pos baselineDeltaX_pos baselinePbar_pos
      baselineMu3_strictMono,
    fun i ↦ mobility_scaling_gammaFromMobility baselineTau_pos.ne' baselineDeltaX_pos.ne'
      baselinePbar_pos.ne' (baselineMu3 i),
    fun i p ↦ ?_, fun i {pL pC pR} hpL hpC hpR ↦ ?_⟩
  · intro g
    have hα : |baselineAlpha3 i| ≤ 10 := by fin_cases i <;> simp [baselineAlpha3]
    have hg : |g| ≤ 20 := by
      dsimp [g]; rw [abs_mul]
      calc |baselineAlpha3 i| * |arctanGrowth baselinePbar p|
          ≤ 10 * 2 := mul_le_mul hα (abs_arctanGrowth_lt_two _ _).le (abs_nonneg _) (by norm_num)
        _ = 20 := by norm_num
    have hτg : baselineTau * |g| ≤ 1 := by
      unfold baselineTau at *; nlinarith
    exact ⟨divisionProb_mem_Icc baselineTau_pos hτg,
      deathProb_mem_Icc baselineTau_pos hτg,
      quiescenceProb_mem_Icc baselineTau_pos hτg⟩
  · have hγ_nn : 0 ≤ baselineGamma3 i := by
      fin_cases i <;>
        simp [baselineGamma3, gammaFromMobility_def, baselineTau, baselineDeltaX, baselinePbar,
          baselineMu3]
    have hγ_lt : baselineGamma3 i < 1 := by
      fin_cases i <;>
        simp [baselineGamma3, gammaFromMobility_def, baselineTau, baselineDeltaX, baselinePbar,
          baselineMu3] <;> norm_num
    exact stayProb_mem_Ioc hγ_nn baselinePbar_pos
      (moveProb_sum_lt_one_of_gamma_lt_one hγ_nn hγ_lt baselinePbar_pos hpL hpC hpR)

/-- Full individual-based model admissibility for the `I = 4` baseline parameter set. -/
theorem baseline_ibm_admissible_four :
    0 < baselineGamma4 0 ∧
    StrictMono baselineGamma4 ∧
    (∀ i : Fin 4,
      baselineGamma4 i * baselineDeltaX ^ 2 / (2 * baselineTau * baselinePbar) = baselineMu4 i) ∧
    (∀ (i : Fin 4) (p : ℝ),
      let g := baselineAlpha4 i * arctanGrowth baselinePbar p
      divisionProb baselineTau g ∈ Icc 0 1 ∧
      deathProb baselineTau g ∈ Icc 0 1 ∧
      quiescenceProb baselineTau g ∈ Icc 0 1) ∧
    (∀ (i : Fin 4) {pL pC pR : ℝ},
      pL ∈ Icc 0 baselinePbar → pC ∈ Icc 0 baselinePbar → pR ∈ Icc 0 baselinePbar →
      moveProb (baselineGamma4 i) baselinePbar (pC - pL) ∈ Ico 0 1 ∧
      moveProb (baselineGamma4 i) baselinePbar (pC - pR) ∈ Ico 0 1 ∧
      (moveProb (baselineGamma4 i) baselinePbar (pC - pL) +
        moveProb (baselineGamma4 i) baselinePbar (pC - pR)) ∈ Ico 0 1 ∧
      stayProb (baselineGamma4 i) baselinePbar (pC - pL) (pC - pR) ∈ Ioc 0 1) := by
  refine ⟨gammaFromMobility_pos baselineTau_pos baselineDeltaX_pos baselinePbar_pos
      (by simp [baselineMu4]),
    strictMono_gammaFromMobility baselineTau_pos baselineDeltaX_pos baselinePbar_pos
      baselineMu4_strictMono,
    fun i ↦ mobility_scaling_gammaFromMobility baselineTau_pos.ne' baselineDeltaX_pos.ne'
      baselinePbar_pos.ne' (baselineMu4 i),
    fun i p ↦ ?_, fun i {pL pC pR} hpL hpC hpR ↦ ?_⟩
  · intro g
    have hα : |baselineAlpha4 i| ≤ 10 := by fin_cases i <;> simp [baselineAlpha4]
    have hg : |g| ≤ 20 := by
      dsimp [g]; rw [abs_mul]
      calc |baselineAlpha4 i| * |arctanGrowth baselinePbar p|
          ≤ 10 * 2 := mul_le_mul hα (abs_arctanGrowth_lt_two _ _).le (abs_nonneg _) (by norm_num)
        _ = 20 := by norm_num
    have hτg : baselineTau * |g| ≤ 1 := by
      unfold baselineTau at *; nlinarith
    exact ⟨divisionProb_mem_Icc baselineTau_pos hτg,
      deathProb_mem_Icc baselineTau_pos hτg,
      quiescenceProb_mem_Icc baselineTau_pos hτg⟩
  · have hγ_nn : 0 ≤ baselineGamma4 i := by
      fin_cases i <;>
        simp [baselineGamma4, gammaFromMobility_def, baselineTau, baselineDeltaX, baselinePbar,
          baselineMu4]
    have hγ_lt : baselineGamma4 i < 1 := by
      fin_cases i <;>
        simp [baselineGamma4, gammaFromMobility_def, baselineTau, baselineDeltaX, baselinePbar,
          baselineMu4] <;> norm_num
    exact stayProb_mem_Ioc hγ_nn baselinePbar_pos
      (moveProb_sum_lt_one_of_gamma_lt_one hγ_nn hγ_lt baselinePbar_pos hpL hpC hpR)

/-- Concrete existence, interface-kink structure, and global uniqueness of segregated travelling
waves for the `I = 3` baseline parameter set (`baselineOmega3`, `baselineMu3`, `baselineAlpha3`,
`baselinePbar`, `arctanGrowth baselinePbar`) for any positive masses `M 1, M 2 > 0`. -/
theorem baseline_segregated_travelling_wave_three {M : Fin 3 → ℝ}
    (hM : ∀ i : Fin 3, 0 < i.val → 0 < M i) :
    ∃ (z : Fin 3 → ℝ) (c : ℝ) (n : Fin 3 → ℝ → ℝ) (p : ℝ → ℝ),
      (∀ i : Fin 3, 0 < i.val → 0 < z i) ∧
      IsSegregatedTravellingWave (by decide : 2 ≤ 3)
        baselineOmega3 baselineMu3 baselineAlpha3 (arctanGrowth baselinePbar) baselinePbar
        M c z n p ∧
      HasPressureKinks c baselineMu3 z p ∧
      (∀ {c' : ℝ} {z' : Fin 3 → ℝ} {n' : Fin 3 → ℝ → ℝ} {p' : ℝ → ℝ},
        IsSegregatedTravellingWave (by decide : 2 ≤ 3)
          baselineOmega3 baselineMu3 baselineAlpha3 (arctanGrowth baselinePbar) baselinePbar
          M c' z' n' p' →
        c' = c ∧ z' = z ∧ p' = p) := by
  have hω : ∀ i : Fin 3, 0 < baselineOmega3 i := fun i ↦ by
    fin_cases i <;> simp [baselineOmega3]
  have hμ : ∀ i : Fin 3, 0 < baselineMu3 i := fun i ↦ by
    fin_cases i <;> simp [baselineMu3]
  have hα0 : 0 < baselineAlpha3 ⟨0, by decide⟩ := by simp [baselineAlpha3]
  have hα_zero : ∀ i : Fin 3, 0 < i.val → baselineAlpha3 i = 0 := fun i hi ↦ by
    fin_cases i <;> simp [baselineAlpha3] at hi ⊢
  obtain ⟨z, c, n, p, hz_pos, hsol, _, _, hkinks, _⟩ :=
    segregated_travelling_wave_exists_arctanGrowth (by decide : 2 ≤ 3)
      hω baselinePbar_pos hα0 hα_zero (hμ ⟨0, by decide⟩) baselineMu3_strictMono hM
  refine ⟨z, c, n, p, hz_pos, hsol, hkinks, fun hsol' ↦ ?_⟩
  have hu := segregated_travelling_wave_unique_arctanGrowth (by decide : 2 ≤ 3)
    hω hμ baselinePbar_pos hα0 hM hsol
  have hu' := segregated_travelling_wave_unique_arctanGrowth (by decide : 2 ≤ 3)
    hω hμ baselinePbar_pos hα0 hM hsol'
  exact ⟨hu'.1.trans hu.1.symm, hu'.2.1.trans hu.2.1.symm, hu'.2.2.1.trans hu.2.2.1.symm⟩

/-- Concrete existence, interface-kink structure, and global uniqueness of segregated travelling
waves for the `I = 4` baseline parameter set (`baselineOmega4`, `baselineMu4`, `baselineAlpha4`,
`baselinePbar`, `arctanGrowth baselinePbar`) for any positive masses `M 1, M 2, M 3 > 0`. -/
theorem baseline_segregated_travelling_wave_four {M : Fin 4 → ℝ}
    (hM : ∀ i : Fin 4, 0 < i.val → 0 < M i) :
    ∃ (z : Fin 4 → ℝ) (c : ℝ) (n : Fin 4 → ℝ → ℝ) (p : ℝ → ℝ),
      (∀ i : Fin 4, 0 < i.val → 0 < z i) ∧
      IsSegregatedTravellingWave (by decide : 2 ≤ 4)
        baselineOmega4 baselineMu4 baselineAlpha4 (arctanGrowth baselinePbar) baselinePbar
        M c z n p ∧
      HasPressureKinks c baselineMu4 z p ∧
      (∀ {c' : ℝ} {z' : Fin 4 → ℝ} {n' : Fin 4 → ℝ → ℝ} {p' : ℝ → ℝ},
        IsSegregatedTravellingWave (by decide : 2 ≤ 4)
          baselineOmega4 baselineMu4 baselineAlpha4 (arctanGrowth baselinePbar) baselinePbar
          M c' z' n' p' →
        c' = c ∧ z' = z ∧ p' = p) := by
  have hω : ∀ i : Fin 4, 0 < baselineOmega4 i := fun i ↦ by
    fin_cases i <;> simp [baselineOmega4]
  have hμ : ∀ i : Fin 4, 0 < baselineMu4 i := fun i ↦ by
    fin_cases i <;> simp [baselineMu4]
  have hα0 : 0 < baselineAlpha4 ⟨0, by decide⟩ := by simp [baselineAlpha4]
  have hα_zero : ∀ i : Fin 4, 0 < i.val → baselineAlpha4 i = 0 := fun i hi ↦ by
    fin_cases i <;> simp [baselineAlpha4] at hi ⊢
  obtain ⟨z, c, n, p, hz_pos, hsol, _, _, hkinks, _⟩ :=
    segregated_travelling_wave_exists_arctanGrowth (by decide : 2 ≤ 4)
      hω baselinePbar_pos hα0 hα_zero (hμ ⟨0, by decide⟩) baselineMu4_strictMono hM
  refine ⟨z, c, n, p, hz_pos, hsol, hkinks, fun hsol' ↦ ?_⟩
  have hu := segregated_travelling_wave_unique_arctanGrowth (by decide : 2 ≤ 4)
    hω hμ baselinePbar_pos hα0 hM hsol
  have hu' := segregated_travelling_wave_unique_arctanGrowth (by decide : 2 ≤ 4)
    hω hμ baselinePbar_pos hα0 hM hsol'
  exact ⟨hu'.1.trans hu.1.symm, hu'.2.1.trans hu.2.1.symm, hu'.2.2.1.trans hu.2.2.1.symm⟩

/-- Closed unconditional witness of a segregated travelling wave for the `I = 3` baseline model
with unit front masses `![0, 1, 1]`. -/
theorem exists_baseline_segregated_travelling_wave_three_unitMass :
    ∃ (z : Fin 3 → ℝ) (c : ℝ) (n : Fin 3 → ℝ → ℝ) (p : ℝ → ℝ),
      IsSegregatedTravellingWave (by decide : 2 ≤ 3)
        baselineOmega3 baselineMu3 baselineAlpha3 (arctanGrowth baselinePbar) baselinePbar
        ![0, 1, 1] c z n p ∧
      HasPressureKinks c baselineMu3 z p := by
  obtain ⟨z, c, n, p, _, hsol, hkinks, _⟩ :=
    baseline_segregated_travelling_wave_three (M := ![0, 1, 1]) fun i hi ↦ by
      fin_cases i <;> simp at hi ⊢
  exact ⟨z, c, n, p, hsol, hkinks⟩

/-- Closed unconditional witness of a segregated travelling wave for the `I = 4` baseline model
with unit front masses `![0, 1, 1, 1]`. -/
theorem exists_baseline_segregated_travelling_wave_four_unitMass :
    ∃ (z : Fin 4 → ℝ) (c : ℝ) (n : Fin 4 → ℝ → ℝ) (p : ℝ → ℝ),
      IsSegregatedTravellingWave (by decide : 2 ≤ 4)
        baselineOmega4 baselineMu4 baselineAlpha4 (arctanGrowth baselinePbar) baselinePbar
        ![0, 1, 1, 1] c z n p ∧
      HasPressureKinks c baselineMu4 z p := by
  obtain ⟨z, c, n, p, _, hsol, hkinks, _⟩ :=
    baseline_segregated_travelling_wave_four (M := ![0, 1, 1, 1]) fun i hi ↦ by
      fin_cases i <;> simp at hi ⊢
  exact ⟨z, c, n, p, hsol, hkinks⟩

end Papers.arxiv_2412_08535
