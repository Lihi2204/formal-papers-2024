module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Gautam Kamath, Argyris Mouzakis,
   Vikrant Singhal, "Not All Learnable Distribution Classes are Privately Learnable",
   arXiv:2402.00267, https://arxiv.org/abs/2402.00267. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2402_00267.Defs
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Prior and Multi-Dimensional Fingerprinting Lower Bound

This module builds the smooth Beta(3, 3) product prior on `[1/3, 2/3]^d`, the score-attack
fingerprinting correlation functional `fpScore`, and the multi-dimensional fingerprinting
correlation lower bound `fingerprinting_correlation_lb` used to prove both Proposition 3.3 and
Corollary 3.5.

## Main definitions

* `Papers.arxiv_2402_00267.priorMeasure`, `priorPi`: the smooth Beta(3, 3) prior on `[1/3, 2/3]`
  and its `d`-fold product measure on `[1/3, 2/3]^d`.
* `Papers.arxiv_2402_00267.fpScore`, `fpTotalScore`, `fpExpectedScore`, `fpExpectedMSE`: the
  fingerprinting correlation score and expected squared `ℓ₂` error functionals.

## Main results

* `Papers.arxiv_2402_00267.pmfExpect_bind_of_support_bdd`,
  `sq_pmfExpect_le_pmfExpect_sq_of_support_bdd`: support-bounded PMF expectation helpers.
* `Papers.arxiv_2402_00267.integrable_fpExpectedMSE`, `integrable_fpExpectedScore`:
  integrability of expected MSE and correlation under `priorPi d`.
* `Papers.arxiv_2402_00267.fingerprinting_correlation_lb`:
  `d / 2 - 180 * ∫ fpExpectedMSE M p dπ^d ≤ ∫ fpExpectedScore M p dπ^d`.
-/

public section

namespace Papers.arxiv_2402_00267

open scoped ENNReal BigOperators
open MeasureTheory Cslib.Probability

/-! ### Support-Bounded PMF Expectation Helpers -/

theorem abs_clamp_le {B x : ℝ} (hB : 0 ≤ B) : |max (-B) (min B x)| ≤ B := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clamp_eq_self_of_abs_le {B x : ℝ} (hx : |x| ≤ B) :
    max (-B) (min B x) = x := by
  have h := abs_le.mp hx
  rw [min_eq_right h.2, max_eq_right h.1]

/-- Support-bounded version of `pmfExpect_bind`: requires `|f b| ≤ B` only on the supports of
`K a` for `a ∈ p.support`. -/
theorem pmfExpect_bind_of_support_bdd {α β : Type*} (p : PMF α) (K : α → PMF β) {f : β → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a ∈ p.support, ∀ b ∈ (K a).support, |f b| ≤ B) :
    pmfExpect (p.bind K) f = pmfExpect p (fun a => pmfExpect (K a) f) := by
  let fc : β → ℝ := fun b => max (-B) (min B (f b))
  have hL : pmfExpect (p.bind K) f = pmfExpect (p.bind K) fc := by
    refine pmfExpect_congr_support _ fun b hb => ?_
    rw [PMF.mem_support_bind_iff] at hb
    rcases hb with ⟨a, ha, hba⟩
    exact (clamp_eq_self_of_abs_le (hf a ha b hba)).symm
  have hR : pmfExpect p (fun a => pmfExpect (K a) f) =
      pmfExpect p (fun a => pmfExpect (K a) fc) := by
    refine pmfExpect_congr_support _ fun a ha => ?_
    exact pmfExpect_congr_support _ fun b hb => (clamp_eq_self_of_abs_le (hf a ha b hb)).symm
  rw [hL, hR]
  exact pmfExpect_bind p K (B := B) fun _ => abs_clamp_le hB

/-- Support-bounded version of `sq_pmfExpect_le_pmfExpect_sq`. -/
theorem sq_pmfExpect_le_pmfExpect_sq_of_support_bdd {α : Type*} (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a ∈ μ.support, |f a| ≤ B) :
    (pmfExpect μ f) ^ 2 ≤ pmfExpect μ (fun a => (f a) ^ 2) := by
  let fc : α → ℝ := fun a => max (-B) (min B (f a))
  have h1 : pmfExpect μ f = pmfExpect μ fc :=
    pmfExpect_congr_support μ fun a ha => (clamp_eq_self_of_abs_le (hf a ha)).symm
  have h2 : pmfExpect μ (fun a => (f a) ^ 2) = pmfExpect μ (fun a => (fc a) ^ 2) :=
    pmfExpect_congr_support μ fun a ha => by
      dsimp only [fc]
      rw [clamp_eq_self_of_abs_le (hf a ha)]
  rw [h1, h2]
  exact sq_pmfExpect_le_pmfExpect_sq μ (B := B) fun _ => abs_clamp_le hB

/-! ### Smooth Beta(3, 3) Prior on `[1/3, 2/3]` and 1D Fingerprinting Inequality -/

/-- Rescaled Beta(3, 3) probability density `π(p) = (45/8) (1 - (6p - 3)²)²` on `[1/3, 2/3]`. -/
noncomputable def priorDensity (p : ℝ) : ℝ :=
  (45 / 8 : ℝ) * (1 - (6 * p - 3) ^ 2) ^ 2

private noncomputable def priorDensityDeriv (p : ℝ) : ℝ :=
  -135 * (6 * p - 3) * (1 - (6 * p - 3) ^ 2)

private theorem priorDensity_nonneg (p : ℝ) : 0 ≤ priorDensity p := by
  unfold priorDensity
  positivity

private theorem priorDensity_third : priorDensity (1 / 3) = 0 := by
  unfold priorDensity; norm_num

private theorem priorDensity_two_thirds : priorDensity (2 / 3) = 0 := by
  unfold priorDensity; norm_num

private theorem hasDerivAt_priorDensity (p : ℝ) :
    HasDerivAt priorDensity (priorDensityDeriv p) p := by
  unfold priorDensity priorDensityDeriv
  have h1 : HasDerivAt (fun x : ℝ => 6 * x - 3) 6 p := by
    simpa using ((hasDerivAt_id p).const_mul (6 : ℝ)).sub_const (3 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (6 * x - 3) ^ 2) (2 * (6 * p - 3) ^ (2 - 1) * 6) p :=
    h1.pow 2
  have h3 : HasDerivAt (fun x : ℝ => 1 - (6 * x - 3) ^ 2)
      (-(2 * (6 * p - 3) ^ (2 - 1) * 6)) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub h2
  have h4 := (h3.pow 2).const_mul (45 / 8 : ℝ)
  refine h4.congr_deriv ?_
  ring

private theorem continuous_priorDensity : Continuous priorDensity := by
  unfold priorDensity; fun_prop

private theorem continuous_priorDensityDeriv : Continuous priorDensityDeriv := by
  unfold priorDensityDeriv; fun_prop

private theorem integral_priorDensity :
    ∫ p in (1 / 3 : ℝ)..(2 / 3), priorDensity p = 1 := by
  let F : ℝ → ℝ := fun p =>
    (15 / 16 : ℝ) * ((6 * p - 3) - (2 / 3 : ℝ) * (6 * p - 3) ^ 3 + (1 / 5 : ℝ) * (6 * p - 3) ^ 5)
  have hF : ∀ p ∈ Set.uIcc (1 / 3 : ℝ) (2 / 3), HasDerivAt F (priorDensity p) p := by
    intro p _
    have h1 : HasDerivAt (fun x : ℝ => 6 * x - 3) 6 p := by
      simpa using ((hasDerivAt_id p).const_mul (6 : ℝ)).sub_const (3 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * (6 * x - 3) ^ 3)
        ((2 / 3 : ℝ) * (3 * (6 * p - 3) ^ (3 - 1) * 6)) p := (h1.pow 3).const_mul _
    have h5 : HasDerivAt (fun x : ℝ => (1 / 5 : ℝ) * (6 * x - 3) ^ 5)
        ((1 / 5 : ℝ) * (5 * (6 * p - 3) ^ (5 - 1) * 6)) p := (h1.pow 5).const_mul _
    have htot := ((h1.sub h3).add h5).const_mul (15 / 16 : ℝ)
    refine htot.congr_deriv ?_
    unfold priorDensity
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (continuous_priorDensity.intervalIntegrable _ _)]
  dsimp only [F]
  norm_num

private theorem integral_priorQuad :
    ∫ p in (1 / 3 : ℝ)..(2 / 3), (9 / 2 : ℝ) * (6 * p - 3) ^ 2 = 1 / 2 := by
  let G : ℝ → ℝ := fun p => (1 / 4 : ℝ) * (6 * p - 3) ^ 3
  have hG : ∀ p ∈ Set.uIcc (1 / 3 : ℝ) (2 / 3),
      HasDerivAt G ((9 / 2 : ℝ) * (6 * p - 3) ^ 2) p := by
    intro p _
    have h1 : HasDerivAt (fun x : ℝ => 6 * x - 3) 6 p := by
      simpa using ((hasDerivAt_id p).const_mul (6 : ℝ)).sub_const (3 : ℝ)
    have htot := (h1.pow 3).const_mul (1 / 4 : ℝ)
    refine htot.congr_deriv ?_
    ring
  have hcont : Continuous (fun p : ℝ => (9 / 2 : ℝ) * (6 * p - 3) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable _ _)]
  dsimp only [G]
  norm_num

private theorem fingerprinting_1d_integral {g g' : ℝ → ℝ}
    (hg : ∀ p ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), HasDerivAt g (g' p) p)
    (hg' : ContinuousOn g' (Set.Icc (1 / 3 : ℝ) (2 / 3))) :
    (1 / 2 : ℝ) - 180 * ∫ p in (1 / 3 : ℝ)..(2 / 3), priorDensity p * (g p - p) ^ 2 ≤
      ∫ p in (1 / 3 : ℝ)..(2 / 3), priorDensity p * g' p := by
  have hab : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
  have huIcc : Set.uIcc (1 / 3 : ℝ) (2 / 3) = Set.Icc (1 / 3 : ℝ) (2 / 3) :=
    Set.uIcc_of_le hab
  have hg_cont : ContinuousOn g (Set.Icc (1 / 3 : ℝ) (2 / 3)) := fun p hp =>
    (hg p hp).continuousAt.continuousWithinAt
  have hIBP_g := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := priorDensity) (u' := priorDensityDeriv) (v := g) (v' := g')
    (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ))
    (fun p _ => hasDerivAt_priorDensity p)
    (fun p hp => hg p (huIcc ▸ hp))
    (continuous_priorDensityDeriv.intervalIntegrable _ _)
    (hg'.intervalIntegrable_of_Icc hab)
  rw [priorDensity_two_thirds, priorDensity_third, zero_mul, zero_mul, sub_self, zero_sub] at hIBP_g
  have hIBP_id := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := priorDensity) (u' := priorDensityDeriv) (v := id) (v' := fun _ => (1 : ℝ))
    (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ))
    (fun p _ => hasDerivAt_priorDensity p)
    (fun p _ => hasDerivAt_id p)
    (continuous_priorDensityDeriv.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
  simp only [mul_one, id_eq, priorDensity_two_thirds, priorDensity_third, zero_mul, sub_self,
    zero_sub] at hIBP_id
  rw [integral_priorDensity] at hIBP_id
  have hsub_int :
      ∫ p in (1 / 3 : ℝ)..(2 / 3), priorDensityDeriv p * (g p - p) =
        (∫ p in (1 / 3 : ℝ)..(2 / 3), priorDensityDeriv p * g p) -
          ∫ p in (1 / 3 : ℝ)..(2 / 3), priorDensityDeriv p * p := by
    simp_rw [mul_sub]
    refine intervalIntegral.integral_sub ?_ ?_
    · exact (continuous_priorDensityDeriv.continuousOn.mul hg_cont).intervalIntegrable_of_Icc hab
    · exact (continuous_priorDensityDeriv.mul continuous_id).intervalIntegrable _ _
  have hpointwise : ∀ p ∈ Set.Icc (1 / 3 : ℝ) (2 / 3),
      priorDensityDeriv p * (g p - p) ≤
        (9 / 2 : ℝ) * (6 * p - 3) ^ 2 + 180 * (priorDensity p * (g p - p) ^ 2) := by
    intro p _
    unfold priorDensity priorDensityDeriv
    nlinarith [sq_nonneg (3 * (6 * p - 3) + 45 * (1 - (6 * p - 3) ^ 2) * (g p - p))]
  have hIntL : IntervalIntegrable (fun p : ℝ => priorDensityDeriv p * (g p - p)) volume
      (1 / 3) (2 / 3) :=
    (continuous_priorDensityDeriv.continuousOn.fun_mul
      (hg_cont.fun_sub continuousOn_id)).intervalIntegrable_of_Icc hab
  have hIntR1 : IntervalIntegrable (fun p : ℝ => (9 / 2 : ℝ) * (6 * p - 3) ^ 2) volume
      (1 / 3) (2 / 3) :=
    (by fun_prop : Continuous fun p : ℝ => (9 / 2 : ℝ) * (6 * p - 3) ^ 2).intervalIntegrable _ _
  have hIntR2 : IntervalIntegrable (fun p : ℝ => 180 * (priorDensity p * (g p - p) ^ 2)) volume
      (1 / 3) (2 / 3) :=
    (continuousOn_const.fun_mul (continuous_priorDensity.continuousOn.fun_mul
      ((hg_cont.fun_sub continuousOn_id).fun_pow 2))).intervalIntegrable_of_Icc hab
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    hIntL (hIntR1.add hIntR2) hpointwise
  have hadd_int :
      ∫ p in (1 / 3 : ℝ)..(2 / 3),
          ((9 / 2 : ℝ) * (6 * p - 3) ^ 2 + 180 * (priorDensity p * (g p - p) ^ 2)) =
        (1 / 2 : ℝ) + 180 * ∫ p in (1 / 3 : ℝ)..(2 / 3), priorDensity p * (g p - p) ^ 2 := by
    rw [intervalIntegral.integral_add hIntR1 hIntR2,
      integral_priorQuad, intervalIntegral.integral_const_mul]
  rw [hadd_int] at hmono
  linarith

/-! ### Prior Product Measure on `[1/3, 2/3]^d` -/

/-- The 1D probability measure on `ℝ` with density `priorDensity` supported on `[1/3, 2/3]`. -/
noncomputable def priorMeasure : Measure ℝ :=
  (volume.restrict (Set.Icc (1 / 3 : ℝ) (2 / 3))).withDensity
    fun p => ENNReal.ofReal (priorDensity p)

instance isProbabilityMeasure_priorMeasure : IsProbabilityMeasure priorMeasure := by
  refine ⟨?_⟩
  unfold priorMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hInt : IntegrableOn priorDensity (Set.Icc (1 / 3 : ℝ) (2 / 3)) volume :=
    continuous_priorDensity.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun p => priorDensity_nonneg p)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3),
    integral_priorDensity, ENNReal.ofReal_one]

private theorem integral_priorMeasure (f : ℝ → ℝ) :
    ∫ p, f p ∂priorMeasure = ∫ p in (1 / 3 : ℝ)..(2 / 3), priorDensity p * f p := by
  unfold priorMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun p => ENNReal.ofReal (priorDensity p))
    (g := f) (ENNReal.continuous_ofReal.comp continuous_priorDensity).measurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (priorDensity_nonneg _), smul_eq_mul]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]

/-- `priorMeasure` is supported on `[1/3, 2/3]`. -/
theorem ae_mem_Icc_priorMeasure :
    ∀ᵐ p ∂priorMeasure, p ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  unfold priorMeasure
  exact (ae_withDensity_iff
    (ENNReal.continuous_ofReal.comp continuous_priorDensity).measurable).mpr
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ hp _ => hp)

/-- The `d`-fold product prior measure on `Fin d → ℝ`, supported on `[1/3, 2/3]^d`. -/
noncomputable def priorPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => priorMeasure

instance isProbabilityMeasure_priorPi (d : ℕ) : IsProbabilityMeasure (priorPi d) := by
  unfold priorPi
  infer_instance

/-- Almost every vector under `priorPi d` lies in `[1/3, 2/3]^d`. -/
theorem ae_inMiddleCube_priorPi (d : ℕ) : ∀ᵐ p ∂priorPi d, InMiddleCube d p := by
  change ∀ᵐ p ∂priorPi d, ∀ j : Fin d, p j ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)
  rw [ae_all_iff]
  intro j
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin d => priorMeasure) j
  exact hmp.quasiMeasurePreserving.ae ae_mem_Icc_priorMeasure

/-! ### Fingerprinting Score Functionals and Multi-Dimensional Lower Bound -/

/-- Single-sample fingerprinting correlation score
`∑ j, (r_j - p_j) * (x_j - p_j) / (p_j (1 - p_j))`. -/
noncomputable def fpScore {d : ℕ} (p : Fin d → ℝ) (x : Fin d → Bool) (r : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (r j - p j) * (((if x j then (1 : ℝ) else 0) - p j) / (p j * (1 - p j)))

/-- Formula for `fpScore` as a coordinate sum. -/
theorem fpScore_eq_sum {d : ℕ} (p : Fin d → ℝ) (x : Fin d → Bool) (r : Fin d → ℝ) :
    fpScore p x r =
      ∑ j : Fin d, (r j - p j) * (((if x j then (1 : ℝ) else 0) - p j) / (p j * (1 - p j))) := by
  rfl

/-- Total dataset fingerprinting correlation `∑ i, fpScore p (X i) r`. -/
noncomputable def fpTotalScore {d n : ℕ} (p : Fin d → ℝ) (X : Fin n → Fin d → Bool)
    (r : Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, fpScore p (X i) r

/-- Sum formula for `fpTotalScore`. -/
theorem fpTotalScore_eq_sum {d n : ℕ} (p : Fin d → ℝ) (X : Fin n → Fin d → Bool)
    (r : Fin d → ℝ) :
    fpTotalScore p X r = ∑ i : Fin n, fpScore p (X i) r := by rfl

/-- Expected fingerprinting correlation of mechanism `M` at parameter `p` (clamped to
`[1/3, 2/3]^d`). -/
noncomputable def fpExpectedScore {d n : ℕ} (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (p : Fin d → ℝ) : ℝ :=
  let q := clampToThirdTwoThirds p
  pmfExpect
    (Cslib.Probability.PMF.pi fun _ : Fin n =>
      bernoulliProduct q (clampToThirdTwoThirds_inMiddleCube p).inUnitCube)
    fun X => pmfExpect (M X) fun r => fpTotalScore q X r

/-- Formula for `fpExpectedScore` at a point `p ∈ [1/3, 2/3]^d`. -/
theorem fpExpectedScore_of_inMiddleCube {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)) {p : Fin d → ℝ} (hp : InMiddleCube d p) :
    fpExpectedScore M p =
      pmfExpect (Cslib.Probability.PMF.pi fun _ : Fin n => bernoulliProduct p hp.inUnitCube)
        fun X => pmfExpect (M X) fun r => fpTotalScore p X r := by
  unfold fpExpectedScore
  simp only [clampToThirdTwoThirds_eq_of_mem hp]

/-- `fpExpectedScore M` is invariant under clamping `p` to `[1/3, 2/3]^d`. -/
theorem fpExpectedScore_clampToThirdTwoThirds {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)) (p : Fin d → ℝ) :
    fpExpectedScore M (clampToThirdTwoThirds p) = fpExpectedScore M p := by
  unfold fpExpectedScore
  simp only [clampToThirdTwoThirds_eq_of_mem (clampToThirdTwoThirds_inMiddleCube p)]

/-- Expected squared `ℓ₂` error of mechanism `M` at parameter `p` (clamped to `[1/3, 2/3]^d`). -/
noncomputable def fpExpectedMSE {d n : ℕ} (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (p : Fin d → ℝ) : ℝ :=
  let q := clampToThirdTwoThirds p
  pmfExpect
    ((Cslib.Probability.PMF.pi fun _ : Fin n =>
      bernoulliProduct q (clampToThirdTwoThirds_inMiddleCube p).inUnitCube).bind M)
    fun r => l2DistSq r q

/-- Formula for `fpExpectedMSE` at a point `p ∈ [1/3, 2/3]^d`. -/
theorem fpExpectedMSE_of_inMiddleCube {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)) {p : Fin d → ℝ} (hp : InMiddleCube d p) :
    fpExpectedMSE M p =
      pmfExpect ((Cslib.Probability.PMF.pi fun _ : Fin n =>
        bernoulliProduct p hp.inUnitCube).bind M) (fun r => l2DistSq r p) := by
  unfold fpExpectedMSE
  simp only [clampToThirdTwoThirds_eq_of_mem hp]

/-- `fpExpectedMSE M` is invariant under clamping `p` to `[1/3, 2/3]^d`. -/
theorem fpExpectedMSE_clampToThirdTwoThirds {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)) (p : Fin d → ℝ) :
    fpExpectedMSE M (clampToThirdTwoThirds p) = fpExpectedMSE M p := by
  unfold fpExpectedMSE
  simp only [clampToThirdTwoThirds_eq_of_mem (clampToThirdTwoThirds_inMiddleCube p)]

/-- `fpExpectedMSE M p` is always nonnegative. -/
theorem fpExpectedMSE_nonneg {d n : ℕ} (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (p : Fin d → ℝ) : 0 ≤ fpExpectedMSE M p := by
  unfold fpExpectedMSE
  exact pmfExpect_nonneg _ fun _ => l2DistSq_nonneg _ _

/-- Coordinatewise bound `|fpScore p x r| ≤ 3 * ‖r - p‖₁` for `p ∈ [1/3, 2/3]^d`. -/
theorem abs_fpScore_le_three_mul_l1Dist {d : ℕ} {p : Fin d → ℝ} (hp : InMiddleCube d p)
    (x : Fin d → Bool) (r : Fin d → ℝ) :
    |fpScore p x r| ≤ 3 * l1Dist r p := by
  unfold fpScore
  rw [l1Dist_eq_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm (3 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hp1 := (hp j).1
  have hp2 := (hp j).2
  have hden : (2 / 9 : ℝ) ≤ p j * (1 - p j) := by nlinarith
  have hden_pos : 0 < p j * (1 - p j) := by linarith
  have hnum : |(if x j then (1 : ℝ) else 0) - p j| ≤ 2 / 3 := by
    cases x j <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [abs_le] <;>
      constructor <;> linarith
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  linarith

/-- Uniform bound `|fpScore p x r| ≤ d` for `p, r ∈ [1/3, 2/3]^d`. -/
theorem abs_fpScore_le_card {d : ℕ} {p r : Fin d → ℝ} (hp : InMiddleCube d p)
    (hr : InMiddleCube d r) (x : Fin d → Bool) :
    |fpScore p x r| ≤ (d : ℝ) := by
  refine (abs_fpScore_le_three_mul_l1Dist hp x r).trans ?_
  rw [l1Dist_eq_sum]
  have hsum : ∑ j : Fin d, |r j - p j| ≤ (d : ℝ) / 3 := by
    calc
      ∑ j : Fin d, |r j - p j| ≤ ∑ _j : Fin d, ((1 : ℝ) / 3) :=
        Finset.sum_le_sum fun j _ => abs_sub_le_third_of_inMiddleCube hr hp j
      _ = (d : ℝ) / 3 := by simp [div_eq_mul_inv]
  linarith

private def bernWeight {n : ℕ} (x : Fin n → Bool) (p : ℝ) : ℝ :=
  ∏ i : Fin n, if x i then p else 1 - p

private def bernScore {n : ℕ} (x : Fin n → Bool) (p : ℝ) : ℝ :=
  ∑ i : Fin n, ((if x i then (1 : ℝ) else 0) - p)

private theorem hasDerivAt_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) {p : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) p) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j p) * f' i) p := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact hasDerivAt_const p (1 : ℝ)
  | insert a s ha ih =>
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine (h1.mul h2).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have her : (insert a s).erase i = insert a (s.erase i) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxi, rfl | hxs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxs⟩
        · rintro (rfl | ⟨hxi, hxs⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hxi, Or.inr hxs⟩
      rw [her, Finset.prod_insert (by simp [ha])]
      ring

private theorem hasDerivAt_bernWeight {n : ℕ} (x : Fin n → Bool) {p : ℝ}
    (hp : p ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) :
    HasDerivAt (bernWeight x) (bernWeight x p * (bernScore x p / (p * (1 - p)))) p := by
  have hp0 : p ≠ 0 := by linarith [hp.1]
  have hp1 : 1 - p ≠ 0 := by linarith [hp.2]
  have hfactor (i : Fin n) :
      HasDerivAt (fun t : ℝ => if x i then t else 1 - t) (if x i then (1 : ℝ) else -1) p := by
    cases x i
    · simp only [↓reduceIte, Bool.false_eq_true]
      simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
    · simp only [↓reduceIte]
      exact hasDerivAt_id p
  have hprod := hasDerivAt_finset_prod' Finset.univ
    (fun (i : Fin n) (t : ℝ) => if x i then t else 1 - t)
    (fun i => if x i then (1 : ℝ) else -1) (p := p) fun i _ => hfactor i
  refine hprod.congr_deriv ?_
  unfold bernWeight bernScore
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase (s := Finset.univ) (f := fun j => if x j then p else 1 - p)
    (Finset.mem_univ i)]
  cases x i
  · simp only [↓reduceIte, Bool.false_eq_true]; field_simp; ring
  · simp only [↓reduceIte]; field_simp

private theorem pi_bernoulliProduct_toReal_eq_prod_bernWeight {d n : ℕ} {p : Fin d → ℝ}
    (hp : InUnitCube d p) (X : Fin n → Fin d → Bool) :
    (Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct p hp) X).toReal =
      ∏ j : Fin d, bernWeight (fun i => X i j) (p j) := by
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [bernoulliProduct_toReal]
  unfold bernWeight
  exact Finset.prod_comm

private theorem continuous_finset_sum' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_finset_sum' {ι X : Type*} [TopologicalSpace X] {A : Set X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_prod' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_clampThird {d : ℕ} (j : Fin d) :
    Continuous (fun p : Fin d → ℝ => clampToThirdTwoThirds p j) := by
  simp_rw [clampToThirdTwoThirds_apply]
  exact continuous_const.max (continuous_const.min (continuous_apply j))

private theorem continuous_bernWeight_clamp {d n : ℕ} (X : Fin n → Fin d → Bool) (k : Fin d) :
    Continuous (fun p : Fin d → ℝ => bernWeight (fun i => X i k) (clampToThirdTwoThirds p k)) := by
  unfold bernWeight
  refine continuous_finset_prod' _ fun i _ => ?_
  cases hX : X i k
  · simp only [hX, ↓reduceIte, Bool.false_eq_true]
    exact continuous_const.sub (continuous_clampThird k)
  · simp only [hX, ↓reduceIte]
    exact continuous_clampThird k

private theorem pmfExpect_coord_score_eq {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hRange : ∀ X, ∀ r ∈ (M X).support, InMiddleCube d r)
    (q : Fin d → ℝ) (hq : InMiddleCube d q) (X : Fin n → Fin d → Bool) :
    pmfExpect (M X) (fun r => fpTotalScore q X r) =
      ∑ j : Fin d,
        (pmfExpect (M X) (fun r => r j) - q j) *
          (bernScore (fun i => X i j) (q j) / (q j * (1 - q j))) := by
  classical
  have hswap : ∀ r, fpTotalScore q X r =
      ∑ j : Fin d, (r j - q j) * (bernScore (fun i => X i j) (q j) / (q j * (1 - q j))) := by
    intro r
    unfold fpTotalScore fpScore bernScore
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
  simp_rw [hswap]
  have hterm_bdd : ∀ j ∈ (Finset.univ : Finset (Fin d)), ∀ r,
      |if r ∈ (M X).support then
        (r j - q j) * (bernScore (fun i => X i j) (q j) / (q j * (1 - q j))) else 0| ≤
        (1 / 3 : ℝ) * (n * 3) := by
    intro j _ r
    by_cases hr : r ∈ (M X).support
    · rw [ite_eq_left hr, abs_mul]
      have hrj := abs_sub_le_third_of_inMiddleCube (hRange X r hr) hq j
      have hden : (2 / 9 : ℝ) ≤ q j * (1 - q j) := by nlinarith [(hq j).1, (hq j).2]
      have hden_pos : 0 < q j * (1 - q j) := by linarith
      have hsc : |bernScore (fun i => X i j) (q j)| ≤ (n : ℝ) * (2 / 3) := by
        unfold bernScore
        calc
          |∑ i : Fin n, ((if X i j then (1 : ℝ) else 0) - q j)|
              ≤ ∑ i : Fin n, |(if X i j then (1 : ℝ) else 0) - q j| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, ((2 : ℝ) / 3) := Finset.sum_le_sum fun i _ => by
              cases X i j <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [abs_le] <;>
                constructor <;> linarith [(hq j).1, (hq j).2]
          _ = (n : ℝ) * (2 / 3) := by simp
      have hfrac : |bernScore (fun i => X i j) (q j) / (q j * (1 - q j))| ≤ (n : ℝ) * 3 := by
        rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_le_mul hrj hfrac (abs_nonneg _) (by norm_num)
    · rw [ite_eq_right hr, abs_zero]
      positivity
  have hcongr1 :
      pmfExpect (M X) (fun r => ∑ j : Fin d,
        (r j - q j) * (bernScore (fun i => X i j) (q j) / (q j * (1 - q j)))) =
      pmfExpect (M X) (fun r => ∑ j : Fin d,
        if r ∈ (M X).support then
          (r j - q j) * (bernScore (fun i => X i j) (q j) / (q j * (1 - q j))) else 0) :=
    pmfExpect_congr_support (M X) fun r hr =>
      Finset.sum_congr rfl fun _ _ => (ite_eq_left hr).symm
  rw [hcongr1, pmfExpect_finset_sum _ _ _ hterm_bdd]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcongr2 :
      pmfExpect (M X) (fun r => if r ∈ (M X).support then
        (r j - q j) * (bernScore (fun i => X i j) (q j) / (q j * (1 - q j))) else 0) =
      pmfExpect (M X) (fun r => (bernScore (fun i => X i j) (q j) / (q j * (1 - q j))) *
        ((if r ∈ (M X).support then r j else 0) - q j)) :=
    pmfExpect_congr_support (M X) fun r hr => by rw [ite_eq_left hr, ite_eq_left hr]; ring
  rw [hcongr2, pmfExpect_const_mul,
    pmfExpect_sub (M X) (Bf := 1) (Bg := |q j|) (fun r => by
      by_cases hr : r ∈ (M X).support
      · rw [ite_eq_left hr, abs_le]
        constructor <;> linarith [(hRange X r hr j).1, (hRange X r hr j).2]
      · rw [ite_eq_right hr, abs_zero]; norm_num) (fun _ => le_rfl),
    pmfExpect_const]
  have hcongr3 :
      pmfExpect (M X) (fun r => if r ∈ (M X).support then r j else 0) =
        pmfExpect (M X) (fun r => r j) :=
    pmfExpect_congr_support (M X) fun r hr => ite_eq_left hr
  rw [hcongr3]
  ring

private theorem pmfExpect_coord_mse_eq {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hRange : ∀ X, ∀ r ∈ (M X).support, InMiddleCube d r)
    (q : Fin d → ℝ) (hq : InMiddleCube d q) (X : Fin n → Fin d → Bool) :
    pmfExpect (M X) (fun r => l2DistSq r q) =
      ∑ j : Fin d, pmfExpect (M X) (fun r => (r j - q j) ^ 2) := by
  classical
  simp_rw [l2DistSq_eq_sum]
  have hcongr :
      pmfExpect (M X) (fun r => ∑ j : Fin d, (r j - q j) ^ 2) =
        pmfExpect (M X) (fun r => ∑ j : Fin d,
          if r ∈ (M X).support then (r j - q j) ^ 2 else 0) :=
    pmfExpect_congr_support (M X) fun r hr =>
      Finset.sum_congr rfl fun _ _ => (ite_eq_left hr).symm
  rw [hcongr, pmfExpect_finset_sum (B := (1 / 9 : ℝ)) _ _ _ (fun j _ r => by
    by_cases hr : r ∈ (M X).support
    · rw [ite_eq_left hr, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have h := abs_sub_le_third_of_inMiddleCube (hRange X r hr) hq j
      nlinarith [abs_nonneg (r j - q j)]
    · rw [ite_eq_right hr, abs_zero]; norm_num)]
  refine Finset.sum_congr rfl fun _ _ =>
    pmfExpect_congr_support (M X) fun r hr => ite_eq_left hr

private theorem integrable_of_continuous_bounded_priorPi {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ p, |f p| ≤ C) :
    Integrable f (priorPi d) := by
  refine Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun p => ?_)
  simpa [Real.norm_eq_abs] using hC p

private theorem continuous_fpCoordScore {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)) (j : Fin d) :
    Continuous (fun p : Fin d → ℝ =>
      ∑ X : Fin n → Fin d → Bool,
        (∏ k : Fin d, bernWeight (fun i => X i k) (clampToThirdTwoThirds p k)) *
          ((pmfExpect (M X) (fun r => r j) - clampToThirdTwoThirds p j) *
            (bernScore (fun i => X i j) (clampToThirdTwoThirds p j) /
              (clampToThirdTwoThirds p j * (1 - clampToThirdTwoThirds p j))))) := by
  refine continuous_finset_sum' _ fun X _ => Continuous.mul ?_ ?_
  · exact continuous_finset_prod' _ fun k _ => continuous_bernWeight_clamp X k
  · refine (continuous_const.sub (continuous_clampThird j)).mul ?_
    refine Continuous.div ?_ ?_ fun p => ?_
    · unfold bernScore
      exact continuous_finset_sum' _ fun _ _ => continuous_const.sub (continuous_clampThird j)
    · exact (continuous_clampThird j).mul (continuous_const.sub (continuous_clampThird j))
    · have hq := clampToThirdTwoThirds_inMiddleCube p j
      nlinarith [hq.1, hq.2]

private theorem continuous_fpCoordMSE {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hRange : ∀ X, ∀ r ∈ (M X).support, InMiddleCube d r) (j : Fin d) :
    Continuous (fun p : Fin d → ℝ =>
      ∑ X : Fin n → Fin d → Bool,
        (∏ k : Fin d, bernWeight (fun i => X i k) (clampToThirdTwoThirds p k)) *
          pmfExpect (M X) (fun r => (r j - clampToThirdTwoThirds p j) ^ 2)) := by
  have hEq :
      (fun p : Fin d → ℝ =>
        ∑ X : Fin n → Fin d → Bool,
          (∏ k : Fin d, bernWeight (fun i => X i k) (clampToThirdTwoThirds p k)) *
            pmfExpect (M X) (fun r => (r j - clampToThirdTwoThirds p j) ^ 2)) =
      fun p =>
        ∑ X : Fin n → Fin d → Bool,
          (∏ k : Fin d, bernWeight (fun i => X i k) (clampToThirdTwoThirds p k)) *
            (pmfExpect (M X) (fun r => (r j) ^ 2) -
              2 * clampToThirdTwoThirds p j * pmfExpect (M X) (fun r => r j) +
              (clampToThirdTwoThirds p j) ^ 2) := by
    classical
    funext p
    refine Finset.sum_congr rfl fun X _ => congrArg _ ?_
    set qj := clampToThirdTwoThirds p j
    have hcongr :
        pmfExpect (M X) (fun r => (r j - qj) ^ 2) =
          pmfExpect (M X) (fun r =>
            ((if r ∈ (M X).support then (r j) ^ 2 else 0) -
              2 * qj * (if r ∈ (M X).support then r j else 0)) + qj ^ 2) :=
      pmfExpect_congr_support (M X) fun r hr => by rw [ite_eq_left hr, ite_eq_left hr]; ring
    have hr1 : ∀ r, |if r ∈ (M X).support then r j else 0| ≤ 1 := fun r => by
      by_cases hr : r ∈ (M X).support
      · rw [ite_eq_left hr, abs_le]
        constructor <;> linarith [(hRange X r hr j).1, (hRange X r hr j).2]
      · rw [ite_eq_right hr, abs_zero]; norm_num
    have hr2 : ∀ r, |if r ∈ (M X).support then (r j) ^ 2 else 0| ≤ 1 := fun r => by
      by_cases hr : r ∈ (M X).support
      · rw [ite_eq_left hr, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hRange X r hr j).1, (hRange X r hr j).2]
      · rw [ite_eq_right hr, abs_zero]; norm_num
    have h2r : ∀ r, |2 * qj * (if r ∈ (M X).support then r j else 0)| ≤ |2 * qj| * 1 := fun r => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr1 r) (abs_nonneg _)
    rw [hcongr,
      pmfExpect_add (M X) (fun r => (abs_sub _ _).trans (add_le_add (hr2 r) (h2r r)))
        (fun _ => le_refl |qj ^ 2|),
      pmfExpect_sub (M X) hr2 h2r, pmfExpect_const_mul, pmfExpect_const,
      pmfExpect_congr_support (M X) (fun r hr => ite_eq_left hr),
      pmfExpect_congr_support (M X) (fun r hr => ite_eq_left hr)]
  rw [hEq]
  refine continuous_finset_sum' _ fun X _ => Continuous.mul ?_ ?_
  · exact continuous_finset_prod' _ fun k _ => continuous_bernWeight_clamp X k
  · exact (continuous_const.sub ((continuous_const.mul (continuous_clampThird j)).mul
      continuous_const)).add ((continuous_clampThird j).pow 2)

private theorem sum_bernWeight_mul_bernScore_eq_zero {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) :
    ∑ x : Fin n → Bool, bernWeight x t * bernScore x t = 0 := by
  have ht_unit : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpi : ∀ x : Fin n → Bool,
      bernWeight x t =
        (Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliPMF t ht_unit) x).toReal := by
    intro x
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    unfold bernWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hx : x i
    · simpa [hx] using (bernoulliPMF_toReal_false t ht_unit).symm
    · simpa [hx] using (bernoulliPMF_toReal_true t ht_unit).symm
  simp_rw [hpi]
  unfold bernScore
  rw [Cslib.Probability.PMF.sum_pi_mul_sum (fun _ : Fin n => bernoulliPMF t ht_unit)
    (fun _ b => (if b then (1 : ℝ) else 0) - t)]
  refine Finset.sum_eq_zero fun _ _ => ?_
  rw [Fintype.sum_bool, bernoulliPMF_toReal_true, bernoulliPMF_toReal_false]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Integrability of `fpExpectedMSE M` under `priorPi d`. -/
theorem integrable_fpExpectedMSE {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hRange : ∀ X, ∀ r ∈ (M X).support, InMiddleCube d r) :
    Integrable (fpExpectedMSE M) (priorPi d) := by
  have hcont : Continuous (fpExpectedMSE M) := by
    have hEq : fpExpectedMSE M = fun p =>
        ∑ j : Fin d, ∑ X : Fin n → Fin d → Bool,
          (∏ k : Fin d, bernWeight (fun i => X i k) (clampToThirdTwoThirds p k)) *
            pmfExpect (M X) (fun r => (r j - clampToThirdTwoThirds p j) ^ 2) := by
      funext p
      unfold fpExpectedMSE
      set q := clampToThirdTwoThirds p
      have hq := clampToThirdTwoThirds_inMiddleCube p
      rw [pmfExpect_bind_of_support_bdd _ M (B := (d : ℝ) / 9) (by positivity) (fun X _ r hr => by
        rw [abs_of_nonneg (l2DistSq_nonneg r q)]
        exact l2DistSq_le_div_nine_of_inMiddleCube (hRange X r hr) hq),
        pmfExpect_eq_sum]
      simp_rw [pi_bernoulliProduct_toReal_eq_prod_bernWeight,
        pmfExpect_coord_mse_eq M hRange _ (clampToThirdTwoThirds_inMiddleCube p), Finset.mul_sum]
      exact Finset.sum_comm
    rw [hEq]
    exact continuous_finset_sum' _ fun j _ => continuous_fpCoordMSE M hRange j
  refine integrable_of_continuous_bounded_priorPi hcont (C := (d : ℝ) / 9) fun p => ?_
  rw [abs_of_nonneg (fpExpectedMSE_nonneg M p)]
  unfold fpExpectedMSE
  set q := clampToThirdTwoThirds p
  have hq := clampToThirdTwoThirds_inMiddleCube p
  classical
  rw [pmfExpect_congr_support _ (g := fun r => if r ∈ ((Cslib.Probability.PMF.pi fun _ : Fin n =>
      bernoulliProduct q hq.inUnitCube).bind M).support then l2DistSq r q else 0)
    fun r hr => (ite_eq_left hr).symm]
  refine pmfExpect_le_const _ (B := (d : ℝ) / 9) (fun r => by
    by_cases hr : r ∈ ((Cslib.Probability.PMF.pi fun _ : Fin n =>
        bernoulliProduct q hq.inUnitCube).bind M).support
    · rw [ite_eq_left hr, abs_of_nonneg (l2DistSq_nonneg _ _)]
      rw [PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨X, _, hXr⟩
      exact l2DistSq_le_div_nine_of_inMiddleCube (hRange X r hXr) hq
    · rw [ite_eq_right hr, abs_zero]; positivity) (fun r => by
    by_cases hr : r ∈ ((Cslib.Probability.PMF.pi fun _ : Fin n =>
        bernoulliProduct q hq.inUnitCube).bind M).support
    · rw [ite_eq_left hr]
      rw [PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨X, _, hXr⟩
      exact l2DistSq_le_div_nine_of_inMiddleCube (hRange X r hXr) hq
    · rw [ite_eq_right hr]; positivity)

/-- Integrability of `fpExpectedScore M` under `priorPi d`. -/
theorem integrable_fpExpectedScore {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hRange : ∀ X, ∀ r ∈ (M X).support, InMiddleCube d r) :
    Integrable (fpExpectedScore M) (priorPi d) := by
  have hcont : Continuous (fpExpectedScore M) := by
    have hEq : fpExpectedScore M = fun p =>
        ∑ j : Fin d, ∑ X : Fin n → Fin d → Bool,
          (∏ k : Fin d, bernWeight (fun i => X i k) (clampToThirdTwoThirds p k)) *
            ((pmfExpect (M X) (fun r => r j) - clampToThirdTwoThirds p j) *
              (bernScore (fun i => X i j) (clampToThirdTwoThirds p j) /
                (clampToThirdTwoThirds p j * (1 - clampToThirdTwoThirds p j)))) := by
      funext p
      unfold fpExpectedScore
      rw [pmfExpect_eq_sum]
      simp_rw [pi_bernoulliProduct_toReal_eq_prod_bernWeight,
        pmfExpect_coord_score_eq M hRange _ (clampToThirdTwoThirds_inMiddleCube p),
        Finset.mul_sum]
      exact Finset.sum_comm
    rw [hEq]
    exact continuous_finset_sum' _ fun j _ => continuous_fpCoordScore M j
  refine integrable_of_continuous_bounded_priorPi hcont (C := (n : ℝ) * (d : ℝ)) fun p => ?_
  unfold fpExpectedScore
  set q := clampToThirdTwoThirds p
  have hq := clampToThirdTwoThirds_inMiddleCube p
  rw [pmfExpect_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ X : Fin n → Fin d → Bool,
        |(Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct q hq.inUnitCube) X).toReal *
          pmfExpect (M X) (fun r => fpTotalScore q X r)|
        ≤ ∑ X : Fin n → Fin d → Bool,
          (Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct q hq.inUnitCube) X).toReal *
            ((n : ℝ) * (d : ℝ)) := by
          refine Finset.sum_le_sum fun X _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          classical
          have hc : pmfExpect (M X) (fun r => fpTotalScore q X r) =
              pmfExpect (M X) (fun r =>
                if r ∈ (M X).support then fpTotalScore q X r else 0) :=
            pmfExpect_congr_support (M X) fun r hr => (ite_eq_left hr).symm
          rw [hc]
          have hbdd : ∀ r, |if r ∈ (M X).support then fpTotalScore q X r else 0| ≤
              (n : ℝ) * (d : ℝ) := fun r => by
            by_cases hr : r ∈ (M X).support
            · rw [ite_eq_left hr]
              unfold fpTotalScore
              calc
                |∑ i : Fin n, fpScore q (X i) r| ≤ ∑ i : Fin n, |fpScore q (X i) r| :=
                  Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _i : Fin n, (d : ℝ) :=
                  Finset.sum_le_sum fun i _ => abs_fpScore_le_card hq (hRange X r hr) (X i)
                _ = (n : ℝ) * (d : ℝ) := by simp
            · rw [ite_eq_right hr, abs_zero]; positivity
          exact (abs_pmfExpect_le (M X) hbdd).trans
            (pmfExpect_le_const (M X) (fun r => by simpa [abs_abs] using hbdd r) hbdd)
    _ = (n : ℝ) * (d : ℝ) := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- **Multi-dimensional fingerprinting lower bound**: for any mechanism `M` outputting in
`[1/3, 2/3]^d`,
`d / 2 - 180 * ∫ fpExpectedMSE M p dπ^d ≤ ∫ fpExpectedScore M p dπ^d`. -/
theorem fingerprinting_correlation_lb {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hRange : ∀ X, ∀ r ∈ (M X).support, InMiddleCube d r) :
    (d : ℝ) / 2 - 180 * ∫ p, fpExpectedMSE M p ∂priorPi d ≤
      ∫ p, fpExpectedScore M p ∂priorPi d := by
  classical
  let scoreJ (j : Fin d) (p : Fin d → ℝ) : ℝ :=
    ∑ X : Fin n → Fin d → Bool,
      (∏ k : Fin d, bernWeight (fun i => X i k) (clampToThirdTwoThirds p k)) *
        ((pmfExpect (M X) (fun r => r j) - clampToThirdTwoThirds p j) *
          (bernScore (fun i => X i j) (clampToThirdTwoThirds p j) /
            (clampToThirdTwoThirds p j * (1 - clampToThirdTwoThirds p j))))
  let mseJ (j : Fin d) (p : Fin d → ℝ) : ℝ :=
    ∑ X : Fin n → Fin d → Bool,
      (∏ k : Fin d, bernWeight (fun i => X i k) (clampToThirdTwoThirds p k)) *
        pmfExpect (M X) (fun r => (r j - clampToThirdTwoThirds p j) ^ 2)
  have hscore_sum : fpExpectedScore M = fun p => ∑ j : Fin d, scoreJ j p := by
    funext p
    unfold fpExpectedScore
    rw [pmfExpect_eq_sum]
    simp_rw [pi_bernoulliProduct_toReal_eq_prod_bernWeight,
      pmfExpect_coord_score_eq M hRange _ (clampToThirdTwoThirds_inMiddleCube p),
      Finset.mul_sum]
    exact Finset.sum_comm
  have hmse_sum : fpExpectedMSE M = fun p => ∑ j : Fin d, mseJ j p := by
    funext p
    unfold fpExpectedMSE
    set q := clampToThirdTwoThirds p
    have hq := clampToThirdTwoThirds_inMiddleCube p
    rw [pmfExpect_bind_of_support_bdd _ M (B := (d : ℝ) / 9) (by positivity) (fun X _ r hr => by
      rw [abs_of_nonneg (l2DistSq_nonneg r q)]
      exact l2DistSq_le_div_nine_of_inMiddleCube (hRange X r hr) hq),
      pmfExpect_eq_sum]
    simp_rw [pi_bernoulliProduct_toReal_eq_prod_bernWeight,
      pmfExpect_coord_mse_eq M hRange _ (clampToThirdTwoThirds_inMiddleCube p), Finset.mul_sum]
    exact Finset.sum_comm
  have hscoreJ_bdd (j : Fin d) (p : Fin d → ℝ) : |scoreJ j p| ≤ (n : ℝ) := by
    set q := clampToThirdTwoThirds p
    have hq := clampToThirdTwoThirds_inMiddleCube p
    have h1 : scoreJ j p = ∑ X : Fin n → Fin d → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct q hq.inUnitCube) X).toReal *
          ((pmfExpect (M X) (fun r => r j) - q j) *
            (bernScore (fun i => X i j) (q j) / (q j * (1 - q j)))) := by
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [pi_bernoulliProduct_toReal_eq_prod_bernWeight]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ X : Fin n → Fin d → Bool,
          |(Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct q hq.inUnitCube) X).toReal *
            ((pmfExpect (M X) (fun r => r j) - q j) *
              (bernScore (fun i => X i j) (q j) / (q j * (1 - q j))))|
          ≤ ∑ X : Fin n → Fin d → Bool,
              (Cslib.Probability.PMF.pi
                (fun _ : Fin n => bernoulliProduct q hq.inUnitCube) X).toReal * (n : ℝ) := by
            refine Finset.sum_le_sum fun X _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hdiff : |pmfExpect (M X) (fun r => r j) - q j| ≤ 1 / 3 := by
              have hsub : pmfExpect (M X) (fun r => r j) - q j =
                  pmfExpect (M X) (fun r =>
                    if r ∈ (M X).support then r j - q j else 0) := by
                have hc : pmfExpect (M X) (fun r => r j) =
                    pmfExpect (M X) (fun r => if r ∈ (M X).support then r j else 0) :=
                  pmfExpect_congr_support (M X) fun r hr => (ite_eq_left hr).symm
                conv_lhs => rw [hc, ← pmfExpect_const (M X) (q j),
                  ← pmfExpect_sub (M X) (Bf := 1) (Bg := |q j|) (fun r => by
                    by_cases hr : r ∈ (M X).support
                    · rw [ite_eq_left hr, abs_le]
                      constructor <;> linarith [(hRange X r hr j).1, (hRange X r hr j).2]
                    · rw [ite_eq_right hr, abs_zero]; norm_num) (fun _ => le_rfl)]
                exact pmfExpect_congr_support (M X) fun r hr => by
                  rw [ite_eq_left hr, ite_eq_left hr]
              rw [hsub]
              have hbdd : ∀ r, |if r ∈ (M X).support then r j - q j else 0| ≤ 1 / 3 := fun r => by
                by_cases hr : r ∈ (M X).support
                · rw [ite_eq_left hr]
                  exact abs_sub_le_third_of_inMiddleCube (hRange X r hr) hq j
                · rw [ite_eq_right hr, abs_zero]; norm_num
              exact (abs_pmfExpect_le (M X) hbdd).trans
                (pmfExpect_le_const (M X) (fun r => by simpa [abs_abs] using hbdd r) hbdd)
            have hden : (2 / 9 : ℝ) ≤ q j * (1 - q j) := by nlinarith [(hq j).1, (hq j).2]
            have hden_pos : 0 < q j * (1 - q j) := by linarith
            have hsc : |bernScore (fun i => X i j) (q j)| ≤ (n : ℝ) * (2 / 3) := by
              unfold bernScore
              calc
                |∑ i : Fin n, ((if X i j then (1 : ℝ) else 0) - q j)|
                    ≤ ∑ i : Fin n, |(if X i j then (1 : ℝ) else 0) - q j| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _i : Fin n, ((2 : ℝ) / 3) := Finset.sum_le_sum fun i _ => by
                    cases X i j <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [abs_le] <;>
                      constructor <;> linarith [(hq j).1, (hq j).2]
                _ = (n : ℝ) * (2 / 3) := by simp
            have hfrac : |bernScore (fun i => X i j) (q j) / (q j * (1 - q j))| ≤ (n : ℝ) * 3 := by
              rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
            calc
              |pmfExpect (M X) (fun r => r j) - q j| *
                  |bernScore (fun i => X i j) (q j) / (q j * (1 - q j))|
                  ≤ (1 / 3 : ℝ) * ((n : ℝ) * 3) :=
                    mul_le_mul hdiff hfrac (abs_nonneg _) (by norm_num)
              _ = (n : ℝ) := by ring
      _ = (n : ℝ) := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hmseJ_bdd (j : Fin d) (p : Fin d → ℝ) : |mseJ j p| ≤ 1 / 9 := by
    set q := clampToThirdTwoThirds p
    have hq := clampToThirdTwoThirds_inMiddleCube p
    have h1 : mseJ j p = ∑ X : Fin n → Fin d → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct q hq.inUnitCube) X).toReal *
          pmfExpect (M X) (fun r => (r j - q j) ^ 2) := by
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [pi_bernoulliProduct_toReal_eq_prod_bernWeight]
    rw [h1, abs_of_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (pmfExpect_nonneg _ fun _ => sq_nonneg _))]
    calc
      ∑ X : Fin n → Fin d → Bool,
          (Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct q hq.inUnitCube) X).toReal *
            pmfExpect (M X) (fun r => (r j - q j) ^ 2)
          ≤ ∑ X : Fin n → Fin d → Bool,
              (Cslib.Probability.PMF.pi
                (fun _ : Fin n => bernoulliProduct q hq.inUnitCube) X).toReal * (1 / 9 : ℝ) := by
            refine Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hc : pmfExpect (M X) (fun r => (r j - q j) ^ 2) =
                pmfExpect (M X) (fun r => if r ∈ (M X).support then (r j - q j) ^ 2 else 0) :=
              pmfExpect_congr_support (M X) fun r hr => (ite_eq_left hr).symm
            rw [hc]
            refine pmfExpect_le_const (M X) (B := (1 / 9 : ℝ)) (fun r => by
              by_cases hr : r ∈ (M X).support
              · rw [ite_eq_left hr, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                have h := abs_sub_le_third_of_inMiddleCube (hRange X r hr) hq j
                nlinarith [abs_nonneg (r j - q j)]
              · rw [ite_eq_right hr, abs_zero]; norm_num) (fun r => by
              by_cases hr : r ∈ (M X).support
              · rw [ite_eq_left hr, ← sq_abs]
                have h := abs_sub_le_third_of_inMiddleCube (hRange X r hr) hq j
                nlinarith [abs_nonneg (r j - q j)]
              · rw [ite_eq_right hr]; norm_num)
      _ = 1 / 9 := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hintScore (j : Fin d) : Integrable (scoreJ j) (priorPi d) :=
    integrable_of_continuous_bounded_priorPi (continuous_fpCoordScore M j) (hscoreJ_bdd j)
  have hintMSE (j : Fin d) : Integrable (mseJ j) (priorPi d) :=
    integrable_of_continuous_bounded_priorPi (continuous_fpCoordMSE M hRange j) (hmseJ_bdd j)
  have hcoord_lb (j : Fin d) :
      (1 / 2 : ℝ) - 180 * ∫ p, mseJ j p ∂priorPi d ≤ ∫ p, scoreJ j p ∂priorPi d := by
    have hFubScore := MeasureTheory.integral_integral_update
      (fun _ : Fin d => priorMeasure) (hintScore j) j
    have hFubMSE := MeasureTheory.integral_integral_update
      (fun _ : Fin d => priorMeasure) (hintMSE j) j
    change ∫ p, (∫ t, scoreJ j (Function.update p j t) ∂priorMeasure) ∂priorPi d =
      ∫ p, scoreJ j p ∂priorPi d at hFubScore
    change ∫ p, (∫ t, mseJ j (Function.update p j t) ∂priorMeasure) ∂priorPi d =
      ∫ p, mseJ j p ∂priorPi d at hFubMSE
    have hline (p : Fin d → ℝ) (hp : InMiddleCube d p) :
        (1 / 2 : ℝ) - 180 * ∫ t, mseJ j (Function.update p j t) ∂priorMeasure ≤
          ∫ t, scoreJ j (Function.update p j t) ∂priorMeasure := by
      rw [integral_priorMeasure, integral_priorMeasure]
      let g : ℝ → ℝ := fun t =>
        ∑ X : Fin n → Fin d → Bool,
          (∏ k ∈ Finset.univ.erase j, bernWeight (fun i => X i k) (p k)) *
            bernWeight (fun i => X i j) t * pmfExpect (M X) (fun r => r j)
      let g' : ℝ → ℝ := fun t =>
        ∑ X : Fin n → Fin d → Bool,
          (∏ k ∈ Finset.univ.erase j, bernWeight (fun i => X i k) (p k)) *
            (bernWeight (fun i => X i j) t * (bernScore (fun i => X i j) t / (t * (1 - t)))) *
            pmfExpect (M X) (fun r => r j)
      have hderiv : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), HasDerivAt g (g' t) t := by
        intro t ht
        dsimp only [g, g']
        refine HasDerivAt.fun_sum fun X _ => ?_
        exact (((hasDerivAt_bernWeight (fun i => X i j) ht).const_mul _).mul_const _)
      have hcont_g' : ContinuousOn g' (Set.Icc (1 / 3 : ℝ) (2 / 3)) := by
        dsimp only [g']
        refine continuousOn_finset_sum' _ fun X _ => ?_
        refine (continuousOn_const.mul ?_).mul continuousOn_const
        have hbw : ContinuousOn (fun t : ℝ => bernWeight (fun i => X i j) t)
            (Set.Icc (1 / 3 : ℝ) (2 / 3)) := by
          unfold bernWeight
          exact (continuous_finset_prod' _ fun i _ => by
            cases hX : X i j
            · simp only [hX, ↓reduceIte, Bool.false_eq_true]
              exact continuous_const.sub continuous_id
            · simp only [hX, ↓reduceIte]
              exact continuous_id).continuousOn
        have hbs : ContinuousOn (fun t : ℝ => bernScore (fun i => X i j) t)
            (Set.Icc (1 / 3 : ℝ) (2 / 3)) := by
          unfold bernScore
          exact (continuous_finset_sum' _ fun _ _ =>
            continuous_const.sub continuous_id).continuousOn
        refine hbw.mul (hbs.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
          fun t ht => ?_)
        nlinarith [ht.1, ht.2]
      have h1d := fingerprinting_1d_integral hderiv hcont_g'
      have hscore_eq : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3),
          scoreJ j (Function.update p j t) = g' t := by
        intro t ht
        have hupd : InMiddleCube d (Function.update p j t) := fun k => by
          rcases eq_or_ne k j with rfl | hkj
          · simpa using ht
          · simpa [Function.update_of_ne hkj] using hp k
        dsimp only [scoreJ, g']
        rw [clampToThirdTwoThirds_eq_of_mem hupd]
        have hsum_zero :
            ∑ X : Fin n → Fin d → Bool,
              (∏ k : Fin d, bernWeight (fun i => X i k) (Function.update p j t k)) *
                (t * (bernScore (fun i => X i j) t / (t * (1 - t)))) = 0 := by
          have hfactor : ∀ X : Fin n → Fin d → Bool,
              (∏ k : Fin d, bernWeight (fun i => X i k) (Function.update p j t k)) *
                (t * (bernScore (fun i => X i j) t / (t * (1 - t)))) =
              (Cslib.Probability.PMF.pi (fun _ : Fin n =>
                bernoulliProduct (Function.update p j t) hupd.inUnitCube) X).toReal *
                (t / (t * (1 - t)) * bernScore (fun i => X i j) t) := by
            intro X
            rw [pi_bernoulliProduct_toReal_eq_prod_bernWeight]
            ring
          simp_rw [hfactor]
          have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hmap :
              ∑ X : Fin n → Fin d → Bool,
                (Cslib.Probability.PMF.pi (fun _ : Fin n =>
                  bernoulliProduct (Function.update p j t) hupd.inUnitCube) X).toReal *
                  (t / (t * (1 - t)) * bernScore (fun i => X i j) t) =
              ∑ x : Fin n → Bool,
                (Cslib.Probability.PMF.pi (fun _ : Fin n =>
                  bernoulliPMF t ht01) x).toReal *
                  (t / (t * (1 - t)) * bernScore x t) := by
            have heval :
                (Cslib.Probability.PMF.pi (fun _ : Fin n =>
                  bernoulliProduct (Function.update p j t) hupd.inUnitCube)).map
                  (fun (X : Fin n → Fin d → Bool) (i : Fin n) => X i j) =
                Cslib.Probability.PMF.pi (fun _ : Fin n =>
                  bernoulliPMF t ht01) := by
              rw [← Cslib.Probability.PMF.pi_map
                (p := fun _ : Fin n =>
                  bernoulliProduct (Function.update p j t) hupd.inUnitCube)
                (f := fun _ v => v j)]
              congr 1
              funext _
              have hm := bernoulliProduct_map_eval (Function.update p j t) hupd.inUnitCube j
              simpa [Function.update_self] using hm
            rw [← heval, Cslib.Probability.PMF.sum_map_mul]
          rw [hmap]
          have hrew : ∀ x : Fin n → Bool,
              (Cslib.Probability.PMF.pi (fun _ : Fin n =>
                bernoulliPMF t ht01) x).toReal = bernWeight x t := by
            intro x
            rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
            unfold bernWeight
            refine Finset.prod_congr rfl fun i _ => ?_
            cases hx : x i
            · simpa [hx] using bernoulliPMF_toReal_false t ht01
            · simpa [hx] using bernoulliPMF_toReal_true t ht01
          simp_rw [hrew, mul_left_comm _ (t / (t * (1 - t))), ← Finset.mul_sum,
            sum_bernWeight_mul_bernScore_eq_zero ht, mul_zero]
        have hsplit :
            ∑ X : Fin n → Fin d → Bool,
              (∏ k : Fin d, bernWeight (fun i => X i k) (Function.update p j t k)) *
                ((pmfExpect (M X) (fun r => r j) - Function.update p j t j) *
                  (bernScore (fun i => X i j) (Function.update p j t j) /
                    (Function.update p j t j * (1 - Function.update p j t j)))) =
            (∑ X : Fin n → Fin d → Bool,
              (∏ k ∈ Finset.univ.erase j, bernWeight (fun i => X i k) (p k)) *
                (bernWeight (fun i => X i j) t * (bernScore (fun i => X i j) t / (t * (1 - t)))) *
                pmfExpect (M X) (fun r => r j)) -
            (∑ X : Fin n → Fin d → Bool,
              (∏ k : Fin d, bernWeight (fun i => X i k) (Function.update p j t k)) *
                (t * (bernScore (fun i => X i j) t / (t * (1 - t))))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [← Finset.mul_prod_erase (s := Finset.univ)
            (f := fun k => bernWeight (fun i => X i k) (Function.update p j t k))
            (Finset.mem_univ j)]
          have herase :
              ∏ k ∈ Finset.univ.erase j, bernWeight (fun i => X i k) (Function.update p j t k) =
                ∏ k ∈ Finset.univ.erase j, bernWeight (fun i => X i k) (p k) :=
            Finset.prod_congr rfl fun k hk => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
          rw [herase, Function.update_self]
          ring
        rw [hsplit, hsum_zero, sub_zero]
      have hmse_le : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3),
          (g t - t) ^ 2 ≤ mseJ j (Function.update p j t) := by
        intro t ht
        have hupd : InMiddleCube d (Function.update p j t) := fun k => by
          rcases eq_or_ne k j with rfl | hkj
          · simpa using ht
          · simpa [Function.update_of_ne hkj] using hp k
        let μX := Cslib.Probability.PMF.pi (fun _ : Fin n =>
          bernoulliProduct (Function.update p j t) hupd.inUnitCube)
        have hg_eq : g t - t = pmfExpect (μX.bind M) (fun r => r j - t) := by
          rw [pmfExpect_bind_of_support_bdd μX M (B := 1) zero_le_one (fun X _ r hr => by
            rw [abs_le]
            constructor <;> linarith [(hRange X r hr j).1, (hRange X r hr j).2, ht.1, ht.2]),
            pmfExpect_eq_sum]
          have hsub_t : t = ∑ X : Fin n → Fin d → Bool, (μX X).toReal * t := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          have hgt : g t = ∑ X : Fin n → Fin d → Bool,
              (μX X).toReal * pmfExpect (M X) (fun r => r j) := by
            dsimp only [g]
            refine Finset.sum_congr rfl fun X _ => ?_
            rw [pi_bernoulliProduct_toReal_eq_prod_bernWeight,
              ← Finset.mul_prod_erase (s := Finset.univ)
                (f := fun k => bernWeight (fun i => X i k) (Function.update p j t k))
                (Finset.mem_univ j)]
            have herase :
                ∏ k ∈ Finset.univ.erase j, bernWeight (fun i => X i k) (Function.update p j t k) =
                  ∏ k ∈ Finset.univ.erase j, bernWeight (fun i => X i k) (p k) :=
              Finset.prod_congr rfl fun k hk => by
                rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
            rw [herase, Function.update_self, mul_comm (bernWeight _ t)]
          conv_lhs => rw [hgt, hsub_t]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [← mul_sub]
          congr 1
          have hc : pmfExpect (M X) (fun r => r j) =
              pmfExpect (M X) (fun r => if r ∈ (M X).support then r j else 0) :=
            pmfExpect_congr_support (M X) fun r hr => (ite_eq_left hr).symm
          conv_lhs => rw [hc, ← pmfExpect_const (M X) t, ← pmfExpect_sub (M X) (Bf := 1) (Bg := |t|)
            (fun r => by
              by_cases hr : r ∈ (M X).support
              · rw [ite_eq_left hr, abs_le]
                constructor <;> linarith [(hRange X r hr j).1, (hRange X r hr j).2]
              · rw [ite_eq_right hr, abs_zero]; norm_num) (fun _ => le_rfl)]
          exact pmfExpect_congr_support (M X) fun r hr => by rw [ite_eq_left hr]
        have hmse_eq : mseJ j (Function.update p j t) =
            pmfExpect (μX.bind M) (fun r => (r j - t) ^ 2) := by
          dsimp only [mseJ]
          rw [clampToThirdTwoThirds_eq_of_mem hupd, Function.update_self,
            pmfExpect_bind_of_support_bdd μX M (B := 1) zero_le_one (fun X _ r hr => by
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              have h := abs_sub_le_third_of_inMiddleCube (hRange X r hr) hupd j
              rw [Function.update_self] at h
              nlinarith [abs_nonneg (r j - t)]),
            pmfExpect_eq_sum]
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [pi_bernoulliProduct_toReal_eq_prod_bernWeight]
        rw [hg_eq, hmse_eq]
        exact sq_pmfExpect_le_pmfExpect_sq_of_support_bdd (μX.bind M) zero_le_one fun r hr => by
          rw [PMF.mem_support_bind_iff] at hr
          rcases hr with ⟨X, _, hXr⟩
          rw [abs_le]
          constructor <;> linarith [(hRange X r hXr j).1, (hRange X r hXr j).2, ht.1, ht.2]
      have hab : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
      have hScoreIntEq :
          ∫ t in (1 / 3 : ℝ)..(2 / 3), priorDensity t * scoreJ j (Function.update p j t) =
            ∫ t in (1 / 3 : ℝ)..(2 / 3), priorDensity t * g' t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hab] at ht
        rw [hscore_eq t ht]
      have hMSEIntLe :
          ∫ t in (1 / 3 : ℝ)..(2 / 3), priorDensity t * (g t - t) ^ 2 ≤
            ∫ t in (1 / 3 : ℝ)..(2 / 3), priorDensity t * mseJ j (Function.update p j t) := by
        have hg_cont : ContinuousOn g (Set.Icc (1 / 3 : ℝ) (2 / 3)) := fun t ht =>
          (hderiv t ht).continuousAt.continuousWithinAt
        have hmse_cont : Continuous (fun t : ℝ => mseJ j (Function.update p j t)) :=
          (continuous_fpCoordMSE M hRange j).comp (continuous_const.update j continuous_id)
        refine intervalIntegral.integral_mono_on hab
          ((continuous_priorDensity.continuousOn.mul
            ((hg_cont.sub continuousOn_id).pow 2)).intervalIntegrable_of_Icc hab)
          ((continuous_priorDensity.mul hmse_cont).intervalIntegrable _ _)
          fun t ht => mul_le_mul_of_nonneg_left (hmse_le t ht) (priorDensity_nonneg t)
      rw [hScoreIntEq]
      linarith
    have hintInnerScore : Integrable (fun p =>
        ∫ t, scoreJ j (Function.update p j t) ∂priorMeasure) (priorPi d) := by
      have hmp := MeasureTheory.measurePreserving_update (fun _ : Fin d => priorMeasure) j
      exact (hmp.integrable_comp_of_integrable (hintScore j)).integral_prod_left
    have hintInnerMSE : Integrable (fun p =>
        ∫ t, mseJ j (Function.update p j t) ∂priorMeasure) (priorPi d) := by
      have hmp := MeasureTheory.measurePreserving_update (fun _ : Fin d => priorMeasure) j
      exact (hmp.integrable_comp_of_integrable (hintMSE j)).integral_prod_left
    have hAvg := MeasureTheory.integral_mono_ae
      ((integrable_const ((1 / 2 : ℝ))).sub (hintInnerMSE.const_mul 180))
      hintInnerScore
      ((ae_inMiddleCube_priorPi d).mono fun p hp => hline p hp)
    change ∫ p, ((1 / 2 : ℝ) - 180 * ∫ t, mseJ j (Function.update p j t) ∂priorMeasure) ∂priorPi d ≤
      ∫ p, ∫ t, scoreJ j (Function.update p j t) ∂priorMeasure ∂priorPi d at hAvg
    rw [integral_sub (integrable_const _) (hintInnerMSE.const_mul 180), integral_const,
      integral_const_mul, probReal_univ, smul_eq_mul, one_mul, hFubScore, hFubMSE] at hAvg
    exact hAvg
  rw [hscore_sum, hmse_sum, MeasureTheory.integral_finsetSum _ fun j _ => hintScore j,
    MeasureTheory.integral_finsetSum _ fun j _ => hintMSE j, Finset.mul_sum]
  calc
    (d : ℝ) / 2 - ∑ j : Fin d, 180 * ∫ p, mseJ j p ∂priorPi d
        = ∑ j : Fin d, ((1 / 2 : ℝ) - 180 * ∫ p, mseJ j p ∂priorPi d) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
    _ ≤ ∑ j : Fin d, ∫ p, scoreJ j p ∂priorPi d :=
          Finset.sum_le_sum fun j _ => hcoord_lb j

end Papers.arxiv_2402_00267
