module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Tornabene, Marco Veneroni,
   Giuseppe Savaré, "Generalized Wasserstein Barycenters", arXiv:2411.06838,
   https://arxiv.org/abs/2411.06838. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2411_06838.Defs
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Generalized Wasserstein Barycenters: Non-Uniqueness Counterexample in `ℝ²`

This module formalizes Subsection 5.3 (`ssec:example`) of Tornabene, Veneroni, and Savaré,
*Generalized Wasserstein Barycenters* (`arXiv:2411.06838v2`): on `ℝ² = EuclideanSpace ℝ (Fin 2)`,
for `ν₀ = δ_{(0, 0)}`, `ν₁ = (1 / 2) (δ_{(-1, -1)} + δ_{(1, 1)})`,
`ν₂ = (1 / 2) (δ_{(1, -1)} + δ_{(-1, 1)})`, and signed weight measure
`λ = -δ_{ν₀} + δ_{ν₁} + δ_{ν₂}` (which has two positive weights and `λ(𝒫₂(ℝ²)) = 1`),
the generalized barycenter energy `ℰ(μ) = -W₂²(μ, ν₀) + W₂²(μ, ν₁) + W₂²(μ, ν₂)` satisfies:
- `ℰ(μ) ≥ 0` globally on `𝒫₂(ℝ²)`;
- `ℰ(μ) ≥ 2` for every `μ ∈ 𝒫₂(ℝ²)` supported on the diagonals `{|x| = |y|}`;
- Both `(1 / 2) (δ_{(-2, 0)} + δ_{(2, 0)})` and `(1 / 2) (δ_{(0, -2)} + δ_{(0, 2)})` attain the
  global minimum energy `0`, so uniqueness of the minimizer fails in `ℝ²`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_06838

private instance instFactOneLeTwoCE : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  ⟨one_le_two⟩

private theorem integrable_dirac_of_measurable_ce
    {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) (a : α) :
    Integrable f (Measure.dirac a) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_dirac' a (by fun_prop)]
  exact eNorm_lt_top

section TwoPositiveWeightsCounterexample

/-- Point `(x, y)` in `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def euclideanTwoPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding lemma for `euclideanTwoPt`. -/
theorem euclideanTwoPt_def (x y : ℝ) :
    euclideanTwoPt x y = WithLp.toLp 2 ![x, y] := by
  unfold euclideanTwoPt
  rfl

@[simp]
theorem euclideanTwoPt_apply_zero (x y : ℝ) : euclideanTwoPt x y 0 = x := by
  rw [euclideanTwoPt_def]
  rfl

@[simp]
theorem euclideanTwoPt_apply_one (x y : ℝ) : euclideanTwoPt x y 1 = y := by
  rw [euclideanTwoPt_def]
  rfl

private theorem norm_sq_r2 (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem inner_r2 (p q : EuclideanSpace ℝ (Fin 2)) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, mul_comm]

private theorem dist_sq_r2 (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [norm_sq_r2]
  rfl

private def twoPointMeasure (p q : EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac p + (1 / 2 : ℝ≥0∞) • Measure.dirac q

private instance instIsProbabilityMeasureTwoPoint (p q : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (twoPointMeasure p q) := by
  refine ⟨?_⟩
  dsimp only [twoPointMeasure]
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private def twoPointProb (p q : EuclideanSpace ℝ (Fin 2)) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  ⟨twoPointMeasure p q, instIsProbabilityMeasureTwoPoint p q⟩

/-- Symmetric two-point probability measure `(1 / 2) (δ_p + δ_q)` in `𝒫₂(ℝ²)`. -/
def twoPointWasserstein (p q : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.WassersteinSpace.mk (twoPointProb p q)
    (TauCeti.hasFiniteMoment_of_ae_mem_finset
      (x₀ := (0 : EuclideanSpace ℝ (Fin 2))) (s := {p, q}) (by
        rw [ae_iff]
        change twoPointMeasure p q {a | a ∉ ({p, q} : Finset _)} = 0
        dsimp only [twoPointMeasure]
        rw [add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
        simp))

@[simp]
private theorem coe_twoPointWasserstein (p q : EuclideanSpace ℝ (Fin 2)) :
    ((twoPointWasserstein p q : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
      Measure (EuclideanSpace ℝ (Fin 2))) = twoPointMeasure p q := by
  unfold twoPointWasserstein
  rw [TauCeti.WassersteinSpace.coe_mk]
  rfl

/-- The measure `ν₁ = (1/2) (δ_{(-1, -1)} + δ_{(1, 1)})` in `𝒫₂(ℝ²)` from Subsection 5.3. -/
def ceMeasureOne : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
  twoPointWasserstein (euclideanTwoPt (-1) (-1)) (euclideanTwoPt 1 1)

/-- Definitional unfolding lemma for `ceMeasureOne`. -/
theorem ceMeasureOne_def :
    ceMeasureOne = twoPointWasserstein (euclideanTwoPt (-1) (-1)) (euclideanTwoPt 1 1) := by
  unfold ceMeasureOne
  rfl

/-- The measure `ν₂ = (1/2) (δ_{(1, -1)} + δ_{(-1, 1)})` in `𝒫₂(ℝ²)` from Subsection 5.3. -/
def ceMeasureTwo : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
  twoPointWasserstein (euclideanTwoPt 1 (-1)) (euclideanTwoPt (-1) 1)

/-- Definitional unfolding lemma for `ceMeasureTwo`. -/
theorem ceMeasureTwo_def :
    ceMeasureTwo = twoPointWasserstein (euclideanTwoPt 1 (-1)) (euclideanTwoPt (-1) 1) := by
  unfold ceMeasureTwo
  rfl

/-- The signed measure `λ = -δ_{ν₀} + δ_{ν₁} + δ_{ν₂}` on `𝒫₂(ℝ²)` with two positive weights
from Subsection 5.3. -/
def ceSignedMeasure : SignedMeasure (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) :=
  -Measure.toSignedMeasure
      (Measure.dirac (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))) +
    Measure.toSignedMeasure (Measure.dirac ceMeasureOne) +
    Measure.toSignedMeasure (Measure.dirac ceMeasureTwo)

/-- Definitional unfolding lemma for `ceSignedMeasure`. -/
theorem ceSignedMeasure_def :
    ceSignedMeasure =
      -Measure.toSignedMeasure
          (Measure.dirac (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))) +
        Measure.toSignedMeasure (Measure.dirac ceMeasureOne) +
        Measure.toSignedMeasure (Measure.dirac ceMeasureTwo) := by
  unfold ceSignedMeasure
  rfl

/-- The signed measure `ceSignedMeasure` has total mass `1`. -/
theorem signedTotalMass_ceSignedMeasure : signedTotalMass ceSignedMeasure = 1 := by
  rw [signedTotalMass_eq_apply_univ, ceSignedMeasure_def]
  simp [Measure.toSignedMeasure_apply]

private theorem ceSignedMeasure_balance_eq :
    posPart ceSignedMeasure +
      Measure.dirac (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) =
      negPart ceSignedMeasure + (Measure.dirac ceMeasureOne + Measure.dirac ceMeasureTwo) := by
  have heq :
      Measure.toSignedMeasure
          (posPart ceSignedMeasure +
            Measure.dirac (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))) =
        Measure.toSignedMeasure
          (negPart ceSignedMeasure +
            (Measure.dirac ceMeasureOne + Measure.dirac ceMeasureTwo)) := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add]
    let d0 :
        SignedMeasure (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) :=
      Measure.toSignedMeasure
        (Measure.dirac (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))))
    calc (posPart ceSignedMeasure).toSignedMeasure + d0
        = ((posPart ceSignedMeasure).toSignedMeasure -
            (negPart ceSignedMeasure).toSignedMeasure) +
            (negPart ceSignedMeasure).toSignedMeasure + d0 := by
          rw [sub_add_cancel]
      _ = ceSignedMeasure + (negPart ceSignedMeasure).toSignedMeasure + d0 := by
          rw [toSignedMeasure_posPart_sub_negPart]
      _ = (negPart ceSignedMeasure).toSignedMeasure +
            ((Measure.dirac ceMeasureOne).toSignedMeasure +
              (Measure.dirac ceMeasureTwo).toSignedMeasure) := by
          rw [ceSignedMeasure_def]
          abel
  ext s hs
  have h1 :
      Measure.real
          (posPart ceSignedMeasure +
            Measure.dirac (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))) s =
        Measure.real
          (negPart ceSignedMeasure +
            (Measure.dirac ceMeasureOne + Measure.dirac ceMeasureTwo)) s := by
    have h2 :
        Measure.toSignedMeasure
            (posPart ceSignedMeasure +
              Measure.dirac (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))))
            s =
          Measure.toSignedMeasure
            (negPart ceSignedMeasure +
              (Measure.dirac ceMeasureOne + Measure.dirac ceMeasureTwo)) s :=
      congrFun (congrArg DFunLike.coe heq) s
    simp only [Measure.toSignedMeasure_apply, hs, ite_true] at h2
    exact h2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

/-- The signed measure `ceSignedMeasure` has finite total-variation quadratic moment. -/
theorem hasFiniteSignedSecondMoment_ceSignedMeasure :
    HasFiniteSignedSecondMoment ceSignedMeasure := by
  rw [hasFiniteSignedSecondMoment_iff]
  have hbal := ceSignedMeasure_balance_eq
  obtain ⟨S, hS_meas, hS_pos, hS_neg⟩ := posPart_mutuallySingular_negPart ceSignedMeasure
  have hpos_le :
      posPart ceSignedMeasure ≤ Measure.dirac ceMeasureOne + Measure.dirac ceMeasureTwo := by
    intro s
    have hrestrict : posPart ceSignedMeasure s = posPart ceSignedMeasure (s ∩ Sᶜ) := by
      rw [← measure_inter_add_sdiff s hS_meas.compl]
      have hzero : posPart ceSignedMeasure (s \ Sᶜ) = 0 := by
        rw [Set.sdiff_compl]
        exact measure_mono_null inter_subset_right hS_pos
      rw [hzero, add_zero]
    have hbal_s := DFunLike.congr_fun hbal (s ∩ Sᶜ)
    simp only [add_apply] at hbal_s
    have hneg_zero : negPart ceSignedMeasure (s ∩ Sᶜ) = 0 :=
      measure_mono_null inter_subset_right hS_neg
    rw [hneg_zero, zero_add] at hbal_s
    calc posPart ceSignedMeasure s
        = posPart ceSignedMeasure (s ∩ Sᶜ) := hrestrict
      _ ≤ posPart ceSignedMeasure (s ∩ Sᶜ) +
            Measure.dirac
              (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) (s ∩ Sᶜ) :=
          le_self_add
      _ = (Measure.dirac ceMeasureOne + Measure.dirac ceMeasureTwo) (s ∩ Sᶜ) := by
          simpa only [add_apply] using hbal_s
      _ ≤ (Measure.dirac ceMeasureOne + Measure.dirac ceMeasureTwo) s :=
          measure_mono inter_subset_left
  have hneg_le :
      negPart ceSignedMeasure ≤
        Measure.dirac (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) := by
    intro s
    have hrestrict : negPart ceSignedMeasure s = negPart ceSignedMeasure (s ∩ S) := by
      rw [← measure_inter_add_sdiff s hS_meas]
      have hzero : negPart ceSignedMeasure (s \ S) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hS_neg
      rw [hzero, add_zero]
    have hbal_s := DFunLike.congr_fun hbal (s ∩ S)
    simp only [add_apply] at hbal_s
    have hpos_zero : posPart ceSignedMeasure (s ∩ S) = 0 :=
      measure_mono_null inter_subset_right hS_pos
    rw [hpos_zero, zero_add] at hbal_s
    calc negPart ceSignedMeasure s
        = negPart ceSignedMeasure (s ∩ S) := hrestrict
      _ ≤ negPart ceSignedMeasure (s ∩ S) +
            (Measure.dirac ceMeasureOne + Measure.dirac ceMeasureTwo) (s ∩ S) :=
          le_self_add
      _ = Measure.dirac
            (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) (s ∩ S) := by
          simpa only [add_apply] using hbal_s.symm
      _ ≤ Measure.dirac
            (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) s :=
          measure_mono inter_subset_left
  have hmeas : Measurable (secondMomentSq :
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) → ℝ) := by
    have heq : (secondMomentSq :
        TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) → ℝ) =
        fun ν ↦ dist ν zeroDirac ^ 2 := by
      ext ν
      exact secondMomentSq_eq_dist_sq_dirac ν
    rw [heq]
    exact (TauCeti.WassersteinSpace.measurable_dist.comp
      (measurable_id.prodMk measurable_const)).pow_const 2
  rw [integrable_totalVariationMeasure_iff]
  refine ⟨?_, ?_⟩
  · exact ((integrable_dirac_of_measurable_ce hmeas ceMeasureOne).add_measure
      (integrable_dirac_of_measurable_ce hmeas ceMeasureTwo)).mono_measure hpos_le
  · exact (integrable_dirac_of_measurable_ce hmeas zeroDirac).mono_measure hneg_le

/-- Expansion `ℰ(μ) = -W₂²(μ, ν₀) + W₂²(μ, ν₁) + W₂²(μ, ν₂)` for the counterexample functional
in Subsection 5.3. -/
theorem barycenterEnergy_ceSignedMeasure_eq
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) :
    barycenterEnergy ceSignedMeasure μ =
      -dist μ zeroDirac ^ 2 + dist μ ceMeasureOne ^ 2 + dist μ ceMeasureTwo ^ 2 := by
  let f : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) → ℝ := fun ν ↦ dist μ ν ^ 2
  have hf_meas : Measurable f :=
    (TauCeti.WassersteinSpace.measurable_dist.comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  have hlam := hasFiniteSignedSecondMoment_ceSignedMeasure
  have hint_lhs :
      ∫ ν, f ν ∂(posPart ceSignedMeasure +
        Measure.dirac (zeroDirac : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))) =
        ∫ ν, f ν ∂posPart ceSignedMeasure + f zeroDirac := by
    rw [integral_add_measure (integrable_dist_sq_posPart hlam μ)
      (integrable_dirac_of_measurable_ce hf_meas zeroDirac),
      integral_dirac' f zeroDirac hf_meas.stronglyMeasurable]
  have hint_rhs :
      ∫ ν, f ν ∂(negPart ceSignedMeasure +
        (Measure.dirac ceMeasureOne + Measure.dirac ceMeasureTwo)) =
        ∫ ν, f ν ∂negPart ceSignedMeasure + (f ceMeasureOne + f ceMeasureTwo) := by
    rw [integral_add_measure (integrable_dist_sq_negPart hlam μ)
      ((integrable_dirac_of_measurable_ce hf_meas ceMeasureOne).add_measure
        (integrable_dirac_of_measurable_ce hf_meas ceMeasureTwo)),
      integral_add_measure (integrable_dirac_of_measurable_ce hf_meas ceMeasureOne)
        (integrable_dirac_of_measurable_ce hf_meas ceMeasureTwo),
      integral_dirac' f ceMeasureOne hf_meas.stronglyMeasurable,
      integral_dirac' f ceMeasureTwo hf_meas.stronglyMeasurable]
  have hint_eq := congrArg (fun m ↦ ∫ ν, f ν ∂m) ceSignedMeasure_balance_eq
  rw [hint_lhs, hint_rhs] at hint_eq
  rw [barycenterEnergy_def]
  dsimp only [f] at hint_eq
  linarith

private theorem secondMomentSq_twoPointWasserstein (p q : EuclideanSpace ℝ (Fin 2)) :
    secondMomentSq (twoPointWasserstein p q) = (1 / 2 : ℝ) * ‖p‖ ^ 2 + (1 / 2 : ℝ) * ‖q‖ ^ 2 := by
  rw [secondMomentSq_def, coe_twoPointWasserstein]
  dsimp only [twoPointMeasure]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by fun_prop
  rw [integral_add_measure
      ((integrable_dirac_of_measurable_ce hmeas p).smul_measure (by norm_num))
      ((integrable_dirac_of_measurable_ce hmeas q).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) p hmeas.stronglyMeasurable,
    integral_dirac' (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) q hmeas.stronglyMeasurable]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

private theorem secondMomentSq_ceMeasureOne : secondMomentSq ceMeasureOne = 2 := by
  rw [ceMeasureOne_def, secondMomentSq_twoPointWasserstein, norm_sq_r2, norm_sq_r2]
  simp only [euclideanTwoPt_apply_zero, euclideanTwoPt_apply_one]
  norm_num

private theorem secondMomentSq_ceMeasureTwo : secondMomentSq ceMeasureTwo = 2 := by
  rw [ceMeasureTwo_def, secondMomentSq_twoPointWasserstein, norm_sq_r2, norm_sq_r2]
  simp only [euclideanTwoPt_apply_zero, euclideanTwoPt_apply_one]
  norm_num

private theorem pointwise_r2_lower_bound (x y : ℝ) :
    0 ≤ x ^ 2 + y ^ 2 + 4 - 2 * |x + y| - 2 * |x - y| := by
  have hsum_abs : |x + y| + |x - y| = 2 * max |x| |y| := by
    have hsq : (|x + y| + |x - y|) ^ 2 = (2 * max |x| |y|) ^ 2 := by
      have hab : |x + y| * |x - y| = |x ^ 2 - y ^ 2| := by
        rw [← abs_mul]
        congr 1
        ring
      rcases le_total |x| |y| with hxy | hyx
      · rw [max_eq_right hxy]
        have hsq_le : x ^ 2 ≤ y ^ 2 := sq_le_sq.2 hxy
        have habs_eq : |x ^ 2 - y ^ 2| = y ^ 2 - x ^ 2 := by
          rw [abs_of_nonpos (sub_nonpos.2 hsq_le)]
          ring
        calc (|x + y| + |x - y|) ^ 2
            = (x + y) ^ 2 + (x - y) ^ 2 + 2 * (|x + y| * |x - y|) := by
              rw [add_sq, sq_abs, sq_abs]
              ring
          _ = (x + y) ^ 2 + (x - y) ^ 2 + 2 * (y ^ 2 - x ^ 2) := by rw [hab, habs_eq]
          _ = (2 * |y|) ^ 2 := by
              rw [mul_pow, sq_abs]
              ring
      · rw [max_eq_left hyx]
        have hsq_le : y ^ 2 ≤ x ^ 2 := sq_le_sq.2 hyx
        have habs_eq : |x ^ 2 - y ^ 2| = x ^ 2 - y ^ 2 := abs_of_nonneg (sub_nonneg.2 hsq_le)
        calc (|x + y| + |x - y|) ^ 2
            = (x + y) ^ 2 + (x - y) ^ 2 + 2 * (|x + y| * |x - y|) := by
              rw [add_sq, sq_abs, sq_abs]
              ring
          _ = (x + y) ^ 2 + (x - y) ^ 2 + 2 * (x ^ 2 - y ^ 2) := by rw [hab, habs_eq]
          _ = (2 * |x|) ^ 2 := by
              rw [mul_pow, sq_abs]
              ring
    have hnonneg1 : 0 ≤ |x + y| + |x - y| := by positivity
    have hnonneg2 : 0 ≤ 2 * max |x| |y| := by positivity
    nlinarith
  have hxy_sq : x ^ 2 + y ^ 2 = (max |x| |y|) ^ 2 + (min |x| |y|) ^ 2 := by
    rcases le_total |x| |y| with hxy | hyx
    · rw [max_eq_right hxy, min_eq_left hxy, sq_abs, sq_abs]
      ring
    · rw [max_eq_left hyx, min_eq_right hyx, sq_abs, sq_abs]
  nlinarith [sq_nonneg (max |x| |y| - 2), sq_nonneg (min |x| |y|)]

private theorem pointwise_r2_diag_lower_bound {x y : ℝ} (hxy : |x| = |y|) :
    2 ≤ x ^ 2 + y ^ 2 + 4 - 2 * |x + y| - 2 * |x - y| := by
  have hsum_abs : |x + y| + |x - y| = 2 * |x| := by
    have hsq : (|x + y| + |x - y|) ^ 2 = (2 * |x|) ^ 2 := by
      have hab : |x + y| * |x - y| = 0 := by
        rw [← abs_mul, abs_eq_zero]
        have hx2 : x ^ 2 = y ^ 2 := (sq_eq_sq_iff_abs_eq_abs x y).2 hxy
        linarith [show (x + y) * (x - y) = x ^ 2 - y ^ 2 by ring]
      have hx2 : x ^ 2 = y ^ 2 := (sq_eq_sq_iff_abs_eq_abs x y).2 hxy
      calc (|x + y| + |x - y|) ^ 2
          = (x + y) ^ 2 + (x - y) ^ 2 + 2 * (|x + y| * |x - y|) := by
            rw [add_sq, sq_abs, sq_abs]
            ring
        _ = (x + y) ^ 2 + (x - y) ^ 2 := by rw [hab, mul_zero, add_zero]
        _ = (2 * |x|) ^ 2 := by
            rw [mul_pow, sq_abs]
            linarith [show (x + y) ^ 2 + (x - y) ^ 2 = 2 * x ^ 2 + 2 * y ^ 2 by ring]
    have hnonneg1 : 0 ≤ |x + y| + |x - y| := by positivity
    have hnonneg2 : 0 ≤ 2 * |x| := by positivity
    nlinarith
  have hx2 : x ^ 2 = y ^ 2 := (sq_eq_sq_iff_abs_eq_abs x y).2 hxy
  have habs_sq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [sq_nonneg (|x| - 1)]

private theorem integrable_neg_two_abs_linear_r2
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) (s : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ -2 * |p 0 + s * p 1|)
      ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) := by
  let m : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2)))
  have hmem : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖) 2 m :=
    μ.hasFiniteMoment.memLp_id.norm
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖) m :=
    hmem.integrable one_le_two
  refine (hint1.const_mul (2 + 2 * |s|)).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_neg, Nat.abs_ofNat, abs_abs]
  have h0 : |p 0| ≤ ‖p‖ := by
    have hsq : p 0 ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [norm_sq_r2]
      nlinarith [sq_nonneg (p 1)]
    nlinarith [abs_nonneg (p 0), norm_nonneg p, sq_abs (p 0)]
  have h1 : |p 1| ≤ ‖p‖ := by
    have hsq : p 1 ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [norm_sq_r2]
      nlinarith [sq_nonneg (p 0)]
    nlinarith [abs_nonneg (p 1), norm_nonneg p, sq_abs (p 1)]
  have habs : |p 0 + s * p 1| ≤ |p 0| + |s| * |p 1| := by
    calc |p 0 + s * p 1| ≤ |p 0| + |s * p 1| := abs_add_le _ _
      _ = |p 0| + |s| * |p 1| := by rw [abs_mul]
  have hs_nonneg : 0 ≤ |s| := abs_nonneg s
  nlinarith

private theorem lower_bound_interactionTerm_twoPoint_symm
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))
    (hq : ∀ p : EuclideanSpace ℝ (Fin 2), ⟪q, p⟫ = p 0 + s * p 1) :
    ∫ p, (-2 * |p 0 + s * p 1|)
      ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) ≤
      interactionTerm (twoPointWasserstein (-q) q) μ := by
  obtain ⟨γ, hγ⟩ := exists_isOptimalCoupling_sq (twoPointWasserstein (-q) q) μ
  have : IsProbabilityMeasure γ := hγ.toIsCoupling.isProbabilityMeasure
  rw [interactionTerm_eq_integral_neg_two_inner hγ]
  have hae_supp : ∀ᵐ z ∂γ, z.1 = -q ∨ z.1 = q := by
    have hzero :
        γ {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | z.1 ≠ -q ∧ z.1 ≠ q} = 0 := by
      have hfst :
          γ {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | z.1 ≠ -q ∧ z.1 ≠ q} =
            γ.fst {x : EuclideanSpace ℝ (Fin 2) | x ≠ -q ∧ x ≠ q} := by
        rw [Measure.fst_apply (by measurability)]
        rfl
      rw [hfst, hγ.toIsCoupling.fst_eq, coe_twoPointWasserstein]
      dsimp only [twoPointMeasure]
      rw [add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
      simp
    rw [ae_iff]
    convert hzero using 2
    ext z
    simp [not_or]
  have hint_lhs :
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        -2 * |z.2 0 + s * z.2 1|) γ :=
    hγ.toIsCoupling.integrable_comp_snd (integrable_neg_two_abs_linear_r2 μ s)
  have hint_rhs :
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        -2 * ⟪z.1, z.2⟫) γ := by
    have hsub :
        Integrable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖z.1 - z.2‖ ^ 2) γ :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
        (hγ.toIsCoupling.fst_eq ▸ (twoPointWasserstein (-q) q).hasFiniteMoment)
        (hγ.toIsCoupling.snd_eq ▸ μ.hasFiniteMoment)
    have h1 := hγ.toIsCoupling.integrable_comp_fst
      (integrable_norm_sq (twoPointWasserstein (-q) q))
    have h2 := hγ.toIsCoupling.integrable_comp_snd (integrable_norm_sq μ)
    have heq :
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ -2 * ⟪z.1, z.2⟫) =
          fun z ↦ ‖z.1 - z.2‖ ^ 2 - ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 := by
      ext z
      rw [norm_sub_sq_real]
      ring
    rw [heq]
    exact (hsub.sub h1).sub h2
  have hcomp_eq :
      ∫ p, (-2 * |p 0 + s * p 1|)
        ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) =
        ∫ z, (-2 * |z.2 0 + s * z.2 1|) ∂γ := by
    rw [hγ.toIsCoupling.integral_comp_snd
      (f := fun p : EuclideanSpace ℝ (Fin 2) ↦ -2 * |p 0 + s * p 1|) (by fun_prop)]
  rw [hcomp_eq]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hae_supp] with z hz
  rcases hz with h1 | h2
  · rw [h1, inner_neg_left, hq]
    have habs : -(z.2 0 + s * z.2 1) ≤ |z.2 0 + s * z.2 1| := neg_le_abs _
    linarith
  · rw [h2, hq]
    have habs : z.2 0 + s * z.2 1 ≤ |z.2 0 + s * z.2 1| := le_abs_self _
    linarith

private theorem ceSignedMeasure_integral_lower_bound
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) :
    ∫ p, (p 0 ^ 2 + p 1 ^ 2 + 4 - 2 * |p 0 + p 1| - 2 * |p 0 - p 1|)
      ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) ≤
      barycenterEnergy ceSignedMeasure μ := by
  rw [barycenterEnergy_ceSignedMeasure_eq, ← secondMomentSq_eq_dist_sq_dirac μ,
    dist_sq_eq_secondMomentSq_add_interactionTerm ceMeasureOne μ,
    dist_sq_eq_secondMomentSq_add_interactionTerm ceMeasureTwo μ,
    secondMomentSq_ceMeasureOne, secondMomentSq_ceMeasureTwo]
  have hce1_eq :
      ceMeasureOne =
        twoPointWasserstein (-(euclideanTwoPt 1 1)) (euclideanTwoPt 1 1) := by
    rw [ceMeasureOne_def]
    refine congrArg (fun p ↦ twoPointWasserstein p _) ?_
    ext (i : Fin 2)
    fin_cases i <;> simp [euclideanTwoPt]
  have hce2_eq :
      ceMeasureTwo =
        twoPointWasserstein (-(euclideanTwoPt 1 (-1))) (euclideanTwoPt 1 (-1)) := by
    rw [ceMeasureTwo_def]
    have hswap :
        twoPointWasserstein (euclideanTwoPt 1 (-1)) (euclideanTwoPt (-1) 1) =
          twoPointWasserstein (euclideanTwoPt (-1) 1) (euclideanTwoPt 1 (-1)) := by
      apply TauCeti.WassersteinSpace.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_twoPointWasserstein, coe_twoPointWasserstein]
      dsimp only [twoPointMeasure]
      exact add_comm _ _
    rw [hswap]
    refine congrArg (fun p ↦ twoPointWasserstein p _) ?_
    ext (i : Fin 2)
    fin_cases i <;> simp [euclideanTwoPt]
  have hr1 :
      ∫ p, (-2 * |p 0 + p 1|)
        ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) ≤
        interactionTerm ceMeasureOne μ := by
    rw [hce1_eq]
    simpa using lower_bound_interactionTerm_twoPoint_symm (euclideanTwoPt 1 1) 1 μ fun p ↦ by
      rw [inner_r2]
      simp [euclideanTwoPt]
  have hr2 :
      ∫ p, (-2 * |p 0 - p 1|)
        ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) ≤
        interactionTerm ceMeasureTwo μ := by
    rw [hce2_eq]
    have hsym :=
      lower_bound_interactionTerm_twoPoint_symm (euclideanTwoPt 1 (-1)) (-1) μ fun p ↦ by
        rw [inner_r2]
        simp [euclideanTwoPt]
    have habs_eq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ -2 * |p 0 + (-1) * p 1|) =
        fun p : EuclideanSpace ℝ (Fin 2) ↦ -2 * |p 0 - p 1| := by
      ext p
      ring_nf
    rwa [habs_eq] at hsym
  let m : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2)))
  have hint_norm : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2) m :=
    integrable_norm_sq μ
  have hint_abs1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ -2 * |p 0 + p 1|) m := by
    simpa using integrable_neg_two_abs_linear_r2 μ 1
  have hint_abs2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ -2 * |p 0 - p 1|) m := by
    simpa [sub_eq_add_neg] using integrable_neg_two_abs_linear_r2 μ (-1)
  have hsplit :
      ∫ p, (p 0 ^ 2 + p 1 ^ 2 + 4 - 2 * |p 0 + p 1| - 2 * |p 0 - p 1|) ∂m =
        secondMomentSq μ + 4 + ∫ p, (-2 * |p 0 + p 1|) ∂m + ∫ p, (-2 * |p 0 - p 1|) ∂m := by
    have hcongr :
        ∫ p, (p 0 ^ 2 + p 1 ^ 2 + 4 - 2 * |p 0 + p 1| - 2 * |p 0 - p 1|) ∂m =
          ∫ p, (((‖p‖ ^ 2 + 4) + (-2 * |p 0 + p 1|)) + (-2 * |p 0 - p 1|)) ∂m := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only
      rw [norm_sq_r2]
      ring
    rw [hcongr,
      integral_add (f := fun p ↦ (‖p‖ ^ 2 + 4) + (-2 * |p 0 + p 1|))
        ((hint_norm.add (integrable_const 4)).add hint_abs1) hint_abs2,
      integral_add (f := fun p ↦ ‖p‖ ^ 2 + 4) (hint_norm.add (integrable_const 4)) hint_abs1,
      integral_add (f := fun p ↦ ‖p‖ ^ 2) hint_norm (integrable_const 4),
      integral_const, smul_eq_mul, probReal_univ, one_mul, ← secondMomentSq_def]
  linarith

/-- Global nonnegativity `0 ≤ ℰ(μ)` for the two-positive-weight counterexample functional in
Subsection 5.3. -/
theorem zero_le_barycenterEnergy_ceSignedMeasure
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ barycenterEnergy ceSignedMeasure μ := by
  have hnonneg :
      0 ≤ ∫ p, (p 0 ^ 2 + p 1 ^ 2 + 4 - 2 * |p 0 + p 1| - 2 * |p 0 - p 1|)
        ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) :=
    integral_nonneg fun p ↦ pointwise_r2_lower_bound (p 0) (p 1)
  exact hnonneg.trans (ceSignedMeasure_integral_lower_bound μ)

/-- Diagonal-support lower bound from Subsection 5.3: any `μ ∈ 𝒫₂(ℝ²)` concentrated on
`{|x| = |y|}` satisfies `2 ≤ ℰ(μ)`. -/
theorem two_le_barycenterEnergy_ceSignedMeasure_of_ae_abs_eq
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))}
    (hdiag : ∀ᵐ p ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
      Measure (EuclideanSpace ℝ (Fin 2))), |p 0| = |p 1|) :
    2 ≤ barycenterEnergy ceSignedMeasure μ := by
  let m : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2)))
  have hint_norm : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2) m :=
    integrable_norm_sq μ
  have hint_abs1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ -2 * |p 0 + p 1|) m := by
    simpa using integrable_neg_two_abs_linear_r2 μ 1
  have hint_abs2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ -2 * |p 0 - p 1|) m := by
    simpa [sub_eq_add_neg] using integrable_neg_two_abs_linear_r2 μ (-1)
  have hint_rhs :
      Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
        p 0 ^ 2 + p 1 ^ 2 + 4 - 2 * |p 0 + p 1| - 2 * |p 0 - p 1|) m := by
    have heq :
        (fun p : EuclideanSpace ℝ (Fin 2) ↦
          p 0 ^ 2 + p 1 ^ 2 + 4 - 2 * |p 0 + p 1| - 2 * |p 0 - p 1|) =
          fun p ↦ ((‖p‖ ^ 2 + 4) + (-2 * |p 0 + p 1|)) + (-2 * |p 0 - p 1|) := by
      ext p
      rw [norm_sq_r2]
      ring
    rw [heq]
    exact ((hint_norm.add (integrable_const 4)).add hint_abs1).add hint_abs2
  have htwo_le :
      2 ≤ ∫ p, (p 0 ^ 2 + p 1 ^ 2 + 4 - 2 * |p 0 + p 1| - 2 * |p 0 - p 1|) ∂m := by
    calc (2 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 2), (2 : ℝ) ∂m := by
          rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      _ ≤ ∫ p, (p 0 ^ 2 + p 1 ^ 2 + 4 - 2 * |p 0 + p 1| - 2 * |p 0 - p 1|) ∂m := by
          refine integral_mono_ae (integrable_const 2) hint_rhs ?_
          filter_upwards [hdiag] with p hp
          exact pointwise_r2_diag_lower_bound hp
  exact htwo_le.trans (ceSignedMeasure_integral_lower_bound μ)

private theorem dist_sq_twoPoint_le_of_pair
    (a b c d : EuclideanSpace ℝ (Fin 2)) :
    dist (twoPointWasserstein a b) (twoPointWasserstein c d) ^ 2 ≤
      (1 / 2 : ℝ) * ‖a - c‖ ^ 2 + (1 / 2 : ℝ) * ‖b - d‖ ^ 2 := by
  let π : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (a, c) + (1 / 2 : ℝ≥0∞) • Measure.dirac (b, d)
  have hπ :
      TauCeti.IsCoupling π
        ((twoPointWasserstein a b : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2)))
        ((twoPointWasserstein c d : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_twoPointWasserstein, coe_twoPointWasserstein]
    refine ⟨?_, ?_⟩
    · dsimp only [π, twoPointMeasure]
      rw [Measure.fst, Measure.map_add, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac (a, c), Measure.map_dirac (b, d)]
      all_goals fun_prop
    · dsimp only [π, twoPointMeasure]
      rw [Measure.snd, Measure.map_add, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac (a, c), Measure.map_dirac (b, d)]
      all_goals fun_prop
  have hle := TauCeti.WassersteinSpace.dist_sq_le_integral
    (ν₀ := twoPointWasserstein a b) (ν₁ := twoPointWasserstein c d) hπ
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖z.1 - z.2‖ ^ 2) := by fun_prop
  have hint :
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = (1 / 2 : ℝ) * ‖a - c‖ ^ 2 + (1 / 2 : ℝ) * ‖b - d‖ ^ 2 := by
    dsimp only [π]
    rw [integral_add_measure
        ((integrable_dirac_of_measurable_ce hmeas (a, c)).smul_measure (by norm_num))
        ((integrable_dirac_of_measurable_ce hmeas (b, d)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖z.1 - z.2‖ ^ 2) (a, c) hmeas.stronglyMeasurable,
      integral_dirac' (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖z.1 - z.2‖ ^ 2) (b, d) hmeas.stronglyMeasurable]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  linarith

/-- The horizontal two-point measure `(1 / 2) (δ_{(-2, 0)} + δ_{(2, 0)})` achieves energy `0`. -/
theorem barycenterEnergy_ceSignedMeasure_horiz_eq_zero :
    barycenterEnergy ceSignedMeasure
      (twoPointWasserstein (euclideanTwoPt (-2) 0) (euclideanTwoPt 2 0)) = 0 := by
  let μ₁ := twoPointWasserstein (euclideanTwoPt (-2) 0) (euclideanTwoPt 2 0)
  have hge : 0 ≤ barycenterEnergy ceSignedMeasure μ₁ :=
    zero_le_barycenterEnergy_ceSignedMeasure μ₁
  have h0 : dist μ₁ zeroDirac ^ 2 = 4 := by
    rw [← secondMomentSq_eq_dist_sq_dirac]
    dsimp only [μ₁]
    rw [secondMomentSq_twoPointWasserstein, norm_sq_r2, norm_sq_r2]
    simp only [euclideanTwoPt_apply_zero, euclideanTwoPt_apply_one]
    norm_num
  have h1 : dist μ₁ ceMeasureOne ^ 2 ≤ 2 := by
    dsimp only [μ₁]
    rw [ceMeasureOne_def]
    calc dist (twoPointWasserstein (euclideanTwoPt (-2) 0) (euclideanTwoPt 2 0))
          (twoPointWasserstein (euclideanTwoPt (-1) (-1)) (euclideanTwoPt 1 1)) ^ 2
        ≤ (1 / 2 : ℝ) * ‖euclideanTwoPt (-2) 0 - euclideanTwoPt (-1) (-1)‖ ^ 2 +
            (1 / 2 : ℝ) * ‖euclideanTwoPt 2 0 - euclideanTwoPt 1 1‖ ^ 2 :=
          dist_sq_twoPoint_le_of_pair _ _ _ _
      _ = 2 := by
          rw [dist_sq_r2, dist_sq_r2]
          simp only [euclideanTwoPt_apply_zero, euclideanTwoPt_apply_one]
          norm_num
  have h2 : dist μ₁ ceMeasureTwo ^ 2 ≤ 2 := by
    dsimp only [μ₁]
    rw [ceMeasureTwo_def]
    have hswap_eq :
        twoPointWasserstein (euclideanTwoPt (-2) 0) (euclideanTwoPt 2 0) =
          twoPointWasserstein (euclideanTwoPt 2 0) (euclideanTwoPt (-2) 0) := by
      apply TauCeti.WassersteinSpace.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_twoPointWasserstein, coe_twoPointWasserstein]
      dsimp only [twoPointMeasure]
      exact add_comm _ _
    rw [hswap_eq]
    calc dist (twoPointWasserstein (euclideanTwoPt 2 0) (euclideanTwoPt (-2) 0))
          (twoPointWasserstein (euclideanTwoPt 1 (-1)) (euclideanTwoPt (-1) 1)) ^ 2
        ≤ (1 / 2 : ℝ) * ‖euclideanTwoPt 2 0 - euclideanTwoPt 1 (-1)‖ ^ 2 +
            (1 / 2 : ℝ) * ‖euclideanTwoPt (-2) 0 - euclideanTwoPt (-1) 1‖ ^ 2 :=
          dist_sq_twoPoint_le_of_pair _ _ _ _
      _ = 2 := by
          rw [dist_sq_r2, dist_sq_r2]
          simp only [euclideanTwoPt_apply_zero, euclideanTwoPt_apply_one]
          norm_num
  rw [barycenterEnergy_ceSignedMeasure_eq] at hge ⊢
  linarith

/-- The vertical two-point measure `(1 / 2) (δ_{(0, -2)} + δ_{(0, 2)})` achieves energy `0`. -/
theorem barycenterEnergy_ceSignedMeasure_vert_eq_zero :
    barycenterEnergy ceSignedMeasure
      (twoPointWasserstein (euclideanTwoPt 0 (-2)) (euclideanTwoPt 0 2)) = 0 := by
  let μ₂ := twoPointWasserstein (euclideanTwoPt 0 (-2)) (euclideanTwoPt 0 2)
  have hge : 0 ≤ barycenterEnergy ceSignedMeasure μ₂ :=
    zero_le_barycenterEnergy_ceSignedMeasure μ₂
  have h0 : dist μ₂ zeroDirac ^ 2 = 4 := by
    rw [← secondMomentSq_eq_dist_sq_dirac]
    dsimp only [μ₂]
    rw [secondMomentSq_twoPointWasserstein, norm_sq_r2, norm_sq_r2]
    simp only [euclideanTwoPt_apply_zero, euclideanTwoPt_apply_one]
    norm_num
  have h1 : dist μ₂ ceMeasureOne ^ 2 ≤ 2 := by
    dsimp only [μ₂]
    rw [ceMeasureOne_def]
    calc dist (twoPointWasserstein (euclideanTwoPt 0 (-2)) (euclideanTwoPt 0 2))
          (twoPointWasserstein (euclideanTwoPt (-1) (-1)) (euclideanTwoPt 1 1)) ^ 2
        ≤ (1 / 2 : ℝ) * ‖euclideanTwoPt 0 (-2) - euclideanTwoPt (-1) (-1)‖ ^ 2 +
            (1 / 2 : ℝ) * ‖euclideanTwoPt 0 2 - euclideanTwoPt 1 1‖ ^ 2 :=
          dist_sq_twoPoint_le_of_pair _ _ _ _
      _ = 2 := by
          rw [dist_sq_r2, dist_sq_r2]
          simp only [euclideanTwoPt_apply_zero, euclideanTwoPt_apply_one]
          norm_num
  have h2 : dist μ₂ ceMeasureTwo ^ 2 ≤ 2 := by
    dsimp only [μ₂]
    rw [ceMeasureTwo_def]
    calc dist (twoPointWasserstein (euclideanTwoPt 0 (-2)) (euclideanTwoPt 0 2))
          (twoPointWasserstein (euclideanTwoPt 1 (-1)) (euclideanTwoPt (-1) 1)) ^ 2
        ≤ (1 / 2 : ℝ) * ‖euclideanTwoPt 0 (-2) - euclideanTwoPt 1 (-1)‖ ^ 2 +
            (1 / 2 : ℝ) * ‖euclideanTwoPt 0 2 - euclideanTwoPt (-1) 1‖ ^ 2 :=
          dist_sq_twoPoint_le_of_pair _ _ _ _
      _ = 2 := by
          rw [dist_sq_r2, dist_sq_r2]
          simp only [euclideanTwoPt_apply_zero, euclideanTwoPt_apply_one]
          norm_num
  rw [barycenterEnergy_ceSignedMeasure_eq] at hge ⊢
  linarith

/-- **Subsection 5.3** (`ssec:example`, Counterexample to uniqueness in the case of two positive
weights): on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), for `ν₀ = δ_{(0,0)}`,
`ν₁ = (1/2) (δ_{(-1,-1)} + δ_{(1,1)})`, `ν₂ = (1/2) (δ_{(1,-1)} + δ_{(-1,1)})`, and
`λ = -δ_{ν₀} + δ_{ν₁} + δ_{ν₂}`, the generalized barycenter energy `barycenterEnergy lam` does
not admit a unique minimizer. -/
theorem not_unique_minimizer_two_positive_weights_euclidean_two :
    ¬ ∃! μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)),
      ∀ μ' : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)),
        barycenterEnergy ceSignedMeasure μ ≤ barycenterEnergy ceSignedMeasure μ' := by
  rintro ⟨μ, _, huniq⟩
  let μ₁ := twoPointWasserstein (euclideanTwoPt (-2) 0) (euclideanTwoPt 2 0)
  let μ₂ := twoPointWasserstein (euclideanTwoPt 0 (-2)) (euclideanTwoPt 0 2)
  have hmin₁ :
      ∀ μ', barycenterEnergy ceSignedMeasure μ₁ ≤ barycenterEnergy ceSignedMeasure μ' := by
    intro μ'
    rw [barycenterEnergy_ceSignedMeasure_horiz_eq_zero]
    exact zero_le_barycenterEnergy_ceSignedMeasure μ'
  have hmin₂ :
      ∀ μ', barycenterEnergy ceSignedMeasure μ₂ ≤ barycenterEnergy ceSignedMeasure μ' := by
    intro μ'
    rw [barycenterEnergy_ceSignedMeasure_vert_eq_zero]
    exact zero_le_barycenterEnergy_ceSignedMeasure μ'
  have heq₁ : μ₁ = μ := huniq μ₁ hmin₁
  have heq₂ : μ₂ = μ := huniq μ₂ hmin₂
  have heq12 : μ₁ = μ₂ := heq₁.trans heq₂.symm
  have hmeas_eq :=
    congrArg (fun ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) ↦
      ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) {euclideanTwoPt 2 0}) heq12
  dsimp only [μ₁, μ₂] at hmeas_eq
  rw [coe_twoPointWasserstein, coe_twoPointWasserstein] at hmeas_eq
  dsimp only [twoPointMeasure] at hmeas_eq
  have hne1 : euclideanTwoPt 2 0 ≠ euclideanTwoPt (-2) 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [euclideanTwoPt] at h0
    norm_num at h0
  have hne2 : euclideanTwoPt 2 0 ≠ euclideanTwoPt 0 (-2) := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [euclideanTwoPt] at h0
  have hne3 : euclideanTwoPt 2 0 ≠ euclideanTwoPt 0 2 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [euclideanTwoPt] at h0
  simp [smul_apply, hne1, hne2, hne3] at hmeas_eq

end TwoPositiveWeightsCounterexample

end Papers.arxiv_2411_06838
