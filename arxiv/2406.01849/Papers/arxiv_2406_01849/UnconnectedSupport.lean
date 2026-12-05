module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Conditional uncorrelation
   equals independence", arXiv:2406.01849, https://arxiv.org/abs/2406.01849, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130175. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01849.LocalUncorrelation
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Moments.TruncatedFirstMoment
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Disconnected-Support Hidden-Variable Counterexample

This module formalizes the disconnected-support hidden-variable construction on
`([0, 1] ∪ [2, 3])²` demonstrating sharpness of order-connectedness of marginal supports in the
characterization of independence via local rectangle-conditioned uncorrelation, together with an
atomic-diffuse product-space witness on `[0, 1]²` (`arXiv:2406.01849`).

## Main declarations

* `not_indepFun_of_hiddenPair_weights`, `not_iIndepFun_of_hiddenPair_weights`.
* `disconnectedSquareHiddenMeasure`, `disconnectedSquareHiddenMeasure_def`,
  `instIsProbabilityMeasureDisconnectedSquareHiddenMeasure`,
  `disconnectedSquareMeasure`, `disconnectedSquareMeasure_def`,
  `instIsProbabilityMeasureDisconnectedSquareMeasure`.
* `disconnectedSquareZ`, `disconnectedSquareZ_def`, `disconnectedSquareZ_apply`,
  `disconnectedSquareX`, `disconnectedSquareX_def`, `disconnectedSquareX_apply`,
  `disconnectedSquareY`, `disconnectedSquareY_def`, `disconnectedSquareY_apply`,
  `measurable_disconnectedSquareZ`, `measurable_disconnectedSquareX`,
  `measurable_disconnectedSquareY`.
* `indepFun_fst_snd_disconnectedSquareMeasure`, `indepFun_coords_disconnectedSquareZ`,
  `cond_disconnectedSquareZ_singleton`, `indepFun_disconnectedSquareX_disconnectedSquareY_cond_Z`.
* `support_map_disconnectedSquareX`, `support_map_disconnectedSquareY`,
  `not_ordConnected_support_map_disconnectedSquareX`,
  `not_ordConnected_support_map_disconnectedSquareY`,
  `support_map_prodMk_disconnectedSquare_eq_prod`,
  `isLocallyUncorrelated_disconnectedSquare`, `not_indepFun_disconnectedSquare`,
  `exists_mixedAtom_locallyUncorrelated_witness`.

## Source correspondence

* `Round3.tex` (`arXiv:2406.01849`): Section 5 Part B (Example 8,
  lines 674–689).

## Formalization notes

* Line 677 of `Round3.tex` (`arXiv:2406.01849`) prescribes the non-uniform bivariate weights
  `P_Z({(0, 0)}) = P_Z({(1, 1)}) = 1 / 3` and `P_Z({(0, 1)}) = P_Z({(1, 0)}) = 1 / 6` for
  `Z = (Z₁, Z₂)` while writing that `(X₁, X₂, Z₁, Z₂)` are mutually independent. Because
  `P(Z₁ = 0) = P(Z₂ = 0) = 1 / 2` whereas `P(Z₁ = 0, Z₂ = 0) = 1 / 3 ≠ 1 / 4`, `Z₁` and `Z₂` are
  dependent (`not_indepFun_of_hiddenPair_weights`, `not_iIndepFun_of_hiddenPair_weights`). The
  intended hypothesis is mutual independence of `X₁`, `X₂`, and the pair `Z = (Z₁, Z₂)`, formalized
  on `(ℝ × ℝ) × (Bool × Bool)` in `disconnectedSquareMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

/-! ### 1. Asymmetric Binary Hidden-Pair Weights and Mutual Independence -/

section HiddenPairWeights

private lemma prob_eq_half_of_weights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z₁ Z₂ : Ω → ℝ} (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (h00 : P {ω | Z₁ ω = 0 ∧ Z₂ ω = 0} = ENNReal.ofReal (1 / 3))
    (h01 : P {ω | Z₁ ω = 0 ∧ Z₂ ω = 1} = ENNReal.ofReal (1 / 6))
    (h10 : P {ω | Z₁ ω = 1 ∧ Z₂ ω = 0} = ENNReal.ofReal (1 / 6))
    (h11 : P {ω | Z₁ ω = 1 ∧ Z₂ ω = 1} = ENNReal.ofReal (1 / 3)) :
    P (Z₁ ⁻¹' {0}) = ENNReal.ofReal (1 / 2) := by
  let E00 : Set Ω := {ω | Z₁ ω = 0 ∧ Z₂ ω = 0}
  let E01 : Set Ω := {ω | Z₁ ω = 0 ∧ Z₂ ω = 1}
  let E10 : Set Ω := {ω | Z₁ ω = 1 ∧ Z₂ ω = 0}
  let E11 : Set Ω := {ω | Z₁ ω = 1 ∧ Z₂ ω = 1}
  have hm01 : MeasurableSet E01 :=
    (hZ₁ (measurableSet_singleton 0)).inter (hZ₂ (measurableSet_singleton 1))
  have hm11 : MeasurableSet E11 :=
    (hZ₁ (measurableSet_singleton 1)).inter (hZ₂ (measurableSet_singleton 1))
  have hsum1 : ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 6) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  have hsum2 : ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 3) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  have hone : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  have hge : ENNReal.ofReal (1 / 2) ≤ P (Z₁ ⁻¹' {0}) := by
    have hdisj : Disjoint E00 E01 :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ zero_ne_one (h1.2.symm.trans h2.2)
    calc ENNReal.ofReal (1 / 2) = P (E00 ∪ E01) := by rw [measure_union hdisj hm01, h00, h01, hsum1]
      _ ≤ P (Z₁ ⁻¹' {0}) := measure_mono fun _ h ↦ h.elim And.left And.left
  have hle : P (Z₁ ⁻¹' {0}) ≤ ENNReal.ofReal (1 / 2) := by
    have hdisj1 : Disjoint E10 E11 :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ zero_ne_one (h1.2.symm.trans h2.2)
    have hdisjZ : Disjoint (Z₁ ⁻¹' {0}) (E10 ∪ E11) :=
      Set.disjoint_left.mpr fun _ hx h ↦ zero_ne_one (hx.symm.trans (h.elim And.left And.left))
    have hm10_11 : MeasurableSet (E10 ∪ E11) :=
      ((hZ₁ (measurableSet_singleton 1)).inter (hZ₂ (measurableSet_singleton 0))).union hm11
    have hle_univ : P (Z₁ ⁻¹' {0}) + ENNReal.ofReal (1 / 2) ≤ 1 := by
      rw [← hsum2, ← h10, ← h11, ← measure_union hdisj1 hm11, ← measure_union hdisjZ hm10_11,
        ← measure_univ (μ := P)]; exact measure_mono (Set.subset_univ _)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (hone ▸ hle_univ)
  exact le_antisymm hle hge

/-- On any probability space `(Ω, P)`, if measurable `Z₁, Z₂ : Ω → ℝ` assign probabilities `1 / 3`
to `(0, 0)` and `(1, 1)` and `1 / 6` to `(0, 1)` and `(1, 0)`, then `Z₁` and `Z₂` are not
independent (`1 / 3 ≠ (1 / 2) * (1 / 2)`). -/
theorem not_indepFun_of_hiddenPair_weights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z₁ Z₂ : Ω → ℝ} (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (h00 : P {ω | Z₁ ω = 0 ∧ Z₂ ω = 0} = ENNReal.ofReal (1 / 3))
    (h01 : P {ω | Z₁ ω = 0 ∧ Z₂ ω = 1} = ENNReal.ofReal (1 / 6))
    (h10 : P {ω | Z₁ ω = 1 ∧ Z₂ ω = 0} = ENNReal.ofReal (1 / 6))
    (h11 : P {ω | Z₁ ω = 1 ∧ Z₂ ω = 1} = ENNReal.ofReal (1 / 3)) : ¬ (Z₁ ⟂ᵢ[P] Z₂) := by
  intro hind
  have hZ₁_eq := prob_eq_half_of_weights hZ₁ hZ₂ h00 h01 h10 h11
  have hZ₂_eq := prob_eq_half_of_weights hZ₂ hZ₁ (by simpa only [and_comm] using h00)
    (by simpa only [and_comm] using h10) (by simpa only [and_comm] using h01)
    (by simpa only [and_comm] using h11)
  have hmul := hind.measure_inter_preimage_eq_mul {0} {0} (measurableSet_singleton 0)
    (measurableSet_singleton 0)
  rw [show Z₁ ⁻¹' ({0} : Set ℝ) ∩ Z₂ ⁻¹' {0} = {ω | Z₁ ω = 0 ∧ Z₂ ω = 0} from rfl, h00, hZ₁_eq,
    hZ₂_eq, ← ENNReal.ofReal_mul (by positivity)] at hmul
  have hreal := congrArg ENNReal.toReal hmul
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  norm_num at hreal

/-- No 4-tuple `(X₁, X₂, Z₁, Z₂)` of real random variables on a probability space can be mutually
independent when `(Z₁, Z₂)` carries the asymmetric weights `(1 / 3, 1 / 6, 1 / 6, 1 / 3)` on
`{0, 1}²`. -/
theorem not_iIndepFun_of_hiddenPair_weights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X₁ X₂ : Ω → ℝ) {Z₁ Z₂ : Ω → ℝ} (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (h00 : P {ω | Z₁ ω = 0 ∧ Z₂ ω = 0} = ENNReal.ofReal (1 / 3))
    (h01 : P {ω | Z₁ ω = 0 ∧ Z₂ ω = 1} = ENNReal.ofReal (1 / 6))
    (h10 : P {ω | Z₁ ω = 1 ∧ Z₂ ω = 0} = ENNReal.ofReal (1 / 6))
    (h11 : P {ω | Z₁ ω = 1 ∧ Z₂ ω = 1} = ENNReal.ofReal (1 / 3)) :
    ¬ iIndepFun ![X₁, X₂, Z₁, Z₂] P :=
  fun h4 ↦ not_indepFun_of_hiddenPair_weights hZ₁ hZ₂ h00 h01 h10 h11
    (h4.indepFun (show (2 : Fin 4) ≠ 3 by decide))

end HiddenPairWeights

/-! ### 2. Disconnected-Square Hidden-Variable Model and Sharpness of Order-Connectedness -/

section DisconnectedSquareCounterexample

private lemma map_prodMk_fst {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    (P.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = P.map X := by
  rw [Measure.map_map measurable_fst (hX.prodMk hY)]; rfl

private lemma map_prodMk_snd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = P.map Y := by
  rw [Measure.map_map measurable_snd (hX.prodMk hY)]; rfl

private lemma support_fst_and_snd_of_support_eq_prod {Q : Measure (ℝ × ℝ)} (hQ : Q ≠ 0)
    {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B) (hsupp : Q.support = A ×ˢ B) :
    (Q.map Prod.fst).support = A ∧ (Q.map Prod.snd).support = B := by
  obtain ⟨⟨a₀, b₀⟩, ha₀, hb₀⟩ := hsupp ▸ Measure.nonempty_support hQ
  refine ⟨Subset.antisymm (Measure.support_subset_of_isClosed hA ?_) (fun a ha ↦ ?_),
    Subset.antisymm (Measure.support_subset_of_isClosed hB ?_) (fun b hb ↦ ?_)⟩
  · rw [mem_ae_iff, Measure.map_apply measurable_fst hA.isOpen_compl.measurableSet]
    have hsub : Prod.fst ⁻¹' Aᶜ ⊆ Q.supportᶜ :=
      fun p hp hp_supp ↦ hp (by rw [hsupp] at hp_supp; exact hp_supp.1)
    exact measure_mono_null hsub Measure.measure_compl_support
  · have hm : (a, b₀) ∈ Q.support := by rw [hsupp]; exact ⟨ha, hb₀⟩
    exact Measure.mem_support_map_of_continuousAt measurable_fst.aemeasurable
      continuous_fst.continuousAt hm
  · rw [mem_ae_iff, Measure.map_apply measurable_snd hB.isOpen_compl.measurableSet]
    have hsub : Prod.snd ⁻¹' Bᶜ ⊆ Q.supportᶜ :=
      fun p hp hp_supp ↦ hp (by rw [hsupp] at hp_supp; exact hp_supp.2)
    exact measure_mono_null hsub Measure.measure_compl_support
  · have hm : (a₀, b) ∈ Q.support := by rw [hsupp]; exact ⟨ha₀, hb⟩
    exact Measure.mem_support_map_of_continuousAt measurable_snd.aemeasurable
      continuous_snd.continuousAt hm

/-- The non-uniform bivariate distribution on `Bool × Bool` assigning mass `1 / 3` to
`(false, false)` and `(true, true)` and mass `1 / 6` to `(false, true)` and `(true, false)`. -/
def disconnectedSquareHiddenMeasure : Measure (Bool × Bool) :=
  ENNReal.ofReal (1 / 3) • Measure.dirac (false, false) +
    ENNReal.ofReal (1 / 6) • Measure.dirac (false, true) +
    ENNReal.ofReal (1 / 6) • Measure.dirac (true, false) +
    ENNReal.ofReal (1 / 3) • Measure.dirac (true, true)

/-- Definitional unfolding of `disconnectedSquareHiddenMeasure`. -/
theorem disconnectedSquareHiddenMeasure_def : disconnectedSquareHiddenMeasure =
    ENNReal.ofReal (1 / 3) • Measure.dirac (false, false) +
      ENNReal.ofReal (1 / 6) • Measure.dirac (false, true) +
      ENNReal.ofReal (1 / 6) • Measure.dirac (true, false) +
      ENNReal.ofReal (1 / 3) • Measure.dirac (true, true) := by rfl

/-- `disconnectedSquareHiddenMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureDisconnectedSquareHiddenMeasure :
    IsProbabilityMeasure disconnectedSquareHiddenMeasure := by
  refine ⟨?_⟩; rw [disconnectedSquareHiddenMeasure_def]
  simp only [FunLike.coe_add, Pi.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num

/-- Product probability measure
`(uniformMeasure 0 1 ⊗ uniformMeasure 0 1) ⊗ disconnectedSquareHiddenMeasure` on
`(ℝ × ℝ) × (Bool × Bool)`. -/
def disconnectedSquareMeasure : Measure ((ℝ × ℝ) × (Bool × Bool)) :=
  ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)).prod
    disconnectedSquareHiddenMeasure

/-- Definitional unfolding of `disconnectedSquareMeasure`. -/
theorem disconnectedSquareMeasure_def :
    disconnectedSquareMeasure = ((TauCeti.Probability.uniformMeasure 0 1).prod
      (TauCeti.Probability.uniformMeasure 0 1)).prod disconnectedSquareHiddenMeasure := by rfl

/-- `disconnectedSquareMeasure` is a Borel probability measure on `(ℝ × ℝ) × (Bool × Bool)`. -/
instance instIsProbabilityMeasureDisconnectedSquareMeasure :
    IsProbabilityMeasure disconnectedSquareMeasure := by
  rw [disconnectedSquareMeasure_def]; infer_instance

/-- The hidden location random variable `Z(ω) = ω.2 : Bool × Bool` on `(ℝ × ℝ) × (Bool × Bool)`. -/
def disconnectedSquareZ (ω : (ℝ × ℝ) × (Bool × Bool)) : Bool × Bool := ω.2

/-- Unapplied definitional unfolding of `disconnectedSquareZ`. -/
theorem disconnectedSquareZ_def :
    disconnectedSquareZ = fun ω : (ℝ × ℝ) × (Bool × Bool) ↦ ω.2 := by rfl

/-- Evaluation of `disconnectedSquareZ` at `ω`. -/
@[simp, grind =]
theorem disconnectedSquareZ_apply (ω : (ℝ × ℝ) × (Bool × Bool)) :
    disconnectedSquareZ ω = ω.2 := by rfl

/-- The first observed coordinate `X(ω) = X₁(ω) + 2 Z₁(ω)` on `(ℝ × ℝ) × (Bool × Bool)`. -/
def disconnectedSquareX (ω : (ℝ × ℝ) × (Bool × Bool)) : ℝ := ω.1.1 + 2 * (ω.2.1.toNat : ℝ)

/-- Unapplied definitional unfolding of `disconnectedSquareX`. -/
theorem disconnectedSquareX_def :
    disconnectedSquareX = fun ω : (ℝ × ℝ) × (Bool × Bool) ↦ ω.1.1 + 2 * (ω.2.1.toNat : ℝ) := by
  rfl

/-- Evaluation of `disconnectedSquareX` at `ω`. -/
@[simp, grind =]
theorem disconnectedSquareX_apply (ω : (ℝ × ℝ) × (Bool × Bool)) :
    disconnectedSquareX ω = ω.1.1 + 2 * (ω.2.1.toNat : ℝ) := by rfl

/-- The second observed coordinate `Y(ω) = X₂(ω) + 2 Z₂(ω)` on `(ℝ × ℝ) × (Bool × Bool)`. -/
def disconnectedSquareY (ω : (ℝ × ℝ) × (Bool × Bool)) : ℝ := ω.1.2 + 2 * (ω.2.2.toNat : ℝ)

/-- Unapplied definitional unfolding of `disconnectedSquareY`. -/
theorem disconnectedSquareY_def :
    disconnectedSquareY = fun ω : (ℝ × ℝ) × (Bool × Bool) ↦ ω.1.2 + 2 * (ω.2.2.toNat : ℝ) := by
  rfl

/-- Evaluation of `disconnectedSquareY` at `ω`. -/
@[simp, grind =]
theorem disconnectedSquareY_apply (ω : (ℝ × ℝ) × (Bool × Bool)) :
    disconnectedSquareY ω = ω.1.2 + 2 * (ω.2.2.toNat : ℝ) := by rfl

/-- Measurability of `disconnectedSquareZ`. -/
theorem measurable_disconnectedSquareZ : Measurable disconnectedSquareZ := measurable_snd

/-- Measurability of `disconnectedSquareX`. -/
theorem measurable_disconnectedSquareX : Measurable disconnectedSquareX :=
  (measurable_fst.comp measurable_fst).add (measurable_const.mul
    ((measurable_from_top : Measurable fun b : Bool ↦ (b.toNat : ℝ)).comp
      (measurable_fst.comp measurable_snd)))

/-- Measurability of `disconnectedSquareY`. -/
theorem measurable_disconnectedSquareY : Measurable disconnectedSquareY :=
  (measurable_snd.comp measurable_fst).add (measurable_const.mul
    ((measurable_from_top : Measurable fun b : Bool ↦ (b.toNat : ℝ)).comp
      (measurable_snd.comp measurable_snd)))

/-- Under `disconnectedSquareMeasure`, the uniform coordinates `X₁` and `X₂` are independent. -/
theorem indepFun_fst_snd_disconnectedSquareMeasure :
    (fun ω : (ℝ × ℝ) × (Bool × Bool) ↦ ω.1.1) ⟂ᵢ[disconnectedSquareMeasure]
      (fun ω : (ℝ × ℝ) × (Bool × Bool) ↦ ω.1.2) := by
  set U₀₁ := TauCeti.Probability.uniformMeasure 0 1
  have hmap : disconnectedSquareMeasure.map Prod.fst = U₀₁.prod U₀₁ := by
    rw [disconnectedSquareMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have h1 : disconnectedSquareMeasure.map (fun ω ↦ ω.1.1) = U₀₁ := by
    change disconnectedSquareMeasure.map (Prod.fst ∘ Prod.fst) = U₀₁
    rw [← Measure.map_map measurable_fst measurable_fst, hmap, Measure.map_fst_prod, measure_univ,
      one_smul]
  have h2 : disconnectedSquareMeasure.map (fun ω ↦ ω.1.2) = U₀₁ := by
    change disconnectedSquareMeasure.map (Prod.snd ∘ Prod.fst) = U₀₁
    rw [← Measure.map_map measurable_snd measurable_fst, hmap, Measure.map_snd_prod, measure_univ,
      one_smul]
  change (Prod.fst ∘ Prod.fst : (ℝ × ℝ) × (Bool × Bool) → ℝ) ⟂ᵢ[disconnectedSquareMeasure]
    (Prod.snd ∘ Prod.fst)
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp measurable_fst).aemeasurable
    (measurable_snd.comp measurable_fst).aemeasurable]
  change disconnectedSquareMeasure.map Prod.fst =
    (disconnectedSquareMeasure.map (fun ω ↦ ω.1.1)).prod
      (disconnectedSquareMeasure.map (fun ω ↦ ω.1.2))
  rw [hmap, h1, h2]

/-- Under `disconnectedSquareMeasure`, the uniform pair `(X₁, X₂)` is independent of the hidden
variable `Z = (Z₁, Z₂)`. -/
theorem indepFun_coords_disconnectedSquareZ :
    (Prod.fst : (ℝ × ℝ) × (Bool × Bool) → ℝ × ℝ) ⟂ᵢ[disconnectedSquareMeasure]
      disconnectedSquareZ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_disconnectedSquareZ.aemeasurable,
    show (fun ω : (ℝ × ℝ) × (Bool × Bool) ↦ (ω.1, disconnectedSquareZ ω)) = id from rfl,
    Measure.map_id, show disconnectedSquareZ = Prod.snd from rfl,
    disconnectedSquareMeasure_def, Measure.map_fst_prod, Measure.map_snd_prod]
  simp only [measure_univ, one_smul]

private lemma disconnectedSquareHiddenMeasure_singleton_eq (b : Bool × Bool) :
    disconnectedSquareHiddenMeasure {b} =
      if b.1 = b.2 then ENNReal.ofReal (1 / 3) else ENNReal.ofReal (1 / 6) := by
  rcases b with ⟨false | true, false | true⟩ <;> simp [disconnectedSquareHiddenMeasure_def]

private lemma disconnectedSquareHiddenMeasure_singleton_ne_zero (b : Bool × Bool) :
    disconnectedSquareHiddenMeasure {b} ≠ 0 := by
  rw [disconnectedSquareHiddenMeasure_singleton_eq]; split_ifs <;> positivity

private lemma disconnectedSquareMeasure_preimage_Z_singleton (b : Bool × Bool) :
    disconnectedSquareMeasure (disconnectedSquareZ ⁻¹' {b}) =
      disconnectedSquareHiddenMeasure {b} := by
  have hpre : disconnectedSquareZ ⁻¹' {b} = Set.univ ×ˢ {b} := by ext ⟨_, _⟩; simp
  rw [disconnectedSquareMeasure_def, hpre, Measure.prod_prod, measure_univ, one_mul]

private lemma dirac_prodMk_eq_indicator (b : Bool × Bool) {E : Set ((ℝ × ℝ) × (Bool × Bool))}
    (hE : MeasurableSet E) :
    (fun p : ℝ × ℝ ↦ Measure.dirac b (Prod.mk p ⁻¹' E)) =
      ((fun p : ℝ × ℝ ↦ (p, b)) ⁻¹' E).indicator 1 := by
  ext p; rw [Measure.dirac_apply' b (measurable_prodMk_left hE)]; rfl

/-- Conditioning `disconnectedSquareMeasure` on `Z = b` yields the product measure
`(uniformMeasure 0 1 ⊗ uniformMeasure 0 1) ⊗ δ_b`. -/
theorem cond_disconnectedSquareZ_singleton (b : Bool × Bool) :
    disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {b}] =
      ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).prod (Measure.dirac b) := by
  have hZb_meas : MeasurableSet (disconnectedSquareZ ⁻¹' {b}) :=
    measurable_disconnectedSquareZ (measurableSet_singleton b)
  ext E hE; rw [cond_apply hZb_meas, disconnectedSquareMeasure_preimage_Z_singleton,
    disconnectedSquareMeasure_def, Measure.prod_apply (hZb_meas.inter hE), Measure.prod_apply hE]
  have hsec : ∀ p : ℝ × ℝ,
      disconnectedSquareHiddenMeasure (Prod.mk p ⁻¹' (disconnectedSquareZ ⁻¹' {b} ∩ E)) =
        disconnectedSquareHiddenMeasure {b} * Measure.dirac b (Prod.mk p ⁻¹' E) := fun p ↦ by
    rw [Measure.dirac_apply' b (measurable_prodMk_left hE)]; by_cases hpb : b ∈ Prod.mk p ⁻¹' E
    · have heq : Prod.mk p ⁻¹' (disconnectedSquareZ ⁻¹' {b} ∩ E) = {b} := by
        ext q; simp only [Set.mem_preimage, Set.mem_inter_iff, disconnectedSquareZ_apply,
          Set.mem_singleton_iff]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ hpb⟩⟩
      rw [heq, Set.indicator_of_mem hpb, Pi.one_apply, mul_one]
    · have heq : Prod.mk p ⁻¹' (disconnectedSquareZ ⁻¹' {b} ∩ E) = ∅ := by
        ext q; simp only [Set.mem_preimage, Set.mem_inter_iff, disconnectedSquareZ_apply,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hqb hpq ↦ hpb (hqb ▸ hpq)
      rw [heq, measure_empty, Set.indicator_of_notMem hpb, mul_zero]
  have hdirac_meas : Measurable fun p : ℝ × ℝ ↦ Measure.dirac b (Prod.mk p ⁻¹' E) := by
    rw [dirac_prodMk_eq_indicator b hE]
    exact measurable_const.indicator ((measurable_id.prodMk measurable_const) hE)
  simp_rw [hsec]; rw [lintegral_const_mul _ hdirac_meas, ← mul_assoc,
    ENNReal.inv_mul_cancel (disconnectedSquareHiddenMeasure_singleton_ne_zero b)
      (measure_ne_top disconnectedSquareHiddenMeasure {b}), one_mul]

private lemma prod_dirac_eq_map (b : Bool × Bool) :
    (((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)).prod
      (Measure.dirac b)) = ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).map (fun p ↦ (p, b)) := by
  ext E hE; have hf : Measurable (fun p : ℝ × ℝ ↦ (p, b)) := measurable_id.prodMk measurable_const
  rw [Measure.prod_apply hE, Measure.map_apply hf hE, dirac_prodMk_eq_indicator b hE,
    lintegral_indicator_one (hf hE)]

private lemma map_cond_disconnectedSquare_prodMk (b : Bool × Bool) :
    (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {b}]).map
        (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω)) =
      ((TauCeti.Probability.uniformMeasure 0 1).map
        (Homeomorph.addRight (2 * (b.1.toNat : ℝ)))).prod
      ((TauCeti.Probability.uniformMeasure 0 1).map
        (Homeomorph.addRight (2 * (b.2.toNat : ℝ)))) := by
  rw [cond_disconnectedSquareZ_singleton, prod_dirac_eq_map]
  have hf : Measurable (fun p : ℝ × ℝ ↦ (p, b)) := measurable_id.prodMk measurable_const
  have hg : Measurable (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω)) :=
    measurable_disconnectedSquareX.prodMk measurable_disconnectedSquareY
  have hcomp : ((fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω)) ∘
      (fun p : ℝ × ℝ ↦ (p, b))) =
      Prod.map (Homeomorph.addRight (2 * (b.1.toNat : ℝ)))
        (Homeomorph.addRight (2 * (b.2.toNat : ℝ))) := by
    ext ⟨x, y⟩ <;> simp
  rw [Measure.map_map hg hf, hcomp,
    Measure.map_prod_map _ _ (Homeomorph.measurable _) (Homeomorph.measurable _)]

/-- Conditioned on any realization `Z = b` (`b : Bool × Bool`), `disconnectedSquareX` and
`disconnectedSquareY` are independent. -/
theorem indepFun_disconnectedSquareX_disconnectedSquareY_cond_Z (b : Bool × Bool) :
    disconnectedSquareX ⟂ᵢ[disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {b}]]
      disconnectedSquareY := by
  let _ : IsProbabilityMeasure (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {b}]) := by
    rw [cond_disconnectedSquareZ_singleton]; infer_instance
  have hX : (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {b}]).map disconnectedSquareX =
      (TauCeti.Probability.uniformMeasure 0 1).map (Homeomorph.addRight (2 * (b.1.toNat : ℝ))) := by
    rw [← map_prodMk_fst _ measurable_disconnectedSquareX measurable_disconnectedSquareY,
      map_cond_disconnectedSquare_prodMk, Measure.map_fst_prod, measure_univ, one_smul]
  have hY : (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {b}]).map disconnectedSquareY =
      (TauCeti.Probability.uniformMeasure 0 1).map (Homeomorph.addRight (2 * (b.2.toNat : ℝ))) := by
    rw [← map_prodMk_snd _ measurable_disconnectedSquareX measurable_disconnectedSquareY,
      map_cond_disconnectedSquare_prodMk, Measure.map_snd_prod, measure_univ, one_smul]
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_disconnectedSquareX.aemeasurable
    measurable_disconnectedSquareY.aemeasurable, map_cond_disconnectedSquare_prodMk, hX, hY]

private lemma support_map_uniform_shiftBool (u : Bool) :
    ((TauCeti.Probability.uniformMeasure 0 1).map
      (Homeomorph.addRight (2 * (u.toNat : ℝ)))).support =
      if u then Set.Icc 2 3 else Set.Icc 0 1 := by
  rw [Measure.support_map_homeomorph, TauCeti.Probability.support_uniformMeasure zero_lt_one]
  rcases u with _ | _
  · ext x; simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, Homeomorph.coe_addRight,
      add_zero, image_id', Bool.false_eq_true, ↓reduceIte]
  · ext x; simp only [Bool.toNat_true, Nat.cast_one, mul_one, Homeomorph.coe_addRight,
      Set.mem_image, Set.mem_Icc, ↓reduceIte]
    exact ⟨fun ⟨y, ⟨hy0, hy1⟩, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hx2, hx3⟩ ↦ ⟨x - 2, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma support_map_prodMk_disconnectedSquare :
    Measure.support (disconnectedSquareMeasure.map
      (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω))) =
      (Set.Icc 0 1 ∪ Set.Icc 2 3) ×ˢ (Set.Icc 0 1 ∪ Set.Icc 2 3) := by
  have hsum :=
    (sum_meas_smul_cond_fiber measurable_disconnectedSquareZ disconnectedSquareMeasure).symm
  rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
  have hXY_meas := measurable_disconnectedSquareX.prodMk measurable_disconnectedSquareY
  have hmap_sum : disconnectedSquareMeasure.map
      (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω)) =
      disconnectedSquareMeasure (disconnectedSquareZ ⁻¹' {(true, true)}) •
        (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {(true, true)}]).map
          (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω)) +
      disconnectedSquareMeasure (disconnectedSquareZ ⁻¹' {(true, false)}) •
        (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {(true, false)}]).map
          (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω)) +
      (disconnectedSquareMeasure (disconnectedSquareZ ⁻¹' {(false, true)}) •
        (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {(false, true)}]).map
          (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω)) +
      disconnectedSquareMeasure (disconnectedSquareZ ⁻¹' {(false, false)}) •
        (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {(false, false)}]).map
          (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω))) := by
    conv_lhs => rw [hsum]
    simp only [Measure.map_add _ _ hXY_meas, Measure.map_smul _ hXY_meas.aemeasurable]
  have hne : ∀ b : Bool × Bool, disconnectedSquareMeasure (disconnectedSquareZ ⁻¹' {b}) ≠ 0 :=
    fun b ↦ by
      rw [disconnectedSquareMeasure_preimage_Z_singleton]
      exact disconnectedSquareHiddenMeasure_singleton_ne_zero b
  rw [hmap_sum, Measure.support_add, Measure.support_add, Measure.support_add]
  repeat rw [Measure.support_smul_measure _ _ (hne _)]
  simp only [map_cond_disconnectedSquare_prodMk, support_prod_eq, support_map_uniform_shiftBool,
    ↓reduceIte, Bool.false_eq_true]
  ext ⟨x, y⟩; simp only [Set.mem_union, Set.mem_prod]; tauto

/-- The marginal support of `disconnectedSquareX` under `disconnectedSquareMeasure` is
`[0, 1] ∪ [2, 3]`. -/
@[simp, grind =]
theorem support_map_disconnectedSquareX :
    Measure.support (disconnectedSquareMeasure.map disconnectedSquareX) =
      Set.Icc 0 1 ∪ Set.Icc 2 3 := by
  rw [← map_prodMk_fst _ measurable_disconnectedSquareX measurable_disconnectedSquareY]
  exact (support_fst_and_snd_of_support_eq_prod (IsProbabilityMeasure.ne_zero _)
    (isClosed_Icc.union isClosed_Icc) (isClosed_Icc.union isClosed_Icc)
    support_map_prodMk_disconnectedSquare).1

/-- The marginal support of `disconnectedSquareY` under `disconnectedSquareMeasure` is
`[0, 1] ∪ [2, 3]`. -/
@[simp, grind =]
theorem support_map_disconnectedSquareY :
    Measure.support (disconnectedSquareMeasure.map disconnectedSquareY) =
      Set.Icc 0 1 ∪ Set.Icc 2 3 := by
  rw [← map_prodMk_snd _ measurable_disconnectedSquareX measurable_disconnectedSquareY]
  exact (support_fst_and_snd_of_support_eq_prod (IsProbabilityMeasure.ne_zero _)
    (isClosed_Icc.union isClosed_Icc) (isClosed_Icc.union isClosed_Icc)
    support_map_prodMk_disconnectedSquare).2

/-- The marginal support of `disconnectedSquareX` is not order-connected
(`3 / 2 ∉ [0, 1] ∪ [2, 3]`). -/
theorem not_ordConnected_support_map_disconnectedSquareX :
    ¬ OrdConnected (Measure.support (disconnectedSquareMeasure.map disconnectedSquareX)) := by
  rw [support_map_disconnectedSquareX]; intro hord
  have hmem : (3 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3 :=
    hord.out (Or.inl ⟨le_rfl, zero_le_one⟩) (Or.inr ⟨by norm_num, le_rfl⟩)
      ⟨by norm_num, by norm_num⟩
  rcases hmem with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith

/-- The marginal support of `disconnectedSquareY` is not order-connected
(`3 / 2 ∉ [0, 1] ∪ [2, 3]`). -/
theorem not_ordConnected_support_map_disconnectedSquareY :
    ¬ OrdConnected (Measure.support (disconnectedSquareMeasure.map disconnectedSquareY)) := by
  rw [support_map_disconnectedSquareY]
  exact support_map_disconnectedSquareX ▸ not_ordConnected_support_map_disconnectedSquareX

/-- Despite disconnected marginal supports, `(disconnectedSquareX, disconnectedSquareY)` satisfies
the product support identity `supp(P_{(X, Y)}) = supp(P_X) ×ˢ supp(P_Y)`. -/
theorem support_map_prodMk_disconnectedSquare_eq_prod :
    Measure.support (disconnectedSquareMeasure.map
      (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω))) =
      Measure.support (disconnectedSquareMeasure.map disconnectedSquareX) ×ˢ
        Measure.support (disconnectedSquareMeasure.map disconnectedSquareY) := by
  rw [support_map_prodMk_disconnectedSquare, support_map_disconnectedSquareX,
    support_map_disconnectedSquareY]

/-- `disconnectedSquareX` and `disconnectedSquareY` are locally uncorrelated under
`disconnectedSquareMeasure` (at scale `ε = 1 / 2`, every positive-mass rectangle meets only a
single hidden-variable cell). -/
theorem isLocallyUncorrelated_disconnectedSquare :
    IsLocallyUncorrelated disconnectedSquareX disconnectedSquareY disconnectedSquareMeasure := by
  rw [isLocallyUncorrelated_iff]
  refine ⟨1 / 2, by norm_num, fun a b c d _ _ hmax hpos ↦ ?_⟩
  set U := rectEvent disconnectedSquareX disconnectedSquareY (Set.Icc a b) (Set.Icc c d)
  have hU_meas : MeasurableSet U := measurableSet_rectEvent measurable_disconnectedSquareX
    measurable_disconnectedSquareY measurableSet_Icc measurableSet_Icc
  let cell (u : Bool) : Set ℝ := if u then Set.Icc 2 3 else Set.Icc 0 1
  have hcell_zero : ∀ q : Bool × Bool,
      ((Set.Icc a b ×ˢ Set.Icc c d) ∩ (cell q.1 ×ˢ cell q.2) = ∅) →
      (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {q}]) U = 0 := by
    intro q hdisj; set Pq := disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {q}]
    have hsupp_q :
        (Pq.map (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω))).support =
          cell q.1 ×ˢ cell q.2 := by
      rw [map_cond_disconnectedSquare_prodMk, support_prod_eq,
        support_map_uniform_shiftBool, support_map_uniform_shiftBool]
    have hpre : U = (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω)) ⁻¹'
        (Set.Icc a b ×ˢ Set.Icc c d) := rectEvent_eq_preimage_prod _ _ _ _
    rw [show Pq U = (Pq.map (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω)))
      (Set.Icc a b ×ˢ Set.Icc c d) by
        rw [Measure.map_apply (measurable_disconnectedSquareX.prodMk measurable_disconnectedSquareY)
          (measurableSet_Icc.prod measurableSet_Icc), ← hpre]]
    have hsub : Set.Icc a b ×ˢ Set.Icc c d ⊆
        (Pq.map (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω))).supportᶜ :=
      fun p hp hp_supp ↦ Set.eq_empty_iff_forall_notMem.mp hdisj p
        ⟨hp, by rw [← hsupp_q]; exact hp_supp⟩
    exact measure_mono_null hsub Measure.measure_compl_support
  have hgap : ∀ {u v : Bool} {l r : ℝ}, r - l ≤ 1 / 2 → u ≠ v →
      (Set.Icc l r ∩ cell u).Nonempty → Set.Icc l r ∩ cell v = ∅ := by
    rintro (false | true) (false | true) l r hlen huv ⟨x, hx_lr, hx_u⟩
    · exact absurd rfl huv
    · ext y; simp only [cell, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and] at hx_u ⊢
      intro hy_lr h2 _; linarith [hx_lr.1, hx_u.2, hy_lr.2]
    · ext y; simp only [cell, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and] at hx_u ⊢
      intro hy_lr _ h1; linarith [hx_lr.2, hx_u.1, hy_lr.1]
    · exact absurd rfl huv
  have hsum :=
    (sum_meas_smul_cond_fiber measurable_disconnectedSquareZ disconnectedSquareMeasure).symm
  obtain ⟨q₀, hq₀_pos⟩ : ∃ q₀ : Bool × Bool,
      (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {q₀}]) U ≠ 0 :=
    by_contra fun hall ↦ by push Not at hall; apply hpos; conv_lhs => rw [hsum]; simp [hall]
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀_ab, hy₀_cd⟩, ⟨hx₀_c, hy₀_c⟩⟩ := by_contra fun hemp ↦ hq₀_pos
    (hcell_zero q₀ (Set.not_nonempty_iff_eq_empty.mp hemp))
  have hother_zero : ∀ q : Bool × Bool, q ≠ q₀ →
      (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {q}]) U = 0 := fun q hne ↦ by
    apply hcell_zero; by_cases h1 : q.1 = q₀.1
    · have h2 : q.2 ≠ q₀.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      have hemp2 := hgap ((le_max_right (b - a) (d - c)).trans hmax) h2.symm ⟨y₀, hy₀_cd, hy₀_c⟩
      ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_empty_iff_false, iff_false,
        not_and]
      exact fun hxy _ hcell_y ↦ Set.eq_empty_iff_forall_notMem.mp hemp2 y ⟨hxy.2, hcell_y⟩
    · have hemp1 := hgap ((le_max_left (b - a) (d - c)).trans hmax) (Ne.symm h1)
        ⟨x₀, hx₀_ab, hx₀_c⟩
      ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_empty_iff_false, iff_false,
        not_and]
      exact fun hxy hcell_x _ ↦ Set.eq_empty_iff_forall_notMem.mp hemp1 x ⟨hxy.1, hcell_x⟩
  have hcond_eq : disconnectedSquareMeasure[|U] =
      (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {q₀}])[|U] := by
    ext E hE
    have happly : ∀ (F : Set ((ℝ × ℝ) × (Bool × Bool))), MeasurableSet F → F ⊆ U →
        disconnectedSquareMeasure F =
          disconnectedSquareMeasure (disconnectedSquareZ ⁻¹' {q₀}) *
            (disconnectedSquareMeasure[|disconnectedSquareZ ⁻¹' {q₀}]) F := fun F _ hF ↦ by
      conv_lhs => rw [hsum]
      simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_single q₀
        (fun q _ hq ↦ by rw [measure_mono_null hF (hother_zero q hq), mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ q₀) hnot)
    have hw0 : disconnectedSquareMeasure (disconnectedSquareZ ⁻¹' {q₀}) ≠ 0 :=
      disconnectedSquareMeasure_preimage_Z_singleton q₀ ▸
        disconnectedSquareHiddenMeasure_singleton_ne_zero q₀
    rw [cond_apply hU_meas, cond_apply hU_meas, happly U hU_meas Subset.rfl,
      happly (U ∩ E) (hU_meas.inter hE) Set.inter_subset_left,
      ENNReal.mul_inv (.inl hw0) (.inl (measure_ne_top _ _)), mul_mul_mul_comm,
      ENNReal.inv_mul_cancel hw0 (measure_ne_top _ _), one_mul]
  rw [condRectCov_def, hcond_eq, ← condRectCov_def]
  exact condRectCov_eq_zero_of_indepFun
    (indepFun_disconnectedSquareX_disconnectedSquareY_cond_Z q₀)
    measurable_disconnectedSquareX measurable_disconnectedSquareY measurableSet_Icc
    measurableSet_Icc

/-- `disconnectedSquareX` and `disconnectedSquareY` are not independent under
`disconnectedSquareMeasure`, showing sharpness of the order-connectedness assumption on marginal
supports. -/
theorem not_indepFun_disconnectedSquare :
    ¬ (disconnectedSquareX ⟂ᵢ[disconnectedSquareMeasure] disconnectedSquareY) := by
  intro hind
  have hunif_01 : (TauCeti.Probability.uniformMeasure 0 1).map
      (Homeomorph.addRight (2 * (false.toNat : ℝ))) (Set.Icc 0 1) = 1 := by
    rw [Measure.map_apply (Homeomorph.measurable _) measurableSet_Icc,
      show (Homeomorph.addRight (2 * (false.toNat : ℝ)) : ℝ → ℝ) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 by
        ext x; simp,
      TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_right.mpr Set.Ioc_subset_Icc_self,
      Real.volume_Ioc]; norm_num
  have hunif_23 : (TauCeti.Probability.uniformMeasure 0 1).map
      (Homeomorph.addRight (2 * (true.toNat : ℝ))) (Set.Icc 0 1) = 0 := by
    rw [Measure.map_apply (Homeomorph.measurable _) measurableSet_Icc]
    have hdisj : ((Homeomorph.addRight (2 * (true.toNat : ℝ)) : ℝ → ℝ) ⁻¹' Set.Icc 0 1) ∩
        Set.Ioc 0 1 = ∅ := by
      ext x; simp only [Bool.toNat_true, Nat.cast_one, mul_one, Homeomorph.coe_addRight,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hx _ _; linarith [hx.2]
    rw [TauCeti.Probability.uniformMeasure_apply, hdisj, measure_empty, mul_zero]
  have hsum :=
    (sum_meas_smul_cond_fiber measurable_disconnectedSquareZ disconnectedSquareMeasure).symm
  have heval : ∀ (A B : Set ℝ), MeasurableSet A → MeasurableSet B →
      disconnectedSquareMeasure (disconnectedSquareX ⁻¹' A ∩ disconnectedSquareY ⁻¹' B) =
        ∑ b : Bool × Bool, disconnectedSquareHiddenMeasure {b} *
          (((TauCeti.Probability.uniformMeasure 0 1).map
            (Homeomorph.addRight (2 * (b.1.toNat : ℝ))) A) *
          ((TauCeti.Probability.uniformMeasure 0 1).map
            (Homeomorph.addRight (2 * (b.2.toNat : ℝ))) B)) := fun A B hA hB ↦ by
    conv_lhs => rw [hsum]; simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, disconnectedSquareMeasure_preimage_Z_singleton,
      show disconnectedSquareX ⁻¹' A ∩ disconnectedSquareY ⁻¹' B =
        (fun ω ↦ (disconnectedSquareX ω, disconnectedSquareY ω)) ⁻¹' (A ×ˢ B) from rfl,
      ← Measure.map_apply (measurable_disconnectedSquareX.prodMk measurable_disconnectedSquareY)
        (hA.prod hB),
      map_cond_disconnectedSquare_prodMk, Measure.prod_prod]
  have hAB := heval (Set.Icc 0 1) (Set.Icc 0 1) measurableSet_Icc measurableSet_Icc
  rw [Fintype.sum_prod_type] at hAB
  simp only [Fintype.sum_bool, disconnectedSquareHiddenMeasure_singleton_eq, ↓reduceIte,
    Bool.true_eq_false, hunif_01, hunif_23, mul_zero, mul_one, zero_add] at hAB
  have hA_eq :
      disconnectedSquareMeasure (disconnectedSquareX ⁻¹' Set.Icc 0 1) = ENNReal.ofReal (1 / 2) := by
    have h := heval (Set.Icc 0 1) Set.univ measurableSet_Icc .univ
    rw [Set.preimage_univ, Set.inter_univ, Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool, disconnectedSquareHiddenMeasure_singleton_eq, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, hunif_01, hunif_23, measure_univ, mul_zero, mul_one,
      add_zero] at h
    rw [h, ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  have hB_eq :
      disconnectedSquareMeasure (disconnectedSquareY ⁻¹' Set.Icc 0 1) = ENNReal.ofReal (1 / 2) := by
    have h := heval Set.univ (Set.Icc 0 1) .univ measurableSet_Icc
    rw [Set.preimage_univ, Set.univ_inter, Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool, disconnectedSquareHiddenMeasure_singleton_eq, ↓reduceIte,
      Bool.true_eq_false, hunif_01, hunif_23, measure_univ, mul_one, mul_zero, zero_add] at h
    rw [h, ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  have hmul := hind.measure_inter_preimage_eq_mul (Set.Icc 0 1) (Set.Icc 0 1)
    measurableSet_Icc measurableSet_Icc
  rw [hAB, hA_eq, hB_eq, ← ENNReal.ofReal_mul (by positivity)] at hmul
  have hreal := congrArg ENNReal.toReal hmul
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  norm_num at hreal

/-- The mixed atomic-diffuse product space `mixedAtomUniformMeasure ⊗ mixedAtomUniformMeasure` on
`ℝ × ℝ` jointly satisfies all hypotheses of `indepFun_iff_isLocallyUncorrelated` while possessing
atoms (`¬ NullSingletonClass`) and non-degenerate marginal supports. -/
theorem exists_mixedAtom_locallyUncorrelated_witness :
    ∃ (P : Measure (ℝ × ℝ)) (X Y : ℝ × ℝ → ℝ),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
      P {(1 / 2, 1 / 2)} ≠ 0 ∧ ¬ NullSingletonClass P ∧
      (Measure.support (P.map X)).Nontrivial ∧ (Measure.support (P.map Y)).Nontrivial ∧
      OrdConnected (Measure.support (P.map X)) ∧ OrdConnected (Measure.support (P.map Y)) ∧
      Measure.support (P.map (fun ω ↦ (X ω, Y ω))) =
        Measure.support (P.map X) ×ˢ Measure.support (P.map Y) ∧
      X ⟂ᵢ[P] Y ∧ IsLocallyUncorrelated X Y P := by
  let P : Measure (ℝ × ℝ) := mixedAtomUniformMeasure.prod mixedAtomUniformMeasure
  have hfst : P.map Prod.fst = mixedAtomUniformMeasure := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : P.map Prod.snd = mixedAtomUniformMeasure := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hatom : P {(1 / 2, 1 / 2)} ≠ 0 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    exact mul_ne_zero mixedAtomUniformMeasure_singleton_half_ne_zero
      mixedAtomUniformMeasure_singleton_half_ne_zero
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] Prod.snd := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, show (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id from rfl,
      Measure.map_id, hfst, hsnd]
  exact ⟨P, Prod.fst, Prod.snd, inferInstance, measurable_fst, measurable_snd, hatom,
    fun h ↦ hatom (@measure_singleton _ _ _ h (1 / 2, 1 / 2)),
    hfst ▸ nontrivial_support_mixedAtomUniformMeasure,
    hsnd ▸ nontrivial_support_mixedAtomUniformMeasure,
    hfst ▸ ordConnected_support_mixedAtomUniformMeasure,
    hsnd ▸ ordConnected_support_mixedAtomUniformMeasure,
    support_map_prodMk_eq_of_indepFun hind measurable_fst measurable_snd,
    hind, isLocallyUncorrelated_of_indepFun hind measurable_fst measurable_snd⟩

end DisconnectedSquareCounterexample

end Papers.arxiv_2406_01849
