module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stewart N. Ethier, "Variance reduction in
   Texas hold'em and in video poker", arXiv:2409.03607, https://arxiv.org/abs/2409.03607.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2409_03607.ExchangeabilityVariance
public import Papers.arxiv_2409_03607.PokerHands
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.PopulationSampling.Finite

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Texas Hold'em Run `n` Times: One Card to Come

This module formalizes Section 2.1 ("One card to come") of Stewart N. Ethier, "Variance reduction
in Texas hold'em and in video poker" (`arXiv:2409.03607`), under standard Lean axioms.

## Main declarations

- `RiverSample`, `riverPMF`, `riverMeasure`: concrete sample space of `n` river cards dealt
  successively without replacement from a set `U : Finset Card` of unseen cards, with uniform
  probability measure and exact pushforward agreement with
  `TauCeti.Probability.sampleWithoutReplacement`.
- `riverPayoff`, `riverReturn`, `isExchangeable_riverReturn`: per-run return taking values `1`,
  `1/2`, or `0`, and exchangeability across the `n` runs.
- `riverMeasure_map_sum_noTies`, `river_mean_noTies`, `river_variance_noTies`,
  `river_variance_noTies_full`, `river_cov_noTies`: hypergeometric law of the total wins in the
  no-ties case, `\eqref{hypergeo-1}`, `\eqref{hypergeo-2}`, agreement between `TauCeti`
  hypergeometric moments and the exchangeability variance formula, the `n = 44` zero-variance
  boundary, muck/burn run-count bound, and strictly negative pairwise covariance when `0 < o < 44`.
- `river_mean_withTies`, `river_variance_withTies`, `river_covariance_eq_neg_var_div`: mean
  `\eqref{mean-outs/ties}`, variance `\eqref{var-outs/ties}`, and the exact identity
  `cov[R 0, R 1; μ] = -Var[R 0; μ] / 43 ≤ 0` in the general case with ties.

## Axioms and verification

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without `sorry`, extra axioms, or `native_decide`.
-/

public section

namespace Papers.arxiv_2409_03607

open MeasureTheory ProbabilityTheory Finset
open scoped MeasureTheory ProbabilityTheory ENNReal

section MeasurableCards

/-- Discrete measurable space on `Suit` for card-sampling spaces. -/
instance instMeasurableSpaceSuit : MeasurableSpace Suit := ⊤

/-- Every singleton set of suits is measurable. -/
instance instDiscreteMeasurableSpaceSuit : DiscreteMeasurableSpace Suit := ⟨fun _ ↦ trivial⟩

end MeasurableCards

section RiverModel

/-- Sample space of `n` river cards dealt successively without replacement from `U`. -/
abbrev RiverSample (U : Finset Card) (n : ℕ) : Type :=
  {f : Fin n → U // Function.Injective f}

/-- If `n ≤ U.card`, an injective draw of `n` river cards from `U` exists. -/
theorem riverSample_nonempty {U : Finset Card} {n : ℕ} (hn : n ≤ U.card) :
    Nonempty (RiverSample U n) := by
  let e := U.equivFin
  refine ⟨fun i : Fin n ↦ e.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩, fun i j hij ↦ ?_⟩
  exact Fin.ext (Fin.mk.inj (e.symm.injective hij))

/-- There are `(U.card).descFactorial n` ordered draws of `n` cards without replacement from
`U`. -/
theorem card_riverSample (U : Finset Card) (n : ℕ) :
    Fintype.card (RiverSample U n) = U.card.descFactorial n := by
  refine (Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin n) U)).trans ?_
  simp [Fintype.card_embedding_eq]

/-- Uniform `PMF` over ordered `n`-card river draws without replacement from `U`. -/
noncomputable def riverPMF (U : Finset Card) (n : ℕ) [Nonempty (RiverSample U n)] :
    PMF (RiverSample U n) :=
  PMF.ofFintype (fun _ : RiverSample U n ↦ (Fintype.card (RiverSample U n) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card (RiverSample U n) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _))

/-- Defining equation for `riverPMF`. -/
theorem riverPMF_def (U : Finset Card) (n : ℕ) [Nonempty (RiverSample U n)] :
    riverPMF U n =
      PMF.ofFintype (fun _ : RiverSample U n ↦ (Fintype.card (RiverSample U n) : ℝ≥0∞)⁻¹)
        (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hpos : (Fintype.card (RiverSample U n) : ℝ≥0∞) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          exact ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _)) := by
  unfold riverPMF
  rfl

/-- Each ordered `n`-card river sample has equal `PMF` mass `(Fintype.card (RiverSample U n))⁻¹`. -/
@[simp]
theorem riverPMF_apply (U : Finset Card) (n : ℕ) [Nonempty (RiverSample U n)]
    (ω : RiverSample U n) :
    riverPMF U n ω = (Fintype.card (RiverSample U n) : ℝ≥0∞)⁻¹ := by
  rw [riverPMF, PMF.ofFintype_apply]

/-- Uniform probability measure on `RiverSample U n` (zero if `n > U.card`). -/
noncomputable def riverMeasure (U : Finset Card) (n : ℕ) : Measure (RiverSample U n) :=
  if h : 0 < Fintype.card (RiverSample U n) then
    (@riverPMF U n (Fintype.card_pos_iff.mp h)).toMeasure
  else 0

/-- Defining equation for `riverMeasure`. -/
theorem riverMeasure_def (U : Finset Card) (n : ℕ) :
    riverMeasure U n =
      if h : 0 < Fintype.card (RiverSample U n) then
        (@riverPMF U n (Fintype.card_pos_iff.mp h)).toMeasure
      else 0 := by
  unfold riverMeasure
  rfl

/-- On a nonempty sample space, `riverMeasure U n` agrees with `(riverPMF U n).toMeasure`. -/
theorem riverMeasure_eq_toMeasure (U : Finset Card) (n : ℕ) [h : Nonempty (RiverSample U n)] :
    riverMeasure U n = (riverPMF U n).toMeasure := by
  have hpos : 0 < Fintype.card (RiverSample U n) := Fintype.card_pos_iff.mpr h
  rw [riverMeasure, dite_eq_left]
  exact hpos

/-- On an empty sample space, `riverMeasure U n` is the zero measure. -/
theorem riverMeasure_eq_zero_of_isEmpty (U : Finset Card) (n : ℕ)
    [h : IsEmpty (RiverSample U n)] :
    riverMeasure U n = 0 := by
  have h0 : ¬ 0 < Fintype.card (RiverSample U n) := by simp [Fintype.card_eq_zero]
  rw [riverMeasure, dite_eq_right]
  intro h'
  exact absurd h' h0

/-- `riverMeasure U n` is a probability measure whenever `Nonempty (RiverSample U n)`. -/
instance instIsProbabilityMeasureRiverMeasure (U : Finset Card) (n : ℕ)
    [Nonempty (RiverSample U n)] :
    IsProbabilityMeasure (riverMeasure U n) := by
  rw [riverMeasure_eq_toMeasure]
  exact PMF.toMeasure.isProbabilityMeasure (riverPMF U n)

/-- `riverMeasure U n` is a probability measure whenever `n ≤ U.card`. -/
theorem isProbabilityMeasure_riverMeasure {U : Finset Card} {n : ℕ} (hn : n ≤ U.card) :
    IsProbabilityMeasure (riverMeasure U n) := by
  have : Nonempty (RiverSample U n) := riverSample_nonempty hn
  infer_instance

/-- Singleton mass under `riverMeasure U n` when `n ≤ U.card`. -/
theorem riverMeasure_apply_singleton {U : Finset Card} {n : ℕ} (hn : n ≤ U.card)
    (ω : RiverSample U n) :
    riverMeasure U n {ω} = (U.card.descFactorial n : ℝ≥0∞)⁻¹ := by
  have : Nonempty (RiverSample U n) := riverSample_nonempty hn
  rw [riverMeasure_eq_toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    riverPMF_apply, card_riverSample]

/-- Every function out of `RiverSample U n` into a normed group is integrable under
`riverMeasure U n`. -/
theorem integrable_riverMeasure {E : Type*} [NormedAddCommGroup E] (U : Finset Card) (n : ℕ)
    (f : RiverSample U n → E) : Integrable f (riverMeasure U n) := by
  by_cases h : Nonempty (RiverSample U n)
  · have : Nonempty (RiverSample U n) := h
    have : IsFiniteMeasure (riverMeasure U n) := inferInstance
    exact MeasureTheory.Integrable.of_finite
  · have : IsEmpty (RiverSample U n) := not_nonempty_iff.mp h
    rw [riverMeasure_eq_zero_of_isEmpty]
    exact integrable_zero_measure

/-- Every real-valued function on `RiverSample U n` lies in `Lp` for `riverMeasure U n`. -/
theorem memLp_riverMeasure {U : Finset Card} {n : ℕ} (f : RiverSample U n → ℝ) (p : ℝ≥0∞) :
    MemLp f p (riverMeasure U n) := by
  by_cases h : Nonempty (RiverSample U n)
  · have : Nonempty (RiverSample U n) := h
    exact MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable)
      (∑ ω : RiverSample U n, ‖f ω‖) (ae_of_all _ fun ω ↦
        Finset.single_le_sum (fun x _ ↦ norm_nonneg (f x)) (Finset.mem_univ ω))
  · have : IsEmpty (RiverSample U n) := not_nonempty_iff.mp h
    rw [riverMeasure_eq_zero_of_isEmpty]
    simp

/-- Integral against `riverMeasure U n` as the normalized finite sum over `RiverSample U n`. -/
theorem integral_riverMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Finset Card} {n : ℕ} (hn : n ≤ U.card) (f : RiverSample U n → E) :
    ∫ ω, f ω ∂(riverMeasure U n) =
      (U.card.descFactorial n : ℝ)⁻¹ • ∑ ω : RiverSample U n, f ω := by
  have : Nonempty (RiverSample U n) := riverSample_nonempty hn
  rw [riverMeasure_eq_toMeasure, PMF.integral_eq_sum]
  simp_rw [riverPMF_apply, card_riverSample, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.smul_sum]

/-- Pushing `riverMeasure U n` forward to `Fin n → Card` yields `TauCeti`'s
`sampleWithoutReplacement` on the deterministic population `(fun u : U ↦ (u : Card))`. -/
theorem riverMeasure_map_eq_sampleWithoutReplacement (U : Finset Card) (n : ℕ) :
    (riverMeasure U n).map (fun (ω : RiverSample U n) (i : Fin n) ↦ (ω.1 i : Card)) =
      TauCeti.Probability.sampleWithoutReplacement (ι := Fin n)
        (Measure.dirac (fun u : U ↦ (u : Card))) := by
  rw [TauCeti.Probability.sampleWithoutReplacement_dirac]
  have hsub : (riverMeasure U n).map (Subtype.val : RiverSample U n → (Fin n → U)) =
      uniformOn {k : Fin n → U | Function.Injective k} := by
    by_cases h : Nonempty (RiverSample U n)
    · have : Nonempty (RiverSample U n) := h
      classical
      let injSet : Finset (Fin n → U) := Finset.univ.filter fun k ↦ Function.Injective k
      have hinj : (injSet : Set (Fin n → U)) = {k : Fin n → U | Function.Injective k} := by
        ext k; simp [injSet]
      have hcard_inj : injSet.card = Fintype.card (RiverSample U n) :=
        (Fintype.card_subtype _).symm
      refine Measure.ext_of_singleton fun k ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k), ← hinj,
        ← Finset.coe_singleton k, uniformOn_apply_finset]
      by_cases hk : Function.Injective k
      · have hpre : (Subtype.val : RiverSample U n → (Fin n → U)) ⁻¹' {k} = {⟨k, hk⟩} := by
          ext ω; simp [Subtype.ext_iff]
        have hk_mem : k ∈ injSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        have hinter : injSet ∩ {k} = {k} := by ext x; simp [hk_mem]
        rw [Finset.coe_singleton, hpre, riverMeasure_eq_toMeasure,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), riverPMF_apply,
          hinter, Finset.card_singleton, Nat.cast_one, one_div, hcard_inj]
      · have hpre : (Subtype.val : RiverSample U n → (Fin n → U)) ⁻¹' {k} = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]; exact fun hω ↦ hk (hω ▸ ω.2)
        have hinter : injSet ∩ {k} = ∅ := by ext x; simp [injSet, hk]
        rw [Finset.coe_singleton, hpre, measure_empty, hinter, Finset.card_empty, Nat.cast_zero,
          ENNReal.zero_div]
    · have : IsEmpty (RiverSample U n) := not_nonempty_iff.mp h
      have hempty : {k : Fin n → U | Function.Injective k} = ∅ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hk ↦ IsEmpty.false (⟨k, hk⟩ : RiverSample U n)
      rw [riverMeasure_eq_zero_of_isEmpty, Measure.map_zero, hempty, uniformOn_empty_meas]
  have hcomp : (fun (ω : RiverSample U n) (i : Fin n) ↦ (ω.1 i : Card)) =
      (fun (k : Fin n → U) (i : Fin n) ↦ (k i : Card)) ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hsub]

end RiverModel

section RiverPayoffAndExchangeability

/-- Payoff of a single river card `c` (`1` for a win, `1/2` for a tie, `0` otherwise). -/
noncomputable def riverPayoff (winCards tiesCards : Finset Card) (c : Card) : ℝ :=
  if c ∈ winCards then 1 else if c ∈ tiesCards then 1 / 2 else 0

/-- Defining equation for `riverPayoff`. -/
theorem riverPayoff_def (winCards tiesCards : Finset Card) :
    riverPayoff winCards tiesCards =
      fun c ↦ if c ∈ winCards then 1 else if c ∈ tiesCards then 1 / 2 else 0 := by
  unfold riverPayoff; rfl

/-- Pointwise evaluation of `riverPayoff`. -/
@[simp]
theorem riverPayoff_apply (winCards tiesCards : Finset Card) (c : Card) :
    riverPayoff winCards tiesCards c =
      if c ∈ winCards then 1 else if c ∈ tiesCards then 1 / 2 else 0 := by
  unfold riverPayoff; rfl

/-- Specified player's payoff on the `i`-th river run without replacement from `U`. -/
noncomputable def riverReturn (U : Finset Card) (n : ℕ) (winCards tiesCards : Finset Card)
    (i : Fin n) (ω : RiverSample U n) : ℝ :=
  riverPayoff winCards tiesCards (ω.1 i : Card)

/-- Defining equation for `riverReturn`. -/
theorem riverReturn_def (U : Finset Card) (n : ℕ) (winCards tiesCards : Finset Card) :
    riverReturn U n winCards tiesCards =
      fun i ω ↦ riverPayoff winCards tiesCards (ω.1 i : Card) := by
  unfold riverReturn; rfl

/-- Pointwise evaluation of `riverReturn`. -/
@[simp]
theorem riverReturn_apply (U : Finset Card) (n : ℕ) (winCards tiesCards : Finset Card)
    (i : Fin n) (ω : RiverSample U n) :
    riverReturn U n winCards tiesCards i ω =
      riverPayoff winCards tiesCards (ω.1 i : Card) := by
  unfold riverReturn; rfl

/-- In `n` river runs without replacement, the sequence `(R_1, ..., R_n)` is exchangeable. -/
theorem isExchangeable_riverReturn (U : Finset Card) (n : ℕ)
    (winCards tiesCards : Finset Card) :
    IsExchangeable (riverReturn U n winCards tiesCards) (riverMeasure U n) := by
  intro σ
  let e : RiverSample U n ≃ RiverSample U n :=
    { toFun := fun ω ↦ ⟨fun i ↦ ω.1 (σ i), ω.2.comp σ.injective⟩
      invFun := fun ω ↦ ⟨fun i ↦ ω.1 (σ.symm i), ω.2.comp σ.symm.injective⟩
      left_inv := fun ω ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun ω ↦ Subtype.ext (funext fun i ↦ by simp) }
  have hmap : Measure.map e (riverMeasure U n) = riverMeasure U n := by
    by_cases h : Nonempty (RiverSample U n)
    · have : Nonempty (RiverSample U n) := h
      refine Measure.ext_of_singleton fun ω ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ω)]
      have hpre : (e ⁻¹' {ω} : Set (RiverSample U n)) = {e.symm ω} := by
        ext ω'; simp [e.eq_symm_apply]
      rw [hpre, riverMeasure_eq_toMeasure,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        riverPMF_apply, riverPMF_apply]
    · have : IsEmpty (RiverSample U n) := not_nonempty_iff.mp h
      rw [riverMeasure_eq_zero_of_isEmpty, Measure.map_zero]
  let f : RiverSample U n → Fin n → ℝ := fun ω i ↦ riverReturn U n winCards tiesCards i ω
  refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
  have hcomp : (fun ω i ↦ riverReturn U n winCards tiesCards (σ i) ω) = f ∘ e := by
    ext ω i; rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap]

end RiverPayoffAndExchangeability

section HypergeometricNoTies

private def countWins {U : Finset Card} {n : ℕ} (winCards : Finset Card)
    (ω : RiverSample U n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (ω.1 i : Card) ∈ winCards).card

private lemma countWins_le {U : Finset Card} {n : ℕ} (winCards : Finset Card)
    (ω : RiverSample U n) : countWins winCards ω ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

private lemma sum_riverReturn_noTies_eq_countWins {U : Finset Card} {n : ℕ}
    (winCards : Finset Card) (ω : RiverSample U n) :
    (∑ i : Fin n, riverReturn U n winCards ∅ i ω) = (countWins winCards ω : ℝ) := by
  simp [riverReturn_apply, riverPayoff_apply, Finset.sum_boole, countWins]

private def riverWinCountMap {U winCards : Finset Card} (hwin : winCards ⊆ U) {n k : ℕ}
    (p : Σ I : {I : Finset (Fin n) // I.card = k},
      ({i : Fin n // i ∈ I.1} ↪ {c : Card // c ∈ winCards}) ×
      ({i : Fin n // i ∉ I.1} ↪ {c : Card // c ∈ U \ winCards})) :
    {ω : RiverSample U n // countWins winCards ω = k} := by
  rcases p with ⟨⟨I, hI⟩, e₁, e₂⟩
  let f : Fin n → U := fun i ↦
    if hi : i ∈ I then ⟨(e₁ ⟨i, hi⟩).1, hwin (e₁ ⟨i, hi⟩).2⟩
    else ⟨(e₂ ⟨i, hi⟩).1, (Finset.mem_sdiff.mp (e₂ ⟨i, hi⟩).2).1⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simp only [f, dite_eq_left hi, dite_eq_left hj, Subtype.mk.injEq] at hij
      exact congrArg Subtype.val (e₁.injective (Subtype.ext hij))
    · simp only [f, dite_eq_left hi, dite_eq_right hj, Subtype.mk.injEq] at hij
      exact False.elim ((Finset.mem_sdiff.mp (e₂ ⟨j, hj⟩).2).2 (hij ▸ (e₁ ⟨i, hi⟩).2))
    · simp only [f, dite_eq_right hi, dite_eq_left hj, Subtype.mk.injEq] at hij
      exact False.elim ((Finset.mem_sdiff.mp (e₂ ⟨i, hi⟩).2).2 (hij.symm ▸ (e₁ ⟨j, hj⟩).2))
    · simp only [f, dite_eq_right hi, dite_eq_right hj, Subtype.mk.injEq] at hij
      exact congrArg Subtype.val (e₂.injective (Subtype.ext hij))
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (f i : Card) ∈ winCards) = I := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hi : i ∈ I
    · simp [hi, (e₁ ⟨i, hi⟩).2]
    · simp [hi, (Finset.mem_sdiff.mp (e₂ ⟨i, hi⟩).2).2]
  exact ⟨⟨f, hf_inj⟩, by rw [countWins, hfilt, hI]⟩

private lemma riverWinCountMap_bijective {U winCards : Finset Card} (hwin : winCards ⊆ U)
    {n k : ℕ} : Function.Bijective (riverWinCountMap hwin (n := n) (k := k)) := by
  constructor
  · rintro ⟨⟨I₁, hI₁⟩, e₁, e₂⟩ ⟨⟨I₂, hI₂⟩, e₁', e₂'⟩ h
    have hval : ∀ i : Fin n,
        ((riverWinCountMap hwin ⟨⟨I₁, hI₁⟩, e₁, e₂⟩).1.1 i : Card) =
        ((riverWinCountMap hwin ⟨⟨I₂, hI₂⟩, e₁', e₂'⟩).1.1 i : Card) :=
      fun i ↦ congrArg (fun ω ↦ (ω.1.1 i : Card)) h
    have hI_eq : I₁ = I₂ := by
      ext i
      have hmem₁ : (if hi : i ∈ I₁ then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, hi⟩).1) ∈ winCards ↔
          i ∈ I₁ := by
        by_cases hi : i ∈ I₁
        · simp [hi, (e₁ ⟨i, hi⟩).2]
        · simp [hi, (Finset.mem_sdiff.mp (e₂ ⟨i, hi⟩).2).2]
      have hmem₂ : (if hi : i ∈ I₂ then (e₁' ⟨i, hi⟩).1 else (e₂' ⟨i, hi⟩).1) ∈ winCards ↔
          i ∈ I₂ := by
        by_cases hi : i ∈ I₂
        · simp [hi, (e₁' ⟨i, hi⟩).2]
        · simp [hi, (Finset.mem_sdiff.mp (e₂' ⟨i, hi⟩).2).2]
      have hi := hval i
      dsimp only [riverWinCountMap] at hi
      rw [← hmem₁, ← hmem₂]
      exact iff_of_eq (congrArg (· ∈ winCards) (by
        convert hi using 1 <;> split_ifs <;> rfl))
    subst hI_eq
    congr 1
    ext1
    · refine DFunLike.ext _ _ fun ⟨i, hi⟩ ↦ Subtype.ext ?_
      have hvi := hval i
      simpa [riverWinCountMap, hi] using hvi
    · refine DFunLike.ext _ _ fun ⟨i, hi⟩ ↦ Subtype.ext ?_
      have hvi := hval i
      simpa [riverWinCountMap, hi] using hvi
  · rintro ⟨⟨f, hf⟩, hω⟩
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ (f i : Card) ∈ winCards
    let e₁ : {i : Fin n // i ∈ I} ↪ {c : Card // c ∈ winCards} :=
      ⟨fun i ↦ ⟨(f i.1 : Card), (Finset.mem_filter.mp i.2).2⟩, fun _ _ h ↦
        Subtype.ext (hf (Subtype.ext (Subtype.mk.inj h)))⟩
    let e₂ : {i : Fin n // i ∉ I} ↪ {c : Card // c ∈ U \ winCards} :=
      ⟨fun i ↦ ⟨(f i.1 : Card), Finset.mem_sdiff.mpr
          ⟨(f i.1).2, fun hc ↦ i.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩⟩,
        fun _ _ h ↦ Subtype.ext (hf (Subtype.ext (Subtype.mk.inj h)))⟩
    refine ⟨⟨⟨I, hω⟩, e₁, e₂⟩, Subtype.ext (Subtype.ext (funext fun i ↦ Subtype.ext ?_))⟩
    dsimp only [riverWinCountMap]
    by_cases hi : i ∈ I
    · simp [hi, e₁]; rfl
    · simp [hi, e₂]; rfl

private lemma card_riverWinCount {U winCards : Finset Card} (hwin : winCards ⊆ U) {n k : ℕ} :
    Fintype.card {ω : RiverSample U n // countWins winCards ω = k} =
      n.choose k * winCards.card.descFactorial k *
        (U.card - winCards.card).descFactorial (n - k) := by
  rw [← Fintype.card_of_bijective (riverWinCountMap_bijective hwin), Fintype.card_sigma]
  have hterm : ∀ I : {I : Finset (Fin n) // I.card = k},
      Fintype.card (({i : Fin n // i ∈ I.1} ↪ {c : Card // c ∈ winCards}) ×
        ({i : Fin n // i ∉ I.1} ↪ {c : Card // c ∈ U \ winCards})) =
      winCards.card.descFactorial k * (U.card - winCards.card).descFactorial (n - k) := by
    intro ⟨I, hI⟩
    have hcard₁ : Fintype.card {i : Fin n // i ∈ I} = k := by simpa [Fintype.card_coe] using hI
    have hcard₂ : Fintype.card {i : Fin n // i ∉ I} = n - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI]
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
      hcard₁, hcard₂, Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hwin]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsubsets : Fintype.card {I : Finset (Fin n) // I.card = k} = n.choose k := by
    let e : {I : Finset (Fin n) // I.card = k} ≃
        ((Finset.univ : Finset (Fin n)).powersetCard k) :=
      { toFun := fun ⟨I, hI⟩ ↦ ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩⟩
        invFun := fun ⟨I, hI⟩ ↦ ⟨I, (Finset.mem_powersetCard.mp hI).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [hsubsets, mul_assoc]

/-- In the no-ties case, the law of the total number of wins across `n` river runs without
replacement equals the real-cast `TauCeti.Probability.hypergeometricMeasure` law. -/
theorem riverMeasure_map_sum_noTies (U winCards : Finset Card) {n : ℕ}
    (hwin : winCards ⊆ U) (hn : n ≤ U.card) :
    (riverMeasure U n).map
        (fun ω : RiverSample U n ↦ ∑ i : Fin n, riverReturn U n winCards ∅ i ω) =
      (TauCeti.Probability.hypergeometricMeasure U.card winCards.card n).map
        (Nat.cast : ℕ → ℝ) := by
  have hsum : (fun ω : RiverSample U n ↦ ∑ i : Fin n, riverReturn U n winCards ∅ i ω) =
      (Nat.cast : ℕ → ℝ) ∘ countWins winCards := by
    ext ω; exact sum_riverReturn_noTies_eq_countWins winCards ω
  rw [hsum, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  have : Nonempty (RiverSample U n) := riverSample_nonempty hn
  have hwinCard : winCards.card ≤ U.card := Finset.card_le_card hwin
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
    TauCeti.Probability.hypergeometricMeasure_singleton hwinCard k]
  by_cases hkn : k ≤ n
  · rw [TauCeti.Probability.hypergeometricWeight_of_le hkn]
    have hpre : (countWins winCards ⁻¹' {k} : Set (RiverSample U n)) =
        ((Finset.univ.filter fun ω : RiverSample U n ↦ countWins winCards ω = k) :
          Finset (RiverSample U n)) := by ext ω; simp
    rw [hpre, riverMeasure_eq_toMeasure, PMF.toMeasure_apply_finset,
      Finset.sum_congr rfl fun ω _ ↦ riverPMF_apply U n ω,
      Finset.sum_const, nsmul_eq_mul, card_riverSample, ← div_eq_mul_inv]
    have hcard_filt :
        (Finset.univ.filter fun ω : RiverSample U n ↦ countWins winCards ω = k).card =
          Fintype.card {ω : RiverSample U n // countWins winCards ω = k} :=
      (Fintype.card_subtype _).symm
    rw [hcard_filt, card_riverWinCount hwin]
    have hdesc_pos : (U.card.descFactorial n : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
    have hcho_pos : (U.card.choose n : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hn
    rw [ENNReal.div_eq_div_iff hcho_pos (ENNReal.natCast_ne_top _) hdesc_pos
      (ENNReal.natCast_ne_top _)]
    norm_cast
    rw [Nat.descFactorial_eq_factorial_mul_choose winCards.card k,
      Nat.descFactorial_eq_factorial_mul_choose (U.card - winCards.card) (n - k),
      Nat.descFactorial_eq_factorial_mul_choose U.card n]
    calc
      U.card.choose n * (n.choose k * (k.factorial * winCards.card.choose k) *
          ((n - k).factorial * (U.card - winCards.card).choose (n - k)))
        = (n.choose k * k.factorial * (n - k).factorial) * winCards.card.choose k *
            (U.card - winCards.card).choose (n - k) * U.card.choose n := by ring
      _ = (n.factorial * U.card.choose n) *
            (winCards.card.choose k * (U.card - winCards.card).choose (n - k)) := by
          rw [Nat.choose_mul_factorial_mul_factorial hkn]; ring
  · rw [TauCeti.Probability.hypergeometricWeight_of_not_le hkn]
    have hpre : (countWins winCards ⁻¹' {k} : Set (RiverSample U n)) = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; exact fun hk ↦ hkn (hk ▸ countWins_le winCards ω)
    rw [hpre, measure_empty]

/-- Specialization of `riverMeasure_map_sum_noTies` to `44` unseen cards before the river. -/
theorem riverMeasure_map_sum_noTies_44 (U winCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn : n ≤ 44) :
    (riverMeasure U n).map
        (fun ω : RiverSample U n ↦ ∑ i : Fin n, riverReturn U n winCards ∅ i ω) =
      (TauCeti.Probability.hypergeometricMeasure 44 winCards.card n).map
        (Nat.cast : ℕ → ℝ) := by
  simpa [hU] using riverMeasure_map_sum_noTies U winCards hwin (hU ▸ hn)

/-- Mean return in the no-ties 1-card-to-come case (`\eqref{hypergeo-1}`), deduced from
`TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure`. -/
theorem river_mean_noTies (U winCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    (riverMeasure U n)[sampleMean (riverReturn U n winCards ∅)] = (winCards.card : ℝ) / 44 := by
  let S : RiverSample U n → ℝ := fun ω ↦ ∑ i : Fin n, riverReturn U n winCards ∅ i ω
  have hmean : sampleMean (riverReturn U n winCards ∅) = fun ω ↦ S ω / (n : ℝ) := rfl
  have hmap := riverMeasure_map_sum_noTies_44 U winCards hU hwin hn44
  have hwin44 : winCards.card ≤ 44 := hU ▸ Finset.card_le_card hwin
  have hint_S : (riverMeasure U n)[S] = (n : ℝ) * (winCards.card : ℝ) / 44 := by
    have h1 : (riverMeasure U n)[S] = ∫ x : ℝ, id x ∂((riverMeasure U n).map S) := by
      rw [integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id]; rfl
    rw [h1, hmap]
    simpa using TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hwin44 hn44
  rw [hmean, integral_div, hint_S]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Variance of the sample mean in the no-ties 1-card-to-come case (`\eqref{hypergeo-2}`),
deduced from `TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure`. -/
theorem river_variance_noTies (U winCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    Var[sampleMean (riverReturn U n winCards ∅); riverMeasure U n] =
      (1 / (n : ℝ)) * ((winCards.card : ℝ) / 44) * (1 - (winCards.card : ℝ) / 44) *
        (1 - ((n : ℝ) - 1) / 43) := by
  let S : RiverSample U n → ℝ := fun ω ↦ ∑ i : Fin n, riverReturn U n winCards ∅ i ω
  have hmap := riverMeasure_map_sum_noTies_44 U winCards hU hwin hn44
  have hwin44 : winCards.card ≤ 44 := hU ▸ Finset.card_le_card hwin
  have hvar_S : Var[S; riverMeasure U n] =
      (n : ℝ) * ((winCards.card : ℝ) / 44) * (1 - (winCards.card : ℝ) / 44) *
        (((44 : ℝ) - (n : ℝ)) / ((44 : ℝ) - 1)) := by
    rw [← ProbabilityTheory.variance_id_map (μ := riverMeasure U n)
      Measurable.of_discrete.aemeasurable, hmap]
    exact TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hwin44 hn44
  rw [sampleMean_eq_inv_mul_sum, variance_const_mul]
  change ((n : ℝ)⁻¹) ^ 2 * Var[S; riverMeasure U n] = _
  rw [hvar_S]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Running it `n = 44` times without replacement before the river gives variance `0`. -/
theorem river_variance_noTies_full (U winCards : Finset Card)
    (hU : U.card = 44) (hwin : winCards ⊆ U) :
    Var[sampleMean (riverReturn U 44 winCards ∅); riverMeasure U 44] = 0 := by
  rw [river_variance_noTies U winCards hU hwin (by omega) le_rfl]; norm_num

/-- Mean return under the practical muck-and-burn bound `1 ≤ n ≤ 44 - (2m + 3)`. -/
theorem river_mean_noTies_muck_burn (U winCards : Finset Card) {n m : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn1 : 1 ≤ n) (hm : n ≤ 44 - (2 * m + 3)) :
    (riverMeasure U n)[sampleMean (riverReturn U n winCards ∅)] = (winCards.card : ℝ) / 44 :=
  river_mean_noTies U winCards hU hwin hn1 (by omega)

/-- Variance under the practical muck-and-burn bound `1 ≤ n ≤ 44 - (2m + 3)`. -/
theorem river_variance_noTies_muck_burn (U winCards : Finset Card) {n m : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn1 : 1 ≤ n) (hm : n ≤ 44 - (2 * m + 3)) :
    Var[sampleMean (riverReturn U n winCards ∅); riverMeasure U n] =
      (1 / (n : ℝ)) * ((winCards.card : ℝ) / 44) * (1 - (winCards.card : ℝ) / 44) *
        (1 - ((n : ℝ) - 1) / 43) :=
  river_variance_noTies U winCards hU hwin hn1 (by omega)

end HypergeometricNoTies

section MarginalMomentsAndWithTies

private def oneCoordFiberEquiv {U : Finset Card} {n : ℕ} (i : Fin n) (u : U) :
    {ω : RiverSample U n // ω.1 i = u} ≃ ({j : Fin n // j ≠ i} ↪ {w : U // w ≠ u}) where
  toFun ω :=
    ⟨fun j ↦ ⟨ω.1.1 j.1, fun h ↦ j.2 (ω.1.2 (h.trans ω.2.symm))⟩,
      fun _ _ h ↦ Subtype.ext (ω.1.2 (Subtype.mk.inj h))⟩
  invFun e := by
    classical
    let f : Fin n → U := fun j ↦ if hj : j = i then u else (e ⟨j, hj⟩).1
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hij
      by_cases h₁ : j₁ = i <;> by_cases h₂ : j₂ = i
      · exact h₁.trans h₂.symm
      · simp only [f, dite_eq_left h₁, dite_eq_right h₂] at hij
        exact False.elim ((e ⟨j₂, h₂⟩).2 hij.symm)
      · simp only [f, dite_eq_right h₁, dite_eq_left h₂] at hij
        exact False.elim ((e ⟨j₁, h₁⟩).2 hij)
      · simp only [f, dite_eq_right h₁, dite_eq_right h₂] at hij
        exact congrArg Subtype.val (e.injective (Subtype.ext hij))
    exact ⟨⟨f, hf_inj⟩, by simp [f]⟩
  left_inv ω := by
    classical
    refine Subtype.ext (Subtype.ext (funext fun j ↦ Subtype.ext ?_))
    dsimp only
    by_cases hj : j = i
    · subst hj; simp [ω.2]
    · simp [hj]; rfl
  right_inv e := by
    classical
    refine DFunLike.ext _ _ fun ⟨j, hj⟩ ↦ Subtype.ext (by simp [hj])

private lemma card_oneCoordFiber {U : Finset Card} {n : ℕ} (i : Fin n) (u : U) :
    Fintype.card {ω : RiverSample U n // ω.1 i = u} = (U.card - 1).descFactorial (n - 1) := by
  rw [Fintype.card_congr (oneCoordFiberEquiv i u), Fintype.card_embedding_eq,
    Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_unique, Fintype.card_unique]

private def twoCoordFiberEquiv {U : Finset Card} {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {u v : U} (huv : u ≠ v) :
    {ω : RiverSample U n // ω.1 i = u ∧ ω.1 j = v} ≃
      ({k : Fin n // k ≠ i ∧ k ≠ j} ↪ {w : U // w ≠ u ∧ w ≠ v}) where
  toFun ω :=
    ⟨fun k ↦ ⟨ω.1.1 k.1,
        ⟨fun h ↦ k.2.1 (ω.1.2 (h.trans ω.2.1.symm)),
         fun h ↦ k.2.2 (ω.1.2 (h.trans ω.2.2.symm))⟩⟩,
      fun _ _ h ↦ Subtype.ext (ω.1.2 (Subtype.mk.inj h))⟩
  invFun e := by
    classical
    let f : Fin n → U := fun k ↦
      if hk : k = i then u else if hk' : k = j then v else (e ⟨k, hk, hk'⟩).1
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      by_cases h1i : k₁ = i <;> by_cases h2i : k₂ = i
      · exact h1i.trans h2i.symm
      · by_cases h2j : k₂ = j
        · simp only [f, dite_eq_left h1i, dite_eq_right h2i, dite_eq_left h2j] at heq
          exact False.elim (huv heq)
        · simp only [f, dite_eq_left h1i, dite_eq_right h2i, dite_eq_right h2j] at heq
          exact False.elim ((e ⟨k₂, h2i, h2j⟩).2.1 heq.symm)
      · by_cases h1j : k₁ = j
        · simp only [f, dite_eq_right h1i, dite_eq_left h1j, dite_eq_left h2i] at heq
          exact False.elim (huv heq.symm)
        · simp only [f, dite_eq_right h1i, dite_eq_right h1j, dite_eq_left h2i] at heq
          exact False.elim ((e ⟨k₁, h1i, h1j⟩).2.1 heq)
      · by_cases h1j : k₁ = j <;> by_cases h2j : k₂ = j
        · exact h1j.trans h2j.symm
        · simp only [f, dite_eq_right h1i, dite_eq_left h1j, dite_eq_right h2i,
            dite_eq_right h2j] at heq
          exact False.elim ((e ⟨k₂, h2i, h2j⟩).2.2 heq.symm)
        · simp only [f, dite_eq_right h1i, dite_eq_right h1j, dite_eq_right h2i,
            dite_eq_left h2j] at heq
          exact False.elim ((e ⟨k₁, h1i, h1j⟩).2.2 heq)
        · simp only [f, dite_eq_right h1i, dite_eq_right h1j, dite_eq_right h2i,
            dite_eq_right h2j] at heq
          exact congrArg Subtype.val (e.injective (Subtype.ext heq))
    exact ⟨⟨f, hf_inj⟩, by simp [f], by simp [f, hij.symm]⟩
  left_inv ω := by
    classical
    refine Subtype.ext (Subtype.ext (funext fun k ↦ Subtype.ext ?_))
    dsimp only
    by_cases hki : k = i
    · subst hki; simp [ω.2.1]
    · by_cases hkj : k = j
      · subst hkj; simp [ω.2.2, hki]
      · simp [hki, hkj]; rfl
  right_inv e := by
    classical
    refine DFunLike.ext _ _ fun ⟨k, hki, hkj⟩ ↦ Subtype.ext (by simp [hki, hkj])

private lemma card_twoCoordFiber {U : Finset Card} {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {u v : U} (huv : u ≠ v) :
    Fintype.card {ω : RiverSample U n // ω.1 i = u ∧ ω.1 j = v} =
      (U.card - 2).descFactorial (n - 2) := by
  rw [Fintype.card_congr (twoCoordFiberEquiv hij huv), Fintype.card_embedding_eq]
  have hsub₁ : Fintype.card {k : Fin n // k ≠ i ∧ k ≠ j} = n - 2 := by
    let e : {k : Fin n // k ≠ i ∧ k ≠ j} ≃ {k : Fin n // k ∉ ({i, j} : Finset (Fin n))} :=
      { toFun := fun ⟨k, hk⟩ ↦ ⟨k, by simp [hk.1, hk.2]⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨k, by simp_all⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
      Finset.card_pair hij]
  have hsub₂ : Fintype.card {w : U // w ≠ u ∧ w ≠ v} = U.card - 2 := by
    let e : {w : U // w ≠ u ∧ w ≠ v} ≃ {w : U // w ∉ ({u, v} : Finset U)} :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w, by simp [hw.1, hw.2]⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w, by simp_all⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      Finset.card_pair huv]
  rw [hsub₁, hsub₂]

/-- Marginal expectation of any function of a single river card drawn without replacement from
`U`. -/
theorem integral_riverMeasure_coord {U : Finset Card} {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ U.card)
    (i : Fin n) (g : Card → ℝ) :
    ∫ ω : RiverSample U n, g (ω.1 i : Card) ∂(riverMeasure U n) =
      (∑ c ∈ U, g c) / (U.card : ℝ) := by
  rw [integral_riverMeasure hn, smul_eq_mul]
  have hsum : (∑ ω : RiverSample U n, g (ω.1 i : Card)) =
      ∑ u : U, ((U.card - 1).descFactorial (n - 1) : ℝ) * g (u : Card) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (RiverSample U n)) (fun ω ↦ ω.1 i)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hconst : ∑ ω ∈ Finset.univ.filter (fun ω : RiverSample U n ↦ ω.1 i = u),
        g (ω.1 i : Card) =
        ∑ _ω ∈ Finset.univ.filter (fun ω : RiverSample U n ↦ ω.1 i = u), g (u : Card) :=
      Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]
    rw [hconst, Finset.sum_const, ← Fintype.card_subtype, card_oneCoordFiber i u, nsmul_eq_mul]
  rw [hsum, ← Finset.mul_sum, Finset.sum_coe_sort U g]
  have hU_pos : 0 < U.card := Nat.lt_of_lt_of_le hn1 hn
  have hdesc_eq : U.card * (U.card - 1).descFactorial (n - 1) = U.card.descFactorial n := by
    have h := (Nat.succ_descFactorial_succ (U.card - 1) (n - 1)).symm
    rwa [Nat.sub_add_cancel hU_pos, Nat.sub_add_cancel hn1] at h
  have hdesc_ne : (U.card.descFactorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  have hU_ne : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU_pos.ne'
  have hdesc_real : (U.card : ℝ) * ((U.card - 1).descFactorial (n - 1) : ℝ) =
      (U.card.descFactorial n : ℝ) := by exact_mod_cast hdesc_eq
  field_simp
  linear_combination (∑ c ∈ U, g c) * hdesc_real

/-- Joint expectation of any function of two distinct river cards drawn without replacement from
`U`. -/
theorem integral_riverMeasure_two_coords {U : Finset Card} {n : ℕ} (hn2 : 2 ≤ n)
    (hn : n ≤ U.card) {i j : Fin n} (hij : i ≠ j) (h : Card → Card → ℝ) :
    ∫ ω : RiverSample U n, h (ω.1 i : Card) (ω.1 j : Card) ∂(riverMeasure U n) =
      (∑ c₁ ∈ U, ∑ c₂ ∈ U.erase c₁, h c₁ c₂) / ((U.card : ℝ) * ((U.card : ℝ) - 1)) := by
  classical
  rw [integral_riverMeasure hn, smul_eq_mul]
  let φ : RiverSample U n → {p : U × U // p.1 ≠ p.2} :=
    fun ω ↦ ⟨(ω.1 i, ω.1 j), fun heq ↦ hij (ω.2 heq)⟩
  have hsum : (∑ ω : RiverSample U n, h (ω.1 i : Card) (ω.1 j : Card)) =
      ((U.card - 2).descFactorial (n - 2) : ℝ) *
        ∑ p : {p : U × U // p.1 ≠ p.2}, h (p.1.1 : Card) (p.1.2 : Card) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (RiverSample U n)) φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨⟨u, v⟩, huv⟩ _ ↦ ?_
    have hconst : ∑ ω ∈ Finset.univ.filter (fun ω : RiverSample U n ↦ φ ω = ⟨(u, v), huv⟩),
        h (ω.1 i : Card) (ω.1 j : Card) =
        ∑ _ω ∈ Finset.univ.filter (fun ω : RiverSample U n ↦ φ ω = ⟨(u, v), huv⟩),
          h (u : Card) (v : Card) :=
      Finset.sum_congr rfl fun ω hω ↦ by
        have hφ : (ω.1 i, ω.1 j) = (u, v) := congrArg Subtype.val (Finset.mem_filter.mp hω).2
        rcases Prod.mk.inj hφ with ⟨h1, h2⟩
        rw [h1, h2]
    have hfilt_card :
        (Finset.univ.filter (fun ω : RiverSample U n ↦ φ ω = ⟨(u, v), huv⟩)).card =
          Fintype.card {ω : RiverSample U n // ω.1 i = u ∧ ω.1 j = v} := by
      rw [Fintype.card_subtype]
      congr 1; ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, Subtype.mk.injEq,
        Prod.mk.injEq]
    rw [hconst, Finset.sum_const, hfilt_card, card_twoCoordFiber hij huv, nsmul_eq_mul]
  have hsum_pair :
      (∑ p : {p : U × U // p.1 ≠ p.2}, h (p.1.1 : Card) (p.1.2 : Card)) =
        ∑ c₁ ∈ U, ∑ c₂ ∈ U.erase c₁, h c₁ c₂ := by
    let e : {p : U × U // p.1 ≠ p.2} ≃ (u : U) × {v : U // v ≠ u} :=
      { toFun := fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨u, ⟨v, huv.symm⟩⟩
        invFun := fun ⟨u, ⟨v, hvu⟩⟩ ↦ ⟨(u, v), hvu.symm⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.sum_equiv e (fun p ↦ h (p.1.1 : Card) (p.1.2 : Card))
        (fun q ↦ h (q.1 : Card) (q.2.1 : Card)) (fun ⟨⟨_, _⟩, _⟩ ↦ rfl),
      Fintype.sum_sigma, ← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_bij (fun v _ ↦ (v : Card)) ?_ ?_ ?_ ?_
    · intro ⟨v, hvu⟩ _
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hvu (Subtype.ext heq), v.2⟩
    · intro ⟨v₁, _⟩ _ ⟨v₂, _⟩ _ heq
      exact Subtype.ext (Subtype.ext heq)
    · intro c₂ hc₂
      rcases Finset.mem_erase.mp hc₂ with ⟨hne, hcU⟩
      exact ⟨⟨⟨c₂, hcU⟩, fun heq ↦ hne (congrArg Subtype.val heq)⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum, hsum_pair]
  have hU2 : 2 ≤ U.card := hn2.trans hn
  have hdesc₁ := (Nat.succ_descFactorial_succ (U.card - 1) (n - 1)).symm
  have hdesc₂ := (Nat.succ_descFactorial_succ (U.card - 2) (n - 2)).symm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ U.card),
    Nat.sub_add_cancel (by omega : 1 ≤ n)] at hdesc₁
  have hU1_sub : U.card - 2 + 1 = U.card - 1 := by omega
  have hn1_sub : n - 2 + 1 = n - 1 := by omega
  rw [hU1_sub, hn1_sub] at hdesc₂
  have hdesc_real : (U.card : ℝ) * ((U.card : ℝ) - 1) *
      ((U.card - 2).descFactorial (n - 2) : ℝ) = (U.card.descFactorial n : ℝ) := by
    have hU1 : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hnat : U.card * (U.card - 1) * (U.card - 2).descFactorial (n - 2) =
        U.card.descFactorial n := by
      calc
        U.card * (U.card - 1) * (U.card - 2).descFactorial (n - 2)
          = U.card * ((U.card - 1) * (U.card - 2).descFactorial (n - 2)) := by ring
        _ = U.card * (U.card - 1).descFactorial (n - 1) := by rw [← hdesc₂]
        _ = U.card.descFactorial n := hdesc₁
    rw [← hU1]
    exact_mod_cast hnat
  have hdesc_ne : (U.card.descFactorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  have hU_ne : (U.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
    exact this.ne'
  have hU1_ne : (U.card : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 1 < U.card)
    linarith
  field_simp
  linear_combination (∑ c₁ ∈ U, ∑ c₂ ∈ U.erase c₁, h c₁ c₂) * hdesc_real

private lemma sum_riverPayoff {U winCards tiesCards : Finset Card}
    (hdisj : Disjoint winCards tiesCards) (hwin : winCards ⊆ U) (hties : tiesCards ⊆ U) :
    (∑ c ∈ U, riverPayoff winCards tiesCards c) =
      (winCards.card : ℝ) + (1 / 2 : ℝ) * (tiesCards.card : ℝ) := by
  have hsplit : ∀ c ∈ U, riverPayoff winCards tiesCards c =
      (if c ∈ winCards then (1 : ℝ) else 0) + (if c ∈ tiesCards then (1 / 2 : ℝ) else 0) := by
    intro c _
    simp only [riverPayoff_apply]
    by_cases hw : c ∈ winCards
    · simp [hw, Finset.disjoint_left.mp hdisj hw]
    · simp [hw]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr hwin, Finset.inter_eq_right.mpr hties]
  simp [mul_comm]

private lemma sum_riverPayoff_sq {U winCards tiesCards : Finset Card}
    (hdisj : Disjoint winCards tiesCards) (hwin : winCards ⊆ U) (hties : tiesCards ⊆ U) :
    (∑ c ∈ U, (riverPayoff winCards tiesCards c) ^ 2) =
      (winCards.card : ℝ) + (1 / 4 : ℝ) * (tiesCards.card : ℝ) := by
  have hsplit : ∀ c ∈ U, (riverPayoff winCards tiesCards c) ^ 2 =
      (if c ∈ winCards then (1 : ℝ) else 0) + (if c ∈ tiesCards then (1 / 4 : ℝ) else 0) := by
    intro c _
    simp only [riverPayoff_apply]
    by_cases hw : c ∈ winCards
    · simp [hw, Finset.disjoint_left.mp hdisj hw]
    · by_cases ht : c ∈ tiesCards
      · simp [hw, ht]; norm_num
      · simp [hw, ht]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr hwin, Finset.inter_eq_right.mpr hties]
  simp [mul_comm]

private lemma sum_erase_riverPayoff_mul {U winCards tiesCards : Finset Card}
    (hdisj : Disjoint winCards tiesCards) (hwin : winCards ⊆ U) (hties : tiesCards ⊆ U) :
    (∑ c₁ ∈ U, ∑ c₂ ∈ U.erase c₁,
        riverPayoff winCards tiesCards c₁ * riverPayoff winCards tiesCards c₂) =
      (winCards.card : ℝ) * ((winCards.card : ℝ) - 1) +
        (1 / 2 : ℝ) * (2 * (winCards.card : ℝ) * (tiesCards.card : ℝ)) +
        (1 / 4 : ℝ) * ((tiesCards.card : ℝ) * ((tiesCards.card : ℝ) - 1)) := by
  have hinner : ∀ c₁ ∈ U,
      (∑ c₂ ∈ U.erase c₁,
          riverPayoff winCards tiesCards c₁ * riverPayoff winCards tiesCards c₂) =
        riverPayoff winCards tiesCards c₁ *
          ((∑ c₂ ∈ U, riverPayoff winCards tiesCards c₂) - riverPayoff winCards tiesCards c₁) :=
    fun c₁ hc₁ ↦ by rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hc₁]
  rw [Finset.sum_congr rfl hinner]
  have hsum : (∑ c₁ ∈ U, riverPayoff winCards tiesCards c₁ *
      ((∑ c₂ ∈ U, riverPayoff winCards tiesCards c₂) - riverPayoff winCards tiesCards c₁)) =
      (∑ c ∈ U, riverPayoff winCards tiesCards c) ^ 2 -
        ∑ c ∈ U, (riverPayoff winCards tiesCards c) ^ 2 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  rw [hsum, sum_riverPayoff hdisj hwin hties, sum_riverPayoff_sq hdisj hwin hties]
  ring

/-- Single-run expected payoff with `o` outs and `t` ties among `44` unseen cards. -/
theorem river_integral_coord (U winCards tiesCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hdisj : Disjoint winCards tiesCards) (hsub : winCards ∪ tiesCards ⊆ U)
    (hn1 : 1 ≤ n) (hn44 : n ≤ 44) (i : Fin n) :
    (riverMeasure U n)[riverReturn U n winCards tiesCards i] =
      ((winCards.card : ℝ) + (1 / 2 : ℝ) * (tiesCards.card : ℝ)) / 44 := by
  have ⟨hwin, hties⟩ := Finset.union_subset_iff.mp hsub
  simp_rw [riverReturn_apply]
  rw [integral_riverMeasure_coord hn1 (hU ▸ hn44) i (riverPayoff winCards tiesCards),
    sum_riverPayoff hdisj hwin hties, hU]
  norm_num

/-- Single-run variance with `o` outs and `t` ties among `44` unseen cards. -/
theorem river_variance_coord (U winCards tiesCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hdisj : Disjoint winCards tiesCards) (hsub : winCards ∪ tiesCards ⊆ U)
    (hn1 : 1 ≤ n) (hn44 : n ≤ 44) (i : Fin n) :
    Var[riverReturn U n winCards tiesCards i; riverMeasure U n] =
      ((winCards.card : ℝ) + (1 / 4 : ℝ) * (tiesCards.card : ℝ)) / 44 -
        (((winCards.card : ℝ) + (1 / 2 : ℝ) * (tiesCards.card : ℝ)) / 44) ^ 2 := by
  have : IsProbabilityMeasure (riverMeasure U n) := isProbabilityMeasure_riverMeasure (hU ▸ hn44)
  have ⟨hwin, hties⟩ := Finset.union_subset_iff.mp hsub
  rw [variance_eq_sub (memLp_riverMeasure _ 2)]
  have hsq :
      ∫ ω : RiverSample U n, (riverReturn U n winCards tiesCards i ^ 2) ω ∂(riverMeasure U n) =
        ((winCards.card : ℝ) + (1 / 4 : ℝ) * (tiesCards.card : ℝ)) / 44 := by
    simp_rw [Pi.pow_apply, riverReturn_apply]
    rw [integral_riverMeasure_coord hn1 (hU ▸ hn44) i
      (fun c ↦ (riverPayoff winCards tiesCards c) ^ 2), sum_riverPayoff_sq hdisj hwin hties, hU]
    norm_num
  rw [hsq, river_integral_coord U winCards tiesCards hU hdisj hsub hn1 hn44 i]

/-- Pairwise covariance between distinct runs with `o` outs and `t` ties among `44` unseen
cards. -/
theorem river_covariance_withTies (U winCards tiesCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hdisj : Disjoint winCards tiesCards) (hsub : winCards ∪ tiesCards ⊆ U)
    (hn2 : 2 ≤ n) (hn44 : n ≤ 44) {i j : Fin n} (hij : i ≠ j) :
    cov[riverReturn U n winCards tiesCards i, riverReturn U n winCards tiesCards j;
        riverMeasure U n] =
      ((winCards.card : ℝ) * ((winCards.card : ℝ) - 1) +
          (1 / 2 : ℝ) * (2 * (winCards.card : ℝ) * (tiesCards.card : ℝ)) +
          (1 / 4 : ℝ) * ((tiesCards.card : ℝ) * ((tiesCards.card : ℝ) - 1))) / (44 * 43) -
        (((winCards.card : ℝ) + (1 / 2 : ℝ) * (tiesCards.card : ℝ)) / 44) ^ 2 := by
  have : IsProbabilityMeasure (riverMeasure U n) := isProbabilityMeasure_riverMeasure (hU ▸ hn44)
  have ⟨hwin, hties⟩ := Finset.union_subset_iff.mp hsub
  rw [covariance_eq_sub (memLp_riverMeasure _ 2) (memLp_riverMeasure _ 2)]
  have hprod : ∫ ω : RiverSample U n,
      (riverReturn U n winCards tiesCards i * riverReturn U n winCards tiesCards j) ω
        ∂(riverMeasure U n) =
      ((winCards.card : ℝ) * ((winCards.card : ℝ) - 1) +
          (1 / 2 : ℝ) * (2 * (winCards.card : ℝ) * (tiesCards.card : ℝ)) +
          (1 / 4 : ℝ) * ((tiesCards.card : ℝ) * ((tiesCards.card : ℝ) - 1))) / (44 * 43) := by
    simp_rw [Pi.mul_apply, riverReturn_apply]
    rw [integral_riverMeasure_two_coords hn2 (hU ▸ hn44) hij
      (fun c₁ c₂ ↦ riverPayoff winCards tiesCards c₁ * riverPayoff winCards tiesCards c₂),
      sum_erase_riverPayoff_mul hdisj hwin hties, hU]
    norm_num
  rw [hprod, river_integral_coord U winCards tiesCards hU hdisj hsub (by omega) hn44 i,
    river_integral_coord U winCards tiesCards hU hdisj hsub (by omega) hn44 j, sq]

/-- Exact covariance-to-variance relation `Cov(R_1, R_2) = -Var(R_1) / 43` in the 1-card-to-come
model with arbitrary outs and ties. -/
theorem river_covariance_eq_neg_var_div (U winCards tiesCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hdisj : Disjoint winCards tiesCards) (hsub : winCards ∪ tiesCards ⊆ U)
    (hn2 : 2 ≤ n) (hn44 : n ≤ 44) :
    cov[riverReturn U n winCards tiesCards ⟨0, by omega⟩,
        riverReturn U n winCards tiesCards ⟨1, by omega⟩; riverMeasure U n] =
      -Var[riverReturn U n winCards tiesCards ⟨0, by omega⟩; riverMeasure U n] / 43 := by
  rw [river_covariance_withTies U winCards tiesCards hU hdisj hsub hn2 hn44 (by simp),
    river_variance_coord U winCards tiesCards hU hdisj hsub (by omega) hn44 ⟨0, by omega⟩]
  ring

/-- Pairwise covariance between distinct river runs is always nonpositive. -/
theorem river_covariance_nonpos (U winCards tiesCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hdisj : Disjoint winCards tiesCards) (hsub : winCards ∪ tiesCards ⊆ U)
    (hn2 : 2 ≤ n) (hn44 : n ≤ 44) :
    cov[riverReturn U n winCards tiesCards ⟨0, by omega⟩,
        riverReturn U n winCards tiesCards ⟨1, by omega⟩; riverMeasure U n] ≤ 0 := by
  rw [river_covariance_eq_neg_var_div U winCards tiesCards hU hdisj hsub hn2 hn44]
  have hvar : 0 ≤ Var[riverReturn U n winCards tiesCards ⟨0, by omega⟩; riverMeasure U n] :=
    variance_nonneg _ _
  linarith

/-- Mean return with `o` outs and `t` ties (`\eqref{mean-outs/ties}`), via exchangeability. -/
theorem river_mean_withTies (U winCards tiesCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hdisj : Disjoint winCards tiesCards) (hsub : winCards ∪ tiesCards ⊆ U)
    (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    (riverMeasure U n)[sampleMean (riverReturn U n winCards tiesCards)] =
      ((winCards.card : ℝ) + (1 / 2 : ℝ) * (tiesCards.card : ℝ)) / 44 := by
  rw [exchangeable_integral_sampleMean hn1 (isExchangeable_riverReturn U n winCards tiesCards)
      (integrable_riverMeasure U n _),
    river_integral_coord U winCards tiesCards hU hdisj hsub hn1 hn44 ⟨0, by omega⟩]

/-- Variance of the sample mean with `o` outs and `t` ties (`\eqref{var-outs/ties}`), via
exchangeability. -/
theorem river_variance_withTies (U winCards tiesCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hdisj : Disjoint winCards tiesCards) (hsub : winCards ∪ tiesCards ⊆ U)
    (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    Var[sampleMean (riverReturn U n winCards tiesCards); riverMeasure U n] =
      (1 / (n : ℝ)) * (((winCards.card : ℝ) + (1 / 4 : ℝ) * (tiesCards.card : ℝ)) / 44 -
          (((winCards.card : ℝ) + (1 / 2 : ℝ) * (tiesCards.card : ℝ)) / 44) ^ 2) +
        (1 - 1 / (n : ℝ)) *
          (((winCards.card : ℝ) * ((winCards.card : ℝ) - 1) +
              (1 / 2 : ℝ) * (2 * (winCards.card : ℝ) * (tiesCards.card : ℝ)) +
              (1 / 4 : ℝ) * ((tiesCards.card : ℝ) * ((tiesCards.card : ℝ) - 1))) / (44 * 43) -
            (((winCards.card : ℝ) + (1 / 2 : ℝ) * (tiesCards.card : ℝ)) / 44) ^ 2) := by
  have : IsProbabilityMeasure (riverMeasure U n) := isProbabilityMeasure_riverMeasure (hU ▸ hn44)
  let c : ℝ :=
    ((winCards.card : ℝ) * ((winCards.card : ℝ) - 1) +
        (1 / 2 : ℝ) * (2 * (winCards.card : ℝ) * (tiesCards.card : ℝ)) +
        (1 / 4 : ℝ) * ((tiesCards.card : ℝ) * ((tiesCards.card : ℝ) - 1))) / (44 * 43) -
      (((winCards.card : ℝ) + (1 / 2 : ℝ) * (tiesCards.card : ℝ)) / 44) ^ 2
  have hc : ∀ h2 : 2 ≤ n, c =
      cov[riverReturn U n winCards tiesCards ⟨0, by omega⟩,
        riverReturn U n winCards tiesCards ⟨1, by omega⟩; riverMeasure U n] :=
    fun h2 ↦ (river_covariance_withTies U winCards tiesCards hU hdisj hsub h2 hn44 (by simp)).symm
  rw [exchangeable_variance_sampleMean_of_one_le hn1
      (isExchangeable_riverReturn U n winCards tiesCards) (memLp_riverMeasure _ 2) c hc,
    river_variance_coord U winCards tiesCards hU hdisj hsub hn1 hn44 ⟨0, by omega⟩]
  simp only [c, div_eq_mul_inv, mul_comm]; ring

/-- Agreement of the hypergeometric mean (`\eqref{hypergeo-1}`) with the `tiesCards = ∅`
specialization of the general exchangeable mean (`\eqref{mean-outs/ties}`). -/
theorem river_mean_noTies_eq_exchangeable (U winCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    (riverMeasure U n)[sampleMean (riverReturn U n winCards ∅)] =
      (riverMeasure U n)[riverReturn U n winCards ∅ ⟨0, by omega⟩] := by
  rw [river_mean_noTies U winCards hU hwin hn1 hn44,
    river_integral_coord U winCards ∅ hU (Finset.disjoint_empty_right winCards)
      (by simpa using hwin) hn1 hn44 ⟨0, by omega⟩]
  simp

/-- Agreement of the hypergeometric variance (`\eqref{hypergeo-2}`) with the `tiesCards = ∅`
specialization of `exchangeable_variance_sampleMean`. -/
theorem river_variance_noTies_eq_exchangeable (U winCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn2 : 2 ≤ n) (hn44 : n ≤ 44) :
    Var[riverReturn U n winCards ∅ ⟨0, by omega⟩; riverMeasure U n] / (n : ℝ) +
        (1 - 1 / (n : ℝ)) *
          cov[riverReturn U n winCards ∅ ⟨0, by omega⟩,
            riverReturn U n winCards ∅ ⟨1, by omega⟩; riverMeasure U n] =
      (1 / (n : ℝ)) * ((winCards.card : ℝ) / 44) * (1 - (winCards.card : ℝ) / 44) *
        (1 - ((n : ℝ) - 1) / 43) := by
  have : IsProbabilityMeasure (riverMeasure U n) := isProbabilityMeasure_riverMeasure (hU ▸ hn44)
  rw [← exchangeable_variance_sampleMean hn2 (isExchangeable_riverReturn U n winCards ∅)
      (memLp_riverMeasure _ 2),
    river_variance_noTies U winCards hU hwin (by omega) hn44]

/-- Pairwise covariance in the no-ties case equals `-((o/44)(1 - o/44)) / 43`. -/
theorem river_cov_noTies (U winCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn2 : 2 ≤ n) (hn44 : n ≤ 44) :
    cov[riverReturn U n winCards ∅ ⟨0, by omega⟩,
        riverReturn U n winCards ∅ ⟨1, by omega⟩; riverMeasure U n] =
      -((winCards.card : ℝ) / 44) * (1 - (winCards.card : ℝ) / 44) / 43 := by
  have hsub : winCards ∪ ∅ ⊆ U := by simpa using hwin
  rw [river_covariance_eq_neg_var_div U winCards ∅ hU (Finset.disjoint_empty_right winCards)
      hsub hn2 hn44,
    river_variance_coord U winCards ∅ hU (Finset.disjoint_empty_right winCards)
      hsub (by omega) hn44 ⟨0, by omega⟩]
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
  ring

/-- Pairwise covariance in the no-ties case is nonpositive. -/
theorem river_cov_noTies_nonpos (U winCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn2 : 2 ≤ n) (hn44 : n ≤ 44) :
    cov[riverReturn U n winCards ∅ ⟨0, by omega⟩,
        riverReturn U n winCards ∅ ⟨1, by omega⟩; riverMeasure U n] ≤ 0 :=
  river_covariance_nonpos U winCards ∅ hU (Finset.disjoint_empty_right winCards)
    (by simpa using hwin) hn2 hn44

/-- Pairwise covariance in the no-ties case is strictly negative whenever `0 < o < 44`. -/
theorem river_cov_noTies_neg (U winCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn2 : 2 ≤ n) (hn44 : n ≤ 44)
    (ho0 : 0 < winCards.card) (ho44 : winCards.card < 44) :
    cov[riverReturn U n winCards ∅ ⟨0, by omega⟩,
        riverReturn U n winCards ∅ ⟨1, by omega⟩; riverMeasure U n] < 0 := by
  rw [river_cov_noTies U winCards hU hwin hn2 hn44]
  have hpos1 : (0 : ℝ) < (winCards.card : ℝ) / 44 := by
    have : (0 : ℝ) < (winCards.card : ℝ) := by exact_mod_cast ho0
    linarith
  have hpos2 : (0 : ℝ) < 1 - (winCards.card : ℝ) / 44 := by
    have : (winCards.card : ℝ) < 44 := by exact_mod_cast ho44
    linarith
  have hnum : 0 < ((winCards.card : ℝ) / 44) * (1 - (winCards.card : ℝ) / 44) :=
    mul_pos hpos1 hpos2
  linarith

/-- Running it `n ≥ 2` times strictly reduces variance below `Var(R_1) / n` whenever
`0 < o < 44`. -/
theorem river_variance_noTies_lt (U winCards : Finset Card) {n : ℕ}
    (hU : U.card = 44) (hwin : winCards ⊆ U) (hn2 : 2 ≤ n) (hn44 : n ≤ 44)
    (ho0 : 0 < winCards.card) (ho44 : winCards.card < 44) :
    Var[sampleMean (riverReturn U n winCards ∅); riverMeasure U n] <
      Var[riverReturn U n winCards ∅ ⟨0, by omega⟩; riverMeasure U n] / (n : ℝ) := by
  have : IsProbabilityMeasure (riverMeasure U n) := isProbabilityMeasure_riverMeasure (hU ▸ hn44)
  exact exchangeable_variance_sampleMean_lt hn2 (isExchangeable_riverReturn U n winCards ∅)
    (memLp_riverMeasure _ 2) (river_cov_noTies_neg U winCards hU hwin hn2 hn44 ho0 ho44)

end MarginalMomentsAndWithTies

end Papers.arxiv_2409_03607
