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

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2409_03607.ExchangeabilityVariance
public import Papers.arxiv_2409_03607.PokerHands

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# General $n$-Play Video Poker Probability Model

This module formalizes the two-stage probability space of $n$-play video poker from Section 3 of
Stewart N. Ethier, "Variance reduction in Texas hold'em and in video poker" (`arXiv:2409.03607`),
under standard Lean axioms.

## Main declarations

- `initialHands`, `holdChoices`, `remainingDeck`, `drawCandidates`, `validDraws`: exact 5-card
  deal space (`2,598,960` hands), `2^5 = 32` holds, `47`-card remaining deck, and draw completions.
- `VideoPokerOmega`, `videoPokerPMF`, `videoPokerMeasure`: two-stage uniform deal and
  conditionally i.i.d. uniform draw probability measure.
- `vpReturn`, `dealSigma`, `classSigma`, `handEquivSetoid`, `deucesWildHandEquivSetoid`:
  single-play returns and conditioning σ-algebras for the raw dealt hand and equivalence class.
- `videoPoker_isExchangeable`, `videoPoker_isCondIID_dealSigma`,
  `videoPoker_isCondIID_classSigma`, `videoPoker_vDeal_classSigma_eq_dealSigma`,
  `videoPoker_vDraw_classSigma_eq_dealSigma`, `videoPoker_isCondIID_handEquiv`,
  `videoPoker_isCondIID_deucesWild`, specializations of `(16)` and `(18)–(24)`, and
  `videoPoker_nonvacuity`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_03607

open MeasureTheory ProbabilityTheory Finset
open scoped MeasureTheory ProbabilityTheory ENNReal

section Combinatorics

/-- The finite set of all `2,598,960` 5-card initial hands from the standard 52-card deck. -/
def initialHands : Finset (Finset Card) := standardDeck.powersetCard 5

lemma initialHands_def : initialHands = standardDeck.powersetCard 5 := by
  unfold initialHands; rfl

@[simp]
lemma mem_initialHands {h₀ : Finset Card} : h₀ ∈ initialHands ↔ h₀.card = 5 := by
  rw [initialHands, Finset.mem_powersetCard]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.subset_univ h₀, h⟩⟩

theorem initialHands_card : initialHands.card = 2598960 := card_five_card_hands

theorem initialHands_nonempty : initialHands.Nonempty := by
  rw [← Finset.card_pos, initialHands_card]; decide

/-- The `2^5 = 32` hold choices available for an initial 5-card hand `h₀`. -/
def holdChoices (h₀ : Finset Card) : Finset (Finset Card) := h₀.powerset

lemma holdChoices_def (h₀ : Finset Card) : holdChoices h₀ = h₀.powerset := by
  unfold holdChoices; rfl

@[simp]
lemma mem_holdChoices {h₀ hold : Finset Card} : hold ∈ holdChoices h₀ ↔ hold ⊆ h₀ :=
  Finset.mem_powerset

theorem holdChoices_card {h₀ : Finset Card} (hh₀ : h₀ ∈ initialHands) :
    (holdChoices h₀).card = 32 := by
  rw [holdChoices, Finset.card_powerset, mem_initialHands.mp hh₀]; decide

/-- The 47 cards remaining in the deck after dealing the 5-card initial hand `h₀`. -/
def remainingDeck (h₀ : Finset Card) : Finset Card := standardDeck \ h₀

lemma remainingDeck_def (h₀ : Finset Card) : remainingDeck h₀ = standardDeck \ h₀ := by
  unfold remainingDeck; rfl

@[simp]
lemma mem_remainingDeck {h₀ : Finset Card} {c : Card} : c ∈ remainingDeck h₀ ↔ c ∉ h₀ := by
  rw [remainingDeck, Finset.mem_sdiff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ c, h⟩⟩

theorem remainingDeck_card {h₀ : Finset Card} (hh₀ : h₀ ∈ initialHands) :
    (remainingDeck h₀).card = 47 := by
  rw [remainingDeck, Finset.card_sdiff_of_subset (t := standardDeck) (Finset.subset_univ h₀),
    standardDeck_card, mem_initialHands.mp hh₀]

/-- All `(5 - hold.card)`-card draw completions drawn from the remaining 47 cards. -/
def drawCandidates (h₀ hold : Finset Card) : Finset (Finset Card) :=
  (remainingDeck h₀).powersetCard (5 - hold.card)

lemma drawCandidates_def (h₀ hold : Finset Card) :
    drawCandidates h₀ hold = (remainingDeck h₀).powersetCard (5 - hold.card) := by
  unfold drawCandidates; rfl

@[simp]
lemma mem_drawCandidates {h₀ hold d : Finset Card} :
    d ∈ drawCandidates h₀ hold ↔ Disjoint d h₀ ∧ d.card = 5 - hold.card := by
  simp only [drawCandidates, Finset.mem_powersetCard, Finset.subset_iff, mem_remainingDeck,
    Finset.disjoint_left]

theorem drawCandidates_card {h₀ : Finset Card} (hh₀ : h₀ ∈ initialHands) (hold : Finset Card) :
    (drawCandidates h₀ hold).card = Nat.choose 47 (5 - hold.card) := by
  rw [drawCandidates, Finset.card_powersetCard, remainingDeck_card hh₀]

theorem drawCandidates_nonempty {h₀ : Finset Card} (hh₀ : h₀ ∈ initialHands)
    (hold : Finset Card) : (drawCandidates h₀ hold).Nonempty := by
  rw [← Finset.card_pos, drawCandidates_card hh₀ hold]; exact Nat.choose_pos (by omega)

theorem card_union_of_mem_drawCandidates {h₀ : Finset Card} (hh₀ : h₀ ∈ initialHands)
    {hold d : Finset Card} (hsub : hold ⊆ h₀) (hd : d ∈ drawCandidates h₀ hold) :
    (hold ∪ d).card = 5 := by
  have hdisj : Disjoint hold d := ((mem_drawCandidates.mp hd).1.mono_right hsub).symm
  have hle : hold.card ≤ 5 := (Finset.card_le_card hsub).trans (mem_initialHands.mp hh₀).le
  rw [Finset.card_union_of_disjoint hdisj, (mem_drawCandidates.mp hd).2]; omega

/-- All `n`-tuples of valid draws given an initial hand `h₀` and hold strategy `strat`. -/
def validDraws (strat : Finset Card → Finset Card) (n : ℕ) (h₀ : Finset Card) :
    Finset (Fin n → Finset Card) :=
  Fintype.piFinset fun _ : Fin n ↦ drawCandidates h₀ (strat h₀)

lemma validDraws_def (strat : Finset Card → Finset Card) (n : ℕ) (h₀ : Finset Card) :
    validDraws strat n h₀ = Fintype.piFinset fun _ : Fin n ↦ drawCandidates h₀ (strat h₀) := by
  unfold validDraws; rfl

@[simp]
lemma mem_validDraws {strat : Finset Card → Finset Card} {n : ℕ} {h₀ : Finset Card}
    {d : Fin n → Finset Card} :
    d ∈ validDraws strat n h₀ ↔ ∀ i : Fin n, d i ∈ drawCandidates h₀ (strat h₀) := by
  simp [validDraws]

theorem validDraws_card (strat : Finset Card → Finset Card) (n : ℕ) (h₀ : Finset Card) :
    (validDraws strat n h₀).card = (drawCandidates h₀ (strat h₀)).card ^ n := by
  simp [validDraws]

theorem validDraws_nonempty (strat : Finset Card → Finset Card) (n : ℕ) {h₀ : Finset Card}
    (hh₀ : h₀ ∈ initialHands) : (validDraws strat n h₀).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ ↦ drawCandidates_nonempty hh₀ (strat h₀)

end Combinatorics

section ProbabilitySpace

/-- Sample space for `n`-play video poker: an initial hand `h₀` and `n` draw completions. -/
abbrev VideoPokerOmega (n : ℕ) : Type :=
  (Finset Card) × (Fin n → Finset Card)

private noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      rw [Finset.sum_congr rfl fun a ha ↦ ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
        (ENNReal.natCast_ne_top _))
    (fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha)

private noncomputable def dealPMF : PMF (Finset Card) :=
  uniformFinsetPMF initialHands initialHands_nonempty

private noncomputable def drawTuplePMF (strat : Finset Card → Finset Card) (n : ℕ)
    (h₀ : Finset Card) : PMF (Fin n → Finset Card) :=
  if hh₀ : h₀ ∈ initialHands then
    uniformFinsetPMF (validDraws strat n h₀) (validDraws_nonempty strat n hh₀)
  else PMF.pure fun _ ↦ ∅

/-- Exact two-stage `PMF` for `n`-play video poker under strategy `strat`. -/
noncomputable def videoPokerPMF (strat : Finset Card → Finset Card) (n : ℕ) :
    PMF (VideoPokerOmega n) :=
  dealPMF.bind fun h₀ ↦ (drawTuplePMF strat n h₀).map (h₀, ·)

@[simp]
theorem videoPokerPMF_apply (strat : Finset Card → Finset Card) (n : ℕ)
    (h₀ : Finset Card) (d : Fin n → Finset Card) :
    videoPokerPMF strat n (h₀, d) =
      if h₀ ∈ initialHands ∧ ∀ i, d i ∈ drawCandidates h₀ (strat h₀) then
        (2598960 : ℝ≥0∞)⁻¹ * ((drawCandidates h₀ (strat h₀)).card : ℝ≥0∞)⁻¹ ^ n
      else 0 := by
  rw [videoPokerPMF, PMF.bind_apply]
  have hsingle : ∀ h', ((drawTuplePMF strat n h').map (h', ·)) (h₀, d) =
      if h' = h₀ then drawTuplePMF strat n h₀ d else 0 := fun h' ↦ by
    rw [PMF.map_apply]
    by_cases hh : h' = h₀
    · subst hh; rw [tsum_eq_single d]
      · split_ifs <;> simp_all
      · intro d' hd'; split_ifs with h
        · exact absurd (congrArg Prod.snd h).symm hd'
        · rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hh)]
      simp [Ne.symm hh]
  simp_rw [hsingle, mul_ite, mul_zero, tsum_ite_eq]
  rw [dealPMF, drawTuplePMF]
  simp only [uniformFinsetPMF, PMF.ofFinset_apply, mem_validDraws, validDraws_card,
    initialHands_card, Nat.cast_pow, ENNReal.inv_pow]
  split_ifs <;> simp_all

theorem mem_support_videoPokerPMF_iff (strat : Finset Card → Finset Card) (n : ℕ)
    (ω : VideoPokerOmega n) :
    ω ∈ (videoPokerPMF strat n).support ↔
      ω.1 ∈ initialHands ∧ ∀ i, ω.2 i ∈ drawCandidates ω.1 (strat ω.1) := by
  rcases ω with ⟨h₀, d⟩
  rw [PMF.mem_support_iff, videoPokerPMF_apply]
  split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ ↦ mul_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num)) ?_⟩
    exact pow_ne_zero n (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  · exact ⟨fun h0 ↦ absurd rfl h0, fun h1 ↦ absurd h1 h⟩

/-- Probability measure for `n`-play video poker under strategy `strat`. -/
noncomputable def videoPokerMeasure (strat : Finset Card → Finset Card) (n : ℕ) :
    Measure (VideoPokerOmega n) :=
  (videoPokerPMF strat n).toMeasure

lemma videoPokerMeasure_def (strat : Finset Card → Finset Card) (n : ℕ) :
    videoPokerMeasure strat n = (videoPokerPMF strat n).toMeasure := by
  unfold videoPokerMeasure; rfl

instance instIsProbabilityMeasureVideoPoker (strat : Finset Card → Finset Card) (n : ℕ) :
    IsProbabilityMeasure (videoPokerMeasure strat n) :=
  PMF.toMeasure.isProbabilityMeasure (videoPokerPMF strat n)

theorem videoPokerMeasure_ae_initialHands (strat : Finset Card → Finset Card) (n : ℕ) :
    ∀ᵐ ω ∂(videoPokerMeasure strat n), ω.1 ∈ initialHands := by
  have hm : MeasurableSet {ω : VideoPokerOmega n | ¬ω.1 ∈ initialHands} :=
    MeasurableSet.of_discrete
  rw [ae_iff, videoPokerMeasure,
    PMF.toMeasure_apply_eq_zero_iff (videoPokerPMF strat n) hm, Set.disjoint_right]
  intro ω hω hsupp
  exact hω ((mem_support_videoPokerPMF_iff strat n ω).mp hsupp).1

theorem videoPokerMeasure_integral_eq_sum (strat : Finset Card → Finset Card) (n : ℕ)
    (f : VideoPokerOmega n → ℝ) :
    (videoPokerMeasure strat n)[f] =
      ∑ h₀ ∈ initialHands, ∑ d ∈ validDraws strat n h₀,
        ((2598960 : ℝ)⁻¹ * ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ ^ n) * f (h₀, d) := by
  rw [videoPokerMeasure, PMF.integral_eq_sum, Fintype.sum_prod_type]
  rw [← Finset.sum_subset (Finset.subset_univ initialHands) fun h₀ _ hh₀ ↦
    Finset.sum_eq_zero fun d _ ↦ by simp [videoPokerPMF_apply, hh₀]]
  refine Finset.sum_congr rfl fun h₀ hh₀ ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ (validDraws strat n h₀)) fun d _ hd ↦ by
    have hnot : ¬(h₀ ∈ initialHands ∧ ∀ i, d i ∈ drawCandidates h₀ (strat h₀)) :=
      fun ⟨_, hi⟩ ↦ hd (mem_validDraws.mpr hi)
    rw [videoPokerPMF_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; simp]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp [videoPokerPMF_apply, hh₀, mem_validDraws.mp hd, ENNReal.toReal_inv]

lemma videoPokerMeasure_memLp (strat : Finset Card → Finset Card) (n : ℕ)
    (f : VideoPokerOmega n → ℝ) : MemLp f 2 (videoPokerMeasure strat n) :=
  MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite f))
    (∑ ω : VideoPokerOmega n, ‖f ω‖)
    (ae_of_all _ fun ω ↦ Finset.single_le_sum (fun x _ ↦ norm_nonneg (f x)) (Finset.mem_univ ω))

end ProbabilitySpace

section ConditioningAndDealCondIID

/-- Single-play return on play `i` under payout function `payout` and hold strategy `strat`. -/
def vpReturn (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ}
    (i : Fin n) (ω : VideoPokerOmega n) : ℝ :=
  (payout (strat ω.1 ∪ ω.2 i) : ℝ)

lemma vpReturn_def (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ}
    (i : Fin n) : vpReturn payout strat i = fun ω ↦ (payout (strat ω.1 ∪ ω.2 i) : ℝ) := by
  unfold vpReturn; rfl

@[simp]
lemma vpReturn_apply (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ}
    (i : Fin n) (ω : VideoPokerOmega n) :
    vpReturn payout strat i ω = (payout (strat ω.1 ∪ ω.2 i) : ℝ) := by
  unfold vpReturn; rfl

/-- Conditioning σ-algebra generated by the raw dealt 5-card initial hand `ω.1`. -/
@[instance_reducible]
def dealSigma (n : ℕ) : MeasurableSpace (VideoPokerOmega n) :=
  MeasurableSpace.comap Prod.fst inferInstance

lemma dealSigma_def (n : ℕ) :
    dealSigma n = MeasurableSpace.comap (Prod.fst : VideoPokerOmega n → Finset Card)
      inferInstance := by
  unfold dealSigma; rfl

lemma dealSigma_le (n : ℕ) :
    dealSigma n ≤ (inferInstance : MeasurableSpace (VideoPokerOmega n)) := by
  unfold dealSigma; exact measurable_fst.comap_le

/-- Conditioning σ-algebra generated by the initial-hand equivalence class `X` under `equiv`. -/
@[instance_reducible]
def classSigma (equiv : Setoid (Finset Card)) (n : ℕ) : MeasurableSpace (VideoPokerOmega n) :=
  MeasurableSpace.comap (fun ω : VideoPokerOmega n ↦ Quotient.mk equiv ω.1) inferInstance

lemma classSigma_def (equiv : Setoid (Finset Card)) (n : ℕ) :
    classSigma equiv n =
      MeasurableSpace.comap (fun ω : VideoPokerOmega n ↦ Quotient.mk equiv ω.1)
        inferInstance := by
  unfold classSigma; rfl

lemma classSigma_le_dealSigma (equiv : Setoid (Finset Card)) (n : ℕ) :
    classSigma equiv n ≤ dealSigma n := by
  unfold classSigma dealSigma
  change MeasurableSpace.comap ((Quotient.mk equiv) ∘ Prod.fst) inferInstance ≤
    MeasurableSpace.comap Prod.fst inferInstance
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_of_finite (Quotient.mk equiv)).comap_le

lemma classSigma_le (equiv : Setoid (Finset Card)) (n : ℕ) :
    classSigma equiv n ≤ (inferInstance : MeasurableSpace (VideoPokerOmega n)) :=
  (classSigma_le_dealSigma equiv n).trans (dealSigma_le n)

/-- Canonical `Setoid` for standard suit-permutation equivalence `HandEquiv` on card sets. -/
def handEquivSetoid : Setoid (Finset Card) where
  r := HandEquiv
  iseqv := equivalence_handEquiv

@[simp]
lemma handEquivSetoid_r {h₁ h₂ : Finset Card} : handEquivSetoid.r h₁ h₂ ↔ HandEquiv h₁ h₂ := by
  unfold handEquivSetoid; rfl

/-- Canonical `Setoid` for Deuces Wild initial-hand equivalence `DeucesWildHandEquiv`. -/
def deucesWildHandEquivSetoid : Setoid (Finset Card) where
  r := DeucesWildHandEquiv
  iseqv := equivalence_deucesWildHandEquiv

@[simp]
lemma deucesWildHandEquivSetoid_r {h₁ h₂ : Finset Card} :
    deucesWildHandEquivSetoid.r h₁ h₂ ↔ DeucesWildHandEquiv h₁ h₂ := by
  unfold deucesWildHandEquivSetoid; rfl

/-- Conditional expectation of a single-play return given initial hand `h₀`. -/
noncomputable def singlePlayCondMean (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) (h₀ : Finset Card) : ℝ :=
  ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ *
    ∑ d ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ d) : ℝ)

lemma singlePlayCondMean_def (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card)
    (h₀ : Finset Card) :
    singlePlayCondMean payout strat h₀ =
      ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ *
        ∑ d ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ d) : ℝ) := by
  unfold singlePlayCondMean; rfl

/-- Conditional second moment of a single-play return given initial hand `h₀`. -/
noncomputable def singlePlayCondSecondMoment (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) (h₀ : Finset Card) : ℝ :=
  ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ *
    ∑ d ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ d) : ℝ) ^ 2

lemma singlePlayCondSecondMoment_def (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) (h₀ : Finset Card) :
    singlePlayCondSecondMoment payout strat h₀ =
      ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ *
        ∑ d ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ d) : ℝ) ^ 2 := by
  unfold singlePlayCondSecondMoment; rfl

/-- Conditional variance of a single-play return given initial hand `h₀`. -/
noncomputable def singlePlayCondVar (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) (h₀ : Finset Card) : ℝ :=
  singlePlayCondSecondMoment payout strat h₀ - (singlePlayCondMean payout strat h₀) ^ 2

lemma singlePlayCondVar_def (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card)
    (h₀ : Finset Card) :
    singlePlayCondVar payout strat h₀ =
      singlePlayCondSecondMoment payout strat h₀ - (singlePlayCondMean payout strat h₀) ^ 2 := by
  unfold singlePlayCondVar; rfl

private noncomputable def dealCondAvg (strat : Finset Card → Finset Card) {n : ℕ}
    (f : VideoPokerOmega n → ℝ) (h₀ : Finset Card) : ℝ :=
  if h₀ ∈ initialHands then
    ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ ^ n * ∑ d ∈ validDraws strat n h₀, f (h₀, d)
  else 0

private lemma videoPoker_condExp_dealSigma (strat : Finset Card → Finset Card) (n : ℕ)
    (f : VideoPokerOmega n → ℝ) :
    (videoPokerMeasure strat n)[f | dealSigma n] =ᵐ[videoPokerMeasure strat n]
      fun ω ↦ dealCondAvg strat f ω.1 := by
  let μ := videoPokerMeasure strat n
  let g : VideoPokerOmega n → ℝ := fun ω ↦ dealCondAvg strat f ω.1
  have hg_meas : StronglyMeasurable[dealSigma n] g :=
    Measurable.stronglyMeasurable ((measurable_of_finite (dealCondAvg strat f)).comp
      (by unfold dealSigma; exact comap_measurable Prod.fst))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (dealSigma_le n) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
  rintro s ⟨t, _, rfl⟩ _
  have hm : MeasurableSet (Prod.fst ⁻¹' t : Set (VideoPokerOmega n)) := MeasurableSet.of_discrete
  rw [← integral_indicator hm, ← integral_indicator hm]
  change μ[(Prod.fst ⁻¹' t).indicator g] = μ[(Prod.fst ⁻¹' t).indicator f]
  rw [videoPokerMeasure_integral_eq_sum, videoPokerMeasure_integral_eq_sum]
  refine Finset.sum_congr rfl fun h₀ hh₀ ↦ ?_
  by_cases ht : h₀ ∈ t
  · simp only [Set.indicator, Set.mem_preimage, ht, ↓reduceIte, g, dealCondAvg, hh₀]
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, validDraws_card,
      nsmul_eq_mul, Nat.cast_pow]
    have hc : ((drawCandidates h₀ (strat h₀)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (drawCandidates_nonempty hh₀ (strat h₀)).card_pos.ne'
    rw [mul_assoc, ← mul_assoc _ _ (∑ x ∈ validDraws strat n h₀, f (h₀, x)), ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, one_mul]
  · simp [Set.indicator, Set.mem_preimage, ht]

private lemma inv_pow_mul_pow_sub {a : ℝ} (ha : a ≠ 0) {k n : ℕ} (hk : k ≤ n) :
    a⁻¹ ^ n * a ^ (n - k) = a⁻¹ ^ k := by
  have h : n = (n - k) + k := (Nat.sub_add_cancel hk).symm
  calc a⁻¹ ^ n * a ^ (n - k) = a⁻¹ ^ ((n - k) + k) * a ^ (n - k) := by rw [← h]
    _ = a⁻¹ ^ k * (a⁻¹ * a) ^ (n - k) := by rw [pow_add, mul_pow]; ring
    _ = a⁻¹ ^ k := by rw [inv_mul_cancel₀ ha, one_pow, mul_one]

private lemma condExp_singleCoord_dealSigma (strat : Finset Card → Finset Card) {n : ℕ}
    (i : Fin n) (φ : Finset Card → Finset Card → ℝ) :
    (videoPokerMeasure strat n)[fun ω ↦ φ ω.1 (ω.2 i) | dealSigma n] =ᵐ[
        videoPokerMeasure strat n]
      fun ω ↦ ((drawCandidates ω.1 (strat ω.1)).card : ℝ)⁻¹ *
        ∑ c ∈ drawCandidates ω.1 (strat ω.1), φ ω.1 c := by
  filter_upwards [videoPoker_condExp_dealSigma strat n (fun ω ↦ φ ω.1 (ω.2 i)),
    videoPokerMeasure_ae_initialHands strat n] with ω hω hh₀
  rw [hω]; simp only [dealCondAvg, hh₀, ↓reduceIte]
  let S := drawCandidates ω.1 (strat ω.1)
  have hsum : (∑ d ∈ validDraws strat n ω.1, φ ω.1 (d i)) =
      (S.card : ℝ) ^ (n - 1) * ∑ c ∈ S, φ ω.1 c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d ↦ d i)
      (fun d hd ↦ mem_validDraws.mp hd i) (fun d ↦ φ ω.1 (d i))]
    have hterm : ∀ c ∈ S, (∑ d ∈ (validDraws strat n ω.1).filter (fun d ↦ d i = c),
        φ ω.1 (d i)) = (S.card : ℝ) ^ (n - 1) * φ ω.1 c := fun c hc ↦ by
      have hfilt : (validDraws strat n ω.1).filter (fun d ↦ d i = c) =
          Fintype.piFinset (Function.update (fun _ : Fin n ↦ S) i {c}) := by
        rw [validDraws, Fintype.piFinset_update_singleton_eq_filter_piFinset_eq _ i hc]
      have hcard : (∏ j : Fin n, (Function.update (fun _ : Fin n ↦ S) i {c} j).card) =
          S.card ^ (n - 1) := by
        rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self, card_singleton,
          one_mul, Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
          Finset.prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl fun d hd ↦ by rw [(mem_filter.mp hd).2], Finset.sum_const,
        hfilt, Fintype.card_piFinset, hcard, nsmul_eq_mul, Nat.cast_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hc_ne : (S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (drawCandidates_nonempty hh₀ (strat ω.1)).card_pos.ne'
  rw [hsum, ← mul_assoc, inv_pow_mul_pow_sub hc_ne (Nat.succ_le_of_lt i.pos), pow_one]

private lemma sum_validDraws_pair (strat : Finset Card → Finset Card) {n : ℕ}
    {h₀ : Finset Card} {i j : Fin n} (hij : i ≠ j) (φ : Finset Card → ℝ) :
    (∑ d ∈ validDraws strat n h₀, φ (d i) * φ (d j)) =
      ((drawCandidates h₀ (strat h₀)).card : ℝ) ^ (n - 2) *
        (∑ c ∈ drawCandidates h₀ (strat h₀), φ c) ^ 2 := by
  let S := drawCandidates h₀ (strat h₀)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d ↦ (d i, d j))
    (fun d hd ↦ mem_product.mpr ⟨mem_validDraws.mp hd i, mem_validDraws.mp hd j⟩)
    (fun d ↦ φ (d i) * φ (d j))]
  have hterm : ∀ p ∈ S ×ˢ S,
      (∑ d ∈ (validDraws strat n h₀).filter (fun d ↦ (d i, d j) = p), φ (d i) * φ (d j)) =
        (S.card : ℝ) ^ (n - 2) * (φ p.1 * φ p.2) := by
    rintro ⟨c₁, c₂⟩ hp
    rcases mem_product.mp hp with ⟨hc₁, hc₂⟩
    let upd := Function.update (Function.update (fun _ : Fin n ↦ S) i {c₁}) j {c₂}
    have hfilt : (validDraws strat n h₀).filter (fun d ↦ (d i, d j) = (c₁, c₂)) =
        Fintype.piFinset upd := by
      ext d
      simp only [mem_filter, mem_validDraws, Fintype.mem_piFinset, Prod.mk.injEq, upd]
      constructor
      · rintro ⟨hd, rfl, rfl⟩ k
        simp only [Function.update_apply]
        split_ifs with h1 h2
        · subst h1; exact mem_singleton_self _
        · subst h2; exact mem_singleton_self _
        · exact hd k
      · intro hd; refine ⟨fun k ↦ ?_, ?_, ?_⟩
        · have hk := hd k; simp only [Function.update_apply] at hk
          split_ifs at hk
          · rw [mem_singleton.mp hk]; exact hc₂
          · rw [mem_singleton.mp hk]; exact hc₁
          · exact hk
        · have hi := hd i; simp only [Function.update_apply, hij, ↓reduceIte] at hi
          exact mem_singleton.mp hi
        · have hj := hd j; simp only [Function.update_apply, ↓reduceIte] at hj
          exact mem_singleton.mp hj
    have hi_mem : i ∈ (univ : Finset (Fin n)).erase j := mem_erase.mpr ⟨hij, mem_univ i⟩
    have hcard : (∏ k : Fin n, (upd k).card) = S.card ^ (n - 2) := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
      simp only [upd, Function.update_self, card_singleton, one_mul]
      rw [← Finset.mul_prod_erase _ _ hi_mem, Function.update_of_ne hij, Function.update_self,
        card_singleton, one_mul]
      have he : ∀ k ∈ (univ.erase j).erase i,
          (Function.update (Function.update (fun _ : Fin n ↦ S) i {c₁}) j {c₂} k).card =
            S.card := fun k hk ↦ by
        rw [mem_erase, mem_erase] at hk
        rw [Function.update_of_ne hk.2.1, Function.update_of_ne hk.1]
      rw [Finset.prod_congr rfl he, Finset.prod_const, card_erase_of_mem hi_mem,
        card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.sub_sub]
    have hs : (∑ d ∈ (validDraws strat n h₀).filter (fun d ↦ (d i, d j) = (c₁, c₂)),
        φ (d i) * φ (d j)) = ∑ _d ∈ (validDraws strat n h₀).filter
          (fun d ↦ (d i, d j) = (c₁, c₂)), φ c₁ * φ c₂ :=
      Finset.sum_congr rfl fun d hd ↦ by
        have h := (mem_filter.mp hd).2
        have h1 : d i = c₁ := congrArg Prod.fst h
        have h2 : d j = c₂ := congrArg Prod.snd h
        rw [h1, h2]
    rw [hs, Finset.sum_const, hfilt, Fintype.card_piFinset, hcard, nsmul_eq_mul, Nat.cast_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_product]
  dsimp only; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl

theorem videoPoker_condExp_vpReturn_dealSigma (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) {n : ℕ} (i : Fin n) :
    (videoPokerMeasure strat n)[vpReturn payout strat i | dealSigma n] =ᵐ[videoPokerMeasure strat n]
      fun ω ↦ singlePlayCondMean payout strat ω.1 := by
  have hfn : vpReturn payout strat i = fun ω ↦ (payout (strat ω.1 ∪ ω.2 i) : ℝ) := by
    ext ω; simp
  rw [hfn]
  refine (condExp_singleCoord_dealSigma strat i (fun h₀ d ↦ (payout (strat h₀ ∪ d) : ℝ))).trans
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [singlePlayCondMean_def]

theorem videoPoker_condExp_vpReturn_sq_dealSigma (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) {n : ℕ} (i : Fin n) :
    (videoPokerMeasure strat n)[fun ω ↦ vpReturn payout strat i ω ^ 2 | dealSigma n] =ᵐ[
        videoPokerMeasure strat n]
      fun ω ↦ singlePlayCondSecondMoment payout strat ω.1 := by
  have hfn : (fun ω ↦ vpReturn payout strat i ω ^ 2) =
      fun ω ↦ (payout (strat ω.1 ∪ ω.2 i) : ℝ) ^ 2 := by
    ext ω; simp
  rw [hfn]
  refine (condExp_singleCoord_dealSigma strat i
    (fun h₀ d ↦ (payout (strat h₀ ∪ d) : ℝ) ^ 2)).trans (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [singlePlayCondSecondMoment_def]

theorem videoPoker_condVar_vpReturn_dealSigma (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) {n : ℕ} (i : Fin n) :
    Var[vpReturn payout strat i; videoPokerMeasure strat n | dealSigma n] =ᵐ[
        videoPokerMeasure strat n]
      fun ω ↦ singlePlayCondVar payout strat ω.1 := by
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp (dealSigma_le n)
      (videoPokerMeasure_memLp strat n (vpReturn payout strat i)),
    videoPoker_condExp_vpReturn_sq_dealSigma payout strat i,
    videoPoker_condExp_vpReturn_dealSigma payout strat i] with ω hv hsq hmean
  have hpi : (vpReturn payout strat i ^ 2 : VideoPokerOmega n → ℝ) =
      fun ω ↦ vpReturn payout strat i ω ^ 2 := rfl
  simp only [Pi.sub_apply, Pi.pow_apply, hpi] at hv
  rw [hv, hsq, hmean, singlePlayCondVar_def]

theorem videoPoker_condExp_vpReturn_mul_dealSigma (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (videoPokerMeasure strat n)[vpReturn payout strat i * vpReturn payout strat j |
        dealSigma n] =ᵐ[videoPokerMeasure strat n]
      (videoPokerMeasure strat n)[vpReturn payout strat i | dealSigma n] *
        (videoPokerMeasure strat n)[vpReturn payout strat j | dealSigma n] := by
  have hmul : (videoPokerMeasure strat n)[vpReturn payout strat i * vpReturn payout strat j |
        dealSigma n] =ᵐ[videoPokerMeasure strat n]
      fun ω ↦ (singlePlayCondMean payout strat ω.1) ^ 2 := by
    filter_upwards [videoPoker_condExp_dealSigma strat n
        (vpReturn payout strat i * vpReturn payout strat j),
      videoPokerMeasure_ae_initialHands strat n] with ω hω hh₀
    rw [hω]; simp only [dealCondAvg, hh₀, ↓reduceIte, Pi.mul_apply, vpReturn_apply]
    rw [sum_validDraws_pair strat hij (fun c ↦ (payout (strat ω.1 ∪ c) : ℝ))]
    have hn_ge : 2 ≤ n := by
      have := i.isLt; have := j.isLt
      have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega
    have hc_ne : ((drawCandidates ω.1 (strat ω.1)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (drawCandidates_nonempty hh₀ (strat ω.1)).card_pos.ne'
    rw [← mul_assoc, inv_pow_mul_pow_sub hc_ne hn_ge, singlePlayCondMean_def, mul_pow]
  filter_upwards [hmul, videoPoker_condExp_vpReturn_dealSigma payout strat i,
    videoPoker_condExp_vpReturn_dealSigma payout strat j] with ω h1 hi hj
  simp only [Pi.mul_apply]; rw [h1, hi, hj, sq]

/-- Under `videoPokerMeasure strat n`, play returns are conditionally i.i.d. given `dealSigma`. -/
theorem videoPoker_isCondIID_dealSigma (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) (n : ℕ) :
    IsCondIID (dealSigma n) (vpReturn payout strat) (videoPokerMeasure strat n) where
  measurable _ := measurable_of_finite _
  memLp_two _ := videoPokerMeasure_memLp strat n _
  condExp_eq i j := (videoPoker_condExp_vpReturn_dealSigma payout strat i).trans
    (videoPoker_condExp_vpReturn_dealSigma payout strat j).symm
  condVar_eq i j := (videoPoker_condVar_vpReturn_dealSigma payout strat i).trans
    (videoPoker_condVar_vpReturn_dealSigma payout strat j).symm
  condExp_mul_eq _ _ hij := videoPoker_condExp_vpReturn_mul_dealSigma payout strat hij

/-- Under `videoPokerMeasure strat n`, the `n` single-play returns are exchangeable. -/
theorem videoPoker_isExchangeable (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) (n : ℕ) :
    IsExchangeable (vpReturn payout strat) (videoPokerMeasure strat n) := by
  intro σ
  let e : VideoPokerOmega n ≃ VideoPokerOmega n :=
    { toFun := fun ω ↦ (ω.1, fun i ↦ ω.2 (σ i))
      invFun := fun ω ↦ (ω.1, fun i ↦ ω.2 (σ.symm i))
      left_inv := fun ω ↦ by ext <;> simp
      right_inv := fun ω ↦ by ext <;> simp }
  have hmap : Measure.map e (videoPokerMeasure strat n) = videoPokerMeasure strat n := by
    have hpmf : (videoPokerPMF strat n).map e = videoPokerPMF strat n := by
      ext ⟨h₀, d⟩
      rw [PMF.map_apply, tsum_eq_single (e.symm (h₀, d))]
      · have hiff : (∀ i, d (σ.symm i) ∈ drawCandidates h₀ (strat h₀)) ↔
            (∀ i, d i ∈ drawCandidates h₀ (strat h₀)) :=
          ⟨fun h i ↦ by simpa using h (σ i), fun h i ↦ h (σ.symm i)⟩
        split_ifs with h
        · simp only [e, Equiv.coe_fn_symm_mk, videoPokerPMF_apply, hiff]
        · exact absurd (e.apply_symm_apply (h₀, d)).symm h
      · intro ω' hω'; split_ifs with h
        · exact absurd ((Equiv.eq_symm_apply e).mpr h.symm) hω'
        · rfl
    ext s hs
    rw [Measure.map_apply (measurable_of_finite e) hs, videoPokerMeasure,
      ← PMF.toMeasure_map_apply e (videoPokerPMF strat n) s (measurable_of_finite e) hs, hpmf]
  let f : VideoPokerOmega n → Fin n → ℝ := fun ω i ↦ vpReturn payout strat i ω
  refine ⟨(measurable_of_finite (f ∘ e)).aemeasurable, (measurable_of_finite f).aemeasurable, ?_⟩
  have hcomp : (fun ω i ↦ vpReturn payout strat (σ i) ω) = f ∘ e := by
    ext ω i; simp [f, e, vpReturn_apply]
  rw [hcomp, ← Measure.map_map (measurable_of_finite f) (measurable_of_finite e), hmap]

end ConditioningAndDealCondIID

section EquivalenceClassAndEquations

private noncomputable def quotientLiftOnInitialHands (equiv : Setoid (Finset Card))
    (g : Finset Card → ℝ) (q : Quotient equiv) : ℝ := by
  classical
  exact if hq : ∃ h₀ ∈ initialHands, Quotient.mk equiv h₀ = q then g hq.choose else 0

private lemma ae_eq_quotientLift_of_equivInvariant (equiv : Setoid (Finset Card))
    (strat : Finset Card → Finset Card) (n : ℕ) (g : Finset Card → ℝ)
    (hg : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ → g h₁ = g h₂) :
    (fun ω : VideoPokerOmega n ↦ g ω.1) =ᵐ[videoPokerMeasure strat n]
      fun ω ↦ quotientLiftOnInitialHands equiv g (Quotient.mk equiv ω.1) := by
  filter_upwards [videoPokerMeasure_ae_initialHands strat n] with ω hh₀
  have hq : ∃ h₀ ∈ initialHands, Quotient.mk equiv h₀ = Quotient.mk equiv ω.1 :=
    ⟨ω.1, hh₀, rfl⟩
  simp only [quotientLiftOnInitialHands]; split_ifs
  exact (hg hq.choose hq.choose_spec.1 ω.1 hh₀ (Quotient.eq.mp hq.choose_spec.2)).symm

private lemma stronglyMeasurable_classSigma_quotient (equiv : Setoid (Finset Card)) (n : ℕ)
    (F : Quotient equiv → ℝ) :
    StronglyMeasurable[classSigma equiv n]
      (fun ω : VideoPokerOmega n ↦ F (Quotient.mk equiv ω.1)) := by
  change StronglyMeasurable[classSigma equiv n]
    (F ∘ (fun ω : VideoPokerOmega n ↦ Quotient.mk equiv ω.1))
  unfold classSigma
  exact Measurable.stronglyMeasurable ((measurable_of_finite F).comp (comap_measurable _))

private lemma condExp_classSigma_eq_dealSigma (equiv : Setoid (Finset Card))
    (strat : Finset Card → Finset Card) (n : ℕ) (f : VideoPokerOmega n → ℝ)
    (g : Finset Card → ℝ)
    (hf : (videoPokerMeasure strat n)[f | dealSigma n] =ᵐ[videoPokerMeasure strat n]
      fun ω ↦ g ω.1)
    (hg : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ → g h₁ = g h₂) :
    (videoPokerMeasure strat n)[f | classSigma equiv n] =ᵐ[videoPokerMeasure strat n]
      (videoPokerMeasure strat n)[f | dealSigma n] := by
  let μ := videoPokerMeasure strat n
  let F := quotientLiftOnInitialHands equiv g
  have hdeal : μ[f | dealSigma n] =ᵐ[μ] fun ω ↦ F (Quotient.mk equiv ω.1) :=
    hf.trans (ae_eq_quotientLift_of_equivInvariant equiv strat n g hg)
  have htower := (condExp_condExp_of_le (classSigma_le_dealSigma equiv n) (dealSigma_le n)
    (f := f) (μ := μ)).symm
  exact htower.trans ((condExp_congr_ae hdeal).trans ((condExp_of_stronglyMeasurable
    (classSigma_le equiv n) (stronglyMeasurable_classSigma_quotient equiv n F)
    Integrable.of_finite).eventuallyEq.trans hdeal.symm))

private lemma cardPerm_preserves_singlePlayMoments (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) {h₁ h₂ : Finset Card} (π : Equiv.Perm Card)
    (hh : h₁.map π.toEmbedding = h₂) (hs : (strat h₁).map π.toEmbedding = strat h₂)
    (hp : ∀ d ∈ drawCandidates h₁ (strat h₁),
      payout (strat h₂ ∪ d.map π.toEmbedding) = payout (strat h₁ ∪ d)) :
    singlePlayCondMean payout strat h₁ = singlePlayCondMean payout strat h₂ ∧
      singlePlayCondSecondMoment payout strat h₁ = singlePlayCondSecondMoment payout strat h₂ := by
  have hmap_draw : (drawCandidates h₁ (strat h₁)).map
      (Finset.mapEmbedding π.toEmbedding).toEmbedding = drawCandidates h₂ (strat h₂) := by
    ext d'
    simp only [Finset.mem_map, Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding,
      mem_drawCandidates]
    constructor
    · rintro ⟨d, ⟨hdisj, hcard⟩, rfl⟩
      refine ⟨Finset.disjoint_left.mpr fun c hc hc₂ ↦ ?_, by rw [card_map, hcard, ← hs, card_map]⟩
      rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩; rw [← hh] at hc₂
      rcases Finset.mem_map.mp hc₂ with ⟨c₁, hc₁, hEq⟩
      exact Finset.disjoint_left.mp hdisj hc₀ ((π.injective hEq) ▸ hc₁)
    · rintro ⟨hdisj', hcard'⟩
      refine ⟨d'.map π.symm.toEmbedding, ⟨Finset.disjoint_left.mpr fun c hc hc₁ ↦ ?_,
        by rw [card_map, hcard', ← hs, card_map]⟩, by ext c; simp⟩
      rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
      exact Finset.disjoint_left.mp hdisj' hc₀ (hh ▸ mem_map.mpr ⟨π.symm c₀, hc₁, by simp⟩)
  have hcard_eq : (drawCandidates h₁ (strat h₁)).card = (drawCandidates h₂ (strat h₂)).card := by
    rw [← hmap_draw, Finset.card_map]
  have hsum_eq : ∀ φ : ℕ → ℝ, (∑ d ∈ drawCandidates h₁ (strat h₁), φ (payout (strat h₁ ∪ d))) =
      ∑ d' ∈ drawCandidates h₂ (strat h₂), φ (payout (strat h₂ ∪ d')) := fun φ ↦ by
    rw [← hmap_draw, Finset.sum_map]
    exact Finset.sum_congr rfl fun d hd ↦ by simp [hp d hd]
  exact ⟨by simp only [singlePlayCondMean_def, hcard_eq, hsum_eq (fun m ↦ (m : ℝ))],
    by simp only [singlePlayCondSecondMoment_def, hcard_eq, hsum_eq (fun m ↦ (m : ℝ) ^ 2)]⟩

/-- Conditioning on `classSigma equiv n` agrees a.e. with conditioning on `dealSigma n`. -/
theorem videoPoker_condExp_vpReturn_classSigma_ae_eq_dealSigma (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (i : Fin n)
    (hMean : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ →
      singlePlayCondMean payout strat h₁ = singlePlayCondMean payout strat h₂) :
    (videoPokerMeasure strat n)[vpReturn payout strat i | classSigma equiv n] =ᵐ[
        videoPokerMeasure strat n]
      (videoPokerMeasure strat n)[vpReturn payout strat i | dealSigma n] :=
  condExp_classSigma_eq_dealSigma equiv strat n _ _
    (videoPoker_condExp_vpReturn_dealSigma payout strat i) hMean

/-- Conditional variance given `classSigma equiv n` agrees a.e. with that given `dealSigma n`. -/
theorem videoPoker_condVar_vpReturn_classSigma_ae_eq_dealSigma (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (i : Fin n)
    (hMean : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ →
      singlePlayCondMean payout strat h₁ = singlePlayCondMean payout strat h₂)
    (hM2 : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ →
      singlePlayCondSecondMoment payout strat h₁ = singlePlayCondSecondMoment payout strat h₂) :
    Var[vpReturn payout strat i; videoPokerMeasure strat n | classSigma equiv n] =ᵐ[
        videoPokerMeasure strat n]
      Var[vpReturn payout strat i; videoPokerMeasure strat n | dealSigma n] := by
  have hsq_eq := condExp_classSigma_eq_dealSigma equiv strat n _ _
    (videoPoker_condExp_vpReturn_sq_dealSigma payout strat i) hM2
  have hmean_eq := videoPoker_condExp_vpReturn_classSigma_ae_eq_dealSigma equiv payout strat i hMean
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp (classSigma_le equiv n)
      (videoPokerMeasure_memLp strat n (vpReturn payout strat i)),
    condVar_ae_eq_condExp_sq_sub_sq_condExp (dealSigma_le n)
      (videoPokerMeasure_memLp strat n (vpReturn payout strat i)),
    hsq_eq, hmean_eq] with ω hv₁ hv₂ hsq hmean
  have hpi : (vpReturn payout strat i ^ 2 : VideoPokerOmega n → ℝ) =
      fun ω ↦ vpReturn payout strat i ω ^ 2 := rfl
  simp only [Pi.sub_apply, Pi.pow_apply, hpi] at hv₁ hv₂
  rw [hv₁, hv₂, hsq, hmean]

/-- Under `equiv`-invariance of single-play conditional moments, `vpReturn payout strat` is
`IsCondIID` given `classSigma equiv n`. -/
theorem videoPoker_isCondIID_classSigma (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) (n : ℕ)
    (hMean : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ →
      singlePlayCondMean payout strat h₁ = singlePlayCondMean payout strat h₂)
    (hM2 : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ →
      singlePlayCondSecondMoment payout strat h₁ = singlePlayCondSecondMoment payout strat h₂) :
    IsCondIID (classSigma equiv n) (vpReturn payout strat) (videoPokerMeasure strat n) := by
  let μ := videoPokerMeasure strat n
  have hdeal := videoPoker_isCondIID_dealSigma payout strat n
  refine ⟨fun _ ↦ measurable_of_finite _, fun _ ↦ videoPokerMeasure_memLp strat n _, ?_, ?_, ?_⟩
  · intro i j
    exact (videoPoker_condExp_vpReturn_classSigma_ae_eq_dealSigma equiv payout strat i hMean).trans
      ((hdeal.condExp_eq i j).trans
        (videoPoker_condExp_vpReturn_classSigma_ae_eq_dealSigma equiv payout strat j hMean).symm)
  · intro i j
    exact (videoPoker_condVar_vpReturn_classSigma_ae_eq_dealSigma equiv payout strat i
        hMean hM2).trans ((hdeal.condVar_eq i j).trans
      (videoPoker_condVar_vpReturn_classSigma_ae_eq_dealSigma equiv payout strat j hMean hM2).symm)
  · intro i j hij
    have hmul : μ[vpReturn payout strat i * vpReturn payout strat j | dealSigma n] =ᵐ[μ]
        μ[vpReturn payout strat i | classSigma equiv n] *
          μ[vpReturn payout strat j | classSigma equiv n] := by
      filter_upwards [hdeal.condExp_mul_eq i j hij,
        videoPoker_condExp_vpReturn_classSigma_ae_eq_dealSigma equiv payout strat i hMean,
        videoPoker_condExp_vpReturn_classSigma_ae_eq_dealSigma equiv payout strat j hMean] with
        ω hm hi hj
      simp only [Pi.mul_apply] at hm ⊢; rw [hm, hi, hj]
    have hsm : StronglyMeasurable[classSigma equiv n]
        (μ[vpReturn payout strat i | classSigma equiv n] *
          μ[vpReturn payout strat j | classSigma equiv n]) :=
      (MeasureTheory.stronglyMeasurable_condExp (m := classSigma equiv n)).mul
        (MeasureTheory.stronglyMeasurable_condExp (m := classSigma equiv n))
    have htower := (condExp_condExp_of_le (classSigma_le_dealSigma equiv n) (dealSigma_le n)
      (f := vpReturn payout strat i * vpReturn payout strat j) (μ := μ)).symm
    exact htower.trans ((condExp_congr_ae hmul).trans
      (condExp_of_stronglyMeasurable (classSigma_le equiv n) hsm Integrable.of_finite).eventuallyEq)

/-- Conditioning on `classSigma equiv n` yields the same `vDeal` as conditioning on
`dealSigma n`. -/
theorem videoPoker_vDeal_classSigma_eq_dealSigma (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (i : Fin n)
    (hMean : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ →
      singlePlayCondMean payout strat h₁ = singlePlayCondMean payout strat h₂) :
    vDeal (classSigma equiv n) (vpReturn payout strat i) (videoPokerMeasure strat n) =
      vDeal (dealSigma n) (vpReturn payout strat i) (videoPokerMeasure strat n) :=
  variance_congr (videoPoker_condExp_vpReturn_classSigma_ae_eq_dealSigma equiv payout strat i hMean)

/-- Conditioning on `classSigma equiv n` yields the same `vDraw` as conditioning on
`dealSigma n`. -/
theorem videoPoker_vDraw_classSigma_eq_dealSigma (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (i : Fin n)
    (hMean : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ →
      singlePlayCondMean payout strat h₁ = singlePlayCondMean payout strat h₂) :
    vDraw (classSigma equiv n) (vpReturn payout strat i) (videoPokerMeasure strat n) =
      vDraw (dealSigma n) (vpReturn payout strat i) (videoPokerMeasure strat n) := by
  have h1 := variance_eq_vDeal_add_vDraw (classSigma_le equiv n)
    (videoPokerMeasure_memLp strat n (vpReturn payout strat i))
  have h2 := variance_eq_vDeal_add_vDraw (dealSigma_le n)
    (videoPokerMeasure_memLp strat n (vpReturn payout strat i))
  have hd := videoPoker_vDeal_classSigma_eq_dealSigma equiv payout strat i hMean
  linarith

/-- Bridge from card-permutation invariance on `equiv`-equivalent hands to moment invariance. -/
theorem equivInvariant_of_cardPerm (equiv : Setoid (Finset Card)) (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card)
    (hPerm : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ →
      ∃ π : Equiv.Perm Card,
        h₁.map π.toEmbedding = h₂ ∧ (strat h₁).map π.toEmbedding = strat h₂ ∧
          ∀ d ∈ drawCandidates h₁ (strat h₁),
            payout (strat h₂ ∪ d.map π.toEmbedding) = payout (strat h₁ ∪ d)) :
    (∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ →
      singlePlayCondMean payout strat h₁ = singlePlayCondMean payout strat h₂) ∧
    (∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, equiv.r h₁ h₂ →
      singlePlayCondSecondMoment payout strat h₁ = singlePlayCondSecondMoment payout strat h₂) :=
  ⟨fun h₁ hh₁ h₂ hh₂ heq ↦ let ⟨π, hh, hs, hp⟩ := hPerm h₁ hh₁ h₂ hh₂ heq
     (cardPerm_preserves_singlePlayMoments payout strat π hh hs hp).1,
   fun h₁ hh₁ h₂ hh₂ heq ↦ let ⟨π, hh, hs, hp⟩ := hPerm h₁ hh₁ h₂ hh₂ heq
     (cardPerm_preserves_singlePlayMoments payout strat π hh hs hp).2⟩

/-- Suit-equivariant specialization (`HandEquiv`): if `payout` is suit-permutation invariant on
5-card hands and `strat` is suit-equivariant, then `vpReturn payout strat` is `IsCondIID` given
`classSigma handEquivSetoid n`. -/
theorem videoPoker_isCondIID_handEquiv (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) (n : ℕ)
    (hStratSub : ∀ h₀ ∈ initialHands, strat h₀ ⊆ h₀)
    (hStratEq : ∀ σ : Equiv.Perm Suit, ∀ h₀ ∈ initialHands,
      strat (h₀.map (permuteSuitEmb σ)) = (strat h₀).map (permuteSuitEmb σ))
    (hPay : ∀ σ : Equiv.Perm Suit, ∀ h : Finset Card, h.card = 5 →
      payout (h.map (permuteSuitEmb σ)) = payout h) :
    IsCondIID (classSigma handEquivSetoid n) (vpReturn payout strat)
      (videoPokerMeasure strat n) := by
  have hInv := equivInvariant_of_cardPerm handEquivSetoid payout strat fun h₁ hh₁ h₂ _ heq ↦ by
    rcases heq with ⟨σ, rfl⟩
    refine ⟨permuteSuitEquiv σ, rfl, (hStratEq σ h₁ hh₁).symm, fun d hd ↦ ?_⟩
    have hcard := card_union_of_mem_drawCandidates hh₁ (hStratSub h₁ hh₁) hd
    have hmap : (strat h₁ ∪ d).map (permuteSuitEmb σ) =
        strat (h₁.map (permuteSuitEmb σ)) ∪ d.map (permuteSuitEquiv σ).toEmbedding := by
      rw [Finset.map_union, hStratEq σ h₁ hh₁]; rfl
    rw [← hmap]; exact hPay σ (strat h₁ ∪ d) hcard
  exact videoPoker_isCondIID_classSigma handEquivSetoid payout strat n hInv.1 hInv.2

private lemma exists_suitPerm_nested_subsets {S₁ D₁ S₂ D₂ : Finset Suit}
    (hSD₁ : S₁ ⊆ D₁) (hSD₂ : S₂ ⊆ D₂) (hS : S₁.card = S₂.card) (hD : D₁.card = D₂.card) :
    ∃ τ : Equiv.Perm Suit, (∀ s, s ∈ S₁ ↔ τ s ∈ S₂) ∧ (∀ s, s ∈ D₁ ↔ τ s ∈ D₂) := by
  have hDS : (D₁ \ S₁).card = (D₂ \ S₂).card := by
    rw [Finset.card_sdiff_of_subset hSD₁, Finset.card_sdiff_of_subset hSD₂, hD, hS]
  let eS : {s : Suit // s ∈ S₁} ≃ {s : Suit // s ∈ S₂} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hS)
  let eDS : {s : Suit // s ∈ D₁ \ S₁} ≃ {s : Suit // s ∈ D₂ \ S₂} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hDS)
  let eD : {s : Suit // s ∈ D₁} ≃ {s : Suit // s ∈ D₂} :=
    { toFun := fun ⟨s, hs⟩ ↦
        if hsS : s ∈ S₁ then ⟨(eS ⟨s, hsS⟩).1, hSD₂ (eS ⟨s, hsS⟩).2⟩
        else ⟨(eDS ⟨s, mem_sdiff.mpr ⟨hs, hsS⟩⟩).1,
          (mem_sdiff.mp (eDS ⟨s, mem_sdiff.mpr ⟨hs, hsS⟩⟩).2).1⟩
      invFun := fun ⟨s, hs⟩ ↦
        if hsS : s ∈ S₂ then ⟨(eS.symm ⟨s, hsS⟩).1, hSD₁ (eS.symm ⟨s, hsS⟩).2⟩
        else ⟨(eDS.symm ⟨s, mem_sdiff.mpr ⟨hs, hsS⟩⟩).1,
          (mem_sdiff.mp (eDS.symm ⟨s, mem_sdiff.mpr ⟨hs, hsS⟩⟩).2).1⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        by_cases hsS : s ∈ S₁
        · simp [hsS, (eS ⟨s, hsS⟩).2]
        · simp [hsS, (mem_sdiff.mp (eDS ⟨s, mem_sdiff.mpr ⟨hs, hsS⟩⟩).2).2]
      right_inv := fun ⟨s, hs⟩ ↦ by
        by_cases hsS : s ∈ S₂
        · simp [hsS, (eS.symm ⟨s, hsS⟩).2]
        · simp [hsS, (mem_sdiff.mp (eDS.symm ⟨s, mem_sdiff.mpr ⟨hs, hsS⟩⟩).2).2] }
  refine ⟨eD.extendSubtype, fun s ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
    fun s ↦ ⟨eD.extendSubtype_mem s, fun h ↦ not_not.mp fun hn ↦ eD.extendSubtype_not_mem s hn h⟩⟩
  · rw [Equiv.extendSubtype_apply_of_mem eD s (hSD₁ h)]; simp [eD, h, (eS ⟨s, h⟩).2]
  · have hsD : s ∈ D₁ := not_not.mp fun hn ↦ eD.extendSubtype_not_mem s hn (hSD₂ h)
    rw [Equiv.extendSubtype_apply_of_mem eD s hsD] at h
    simp only [eD, Equiv.coe_fn_mk] at h
    split_ifs at h with hsS
    · exact hsS
    · exact False.elim ((mem_sdiff.mp (eDS ⟨s, mem_sdiff.mpr ⟨hsD, hsS⟩⟩).2).2 h)

private lemma finset_map_piecewise_eq {A₁ A₂ : Finset Card} {τ σ : Equiv.Perm Suit}
    {π : Equiv.Perm Card} (h2 : ∀ su, π (su, rankTwo) = (τ su, rankTwo))
    (hnd_π : ∀ c, c.2 ≠ rankTwo → π c = permuteSuit σ c)
    (hτ : ∀ s, s ∈ (A₁.filter (fun c ↦ c.2 = rankTwo)).image Prod.fst ↔
      τ s ∈ (A₂.filter (fun c ↦ c.2 = rankTwo)).image Prod.fst)
    (hnd : (A₁.filter (fun c ↦ c.2 ≠ rankTwo)).map (permuteSuitEmb σ) =
      A₂.filter (fun c ↦ c.2 ≠ rankTwo)) :
    A₁.map π.toEmbedding = A₂ := by
  rw [← Finset.filter_union_filter_not_eq (fun c : Card ↦ c.2 = rankTwo) A₁,
    ← Finset.filter_union_filter_not_eq (fun c : Card ↦ c.2 = rankTwo) A₂, Finset.map_union]
  congr 1
  · ext ⟨su, rk⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter]
    constructor
    · rintro ⟨⟨s₀, r₀⟩, ⟨hc₀, rfl⟩, hEq⟩
      rw [h2] at hEq
      have hsnd := congrArg Prod.snd hEq; dsimp only at hsnd; subst hsnd
      have hm := (hτ s₀).mp (mem_image.mpr ⟨(s₀, rankTwo), mem_filter.mpr ⟨hc₀, rfl⟩, rfl⟩)
      have hfst : τ s₀ = su := congrArg Prod.fst hEq
      rw [hfst] at hm
      rcases mem_image.mp hm with ⟨⟨s₂, r₂⟩, hc₂, h2f⟩
      rcases mem_filter.mp hc₂ with ⟨hc₂m, hr₂⟩
      dsimp only at h2f hr₂; subst h2f hr₂; exact ⟨hc₂m, rfl⟩
    · rintro ⟨hc₂, rfl⟩
      have hm := (hτ (τ.symm su)).mpr (by
        rw [Equiv.apply_symm_apply]
        exact mem_image.mpr ⟨(su, rankTwo), mem_filter.mpr ⟨hc₂, rfl⟩, rfl⟩)
      rcases mem_image.mp hm with ⟨⟨s₁, r₁⟩, hc₁, hfst⟩
      rcases mem_filter.mp hc₁ with ⟨hc₁m, hr₁⟩
      dsimp only at hfst hr₁; subst hr₁
      exact ⟨(s₁, rankTwo), ⟨hc₁m, rfl⟩, by rw [h2, hfst, Equiv.apply_symm_apply]⟩
  · rw [← hnd]; ext c; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter]
    exact exists_congr fun c₀ ↦ and_congr_right fun hc₀ ↦ by rw [hnd_π c₀ hc₀.2]; rfl

/-- Existence of a rank-preserving card permutation compatible with `DeucesWildHandEquiv` on
both the dealt hands `h₁, h₂` and held subsets `s₁ ⊆ h₁`, `s₂ ⊆ h₂`. -/
theorem exists_cardPerm_of_deucesWildHandEquiv {h₁ h₂ s₁ s₂ : Finset Card}
    (hs₁ : s₁ ⊆ h₁) (hs₂ : s₂ ⊆ h₂) (hr : h₁.val.map Prod.snd = h₂.val.map Prod.snd)
    (hsDeuce : (s₁.filter (fun c ↦ c.2 = rankTwo)).card =
      (s₂.filter (fun c ↦ c.2 = rankTwo)).card)
    (σ : Equiv.Perm Suit)
    (hnd : (h₁.filter (fun c ↦ c.2 ≠ rankTwo)).map (permuteSuitEmb σ) =
      h₂.filter (fun c ↦ c.2 ≠ rankTwo))
    (hsnd : (s₁.filter (fun c ↦ c.2 ≠ rankTwo)).map (permuteSuitEmb σ) =
      s₂.filter (fun c ↦ c.2 ≠ rankTwo)) :
    ∃ π : Equiv.Perm Card,
      (∀ c, (π c).2 = c.2) ∧ (∀ c, c.2 ≠ rankTwo → π c = permuteSuit σ c) ∧
        h₁.map π.toEmbedding = h₂ ∧ s₁.map π.toEmbedding = s₂ := by
  have hInjOn : ∀ A : Finset Card,
      Set.InjOn Prod.fst ((A.filter (fun c ↦ c.2 = rankTwo)) : Set Card) := fun _ _ h₁ _ h₂ h ↦
    Prod.ext h ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
  have hd_card : ((h₁.filter (fun c ↦ c.2 = rankTwo)).image Prod.fst).card =
      ((h₂.filter (fun c ↦ c.2 = rankTwo)).image Prod.fst).card := by
    rw [card_image_of_injOn (hInjOn h₁), card_image_of_injOn (hInjOn h₂)]
    have hm : ∀ A : Finset Card,
        (A.filter (fun c ↦ c.2 = rankTwo)).val.map Prod.snd =
          (A.val.map Prod.snd).filter (· = rankTwo) := fun A ↦ by
      rw [Finset.filter_val, Multiset.filter_map]; rfl
    simp only [Finset.card_def, ← Multiset.card_map Prod.snd, hm, hr]
  have hu_card : ((s₁.filter (fun c ↦ c.2 = rankTwo)).image Prod.fst).card =
      ((s₂.filter (fun c ↦ c.2 = rankTwo)).image Prod.fst).card := by
    rw [card_image_of_injOn (hInjOn s₁), card_image_of_injOn (hInjOn s₂), hsDeuce]
  obtain ⟨τ, hτu, hτd⟩ := exists_suitPerm_nested_subsets
    (image_subset_image (filter_subset_filter _ hs₁))
    (image_subset_image (filter_subset_filter _ hs₂)) hu_card hd_card
  let π : Equiv.Perm Card :=
    { toFun := fun c ↦ if c.2 = rankTwo then (τ c.1, c.2) else permuteSuitEmb σ c
      invFun := fun c ↦ if c.2 = rankTwo then (τ.symm c.1, c.2) else permuteSuitEmb σ.symm c
      left_inv := fun ⟨_, rk⟩ ↦ by by_cases hrk : rk = rankTwo <;> simp [hrk]
      right_inv := fun ⟨_, rk⟩ ↦ by by_cases hrk : rk = rankTwo <;> simp [hrk] }
  have h2 : ∀ su, π (su, rankTwo) = (τ su, rankTwo) := fun su ↦ by simp [π]
  have hnd_π : ∀ c, c.2 ≠ rankTwo → π c = permuteSuit σ c := fun ⟨_, _⟩ h ↦ by simp [π, h]; rfl
  exact ⟨π, fun ⟨_, rk⟩ ↦ by by_cases hrk : rk = rankTwo <;> simp [π, hrk],
    hnd_π, finset_map_piecewise_eq h2 hnd_π hτd hnd, finset_map_piecewise_eq h2 hnd_π hτu hsnd⟩

/-- Deuces Wild equivalence specialization (`DeucesWildHandEquiv`): when `payout` respects
`DeucesWildHandEquiv` and `strat` respects deuce counts and non-deuce suit permutations,
`vpReturn payout strat` is `IsCondIID` given `classSigma deucesWildHandEquivSetoid n`. -/
theorem videoPoker_isCondIID_deucesWild (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) (n : ℕ)
    (hStratSub : ∀ h₀ ∈ initialHands, strat h₀ ⊆ h₀)
    (hStratEq : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands,
      h₁.val.map Prod.snd = h₂.val.map Prod.snd →
      ∀ σ : Equiv.Perm Suit,
        (h₁.filter (fun c ↦ c.2 ≠ rankTwo)).map (permuteSuitEmb σ) =
          h₂.filter (fun c ↦ c.2 ≠ rankTwo) →
        ((strat h₁).filter (fun c ↦ c.2 = rankTwo)).card =
          ((strat h₂).filter (fun c ↦ c.2 = rankTwo)).card ∧
        ((strat h₁).filter (fun c ↦ c.2 ≠ rankTwo)).map (permuteSuitEmb σ) =
          (strat h₂).filter (fun c ↦ c.2 ≠ rankTwo))
    (hPay : ∀ h₁ h₂ : Finset Card, DeucesWildHandEquiv h₁ h₂ → payout h₁ = payout h₂) :
    IsCondIID (classSigma deucesWildHandEquivSetoid n) (vpReturn payout strat)
      (videoPokerMeasure strat n) := by
  have hInv := equivInvariant_of_cardPerm deucesWildHandEquivSetoid payout strat
    fun h₁ hh₁ h₂ hh₂ heq ↦ by
      rcases heq with ⟨hr, σ, hnd⟩
      obtain ⟨hsDeuce, hsnd⟩ := hStratEq h₁ hh₁ h₂ hh₂ hr σ hnd
      obtain ⟨π, hrank, hnonDeuce, hh_map, hs_map⟩ :=
        exists_cardPerm_of_deucesWildHandEquiv (hStratSub h₁ hh₁) (hStratSub h₂ hh₂) hr
          hsDeuce σ hnd hsnd
      refine ⟨π, hh_map, hs_map, fun d _ ↦ ?_⟩
      rw [← show (strat h₁ ∪ d).map π.toEmbedding = strat h₂ ∪ d.map π.toEmbedding by
        rw [Finset.map_union, hs_map]]
      refine (hPay (strat h₁ ∪ d) ((strat h₁ ∪ d).map π.toEmbedding) ⟨?_, σ, ?_⟩).symm
      · rw [Finset.map_val, Multiset.map_map]
        exact (Multiset.map_congr rfl fun c _ ↦ hrank c).symm
      · ext ⟨su, rk⟩
        simp only [mem_filter, mem_map, Equiv.coe_toEmbedding, permuteSuitEmb_apply]
        constructor
        · rintro ⟨c₀, ⟨hc₀, hrk₀⟩, hEq⟩
          have hσ : π c₀ = (su, rk) := (hnonDeuce c₀ hrk₀).trans hEq
          have hsnd : c₀.2 = rk := congrArg Prod.snd hEq
          exact ⟨⟨c₀, hc₀, hσ⟩, hsnd ▸ hrk₀⟩
        · rintro ⟨⟨c₀, hc₀, hEq⟩, hrk⟩
          have hrk₀ : c₀.2 ≠ rankTwo := fun h0 ↦
            hrk ((congrArg Prod.snd hEq).symm.trans ((hrank c₀).trans h0))
          exact ⟨c₀, ⟨hc₀, hrk₀⟩, (hnonDeuce c₀ hrk₀).symm.trans hEq⟩
  exact videoPoker_isCondIID_classSigma deucesWildHandEquivSetoid payout strat n hInv.1 hInv.2

/-! ### Specialization of Equations `(16)` and `(18)–(24)` to `videoPokerMeasure strat n` -/

/-- Equation `\eqref{totalvariance}` (`(16)`) for `n`-play video poker. -/
theorem vp_variance_eq_vDeal_add_vDraw (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (hn : 1 ≤ n) :
    Var[vpReturn payout strat ⟨0, hn⟩; videoPokerMeasure strat n] =
      vDeal (classSigma equiv n) (vpReturn payout strat ⟨0, hn⟩) (videoPokerMeasure strat n) +
        vDraw (classSigma equiv n) (vpReturn payout strat ⟨0, hn⟩) (videoPokerMeasure strat n) :=
  variance_eq_vDeal_add_vDraw (classSigma_le equiv n)
    (videoPokerMeasure_memLp strat n (vpReturn payout strat ⟨0, hn⟩))

/-- Equation `\eqref{ERbar}` (`(18)`): expected return per unit bet. -/
theorem vp_condIID_integral_sampleMean (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (hn : 1 ≤ n)
    (hCond : IsCondIID (classSigma equiv n) (vpReturn payout strat) (videoPokerMeasure strat n)) :
    (videoPokerMeasure strat n)[sampleMean (vpReturn payout strat)] =
      (videoPokerMeasure strat n)[vpReturn payout strat ⟨0, hn⟩] :=
  condIID_integral_sampleMean (classSigma_le equiv n) hn hCond

/-- Equation `\eqref{VarRbar-1}` (`(19)`): `Var(R̄) = V_deal + V_draw / n`. -/
theorem vp_condIID_variance_sampleMean_one (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (hn : 1 ≤ n)
    (hCond : IsCondIID (classSigma equiv n) (vpReturn payout strat) (videoPokerMeasure strat n)) :
    Var[sampleMean (vpReturn payout strat); videoPokerMeasure strat n] =
      vDeal (classSigma equiv n) (vpReturn payout strat ⟨0, hn⟩) (videoPokerMeasure strat n) +
        vDraw (classSigma equiv n) (vpReturn payout strat ⟨0, hn⟩)
          (videoPokerMeasure strat n) / (n : ℝ) :=
  condIID_variance_sampleMean_one (classSigma_le equiv n) hn hCond

/-- Equation `\eqref{VarRbar-2}` (`(20)`): `Var(R̄) = Var(R₁) - (1 - 1/n) V_draw`. -/
theorem vp_condIID_variance_sampleMean_two (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (hn : 1 ≤ n)
    (hCond : IsCondIID (classSigma equiv n) (vpReturn payout strat) (videoPokerMeasure strat n)) :
    Var[sampleMean (vpReturn payout strat); videoPokerMeasure strat n] =
      Var[vpReturn payout strat ⟨0, hn⟩; videoPokerMeasure strat n] -
        (1 - 1 / (n : ℝ)) * vDraw (classSigma equiv n) (vpReturn payout strat ⟨0, hn⟩)
          (videoPokerMeasure strat n) :=
  condIID_variance_sampleMean_two (classSigma_le equiv n) hn hCond

/-- Equation `\eqref{VarRbar-3}` (`(21)`): `Var(R̄) = Var(R₁)/n + (1 - 1/n) V_deal`. -/
theorem vp_condIID_variance_sampleMean_three (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (hn : 1 ≤ n)
    (hCond : IsCondIID (classSigma equiv n) (vpReturn payout strat) (videoPokerMeasure strat n)) :
    Var[sampleMean (vpReturn payout strat); videoPokerMeasure strat n] =
      Var[vpReturn payout strat ⟨0, hn⟩; videoPokerMeasure strat n] / (n : ℝ) +
        (1 - 1 / (n : ℝ)) * vDeal (classSigma equiv n) (vpReturn payout strat ⟨0, hn⟩)
          (videoPokerMeasure strat n) :=
  condIID_variance_sampleMean_three (classSigma_le equiv n) hn hCond

/-- Equation `\eqref{VarRbar-4}` (`(22)`): `Var(R̄) = Var(R₁)/n + (1 - 1/n) Cov(R₁, R₂)`. -/
theorem vp_condIID_variance_sampleMean_four (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (hn : 2 ≤ n)
    (hCond : IsCondIID (classSigma equiv n) (vpReturn payout strat) (videoPokerMeasure strat n)) :
    Var[sampleMean (vpReturn payout strat); videoPokerMeasure strat n] =
      Var[vpReturn payout strat ⟨0, by omega⟩; videoPokerMeasure strat n] / (n : ℝ) +
        (1 - 1 / (n : ℝ)) *
          cov[vpReturn payout strat ⟨0, by omega⟩, vpReturn payout strat ⟨1, by omega⟩;
            videoPokerMeasure strat n] :=
  condIID_variance_sampleMean_four (classSigma_le equiv n) hn hCond

/-- Equation `\eqref{VarHannum}` (`(23)`): `Var(R₁ + ⋯ + Rₙ)/n = Var(R₁) + (n - 1) V_deal`. -/
theorem vp_condIID_variance_sum_div_n (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (hn : 1 ≤ n)
    (hCond : IsCondIID (classSigma equiv n) (vpReturn payout strat) (videoPokerMeasure strat n)) :
    Var[∑ i : Fin n, vpReturn payout strat i; videoPokerMeasure strat n] / (n : ℝ) =
      Var[vpReturn payout strat ⟨0, hn⟩; videoPokerMeasure strat n] +
        ((n : ℝ) - 1) * vDeal (classSigma equiv n) (vpReturn payout strat ⟨0, hn⟩)
          (videoPokerMeasure strat n) :=
  condIID_variance_sum_div_n (classSigma_le equiv n) hn hCond

/-- Equation `\eqref{identity}` (`(24)`): `V_deal = Cov(R₁, R₂)` and nonnegativity. -/
theorem vp_vDeal_eq_covariance (equiv : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card) {n : ℕ} (hn : 2 ≤ n)
    (hCond : IsCondIID (classSigma equiv n) (vpReturn payout strat) (videoPokerMeasure strat n)) :
    vDeal (classSigma equiv n) (vpReturn payout strat ⟨0, by omega⟩) (videoPokerMeasure strat n) =
        cov[vpReturn payout strat ⟨0, by omega⟩, vpReturn payout strat ⟨1, by omega⟩;
          videoPokerMeasure strat n] ∧
      0 ≤ cov[vpReturn payout strat ⟨0, by omega⟩, vpReturn payout strat ⟨1, by omega⟩;
        videoPokerMeasure strat n] :=
  ⟨vDeal_eq_covariance (classSigma_le equiv n) hn hCond,
    covariance_nonneg_of_condIID (classSigma_le equiv n) hn hCond⟩

end EquivalenceClassAndEquations

section NonVacuity

private def acePresentPayout (h : Finset Card) : ℕ :=
  if ∃ c ∈ h, c.2 = rankAce then 1 else 0

private def holdAcesStrat (h₀ : Finset Card) : Finset Card :=
  h₀.filter fun c ↦ c.2 = rankAce

private lemma holdAcesStrat_map_permuteSuit (σ : Equiv.Perm Suit) (h₀ : Finset Card) :
    holdAcesStrat (h₀.map (permuteSuitEmb σ)) = (holdAcesStrat h₀).map (permuteSuitEmb σ) := by
  ext ⟨su, rk⟩; simp only [holdAcesStrat, mem_filter, mem_map, permuteSuitEmb_apply]
  exact ⟨fun ⟨⟨c₀, hc₀, hEq⟩, hr⟩ ↦ ⟨c₀, ⟨hc₀, (congrArg Prod.snd hEq).trans hr⟩, hEq⟩,
    fun ⟨c₀, ⟨hc₀, hr⟩, hEq⟩ ↦ ⟨⟨c₀, hc₀, hEq⟩, (congrArg Prod.snd hEq).symm.trans hr⟩⟩

private lemma acePresentPayout_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    acePresentPayout (h.map (permuteSuitEmb σ)) = acePresentPayout h := by
  simp only [acePresentPayout, mem_map, permuteSuitEmb_apply]
  congr 1; exact propext ⟨fun ⟨_, ⟨c₀, hc₀, rfl⟩, hc⟩ ↦ ⟨c₀, hc₀, hc⟩,
    fun ⟨c₀, hc₀, hc⟩ ↦ ⟨(σ c₀.1, c₀.2), ⟨c₀, hc₀, rfl⟩, hc⟩⟩

private lemma videoPoker_integral_initialHands_fn (strat : Finset Card → Finset Card) (n : ℕ)
    (g : Finset Card → ℝ) :
    (videoPokerMeasure strat n)[fun ω ↦ g ω.1] = (2598960 : ℝ)⁻¹ * ∑ h₀ ∈ initialHands, g h₀ := by
  rw [videoPokerMeasure_integral_eq_sum]
  dsimp only
  have hterm : ∀ h₀ ∈ initialHands,
      (∑ _d ∈ validDraws strat n h₀,
        ((2598960 : ℝ)⁻¹ * ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ ^ n) * g h₀) =
      (2598960 : ℝ)⁻¹ * g h₀ := fun h₀ hh₀ ↦ by
    rw [Finset.sum_const, validDraws_card, nsmul_eq_mul, Nat.cast_pow]
    have hc : ((drawCandidates h₀ (strat h₀)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (drawCandidates_nonempty hh₀ (strat h₀)).card_pos.ne'
    field_simp
    rw [one_div, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

private lemma singlePlayCondVar_nonneg (payout : Finset Card → ℕ)
    (strat : Finset Card → Finset Card) {h₀ : Finset Card} (hh₀ : h₀ ∈ initialHands) :
    0 ≤ singlePlayCondVar payout strat h₀ := by
  rw [singlePlayCondVar_def, singlePlayCondSecondMoment_def, singlePlayCondMean_def]
  let S := drawCandidates h₀ (strat h₀)
  have hc : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (drawCandidates_nonempty hh₀ _).card_pos
  let m := (S.card : ℝ)⁻¹ * ∑ d ∈ S, (payout (strat h₀ ∪ d) : ℝ)
  have hcs : 0 ≤ ∑ d ∈ S, ((payout (strat h₀ ∪ d) : ℝ) - m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : ∑ d ∈ S, ((payout (strat h₀ ∪ d) : ℝ) - m) ^ 2 =
      (∑ d ∈ S, (payout (strat h₀ ∪ d) : ℝ) ^ 2) - (S.card : ℝ) * m ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← sum_mul]
    rw [show (∑ d ∈ S, (payout (strat h₀ ∪ d) : ℝ)) = (S.card : ℝ) * m by simp [m, hc.ne']]
    ring
  rw [hid] at hcs
  have hmul := mul_nonneg (inv_nonneg.mpr hc.le) hcs
  rwa [mul_sub, show (S.card : ℝ)⁻¹ * ((S.card : ℝ) * m ^ 2) = m ^ 2 by field_simp [hc.ne']] at hmul

/-- Joint non-vacuity check on `videoPokerMeasure`: for `n = 2`, `holdAcesStrat` and
`acePresentPayout` satisfy `IsCondIID (classSigma handEquivSetoid 2)`, `IsExchangeable`,
agreement of `vDeal`/`vDraw` with `dealSigma`, strictly positive `vDeal` and `vDraw`, and strict
variance reduction `Var(sampleMean) < Var(R₁)`. -/
theorem videoPoker_nonvacuity :
    ∃ (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card),
      (∀ h₀ ∈ initialHands, strat h₀ ⊆ h₀) ∧
      IsCondIID (classSigma handEquivSetoid 2) (vpReturn payout strat)
        (videoPokerMeasure strat 2) ∧
      IsExchangeable (vpReturn payout strat) (videoPokerMeasure strat 2) ∧
      vDeal (classSigma handEquivSetoid 2) (vpReturn payout strat 0) (videoPokerMeasure strat 2) =
        vDeal (dealSigma 2) (vpReturn payout strat 0) (videoPokerMeasure strat 2) ∧
      vDraw (classSigma handEquivSetoid 2) (vpReturn payout strat 0) (videoPokerMeasure strat 2) =
        vDraw (dealSigma 2) (vpReturn payout strat 0) (videoPokerMeasure strat 2) ∧
      0 < vDeal (classSigma handEquivSetoid 2) (vpReturn payout strat 0)
        (videoPokerMeasure strat 2) ∧
      0 < vDraw (classSigma handEquivSetoid 2) (vpReturn payout strat 0)
        (videoPokerMeasure strat 2) ∧
      Var[sampleMean (vpReturn payout strat); videoPokerMeasure strat 2] <
        Var[vpReturn payout strat 0; videoPokerMeasure strat 2] := by
  let μ := videoPokerMeasure holdAcesStrat 2
  let R : Fin 2 → VideoPokerOmega 2 → ℝ := vpReturn acePresentPayout holdAcesStrat
  have hSub : ∀ h₀ ∈ initialHands, holdAcesStrat h₀ ⊆ h₀ := fun _ _ ↦ Finset.filter_subset _ _
  have hCond := videoPoker_isCondIID_handEquiv acePresentPayout holdAcesStrat 2 hSub
    (fun σ h₀ _ ↦ holdAcesStrat_map_permuteSuit σ h₀)
    (fun σ h _ ↦ acePresentPayout_map_permuteSuit σ h)
  have hEx := videoPoker_isExchangeable acePresentPayout holdAcesStrat 2
  have hInv := equivInvariant_of_cardPerm handEquivSetoid acePresentPayout holdAcesStrat
    fun h₁ _ _ _ heq ↦ by
      rcases heq with ⟨σ, rfl⟩
      refine ⟨permuteSuitEquiv σ, rfl, (holdAcesStrat_map_permuteSuit σ h₁).symm, fun d _ ↦ ?_⟩
      rw [← show (holdAcesStrat h₁ ∪ d).map (permuteSuitEmb σ) =
          holdAcesStrat (h₁.map (permuteSuitEmb σ)) ∪ d.map (permuteSuitEquiv σ).toEmbedding by
        rw [Finset.map_union, holdAcesStrat_map_permuteSuit]; rfl]
      exact acePresentPayout_map_permuteSuit σ _
  have hvDeal_eq : vDeal (classSigma handEquivSetoid 2) (R 0) μ = vDeal (dealSigma 2) (R 0) μ :=
    videoPoker_vDeal_classSigma_eq_dealSigma handEquivSetoid acePresentPayout holdAcesStrat 0 hInv.1
  have hvDraw_eq : vDraw (classSigma handEquivSetoid 2) (R 0) μ = vDraw (dealSigma 2) (R 0) μ :=
    videoPoker_vDraw_classSigma_eq_dealSigma handEquivSetoid acePresentPayout holdAcesStrat 0 hInv.1
  let h₁ : Finset Card := {cardClub rankAce, cardClub rankTwo, cardClub rankThree,
    cardClub rankFour, cardClub rankFive}
  let h₂ : Finset Card := {cardClub rankTwo, cardClub rankThree, cardClub rankFour,
    cardClub rankFive, cardClub rankSix}
  let dWin : Finset Card := {cardSpade rankAce, cardDiamond rankTwo, cardDiamond rankThree,
    cardDiamond rankFour, cardDiamond rankFive}
  let dLose : Finset Card := {cardSpade rankSeven, cardSpade rankEight, cardSpade rankNine,
    cardSpade rankTen, cardSpade rankJack}
  have hh₁ : h₁ ∈ initialHands := by rw [mem_initialHands]; decide
  have hh₂ : h₂ ∈ initialHands := by rw [mem_initialHands]; decide
  have hdWin : dWin ∈ drawCandidates h₂ (holdAcesStrat h₂) := by rw [mem_drawCandidates]; decide
  have hdLose : dLose ∈ drawCandidates h₂ (holdAcesStrat h₂) := by rw [mem_drawCandidates]; decide
  have hmean_h₁ : singlePlayCondMean acePresentPayout holdAcesStrat h₁ = 1 := by
    rw [singlePlayCondMean_def]
    have hterm : ∀ d ∈ drawCandidates h₁ (holdAcesStrat h₁),
        (acePresentPayout (holdAcesStrat h₁ ∪ d) : ℝ) = 1 := fun d _ ↦ by
      have ha : cardClub rankAce ∈ holdAcesStrat h₁ ∪ d := mem_union_left d (by decide)
      have hp : acePresentPayout (holdAcesStrat h₁ ∪ d) = 1 := by
        simp only [acePresentPayout]
        exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨cardClub rankAce, ha, rfl⟩ hn
      rw [hp, Nat.cast_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (drawCandidates_nonempty hh₁ _).card_pos.ne')
  let S := drawCandidates h₂ (holdAcesStrat h₂)
  have hc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (drawCandidates_nonempty hh₂ _).card_pos
  have hmean_h₂_lt : singlePlayCondMean acePresentPayout holdAcesStrat h₂ < 1 := by
    rw [singlePlayCondMean_def]
    have hsum_lt : (∑ d ∈ S, (acePresentPayout (holdAcesStrat h₂ ∪ d) : ℝ)) < ∑ _d ∈ S, (1 : ℝ) :=
      Finset.sum_lt_sum (fun d _ ↦ by simp only [acePresentPayout]; split_ifs <;> norm_num)
        ⟨dLose, hdLose, by
          have h0 : acePresentPayout (holdAcesStrat h₂ ∪ dLose) = 0 := by decide
          simp [h0]⟩
    calc (S.card : ℝ)⁻¹ * ∑ d ∈ S, (acePresentPayout (holdAcesStrat h₂ ∪ d) : ℝ)
        < (S.card : ℝ)⁻¹ * ∑ _d ∈ S, (1 : ℝ) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hc_pos)
      _ = 1 := by simp [hc_pos.ne']
  have hmean_h₂_pos : 0 < singlePlayCondMean acePresentPayout holdAcesStrat h₂ := by
    rw [singlePlayCondMean_def]
    refine mul_pos (inv_pos.mpr hc_pos)
      (Finset.sum_pos' (fun d _ ↦ Nat.cast_nonneg _) ⟨dWin, hdWin, ?_⟩)
    have h1 : acePresentPayout (holdAcesStrat h₂ ∪ dWin) = 1 := by decide
    simp [h1]
  have hvDeal_pos : 0 < vDeal (classSigma handEquivSetoid 2) (R 0) μ := by
    rw [hvDeal_eq, vDeal_def, variance_congr (videoPoker_condExp_vpReturn_dealSigma _ _ 0)]
    let f : VideoPokerOmega 2 → ℝ := fun ω ↦ singlePlayCondMean acePresentPayout holdAcesStrat ω.1
    rw [variance_eq_integral (videoPokerMeasure_memLp holdAcesStrat 2 f).aemeasurable]
    change 0 < μ[fun ω ↦ (f ω - μ[f]) ^ 2]
    rw [videoPoker_integral_initialHands_fn holdAcesStrat 2
      (fun h₀ ↦ (singlePlayCondMean acePresentPayout holdAcesStrat h₀ - μ[f]) ^ 2)]
    have hex : ∃ h₀ ∈ initialHands,
        0 < (singlePlayCondMean acePresentPayout holdAcesStrat h₀ - μ[f]) ^ 2 := by
      by_cases hne1 : singlePlayCondMean acePresentPayout holdAcesStrat h₁ = μ[f]
      · refine ⟨h₂, hh₂, sq_pos_iff.mpr (sub_ne_zero.mpr (by linarith))⟩
      · exact ⟨h₁, hh₁, sq_pos_iff.mpr (sub_ne_zero.mpr hne1)⟩
    exact mul_pos (by norm_num) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) hex)
  have hvDraw_pos : 0 < vDraw (classSigma handEquivSetoid 2) (R 0) μ := by
    rw [hvDraw_eq, vDraw_def, integral_congr_ae (videoPoker_condVar_vpReturn_dealSigma _ _ 0),
      videoPoker_integral_initialHands_fn]
    have hm2 : singlePlayCondSecondMoment acePresentPayout holdAcesStrat h₂ =
        singlePlayCondMean acePresentPayout holdAcesStrat h₂ := by
      simp only [singlePlayCondSecondMoment_def, singlePlayCondMean_def]
      congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [acePresentPayout]; split_ifs <;> norm_num
    have hvar_pos : 0 < singlePlayCondVar acePresentPayout holdAcesStrat h₂ := by
      rw [singlePlayCondVar_def, hm2]; nlinarith
    exact mul_pos (by norm_num) (Finset.sum_pos'
      (fun h₀ hh₀ ↦ singlePlayCondVar_nonneg _ _ hh₀) ⟨h₂, hh₂, hvar_pos⟩)
  have hvar_lt : Var[sampleMean R; μ] < Var[R 0; μ] := by
    have h2 := vp_condIID_variance_sampleMean_two handEquivSetoid acePresentPayout holdAcesStrat
      (n := 2) (by omega) hCond
    simp only [Fin.zero_eta] at h2; rw [h2]; norm_num; linarith
  exact ⟨acePresentPayout, holdAcesStrat, hSub, hCond, hEx, hvDeal_eq, hvDraw_eq,
    hvDeal_pos, hvDraw_pos, hvar_lt⟩

end NonVacuity

end Papers.arxiv_2409_03607
