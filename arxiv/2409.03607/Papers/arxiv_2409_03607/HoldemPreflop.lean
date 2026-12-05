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

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2409_03607.ExchangeabilityVariance
public import Papers.arxiv_2409_03607.HoldemPreflopClass
public import Papers.arxiv_2409_03607.HoldemPreflopData
public import Papers.arxiv_2409_03607.HoldemPreflopSpace
public import Papers.arxiv_2409_03607.PokerHands
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Section 2.3: Five Cards to Come (Example 4 and Table 5)

This module formalizes Section 2.3 ("Five cards to come"), Example 4, and Table 5 of Stewart N.
Ethier, "Variance reduction in Texas hold'em and in video poker"
(`arXiv:2409.03607`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ex5BoardSF6_counterexample`, `bestHand7_all_nonKing_clubSF_tie`: the board straight-flush
  discrepancy on `{6♣, 5♣, 4♣, 3♣, 2♣}` and all 7 non-King-high club straight flushes (`6-2`
  through `Q-8`), giving `14` board straight-flush ties per player out of `37224` (`37210` true
  `bestHand7` wins vs `37224 / 1712304 = 1 / 46`).
- `isExchangeable_paperRunReturn`, `paperRunReturn_dist`, `paperRunReturn_jointDist`,
  `integral_paperRunReturn`, `variance_paperRunReturn`, `covariance_paperRunReturn`, `mean_AAvAA`,
  `var_AAvAA`, `table4_AAvAA`: exchangeable `n`-run model (`1 ≤ n ≤ 9`), `\eqref{Rdist}`,
  `\eqref{jointdist}`, `\eqref{mean-AAvAA}`, `\eqref{Var-AAvAA}`, and Table 5 6-decimal bounds.
- `actualRunReturn_dist`, `actualRunReturn_mean`, `variance_actualRunReturn`: exact actual
  `bestHand7` single-run distribution (`37210 / 1712304`, `1637884 / 1712304`, `37210 / 1712304`),
  mean (`1 / 2`), and repaired variance (`18605 / 1712304 ≠ 1 / 92`).

Source discrepancies: `main.tex:278` / `\eqref{Rdist}` claims that 4 or more cards of one suit
always give
the player holding the ace of that suit the win (`37224 / 1712304 = 1 / 46`), overlooking the 7
non-King-high board straight flushes in each suit (`14` per player), where both players play the
board straight flush and tie (`37210 / 1712304` wins, variance `18605 / 1712304 ≠ 1 / 92`).
-/

public section

namespace Papers.arxiv_2409_03607

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### Board Straight-Flush Discrepancy on Actual `bestHand7` -/

/-- The 6-high club straight-flush board `{6♣, 5♣, 4♣, 3♣, 2♣}` (`= clubStraightBoard 0`). -/
def ex5BoardSF6 : Finset Card :=
  {cardClub rankSix, cardClub rankFive, cardClub rankFour, cardClub rankThree, cardClub rankTwo}

theorem ex5BoardSF6_eq : ex5BoardSF6 = clubStraightBoard 0 := by
  rw [ex5BoardSF6, clubStraightBoard_def]
  decide

/-- Counterexample to the sufficiency half of line 278: on `{6♣, 5♣, 4♣, 3♣, 2♣}`, there are 5
clubs (`max(i,j) = 5 ≥ 4`), yet both players play the board 6-high straight flush and tie! -/
theorem ex5BoardSF6_counterexample :
    ex5BoardSF6 ∈ ex5Rem48.powersetCard 5 ∧
      4 ≤ max (suitCounts ex5BoardSF6 0) (suitCounts ex5BoardSF6 1) ∧
      bestHand7 (ex5P1 ∪ ex5BoardSF6) = bestHand7 (ex5P2 ∪ ex5BoardSF6) := by
  rw [ex5BoardSF6_eq]
  refine ⟨mem_powersetCard_clubStraightBoard 0, ?_, bestHand7_clubStraightBoard_tie_of_lt_seven 0⟩
  have hc := suitCounts_clubStraightBoard_zero 0
  omega

/-- All 7 non-King-high club straight-flush boards (`6-2` through `Q-8`) tie, whereas the
King-high board (`K-Q-J-10-9`) wins for Player 1; hence actual `bestHand7` wins are
`37224 - 2 * 7 = 37210` out of `1712304` rather than `37224 / 1712304 = 1 / 46`. -/
theorem bestHand7_all_nonKing_clubSF_tie :
    (∀ k : Fin 7, clubStraightBoard k.castSucc ∈ ex5Rem48.powersetCard 5 ∧
      suitCounts (clubStraightBoard k.castSucc) 0 = 5 ∧
      bestHand7 (ex5P1 ∪ clubStraightBoard k.castSucc) =
        bestHand7 (ex5P2 ∪ clubStraightBoard k.castSucc)) ∧
      bestHand7 (ex5P2 ∪ clubStraightBoard 7) < bestHand7 (ex5P1 ∪ clubStraightBoard 7) ∧
      ((37224 - 2 * 7 : ℕ) : ℝ) / (Nat.choose 48 5 : ℝ) = 37210 / 1712304 ∧
      (37224 : ℝ) / (Nat.choose 48 5 : ℝ) = 1 / 46 := by
  refine ⟨fun k => ⟨mem_powersetCard_clubStraightBoard k.castSucc,
    suitCounts_clubStraightBoard_zero k.castSucc,
    bestHand7_clubStraightBoard_tie_of_lt_seven k⟩,
    bestHand7_clubStraightBoard_seven_lt, ?_, ?_⟩
  · have h48 : Nat.choose 48 5 = 1712304 := by decide
    rw [h48]; norm_num
  · have h48 : Nat.choose 48 5 = 1712304 := by decide
    rw [h48]; norm_num


/-! ### Return Random Variables, Exchangeability, Distributions, and Table 5 -/

/-- Paper's single-run return (`1`, `1/2`, or `0`) as a function of the board suit-count tuple
`t = (i, j, k, l)`. -/
noncomputable def paperSuitReturn (t : Fin 4 → ℕ) : ℝ :=
  if 4 ≤ t 0 ∨ 4 ≤ t 1 then 1 else if 4 ≤ t 2 ∨ 4 ≤ t 3 then 0 else 1 / 2

theorem paperSuitReturn_def (t : Fin 4 → ℕ) :
    paperSuitReturn t =
      if 4 ≤ t 0 ∨ 4 ≤ t 1 then 1 else if 4 ≤ t 2 ∨ 4 ≤ t 3 then 0 else 1 / 2 := by
  rfl

private lemma paperSuitReturn_cases (t : Fin 4 → ℕ) :
    paperSuitReturn t = 1 ∨ paperSuitReturn t = 1 / 2 ∨ paperSuitReturn t = 0 := by
  rw [paperSuitReturn_def]
  split_ifs <;> simp

/-- Player 1's return on run `i` in an `n`-run preflop deal under the paper's suit-count rule. -/
noncomputable def paperRunReturn (n : ℕ) (i : Fin n) (b : Fin n → Finset Card) : ℝ :=
  paperSuitReturn (suitCounts (b i))

theorem paperRunReturn_def (n : ℕ) (i : Fin n) (b : Fin n → Finset Card) :
    paperRunReturn n i b = paperSuitReturn (suitCounts (b i)) := by
  rfl

/-- Actual `bestHand7`-based return (`1`, `1/2`, or `0`) on a single 5-card board `b`. -/
noncomputable def actualBoardReturn (b : Finset Card) : ℝ :=
  if bestHand7 (ex5P2 ∪ b) < bestHand7 (ex5P1 ∪ b) then 1
  else if bestHand7 (ex5P1 ∪ b) = bestHand7 (ex5P2 ∪ b) then 1 / 2 else 0

theorem actualBoardReturn_def (b : Finset Card) :
    actualBoardReturn b =
      if bestHand7 (ex5P2 ∪ b) < bestHand7 (ex5P1 ∪ b) then 1
      else if bestHand7 (ex5P1 ∪ b) = bestHand7 (ex5P2 ∪ b) then 1 / 2 else 0 := by
  rfl

private lemma actualBoardReturn_cases (b : Finset Card) :
    actualBoardReturn b = 1 ∨ actualBoardReturn b = 1 / 2 ∨ actualBoardReturn b = 0 := by
  rw [actualBoardReturn_def]
  split_ifs <;> simp

/-- Player 1's actual `bestHand7`-based return on run `i` in an `n`-run preflop deal. -/
noncomputable def actualRunReturn (n : ℕ) (i : Fin n) (b : Fin n → Finset Card) : ℝ :=
  actualBoardReturn (b i)

theorem actualRunReturn_def (n : ℕ) (i : Fin n) (b : Fin n → Finset Card) :
    actualRunReturn n i b = actualBoardReturn (b i) := by
  rfl

private lemma isExchangeable_coordFun {n : ℕ} (f : Finset Card → ℝ) :
    IsExchangeable (fun i (b : Fin n → Finset Card) => f (b i)) (runsMeasure n) := by
  intro σ
  have hm : Measurable (fun (b : Fin n → Finset Card) (i : Fin n) => f (b i)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (i : Fin n) => f (b i))
      fun i => measurable_of_countable (f := fun (b : Fin n → Finset Card) => f (b i))
  have hmσ : Measurable (fun (b : Fin n → Finset Card) (i : Fin n) => f (b (σ i))) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (i : Fin n) => f (b (σ i)))
      fun i => measurable_of_countable (f := fun (b : Fin n → Finset Card) => f (b (σ i)))
  have hm_perm : Measurable (fun (b : Fin n → Finset Card) (i : Fin n) => b (σ i)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (i : Fin n) => b (σ i))
      fun i => measurable_pi_apply (σ i)
  refine ⟨hmσ.aemeasurable, hm.aemeasurable, ?_⟩
  change (runsMeasure n).map ((fun (b : Fin n → Finset Card) (i : Fin n) => f (b i)) ∘
    (fun (b : Fin n → Finset Card) (i : Fin n) => b (σ i))) =
    (runsMeasure n).map (fun (b : Fin n → Finset Card) (i : Fin n) => f (b i))
  rw [← Measure.map_map hm hm_perm, perm_map_runsMeasure σ]

/-- The `n`-run return sequence `(R_1, ..., R_n)` is exchangeable for every `n` (`1 ≤ n ≤ 9`). -/
theorem isExchangeable_paperRunReturn (n : ℕ) :
    IsExchangeable (paperRunReturn n) (runsMeasure n) := by
  have h : paperRunReturn n = fun i b => paperSuitReturn (suitCounts (b i)) := by
    ext i b; rw [paperRunReturn_def]
  rw [h]
  exact isExchangeable_coordFun (n := n) (fun b => paperSuitReturn (suitCounts b))

/-- The actual `bestHand7` `n`-run return sequence is also exchangeable for every `n`. -/
theorem isExchangeable_actualRunReturn (n : ℕ) :
    IsExchangeable (actualRunReturn n) (runsMeasure n) := by
  have h : actualRunReturn n = fun i b => actualBoardReturn (b i) := by
    ext i b; rfl
  rw [h]
  exact isExchangeable_coordFun (n := n) actualBoardReturn

/-- Bridge to `TauCeti.Probability.ExchangeableAt` for the preflop `n`-run returns. -/
theorem exchangeableAt_paperRunReturn (n : ℕ) :
    TauCeti.Probability.ExchangeableAt (runsMeasure n)
      (fun k b => if hk : k < n then paperRunReturn n ⟨k, hk⟩ b else 0) n := by
  have h := (isExchangeable_iff_exchangeableAt (n := n) (μ := runsMeasure n)
    (R := fun k b => if hk : k < n then paperRunReturn n ⟨k, hk⟩ b else 0)).mp
  refine (h ?_).1
  simpa using isExchangeable_paperRunReturn n

private lemma paperSuitReturn_eq_one_iff {t : Fin 4 → ℕ} :
    paperSuitReturn t = 1 ↔ 4 ≤ t 0 ∨ 4 ≤ t 1 := by
  rw [paperSuitReturn_def]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

private lemma paperSuitReturn_eq_zero_iff {t : Fin 4 → ℕ} (ht : t ∈ suitSimplex) :
    paperSuitReturn t = 0 ↔ 4 ≤ t 2 ∨ 4 ≤ t 3 := by
  have hsum : t 0 + t 1 + t 2 + t 3 = 5 := by
    simpa [Fin.sum_univ_four] using (mem_suitSimplex_iff t).mp ht
  rw [paperSuitReturn_def]
  split_ifs with h1 h2
  · norm_num; omega
  · simp [h2]
  · simp [h2]

private lemma paperSuitReturn_eq_half_iff {t : Fin 4 → ℕ} (ht : t ∈ suitSimplex) :
    paperSuitReturn t = 1 / 2 ↔ ∀ i : Fin 4, t i ≤ 3 := by
  have hsum : t 0 + t 1 + t 2 + t 3 = 5 := by
    simpa [Fin.sum_univ_four] using (mem_suitSimplex_iff t).mp ht
  rw [paperSuitReturn_def]
  split_ifs with h1 h2
  · constructor <;> intro h
    · norm_num at h
    · have := h 0; have := h 1; omega
  · constructor <;> intro h
    · norm_num at h
    · have := h 2; have := h 3; omega
  · constructor <;> intro _
    · intro i; fin_cases i <;> dsimp <;> omega
    · rfl

/-- Single-run return distribution `\eqref{Rdist}` on `ex5SuitDist` (`1/46, 44/46, 1/46`). -/
theorem paperSuitReturn_dist :
    ex5SuitDist.real {t | paperSuitReturn t = 1} = 1 / 46 ∧
      ex5SuitDist.real {t | paperSuitReturn t = 1 / 2} = 44 / 46 ∧
      ex5SuitDist.real {t | paperSuitReturn t = 0} = 1 / 46 := by
  have heval : ∀ P : (Fin 4 → ℕ) → Prop, [DecidablePred P] →
      ex5SuitDist.real {t | P t} =
        ((∑ t ∈ suitSimplex with P t, suitWeightNat (fun _ => 12) t : ℕ) : ℝ) /
          (Nat.choose 48 5 : ℝ) := by
    intro P _
    rw [measureReal_def, ex5SuitDist_def,
      TauCeti.Probability.multivariateHypergeometricMeasure_def,
      ← Finset.sum_coe_sort, ← Measure.sum_fintype,
      Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype,
      Finset.sum_coe_sort_eq_attach]
    refine (?_ : _ = (∑ x ∈ Finset.piAntidiag Finset.univ 5,
      (TauCeti.Probability.multivariateHypergeometricWeight (fun _ : Fin 4 => 12) x •
        Measure.dirac x) {t | P t}).toReal).trans ?_
    · congr 1
      convert Finset.sum_attach (Finset.piAntidiag Finset.univ 5)
        (fun x : Fin 4 → ℕ =>
          (TauCeti.Probability.multivariateHypergeometricWeight (fun _ : Fin 4 => 12) x •
            Measure.dirac x) {t | P t})
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete),
      Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [ENNReal.toReal_sum fun t _ => by
      split_ifs <;> simp [TauCeti.Probability.multivariateHypergeometricWeight_ne_top]]
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, ← Finset.sum_filter]
    have h48 : ∑ _i : Fin 4, (12 : ℕ) = 48 := by decide
    have hden : ∀ t ∈ (Finset.piAntidiag Finset.univ 5).filter P,
        ((∑ _i : Fin 4, (12 : ℕ)).choose (∑ i : Fin 4, t i) : ℝ) = (Nat.choose 48 5 : ℝ) := by
      intro t ht
      rw [h48, (mem_suitSimplex_iff t).mp (by
        rw [suitSimplex_def]
        exact (mem_filter.mp ht).1)]
    rw [Finset.sum_congr rfl fun t ht => by
      rw [TauCeti.Probability.multivariateHypergeometricWeight_toReal (fun _ => 12) t,
        hden t ht, Fin.prod_univ_four], suitSimplex_def]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, suitWeightNat_def, Fin.prod_univ_four]
    norm_cast
  have h48 : Nat.choose 48 5 = 1712304 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [heval, Finset.filter_congr (fun t _ => paperSuitReturn_eq_one_iff),
      sum_suitSimplex_p1Win, h48]
    norm_num
  · rw [heval, Finset.filter_congr (fun t ht => paperSuitReturn_eq_half_iff ht),
      sum_suitSimplex_tie, h48]
    norm_num
  · rw [heval, Finset.filter_congr (fun t ht => paperSuitReturn_eq_zero_iff ht),
      sum_suitSimplex_p2Win, h48]
    norm_num

/-- Single-run return distribution `\eqref{Rdist}` on `runsMeasure n` for `1 ≤ n ≤ 9`. -/
theorem paperRunReturn_dist {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) :
    (runsMeasure n).real {b | paperRunReturn n i b = 1} = 1 / 46 ∧
      (runsMeasure n).real {b | paperRunReturn n i b = 1 / 2} = 44 / 46 ∧
      (runsMeasure n).real {b | paperRunReturn n i b = 0} = 1 / 46 := by
  have hm : Measurable (fun b : Fin n → Finset Card => suitCounts (b i)) :=
    measurable_of_countable _
  have hpush : ∀ r : ℝ, (runsMeasure n).real {b | paperRunReturn n i b = r} =
      ex5SuitDist.real {t | paperSuitReturn t = r} := by
    intro r
    have hmap := congrArg (fun μ : Measure (Fin 4 → ℕ) => μ.real {t | paperSuitReturn t = r})
      (map_runsMeasure_suitCounts hn i)
    rw [measureReal_def, Measure.map_apply hm MeasurableSet.of_discrete] at hmap
    simpa [measureReal_def, paperRunReturn_def] using hmap
  simpa only [hpush] using paperSuitReturn_dist

private lemma validRuns2_real_pair (P Q : (Fin 4 → ℕ) → Prop) [DecidablePred P] [DecidablePred Q] :
    (runsMeasure 2).real {b | P (suitCounts (b 0)) ∧ Q (suitCounts (b 1))} =
      ((∑ t₁ ∈ suitSimplex with P t₁, ∑ t₂ ∈ suitSimplex with Q t₂,
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂ : ℕ) : ℝ) /
          1648260405792 := by
  classical
  rw [measureReal_def, runsMeasure_def, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, validRuns_card_two]
  simp only [Set.mem_ofPred_eq]
  congr 1
  norm_cast
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (validRuns 2).filter (fun b => P (suitCounts (b 0)) ∧ Q (suitCounts (b 1))))
    (t := (suitSimplex.filter P) ×ˢ (suitSimplex.filter Q))
    (f := fun b => (suitCounts (b 0), suitCounts (b 1)))
    fun b hb => by
      have hb' := mem_filter.mp hb
      have hvr := mem_validRuns_iff.mp hb'.1
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨(mem_suitSimplex_iff _).mpr
          (by rw [sum_suitCounts_eq_card, (mem_powersetCard.mp (hvr.1 0)).2]), hb'.2.1⟩,
         mem_filter.mpr ⟨(mem_suitSimplex_iff _).mpr
          (by rw [sum_suitCounts_eq_card, (mem_powersetCard.mp (hvr.1 1)).2]), hb'.2.2⟩⟩
  rw [hfib, Finset.sum_product]
  refine Finset.sum_congr rfl fun t₁ ht₁ => Finset.sum_congr rfl fun t₂ ht₂ => ?_
  have ht₁' := mem_filter.mp ht₁
  have ht₂' := mem_filter.mp ht₂
  have heq_f : ((validRuns 2).filter (fun b => P (suitCounts (b 0)) ∧ Q (suitCounts (b 1)))).filter
      (fun b => (suitCounts (b 0), suitCounts (b 1)) = (t₁, t₂)) =
      (validRuns 2).filter (fun b => suitCounts (b 0) = t₁ ∧ suitCounts (b 1) = t₂) := by
    ext b
    simp only [mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hb, _⟩, h1, h2⟩; exact ⟨hb, h1, h2⟩
    · rintro ⟨hb, rfl, rfl⟩; exact ⟨⟨hb, ht₁'.2, ht₂'.2⟩, rfl, rfl⟩
  rw [heq_f, card_filter_validRuns_two_suitCounts,
    ite_eq_left_iff.mpr (fun h => absurd ⟨ht₁'.1, ht₂'.1⟩ h)]

private lemma runsMeasure_real_pair_eq {n : ℕ} (hn : 5 * n ≤ 48) {i j : Fin n} (hij : i ≠ j)
    (u v : ℝ) :
    (runsMeasure n).real {b | paperRunReturn n i b = u ∧ paperRunReturn n j b = v} =
      (runsMeasure 2).real {b | paperRunReturn 2 0 b = u ∧ paperRunReturn 2 1 b = v} := by
  have hm1 : Measurable (fun b : Fin n → Finset Card => (b i, b j)) :=
    measurable_of_countable _
  have hm2 : Measurable (fun b : Fin 2 → Finset Card => (b 0, b 1)) :=
    measurable_of_countable _
  have hs : MeasurableSet {p : Finset Card × Finset Card |
      paperSuitReturn (suitCounts p.1) = u ∧ paperSuitReturn (suitCounts p.2) = v} :=
    MeasurableSet.of_discrete
  rw [measureReal_def, measureReal_def]
  have hmap := congrArg (fun μ : Measure (Finset Card × Finset Card) =>
    μ {p | paperSuitReturn (suitCounts p.1) = u ∧ paperSuitReturn (suitCounts p.2) = v})
    (map_runsMeasure_pair hn hij)
  rw [Measure.map_apply hm1 hs, Measure.map_apply hm2 hs] at hmap
  simpa [paperRunReturn_def] using congrArg ENNReal.toReal hmap

private lemma runsMeasure_two_pair_symm (u v : ℝ) :
    (runsMeasure 2).real {b | paperRunReturn 2 0 b = u ∧ paperRunReturn 2 1 b = v} =
      (runsMeasure 2).real {b | paperRunReturn 2 0 b = v ∧ paperRunReturn 2 1 b = u} := by
  simpa [and_comm] using
    (runsMeasure_real_pair_eq (n := 2) (by decide) (i := 1) (j := 0) (by decide) u v).symm

private lemma runsMeasure_two_row_sum {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) (u : ℝ)
    {j : Fin n} :
    (runsMeasure n).real {b | paperRunReturn n i b = u} =
      (runsMeasure n).real {b | paperRunReturn n i b = u ∧ paperRunReturn n j b = 1} +
        (runsMeasure n).real {b | paperRunReturn n i b = u ∧ paperRunReturn n j b = 1 / 2} +
        (runsMeasure n).real {b | paperRunReturn n i b = u ∧ paperRunReturn n j b = 0} := by
  let A1 := {b : Fin n → Finset Card | paperRunReturn n i b = u ∧ paperRunReturn n j b = 1}
  let A2 := {b : Fin n → Finset Card | paperRunReturn n i b = u ∧ paperRunReturn n j b = 1 / 2}
  let A3 := {b : Fin n → Finset Card | paperRunReturn n i b = u ∧ paperRunReturn n j b = 0}
  have hpart : {b : Fin n → Finset Card | paperRunReturn n i b = u} = A1 ∪ (A2 ∪ A3) := by
    ext b
    simp only [Set.mem_union, Set.mem_ofPred_eq, A1, A2, A3]
    constructor
    · intro h
      rcases paperSuitReturn_cases (suitCounts (b j)) with h1 | h2 | h3
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (Or.inl ⟨h, h2⟩)
      · exact Or.inr (Or.inr ⟨h, h3⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd2 : Disjoint A2 A3 := Set.disjoint_left.mpr fun b hb2 hb3 => by
    have : (1 / 2 : ℝ) = 0 := hb2.2.symm.trans hb3.2; norm_num at this
  have hd1 : Disjoint A1 (A2 ∪ A3) := Set.disjoint_left.mpr fun b hb1 hb23 => by
    rcases hb23 with hb2 | hb3
    · have : (1 : ℝ) = 1 / 2 := hb1.2.symm.trans hb2.2; norm_num at this
    · have : (1 : ℝ) = 0 := hb1.2.symm.trans hb3.2; norm_num at this
  have := isProbabilityMeasure_runsMeasure hn
  rw [hpart, measureReal_union hd1 (MeasurableSet.of_discrete.union MeasurableSet.of_discrete),
    measureReal_union hd2 MeasurableSet.of_discrete]
  ring

private lemma runsMeasure_two_pair_eq_sum (u v : ℝ) (P Q : (Fin 4 → ℕ) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hP : ∀ t ∈ suitSimplex, paperSuitReturn t = u ↔ P t)
    (hQ : ∀ t ∈ suitSimplex, paperSuitReturn t = v ↔ Q t) :
    (runsMeasure 2).real {b | paperRunReturn 2 0 b = u ∧ paperRunReturn 2 1 b = v} =
      ((∑ t₁ ∈ suitSimplex with P t₁, ∑ t₂ ∈ suitSimplex with Q t₂,
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂ : ℕ) : ℝ) /
          1648260405792 := by
  classical
  have hset : (validRuns 2 : Set (Fin 2 → Finset Card)) ∩
      {b : Fin 2 → Finset Card | paperRunReturn 2 0 b = u ∧ paperRunReturn 2 1 b = v} =
      (validRuns 2 : Set (Fin 2 → Finset Card)) ∩
        {b | P (suitCounts (b 0)) ∧ Q (suitCounts (b 1))} := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_coe, mem_validRuns_iff]
    constructor
    · rintro ⟨hvr, hu, hv⟩
      have hs0 : suitCounts (b 0) ∈ suitSimplex := (mem_suitSimplex_iff _).mpr
        (by rw [sum_suitCounts_eq_card, (mem_powersetCard.mp (hvr.1 0)).2])
      have hs1 : suitCounts (b 1) ∈ suitSimplex := (mem_suitSimplex_iff _).mpr
        (by rw [sum_suitCounts_eq_card, (mem_powersetCard.mp (hvr.1 1)).2])
      exact ⟨hvr, (hP _ hs0).mp hu, (hQ _ hs1).mp hv⟩
    · rintro ⟨hvr, hu, hv⟩
      have hs0 : suitCounts (b 0) ∈ suitSimplex := (mem_suitSimplex_iff _).mpr
        (by rw [sum_suitCounts_eq_card, (mem_powersetCard.mp (hvr.1 0)).2])
      have hs1 : suitCounts (b 1) ∈ suitSimplex := (mem_suitSimplex_iff _).mpr
        (by rw [sum_suitCounts_eq_card, (mem_powersetCard.mp (hvr.1 1)).2])
      exact ⟨hvr, (hP _ hs0).mpr hu, (hQ _ hs1).mpr hv⟩
  have hreal : (runsMeasure 2).real
      {b | paperRunReturn 2 0 b = u ∧ paperRunReturn 2 1 b = v} =
      (runsMeasure 2).real {b | P (suitCounts (b 0)) ∧ Q (suitCounts (b 1))} := by
    rw [measureReal_def, measureReal_def, runsMeasure_def,
      Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
    simp only [Set.mem_ofPred_eq]
    congr 4
    refine Finset.filter_congr (s := validRuns 2)
      (p := fun b => paperRunReturn 2 0 b = u ∧ paperRunReturn 2 1 b = v)
      (q := fun b => P (suitCounts (b 0)) ∧ Q (suitCounts (b 1))) fun b hb => ?_
    have hb' := Set.ext_iff.mp hset b
    simpa [hb] using hb'
  rw [hreal, validRuns2_real_pair P Q]

/-- Complete `3 × 3` joint distribution `\eqref{jointdist}` for any two distinct runs (`i ≠ j`)
when `2 ≤ n ≤ 9`. -/
theorem paperRunReturn_jointDist {n : ℕ} (hn : 5 * n ≤ 48) {i j : Fin n} (hij : i ≠ j) :
    (runsMeasure n).real {b | paperRunReturn n i b = 1 ∧ paperRunReturn n j b = 1} =
        132841 / 346856146 ∧
      (runsMeasure n).real {b | paperRunReturn n i b = 1 ∧ paperRunReturn n j b = 1 / 2} =
        7180272 / 346856146 ∧
      (runsMeasure n).real {b | paperRunReturn n i b = 1 ∧ paperRunReturn n j b = 0} =
        227238 / 346856146 ∧
      (runsMeasure n).real {b | paperRunReturn n i b = 1 / 2 ∧ paperRunReturn n j b = 1} =
        7180272 / 346856146 ∧
      (runsMeasure n).real {b | paperRunReturn n i b = 1 / 2 ∧ paperRunReturn n j b = 1 / 2} =
        317414900 / 346856146 ∧
      (runsMeasure n).real {b | paperRunReturn n i b = 1 / 2 ∧ paperRunReturn n j b = 0} =
        7180272 / 346856146 ∧
      (runsMeasure n).real {b | paperRunReturn n i b = 0 ∧ paperRunReturn n j b = 1} =
        227238 / 346856146 ∧
      (runsMeasure n).real {b | paperRunReturn n i b = 0 ∧ paperRunReturn n j b = 1 / 2} =
        7180272 / 346856146 ∧
      (runsMeasure n).real {b | paperRunReturn n i b = 0 ∧ paperRunReturn n j b = 0} =
        132841 / 346856146 := by
  simp_rw [runsMeasure_real_pair_eq hn hij]
  have h11 : (runsMeasure 2).real {b | paperRunReturn 2 0 b = 1 ∧ paperRunReturn 2 1 b = 1} =
      132841 / 346856146 := by
    rw [runsMeasure_two_pair_eq_sum 1 1 (fun t => 4 ≤ t 0 ∨ 4 ≤ t 1)
        (fun t => 4 ≤ t 0 ∨ 4 ≤ t 1) (fun _ _ => paperSuitReturn_eq_one_iff)
        (fun _ _ => paperSuitReturn_eq_one_iff),
      sum_joint_one_one]
    norm_num
  have h10 : (runsMeasure 2).real {b | paperRunReturn 2 0 b = 1 ∧ paperRunReturn 2 1 b = 0} =
      227238 / 346856146 := by
    rw [runsMeasure_two_pair_eq_sum 1 0 (fun t => 4 ≤ t 0 ∨ 4 ≤ t 1)
        (fun t => 4 ≤ t 2 ∨ 4 ≤ t 3) (fun _ _ => paperSuitReturn_eq_one_iff)
        (fun _ ht => paperSuitReturn_eq_zero_iff ht),
      sum_joint_one_zero]
    norm_num
  have h01 : (runsMeasure 2).real {b | paperRunReturn 2 0 b = 0 ∧ paperRunReturn 2 1 b = 1} =
      227238 / 346856146 := by
    rw [runsMeasure_two_pair_symm, h10]
  have h00 : (runsMeasure 2).real {b | paperRunReturn 2 0 b = 0 ∧ paperRunReturn 2 1 b = 0} =
      132841 / 346856146 := by
    rw [runsMeasure_two_pair_eq_sum 0 0 (fun t => 4 ≤ t 2 ∨ 4 ≤ t 3)
        (fun t => 4 ≤ t 2 ∨ 4 ≤ t 3) (fun _ ht => paperSuitReturn_eq_zero_iff ht)
        (fun _ ht => paperSuitReturn_eq_zero_iff ht),
      sum_joint_zero_zero]
    norm_num
  have hd2 := paperRunReturn_dist (n := 2) (by decide) 0
  have hrow1 := runsMeasure_two_row_sum (n := 2) (by decide) 0 1 (j := 1)
  have hrow0 := runsMeasure_two_row_sum (n := 2) (by decide) 0 0 (j := 1)
  have hrowH := runsMeasure_two_row_sum (n := 2) (by decide) 0 (1 / 2) (j := 1)
  have h1H : (runsMeasure 2).real {b | paperRunReturn 2 0 b = 1 ∧ paperRunReturn 2 1 b = 1 / 2} =
      7180272 / 346856146 := by linarith [hd2.1, h11, h10, hrow1]
  have h0H : (runsMeasure 2).real {b | paperRunReturn 2 0 b = 0 ∧ paperRunReturn 2 1 b = 1 / 2} =
      7180272 / 346856146 := by linarith [hd2.2.2, h01, h00, hrow0]
  have hH1 : (runsMeasure 2).real {b | paperRunReturn 2 0 b = 1 / 2 ∧ paperRunReturn 2 1 b = 1} =
      7180272 / 346856146 := by rw [runsMeasure_two_pair_symm, h1H]
  have hH0 : (runsMeasure 2).real {b | paperRunReturn 2 0 b = 1 / 2 ∧ paperRunReturn 2 1 b = 0} =
      7180272 / 346856146 := by rw [runsMeasure_two_pair_symm, h0H]
  have hHH : (runsMeasure 2).real
      {b | paperRunReturn 2 0 b = 1 / 2 ∧ paperRunReturn 2 1 b = 1 / 2} =
      317414900 / 346856146 := by linarith [hd2.2.1, hH1, hH0, hrowH]
  exact ⟨h11, h1H, h10, hH1, hHH, hH0, h01, h0H, h00⟩

private lemma integral_const_mul_indicator_eq {n : ℕ} (f : (Fin n → Finset Card) → ℝ) :
    (runsMeasure n)[f] = ((validRuns n).card : ℝ)⁻¹ * ∑ b ∈ validRuns n, f b := by
  rw [runsMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul]

private lemma sum_indicator_eq_measureReal {n : ℕ}
    (P : (Fin n → Finset Card) → Prop) [DecidablePred P] :
    ((validRuns n).card : ℝ)⁻¹ * ∑ b ∈ validRuns n, (if P b then (1 : ℝ) else 0) =
      (runsMeasure n).real {b | P b} := by
  classical
  rw [measureReal_def, runsMeasure_def, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.sum_boole, div_eq_inv_mul]
  simp only [Set.mem_ofPred_eq]

private lemma inv_card_mul_sum_const_indicator {n : ℕ}
    (P : (Fin n → Finset Card) → Prop) [DecidablePred P] (c : ℝ) :
    ((validRuns n).card : ℝ)⁻¹ * ∑ b ∈ validRuns n, c * (if P b then (1 : ℝ) else 0) =
      c * (runsMeasure n).real {b | P b} := by
  rw [← Finset.mul_sum, mul_left_comm, sum_indicator_eq_measureReal]

private lemma memLp_paperRunReturn {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) :
    MemLp (paperRunReturn n i) 2 (runsMeasure n) := by
  have := isProbabilityMeasure_runsMeasure hn
  refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun b => ?_)
  rw [Real.norm_eq_abs, paperRunReturn_def, paperSuitReturn_def]
  split_ifs <;> norm_num

/-- Expectation `E[R_i] = 1 / 2` for `1 ≤ n ≤ 9` and any `i : Fin n`. -/
theorem integral_paperRunReturn {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) :
    (runsMeasure n)[paperRunReturn n i] = 1 / 2 := by
  have hd := paperRunReturn_dist hn i
  have hsum : ∀ b : Fin n → Finset Card,
      paperRunReturn n i b =
        (1 : ℝ) * (if paperRunReturn n i b = 1 then 1 else 0) +
          (1 / 2 : ℝ) * (if paperRunReturn n i b = 1 / 2 then 1 else 0) := fun b => by
    rcases paperSuitReturn_cases (suitCounts (b i)) with h | h | h <;>
      simp [paperRunReturn_def, h]
  rw [integral_const_mul_indicator_eq, Finset.sum_congr rfl fun b _ => hsum b,
    Finset.sum_add_distrib, mul_add, inv_card_mul_sum_const_indicator,
    inv_card_mul_sum_const_indicator]
  linarith [hd.1, hd.2.1]

/-- Variance `Var(R_i) = 1 / 92` for `1 ≤ n ≤ 9` and any `i : Fin n`. -/
theorem variance_paperRunReturn {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) :
    Var[paperRunReturn n i; runsMeasure n] = 1 / 92 := by
  have := isProbabilityMeasure_runsMeasure hn
  have hmem := memLp_paperRunReturn hn i
  rw [variance_eq_sub hmem, integral_paperRunReturn hn i]
  have hd := paperRunReturn_dist hn i
  have hsq : ∀ b : Fin n → Finset Card,
      (paperRunReturn n i b) ^ 2 =
        (1 : ℝ) * (if paperRunReturn n i b = 1 then 1 else 0) +
          (1 / 4 : ℝ) * (if paperRunReturn n i b = 1 / 2 then 1 else 0) := fun b => by
    rcases paperSuitReturn_cases (suitCounts (b i)) with h | h | h
    · simp [paperRunReturn_def, h]
    · simp [paperRunReturn_def, h]; norm_num
    · simp [paperRunReturn_def, h]
  have he2 : (runsMeasure n)[paperRunReturn n i ^ 2] = 6 / 23 := by
    change (runsMeasure n)[fun b => (paperRunReturn n i b) ^ 2] = 6 / 23
    rw [integral_const_mul_indicator_eq, Finset.sum_congr rfl fun b _ => hsq b,
      Finset.sum_add_distrib, mul_add, inv_card_mul_sum_const_indicator,
      inv_card_mul_sum_const_indicator]
    linarith [hd.1, hd.2.1]
  rw [he2]
  norm_num

/-- Pairwise covariance `Cov(R_i, R_j) = -94397 / 693712292` for `2 ≤ n ≤ 9` and `i ≠ j`. -/
theorem covariance_paperRunReturn {n : ℕ} (hn : 5 * n ≤ 48) {i j : Fin n} (hij : i ≠ j) :
    cov[paperRunReturn n i, paperRunReturn n j; runsMeasure n] = -94397 / 693712292 := by
  have := isProbabilityMeasure_runsMeasure hn
  have hmi := memLp_paperRunReturn hn i
  have hmj := memLp_paperRunReturn hn j
  rw [covariance_eq_sub hmi hmj, integral_paperRunReturn hn i, integral_paperRunReturn hn j]
  have hjd := paperRunReturn_jointDist hn hij
  have hprod : ∀ b : Fin n → Finset Card,
      paperRunReturn n i b * paperRunReturn n j b =
        ((1 : ℝ) * (if paperRunReturn n i b = 1 ∧ paperRunReturn n j b = 1 then 1 else 0) +
          (1 / 2 : ℝ) *
            (if paperRunReturn n i b = 1 ∧ paperRunReturn n j b = 1 / 2 then 1 else 0)) +
          ((1 / 2 : ℝ) *
            (if paperRunReturn n i b = 1 / 2 ∧ paperRunReturn n j b = 1 then 1 else 0) +
          (1 / 4 : ℝ) *
            (if paperRunReturn n i b = 1 / 2 ∧ paperRunReturn n j b = 1 / 2 then 1 else 0)) := by
    intro b
    rcases paperSuitReturn_cases (suitCounts (b i)) with hi | hi | hi <;>
      rcases paperSuitReturn_cases (suitCounts (b j)) with hj | hj | hj
    · simp [paperRunReturn_def, hi, hj]
    · simp [paperRunReturn_def, hi, hj]
    · simp [paperRunReturn_def, hi, hj]
    · simp [paperRunReturn_def, hi, hj]
    · simp [paperRunReturn_def, hi, hj]; norm_num
    · simp [paperRunReturn_def, hi, hj]
    · simp [paperRunReturn_def, hi, hj]
    · simp [paperRunReturn_def, hi, hj]
    · simp [paperRunReturn_def, hi, hj]
  have hep : (runsMeasure n)[paperRunReturn n i * paperRunReturn n j] = 86666838 / 346856146 := by
    change (runsMeasure n)[fun b => paperRunReturn n i b * paperRunReturn n j b] =
      86666838 / 346856146
    rw [integral_const_mul_indicator_eq, Finset.sum_congr rfl fun b _ => hprod b,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      mul_add, mul_add, mul_add, inv_card_mul_sum_const_indicator,
      inv_card_mul_sum_const_indicator, inv_card_mul_sum_const_indicator,
      inv_card_mul_sum_const_indicator]
    linarith [hjd.1, hjd.2.1, hjd.2.2.2.1, hjd.2.2.2.2.1]
  rw [hep]
  norm_num

/-- Mean return `\eqref{mean-AAvAA}` for `n` preflop runs (`1 ≤ n ≤ 9`). -/
theorem mean_AAvAA {n : ℕ} (hn1 : 1 ≤ n) (hn9 : 5 * n ≤ 48) :
    (runsMeasure n)[sampleMean (paperRunReturn n)] = 1 / 2 := by
  have := isProbabilityMeasure_runsMeasure hn9
  rw [exchangeable_integral_sampleMean hn1 (isExchangeable_paperRunReturn n)
    ((memLp_paperRunReturn hn9 ⟨0, by omega⟩).integrable one_le_two),
    integral_paperRunReturn hn9]

/-- Exact variance `\eqref{Var-AAvAA}` for `n` preflop runs (`1 ≤ n ≤ 9`). -/
theorem var_AAvAA {n : ℕ} (hn1 : 1 ≤ n) (hn9 : 5 * n ≤ 48) :
    Var[sampleMean (paperRunReturn n); runsMeasure n] = ex5VarFormula n := by
  have := isProbabilityMeasure_runsMeasure hn9
  have hv := exchangeable_variance_sampleMean_of_one_le hn1 (isExchangeable_paperRunReturn n)
    (memLp_paperRunReturn hn9 ⟨0, by omega⟩) (-94397 / 693712292) fun h2 =>
      (covariance_paperRunReturn hn9 (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (by intro h; have := congrArg Fin.val h; simp at this)).symm
  rw [hv, variance_paperRunReturn hn9, ex5VarFormula_def]
  ring

/-- Table 5 summary for `n ∈ {1, 2, 3, 4}`: exact mean `1/2` and variance and
standard deviation matching all 6-decimal entries (`< 5 × 10⁻⁷`). -/
theorem table4_AAvAA :
    ((runsMeasure 1)[sampleMean (paperRunReturn 1)] = 1 / 2 ∧
      |Var[sampleMean (paperRunReturn 1); runsMeasure 1] - 0.010870| < 1 / 2000000 ∧
      |Real.sqrt Var[sampleMean (paperRunReturn 1); runsMeasure 1] - 0.104257| < 1 / 2000000) ∧
    ((runsMeasure 2)[sampleMean (paperRunReturn 2)] = 1 / 2 ∧
      |Var[sampleMean (paperRunReturn 2); runsMeasure 2] - 0.005367| < 1 / 2000000 ∧
      |Real.sqrt Var[sampleMean (paperRunReturn 2); runsMeasure 2] - 0.073258| < 1 / 2000000) ∧
    ((runsMeasure 3)[sampleMean (paperRunReturn 3)] = 1 / 2 ∧
      |Var[sampleMean (paperRunReturn 3); runsMeasure 3] - 0.003532| < 1 / 2000000 ∧
      |Real.sqrt Var[sampleMean (paperRunReturn 3); runsMeasure 3] - 0.059435| < 1 / 2000000) ∧
    ((runsMeasure 4)[sampleMean (paperRunReturn 4)] = 1 / 2 ∧
      |Var[sampleMean (paperRunReturn 4); runsMeasure 4] - 0.002615| < 1 / 2000000 ∧
      |Real.sqrt Var[sampleMean (paperRunReturn 4); runsMeasure 4] - 0.051140| < 1 / 2000000) := by
  refine ⟨⟨mean_AAvAA (by omega) (by omega), ?_⟩,
    ⟨mean_AAvAA (by omega) (by omega), ?_⟩,
    ⟨mean_AAvAA (by omega) (by omega), ?_⟩,
    ⟨mean_AAvAA (by omega) (by omega), ?_⟩⟩
  · rw [var_AAvAA (by omega) (by omega)]; exact table4_bounds_one
  · rw [var_AAvAA (by omega) (by omega)]; exact table4_bounds_two
  · rw [var_AAvAA (by omega) (by omega)]; exact table4_bounds_three
  · rw [var_AAvAA (by omega) (by omega)]; exact table4_bounds_four

/-! ### Repaired Actual `bestHand7` Single-Run Distribution, Mean, and Variance -/

private lemma uniformOn_ex5Rem48_filter_card {P : Finset Card → Prop} [DecidablePred P] :
    (uniformOn (ex5Rem48.powersetCard 5 : Set (Finset Card))).real {b | P b} =
      (((ex5Rem48.powersetCard 5).filter P).card : ℝ) / 1712304 := by
  rw [measureReal_def, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, card_powersetCard, ex5Rem48_card,
    show Nat.choose 48 5 = 1712304 by decide]
  congr 1
  norm_cast
  refine Finset.card_bij (fun b _ => b) (fun b hb => by simpa using hb)
    (fun _ _ _ _ h => h) (fun b hb => ⟨b, by simpa using hb, rfl⟩)

private lemma memLp_actualRunReturn {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) :
    MemLp (actualRunReturn n i) 2 (runsMeasure n) := by
  have := isProbabilityMeasure_runsMeasure hn
  refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun b => ?_)
  rw [Real.norm_eq_abs, actualRunReturn_def, actualBoardReturn_def]
  split_ifs <;> norm_num

/-- Exact actual `bestHand7` single-run return distribution (`1 ≤ n ≤ 9`), showing the
`28` non-King straight-flush board ties (`37210 / 1712304 < 1 / 46`, tie `1637884 / 1712304`). -/
theorem actualRunReturn_dist {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) :
    (runsMeasure n).real {b | actualRunReturn n i b = 1} = 37210 / 1712304 ∧
      (runsMeasure n).real {b | actualRunReturn n i b = 1} < 1 / 46 ∧
      (runsMeasure n).real {b | actualRunReturn n i b = 1 / 2} = 1637884 / 1712304 ∧
      (runsMeasure n).real {b | actualRunReturn n i b = 0} = 37210 / 1712304 := by
  classical
  have hpush : ∀ r : ℝ, (runsMeasure n).real {b | actualRunReturn n i b = r} =
      (uniformOn (ex5Rem48.powersetCard 5 : Set (Finset Card))).real
        {b₀ | actualBoardReturn b₀ = r} := by
    intro r
    have hm : Measurable (fun b : Fin n → Finset Card => b i) := measurable_pi_apply i
    have hmap := congrArg
      (fun μ : Measure (Finset Card) => μ.real {b₀ | actualBoardReturn b₀ = r})
      (map_runsMeasure_coord hn i)
    rw [measureReal_def, Measure.map_apply hm MeasurableSet.of_discrete] at hmap
    simpa [measureReal_def, actualRunReturn_def] using hmap
  have hpaper_unif : ∀ r : ℝ,
      (uniformOn (ex5Rem48.powersetCard 5 : Set (Finset Card))).real
        {b₀ | paperSuitReturn (suitCounts b₀) = r} =
      ex5SuitDist.real {t | paperSuitReturn t = r} := by
    intro r
    have hm : Measurable (suitCounts : Finset Card → Fin 4 → ℕ) := measurable_of_countable _
    have hmap := congrArg
      (fun μ : Measure (Fin 4 → ℕ) => μ.real {t | paperSuitReturn t = r})
      map_uniformOn_ex5Rem48_suitCounts
    rw [measureReal_def, Measure.map_apply hm MeasurableSet.of_discrete] at hmap
    simpa [measureReal_def] using hmap
  have hcard_p1 : ((ex5Rem48.powersetCard 5).filter
      (fun b₀ => paperSuitReturn (suitCounts b₀) = 1)).card = 37224 := by
    have hEq := (hpaper_unif 1).trans paperSuitReturn_dist.1
    rw [uniformOn_ex5Rem48_filter_card] at hEq
    have hnat : (((ex5Rem48.powersetCard 5).filter
        (fun b₀ => paperSuitReturn (suitCounts b₀) = 1)).card : ℝ) = 37224 := by linarith
    exact_mod_cast hnat
  have hcard_p2 : ((ex5Rem48.powersetCard 5).filter
      (fun b₀ => paperSuitReturn (suitCounts b₀) = 0)).card = 37224 := by
    have hEq := (hpaper_unif 0).trans paperSuitReturn_dist.2.2
    rw [uniformOn_ex5Rem48_filter_card] at hEq
    have hnat : (((ex5Rem48.powersetCard 5).filter
        (fun b₀ => paperSuitReturn (suitCounts b₀) = 0)).card : ℝ) = 37224 := by linarith
    exact_mod_cast hnat
  have hsfProps := ex5_sfTies14_properties
  have hsub1 : ex5P1SFTies14 ⊆ (ex5Rem48.powersetCard 5).filter
      (fun b₀ => paperSuitReturn (suitCounts b₀) = 1) := by
    intro b hb
    have h := hsfProps.2.2.1 b hb
    exact mem_filter.mpr ⟨h.1, paperSuitReturn_eq_one_iff.mpr h.2⟩
  have hsub2 : ex5P2SFTies14 ⊆ (ex5Rem48.powersetCard 5).filter
      (fun b₀ => paperSuitReturn (suitCounts b₀) = 0) := by
    intro b hb
    have h := hsfProps.2.2.2 b hb
    have hs : suitCounts b ∈ suitSimplex := (mem_suitSimplex_iff _).mpr
      (by rw [sum_suitCounts_eq_card, (mem_powersetCard.mp h.1).2])
    exact mem_filter.mpr ⟨h.1, (paperSuitReturn_eq_zero_iff hs).mpr h.2⟩
  have hfilt1 : (ex5Rem48.powersetCard 5).filter (fun b₀ => actualBoardReturn b₀ = 1) =
      ((ex5Rem48.powersetCard 5).filter (fun b₀ => paperSuitReturn (suitCounts b₀) = 1)) \
        ex5P1SFTies14 := by
    ext b
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hb, hab⟩
      have hlt : bestHand7 (ex5P2 ∪ b) < bestHand7 (ex5P1 ∪ b) := by
        rw [actualBoardReturn_def] at hab
        split_ifs at hab with h1 h2
        · exact h1
        · norm_num at hab
        · norm_num at hab
      have hoc := (ex5_actual_outcome_iff hb).1.mp hlt
      exact ⟨⟨hb, paperSuitReturn_eq_one_iff.mpr hoc.1⟩, hoc.2⟩
    · rintro ⟨⟨hb, hps⟩, hnt⟩
      have hlt := (ex5_actual_outcome_iff hb).1.mpr ⟨paperSuitReturn_eq_one_iff.mp hps, hnt⟩
      exact ⟨hb, by simp [actualBoardReturn_def, hlt]⟩
  have hfilt0 : (ex5Rem48.powersetCard 5).filter (fun b₀ => actualBoardReturn b₀ = 0) =
      ((ex5Rem48.powersetCard 5).filter (fun b₀ => paperSuitReturn (suitCounts b₀) = 0)) \
        ex5P2SFTies14 := by
    ext b
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hb, hab⟩
      have hlt : bestHand7 (ex5P1 ∪ b) < bestHand7 (ex5P2 ∪ b) := by
        rw [actualBoardReturn_def] at hab
        split_ifs at hab with h1 h2
        · norm_num at hab
        · norm_num at hab
        · exact lt_of_le_of_ne (not_lt.mp h1) (fun h => h2 h)
      have hoc := (ex5_actual_outcome_iff hb).2.mp hlt
      have hs : suitCounts b ∈ suitSimplex := (mem_suitSimplex_iff _).mpr
        (by rw [sum_suitCounts_eq_card, (mem_powersetCard.mp hb).2])
      exact ⟨⟨hb, (paperSuitReturn_eq_zero_iff hs).mpr hoc.1⟩, hoc.2⟩
    · rintro ⟨⟨hb, hps⟩, hnt⟩
      have hs : suitCounts b ∈ suitSimplex := (mem_suitSimplex_iff _).mpr
        (by rw [sum_suitCounts_eq_card, (mem_powersetCard.mp hb).2])
      have hlt := (ex5_actual_outcome_iff hb).2.mpr ⟨(paperSuitReturn_eq_zero_iff hs).mp hps, hnt⟩
      have h1 : ¬ (bestHand7 (ex5P2 ∪ b) < bestHand7 (ex5P1 ∪ b)) := asymm hlt
      have h2 : bestHand7 (ex5P1 ∪ b) ≠ bestHand7 (ex5P2 ∪ b) := ne_of_lt hlt
      exact ⟨hb, by simp [actualBoardReturn_def, h1, h2]⟩
  have hP1 : (runsMeasure n).real {b | actualRunReturn n i b = 1} = 37210 / 1712304 := by
    rw [hpush, uniformOn_ex5Rem48_filter_card, hfilt1, card_sdiff_of_subset hsub1,
      hcard_p1, hsfProps.1]
    norm_num
  have hP0 : (runsMeasure n).real {b | actualRunReturn n i b = 0} = 37210 / 1712304 := by
    rw [hpush, uniformOn_ex5Rem48_filter_card, hfilt0, card_sdiff_of_subset hsub2,
      hcard_p2, hsfProps.2.1]
    norm_num
  have hPH : (runsMeasure n).real {b | actualRunReturn n i b = 1 / 2} = 1637884 / 1712304 := by
    let A1 := {b : Fin n → Finset Card | actualRunReturn n i b = 1}
    let A2 := {b : Fin n → Finset Card | actualRunReturn n i b = 1 / 2}
    let A3 := {b : Fin n → Finset Card | actualRunReturn n i b = 0}
    have huniv : (Set.univ : Set (Fin n → Finset Card)) = A1 ∪ (A2 ∪ A3) := by
      ext b
      simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_ofPred_eq, A1, A2, A3]
      exact actualBoardReturn_cases (b i)
    have hd2 : Disjoint A2 A3 := Set.disjoint_left.mpr fun b hb2 hb3 => by
      have : (1 / 2 : ℝ) = 0 := hb2.symm.trans hb3; norm_num at this
    have hd1 : Disjoint A1 (A2 ∪ A3) := Set.disjoint_left.mpr fun b hb1 hb23 => by
      rcases hb23 with hb2 | hb3
      · have : (1 : ℝ) = 1 / 2 := hb1.symm.trans hb2; norm_num at this
      · have : (1 : ℝ) = 0 := hb1.symm.trans hb3; norm_num at this
    have := isProbabilityMeasure_runsMeasure hn
    have hsum := congrArg (fun S => (runsMeasure n).real S) huniv
    rw [probReal_univ,
      measureReal_union hd1 (MeasurableSet.of_discrete.union MeasurableSet.of_discrete),
      measureReal_union hd2 MeasurableSet.of_discrete] at hsum
    change 1 = (runsMeasure n).real A1 + ((runsMeasure n).real A2 + (runsMeasure n).real A3)
      at hsum
    linarith [hP1, hP0]
  exact ⟨hP1, by rw [hP1]; norm_num, hPH, hP0⟩

/-- Exact actual `bestHand7` single-run mean return `1 / 2` for `1 ≤ n ≤ 9`. -/
theorem actualRunReturn_mean {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) :
    (runsMeasure n)[actualRunReturn n i] = 1 / 2 := by
  have hd := actualRunReturn_dist hn i
  have hsum : ∀ b : Fin n → Finset Card,
      actualRunReturn n i b =
        (1 : ℝ) * (if actualRunReturn n i b = 1 then 1 else 0) +
          (1 / 2 : ℝ) * (if actualRunReturn n i b = 1 / 2 then 1 else 0) := fun b => by
    rcases actualBoardReturn_cases (b i) with h | h | h <;>
      simp [actualRunReturn_def, h]
  rw [integral_const_mul_indicator_eq, Finset.sum_congr rfl fun b _ => hsum b,
    Finset.sum_add_distrib, mul_add, inv_card_mul_sum_const_indicator,
    inv_card_mul_sum_const_indicator]
  linarith [hd.1, hd.2.2.1]

/-- Exact actual `bestHand7` single-run variance `18605 / 1712304 ≠ 1 / 92` (`1 ≤ n ≤ 9`). -/
theorem variance_actualRunReturn {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) :
    Var[actualRunReturn n i; runsMeasure n] = 18605 / 1712304 ∧
      Var[actualRunReturn n i; runsMeasure n] ≠ 1 / 92 := by
  have := isProbabilityMeasure_runsMeasure hn
  have hmem := memLp_actualRunReturn hn i
  rw [variance_eq_sub hmem, actualRunReturn_mean hn i]
  have hd := actualRunReturn_dist hn i
  have hsq : ∀ b : Fin n → Finset Card,
      (actualRunReturn n i b) ^ 2 =
        (1 : ℝ) * (if actualRunReturn n i b = 1 then 1 else 0) +
          (1 / 4 : ℝ) * (if actualRunReturn n i b = 1 / 2 then 1 else 0) := fun b => by
    rcases actualBoardReturn_cases (b i) with h | h | h
    · simp [actualRunReturn_def, h]
    · simp [actualRunReturn_def, h]; norm_num
    · simp [actualRunReturn_def, h]
  have he2 : (runsMeasure n)[actualRunReturn n i ^ 2] = 446681 / 1712304 := by
    change (runsMeasure n)[fun b => (actualRunReturn n i b) ^ 2] = 446681 / 1712304
    rw [integral_const_mul_indicator_eq, Finset.sum_congr rfl fun b _ => hsq b,
      Finset.sum_add_distrib, mul_add, inv_card_mul_sum_const_indicator,
      inv_card_mul_sum_const_indicator]
    linarith [hd.1, hd.2.2.1]
  rw [he2]
  constructor <;> norm_num

end Papers.arxiv_2409_03607
