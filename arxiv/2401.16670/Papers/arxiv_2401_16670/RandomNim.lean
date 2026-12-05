module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pat Devlin, Paulina Trifonova,
   "Combinatorial games played randomly: Chomp and nim", arXiv:2401.16670,
   https://arxiv.org/abs/2401.16670. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2401_16670.TwoRowFormula

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Process.HittingTime
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Random Nim: Markov Chain Dynamics, One-Row Chomp Coupling, and Win Probabilities

This module formalizes randomly played two-player Nim with `k` piles under both normal and misère
play, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Following the paper's observation that the analysis holds for any pile-selection distribution on
nonempty piles provided the number of removed tokens from the chosen pile is uniform, we formalize
the Markov chain for an arbitrary `NimPilePolicy k` and specialize to `uniformNimPolicy k`.

## Main declarations

- `Papers.arxiv_2401_16670.NimPlayRule`, `Papers.arxiv_2401_16670.nimFirstPlayerWins`:
  normal vs. misère winning conventions and parity characterization of a first-player win.
- `Papers.arxiv_2401_16670.NimPilePolicy`, `Papers.arxiv_2401_16670.uniformNimPolicy`:
  valid pile-selection policies on nonempty piles and the canonical uniform-move policy.
- `Papers.arxiv_2401_16670.nimStepPMF`, `Papers.arxiv_2401_16670.nimKernel`,
  `Papers.arxiv_2401_16670.nimPathLaw`, `Papers.arxiv_2401_16670.nimTurns`,
  `Papers.arxiv_2401_16670.nimPileTurns`: Markov transition law, total and per-pile move counts.
- `Papers.arxiv_2401_16670.nimPathLaw_map_nimPileTurns`,
  `Papers.arxiv_2401_16670.iIndepFun_nimPileTurns`,
  `Papers.arxiv_2401_16670.nimPathLaw_map_nimPileTurns_apply`: joint coupling of
  `(nimPileTurns ω i)_i` to `Measure.pi (fun i ↦ chompTurnsLaw (rowBoard (s i)))`.
- `Papers.arxiv_2401_16670.nimExpectedTurns_eq_sum_harmonic`,
  `Papers.arxiv_2401_16670.ae_nimTurns_eq_card_of_all_one`,
  `Papers.arxiv_2401_16670.nimWinProb_of_all_one`,
  `Papers.arxiv_2401_16670.nimWinProb_eq_half_of_exists_one_lt`,
  `Papers.arxiv_2401_16670.random_nim_main`,
  `Papers.arxiv_2401_16670.uniform_random_nim_main`: expected game length and win probabilities.

## Source correspondence

- `RandomChomp.tex` (`arXiv:2401.16670`, 2024-01-29):
  - Section `\ref{section:notation}` ("Definition and notation for nim", lines 222–235):
    `NimPlayRule`, `nimFirstPlayerWins`, `NimPilePolicy`, `uniformNimPolicy`, `nimStepPMF`.
  - Section `\ref{section:nim}` (lines 427–444) & Theorem `\ref{theorem:nim}` (lines 190–197):
    `nimPathLaw_map_nimPileTurns`, `iIndepFun_nimPileTurns`, `nimExpectedTurns_eq_sum_harmonic`,
    `nimWinProb_of_all_one`, `nimWinProb_eq_half_of_exists_one_lt`, `random_nim_main`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2401_16670

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section RulesAndPolicies

/-- Play convention for two-player Nim: under `normal` play the player who removes the final
token wins; under `misere` play the player who removes the final token loses. -/
inductive NimPlayRule | normal | misere
  deriving DecidableEq, Repr

/-- First-player winning condition in a Nim game lasting `T` moves under `rule`:
Player 1 makes the odd-numbered moves, so Player 1 makes the final move iff `Odd T` (winning
under `normal` play) and avoids making the final move iff `Even T` (winning under `misere`). -/
def nimFirstPlayerWins (rule : NimPlayRule) (T : ℕ) : Prop :=
  match rule with | .normal => Odd T | .misere => Even T

/-- Under normal play, the first player wins iff the total number of moves is odd. -/
@[simp]
theorem nimFirstPlayerWins_normal (T : ℕ) : nimFirstPlayerWins .normal T ↔ Odd T := Iff.rfl

/-- Under misère play, the first player wins iff the total number of moves is even. -/
@[simp]
theorem nimFirstPlayerWins_misere (T : ℕ) : nimFirstPlayerWins .misere T ↔ Even T := Iff.rfl

instance instDecidableNimFirstPlayerWins (rule : NimPlayRule) (T : ℕ) :
    Decidable (nimFirstPlayerWins rule T) :=
  match rule with
  | .normal => decidable_of_iff (Odd T) (nimFirstPlayerWins_normal T).symm
  | .misere => decidable_of_iff (Even T) (nimFirstPlayerWins_misere T).symm

/-- A pile-selection policy for `k`-pile Nim: at every configuration `s : Fin k → ℕ` having at
least one nonempty pile (`∃ i, 0 < s i`), `prob s` is a probability mass function on `Fin k`
supported on the nonempty piles. -/
structure NimPilePolicy (k : ℕ) where
  /-- Probability of selecting pile `i` from configuration `s`. -/
  prob : (Fin k → ℕ) → Fin k → ℝ≥0∞
  /-- Total selection probability across all piles is `1` whenever some pile is nonempty. -/
  sum_prob_eq_one : ∀ s : Fin k → ℕ, (∃ i, 0 < s i) → ∑ i, prob s i = 1
  /-- Empty piles are never selected. -/
  prob_eq_zero_of_eq_zero : ∀ (s : Fin k → ℕ) (i : Fin k), s i = 0 → prob s i = 0

/-- The canonical uniform-move pile-selection policy for `k`-pile Nim: from configuration `s`,
pile `j` is chosen with probability `s j / ∑ i, s i`, making all legal moves equally likely. -/
noncomputable def uniformNimPolicy (k : ℕ) : NimPilePolicy k where
  prob s j := (s j : ℝ≥0∞) * ((∑ i, s i : ℕ) : ℝ≥0∞)⁻¹
  sum_prob_eq_one s hs := by
    obtain ⟨i₀, hi₀⟩ := hs
    have hpos : 0 < ∑ i, s i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀) |>.trans_lt' hi₀
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)
  prob_eq_zero_of_eq_zero s i hi := by simp [hi]

/-- Selection probability formula for `uniformNimPolicy k`. -/
@[simp]
theorem uniformNimPolicy_prob (k : ℕ) (s : Fin k → ℕ) (j : Fin k) :
    (uniformNimPolicy k).prob s j = (s j : ℝ≥0∞) * ((∑ i, s i : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformNimPolicy]

end RulesAndPolicies

section RandomNimChain

variable {k : ℕ}

private theorem ne_zero_iff_exists_pos {s : Fin k → ℕ} : s ≠ 0 ↔ ∃ i, 0 < s i := by
  refine ⟨fun hs ↦ by_contra fun h ↦ hs ?_, fun ⟨i, hi⟩ h0 ↦ hi.ne' (congrFun h0 i)⟩
  push Not at h; exact funext fun i ↦ Nat.eq_zero_of_le_zero (h i)

private theorem sum_update_lt {s : Fin k → ℕ} {j : Fin k} {r : ℕ} (hr : r < s j) :
    ∑ i, Function.update s j r i < ∑ i, s i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ s (Finset.mem_univ j)]
  have heq : ∑ i ∈ Finset.univ.erase j, Function.update s j r i =
      ∑ i ∈ Finset.univ.erase j, s i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) r s
  rw [heq]; omega

/-- Distinct legal moves `(j₁, r₁)` (`r₁ < s j₁`) and `(j₂, r₂)` (`r₂ < s j₂`) produce distinct
configurations `Function.update s j₁ r₁ ≠ Function.update s j₂ r₂`. -/
theorem update_inj_of_lt {s : Fin k → ℕ} {j₁ j₂ : Fin k} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < s j₁) (hr₂ : r₂ < s j₂)
    (heq : Function.update s j₁ r₁ = Function.update s j₂ r₂) :
    j₁ = j₂ ∧ r₁ = r₂ := by
  have hj : j₁ = j₂ := by_contra fun hne ↦ by
    have hval := congrFun heq j₁
    rw [Function.update_self, Function.update_of_ne hne] at hval; omega
  subst hj; have hval := congrFun heq j₁
  rw [Function.update_self, Function.update_self] at hval; exact ⟨rfl, hval⟩

private def nimMoveSigma (s : Fin k → ℕ) : Finset (Σ _ : Fin k, ℕ) :=
  (Finset.univ : Finset (Fin k)).sigma fun j ↦ Finset.range (s j)

private theorem nimMoveWeight_sum (pol : NimPilePolicy k) {s : Fin k → ℕ} (hs : ∃ i, 0 < s i) :
    ∑ m ∈ nimMoveSigma s,
      (if m.2 < s m.1 then pol.prob s m.1 * (s m.1 : ℝ≥0∞)⁻¹ else 0) = 1 := by
  rw [nimMoveSigma, Finset.sum_sigma]
  have hinner (j : Fin k) : (∑ r ∈ Finset.range (s j),
      if r < s j then pol.prob s j * (s j : ℝ≥0∞)⁻¹ else 0) = pol.prob s j := by
    rw [Finset.sum_congr rfl (fun r hr ↦ ite_eq_left_iff.mpr fun h ↦
      absurd (Finset.mem_range.mp hr) h), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    by_cases hj : s j = 0
    · simp [hj, pol.prob_eq_zero_of_eq_zero s j hj]
    · rw [← mul_assoc, mul_comm (s j : ℝ≥0∞) (pol.prob s j), mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hj) (ENNReal.natCast_ne_top _), mul_one]
  simp_rw [hinner]; exact pol.sum_prob_eq_one s hs

/-- One-step transition `PMF` for `k`-pile Nim under pile-selection policy `pol`: if some pile is
nonempty, selects pile `j` with probability `pol.prob s j` and replaces `s j` by a uniformly
chosen `r ∈ {0, ..., s j - 1}`; absorbs at `0` when all piles are empty. -/
noncomputable def nimStepPMF (pol : NimPilePolicy k) (s : Fin k → ℕ) : PMF (Fin k → ℕ) :=
  if hs : ∃ i, 0 < s i then
    (PMF.ofFinset
      (fun m : Σ _ : Fin k, ℕ ↦
        if m.2 < s m.1 then pol.prob s m.1 * (s m.1 : ℝ≥0∞)⁻¹ else 0)
      (nimMoveSigma s) (nimMoveWeight_sum pol hs)
      (fun m hm ↦ by
        rw [nimMoveSigma, Finset.mem_sigma] at hm
        exact ite_eq_right_iff.mpr fun hlt ↦
          absurd ⟨Finset.mem_univ _, Finset.mem_range.mpr hlt⟩ hm)).map
      (fun m ↦ Function.update s m.1 m.2)
  else PMF.pure 0

/-- At the empty configuration `0`, `nimStepPMF pol 0` absorbs at `0`. -/
@[simp]
theorem nimStepPMF_zero (pol : NimPilePolicy k) : nimStepPMF pol 0 = PMF.pure 0 := by
  rw [nimStepPMF, dite_eq_right (by simp : ¬ ∃ i : Fin k, 0 < (0 : Fin k → ℕ) i)]

/-- Explicit transition probabilities of `nimStepPMF pol s` when `∃ i, 0 < s i`. -/
theorem nimStepPMF_apply_of_exists_pos (pol : NimPilePolicy k) {s : Fin k → ℕ}
    (hs : ∃ i, 0 < s i) (s' : Fin k → ℕ) :
    nimStepPMF pol s s' = ∑ j : Fin k, ∑ r ∈ Finset.range (s j),
      if s' = Function.update s j r then pol.prob s j * (s j : ℝ≥0∞)⁻¹ else 0 := by
  rw [nimStepPMF, dite_eq_left hs, PMF.map_apply]; simp_rw [PMF.ofFinset_apply]
  rw [tsum_eq_sum (s := nimMoveSigma s)]
  · rw [nimMoveSigma, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r hr ↦
      by simp [Finset.mem_range.mp hr]
  · intro m hm; rw [nimMoveSigma, Finset.mem_sigma] at hm
    simp [show ¬ m.2 < s m.1 from fun hlt ↦ hm ⟨Finset.mem_univ _, Finset.mem_range.mpr hlt⟩]

/-- Probability of transitioning from `s` to `Function.update s j r` (`r < s j`) under `pol`. -/
theorem nimStepPMF_apply_update (pol : NimPilePolicy k) {s : Fin k → ℕ} {j : Fin k} {r : ℕ}
    (hr : r < s j) :
    nimStepPMF pol s (Function.update s j r) = pol.prob s j * (s j : ℝ≥0∞)⁻¹ := by
  rw [nimStepPMF_apply_of_exists_pos pol ⟨j, Nat.zero_le r |>.trans_lt hr⟩,
    Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single r]
    · simp
    · exact fun r' hr' hne ↦ ite_eq_right_iff.mpr fun heq ↦
        False.elim (hne (update_inj_of_lt hr (Finset.mem_range.mp hr') heq).2.symm)
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr hr) hnot
  · exact fun j' _ hne ↦ Finset.sum_eq_zero fun r' hr' ↦ ite_eq_right_iff.mpr fun heq ↦
      False.elim (hne (update_inj_of_lt hr (Finset.mem_range.mp hr') heq).1.symm)
  · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot

/-- Under `uniformNimPolicy k`, every reachable next configuration `Function.update s j r`
(`r < s j`) has uniform probability `1 / ∑ i, s i`. -/
theorem nimStepPMF_uniformNimPolicy_apply {s : Fin k → ℕ} {j : Fin k} {r : ℕ} (hr : r < s j) :
    nimStepPMF (uniformNimPolicy k) s (Function.update s j r) =
      ((∑ i, s i : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsj : s j ≠ 0 := (Nat.zero_le r |>.trans_lt hr).ne'
  rw [nimStepPMF_apply_update (uniformNimPolicy k) hr, uniformNimPolicy_prob,
    mul_right_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hsj) (ENNReal.natCast_ne_top _),
    one_mul]

/-- The Markov transition kernel of `k`-pile Nim under pile-selection policy `pol`. -/
noncomputable def nimKernel (pol : NimPilePolicy k) : Kernel (Fin k → ℕ) (Fin k → ℕ) :=
  Kernel.ofPMF (nimStepPMF pol)

instance instIsMarkovKernelNimKernel (pol : NimPilePolicy k) :
    IsMarkovKernel (nimKernel pol) := by rw [nimKernel]; infer_instance

/-- The path law of `k`-pile Nim under policy `pol` starting from configuration `s`. -/
noncomputable def nimPathLaw (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    Measure (ℕ → (Fin k → ℕ)) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s) (nimKernel pol)

instance instIsProbabilityMeasureNimPathLaw (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    IsProbabilityMeasure (nimPathLaw pol s) := by rw [nimPathLaw]; infer_instance

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem nimKernel_apply_of_exists_pos (pol : NimPilePolicy k) {s : Fin k → ℕ}
    (hs : ∃ i, 0 < s i) :
    nimKernel pol s = ∑ j : Fin k, ∑ r ∈ Finset.range (s j),
      (pol.prob s j * (s j : ℝ≥0∞)⁻¹) • Measure.dirac (Function.update s j r) := by
  refine Measure.ext_of_singleton fun s' ↦ ?_
  rw [nimKernel, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_singleton _ s' (measurableSet_singleton s'),
    nimStepPMF_apply_of_exists_pos pol hs s', measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measure_finset_sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton s')]
  by_cases h : s' = Function.update s j r <;> simp [h]

/-- Predicate for a valid single Nim move from configuration `s` to `s'`. -/
def IsValidNimStep (s s' : Fin k → ℕ) : Prop :=
  ∃ j : Fin k, ∃ r < s j, s' = Function.update s j r

/-- Characterization of `IsValidNimStep`. -/
@[simp]
theorem isValidNimStep_iff {s s' : Fin k → ℕ} :
    IsValidNimStep s s' ↔ ∃ j : Fin k, ∃ r < s j, s' = Function.update s j r := Iff.rfl

/-- Almost every trajectory of `nimPathLaw pol s` starts at `s`, absorbs at `0`, and takes valid
Nim moves while nonzero. -/
theorem ae_valid_nimPath (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    ∀ᵐ ω ∂nimPathLaw pol s, ω 0 = s ∧ ∀ t : ℕ,
      (ω t = 0 → ω (t + 1) = 0) ∧ (ω t ≠ 0 → IsValidNimStep (ω t) (ω (t + 1))) := by
  have h0 : ∀ᵐ ω ∂nimPathLaw pol s, ω 0 = s := by
    rw [nimPathLaw]; exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero _ s
  have hstep (t : ℕ) : ∀ᵐ ω ∂nimPathLaw pol s,
      (ω t = 0 → ω (t + 1) = 0) ∧ (ω t ≠ 0 → IsValidNimStep (ω t) (ω (t + 1))) := by
    have hpair : Measurable (fun ω : ℕ → (Fin k → ℕ) ↦ (ω t, ω (t + 1))) := by fun_prop
    have hs : MeasurableSet {p : (Fin k → ℕ) × (Fin k → ℕ) |
        (p.1 = 0 → p.2 = 0) ∧ (p.1 ≠ 0 → IsValidNimStep p.1 p.2)} :=
      (Set.to_countable _).measurableSet
    rw [← ae_map_iff hpair.aemeasurable hs, nimPathLaw,
      TauCeti.Probability.markovChainLaw_map_pair_succ]
    refine (Measure.ae_compProd_iff hs).2 (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x = 0
    · subst hx; rw [nimKernel, Kernel.ofPMF_apply, nimStepPMF_zero, PMF.toMeasure_pure]; simp
    · have himg : ∀ᵐ y ∂nimKernel pol x, IsValidNimStep x y := by
        rw [ae_iff, nimKernel_apply_of_exists_pos pol (ne_zero_iff_exists_pos.mp hx),
          measure_finset_sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [measure_finset_sum_apply]; refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [smul_apply, smul_eq_mul, mul_eq_zero]; right
        rw [Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem]
        simp only [Set.mem_ofPred_eq, not_not]; exact ⟨j, r, Finset.mem_range.mp hr, rfl⟩
      filter_upwards [himg] with y hy using ⟨fun h ↦ absurd h hx, fun _ ↦ hy⟩
  filter_upwards [h0, ae_all_iff.2 hstep] with ω hω0 hωs using ⟨hω0, hωs⟩

/-- Markov shift identity for `nimPathLaw pol s` when some pile of `s` is nonempty. -/
theorem nimPathLaw_map_shift (pol : NimPilePolicy k) {s : Fin k → ℕ} (hs : ∃ i, 0 < s i) :
    (nimPathLaw pol s).map (TauCeti.Probability.shift (Fin k → ℕ)) =
      ∑ j : Fin k, ∑ r ∈ Finset.range (s j),
        (pol.prob s j * (s j : ℝ≥0∞)⁻¹) • nimPathLaw pol (Function.update s j r) := by
  rw [nimPathLaw]
  have h1 := Measure.markovChainLaw_map_shift_iterate (Measure.dirac s) (nimKernel pol) 1
  rw [Function.iterate_one] at h1
  rw [h1, pow_one, Measure.dirac_bind (nimKernel pol).measurable, Measure.markovChainLaw_eq_comp,
    nimKernel_apply_of_exists_pos pol hs]
  ext1 A hA
  rw [Measure.bind_apply hA (nimKernel pol).markovChainKernel.aemeasurable,
    measure_finset_sum_apply, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measure_finset_sum_apply, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_apply, lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_coe _ hA),
    nimPathLaw, Measure.markovChainLaw_eq_comp,
    Measure.dirac_bind (nimKernel pol).markovChainKernel.measurable]

end RandomNimChain

section TurnCounts

variable {k : ℕ}

/-- Total number of moves played in `k`-pile Nim along path `ω`: the first hitting time of the
empty configuration `0 : Fin k → ℕ` (with `0` fallback if never hit). -/
noncomputable def nimTurns (ω : ℕ → (Fin k → ℕ)) : ℕ :=
  (MeasureTheory.hittingAfter (fun n (x : ℕ → (Fin k → ℕ)) ↦ x n) {0} 0 ω).untopD 0

/-- Number of moves played on pile `i` along path `ω`: the count of steps `t < nimTurns ω` at
which coordinate `i` changes. -/
noncomputable def nimPileTurns (ω : ℕ → (Fin k → ℕ)) (i : Fin k) : ℕ :=
  ((Finset.range (nimTurns ω)).filter fun t ↦ ω (t + 1) i ≠ ω t i).card

/-- Definitional expansion of `nimPileTurns`. -/
theorem nimPileTurns_def (ω : ℕ → (Fin k → ℕ)) (i : Fin k) :
    nimPileTurns ω i = ((Finset.range (nimTurns ω)).filter fun t ↦ ω (t + 1) i ≠ ω t i).card := by
  rw [nimPileTurns]

/-- Measurability of `nimTurns` on path space. -/
theorem measurable_nimTurns : Measurable (nimTurns (k := k)) := by
  have hm : Measurable (MeasureTheory.hittingAfter
      (fun n (x : ℕ → (Fin k → ℕ)) ↦ x n) {0} 0) :=
    (MeasureTheory.Filtration.adapted_piLE.isStoppingTime_hittingAfter
      (f := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ (Fin k → ℕ)))
      (measurableSet_singleton 0)).measurable'
  exact (measurable_of_countable (WithTop.untopD 0)).comp hm

/-- Measurability of `nimPileTurns · i` on path space. -/
theorem measurable_nimPileTurns (i : Fin k) :
    Measurable (fun ω : ℕ → (Fin k → ℕ) ↦ nimPileTurns ω i) := by
  let g : ℕ → (ℕ → (Fin k → ℕ)) → ℕ := fun N ω ↦
    ((Finset.range N).filter fun t ↦ ω (t + 1) i ≠ ω t i).card
  have hg (N : ℕ) : Measurable (g N) := by
    have hsum : g N = fun ω ↦ ∑ t ∈ Finset.range N, if ω (t + 1) i ≠ ω t i then 1 else 0 := by
      ext ω; simp [g, Finset.card_filter]
    rw [hsum]; refine Finset.measurable_sum (Finset.range N) fun t _ ↦ ?_
    have hpair : Measurable (fun ω : ℕ → (Fin k → ℕ) ↦ (ω (t + 1) i, ω t i)) := by fun_prop
    exact Measurable.ite (hpair (Set.to_countable {p : ℕ × ℕ | p.1 ≠ p.2}).measurableSet)
      measurable_const measurable_const
  intro S hS
  have hpre : (fun ω ↦ nimPileTurns ω i) ⁻¹' S =
      ⋃ N : ℕ, (nimTurns ⁻¹' {N}) ∩ (g N ⁻¹' S) := by ext ω; simp [nimPileTurns, g]
  rw [hpre]; exact MeasurableSet.iUnion fun N ↦
    (measurable_nimTurns (measurableSet_singleton N)).inter (hg N hS)

/-- Measurability of the pile-turn vector `ω ↦ (fun i ↦ nimPileTurns ω i)`. -/
theorem measurable_nimPileTurns_vec :
    Measurable (fun (ω : ℕ → (Fin k → ℕ)) (i : Fin k) ↦ nimPileTurns ω i) :=
  Measurable.of_eval measurable_nimPileTurns

private theorem nimTurns_eq_of_isFirstZero {ω : ℕ → (Fin k → ℕ)} {m : ℕ}
    (hm0 : ω m = 0) (hmin : ∀ j < m, ω j ≠ 0) : nimTurns ω = m := by
  have hhit : MeasureTheory.hittingAfter (fun n (x : ℕ → (Fin k → ℕ)) ↦ x n) {0} 0 ω =
      (m : WithTop ℕ) := by
    refine le_antisymm (MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le _) hm0)
      (le_of_not_gt fun hlt ↦ ?_)
    have hm_mem := MeasureTheory.hittingAfter_mem_set
      (u := fun n (x : ℕ → (Fin k → ℕ)) ↦ x n) (s := {0}) (n := 0) (ω := ω)
      ⟨m, Nat.zero_le _, hm0⟩
    lift MeasureTheory.hittingAfter (fun n (x : ℕ → (Fin k → ℕ)) ↦ x n) {0} 0 ω to ℕ
      using ne_top_of_lt hlt with a
    exact hmin a (WithTop.coe_lt_coe.mp hlt) (Set.mem_singleton_iff.mp hm_mem)
  rw [nimTurns, hhit]; rfl

private theorem nimTurns_of_valid {s : Fin k → ℕ} {ω : ℕ → (Fin k → ℕ)} (h0 : ω 0 = s)
    (hstep : ∀ t : ℕ, (ω t = 0 → ω (t + 1) = 0) ∧ (ω t ≠ 0 → IsValidNimStep (ω t) (ω (t + 1)))) :
    ω (nimTurns ω) = 0 ∧ (∀ t < nimTurns ω, ω t ≠ 0) ∧ nimTurns ω ≤ ∑ i, s i ∧
      (s ≠ 0 → nimTurns ω = 1 + nimTurns (TauCeti.Probability.shift (Fin k → ℕ) ω)) := by
  classical
  have hdec (t : ℕ) : ω t = 0 ∨ (∑ i, ω t i) + t ≤ ∑ i, s i := by
    induction t with
    | zero => right; simp [h0]
    | succ t ih =>
      rcases ih with ht | ht
      · exact Or.inl ((hstep t).1 ht)
      · by_cases ht' : ω t = 0
        · exact Or.inl ((hstep t).1 ht')
        · obtain ⟨j, r, hr, hupd⟩ := (hstep t).2 ht'
          have := hupd ▸ sum_update_lt hr; right; omega
  let M := ∑ i, s i
  have hzeroM : ω M = 0 := by
    rcases hdec M with h | h
    · exact h
    · by_contra hne; obtain ⟨i₀, hi₀⟩ := ne_zero_iff_exists_pos.mp hne
      have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀) |>.trans_lt' hi₀
      omega
  have hex : ∃ n, ω n = 0 := ⟨M, hzeroM⟩
  let m := Nat.find hex
  have hm0 : ω m = 0 := Nat.find_spec hex
  have hm_min : ∀ t < m, ω t ≠ 0 := fun t ht ↦ Nat.find_min hex ht
  have hturns : nimTurns ω = m := nimTurns_eq_of_isFirstZero hm0 hm_min
  refine ⟨hturns ▸ hm0, fun t ht ↦ hm_min t (hturns ▸ ht),
    hturns ▸ Nat.find_min' hex hzeroM, fun hs ↦ ?_⟩
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (fun hm_z ↦ hs (h0 ▸ hm_z ▸ hm0))
  have hsh0 : (TauCeti.Probability.shift (Fin k → ℕ) ω) u = 0 := by
    simpa [TauCeti.Probability.shift_apply, Nat.add_comm] using
      (by simpa [hu] using hm0 : ω (u + 1) = 0)
  have hsh_min (j : ℕ) (hj : j < u) : (TauCeti.Probability.shift (Fin k → ℕ) ω) j ≠ 0 := by
    simpa [TauCeti.Probability.shift_apply] using hm_min (j + 1) (by omega)
  rw [hturns, hu, nimTurns_eq_of_isFirstZero hsh0 hsh_min, Nat.add_comm 1 u]

private theorem nimPileTurns_of_valid {s : Fin k → ℕ} {ω : ℕ → (Fin k → ℕ)} (h0 : ω 0 = s)
    (hstep : ∀ t : ℕ, (ω t = 0 → ω (t + 1) = 0) ∧ (ω t ≠ 0 → IsValidNimStep (ω t) (ω (t + 1)))) :
    nimTurns ω = ∑ i : Fin k, nimPileTurns ω i ∧
      (∀ i : Fin k, nimPileTurns ω i ≤ s i) ∧
      (∀ i : Fin k, 0 < s i → 1 ≤ nimPileTurns ω i) := by
  obtain ⟨hmem, hmin, _, _⟩ := nimTurns_of_valid h0 hstep
  have hsum_eq : nimTurns ω = ∑ i : Fin k, nimPileTurns ω i := by
    simp_rw [nimPileTurns, Finset.card_filter]; rw [Finset.sum_comm]
    have hone (t : ℕ) (ht : t ∈ Finset.range (nimTurns ω)) :
        (∑ i : Fin k, if ω (t + 1) i ≠ ω t i then 1 else 0) = 1 := by
      obtain ⟨j, r, hr, hupd⟩ := (hstep t).2 (hmin t (Finset.mem_range.mp ht)); rw [hupd]
      have hiff (i : Fin k) : (if Function.update (ω t) j r i ≠ ω t i then 1 else 0) =
          if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp [hr.ne]
        · rw [Function.update_of_ne hij]; simp [hij]
      simp_rw [hiff]; simp
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hmono (t : ℕ) (i : Fin k) :
      ω (t + 1) i ≤ ω t i ∧ (ω (t + 1) i ≠ ω t i → 1 ≤ ω t i - ω (t + 1) i) := by
    by_cases ht : ω t = 0
    · rw [(hstep t).1 ht, ht]; simp
    · obtain ⟨j, r, hr, hupd⟩ := (hstep t).2 ht; rw [hupd]
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; exact ⟨hr.le, fun _ ↦ by omega⟩
      · rw [Function.update_of_ne hij]; exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
  have htele (N : ℕ) (i : Fin k) :
      ω N i ≤ ω 0 i ∧ ∑ t ∈ Finset.range N, (ω t i - ω (t + 1) i) = ω 0 i - ω N i := by
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := (hmono N i).1
      rw [Finset.sum_range_succ, ih.2]; exact ⟨h1.trans ih.1, by omega⟩
  have hsi_eq (i : Fin k) : ∑ t ∈ Finset.range (nimTurns ω), (ω t i - ω (t + 1) i) = s i := by
    rw [(htele (nimTurns ω) i).2, h0, hmem]; simp
  have hle_pile (i : Fin k) : nimPileTurns ω i ≤ s i := by
    rw [nimPileTurns, Finset.card_filter, ← hsi_eq i]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    split_ifs with hne
    · exact (hmono t i).2 hne
    · exact Nat.zero_le _
  have hpos_pile (i : Fin k) (hi : 0 < s i) : 1 ≤ nimPileTurns ω i := by
    by_contra hlt; have hz : nimPileTurns ω i = 0 := by omega
    rw [nimPileTurns, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
    have h0sum : ∑ t ∈ Finset.range (nimTurns ω), (ω t i - ω (t + 1) i) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by have := not_not.mp (hz ht); omega
    have hsi := hsi_eq i; omega
  exact ⟨hsum_eq, hle_pile, hpos_pile⟩

/-- Almost surely under `nimPathLaw pol s`, the total number of moves is at most `∑ i, s i`. -/
theorem ae_nimTurns_le_sum (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    ∀ᵐ ω ∂nimPathLaw pol s, nimTurns ω ≤ ∑ i, s i := by
  filter_upwards [ae_valid_nimPath pol s] with ω ⟨h0, hstep⟩
    using (nimTurns_of_valid h0 hstep).2.2.1

/-- Almost surely under `nimPathLaw pol s`, the total number of moves equals the sum of per-pile
move counts. -/
theorem ae_nimTurns_eq_sum_nimPileTurns (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    ∀ᵐ ω ∂nimPathLaw pol s, nimTurns ω = ∑ i : Fin k, nimPileTurns ω i := by
  filter_upwards [ae_valid_nimPath pol s] with ω ⟨h0, hstep⟩
    using (nimPileTurns_of_valid h0 hstep).1

/-- Almost surely under `nimPathLaw pol s`, pile `i` is selected at most `s i` times. -/
theorem ae_nimPileTurns_le (pol : NimPilePolicy k) (s : Fin k → ℕ) (i : Fin k) :
    ∀ᵐ ω ∂nimPathLaw pol s, nimPileTurns ω i ≤ s i := by
  filter_upwards [ae_valid_nimPath pol s] with ω ⟨h0, hstep⟩
    using (nimPileTurns_of_valid h0 hstep).2.1 i

private theorem ae_nimPileTurns_zero (pol : NimPilePolicy k) :
    ∀ᵐ ω ∂nimPathLaw pol (0 : Fin k → ℕ), (fun i ↦ nimPileTurns ω i) = 0 := by
  filter_upwards [ae_nimTurns_le_sum pol (0 : Fin k → ℕ)] with ω hω
  have hz : nimTurns ω = 0 := by simpa using hω
  ext i; simp [nimPileTurns, hz]

/-- Whenever every pile has size at most `1`, `nimTurns ω = ∑ i, s i` almost surely. -/
theorem ae_nimTurns_eq_sum_of_forall_le_one (pol : NimPilePolicy k) (s : Fin k → ℕ)
    (hs : ∀ i, s i ≤ 1) :
    ∀ᵐ ω ∂nimPathLaw pol s, nimTurns ω = ∑ i, s i := by
  filter_upwards [ae_valid_nimPath pol s] with ω ⟨h0, hstep⟩
  obtain ⟨hsum, hle, hpos⟩ := nimPileTurns_of_valid h0 hstep
  rw [hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsi := hs i; have hle_i := hle i
  rcases Nat.eq_zero_or_pos (s i) with h0i | hpi
  · omega
  · have := hpos i hpi; omega

end TurnCounts

section ChompCoupling

variable {k : ℕ}

private theorem card_filter_range_succ' (m : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    ((Finset.range (m + 1)).filter q).card =
      (if q 0 then 1 else 0) + ((Finset.range m).filter fun u ↦ q (u + 1)).card := by
  simp only [Finset.card_filter]; rw [Finset.sum_range_succ', add_comm]

private noncomputable def firstStepPileTurns (s : Fin k → ℕ) (ω' : ℕ → (Fin k → ℕ)) :
    Fin k → ℕ :=
  fun i ↦ (if ω' 0 i ≠ s i then 1 else 0) + nimPileTurns ω' i

private theorem measurable_firstStepPileTurns (s : Fin k → ℕ) :
    Measurable (firstStepPileTurns s) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hev : Measurable (fun ω' : ℕ → (Fin k → ℕ) ↦ ω' 0 i) := by fun_prop
  exact (Measurable.ite (hev (Set.to_countable {n : ℕ | n ≠ s i}).measurableSet)
    measurable_const measurable_const).add (measurable_nimPileTurns i)

private theorem ae_nimPileTurns_eq_firstStepPileTurns_shift (pol : NimPilePolicy k)
    {s : Fin k → ℕ} (hs : ∃ i, 0 < s i) :
    ∀ᵐ ω ∂nimPathLaw pol s,
      (fun i ↦ nimPileTurns ω i) =
        firstStepPileTurns s (TauCeti.Probability.shift (Fin k → ℕ) ω) := by
  filter_upwards [ae_valid_nimPath pol s] with ω ⟨h0, hstep⟩
  ext i; rw [nimPileTurns, (nimTurns_of_valid h0 hstep).2.2.2 (ne_zero_iff_exists_pos.mpr hs),
    Nat.add_comm 1, card_filter_range_succ', firstStepPileTurns, h0]; rfl

/-- Exact joint distribution of per-pile turn counts in `k`-pile random Nim: under ANY valid
pile-selection policy `pol : NimPilePolicy k`, the vector `(nimPileTurns ω i)_{i : Fin k}` has
the product law `Measure.pi (fun i ↦ chompTurnsLaw (rowBoard (s i)))` of `k` independent
one-row Chomp turn counts. -/
theorem nimPathLaw_map_nimPileTurns (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    (nimPathLaw pol s).map (fun ω i ↦ nimPileTurns ω i) =
      Measure.pi fun i ↦ chompTurnsLaw (rowBoard (s i)) := by
  induction hM : (∑ i, s i) using Nat.strong_induction_on generalizing s with
  | ind M ih =>
    refine Measure.ext_of_singleton fun t ↦ ?_
    rw [Measure.map_apply measurable_nimPileTurns_vec (measurableSet_singleton t),
      Measure.pi_singleton]
    by_cases hs : ∃ i, 0 < s i
    · have hcongr : nimPathLaw pol s ((fun ω i ↦ nimPileTurns ω i) ⁻¹' {t}) =
          nimPathLaw pol s
            ((firstStepPileTurns s ∘ TauCeti.Probability.shift (Fin k → ℕ)) ⁻¹' {t}) := by
        apply measure_congr
        filter_upwards [ae_nimPileTurns_eq_firstStepPileTurns_shift pol hs] with ω hω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, hω]
      rw [hcongr, Set.preimage_comp, ← Measure.map_apply TauCeti.Probability.measurable_shift
          (measurable_firstStepPileTurns s (measurableSet_singleton t)),
        nimPathLaw_map_shift pol hs, measure_finset_sum_apply]
      let P := ∏ i : Fin k, chompTurnsLaw (rowBoard (s i)) {t i}
      have hterm (j : Fin k) : (∑ r ∈ Finset.range (s j),
          ((pol.prob s j * (s j : ℝ≥0∞)⁻¹) • nimPathLaw pol (Function.update s j r))
            (firstStepPileTurns s ⁻¹' {t})) = pol.prob s j * P := by
        by_cases hj : s j = 0
        · simp [hj, pol.prob_eq_zero_of_eq_zero s j hj]
        · have hpos_j : 0 < s j := Nat.pos_of_ne_zero hj
          by_cases htj : t j = 0
          · have hlhs : (∑ r ∈ Finset.range (s j),
                ((pol.prob s j * (s j : ℝ≥0∞)⁻¹) • nimPathLaw pol (Function.update s j r))
                  (firstStepPileTurns s ⁻¹' {t})) = 0 :=
              Finset.sum_eq_zero fun r hr ↦ by
                rw [smul_apply, smul_eq_mul, mul_eq_zero]; right
                rw [measure_eq_zero_iff_ae_notMem]
                filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
                  (nimKernel pol) (Function.update s j r)] with ω' hω'0 hmem
                have heq_j : firstStepPileTurns s ω' j = t j := congrFun hmem j
                simp [firstStepPileTurns, hω'0, (Finset.mem_range.mp hr).ne, htj] at heq_j
            have hne_bot : rowBoard (s j) ≠ ⊥ := ne_bot_iff_card_pos.mpr (by simpa using hpos_j)
            dsimp only [P]; rw [hlhs, Finset.prod_eq_zero (Finset.mem_univ j)
              (by rw [htj, chompTurnsLaw_zero_of_ne_bot hne_bot]), mul_zero]
          · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero htj
            let Q := ∏ i ∈ Finset.univ.erase j, chompTurnsLaw (rowBoard (s i)) {t i}
            have hstep_r (r : ℕ) (hr : r ∈ Finset.range (s j)) :
                nimPathLaw pol (Function.update s j r) (firstStepPileTurns s ⁻¹' {t}) =
                  chompTurnsLaw (rowBoard r) {u} * Q := by
              have hr_lt : r < s j := Finset.mem_range.mp hr
              have hc_r : nimPathLaw pol (Function.update s j r) (firstStepPileTurns s ⁻¹' {t}) =
                  nimPathLaw pol (Function.update s j r)
                    ((fun ω' i ↦ nimPileTurns ω' i) ⁻¹' {Function.update t j u}) := by
                apply measure_congr
                filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
                  (nimKernel pol) (Function.update s j r)] with ω' hω'0
                simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
                  firstStepPileTurns, hω'0]
                refine forall_congr' fun i ↦ ?_
                by_cases hij : i = j
                · subst hij; simp [hr_lt.ne, hu]; omega
                · simp [Function.update_of_ne hij]
              have hih_r := ih _ (hM ▸ sum_update_lt hr_lt) (Function.update s j r) rfl
              rw [hc_r, ← Measure.map_apply measurable_nimPileTurns_vec
                  (measurableSet_singleton (Function.update t j u)),
                hih_r, Measure.pi_singleton,
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
              simp only [Function.update_self]; congr 1
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
                Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            have hsum_eq : (∑ r ∈ Finset.range (s j),
                ((pol.prob s j * (s j : ℝ≥0∞)⁻¹) • nimPathLaw pol (Function.update s j r))
                  (firstStepPileTurns s ⁻¹' {t})) =
                pol.prob s j * ((s j : ℝ≥0∞)⁻¹ *
                  ∑ r ∈ Finset.range (s j), chompTurnsLaw (rowBoard r) {u}) * Q := by
              have h1 (r : ℕ) (hr : r ∈ Finset.range (s j)) :
                  ((pol.prob s j * (s j : ℝ≥0∞)⁻¹) • nimPathLaw pol (Function.update s j r))
                    (firstStepPileTurns s ⁻¹' {t}) =
                  (pol.prob s j * (s j : ℝ≥0∞)⁻¹) * (chompTurnsLaw (rowBoard r) {u} * Q) := by
                rw [smul_apply, smul_eq_mul, hstep_r r hr]
              rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Finset.sum_mul]
              simp only [mul_assoc]
            have hu' : u + 1 = t j := hu.symm
            rw [hsum_eq, ← chompTurnsLaw_rowBoard_succ hpos_j u, hu', mul_assoc]
            dsimp only [Q, P]; rw [Finset.mul_prod_erase Finset.univ
              (fun i ↦ chompTurnsLaw (rowBoard (s i)) {t i}) (Finset.mem_univ j)]
      simp_rw [measure_finset_sum_apply, hterm, ← Finset.sum_mul, pol.sum_prob_eq_one s hs,
        one_mul]; rfl
    · have hs0 : s = 0 := by_contra fun hne ↦ hs (ne_zero_iff_exists_pos.mp hne)
      subst hs0; by_cases ht0 : t = 0
      · subst ht0
        have hlhs : nimPathLaw pol 0 ((fun ω i ↦ nimPileTurns ω i) ⁻¹' {0}) =
            nimPathLaw pol 0 Set.univ := by
          apply measure_congr; filter_upwards [ae_nimPileTurns_zero pol] with ω hω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, hω, Set.mem_univ]
        rw [hlhs, measure_univ]; symm; exact Finset.prod_eq_one fun i _ ↦ by simp
      · obtain ⟨i₀, hi₀⟩ : ∃ i, t i ≠ 0 := by
          by_contra hall; push Not at hall; exact ht0 (funext hall)
        have hlhs : nimPathLaw pol 0 ((fun ω i ↦ nimPileTurns ω i) ⁻¹' {t}) = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [ae_nimPileTurns_zero pol] with ω hω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, hω]; exact Ne.symm ht0
        rw [hlhs, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])]

/-- Each pile's move count `nimPileTurns · i` has the exact same distribution as the turn count of
one-row Chomp of length `s i`. -/
theorem nimPathLaw_map_nimPileTurns_apply (pol : NimPilePolicy k) (s : Fin k → ℕ) (i : Fin k) :
    (nimPathLaw pol s).map (fun ω ↦ nimPileTurns ω i) = chompTurnsLaw (rowBoard (s i)) := by
  have hcomp : (fun ω : ℕ → (Fin k → ℕ) ↦ nimPileTurns ω i) =
      Function.eval i ∘ (fun ω j ↦ nimPileTurns ω j) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_nimPileTurns_vec,
    nimPathLaw_map_nimPileTurns]
  exact (MeasureTheory.measurePreserving_eval
    (fun j ↦ chompTurnsLaw (rowBoard (s j))) i).map_eq

/-- The per-pile move counts `(nimPileTurns · i)_{i : Fin k}` are mutually independent under
`nimPathLaw pol s` for every valid pile-selection policy `pol`. -/
theorem iIndepFun_nimPileTurns (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    iIndepFun (fun i ω ↦ nimPileTurns ω i) (nimPathLaw pol s) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_nimPileTurns i).aemeasurable),
    nimPathLaw_map_nimPileTurns]
  simp_rw [nimPathLaw_map_nimPileTurns_apply]

/-- The total move count `nimTurns` in `k`-pile Nim has the same distribution as the sum of `k`
independent one-row Chomp turn counts. -/
theorem nimPathLaw_map_nimTurns (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    (nimPathLaw pol s).map nimTurns =
      (Measure.pi fun i ↦ chompTurnsLaw (rowBoard (s i))).map (fun t ↦ ∑ i, t i) := by
  have hsum_meas : Measurable (fun t : Fin k → ℕ ↦ ∑ i, t i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  rw [← nimPathLaw_map_nimPileTurns pol s,
    Measure.map_map hsum_meas measurable_nimPileTurns_vec]
  exact Measure.map_congr (ae_nimTurns_eq_sum_nimPileTurns pol s)

end ChompCoupling

section MainNimTheorem

variable {k : ℕ}

/-- Expected total number of moves played in `k`-pile Nim under policy `pol` starting from `s`. -/
noncomputable def nimExpectedTurns (pol : NimPilePolicy k) (s : Fin k → ℕ) : ℝ :=
  ∫ ω, (nimTurns ω : ℝ) ∂nimPathLaw pol s

/-- Definitional expansion of `nimExpectedTurns`. -/
theorem nimExpectedTurns_def (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    nimExpectedTurns pol s = ∫ ω, (nimTurns ω : ℝ) ∂nimPathLaw pol s := by rw [nimExpectedTurns]

/-- Probability that the first player wins `k`-pile Nim under policy `pol` and play rule `rule`
starting from `s`. -/
noncomputable def nimWinProb (pol : NimPilePolicy k) (rule : NimPlayRule) (s : Fin k → ℕ) : ℝ :=
  (nimPathLaw pol s).real {ω | nimFirstPlayerWins rule (nimTurns ω)}

/-- Definitional expansion of `nimWinProb`. -/
theorem nimWinProb_def (pol : NimPilePolicy k) (rule : NimPlayRule) (s : Fin k → ℕ) :
    nimWinProb pol rule s =
      (nimPathLaw pol s).real {ω | nimFirstPlayerWins rule (nimTurns ω)} := by rw [nimWinProb]

/-- Integrability of `(nimPileTurns · i : ℝ)` under `nimPathLaw pol s`. -/
theorem integrable_nimPileTurns (pol : NimPilePolicy k) (s : Fin k → ℕ) (i : Fin k) :
    Integrable (fun ω ↦ (nimPileTurns ω i : ℝ)) (nimPathLaw pol s) := by
  refine Integrable.of_bound
    ((measurable_from_top.comp (measurable_nimPileTurns i)).aestronglyMeasurable) (s i : ℝ) ?_
  filter_upwards [ae_nimPileTurns_le pol s i] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hω

/-- Expected number of moves played on pile `i` equals `H_{s i}`. -/
theorem integral_nimPileTurns_eq_harmonic (pol : NimPilePolicy k) (s : Fin k → ℕ) (i : Fin k) :
    (∫ ω, (nimPileTurns ω i : ℝ) ∂nimPathLaw pol s) = (harmonic (s i) : ℝ) := by
  have hmap := (integral_map (μ := nimPathLaw pol s)
    (measurable_nimPileTurns i).aemeasurable
    (f := fun t : ℕ ↦ (t : ℝ)) measurable_from_top.aestronglyMeasurable).symm
  rw [hmap, nimPathLaw_map_nimPileTurns_apply, ← expectedTurns_eq_integral_chompTurnsLaw,
    expectedTurns_rowBoard]

private theorem integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  suffices Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ from this.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd_eq : (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω :=
      funext fun _ ↦ rfl
    simp_rw [Finset.sum_insert ha]
    exact ⟨hadd_eq ▸ ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private theorem probReal_compl_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    μ.real Aᶜ = 1 - μ.real A := by
  rw [measureReal_def, measure_compl hA (measure_ne_top μ A),
    ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ A)) (measure_ne_top μ _),
    measure_univ, ENNReal.toReal_one, ← measureReal_def]

/-- Expected number of moves in `k`-pile random Nim equals the sum of harmonic numbers
`∑ i : Fin k, H_{s i}` for any valid pile-selection policy `pol`. -/
theorem nimExpectedTurns_eq_sum_harmonic (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    nimExpectedTurns pol s = ∑ i : Fin k, (harmonic (s i) : ℝ) := by
  rw [nimExpectedTurns_def]
  have hae : (fun ω ↦ (nimTurns ω : ℝ)) =ᵐ[nimPathLaw pol s]
      (fun ω ↦ ∑ i : Fin k, (nimPileTurns ω i : ℝ)) := by
    filter_upwards [ae_nimTurns_eq_sum_nimPileTurns pol s] with ω hω
      using by rw [hω, Nat.cast_sum]
  rw [integral_congr_ae hae,
    integral_finset_sum_real _ _ (fun i _ ↦ integrable_nimPileTurns pol s i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_nimPileTurns_eq_harmonic pol s i

/-- Expanded reciprocal-sum form of the expected number of moves in `k`-pile random Nim:
`∑ i : Fin k, ∑ r ∈ Icc 1 (s i), 1 / r`. -/
theorem nimExpectedTurns_eq_sum_inv (pol : NimPilePolicy k) (s : Fin k → ℕ) :
    nimExpectedTurns pol s = ∑ i : Fin k, ∑ r ∈ Finset.Icc 1 (s i), (r : ℝ)⁻¹ := by
  rw [nimExpectedTurns_eq_sum_harmonic]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [harmonic_eq_sum_Icc]; push_cast; rfl

/-- If every pile has size `1`, then the game lasts deterministically `k` turns almost surely. -/
theorem ae_nimTurns_eq_card_of_all_one (pol : NimPilePolicy k) (s : Fin k → ℕ)
    (hs : ∀ i, s i = 1) :
    ∀ᵐ ω ∂nimPathLaw pol s, nimTurns ω = k := by
  filter_upwards [ae_nimTurns_eq_sum_of_forall_le_one pol s (fun i ↦ (hs i).le)] with ω hω
  simp [hω, hs]

/-- If every pile has size `1`, the first-player win probability is `1` if `nimFirstPlayerWins`
holds at `k` and `0` otherwise (`Odd k` for normal play, `Even k` for misère play). -/
theorem nimWinProb_of_all_one (pol : NimPilePolicy k) (rule : NimPlayRule) (s : Fin k → ℕ)
    (hs : ∀ i, s i = 1) :
    nimWinProb pol rule s = if nimFirstPlayerWins rule k then 1 else 0 := by
  rw [nimWinProb_def, measureReal_def]
  by_cases hwin : nimFirstPlayerWins rule k
  · rw [ite_eq_left hwin]
    have hc : nimPathLaw pol s {ω | nimFirstPlayerWins rule (nimTurns ω)} =
        nimPathLaw pol s Set.univ := by
      apply measure_congr
      filter_upwards [ae_nimTurns_eq_card_of_all_one pol s hs] with ω hω; simp [hω, hwin]
    rw [hc, measure_univ, ENNReal.toReal_one]
  · rw [ite_eq_right hwin]
    have hc : nimPathLaw pol s {ω | nimFirstPlayerWins rule (nimTurns ω)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_nimTurns_eq_card_of_all_one pol s hs] with ω hω; simp [hω, hwin]
    rw [hc, ENNReal.toReal_zero]

/-- Independent-parity lemma: if `X : Fin k → Ω → ℕ` are mutually independent random variables
under a probability measure `μ` and at least one coordinate `X p` is even with probability
`1 / 2`, then `∑ i, X i` is even with probability `1 / 2` and odd with probability `1 / 2`. -/
theorem probReal_even_and_odd_sum_eq_half_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin k → Ω → ℕ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    {p : Fin k} (hp : μ.real {ω | Even (X p ω)} = 1 / 2) :
    μ.real {ω | Even (∑ i : Fin k, X i ω)} = 1 / 2 ∧
      μ.real {ω | Odd (∑ i : Fin k, X i ω)} = 1 / 2 := by
  let S : Ω → ℕ := ∑ j ∈ Finset.univ.erase p, X j
  have hS_eq : S = fun ω ↦ ∑ j ∈ Finset.univ.erase p, X j ω :=
    funext fun ω ↦ Finset.sum_apply ω (Finset.univ.erase p) X
  have hS_meas : Measurable S := hS_eq ▸ Finset.measurable_sum _ fun j _ ↦ hX_meas j
  have hindep : IndepFun (X p) S μ :=
    (hX_indep.indepFun_finsetSum_of_notMem hX_meas (Finset.notMem_erase p Finset.univ)).symm
  have hmE : MeasurableSet {n : ℕ | Even n} := (Set.to_countable _).measurableSet
  have hmO : MeasurableSet {n : ℕ | ¬ Even n} := hmE.compl
  let EY : Set Ω := X p ⁻¹' {n : ℕ | Even n}; let OY : Set Ω := X p ⁻¹' {n : ℕ | ¬ Even n}
  let ES : Set Ω := S ⁻¹' {n : ℕ | Even n}; let OS : Set Ω := S ⁻¹' {n : ℕ | ¬ Even n}
  have hpart : {ω : Ω | Even (∑ i : Fin k, X i ω)} = (EY ∩ ES) ∪ (OY ∩ OS) := by
    ext ω
    have hsplit : ∑ i : Fin k, X i ω = X p ω + S ω := by
      rw [congrFun hS_eq ω]
      exact (Finset.add_sum_erase Finset.univ (fun j ↦ X j ω) (Finset.mem_univ p)).symm
    simp only [Set.mem_ofPred_eq, hsplit, Nat.even_add, Set.mem_union, Set.mem_inter_iff,
      EY, OY, ES, OS, Set.mem_preimage]; tauto
  have hdisj : Disjoint (EY ∩ ES) (OY ∩ OS) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  have hOY : μ.real OY = 1 - μ.real EY := probReal_compl_eq μ (hX_meas p hmE)
  have hOS : μ.real OS = 1 - μ.real ES := probReal_compl_eq μ (hS_meas hmE)
  have hmul1 : μ.real (EY ∩ ES) = μ.real EY * μ.real ES := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      hindep.measure_inter_preimage_eq_mul _ _ hmE hmE, ENNReal.toReal_mul]
  have hmul2 : μ.real (OY ∩ OS) = μ.real OY * μ.real OS := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      hindep.measure_inter_preimage_eq_mul _ _ hmO hmO, ENNReal.toReal_mul]
  have heven : μ.real {ω : Ω | Even (∑ i : Fin k, X i ω)} = 1 / 2 := by
    rw [hpart, measureReal_union hdisj ((hX_meas p hmO).inter (hS_meas hmO)),
      hmul1, hmul2, hOY, hOS]
    have hEY_eq : μ.real EY = 1 / 2 := hp
    rw [hEY_eq]; ring
  have hsum_even_meas : MeasurableSet {ω : Ω | Even (∑ i : Fin k, X i ω)} :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i) hmE
  have hodd : μ.real {ω : Ω | Odd (∑ i : Fin k, X i ω)} = 1 / 2 := by
    have hcompl : {ω : Ω | Odd (∑ i : Fin k, X i ω)} =
        {ω : Ω | Even (∑ i : Fin k, X i ω)}ᶜ := by ext ω; simp [← Nat.not_even_iff_odd]
    rw [hcompl, probReal_compl_eq μ hsum_even_meas, heven]; norm_num
  exact ⟨heven, hodd⟩

/-- Whenever at least one pile has size greater than `1`, both players win with equal probability
`1 / 2`, under BOTH normal and misère play and ANY valid pile-selection policy `pol`. -/
theorem nimWinProb_eq_half_of_exists_one_lt (pol : NimPilePolicy k) (rule : NimPlayRule)
    (s : Fin k → ℕ) (hp : ∃ p : Fin k, 1 < s p) :
    nimWinProb pol rule s = 1 / 2 := by
  obtain ⟨p, hp⟩ := hp
  have hp_even : (nimPathLaw pol s).real {ω | Even (nimPileTurns ω p)} = 1 / 2 := by
    have hpre : {ω : ℕ → (Fin k → ℕ) | Even (nimPileTurns ω p)} =
        (fun ω ↦ nimPileTurns ω p) ⁻¹' {t : ℕ | Even t} := rfl
    rw [measureReal_def, hpre,
      ← Measure.map_apply (measurable_nimPileTurns p) (Set.to_countable _).measurableSet,
      nimPathLaw_map_nimPileTurns_apply, ← measureReal_def, ← winProb_eq_chompTurnsLaw_even,
      ← twoRowBoard_zero, ← twoRowWinProb_def, twoRowWinProb_ge_two_zero (by omega : 2 ≤ s p)]
  obtain ⟨heven, hodd⟩ := probReal_even_and_odd_sum_eq_half_of_iIndepFun
    measurable_nimPileTurns (iIndepFun_nimPileTurns pol s) hp_even
  rw [nimWinProb_def]
  cases rule with
  | normal =>
    have hc : nimPathLaw pol s {ω | nimFirstPlayerWins .normal (nimTurns ω)} =
        nimPathLaw pol s {ω | Odd (∑ i : Fin k, nimPileTurns ω i)} := by
      apply measure_congr
      filter_upwards [ae_nimTurns_eq_sum_nimPileTurns pol s] with ω hω; simp [hω]
    rw [measureReal_def, hc, ← measureReal_def]; exact hodd
  | misere =>
    have hc : nimPathLaw pol s {ω | nimFirstPlayerWins .misere (nimTurns ω)} =
        nimPathLaw pol s {ω | Even (∑ i : Fin k, nimPileTurns ω i)} := by
      apply measure_congr
      filter_upwards [ae_nimTurns_eq_sum_nimPileTurns pol s] with ω hω; simp [hω]
    rw [measureReal_def, hc, ← measureReal_def]; exact heven

/-- Complete analysis of `k`-pile random Nim under any valid pile-selection policy `pol` and
either normal or misère play (`rule`): expected length `∑ i, H_{s i}`, deterministic length `k`
when all piles have size `1`, and fair win probability `1 / 2` if some pile has size `> 1`. -/
theorem random_nim_main (pol : NimPilePolicy k) (rule : NimPlayRule) (s : Fin k → ℕ) :
    nimExpectedTurns pol s = ∑ i : Fin k, (harmonic (s i) : ℝ) ∧
      ((∀ i, s i = 1) → (∀ᵐ ω ∂nimPathLaw pol s, nimTurns ω = k) ∧
        nimWinProb pol rule s = if nimFirstPlayerWins rule k then 1 else 0) ∧
      ((∃ p, 1 < s p) → nimWinProb pol rule s = 1 / 2) :=
  ⟨nimExpectedTurns_eq_sum_harmonic pol s,
    fun hs ↦ ⟨ae_nimTurns_eq_card_of_all_one pol s hs, nimWinProb_of_all_one pol rule s hs⟩,
    nimWinProb_eq_half_of_exists_one_lt pol rule s⟩

/-- Specialization of `random_nim_main` to standard uniform-move random Nim
(`uniformNimPolicy k`), where every legal move is chosen independently and uniformly at random. -/
theorem uniform_random_nim_main (rule : NimPlayRule) (s : Fin k → ℕ) :
    nimExpectedTurns (uniformNimPolicy k) s = ∑ i : Fin k, (harmonic (s i) : ℝ) ∧
      ((∀ i, s i = 1) → (∀ᵐ ω ∂nimPathLaw (uniformNimPolicy k) s, nimTurns ω = k) ∧
        nimWinProb (uniformNimPolicy k) rule s = if nimFirstPlayerWins rule k then 1 else 0) ∧
      ((∃ p, 1 < s p) → nimWinProb (uniformNimPolicy k) rule s = 1 / 2) :=
  random_nim_main (uniformNimPolicy k) rule s

end MainNimTheorem

end Papers.arxiv_2401_16670
