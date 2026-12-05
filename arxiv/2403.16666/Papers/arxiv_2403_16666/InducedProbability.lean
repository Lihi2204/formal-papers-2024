module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo S. Piva, Gabriel Ruffolo, "Revisiting
   the Sleeping Beauty problem", arXiv:2403.16666 (v1), https://arxiv.org/abs/2403.16666v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.Hedge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Induced Probability Spaces, Conditional Probabilities, and Dice Credence Tables

This module formalizes the finite uniform-to-induced probability framework, joint and conditional
probabilities across sample and outcome spaces, the two-dice worked examples, and the Alice/Bob
credence comparison tables from Section 2 of Piva and Ruffolo (`arXiv:2403.16666v1`). All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_16666.uniformSampleProb`, `Papers.arxiv_2403_16666.inducedPointProb`,
  `Papers.arxiv_2403_16666.inducedEventProb`: uniform probability on a finite sample space
  $\Omega$ and the point and event probabilities induced on $\mathcal{O}$ by a map
  $f : \Omega \to \mathcal{O}$, together with `inducedPointProb_eq_pmf_map` connecting
  `inducedPointProb` to `(ProbabilityTheory.uniformPMF Ω).map f`.
- `Papers.arxiv_2403_16666.inducedJointProb`,
  `Papers.arxiv_2403_16666.inducedCondEventGivenSample`,
  `Papers.arxiv_2403_16666.inducedCondSampleGivenEvent`: joint probability on $\Omega \times
  \mathcal{O}$ and conditional probabilities $p(A \mid B)$ and $p(B \mid A)$.
- `Papers.arxiv_2403_16666.TwoDice`, `Papers.arxiv_2403_16666.diceSum`,
  `Papers.arxiv_2403_16666.atLeastOneDieOne`: two-dice sample space, sum map, and worked
  examples (`dice_prob_sum_2`, `dice_prob_sum_6`, `dice_prob_sum_2_or_6`, `dice_prob_sum_lt_3`,
  `dice_joint_sum6_one`, `dice_cond_sum6_given_one`).
- `Papers.arxiv_2403_16666.aliceCredence`, `Papers.arxiv_2403_16666.bobInitialCredence`,
  `Papers.arxiv_2403_16666.bobUpdatedOnceCredence`,
  `Papers.arxiv_2403_16666.bobUpdatedTwiceCredence`,
  `Papers.arxiv_2403_16666.bobAdHocTwiceCredence`: Alice and Bob credence functions and all
  rational entries of both credence tables, plus `bobUpdatedTwiceCredence_five_ne_adHoc`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{def:induced_prob}`: `inducedPointProb`, `inducedPointProb_eq_pmf_map`,
  `inducedPointProb_eq_zero_of_notMem_range`.
- `\label{def:prob_event_space}`, `\label{def:prob_out_induced}`: `inducedEventProb`,
  `inducedEventProb_sdiff_compl_range`, `inducedEventProb_nonneg`, `inducedEventProb_le_one`,
  `inducedEventProb_univ`, `sum_inducedPointProb_eq_one`.
- `\label{def:sample_2_dice}`, `\label{def:sum_function}` (Example 1): `TwoDice`, `diceSum`,
  `dice_prob_sum_2`, `dice_prob_sum_6`, `dice_prob_sum_2_or_6`, `dice_prob_sum_lt_3`.
- `\label{subsec:conditional}`, `\label{def:cond_prob}` (Examples 2–3):
  `inducedJointProb`, `inducedJointProb_le_event`, `inducedJointProb_le_sample`,
  `sum_inducedJointProb_eq_one`, `inducedCondEventGivenSample`, `inducedCondSampleGivenEvent`,
  `dice_joint_sum6_one`, `dice_cond_sum6_given_one`.
- `\label{subsec:credence}`, `\label{tab:credences_2}`:
  `aliceCredence`, `bobInitialCredence`, `bobUpdatedOnceCredence`, `bobUpdatedTwiceCredence`,
  `bobAdHocTwiceCredence`, and the complete rational evaluation tables.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_16666

open scoped ENNReal

/-! ### Induced probability spaces -/

section InducedFramework

variable {Ω : Type*} {𝒪 : Type*} [Fintype Ω]

/-- The uniform probability assigned to a finite subset `B` of a finite sample space `Ω`. -/
noncomputable def uniformSampleProb (B : Finset Ω) : ℝ :=
  (B.card : ℝ) / (Fintype.card Ω : ℝ)

/-- Definitional formula for `uniformSampleProb`. -/
theorem uniformSampleProb_def (B : Finset Ω) :
    uniformSampleProb B = (B.card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uniformSampleProb
  rfl

/-- The uniform probability of any subset `B : Finset Ω` is nonnegative. -/
theorem uniformSampleProb_nonneg (B : Finset Ω) : 0 ≤ uniformSampleProb B := by
  rw [uniformSampleProb_def]
  positivity

/-- The uniform probability of any subset `B : Finset Ω` is at most `1`. -/
theorem uniformSampleProb_le_one (B : Finset Ω) : uniformSampleProb B ≤ 1 := by
  rw [uniformSampleProb_def]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (Finset.card_le_univ B)

/-- The uniform probability of the entire finite nonempty sample space `Finset.univ` is `1`. -/
@[simp]
theorem uniformSampleProb_univ [Nonempty Ω] :
    uniformSampleProb (Finset.univ : Finset Ω) = 1 := by
  rw [uniformSampleProb_def, Finset.card_univ,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The point probability at `a : 𝒪` induced from the uniform distribution on `Ω` by a map
`f : Ω → 𝒪`, defined as `#(f ⁻¹' {a}) / #Ω`. -/
noncomputable def inducedPointProb [DecidableEq 𝒪] (f : Ω → 𝒪) (a : 𝒪) : ℝ :=
  ((Finset.univ.filter (fun ω ↦ f ω = a)).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Definitional formula for `inducedPointProb`. -/
theorem inducedPointProb_def [DecidableEq 𝒪] (f : Ω → 𝒪) (a : 𝒪) :
    inducedPointProb f a =
      ((Finset.univ.filter (fun ω ↦ f ω = a)).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold inducedPointProb
  rfl

/-- On a finite nonempty sample space `Ω`, `inducedPointProb f a` coincides with the real-valued
probability mass of `a` under the pushforward `(ProbabilityTheory.uniformPMF Ω).map f`. -/
theorem inducedPointProb_eq_pmf_map [Nonempty Ω] [DecidableEq 𝒪] (f : Ω → 𝒪) (a : 𝒪) :
    inducedPointProb f a = (((ProbabilityTheory.uniformPMF Ω).map f) a).toReal := by
  rw [inducedPointProb_def, PMF.map_apply, tsum_fintype]
  have hsum :
      (∑ b : Ω, @ite _ (a = f b) (Classical.propDecidable _)
        (ProbabilityTheory.uniformPMF Ω b) 0) =
        ((Finset.univ.filter (fun ω ↦ f ω = a)).card : ℝ≥0∞) *
          (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    have h1 :
        (∑ b : Ω, @ite _ (a = f b) (Classical.propDecidable _)
          (ProbabilityTheory.uniformPMF Ω b) 0) =
          ∑ ω : Ω, if f ω = a then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [ProbabilityTheory.uniformPMF_apply]
      by_cases ha : a = f ω
      · simp [ha]
      · simp [ha, Ne.symm ha]
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Any point `a : 𝒪` outside the image `Set.range f` has zero induced probability. -/
theorem inducedPointProb_eq_zero_of_notMem_range [DecidableEq 𝒪] (f : Ω → 𝒪) {a : 𝒪}
    (ha : a ∉ Set.range f) : inducedPointProb f a = 0 := by
  rw [inducedPointProb_def]
  have hempty : Finset.univ.filter (fun ω ↦ f ω = a) = ∅ := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun h ↦ ha ⟨ω, h⟩
  simp [hempty]

/-- The induced probability of an event `A : Set 𝒪` under `f : Ω → 𝒪`, given by
`#(f ⁻¹' A) / #Ω`. -/
noncomputable def inducedEventProb (f : Ω → 𝒪) (A : Set 𝒪) [DecidablePred (· ∈ A)] : ℝ :=
  ((Finset.univ.filter (fun ω ↦ f ω ∈ A)).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Definitional formula for `inducedEventProb`. -/
theorem inducedEventProb_def (f : Ω → 𝒪) (A : Set 𝒪) [DecidablePred (· ∈ A)] :
    inducedEventProb f A =
      ((Finset.univ.filter (fun ω ↦ f ω ∈ A)).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold inducedEventProb
  rfl

/-- Removing the complement of `Set.range f` from `A` leaves `inducedEventProb f A` unchanged. -/
theorem inducedEventProb_sdiff_compl_range (f : Ω → 𝒪) (A : Set 𝒪)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ A \ (Set.range f)ᶜ)] :
    inducedEventProb f A = inducedEventProb f (A \ (Set.range f)ᶜ) := by
  rw [inducedEventProb_def, inducedEventProb_def]
  refine congrArg (fun s : Finset Ω ↦ (s.card : ℝ) / (Fintype.card Ω : ℝ)) ?_
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff, Set.mem_compl_iff,
    not_not, iff_self_and]
  exact fun _ ↦ ⟨ω, rfl⟩

/-- The induced probability of any singleton `{a}` equals `inducedPointProb f a`. -/
@[simp]
theorem inducedEventProb_singleton [DecidableEq 𝒪] (f : Ω → 𝒪) (a : 𝒪)
    [DecidablePred (· ∈ ({a} : Set 𝒪))] :
    inducedEventProb f {a} = inducedPointProb f a := by
  rw [inducedEventProb_def, inducedPointProb_def]
  refine congrArg (fun s : Finset Ω ↦ (s.card : ℝ) / (Fintype.card Ω : ℝ)) ?_
  ext ω
  simp

/-- The induced probability of any event `A : Set 𝒪` is nonnegative. -/
theorem inducedEventProb_nonneg (f : Ω → 𝒪) (A : Set 𝒪) [DecidablePred (· ∈ A)] :
    0 ≤ inducedEventProb f A := by
  rw [inducedEventProb_def]
  positivity

/-- The induced probability of any event `A : Set 𝒪` is at most `1`. -/
theorem inducedEventProb_le_one (f : Ω → 𝒪) (A : Set 𝒪) [DecidablePred (· ∈ A)] :
    inducedEventProb f A ≤ 1 := by
  rw [inducedEventProb_def]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)

/-- The induced probability of the empty event is `0`. -/
@[simp]
theorem inducedEventProb_empty (f : Ω → 𝒪) [DecidablePred (· ∈ (∅ : Set 𝒪))] :
    inducedEventProb f ∅ = 0 := by
  rw [inducedEventProb_def]
  simp

/-- The induced probability of `Set.univ` on a nonempty finite sample space is `1`. -/
@[simp]
theorem inducedEventProb_univ [Nonempty Ω] (f : Ω → 𝒪)
    [DecidablePred (· ∈ (Set.univ : Set 𝒪))] :
    inducedEventProb f Set.univ = 1 := by
  rw [inducedEventProb_def]
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hΩ]

/-- On a finite outcome type `𝒪`, the induced event probability of `A` decomposes as the sum of
point probabilities over `a ∈ A`. -/
theorem inducedEventProb_eq_sum_filter [Fintype 𝒪] [DecidableEq 𝒪] (f : Ω → 𝒪)
    (A : Set 𝒪) [DecidablePred (· ∈ A)] :
    inducedEventProb f A = ∑ a ∈ Finset.univ.filter (· ∈ A), inducedPointProb f a := by
  classical
  rw [inducedEventProb_def]
  simp_rw [inducedPointProb_def, ← Finset.sum_div]
  congr 1
  norm_cast
  have hpart :
      Finset.univ.filter (fun ω ↦ f ω ∈ A) =
        (Finset.univ.filter (· ∈ A)).biUnion (fun a ↦ Finset.univ.filter (fun ω ↦ f ω = a)) := by
    ext ω
    simp
  rw [hpart, Finset.card_biUnion]
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun ω hωa hωb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hωa hωb
  exact hab (hωa.symm.trans hωb)

/-- The induced point probabilities over a finite outcome space `𝒪` sum to `1`. -/
theorem sum_inducedPointProb_eq_one [Nonempty Ω] [Fintype 𝒪] [DecidableEq 𝒪] (f : Ω → 𝒪) :
    ∑ a : 𝒪, inducedPointProb f a = 1 := by
  classical
  have huniv : (Finset.univ : Finset 𝒪) = Finset.univ.filter (· ∈ (Set.univ : Set 𝒪)) := by
    ext a
    simp
  rw [huniv, ← inducedEventProb_eq_sum_filter, inducedEventProb_univ]

/-- For disjoint events `A` and `B`, `inducedEventProb` is additive. -/
theorem inducedEventProb_union_disjoint (f : Ω → 𝒪) {A B : Set 𝒪}
    (hAB : Disjoint A B) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    [DecidablePred (· ∈ A ∪ B)] :
    inducedEventProb f (A ∪ B) = inducedEventProb f A + inducedEventProb f B := by
  classical
  rw [inducedEventProb_def, inducedEventProb_def, inducedEventProb_def, ← add_div]
  congr 1
  norm_cast
  have hunion :
      Finset.univ.filter (fun ω ↦ f ω ∈ A ∪ B) =
        Finset.univ.filter (fun ω ↦ f ω ∈ A) ∪ Finset.univ.filter (fun ω ↦ f ω ∈ B) := by
    ext ω
    simp [Set.mem_union]
  rw [hunion, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun ω hωA hωB ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hωA hωB
  exact Set.disjoint_left.mp hAB hωA hωB

/-! ### Joint and conditional probability -/

/-- The joint probability `p(A & B)` of an event `A : Set 𝒪` in the outcome space and an event
`B : Set Ω` in the sample space, defined as `#(f ⁻¹' A ∩ B) / #Ω`. -/
noncomputable def inducedJointProb (f : Ω → 𝒪) (A : Set 𝒪) (B : Set Ω)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] : ℝ :=
  ((Finset.univ.filter (fun ω ↦ f ω ∈ A ∧ ω ∈ B)).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Definitional formula for `inducedJointProb`. -/
theorem inducedJointProb_def (f : Ω → 𝒪) (A : Set 𝒪) (B : Set Ω)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    inducedJointProb f A B =
      ((Finset.univ.filter (fun ω ↦ f ω ∈ A ∧ ω ∈ B)).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold inducedJointProb
  rfl

/-- Joint probability `p(A & B)` is nonnegative. -/
theorem inducedJointProb_nonneg (f : Ω → 𝒪) (A : Set 𝒪) (B : Set Ω)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    0 ≤ inducedJointProb f A B := by
  rw [inducedJointProb_def]
  positivity

/-- Joint probability `p(A & B)` is bounded above by the marginal event probability `p(A)`. -/
theorem inducedJointProb_le_event (f : Ω → 𝒪) (A : Set 𝒪) (B : Set Ω)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    inducedJointProb f A B ≤ inducedEventProb f A := by
  rw [inducedJointProb_def, inducedEventProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact hω.1

/-- Joint probability `p(A & B)` is bounded above by the marginal sample probability `p(B)`. -/
theorem inducedJointProb_le_sample (f : Ω → 𝒪) (A : Set 𝒪) (B : Set Ω)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    inducedJointProb f A B ≤ uniformSampleProb (Finset.univ.filter (· ∈ B)) := by
  rw [inducedJointProb_def, uniformSampleProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact hω.2

/-- Summing singleton joint probabilities `p({a} & {ω})` over all `(ω, a) : Ω × 𝒪` yields `1`. -/
theorem sum_inducedJointProb_eq_one [DecidableEq Ω] [Nonempty Ω] [Fintype 𝒪] [DecidableEq 𝒪]
    (f : Ω → 𝒪) :
    ∑ ω : Ω, ∑ a : 𝒪, inducedJointProb f {a} {ω} = 1 := by
  have hinner : ∀ ω : Ω, ∑ a : 𝒪, inducedJointProb f {a} {ω} = (1 : ℝ) / (Fintype.card Ω : ℝ) := by
    intro ω
    have hsingle : ∀ a : 𝒪,
        inducedJointProb f {a} {ω} = if a = f ω then (1 : ℝ) / (Fintype.card Ω : ℝ) else 0 := by
      intro a
      rw [inducedJointProb_def]
      split_ifs with ha
      · have hfilt : Finset.univ.filter (fun ω' ↦ f ω' ∈ ({a} : Set 𝒪) ∧ ω' ∈ ({ω} : Set Ω)) =
            {ω} := by
          ext ω'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ha.symm, h⟩⟩
        rw [hfilt, Finset.card_singleton, Nat.cast_one]
      · have hfilt : Finset.univ.filter (fun ω' ↦ f ω' ∈ ({a} : Set 𝒪) ∧ ω' ∈ ({ω} : Set Ω)) =
            ∅ := by
          ext ω'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
            Finset.notMem_empty, iff_false, not_and]
          intro h1 h2
          exact ha (h1.symm.trans (congrArg f h2))
        rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
    simp [hsingle]
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hinner, hΩ]

/-- Conditional probability `p(A | B) := p(A & B) / p(B)` of an outcome event `A : Set 𝒪` given a
sample event `B : Set Ω`. -/
noncomputable def inducedCondEventGivenSample (f : Ω → 𝒪) (A : Set 𝒪) (B : Set Ω)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] : ℝ :=
  inducedJointProb f A B / uniformSampleProb (Finset.univ.filter (· ∈ B))

/-- Definitional formula for `inducedCondEventGivenSample`. -/
theorem inducedCondEventGivenSample_def (f : Ω → 𝒪) (A : Set 𝒪) (B : Set Ω)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    inducedCondEventGivenSample f A B =
      inducedJointProb f A B / uniformSampleProb (Finset.univ.filter (· ∈ B)) := by
  unfold inducedCondEventGivenSample
  rfl

/-- When `Ω` is nonempty, `inducedCondEventGivenSample f A B` simplifies to
`#(f ⁻¹' A ∩ B) / #B`. -/
theorem inducedCondEventGivenSample_eq_card_div [Nonempty Ω] (f : Ω → 𝒪) (A : Set 𝒪) (B : Set Ω)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    inducedCondEventGivenSample f A B =
      ((Finset.univ.filter (fun ω ↦ f ω ∈ A ∧ ω ∈ B)).card : ℝ) /
        ((Finset.univ.filter (· ∈ B)).card : ℝ) := by
  rw [inducedCondEventGivenSample_def, inducedJointProb_def, uniformSampleProb_def]
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_div_div_cancel_right₀ hΩ _ _

/-- Conditional probability `p(A | B)` is nonnegative. -/
theorem inducedCondEventGivenSample_nonneg (f : Ω → 𝒪) (A : Set 𝒪) (B : Set Ω)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    0 ≤ inducedCondEventGivenSample f A B := by
  rw [inducedCondEventGivenSample_def]
  exact div_nonneg (inducedJointProb_nonneg f A B) (uniformSampleProb_nonneg _)

/-- Conditional probability `p(A | B)` is at most `1`. -/
theorem inducedCondEventGivenSample_le_one (f : Ω → 𝒪) (A : Set 𝒪) (B : Set Ω)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    inducedCondEventGivenSample f A B ≤ 1 := by
  rw [inducedCondEventGivenSample_def]
  rcases eq_or_lt_of_le (uniformSampleProb_nonneg (Finset.univ.filter (· ∈ B))) with h0 | hpos
  · simp [← h0]
  · rw [div_le_one hpos]
    exact inducedJointProb_le_sample f A B

/-- Conditional probability `p(B | A) := p(A & B) / p(A)` of a sample event `B : Set Ω` given an
outcome event `A : Set 𝒪`. -/
noncomputable def inducedCondSampleGivenEvent (f : Ω → 𝒪) (B : Set Ω) (A : Set 𝒪)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] : ℝ :=
  inducedJointProb f A B / inducedEventProb f A

/-- Definitional formula for `inducedCondSampleGivenEvent`. -/
theorem inducedCondSampleGivenEvent_def (f : Ω → 𝒪) (B : Set Ω) (A : Set 𝒪)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    inducedCondSampleGivenEvent f B A = inducedJointProb f A B / inducedEventProb f A := by
  unfold inducedCondSampleGivenEvent
  rfl

/-- When `Ω` is nonempty, `inducedCondSampleGivenEvent f B A` simplifies to
`#(f ⁻¹' A ∩ B) / #(f ⁻¹' A)`. -/
theorem inducedCondSampleGivenEvent_eq_card_div [Nonempty Ω] (f : Ω → 𝒪) (B : Set Ω) (A : Set 𝒪)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    inducedCondSampleGivenEvent f B A =
      ((Finset.univ.filter (fun ω ↦ f ω ∈ A ∧ ω ∈ B)).card : ℝ) /
        ((Finset.univ.filter (fun ω ↦ f ω ∈ A)).card : ℝ) := by
  rw [inducedCondSampleGivenEvent_def, inducedJointProb_def, inducedEventProb_def]
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_div_div_cancel_right₀ hΩ _ _

/-- Conditional probability `p(B | A)` is nonnegative. -/
theorem inducedCondSampleGivenEvent_nonneg (f : Ω → 𝒪) (B : Set Ω) (A : Set 𝒪)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    0 ≤ inducedCondSampleGivenEvent f B A := by
  rw [inducedCondSampleGivenEvent_def]
  exact div_nonneg (inducedJointProb_nonneg f A B) (inducedEventProb_nonneg f A)

/-- Conditional probability `p(B | A)` is at most `1`. -/
theorem inducedCondSampleGivenEvent_le_one (f : Ω → 𝒪) (B : Set Ω) (A : Set 𝒪)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    inducedCondSampleGivenEvent f B A ≤ 1 := by
  rw [inducedCondSampleGivenEvent_def]
  rcases eq_or_lt_of_le (inducedEventProb_nonneg f A) with h0 | hpos
  · simp [← h0]
  · rw [div_le_one hpos]
    exact inducedJointProb_le_event f A B

end InducedFramework

/-! ### Two-dice examples and Alice/Bob credence tables -/

/-- Sample space `Fin 6 × Fin 6` of ordered outcomes `(i, j)` for rolling two fair 6-sided
dice, where `Fin 6` index `k` represents face value `k + 1`. -/
abbrev TwoDice := Fin 6 × Fin 6

/-- The two-dice sample space has cardinality `36`. -/
theorem card_twoDice : Fintype.card TwoDice = 36 := by decide

/-- The sum of the two die faces for `p : TwoDice`, taking integer values in `{2, ..., 12}`. -/
def diceSum (p : TwoDice) : ℕ :=
  (p.1.val + 1) + (p.2.val + 1)

/-- Definitional formula for `diceSum`. -/
theorem diceSum_def (p : TwoDice) : diceSum p = (p.1.val + 1) + (p.2.val + 1) := by
  unfold diceSum
  rfl

/-- Evaluation of `diceSum` on an explicit pair `(i, j) : TwoDice`. -/
@[simp]
theorem diceSum_apply (i j : Fin 6) : diceSum (i, j) = (i.val + 1) + (j.val + 1) := by
  unfold diceSum
  rfl

private def diceSumCount (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : TwoDice ↦ diceSum p = s)).card

private lemma dice_pointProb_eq_div (s : ℕ) :
    inducedPointProb diceSum s = (diceSumCount s : ℝ) / 36 := by
  rw [inducedPointProb_def, card_twoDice]
  rfl

/-- Any integer `n < 2` lies outside the range of `diceSum`, so its induced probability is `0`. -/
theorem dice_prob_sum_of_lt_two {n : ℕ} (hn : n < 2) : inducedPointProb diceSum n = 0 := by
  apply inducedPointProb_eq_zero_of_notMem_range
  rintro ⟨p, rfl⟩
  rw [diceSum_def] at hn
  omega

/-- Any integer `12 < n` lies outside the range of `diceSum`, so its induced probability is `0`. -/
theorem dice_prob_sum_of_gt_twelve {n : ℕ} (hn : 12 < n) : inducedPointProb diceSum n = 0 := by
  apply inducedPointProb_eq_zero_of_notMem_range
  rintro ⟨p, rfl⟩
  have h1 : p.1.val < 6 := p.1.isLt
  have h2 : p.2.val < 6 := p.2.isLt
  rw [diceSum_def] at hn
  omega

/-- Example 1: `p(s = 2) = 1 / 36`. -/
theorem dice_prob_sum_2 : inducedPointProb diceSum 2 = 1 / 36 := by
  rw [dice_pointProb_eq_div]
  have hc : diceSumCount 2 = 1 := by decide
  rw [hc]
  norm_num

/-- Example 1: `p(s = 6) = 5 / 36`. -/
theorem dice_prob_sum_6 : inducedPointProb diceSum 6 = 5 / 36 := by
  rw [dice_pointProb_eq_div]
  have hc : diceSumCount 6 = 5 := by decide
  rw [hc]
  norm_num

/-- Example 1: `p(s = 2 or 6) = 1 / 6`. -/
theorem dice_prob_sum_2_or_6 : inducedEventProb diceSum {2, 6} = 1 / 6 := by
  rw [inducedEventProb_def, card_twoDice]
  have hc : (Finset.univ.filter (fun p : TwoDice ↦ diceSum p ∈ ({2, 6} : Set ℕ))).card = 6 := by
    decide
  rw [hc]
  norm_num

/-- Example 1: `p(s < 3) = 1 / 36`. -/
theorem dice_prob_sum_lt_3 : inducedEventProb diceSum {n : ℕ | n < 3} = 1 / 36 := by
  rw [inducedEventProb_def, card_twoDice]
  have hc : (Finset.univ.filter (fun p : TwoDice ↦ diceSum p ∈ ({n : ℕ | n < 3} : Set ℕ))).card =
      1 := by
    decide
  rw [hc]
  norm_num

/-- Sample event `B` consisting of two-dice rolls in which at least one die shows `1`. -/
def atLeastOneDieOne : Set TwoDice :=
  {p : TwoDice | p.1.val + 1 = 1 ∨ p.2.val + 1 = 1}

/-- Definitional characterization of membership in `atLeastOneDieOne`. -/
theorem atLeastOneDieOne_def :
    atLeastOneDieOne = {p : TwoDice | p.1.val + 1 = 1 ∨ p.2.val + 1 = 1} := by
  unfold atLeastOneDieOne
  rfl

/-- Membership criterion for `atLeastOneDieOne`. -/
@[simp]
theorem mem_atLeastOneDieOne_iff (p : TwoDice) :
    p ∈ atLeastOneDieOne ↔ p.1.val + 1 = 1 ∨ p.2.val + 1 = 1 := by
  unfold atLeastOneDieOne
  rfl

/-- Decidability instance for membership in `atLeastOneDieOne`. -/
instance instDecidableMemAtLeastOneDieOne : DecidablePred (· ∈ atLeastOneDieOne) :=
  fun p ↦ decidable_of_iff (p.1.val + 1 = 1 ∨ p.2.val + 1 = 1) (mem_atLeastOneDieOne_iff p).symm

/-- Example 2: `p((s = 6) & B) = 1 / 18` where `B` is the event that at least one die is `1`. -/
theorem dice_joint_sum6_one : inducedJointProb diceSum {6} atLeastOneDieOne = 1 / 18 := by
  rw [inducedJointProb_def, card_twoDice]
  have hc :
      (Finset.univ.filter
        (fun p : TwoDice ↦ diceSum p ∈ ({6} : Set ℕ) ∧ p ∈ atLeastOneDieOne)).card = 2 := by
    decide
  rw [hc]
  norm_num

/-- Example 3: `p(s = 6 | B) = 2 / 11` where `B` is the event that at least one die is `1`. -/
theorem dice_cond_sum6_given_one :
    inducedCondEventGivenSample diceSum {6} atLeastOneDieOne = 2 / 11 := by
  rw [inducedCondEventGivenSample_eq_card_div]
  have hc1 :
      (Finset.univ.filter
        (fun p : TwoDice ↦ diceSum p ∈ ({6} : Set ℕ) ∧ p ∈ atLeastOneDieOne)).card = 2 := by
    decide
  have hc2 : (Finset.univ.filter (· ∈ atLeastOneDieOne)).card = 11 := by decide
  rw [hc1, hc2]
  norm_num

/-- Alice's credence function `C_A(s) = p(s | d_1 = 5)` after observing the first die face `5`. -/
noncomputable def aliceCredence (s : ℕ) : ℝ :=
  inducedCondEventGivenSample diceSum {s} {p : TwoDice | p.1.val + 1 = 5}

/-- Definitional formula for `aliceCredence`. -/
theorem aliceCredence_def (s : ℕ) :
    aliceCredence s =
      inducedCondEventGivenSample diceSum {s} {p : TwoDice | p.1.val + 1 = 5} := by
  unfold aliceCredence
  rfl

/-- Bob's initial credence function `C_B(s) = p(s)` with no private information. -/
noncomputable def bobInitialCredence (s : ℕ) : ℝ :=
  inducedPointProb diceSum s

/-- Definitional formula for `bobInitialCredence`. -/
theorem bobInitialCredence_def (s : ℕ) : bobInitialCredence s = inducedPointProb diceSum s := by
  unfold bobInitialCredence
  rfl

/-- Bob's updated credence `C'_B(s) = p(s | s ≠ 4)` after Alice announces `s = 4` is impossible. -/
noncomputable def bobUpdatedOnceCredence (s : ℕ) : ℝ :=
  inducedCondEventGivenSample diceSum {s} {p : TwoDice | diceSum p ≠ 4}

/-- Definitional formula for `bobUpdatedOnceCredence`. -/
theorem bobUpdatedOnceCredence_def (s : ℕ) :
    bobUpdatedOnceCredence s =
      inducedCondEventGivenSample diceSum {s} {p : TwoDice | diceSum p ≠ 4} := by
  unfold bobUpdatedOnceCredence
  rfl

/-- Bob's second updated credence `C''_B(s) = p(s | d_1 ≥ 4)` after learning Alice observed
`d_1`. -/
noncomputable def bobUpdatedTwiceCredence (s : ℕ) : ℝ :=
  inducedCondEventGivenSample diceSum {s} {p : TwoDice | 4 ≤ p.1.val + 1}

/-- Definitional formula for `bobUpdatedTwiceCredence`. -/
theorem bobUpdatedTwiceCredence_def (s : ℕ) :
    bobUpdatedTwiceCredence s =
      inducedCondEventGivenSample diceSum {s} {p : TwoDice | 4 ≤ p.1.val + 1} := by
  unfold bobUpdatedTwiceCredence
  rfl

/-- Bob's ad hoc second credence obtained by renormalizing `C'_B` on the remaining sums `s ≥ 5`
while ignoring the sample-space correlation induced by `diceSum`. -/
noncomputable def bobAdHocTwiceCredence (s : ℕ) : ℝ :=
  if 5 ≤ s then
    bobUpdatedOnceCredence s / ∑ k ∈ Finset.Icc 5 12, bobUpdatedOnceCredence k
  else 0

/-- Definitional formula for `bobAdHocTwiceCredence`. -/
theorem bobAdHocTwiceCredence_def (s : ℕ) :
    bobAdHocTwiceCredence s =
      if 5 ≤ s then
        bobUpdatedOnceCredence s / ∑ k ∈ Finset.Icc 5 12, bobUpdatedOnceCredence k
      else 0 := by
  unfold bobAdHocTwiceCredence
  rfl

private def aliceCount (s : ℕ) : ℕ :=
  (Finset.univ.filter
    (fun ω : TwoDice ↦
      diceSum ω ∈ ({s} : Set ℕ) ∧ ω ∈ ({p : TwoDice | p.1.val + 1 = 5} : Set TwoDice))).card

private def bobOnceCount (s : ℕ) : ℕ :=
  (Finset.univ.filter
    (fun ω : TwoDice ↦
      diceSum ω ∈ ({s} : Set ℕ) ∧ ω ∈ ({p : TwoDice | diceSum p ≠ 4} : Set TwoDice))).card

private def bobTwiceCount (s : ℕ) : ℕ :=
  (Finset.univ.filter
    (fun ω : TwoDice ↦
      diceSum ω ∈ ({s} : Set ℕ) ∧ ω ∈ ({p : TwoDice | 4 ≤ p.1.val + 1} : Set TwoDice))).card

private lemma aliceCredence_eq_div (s : ℕ) : aliceCredence s = (aliceCount s : ℝ) / 6 := by
  rw [aliceCredence_def, inducedCondEventGivenSample_eq_card_div]
  have hd :
      (Finset.univ.filter (· ∈ ({p : TwoDice | p.1.val + 1 = 5} : Set TwoDice))).card = 6 := by
    decide
  rw [hd]
  rfl

private lemma bobInitialCredence_eq_div (s : ℕ) :
    bobInitialCredence s = (diceSumCount s : ℝ) / 36 :=
  dice_pointProb_eq_div s

private lemma bobUpdatedOnceCredence_eq_div (s : ℕ) :
    bobUpdatedOnceCredence s = (bobOnceCount s : ℝ) / 33 := by
  rw [bobUpdatedOnceCredence_def, inducedCondEventGivenSample_eq_card_div]
  have hd :
      (Finset.univ.filter (· ∈ ({p : TwoDice | diceSum p ≠ 4} : Set TwoDice))).card = 33 := by
    decide
  rw [hd]
  rfl

private lemma bobUpdatedTwiceCredence_eq_div (s : ℕ) :
    bobUpdatedTwiceCredence s = (bobTwiceCount s : ℝ) / 18 := by
  rw [bobUpdatedTwiceCredence_def, inducedCondEventGivenSample_eq_card_div]
  have hd :
      (Finset.univ.filter (· ∈ ({p : TwoDice | 4 ≤ p.1.val + 1} : Set TwoDice))).card = 18 := by
    decide
  rw [hd]
  rfl

/-- Table 1 (row `C_A`): Alice's credence `C_A(2) = 0`. -/
theorem aliceCredence_2 : aliceCredence 2 = 0 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 2 = 0 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_A`): Alice's credence `C_A(3) = 0`. -/
theorem aliceCredence_3 : aliceCredence 3 = 0 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 3 = 0 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_A`): Alice's credence `C_A(4) = 0`. -/
theorem aliceCredence_4 : aliceCredence 4 = 0 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 4 = 0 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_A`): Alice's credence `C_A(5) = 0`. -/
theorem aliceCredence_5 : aliceCredence 5 = 0 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 5 = 0 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_A`): Alice's credence `C_A(6) = 1 / 6`. -/
theorem aliceCredence_6 : aliceCredence 6 = 1 / 6 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 6 = 1 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_A`): Alice's credence `C_A(7) = 1 / 6`. -/
theorem aliceCredence_7 : aliceCredence 7 = 1 / 6 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 7 = 1 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_A`): Alice's credence `C_A(8) = 1 / 6`. -/
theorem aliceCredence_8 : aliceCredence 8 = 1 / 6 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 8 = 1 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_A`): Alice's credence `C_A(9) = 1 / 6`. -/
theorem aliceCredence_9 : aliceCredence 9 = 1 / 6 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 9 = 1 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_A`): Alice's credence `C_A(10) = 1 / 6`. -/
theorem aliceCredence_10 : aliceCredence 10 = 1 / 6 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 10 = 1 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_A`): Alice's credence `C_A(11) = 1 / 6`. -/
theorem aliceCredence_11 : aliceCredence 11 = 1 / 6 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 11 = 1 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_A`): Alice's credence `C_A(12) = 0`. -/
theorem aliceCredence_12 : aliceCredence 12 = 0 := by
  rw [aliceCredence_eq_div]; have h : aliceCount 12 = 0 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(2) = 1 / 36`. -/
theorem bobInitialCredence_2 : bobInitialCredence 2 = 1 / 36 := dice_prob_sum_2

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(3) = 1 / 18`. -/
theorem bobInitialCredence_3 : bobInitialCredence 3 = 1 / 18 := by
  rw [bobInitialCredence_eq_div]; have h : diceSumCount 3 = 2 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(4) = 1 / 12`. -/
theorem bobInitialCredence_4 : bobInitialCredence 4 = 1 / 12 := by
  rw [bobInitialCredence_eq_div]; have h : diceSumCount 4 = 3 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(5) = 1 / 9`. -/
theorem bobInitialCredence_5 : bobInitialCredence 5 = 1 / 9 := by
  rw [bobInitialCredence_eq_div]; have h : diceSumCount 5 = 4 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(6) = 5 / 36`. -/
theorem bobInitialCredence_6 : bobInitialCredence 6 = 5 / 36 := dice_prob_sum_6

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(7) = 1 / 6`. -/
theorem bobInitialCredence_7 : bobInitialCredence 7 = 1 / 6 := by
  rw [bobInitialCredence_eq_div]; have h : diceSumCount 7 = 6 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(8) = 5 / 36`. -/
theorem bobInitialCredence_8 : bobInitialCredence 8 = 5 / 36 := by
  rw [bobInitialCredence_eq_div]; have h : diceSumCount 8 = 5 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(9) = 1 / 9`. -/
theorem bobInitialCredence_9 : bobInitialCredence 9 = 1 / 9 := by
  rw [bobInitialCredence_eq_div]; have h : diceSumCount 9 = 4 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(10) = 1 / 12`. -/
theorem bobInitialCredence_10 : bobInitialCredence 10 = 1 / 12 := by
  rw [bobInitialCredence_eq_div]; have h : diceSumCount 10 = 3 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(11) = 1 / 18`. -/
theorem bobInitialCredence_11 : bobInitialCredence 11 = 1 / 18 := by
  rw [bobInitialCredence_eq_div]; have h : diceSumCount 11 = 2 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C_B`): Bob's initial credence `C_B(12) = 1 / 36`. -/
theorem bobInitialCredence_12 : bobInitialCredence 12 = 1 / 36 := by
  rw [bobInitialCredence_eq_div]; have h : diceSumCount 12 = 1 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(2) = 1 / 33`. -/
theorem bobUpdatedOnceCredence_2 : bobUpdatedOnceCredence 2 = 1 / 33 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 2 = 1 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(3) = 2 / 33`. -/
theorem bobUpdatedOnceCredence_3 : bobUpdatedOnceCredence 3 = 2 / 33 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 3 = 2 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(4) = 0`. -/
theorem bobUpdatedOnceCredence_4 : bobUpdatedOnceCredence 4 = 0 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 4 = 0 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(5) = 4 / 33`. -/
theorem bobUpdatedOnceCredence_5 : bobUpdatedOnceCredence 5 = 4 / 33 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 5 = 4 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(6) = 5 / 33`. -/
theorem bobUpdatedOnceCredence_6 : bobUpdatedOnceCredence 6 = 5 / 33 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 6 = 5 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(7) = 6 / 33`. -/
theorem bobUpdatedOnceCredence_7 : bobUpdatedOnceCredence 7 = 6 / 33 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 7 = 6 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(8) = 5 / 33`. -/
theorem bobUpdatedOnceCredence_8 : bobUpdatedOnceCredence 8 = 5 / 33 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 8 = 5 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(9) = 4 / 33`. -/
theorem bobUpdatedOnceCredence_9 : bobUpdatedOnceCredence 9 = 4 / 33 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 9 = 4 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(10) = 1 / 11`. -/
theorem bobUpdatedOnceCredence_10 : bobUpdatedOnceCredence 10 = 1 / 11 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 10 = 3 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(11) = 2 / 33`. -/
theorem bobUpdatedOnceCredence_11 : bobUpdatedOnceCredence 11 = 2 / 33 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 11 = 2 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C'_B`): Bob's first updated credence `C'_B(12) = 1 / 33`. -/
theorem bobUpdatedOnceCredence_12 : bobUpdatedOnceCredence 12 = 1 / 33 := by
  rw [bobUpdatedOnceCredence_eq_div]; have h : bobOnceCount 12 = 1 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(2) = 0`. -/
theorem bobUpdatedTwiceCredence_2 : bobUpdatedTwiceCredence 2 = 0 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 2 = 0 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(3) = 0`. -/
theorem bobUpdatedTwiceCredence_3 : bobUpdatedTwiceCredence 3 = 0 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 3 = 0 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(4) = 0`. -/
theorem bobUpdatedTwiceCredence_4 : bobUpdatedTwiceCredence 4 = 0 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 4 = 0 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(5) = 1 / 18`. -/
theorem bobUpdatedTwiceCredence_5 : bobUpdatedTwiceCredence 5 = 1 / 18 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 5 = 1 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(6) = 1 / 9`. -/
theorem bobUpdatedTwiceCredence_6 : bobUpdatedTwiceCredence 6 = 1 / 9 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 6 = 2 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(7) = 1 / 6`. -/
theorem bobUpdatedTwiceCredence_7 : bobUpdatedTwiceCredence 7 = 1 / 6 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 7 = 3 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(8) = 1 / 6`. -/
theorem bobUpdatedTwiceCredence_8 : bobUpdatedTwiceCredence 8 = 1 / 6 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 8 = 3 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(9) = 1 / 6`. -/
theorem bobUpdatedTwiceCredence_9 : bobUpdatedTwiceCredence 9 = 1 / 6 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 9 = 3 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(10) = 1 / 6`. -/
theorem bobUpdatedTwiceCredence_10 : bobUpdatedTwiceCredence 10 = 1 / 6 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 10 = 3 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(11) = 1 / 9`. -/
theorem bobUpdatedTwiceCredence_11 : bobUpdatedTwiceCredence 11 = 1 / 9 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 11 = 2 := by decide
  rw [h]; norm_num

/-- Table 1 (row `C''_B`): Bob's second updated credence `C''_B(12) = 1 / 18`. -/
theorem bobUpdatedTwiceCredence_12 : bobUpdatedTwiceCredence 12 = 1 / 18 := by
  rw [bobUpdatedTwiceCredence_eq_div]; have h : bobTwiceCount 12 = 1 := by decide
  rw [h]; norm_num

private lemma sum_bobUpdatedOnce_Icc_5_12 :
    ∑ k ∈ Finset.Icc 5 12, bobUpdatedOnceCredence k = 30 / 33 := by
  have h512 : Finset.Icc 5 12 = {5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [h512]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, bobUpdatedOnceCredence_5, bobUpdatedOnceCredence_6,
    bobUpdatedOnceCredence_7, bobUpdatedOnceCredence_8, bobUpdatedOnceCredence_9,
    bobUpdatedOnceCredence_10, bobUpdatedOnceCredence_11, bobUpdatedOnceCredence_12]
  norm_num

private lemma bobAdHocTwiceCredence_of_ge_five {s : ℕ} (hs : 5 ≤ s) :
    bobAdHocTwiceCredence s = bobUpdatedOnceCredence s / (30 / 33) := by
  rw [bobAdHocTwiceCredence_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
    sum_bobUpdatedOnce_Icc_5_12]

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 2` is `0`. -/
theorem bobAdHocTwiceCredence_2 : bobAdHocTwiceCredence 2 = 0 := by
  rw [bobAdHocTwiceCredence_def]
  simp

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 3` is `0`. -/
theorem bobAdHocTwiceCredence_3 : bobAdHocTwiceCredence 3 = 0 := by
  rw [bobAdHocTwiceCredence_def]
  simp

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 4` is `0`. -/
theorem bobAdHocTwiceCredence_4 : bobAdHocTwiceCredence 4 = 0 := by
  rw [bobAdHocTwiceCredence_def]
  simp

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 5` is `2 / 15`. -/
theorem bobAdHocTwiceCredence_5 : bobAdHocTwiceCredence 5 = 2 / 15 := by
  rw [bobAdHocTwiceCredence_of_ge_five (by decide), bobUpdatedOnceCredence_5]
  norm_num

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 6` is `1 / 6`. -/
theorem bobAdHocTwiceCredence_6 : bobAdHocTwiceCredence 6 = 1 / 6 := by
  rw [bobAdHocTwiceCredence_of_ge_five (by decide), bobUpdatedOnceCredence_6]
  norm_num

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 7` is `1 / 5`. -/
theorem bobAdHocTwiceCredence_7 : bobAdHocTwiceCredence 7 = 1 / 5 := by
  rw [bobAdHocTwiceCredence_of_ge_five (by decide), bobUpdatedOnceCredence_7]
  norm_num

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 8` is `1 / 6`. -/
theorem bobAdHocTwiceCredence_8 : bobAdHocTwiceCredence 8 = 1 / 6 := by
  rw [bobAdHocTwiceCredence_of_ge_five (by decide), bobUpdatedOnceCredence_8]
  norm_num

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 9` is `2 / 15`. -/
theorem bobAdHocTwiceCredence_9 : bobAdHocTwiceCredence 9 = 2 / 15 := by
  rw [bobAdHocTwiceCredence_of_ge_five (by decide), bobUpdatedOnceCredence_9]
  norm_num

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 10` is `1 / 10`. -/
theorem bobAdHocTwiceCredence_10 : bobAdHocTwiceCredence 10 = 1 / 10 := by
  rw [bobAdHocTwiceCredence_of_ge_five (by decide), bobUpdatedOnceCredence_10]
  norm_num

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 11` is `1 / 15`. -/
theorem bobAdHocTwiceCredence_11 : bobAdHocTwiceCredence 11 = 1 / 15 := by
  rw [bobAdHocTwiceCredence_of_ge_five (by decide), bobUpdatedOnceCredence_11]
  norm_num

/-- Table 2 (ad hoc `C''_B`): Bob's ad hoc second credence at `s = 12` is `1 / 30`. -/
theorem bobAdHocTwiceCredence_12 : bobAdHocTwiceCredence 12 = 1 / 30 := by
  rw [bobAdHocTwiceCredence_of_ge_five (by decide), bobUpdatedOnceCredence_12]
  norm_num

/-- The exact induced credence `bobUpdatedTwiceCredence 5 = 1 / 18` differs from the ad hoc
renormalized credence `bobAdHocTwiceCredence 5 = 2 / 15`. -/
theorem bobUpdatedTwiceCredence_five_ne_adHoc :
    bobUpdatedTwiceCredence 5 ≠ bobAdHocTwiceCredence 5 := by
  rw [bobUpdatedTwiceCredence_5, bobAdHocTwiceCredence_5]
  norm_num

end Papers.arxiv_2403_16666
