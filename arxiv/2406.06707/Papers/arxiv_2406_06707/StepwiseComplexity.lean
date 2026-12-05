module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teddy Meissner, Karl Glasner, "Simultaneous
   model discovery and state estimation under high data corruption", arXiv:2406.06707,
   https://arxiv.org/abs/2406.06707, DOI: https://doi.org/10.1137/24m1681008. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06707.StepwiseAlgorithm

import Mathlib.Order.Interval.Finset.Nat

/-!
# Priority-Chain Complexity, Repaired Iteration Bounds, and Discrete-Convex Optimality

Lean 4 formalization of the priority-chain execution trace, distinct-mask bound
$\lceil p / k_0 \rceil + k_0 + 1$, sharp repaired unmemoized iteration bounds, and discrete-convex
global optimality along a fixed ranking order for Section 3.2 of Teddy Meissner and Karl Glasner,
*Simultaneous model discovery and state estimation under high data corruption*
(`arXiv:2406.06707`, `Manuscript.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_06707.evaluatedMasks`, `Papers.arxiv_2406_06707.card_evaluatedMasks_le`:
  distinct candidate masks evaluated before halting satisfy
  $|E| \le \lceil p / k_0 \rceil + k_0 + 1$.
* `Papers.arxiv_2406_06707.halted_iterate_repaired_bound_of_empty_not_accepted`,
  `Papers.arxiv_2406_06707.halted_iterate_repaired_bound_unconditional`: sharp repaired
  unmemoized iteration bounds ($\lceil p / k_0 \rceil + k_0 + 2$ when coarse pruning does not
  accept the empty model; $p + 2$ for $k_0 = 1$ and $\lceil p / k_0 \rceil + k_0 + 3$ for
  $k_0 \ge 2$ unconditionally).
* `Papers.arxiv_2406_06707.stepwise_globalMin_of_isDiscreteConvex`: global optimality of the
  returned interior mask cardinality under `IsDiscreteConvex`.

## Source correspondence

*  (lines 476–487): `evaluatedMasks`, `card_evaluatedMasks_le`,
  `halted_iterate_repaired_bound_of_empty_not_accepted`,
  `halted_iterate_repaired_bound_unconditional`, `stepwise_globalMin_of_isDiscreteConvex`.

## Formalization Notes

* Line 476 of `arXiv:2406.06707` states that the adaptive stepwise algorithm requires at most
  $\lceil p / k_0 \rceil + k_0 + 1$ iterations. That expression bounds the number of **distinct
  candidate masks** (`card_evaluatedMasks_le`), whereas unmemoized loop execution re-evaluates the
  coarse mask of cardinality $m_c + k_0$ during backward recovery to trigger `break` (see
  `Papers/arxiv_2406_06707/StepwiseCounterexample.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2406_06707

open EuclideanSpace Set

noncomputable section

/-- Set of distinct candidate masks `mCand` evaluated before halting. -/
def evaluatedMasks {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) (k₀ : ℕ) : Finset (Finset (Fin p)) :=
  ((Finset.range (stepwiseMaxFuel p)).filter fun t ↦
    !((stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)).halted).image fun t ↦
      ((stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)).mCand

theorem evaluatedMasks_def {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (thetaDag : StepwiseState p → EuclideanSpace ℝ (Fin p)) (k₀ : ℕ) :
    evaluatedMasks icOf thetaDag k₀ =
      ((Finset.range (stepwiseMaxFuel p)).filter fun t ↦
        !((stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)).halted).image fun t ↦
          ((stepwiseStep icOf thetaDag)^[t] (initStepwiseState p k₀)).mCand := by rfl

private lemma card_evaluatedMasks_le_of_idx {p k₀ T : ℕ} (icOf : Finset (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p))
    (hT : ((stepwiseStep icOf (fun _ ↦ θ₀))^[T] (initStepwiseState p k₀)).halted = true)
    (I : Finset ℕ)
    (hcov : ∀ s < T, ∃ i ∈ I,
      ((stepwiseStep icOf (fun _ ↦ θ₀))^[s] (initStepwiseState p k₀)).mCand = topMask θ₀ i) :
    (evaluatedMasks icOf (fun _ ↦ θ₀) k₀).card ≤ I.card := by
  refine (Finset.card_le_card (t := I.image (topMask θ₀)) fun M hM ↦ ?_).trans Finset.card_image_le
  simp only [evaluatedMasks, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Bool.not_eq_true'] at hM
  obtain ⟨s, ⟨_, hnh⟩, rfl⟩ := hM
  have hs : s < T := by
    by_contra hge; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hge)
    rw [Nat.add_comm, Function.iterate_add_apply, stepwiseStep_iterate_of_halted _ _ hT, hT] at hnh
    exact Bool.noConfusion hnh
  obtain ⟨i, hi, heq⟩ := hcov s hs
  exact Finset.mem_image.mpr ⟨i, hi, heq.symm⟩

private lemma forwardUnit_trace {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    ∀ m ≤ p,
      let st : StepwiseState p :=
        ⟨topMask θ₀ (m - 1), topMask θ₀ m, icOf (topMask θ₀ m), 1, .forward, false, false⟩
      ∃ t ≤ m, ((stepwiseStep icOf (fun _ ↦ θ₀))^[t + 1] st).halted = true ∧
        ((stepwiseStep icOf (fun _ ↦ θ₀))^[t + 1] st).mStar = topMask θ₀ (m - t) ∧
        (∀ s ≤ t, ((stepwiseStep icOf (fun _ ↦ θ₀))^[s] st).mCand = topMask θ₀ (m - 1 - s)) ∧
        (∀ s < t, icOf (topMask θ₀ (m - 1 - s)) < icOf (topMask θ₀ (m - s))) ∧
        icOf (topMask θ₀ (m - t)) ≤ icOf (topMask θ₀ (m - t - 1))
  | 0, _ => by
    intro st
    have h1 : stepwiseStep icOf (fun _ ↦ θ₀) st = { st with halted := true } := by
      simp [st, stepwiseStep_def]
    refine ⟨0, le_rfl, ?_, ?_, ?_, fun _ h ↦ absurd h (Nat.not_lt_zero _), le_rfl⟩
    · rw [Function.iterate_one, h1]
    · rw [Function.iterate_one, h1]
    · intro s hs; obtain rfl : s = 0 := by omega
      simp [st]
  | m + 1, hm => by
    intro st
    by_cases hlt : icOf (topMask θ₀ m) < icOf (topMask θ₀ (m + 1))
    · have hlt_t : (icOf (topMask θ₀ m) : WithTop ℝ) < icOf (topMask θ₀ (m + 1)) :=
        WithTop.coe_lt_coe.mpr hlt
      have h1 : stepwiseStep icOf (fun _ ↦ θ₀) st =
          ⟨topMask θ₀ (m - 1), topMask θ₀ m, icOf (topMask θ₀ m), 1, .forward, false, false⟩ := by
        simp only [st, Nat.add_sub_cancel, stepwiseStep_def, Bool.false_eq_true, Bool.false_and,
          ↓reduceIte, hlt_t, updateMask_topMask_forward θ₀ (by omega : m ≤ p) 1]
      obtain ⟨t, htm, hth, hstar, hcand, hdec, hstop⟩ := forwardUnit_trace icOf θ₀ m (by omega)
      refine ⟨t + 1, by omega, by rw [Function.iterate_succ_apply, h1]; exact hth,
        by rw [Function.iterate_succ_apply, h1, Nat.succ_sub_succ_eq_sub]; exact hstar, ?_, ?_,
        by simpa [Nat.succ_sub_succ_eq_sub] using hstop⟩
      · intro s hs; cases s with
        | zero => simp [st]
        | succ s => rw [Function.iterate_succ_apply, h1, hcand s (by omega)]; congr 1; omega
      · intro s hs; cases s with
        | zero => simpa using hlt
        | succ s =>
          have h := hdec s (by omega)
          rwa [show m + 1 - 1 - (s + 1) = m - 1 - s by omega,
            show m + 1 - (s + 1) = m - s by omega]
    · have hnl : ¬ ((icOf (topMask θ₀ m) : WithTop ℝ) < icOf (topMask θ₀ (m + 1))) :=
        fun h ↦ hlt (WithTop.coe_lt_coe.mp h)
      have h1 : stepwiseStep icOf (fun _ ↦ θ₀) st = { st with halted := true } := by
        simp [st, stepwiseStep_def, hnl]
      refine ⟨0, by omega, ?_, ?_, ?_, fun _ h ↦ absurd h (Nat.not_lt_zero _), not_lt.mp hlt⟩
      · rw [Function.iterate_one, h1]
      · rw [Function.iterate_one, h1]; simp [st]
      · intro s hs; obtain rfl : s = 0 := by omega
        simp [st]

private lemma backwardUnit_trace {p : ℕ} (icOf : Finset (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    ∀ (d m : ℕ), m + d = p →
      let st : StepwiseState p :=
        ⟨topMask θ₀ (m + 1), topMask θ₀ m, icOf (topMask θ₀ m), 1, .backward, false, false⟩
      ∃ t ≤ d, ((stepwiseStep icOf (fun _ ↦ θ₀))^[t + 1] st).halted = true ∧
        ((stepwiseStep icOf (fun _ ↦ θ₀))^[t + 1] st).mStar = topMask θ₀ (m + t) ∧
        (∀ s ≤ t, ((stepwiseStep icOf (fun _ ↦ θ₀))^[s] st).mCand = topMask θ₀ (m + 1 + s)) ∧
        (∀ s < t, icOf (topMask θ₀ (m + 1 + s)) < icOf (topMask θ₀ (m + s))) ∧
        icOf (topMask θ₀ (m + t)) ≤ icOf (topMask θ₀ (m + t + 1))
  | 0, m, hmp => by
    intro st
    have hm_eq : topMask θ₀ (m + 1) = topMask θ₀ m := by
      rw [topMask_of_le θ₀ (by omega), topMask_of_le θ₀ (by omega)]
    have h1 : stepwiseStep icOf (fun _ ↦ θ₀) st = { st with halted := true } := by
      simp [st, stepwiseStep_def, hm_eq]
    refine ⟨0, le_rfl, ?_, ?_, ?_, fun _ h ↦ absurd h (Nat.not_lt_zero _), by simp [hm_eq]⟩
    · rw [Function.iterate_one, h1]
    · rw [Function.iterate_one, h1]; simp [st]
    · intro s hs; obtain rfl : s = 0 := by omega
      simp [st]
  | d + 1, m, hmp => by
    intro st
    by_cases hlt : icOf (topMask θ₀ (m + 1)) < icOf (topMask θ₀ m)
    · have hlt_t : (icOf (topMask θ₀ (m + 1)) : WithTop ℝ) < icOf (topMask θ₀ m) :=
        WithTop.coe_lt_coe.mpr hlt
      have h1 : stepwiseStep icOf (fun _ ↦ θ₀) st =
          ⟨topMask θ₀ (m + 1 + 1), topMask θ₀ (m + 1), icOf (topMask θ₀ (m + 1)),
            1, .backward, false, false⟩ := by
        simp only [st, stepwiseStep_def, Bool.false_eq_true, Bool.false_and, ↓reduceIte, hlt_t,
          updateMask_topMask_backward θ₀ (m + 1) 1]
      obtain ⟨t, htd, hth, hstar, hcand, hdec, hstop⟩ :=
        backwardUnit_trace icOf θ₀ d (m + 1) (by omega)
      refine ⟨t + 1, by omega, by rw [Function.iterate_succ_apply, h1]; exact hth,
        by rw [Function.iterate_succ_apply, h1, show m + (t + 1) = m + 1 + t by omega]; exact hstar,
        ?_, ?_, ?_⟩
      · intro s hs; cases s with
        | zero => simp [st]
        | succ s => rw [Function.iterate_succ_apply, h1, hcand s (by omega)]; congr 1; omega
      · intro s hs; cases s with
        | zero => simpa using hlt
        | succ s =>
          have h := hdec s (by omega)
          rwa [show m + 1 + (s + 1) = m + 1 + 1 + s by omega,
            show m + (s + 1) = m + 1 + s by omega]
      · rwa [show m + (t + 1) = m + 1 + t by omega, show m + 1 + t + 1 = m + 1 + t + 1 by rfl]
    · have hnl : ¬ ((icOf (topMask θ₀ (m + 1)) : WithTop ℝ) < icOf (topMask θ₀ m)) :=
        fun h ↦ hlt (WithTop.coe_lt_coe.mp h)
      have h1 : stepwiseStep icOf (fun _ ↦ θ₀) st = { st with halted := true } := by
        simp [st, stepwiseStep_def, hnl]
      refine ⟨0, by omega, ?_, ?_, ?_, fun _ h ↦ absurd h (Nat.not_lt_zero _), not_lt.mp hlt⟩
      · rw [Function.iterate_one, h1]
      · rw [Function.iterate_one, h1]; simp [st]
      · intro s hs; obtain rfl : s = 0 := by omega
        simp [st]

private lemma forward_chain_le {p : ℕ} {icOf : Finset (Fin p) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {m t : ℕ} (hdec : ∀ s < t, icOf (topMask θ₀ (m - 1 - s)) < icOf (topMask θ₀ (m - s))) :
    ∀ u ≤ t, icOf (topMask θ₀ (m - u)) ≤ icOf (topMask θ₀ m)
  | 0, _ => le_rfl
  | u + 1, hu => (le_of_lt (by
      have h := hdec u (by omega); rwa [show m - (u + 1) = m - 1 - u by omega])).trans
      (forward_chain_le hdec u (by omega))

private lemma backward_chain_le {p : ℕ} {icOf : Finset (Fin p) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {m t : ℕ} (hdec : ∀ s < t, icOf (topMask θ₀ (m + 1 + s)) < icOf (topMask θ₀ (m + s))) :
    ∀ u ≤ t, icOf (topMask θ₀ (m + u)) ≤ icOf (topMask θ₀ m)
  | 0, _ => le_rfl
  | u + 1, hu => (le_of_lt (by
      have h := hdec u (by omega); rwa [show m + (u + 1) = m + 1 + u by omega])).trans
      (backward_chain_le hdec u (by omega))

private lemma coarse_trace_aux {p k₀ : ℕ} (hk₀ : 2 ≤ k₀) (icOf : Finset (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    ∀ (fuel j : ℕ), p - (j - 1) * k₀ ≤ fuel → 1 ≤ j →
      (∀ i, 1 ≤ i → i < j →
        icOf (topMask θ₀ (p - i * k₀)) < icOf (topMask θ₀ (p - (i - 1) * k₀)) ∧
          0 < p - (i - 1) * k₀) →
      ((stepwiseStep icOf (fun _ ↦ θ₀))^[j] (initStepwiseState p k₀) =
        ⟨topMask θ₀ (p - j * k₀), topMask θ₀ (p - (j - 1) * k₀),
          icOf (topMask θ₀ (p - (j - 1) * k₀)), k₀, .forward, true, false⟩) →
      (∀ s < j, ((stepwiseStep icOf (fun _ ↦ θ₀))^[s] (initStepwiseState p k₀)).mCand =
        topMask θ₀ (p - s * k₀)) →
      ∃ c ≥ 1,
        (∀ i, 1 ≤ i → i < c →
          icOf (topMask θ₀ (p - i * k₀)) < icOf (topMask θ₀ (p - (i - 1) * k₀)) ∧
            0 < p - (i - 1) * k₀) ∧
        icOf (topMask θ₀ (p - (c - 1) * k₀)) ≤ icOf (topMask θ₀ (p - c * k₀)) ∧
        ((stepwiseStep icOf (fun _ ↦ θ₀))^[c + 1] (initStepwiseState p k₀) =
          ⟨topMask θ₀ (p - (c - 1) * k₀ - 1), topMask θ₀ (p - (c - 1) * k₀),
            icOf (topMask θ₀ (p - (c - 1) * k₀)), 1, .forward, true, false⟩) ∧
        (∀ s ≤ c, ((stepwiseStep icOf (fun _ ↦ θ₀))^[s] (initStepwiseState p k₀)).mCand =
          topMask θ₀ (p - s * k₀))
  | 0, j, hfuel, hj, hprev, hstj, hcand => by
    have hnl : ¬ ((icOf (topMask θ₀ (p - j * k₀)) : WithTop ℝ) <
        icOf (topMask θ₀ (p - (j - 1) * k₀))) := by
      have hm_le : (j - 1) * k₀ ≤ j * k₀ := Nat.mul_le_mul_right k₀ (by omega)
      rw [show p - j * k₀ = p - (j - 1) * k₀ by omega]; exact lt_irrefl _
    have hrej : (stepwiseStep icOf (fun _ ↦ θ₀))^[j + 1] (initStepwiseState p k₀) =
        ⟨topMask θ₀ (p - (j - 1) * k₀ - 1), topMask θ₀ (p - (j - 1) * k₀),
          icOf (topMask θ₀ (p - (j - 1) * k₀)), 1, .forward, true, false⟩ := by
      rw [Function.iterate_succ_apply', hstj]
      simp [stepwiseStep_def, hnl, show 1 < k₀ by omega,
        updateMask_topMask_forward θ₀ (Nat.sub_le p ((j - 1) * k₀)) 1]
    have hm_le : (j - 1) * k₀ ≤ j * k₀ := Nat.mul_le_mul_right k₀ (by omega)
    exact ⟨j, hj, hprev, by rw [show p - j * k₀ = p - (j - 1) * k₀ by omega], hrej, fun s hs ↦
      (eq_or_lt_of_le hs).elim (fun he ↦ he ▸ hstj ▸ rfl) (hcand s)⟩
  | fuel + 1, j, hfuel, hj, hprev, hstj, hcand => by
    have hm_lt : (j - 1) * k₀ < j * k₀ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    by_cases hacc : icOf (topMask θ₀ (p - j * k₀)) < icOf (topMask θ₀ (p - (j - 1) * k₀))
    · have hpos : 0 < p - (j - 1) * k₀ := by
        by_contra h0; exact lt_irrefl _ ((show p - j * k₀ = p - (j - 1) * k₀ by omega) ▸ hacc)
      have hlt_t : (icOf (topMask θ₀ (p - j * k₀)) : WithTop ℝ) <
          icOf (topMask θ₀ (p - (j - 1) * k₀)) := WithTop.coe_lt_coe.mpr hacc
      have hnext : (stepwiseStep icOf (fun _ ↦ θ₀))^[j + 1] (initStepwiseState p k₀) =
          ⟨topMask θ₀ (p - (j + 1) * k₀), topMask θ₀ (p - j * k₀),
            icOf (topMask θ₀ (p - j * k₀)), k₀, .forward, true, false⟩ := by
        rw [Function.iterate_succ_apply', hstj]
        simp only [stepwiseStep_def, Bool.false_eq_true, ↓reduceIte, hlt_t, Bool.true_and,
          decide_eq_true_eq, show ¬(k₀ = 1) by omega,
          updateMask_topMask_forward θ₀ (Nat.sub_le p (j * k₀)) k₀]
        congr 2; rw [Nat.sub_sub, ← Nat.succ_mul]
      have hmul_j : j * k₀ = (j - 1) * k₀ + k₀ := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.add_mul, one_mul]
      have hfuel' : p - (j + 1 - 1) * k₀ ≤ fuel := by
        rw [Nat.add_sub_cancel]; omega
      exact coarse_trace_aux hk₀ icOf θ₀ fuel (j + 1) hfuel' (by omega)
        (fun i hi1 hi2 ↦ (eq_or_lt_of_le (Nat.le_of_lt_succ hi2)).elim
          (fun he ↦ he ▸ ⟨hacc, hpos⟩) (hprev i hi1)) hnext fun s hs ↦
        (eq_or_lt_of_le (Nat.le_of_lt_succ hs)).elim (fun he ↦ he ▸ hstj ▸ rfl) (hcand s)
    · have hnl : ¬ ((icOf (topMask θ₀ (p - j * k₀)) : WithTop ℝ) <
          icOf (topMask θ₀ (p - (j - 1) * k₀))) := fun h ↦ hacc (WithTop.coe_lt_coe.mp h)
      have hrej : (stepwiseStep icOf (fun _ ↦ θ₀))^[j + 1] (initStepwiseState p k₀) =
          ⟨topMask θ₀ (p - (j - 1) * k₀ - 1), topMask θ₀ (p - (j - 1) * k₀),
            icOf (topMask θ₀ (p - (j - 1) * k₀)), 1, .forward, true, false⟩ := by
        rw [Function.iterate_succ_apply', hstj]
        simp [stepwiseStep_def, hnl, show 1 < k₀ by omega,
          updateMask_topMask_forward θ₀ (Nat.sub_le p ((j - 1) * k₀)) 1]
      exact ⟨j, hj, hprev, not_lt.mp hacc, hrej, fun s hs ↦
        (eq_or_lt_of_le hs).elim (fun he ↦ he ▸ hstj ▸ rfl) (hcand s)⟩

private theorem priorityChain_execution {p k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (icOf : Finset (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ T, ((stepwiseStep icOf (fun _ ↦ θ₀))^[T] (initStepwiseState p k₀)).halted = true ∧
      T ≤ (if k₀ = 1 then p + 2 else (p + k₀ - 1) / k₀ + k₀ + 3) ∧
      ((p = 0 ∨ k₀ = 1 ∨ icOf (topMask θ₀ (p - ((p - 1) / k₀) * k₀)) ≤ icOf ∅) →
        T ≤ (p + k₀ - 1) / k₀ + k₀ + 2) ∧
      (evaluatedMasks icOf (fun _ ↦ θ₀) k₀).card ≤ (p + k₀ - 1) / k₀ + k₀ + 1 ∧
      (let stf := (stepwiseStep icOf (fun _ ↦ θ₀))^[T] (initStepwiseState p k₀)
       ∃ nStar ≤ p, stf.mStar = topMask θ₀ nStar ∧
        (0 < nStar → nStar < p →
          icOf (topMask θ₀ nStar) ≤ icOf (topMask θ₀ (nStar - 1)) ∧
            icOf (topMask θ₀ nStar) ≤ icOf (topMask θ₀ (nStar + 1)))) := by
  rcases eq_or_lt_of_le hk₀ with rfl | hk2
  · have h1 : (stepwiseStep icOf (fun _ ↦ θ₀))^[1] (initStepwiseState p 1) =
        ⟨topMask θ₀ (p - 1), topMask θ₀ p, icOf (topMask θ₀ p), 1, .forward, false, false⟩ := by
      have htop_u : Finset.univ = topMask θ₀ p := (topMask_of_le θ₀ le_rfl).symm
      simp only [Function.iterate_one, initStepwiseState_def, stepwiseStep_def, Bool.false_eq_true,
        ↓reduceIte, WithTop.coe_lt_top, decide_true, Bool.and_self]
      rw [htop_u, updateMask_topMask_forward θ₀ le_rfl 1]
    obtain ⟨t, htp, hth, hstar, hcand, hdec, hstop⟩ := forwardUnit_trace icOf θ₀ p le_rfl
    have hT : ((stepwiseStep icOf (fun _ ↦ θ₀))^[t + 2] (initStepwiseState p 1)).halted = true := by
      rw [show t + 2 = (t + 1) + 1 by omega, Function.iterate_add_apply, h1]; exact hth
    refine ⟨t + 2, hT, by simp; omega, fun _ ↦ by simp; omega, ?_, p - t, Nat.sub_le _ _,
      by rw [show t + 2 = (t + 1) + 1 by omega, Function.iterate_add_apply, h1]; exact hstar,
      fun _ hlt_p ↦ ⟨hstop, le_of_lt (by
        have h := hdec (t - 1) (by omega)
        rwa [show p - 1 - (t - 1) = p - t by omega, show p - (t - 1) = p - t + 1 by omega] at h)⟩⟩
    refine (card_evaluatedMasks_le_of_idx icOf θ₀ hT (Finset.range (p + 1)) ?_).trans (by simp)
    intro s hs; cases s with
    | zero => exact ⟨p, Finset.mem_range.mpr (by omega), by simp [initStepwiseState_def]⟩
    | succ s =>
      rw [show s + 1 = s + 1 by rfl, Function.iterate_add_apply, h1, hcand s (by omega)]
      exact ⟨p - 1 - s, Finset.mem_range.mpr (by omega), rfl⟩
  · have hk_ne : k₀ ≠ 1 := by omega
    have hstep1 : (stepwiseStep icOf (fun _ ↦ θ₀))^[1] (initStepwiseState p k₀) =
        ⟨topMask θ₀ (p - k₀), topMask θ₀ p, icOf (topMask θ₀ p), k₀, .forward, true, false⟩ := by
      have htop_u : Finset.univ = topMask θ₀ p := (topMask_of_le θ₀ le_rfl).symm
      simp only [Function.iterate_one, initStepwiseState_def, stepwiseStep_def, Bool.false_eq_true,
        ↓reduceIte, WithTop.coe_lt_top, Bool.true_and, decide_eq_true_eq, hk_ne]
      rw [htop_u, updateMask_topMask_forward θ₀ le_rfl k₀]
    obtain ⟨c, hc1, hprev, hrej_ic, hst_c1, hcand_c⟩ := coarse_trace_aux hk2 icOf θ₀ p 1 (by simp)
      le_rfl (fun _ _ h2 ↦ absurd h2 (by omega)) (by simpa using hstep1)
      (fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        simp only [Function.iterate_zero_apply, initStepwiseState_def, zero_mul, Nat.sub_zero]
        exact (topMask_of_le θ₀ le_rfl).symm)
    let q := (p + k₀ - 1) / k₀
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · obtain rfl : c = 1 := by by_contra hne; have := (hprev 1 le_rfl (by omega)).2; omega
      have h3 : (stepwiseStep icOf (fun _ ↦ θ₀))^[3] (initStepwiseState 0 k₀) =
          ⟨∅, ∅, icOf ∅, 1, .backward, false, false⟩ := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, Function.iterate_succ_apply', hst_c1]
        simp only [Nat.sub_self, zero_mul, Nat.zero_sub, topMask_zero, stepwiseStep_def,
          Bool.false_eq_true, ↓reduceIte, lt_irrefl, Bool.true_and, decide_eq_true_eq, decide_true]
        congr 1
        exact Subsingleton.elim _ _
      have h4 : ((stepwiseStep icOf (fun _ ↦ θ₀))^[4] (initStepwiseState 0 k₀)).halted = true := by
        rw [show (4 : ℕ) = 3 + 1 by rfl, Function.iterate_succ_apply', h3]
        simp [stepwiseStep_def]
      have hdiv0 : (0 + k₀ - 1) / k₀ = 0 := Nat.div_eq_of_lt (by omega)
      refine ⟨4, h4, ?_, ?_, ?_, 0, le_rfl, ?_, fun h ↦ absurd h (lt_irrefl 0)⟩
      · simp only [hk_ne, ↓reduceIte, hdiv0]; omega
      · intro _; rw [hdiv0]; omega
      · rw [hdiv0]
        refine (Finset.card_le_univ _).trans ?_
        rw [Fintype.card_finset, Fintype.card_fin]
        omega
      · rw [show (4 : ℕ) = 3 + 1 by rfl, Function.iterate_succ_apply', h3]
        simp [stepwiseStep_def]
    · have hq_eq : q = (p - 1) / k₀ + 1 := by
        dsimp [q]; rw [show p + k₀ - 1 = (p - 1) + k₀ by omega, Nat.add_div_right _ (by omega)]
      have hqk_ge : p ≤ q * k₀ := by
        rw [hq_eq, Nat.add_mul, one_mul]
        have hdm : k₀ * ((p - 1) / k₀) + (p - 1) % k₀ = p - 1 := Nat.div_add_mod (p - 1) k₀
        rw [Nat.mul_comm] at hdm
        have hml : (p - 1) % k₀ < k₀ := Nat.mod_lt (p - 1) (by omega)
        omega
      set mc := p - (c - 1) * k₀
      by_cases hfine : icOf (topMask θ₀ (mc - 1)) < icOf (topMask θ₀ mc)
      · have hmc2 : 2 ≤ mc := by
          by_contra h1
          have heq : mc - 1 = p - c * k₀ := by
            have : c * k₀ = (c - 1) * k₀ + k₀ := by
              conv_lhs => rw [show c = (c - 1) + 1 by omega, Nat.add_mul, one_mul]
            omega
          linarith [heq ▸ hfine]
        have hc_q : c ≤ q := by
          have : c - 1 ≤ (p - 1) / k₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega
        have hlt_t : (icOf (topMask θ₀ (mc - 1)) : WithTop ℝ) < icOf (topMask θ₀ mc) :=
          WithTop.coe_lt_coe.mpr hfine
        have hst_c2 : (stepwiseStep icOf (fun _ ↦ θ₀))^[c + 2] (initStepwiseState p k₀) =
            ⟨topMask θ₀ (mc - 1 - 1), topMask θ₀ (mc - 1), icOf (topMask θ₀ (mc - 1)),
              1, .forward, false, false⟩ := by
          rw [show c + 2 = (c + 1) + 1 by omega, Function.iterate_succ_apply', hst_c1]
          simp only [stepwiseStep_def, Bool.false_eq_true, ↓reduceIte, hlt_t, Bool.true_and,
            decide_true, updateMask_topMask_forward θ₀ (by omega : mc - 1 ≤ p) 1]
        obtain ⟨t, htm, hth, hstar, hcand, hdec, hstop⟩ :=
          forwardUnit_trace icOf θ₀ (mc - 1) (by omega)
        have hsub_eq : mc - k₀ = p - c * k₀ := by
          dsimp [mc]
          have hmul : (c - 1) * k₀ + k₀ = c * k₀ := by
            conv_rhs => rw [show c = (c - 1) + 1 by omega, Nat.add_mul, one_mul]
          rw [Nat.sub_sub, hmul]
        have ht_le : t + 2 ≤ k₀ := by
          by_contra hgt
          have hlt_step := hdec (mc - 1 - (mc - k₀) - 1) (by omega)
          have hch2 := forward_chain_le hdec (mc - 1 - (mc - k₀) - 1) (by omega)
          rw [show mc - 1 - 1 - (mc - 1 - (mc - k₀) - 1) = p - c * k₀ by omega,
            show mc - 1 - (mc - 1 - (mc - k₀) - 1) = (p - c * k₀) + 1 by omega] at hlt_step
          rw [show mc - 1 - (mc - 1 - (mc - k₀) - 1) = (p - c * k₀) + 1 by omega] at hch2
          linarith
        have hT : ((stepwiseStep icOf (fun _ ↦ θ₀))^[c + 2 + (t + 1)]
            (initStepwiseState p k₀)).halted = true := by
          rw [Nat.add_comm (c + 2) (t + 1), Function.iterate_add_apply, hst_c2]; exact hth
        refine ⟨c + 2 + (t + 1), hT, by simp [hk_ne]; omega, fun _ ↦ by omega, ?_,
          mc - 1 - t, by omega,
          by rw [Nat.add_comm (c + 2) (t + 1), Function.iterate_add_apply, hst_c2]; exact hstar, ?_⟩
        · let I := ((Finset.range (c + 1)).image fun s ↦ p - s * k₀) ∪
            Finset.Icc (mc - k₀ + 1) (mc - 1)
          refine (card_evaluatedMasks_le_of_idx icOf θ₀ hT I ?_).trans
            ((Finset.card_union_le _ _).trans ?_)
          · intro s hs; rcases le_or_gt s c with hsc | hsc
            · exact ⟨p - s * k₀, Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩), hcand_c s hsc⟩
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hsc) with rfl | hsc'
              · exact ⟨mc - 1, Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
                  by rw [hst_c1]⟩
              · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hsc')
                rw [Nat.add_comm (c + 2) u, Function.iterate_add_apply, hst_c2, hcand u (by omega)]
                rcases eq_or_lt_of_le (show mc - k₀ ≤ mc - 1 - 1 - u by omega) with he | hgt
                · exact ⟨p - c * k₀, Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr (by omega), rfl⟩),
                    by rw [← hsub_eq, ← he]⟩
                · exact ⟨mc - 1 - 1 - u, Finset.mem_union_right _
                    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
          · have hc1' := Finset.card_image_le (s := Finset.range (c + 1)) (f := fun s ↦ p - s * k₀)
            simp only [Finset.card_range, Nat.card_Icc] at hc1' ⊢; omega
        · intro _ _; refine ⟨hstop, ?_⟩
          rcases Nat.eq_zero_or_pos t with rfl | ht_pos
          · simpa [show mc - 1 + 1 = mc by omega] using hfine.le
          · exact le_of_lt (by
              have h := hdec (t - 1) (by omega)
              rwa [show mc - 1 - 1 - (t - 1) = mc - 1 - t by omega,
                show mc - 1 - (t - 1) = mc - 1 - t + 1 by omega] at h)
      · have hnl : ¬ ((icOf (topMask θ₀ (mc - 1)) : WithTop ℝ) < icOf (topMask θ₀ mc)) :=
          fun h ↦ hfine (WithTop.coe_lt_coe.mp h)
        have hst_c2 : (stepwiseStep icOf (fun _ ↦ θ₀))^[c + 2] (initStepwiseState p k₀) =
            ⟨topMask θ₀ (mc + 1), topMask θ₀ mc, icOf (topMask θ₀ mc),
              1, .backward, false, false⟩ := by
          rw [show c + 2 = (c + 1) + 1 by omega, Function.iterate_succ_apply', hst_c1]
          simp only [stepwiseStep_def, Bool.false_eq_true, ↓reduceIte, hnl, Bool.true_and,
            decide_eq_true_eq, show ¬(1 < (1 : ℕ)) by omega, decide_true]
          rw [updateMask_topMask_backward θ₀ mc 1]
        obtain ⟨t, htd, hth, hstar, hcand, hdec, hstop⟩ :=
          backwardUnit_trace icOf θ₀ (p - mc) mc (Nat.add_sub_of_le (Nat.sub_le p _))
        have hT : ((stepwiseStep icOf (fun _ ↦ θ₀))^[c + 2 + (t + 1)]
            (initStepwiseState p k₀)).halted = true := by
          rw [Nat.add_comm (c + 2) (t + 1), Function.iterate_add_apply, hst_c2]; exact hth
        have hq1 : 1 ≤ q := hq_eq ▸ Nat.le_add_left 1 ((p - 1) / k₀)
        have hc_le : c ≤ q + 1 := by
          by_contra hgt
          have hpos_q := (hprev (q + 1) (by omega) (by omega)).2
          rw [Nat.add_sub_cancel] at hpos_q; omega
        have ht_bound : 2 ≤ c → t + 1 ≤ p - (c - 2) * k₀ - mc := by
          intro hc2; by_contra hgt
          set u := p - (c - 2) * k₀ - mc
          have hpos_cm1 := (hprev (c - 1) (by omega) (by omega)).2
          have hcm1_eq : c - 1 - 1 = c - 2 := by omega
          rw [hcm1_eq] at hpos_cm1
          have hmul_c12 : (c - 2) * k₀ + k₀ = (c - 1) * k₀ := by
            conv_rhs => rw [show c - 1 = (c - 2) + 1 by omega, Nat.add_mul, one_mul]
          have hu_pos : 1 ≤ u := by dsimp [u, mc]; omega
          have hstep := hdec (u - 1) (by omega)
          have hch := backward_chain_le hdec (u - 1) (by omega)
          have he1 : mc + 1 + (u - 1) = p - (c - 2) * k₀ := by dsimp [u]; omega
          rw [he1] at hstep
          have hpr : icOf (topMask θ₀ mc) < icOf (topMask θ₀ (p - (c - 2) * k₀)) := by
            simpa [mc, hcm1_eq] using (hprev (c - 1) (by omega) (by omega)).1
          linarith
        have hstep_le : p - (c - 2) * k₀ - mc ≤ k₀ := by
          rcases le_or_gt 2 c with hc2 | hc_lt2
          · have hmul_c12 : (c - 2) * k₀ + k₀ = (c - 1) * k₀ := by
              conv_rhs => rw [show c - 1 = (c - 2) + 1 by omega, Nat.add_mul, one_mul]
            dsimp [mc]; omega
          · obtain rfl : c = 1 := by omega
            dsimp [mc]; simp
        have ht_k : t + 1 ≤ k₀ := by
          rcases eq_or_lt_of_le hc1 with rfl | hc2
          · simp [mc] at htd; omega
          · exact (ht_bound hc2).trans hstep_le
        refine ⟨c + 2 + (t + 1), hT, by simp [hk_ne]; omega, ?_, ?_, mc + t, by omega,
          by rw [Nat.add_comm (c + 2) (t + 1), Function.iterate_add_apply, hst_c2]; exact hstar, ?_⟩
        · intro hemp
          have : c ≤ q := by
            rcases hemp with rfl | rfl | hle0
            · omega
            · omega
            · by_contra hgt
              have hq_st := (hprev q hq1 (by omega)).1
              rw [Nat.sub_eq_zero_of_le hqk_ge, topMask_zero, hq_eq, Nat.add_sub_cancel] at hq_st
              linarith
          omega
        · rcases Nat.eq_zero_or_pos mc with hmc0 | hmc_pos
          · have hc2 : 2 ≤ c := by
              by_contra h1; obtain rfl : c = 1 := by omega
              dsimp [mc] at hmc0; simp at hmc0; omega
            let I := ((Finset.range c).image fun s ↦ p - s * k₀) ∪ Finset.Icc 1 (k₀ - 1)
            refine (card_evaluatedMasks_le_of_idx icOf θ₀ hT I ?_).trans
              ((Finset.card_union_le _ _).trans ?_)
            · intro s hs; rcases lt_or_ge s c with hsc | hsc
              · exact ⟨p - s * k₀, Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hsc, rfl⟩), hcand_c s hsc.le⟩
              · rcases eq_or_lt_of_le hsc with rfl | hsc'
                · refine ⟨p - (c - 1) * k₀, Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨c - 1, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
                  have : (c - 1) * k₀ ≤ c * k₀ := Nat.mul_le_mul_right k₀ (by omega)
                  rw [hcand_c c le_rfl]
                  have hc_ge : p ≤ c * k₀ := by dsimp [mc] at hmc0; omega
                  rw [Nat.sub_eq_zero_of_le hc_ge, ← hmc0]
                · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hsc') with rfl | hsc''
                  · refine ⟨p - (c - 1) * k₀, Finset.mem_union_left _
                      (Finset.mem_image.mpr ⟨c - 1, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
                    rw [hst_c1]; dsimp only
                    rw [hmc0, Nat.zero_sub, ← hmc0]
                  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hsc'')
                    rw [Nat.add_comm (c + 2) u, Function.iterate_add_apply, hst_c2,
                      hcand u (by omega)]
                    have := ht_bound hc2
                    rcases eq_or_lt_of_le (show mc + 1 + u ≤ p - (c - 2) * k₀ by omega) with
                      he | hlt_u
                    · exact ⟨p - (c - 2) * k₀, Finset.mem_union_left _
                        (Finset.mem_image.mpr ⟨c - 2, Finset.mem_range.mpr (by omega), rfl⟩),
                        by rw [he]⟩
                    · exact ⟨mc + 1 + u, Finset.mem_union_right _
                        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
            · have hc1' := Finset.card_image_le (s := Finset.range c) (f := fun s ↦ p - s * k₀)
              simp only [Finset.card_range, Nat.card_Icc] at hc1' ⊢; omega
          · have hc_q : c ≤ q := by
              have : c - 1 ≤ (p - 1) / k₀ :=
                (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega
            let I := ((Finset.range (c + 1)).image fun s ↦ p - s * k₀) ∪
              insert (mc - 1) (Finset.Icc (mc + 1) (mc + k₀ - 1))
            refine (card_evaluatedMasks_le_of_idx icOf θ₀ hT I ?_).trans
              ((Finset.card_union_le _ _).trans ?_)
            · intro s hs; rcases le_or_gt s c with hsc | hsc
              · exact ⟨p - s * k₀, Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩), hcand_c s hsc⟩
              · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hsc) with rfl | hsc'
                · exact ⟨mc - 1, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
                    by rw [hst_c1]⟩
                · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hsc')
                  rw [Nat.add_comm (c + 2) u, Function.iterate_add_apply, hst_c2,
                    hcand u (by omega)]
                  rcases eq_or_lt_of_le hc1 with rfl | hc2
                  · simp only [Nat.sub_self, zero_mul, Nat.sub_zero, mc] at htd ⊢
                    obtain rfl : t = 0 := by omega
                    obtain rfl : u = 0 := by omega
                    refine ⟨p - 0 * k₀, Finset.mem_union_left _
                      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
                    rw [Nat.zero_mul, Nat.sub_zero, topMask_of_le θ₀ (by omega),
                      topMask_of_le θ₀ le_rfl]
                  · have := ht_bound hc2
                    have hpk : p - (c - 2) * k₀ = mc + k₀ := by
                      have hmul : (c - 1) * k₀ = (c - 2) * k₀ + k₀ := by
                        conv_lhs => rw [show c - 1 = (c - 2) + 1 by omega, Nat.add_mul, one_mul]
                      dsimp [mc] at hmc_pos ⊢; omega
                    rcases eq_or_lt_of_le (show mc + 1 + u ≤ mc + k₀ by omega) with he | hlt_u
                    · exact ⟨p - (c - 2) * k₀, Finset.mem_union_left _
                        (Finset.mem_image.mpr ⟨c - 2, Finset.mem_range.mpr (by omega), rfl⟩),
                        by rw [hpk, he]⟩
                    · exact ⟨mc + 1 + u, Finset.mem_union_right _
                        (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)), rfl⟩
            · have hc1' :=
                Finset.card_image_le (s := Finset.range (c + 1)) (f := fun s ↦ p - s * k₀)
              have hc2' := Finset.card_insert_le (mc - 1) (Finset.Icc (mc + 1) (mc + k₀ - 1))
              simp only [Finset.card_range, Nat.card_Icc] at hc1' hc2' ⊢; omega
        · intro _ _; refine ⟨?_, hstop⟩
          rcases Nat.eq_zero_or_pos t with rfl | ht_pos
          · exact not_lt.mp hfine
          · exact le_of_lt (by
              have h := hdec (t - 1) (by omega)
              rwa [show mc + 1 + (t - 1) = mc + t by omega,
                show mc + (t - 1) = mc + t - 1 by omega] at h)

/-- Unconditional distinct-mask bound: along any fixed priority order `θ₀` ($k_0 \ge 1$), the
number of distinct candidate masks evaluated before halting is at most
$\lceil p / k_0 \rceil + k_0 + 1$. -/
theorem card_evaluatedMasks_le {p k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (icOf : Finset (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    (evaluatedMasks icOf (fun _ ↦ θ₀) k₀).card ≤ (p + k₀ - 1) / k₀ + k₀ + 1 :=
  (priorityChain_execution hk₀ icOf θ₀).choose_spec.2.2.2.1

/-- Sharp repaired unmemoized iteration bound when coarse pruning does not accept the empty model:
halts within $\lceil p / k_0 \rceil + k_0 + 2$ iterations. -/
theorem halted_iterate_repaired_bound_of_empty_not_accepted {p k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (icOf : Finset (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (hempty : p = 0 ∨ k₀ = 1 ∨ icOf (topMask θ₀ (p - ((p - 1) / k₀) * k₀)) ≤ icOf ∅) :
    ((stepwiseStep icOf (fun _ ↦ θ₀))^[(p + k₀ - 1) / k₀ + k₀ + 2]
      (initStepwiseState p k₀)).halted = true := by
  obtain ⟨T, hT, _, hle, _, _⟩ := priorityChain_execution hk₀ icOf θ₀
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hle hempty)
  rw [hd, Nat.add_comm, Function.iterate_add_apply, stepwiseStep_iterate_of_halted _ _ hT]; exact hT

/-- Unconditional sharp unmemoized iteration bound along any fixed priority order `θ₀`: halts
within $p + 2$ steps when $k_0 = 1$ and $\lceil p / k_0 \rceil + k_0 + 3$ steps when $k_0 \ge
2$. -/
theorem halted_iterate_repaired_bound_unconditional {p k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (icOf : Finset (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    ((stepwiseStep icOf (fun _ ↦ θ₀))^[if k₀ = 1 then p + 2 else (p + k₀ - 1) / k₀ + k₀ + 3]
      (initStepwiseState p k₀)).halted = true := by
  obtain ⟨T, hT, hle, _, _, _⟩ := priorityChain_execution hk₀ icOf θ₀
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, Nat.add_comm, Function.iterate_add_apply, stepwiseStep_iterate_of_halted _ _ hT]; exact hT

/-- Along any fixed priority order `θ₀`, if `m ↦ icOf (topMask θ₀ m)` is discrete-convex on
$\{0, \ldots, p\}$ and the returned mask $M^*$ has interior cardinality $0 < |M^*| < p$, then
$|M^*|$ globally minimizes `m ↦ icOf (topMask θ₀ m)` over $\{0, \ldots, p\}$. -/
theorem stepwise_globalMin_of_isDiscreteConvex {p k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (icOf : Finset (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (hconv : IsDiscreteConvex fun n : Fin (p + 1) ↦ icOf (topMask θ₀ n.1))
    (hpos : 0 < ((stepwiseStep icOf (fun _ ↦ θ₀))^[stepwiseMaxFuel p]
      (initStepwiseState p k₀)).mStar.card)
    (hlt : ((stepwiseStep icOf (fun _ ↦ θ₀))^[stepwiseMaxFuel p]
      (initStepwiseState p k₀)).mStar.card < p) :
    let stf := (stepwiseStep icOf (fun _ ↦ θ₀))^[stepwiseMaxFuel p] (initStepwiseState p k₀)
    IsMinOn (fun n : Fin (p + 1) ↦ icOf (topMask θ₀ n.1)) univ
      ⟨stf.mStar.card, Nat.lt_succ_of_lt hlt⟩ := by
  obtain ⟨T, hT, _, _, _, nStar, hnp, hstar, hloc⟩ := priorityChain_execution hk₀ icOf θ₀
  have hst_eq : (stepwiseStep icOf (fun _ ↦ θ₀))^[stepwiseMaxFuel p] (initStepwiseState p k₀) =
      (stepwiseStep icOf (fun _ ↦ θ₀))^[T] (initStepwiseState p k₀) := by
    rcases le_total T (stepwiseMaxFuel p) with hle | hge
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, Nat.add_comm, Function.iterate_add_apply, stepwiseStep_iterate_of_halted _ _ hT]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
      rw [hd, Nat.add_comm, Function.iterate_add_apply,
        stepwiseStep_iterate_of_halted _ _ (halted_iterate_stepwiseMaxFuel hk₀ _ _)]
  have hcard_eq : ((stepwiseStep icOf (fun _ ↦ θ₀))^[stepwiseMaxFuel p]
      (initStepwiseState p k₀)).mStar.card = nStar := by rw [hst_eq, hstar, card_topMask θ₀ hnp]
  obtain ⟨hl, hr⟩ := hloc (hcard_eq ▸ hpos) (hcard_eq ▸ hlt)
  dsimp only
  convert isMinOn_univ_of_isDiscreteConvex hconv (nStar := ⟨nStar, by omega⟩)
    (hcard_eq ▸ hpos) (hcard_eq ▸ hlt) hl hr using 1
  exact Fin.ext hcard_eq

end

end Papers.arxiv_2406_06707
