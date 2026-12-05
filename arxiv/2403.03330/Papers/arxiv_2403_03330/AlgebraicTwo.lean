module

/- Source paper attribution (adapted work):
Authors: Fernanda Gutiérrez and Bernardo Subercaseaux
Title: Assortment Optimization for Conference Goodies with Indifferent Attendees
Source: arXiv:2403.03330v1 (https://arxiv.org/abs/2403.03330v1)
Copyright © 2024 Fernanda Gutiérrez and Bernardo Subercaseaux.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2403_03330.TwoTypes

/-!
# Algebraic Approach to Assortment Optimization for Two Goodie Types (`K = 2`)

This module formalizes Section 6 (`algebraic.tex`, compiled portion) of Gutiérrez and
Subercaseaux, *Assortment Optimization for Conference Goodies with Indifferent Attendees*,
developing the algebraic decomposition of `expectedUnhappy ![n₁, n₂]` via the surviving-color
events `↓_1`, `↓_2` and fixed-count events `↓_1^r`, `↓_2^r`, the exact binomial formula, the
linearized recurrence, the algebraic representation of `E_1`, `E_2`, and `E[u(n₁, n₂)]`, the
probability-difference sign claim `(n₁ - n₂)(Pr[↓_1] - Pr[↓_2]) ≥ 0`, the central-binomial
maximization of the remainder term at `(N / 2, N / 2)`, and the `K = 2` even-sum theorem.

## Main declarations

- `Papers.arxiv_2403_03330.unhappyColorEvent`,
  `Papers.arxiv_2403_03330.unhappyColorAtEvent`,
  `Papers.arxiv_2403_03330.probDown`,
  `Papers.arxiv_2403_03330.probDownAt`,
  `Papers.arxiv_2403_03330.condExpDown`: events $\downarrow_1$, $\downarrow_2$,
  $\downarrow_1^r$, $\downarrow_2^r$, their probabilities under `assortmentLaw ![n₁, n₂]`, and the
  conditional contributions $E_1$, $E_2$, with `condExpDown_eq_setIntegral` and
  `expectedUnhappy_fin2_eq_condExpDown_add`.
- `Papers.arxiv_2403_03330.probDownAt_zero_eq`,
  `Papers.arxiv_2403_03330.probDownAt_one_eq`,
  `Papers.arxiv_2403_03330.probDownAt_succ_eq_mul`,
  `Papers.arxiv_2403_03330.probDownAt_linearized`: exact binomial formula for
  $\Pr[\downarrow_c^r]$, consecutive ratio identity, and linearized difference equation.
- `Papers.arxiv_2403_03330.condExpDown_zero_eq`,
  `Papers.arxiv_2403_03330.condExpDown_one_eq`,
  `Papers.arxiv_2403_03330.probDownAt_zero_one_eq_one_one`,
  `Papers.arxiv_2403_03330.expectedUnhappy_fin2_algebraic_eq`: closed forms for $E_1$, $E_2$,
  and $\mathbb{E}[u(n_1, n_2)]$.
- `Papers.arxiv_2403_03330.probDown_rec`,
  `Papers.arxiv_2403_03330.claim_sign_probs`,
  `Papers.arxiv_2403_03330.algebraic_second_term_le_half`,
  `Papers.arxiv_2403_03330.thm_K_2`: first-step probability recurrence, sign inequality for
  `(n₁ - n₂)(Pr[↓_1] - Pr[↓_2])`, maximization of the second term at `(m, m)`, and even-sum
  minimality of `![N / 2, N / 2]`.

## Source correspondence

Compiled TeX references in `algebraic.tex`:
- `\label{thm:K-2}`: `thm_K_2`
- `\label{eq:direct_prob}`: `probDownAt_zero_eq`, `probDownAt_one_eq`
- `\label{eq:linearized}`: `probDownAt_linearized`
- `\label{eq:E_1}`: `condExpDown_zero_eq`
- `\label{eq:E_2}`: `condExpDown_one_eq`
- `\label{eq:main-K-2}`: `expectedUnhappy_fin2_algebraic_eq` (the source writes
  $\mathbb{E}[c(n_1, n_2)]$ for $\mathbb{E}[u(n_1, n_2)]$, with positive stocks `0 < n₁, 0 < n₂`)
- `\label{claim:sign-probs}`: `claim_sign_probs`
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2403_03330

/-! ### Helper lemmas for `Fin 2` coordinates and path measurability -/

private lemma fin2_comp_swap (a b : ℕ) :
    (![a, b] ∘ Equiv.swap (0 : Fin 2) 1) = ![b, a] := by
  ext i
  fin_cases i <;> rfl

private lemma assortmentSupport_fin2_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    assortmentSupport ![a, b] = Finset.univ := by
  ext i
  fin_cases i <;> simp [ha.ne', hb.ne']

private lemma update_fin2_zero' (a b v : ℕ) :
    Function.update ![a, b] 0 v = ![v, b] := by
  ext i
  fin_cases i <;> simp

private lemma update_fin2_one' (a b v : ℕ) :
    Function.update ![a, b] 1 v = ![a, v] := by
  ext i
  fin_cases i <;> simp

private lemma measurable_stoppedAtHappy :
    Measurable (fun ω : ℕ → Fin 2 → ℕ ↦ ω (happyCount ω)) := by
  have heq : (fun ω : ℕ → Fin 2 → ℕ ↦ ω (happyCount ω)) =
      stoppedValue (fun n x ↦ x n) (fun ω ↦ (happyCount ω : WithTop ℕ)) := rfl
  rw [heq]
  exact measurable_stoppedValue_of_countable (fun n ↦ measurable_pi_apply n)
    ((measurable_of_countable _).comp measurable_happyCount)

/-! ### Events $\downarrow_c$, $\downarrow_c^r$, probabilities, and conditional contributions -/

/-- Event $\downarrow_c$: there is at least one unhappy attendee (`unhappyCount ω ≠ 0`) and
color `c` retains positive stock at absorption (`ω (happyCount ω) c ≠ 0`). -/
def unhappyColorEvent (c : Fin 2) (ω : ℕ → Fin 2 → ℕ) : Prop :=
  unhappyCount ω ≠ 0 ∧ ω (happyCount ω) c ≠ 0

/-- Definitional unfolding of `unhappyColorEvent`. -/
theorem unhappyColorEvent_def (c : Fin 2) (ω : ℕ → Fin 2 → ℕ) :
    unhappyColorEvent c ω ↔ unhappyCount ω ≠ 0 ∧ ω (happyCount ω) c ≠ 0 := Iff.rfl

/-- Event $\downarrow_c^r$: there are exactly `r` unhappy attendees and color `c` retains
positive stock at absorption (`0 < ω (happyCount ω) c`). -/
def unhappyColorAtEvent (c : Fin 2) (r : ℕ) (ω : ℕ → Fin 2 → ℕ) : Prop :=
  unhappyCount ω = r ∧ 0 < ω (happyCount ω) c

/-- Definitional unfolding of `unhappyColorAtEvent`. -/
theorem unhappyColorAtEvent_def (c : Fin 2) (r : ℕ) (ω : ℕ → Fin 2 → ℕ) :
    unhappyColorAtEvent c r ω ↔ unhappyCount ω = r ∧ 0 < ω (happyCount ω) c := Iff.rfl

/-- The event `{ω | unhappyColorEvent c ω}` is measurable on path space. -/
theorem measurableSet_unhappyColorEvent (c : Fin 2) :
    MeasurableSet {ω : ℕ → Fin 2 → ℕ | unhappyColorEvent c ω} := by
  have hm : Measurable (fun ω : ℕ → Fin 2 → ℕ ↦ (unhappyCount ω, ω (happyCount ω) c)) :=
    measurable_unhappyCount.prodMk
      ((measurable_of_countable (fun n : Fin 2 → ℕ ↦ n c)).comp measurable_stoppedAtHappy)
  have hS : MeasurableSet {p : ℕ × ℕ | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
    (Set.to_countable _).measurableSet
  simpa [unhappyColorEvent_def] using hS.preimage hm

/-- The event `{ω | unhappyColorAtEvent c r ω}` is measurable on path space. -/
theorem measurableSet_unhappyColorAtEvent (c : Fin 2) (r : ℕ) :
    MeasurableSet {ω : ℕ → Fin 2 → ℕ | unhappyColorAtEvent c r ω} := by
  have hm : Measurable (fun ω : ℕ → Fin 2 → ℕ ↦ (unhappyCount ω, ω (happyCount ω) c)) :=
    measurable_unhappyCount.prodMk
      ((measurable_of_countable (fun n : Fin 2 → ℕ ↦ n c)).comp measurable_stoppedAtHappy)
  have hS : MeasurableSet {p : ℕ × ℕ | p.1 = r ∧ 0 < p.2} :=
    (Set.to_countable _).measurableSet
  simpa [unhappyColorAtEvent_def] using hS.preimage hm

/-- Probability $\Pr[\downarrow_c]$ of color `c` surviving with positive unhappy attendees under
initial assortment `![n₁, n₂]`. -/
def probDown (c : Fin 2) (n₁ n₂ : ℕ) : ℝ :=
  (assortmentLaw ![n₁, n₂]).real {ω | unhappyColorEvent c ω}

/-- Definitional unfolding of `probDown`. -/
theorem probDown_def (c : Fin 2) (n₁ n₂ : ℕ) :
    probDown c n₁ n₂ = (assortmentLaw ![n₁, n₂]).real {ω | unhappyColorEvent c ω} := rfl

/-- Probability $\Pr[\downarrow_c^r]$ of color `c` surviving with exactly `r` unhappy attendees
under initial assortment `![n₁, n₂]`. -/
def probDownAt (c : Fin 2) (r n₁ n₂ : ℕ) : ℝ :=
  (assortmentLaw ![n₁, n₂]).real {ω | unhappyColorAtEvent c r ω}

/-- Definitional unfolding of `probDownAt`. -/
theorem probDownAt_def (c : Fin 2) (r n₁ n₂ : ℕ) :
    probDownAt c r n₁ n₂ = (assortmentLaw ![n₁, n₂]).real {ω | unhappyColorAtEvent c r ω} := rfl

/-- Conditional expectation contribution $E_c = \sum_{r=1}^{n_c} r \cdot \Pr[\downarrow_c^r]$
associated with surviving color `c` for initial assortment `![n₁, n₂]`. -/
def condExpDown (c : Fin 2) (n₁ n₂ : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (if c = 0 then n₁ else n₂), (r : ℝ) * probDownAt c r n₁ n₂

/-- Definitional unfolding of `condExpDown`. -/
theorem condExpDown_def (c : Fin 2) (n₁ n₂ : ℕ) :
    condExpDown c n₁ n₂ =
      ∑ r ∈ Finset.Icc 1 (if c = 0 then n₁ else n₂), (r : ℝ) * probDownAt c r n₁ n₂ := rfl

private lemma swapPath_measurable :
    Measurable (fun (ω : ℕ → Fin 2 → ℕ) t ↦ (ω t) ∘ Equiv.swap (0 : Fin 2) 1) :=
  Measurable.of_eval fun t ↦
    (measurable_of_countable (fun x : Fin 2 → ℕ ↦ x ∘ Equiv.swap (0 : Fin 2) 1)).comp
      (measurable_pi_apply t)

private lemma happyCount_swapPath (ω : ℕ → Fin 2 → ℕ) :
    happyCount (fun t ↦ (ω t) ∘ Equiv.swap (0 : Fin 2) 1) = happyCount ω := by
  simp [happyCount_def]

private lemma unhappyCount_swapPath (ω : ℕ → Fin 2 → ℕ) :
    unhappyCount (fun t ↦ (ω t) ∘ Equiv.swap (0 : Fin 2) 1) = unhappyCount ω := by
  have hsum : (∑ i : Fin 2, (ω 0 ∘ Equiv.swap (0 : Fin 2) 1) i) = ∑ i : Fin 2, ω 0 i := by
    simp [Fin.sum_univ_two, add_comm]
  rw [unhappyCount_def, unhappyCount_def, happyCount_swapPath]
  simpa using congrArg (· - happyCount ω) hsum

private lemma unhappyColorEvent_swapPath (c : Fin 2) (ω : ℕ → Fin 2 → ℕ) :
    unhappyColorEvent c (fun t ↦ (ω t) ∘ Equiv.swap (0 : Fin 2) 1) ↔
      unhappyColorEvent (Equiv.swap (0 : Fin 2) 1 c) ω := by
  rw [unhappyColorEvent_def, unhappyColorEvent_def, unhappyCount_swapPath, happyCount_swapPath]
  rfl

private lemma unhappyColorAtEvent_swapPath (c : Fin 2) (r : ℕ) (ω : ℕ → Fin 2 → ℕ) :
    unhappyColorAtEvent c r (fun t ↦ (ω t) ∘ Equiv.swap (0 : Fin 2) 1) ↔
      unhappyColorAtEvent (Equiv.swap (0 : Fin 2) 1 c) r ω := by
  rw [unhappyColorAtEvent_def, unhappyColorAtEvent_def, unhappyCount_swapPath, happyCount_swapPath]
  rfl

/-- Swapping the two goodie types swaps `probDown 0` and `probDown 1`. -/
theorem probDown_one_eq_zero_swap (n₁ n₂ : ℕ) :
    probDown 1 n₁ n₂ = probDown 0 n₂ n₁ := by
  rw [probDown_def, probDown_def, ← fin2_comp_swap n₁ n₂,
    ← assortmentLaw_map_comp_equiv ![n₁, n₂] (Equiv.swap (0 : Fin 2) 1),
    map_measureReal_apply swapPath_measurable (measurableSet_unhappyColorEvent 0)]
  congr 1
  ext ω
  simp [unhappyColorEvent_swapPath]

/-- General color-swap symmetry for `probDown`. -/
theorem probDown_swap (c : Fin 2) (n₁ n₂ : ℕ) :
    probDown (Equiv.swap (0 : Fin 2) 1 c) n₁ n₂ = probDown c n₂ n₁ := by
  fin_cases c
  · exact probDown_one_eq_zero_swap n₁ n₂
  · exact (probDown_one_eq_zero_swap n₂ n₁).symm

/-- Swapping the two goodie types swaps `probDownAt 0` and `probDownAt 1`. -/
theorem probDownAt_one_eq_zero_swap (r n₁ n₂ : ℕ) :
    probDownAt 1 r n₁ n₂ = probDownAt 0 r n₂ n₁ := by
  rw [probDownAt_def, probDownAt_def, ← fin2_comp_swap n₁ n₂,
    ← assortmentLaw_map_comp_equiv ![n₁, n₂] (Equiv.swap (0 : Fin 2) 1),
    map_measureReal_apply swapPath_measurable (measurableSet_unhappyColorAtEvent 0 r)]
  congr 1
  ext ω
  simp [unhappyColorAtEvent_swapPath]

/-- General color-swap symmetry for `probDownAt`. -/
theorem probDownAt_swap (c : Fin 2) (r n₁ n₂ : ℕ) :
    probDownAt (Equiv.swap (0 : Fin 2) 1 c) r n₁ n₂ = probDownAt c r n₂ n₁ := by
  fin_cases c
  · exact probDownAt_one_eq_zero_swap r n₁ n₂
  · exact (probDownAt_one_eq_zero_swap r n₂ n₁).symm

/-- Swapping the two goodie types swaps `condExpDown 0` and `condExpDown 1`. -/
theorem condExpDown_one_eq_zero_swap (n₁ n₂ : ℕ) :
    condExpDown 1 n₁ n₂ = condExpDown 0 n₂ n₁ := by
  rw [condExpDown_def, condExpDown_def]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [probDownAt_one_eq_zero_swap]

/-- When color `0` starts with stock `0`, `condExpDown 0 0 n₂ = 0`. -/
@[simp, grind =]
theorem condExpDown_zero_left (n₂ : ℕ) : condExpDown 0 0 n₂ = 0 := by
  simp [condExpDown_def]

/-- When color `1` starts with stock `0`, `condExpDown 1 n₁ 0 = 0`. -/
@[simp, grind =]
theorem condExpDown_one_right (n₁ : ℕ) : condExpDown 1 n₁ 0 = 0 := by
  simp [condExpDown_def]

/-- `probDown c n₁ n₂` is nonnegative. -/
theorem probDown_nonneg (c : Fin 2) (n₁ n₂ : ℕ) : 0 ≤ probDown c n₁ n₂ :=
  measureReal_nonneg

/-- `probDown c n₁ n₂` is at most `1`. -/
theorem probDown_le_one (c : Fin 2) (n₁ n₂ : ℕ) : probDown c n₁ n₂ ≤ 1 := by
  rw [probDown_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- `probDownAt c r n₁ n₂` is nonnegative. -/
theorem probDownAt_nonneg (c : Fin 2) (r n₁ n₂ : ℕ) : 0 ≤ probDownAt c r n₁ n₂ :=
  measureReal_nonneg

/-- `probDownAt c r n₁ n₂` is at most `1`. -/
theorem probDownAt_le_one (c : Fin 2) (r n₁ n₂ : ℕ) : probDownAt c r n₁ n₂ ≤ 1 := by
  rw [probDownAt_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma probDown_eq_zero_of_ae_notMem {c : Fin 2} {n₁ n₂ : ℕ}
    (h : ∀ᵐ ω ∂(assortmentLaw ![n₁, n₂]), ¬ unhappyColorEvent c ω) :
    probDown c n₁ n₂ = 0 := by
  rw [probDown_def]
  have hae : {ω : ℕ → Fin 2 → ℕ | unhappyColorEvent c ω} =ᵐ[assortmentLaw ![n₁, n₂]] ∅ := by
    filter_upwards [h] with ω hω
    exact ⟨fun hc ↦ False.elim (hω hc), fun hc ↦ False.elim hc⟩
  exact (measureReal_congr hae).trans measureReal_empty

private lemma probDown_eq_one_of_ae_mem {c : Fin 2} {n₁ n₂ : ℕ}
    (h : ∀ᵐ ω ∂(assortmentLaw ![n₁, n₂]), unhappyColorEvent c ω) :
    probDown c n₁ n₂ = 1 := by
  rw [probDown_def]
  have hae :
      {ω : ℕ → Fin 2 → ℕ | unhappyColorEvent c ω} =ᵐ[assortmentLaw ![n₁, n₂]] Set.univ := by
    filter_upwards [h] with ω hω
    exact ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
  exact (measureReal_congr hae).trans probReal_univ

/-- When color `0` starts with stock `0`, `probDown 0 0 n₂ = 0`. -/
@[simp, grind =]
theorem probDown_zero_left (n₂ : ℕ) : probDown 0 0 n₂ = 0 := by
  refine probDown_eq_zero_of_ae_notMem ?_
  filter_upwards [ae_validPath_assortmentLaw ![0, n₂]] with ω hω hmem
  rw [unhappyColorEvent_def] at hmem
  have hle : ω (happyCount ω) 0 ≤ ω 0 0 := hω.coord_antitone 0 (Nat.zero_le _)
  rw [hω.1] at hle
  simp only [Matrix.cons_val_zero] at hle
  exact hmem.2 (Nat.le_zero.mp hle)

/-- When color `1` starts with stock `0`, `probDown 1 n₁ 0 = 0`. -/
@[simp, grind =]
theorem probDown_one_right (n₁ : ℕ) : probDown 1 n₁ 0 = 0 := by
  rw [probDown_one_eq_zero_swap, probDown_zero_left]

/-- When color `0` starts with positive stock and color `1` starts with `0`, `probDown 0` is `1`. -/
@[simp, grind =]
theorem probDown_zero_succ_right (n₁ : ℕ) : probDown 0 (n₁ + 1) 0 = 1 := by
  refine probDown_eq_one_of_ae_mem ?_
  filter_upwards [ae_validPath_assortmentLaw ![n₁ + 1, 0]] with ω hω
  have hcard : (assortmentSupport (ω 0)).card ≤ 1 := by
    have hsub : assortmentSupport (ω 0) ⊆ {0} := by
      intro i hi
      rw [mem_assortmentSupport, hω.1] at hi
      fin_cases i
      · exact Finset.mem_singleton_self 0
      · simp at hi
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
  have hhc : happyCount ω = 0 := happyCount_eq_zero_of_card_le_one hcard
  rw [unhappyColorEvent_def, hhc, unhappyCount_def, hhc, hω.1]
  simp

/-- When color `0` starts with `0` and color `1` starts with positive stock, `probDown 1` is `1`. -/
@[simp, grind =]
theorem probDown_one_succ_left (n₂ : ℕ) : probDown 1 0 (n₂ + 1) = 1 := by
  rw [probDown_one_eq_zero_swap, probDown_zero_succ_right]

/-- The event of `0` unhappy attendees with a surviving positive color has probability `0`. -/
@[simp, grind =]
theorem probDownAt_zero_count (c : Fin 2) (n₁ n₂ : ℕ) : probDownAt c 0 n₁ n₂ = 0 := by
  rw [probDownAt_def]
  have hae : {ω : ℕ → Fin 2 → ℕ | unhappyColorAtEvent c 0 ω} =ᵐ[assortmentLaw ![n₁, n₂]] ∅ := by
    filter_upwards [ae_validPath_assortmentLaw ![n₁, n₂]] with ω hω
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ False.elim hmem⟩
    rw [unhappyColorAtEvent_def, unhappyCount_eq_sum_remaining_of_validPath hω] at hmem
    have hle : ω (happyCount ω) c ≤ ∑ i, ω (happyCount ω) i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    have heq : (∑ i, ω (happyCount ω) i) = 0 := hmem.1
    omega
  exact (measureReal_congr hae).trans measureReal_empty

/-- On a `ValidPath ![n₁, n₂] ω`, `unhappyColorAtEvent c r ω` implies `r ≤ ![n₁, n₂] c` and
`ω (happyCount ω) (Equiv.swap 0 1 c) = 0`. -/
private lemma unhappyColorAtEvent_props_of_validPath {n₁ n₂ r : ℕ} {c : Fin 2}
    {ω : ℕ → Fin 2 → ℕ} (hω : ValidPath ![n₁, n₂] ω) (h : unhappyColorAtEvent c r ω) :
    r ≤ ![n₁, n₂] c ∧ ω (happyCount ω) c = r ∧
      ω (happyCount ω) (Equiv.swap (0 : Fin 2) 1 c) = 0 := by
  rw [unhappyColorAtEvent_def] at h
  have hcard := card_assortmentSupport_happyCount_le_one_of_validPath hω
  have hc_mem : c ∈ assortmentSupport (ω (happyCount ω)) :=
    mem_assortmentSupport.mpr h.2.ne'
  let d : Fin 2 := Equiv.swap (0 : Fin 2) 1 c
  have hcd : d ≠ c := by fin_cases c <;> simp [d]
  have hd_zero : ω (happyCount ω) d = 0 := by
    by_contra hd_ne
    have hd_mem : d ∈ assortmentSupport (ω (happyCount ω)) := mem_assortmentSupport.mpr hd_ne
    have hsub : {c, d} ⊆ assortmentSupport (ω (happyCount ω)) := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hc_mem
      · rw [Finset.mem_singleton.mp hi]
        exact hd_mem
    have h2 : 2 ≤ (assortmentSupport (ω (happyCount ω))).card :=
      (Finset.card_pair hcd.symm).symm.trans_le (Finset.card_le_card hsub)
    omega
  have hsum : unhappyCount ω = ω (happyCount ω) c := by
    rw [unhappyCount_eq_sum_remaining_of_validPath hω, Fin.sum_univ_two]
    fin_cases c
    · have h1 : ω (happyCount ω) 1 = 0 := hd_zero
      simpa using h1
    · have h0 : ω (happyCount ω) 0 = 0 := hd_zero
      simpa using h0
  have hle : ω (happyCount ω) c ≤ ![n₁, n₂] c := by
    have ha : ω (happyCount ω) c ≤ ω 0 c := hω.coord_antitone c (Nat.zero_le (happyCount ω))
    rwa [hω.1] at ha
  refine ⟨by omega, by omega, hd_zero⟩

/-- If `r` exceeds the initial stock of color `c`, then `probDownAt c r n₁ n₂ = 0`. -/
theorem probDownAt_eq_zero_of_lt {c : Fin 2} {r n₁ n₂ : ℕ}
    (hr : (if c = 0 then n₁ else n₂) < r) : probDownAt c r n₁ n₂ = 0 := by
  rw [probDownAt_def]
  have hae : {ω : ℕ → Fin 2 → ℕ | unhappyColorAtEvent c r ω} =ᵐ[assortmentLaw ![n₁, n₂]] ∅ := by
    filter_upwards [ae_validPath_assortmentLaw ![n₁, n₂]] with ω hω
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ False.elim hmem⟩
    have hle := (unhappyColorAtEvent_props_of_validPath hω hmem).1
    fin_cases c <;> simp at hr hle <;> omega
  exact (measureReal_congr hae).trans measureReal_empty

private lemma unhappyColorEvent_ae_eq_biUnion (c : Fin 2) (n₁ n₂ : ℕ) :
    {ω : ℕ → Fin 2 → ℕ | unhappyColorEvent c ω} =ᵐ[assortmentLaw ![n₁, n₂]]
      ⋃ r ∈ Finset.Icc 1 (if c = 0 then n₁ else n₂),
        {ω : ℕ → Fin 2 → ℕ | unhappyColorAtEvent c r ω} := by
  filter_upwards [ae_validPath_assortmentLaw ![n₁, n₂]] with ω hω
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [unhappyColorEvent_def] at h
    have hpos : 0 < ω (happyCount ω) c := Nat.pos_of_ne_zero h.2
    have hAt : unhappyColorAtEvent c (unhappyCount ω) ω := ⟨rfl, hpos⟩
    have hle := (unhappyColorAtEvent_props_of_validPath hω hAt).1
    have hbound : unhappyCount ω ∈ Finset.Icc 1 (if c = 0 then n₁ else n₂) := by
      rw [Finset.mem_Icc]
      refine ⟨Nat.pos_of_ne_zero h.1, ?_⟩
      fin_cases c <;> simpa using hle
    exact Set.mem_iUnion₂.mpr ⟨unhappyCount ω, hbound, hAt⟩
  · rcases Set.mem_iUnion₂.mp h with ⟨r, hr, hAt⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [Set.mem_ofPred_eq, unhappyColorAtEvent_def] at hAt
    rw [unhappyColorEvent_def]
    exact ⟨by omega, hAt.2.ne'⟩

private lemma pairwiseDisjoint_unhappyColorAtEvent (c : Fin 2) (m : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 m) : Set ℕ)
      (fun r ↦ {ω : ℕ → Fin 2 → ℕ | unhappyColorAtEvent c r ω}) := by
  intro r₁ _ r₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rw [Set.mem_ofPred_eq, unhappyColorAtEvent_def] at h1 h2
  exact hne (h1.1.symm.trans h2.1)

/-- Total probability decomposition $\Pr[\downarrow_c] = \sum_{r=1}^{n_c} \Pr[\downarrow_c^r]$. -/
theorem probDown_eq_sum_probDownAt (c : Fin 2) (n₁ n₂ : ℕ) :
    probDown c n₁ n₂ =
      ∑ r ∈ Finset.Icc 1 (if c = 0 then n₁ else n₂), probDownAt c r n₁ n₂ := by
  rw [probDown_def, measureReal_congr (unhappyColorEvent_ae_eq_biUnion c n₁ n₂)]
  have hm : ∀ r ∈ Finset.Icc 1 (if c = 0 then n₁ else n₂),
      MeasurableSet {ω : ℕ → Fin 2 → ℕ | unhappyColorAtEvent c r ω} :=
    fun r _ ↦ measurableSet_unhappyColorAtEvent c r
  rw [measureReal_biUnion_finset (pairwiseDisjoint_unhappyColorAtEvent c _) hm]
  simp_rw [probDownAt_def]

/-- When total initial stock is positive (`0 < n₁ + n₂`), the surviving-color events
$\downarrow_0$ and $\downarrow_1$ partition the sample space almost surely. -/
theorem probDown_zero_add_probDown_one {n₁ n₂ : ℕ} (hN : 0 < n₁ + n₂) :
    probDown 0 n₁ n₂ + probDown 1 n₁ n₂ = 1 := by
  let S0 : Set (ℕ → Fin 2 → ℕ) := {ω | unhappyColorEvent 0 ω}
  let S1 : Set (ℕ → Fin 2 → ℕ) := {ω | unhappyColorEvent 1 ω}
  have hS0 : MeasurableSet S0 := measurableSet_unhappyColorEvent 0
  have hS1 : MeasurableSet S1 := measurableSet_unhappyColorEvent 1
  have hdisj : AEDisjoint (assortmentLaw ![n₁, n₂]) S0 S1 := by
    rw [AEDisjoint, measure_eq_zero_iff_ae_notMem.mpr]
    filter_upwards [ae_validPath_assortmentLaw ![n₁, n₂]] with ω hω hmem
    rcases hmem with ⟨h0, h1⟩
    have hcard := card_assortmentSupport_happyCount_le_one_of_validPath hω
    have hsub : Finset.univ ⊆ assortmentSupport (ω (happyCount ω)) := by
      intro i _
      fin_cases i
      · exact mem_assortmentSupport.mpr h0.2
      · exact mem_assortmentSupport.mpr h1.2
    have h2 : 2 ≤ (assortmentSupport (ω (happyCount ω))).card := by
      simpa using Finset.card_le_card hsub
    omega
  have huniv : S0 ∪ S1 =ᵐ[assortmentLaw ![n₁, n₂]] Set.univ := by
    filter_upwards [ae_validPath_assortmentLaw ![n₁, n₂]] with ω hω
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hpos_sum : 0 < unhappyCount ω := by
      by_cases h0 : n₁ = 0
      · have hn2 : 0 < n₂ := by omega
        have hcard : (assortmentSupport (ω 0)).card ≤ 1 := by
          have hsub : assortmentSupport (ω 0) ⊆ {1} := by
            intro i hi
            rw [mem_assortmentSupport, hω.1] at hi
            fin_cases i <;> simp_all
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 1)
        rw [unhappyCount_def, happyCount_eq_zero_of_card_le_one hcard, hω.1]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Nat.sub_zero]
        omega
      · by_cases h1 : n₂ = 0
        · have hn1 : 0 < n₁ := Nat.pos_of_ne_zero h0
          have hcard : (assortmentSupport (ω 0)).card ≤ 1 := by
            have hsub : assortmentSupport (ω 0) ⊆ {0} := by
              intro i hi
              rw [mem_assortmentSupport, hω.1] at hi
              fin_cases i <;> simp_all
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
          rw [unhappyCount_def, happyCount_eq_zero_of_card_le_one hcard, hω.1]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Nat.sub_zero]
          omega
        · have hcard0 : 1 < (assortmentSupport (ω 0)).card := by
            rw [hω.1, assortmentSupport_fin2_pos (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h1),
              Finset.card_fin]
            omega
          have hhc_pos : 0 < happyCount ω :=
            Nat.pos_of_ne_zero fun hz ↦ by
              have hcard := card_assortmentSupport_happyCount_le_one_of_validPath hω
              rw [hz] at hcard
              omega
          let k := happyCount ω - 1
          have hk_lt : k < happyCount ω := by omega
          have hk_succ : k + 1 = happyCount ω := Nat.sub_add_cancel hhc_pos
          have hk_card := one_lt_card_assortmentSupport_of_lt_happyCount hk_lt
          have hstep := hω.2 k
          rw [validStep_def, ite_eq_left hk_card] at hstep
          rcases hstep with ⟨c, _, hc_upd⟩
          rw [hk_succ] at hc_upd
          have hk_pos : ∀ j : Fin 2, 0 < ω k j := by
            have huniv : assortmentSupport (ω k) = Finset.univ :=
              Finset.eq_univ_of_card _ (le_antisymm (card_assortmentSupport_le _) hk_card)
            intro j
            exact Nat.pos_of_ne_zero (mem_assortmentSupport.mp (huniv ▸ Finset.mem_univ j))
          have hd_pos : 0 < ω (happyCount ω) (Equiv.swap (0 : Fin 2) 1 c) := by
            have hne : Equiv.swap (0 : Fin 2) 1 c ≠ c := by fin_cases c <;> simp
            rw [hc_upd, Function.update_of_ne hne]
            exact hk_pos _
          rw [unhappyCount_eq_sum_remaining_of_validPath hω]
          exact lt_of_lt_of_le hd_pos
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
    have hpos_sum' : 0 < ∑ i : Fin 2, ω (happyCount ω) i :=
      (unhappyCount_eq_sum_remaining_of_validPath hω) ▸ hpos_sum
    have hex : ∃ c : Fin 2, ω (happyCount ω) c ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ i : Fin 2, ω (happyCount ω) i = 0 := Finset.sum_eq_zero fun i _ ↦ hnone i
      exact absurd hzero hpos_sum'.ne'
    rcases hex with ⟨c, hc⟩
    fin_cases c
    · exact Or.inl ⟨hpos_sum.ne', hc⟩
    · exact Or.inr ⟨hpos_sum.ne', hc⟩
  rw [probDown_def, probDown_def, ← measureReal_union₀ hS1.nullMeasurableSet hdisj,
    measureReal_congr huniv, probReal_univ]

/-- The conditional expectation sum `condExpDown c n₁ n₂` equals the set integral of
`(unhappyCount ω : ℝ)` over `{ω | unhappyColorEvent c ω}` under `assortmentLaw ![n₁, n₂]`. -/
theorem condExpDown_eq_setIntegral (c : Fin 2) (n₁ n₂ : ℕ) :
    condExpDown c n₁ n₂ =
      ∫ ω in {ω | unhappyColorEvent c ω}, (unhappyCount ω : ℝ) ∂(assortmentLaw ![n₁, n₂]) := by
  let μ := assortmentLaw ![n₁, n₂]
  let m := if c = 0 then n₁ else n₂
  rw [condExpDown_def, setIntegral_congr_set (unhappyColorEvent_ae_eq_biUnion c n₁ n₂)]
  have hm : ∀ r ∈ Finset.Icc 1 m,
      MeasurableSet {ω : ℕ → Fin 2 → ℕ | unhappyColorAtEvent c r ω} :=
    fun r _ ↦ measurableSet_unhappyColorAtEvent c r
  have hint : ∀ r ∈ Finset.Icc 1 m,
      IntegrableOn (fun ω : ℕ → Fin 2 → ℕ ↦ (unhappyCount ω : ℝ))
        {ω | unhappyColorAtEvent c r ω} μ :=
    fun r _ ↦ (integrable_unhappyCount ![n₁, n₂]).integrableOn
  rw [integral_biUnion_finset (Finset.Icc 1 m) hm
    (pairwiseDisjoint_unhappyColorAtEvent c m) hint]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcongr : ∫ ω in {ω | unhappyColorAtEvent c r ω}, (unhappyCount ω : ℝ) ∂μ =
      ∫ _ in {ω | unhappyColorAtEvent c r ω}, (r : ℝ) ∂μ := by
    refine setIntegral_congr_fun (measurableSet_unhappyColorAtEvent c r) fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq, unhappyColorAtEvent_def] at hω
    rw [hω.1]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm, probDownAt_def]

/-- Total expectation decomposition (`algebraic.tex` lines 17, 73):
`expectedUnhappy ![n₁, n₂] = condExpDown 0 n₁ n₂ + condExpDown 1 n₁ n₂`. -/
theorem expectedUnhappy_fin2_eq_condExpDown_add (n₁ n₂ : ℕ) :
    expectedUnhappy ![n₁, n₂] = condExpDown 0 n₁ n₂ + condExpDown 1 n₁ n₂ := by
  let μ := assortmentLaw ![n₁, n₂]
  let S0 : Set (ℕ → Fin 2 → ℕ) := {ω | unhappyColorEvent 0 ω}
  let S1 : Set (ℕ → Fin 2 → ℕ) := {ω | unhappyColorEvent 1 ω}
  have hS0 : MeasurableSet S0 := measurableSet_unhappyColorEvent 0
  have hS1 : MeasurableSet S1 := measurableSet_unhappyColorEvent 1
  have hint := integrable_unhappyCount ![n₁, n₂]
  have hae : (fun ω ↦ (unhappyCount ω : ℝ)) =ᵐ[μ]
      fun ω ↦ S0.indicator (fun ω ↦ (unhappyCount ω : ℝ)) ω +
        S1.indicator (fun ω ↦ (unhappyCount ω : ℝ)) ω := by
    filter_upwards [ae_validPath_assortmentLaw ![n₁, n₂]] with ω hω
    by_cases hu : unhappyCount ω = 0
    · have hn0 : ω ∉ S0 := fun h ↦ h.1 hu
      have hn1 : ω ∉ S1 := fun h ↦ h.1 hu
      simp [hu, hn0, hn1]
    · have hsum : ω (happyCount ω) 0 + ω (happyCount ω) 1 = unhappyCount ω := by
        simpa [Fin.sum_univ_two] using (unhappyCount_eq_sum_remaining_of_validPath hω).symm
      have hcard := card_assortmentSupport_happyCount_le_one_of_validPath hω
      by_cases h0 : ω (happyCount ω) 0 = 0
      · have h1 : ω (happyCount ω) 1 ≠ 0 := by omega
        have hm0 : ω ∉ S0 := fun h ↦ h.2 h0
        have hm1 : ω ∈ S1 := ⟨hu, h1⟩
        simp [hm0, hm1]
      · have h1 : ω (happyCount ω) 1 = 0 := by
          by_contra h1ne
          have hsub : Finset.univ ⊆ assortmentSupport (ω (happyCount ω)) := by
            intro i _
            fin_cases i
            · exact mem_assortmentSupport.mpr h0
            · exact mem_assortmentSupport.mpr h1ne
          have h2 : 2 ≤ (assortmentSupport (ω (happyCount ω))).card := by
            simpa using Finset.card_le_card hsub
          omega
        have hm0 : ω ∈ S0 := ⟨hu, h0⟩
        have hm1 : ω ∉ S1 := fun h ↦ h.2 h1
        simp [hm0, hm1]
  rw [expectedUnhappy_def, integral_congr_ae hae,
    integral_add (hint.indicator hS0) (hint.indicator hS1),
    integral_indicator hS0, integral_indicator hS1,
    condExpDown_eq_setIntegral 0 n₁ n₂, condExpDown_eq_setIntegral 1 n₁ n₂]

/-! ### Exact binomial formula (`eq:direct_prob`), linearization, and $E_1, E_2$ -/

private def countBefore {m' : ℕ} (S : Finset (Fin m')) (k : ℕ) : ℕ :=
  (S.filter (fun t : Fin m' ↦ t.1 < k)).card

private lemma countBefore_zero {m' : ℕ} (S : Finset (Fin m')) : countBefore S 0 = 0 := by
  simp [countBefore]

private lemma countBefore_eq_card {m' : ℕ} (S : Finset (Fin m')) :
    countBefore S m' = S.card := by
  rw [countBefore, Finset.filter_eq_self.mpr fun t _ ↦ t.isLt]

private lemma countBefore_le_self {m' : ℕ} (S : Finset (Fin m')) (k : ℕ) :
    countBefore S k ≤ k := by
  have hsub : (S.filter (fun t : Fin m' ↦ t.1 < k)).image Fin.val ⊆ Finset.range k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
  have hinj : Set.InjOn Fin.val (S.filter (fun t : Fin m' ↦ t.1 < k) : Set (Fin m')) :=
    fun _ _ _ _ h ↦ Fin.ext h
  calc
    countBefore S k = ((S.filter (fun t : Fin m' ↦ t.1 < k)).image Fin.val).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := Finset.card_range k

private lemma countBefore_le_card {m' : ℕ} (S : Finset (Fin m')) (k : ℕ) :
    countBefore S k ≤ S.card :=
  Finset.card_filter_le S _

private lemma countBefore_succ {m' : ℕ} (S : Finset (Fin m')) (k : ℕ) (hk : k < m') :
    countBefore S (k + 1) = countBefore S k + if ⟨k, hk⟩ ∈ S then 1 else 0 := by
  by_cases hmem : ⟨k, hk⟩ ∈ S
  · have heq : S.filter (fun t : Fin m' ↦ t.1 < k + 1) =
        insert ⟨k, hk⟩ (S.filter (fun t : Fin m' ↦ t.1 < k)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨htS, htl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp htl with hlt | heq
        · exact Or.inr ⟨htS, hlt⟩
        · exact Or.inl heq
      · rintro (heq | ⟨htS, htl⟩)
        · have hteq : t = ⟨k, hk⟩ := Fin.ext heq
          exact ⟨hteq ▸ hmem, by omega⟩
        · exact ⟨htS, by omega⟩
    have hnot : (⟨k, hk⟩ : Fin m') ∉ S.filter (fun t : Fin m' ↦ t.1 < k) := by
      simp
    rw [countBefore, heq, Finset.card_insert_of_notMem hnot, ite_eq_left hmem]
    rfl
  · have heq : S.filter (fun t : Fin m' ↦ t.1 < k + 1) =
        S.filter (fun t : Fin m' ↦ t.1 < k) := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨htS, htl⟩
        refine ⟨htS, ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp htl with hlt | heq
        · exact hlt
        · exact False.elim (hmem (by convert htS using 1; exact Fin.ext heq.symm))
      · rintro ⟨htS, htl⟩
        exact ⟨htS, by omega⟩
    rw [countBefore, heq, ite_eq_right hmem, add_zero]
    rfl

private def fin2BinPrefix (n₁ n₂ r m' : ℕ) (S : Finset (Fin m')) :
    Fin (m' + 2) → Fin 2 → ℕ :=
  fun k ↦ if k.1 ≤ m' then ![n₁ - countBefore S k.1, n₂ - (k.1 - countBefore S k.1)] else ![r, 0]

private lemma fin2BinPrefix_zero {n₁ n₂ r m' : ℕ} (S : Finset (Fin m')) :
    fin2BinPrefix n₁ n₂ r m' S 0 = ![n₁, n₂] := by
  simp [fin2BinPrefix, countBefore_zero]

private lemma fin2BinPrefix_last {n₁ n₂ r m' : ℕ} (S : Finset (Fin m')) :
    fin2BinPrefix n₁ n₂ r m' S (Fin.last (m' + 1)) = ![r, 0] := by
  simp [fin2BinPrefix]

private lemma fin2BinPrefix_step_of_lt {n₁ n₂ r m' : ℕ} {S : Finset (Fin m')}
    (hm' : m' = (n₁ - r) + (n₂ - 1)) (hS : S.card = n₁ - r) (hr1 : 1 ≤ r) (hrn1 : r ≤ n₁)
    (hn2 : 0 < n₂) (i : Fin m') :
    0 < fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc 0 ∧
      0 < fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc 1 ∧
      fin2BinPrefix n₁ n₂ r m' S i.castSucc.succ =
        if i ∈ S then
          Function.update (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc) 0
            (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc 0 - 1)
        else
          Function.update (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc) 1
            (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc 1 - 1) := by
  have hi_le : i.1 ≤ m' := i.isLt.le
  have hi1_le : i.1 + 1 ≤ m' := i.isLt
  have hcb_succ := countBefore_succ S i.1 i.isLt
  have hcb_le_i : countBefore S i.1 ≤ i.1 := countBefore_le_self S i.1
  have hcb1_le_S : countBefore S (i.1 + 1) ≤ n₁ - r := (countBefore_le_card S _).trans_eq hS
  have hdiff_le : i.1 + 1 - countBefore S (i.1 + 1) ≤ n₂ - 1 := by
    have hcomp : ((Finset.univ \ S).filter (fun t : Fin m' ↦ t.1 < i.1 + 1)).card ≤
        (Finset.univ \ S).card := Finset.card_filter_le _ _
    have hpart : (S.filter (fun t : Fin m' ↦ t.1 < i.1 + 1)).card +
        ((Finset.univ \ S).filter (fun t : Fin m' ↦ t.1 < i.1 + 1)).card = i.1 + 1 := by
      have huniv : ((Finset.univ : Finset (Fin m')).filter (fun t : Fin m' ↦ t.1 < i.1 + 1)).card =
          i.1 + 1 := by
        have himg : ((Finset.univ : Finset (Fin m')).filter (fun t : Fin m' ↦ t.1 < i.1 + 1)).image
            Fin.val = Finset.range (i.1 + 1) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨t, htl, ht⟩ ↦ ht ▸ htl, fun hx ↦ ⟨⟨x, hx.trans_le hi1_le⟩, hx, rfl⟩⟩
        rw [← Finset.card_image_of_injOn
          (fun _ _ _ _ h ↦ Fin.ext h : Set.InjOn Fin.val _), himg, Finset.card_range]
      have hdisj : Disjoint (S.filter (fun t : Fin m' ↦ t.1 < i.1 + 1))
          ((Finset.univ \ S).filter (fun t : Fin m' ↦ t.1 < i.1 + 1)) :=
        Finset.disjoint_left.mpr fun t ht1 ht2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht2).1).2 (Finset.mem_filter.mp ht1).1
      rw [← Finset.card_union_of_disjoint hdisj]
      calc
        ((S.filter (fun t : Fin m' ↦ t.1 < i.1 + 1)) ∪
            ((Finset.univ \ S).filter (fun t : Fin m' ↦ t.1 < i.1 + 1))).card
          = ((Finset.univ : Finset (Fin m')).filter (fun t : Fin m' ↦ t.1 < i.1 + 1)).card := by
            congr 1
            ext t
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
              true_and]
            tauto
        _ = i.1 + 1 := huniv
    have hsdiff : (Finset.univ \ S).card = n₂ - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS, hm']
      omega
    change countBefore S (i.1 + 1) +
      ((Finset.univ \ S).filter (fun t : Fin m' ↦ t.1 < i.1 + 1)).card = i.1 + 1 at hpart
    omega
  have hp0 : 0 < fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc 0 := by
    simp only [fin2BinPrefix, Fin.val_castSucc, hi_le, ↓reduceIte, Matrix.cons_val_zero]
    split_ifs at hcb_succ <;> omega
  have hp1 : 0 < fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc 1 := by
    simp only [fin2BinPrefix, Fin.val_castSucc, hi_le, ↓reduceIte, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    split_ifs at hcb_succ <;> omega
  refine ⟨hp0, hp1, ?_⟩
  by_cases hiS : i ∈ S
  · rw [ite_eq_left hiS]
    have hi_mem : (⟨i.1, i.isLt⟩ : Fin m') ∈ S := hiS
    rw [ite_eq_left hi_mem] at hcb_succ
    ext j
    fin_cases j
    · change fin2BinPrefix n₁ n₂ r m' S i.castSucc.succ 0 =
          Function.update (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc) 0
            (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc 0 - 1) 0
      simp only [fin2BinPrefix, Fin.val_succ, Fin.val_castSucc, hi1_le, ↓reduceIte,
        hi_le, Matrix.cons_val_zero, Function.update_self, hcb_succ]
      omega
    · change fin2BinPrefix n₁ n₂ r m' S i.castSucc.succ 1 =
          Function.update (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc) 0
            (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc 0 - 1) 1
      simp only [fin2BinPrefix, Fin.val_succ, Fin.val_castSucc, hi1_le, ↓reduceIte,
        hi_le, Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.update_of_ne one_ne_zero,
        hcb_succ]
      congr 1
      omega
  · rw [ite_eq_right hiS]
    have hi_nmem : (⟨i.1, i.isLt⟩ : Fin m') ∉ S := hiS
    rw [ite_eq_right hi_nmem, add_zero] at hcb_succ
    ext j
    fin_cases j
    · change fin2BinPrefix n₁ n₂ r m' S i.castSucc.succ 0 =
          Function.update (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc) 1
            (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc 1 - 1) 0
      simp only [fin2BinPrefix, Fin.val_succ, Fin.val_castSucc, hi1_le, ↓reduceIte,
        hi_le, Matrix.cons_val_zero, Function.update_of_ne zero_ne_one, hcb_succ]
    · change fin2BinPrefix n₁ n₂ r m' S i.castSucc.succ 1 =
          Function.update (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc) 1
            (fin2BinPrefix n₁ n₂ r m' S i.castSucc.castSucc 1 - 1) 1
      simp only [fin2BinPrefix, Fin.val_succ, Fin.val_castSucc, hi1_le, ↓reduceIte,
        hi_le, Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.update_self, hcb_succ]
      omega

private lemma fin2BinPrefix_last_step {n₁ n₂ r m' : ℕ} {S : Finset (Fin m')}
    (hm' : m' = (n₁ - r) + (n₂ - 1)) (hS : S.card = n₁ - r) (hr1 : 1 ≤ r) (hrn1 : r ≤ n₁)
    (hn2 : 0 < n₂) :
    0 < fin2BinPrefix n₁ n₂ r m' S (Fin.last m').castSucc 0 ∧
      0 < fin2BinPrefix n₁ n₂ r m' S (Fin.last m').castSucc 1 ∧
      fin2BinPrefix n₁ n₂ r m' S (Fin.last m').succ =
        Function.update (fin2BinPrefix n₁ n₂ r m' S (Fin.last m').castSucc) 1
          (fin2BinPrefix n₁ n₂ r m' S (Fin.last m').castSucc 1 - 1) := by
  have hcb : countBefore S m' = n₁ - r := (countBefore_eq_card S).trans hS
  have hcast : fin2BinPrefix n₁ n₂ r m' S (Fin.last m').castSucc = ![r, 1] := by
    ext j
    fin_cases j
    · change fin2BinPrefix n₁ n₂ r m' S (Fin.last m').castSucc 0 = ![r, 1] 0
      simp only [fin2BinPrefix, Fin.val_castSucc, Fin.val_last, le_refl, ↓reduceIte,
        Matrix.cons_val_zero]
      rw [hcb]
      omega
    · change fin2BinPrefix n₁ n₂ r m' S (Fin.last m').castSucc 1 = ![r, 1] 1
      simp only [fin2BinPrefix, Fin.val_castSucc, Fin.val_last, le_refl, ↓reduceIte,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hcb, hm']
      omega
  have hsucc : (Fin.last m').succ = Fin.last (m' + 1) := Fin.succ_last m'
  rw [hcast, hsucc, fin2BinPrefix_last, update_fin2_one']
  exact ⟨hr1, Nat.zero_lt_one, rfl⟩

private lemma fin2BinPrefix_injOn {n₁ n₂ r m' : ℕ}
    (hm' : m' = (n₁ - r) + (n₂ - 1)) (hr1 : 1 ≤ r) (hrn1 : r ≤ n₁) (hn2 : 0 < n₂) :
    Set.InjOn (fin2BinPrefix n₁ n₂ r m')
      ((Finset.univ : Finset (Fin m')).powersetCard (n₁ - r) : Set (Finset (Fin m'))) := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
  ext i
  have h1 := fin2BinPrefix_step_of_lt hm' hS₁.2 hr1 hrn1 hn2 i
  have h2 := fin2BinPrefix_step_of_lt hm' hS₂.2 hr1 hrn1 hn2 i
  have hlt1 : i ∈ S₁ ↔
      fin2BinPrefix n₁ n₂ r m' S₁ i.castSucc.succ 0 <
        fin2BinPrefix n₁ n₂ r m' S₁ i.castSucc.castSucc 0 := by
    rw [h1.2.2]
    split_ifs with hi
    · simp only [Function.update_self]
      exact ⟨fun _ ↦ Nat.sub_lt h1.1 Nat.zero_lt_one, fun _ ↦ hi⟩
    · simp only [Function.update_of_ne zero_ne_one, lt_self_iff_false, iff_false]
      exact hi
  have hlt2 : i ∈ S₂ ↔
      fin2BinPrefix n₁ n₂ r m' S₂ i.castSucc.succ 0 <
        fin2BinPrefix n₁ n₂ r m' S₂ i.castSucc.castSucc 0 := by
    rw [h2.2.2]
    split_ifs with hi
    · simp only [Function.update_self]
      exact ⟨fun _ ↦ Nat.sub_lt h2.1 Nat.zero_lt_one, fun _ ↦ hi⟩
    · simp only [Function.update_of_ne zero_ne_one, lt_self_iff_false, iff_false]
      exact hi
  rw [hlt1, hlt2, heq]

private lemma fin2BinPrefix_measure {n₁ n₂ r m' : ℕ} {S : Finset (Fin m')}
    (hm' : m' = (n₁ - r) + (n₂ - 1)) (hS : S.card = n₁ - r) (hr1 : 1 ≤ r) (hrn1 : r ≤ n₁)
    (hn2 : 0 < n₂) :
    ((assortmentLaw ![n₁, n₂]).map (fun ω (i : Fin (m' + 2)) ↦ ω i.1))
        {fin2BinPrefix n₁ n₂ r m' S} =
      ((2 : ℝ≥0∞)⁻¹) ^ (m' + 1) := by
  rw [assortmentLaw_def, markovChainLaw_map_prefix_apply_singleton, fin2BinPrefix_zero,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem (Set.mem_singleton _),
    Pi.one_apply, one_mul]
  have hstep : ∀ i : Fin (m' + 1),
      assortmentKernel 2 (fin2BinPrefix n₁ n₂ r m' S i.castSucc)
        {fin2BinPrefix n₁ n₂ r m' S i.succ} = (2 : ℝ≥0∞)⁻¹ := by
    intro i
    rw [assortmentKernel_apply_singleton]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hl := fin2BinPrefix_last_step hm' hS hr1 hrn1 hn2
      have hsup : assortmentSupport (fin2BinPrefix n₁ n₂ r m' S (Fin.last m').castSucc) =
          Finset.univ := by
        ext c
        fin_cases c <;> simp [mem_assortmentSupport, hl.1.ne', hl.2.1.ne']
      have hcard : 1 < (assortmentSupport
          (fin2BinPrefix n₁ n₂ r m' S (Fin.last m').castSucc)).card := by
        rw [hsup, Finset.card_fin]
        omega
      rw [hl.2.2, assortmentStepPMF_apply_update_sub_one hcard (hsup ▸ Finset.mem_univ _), hsup,
        Finset.card_fin, Nat.cast_ofNat]
    · have hj := fin2BinPrefix_step_of_lt hm' hS hr1 hrn1 hn2 j
      have hsup : assortmentSupport (fin2BinPrefix n₁ n₂ r m' S j.castSucc.castSucc) =
          Finset.univ := by
        ext c
        fin_cases c <;> simp [mem_assortmentSupport, hj.1.ne', hj.2.1.ne']
      have hcard : 1 < (assortmentSupport
          (fin2BinPrefix n₁ n₂ r m' S j.castSucc.castSucc)).card := by
        rw [hsup, Finset.card_fin]
        omega
      rw [hj.2.2]
      split_ifs with hjS
      · rw [assortmentStepPMF_apply_update_sub_one hcard (hsup ▸ Finset.mem_univ _), hsup,
          Finset.card_fin, Nat.cast_ofNat]
      · rw [assortmentStepPMF_apply_update_sub_one hcard (hsup ▸ Finset.mem_univ _), hsup,
          Finset.card_fin, Nat.cast_ofNat]
  simp [hstep]

private lemma validPath_unhappyColorAt_iff_mem_prefix_image {n₁ n₂ r m' : ℕ}
    (hm' : m' = (n₁ - r) + (n₂ - 1)) (hr1 : 1 ≤ r) (hrn1 : r ≤ n₁) (hn2 : 0 < n₂)
    {ω : ℕ → Fin 2 → ℕ} (hω : ValidPath ![n₁, n₂] ω) :
    unhappyColorAtEvent 0 r ω ↔
      (fun i : Fin (m' + 2) ↦ ω i.1) ∈
        (Finset.univ.powersetCard (n₁ - r)).image (fin2BinPrefix n₁ n₂ r m') := by
  constructor
  · intro hAt
    have hprops := unhappyColorAtEvent_props_of_validPath hω hAt
    have hhc_le : happyCount ω ≤ n₁ + n₂ := by
      simpa [Fin.sum_univ_two] using happyCount_le_sum_of_validPath hω
    have hhc : happyCount ω = m' + 1 := by
      rw [unhappyColorAtEvent_def, unhappyCount_def, hω.1] at hAt
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hAt
      omega
    have hω_last : ω (m' + 1) = ![r, 0] := by
      ext j
      fin_cases j
      · simpa [hhc] using hprops.2.1
      · simpa [hhc] using hprops.2.2
    let S : Finset (Fin m') := Finset.univ.filter (fun t : Fin m' ↦ ω (t.1 + 1) 0 < ω t.1 0)
    have hinv : ∀ k ≤ m',
        ω k 0 + countBefore S k = n₁ ∧ ω k 1 + (k - countBefore S k) = n₂ := by
      intro k hk
      induction k with
      | zero =>
        rw [hω.1, countBefore_zero]
        simp
      | succ k ih =>
        have hk_le : k ≤ m' := Nat.le_of_succ_le hk
        have ih' := ih hk_le
        have hlt_hc : k < happyCount ω := by omega
        have hk_card := one_lt_card_assortmentSupport_of_lt_happyCount hlt_hc
        have hk_pos : 0 < ω k 0 ∧ 0 < ω k 1 := by
          have huniv : assortmentSupport (ω k) = Finset.univ :=
            Finset.eq_univ_of_card _ (le_antisymm (card_assortmentSupport_le _) hk_card)
          exact ⟨Nat.pos_of_ne_zero (mem_assortmentSupport.mp (huniv ▸ Finset.mem_univ 0)),
            Nat.pos_of_ne_zero (mem_assortmentSupport.mp (huniv ▸ Finset.mem_univ 1))⟩
        have hstep := hω.2 k
        rw [validStep_def, ite_eq_left hk_card] at hstep
        rcases hstep with ⟨c, _, hc_upd⟩
        have hcb_succ := countBefore_succ S k hk
        by_cases hc0 : c = 0
        · subst hc0
          have hk_mem : ⟨k, hk⟩ ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hc_upd,
              Function.update_self]
            omega
          rw [ite_eq_left hk_mem] at hcb_succ
          rw [hcb_succ, hc_upd, Function.update_self, Function.update_of_ne one_ne_zero]
          have hcb_le := countBefore_le_self S k
          omega
        · obtain rfl : c = 1 := by fin_cases c <;> simp_all
          have hk_notMem : ⟨k, hk⟩ ∉ S := by
            simp [S, hc_upd]
          rw [ite_eq_right hk_notMem, add_zero] at hcb_succ
          rw [hcb_succ, hc_upd, Function.update_of_ne zero_ne_one, Function.update_self]
          have hcb_le := countBefore_le_self S k
          omega
    have hm'_inv := hinv m' le_rfl
    have hm'_step : ω (m' + 1) 1 < ω m' 1 ∧ ω m' 0 = r := by
      have hlt_hc : m' < happyCount ω := by omega
      have hm'_card := one_lt_card_assortmentSupport_of_lt_happyCount hlt_hc
      have hm'_pos1 : 0 < ω m' 1 := by
        have huniv : assortmentSupport (ω m') = Finset.univ :=
          Finset.eq_univ_of_card _ (le_antisymm (card_assortmentSupport_le _) hm'_card)
        exact Nat.pos_of_ne_zero (mem_assortmentSupport.mp (huniv ▸ Finset.mem_univ 1))
      have hstep := hω.2 m'
      rw [validStep_def, ite_eq_left hm'_card] at hstep
      rcases hstep with ⟨c, _, hc_upd⟩
      by_cases hc0 : c = 0
      · subst hc0
        have h1 := congrFun hc_upd 1
        rw [Function.update_of_ne one_ne_zero, hω_last] at h1
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        omega
      · obtain rfl : c = 1 := by fin_cases c <;> simp_all
        have h0 := congrFun hc_upd 0
        rw [Function.update_of_ne zero_ne_one, hω_last] at h0
        simp only [Matrix.cons_val_zero] at h0
        rw [hω_last]
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨hm'_pos1, h0.symm⟩
    have hS_card : S.card = n₁ - r := by
      rw [countBefore_eq_card] at hm'_inv
      omega
    refine Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩, ?_⟩
    ext k j
    by_cases hk : k.1 ≤ m'
    · have hk_inv := hinv k.1 hk
      fin_cases j
      · change fin2BinPrefix n₁ n₂ r m' S k 0 = ω k.1 0
        simp only [fin2BinPrefix, hk, ↓reduceIte, Matrix.cons_val_zero]
        omega
      · change fin2BinPrefix n₁ n₂ r m' S k 1 = ω k.1 1
        simp only [fin2BinPrefix, hk, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · have hk_eq : k.1 = m' + 1 := by omega
      change fin2BinPrefix n₁ n₂ r m' S k j = ω k.1 j
      rw [fin2BinPrefix, ite_eq_right hk, hk_eq, hω_last]
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨S, hS_mem, hpref⟩
    have hS_card : S.card = n₁ - r := (Finset.mem_powersetCard.mp hS_mem).2
    have hsup_lt : ∀ t < m' + 1, 1 < (assortmentSupport (ω t)).card := by
      intro t ht
      have hωt : ω t = fin2BinPrefix n₁ n₂ r m' S ⟨t, by omega⟩ := by
        simpa using congrArg (fun f ↦ f ⟨t, by omega⟩) hpref.symm
      rw [hωt]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
      · have hst := fin2BinPrefix_step_of_lt hm' hS_card hr1 hrn1 hn2 ⟨t, hlt⟩
        have hcast_eq : (⟨t, hlt⟩ : Fin m').castSucc.castSucc = ⟨t, by omega⟩ := rfl
        rw [hcast_eq] at hst
        have hsup : assortmentSupport (fin2BinPrefix n₁ n₂ r m' S ⟨t, by omega⟩) =
            Finset.univ := by
          ext c
          fin_cases c
          · change (0 : Fin 2) ∈ _ ↔ _; rw [mem_assortmentSupport]; simp [hst.1.ne']
          · change (1 : Fin 2) ∈ _ ↔ _; rw [mem_assortmentSupport]; simp [hst.2.1.ne']
        rw [hsup, Finset.card_fin]
        omega
      · have hst := fin2BinPrefix_last_step hm' hS_card hr1 hrn1 hn2
        have hcast_eq : (Fin.last m').castSucc = (⟨t, by omega⟩ : Fin (m' + 2)) :=
          Fin.ext heq.symm
        rw [hcast_eq] at hst
        have hsup : assortmentSupport (fin2BinPrefix n₁ n₂ r m' S ⟨t, by omega⟩) =
            Finset.univ := by
          ext c
          fin_cases c
          · change (0 : Fin 2) ∈ _ ↔ _; rw [mem_assortmentSupport]; simp [hst.1.ne']
          · change (1 : Fin 2) ∈ _ ↔ _; rw [mem_assortmentSupport]; simp [hst.2.1.ne']
        rw [hsup, Finset.card_fin]
        omega
    have hω_last : ω (m' + 1) = ![r, 0] := by
      have heq := congrArg (fun f ↦ f (Fin.last (m' + 1))) hpref.symm
      simpa [fin2BinPrefix_last] using heq
    have hsup_last : (assortmentSupport (ω (m' + 1))).card ≤ 1 := by
      rw [hω_last]
      have hsub : assortmentSupport ![r, 0] ⊆ {0} := by
        intro c hc
        fin_cases c
        · exact Finset.mem_singleton_self 0
        · simp at hc
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
    have hhc : happyCount ω = m' + 1 := by
      refine le_antisymm (Nat.sInf_le hsup_last) ?_
      by_contra hlt
      have hlt' : happyCount ω < m' + 1 := Nat.lt_of_not_ge hlt
      have hnot := hsup_lt (happyCount ω) hlt'
      have hle := card_assortmentSupport_happyCount_le_one_of_validPath hω
      omega
    rw [unhappyColorAtEvent_def, unhappyCount_def, hhc, hω.1]
    have hu_eq : (∑ i : Fin 2, (![n₁, n₂] : Fin 2 → ℕ) i) - (m' + 1) = r := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      omega
    have hc0 : 0 < ω (m' + 1) 0 := by
      rw [hω_last]
      change 0 < r
      omega
    exact ⟨hu_eq, hc0⟩

/-- Exact binomial formula (`\label{eq:direct_prob}`) for color `0`: when `0 < n₂` and
`1 ≤ r ≤ n₁`, $\Pr[\downarrow_0^r] = \binom{n_1 + n_2 - r - 1}{n_1 - r} (1 / 2)^{n_1 + n_2 - r}$. -/
theorem probDownAt_zero_eq {n₁ n₂ r : ℕ} (hn₂ : 0 < n₂) (hr1 : 1 ≤ r) (hrn₁ : r ≤ n₁) :
    probDownAt 0 r n₁ n₂ =
      (((n₁ + n₂) - r - 1).choose (n₁ - r) : ℝ) * (1 / 2 : ℝ) ^ ((n₁ + n₂) - r) := by
  let m' : ℕ := (n₁ + n₂) - r - 1
  have hm' : m' = (n₁ - r) + (n₂ - 1) := by omega
  have hm_eq : m' + 1 = (n₁ + n₂) - r := by omega
  let pref : (ℕ → Fin 2 → ℕ) → (Fin (m' + 2) → Fin 2 → ℕ) := fun ω i ↦ ω i.1
  let T : Finset (Fin (m' + 2) → Fin 2 → ℕ) :=
    (Finset.univ.powersetCard (n₁ - r)).image (fin2BinPrefix n₁ n₂ r m')
  have hae : {ω : ℕ → Fin 2 → ℕ | unhappyColorAtEvent 0 r ω} =ᵐ[assortmentLaw ![n₁, n₂]]
      pref ⁻¹' (T : Set (Fin (m' + 2) → Fin 2 → ℕ)) := by
    filter_upwards [ae_validPath_assortmentLaw ![n₁, n₂]] with ω hω
    exact validPath_unhappyColorAt_iff_mem_prefix_image hm' hr1 hrn₁ hn₂ hω
  have hpref_meas : Measurable pref := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hT_meas : MeasurableSet (T : Set (Fin (m' + 2) → Fin 2 → ℕ)) :=
    (Set.to_countable _).measurableSet
  rw [probDownAt_def, measureReal_congr hae, ← map_measureReal_apply hpref_meas hT_meas,
    ← sum_measureReal_singleton T]
  have hterm : ∀ w ∈ T,
      ((assortmentLaw ![n₁, n₂]).map pref).real {w} = (1 / 2 : ℝ) ^ (m' + 1) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨S, hS, rfl⟩
    have hS_card : S.card = n₁ - r := (Finset.mem_powersetCard.mp hS).2
    rw [Measure.real, fin2BinPrefix_measure hm' hS_card hr1 hrn₁ hn₂, ENNReal.toReal_pow,
      ENNReal.toReal_inv]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hT_card : T.card = m'.choose (n₁ - r) := by
    rw [Finset.card_image_of_injOn (fin2BinPrefix_injOn hm' hr1 hrn₁ hn₂), Finset.card_powersetCard,
      Finset.card_fin]
  rw [hT_card, hm_eq]

/-- Exact binomial formula (`\label{eq:direct_prob}`) for color `1`: when `0 < n₁` and
`1 ≤ r ≤ n₂`, $\Pr[\downarrow_1^r] = \binom{n_1 + n_2 - r - 1}{n_2 - r} (1 / 2)^{n_1 + n_2 - r}$. -/
theorem probDownAt_one_eq {n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hr1 : 1 ≤ r) (hrn₂ : r ≤ n₂) :
    probDownAt 1 r n₁ n₂ =
      (((n₁ + n₂) - r - 1).choose (n₂ - r) : ℝ) * (1 / 2 : ℝ) ^ ((n₁ + n₂) - r) := by
  rw [probDownAt_one_eq_zero_swap, probDownAt_zero_eq hn₁ hr1 hrn₂, Nat.add_comm n₂ n₁]

/-- Ratio recurrence for `probDownAt 0` when `0 < n₂`, `1 ≤ r`, and `r + 1 ≤ n₁`. -/
theorem probDownAt_succ_eq_mul {n₁ n₂ r : ℕ} (hn₂ : 0 < n₂) (hr1 : 1 ≤ r)
    (hrn₁ : r + 1 ≤ n₁) :
    probDownAt 0 (r + 1) n₁ n₂ =
      (2 * ((n₁ : ℝ) - (r : ℝ)) / ((n₁ + n₂ : ℝ) - (r : ℝ) - 1)) * probDownAt 0 r n₁ n₂ := by
  have hrn₁' : r ≤ n₁ := Nat.le_of_succ_le hrn₁
  rw [probDownAt_zero_eq hn₂ (by omega) hrn₁, probDownAt_zero_eq hn₂ hr1 hrn₁']
  have hchoose_nat : ((n₁ + n₂ - r - 1) * (n₁ + n₂ - (r + 1) - 1).choose (n₁ - (r + 1))) =
      (n₁ + n₂ - r - 1).choose (n₁ - r) * (n₁ - r) := by
    have ha : n₁ + n₂ - r - 1 = (n₁ + n₂ - (r + 1) - 1) + 1 := by omega
    have hb : n₁ - r = (n₁ - (r + 1)) + 1 := by omega
    rw [ha, hb]
    exact Nat.add_one_mul_choose_eq (n₁ + n₂ - (r + 1) - 1) (n₁ - (r + 1))
  have hchoose_real :
      (((n₁ + n₂ - r - 1 : ℕ) : ℝ) *
        (((n₁ + n₂ - (r + 1) - 1).choose (n₁ - (r + 1)) : ℕ) : ℝ)) =
      (((n₁ + n₂ - r - 1).choose (n₁ - r) : ℕ) : ℝ) * ((n₁ - r : ℕ) : ℝ) := by
    exact_mod_cast hchoose_nat
  have hden_pos : (0 : ℝ) < (n₁ + n₂ : ℝ) - (r : ℝ) - 1 := by
    have hle : r + 2 ≤ n₁ + n₂ := by omega
    have hleR : (r : ℝ) + 2 ≤ (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast hle
    linarith
  have hden_eq : ((n₁ + n₂ - r - 1 : ℕ) : ℝ) = (n₁ + n₂ : ℝ) - (r : ℝ) - 1 := by
    have hle : r + 1 ≤ n₁ + n₂ := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hnr_eq : ((n₁ - r : ℕ) : ℝ) = (n₁ : ℝ) - (r : ℝ) := by
    rw [Nat.cast_sub hrn₁']
  have hpow : (1 / 2 : ℝ) ^ (n₁ + n₂ - (r + 1)) = 2 * (1 / 2 : ℝ) ^ (n₁ + n₂ - r) := by
    have hexp : n₁ + n₂ - r = (n₁ + n₂ - (r + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hden_eq, hnr_eq] at hchoose_real
  rw [hpow]
  field_simp [hden_pos.ne']
  nlinarith [hchoose_real]

private lemma probDownAt_zero_right_zero {r n₁ : ℕ} (hr1 : 1 ≤ r) :
    probDownAt 0 r n₁ 0 = if r = n₁ then 1 else 0 := by
  by_cases hrn : r = n₁
  · subst hrn
    rw [ite_eq_left rfl, probDownAt_def]
    have hae : {ω : ℕ → Fin 2 → ℕ | unhappyColorAtEvent 0 r ω} =ᵐ[assortmentLaw ![r, 0]]
        Set.univ := by
      filter_upwards [ae_validPath_assortmentLaw ![r, 0]] with ω hω
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hcard : (assortmentSupport (ω 0)).card ≤ 1 := by
        have hsub : assortmentSupport (ω 0) ⊆ {0} := by
          intro i hi
          rw [mem_assortmentSupport, hω.1] at hi
          fin_cases i
          · exact Finset.mem_singleton_self 0
          · simp at hi
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
      have hhc := happyCount_eq_zero_of_card_le_one hcard
      rw [unhappyColorAtEvent_def, unhappyCount_def, hhc, hω.1]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_zero, Nat.sub_zero]
      exact ⟨trivial, hr1⟩
    exact (measureReal_congr hae).trans probReal_univ
  · rw [ite_eq_right hrn, probDownAt_def]
    have hae : {ω : ℕ → Fin 2 → ℕ | unhappyColorAtEvent 0 r ω} =ᵐ[assortmentLaw ![n₁, 0]] ∅ := by
      filter_upwards [ae_validPath_assortmentLaw ![n₁, 0]] with ω hω
      refine ⟨fun hmem ↦ ?_, fun hmem ↦ False.elim hmem⟩
      have hcard : (assortmentSupport (ω 0)).card ≤ 1 := by
        have hsub : assortmentSupport (ω 0) ⊆ {0} := by
          intro i hi
          rw [mem_assortmentSupport, hω.1] at hi
          fin_cases i
          · exact Finset.mem_singleton_self 0
          · simp at hi
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
      have hhc := happyCount_eq_zero_of_card_le_one hcard
      rw [unhappyColorAtEvent_def, unhappyCount_def, hhc, hω.1] at hmem
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_zero, Nat.sub_zero] at hmem
      exact hrn hmem.1.symm
    exact (measureReal_congr hae).trans measureReal_empty

/-- Linearized recurrence (`\label{eq:linearized}`) for `probDownAt 0`: valid for all
`n₁, n₂ : ℕ` and `1 ≤ r`. -/
theorem probDownAt_linearized (n₁ n₂ : ℕ) {r : ℕ} (hr1 : 1 ≤ r) :
    (n₁ + n₂ : ℝ) * probDownAt 0 (r + 1) n₁ n₂ - (r + 1 : ℝ) * probDownAt 0 (r + 1) n₁ n₂ =
      2 * (n₁ : ℝ) * probDownAt 0 r n₁ n₂ - 2 * (r : ℝ) * probDownAt 0 r n₁ n₂ := by
  rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
  · rw [probDownAt_zero_right_zero (by omega : 1 ≤ r + 1), probDownAt_zero_right_zero hr1]
    by_cases h1 : r + 1 = n₁ <;> by_cases h0 : r = n₁
    · omega
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right h0]
      push_cast
      ring
    · subst h0
      rw [ite_eq_right h1, ite_eq_left rfl]
      ring
    · rw [ite_eq_right h1, ite_eq_right h0]
      ring
  · rcases lt_trichotomy r n₁ with hr_lt | hr_eq | hr_gt
    · have hmul := probDownAt_succ_eq_mul hn₂ hr1 hr_lt
      have hden_pos : (0 : ℝ) < (n₁ + n₂ : ℝ) - (r : ℝ) - 1 := by
        have hle : r + 2 ≤ n₁ + n₂ := by omega
        have hleR : (r : ℝ) + 2 ≤ (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast hle
        linarith
      have hcleared : ((n₁ + n₂ : ℝ) - (r : ℝ) - 1) * probDownAt 0 (r + 1) n₁ n₂ =
          2 * ((n₁ : ℝ) - (r : ℝ)) * probDownAt 0 r n₁ n₂ := by
        rw [hmul]
        field_simp [hden_pos.ne']
      linarith
    · rw [hr_eq]
      have hz : probDownAt 0 (n₁ + 1) n₁ n₂ = 0 := probDownAt_eq_zero_of_lt (by simp)
      rw [hz]
      ring
    · have hz1 : probDownAt 0 (r + 1) n₁ n₂ = 0 := probDownAt_eq_zero_of_lt (by simp; omega)
      have hz0 : probDownAt 0 r n₁ n₂ = 0 := probDownAt_eq_zero_of_lt (by simp; omega)
      rw [hz1, hz0]
      ring

/-- Closed form (`\label{eq:E_1}`) for `condExpDown 0` for all `n₁, n₂ : ℕ`:
$E_1 = (2 n_1 - N) \Pr[\downarrow_1] + (N - 1) \Pr[\downarrow_1^1]$. -/
theorem condExpDown_zero_eq (n₁ n₂ : ℕ) :
    condExpDown 0 n₁ n₂ =
      (2 * (n₁ : ℝ) - (n₁ + n₂ : ℝ)) * probDown 0 n₁ n₂ +
        ((n₁ + n₂ : ℝ) - 1) * probDownAt 0 1 n₁ n₂ := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · have hz1 : probDownAt 0 1 0 n₂ = 0 := probDownAt_eq_zero_of_lt (by simp)
    have hE0 : condExpDown 0 0 n₂ = 0 := by simp [condExpDown_def]
    rw [hE0, probDown_zero_left, hz1]
    ring
  · have hsum_lin :
        ∑ r ∈ Finset.Icc 1 n₁,
          ((n₁ + n₂ : ℝ) * probDownAt 0 (r + 1) n₁ n₂ -
            (r + 1 : ℝ) * probDownAt 0 (r + 1) n₁ n₂) =
        ∑ r ∈ Finset.Icc 1 n₁,
          (2 * (n₁ : ℝ) * probDownAt 0 r n₁ n₂ - 2 * (r : ℝ) * probDownAt 0 r n₁ n₂) :=
      Finset.sum_congr rfl fun r hr ↦ probDownAt_linearized n₁ n₂ (Finset.mem_Icc.mp hr).1
    have hshift_sum : ∀ f : ℕ → ℝ, f (n₁ + 1) = 0 →
        ∑ r ∈ Finset.Icc 1 n₁, f (r + 1) = (∑ r ∈ Finset.Icc 1 n₁, f r) - f 1 := by
      intro f hf
      have hsplit_left : Finset.Icc 1 (n₁ + 1) = insert (n₁ + 1) (Finset.Icc 1 n₁) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hsplit_right : Finset.Icc 1 (n₁ + 1) = insert 1 (Finset.Icc 2 (n₁ + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hbij : ∑ r ∈ Finset.Icc 1 n₁, f (r + 1) = ∑ k ∈ Finset.Icc 2 (n₁ + 1), f k := by
        refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Icc] at hr ⊢
          omega
        · intro r₁ _ r₂ _ h
          omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _
          rfl
      have h1_not : (1 : ℕ) ∉ Finset.Icc 2 (n₁ + 1) := by simp
      have hn1_not : n₁ + 1 ∉ Finset.Icc 1 n₁ := by simp
      have htot1 : ∑ k ∈ Finset.Icc 1 (n₁ + 1), f k = f 1 + ∑ k ∈ Finset.Icc 2 (n₁ + 1), f k := by
        rw [hsplit_right, Finset.sum_insert h1_not]
      have htot2 : ∑ k ∈ Finset.Icc 1 (n₁ + 1), f k = f (n₁ + 1) + ∑ r ∈ Finset.Icc 1 n₁, f r := by
        rw [hsplit_left, Finset.sum_insert hn1_not]
      rw [hf, zero_add] at htot2
      linarith
    have hz_prob : probDownAt 0 (n₁ + 1) n₁ n₂ = 0 := probDownAt_eq_zero_of_lt (by simp)
    have hz_wt : ((n₁ + 1 : ℕ) : ℝ) * probDownAt 0 (n₁ + 1) n₁ n₂ = 0 := by
      rw [hz_prob, mul_zero]
    have hs1 := hshift_sum (fun r ↦ probDownAt 0 r n₁ n₂) hz_prob
    have hs2 := hshift_sum (fun r ↦ (r : ℝ) * probDownAt 0 r n₁ n₂) hz_wt
    have hp : probDown 0 n₁ n₂ = ∑ r ∈ Finset.Icc 1 n₁, probDownAt 0 r n₁ n₂ := by
      simpa using probDown_eq_sum_probDownAt 0 n₁ n₂
    have hE : condExpDown 0 n₁ n₂ = ∑ r ∈ Finset.Icc 1 n₁, (r : ℝ) * probDownAt 0 r n₁ n₂ := by
      simpa using condExpDown_def 0 n₁ n₂
    have hL :
        ∑ r ∈ Finset.Icc 1 n₁,
          ((n₁ + n₂ : ℝ) * probDownAt 0 (r + 1) n₁ n₂ -
            (r + 1 : ℝ) * probDownAt 0 (r + 1) n₁ n₂) =
        (n₁ + n₂ : ℝ) * (probDown 0 n₁ n₂ - probDownAt 0 1 n₁ n₂) -
          (condExpDown 0 n₁ n₂ - probDownAt 0 1 n₁ n₂) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs2' : ∑ r ∈ Finset.Icc 1 n₁, (r + 1 : ℝ) * probDownAt 0 (r + 1) n₁ n₂ =
          condExpDown 0 n₁ n₂ - probDownAt 0 1 n₁ n₂ := by
        simpa [Nat.cast_add, Nat.cast_one, hE] using hs2
      rw [hs1, ← hp, hs2']
    have hR :
        ∑ r ∈ Finset.Icc 1 n₁,
          (2 * (n₁ : ℝ) * probDownAt 0 r n₁ n₂ - 2 * (r : ℝ) * probDownAt 0 r n₁ n₂) =
        2 * (n₁ : ℝ) * probDown 0 n₁ n₂ - 2 * condExpDown 0 n₁ n₂ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hp]
      have hmul : ∑ r ∈ Finset.Icc 1 n₁, 2 * (r : ℝ) * probDownAt 0 r n₁ n₂ =
          2 * condExpDown 0 n₁ n₂ := by
        rw [hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hmul]
    rw [hL, hR] at hsum_lin
    linarith

/-- Closed form (`\label{eq:E_2}`) for `condExpDown 1` for all `n₁, n₂ : ℕ`:
$E_2 = (2 n_2 - N) \Pr[\downarrow_2] + (N - 1) \Pr[\downarrow_2^1]$. -/
theorem condExpDown_one_eq (n₁ n₂ : ℕ) :
    condExpDown 1 n₁ n₂ =
      (2 * (n₂ : ℝ) - (n₁ + n₂ : ℝ)) * probDown 1 n₁ n₂ +
        ((n₁ + n₂ : ℝ) - 1) * probDownAt 1 1 n₁ n₂ := by
  rw [condExpDown_one_eq_zero_swap, probDown_one_eq_zero_swap, probDownAt_one_eq_zero_swap,
    condExpDown_zero_eq n₂ n₁, add_comm (n₂ : ℝ) (n₁ : ℝ)]

/-- Equality of single-unhappy-attendee probabilities $\Pr[\downarrow_0^1] = \Pr[\downarrow_1^1]$
for positive stocks `0 < n₁`, `0 < n₂`. -/
theorem probDownAt_zero_one_eq_one_one {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    probDownAt 0 1 n₁ n₂ = probDownAt 1 1 n₁ n₂ := by
  rw [probDownAt_zero_eq hn₂ le_rfl hn₁, probDownAt_one_eq hn₁ le_rfl hn₂]
  have hsym : (n₁ + n₂ - 1 - 1).choose (n₁ - 1) = (n₁ + n₂ - 1 - 1).choose (n₂ - 1) :=
    Nat.choose_symm_of_eq_add (by omega : n₁ + n₂ - 1 - 1 = (n₁ - 1) + (n₂ - 1))
  rw [hsym]

/-- Main algebraic identity (`\label{eq:main-K-2}`) for `K = 2` with positive stocks `0 < n₁`,
`0 < n₂`: $\mathbb{E}[u(n_1, n_2)]$ equals
`(n₁ - n₂) * (Pr[↓_1] - Pr[↓_2]) + (N - 1) * choose (N - 2) (n₁ - 1) * (1 / 2) ^ (N - 2)`. -/
theorem expectedUnhappy_fin2_algebraic_eq {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    expectedUnhappy ![n₁, n₂] =
      ((n₁ : ℝ) - (n₂ : ℝ)) * (probDown 0 n₁ n₂ - probDown 1 n₁ n₂) +
        ((n₁ + n₂ : ℝ) - 1) *
          ((((n₁ + n₂) - 2).choose (n₁ - 1) : ℝ) * (1 / 2 : ℝ) ^ ((n₁ + n₂) - 2)) := by
  rw [expectedUnhappy_fin2_eq_condExpDown_add, condExpDown_zero_eq n₁ n₂,
    condExpDown_one_eq n₁ n₂, ← probDownAt_zero_one_eq_one_one hn₁ hn₂,
    probDownAt_zero_eq hn₂ le_rfl hn₁]
  have hsub : n₁ + n₂ - 1 - 1 = n₁ + n₂ - 2 := by omega
  have hpow : (1 / 2 : ℝ) ^ (n₁ + n₂ - 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n₁ + n₂ - 2) := by
    have hexp : n₁ + n₂ - 1 = (n₁ + n₂ - 2) + 1 := by omega
    rw [hexp, pow_succ']
  rw [hsub, hpow]
  ring

/-! ### First-step recurrence, sign claim, remainder maximization, and Theorem `K = 2` -/

/-- First-step recurrence for `probDown`: when `0 < n₁` and `0 < n₂`,
`probDown c n₁ n₂ = probDown c (n₁ - 1) n₂ / 2 + probDown c n₁ (n₂ - 1) / 2`. -/
theorem probDown_rec (c : Fin 2) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    probDown c n₁ n₂ = probDown c (n₁ - 1) n₂ / 2 + probDown c n₁ (n₂ - 1) / 2 := by
  let S : Set (ℕ → Fin 2 → ℕ) := {ω | unhappyColorEvent c ω}
  have hS : MeasurableSet S := measurableSet_unhappyColorEvent c
  have hcard : 1 < (assortmentSupport ![n₁, n₂]).card := by
    rw [assortmentSupport_fin2_pos hn₁ hn₂, Finset.card_fin]
    omega
  have hae : S =ᵐ[assortmentLaw ![n₁, n₂]]
      TauCeti.Probability.shift (Fin 2 → ℕ) ⁻¹' S := by
    filter_upwards [ae_validPath_assortmentLaw ![n₁, n₂]] with ω hω
    have hcard0 : 1 < (assortmentSupport (ω 0)).card := hω.1 ▸ hcard
    have hhc := happyCount_shift_of_one_lt_card hω hcard0
    have hstep := (hω.2 0).sum_add_one hcard0
    have hu : unhappyCount ω = unhappyCount (TauCeti.Probability.shift (Fin 2 → ℕ) ω) := by
      rw [unhappyCount_def, unhappyCount_def, hhc, ← hstep, Nat.add_comm _ 1,
        Nat.add_sub_add_left]
      simp only [shift_apply, zero_add]
    have hstock : ω (happyCount ω) c =
        (TauCeti.Probability.shift (Fin 2 → ℕ) ω)
          (happyCount (TauCeti.Probability.shift (Fin 2 → ℕ) ω)) c := by
      rw [hhc, shift_apply, Nat.add_comm]
    exact ⟨fun h ↦ ⟨hu ▸ h.1, hstock ▸ h.2⟩, fun h ↦ ⟨hu.symm ▸ h.1, hstock.symm ▸ h.2⟩⟩
  have hlaw_shift :
      (assortmentLaw ![n₁, n₂]).map (TauCeti.Probability.shift (Fin 2 → ℕ)) =
        (assortmentKernel 2 ![n₁, n₂]).bind (assortmentKernel 2).markovChainKernel := by
    have h1 : TauCeti.Probability.shift (Fin 2 → ℕ) =
        (TauCeti.Probability.shift (Fin 2 → ℕ))^[1] := (Function.iterate_one _).symm
    rw [h1, assortmentLaw_def, Measure.markovChainLaw_map_shift_iterate, pow_one,
      Measure.dirac_bind (assortmentKernel 2).measurable, Measure.markovChainLaw_eq_comp]
  have hmeas_val :
      ((assortmentLaw ![n₁, n₂]).map (TauCeti.Probability.shift (Fin 2 → ℕ))) S =
        (2 : ℝ≥0∞)⁻¹ * (assortmentLaw ![n₁ - 1, n₂] S + assortmentLaw ![n₁, n₂ - 1] S) := by
    rw [hlaw_shift, Measure.bind_apply hS (Kernel.aemeasurable _),
      assortmentKernel_apply_of_one_lt_card hcard,
      lintegral_map (Kernel.measurable_coe _ hS) (measurable_of_countable _),
      assortmentSupport_fin2_pos hn₁ hn₂, lintegral_countable']
    have hterm : ∀ i : Fin 2,
        (assortmentKernel 2).markovChainKernel
            (Function.update ![n₁, n₂] i (![n₁, n₂] i - 1)) S *
          (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) {i} =
          assortmentLaw (Function.update ![n₁, n₂] i (![n₁, n₂] i - 1)) S * (2 : ℝ≥0∞)⁻¹ := by
      intro i
      rw [Kernel.markovChainKernel_apply, ← assortmentLaw_def,
        Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i), Finset.card_fin,
        Nat.cast_ofNat]
    simp_rw [hterm, tsum_fintype, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, update_fin2_zero', update_fin2_one']
    ring
  rw [probDown_def, measureReal_congr hae, ← map_measureReal_apply measurable_shift hS,
    Measure.real, hmeas_val, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  norm_num [probDown_def, Measure.real]
  ring

private lemma probDown_one_le_zero_of_le :
    ∀ N n₁ n₂ : ℕ, n₁ + n₂ = N → n₂ ≤ n₁ → probDown 1 n₁ n₂ ≤ probDown 0 n₁ n₂ := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n₁ n₂ hsum hle
    rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · rw [probDown_one_right]
      exact probDown_nonneg 0 n₁ 0
    · have hn₁ : 0 < n₁ := lt_of_lt_of_le hn₂ hle
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · rw [probDown_one_eq_zero_swap]
      · have ih1 := ih (n₁ - 1 + n₂) (by omega) (n₁ - 1) n₂ rfl (by omega)
        have ih2 := ih (n₁ + (n₂ - 1)) (by omega) n₁ (n₂ - 1) rfl (by omega)
        rw [probDown_rec 0 hn₁ hn₂, probDown_rec 1 hn₁ hn₂]
        linarith

/-- Sign claim (`\label{claim:sign-probs}`): for all `n₁, n₂ : ℕ`,
$(n_1 - n_2)(\Pr[\downarrow_1] - \Pr[\downarrow_2]) \ge 0$. -/
theorem claim_sign_probs (n₁ n₂ : ℕ) :
    0 ≤ ((n₁ : ℝ) - (n₂ : ℝ)) * (probDown 0 n₁ n₂ - probDown 1 n₁ n₂) := by
  rcases le_or_gt n₂ n₁ with hle | hgt
  · have hprob := probDown_one_le_zero_of_le (n₁ + n₂) n₁ n₂ rfl hle
    have hdiff1 : (0 : ℝ) ≤ (n₁ : ℝ) - (n₂ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hle)
    have hdiff2 : 0 ≤ probDown 0 n₁ n₂ - probDown 1 n₁ n₂ := sub_nonneg.mpr hprob
    exact mul_nonneg hdiff1 hdiff2
  · have hprob := probDown_one_le_zero_of_le (n₂ + n₁) n₂ n₁ rfl hgt.le
    rw [probDown_one_eq_zero_swap n₂ n₁, ← probDown_one_eq_zero_swap n₁ n₂] at hprob
    have hdiff1 : (n₁ : ℝ) - (n₂ : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hgt.le)
    have hdiff2 : probDown 0 n₁ n₂ - probDown 1 n₁ n₂ ≤ 0 := sub_nonpos.mpr hprob
    exact mul_nonneg_of_nonpos_of_nonpos hdiff1 hdiff2

/-- Maximization of the second term in `\label{eq:main-K-2}` (`algebraic.tex` lines 109–116):
for positive stocks `0 < n₁`, `0 < n₂` summing to `2 * m`,
`(2 * m - 1) * (2 * m - 2).choose (n₁ - 1) * (1 / 2) ^ (2 * m - 2)` is maximized at
`(n₁, n₂) = (m, m)`. -/
theorem algebraic_second_term_le_half {m n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hsum : n₁ + n₂ = 2 * m) :
    ((2 * m : ℝ) - 1) * (((2 * m - 2).choose (n₁ - 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * m - 2)) ≤
      ((2 * m : ℝ) - 1) * (((2 * m - 2).choose (m - 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * m - 2)) := by
  have h2m : 2 ≤ 2 * m := (Nat.add_le_add hn₁ hn₂).trans_eq hsum
  have hmid : (2 * m - 2) / 2 = m - 1 := by omega
  have hchoose : (2 * m - 2).choose (n₁ - 1) ≤ (2 * m - 2).choose (m - 1) := by
    simpa [hmid] using Nat.choose_le_middle (n₁ - 1) (2 * m - 2)
  have hchooseR : (((2 * m - 2).choose (n₁ - 1) : ℕ) : ℝ) ≤
      (((2 * m - 2).choose (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast hchoose
  have hcoeff : 0 ≤ ((2 * m : ℝ) - 1) := by
    have h2mR : (2 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2m
    linarith
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ (2 * m - 2) := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hchooseR hpow) hcoeff

/-- Main theorem for two goodie types (`\label{thm:K-2}`): for an even total stock `N = n₁ + n₂`,
`expectedUnhappy ![N / 2, N / 2] ≤ expectedUnhappy ![n₁, n₂]`. -/
theorem thm_K_2 {N n₁ n₂ : ℕ} (hN : Even N) (hsum : n₁ + n₂ = N) :
    expectedUnhappy ![N / 2, N / 2] ≤ expectedUnhappy ![n₁, n₂] := by
  rcases hN with ⟨m, rfl⟩
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  exact expectedHappy_fin2_even_min_half (by omega : n₁ + n₂ = 2 * m)

/-! ### Sanity checks via `expectedUnhappy_fin2_algebraic_eq` -/

/-- Algebraic evaluation check for `![1, 1]`: `expectedUnhappy ![1, 1] = 1`. -/
theorem expectedUnhappy_one_one_algebraic : expectedUnhappy ![1, 1] = 1 := by
  rw [expectedUnhappy_fin2_algebraic_eq one_pos one_pos]
  norm_num

/-- Algebraic evaluation check matching `Model.expectedUnhappy_two_two`:
`expectedUnhappy ![2, 2] = 3 / 2`. -/
theorem expectedUnhappy_two_two_algebraic : expectedUnhappy ![2, 2] = 3 / 2 := by
  rw [expectedUnhappy_fin2_algebraic_eq (by omega) (by omega)]
  norm_num [Nat.choose]

end Papers.arxiv_2403_03330

end
