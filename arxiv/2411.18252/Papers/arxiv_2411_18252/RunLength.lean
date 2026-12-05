module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Target Tracking: Statistics
   of Successive Successful Target Detection in Automotive Radar Networks", arXiv:2411.18252
   (v1), https://arxiv.org/abs/2411.18252. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Successive Detection Run-Length Statistics and De Moivre's Conditional CCDF
(`arXiv:2411.18252`)

Combinatorial and probabilistic theory of consecutive target detection runs in a $T$-slot radar
access block from Section II-D, Section III, and Appendix D of Gourab Ghatak, *Target Tracking:
Statistics of Successive Successful Target Detection in Automotive Radar Networks*
(`arXiv:2411.18252v1`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without external megatheorem axioms or unproven conjecture hypotheses.

1. **Finite-slot detection sequences, consecutive bursts, and target tracking**:
   Over `Fin T → Bool`, we define contiguous bursts `hasBurstAt`, maximum run length `maxRunLength`
   ($L \in [0, T]$), target tracking `IsTargetTracked` ($L \ge \nu$), overlapping burst count
   `overlappingBurstCount`, initial run length `initialRunLength`, and Bernoulli slot probabilities
   `slotConfigProb` / `slotEventProb`, proving $\mathbb{P}(E_{[t, t + \nu)}) = p^\nu$, the
   positive correlation and conditional intersection identities for overlapping length-$4$ bursts,
   and the finite tail-sum expectation identity `expected_nat_eq_sum_tail`.
2. **De Moivre's conditional CCDF of the tracking length**:
   We define `deMoivreCCDF` ($F_L(\nu)$) and `deMoivreCoeff` ($c(n)$), prove the generating-function
   algebraic reduction and order-$(\nu + 1)$ recursion, establish the matching recursion for
   $\mathbb{P}(L_T < \nu)$, and prove `slotEventProb T p {ω | IsTargetTracked ω ν} =
   deMoivreCCDF T ν p`, along with boundary evaluations and monotonicity in $T$ and $\nu$.

## Main declarations

- `Papers.arxiv_2411_18252.hasBurstAt`, `Papers.arxiv_2411_18252.maxRunLength`,
  `Papers.arxiv_2411_18252.IsTargetTracked`, `Papers.arxiv_2411_18252.overlappingBurstCount`,
  `Papers.arxiv_2411_18252.initialRunLength`, `Papers.arxiv_2411_18252.slotConfigProb`,
  `Papers.arxiv_2411_18252.slotEventProb`,
  `Papers.arxiv_2411_18252.slotEventProb_hasBurstAt`,
  `Papers.arxiv_2411_18252.slotEventProb_overlapping_burst_four_inter`,
  `Papers.arxiv_2411_18252.slotEventProb_overlapping_burst_four_ne_mul`,
  `Papers.arxiv_2411_18252.slotEventProb_overlapping_burst_four_inter_all_fail_zero`,
  `Papers.arxiv_2411_18252.slotEventProb_overlapping_burst_four_inter_compl`,
  `Papers.arxiv_2411_18252.expected_nat_eq_sum_tail`.
- `Papers.arxiv_2411_18252.deMoivreCCDF`, `Papers.arxiv_2411_18252.deMoivreCoeff`,
  `Papers.arxiv_2411_18252.one_sub_deMoivreCoeff_sub_eq_deMoivreCCDF`,
  `Papers.arxiv_2411_18252.deMoivreCoeff_succ_eq`,
  `Papers.arxiv_2411_18252.slotEventProb_maxRunLength_lt_succ`,
  `Papers.arxiv_2411_18252.slotEventProb_isTargetTracked_eq_deMoivreCCDF`.

## Source correspondence

- Section II-D, Definition 3 (`\label{def:track}`, `main.tex`,
  lines 270–278): `maxRunLength`, `IsTargetTracked`, `isTargetTracked_iff_exists_hasBurstAt`,
  `hasBurstAt`, `slotEventProb_hasBurstAt`, `slotEventProb_overlapping_burst_four_inter`,
  `slotEventProb_overlapping_burst_four_ne_mul`,
  `slotEventProb_overlapping_burst_four_inter_all_fail_zero`,
  `slotEventProb_overlapping_burst_four_inter_compl`.
- Section III, Theorem 1 (`\label{theo:demoivre}`, Eq. `\label{eq:CCDF_Restless}`, lines 323–329) &
  Appendix D (`\label{app:demoivre}`, lines 663–693): `deMoivreCCDF`, `deMoivreCoeff`,
  `one_sub_deMoivreCoeff_sub_eq_deMoivreCCDF`, `slotEventProb_isTargetTracked_eq_deMoivreCCDF`.

## Formalization Notes

- In Section II-D (`main.tex:278`, `arXiv:2411.18252v1`), the
  discussion defines $\bar{E}_{[1,4]}$ as the complement of $E_{[1,4]}$, writes
  $\mathbb{P}(E_{[2,5]} \mid \bar{E}_{[1,4]}) = 0 \neq \mathbb{P}(E_{[2,5]})$, and explains this
  as "given that the first four slots have failed." We formalize both the all-fail first-four-slots
  intersection (`slotEventProb_overlapping_burst_four_inter_all_fail_zero`, probability $0$) and
  the literal complement intersection (`slotEventProb_overlapping_burst_four_inter_compl`,
  probability $(1 - p) p^4$), both of which illustrate the non-independence proven in
  `slotEventProb_overlapping_burst_four_ne_mul`.
-/

public section

namespace Papers.arxiv_2411_18252

open scoped BigOperators

/-! ### Section 1: Consecutive Run Length, Target Tracking, and Bernoulli Slot Probability -/

/-- A $T$-slot detection sequence `ω : Fin T → Bool` has a contiguous burst of `ν` successful
detections starting at slot `t` ($E_{[t, t + \nu - 1]}$ in 0-indexed slot coordinates) if
$t + \nu \le T$ and every slot index $i \in [t, t + \nu)$ satisfies `ω i = true`. -/
def hasBurstAt (T : ℕ) (ω : Fin T → Bool) (t ν : ℕ) : Prop :=
  t + ν ≤ T ∧ ∀ i : Fin T, t ≤ i.1 → i.1 < t + ν → ω i = true

theorem hasBurstAt_def (T : ℕ) (ω : Fin T → Bool) (t ν : ℕ) :
    hasBurstAt T ω t ν = (t + ν ≤ T ∧ ∀ i : Fin T, t ≤ i.1 → i.1 < t + ν → ω i = true) := by
  unfold hasBurstAt; rfl

@[simp, grind =]
theorem hasBurstAt_iff (T : ℕ) (ω : Fin T → Bool) (t ν : ℕ) :
    hasBurstAt T ω t ν ↔ t + ν ≤ T ∧ ∀ i : Fin T, t ≤ i.1 → i.1 < t + ν → ω i = true := Iff.rfl

/-- Decidability of a contiguous detection burst `hasBurstAt T ω t ν`. -/
instance instDecidableHasBurstAt (T : ℕ) (ω : Fin T → Bool) (t ν : ℕ) :
    Decidable (hasBurstAt T ω t ν) :=
  inferInstanceAs (Decidable (t + ν ≤ T ∧ ∀ i : Fin T, t ≤ i.1 → i.1 < t + ν → ω i = true))

theorem hasBurstAt_zero {T : ℕ} (ω : Fin T → Bool) {t : ℕ} (ht : t ≤ T) :
    hasBurstAt T ω t 0 := ⟨by omega, fun _ hi₁ hi₂ ↦ by omega⟩

theorem hasBurstAt_add_le {T : ℕ} {ω : Fin T → Bool} {t ν : ℕ} (h : hasBurstAt T ω t ν) :
    t + ν ≤ T := h.1

theorem hasBurstAt_le {T : ℕ} {ω : Fin T → Bool} {t ν : ℕ} (h : hasBurstAt T ω t ν) :
    ν ≤ T := by have := h.1; omega

theorem hasBurstAt_of_le {T : ℕ} {ω : Fin T → Bool} {t ν₁ ν₂ : ℕ}
    (h : hasBurstAt T ω t ν₂) (hle : ν₁ ≤ ν₂) : hasBurstAt T ω t ν₁ :=
  ⟨by have := h.1; omega, fun i hi₁ hi₂ ↦ h.2 i hi₁ (by omega)⟩

/-- The maximum consecutive success run length $L(\omega) \in \{0, \dots, T\}$ of a $T$-slot
detection outcome sequence `ω : Fin T → Bool`, defined as the greatest $l \le T$ for which `ω`
contains a contiguous burst of length $l$. -/
def maxRunLength {T : ℕ} (ω : Fin T → Bool) : ℕ :=
  ({l ∈ Finset.range (T + 1) | ∃ t ∈ Finset.range (T + 1), hasBurstAt T ω t l}).sup id

theorem maxRunLength_def {T : ℕ} (ω : Fin T → Bool) :
    maxRunLength ω =
      ({l ∈ Finset.range (T + 1) |
        ∃ t ∈ Finset.range (T + 1), hasBurstAt T ω t l}).sup id := by
  unfold maxRunLength; rfl

/-- The maximum run length $L(\omega)$ in a $T$-slot block never exceeds $T$. -/
theorem maxRunLength_le {T : ℕ} (ω : Fin T → Bool) : maxRunLength ω ≤ T := by
  rw [maxRunLength_def]
  refine Finset.sup_le (fun l hl ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_range] at hl; exact Nat.lt_succ_iff.mp hl.1

/-- The maximum consecutive run length $L(\omega)$ is at least $\nu$ if and only if there exists a
starting slot $t$ with a contiguous length-$\nu$ burst `hasBurstAt T ω t ν`. -/
@[simp, grind =]
theorem le_maxRunLength_iff {T : ℕ} (ω : Fin T → Bool) (ν : ℕ) :
    ν ≤ maxRunLength ω ↔ ∃ t, hasBurstAt T ω t ν := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos ν with rfl | hν
    · exact ⟨0, hasBurstAt_zero ω (Nat.zero_le T)⟩
    · rw [maxRunLength_def, Finset.le_sup_iff hν] at h
      rcases h with ⟨l, hl, hνl⟩
      rcases (Finset.mem_filter.mp hl).2 with ⟨t, -, hburst⟩
      exact ⟨t, hasBurstAt_of_le hburst hνl⟩
  · rintro ⟨t, hburst⟩
    rw [maxRunLength_def]
    have ht : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by have := hburst.1; omega)
    have hν : ν ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by have := hburst.1; omega)
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hν, t, ht, hburst⟩)

theorem maxRunLength_lt_iff {T : ℕ} (ω : Fin T → Bool) (ν : ℕ) :
    maxRunLength ω < ν ↔ ∀ t, ¬hasBurstAt T ω t ν := by
  rw [← not_le, le_maxRunLength_iff, not_exists]

@[simp]
theorem maxRunLength_eq_zero_iff {T : ℕ} (ω : Fin T → Bool) :
    maxRunLength ω = 0 ↔ ∀ i : Fin T, ω i = false := by
  rw [show (maxRunLength ω = 0) ↔ maxRunLength ω < 1 by omega, maxRunLength_lt_iff]
  constructor
  · intro h i
    have hi : ¬hasBurstAt T ω i.1 1 := h i.1
    rw [hasBurstAt_iff, not_and] at hi
    have hi' := hi (by omega); push Not at hi'
    rcases hi' with ⟨j, hj₁, hj₂, hj₃⟩
    have hij : j = i := Fin.ext (by omega)
    subst hij; exact Bool.eq_false_iff.mpr hj₃
  · rintro h t ⟨ht, hburst⟩
    let i₀ : Fin T := ⟨t, by omega⟩
    have htrue : ω i₀ = true := hburst i₀ (le_refl t) (Nat.lt_add_one t)
    have hfalse : ω i₀ = false := h i₀
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse

/-- Target tracking predicate for reliability parameter $\nu$: a target is successfully tracked in a
$T$-slot block if the ego radar achieves at least $\nu$ consecutive successful slot detections,
i.e., $L(\omega) \ge \nu$. -/
def IsTargetTracked {T : ℕ} (ω : Fin T → Bool) (ν : ℕ) : Prop := ν ≤ maxRunLength ω

theorem isTargetTracked_def {T : ℕ} (ω : Fin T → Bool) (ν : ℕ) :
    IsTargetTracked ω ν = (ν ≤ maxRunLength ω) := by
  unfold IsTargetTracked; rfl

@[simp, grind =]
theorem isTargetTracked_iff {T : ℕ} (ω : Fin T → Bool) (ν : ℕ) :
    IsTargetTracked ω ν ↔ ν ≤ maxRunLength ω := Iff.rfl

/-- Target tracking with reliability parameter $\nu$ holds if and only if some contiguous window of
$\nu$ slots is completely successful. -/
theorem isTargetTracked_iff_exists_hasBurstAt {T : ℕ} (ω : Fin T → Bool) (ν : ℕ) :
    IsTargetTracked ω ν ↔ ∃ t, hasBurstAt T ω t ν := le_maxRunLength_iff ω ν

/-- Decidability of `IsTargetTracked ω ν`. -/
instance instDecidableIsTargetTracked {T : ℕ} (ω : Fin T → Bool) (ν : ℕ) :
    Decidable (IsTargetTracked ω ν) := inferInstanceAs (Decidable (ν ≤ maxRunLength ω))

/-- The number of (possibly overlapping) contiguous bursts of length $\nu$ in a $T$-slot detection
outcome sequence `ω : Fin T → Bool`. -/
def overlappingBurstCount {T : ℕ} (ω : Fin T → Bool) (ν : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (T + 1 - ν), if hasBurstAt T ω t ν then 1 else 0

theorem overlappingBurstCount_def {T : ℕ} (ω : Fin T → Bool) (ν : ℕ) :
    overlappingBurstCount ω ν =
      ∑ t ∈ Finset.range (T + 1 - ν), if hasBurstAt T ω t ν then 1 else 0 := by
  unfold overlappingBurstCount; rfl

/-- The initial consecutive success run length of `ω : Fin T → Bool` starting at slot $0$, i.e., the
greatest $l \le T$ such that the first $l$ slots are all successful. -/
def initialRunLength {T : ℕ} (ω : Fin T → Bool) : ℕ :=
  ({l ∈ Finset.range (T + 1) | hasBurstAt T ω 0 l}).sup id

theorem initialRunLength_def {T : ℕ} (ω : Fin T → Bool) :
    initialRunLength ω = ({l ∈ Finset.range (T + 1) | hasBurstAt T ω 0 l}).sup id := by
  unfold initialRunLength; rfl

/-- The initial run length from slot $0$ never exceeds $T$. -/
theorem initialRunLength_le {T : ℕ} (ω : Fin T → Bool) : initialRunLength ω ≤ T := by
  rw [initialRunLength_def]
  refine Finset.sup_le (fun l hl ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_range] at hl
  exact Nat.lt_succ_iff.mp hl.1

@[simp, grind =]
theorem le_initialRunLength_iff {T : ℕ} (ω : Fin T → Bool) (ν : ℕ) :
    ν ≤ initialRunLength ω ↔ hasBurstAt T ω 0 ν := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos ν with rfl | hν
    · exact hasBurstAt_zero ω (Nat.zero_le T)
    · rw [initialRunLength_def, Finset.le_sup_iff hν] at h
      rcases h with ⟨l, hl, hνl⟩
      exact hasBurstAt_of_le (Finset.mem_filter.mp hl).2 hνl
  · intro hburst
    rw [initialRunLength_def]
    have hν : ν ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by have := hburst.1; omega)
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hν, hburst⟩)

/-- The initial consecutive success run length from slot $0$ is bounded above by the maximum
consecutive run length across the entire $T$-slot block. -/
theorem initialRunLength_le_maxRunLength {T : ℕ} (ω : Fin T → Bool) :
    initialRunLength ω ≤ maxRunLength ω := by
  rw [le_maxRunLength_iff]
  exact ⟨0, (le_initialRunLength_iff ω (initialRunLength ω)).mp (le_refl _)⟩

/-- The i.i.d. Bernoulli configuration weight
$\prod_{i=0}^{T-1} p^{\omega_i} (1 - p)^{1 - \omega_i}$ of a $T$-slot detection outcome sequence
`ω : Fin T → Bool` with per-slot detection probability `p`. -/
def slotConfigProb {T : ℕ} (p : ℝ) (ω : Fin T → Bool) : ℝ :=
  ∏ i : Fin T, if ω i then p else 1 - p

theorem slotConfigProb_def {T : ℕ} (p : ℝ) (ω : Fin T → Bool) :
    slotConfigProb p ω = ∏ i : Fin T, if ω i then p else 1 - p := by
  unfold slotConfigProb; rfl

@[simp, grind =]
theorem slotConfigProb_apply {T : ℕ} (p : ℝ) (ω : Fin T → Bool) :
    slotConfigProb p ω = ∏ i : Fin T, if ω i then p else 1 - p := by
  unfold slotConfigProb; rfl

/-- The i.i.d. Bernoulli probability of an event `E : Set (Fin T → Bool)` on a $T$-slot block with
per-slot detection probability `p`. -/
noncomputable def slotEventProb (T : ℕ) (p : ℝ) (E : Set (Fin T → Bool)) : ℝ :=
  by classical exact ∑ ω : Fin T → Bool, if ω ∈ E then slotConfigProb p ω else 0

theorem slotEventProb_def (T : ℕ) (p : ℝ) (E : Set (Fin T → Bool)) [DecidablePred (· ∈ E)] :
    slotEventProb T p E = ∑ ω : Fin T → Bool, if ω ∈ E then slotConfigProb p ω else 0 := by
  unfold slotEventProb; refine Finset.sum_congr rfl (fun ω _ ↦ ?_); split_ifs <;> rfl

/-- For $p \in [0, 1]$, every $T$-slot configuration probability is nonnegative. -/
theorem slotConfigProb_nonneg {T : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (ω : Fin T → Bool) : 0 ≤ slotConfigProb p ω := by
  rw [slotConfigProb_def]; refine Finset.prod_nonneg (fun i _ ↦ ?_); split_ifs <;> linarith

/-- For $p \in [0, 1]$, every $T$-slot event probability is nonnegative. -/
theorem slotEventProb_nonneg {T : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (E : Set (Fin T → Bool)) : 0 ≤ slotEventProb T p E := by
  classical
  rw [slotEventProb_def]
  refine Finset.sum_nonneg (fun ω _ ↦ ?_)
  split_ifs
  · exact slotConfigProb_nonneg hp₀ hp₁ ω
  · exact le_refl 0

/-- Monotonicity of `slotEventProb` with respect to event inclusion for $p \in [0, 1]$. -/
theorem slotEventProb_mono {T : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {E₁ E₂ : Set (Fin T → Bool)} (h : E₁ ⊆ E₂) :
    slotEventProb T p E₁ ≤ slotEventProb T p E₂ := by
  classical
  rw [slotEventProb_def, slotEventProb_def]
  refine Finset.sum_le_sum (fun ω _ ↦ ?_)
  by_cases h₁ : ω ∈ E₁
  · have h₂ : ω ∈ E₂ := h h₁
    simp only [h₁, h₂, ↓reduceIte, le_refl]
  · by_cases h₂ : ω ∈ E₂
    · simp only [h₁, h₂, ↓reduceIte]
      exact slotConfigProb_nonneg hp₀ hp₁ ω
    · simp only [h₁, h₂, ↓reduceIte, le_refl]

/-- The configuration probabilities `slotConfigProb p ω` sum to $1$ over all
$\omega \in \{0,1\}^T$. -/
theorem sum_slotConfigProb (T : ℕ) (p : ℝ) :
    ∑ ω : Fin T → Bool, slotConfigProb p ω = 1 := by
  calc
    ∑ ω : Fin T → Bool, slotConfigProb p ω
        = ∏ i : Fin T, ∑ b : Bool, (if b then p else 1 - p) := by
          simpa [slotConfigProb_def] using
            (Fintype.prod_sum (fun (_ : Fin T) (b : Bool) ↦ if b then p else 1 - p)).symm
    _ = ∏ _i : Fin T, (1 : ℝ) := Finset.prod_congr rfl (fun _ _ ↦ by simp)
    _ = 1 := Finset.prod_const_one

@[simp]
theorem slotEventProb_univ (T : ℕ) (p : ℝ) : slotEventProb T p Set.univ = 1 := by
  classical
  rw [slotEventProb_def]
  simp only [Set.mem_univ, ↓reduceIte]
  exact sum_slotConfigProb T p

@[simp]
theorem slotEventProb_empty (T : ℕ) (p : ℝ) : slotEventProb T p ∅ = 0 := by
  classical rw [slotEventProb_def]; simp

/-- Complement rule for `slotEventProb`: $\mathbb{P}(E^{\mathrm{c}}) = 1 - \mathbb{P}(E)$. -/
theorem slotEventProb_compl (T : ℕ) (p : ℝ) (E : Set (Fin T → Bool)) :
    slotEventProb T p Eᶜ = 1 - slotEventProb T p E := by
  classical
  rw [slotEventProb_def, slotEventProb_def]
  have hsum :
      (∑ ω : Fin T → Bool, if ω ∈ Eᶜ then slotConfigProb p ω else 0) +
        (∑ ω : Fin T → Bool, if ω ∈ E then slotConfigProb p ω else 0) =
      ∑ ω : Fin T → Bool, slotConfigProb p ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ω _ ↦ ?_)
    by_cases h : ω ∈ E
    · simp only [Set.mem_compl_iff, h, not_true_eq_false, ↓reduceIte, zero_add]
    · simp only [Set.mem_compl_iff, h, not_false_eq_true, ↓reduceIte, add_zero]
  rw [sum_slotConfigProb] at hsum; linarith

private lemma card_fin_window (T t ν : ℕ) (h : t + ν ≤ T) :
    ({i : Fin T | t ≤ i.1 ∧ i.1 < t + ν} : Finset (Fin T)).card = ν := by
  let f : Fin ν ↪ Fin T :=
    ⟨fun j ↦ ⟨t + j.1, by omega⟩, fun j₁ j₂ hj ↦ by
      apply Fin.ext; have : t + j₁.1 = t + j₂.1 := congrArg Fin.val hj; omega⟩
  have hmap : ({i : Fin T | t ≤ i.1 ∧ i.1 < t + ν} : Finset (Fin T)) = Finset.univ.map f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hi₁, hi₂⟩
      exact ⟨⟨i.1 - t, by omega⟩, Fin.ext (by change t + (i.1 - t) = i.1; omega)⟩
    · rintro ⟨j, rfl⟩; have hfj : (f j).1 = t + j.1 := rfl; omega
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- The probability of a contiguous burst of length $\nu$ starting at slot $t$ (with
$t + \nu \le T$) equals $p^\nu$. -/
theorem slotEventProb_hasBurstAt {T t ν : ℕ} (p : ℝ) (h : t + ν ≤ T) :
    slotEventProb T p {ω | hasBurstAt T ω t ν} = p ^ ν := by
  classical
  rw [slotEventProb_def]
  have hpoint :
      ∀ ω : Fin T → Bool,
        (if ω ∈ {ω | hasBurstAt T ω t ν} then slotConfigProb p ω else 0) =
          ∏ i : Fin T,
            if t ≤ i.1 ∧ i.1 < t + ν then (if ω i then p else 0)
            else (if ω i then p else 1 - p) := by
    intro ω
    by_cases hburst : hasBurstAt T ω t ν
    · have hmem : ω ∈ {ω | hasBurstAt T ω t ν} := hburst
      simp only [hmem, ↓reduceIte, slotConfigProb_def]
      refine Finset.prod_congr rfl (fun i _ ↦ ?_)
      by_cases hi : t ≤ i.1 ∧ i.1 < t + ν
      · simp [hi, hburst.2 i hi.1 hi.2]
      · simp [hi]
    · have hmem : ω ∉ {ω | hasBurstAt T ω t ν} := hburst
      simp only [hmem, ↓reduceIte]
      rw [hasBurstAt_iff, not_and] at hburst
      have hex := hburst h; push Not at hex
      rcases hex with ⟨i₀, hi₁, hi₂, hω₀⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      have hi₀ : t ≤ i₀.1 ∧ i₀.1 < t + ν := ⟨hi₁, hi₂⟩
      simp [hi₀, Bool.eq_false_iff.mpr hω₀]
  calc
    (∑ ω : Fin T → Bool, if ω ∈ {ω | hasBurstAt T ω t ν} then slotConfigProb p ω else 0)
        = ∑ ω : Fin T → Bool, ∏ i : Fin T,
            (if t ≤ i.1 ∧ i.1 < t + ν then (if ω i then p else 0)
             else (if ω i then p else 1 - p)) :=
          Finset.sum_congr rfl (fun ω _ ↦ hpoint ω)
    _ = ∏ i : Fin T, ∑ b : Bool,
          (if t ≤ i.1 ∧ i.1 < t + ν then (if b then p else 0)
           else (if b then p else 1 - p)) := by
          simpa using
            (Fintype.prod_sum (fun (i : Fin T) (b : Bool) ↦
              if t ≤ i.1 ∧ i.1 < t + ν then (if b then p else 0)
              else (if b then p else 1 - p))).symm
    _ = ∏ i : Fin T, (if t ≤ i.1 ∧ i.1 < t + ν then p else 1) := by
          refine Finset.prod_congr rfl (fun i _ ↦ ?_)
          by_cases hi : t ≤ i.1 ∧ i.1 < t + ν <;> simp [hi]
    _ = p ^ ν := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            card_fin_window T t ν h]

/-- If any slot $i$ in the common overlap $\{1, 2, 3\}$ of the two length-$4$ windows $[0, 4)$ and
$[1, 5)$ fails (`ω i = false`), then both burst events $E_{[0, 4)}$ and $E_{[1, 5)}$ fail. -/
theorem not_hasBurstAt_four_of_common_slot_false {T : ℕ} (ω : Fin T → Bool) (i : Fin T)
    (hi₁ : 1 ≤ i.1) (hi₂ : i.1 < 4) (hfail : ω i = false) :
    ¬hasBurstAt T ω 0 4 ∧ ¬hasBurstAt T ω 1 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htrue := h.2 i (by omega) (by omega); rw [htrue] at hfail; exact Bool.noConfusion hfail
  · have htrue := h.2 i hi₁ (by omega); rw [htrue] at hfail; exact Bool.noConfusion hfail

/-- For $T \ge 5$, the intersection of the overlapping length-$4$ burst events $E_{[0, 4)}$ and
$E_{[1, 5)}$ is the contiguous length-$5$ burst event $E_{[0, 5)}$. -/
theorem hasBurstAt_zero_four_and_one_four_iff {T : ℕ} (ω : Fin T → Bool) (hT : 5 ≤ T) :
    (hasBurstAt T ω 0 4 ∧ hasBurstAt T ω 1 4) ↔ hasBurstAt T ω 0 5 := by
  refine ⟨fun ⟨h₀, h₁⟩ ↦ ⟨by omega, fun i _ hi₂ ↦ ?_⟩,
    fun h ↦ ⟨⟨by omega, fun i hi₁ hi₂ ↦ h.2 i hi₁ (by omega)⟩,
      ⟨by omega, fun i hi₁ hi₂ ↦ h.2 i (by omega) (by omega)⟩⟩⟩
  by_cases hi : i.1 < 4
  · exact h₀.2 i (by omega) (by omega)
  · exact h₁.2 i (by omega) (by omega)

/-- For $T \ge 5$, the joint probability of the overlapping length-$4$ bursts $E_{[0, 4)}$ and
$E_{[1, 5)}$ equals $p^5$. -/
theorem slotEventProb_overlapping_burst_four_inter {T : ℕ} (p : ℝ) (hT : 5 ≤ T) :
    slotEventProb T p {ω | hasBurstAt T ω 0 4 ∧ hasBurstAt T ω 1 4} = p ^ 5 := by
  have hset :
      {ω : Fin T → Bool | hasBurstAt T ω 0 4 ∧ hasBurstAt T ω 1 4} =
        {ω : Fin T → Bool | hasBurstAt T ω 0 5} := by
    ext ω; exact hasBurstAt_zero_four_and_one_four_iff ω hT
  rw [hset]; exact slotEventProb_hasBurstAt p (by omega)

/-- For $T \ge 5$ and $p \in (0, 1)$, the overlapping length-$4$ burst events $E_{[0, 4)}$ and
$E_{[1, 5)}$ are strictly positively correlated and therefore not independent:
$\mathbb{P}(E_{[0, 4)} \cap E_{[1, 5)}) = p^5 \ne p^4 \cdot p^4 =
\mathbb{P}(E_{[0, 4)}) \mathbb{P}(E_{[1, 5)})$. -/
theorem slotEventProb_overlapping_burst_four_ne_mul {T : ℕ} {p : ℝ} (hT : 5 ≤ T)
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    slotEventProb T p {ω | hasBurstAt T ω 0 4 ∧ hasBurstAt T ω 1 4} ≠
      slotEventProb T p {ω | hasBurstAt T ω 0 4} *
        slotEventProb T p {ω | hasBurstAt T ω 1 4} := by
  rw [slotEventProb_overlapping_burst_four_inter p hT,
    slotEventProb_hasBurstAt p (by omega : 0 + 4 ≤ T),
    slotEventProb_hasBurstAt p (by omega : 1 + 4 ≤ T)]
  intro h
  have hp5 : 0 < p ^ 5 := pow_pos hp₀ 5
  have hsub : p ^ 5 * (1 - p ^ 3) = 0 := by
    calc p ^ 5 * (1 - p ^ 3) = p ^ 5 - p ^ 4 * p ^ 4 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hsub with h0 | h1
  · linarith
  · have hp3 : p ^ 3 < 1 := pow_lt_one₀ hp₀.le hp₁ (by omega)
    linarith

/-- For $T \ge 5$, if all first four slots fail (`ω i = false` for `i.1 < 4`), then the event
that slots $1$ through $4$ form a contiguous length-$4$ burst is impossible and has probability
$0$. -/
theorem slotEventProb_overlapping_burst_four_inter_all_fail_zero {T : ℕ} (p : ℝ)
    (hT : 5 ≤ T) :
    slotEventProb T p
      {ω | (∀ i : Fin T, i.1 < 4 → ω i = false) ∧ hasBurstAt T ω 1 4} = 0 := by
  have hempty :
      {ω : Fin T → Bool | (∀ i : Fin T, i.1 < 4 → ω i = false) ∧ hasBurstAt T ω 1 4} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hfail hburst
    let i₁ : Fin T := ⟨1, by omega⟩
    have hi₁ : i₁.1 = 1 := rfl
    have hlt4 : i₁.1 < 4 := by omega
    have hge1 : 1 ≤ i₁.1 := by omega
    have hlt5 : i₁.1 < 1 + 4 := by omega
    have hfalse : ω i₁ = false := hfail i₁ hlt4
    have htrue : ω i₁ = true := hburst.2 i₁ hge1 hlt5
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  rw [hempty, slotEventProb_empty]

/-- For $T \ge 5$, the joint probability of the complement event $\neg E_{[0, 4)}$ and the
overlapping length-$4$ burst $E_{[1, 5)}$ equals $(1 - p) p^4$. -/
theorem slotEventProb_overlapping_burst_four_inter_compl {T : ℕ} (p : ℝ) (hT : 5 ≤ T) :
    slotEventProb T p {ω | ¬hasBurstAt T ω 0 4 ∧ hasBurstAt T ω 1 4} = (1 - p) * p ^ 4 := by
  classical
  have hsum :
      slotEventProb T p {ω | ¬hasBurstAt T ω 0 4 ∧ hasBurstAt T ω 1 4} +
        slotEventProb T p {ω | hasBurstAt T ω 0 4 ∧ hasBurstAt T ω 1 4} =
      slotEventProb T p {ω | hasBurstAt T ω 1 4} := by
    rw [slotEventProb_def, slotEventProb_def, slotEventProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ω _ ↦ ?_)
    by_cases h0 : hasBurstAt T ω 0 4 <;> by_cases h1 : hasBurstAt T ω 1 4 <;>
      simp only [Set.mem_ofPred_eq, h0, h1, not_true_eq_false, not_false_eq_true,
        and_true, and_false, ↓reduceIte, zero_add, add_zero]
  rw [slotEventProb_overlapping_burst_four_inter p hT,
    slotEventProb_hasBurstAt p (by omega : 1 + 4 ≤ T)] at hsum
  linarith

private lemma nat_cast_eq_sum_Icc_indicator {T n : ℕ} (hn : n ≤ T) :
    (n : ℝ) = ∑ ν ∈ Finset.Icc 1 T, if ν ≤ n then (1 : ℝ) else 0 := by
  have hfilt : ({ν ∈ Finset.Icc 1 T | ν ≤ n} : Finset ℕ) = Finset.Icc 1 n := by
    ext ν; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [Finset.sum_boole, hfilt, Nat.card_Icc, Nat.add_sub_cancel]

/-- Tail-sum expectation formula for any $\mathbb{N}$-valued statistic `f` bounded by $T$ under the
i.i.d. Bernoulli slot probability `slotConfigProb`. -/
theorem expected_nat_eq_sum_tail {T : ℕ} (p : ℝ) (f : (Fin T → Bool) → ℕ)
    (hf : ∀ ω, f ω ≤ T) :
    (∑ ω : Fin T → Bool, slotConfigProb p ω * (f ω : ℝ)) =
      ∑ ν ∈ Finset.Icc 1 T, slotEventProb T p {ω | ν ≤ f ω} := by
  classical
  have hpoint :
      ∀ ω : Fin T → Bool,
        slotConfigProb p ω * (f ω : ℝ) =
          ∑ ν ∈ Finset.Icc 1 T, if ν ≤ f ω then slotConfigProb p ω else 0 := by
    intro ω; rw [nat_cast_eq_sum_Icc_indicator (hf ω), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ν _ ↦ ?_)
    by_cases h : ν ≤ f ω
    · simp only [h, ↓reduceIte, mul_one]
    · simp only [h, ↓reduceIte, mul_zero]
  calc
    (∑ ω : Fin T → Bool, slotConfigProb p ω * (f ω : ℝ))
        = ∑ ω : Fin T → Bool, ∑ ν ∈ Finset.Icc 1 T,
            (if ν ≤ f ω then slotConfigProb p ω else 0) :=
          Finset.sum_congr rfl (fun ω _ ↦ hpoint ω)
    _ = ∑ ν ∈ Finset.Icc 1 T, ∑ ω : Fin T → Bool,
          (if ν ≤ f ω then slotConfigProb p ω else 0) := Finset.sum_comm
    _ = ∑ ν ∈ Finset.Icc 1 T, slotEventProb T p {ω | ν ≤ f ω} :=
          Finset.sum_congr rfl (fun ν _ ↦ by rw [slotEventProb_def]; rfl)

/-! ### Section 2: De Moivre's Conditional CCDF of Tracking Length -/

/-- De Moivre's conditional complementary cumulative distribution function $F_L(\nu)$ of the
maximum consecutive success run length $L$ in a $T$-slot block with per-slot detection probability
`p`. -/
noncomputable def deMoivreCCDF (T ν : ℕ) (p : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 ((T + 1) / (ν + 1)),
    (-1 : ℝ) ^ (l + 1) *
      (p + ((T - l * ν + 1 : ℕ) : ℝ) / (l : ℝ) * (1 - p)) *
      (Nat.choose (T - l * ν) (l - 1) : ℝ) *
      p ^ (l * ν) * (1 - p) ^ (l - 1)

theorem deMoivreCCDF_def (T ν : ℕ) (p : ℝ) :
    deMoivreCCDF T ν p =
      ∑ l ∈ Finset.Icc 1 ((T + 1) / (ν + 1)),
        (-1 : ℝ) ^ (l + 1) *
          (p + ((T - l * ν + 1 : ℕ) : ℝ) / (l : ℝ) * (1 - p)) *
          (Nat.choose (T - l * ν) (l - 1) : ℝ) *
          p ^ (l * ν) * (1 - p) ^ (l - 1) := by
  unfold deMoivreCCDF; rfl

/-- The generating-function coefficient
$c(n) = \sum_{j=0}^{\lfloor n/m \rfloor} (-1)^j \binom{n - jm}{j} (p^m (1 - p))^j$ from the
generating-function expansion of the run-length distribution. -/
noncomputable def deMoivreCoeff (n m : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n / m + 1),
    (-1 : ℝ) ^ j * (Nat.choose (n - j * m) j : ℝ) * (p ^ m * (1 - p)) ^ j

theorem deMoivreCoeff_def (n m : ℕ) (p : ℝ) :
    deMoivreCoeff n m p =
      ∑ j ∈ Finset.range (n / m + 1),
        (-1 : ℝ) ^ j * (Nat.choose (n - j * m) j : ℝ) * (p ^ m * (1 - p)) ^ j := by
  unfold deMoivreCoeff; rfl

private lemma deMoivreCoeff_term_eq_zero {n m j : ℕ} (h : n < j * (m + 1)) (p : ℝ) :
    (-1 : ℝ) ^ j * (Nat.choose (n - j * m) j : ℝ) * (p ^ m * (1 - p)) ^ j = 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp at h
  · have hmul : n < j * m + j := by simpa [Nat.mul_add] using h
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma deMoivreCoeff_eq_sum_range {n m N : ℕ} (hm : 1 ≤ m)
    (hN : n < N * (m + 1)) (p : ℝ) :
    deMoivreCoeff n m p =
      ∑ j ∈ Finset.range N,
        (-1 : ℝ) ^ j * (Nat.choose (n - j * m) j : ℝ) * (p ^ m * (1 - p)) ^ j := by
  rw [deMoivreCoeff_def]
  let K := max (n / m + 1) N
  have h1 :
      (∑ j ∈ Finset.range (n / m + 1),
          (-1 : ℝ) ^ j * (Nat.choose (n - j * m) j : ℝ) * (p ^ m * (1 - p)) ^ j) =
        ∑ j ∈ Finset.range K,
          (-1 : ℝ) ^ j * (Nat.choose (n - j * m) j : ℝ) * (p ^ m * (1 - p)) ^ j := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) (fun j _ hj ↦ ?_)
    rw [Finset.mem_range, not_lt] at hj
    have hdiv : n < (n / m + 1) * m := by rw [mul_comm]; exact Nat.lt_mul_div_succ n (by omega)
    exact deMoivreCoeff_term_eq_zero (lt_of_lt_of_le hdiv
      (le_trans (Nat.mul_le_mul_right m hj) (Nat.mul_le_mul_left j (by omega)))) p
  have h2 :
      (∑ j ∈ Finset.range N,
          (-1 : ℝ) ^ j * (Nat.choose (n - j * m) j : ℝ) * (p ^ m * (1 - p)) ^ j) =
        ∑ j ∈ Finset.range K,
          (-1 : ℝ) ^ j * (Nat.choose (n - j * m) j : ℝ) * (p ^ m * (1 - p)) ^ j := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) (fun j _ hj ↦ ?_)
    rw [Finset.mem_range, not_lt] at hj
    exact deMoivreCoeff_term_eq_zero (lt_of_lt_of_le hN (Nat.mul_le_mul_right (m + 1) hj)) p
  exact h1.trans h2.symm

/-- For $0 \le n \le m$ with $m \ge 1$, the generating-function coefficient $c(n)$ equals $1$. -/
theorem deMoivreCoeff_eq_one_of_le {n m : ℕ} (hm : 1 ≤ m) (hnm : n ≤ m) (p : ℝ) :
    deMoivreCoeff n m p = 1 := by
  rw [deMoivreCoeff_eq_sum_range hm (N := 1) (by omega) p]; simp

private lemma choose_linear_comb_eq (n l : ℕ) (hl : 1 ≤ l) (p : ℝ) :
    ((Nat.choose n (l - 1) : ℝ) + (Nat.choose n l : ℝ) * (1 - p)) =
      (p + ((n + 1 : ℕ) : ℝ) / (l : ℝ) * (1 - p)) * (Nat.choose n (l - 1) : ℝ) := by
  let k := l - 1
  have hk_eq : k + 1 = l := by omega
  have hpascal_nat : Nat.choose n k + Nat.choose n l = Nat.choose (n + 1) l := by
    rw [← hk_eq, ← Nat.choose_succ_succ' n k]
  have habsorb_nat : l * Nat.choose (n + 1) l = (n + 1) * Nat.choose n k := by
    rw [← hk_eq, mul_comm (k + 1), ← Nat.add_one_mul_choose_eq n k]
  have hpascal :
      (Nat.choose n (l - 1) : ℝ) + (Nat.choose n l : ℝ) = (Nat.choose (n + 1) l : ℝ) := by
    exact_mod_cast hpascal_nat
  have habsorb : (l : ℝ) * (Nat.choose (n + 1) l : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n (l - 1) : ℝ) := by exact_mod_cast habsorb_nat
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (Nat.choose (n + 1) l : ℝ) =
      ((n + 1 : ℕ) : ℝ) / (l : ℝ) * (Nat.choose n (l - 1) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hl_ne, mul_comm, habsorb]
  calc
    (Nat.choose n (l - 1) : ℝ) + (Nat.choose n l : ℝ) * (1 - p)
        = (Nat.choose n (l - 1) : ℝ) * p +
            ((Nat.choose n (l - 1) : ℝ) + (Nat.choose n l : ℝ)) * (1 - p) := by ring
    _ = (p + ((n + 1 : ℕ) : ℝ) / (l : ℝ) * (1 - p)) * (Nat.choose n (l - 1) : ℝ) := by
          rw [hpascal, hdiv]; ring

/-- Reindexing identity converting a sum over `Finset.Icc 1 M` into a sum over `Finset.range M`. -/
theorem sum_Icc_one_eq_sum_range (M : ℕ) (f : ℕ → ℝ) :
    ∑ l ∈ Finset.Icc 1 M, f l = ∑ j ∈ Finset.range M, f (j + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- Algebraic identity equating $1 - (c(T) - p^\nu c(T - \nu))$ with de Moivre's conditional CCDF
$F_L(\nu)$ for $1 \le \nu \le T$. -/
theorem one_sub_deMoivreCoeff_sub_eq_deMoivreCCDF {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T) (p : ℝ) :
    1 - (deMoivreCoeff T ν p - p ^ ν * deMoivreCoeff (T - ν) ν p) = deMoivreCCDF T ν p := by
  let M := (T + 1) / (ν + 1)
  have hTM : T + 1 < (M + 1) * (ν + 1) := by
    dsimp [M]; rw [mul_comm]; exact Nat.lt_mul_div_succ (T + 1) (by omega)
  have h1 : deMoivreCoeff T ν p = 1 + ∑ l ∈ Finset.Icc 1 M,
      (-1 : ℝ) ^ l * (Nat.choose (T - l * ν) l : ℝ) * (p ^ ν * (1 - p)) ^ l := by
    rw [deMoivreCoeff_eq_sum_range hν (N := M + 1) (by omega) p, Finset.sum_range_succ']
    simp only [pow_zero, Nat.zero_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [add_comm, sum_Icc_one_eq_sum_range]
  have h2 : p ^ ν * deMoivreCoeff (T - ν) ν p = ∑ l ∈ Finset.Icc 1 M,
      (-1 : ℝ) ^ (l - 1) * (Nat.choose (T - l * ν) (l - 1) : ℝ) *
        p ^ (l * ν) * (1 - p) ^ (l - 1) := by
    have hsubM : T - ν < M * (ν + 1) := by
      have : (M + 1) * (ν + 1) = M * (ν + 1) + (ν + 1) := by ring
      omega
    rw [deMoivreCoeff_eq_sum_range hν (N := M) hsubM p, Finset.mul_sum, sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    have hsub : T - ν - j * ν = T - (j + 1) * ν := by
      rw [Nat.sub_sub, add_comm ν (j * ν), ← Nat.add_one_mul]
    simp only [Nat.add_sub_cancel]
    rw [hsub, mul_pow, ← pow_mul, Nat.add_one_mul, pow_add p (j * ν) ν]; ring
  rw [h1, h2, deMoivreCCDF_def]
  have hring :
      1 - (1 + (∑ l ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ l * (Nat.choose (T - l * ν) l : ℝ) * (p ^ ν * (1 - p)) ^ l) -
        ∑ l ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ (l - 1) * (Nat.choose (T - l * ν) (l - 1) : ℝ) *
            p ^ (l * ν) * (1 - p) ^ (l - 1)) =
      ∑ l ∈ Finset.Icc 1 M,
        ((-1 : ℝ) ^ (l - 1) * (Nat.choose (T - l * ν) (l - 1) : ℝ) *
            p ^ (l * ν) * (1 - p) ^ (l - 1) -
          (-1 : ℝ) ^ l * (Nat.choose (T - l * ν) l : ℝ) * (p ^ ν * (1 - p)) ^ l) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hring]
  refine Finset.sum_congr rfl (fun l hl ↦ ?_)
  rw [Finset.mem_Icc] at hl
  have hsign₁ : (-1 : ℝ) ^ (l - 1) = (-1 : ℝ) ^ (l + 1) := by
    rw [show l + 1 = (l - 1) + 2 by omega, pow_add]; norm_num
  have hsign₂ : -(-1 : ℝ) ^ l = (-1 : ℝ) ^ (l + 1) := by rw [pow_succ]; ring
  have hpow : (p ^ ν * (1 - p)) ^ l = p ^ (l * ν) * ((1 - p) ^ (l - 1) * (1 - p)) := by
    rw [mul_pow, ← pow_mul, mul_comm ν l]; congr 1
    conv_lhs => rw [show l = l - 1 + 1 by omega, pow_succ]
  calc
    (-1 : ℝ) ^ (l - 1) * (Nat.choose (T - l * ν) (l - 1) : ℝ) * p ^ (l * ν) * (1 - p) ^ (l - 1) -
        (-1 : ℝ) ^ l * (Nat.choose (T - l * ν) l : ℝ) * (p ^ ν * (1 - p)) ^ l
        = (-1 : ℝ) ^ (l + 1) *
            ((Nat.choose (T - l * ν) (l - 1) : ℝ) + (Nat.choose (T - l * ν) l : ℝ) * (1 - p)) *
            p ^ (l * ν) * (1 - p) ^ (l - 1) := by rw [hpow, hsign₁, ← hsign₂]; ring
    _ = (-1 : ℝ) ^ (l + 1) * (p + ((T - l * ν + 1 : ℕ) : ℝ) / (l : ℝ) * (1 - p)) *
          (Nat.choose (T - l * ν) (l - 1) : ℝ) * p ^ (l * ν) * (1 - p) ^ (l - 1) := by
          rw [choose_linear_comb_eq (T - l * ν) l hl.1 p]; ring

/-- Linear recursion of order $m + 1$ for the generating-function coefficients `deMoivreCoeff`:
for all $k \ge m \ge 1$, $c(k + 1) = c(k) - c(k - m) p^m (1 - p)$. -/
theorem deMoivreCoeff_succ_eq {k m : ℕ} (hm : 1 ≤ m) (hkm : m ≤ k) (p : ℝ) :
    deMoivreCoeff (k + 1) m p =
      deMoivreCoeff k m p - deMoivreCoeff (k - m) m p * (p ^ m * (1 - p)) := by
  have hbound3 : k - m < (k + 1) * (m + 1) :=
    lt_of_le_of_lt (Nat.sub_le k m)
      (lt_of_lt_of_le (by omega : k < (k + 1) * 1) (Nat.mul_le_mul_left (k + 1) (by omega)))
  rw [deMoivreCoeff_eq_sum_range hm (N := k + 2) (by nlinarith) p,
    deMoivreCoeff_eq_sum_range hm (N := k + 2) (by nlinarith) p,
    deMoivreCoeff_eq_sum_range hm hbound3 p,
    Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1)]
  simp only [pow_zero, Nat.zero_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  suffices
      (∑ l ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (l + 1) * (Nat.choose (k + 1 - (l + 1) * m) (l + 1) : ℝ) *
            (p ^ m * (1 - p)) ^ (l + 1)) =
        (∑ l ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (l + 1) * (Nat.choose (k - (l + 1) * m) (l + 1) : ℝ) *
              (p ^ m * (1 - p)) ^ (l + 1)) -
          (∑ l ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ l * (Nat.choose (k - m - l * m) l : ℝ) *
                (p ^ m * (1 - p)) ^ l) * (p ^ m * (1 - p)) by linarith
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  have hsub : k - m - l * m = k - (l + 1) * m := by
    rw [Nat.sub_sub, add_comm m (l * m), ← Nat.add_one_mul]
  have hchoose : Nat.choose (k + 1 - (l + 1) * m) (l + 1) =
      Nat.choose (k - (l + 1) * m) (l + 1) + Nat.choose (k - m - l * m) l := by
    rw [hsub]
    by_cases hle : (l + 1) * m ≤ k
    · rw [show k + 1 - (l + 1) * m = (k - (l + 1) * m) + 1 by omega,
        Nat.choose_succ_succ' (k - (l + 1) * m) l, add_comm]
    · have hl_pos : 1 ≤ l := by
        by_contra h0
        have hl0 : l = 0 := by omega
        rw [hl0] at hle; omega
      rw [show k + 1 - (l + 1) * m = 0 by omega, show k - (l + 1) * m = 0 by omega,
        Nat.choose_eq_zero_of_lt (by omega : 0 < l + 1),
        Nat.choose_eq_zero_of_lt (by omega : 0 < l)]
  have hchoose_real : (Nat.choose (k + 1 - (l + 1) * m) (l + 1) : ℝ) =
      (Nat.choose (k - (l + 1) * m) (l + 1) : ℝ) + (Nat.choose (k - m - l * m) l : ℝ) := by
    exact_mod_cast hchoose
  rw [hchoose_real, pow_succ (-1 : ℝ) l, pow_succ (p ^ m * (1 - p)) l]; ring

/-- For $0 \le T < \nu$, the event $L < \nu$ holds for every sequence $\omega \in \{0, 1\}^T$, so
its probability is $1$. -/
theorem slotEventProb_maxRunLength_lt_of_lt {T ν : ℕ} (h : T < ν) (p : ℝ) :
    slotEventProb T p {ω | maxRunLength ω < ν} = 1 := by
  have huniv : {ω : Fin T → Bool | maxRunLength ω < ν} = Set.univ := by
    ext ω; simp only [Set.mem_univ, iff_true]; exact lt_of_le_of_lt (maxRunLength_le ω) h
  rw [huniv, slotEventProb_univ]

/-- For $T = \nu$, the event $L < \nu$ fails only on the all-`true` sequence, so its probability is
$1 - p^\nu$. -/
theorem slotEventProb_maxRunLength_lt_self (ν : ℕ) (p : ℝ) :
    slotEventProb ν p {ω | maxRunLength ω < ν} = 1 - p ^ ν := by
  have hcompl :
      {ω : Fin ν → Bool | maxRunLength ω < ν} =
        ({ω : Fin ν → Bool | hasBurstAt ν ω 0 ν})ᶜ := by
    ext ω; change maxRunLength ω < ν ↔ ¬hasBurstAt ν ω 0 ν; rw [maxRunLength_lt_iff]
    refine ⟨fun h ↦ h 0, fun h t hb ↦ ?_⟩
    have ht : t = 0 := by have := hb.1; omega
    exact h (ht ▸ hb)
  rw [hcompl, slotEventProb_compl, slotEventProb_hasBurstAt p (by omega : 0 + ν ≤ ν)]

private lemma slotConfigProb_snoc {m : ℕ} (p : ℝ) (ω₀ : Fin m → Bool) (b : Bool) :
    slotConfigProb p (Fin.snoc ω₀ b) =
      slotConfigProb p ω₀ * (if b then p else 1 - p) := by
  rw [slotConfigProb_def, slotConfigProb_def, Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma slotEventProb_init_and_last {m : ℕ} (p : ℝ) (A : Set (Fin m → Bool)) (b₀ : Bool) :
    slotEventProb (m + 1) p
      {ω : Fin (m + 1) → Bool | Fin.init ω ∈ A ∧ ω (Fin.last m) = b₀} =
      slotEventProb m p A * (if b₀ then p else 1 - p) := by
  classical
  rw [slotEventProb_def, slotEventProb_def]
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Bool)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hstep :
      ∀ b : Bool,
        (∑ ω₀ : Fin m → Bool,
            if e (b, ω₀) ∈ {ω : Fin (m + 1) → Bool | Fin.init ω ∈ A ∧ ω (Fin.last m) = b₀} then
              slotConfigProb p (e (b, ω₀)) else 0) =
          if b = b₀ then
            (∑ ω₀ : Fin m → Bool, if ω₀ ∈ A then slotConfigProb p ω₀ else 0) *
              (if b₀ then p else 1 - p) else 0 := by
    intro b; rw [Finset.sum_mul]
    by_cases hb : b = b₀
    · subst hb; simp only [↓reduceIte]
      refine Finset.sum_congr rfl (fun ω₀ _ ↦ ?_)
      have hinit : Fin.init (e (b, ω₀)) = ω₀ := by ext i; simp [e, Fin.init, Fin.snocEquiv]
      have hlast : (e (b, ω₀)) (Fin.last m) = b := by simp [e, Fin.snocEquiv]
      have hprob := slotConfigProb_snoc p ω₀ b
      have he_snoc :
          e (b, ω₀) = Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) ω₀ b := rfl
      by_cases hA : ω₀ ∈ A
      · have hmem : e (b, ω₀) ∈
            {ω : Fin (m + 1) → Bool | Fin.init ω ∈ A ∧ ω (Fin.last m) = b} :=
          ⟨by rw [hinit]; exact hA, hlast⟩
        simp only [hmem, hA, ↓reduceIte]
        rw [he_snoc, hprob]
      · have hmem : e (b, ω₀) ∉
            {ω : Fin (m + 1) → Bool | Fin.init ω ∈ A ∧ ω (Fin.last m) = b} :=
          fun hm ↦ hA (hinit ▸ hm.1)
        simp only [hmem, hA, ↓reduceIte, zero_mul]
    · simp only [hb, ↓reduceIte]
      refine Finset.sum_eq_zero (fun ω₀ _ ↦ ?_)
      have hlast : e (b, ω₀) (Fin.last m) = b := by simp [e, Fin.snocEquiv]
      have hmem : e (b, ω₀) ∉
          {ω : Fin (m + 1) → Bool | Fin.init ω ∈ A ∧ ω (Fin.last m) = b₀} :=
        fun hm ↦ hb (hlast ▸ hm.2)
      simp [hmem]
  simp_rw [hstep]; cases b₀ <;> simp

private lemma slotEventProb_init {m : ℕ} (p : ℝ) (A : Set (Fin m → Bool)) :
    slotEventProb (m + 1) p {ω : Fin (m + 1) → Bool | Fin.init ω ∈ A} =
      slotEventProb m p A := by
  classical
  have hsplit :
      slotEventProb (m + 1) p {ω : Fin (m + 1) → Bool | Fin.init ω ∈ A} =
        slotEventProb (m + 1) p
          {ω : Fin (m + 1) → Bool | Fin.init ω ∈ A ∧ ω (Fin.last m) = true} +
        slotEventProb (m + 1) p
          {ω : Fin (m + 1) → Bool | Fin.init ω ∈ A ∧ ω (Fin.last m) = false} := by
    rw [slotEventProb_def, slotEventProb_def, slotEventProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ω _ ↦ ?_)
    change (if Fin.init ω ∈ A then slotConfigProb p ω else 0) =
      (if Fin.init ω ∈ A ∧ ω (Fin.last m) = true then slotConfigProb p ω else 0) +
        (if Fin.init ω ∈ A ∧ ω (Fin.last m) = false then slotConfigProb p ω else 0)
    by_cases hA : Fin.init ω ∈ A <;> cases ω (Fin.last m) <;>
      simp only [hA, and_self, and_true, and_false, ↓reduceIte, add_zero, zero_add,
        Bool.false_eq_true, Bool.true_eq_false]
  rw [hsplit, slotEventProb_init_and_last p A true, slotEventProb_init_and_last p A false]
  simp; ring

private lemma slotEventProb_prefix_and_suffix_true {m r n : ℕ} (hmn : m + r = n)
    (hm : m ≤ n) (B : Set (Fin m → Bool)) (p : ℝ) :
    slotEventProb n p
      {ω : Fin n → Bool |
        (fun i : Fin m ↦ ω (Fin.castLE hm i)) ∈ B ∧ ∀ i : Fin n, m ≤ i.1 → ω i = true} =
      slotEventProb m p B * p ^ r := by
  subst hmn
  induction r with
  | zero =>
    have hset :
        {ω : Fin m → Bool |
          (fun i : Fin m ↦ ω (Fin.castLE hm i)) ∈ B ∧ ∀ i : Fin m, m ≤ i.1 → ω i = true} = B := by
      ext ω; change ((fun i : Fin m ↦ ω i) ∈ B ∧ ∀ i : Fin m, m ≤ i.1 → ω i = true) ↔ ω ∈ B
      simp only [and_iff_left_iff_imp]; intro _ i hi; omega
    change slotEventProb m p
        {ω : Fin m → Bool |
          (fun i : Fin m ↦ ω (Fin.castLE hm i)) ∈ B ∧ ∀ i : Fin m, m ≤ i.1 → ω i = true} =
      slotEventProb m p B * p ^ 0
    rw [hset, pow_zero, mul_one]
  | succ r ih =>
    have hm' : m ≤ m + r := Nat.le_add_right m r
    have hset :
        {ω : Fin ((m + r) + 1) → Bool |
          (fun i : Fin m ↦ ω (Fin.castLE hm i)) ∈ B ∧
            ∀ i : Fin ((m + r) + 1), m ≤ i.1 → ω i = true} =
        {ω : Fin ((m + r) + 1) → Bool |
          Fin.init ω ∈
            {ω₀ : Fin (m + r) → Bool |
              (fun i : Fin m ↦ ω₀ (Fin.castLE hm' i)) ∈ B ∧
                ∀ i : Fin (m + r), m ≤ i.1 → ω₀ i = true} ∧
            ω (Fin.last (m + r)) = true} := by
      ext ω
      change ((fun i : Fin m ↦ ω (Fin.castLE hm i)) ∈ B ∧
          ∀ i : Fin (m + r + 1), m ≤ i.1 → ω i = true) ↔
        (((fun i : Fin m ↦ Fin.init ω (Fin.castLE hm' i)) ∈ B ∧
          ∀ i : Fin (m + r), m ≤ i.1 → Fin.init ω i = true) ∧
          ω (Fin.last (m + r)) = true)
      refine ⟨fun ⟨hB, hall⟩ ↦ ⟨⟨hB, fun i hi ↦ hall i.castSucc hi⟩,
        hall (Fin.last (m + r)) (by rw [Fin.val_last]; omega)⟩,
        fun ⟨⟨hB, hall⟩, hlast⟩ ↦ ⟨hB, fun i hi ↦ ?_⟩⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact hall j hi
      · exact hlast
    change slotEventProb ((m + r) + 1) p
        {ω : Fin ((m + r) + 1) → Bool |
          (fun i : Fin m ↦ ω (Fin.castLE hm i)) ∈ B ∧
            ∀ i : Fin ((m + r) + 1), m ≤ i.1 → ω i = true} =
      slotEventProb m p B * p ^ (r + 1)
    rw [hset, slotEventProb_init_and_last, ih hm', pow_succ]; simp; ring

private lemma first_burst_at_end_iff {k ν : ℕ} (hk : ν ≤ k)
    (ω : Fin (k + 1) → Bool) (hm₂ : k - ν + 1 ≤ k + 1 := by omega) :
    (maxRunLength (Fin.init ω) < ν ∧ ¬maxRunLength ω < ν) ↔
      ((maxRunLength (fun i : Fin (k - ν) ↦
          (fun j : Fin (k - ν + 1) ↦ ω (Fin.castLE hm₂ j)) i.castSucc) < ν ∧
        (fun j : Fin (k - ν + 1) ↦ ω (Fin.castLE hm₂ j)) (Fin.last (k - ν)) = false) ∧
        ∀ i : Fin (k + 1), k - ν + 1 ≤ i.1 → ω i = true) := by
  rw [not_lt, le_maxRunLength_iff, maxRunLength_lt_iff, maxRunLength_lt_iff]
  constructor
  · rintro ⟨hinit, ⟨t, hburst⟩⟩
    have ht : t = k - ν + 1 := by
      by_contra hne
      exact hinit t ⟨by have := hburst.1; omega, fun i hi₁ hi₂ ↦ hburst.2 i.castSucc hi₁ hi₂⟩
    subst ht
    refine ⟨⟨fun t₀ ⟨ht₀, hburst₀⟩ ↦
      hinit t₀ ⟨by omega, fun i hi₁ hi₂ ↦ hburst₀ ⟨i.1, by omega⟩ hi₁ hi₂⟩,
      Bool.eq_false_iff.mpr (fun htrue ↦ hinit (k - ν) ⟨by omega, fun i hi₁ hi₂ ↦ ?_⟩)⟩,
      fun i hi ↦ hburst.2 i hi (by omega)⟩
    by_cases hi_eq : i.1 = k - ν
    · have hcast : i.castSucc = Fin.castLE hm₂ (Fin.last (k - ν)) := Fin.ext hi_eq
      change ω i.castSucc = true; rw [hcast]; exact htrue
    · have hval : i.castSucc.1 = i.1 := Fin.val_castSucc i
      exact hburst.2 i.castSucc (by omega) (by omega)
  · rintro ⟨⟨hpref, hsep⟩, hsuff⟩
    refine ⟨fun t ⟨htk, hburst⟩ ↦ ?_, ⟨k - ν + 1, ⟨by omega, fun i hi _ ↦ hsuff i hi⟩⟩⟩
    by_cases htle : t + ν ≤ k - ν
    · exact hpref t ⟨htle, fun i hi₁ hi₂ ↦ hburst ⟨i.1, by omega⟩ hi₁ hi₂⟩
    · let i₀ : Fin k := ⟨k - ν, by omega⟩
      have hi₀ : i₀.1 = k - ν := rfl
      have htrue : Fin.init ω i₀ = true := hburst i₀ (by omega) (by omega)
      have hfalse : Fin.init ω i₀ = false := hsep
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse

/-- Linear recursion of order $\nu + 1$ for the probability of no consecutive run of length $\nu$:
for all $k \ge \nu \ge 1$,
$\mathbb{P}(L_{k+1} < \nu) = \mathbb{P}(L_k < \nu) - \mathbb{P}(L_{k-\nu} < \nu) p^\nu (1 - p)$. -/
theorem slotEventProb_maxRunLength_lt_succ {k ν : ℕ} (hk : ν ≤ k) (p : ℝ) :
    slotEventProb (k + 1) p {ω | maxRunLength ω < ν} =
      slotEventProb k p {ω | maxRunLength ω < ν} -
        slotEventProb (k - ν) p {ω | maxRunLength ω < ν} * (p ^ ν * (1 - p)) := by
  classical
  have hmono : ∀ ω : Fin (k + 1) → Bool, maxRunLength ω < ν → maxRunLength (Fin.init ω) < ν := by
    intro ω hω; rw [maxRunLength_lt_iff] at hω ⊢
    exact fun t ⟨ht, hb⟩ ↦ hω t ⟨by omega, fun i hi₁ hi₂ ↦ hb ⟨i.1, by omega⟩ hi₁ hi₂⟩
  have hinit_prob : slotEventProb k p {ω₀ : Fin k → Bool | maxRunLength ω₀ < ν} =
      slotEventProb (k + 1) p {ω : Fin (k + 1) → Bool | maxRunLength (Fin.init ω) < ν} :=
    (slotEventProb_init p {ω₀ : Fin k → Bool | maxRunLength ω₀ < ν}).symm
  have hdiff :
      slotEventProb (k + 1) p {ω : Fin (k + 1) → Bool | maxRunLength (Fin.init ω) < ν} -
        slotEventProb (k + 1) p {ω : Fin (k + 1) → Bool | maxRunLength ω < ν} =
      slotEventProb (k + 1) p
        {ω : Fin (k + 1) → Bool | maxRunLength (Fin.init ω) < ν ∧ ¬maxRunLength ω < ν} := by
    rw [slotEventProb_def, slotEventProb_def, slotEventProb_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun ω _ ↦ ?_)
    change (if maxRunLength (Fin.init ω) < ν then slotConfigProb p ω else 0) -
      (if maxRunLength ω < ν then slotConfigProb p ω else 0) =
      if maxRunLength (Fin.init ω) < ν ∧ ¬maxRunLength ω < ν then slotConfigProb p ω else 0
    by_cases h1 : maxRunLength (Fin.init ω) < ν <;> by_cases h2 : maxRunLength ω < ν
    · simp only [h1, h2, not_true_eq_false, and_false, ↓reduceIte, sub_self]
    · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, sub_zero]
    · exact absurd (hmono ω h2) h1
    · simp only [h1, h2, false_and, ↓reduceIte, sub_zero]
  have hm₂ : k - ν + 1 ≤ k + 1 := by omega
  let B : Set (Fin (k - ν + 1) → Bool) :=
    {ω₁ | Fin.init ω₁ ∈ {ω₀ : Fin (k - ν) → Bool | maxRunLength ω₀ < ν} ∧
      ω₁ (Fin.last (k - ν)) = false}
  have hset_eq :
      {ω : Fin (k + 1) → Bool | maxRunLength (Fin.init ω) < ν ∧ ¬maxRunLength ω < ν} =
      {ω : Fin (k + 1) → Bool | (fun j : Fin (k - ν + 1) ↦ ω (Fin.castLE hm₂ j)) ∈ B ∧
        ∀ i : Fin (k + 1), k - ν + 1 ≤ i.1 → ω i = true} := by
    ext ω; exact first_burst_at_end_iff hk ω
  have hB_prob : slotEventProb (k - ν + 1) p B =
      slotEventProb (k - ν) p {ω₀ : Fin (k - ν) → Bool | maxRunLength ω₀ < ν} * (1 - p) := by
    simpa [B] using
      slotEventProb_init_and_last p {ω₀ : Fin (k - ν) → Bool | maxRunLength ω₀ < ν} false
  rw [hset_eq, slotEventProb_prefix_and_suffix_true (r := ν) (by omega) hm₂ B p, hB_prob] at hdiff
  linarith

private lemma slotEventProb_maxRunLength_lt_eq_aux (ν : ℕ) (hν : 1 ≤ ν) (p : ℝ) :
    ∀ T : ℕ, slotEventProb T p {ω | maxRunLength ω < ν} =
      if T < ν then 1 else deMoivreCoeff T ν p - p ^ ν * deMoivreCoeff (T - ν) ν p := by
  intro T; induction T using Nat.strong_induction_on with
  | ind T ih =>
    by_cases hlt : T < ν
    · simp [hlt, slotEventProb_maxRunLength_lt_of_lt hlt p]
    · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · simp [slotEventProb_maxRunLength_lt_self ν p,
          deMoivreCoeff_eq_one_of_le hν (le_refl ν) p,
          deMoivreCoeff_eq_one_of_le hν (Nat.zero_le ν) p]
      · obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
        have hk : ν ≤ k := by omega
        simp only [show ¬(k + 1 < ν) by omega, ↓reduceIte]
        rw [slotEventProb_maxRunLength_lt_succ hk p,
          ih k (Nat.lt_succ_self k), ih (k - ν) (by omega)]
        simp only [show ¬(k < ν) by omega, ↓reduceIte]
        by_cases hk2 : k - ν < ν <;> simp only [hk2, ↓reduceIte]
        · rw [deMoivreCoeff_succ_eq hν hk p,
            deMoivreCoeff_eq_one_of_le hν (by omega : k - ν ≤ ν) p,
            deMoivreCoeff_eq_one_of_le hν (by omega : k + 1 - ν ≤ ν) p]; ring
        · rw [deMoivreCoeff_succ_eq hν hk p, show k + 1 - ν = (k - ν) + 1 by omega,
            deMoivreCoeff_succ_eq hν (by omega : ν ≤ k - ν) p]; ring

/-- For $1 \le \nu \le T$, the probability that a $T$-slot block contains no consecutive detection
run of length $\nu$ equals $c(T) - p^\nu c(T - \nu)$. -/
theorem slotEventProb_maxRunLength_lt_eq_deMoivreCoeff {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T)
    (p : ℝ) :
    slotEventProb T p {ω | maxRunLength ω < ν} =
      deMoivreCoeff T ν p - p ^ ν * deMoivreCoeff (T - ν) ν p := by
  simpa [not_lt.mpr hT] using slotEventProb_maxRunLength_lt_eq_aux ν hν p T

/-- De Moivre's conditional CCDF formula for the target tracking event $L \ge \nu$:
for all $1 \le \nu \le T$ and per-slot detection probability $p \in \mathbb{R}$,
$\mathbb{P}(L \ge \nu) = F_L(\nu)$. -/
theorem slotEventProb_isTargetTracked_eq_deMoivreCCDF {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T)
    (p : ℝ) :
    slotEventProb T p {ω | IsTargetTracked ω ν} = deMoivreCCDF T ν p := by
  have hcompl :
      {ω : Fin T → Bool | IsTargetTracked ω ν} =
        ({ω : Fin T → Bool | maxRunLength ω < ν})ᶜ := by
    ext ω; change ν ≤ maxRunLength ω ↔ ¬maxRunLength ω < ν; omega
  rw [hcompl, slotEventProb_compl, slotEventProb_maxRunLength_lt_eq_deMoivreCoeff hν hT p,
    one_sub_deMoivreCoeff_sub_eq_deMoivreCCDF hν hT p]

/-- Equivalent form of de Moivre's theorem written directly in terms of `ν ≤ maxRunLength ω`. -/
theorem slotEventProb_le_maxRunLength_eq_deMoivreCCDF {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T)
    (p : ℝ) :
    slotEventProb T p {ω | ν ≤ maxRunLength ω} = deMoivreCCDF T ν p :=
  slotEventProb_isTargetTracked_eq_deMoivreCCDF hν hT p

/-- At $p = 0$, the conditional tracking CCDF $F_L(\nu)$ vanishes for every $\nu \ge 1$. -/
@[simp]
theorem deMoivreCCDF_zero {T ν : ℕ} (hν : 1 ≤ ν) : deMoivreCCDF T ν 0 = 0 := by
  rw [deMoivreCCDF_def]
  refine Finset.sum_eq_zero (fun l hl ↦ ?_)
  rw [Finset.mem_Icc] at hl; simp [zero_pow (by nlinarith : l * ν ≠ 0)]

/-- At $p = 1$, the conditional tracking CCDF $F_L(\nu)$ equals $1$ for $1 \le \nu \le T$. -/
@[simp]
theorem deMoivreCCDF_one {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T) : deMoivreCCDF T ν 1 = 1 := by
  rw [← one_sub_deMoivreCoeff_sub_eq_deMoivreCCDF hν hT 1, deMoivreCoeff_def, deMoivreCoeff_def,
    Finset.sum_range_succ', Finset.sum_range_succ']; simp

/-- When the required run length equals the block length ($\nu = T \ge 1$), the conditional
tracking CCDF reduces to $F_L(\nu) = p^\nu$. -/
@[simp]
theorem deMoivreCCDF_self {ν : ℕ} (hν : 1 ≤ ν) (p : ℝ) : deMoivreCCDF ν ν p = p ^ ν := by
  rw [← slotEventProb_isTargetTracked_eq_deMoivreCCDF hν (le_refl ν) p]
  have hset : {ω : Fin ν → Bool | IsTargetTracked ω ν} = {ω | hasBurstAt ν ω 0 ν} := by
    ext ω; change IsTargetTracked ω ν ↔ hasBurstAt ν ω 0 ν
    rw [isTargetTracked_iff_exists_hasBurstAt]
    refine ⟨fun ⟨t, hb⟩ ↦ ?_, fun h ↦ ⟨0, h⟩⟩
    have ht : t = 0 := by have := hb.1; omega
    exact ht ▸ hb
  rw [hset, slotEventProb_hasBurstAt p (by omega : 0 + ν ≤ ν)]

/-- When the required run length is $\nu = 1$ ($T \ge 1$), the conditional tracking CCDF reduces to
$1 - (1 - p)^T$. -/
theorem deMoivreCCDF_one_right {T : ℕ} (hT : 1 ≤ T) (p : ℝ) :
    deMoivreCCDF T 1 p = 1 - (1 - p) ^ T := by
  rw [← slotEventProb_isTargetTracked_eq_deMoivreCCDF (le_refl 1) hT p]
  have hcompl :
      {ω : Fin T → Bool | IsTargetTracked ω 1} =
        ({ω : Fin T → Bool | maxRunLength ω < 1})ᶜ := by
    ext ω; change 1 ≤ maxRunLength ω ↔ ¬maxRunLength ω < 1; omega
  rw [hcompl, slotEventProb_compl]; congr 1
  have hset : {ω : Fin T → Bool | maxRunLength ω < 1} = {fun _ : Fin T ↦ false} := by
    ext ω; change maxRunLength ω < 1 ↔ ω = fun _ ↦ false
    rw [show (maxRunLength ω < 1) ↔ maxRunLength ω = 0 by omega, maxRunLength_eq_zero_iff,
      funext_iff]
  rw [hset]
  classical
  rw [slotEventProb_def]; simp

/-- For $1 \le \nu \le T$ and $p \in [0, 1]$, de Moivre's conditional CCDF satisfies
$0 \le F_L(\nu) \le 1$. -/
theorem deMoivreCCDF_bounds {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ deMoivreCCDF T ν p ∧ deMoivreCCDF T ν p ≤ 1 := by
  rw [← slotEventProb_isTargetTracked_eq_deMoivreCCDF hν hT p]
  exact ⟨slotEventProb_nonneg hp₀ hp₁ _,
    (slotEventProb_mono hp₀ hp₁ (Set.subset_univ _)).trans_eq (slotEventProb_univ T p)⟩

theorem deMoivreCCDF_nonneg {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ deMoivreCCDF T ν p :=
  (deMoivreCCDF_bounds hν hT hp₀ hp₁).1

theorem deMoivreCCDF_le_one {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : deMoivreCCDF T ν p ≤ 1 :=
  (deMoivreCCDF_bounds hν hT hp₀ hp₁).2

/-- Monotonicity of de Moivre's conditional CCDF in the block length $T$: for
$1 \le \nu \le T_1 \le T_2$ and $p \in [0, 1]$, $F_L(T_1, \nu, p) \le F_L(T_2, \nu, p)$. -/
theorem deMoivreCCDF_mono_left {T₁ T₂ ν : ℕ} (hν : 1 ≤ ν) (hT₁ : ν ≤ T₁) (hT : T₁ ≤ T₂)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    deMoivreCCDF T₁ ν p ≤ deMoivreCCDF T₂ ν p := by
  have hnoRun_antitone :
      ∀ d : ℕ,
        slotEventProb (T₁ + d) p {ω | maxRunLength ω < ν} ≤
          slotEventProb T₁ p {ω | maxRunLength ω < ν} := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, slotEventProb_maxRunLength_lt_succ (by omega) p]
      have hnonneg :
          0 ≤ slotEventProb (T₁ + d - ν) p {ω | maxRunLength ω < ν} * (p ^ ν * (1 - p)) :=
        mul_nonneg (slotEventProb_nonneg hp₀ hp₁ _) (mul_nonneg (pow_nonneg hp₀ ν) (by linarith))
      linarith
  have hle := hnoRun_antitone (T₂ - T₁); rw [Nat.add_sub_of_le hT] at hle
  have h1 : deMoivreCCDF T₁ ν p = 1 - slotEventProb T₁ p {ω | maxRunLength ω < ν} := by
    rw [slotEventProb_maxRunLength_lt_eq_deMoivreCoeff hν hT₁ p,
      one_sub_deMoivreCoeff_sub_eq_deMoivreCCDF hν hT₁ p]
  have h2 : deMoivreCCDF T₂ ν p = 1 - slotEventProb T₂ p {ω | maxRunLength ω < ν} := by
    rw [slotEventProb_maxRunLength_lt_eq_deMoivreCoeff hν (le_trans hT₁ hT) p,
      one_sub_deMoivreCoeff_sub_eq_deMoivreCCDF hν (le_trans hT₁ hT) p]
  linarith

/-- Antitonicity of de Moivre's conditional CCDF in the reliability parameter $\nu$: for
$1 \le \nu_1 \le \nu_2 \le T$ and $p \in [0, 1]$, $F_L(T, \nu_2, p) \le F_L(T, \nu_1, p)$. -/
theorem deMoivreCCDF_antitone_right {T ν₁ ν₂ : ℕ} (hν₁ : 1 ≤ ν₁) (hν : ν₁ ≤ ν₂) (hT : ν₂ ≤ T)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    deMoivreCCDF T ν₂ p ≤ deMoivreCCDF T ν₁ p := by
  rw [← slotEventProb_le_maxRunLength_eq_deMoivreCCDF (le_trans hν₁ hν) hT p,
    ← slotEventProb_le_maxRunLength_eq_deMoivreCCDF hν₁ (le_trans hν hT) p]
  exact slotEventProb_mono hp₀ hp₁ (fun _ hω ↦ le_trans hν hω)

end Papers.arxiv_2411_18252

end
