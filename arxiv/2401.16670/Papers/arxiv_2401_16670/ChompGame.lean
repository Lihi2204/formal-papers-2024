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

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Process.HittingTime
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Random Chomp: Game Dynamics, Markov Recurrences, and Expected Game Length

This module formalizes the combinatorial game of random Chomp on finite Young diagrams
(`YoungDiagram`), together with its Markov-chain law, recurrence relations for the expected game
length and first-player win probability, the closed-form expected game length formula, and the
harmonic lower bound by board cardinality.

## Main declarations

- `Papers.arxiv_2401_16670.chompMove`, `Papers.arxiv_2401_16670.nextBoards`:
  chomping a cell `(i, j)` removes all cells `(p, q)` with `i ≤ p` and `j ≤ q`; `nextBoards B`
  is the finset of boards reachable in one move from `B`.
- `Papers.arxiv_2401_16670.rectBoard`, `Papers.arxiv_2401_16670.rowBoard`:
  rectangular `m × n` and single-row `1 × n` Chomp boards.
- `Papers.arxiv_2401_16670.chompKernel`, `Papers.arxiv_2401_16670.chompPathLaw`,
  `Papers.arxiv_2401_16670.chompTurns`, `Papers.arxiv_2401_16670.chompTurnsLaw`:
  the uniform-move Markov chain on Chomp boards, its path measure, and the turn-count random
  variable (absorption time at the empty board `⊥`).
- `Papers.arxiv_2401_16670.expectedTurns`, `Papers.arxiv_2401_16670.winProb`:
  expected number of turns and first-player win probability `ℙ(Even (chompTurns ω))`.
- `Papers.arxiv_2401_16670.expectedTurns_succ`,
  `Papers.arxiv_2401_16670.winProb_succ`:
  the Markov conditioning recurrences for expected length and win probability.
- `Papers.arxiv_2401_16670.expectedTurns_eq_sum_cells`,
  `Papers.arxiv_2401_16670.expectedTurns_rectBoard`:
  the exact expected-length formula `∑_{(i, j) ∈ B} 1 / ((i + 1)(j + 1))` and rectangular product
  `H_m * H_n`.
- `Papers.arxiv_2401_16670.harmonic_le_expectedTurns`,
  `Papers.arxiv_2401_16670.expectedTurns_rowBoard`:
  the harmonic lower bound `H_{|B|} ≤ 𝔼[B]` and its attainment by single-row boards.

## Source correspondence

- `RandomChomp.tex` (`arXiv:2401.16670`, 2024-01-29):
  - Section `\ref{section:notation}` (`\eqref{eqn:chomp-expectation-recurrence}`,
    `\eqref{eqn:chomp-probability-recurrence}`): `expectedTurns_succ`, `winProb_succ`.
  - Theorem `\ref{chomp:expected}`: `expectedTurns_eq_sum_cells`, `expectedTurns_rectBoard`.
  - Theorem `\ref{chomp:extremal shapes}` (lower bound & attainment):
    `harmonic_le_expectedTurns`, `expectedTurns_rowBoard`.

## Formalization Notes

None for the results in this module. (The proof of Theorem `\ref{chomp:extremal shapes}` in
`RandomChomp.tex:258` writes `b \le c` for `b \le d` in defining lexicographic order.)
-/

public section

namespace Papers.arxiv_2401_16670

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section Instances

/-- Discrete measurable space on Young diagrams, scoped to this paper's formalization. -/
scoped instance instMeasurableSpaceYoungDiagram : MeasurableSpace YoungDiagram := ⊤

/-- Discrete measurable space witness for `YoungDiagram`. -/
scoped instance instDiscreteMeasurableSpaceYoungDiagram :
    DiscreteMeasurableSpace YoungDiagram := ⟨fun _ ↦ trivial⟩

/-- Singletons of Young diagrams are measurable under the discrete σ-algebra. -/
scoped instance instMeasurableSingletonClassYoungDiagram :
    MeasurableSingletonClass YoungDiagram := ⟨fun _ ↦ trivial⟩

/-- Countability of `YoungDiagram`, via its injective `Finset (ℕ × ℕ)` cell representation. -/
scoped instance instCountableYoungDiagram : Countable YoungDiagram := by
  refine Function.Injective.countable (f := YoungDiagram.cells) ?_
  intro μ ν h
  exact YoungDiagram.ext h

/-- Decidable equality on `YoungDiagram`, scoped to this paper's formalization. -/
scoped instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram :=
  fun μ ν ↦ decidable_of_iff (μ.cells = ν.cells) YoungDiagram.ext_iff.symm

end Instances

section BoardMoves

/-- Chomping cell `c` from board `B` removes every cell `(p, q)` with `c.1 ≤ p` and `c.2 ≤ q`.
Because the `ℕ × ℕ` coordinates here are `0`-indexed, `(i, j)` corresponds to `(i + 1, j + 1)`
in 1-indexed matrix coordinates. -/
def chompMove (B : YoungDiagram) (c : ℕ × ℕ) : YoungDiagram where
  cells := B.cells.filter fun p ↦ ¬ (c.1 ≤ p.1 ∧ c.2 ≤ p.2)
  isLowerSet := by
    intro a b hab ha
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at ha ⊢
    refine ⟨B.isLowerSet hab ha.1, fun hc ↦ ha.2 ?_⟩
    exact ⟨hc.1.trans hab.1, hc.2.trans hab.2⟩

/-- Definitional characterization of cells remaining after chomping `c`. -/
theorem chompMove_def (B : YoungDiagram) (c : ℕ × ℕ) :
    (chompMove B c).cells = B.cells.filter fun p ↦ ¬ (c.1 ≤ p.1 ∧ c.2 ≤ p.2) := by
  rw [chompMove]

/-- Membership in `chompMove B c`: cells of `B` neither below nor to the right of `c`. -/
@[simp]
theorem mem_chompMove_iff {B : YoungDiagram} {c p : ℕ × ℕ} :
    p ∈ chompMove B c ↔ p ∈ B ∧ ¬ (c.1 ≤ p.1 ∧ c.2 ≤ p.2) := by
  rw [← YoungDiagram.mem_cells, chompMove_def, Finset.mem_filter, YoungDiagram.mem_cells]

/-- Chomping a cell produces a sub-diagram of `B`. -/
theorem chompMove_le (B : YoungDiagram) (c : ℕ × ℕ) : chompMove B c ≤ B := by
  intro p hp
  exact (mem_chompMove_iff.mp hp).1

/-- Chomping a cell `c ∈ B` strictly shrinks `B` since `c` itself is removed. -/
theorem chompMove_lt_of_mem {B : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ B) :
    chompMove B c < B := by
  refine lt_of_le_of_ne (chompMove_le B c) ?_
  intro h
  have hc' : c ∈ chompMove B c := h.symm ▸ hc
  exact (mem_chompMove_iff.mp hc').2 ⟨le_rfl, le_rfl⟩

/-- Chomping a cell `c ∈ B` strictly decreases the number of cells. -/
theorem chompMove_card_lt_of_mem {B : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ B) :
    (chompMove B c).card < B.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (YoungDiagram.cells_subset_iff.mpr (chompMove_le B c))]
  refine ⟨c, (YoungDiagram.mem_cells c).mpr hc, ?_⟩
  simp

/-- Chomping `(0, 0)` empties any board. -/
@[simp]
theorem chompMove_zero (B : YoungDiagram) : chompMove B (0, 0) = ⊥ := by
  ext p
  simp

/-- Distinct cells in `B` yield distinct boards when chomped. -/
theorem chompMove_injOn (B : YoungDiagram) :
    Set.InjOn (chompMove B) (B.cells : Set (ℕ × ℕ)) := by
  intro c₁ hc₁ c₂ hc₂ h
  by_contra hne
  have hnot : ¬ (c₁.1 ≤ c₂.1 ∧ c₁.2 ≤ c₂.2) ∨ ¬ (c₂.1 ≤ c₁.1 ∧ c₂.2 ≤ c₁.2) := by
    by_contra hboth
    push Not at hboth
    exact hne (Prod.ext (le_antisymm hboth.1.1 hboth.2.1) (le_antisymm hboth.1.2 hboth.2.2))
  rcases hnot with h12 | h21
  · have hm : c₂ ∈ chompMove B c₁ := mem_chompMove_iff.mpr ⟨hc₂, h12⟩
    rw [h] at hm
    exact (mem_chompMove_iff.mp hm).2 ⟨le_rfl, le_rfl⟩
  · have hm : c₁ ∈ chompMove B c₂ := mem_chompMove_iff.mpr ⟨hc₁, h21⟩
    rw [← h] at hm
    exact (mem_chompMove_iff.mp hm).2 ⟨le_rfl, le_rfl⟩

/-- The finset of boards obtainable in a single legal Chomp move from `B`. -/
def nextBoards (B : YoungDiagram) : Finset YoungDiagram :=
  B.cells.image (chompMove B)

/-- Membership characterization for `nextBoards B`. -/
@[simp]
theorem mem_nextBoards_iff {B D : YoungDiagram} :
    D ∈ nextBoards B ↔ ∃ c ∈ B, chompMove B c = D := by
  rw [nextBoards, Finset.mem_image]
  simp only [YoungDiagram.mem_cells]

/-- There are no legal moves from the empty board. -/
@[simp]
theorem nextBoards_bot : nextBoards ⊥ = ∅ := by
  rw [nextBoards, YoungDiagram.cells_bot, Finset.image_empty]

/-- There are exactly `B.card` boards obtainable in one move from `B`. -/
@[simp]
theorem card_nextBoards (B : YoungDiagram) : (nextBoards B).card = B.card :=
  Finset.card_image_of_injOn (chompMove_injOn B)

/-- Every board obtainable in one move from `B` has strictly fewer cells than `B`. -/
theorem card_lt_of_mem_nextBoards {B D : YoungDiagram} (hD : D ∈ nextBoards B) :
    D.card < B.card := by
  obtain ⟨c, hc, rfl⟩ := mem_nextBoards_iff.mp hD
  exact chompMove_card_lt_of_mem hc

/-- A board is nonempty iff its cardinality is positive. -/
theorem ne_bot_iff_card_pos {B : YoungDiagram} : B ≠ ⊥ ↔ 0 < B.card := by
  rw [YoungDiagram.card, Finset.card_pos, Finset.nonempty_iff_ne_empty]
  exact ⟨fun h he ↦ h (YoungDiagram.ext he), fun h he ↦ h (by rw [he]; rfl)⟩

/-- For any cell `c = (i, j) ∈ B`, the number of one-step successors `D ∈ nextBoards B` still
containing `c` equals `|B| - (i + 1)(j + 1)`. -/
theorem card_filter_mem_nextBoards {B : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ B) :
    ((nextBoards B).filter fun D ↦ c ∈ D).card = B.card - (c.1 + 1) * (c.2 + 1) := by
  have himg : (nextBoards B).filter (fun D ↦ c ∈ D) =
      (B.cells.filter fun p ↦ ¬ (p.1 ≤ c.1 ∧ p.2 ≤ c.2)).image (chompMove B) := by
    ext D
    simp only [Finset.mem_filter, mem_nextBoards_iff, Finset.mem_image, YoungDiagram.mem_cells]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hcD⟩
      exact ⟨p, ⟨hp, (mem_chompMove_iff.mp hcD).2⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hnot⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, mem_chompMove_iff.mpr ⟨hc, hnot⟩⟩
  have hfilt : (B.cells.filter fun p ↦ p.1 ≤ c.1 ∧ p.2 ≤ c.2) =
      Finset.range (c.1 + 1) ×ˢ Finset.range (c.2 + 1) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
      YoungDiagram.mem_cells]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨B.up_left_mem h.1 h.2 hc, h⟩⟩
  rw [himg, Finset.card_image_of_injOn ((chompMove_injOn B).mono (Finset.filter_subset _ _))]
  have hpart := Finset.card_filter_add_card_filter_not (s := B.cells)
    (p := fun p : ℕ × ℕ ↦ p.1 ≤ c.1 ∧ p.2 ≤ c.2)
  rw [hfilt, Finset.card_product, Finset.card_range, Finset.card_range] at hpart
  have hcard : B.card = (c.1 + 1) * (c.2 + 1) +
      (B.cells.filter fun p ↦ ¬ (p.1 ≤ c.1 ∧ p.2 ≤ c.2)).card := hpart.symm
  omega

/-- The rectangular `m × n` Chomp board of `m` rows and `n` columns. -/
def rectBoard (m n : ℕ) : YoungDiagram where
  cells := Finset.range m ×ˢ Finset.range n
  isLowerSet := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨lt_of_le_of_lt ha h.1, lt_of_le_of_lt hb h.2⟩

/-- The cells finset of `rectBoard m n`. -/
theorem cells_rectBoard (m n : ℕ) :
    (rectBoard m n).cells = Finset.range m ×ˢ Finset.range n := by
  rw [rectBoard]

/-- Membership characterization for `rectBoard m n`. -/
@[simp]
theorem mem_rectBoard_iff {m n : ℕ} {c : ℕ × ℕ} :
    c ∈ rectBoard m n ↔ c.1 < m ∧ c.2 < n := by
  rw [← YoungDiagram.mem_cells, cells_rectBoard, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]

/-- Cardinality of `rectBoard m n`. -/
@[simp]
theorem card_rectBoard (m n : ℕ) : (rectBoard m n).card = m * n := by
  simp [YoungDiagram.card, cells_rectBoard]

/-- Single-row Chomp board of `n` cells. -/
def rowBoard (n : ℕ) : YoungDiagram :=
  rectBoard 1 n

/-- Definitional unfolding of `rowBoard`. -/
theorem rowBoard_def (n : ℕ) : rowBoard n = rectBoard 1 n := by
  rw [rowBoard]

/-- Membership characterization for `rowBoard n`. -/
@[simp]
theorem mem_rowBoard_iff {n : ℕ} {c : ℕ × ℕ} :
    c ∈ rowBoard n ↔ c.1 = 0 ∧ c.2 < n := by
  rw [rowBoard_def, mem_rectBoard_iff, Nat.lt_one_iff]

/-- `rowBoard 0` is the empty board. -/
@[simp]
theorem rowBoard_zero : rowBoard 0 = ⊥ := by
  ext c
  simp

/-- Cardinality of `rowBoard n`. -/
@[simp]
theorem card_rowBoard (n : ℕ) : (rowBoard n).card = n := by
  simp [rowBoard_def]

/-- `rowBoard` is injective. -/
theorem rowBoard_injective : Function.Injective rowBoard := by
  intro m n h
  simpa using congrArg YoungDiagram.card h

/-- Chomping cell `(0, r)` in `rowBoard n` (with `r < n`) leaves `rowBoard r`. -/
@[simp]
theorem chompMove_rowBoard {n r : ℕ} (hr : r < n) :
    chompMove (rowBoard n) (0, r) = rowBoard r := by
  ext ⟨p, q⟩
  simp only [YoungDiagram.mem_cells, mem_chompMove_iff, mem_rowBoard_iff]
  constructor
  · rintro ⟨⟨rfl, _⟩, hnot⟩
    refine ⟨rfl, ?_⟩
    by_contra hqr
    exact hnot ⟨le_rfl, Nat.le_of_not_lt hqr⟩
  · rintro ⟨rfl, hqr⟩
    exact ⟨⟨rfl, hqr.trans hr⟩, fun h ↦ absurd h.2 (not_le_of_gt hqr)⟩

/-- `nextBoards (rowBoard n)` is the image of `Finset.range n` under `rowBoard`. -/
theorem nextBoards_rowBoard (n : ℕ) :
    nextBoards (rowBoard n) = (Finset.range n).image rowBoard := by
  ext D
  simp only [mem_nextBoards_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, rfl⟩
    obtain ⟨rfl, hq⟩ := mem_rowBoard_iff.mp hpq
    exact ⟨q, hq, (chompMove_rowBoard hq).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(0, q), mem_rowBoard_iff.mpr ⟨rfl, hq⟩, chompMove_rowBoard hq⟩

end BoardMoves

section RandomChompChain

/-- One-step transition `PMF` for random Chomp: selects a cell of `B` uniformly at random and
chomps it; stays at `⊥` when `B = ⊥`. -/
noncomputable def chompStepPMF (B : YoungDiagram) : PMF YoungDiagram :=
  if hB : B.cells.Nonempty then
    (PMF.ofFinset (fun c ↦ if c ∈ B.cells then (B.card : ℝ≥0∞)⁻¹ else 0) B.cells
      (by
        rw [Finset.sum_congr rfl (fun c hc ↦ ite_eq_left hc), Finset.sum_const,
          nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hB).ne')
          (ENNReal.natCast_ne_top _))
      (fun c hc ↦ ite_eq_right hc)).map (chompMove B)
  else
    PMF.pure ⊥

/-- At the empty board, `chompStepPMF ⊥` stays at `⊥` deterministically. -/
@[simp]
theorem chompStepPMF_bot : chompStepPMF ⊥ = PMF.pure ⊥ := by
  have h : ¬ (⊥ : YoungDiagram).cells.Nonempty := by simp
  rw [chompStepPMF, dite_eq_right h]

/-- For a nonempty board `B`, `chompStepPMF B` is uniform on `nextBoards B`. -/
theorem chompStepPMF_apply_of_ne_bot {B D : YoungDiagram} (hB : B ≠ ⊥) :
    chompStepPMF B D = if D ∈ nextBoards B then (B.card : ℝ≥0∞)⁻¹ else 0 := by
  have hne : B.cells.Nonempty := Finset.card_pos.mp (ne_bot_iff_card_pos.mp hB)
  rw [chompStepPMF, dite_eq_left hne, PMF.map_apply]
  simp_rw [PMF.ofFinset_apply]
  rw [tsum_eq_sum (s := B.cells) (fun c hc ↦ by simp [hc])]
  trans ∑ c ∈ B.cells, if D = chompMove B c then (B.card : ℝ≥0∞)⁻¹ else 0
  · exact Finset.sum_congr rfl fun c hc ↦ by simp [hc]
  by_cases hD : D ∈ nextBoards B
  · rw [ite_eq_left hD]
    obtain ⟨c₀, hc₀, rfl⟩ := mem_nextBoards_iff.mp hD
    have hc₀' : c₀ ∈ B.cells := (YoungDiagram.mem_cells c₀).mpr hc₀
    rw [Finset.sum_eq_single c₀]
    · simp
    · intro c hc hne_c
      refine ite_eq_right fun heq ↦ hne_c (chompMove_injOn B hc hc₀' heq.symm)
    · intro h
      exact absurd hc₀' h
  · rw [ite_eq_right hD]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    refine ite_eq_right fun heq ↦
      hD (mem_nextBoards_iff.mpr ⟨c, (YoungDiagram.mem_cells c).mp hc, heq.symm⟩)

/-- The Markov transition kernel of random Chomp on `YoungDiagram`. -/
noncomputable def chompKernel : Kernel YoungDiagram YoungDiagram :=
  Kernel.ofPMF chompStepPMF

instance : IsMarkovKernel chompKernel := by
  rw [chompKernel]
  infer_instance

/-- The path law of random Chomp started from initial board `B`. -/
noncomputable def chompPathLaw (B : YoungDiagram) : Measure (ℕ → YoungDiagram) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac B) chompKernel

instance (B : YoungDiagram) : IsProbabilityMeasure (chompPathLaw B) := by
  rw [chompPathLaw]
  infer_instance

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem chompKernel_apply_of_ne_bot {B : YoungDiagram} (hB : B ≠ ⊥) :
    chompKernel B = (B.card : ℝ≥0∞)⁻¹ • ∑ D ∈ nextBoards B, Measure.dirac D := by
  ext1 s hs
  rw [chompKernel, Kernel.ofPMF_apply, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs,
    PMF.toOuterMeasure_apply, smul_apply, measure_finset_sum_apply]
  have hsum : (∑' D : YoungDiagram, s.indicator (chompStepPMF B) D) =
      ∑ D ∈ nextBoards B, s.indicator (fun _ ↦ (B.card : ℝ≥0∞)⁻¹) D := by
    rw [tsum_eq_sum (s := nextBoards B)]
    · refine Finset.sum_congr rfl fun D hD ↦ ?_
      by_cases hDs : D ∈ s
      · simp [hDs, chompStepPMF_apply_of_ne_bot hB, hD]
      · simp [hDs]
    · intro D hD
      by_cases hDs : D ∈ s
      · simp [hDs, chompStepPMF_apply_of_ne_bot hB, hD]
      · simp [hDs]
  rw [hsum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  by_cases hDs : D ∈ s <;> simp [hDs, Measure.dirac_apply' _ hs]

/-- Almost every trajectory of `chompPathLaw B` starts at `B` and takes only valid steps. -/
theorem ae_valid_chompPath (B : YoungDiagram) :
    ∀ᵐ ω ∂chompPathLaw B, ω 0 = B ∧ ∀ t : ℕ,
      (ω t = ⊥ → ω (t + 1) = ⊥) ∧ (ω t ≠ ⊥ → ω (t + 1) ∈ nextBoards (ω t)) := by
  have h0 : ∀ᵐ ω ∂chompPathLaw B, ω 0 = B := by
    rw [chompPathLaw]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero chompKernel B
  have hstep : ∀ t : ℕ, ∀ᵐ ω ∂chompPathLaw B,
      (ω t = ⊥ → ω (t + 1) = ⊥) ∧ (ω t ≠ ⊥ → ω (t + 1) ∈ nextBoards (ω t)) := by
    intro t
    have hpair : Measurable (fun ω : ℕ → YoungDiagram ↦ (ω t, ω (t + 1))) := by fun_prop
    have hs : MeasurableSet {p : YoungDiagram × YoungDiagram |
        (p.1 = ⊥ → p.2 = ⊥) ∧ (p.1 ≠ ⊥ → p.2 ∈ nextBoards p.1)} :=
      (Set.to_countable _).measurableSet
    rw [← ae_map_iff hpair.aemeasurable hs, chompPathLaw,
      TauCeti.Probability.markovChainLaw_map_pair_succ]
    refine (Measure.ae_compProd_iff hs).2 (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x = ⊥
    · subst hx
      rw [chompKernel, Kernel.ofPMF_apply, chompStepPMF_bot, PMF.toMeasure_pure]
      simp
    · have himg : ∀ᵐ y ∂chompKernel x, y ∈ nextBoards x := by
        rw [ae_iff, chompKernel_apply_of_ne_bot hx, smul_apply, measure_finset_sum_apply,
          smul_eq_mul, mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun D hD ↦ ?_
        rw [Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem]
        exact not_not.mpr hD
      filter_upwards [himg] with y hy
      exact ⟨fun h ↦ absurd h hx, fun _ ↦ hy⟩
  filter_upwards [h0, ae_all_iff.2 hstep] with ω hω0 hωs
  exact ⟨hω0, hωs⟩

/-- The Markov shift identity for `chompPathLaw B` when `B ≠ ⊥`: shifting a path by one step
yields the uniform average of `chompPathLaw D` over `D ∈ nextBoards B`. -/
theorem chompPathLaw_map_shift {B : YoungDiagram} (hB : B ≠ ⊥) :
    (chompPathLaw B).map (TauCeti.Probability.shift YoungDiagram) =
      (B.card : ℝ≥0∞)⁻¹ • ∑ D ∈ nextBoards B, chompPathLaw D := by
  rw [chompPathLaw]
  have h1 := Measure.markovChainLaw_map_shift_iterate (Measure.dirac B) chompKernel 1
  rw [Function.iterate_one] at h1
  rw [h1, pow_one, Measure.dirac_bind chompKernel.measurable, Measure.markovChainLaw_eq_comp,
    chompKernel_apply_of_ne_bot hB]
  ext1 s hs
  rw [Measure.bind_apply hs chompKernel.markovChainKernel.aemeasurable,
    smul_apply, measure_finset_sum_apply, lintegral_smul_measure,
    lintegral_finsetSum_measure]
  congr 1
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [lintegral_dirac' _ (Kernel.measurable_coe _ hs), chompPathLaw,
    Measure.markovChainLaw_eq_comp, Measure.dirac_bind chompKernel.markovChainKernel.measurable]

/-- The number of turns played in random Chomp along path `ω`: the first hitting time of the
empty board `⊥`, converted to `ℕ` (with `0` fallback if never hit). -/
noncomputable def chompTurns (ω : ℕ → YoungDiagram) : ℕ :=
  (MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0 ω).untopD 0

/-- Deterministically, any path starting at `B` and taking valid Chomp transitions hits `⊥` within
`B.card` steps, with `chompTurns ω ≤ B.card` and the one-step shift relation. -/
private theorem chompTurns_of_valid {B : YoungDiagram} {ω : ℕ → YoungDiagram}
    (h0 : ω 0 = B)
    (hstep : ∀ t : ℕ, (ω t = ⊥ → ω (t + 1) = ⊥) ∧ (ω t ≠ ⊥ → ω (t + 1) ∈ nextBoards (ω t))) :
    ω B.card = ⊥ ∧ chompTurns ω ≤ B.card ∧
      (B ≠ ⊥ → chompTurns ω = 1 + chompTurns (TauCeti.Probability.shift YoungDiagram ω)) := by
  have hdec : ∀ t : ℕ, ω t = ⊥ ∨ (ω t).card + t ≤ B.card := by
    intro t
    induction t with
    | zero => right; simp [h0]
    | succ t ih =>
      rcases ih with ht | ht
      · left; exact (hstep t).1 ht
      · by_cases ht' : ω t = ⊥
        · left; exact (hstep t).1 ht'
        · have hlt := card_lt_of_mem_nextBoards ((hstep t).2 ht')
          right
          omega
  have hbot : ω B.card = ⊥ := by
    rcases hdec B.card with h | h
    · exact h
    · have hcard0 : (ω B.card).card = 0 := Nat.eq_zero_of_le_zero (by omega)
      exact by_contra fun hne ↦ (ne_bot_iff_card_pos.mp hne).ne' hcard0
  have hhit_le : MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0 ω ≤
      (B.card : WithTop ℕ) :=
    MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le _) hbot
  have hne_top : MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0 ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hhit_le
  have hle : chompTurns ω ≤ B.card := by
    rw [chompTurns]
    lift MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0 ω to ℕ
      using hne_top with a
    exact WithTop.coe_le_coe.mp hhit_le
  refine ⟨hbot, hle, fun hB ↦ ?_⟩
  have hshift_bot : (TauCeti.Probability.shift YoungDiagram ω) B.card = ⊥ := by
    rcases hdec (B.card + 1) with h | h
    · simpa [TauCeti.Probability.shift_apply] using h
    · have hcard0 : (ω (B.card + 1)).card = 0 := Nat.eq_zero_of_le_zero (by omega)
      have h' : ω (B.card + 1) = ⊥ := by_contra fun hne ↦ (ne_bot_iff_card_pos.mp hne).ne' hcard0
      simpa [TauCeti.Probability.shift_apply] using h'
  have hshift_le : MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0
      (TauCeti.Probability.shift YoungDiagram ω) ≤ (B.card : WithTop ℕ) :=
    MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le _) hshift_bot
  have hshift_ne_top : MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0
      (TauCeti.Probability.shift YoungDiagram ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hshift_le
  set m := chompTurns (TauCeti.Probability.shift YoungDiagram ω)
  have hm_eq : (m : WithTop ℕ) = MeasureTheory.hittingAfter
      (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0
      (TauCeti.Probability.shift YoungDiagram ω) := by
    dsimp only [m]
    rw [chompTurns]
    lift MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0
        (TauCeti.Probability.shift YoungDiagram ω) to ℕ using hshift_ne_top with a
    rfl
  have hm_untop : (MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0
      (TauCeti.Probability.shift YoungDiagram ω)).untopA = m := by
    dsimp only [m]
    rw [chompTurns]
    lift MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0
        (TauCeti.Probability.shift YoungDiagram ω) to ℕ using hshift_ne_top with a
    rfl
  have hm_mem : (TauCeti.Probability.shift YoungDiagram ω) m = ⊥ := by
    have hmem := MeasureTheory.hittingAfter_mem_set
      (u := fun n (x : ℕ → YoungDiagram) ↦ x n) (s := {⊥}) (n := 0)
      (ω := TauCeti.Probability.shift YoungDiagram ω)
      ⟨B.card, Nat.zero_le _, hshift_bot⟩
    rwa [hm_untop, Set.mem_singleton_iff] at hmem
  have hm_min : ∀ j < 1 + m, ω j ≠ ⊥ := by
    intro j hj
    cases j with
    | zero => simpa [h0] using hB
    | succ j' =>
      have hj_lt : j' < m := by omega
      have hj' : (j' : WithTop ℕ) < MeasureTheory.hittingAfter
          (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0
          (TauCeti.Probability.shift YoungDiagram ω) := by
        rw [← hm_eq]
        exact WithTop.coe_lt_coe.mpr hj_lt
      exact MeasureTheory.notMem_of_lt_hittingAfter hj' (Nat.zero_le _)
  have hhit_eq : MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0 ω =
      ((1 + m : ℕ) : WithTop ℕ) := by
    refine le_antisymm ?_ ?_
    · exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le _)
        (by simpa [TauCeti.Probability.shift_apply, Nat.add_comm] using hm_mem)
    · refine le_of_not_gt fun hlt ↦ ?_
      set k := chompTurns ω
      have hk_eq : (k : WithTop ℕ) = MeasureTheory.hittingAfter
          (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0 ω := by
        dsimp only [k]
        rw [chompTurns]
        lift MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0 ω to ℕ
          using hne_top with a
        rfl
      have hk_untop : (MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n)
          {⊥} 0 ω).untopA = k := by
        dsimp only [k]
        rw [chompTurns]
        lift MeasureTheory.hittingAfter (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0 ω to ℕ
          using hne_top with a
        rfl
      have hk_mem : ω k = ⊥ := by
        have hmem := MeasureTheory.hittingAfter_mem_set
          (u := fun n (x : ℕ → YoungDiagram) ↦ x n) (s := {⊥}) (n := 0) (ω := ω)
          ⟨B.card, Nat.zero_le _, hbot⟩
        rwa [hk_untop, Set.mem_singleton_iff] at hmem
      have hk_lt : k < 1 + m := by
        rw [← hk_eq] at hlt
        exact WithTop.coe_lt_coe.mp hlt
      exact hm_min k hk_lt hk_mem
  rw [chompTurns, hhit_eq]
  rfl

/-- Almost surely under `chompPathLaw B`, the turn count is at most `B.card`. -/
theorem ae_chompTurns_le_card (B : YoungDiagram) :
    ∀ᵐ ω ∂chompPathLaw B, chompTurns ω ≤ B.card := by
  filter_upwards [ae_valid_chompPath B] with ω ⟨h0, hstep⟩
  exact (chompTurns_of_valid h0 hstep).2.1

/-- Almost surely under `chompPathLaw B` for `B ≠ ⊥`, `chompTurns` shifts by `+ 1`. -/
theorem ae_chompTurns_shift {B : YoungDiagram} (hB : B ≠ ⊥) :
    ∀ᵐ ω ∂chompPathLaw B,
      chompTurns ω = 1 + chompTurns (TauCeti.Probability.shift YoungDiagram ω) := by
  filter_upwards [ae_valid_chompPath B] with ω ⟨h0, hstep⟩
  exact (chompTurns_of_valid h0 hstep).2.2 hB

/-- Almost surely under `chompPathLaw ⊥`, `chompTurns ω = 0`. -/
theorem ae_chompTurns_bot :
    ∀ᵐ ω ∂chompPathLaw ⊥, chompTurns ω = 0 := by
  filter_upwards [ae_chompTurns_le_card ⊥] with ω hω
  have hcard0 : (⊥ : YoungDiagram).card = 0 := by simp
  rw [hcard0] at hω
  exact Nat.eq_zero_of_le_zero hω

/-- Measurability of `chompTurns` on path space. -/
theorem measurable_chompTurns : Measurable chompTurns := by
  have hm : Measurable (MeasureTheory.hittingAfter
      (fun n (x : ℕ → YoungDiagram) ↦ x n) {⊥} 0) :=
    (MeasureTheory.Filtration.adapted_piLE.isStoppingTime_hittingAfter
      (f := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ YoungDiagram))
      (measurableSet_singleton ⊥)).measurable'
  exact (measurable_of_countable (WithTop.untopD 0)).comp hm

/-- The probability distribution of the turn count starting from Chomp board `B`. -/
noncomputable def chompTurnsLaw (B : YoungDiagram) : Measure ℕ :=
  (chompPathLaw B).map chompTurns

instance (B : YoungDiagram) : IsProbabilityMeasure (chompTurnsLaw B) := by
  rw [chompTurnsLaw]
  infer_instance

/-- `chompTurnsLaw ⊥` is the point mass at `0`. -/
@[simp]
theorem chompTurnsLaw_bot : chompTurnsLaw ⊥ = Measure.dirac 0 := by
  rw [chompTurnsLaw]
  refine Measure.ext_of_singleton fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    rw [Measure.map_apply measurable_chompTurns (measurableSet_singleton 0)]
    have hpre : chompPathLaw ⊥ (chompTurns ⁻¹' {0}) = chompPathLaw ⊥ Set.univ := by
      apply measure_congr
      filter_upwards [ae_chompTurns_bot] with ω hω
      simp [hω]
    rw [hpre, measure_univ, Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp
  · rw [Measure.map_apply measurable_chompTurns (measurableSet_singleton n)]
    have hpre : chompPathLaw ⊥ (chompTurns ⁻¹' {n}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_chompTurns_bot] with ω hω
      simp [hω, Ne.symm hn]
    rw [hpre, Measure.dirac_apply' _ (measurableSet_singleton n)]
    simp [hn]

/-- For a nonempty board `B`, `chompTurnsLaw B {0} = 0`. -/
@[simp]
theorem chompTurnsLaw_zero_of_ne_bot {B : YoungDiagram} (hB : B ≠ ⊥) :
    chompTurnsLaw B {0} = 0 := by
  rw [chompTurnsLaw, Measure.map_apply measurable_chompTurns (measurableSet_singleton 0),
    measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_chompTurns_shift hB] with ω hω
  simp [hω]

/-- One-step recursion for the turn-count distribution `chompTurnsLaw`. -/
theorem chompTurnsLaw_succ_of_ne_bot {B : YoungDiagram} (hB : B ≠ ⊥) (t : ℕ) :
    chompTurnsLaw B {t + 1} = (B.card : ℝ≥0∞)⁻¹ * ∑ D ∈ nextBoards B, chompTurnsLaw D {t} := by
  rw [chompTurnsLaw, Measure.map_apply measurable_chompTurns (measurableSet_singleton (t + 1))]
  have hcongr : chompPathLaw B (chompTurns ⁻¹' {t + 1}) =
      chompPathLaw B ((chompTurns ∘ TauCeti.Probability.shift YoungDiagram) ⁻¹' {t}) := by
    apply measure_congr
    filter_upwards [ae_chompTurns_shift hB] with ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, hω]
    rw [Nat.add_comm 1, Nat.add_right_cancel_iff]
  rw [hcongr, Set.preimage_comp, ← Measure.map_apply TauCeti.Probability.measurable_shift
      (measurable_chompTurns (measurableSet_singleton t)),
    chompPathLaw_map_shift hB, smul_apply, measure_finset_sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [chompTurnsLaw, Measure.map_apply measurable_chompTurns (measurableSet_singleton t)]

/-- One-step recursion for the turn-count distribution of single-row Chomp (`rowBoard n`). -/
theorem chompTurnsLaw_rowBoard_succ {n : ℕ} (hn : 0 < n) (t : ℕ) :
    chompTurnsLaw (rowBoard n) {t + 1} =
      (n : ℝ≥0∞)⁻¹ * ∑ r ∈ Finset.range n, chompTurnsLaw (rowBoard r) {t} := by
  have hne : rowBoard n ≠ ⊥ := ne_bot_iff_card_pos.mpr (by simpa using hn)
  rw [chompTurnsLaw_succ_of_ne_bot hne t, card_rowBoard, nextBoards_rowBoard,
    Finset.sum_image (fun a _ b _ h ↦ rowBoard_injective h)]

/-- The expected number of turns in random Chomp starting from board `B`. -/
noncomputable def expectedTurns (B : YoungDiagram) : ℝ :=
  ∫ ω, (chompTurns ω : ℝ) ∂chompPathLaw B

/-- The probability that the next player to move (Player 1) wins in random Chomp starting from `B`,
which is the probability that the total number of turns is even. -/
noncomputable def winProb (B : YoungDiagram) : ℝ :=
  (chompPathLaw B).real {ω | Even (chompTurns ω)}

/-- `chompTurns` as a real function is integrable under `chompPathLaw B`. -/
theorem integrable_chompTurns (B : YoungDiagram) :
    Integrable (fun ω ↦ (chompTurns ω : ℝ)) (chompPathLaw B) := by
  refine Integrable.of_bound
    ((measurable_from_top.comp measurable_chompTurns).aestronglyMeasurable) (B.card : ℝ) ?_
  filter_upwards [ae_chompTurns_le_card B] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω

/-- Expected number of turns from the empty board is `0`. -/
@[simp]
theorem expectedTurns_bot : expectedTurns ⊥ = 0 := by
  rw [expectedTurns]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_chompTurns_bot] with ω hω
  simp [hω]

/-- First-player win probability from the empty board is `1`. -/
@[simp]
theorem winProb_bot : winProb ⊥ = 1 := by
  rw [winProb, measureReal_def]
  have h1 : chompPathLaw ⊥ {ω | Even (chompTurns ω)} = chompPathLaw ⊥ Set.univ := by
    apply measure_congr
    filter_upwards [ae_chompTurns_bot] with ω hω
    simp [hω]
  rw [h1, measure_univ, ENNReal.toReal_one]

/-- Markov recurrence for expected number of turns: for `B ≠ ⊥`,
`𝔼[B] = 1 + (1 / |B|) ∑_{D ⋖ B} 𝔼[D]`. -/
theorem expectedTurns_succ {B : YoungDiagram} (hB : B ≠ ⊥) :
    expectedTurns B = 1 + (B.card : ℝ)⁻¹ * ∑ D ∈ nextBoards B, expectedTurns D := by
  rw [expectedTurns]
  have hae : (fun ω ↦ (chompTurns ω : ℝ)) =ᵐ[chompPathLaw B]
      (fun ω ↦ 1 + (chompTurns (TauCeti.Probability.shift YoungDiagram ω) : ℝ)) := by
    filter_upwards [ae_chompTurns_shift hB] with ω hω
    rw [hω]
    push_cast
    ring
  have hint_shift : Integrable
      (fun ω ↦ (chompTurns (TauCeti.Probability.shift YoungDiagram ω) : ℝ)) (chompPathLaw B) := by
    refine Integrable.of_bound
      ((measurable_from_top.comp
        (measurable_chompTurns.comp TauCeti.Probability.measurable_shift)).aestronglyMeasurable)
      (B.card : ℝ) ?_
    filter_upwards [ae_chompTurns_le_card B, ae_chompTurns_shift hB] with ω hle hsh
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by omega : chompTurns (TauCeti.Probability.shift YoungDiagram ω) ≤ B.card)
  rw [integral_congr_ae hae, integral_add (integrable_const 1) hint_shift, integral_const,
    probReal_univ, one_smul]
  congr 1
  have hmap : ∫ ω, (chompTurns (TauCeti.Probability.shift YoungDiagram ω) : ℝ)
        ∂chompPathLaw B =
      ∫ ω, (chompTurns ω : ℝ)
        ∂((chompPathLaw B).map (TauCeti.Probability.shift YoungDiagram)) :=
    (integral_map TauCeti.Probability.measurable_shift.aemeasurable
      (measurable_from_top.comp measurable_chompTurns).aestronglyMeasurable).symm
  rw [hmap, chompPathLaw_map_shift hB, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul,
    integral_finsetSum_measure (fun D _ ↦ integrable_chompTurns D)]
  rfl

/-- Markov recurrence for first-player win probability: for `B ≠ ⊥`,
`P(B) = (1 / |B|) ∑_{D ⋖ B} (1 - P(D))`. -/
theorem winProb_succ {B : YoungDiagram} (hB : B ≠ ⊥) :
    winProb B = (B.card : ℝ)⁻¹ * ∑ D ∈ nextBoards B, (1 - winProb D) := by
  rw [winProb, measureReal_def]
  have hev : chompPathLaw B {ω | Even (chompTurns ω)} =
      chompPathLaw B {ω | ¬ Even (chompTurns (TauCeti.Probability.shift YoungDiagram ω))} := by
    apply measure_congr
    filter_upwards [ae_chompTurns_shift hB] with ω hω
    rw [hω, Nat.add_comm 1, Nat.even_add_one]
  have hm_even : MeasurableSet {ω : ℕ → YoungDiagram | Even (chompTurns ω)} :=
    measurable_chompTurns (Set.to_countable {n : ℕ | Even n}).measurableSet
  have hm_odd : MeasurableSet {ω : ℕ → YoungDiagram | ¬ Even (chompTurns ω)} := hm_even.compl
  rw [hev]
  have hpre : {ω : ℕ → YoungDiagram |
        ¬ Even (chompTurns (TauCeti.Probability.shift YoungDiagram ω))} =
      TauCeti.Probability.shift YoungDiagram ⁻¹'
        {ω : ℕ → YoungDiagram | ¬ Even (chompTurns ω)} := rfl
  rw [hpre, ← Measure.map_apply TauCeti.Probability.measurable_shift hm_odd,
    chompPathLaw_map_shift hB, smul_apply, measure_finset_sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hc : {ω : ℕ → YoungDiagram | ¬ Even (chompTurns ω)} =
        {ω : ℕ → YoungDiagram | Even (chompTurns ω)}ᶜ := rfl
    rw [hc, measure_compl hm_even (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top _ _),
      measure_univ, ENNReal.toReal_one]
    rfl
  · intro D _
    exact measure_ne_top _ _

/-- `expectedTurns` expressed directly via `chompTurnsLaw`. -/
theorem expectedTurns_eq_integral_chompTurnsLaw (B : YoungDiagram) :
    expectedTurns B = ∫ t, (t : ℝ) ∂chompTurnsLaw B := by
  rw [expectedTurns, chompTurnsLaw,
    integral_map measurable_chompTurns.aemeasurable measurable_from_top.aestronglyMeasurable]

/-- `winProb` expressed directly via `chompTurnsLaw`. -/
theorem winProb_eq_chompTurnsLaw_even (B : YoungDiagram) :
    winProb B = (chompTurnsLaw B).real {t : ℕ | Even t} := by
  rw [winProb, chompTurnsLaw, measureReal_def, measureReal_def,
    Measure.map_apply measurable_chompTurns (Set.to_countable _).measurableSet]
  rfl

end RandomChompChain

section ExpectedLength

/-- The expected number of turns in random Chomp starting from board `B` equals
`∑_{(i, j) ∈ B} 1 / ((i + 1)(j + 1))`. -/
theorem expectedTurns_eq_sum_cells (B : YoungDiagram) :
    expectedTurns B = ∑ c ∈ B.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ := by
  induction hn : B.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hB : B = ⊥
    · subst hB
      simp
    have hcard_pos : 0 < B.card := ne_bot_iff_card_pos.mp hB
    have hcard_ne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    rw [expectedTurns_succ hB]
    have hih : ∑ D ∈ nextBoards B, expectedTurns D =
        ∑ D ∈ nextBoards B, ∑ c ∈ D.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ := by
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      exact ih D.card (hn ▸ card_lt_of_mem_nextBoards hD) D rfl
    rw [hih]
    have hswap : (∑ D ∈ nextBoards B, ∑ c ∈ D.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹) =
        ∑ c ∈ B.cells,
          ∑ _D ∈ (nextBoards B).filter (fun D ↦ c ∈ D), ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ := by
      have hsub : ∀ D ∈ nextBoards B, D.cells ⊆ B.cells := by
        intro D hD c hc
        obtain ⟨p, _, rfl⟩ := mem_nextBoards_iff.mp hD
        exact (mem_chompMove_iff.mp hc).1
      calc
        ∑ D ∈ nextBoards B, ∑ c ∈ D.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹
          = ∑ D ∈ nextBoards B, ∑ c ∈ B.cells,
              if c ∈ D then ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun D hD ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext c
            simp only [Finset.mem_filter, YoungDiagram.mem_cells]
            exact ⟨fun hc ↦ ⟨hsub D hD hc, hc⟩, fun h ↦ h.2⟩
        _ = ∑ c ∈ B.cells, ∑ D ∈ nextBoards B,
              if c ∈ D then ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ else 0 :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_filter]
    rw [hswap]
    have hinner : (∑ c ∈ B.cells,
          ∑ _D ∈ (nextBoards B).filter (fun D ↦ c ∈ D), ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹) =
        ∑ c ∈ B.cells,
          ((B.card : ℝ) * ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ - 1) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul,
        card_filter_mem_nextBoards ((YoungDiagram.mem_cells c).mp hc)]
      have hle : (c.1 + 1) * (c.2 + 1) ≤ B.card := by
        have hsub : (Finset.range (c.1 + 1) ×ˢ Finset.range (c.2 + 1)) ⊆ B.cells := by
          rintro ⟨p, q⟩ hpq
          simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hpq
          exact (YoungDiagram.mem_cells (p, q)).mpr (B.up_left_mem hpq.1 hpq.2 hc)
        simpa [YoungDiagram.card] using Finset.card_le_card hsub
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hpos : ((c.1 : ℝ) + 1) * ((c.2 : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    change 1 + (B.card : ℝ)⁻¹ * ((B.card : ℝ) * ∑ c ∈ B.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ -
      (B.card : ℝ)) = _
    field_simp [hcard_ne]
    ring

/-- Rectangle specialization: the expected number of turns starting from an `m × n` rectangular
board is `H_m * H_n`. -/
theorem expectedTurns_rectBoard (m n : ℕ) :
    expectedTurns (rectBoard m n) = (harmonic m : ℝ) * (harmonic n : ℝ) := by
  rw [expectedTurns_eq_sum_cells, cells_rectBoard, Finset.sum_product]
  have hharm (k : ℕ) :
      ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹ = (harmonic k : ℝ) := by
    simp [harmonic]
  simp_rw [mul_inv, ← Finset.mul_sum, ← Finset.sum_mul, hharm]

/-- Expected number of turns starting from a single-row board of `n` cells is `H_n`. -/
theorem expectedTurns_rowBoard (n : ℕ) :
    expectedTurns (rowBoard n) = (harmonic n : ℝ) := by
  have h1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
  rw [rowBoard_def, expectedTurns_rectBoard, h1, one_mul]

/-- The lexicographic rank of a cell `c` in board `B`: number of cells `(p, q) ∈ B` preceding or
equal to `c` in lexicographic order. -/
private def lexRank (B : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (B.cells.filter fun p ↦ p.1 < c.1 ∨ (p.1 = c.1 ∧ p.2 ≤ c.2)).card

private theorem prod_add_one_le_lexRank {B : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ B) :
    (c.1 + 1) * (c.2 + 1) ≤ lexRank B c := by
  have hsub : (Finset.range (c.1 + 1) ×ˢ Finset.range (c.2 + 1)) ⊆
      B.cells.filter (fun p ↦ p.1 < c.1 ∨ (p.1 = c.1 ∧ p.2 ≤ c.2)) := by
    rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_filter,
      YoungDiagram.mem_cells] at hpq ⊢
    refine ⟨B.up_left_mem hpq.1 hpq.2 hc, ?_⟩
    rcases lt_or_eq_of_le hpq.1 with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hpq.2⟩
  simpa [lexRank] using Finset.card_le_card hsub

private theorem lexRank_injOn (B : YoungDiagram) :
    Set.InjOn (lexRank B) (B.cells : Set (ℕ × ℕ)) := by
  have htot : ∀ c₁ ∈ B.cells, ∀ c₂ ∈ B.cells, c₁ ≠ c₂ →
      (c₁.1 < c₂.1 ∨ (c₁.1 = c₂.1 ∧ c₁.2 < c₂.2)) ∨
      (c₂.1 < c₁.1 ∨ (c₂.1 = c₁.1 ∧ c₂.2 < c₁.2)) := by
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lt_trichotomy b₁ b₂ with hblt | rfl | hbgt
      · exact Or.inl (Or.inr ⟨rfl, hblt⟩)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr ⟨rfl, hbgt⟩)
    · exact Or.inr (Or.inl hgt)
  have hlt_rank : ∀ c₁ c₂, c₁ ∈ B.cells → c₂ ∈ B.cells →
      (c₁.1 < c₂.1 ∨ (c₁.1 = c₂.1 ∧ c₁.2 < c₂.2)) → lexRank B c₁ < lexRank B c₂ := by
    intro c₁ c₂ _ hc₂ hord
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨c₂, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨hc₂, Or.inr ⟨trivial, le_rfl⟩⟩
      · simp only [Finset.mem_filter, not_and]
        intro _ h
        rcases hord with h1 | ⟨h1, h2⟩ <;> rcases h with h' | ⟨h', h''⟩ <;> omega
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      rcases hord with h1 | ⟨h1, h2⟩ <;> rcases hp.2 with h' | ⟨h', h''⟩ <;>
        first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩
  intro c₁ hc₁ c₂ hc₂ heq
  by_contra hne
  rcases htot c₁ hc₁ c₂ hc₂ hne with h12 | h21
  · exact (hlt_rank c₁ c₂ hc₁ hc₂ h12).ne heq
  · exact (hlt_rank c₂ c₁ hc₂ hc₁ h21).ne heq.symm

private theorem lexRank_mapsTo (B : YoungDiagram) :
    Set.MapsTo (lexRank B) (B.cells : Set (ℕ × ℕ)) (Finset.Icc 1 B.card : Set ℕ) := by
  intro c hc
  simp only [Finset.mem_coe, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · have := prod_add_one_le_lexRank ((YoungDiagram.mem_cells c).mp hc)
    exact le_trans (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) this
  · exact Finset.card_filter_le _ _

/-- Lower bound on expected game length: every Chomp board with `N` cells has expected game
length at least `H_N`, with equality attained by `rowBoard N`. -/
theorem harmonic_le_expectedTurns (B : YoungDiagram) :
    (harmonic B.card : ℝ) ≤ expectedTurns B := by
  rw [expectedTurns_eq_sum_cells, harmonic_eq_sum_Icc, Rat.cast_sum]
  have hbij : Set.BijOn (lexRank B) (B.cells : Set (ℕ × ℕ)) (Finset.Icc 1 B.card : Set ℕ) := by
    refine ⟨lexRank_mapsTo B, lexRank_injOn B, ?_⟩
    have hcard : (B.cells.image (lexRank B)).card = (Finset.Icc 1 B.card).card := by
      rw [Finset.card_image_of_injOn (lexRank_injOn B), Nat.card_Icc, Nat.add_sub_cancel,
        YoungDiagram.card]
    have himg_sub : B.cells.image (lexRank B) ⊆ Finset.Icc 1 B.card := by
      intro r hr
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
      exact lexRank_mapsTo B hc
    have heq : B.cells.image (lexRank B) = Finset.Icc 1 B.card :=
      Finset.eq_of_subset_of_card_le himg_sub hcard.ge
    intro r hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (heq ▸ hr)
    exact ⟨c, hc, rfl⟩
  have hsum_eq : ∑ c ∈ B.cells, (lexRank B c : ℝ)⁻¹ =
      ∑ r ∈ Finset.Icc 1 B.card, (r : ℝ)⁻¹ :=
    Finset.sum_bij (fun c _ ↦ lexRank B c) (fun c hc ↦ hbij.mapsTo hc)
      (fun c₁ hc₁ c₂ hc₂ h ↦ hbij.injOn hc₁ hc₂ h)
      (fun r hr ↦ by simpa using hbij.surjOn hr) (fun _ _ ↦ rfl)
  push_cast
  calc
    ∑ r ∈ Finset.Icc 1 B.card, (r : ℝ)⁻¹
      = ∑ c ∈ B.cells, (lexRank B c : ℝ)⁻¹ := hsum_eq.symm
    _ ≤ ∑ c ∈ B.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ := by
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hpos : (0 : ℝ) < (c.1 + 1 : ℝ) * (c.2 + 1 : ℝ) := by positivity
      refine inv_anti₀ hpos ?_
      exact_mod_cast prod_add_one_le_lexRank ((YoungDiagram.mem_cells c).mp hc)

end ExpectedLength

end Papers.arxiv_2401_16670
