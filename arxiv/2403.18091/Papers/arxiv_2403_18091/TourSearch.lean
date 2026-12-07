module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah K. Schaumann, Abhishake Kundu, Juan
   C. Pina-Pardo, Matthias Winkenbach, Ricardo A. Gatica, Stephan M. Wagner, Timothy I. Matis,
   "The flying sidekick traveling salesman problem with multiple drops: A simple and effective
   heuristic approach", arXiv:2403.18091 (v4), https://arxiv.org/abs/2403.18091. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18091.ShortestPath
public import Papers.arxiv_2403_18091.TourOperators

/-!
# MD-SPP-H Composite Neighborhood Search, Perturbations, and Objective Monotonicity

Formalization of the iterative local search and perturbation dynamics of the Multi-Drop Shortest
Path Problem-Based Heuristic (MD-SPP-H), the relative percentage completion-time savings metric,
and concrete operator-separation and eight-customer tour-neighbor witnesses, from Schaumann et al.
(`arXiv:2403.18091v4`), proved under standard Lean axioms.

## Main declarations

- **Composite neighborhood and perturbation operators**:
  - `Papers.«arxiv-2403.18091».compositeTourNeighborhood`,
    `Papers.«arxiv-2403.18091».card_compositeTourNeighborhood_le`,
    `Papers.«arxiv-2403.18091».isBigO_card_compositeTourNeighborhood`: union of the `1-p`, `2-p`,
    and `2-opt` neighborhoods with `3 * n ^ 2` and $\mathcal{O}(n^2)$ cardinality bounds.
  - `Papers.«arxiv-2403.18091».smallPerturbation`,
    `Papers.«arxiv-2403.18091».smallPerturbation_comm_of_disjoint`,
    `Papers.«arxiv-2403.18091».IsIntraSubsequenceSwap`,
    `Papers.«arxiv-2403.18091».bigPerturbation`,
    `Papers.«arxiv-2403.18091».bigPerturbation_apply_outside`: two-reversal small perturbation and
    best-so-far restart big perturbation with intra-subsequence two-point swap mutations.
- **MD-SPP-H iterative search and best-so-far monotonicity**:
  - `Papers.«arxiv-2403.18091».tourSplitObjective`, `Papers.«arxiv-2403.18091».bestNeighborTour`,
    `Papers.«arxiv-2403.18091».bestNeighborTour_eq_self_iff_localOpt`,
    `Papers.«arxiv-2403.18091».tourSplitObjective_bestNeighborTour_lt_iff`: exact MD-SPP tour
    evaluation, composite neighborhood improvement, and local-optimality characterization.
  - `Papers.«arxiv-2403.18091».TourSearchIter`, `Papers.«arxiv-2403.18091».initTourSearch`,
    `Papers.«arxiv-2403.18091».stepTourSearch`, `Papers.«arxiv-2403.18091».runTourSearch`,
    `Papers.«arxiv-2403.18091».tourSplitObjective_bsfTour_step_le`,
    `Papers.«arxiv-2403.18091».tourSplitObjective_bsfTour_runTourSearch_le`,
    `Papers.«arxiv-2403.18091».tourSplitObjective_bsfTour_runTourSearch_le_tsp`: full MD-SPP-H
    iteration with threshold-controlled small/big perturbations and monotonic best-so-far bounds.
- **Relative percentage savings and concrete tour witnesses**:
  - `Papers.«arxiv-2403.18091».relativeSavingsPct`,
    `Papers.«arxiv-2403.18091».relativeSavingsPct_pos_iff`,
    `Papers.«arxiv-2403.18091».relativeSavingsPct_le_hundred`: relative percentage improvement
    metric $\Delta = \frac{z_{\mathrm{ref}} - z_{\mathrm{val}}}{z_{\mathrm{ref}}} \times 100$.
  - `Papers.«arxiv-2403.18091».neighborhood_operators_pairwise_incomparable_fin4`,
    `Papers.«arxiv-2403.18091».illustrative_subsequence_neighbors_mem_onePointNeighborhood`:
    pairwise operator non-inclusion on `Fin 4` and one-step relocate reachability on `Fin 8`.

## Source correspondence

- `\label{fig:heuristic}` (`02_Mainmatter/3_Heuristic.tex`, lines 41–51): `tourSplitObjective`,
  `bestNeighborTour`, `TourSearchIter`, `initTourSearch`, `stepTourSearch`, `runTourSearch`,
  `tourSplitObjective_bsfTour_step_le`, `tourSplitObjective_bsfTour_runTourSearch_le`,
  `tourSplitObjective_bsfTour_runTourSearch_le_tsp`.
- `\label{tab:example_partition_node}` (`02_Mainmatter/3_Heuristic.tex`, lines 70–97):
  `illustrative_subsequence_neighbors_mem_onePointNeighborhood`.
- `\label{sec:4.3}` (`02_Mainmatter/3_Heuristic.tex`, lines 227–252):
  `compositeTourNeighborhood`, `card_compositeTourNeighborhood_le`,
  `isBigO_card_compositeTourNeighborhood`, `smallPerturbation`,
  `smallPerturbation_comm_of_disjoint`, `IsIntraSubsequenceSwap`, `bigPerturbation`,
  `bigPerturbation_apply_outside`, `stepTourSearch_perturbation_of_localOpt`,
  `bestNeighborTour_eq_self_iff_localOpt`, `tourSplitObjective_bestNeighborTour_lt_iff`,
  `neighborhood_operators_pairwise_incomparable_fin4`.
- `\label{sec:heuristic_performance}` and `\label{sec:num_exp}` (`02_Mainmatter/4_Results.tex`,
  lines 13–22 and 337–342): `relativeSavingsPct`, `relativeSavingsPct_pos_iff`,
  `relativeSavingsPct_le_hundred`.

-/

@[expose] public section

namespace Papers.arxiv_2403_18091

open Asymptotics

/-! ### Composite Neighborhood and Perturbation Operators -/

/-- Composite local search neighborhood combining the one-point relocate (`1-p`), two-point swap
(`2-p`), and 2-opt segment-reversal (`2-opt`) neighborhoods around a customer tour `σ`. -/
def compositeTourNeighborhood {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  onePointNeighborhood σ ∪ twoPointNeighborhood σ ∪ twoOptNeighborhood σ

theorem compositeTourNeighborhood_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    compositeTourNeighborhood σ =
      onePointNeighborhood σ ∪ twoPointNeighborhood σ ∪ twoOptNeighborhood σ := rfl

@[simp, grind =]
theorem mem_compositeTourNeighborhood_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    τ ∈ compositeTourNeighborhood σ ↔
      τ ∈ onePointNeighborhood σ ∨ τ ∈ twoPointNeighborhood σ ∨ τ ∈ twoOptNeighborhood σ := by
  rw [compositeTourNeighborhood_def, Finset.mem_union, Finset.mem_union, or_assoc]

/-- The one-point relocate neighborhood is contained in `compositeTourNeighborhood σ`. -/
theorem subset_compositeTourNeighborhood_onePoint {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    onePointNeighborhood σ ⊆ compositeTourNeighborhood σ :=
  fun _ h ↦ mem_compositeTourNeighborhood_iff.mpr (Or.inl h)

/-- The two-point swap neighborhood is contained in `compositeTourNeighborhood σ`. -/
theorem subset_compositeTourNeighborhood_twoPoint {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    twoPointNeighborhood σ ⊆ compositeTourNeighborhood σ :=
  fun _ h ↦ mem_compositeTourNeighborhood_iff.mpr (Or.inr (Or.inl h))

/-- The 2-opt segment-reversal neighborhood is contained in `compositeTourNeighborhood σ`. -/
theorem subset_compositeTourNeighborhood_twoOpt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    twoOptNeighborhood σ ⊆ compositeTourNeighborhood σ :=
  fun _ h ↦ mem_compositeTourNeighborhood_iff.mpr (Or.inr (Or.inr h))

/-- Every tour on `n ≥ 1` customers belongs to its own composite local search neighborhood. -/
theorem self_mem_compositeTourNeighborhood {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ compositeTourNeighborhood σ :=
  subset_compositeTourNeighborhood_onePoint σ (self_mem_onePointNeighborhood hn σ)

/-- The composite tour neighborhood around any customer tour on `n` customers has cardinality at
most `3 * n ^ 2`. -/
theorem card_compositeTourNeighborhood_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (compositeTourNeighborhood σ).card ≤ 3 * n ^ 2 := by
  calc
    (compositeTourNeighborhood σ).card
      ≤ (onePointNeighborhood σ ∪ twoPointNeighborhood σ).card +
          (twoOptNeighborhood σ).card := Finset.card_union_le _ _
    _ ≤ (onePointNeighborhood σ).card + (twoPointNeighborhood σ).card +
          (twoOptNeighborhood σ).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ n ^ 2 + n ^ 2 + n ^ 2 :=
        Nat.add_le_add
          (Nat.add_le_add (card_onePointNeighborhood_le σ) (card_twoPointNeighborhood_le_sq σ))
          (card_twoOptNeighborhood_le_sq σ)
    _ = 3 * n ^ 2 := by ring

/-- For any family of customer tours `σ n : Equiv.Perm (Fin n)`, the cardinality of
`compositeTourNeighborhood (σ n)` grows as `O(n ^ 2)`. -/
theorem isBigO_card_compositeTourNeighborhood (σ : ∀ n : ℕ, Equiv.Perm (Fin n)) :
    (fun n : ℕ ↦ ((compositeTourNeighborhood (σ n)).card : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨3, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hle : ((compositeTourNeighborhood (σ n)).card : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
    exact_mod_cast card_compositeTourNeighborhood_le (σ n)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact hle

/-- Small perturbation operator: applies two sequential 2-opt subsequence reversals `(a₁, b₁)` and
`(a₂, b₂)` to diversify a customer tour `σ`. -/
def smallPerturbation {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  twoOptReverse a₂ b₂ (twoOptReverse a₁ b₁ σ)

theorem smallPerturbation_def {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (σ : Equiv.Perm (Fin n)) :
    smallPerturbation a₁ b₁ a₂ b₂ σ = twoOptReverse a₂ b₂ (twoOptReverse a₁ b₁ σ) := rfl

@[simp, grind =]
theorem smallPerturbation_self_left {n : ℕ} (a a₂ b₂ : Fin n) (σ : Equiv.Perm (Fin n)) :
    smallPerturbation a a a₂ b₂ σ = twoOptReverse a₂ b₂ σ := by simp [smallPerturbation_def]

@[simp, grind =]
theorem smallPerturbation_self_right {n : ℕ} (a₁ b₁ a : Fin n) (σ : Equiv.Perm (Fin n)) :
    smallPerturbation a₁ b₁ a a σ = twoOptReverse a₁ b₁ σ := by simp [smallPerturbation_def]

@[simp, grind =]
theorem smallPerturbation_cancel {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    smallPerturbation a b a b σ = σ := by simp [smallPerturbation_def]

@[simp, grind =]
theorem smallPerturbation_inv {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (σ : Equiv.Perm (Fin n)) :
    smallPerturbation a₂ b₂ a₁ b₁ (smallPerturbation a₁ b₁ a₂ b₂ σ) = σ := by
  simp [smallPerturbation_def]

/-- When the two reversed segments `[min a₁ b₁, max a₁ b₁]` and `[min a₂ b₂, max a₂ b₂]` are
disjoint (`max a₁ b₁ < min a₂ b₂`), the two sequential 2-opt reversals in `smallPerturbation`
commute. -/
theorem smallPerturbation_comm_of_disjoint {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n}
    (hdisj : max a₁ b₁ < min a₂ b₂) (σ : Equiv.Perm (Fin n)) :
    smallPerturbation a₁ b₁ a₂ b₂ σ = smallPerturbation a₂ b₂ a₁ b₁ σ := by
  refine Equiv.ext fun p ↦ ?_
  simp only [smallPerturbation_def, twoOptReverse_apply]
  congr 1
  rcases lt_or_ge p (min a₂ b₂) with hp₂ | hp₂
  · rw [segmentReversePerm_apply_of_lt_min hp₂]
    have himg : segmentReversePerm a₁ b₁ p < min a₂ b₂ := by
      rcases lt_or_ge p (min a₁ b₁) with hp₁ | hp₁
      · rwa [segmentReversePerm_apply_of_lt_min hp₁]
      · rcases le_or_gt p (max a₁ b₁) with hp₁' | hp₁'
        · rw [segmentReversePerm_apply_of_mem hp₁ hp₁']
          simp only [Fin.lt_def, Fin.le_def] at hdisj hp₁ hp₁' ⊢; omega
        · rwa [segmentReversePerm_apply_of_max_lt hp₁']
    exact (segmentReversePerm_apply_of_lt_min himg).symm
  · have hp₁ : max a₁ b₁ < p := lt_of_lt_of_le hdisj hp₂
    rw [segmentReversePerm_apply_of_max_lt hp₁]
    rcases le_or_gt p (max a₂ b₂) with hp₂' | hp₂'
    · have himg : max a₁ b₁ < segmentReversePerm a₂ b₂ p := by
        rw [segmentReversePerm_apply_of_mem hp₂ hp₂']
        simp only [Fin.lt_def, Fin.le_def] at hdisj hp₂ hp₂' ⊢; omega
      exact segmentReversePerm_apply_of_max_lt himg
    · rw [segmentReversePerm_apply_of_max_lt hp₂', segmentReversePerm_apply_of_max_lt hp₁]

/-- Intra-subsequence swap condition: both swapped positions `pq.1` and `pq.2` lie inside the
first subsequence `[min a₁ b₁, max a₁ b₁]` or both lie inside the second subsequence
`[min a₂ b₂, max a₂ b₂]`. -/
def IsIntraSubsequenceSwap {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (pq : Fin n × Fin n) : Prop :=
  (min a₁ b₁ ≤ pq.1 ∧ pq.1 ≤ max a₁ b₁ ∧ min a₁ b₁ ≤ pq.2 ∧ pq.2 ≤ max a₁ b₁) ∨
    (min a₂ b₂ ≤ pq.1 ∧ pq.1 ≤ max a₂ b₂ ∧ min a₂ b₂ ≤ pq.2 ∧ pq.2 ≤ max a₂ b₂)

theorem isIntraSubsequenceSwap_def {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (pq : Fin n × Fin n) :
    IsIntraSubsequenceSwap a₁ b₁ a₂ b₂ pq ↔
      (min a₁ b₁ ≤ pq.1 ∧ pq.1 ≤ max a₁ b₁ ∧ min a₁ b₁ ≤ pq.2 ∧ pq.2 ≤ max a₁ b₁) ∨
        (min a₂ b₂ ≤ pq.1 ∧ pq.1 ≤ max a₂ b₂ ∧ min a₂ b₂ ≤ pq.2 ∧ pq.2 ≤ max a₂ b₂) :=
  Iff.rfl

/-- Decidability of `IsIntraSubsequenceSwap`. -/
instance instDecidableIsIntraSubsequenceSwap {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (pq : Fin n × Fin n) :
    Decidable (IsIntraSubsequenceSwap a₁ b₁ a₂ b₂ pq) := by
  unfold IsIntraSubsequenceSwap
  infer_instance

/-- Big perturbation operator: restarts from the best-so-far customer tour `bsf`, applies
`smallPerturbation a₁ b₁ a₂ b₂`, and then mutates the tour by sequentially applying each
intra-subsequence swap in `swaps` (ignoring any pair outside or across the two subsequences). -/
def bigPerturbation {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (swaps : List (Fin n × Fin n))
    (bsf : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  swaps.foldl
    (fun τ pq ↦
      if IsIntraSubsequenceSwap a₁ b₁ a₂ b₂ pq then twoPointSwap pq.1 pq.2 τ else τ)
    (smallPerturbation a₁ b₁ a₂ b₂ bsf)

theorem bigPerturbation_def {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (swaps : List (Fin n × Fin n))
    (bsf : Equiv.Perm (Fin n)) :
    bigPerturbation a₁ b₁ a₂ b₂ swaps bsf =
      swaps.foldl
        (fun τ pq ↦
          if IsIntraSubsequenceSwap a₁ b₁ a₂ b₂ pq then twoPointSwap pq.1 pq.2 τ else τ)
        (smallPerturbation a₁ b₁ a₂ b₂ bsf) := rfl

@[simp, grind =]
theorem bigPerturbation_nil {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (bsf : Equiv.Perm (Fin n)) :
    bigPerturbation a₁ b₁ a₂ b₂ [] bsf = smallPerturbation a₁ b₁ a₂ b₂ bsf := rfl

@[simp, grind =]
theorem bigPerturbation_singleton {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (pq : Fin n × Fin n)
    (bsf : Equiv.Perm (Fin n)) :
    bigPerturbation a₁ b₁ a₂ b₂ [pq] bsf =
      if IsIntraSubsequenceSwap a₁ b₁ a₂ b₂ pq then
        twoPointSwap pq.1 pq.2 (smallPerturbation a₁ b₁ a₂ b₂ bsf)
      else smallPerturbation a₁ b₁ a₂ b₂ bsf := rfl

/-- Evaluating `bigPerturbation` on a single intra-subsequence swap `pq`. -/
theorem bigPerturbation_singleton_of_intra {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n} {pq : Fin n × Fin n}
    (hpq : IsIntraSubsequenceSwap a₁ b₁ a₂ b₂ pq) (bsf : Equiv.Perm (Fin n)) :
    bigPerturbation a₁ b₁ a₂ b₂ [pq] bsf =
      twoPointSwap pq.1 pq.2 (smallPerturbation a₁ b₁ a₂ b₂ bsf) := by
  simp [hpq]

@[simp, grind =]
theorem bigPerturbation_append_singleton {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n)
    (swaps : List (Fin n × Fin n)) (pq : Fin n × Fin n) (bsf : Equiv.Perm (Fin n)) :
    bigPerturbation a₁ b₁ a₂ b₂ (swaps ++ [pq]) bsf =
      if IsIntraSubsequenceSwap a₁ b₁ a₂ b₂ pq then
        twoPointSwap pq.1 pq.2 (bigPerturbation a₁ b₁ a₂ b₂ swaps bsf)
      else bigPerturbation a₁ b₁ a₂ b₂ swaps bsf := by
  simp [bigPerturbation_def]

/-- Every tour position `p` outside both `[min a₁ b₁, max a₁ b₁]` and `[min a₂ b₂, max a₂ b₂]`
is fixed by `bigPerturbation a₁ b₁ a₂ b₂ swaps bsf`. -/
theorem bigPerturbation_apply_outside {n : ℕ} {a₁ b₁ a₂ b₂ p : Fin n}
    (h₁ : ¬ (min a₁ b₁ ≤ p ∧ p ≤ max a₁ b₁))
    (h₂ : ¬ (min a₂ b₂ ≤ p ∧ p ≤ max a₂ b₂))
    (swaps : List (Fin n × Fin n)) (bsf : Equiv.Perm (Fin n)) :
    bigPerturbation a₁ b₁ a₂ b₂ swaps bsf p = bsf p := by
  induction swaps using List.reverseRecOn with
  | nil =>
    simp only [bigPerturbation_nil, smallPerturbation_def]
    have hrev₂ : twoOptReverse a₂ b₂ (twoOptReverse a₁ b₁ bsf) p = twoOptReverse a₁ b₁ bsf p := by
      rcases lt_or_ge p (min a₂ b₂) with hlt | hge
      · exact twoOptReverse_apply_of_lt_min hlt _
      · exact twoOptReverse_apply_of_max_lt (lt_of_not_ge fun hle ↦ h₂ ⟨hge, hle⟩) _
    have hrev₁ : twoOptReverse a₁ b₁ bsf p = bsf p := by
      rcases lt_or_ge p (min a₁ b₁) with hlt | hge
      · exact twoOptReverse_apply_of_lt_min hlt _
      · exact twoOptReverse_apply_of_max_lt (lt_of_not_ge fun hle ↦ h₁ ⟨hge, hle⟩) _
    rw [hrev₂, hrev₁]
  | append_singleton swaps pq ih =>
    rw [bigPerturbation_append_singleton]
    split_ifs with hpq
    · have hne1 : p ≠ pq.1 := by
        rintro rfl
        rcases hpq with h | h
        · exact h₁ ⟨h.1, h.2.1⟩
        · exact h₂ ⟨h.1, h.2.1⟩
      have hne2 : p ≠ pq.2 := by
        rintro rfl
        rcases hpq with h | h
        · exact h₁ ⟨h.2.2.1, h.2.2.2⟩
        · exact h₂ ⟨h.2.2.1, h.2.2.2⟩
      rw [twoPointSwap_apply_of_ne hne1 hne2, ih]
    · exact ih

/-! ### MD-SPP-H Iterative Search and Objective Monotonicity -/

/-- Split objective value of a customer tour `σ`, equal to the optimal MD-SPP completion time
along the re-indexed truck and drone travel-time matrices induced by `σ`. -/
noncomputable def tourSplitObjective {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  mdSppOptimalCompletionTime (tourTime tLoc σ) (tourTime dLoc σ) D E

theorem tourSplitObjective_def {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) :
    tourSplitObjective tLoc dLoc D E σ =
      mdSppOptimalCompletionTime (tourTime tLoc σ) (tourTime dLoc σ) D E := rfl

/-- For every customer tour `σ`, its MD-SPP split objective never exceeds the truck-only TSP tour
completion time of `σ`. -/
theorem tourSplitObjective_le_tspTourCompletionTime {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) :
    tourSplitObjective tLoc dLoc D E σ ≤ tspTourCompletionTime (tourTime tLoc σ) :=
  mdSppOptimalCompletionTime_le_tspTourCompletionTime (tourTime tLoc σ) (tourTime dLoc σ) D E

/-- Every customer tour `σ` admits a shortest MD-SPP tour partition attaining
`tourSplitObjective tLoc dLoc D E σ`. -/
theorem exists_isShortestTourPartition_tourSplitObjective {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) :
    ∃ P : List (PartitionSegment n),
      IsShortestTourPartition (tourTime tLoc σ) (tourTime dLoc σ) D E P ∧
        partitionCompletionTime (tourTime tLoc σ) (tourTime dLoc σ) P =
          tourSplitObjective tLoc dLoc D E σ := by
  obtain ⟨P, hP⟩ := exists_isShortestTourPartition (tourTime tLoc σ) (tourTime dLoc σ) D E
  exact ⟨P, hP, hP.2⟩

private lemma finset_exists_mem_eq_inf' {α β : Type*} [LinearOrder β]
    {s : Finset α} (hs : s.Nonempty) (f : α → β) :
    ∃ a ∈ s, s.inf' hs f = f a := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton c => exact ⟨c, Finset.mem_singleton_self c, rfl⟩
  | cons c s _ hs ih =>
    rcases ih with ⟨b, hb, h'⟩
    rw [Finset.inf'_cons hs, h']
    cases le_total (f b) (f c) with
    | inl h => exact ⟨b, Finset.mem_cons_of_mem hb, inf_of_le_right h⟩
    | inr h => exact ⟨c, Finset.mem_cons_self c s, inf_of_le_left h⟩

private lemma compositeTourNeighborhood_eq_empty_of_zero (σ : Equiv.Perm (Fin 0)) :
    compositeTourNeighborhood σ = ∅ := by
  ext τ
  simp only [mem_compositeTourNeighborhood_iff, mem_onePointNeighborhood_iff,
    mem_twoPointNeighborhood_iff, mem_twoOptNeighborhood_iff, Finset.notMem_empty, iff_false]
  rintro (⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩) <;> exact Fin.elim0 a

/-- For `1 ≤ n`, `compositeTourNeighborhood σ` contains a neighbor attaining the minimum of
`tourSplitObjective tLoc dLoc D E` across the composite neighborhood. -/
theorem exists_mem_compositeTourNeighborhood_inf' {n : ℕ} (hn : 1 ≤ n)
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) :
    ∃ τ ∈ compositeTourNeighborhood σ,
      (compositeTourNeighborhood σ).inf' ⟨σ, self_mem_compositeTourNeighborhood hn σ⟩
        (tourSplitObjective tLoc dLoc D E) = tourSplitObjective tLoc dLoc D E τ :=
  finset_exists_mem_eq_inf' ⟨σ, self_mem_compositeTourNeighborhood hn σ⟩
    (tourSplitObjective tLoc dLoc D E)

/-- Improvement-phase selector of MD-SPP-H: explores `compositeTourNeighborhood σ` and returns a
neighbor attaining the minimum of `tourSplitObjective tLoc dLoc D E` whenever a strictly improving
neighbor exists, and retains `σ` otherwise. -/
noncomputable def bestNeighborTour {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := by
  classical
  exact if hn : 1 ≤ n then
    let hne : (compositeTourNeighborhood σ).Nonempty :=
      ⟨σ, self_mem_compositeTourNeighborhood hn σ⟩
    if (compositeTourNeighborhood σ).inf' hne (tourSplitObjective tLoc dLoc D E) <
        tourSplitObjective tLoc dLoc D E σ then
      (exists_mem_compositeTourNeighborhood_inf' hn tLoc dLoc D E σ).choose
    else σ
  else σ

/-- When `1 ≤ n`, `bestNeighborTour` always belongs to `compositeTourNeighborhood σ`. -/
theorem bestNeighborTour_mem_compositeTourNeighborhood {n : ℕ} (hn : 1 ≤ n)
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) :
    bestNeighborTour tLoc dLoc D E σ ∈ compositeTourNeighborhood σ := by
  classical
  dsimp only [bestNeighborTour]
  split_ifs
  · exact (exists_mem_compositeTourNeighborhood_inf' hn tLoc dLoc D E σ).choose_spec.1
  · exact self_mem_compositeTourNeighborhood hn σ

/-- Exploring the composite neighborhood never worsens the MD-SPP split objective. -/
theorem tourSplitObjective_bestNeighborTour_le {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) :
    tourSplitObjective tLoc dLoc D E (bestNeighborTour tLoc dLoc D E σ) ≤
      tourSplitObjective tLoc dLoc D E σ := by
  classical
  dsimp only [bestNeighborTour]
  split_ifs with hn hlt
  · have hspec := (exists_mem_compositeTourNeighborhood_inf' hn tLoc dLoc D E σ).choose_spec.2
    rw [← hspec]
    exact le_of_lt hlt
  · exact le_rfl
  · exact le_rfl

/-- `bestNeighborTour` achieves a split objective at most that of every neighbor in
`compositeTourNeighborhood σ`. -/
theorem tourSplitObjective_bestNeighborTour_le_of_mem {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ)
    {σ τ : Equiv.Perm (Fin n)} (hτ : τ ∈ compositeTourNeighborhood σ) :
    tourSplitObjective tLoc dLoc D E (bestNeighborTour tLoc dLoc D E σ) ≤
      tourSplitObjective tLoc dLoc D E τ := by
  classical
  dsimp only [bestNeighborTour]
  split_ifs with hn hlt
  · have hinf_le := Finset.inf'_le (tourSplitObjective tLoc dLoc D E) hτ
    have hspec := (exists_mem_compositeTourNeighborhood_inf' hn tLoc dLoc D E σ).choose_spec.2
    rw [← hspec]
    exact hinf_le
  · exact (not_lt.mp hlt).trans (Finset.inf'_le (tourSplitObjective tLoc dLoc D E) hτ)
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [compositeTourNeighborhood_eq_empty_of_zero] at hτ
    exact absurd hτ (Finset.notMem_empty τ)

/-- Local-optimality characterization: `bestNeighborTour` leaves `σ` unchanged if and only if `σ`
is a local optimum with respect to the composite `1-p`, `2-p`, and `2-opt` neighborhood. -/
theorem bestNeighborTour_eq_self_iff_localOpt {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) :
    bestNeighborTour tLoc dLoc D E σ = σ ↔
      ∀ τ ∈ compositeTourNeighborhood σ,
        tourSplitObjective tLoc dLoc D E σ ≤ tourSplitObjective tLoc dLoc D E τ := by
  classical
  constructor
  · intro heq τ hτ
    have hle := tourSplitObjective_bestNeighborTour_le_of_mem tLoc dLoc D E hτ
    rwa [heq] at hle
  · intro hloc
    dsimp only [bestNeighborTour]
    split_ifs with hn hlt
    · have hge := Finset.le_inf' ⟨σ, self_mem_compositeTourNeighborhood hn σ⟩ _ hloc
      exact absurd hlt (not_lt_of_ge hge)
    · rfl
    · rfl

/-- Strict improvement characterization: `bestNeighborTour` strictly decreases `tourSplitObjective`
if and only if `compositeTourNeighborhood σ` contains a strictly better tour. -/
theorem tourSplitObjective_bestNeighborTour_lt_iff {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) :
    tourSplitObjective tLoc dLoc D E (bestNeighborTour tLoc dLoc D E σ) <
        tourSplitObjective tLoc dLoc D E σ ↔
      ∃ τ ∈ compositeTourNeighborhood σ,
        tourSplitObjective tLoc dLoc D E τ < tourSplitObjective tLoc dLoc D E σ := by
  by_cases hn : 1 ≤ n
  · refine ⟨fun hlt ↦ ⟨bestNeighborTour tLoc dLoc D E σ,
      bestNeighborTour_mem_compositeTourNeighborhood hn tLoc dLoc D E σ, hlt⟩, ?_⟩
    rintro ⟨τ, hτ, hlt⟩
    exact lt_of_le_of_lt (tourSplitObjective_bestNeighborTour_le_of_mem tLoc dLoc D E hτ) hlt
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [bestNeighborTour, compositeTourNeighborhood_eq_empty_of_zero]

/-- Iteration record for MD-SPP-H tracking the current customer tour, the best-so-far (`bsfTour`)
customer tour, the consecutive small-perturbation counter since the last improvement, and the
consecutive non-improving iteration counter. -/
@[ext]
structure TourSearchIter (n : ℕ) where
  /-- Current TSP customer tour entering the composite neighborhood improvement phase. -/
  currentTour : Equiv.Perm (Fin n)
  /-- Best-so-far TSP customer tour discovered up to the current iteration. -/
  bsfTour : Equiv.Perm (Fin n)
  /-- Number of consecutive small perturbations executed without improvement. -/
  smallPerturbCount : ℕ
  /-- Number of consecutive iterations without improvement. -/
  noImproveCount : ℕ
  deriving DecidableEq

/-- Initial MD-SPP-H iteration record starting from an initial TSP tour `σ₀` as both current
benchmark tour and best-so-far tour. -/
def initTourSearch {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) : TourSearchIter n := ⟨σ₀, σ₀, 0, 0⟩

@[simp, grind =] theorem initTourSearch_currentTour {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) :
    (initTourSearch σ₀).currentTour = σ₀ := rfl
@[simp, grind =] theorem initTourSearch_bsfTour {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) :
    (initTourSearch σ₀).bsfTour = σ₀ := rfl
@[simp, grind =] theorem initTourSearch_smallPerturbCount {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) :
    (initTourSearch σ₀).smallPerturbCount = 0 := rfl
@[simp, grind =] theorem initTourSearch_noImproveCount {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) :
    (initTourSearch σ₀).noImproveCount = 0 := rfl

/-- Single iteration of MD-SPP-H:
1. Explores the composite neighborhood via `σ' := bestNeighborTour tLoc dLoc D E it.currentTour`.
2. Updates `bsf'` whenever `σ'` strictly improves upon `it.bsfTour`.
3. If `σ'` strictly improved upon `it.currentTour`, retains `σ'` for the next iteration and resets
   `noImproveCount` (and `smallPerturbCount` if `bsf'` improved).
4. Otherwise enters the perturbation phase: executes `bigPerturbation` from `bsf'` and resets
   `smallPerturbCount` when `η ≤ it.smallPerturbCount` (after `η` small perturbations without
   subsequent improvement), or executes `smallPerturbation` on `it.currentTour` and increments
   `smallPerturbCount` when `it.smallPerturbCount < η`. -/
noncomputable def stepTourSearch {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (η : ℕ) (a₁ b₁ a₂ b₂ : Fin n) (swaps : List (Fin n × Fin n))
    (it : TourSearchIter n) : TourSearchIter n :=
  let σ' := bestNeighborTour tLoc dLoc D E it.currentTour
  let bsfImproved :=
    tourSplitObjective tLoc dLoc D E σ' < tourSplitObjective tLoc dLoc D E it.bsfTour
  let bsf' := if bsfImproved then σ' else it.bsfTour
  if tourSplitObjective tLoc dLoc D E σ' < tourSplitObjective tLoc dLoc D E it.currentTour then
    ⟨σ', bsf', if bsfImproved then 0 else it.smallPerturbCount, 0⟩
  else if η ≤ it.smallPerturbCount then
    ⟨bigPerturbation a₁ b₁ a₂ b₂ swaps bsf', bsf', 0, it.noImproveCount + 1⟩
  else
    ⟨smallPerturbation a₁ b₁ a₂ b₂ it.currentTour, bsf', it.smallPerturbCount + 1,
      it.noImproveCount + 1⟩

/-- Explicit update formula for the best-so-far tour across one MD-SPP-H iteration. -/
theorem bsfTour_stepTourSearch {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (η : ℕ) (a₁ b₁ a₂ b₂ : Fin n) (swaps : List (Fin n × Fin n))
    (it : TourSearchIter n) :
    (stepTourSearch tLoc dLoc D E η a₁ b₁ a₂ b₂ swaps it).bsfTour =
      if tourSplitObjective tLoc dLoc D E (bestNeighborTour tLoc dLoc D E it.currentTour) <
          tourSplitObjective tLoc dLoc D E it.bsfTour then
        bestNeighborTour tLoc dLoc D E it.currentTour
      else it.bsfTour := by
  dsimp only [stepTourSearch]; split_ifs <;> rfl

/-- At every MD-SPP-H iteration, the updated best-so-far objective equals the minimum of the
improvement-phase objective and the prior best-so-far objective. -/
theorem tourSplitObjective_bsfTour_step_eq_min {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (η : ℕ)
    (a₁ b₁ a₂ b₂ : Fin n) (swaps : List (Fin n × Fin n)) (it : TourSearchIter n) :
    tourSplitObjective tLoc dLoc D E
        (stepTourSearch tLoc dLoc D E η a₁ b₁ a₂ b₂ swaps it).bsfTour =
      min (tourSplitObjective tLoc dLoc D E (bestNeighborTour tLoc dLoc D E it.currentTour))
        (tourSplitObjective tLoc dLoc D E it.bsfTour) := by
  rw [bsfTour_stepTourSearch]; split_ifs with hlt
  · exact (min_eq_left (le_of_lt hlt)).symm
  · exact (min_eq_right (not_lt.mp hlt)).symm

/-- Best-so-far objective monotonicity: `tourSplitObjective` on `bsfTour` is monotonically
non-increasing across every MD-SPP-H iteration, including small and big perturbation steps. -/
theorem tourSplitObjective_bsfTour_step_le {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (η : ℕ) (a₁ b₁ a₂ b₂ : Fin n) (swaps : List (Fin n × Fin n))
    (it : TourSearchIter n) :
    tourSplitObjective tLoc dLoc D E
        (stepTourSearch tLoc dLoc D E η a₁ b₁ a₂ b₂ swaps it).bsfTour ≤
      tourSplitObjective tLoc dLoc D E it.bsfTour := by
  rw [tourSplitObjective_bsfTour_step_eq_min]; exact min_le_right _ _

/-- After one MD-SPP-H iteration from `it`, `bsfTour` has split objective at most that of every
neighbor in `compositeTourNeighborhood it.currentTour`. -/
theorem tourSplitObjective_bsfTour_step_le_of_mem {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (η : ℕ)
    (a₁ b₁ a₂ b₂ : Fin n) (swaps : List (Fin n × Fin n)) (it : TourSearchIter n)
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ compositeTourNeighborhood it.currentTour) :
    tourSplitObjective tLoc dLoc D E
        (stepTourSearch tLoc dLoc D E η a₁ b₁ a₂ b₂ swaps it).bsfTour ≤
      tourSplitObjective tLoc dLoc D E τ := by
  rw [tourSplitObjective_bsfTour_step_eq_min]
  exact min_le_of_left_le (tourSplitObjective_bestNeighborTour_le_of_mem tLoc dLoc D E hτ)

/-- When `it.currentTour` is a composite local optimum, `stepTourSearch` enters the perturbation
phase (`noImproveCount` increments by `1`), executing `bigPerturbation` if
`η ≤ it.smallPerturbCount` and `smallPerturbation` otherwise. -/
theorem stepTourSearch_perturbation_of_localOpt {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (η : ℕ)
    (a₁ b₁ a₂ b₂ : Fin n) (swaps : List (Fin n × Fin n)) (it : TourSearchIter n)
    (hloc : ∀ τ ∈ compositeTourNeighborhood it.currentTour,
      tourSplitObjective tLoc dLoc D E it.currentTour ≤ tourSplitObjective tLoc dLoc D E τ) :
    let step := stepTourSearch tLoc dLoc D E η a₁ b₁ a₂ b₂ swaps it
    step.noImproveCount = it.noImproveCount + 1 ∧
      (if η ≤ it.smallPerturbCount then
        step.currentTour = bigPerturbation a₁ b₁ a₂ b₂ swaps step.bsfTour ∧
          step.smallPerturbCount = 0
      else
        step.currentTour = smallPerturbation a₁ b₁ a₂ b₂ it.currentTour ∧
          step.smallPerturbCount = it.smallPerturbCount + 1) := by
  have heq := (bestNeighborTour_eq_self_iff_localOpt tLoc dLoc D E it.currentTour).mpr hloc
  have hnotlt : ¬ (tourSplitObjective tLoc dLoc D E
      (bestNeighborTour tLoc dLoc D E it.currentTour) <
      tourSplitObjective tLoc dLoc D E it.currentTour) := by
    rw [heq]; exact lt_irrefl _
  dsimp only [stepTourSearch]; split_ifs <;> simp

/-- Multi-step execution of MD-SPP-H starting from initial tour `σ₀` across a finite schedule of
perturbation parameters `((a₁, b₁), (a₂, b₂), swaps)` with small-perturbation threshold `η`. -/
noncomputable def runTourSearch {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (η : ℕ) (σ₀ : Equiv.Perm (Fin n))
    (moves : List ((Fin n × Fin n) × (Fin n × Fin n) × List (Fin n × Fin n))) :
    TourSearchIter n :=
  moves.foldl
    (fun it mv ↦ stepTourSearch tLoc dLoc D E η mv.1.1 mv.1.2 mv.2.1.1 mv.2.1.2 mv.2.2 it)
    (initTourSearch σ₀)

@[simp, grind =]
theorem runTourSearch_nil {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (η : ℕ) (σ₀ : Equiv.Perm (Fin n)) :
    runTourSearch tLoc dLoc D E η σ₀ [] = initTourSearch σ₀ := rfl

@[simp, grind =]
theorem runTourSearch_append_singleton {n : ℕ} (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D : ℕ) (E : ℝ) (η : ℕ) (σ₀ : Equiv.Perm (Fin n))
    (moves : List ((Fin n × Fin n) × (Fin n × Fin n) × List (Fin n × Fin n)))
    (mv : (Fin n × Fin n) × (Fin n × Fin n) × List (Fin n × Fin n)) :
    runTourSearch tLoc dLoc D E η σ₀ (moves ++ [mv]) =
      stepTourSearch tLoc dLoc D E η mv.1.1 mv.1.2 mv.2.1.1 mv.2.1.2 mv.2.2
        (runTourSearch tLoc dLoc D E η σ₀ moves) := by
  simp [runTourSearch]

private lemma tourSplitObjective_bsfTour_foldl_le {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (η : ℕ)
    (moves : List ((Fin n × Fin n) × (Fin n × Fin n) × List (Fin n × Fin n)))
    (it : TourSearchIter n) :
    tourSplitObjective tLoc dLoc D E
        (moves.foldl
          (fun acc mv ↦
            stepTourSearch tLoc dLoc D E η mv.1.1 mv.1.2 mv.2.1.1 mv.2.1.2 mv.2.2 acc)
          it).bsfTour ≤
      tourSplitObjective tLoc dLoc D E it.bsfTour := by
  induction moves generalizing it with
  | nil => exact le_rfl
  | cons mv rest ih =>
    exact (ih _).trans
      (tourSplitObjective_bsfTour_step_le tLoc dLoc D E η
        mv.1.1 mv.1.2 mv.2.1.1 mv.2.1.2 mv.2.2 it)

/-- Multi-step MD-SPP-H guarantee: for any perturbation schedule `moves`, the returned best-so-far
tour `bsfTour` achieves split objective at most that of the initial TSP tour `σ₀`. -/
theorem tourSplitObjective_bsfTour_runTourSearch_le {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (η : ℕ)
    (σ₀ : Equiv.Perm (Fin n))
    (moves : List ((Fin n × Fin n) × (Fin n × Fin n) × List (Fin n × Fin n))) :
    tourSplitObjective tLoc dLoc D E (runTourSearch tLoc dLoc D E η σ₀ moves).bsfTour ≤
      tourSplitObjective tLoc dLoc D E σ₀ :=
  tourSplitObjective_bsfTour_foldl_le tLoc dLoc D E η moves (initTourSearch σ₀)

/-- Multi-step MD-SPP-H vs. TSP guarantee: for any perturbation schedule `moves`, the returned
best-so-far split objective never exceeds the truck-only TSP completion time of `σ₀`. -/
theorem tourSplitObjective_bsfTour_runTourSearch_le_tsp {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (η : ℕ)
    (σ₀ : Equiv.Perm (Fin n))
    (moves : List ((Fin n × Fin n) × (Fin n × Fin n) × List (Fin n × Fin n))) :
    tourSplitObjective tLoc dLoc D E (runTourSearch tLoc dLoc D E η σ₀ moves).bsfTour ≤
      tspTourCompletionTime (tourTime tLoc σ₀) :=
  (tourSplitObjective_bsfTour_runTourSearch_le tLoc dLoc D E η σ₀ moves).trans
    (tourSplitObjective_le_tspTourCompletionTime tLoc dLoc D E σ₀)

/-- Whenever at least one iteration is executed (`moves ≠ []`), the best-so-far tour returned by
`runTourSearch` dominates every neighbor `τ ∈ compositeTourNeighborhood σ₀` of the initial tour. -/
theorem tourSplitObjective_bsfTour_runTourSearch_le_of_mem_composite {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (η : ℕ)
    (σ₀ : Equiv.Perm (Fin n))
    {moves : List ((Fin n × Fin n) × (Fin n × Fin n) × List (Fin n × Fin n))}
    (hmoves : moves ≠ []) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ compositeTourNeighborhood σ₀) :
    tourSplitObjective tLoc dLoc D E (runTourSearch tLoc dLoc D E η σ₀ moves).bsfTour ≤
      tourSplitObjective tLoc dLoc D E τ := by
  cases moves with
  | nil => exact absurd rfl hmoves
  | cons mv rest =>
    exact (tourSplitObjective_bsfTour_foldl_le tLoc dLoc D E η rest _).trans
      (tourSplitObjective_bsfTour_step_le_of_mem tLoc dLoc D E η
        mv.1.1 mv.1.2 mv.2.1.1 mv.2.1.2 mv.2.2 (initTourSearch σ₀) hτ)

/-! ### Relative Percentage Savings Metric -/

/-- Relative percentage difference / completion-time savings metric `(zRef - zVal) / zRef * 100`
comparing an evaluated objective `zVal` against a positive reference objective `zRef` (such as a
benchmark heuristic objective or truck-only TSP completion time). -/
noncomputable def relativeSavingsPct (zRef zVal : ℝ) : ℝ := (zRef - zVal) / zRef * 100

theorem relativeSavingsPct_def (zRef zVal : ℝ) :
    relativeSavingsPct zRef zVal = (zRef - zVal) / zRef * 100 := rfl

@[simp, grind =]
theorem relativeSavingsPct_self (zRef : ℝ) : relativeSavingsPct zRef zRef = 0 := by
  simp [relativeSavingsPct_def]

/-- For a strictly positive reference value `0 < zRef`, `relativeSavingsPct zRef zVal` is strictly
positive if and only if `zVal < zRef`. -/
theorem relativeSavingsPct_pos_iff {zRef zVal : ℝ} (hz : 0 < zRef) :
    0 < relativeSavingsPct zRef zVal ↔ zVal < zRef := by
  rw [relativeSavingsPct_def]
  constructor
  · intro h
    have hdiv : 0 < (zRef - zVal) / zRef := by linarith
    have hsub : 0 < (zRef - zVal) / zRef * zRef := mul_pos hdiv hz
    rw [div_mul_cancel₀ _ hz.ne'] at hsub
    linarith
  · intro h
    have hdiv : 0 < (zRef - zVal) / zRef := div_pos (sub_pos.mpr h) hz
    linarith

/-- For a strictly positive reference value `0 < zRef`, `relativeSavingsPct zRef zVal` is
nonnegative if and only if `zVal ≤ zRef`. -/
theorem relativeSavingsPct_nonneg_iff {zRef zVal : ℝ} (hz : 0 < zRef) :
    0 ≤ relativeSavingsPct zRef zVal ↔ zVal ≤ zRef := by
  rw [relativeSavingsPct_def]
  constructor
  · intro h
    have hdiv : 0 ≤ (zRef - zVal) / zRef := by linarith
    have hsub : 0 ≤ (zRef - zVal) / zRef * zRef := mul_nonneg hdiv hz.le
    rw [div_mul_cancel₀ _ hz.ne'] at hsub
    linarith
  · intro h
    have hdiv : 0 ≤ (zRef - zVal) / zRef := div_nonneg (sub_nonneg.mpr h) hz.le
    linarith

/-- When `0 < zRef` and `0 ≤ zVal`, relative completion-time savings never exceed `100` percent. -/
theorem relativeSavingsPct_le_hundred {zRef zVal : ℝ} (hz : 0 < zRef) (hval : 0 ≤ zVal) :
    relativeSavingsPct zRef zVal ≤ 100 := by
  rw [relativeSavingsPct_def]
  have hle : (zRef - zVal) / zRef ≤ 1 := (div_le_one hz).mpr (by linarith)
  linarith

/-- Decreasing the evaluated objective `z₁ ≤ z₂` under a positive reference `0 < zRef` weakly
increases `relativeSavingsPct`. -/
theorem relativeSavingsPct_le_relativeSavingsPct_of_le {zRef z₁ z₂ : ℝ}
    (hz : 0 < zRef) (h₁₂ : z₁ ≤ z₂) :
    relativeSavingsPct zRef z₂ ≤ relativeSavingsPct zRef z₁ := by
  rw [relativeSavingsPct_def, relativeSavingsPct_def]
  have hdiv : (zRef - z₂) / zRef ≤ (zRef - z₁) / zRef :=
    div_le_div_of_nonneg_right (by linarith) hz.le
  linarith

/-! ### Concrete Separation and Illustrative Tour Witnesses -/

/-- Full 2-opt reversal of `(0, 1, 2, 3)` on `Fin 4` maps `(0, 1, 2, 3)` to `(3, 2, 1, 0)`. -/
theorem twoOptReverse_fin4_full_reversal :
    let τ := twoOptReverse (0 : Fin 4) (3 : Fin 4) (1 : Equiv.Perm (Fin 4))
    τ 0 = 3 ∧ τ 1 = 2 ∧ τ 2 = 1 ∧ τ 3 = 0 := by
  decide

/-- On `Fin 4`, the full reversal `twoOptReverse 0 3 1 = (3, 2, 1, 0)` moves all four positions and
is therefore unreachable by any single two-point swap `twoPointSwap a b 1`. -/
theorem twoOptReverse_fin4_not_mem_twoPointNeighborhood :
    twoOptReverse (0 : Fin 4) (3 : Fin 4) (1 : Equiv.Perm (Fin 4)) ∉
      twoPointNeighborhood (1 : Equiv.Perm (Fin 4)) := by
  rw [mem_twoPointNeighborhood_iff]; push Not; decide

/-- On `Fin 4`, the full reversal `twoOptReverse 0 3 1 = (3, 2, 1, 0)` is unreachable by any single
one-point relocate move `onePointRelocate a b 1`. -/
theorem twoOptReverse_fin4_not_mem_onePointNeighborhood :
    twoOptReverse (0 : Fin 4) (3 : Fin 4) (1 : Equiv.Perm (Fin 4)) ∉
      onePointNeighborhood (1 : Equiv.Perm (Fin 4)) := by
  rw [mem_onePointNeighborhood_iff]; push Not; decide

/-- Complete pairwise non-inclusion among the three neighborhood operators `1-p`, `2-p`, and
`2-opt` around the identity tour on `Fin 4`:
- `onePointRelocate 0 2 1` (`(1, 2, 0, 3)`) belongs only to `onePointNeighborhood 1`;
- `twoPointSwap 0 3 1` (`(3, 1, 2, 0)`) belongs only to `twoPointNeighborhood 1`;
- `twoOptReverse 0 3 1` (`(3, 2, 1, 0)`) belongs only to `twoOptNeighborhood 1`. -/
theorem neighborhood_operators_pairwise_incomparable_fin4 :
    let e : Equiv.Perm (Fin 4) := 1
    let τ₁ := onePointRelocate 0 2 e
    let τ₂ := twoPointSwap 0 3 e
    let τ₃ := twoOptReverse 0 3 e
    (τ₁ ∈ onePointNeighborhood e ∧ τ₁ ∉ twoPointNeighborhood e ∧ τ₁ ∉ twoOptNeighborhood e) ∧
    (τ₂ ∈ twoPointNeighborhood e ∧ τ₂ ∉ onePointNeighborhood e ∧ τ₂ ∉ twoOptNeighborhood e) ∧
    (τ₃ ∈ twoOptNeighborhood e ∧ τ₃ ∉ onePointNeighborhood e ∧ τ₃ ∉ twoPointNeighborhood e) := by
  refine ⟨⟨onePointRelocate_mem_onePointNeighborhood 0 2 1, ?_, ?_⟩,
    ⟨twoPointSwap_mem_twoPointNeighborhood 0 3 1, ?_, ?_⟩,
    ⟨twoOptReverse_mem_twoOptNeighborhood 0 3 1,
      twoOptReverse_fin4_not_mem_onePointNeighborhood,
      twoOptReverse_fin4_not_mem_twoPointNeighborhood⟩⟩
  · rw [mem_twoPointNeighborhood_iff]; push Not; decide
  · rw [mem_twoOptNeighborhood_iff]; push Not; decide
  · rw [mem_onePointNeighborhood_iff]; push Not; decide
  · rw [mem_twoOptNeighborhood_iff]; push Not; decide

/-- On an eight-customer tour indexed `0..7` (representing customers `1..8`, with subsequence
`(4, 5, 6, 7, 8)` at 0-based positions `3, 4, 5, 6, 7`), all four non-partitioned truck-drone
customer orderings `(4, 6, 5, 7, 8)`, `(4, 7, 5, 6, 8)`, `(4, 5, 7, 6, 8)`, and `(4, 6, 7, 5, 8)`
are generated in a single `onePointRelocate` step from the base tour `1 : Equiv.Perm (Fin 8)`. -/
theorem illustrative_subsequence_neighbors_mem_onePointNeighborhood :
    let e : Equiv.Perm (Fin 8) := 1
    let τ_46578 := onePointRelocate 4 5 e
    let τ_47568 := onePointRelocate 6 4 e
    let τ_45768 := onePointRelocate 5 6 e
    let τ_46758 := onePointRelocate 4 6 e
    (τ_46578 ∈ onePointNeighborhood e ∧
      (τ_46578 3, τ_46578 4, τ_46578 5, τ_46578 6, τ_46578 7) = (3, 5, 4, 6, 7)) ∧
    (τ_47568 ∈ onePointNeighborhood e ∧
      (τ_47568 3, τ_47568 4, τ_47568 5, τ_47568 6, τ_47568 7) = (3, 6, 4, 5, 7)) ∧
    (τ_45768 ∈ onePointNeighborhood e ∧
      (τ_45768 3, τ_45768 4, τ_45768 5, τ_45768 6, τ_45768 7) = (3, 4, 6, 5, 7)) ∧
    (τ_46758 ∈ onePointNeighborhood e ∧
      (τ_46758 3, τ_46758 4, τ_46758 5, τ_46758 6, τ_46758 7) = (3, 5, 6, 4, 7)) := by
  refine ⟨⟨onePointRelocate_mem_onePointNeighborhood 4 5 1, by decide⟩,
    ⟨onePointRelocate_mem_onePointNeighborhood 6 4 1, by decide⟩,
    ⟨onePointRelocate_mem_onePointNeighborhood 5 6 1, by decide⟩,
    ⟨onePointRelocate_mem_onePointNeighborhood 4 6 1, by decide⟩⟩

end Papers.arxiv_2403_18091
