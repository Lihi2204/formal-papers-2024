module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.GameHorizon

/-!
# Finite-Horizon Exhaustion and Minimax Game Duration Bounds

This module proves the finite-horizon exhaustion theorem (`Lemma~\ref{lem:compact}` and
`\eqref{eq:compact}` of `arXiv:2406.00831v1`): `winPrime_eq_empty`, `lossPrime_eq_empty`,
`winSet_eq_iUnion_winFinSet`, `lossSet_eq_iUnion_lossFinSet`, and `drawSet_eq_iInter_drawFinSet`.
It deduces infinite-horizon capital monotonicity (`Lemma~\ref{lem:containment}`) and links
`gameDuration` to finite-horizon sets (`\eqref{exp_time_1}`).

## Main declarations

- `Papers.arxiv_2406_00831.winFinSet_subset_winSet`,
  `Papers.arxiv_2406_00831.lossFinSet_subset_lossSet`
- `Papers.arxiv_2406_00831.winPrime`, `Papers.arxiv_2406_00831.lossPrime`,
  `Papers.arxiv_2406_00831.winPrime_eq_empty`, `Papers.arxiv_2406_00831.lossPrime_eq_empty`
- `Papers.arxiv_2406_00831.winSet_eq_iUnion_winFinSet`,
  `Papers.arxiv_2406_00831.lossSet_eq_iUnion_lossFinSet`,
  `Papers.arxiv_2406_00831.drawSet_eq_iInter_drawFinSet`
- `Papers.arxiv_2406_00831.winSet_mono_left`,
  `Papers.arxiv_2406_00831.winSet_antitone_right`,
  `Papers.arxiv_2406_00831.lossSet_antitone_left`,
  `Papers.arxiv_2406_00831.lossSet_mono_right`
- `Papers.arxiv_2406_00831.gameDuration_le_natCast_iff`,
  `Papers.arxiv_2406_00831.gameDuration_lt_natCast_subset_finSets`,
  `Papers.arxiv_2406_00831.finSets_subset_gameDuration_le_natCast`,
  `Papers.arxiv_2406_00831.gameDuration_eq_top_iff_mem_drawSet`,
  `Papers.arxiv_2406_00831.mem_drawFinSet_pred_of_le_gameDuration`

## Source correspondence

- `arXiv:2406.00831v1` §6.1: `winSet_mono_left`,
  `winSet_antitone_right`, `lossSet_antitone_left`, `lossSet_mono_right`.
- `arXiv:2406.00831v1` §6.1 (`\label{lem:compact}`, `\eqref{eq:compact}`):
  `winPrime_eq_empty`, `lossPrime_eq_empty`, `winSet_eq_iUnion_winFinSet`,
  `lossSet_eq_iUnion_lossFinSet`, `drawSet_eq_iInter_drawFinSet`.
- `arXiv:2406.00831v1` §6.5 (`\eqref{exp_time_1}`): `gameDuration_lt_natCast_subset_finSets`,
  `finSets_subset_gameDuration_le_natCast`, `gameDuration_eq_top_iff_mem_drawSet`,
  `mem_drawFinSet_pred_of_le_gameDuration`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_00831

open Set

section ExhaustionAndDuration

private lemma finSet_subset_leafLoss (t : GameTree) (κ n : ℕ) : ∀ i j,
    winFinSet t κ n i j ⊆ (finHorizonPair true t κ n i j).1 ∧
      lossFinSet t κ n i j ⊆ (finHorizonPair true t κ n i j).2 := by
  induction n with
  | zero =>
    intro i j; by_cases h1 : κ ≤ i ∨ j = 0
    · simp [winFinSet_of_win_boundary, lossFinSet_of_win_boundary, finHorizonPair_win_boundary, h1]
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp [winFinSet_of_loss_boundary, lossFinSet_of_loss_boundary,
          finHorizonPair_loss_boundary, h1, h2]
      · simp [winFinSet_zero, lossFinSet_zero, show 1 ≤ i by omega, show i < κ by omega,
          show 1 ≤ j by omega, show j < κ by omega]
  | succ m ih =>
    intro i j; by_cases h1 : κ ≤ i ∨ j = 0
    · simp [winFinSet_of_win_boundary, lossFinSet_of_win_boundary, finHorizonPair_win_boundary, h1]
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp [winFinSet_of_loss_boundary, lossFinSet_of_loss_boundary,
          finHorizonPair_loss_boundary, h1, h2]
      · rw [finHorizonPair_succ, ite_eq_right h1, ite_eq_right h2]
        refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · rcases (mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mp hu with
            ⟨hal, k, hk, hvk⟩; exact ⟨hal, k, hk, (ih j _).2 hvk⟩
        · rcases (mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mp hu with
            ⟨hal, hall⟩; exact ⟨hal, fun k hk ↦ (ih j _).1 (hall k hk)⟩

private lemma leafLoss_subset_finSet_succ (t : GameTree) (κ n : ℕ) : ∀ i j,
    (finHorizonPair true t κ n i j).1 ⊆ winFinSet t κ (n + 1) i j ∧
      (finHorizonPair true t κ n i j).2 ⊆ lossFinSet t κ (n + 1) i j := by
  induction n with
  | zero =>
    intro i j; by_cases h1 : κ ≤ i ∨ j = 0
    · simp [finHorizonPair_win_boundary, winFinSet_of_win_boundary, lossFinSet_of_win_boundary, h1]
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp [finHorizonPair_loss_boundary, winFinSet_of_loss_boundary,
          lossFinSet_of_loss_boundary, h1, h2]
      · rw [finHorizonPair_zero, ite_eq_right h1, ite_eq_right h2]
        refine ⟨empty_subset _, fun u hu ↦ ?_⟩
        simp only [↓reduceIte, Set.mem_ofPred_eq] at hu
        exact (mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mpr
          ⟨hu.1, fun k hk ↦ (Nat.not_lt_zero k (hu.2 ▸ hk)).elim⟩
  | succ m ih =>
    intro i j; by_cases h1 : κ ≤ i ∨ j = 0
    · simp [finHorizonPair_win_boundary, winFinSet_of_win_boundary, lossFinSet_of_win_boundary, h1]
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp [finHorizonPair_loss_boundary, winFinSet_of_loss_boundary,
          lossFinSet_of_loss_boundary, h1, h2]
      · rw [finHorizonPair_succ, ite_eq_right h1, ite_eq_right h2]
        refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · rcases hu with ⟨hal, k, hk, hvk⟩
          exact (mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mpr
            ⟨hal, k, hk, (ih j _).2 hvk⟩
        · exact (mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mpr
            ⟨hu.1, fun k hk ↦ (ih j _).1 (hu.2 k hk)⟩

private lemma p1_override_child {t : GameTree} {κ i j m : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ)
    (hj0 : 1 ≤ j) (hjκ : j < κ) {u : List ℕ} {k : ℕ} (hk : k < t.1 u) (τ' τ'' : Strategy) :
    let σ : Strategy := fun w ↦ if w = u then k else τ'' w
    (outcomeAt t κ i j u σ τ' (m + 1)).isP1Wins =
      (outcomeAt t κ j (capStep i (t.2 (u ++ [k]))) (u ++ [k]) τ' τ'' m).isP2Wins ∧
    (outcomeAt t κ i j u σ τ' (m + 1)).isP2Wins =
      (outcomeAt t κ j (capStep i (t.2 (u ++ [k]))) (u ++ [k]) τ' τ'' m).isP1Wins := by
  intro σ; have hpos : 0 < t.1 u := Nat.zero_lt_of_lt hk
  have hk_eq : clampMove t σ u = k := by rw [clampMove_eq_self] <;> simp [σ, hk]
  have hsh := (playTrace_succ_shift hi0 hiκ hj0 hjκ hpos σ τ' m).2.2.2; rw [hk_eq] at hsh
  have hcon : playTrace t κ j (capStep i (t.2 (u ++ [k]))) (u ++ [k]) τ' σ m =
      playTrace t κ j (capStep i (t.2 (u ++ [k]))) (u ++ [k]) τ' τ'' m := by
    refine (playTrace_congr_on_descendants (fun _ _ ↦ rfl) (fun w hw ↦ ?_) m).1
    have hne : w ≠ u := fun heq ↦ by have := hw.length_le; subst heq; simp at this
    simp [σ, hne]
  have ho := congrArg (fun x ↦ x.2.2) hcon
  change outcomeAt _ _ _ _ _ _ _ _ = outcomeAt _ _ _ _ _ _ _ _ at ho; rw [← ho]; exact hsh

private lemma leafLoss_boundary_iff {t : GameTree} {κ n i j : ℕ}
    (hb : (κ ≤ i ∨ j = 0) ∨ (i = 0 ∨ κ ≤ j)) (u : List ℕ) :
    (u ∈ (finHorizonPair true t κ n i j).1 ↔ u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      ∃ σ, ∀ τ, (outcomeAt t κ i j u σ τ n).isP1Wins = true) ∧
    (u ∈ (finHorizonPair true t κ n i j).2 ↔ u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      ∃ τ, ∀ σ, (outcomeAt t κ i j u σ τ n).isP2Wins = true) := by
  by_cases h1 : κ ≤ i ∨ j = 0
  · rw [finHorizonPair_win_boundary true t κ n h1]; refine ⟨?_, ?_⟩
    · exact ⟨fun hu ↦ ⟨hu, fun _ ↦ 0, fun _ ↦
        outcomeAt_isP1Wins_mono (Nat.zero_le n) (by simp [stateOutcome_def, h1])⟩, fun ⟨hu, _⟩ ↦ hu⟩
    · simp only [Set.mem_empty_iff_false, false_iff, not_and, not_exists, not_forall]
      intro _ τ; refine ⟨fun _ ↦ 0, ?_⟩
      rcases PlayOutcome.isP1Wins_eq_true_iff.mp (outcomeAt_isP1Wins_mono (t := t) (κ := κ)
        (i := i) (j := j) (u := u) (σ := fun _ ↦ 0) (τ := τ) (Nat.zero_le n)
        (by simp [stateOutcome_def, h1])) with ⟨s, hs⟩; simp [hs]
  · have h2 : i = 0 ∨ κ ≤ j := hb.resolve_left h1
    rw [finHorizonPair_loss_boundary true t κ n h1 h2]; refine ⟨?_, ?_⟩
    · simp only [Set.mem_empty_iff_false, false_iff, not_and, not_exists, not_forall]
      intro _ σ; refine ⟨fun _ ↦ 0, ?_⟩
      rcases PlayOutcome.isP2Wins_eq_true_iff.mp (outcomeAt_isP2Wins_mono (t := t) (κ := κ)
        (i := i) (j := j) (u := u) (σ := σ) (τ := fun _ ↦ 0) (Nat.zero_le n)
        (by simp [stateOutcome_def, h1, h2])) with ⟨s, hs⟩; simp [hs]
    · exact ⟨fun hu ↦ ⟨hu, fun _ ↦ 0, fun _ ↦
        outcomeAt_isP2Wins_mono (Nat.zero_le n) (by simp [stateOutcome_def, h1, h2])⟩,
        fun ⟨hu, _⟩ ↦ hu⟩

private lemma leafLoss_iff_strategy (t : GameTree) (κ n : ℕ) : ∀ i j u,
    (u ∈ (finHorizonPair true t κ n i j).1 ↔ u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      ∃ σ : Strategy, ∀ τ : Strategy, (outcomeAt t κ i j u σ τ n).isP1Wins = true) ∧
    (u ∈ (finHorizonPair true t κ n i j).2 ↔ u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧
      ∃ τ : Strategy, ∀ σ : Strategy, (outcomeAt t κ i j u σ τ n).isP2Wins = true) := by
  induction n with
  | zero =>
    intro i j u; by_cases h1 : κ ≤ i ∨ j = 0
    · exact leafLoss_boundary_iff (Or.inl h1) u
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · exact leafLoss_boundary_iff (Or.inr h2) u
      · rw [finHorizonPair_zero, ite_eq_right h1, ite_eq_right h2]; constructor
        · simp only [Set.mem_empty_iff_false, outcomeAt_zero, stateOutcome_def, ite_eq_right h1,
            ite_eq_right h2, false_iff, not_and, not_exists, not_forall]
          intro _ _; refine ⟨fun _ ↦ 0, ?_⟩; by_cases ht : t.1 u = 0 <;> simp [ht]
        · simp only [↓reduceIte, Set.mem_ofPred_eq, outcomeAt_zero, stateOutcome_def]
          refine ⟨fun ⟨hu, h0⟩ ↦ ⟨hu, fun _ ↦ 0, fun _ ↦ by simp [h1, h2, h0]⟩,
            fun ⟨hu, _, hτ⟩ ↦ ⟨hu, ?_⟩⟩
          by_contra hne; have h := hτ (fun _ ↦ 0); simp [h1, h2, hne] at h
  | succ m ih =>
    intro i j u; by_cases h1 : κ ≤ i ∨ j = 0
    · exact leafLoss_boundary_iff (Or.inl h1) u
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · exact leafLoss_boundary_iff (Or.inr h2) u
      · have hi0 : 1 ≤ i := by omega
        have hiκ : i < κ := by omega
        have hj0 : 1 ≤ j := by omega
        have hjκ : j < κ := by omega
        rw [finHorizonPair_succ, ite_eq_right h1, ite_eq_right h2]; constructor
        · refine ⟨fun ⟨hal, k, hk, hvk⟩ ↦ ⟨hal, ?_⟩, fun ⟨hal, σ, hσ⟩ ↦ ⟨hal, ?_⟩⟩
          · obtain ⟨_, τ', hτ'⟩ := (ih j _ (u ++ [k])).2.mp hvk
            exact ⟨fun w ↦ if w = u then k else τ' w, fun τ ↦
              (p1_override_child hi0 hiκ hj0 hjκ hk τ τ').1.symm ▸ hτ' τ⟩
          · have hpos : 0 < t.1 u := by
              by_contra hle; exact not_isP1Wins_and_isP2Wins (hσ _)
                (outcomeAt_isP2Wins_mono (t := t) (κ := κ) (i := i) (j := j) (u := u) (σ := σ)
                  (τ := fun _ ↦ 0) (Nat.zero_le (m + 1))
                  (by simp [stateOutcome_def, h1, h2, show t.1 u = 0 by omega]))
            let k := clampMove t σ u; have hk := clampMove_lt σ hpos
            refine ⟨k, hk, (ih j _ (u ++ [k])).2.mpr
              ⟨ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hal, hk⟩, σ, fun σ' ↦ ?_⟩⟩
            rw [← (playTrace_succ_shift hi0 hiκ hj0 hjκ hpos σ σ' m).2.2.2.1]; exact hσ σ'
        · refine ⟨fun ⟨hal, hall⟩ ↦ ⟨hal, ?_⟩, fun ⟨hal, τ, hτ⟩ ↦ ⟨hal, fun k hk ↦ ?_⟩⟩
          · classical
            choose σ_fn hσ_fn using fun k hk ↦ ((ih j _ (u ++ [k])).1.mp (hall k hk)).2
            let τ : Strategy := fun w ↦ if hw : u.length < w.length then
              if hk : w[u.length] < t.1 u then σ_fn (w[u.length]) hk w else 0 else 0
            refine ⟨τ, fun σ ↦ ?_⟩
            by_cases hpos : 0 < t.1 u
            · let k := clampMove t σ u; have hk := clampMove_lt σ hpos
              have hsh := (playTrace_succ_shift hi0 hiκ hj0 hjκ hpos σ τ m).2.2.2.2
              have hcon : playTrace t κ j (capStep i (t.2 (u ++ [k]))) (u ++ [k]) τ σ m =
                  playTrace t κ j (capStep i (t.2 (u ++ [k]))) (u ++ [k]) (σ_fn k hk) σ m := by
                refine (playTrace_congr_on_descendants (fun w hw ↦ ?_) (fun _ _ ↦ rfl) m).1
                rcases hw with ⟨s, rfl⟩
                have hlt : u.length < (u ++ [k] ++ s).length := by simp
                have hget : (u ++ [k] ++ s)[u.length] = k := by
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
                  rw [List.getElem_append_right (by omega)]; simp
                dsimp only [τ]; rw [dite_eq_left hlt]
                have hk' : (u ++ [k] ++ s)[u.length] < t.1 u := hget.symm ▸ hk
                rw [dite_eq_left hk']
                have hfn : ∀ (a : ℕ) (ha : a < t.1 u), a = k → σ_fn a ha = σ_fn k hk := by
                  rintro a ha rfl; rfl
                exact congrArg (fun f ↦ f (u ++ [k] ++ s)) (hfn _ hk' hget)
              have ho := congrArg (fun x ↦ x.2.2) hcon
              change outcomeAt _ _ _ _ _ _ _ _ = outcomeAt _ _ _ _ _ _ _ _ at ho
              rw [hsh, ho]; exact hσ_fn k hk σ
            · exact outcomeAt_isP2Wins_mono (Nat.zero_le (m + 1))
                (by simp [stateOutcome_def, h1, h2, show t.1 u = 0 by omega])
          · refine (ih j _ (u ++ [k])).1.mpr
              ⟨ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hal, hk⟩, τ, fun τ' ↦ ?_⟩
            rw [← (p1_override_child hi0 hiκ hj0 hjκ hk τ τ').2]; exact hτ _

/-- Every finite-horizon winning vertex belongs to `winSet`. -/
theorem winFinSet_subset_winSet (t : GameTree) (κ n i j : ℕ) :
    winFinSet t κ n i j ⊆ winSet t κ i j := fun u hu ↦
  let ⟨hal, σ, hσ⟩ := ((leafLoss_iff_strategy t κ n i j u).1).mp
    ((finSet_subset_leafLoss t κ n i j).1 hu)
  ⟨hal, σ, fun τ ↦ ⟨n, hσ τ⟩⟩

/-- Every finite-horizon losing vertex belongs to `lossSet`. -/
theorem lossFinSet_subset_lossSet (t : GameTree) (κ n i j : ℕ) :
    lossFinSet t κ n i j ⊆ lossSet t κ i j := fun u hu ↦
  let ⟨hal, τ, hτ⟩ := ((leafLoss_iff_strategy t κ n i j u).2).mp
    ((finSet_subset_leafLoss t κ n i j).2 hu)
  ⟨hal, τ, fun σ ↦ ⟨n, hτ σ⟩⟩

/-- Exhaustion complement $W'_{i,j}(t) = W_{i,j}(t) \setminus \bigcup_{n \ge 1} W^{(n)}_{i,j}(t)$.
-/
def winPrime (t : GameTree) (κ i j : ℕ) : Set (List ℕ) :=
  winSet t κ i j \ ⋃ n : ℕ, winFinSet t κ (n + 1) i j

/-- Exhaustion complement $L'_{i,j}(t) = L_{i,j}(t) \setminus \bigcup_{n \ge 1} L^{(n)}_{i,j}(t)$.
-/
def lossPrime (t : GameTree) (κ i j : ℕ) : Set (List ℕ) :=
  lossSet t κ i j \ ⋃ n : ℕ, lossFinSet t κ (n + 1) i j

/-- Definitional unfolding of `winPrime`. -/
theorem winPrime_def (t : GameTree) (κ i j : ℕ) :
    winPrime t κ i j = winSet t κ i j \ ⋃ n : ℕ, winFinSet t κ (n + 1) i j := rfl

/-- Definitional unfolding of `lossPrime`. -/
theorem lossPrime_def (t : GameTree) (κ i j : ℕ) :
    lossPrime t κ i j = lossSet t κ i j \ ⋃ n : ℕ, lossFinSet t κ (n + 1) i j := rfl

private lemma iUnion_winFinSet_succ_eq (t : GameTree) (κ i j : ℕ) :
    (⋃ n : ℕ, winFinSet t κ (n + 1) i j) = ⋃ n : ℕ, winFinSet t κ n i j :=
  subset_antisymm (iUnion_subset fun n ↦ subset_iUnion (fun m ↦ winFinSet t κ m i j) (n + 1))
    (iUnion_subset fun n ↦ (winFinSet_mono_horizon t κ (Nat.le_succ n) i j).trans
      (subset_iUnion (fun m ↦ winFinSet t κ (m + 1) i j) n))

private lemma iUnion_lossFinSet_succ_eq (t : GameTree) (κ i j : ℕ) :
    (⋃ n : ℕ, lossFinSet t κ (n + 1) i j) = ⋃ n : ℕ, lossFinSet t κ n i j :=
  subset_antisymm (iUnion_subset fun n ↦ subset_iUnion (fun m ↦ lossFinSet t κ m i j) (n + 1))
    (iUnion_subset fun n ↦ (lossFinSet_mono_horizon t κ (Nat.le_succ n) i j).trans
      (subset_iUnion (fun m ↦ lossFinSet t κ (m + 1) i j) n))

/-- Reindexing `winPrime` to range over all `n : ℕ`. -/
theorem winPrime_eq_diff_iUnion_nat (t : GameTree) (κ i j : ℕ) :
    winPrime t κ i j = winSet t κ i j \ ⋃ n : ℕ, winFinSet t κ n i j := by
  rw [winPrime_def, iUnion_winFinSet_succ_eq]

/-- Reindexing `lossPrime` to range over all `n : ℕ`. -/
theorem lossPrime_eq_diff_iUnion_nat (t : GameTree) (κ i j : ℕ) :
    lossPrime t κ i j = lossSet t κ i j \ ⋃ n : ℕ, lossFinSet t κ n i j := by
  rw [lossPrime_def, iUnion_lossFinSet_succ_eq]

private lemma exists_child_not_mem_winFinSet {t : GameTree} {κ i j : ℕ} (hi0 : 1 ≤ i)
    (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) {u : List ℕ}
    (hal : u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1) (hnot : ∀ n, u ∉ lossFinSet t κ n i j) :
    ∃ k < t.1 u, ∀ n, u ++ [k] ∉ winFinSet t κ n j (capStep i (t.2 (u ++ [k]))) := by
  classical
  by_contra hall; push Not at hall; choose fn hfn using hall
  let N := (Finset.range (t.1 u)).sup fun k ↦ if hk : k < t.1 u then fn k hk else 0
  exact hnot (N + 1) ((mem_lossFinSet_succ_iff hi0 hiκ hj0 hjκ).mpr ⟨hal, fun k hk ↦ by
    have hle : fn k hk ≤ N := by
      simpa [N, hk] using
        Finset.le_sup (f := fun m ↦ if hm : m < t.1 u then fn m hm else 0)
          (Finset.mem_range.mpr hk)
    exact winFinSet_mono_horizon t κ hle j _ (hfn k hk)⟩)

private structure CompactPlayState (t : GameTree) (κ : ℕ) (σ : Strategy) where
  r : ℕ
  u : List ℕ
  c₁ : ℕ
  c₂ : ℕ
  alive : u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1
  hc₁ : 1 ≤ c₁ ∧ c₁ < κ
  hc₂ : 1 ≤ c₂ ∧ c₂ < κ
  posDeg : 0 < t.1 u
  winOrLoss : if r % 2 = 0 then
      (∀ τ', ∃ s, (outcomeAt t κ c₁ c₂ u σ τ' s).isP1Wins = true) ∧ (∀ n, u ∉ winFinSet t κ n c₁ c₂)
    else
      (∀ σ', ∃ s, (outcomeAt t κ c₁ c₂ u σ' σ s).isP2Wins = true) ∧
        (∀ n, u ∉ lossFinSet t κ n c₁ c₂)

private lemma compact_step {t : GameTree} {κ : ℕ} {σ : Strategy} (st : CompactPlayState t κ σ) :
    ∃ (k : ℕ) (st' : CompactPlayState t κ σ),
      st'.r = st.r + 1 ∧ (st.r % 2 = 0 → k = clampMove t σ st.u) ∧ k < t.1 st.u ∧
      st'.u = st.u ++ [k] ∧ st'.c₁ = st.c₂ ∧ st'.c₂ = capStep st.c₁ (t.2 st'.u) := by
  classical
  have ⟨hc10, hc1κ⟩ := st.hc₁; have ⟨hc20, hc2κ⟩ := st.hc₂
  have hdeg := st.posDeg; have hst := st.winOrLoss
  by_cases hr : st.r % 2 = 0
  · rw [ite_eq_left hr] at hst
    let k := clampMove t σ st.u; have hk := clampMove_lt σ hdeg
    let v := st.u ++ [k]; let c := capStep st.c₁ (t.2 v)
    have hval := ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨st.alive, hk⟩
    have hv_win : ∀ σ', ∃ s, (outcomeAt t κ st.c₂ c v σ' σ s).isP2Wins = true := by
      intro σ'; rcases hst.1 σ' with ⟨s, hs⟩; cases s with
      | zero => simp [outcomeAt_zero, stateOutcome_def, show ¬(κ ≤ st.c₁ ∨ st.c₂ = 0) by omega,
          show ¬(st.c₁ = 0 ∨ κ ≤ st.c₂) by omega, hdeg.ne'] at hs
      | succ m =>
        exact ⟨m, by
          rw [← (playTrace_succ_shift hc10 hc1κ hc20 hc2κ hdeg σ σ' m).2.2.2.1]; exact hs⟩
    have hv_nl : ∀ n, v ∉ lossFinSet t κ n st.c₂ c := fun n hvL ↦
      hst.2 (n + 1) ((mem_winFinSet_succ_iff hc10 hc1κ hc20 hc2κ).mpr ⟨st.alive, k, hk, hvL⟩)
    have hcκ : c < κ := by
      by_contra hge; have h : κ ≤ c := by omega
      exact hv_nl 0 (by rw [lossFinSet_of_loss_boundary t κ 0 (by omega) (Or.inr h)]; exact hval)
    have hc0 : 1 ≤ c := by
      by_contra h0; have h : c = 0 := by omega
      have hw : v ∈ winFinSet t κ 0 st.c₂ c := by
        rw [winFinSet_of_win_boundary t κ 0 (Or.inr h)]; exact hval
      rcases (winFinSet_subset_winSet t κ 0 st.c₂ c hw).2 with ⟨σ', hσ'⟩
      rcases hσ' σ with ⟨s₁, hs₁⟩; rcases hv_win σ' with ⟨s₂, hs₂⟩
      exact not_isP1Wins_and_isP2Wins hs₁ hs₂
    have hv_deg : 0 < t.1 v := by
      by_contra h0; exact hv_nl 1 ((mem_lossFinSet_succ_iff hc20 hc2κ hc0 hcκ).mpr
        ⟨hval, fun m hm ↦ (Nat.not_lt_zero m (by omega)).elim⟩)
    exact ⟨k, ⟨st.r + 1, v, st.c₂, c, hval, ⟨hc20, hc2κ⟩, ⟨hc0, hcκ⟩, hv_deg,
      by rw [ite_eq_right (by omega)]; exact ⟨hv_win, hv_nl⟩⟩, rfl, fun _ ↦ rfl, hk, rfl, rfl, rfl⟩
  · rw [ite_eq_right hr] at hst
    rcases exists_child_not_mem_winFinSet hc10 hc1κ hc20 hc2κ st.alive hst.2 with ⟨k, hk, hw_nw⟩
    let w := st.u ++ [k]; let c := capStep st.c₁ (t.2 w)
    have hwal := ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨st.alive, hk⟩
    have hw_win : ∀ τ', ∃ s, (outcomeAt t κ st.c₂ c w σ τ' s).isP1Wins = true := by
      intro τ'; rcases hst.1 (fun x ↦ if x = st.u then k else τ' x) with ⟨s, hs⟩; cases s with
      | zero => simp [outcomeAt_zero, stateOutcome_def, show ¬(κ ≤ st.c₁ ∨ st.c₂ = 0) by omega,
          show ¬(st.c₁ = 0 ∨ κ ≤ st.c₂) by omega, hdeg.ne'] at hs
      | succ m =>
        exact ⟨m, by rw [← (p1_override_child hc10 hc1κ hc20 hc2κ hk σ τ').2]; exact hs⟩
    have hcκ : c < κ := by
      by_contra hge; have h : κ ≤ c := by omega
      have hloss : w ∈ lossFinSet t κ 0 st.c₂ c := by
        rw [lossFinSet_of_loss_boundary t κ 0 (by omega) (Or.inr h)]; exact hwal
      rcases (lossFinSet_subset_lossSet t κ 0 st.c₂ c hloss).2 with ⟨τ', hτ'⟩
      rcases hw_win τ' with ⟨s₁, hs₁⟩; rcases hτ' σ with ⟨s₂, hs₂⟩
      exact not_isP1Wins_and_isP2Wins hs₁ hs₂
    have hc0 : 1 ≤ c := by
      by_contra h0; have h : c = 0 := by omega
      exact hw_nw 0 (by rw [winFinSet_of_win_boundary t κ 0 (Or.inr h)]; exact hwal)
    have hw_deg : 0 < t.1 w := by
      by_contra h0; rcases hw_win (fun _ ↦ 0) with ⟨s, hs⟩
      exact not_isP1Wins_and_isP2Wins hs (outcomeAt_isP2Wins_mono (t := t) (κ := κ) (i := st.c₂)
        (j := c) (u := w) (σ := σ) (τ := fun _ ↦ 0) (Nat.zero_le s)
        (by simp [stateOutcome_def, show ¬(κ ≤ st.c₂ ∨ c = 0) by omega,
          show ¬(st.c₂ = 0 ∨ κ ≤ c) by omega, show t.1 w = 0 by omega]))
    exact ⟨k, ⟨st.r + 1, w, st.c₂, c, hwal, ⟨hc20, hc2κ⟩, ⟨hc0, hcκ⟩, hw_deg,
      by rw [ite_eq_left (by omega)]; exact ⟨hw_win, hw_nw⟩⟩,
      rfl, fun h ↦ absurd h hr, hk, rfl, rfl, rfl⟩

/-- Finite-horizon exhaustion for winning vertices (`Lemma~\ref{lem:compact}`):
$W'_{i,j}(t) = \emptyset$. -/
theorem winPrime_eq_empty (t : GameTree) (κ i j : ℕ) : winPrime t κ i j = ∅ := by
  classical
  rw [winPrime_eq_diff_iUnion_nat, Set.eq_empty_iff_forall_notMem]
  intro u₀ ⟨⟨hu₀_al, σ, hσ⟩, hu₀_not⟩; rw [mem_iUnion, not_exists] at hu₀_not
  have h1 : ¬(κ ≤ i ∨ j = 0) := fun h ↦
    hu₀_not 0 (by rw [winFinSet_of_win_boundary t κ 0 h]; exact hu₀_al)
  have h2 : ¬(i = 0 ∨ κ ≤ j) := by
    intro h; have hl : u₀ ∈ lossFinSet t κ 0 i j := by
      rw [lossFinSet_of_loss_boundary t κ 0 h1 h]; exact hu₀_al
    rcases (lossFinSet_subset_lossSet t κ 0 i j hl).2 with ⟨τ, hτ⟩
    rcases hσ τ with ⟨s₁, hs₁⟩; rcases hτ σ with ⟨s₂, hs₂⟩
    exact not_isP1Wins_and_isP2Wins hs₁ hs₂
  have hi0 : 1 ≤ i := by omega
  have hiκ : i < κ := by omega
  have hj0 : 1 ≤ j := by omega
  have hjκ : j < κ := by omega
  have hu₀_deg : 0 < t.1 u₀ := by
    by_contra h0; rcases hσ (fun _ ↦ 0) with ⟨s, hs⟩
    exact not_isP1Wins_and_isP2Wins hs (outcomeAt_isP2Wins_mono (t := t) (κ := κ) (i := i)
      (j := j) (u := u₀) (σ := σ) (τ := fun _ ↦ 0) (Nat.zero_le s)
      (by simp [stateOutcome_def, h1, h2, show t.1 u₀ = 0 by omega]))
  let st₀ : CompactPlayState t κ σ :=
    ⟨0, u₀, i, j, hu₀_al, ⟨hi0, hiκ⟩, ⟨hj0, hjκ⟩, hu₀_deg, by simp [hσ, hu₀_not]⟩
  let seq : ℕ → CompactPlayState t κ σ :=
    Nat.rec st₀ (fun _ st ↦ (compact_step st).choose_spec.choose)
  let τ_bad : Strategy := fun w ↦ (compact_step (seq (w.length - u₀.length))).choose
  have hr_len : ∀ r : ℕ, (seq r).r = r ∧ (seq r).u.length = u₀.length + r := by
    intro r; induction r with
    | zero => simp [seq, st₀]
    | succ m ih =>
      have hsp := (compact_step (seq m)).choose_spec.choose_spec
      change (compact_step (seq m)).choose_spec.choose.r = m + 1 ∧
        (compact_step (seq m)).choose_spec.choose.u.length = u₀.length + (m + 1)
      rw [hsp.1, hsp.2.2.2.1]; simp [ih.1, ih.2, Nat.add_assoc]
  have htrace : ∀ r : ℕ, playTrace t κ i j u₀ σ τ_bad r = ((seq r).u,
      (if r % 2 = 0 then ((seq r).c₁, (seq r).c₂) else ((seq r).c₂, (seq r).c₁)), .draw) := by
    intro r; induction r with
    | zero =>
      change (u₀, (i, j), stateOutcome t κ 0 u₀ i j) =
        (u₀, (if (0 : ℕ) % 2 = 0 then (i, j) else (j, i)), .draw)
      simp [stateOutcome_eq_draw_iff.mpr ⟨hi0, hiκ, hj0, hjκ, hu₀_deg⟩]
    | succ m ih =>
      have hm_draw : outcomeAt t κ i j u₀ σ τ_bad m = .draw := by rw [outcomeAt_def]; rw [ih]
      have hsp := (compact_step (seq m)).choose_spec.choose_spec
      have hu_s : (seq (m + 1)).u = (seq m).u ++ [(compact_step (seq m)).choose] := hsp.2.2.2.1
      have hc1_s : (seq (m + 1)).c₁ = (seq m).c₂ := hsp.2.2.2.2.1
      have hc2_s : (seq (m + 1)).c₂ = capStep (seq m).c₁ (t.2 (seq (m + 1)).u) := hsp.2.2.2.2.2
      rw [playTrace_succ_of_draw hm_draw, ih]; dsimp only
      by_cases hm : m % 2 = 0
      · have hr_ev : (seq m).r % 2 = 0 := by rw [(hr_len m).1]; exact hm
        rw [ite_eq_left hm, ite_eq_left hm, ite_eq_right (show ¬((m + 1) % 2 = 0) by omega),
          (hsp.2.1 hr_ev).symm, ← hu_s, ← hc1_s, ← hc2_s, stateOutcome_eq_draw_iff.mpr
            ⟨(seq (m + 1)).hc₂.1, (seq (m + 1)).hc₂.2, (seq (m + 1)).hc₁.1,
              (seq (m + 1)).hc₁.2, (seq (m + 1)).posDeg⟩]
      · have hτ_val : τ_bad (seq m).u = (compact_step (seq m)).choose := by
          dsimp only [τ_bad]; rw [show (seq m).u.length - u₀.length = m by rw [(hr_len m).2]; omega]
        have hτ_eq : clampMove t τ_bad (seq m).u = (compact_step (seq m)).choose := by
          rw [clampMove_eq_self (hτ_val ▸ hsp.2.2.1), hτ_val]
        rw [ite_eq_right hm, ite_eq_right hm, ite_eq_left (show (m + 1) % 2 = 0 by omega),
          hτ_eq, ← hu_s, ← hc1_s, ← hc2_s, stateOutcome_eq_draw_iff.mpr
            ⟨(seq (m + 1)).hc₁.1, (seq (m + 1)).hc₁.2, (seq (m + 1)).hc₂.1,
              (seq (m + 1)).hc₂.2, (seq (m + 1)).posDeg⟩]
  rcases hσ τ_bad with ⟨r, hr⟩
  have hdraw : outcomeAt t κ i j u₀ σ τ_bad r = .draw := by rw [outcomeAt_def]; rw [htrace r]
  rw [hdraw] at hr; simp at hr

/-- Finite-horizon exhaustion for losing vertices (`Lemma~\ref{lem:compact}`):
$L'_{i,j}(t) = \emptyset$. -/
theorem lossPrime_eq_empty (t : GameTree) (κ i j : ℕ) : lossPrime t κ i j = ∅ := by
  classical
  rw [lossPrime_eq_diff_iUnion_nat, Set.eq_empty_iff_forall_notMem]
  intro u₀ ⟨⟨hu₀_al, τ, hτ⟩, hu₀_not⟩; rw [mem_iUnion, not_exists] at hu₀_not
  have h1 : ¬(κ ≤ i ∨ j = 0) := by
    intro h; have hw : u₀ ∈ winFinSet t κ 0 i j := by
      rw [winFinSet_of_win_boundary t κ 0 h]; exact hu₀_al
    rcases (winFinSet_subset_winSet t κ 0 i j hw).2 with ⟨σ, hσ⟩
    rcases hσ τ with ⟨s₁, hs₁⟩; rcases hτ σ with ⟨s₂, hs₂⟩
    exact not_isP1Wins_and_isP2Wins hs₁ hs₂
  have h2 : ¬(i = 0 ∨ κ ≤ j) := fun h ↦
    hu₀_not 0 (by rw [lossFinSet_of_loss_boundary t κ 0 h1 h]; exact hu₀_al)
  have hi0 : 1 ≤ i := by omega
  have hiκ : i < κ := by omega
  have hj0 : 1 ≤ j := by omega
  have hjκ : j < κ := by omega
  rcases exists_child_not_mem_winFinSet hi0 hiκ hj0 hjκ hu₀_al hu₀_not with ⟨k, hk, hv_nw⟩
  let v := u₀ ++ [k]; let c := capStep i (t.2 v)
  have hv_win : v ∈ winSet t κ j c := by
    refine ⟨ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hu₀_al, hk⟩, τ, fun τ' ↦ ?_⟩
    rcases hτ (fun x ↦ if x = u₀ then k else τ' x) with ⟨s, hs⟩; cases s with
    | zero => simp [outcomeAt_zero, stateOutcome_def, h1, h2, (Nat.zero_lt_of_lt hk).ne'] at hs
    | succ m => exact ⟨m, by rw [← (p1_override_child hi0 hiκ hj0 hjκ hk τ τ').2]; exact hs⟩
  have hv_prime : v ∈ winPrime t κ j c := by
    rw [winPrime_eq_diff_iUnion_nat]; exact ⟨hv_win, by rwa [mem_iUnion, not_exists]⟩
  rw [winPrime_eq_empty] at hv_prime; exact hv_prime

/-- `winSet` equals the countable union of `winFinSet` (`\eqref{eq:compact}`). -/
theorem winSet_eq_iUnion_winFinSet (t : GameTree) (κ i j : ℕ) :
    winSet t κ i j = ⋃ n : ℕ, winFinSet t κ n i j := by
  refine subset_antisymm ?_ (iUnion_subset fun n ↦ winFinSet_subset_winSet t κ n i j)
  intro u hu; by_contra hnot
  have hm : u ∈ winPrime t κ i j := by rw [winPrime_eq_diff_iUnion_nat]; exact ⟨hu, hnot⟩
  rw [winPrime_eq_empty] at hm; exact hm

/-- `lossSet` equals the countable union of `lossFinSet` (`\eqref{eq:compact}`). -/
theorem lossSet_eq_iUnion_lossFinSet (t : GameTree) (κ i j : ℕ) :
    lossSet t κ i j = ⋃ n : ℕ, lossFinSet t κ n i j := by
  refine subset_antisymm ?_ (iUnion_subset fun n ↦ lossFinSet_subset_lossSet t κ n i j)
  intro u hu; by_contra hnot
  have hm : u ∈ lossPrime t κ i j := by rw [lossPrime_eq_diff_iUnion_nat]; exact ⟨hu, hnot⟩
  rw [lossPrime_eq_empty] at hm; exact hm

/-- `winSet` equals the countable union of `winFinSet` over `n + 1`. -/
theorem winSet_eq_iUnion_winFinSet_succ (t : GameTree) (κ i j : ℕ) :
    winSet t κ i j = ⋃ n : ℕ, winFinSet t κ (n + 1) i j := by
  rw [winSet_eq_iUnion_winFinSet, iUnion_winFinSet_succ_eq]

/-- `lossSet` equals the countable union of `lossFinSet` over `n + 1`. -/
theorem lossSet_eq_iUnion_lossFinSet_succ (t : GameTree) (κ i j : ℕ) :
    lossSet t κ i j = ⋃ n : ℕ, lossFinSet t κ (n + 1) i j := by
  rw [lossSet_eq_iUnion_lossFinSet, iUnion_lossFinSet_succ_eq]

/-- `drawSet` equals the countable intersection of `drawFinSet`. -/
theorem drawSet_eq_iInter_drawFinSet (t : GameTree) (κ i j : ℕ) :
    drawSet t κ i j = ⋂ n : ℕ, drawFinSet t κ n i j := by
  ext u; rw [mem_drawSet_iff, winSet_eq_iUnion_winFinSet, lossSet_eq_iUnion_lossFinSet, mem_iInter]
  simp only [mem_iUnion, not_exists, mem_drawFinSet_iff]
  exact ⟨fun ⟨ha, hw, hl⟩ n ↦ ⟨ha, hw n, hl n⟩,
    fun h ↦ ⟨(h 0).1, fun n ↦ (h n).2.1, fun n ↦ (h n).2.2⟩⟩

/-- `winSet` is monotone in $P_1$'s initial capital `i` (`Lemma~\ref{lem:containment}`). -/
theorem winSet_mono_left (t : GameTree) (κ : ℕ) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) :
    winSet t κ i₁ j ⊆ winSet t κ i₂ j := by
  rw [winSet_eq_iUnion_winFinSet, winSet_eq_iUnion_winFinSet]
  exact iUnion_mono fun n ↦ winFinSet_mono_left t κ n hi

/-- `winSet` is antitone in $P_2$'s initial capital `j` (`Lemma~\ref{lem:containment}`). -/
theorem winSet_antitone_right (t : GameTree) (κ : ℕ) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    winSet t κ i j₂ ⊆ winSet t κ i j₁ := by
  rw [winSet_eq_iUnion_winFinSet, winSet_eq_iUnion_winFinSet]
  exact iUnion_mono fun n ↦ winFinSet_antitone_right t κ n hj

/-- `lossSet` is antitone in $P_1$'s initial capital `i` (`Lemma~\ref{lem:containment}`). -/
theorem lossSet_antitone_left (t : GameTree) (κ : ℕ) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) :
    lossSet t κ i₂ j ⊆ lossSet t κ i₁ j := by
  rw [lossSet_eq_iUnion_lossFinSet, lossSet_eq_iUnion_lossFinSet]
  exact iUnion_mono fun n ↦ lossFinSet_antitone_left t κ n hi

/-- `lossSet` is monotone in $P_2$'s initial capital `j` (`Lemma~\ref{lem:containment}`). -/
theorem lossSet_mono_right (t : GameTree) (κ : ℕ) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    lossSet t κ i j₁ ⊆ lossSet t κ i j₂ := by
  rw [lossSet_eq_iUnion_lossFinSet, lossSet_eq_iUnion_lossFinSet]
  exact iUnion_mono fun n ↦ lossFinSet_mono_right t κ n hj

private lemma iInf_prop_le_natCast_exists {P : ℕ → Prop} {n : ℕ}
    (hle : (⨅ (m : ℕ) (_ : P m), (m : ℕ∞)) ≤ (n : ℕ∞)) : ∃ m ≤ n, P m := by
  have hlt : (⨅ (m : ℕ) (_ : P m), (m : ℕ∞)) < ((n + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self n)
  simp only [iInf_lt_iff] at hlt; rcases hlt with ⟨m, hm, hmlt⟩
  exact ⟨m, Nat.lt_succ_iff.mp (Nat.cast_lt.mp hmlt), hm⟩

/-- Exact characterization of `gameDuration t κ i j u ≤ n` for alive vertices via
`finHorizonPair true`. -/
theorem gameDuration_le_natCast_iff {t : GameTree} {κ i j n : ℕ} {u : List ℕ} :
    u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 ∧ gameDuration t κ i j u ≤ (n : ℕ∞) ↔
      u ∈ (finHorizonPair true t κ n i j).1 ∪ (finHorizonPair true t κ n i j).2 := by
  classical
  refine ⟨fun ⟨hal, hle⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rw [gameDuration_def] at hle; split_ifs at hle
    · rcases iInf_prop_le_natCast_exists hle with ⟨m, hmn, hm⟩
      have hpm := ((leafLoss_iff_strategy t κ m i j u).1).mpr ⟨hal, hm⟩
      rcases eq_or_lt_of_le hmn with rfl | _
      · exact Or.inl hpm
      · exact Or.inl ((finSet_subset_leafLoss t κ n i j).1 (winFinSet_mono_horizon t κ (by omega)
          i j ((leafLoss_subset_finSet_succ t κ m i j).1 hpm)))
    · rcases iInf_prop_le_natCast_exists hle with ⟨m, hmn, hm⟩
      have hpm := ((leafLoss_iff_strategy t κ m i j u).2).mpr ⟨hal, hm⟩
      rcases eq_or_lt_of_le hmn with rfl | _
      · exact Or.inr hpm
      · exact Or.inr ((finSet_subset_leafLoss t κ n i j).2 (lossFinSet_mono_horizon t κ (by omega)
          i j ((leafLoss_subset_finSet_succ t κ m i j).2 hpm)))
    · simp at hle
  · rcases hmem with h1 | h2
    · obtain ⟨hal, σ, hσ⟩ := ((leafLoss_iff_strategy t κ n i j u).1).mp h1
      rw [gameDuration_def, ite_eq_left ⟨hal, σ, fun τ ↦ ⟨n, hσ τ⟩⟩]
      exact ⟨hal, iInf₂_le n ⟨σ, hσ⟩⟩
    · obtain ⟨hal, τ, hτ⟩ := ((leafLoss_iff_strategy t κ n i j u).2).mp h2
      have hl : u ∈ lossSet t κ i j := ⟨hal, τ, fun σ ↦ ⟨n, hτ σ⟩⟩
      rw [gameDuration_def,
        ite_eq_right (Set.disjoint_right.mp (disjoint_winSet_lossSet t κ i j) hl),
        ite_eq_left hl]
      exact ⟨hal, iInf₂_le n ⟨τ, hτ⟩⟩

/-- Every alive vertex with `gameDuration < n` lies in `winFinSet ∪ lossFinSet` at horizon `n`. -/
theorem gameDuration_lt_natCast_subset_finSets (t : GameTree) (κ n i j : ℕ) :
    {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 | gameDuration t κ i j u < (n : ℕ∞)} ⊆
      winFinSet t κ n i j ∪ lossFinSet t κ n i j := by
  intro u ⟨hal, hlt⟩; cases n with
  | zero => simp at hlt
  | succ m =>
    rcases gameDuration_le_natCast_iff.mp ⟨hal, Order.le_of_lt_succ (by simpa using hlt)⟩ with
      h1 | h2
    · exact Or.inl ((leafLoss_subset_finSet_succ t κ m i j).1 h1)
    · exact Or.inr ((leafLoss_subset_finSet_succ t κ m i j).2 h2)

/-- Every vertex in `winFinSet ∪ lossFinSet` at horizon `n` has `gameDuration ≤ n`. -/
theorem finSets_subset_gameDuration_le_natCast (t : GameTree) (κ n i j : ℕ) :
    winFinSet t κ n i j ∪ lossFinSet t κ n i j ⊆
      {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 | gameDuration t κ i j u ≤ (n : ℕ∞)} := by
  intro u hu; refine gameDuration_le_natCast_iff.mpr ?_
  rcases hu with hw | hl
  · exact Or.inl ((finSet_subset_leafLoss t κ n i j).1 hw)
  · exact Or.inr ((finSet_subset_leafLoss t κ n i j).2 hl)

/-- An alive vertex has infinite duration iff it lies in `drawSet`. -/
theorem gameDuration_eq_top_iff_mem_drawSet {t : GameTree} {κ i j : ℕ} {u : List ℕ}
    (hu : u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1) :
    gameDuration t κ i j u = ⊤ ↔ u ∈ drawSet t κ i j := by
  classical
  refine ⟨fun htop ↦ ?_, fun hd ↦ ?_⟩
  · rw [mem_drawSet_iff]; refine ⟨hu, fun hw ↦ ?_, fun hl ↦ ?_⟩
    · rw [winSet_eq_iUnion_winFinSet, mem_iUnion] at hw; rcases hw with ⟨n, hn⟩
      have hle := (finSets_subset_gameDuration_le_natCast t κ n i j (Or.inl hn)).2
      rw [htop] at hle; exact absurd hle (not_le_of_gt (ENat.natCast_lt_top n))
    · rw [lossSet_eq_iUnion_lossFinSet, mem_iUnion] at hl; rcases hl with ⟨n, hn⟩
      have hle := (finSets_subset_gameDuration_le_natCast t κ n i j (Or.inr hn)).2
      rw [htop] at hle; exact absurd hle (not_le_of_gt (ENat.natCast_lt_top n))
  · rw [mem_drawSet_iff] at hd; rw [gameDuration_def, ite_eq_right hd.2.1, ite_eq_right hd.2.2]

/-- Root specialization of `gameDuration_eq_top_iff_mem_drawSet`. -/
theorem root_gameDuration_eq_top_iff (t : GameTree) (κ i j : ℕ) :
    gameDuration t κ i j [] = ⊤ ↔ [] ∈ drawSet t κ i j :=
  gameDuration_eq_top_iff_mem_drawSet (ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1)

/-- For `1 ≤ n`, `n ≤ gameDuration` implies membership in `drawFinSet` at horizon `n - 1`
(`\eqref{exp_time_1}`). -/
theorem mem_drawFinSet_pred_of_le_gameDuration {t : GameTree} {κ i j n : ℕ} {u : List ℕ}
    (hu : u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1) (hn : 1 ≤ n)
    (hle : (n : ℕ∞) ≤ gameDuration t κ i j u) : u ∈ drawFinSet t κ (n - 1) i j := by
  have hlt : ((n - 1 : ℕ) : ℕ∞) < (n : ℕ∞) := by exact_mod_cast Nat.sub_lt hn Nat.one_pos
  rw [mem_drawFinSet_iff]
  exact ⟨hu, fun hw ↦ absurd (hle.trans (finSets_subset_gameDuration_le_natCast t κ (n - 1) i j
      (Or.inl hw)).2) (not_le_of_gt hlt),
    fun hl ↦ absurd (hle.trans (finSets_subset_gameDuration_le_natCast t κ (n - 1) i j
      (Or.inr hl)).2) (not_le_of_gt hlt)⟩

/-- Root specialization of `mem_drawFinSet_pred_of_le_gameDuration`. -/
theorem root_mem_drawFinSet_pred_of_le_gameDuration (t : GameTree) (κ i j n : ℕ) (hn : 1 ≤ n)
    (hle : (n : ℕ∞) ≤ gameDuration t κ i j []) : [] ∈ drawFinSet t κ (n - 1) i j :=
  mem_drawFinSet_pred_of_le_gameDuration (ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1) hn hle

end ExhaustionAndDuration

end Papers.arxiv_2406_00831
