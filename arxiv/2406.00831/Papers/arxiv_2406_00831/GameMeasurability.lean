module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.GameExhaustion

/-!
# Product-σ-Algebra Measurability and Deterministic Game Witnesses

This module proves product-σ-algebra measurability of the finite-horizon and infinite-horizon
outcome sets (`winFinSet`, `lossFinSet`, `drawFinSet`, `winSet`, `lossSet`, `drawSet`) and of the
minimax duration `gameDuration` on `GameTree = (List ℕ → ℕ) × (List ℕ → ℤ)`, together with concrete
deterministic game witnesses.

## Main declarations

- `Papers.arxiv_2406_00831.measurableSet_ulamHarrisAliveSet`,
  `Papers.arxiv_2406_00831.measurableSet_finHorizonPair`,
  `Papers.arxiv_2406_00831.measurableSet_winFinSet`,
  `Papers.arxiv_2406_00831.measurableSet_lossFinSet`,
  `Papers.arxiv_2406_00831.measurableSet_drawFinSet`
- `Papers.arxiv_2406_00831.measurableSet_winSet`,
  `Papers.arxiv_2406_00831.measurableSet_lossSet`,
  `Papers.arxiv_2406_00831.measurableSet_drawSet`,
  `Papers.arxiv_2406_00831.measurable_gameDuration`
- `Papers.arxiv_2406_00831.leafTree_root_loss`,
  `Papers.arxiv_2406_00831.zeroWeightBinaryTree_root_draw`,
  `Papers.arxiv_2406_00831.oneStepWinTree_root_win`

## Source correspondence

- `arXiv:2406.00831v2` §3.1, §6.1, §6.5: measurability of root and vertex outcome events and
  minimax duration.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_00831

open MeasureTheory Set

/-! ### 1. Measurability in the product σ-algebra -/

section Measurability

private lemma measurableSet_eval_fst (u : List ℕ) (S : Set ℕ) :
    MeasurableSet {t : GameTree | t.1 u ∈ S} :=
  ((measurable_pi_apply u).comp measurable_fst) (.of_discrete)

private lemma measurableSet_eval_snd (u : List ℕ) (S : Set ℤ) :
    MeasurableSet {t : GameTree | t.2 u ∈ S} :=
  ((measurable_pi_apply u).comp measurable_snd) (.of_discrete)

/-- For every word `u : List ℕ`, the event that `u` is alive in `t.1` is measurable. -/
theorem measurableSet_ulamHarrisAliveSet (u : List ℕ) :
    MeasurableSet {t : GameTree | u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1} := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton v k ih =>
    have heq : {t : GameTree | v ++ [k] ∈ ProbabilityTheory.ulamHarrisAliveSet t.1} =
        {t : GameTree | v ∈ ProbabilityTheory.ulamHarrisAliveSet t.1} ∩
          {t : GameTree | t.1 v ∈ {m : ℕ | k < m}} := by ext t; simp
    rw [heq]; exact ih.inter (measurableSet_eval_fst v {m : ℕ | k < m})

private lemma finHorizonPair_succ_interior (leafLoss : Bool) (t : GameTree) (κ m i j : ℕ)
    (h1 : ¬(κ ≤ i ∨ j = 0)) (h2 : ¬(i = 0 ∨ κ ≤ j)) :
    finHorizonPair leafLoss t κ (m + 1) i j =
      ({u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 | ∃ k < t.1 u,
          (u ++ [k]) ∈ (finHorizonPair leafLoss t κ m j (capStep i (t.2 (u ++ [k])))).2},
       {u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 | ∀ k < t.1 u,
          (u ++ [k]) ∈ (finHorizonPair leafLoss t κ m j (capStep i (t.2 (u ++ [k])))).1}) := by
  rw [finHorizonPair_succ, ite_eq_right h1, ite_eq_right h2]

/-- Measurability of membership in either component of `finHorizonPair`. -/
theorem measurableSet_finHorizonPair (leafLoss : Bool) (κ n : ℕ) : ∀ i j u,
    MeasurableSet {t : GameTree | u ∈ (finHorizonPair leafLoss t κ n i j).1} ∧
      MeasurableSet {t : GameTree | u ∈ (finHorizonPair leafLoss t κ n i j).2} := by
  induction n with
  | zero =>
    intro i j u; by_cases h1 : κ ≤ i ∨ j = 0
    · simp only [finHorizonPair_win_boundary leafLoss _ κ 0 h1]
      exact ⟨measurableSet_ulamHarrisAliveSet u, by simp⟩
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp only [finHorizonPair_loss_boundary leafLoss _ κ 0 h1 h2]
        exact ⟨by simp, measurableSet_ulamHarrisAliveSet u⟩
      · cases leafLoss
        · simp [finHorizonPair_zero, h1, h2]
        · have heq : {t : GameTree | u ∈ (finHorizonPair true t κ 0 i j).2} =
              {t : GameTree | u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1} ∩
                {t : GameTree | t.1 u ∈ ({0} : Set ℕ)} := by
            ext t; simp [finHorizonPair_zero, h1, h2]
          exact ⟨by simp [finHorizonPair_zero, h1, h2],
            heq ▸ (measurableSet_ulamHarrisAliveSet u).inter (measurableSet_eval_fst u {0})⟩
  | succ m ih =>
    intro i j u; by_cases h1 : κ ≤ i ∨ j = 0
    · simp only [finHorizonPair_win_boundary leafLoss _ κ (m + 1) h1]
      exact ⟨measurableSet_ulamHarrisAliveSet u, by simp⟩
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp only [finHorizonPair_loss_boundary leafLoss _ κ (m + 1) h1 h2]
        exact ⟨by simp, measurableSet_ulamHarrisAliveSet u⟩
      · have hE₁ : {t : GameTree | u ∈ (finHorizonPair leafLoss t κ (m + 1) i j).1} =
            {t : GameTree | u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1} ∩
              ⋃ k : ℕ, ({t : GameTree | t.1 u ∈ {n | k < n}} ∩
                ⋃ w : ℤ, ({t : GameTree | t.2 (u ++ [k]) ∈ ({w} : Set ℤ)} ∩
                  {t : GameTree |
                    u ++ [k] ∈ (finHorizonPair leafLoss t κ m j (capStep i w)).2})) := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
            finHorizonPair_succ_interior leafLoss t κ m i j h1 h2, Set.mem_singleton_iff]
          exact ⟨fun ⟨hal, k, hk, hvk⟩ ↦ ⟨hal, k, hk, t.2 (u ++ [k]), rfl, hvk⟩,
            fun ⟨hal, k, hk, _, hw, hvk⟩ ↦ ⟨hal, k, hk, hw ▸ hvk⟩⟩
        have hE₂ : {t : GameTree | u ∈ (finHorizonPair leafLoss t κ (m + 1) i j).2} =
            {t : GameTree | u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1} ∩
              ⋂ k : ℕ, (({t : GameTree | t.1 u ∈ {n | k < n}})ᶜ ∪
                ⋃ w : ℤ, ({t : GameTree | t.2 (u ++ [k]) ∈ ({w} : Set ℤ)} ∩
                  {t : GameTree |
                    u ++ [k] ∈ (finHorizonPair leafLoss t κ m j (capStep i w)).1})) := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
            Set.mem_compl_iff, Set.mem_iUnion,
            finHorizonPair_succ_interior leafLoss t κ m i j h1 h2, Set.mem_singleton_iff]
          refine ⟨fun ⟨hal, hall⟩ ↦ ⟨hal, fun k ↦ ?_⟩, fun ⟨hal, hall⟩ ↦ ⟨hal, fun k hk ↦ ?_⟩⟩
          · by_cases hk : k < t.1 u
            · exact Or.inr ⟨t.2 (u ++ [k]), rfl, hall k hk⟩
            · exact Or.inl hk
          · rcases hall k with hnot | ⟨_, hw, hvk⟩
            · exact (hnot hk).elim
            · exact hw ▸ hvk
        refine ⟨hE₁ ▸ (measurableSet_ulamHarrisAliveSet u).inter (.iUnion fun k ↦
            (measurableSet_eval_fst u {n | k < n}).inter (.iUnion fun w ↦
              (measurableSet_eval_snd (u ++ [k]) {w}).inter (ih j (capStep i w) (u ++ [k])).2)),
          hE₂ ▸ (measurableSet_ulamHarrisAliveSet u).inter (.iInter fun k ↦
            (measurableSet_eval_fst u {n | k < n}).compl.union (.iUnion fun w ↦
              (measurableSet_eval_snd (u ++ [k]) {w}).inter (ih j (capStep i w) (u ++ [k])).1))⟩

/-- Measurability of `{t : GameTree | u ∈ winFinSet t κ n i j}`. -/
theorem measurableSet_winFinSet (κ n i j : ℕ) (u : List ℕ) :
    MeasurableSet {t : GameTree | u ∈ winFinSet t κ n i j} := by
  simp only [winFinSet_def]; exact (measurableSet_finHorizonPair false κ n i j u).1

/-- Measurability of `{t : GameTree | u ∈ lossFinSet t κ n i j}`. -/
theorem measurableSet_lossFinSet (κ n i j : ℕ) (u : List ℕ) :
    MeasurableSet {t : GameTree | u ∈ lossFinSet t κ n i j} := by
  simp only [lossFinSet_def]; exact (measurableSet_finHorizonPair false κ n i j u).2

/-- Measurability of `{t : GameTree | u ∈ drawFinSet t κ n i j}`. -/
theorem measurableSet_drawFinSet (κ n i j : ℕ) (u : List ℕ) :
    MeasurableSet {t : GameTree | u ∈ drawFinSet t κ n i j} := by
  have heq : {t : GameTree | u ∈ drawFinSet t κ n i j} =
      {t : GameTree | u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1} \
        ({t : GameTree | u ∈ winFinSet t κ n i j} ∪
          {t : GameTree | u ∈ lossFinSet t κ n i j}) := by ext t; simp [drawFinSet_def]
  rw [heq]; exact (measurableSet_ulamHarrisAliveSet u).diff
    ((measurableSet_winFinSet κ n i j u).union (measurableSet_lossFinSet κ n i j u))

/-- Measurability of `{t : GameTree | u ∈ winSet t κ i j}`. -/
theorem measurableSet_winSet (κ i j : ℕ) (u : List ℕ) :
    MeasurableSet {t : GameTree | u ∈ winSet t κ i j} := by
  have heq : {t : GameTree | u ∈ winSet t κ i j} = ⋃ n : ℕ, {t | u ∈ winFinSet t κ n i j} := by
    ext t; simp [winSet_eq_iUnion_winFinSet]
  rw [heq]; exact .iUnion fun n ↦ measurableSet_winFinSet κ n i j u

/-- Measurability of `{t : GameTree | u ∈ lossSet t κ i j}`. -/
theorem measurableSet_lossSet (κ i j : ℕ) (u : List ℕ) :
    MeasurableSet {t : GameTree | u ∈ lossSet t κ i j} := by
  have heq : {t : GameTree | u ∈ lossSet t κ i j} = ⋃ n : ℕ, {t | u ∈ lossFinSet t κ n i j} := by
    ext t; simp [lossSet_eq_iUnion_lossFinSet]
  rw [heq]; exact .iUnion fun n ↦ measurableSet_lossFinSet κ n i j u

/-- Measurability of `{t : GameTree | u ∈ drawSet t κ i j}`. -/
theorem measurableSet_drawSet (κ i j : ℕ) (u : List ℕ) :
    MeasurableSet {t : GameTree | u ∈ drawSet t κ i j} := by
  have heq : {t : GameTree | u ∈ drawSet t κ i j} =
      {t : GameTree | u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1} \
        ({t : GameTree | u ∈ winSet t κ i j} ∪ {t : GameTree | u ∈ lossSet t κ i j}) := by
    ext t; simp [drawSet_def]
  rw [heq]; exact (measurableSet_ulamHarrisAliveSet u).diff
    ((measurableSet_winSet κ i j u).union (measurableSet_lossSet κ i j u))

/-- Measurability of the minimax play duration `t ↦ gameDuration t κ i j u`. -/
@[fun_prop]
theorem measurable_gameDuration (κ i j : ℕ) (u : List ℕ) :
    Measurable (fun t : GameTree ↦ gameDuration t κ i j u) := by
  classical
  have hle_meas : ∀ n : ℕ, MeasurableSet {t : GameTree | gameDuration t κ i j u ≤ (n : ℕ∞)} := by
    intro n
    have heq : {t : GameTree | gameDuration t κ i j u ≤ (n : ℕ∞)} =
        {t : GameTree | u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1} ∩
          ({t : GameTree | u ∈ (finHorizonPair true t κ n i j).1} ∪
            {t : GameTree | u ∈ (finHorizonPair true t κ n i j).2}) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
      refine ⟨fun hle ↦ ?_, fun ⟨_, hmem⟩ ↦ (gameDuration_le_natCast_iff.mpr hmem).2⟩
      have hal : u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 := by
        by_contra hnal
        have htop : gameDuration t κ i j u = ⊤ := by
          rw [gameDuration_def, ite_eq_right fun hw ↦ hnal (mem_winSet_iff.mp hw).1,
            ite_eq_right fun hl ↦ hnal (mem_lossSet_iff.mp hl).1]
        rw [htop] at hle; exact absurd hle (not_le_of_gt (ENat.natCast_lt_top n))
      exact ⟨hal, gameDuration_le_natCast_iff.mp ⟨hal, hle⟩⟩
    rw [heq]; exact (measurableSet_ulamHarrisAliveSet u).inter
      (((measurableSet_finHorizonPair true κ n i j u).1).union
        ((measurableSet_finHorizonPair true κ n i j u).2))
  refine ENat.measurable_iff.mpr fun n ↦ ?_; cases n with
  | zero =>
    exact (show (fun t : GameTree ↦ gameDuration t κ i j u) ⁻¹' {((0 : ℕ) : ℕ∞)} =
      {t : GameTree | gameDuration t κ i j u ≤ (0 : ℕ∞)} by ext t; simp) ▸ hle_meas 0
  | succ m =>
    have heq : (fun t : GameTree ↦ gameDuration t κ i j u) ⁻¹' {((m + 1 : ℕ) : ℕ∞)} =
        {t : GameTree | gameDuration t κ i j u ≤ ((m + 1 : ℕ) : ℕ∞)} \
          {t : GameTree | gameDuration t κ i j u ≤ (m : ℕ∞)} := by
      ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨h ▸ le_rfl, not_le_of_gt (h ▸ by exact_mod_cast Nat.lt_succ_self m)⟩,
        fun ⟨hle, hnle⟩ ↦ ?_⟩
      have hgt : (m : ℕ∞) < gameDuration t κ i j u := lt_of_not_ge hnle
      have hlt_top := lt_of_le_of_lt hle (ENat.natCast_lt_top (m + 1))
      cases hd : gameDuration t κ i j u with
      | top => simp [hd] at hlt_top
      | coe k =>
        rw [hd] at hle hgt; have h1 : k ≤ m + 1 := by exact_mod_cast hle
        have h2 : m < k := by exact_mod_cast hgt
        rw [show k = m + 1 by omega]
    rw [heq]; exact (hle_meas (m + 1)).diff (hle_meas m)

/-- Measurability of the root event `{t : GameTree | [] ∈ winFinSet t κ n i j}`. -/
theorem measurableSet_root_winFinSet (κ n i j : ℕ) :
    MeasurableSet {t : GameTree | [] ∈ winFinSet t κ n i j} :=
  measurableSet_winFinSet κ n i j []

/-- Measurability of the root event `{t : GameTree | [] ∈ lossFinSet t κ n i j}`. -/
theorem measurableSet_root_lossFinSet (κ n i j : ℕ) :
    MeasurableSet {t : GameTree | [] ∈ lossFinSet t κ n i j} :=
  measurableSet_lossFinSet κ n i j []

/-- Measurability of the root event `{t : GameTree | [] ∈ drawFinSet t κ n i j}`. -/
theorem measurableSet_root_drawFinSet (κ n i j : ℕ) :
    MeasurableSet {t : GameTree | [] ∈ drawFinSet t κ n i j} :=
  measurableSet_drawFinSet κ n i j []

/-- Measurability of the root event `{t : GameTree | [] ∈ winSet t κ i j}`. -/
theorem measurableSet_root_winSet (κ i j : ℕ) :
    MeasurableSet {t : GameTree | [] ∈ winSet t κ i j} :=
  measurableSet_winSet κ i j []

/-- Measurability of the root event `{t : GameTree | [] ∈ lossSet t κ i j}`. -/
theorem measurableSet_root_lossSet (κ i j : ℕ) :
    MeasurableSet {t : GameTree | [] ∈ lossSet t κ i j} :=
  measurableSet_lossSet κ i j []

/-- Measurability of the root event `{t : GameTree | [] ∈ drawSet t κ i j}`. -/
theorem measurableSet_root_drawSet (κ i j : ℕ) :
    MeasurableSet {t : GameTree | [] ∈ drawSet t κ i j} :=
  measurableSet_drawSet κ i j []

end Measurability

/-! ### 2. Concrete deterministic game witnesses -/

section BenchmarkChecks

/-- On the single-vertex leaf tree, the root belongs to `lossFinSet` at horizon `1` and has
duration `0`. -/
theorem leafTree_root_loss :
    let t : GameTree := (fun _ ↦ 0, fun _ ↦ 0)
    [] ∈ lossFinSet t 2 1 1 1 ∧ [] ∈ lossSet t 2 1 1 ∧ gameDuration t 2 1 1 [] = 0 := by
  classical
  intro t
  have hl1 : [] ∈ lossFinSet t 2 1 1 1 :=
    (mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)).mpr
      ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  have hl := lossFinSet_subset_lossSet t 2 1 1 1 hl1
  have hdur : gameDuration t 2 1 1 [] = 0 := by
    rw [gameDuration_def, ite_eq_right (Set.disjoint_right.mp (disjoint_winSet_lossSet t 2 1 1) hl),
      ite_eq_left hl]
    exact le_antisymm
      (iInf₂_le 0 ⟨fun _ ↦ 0, fun _ ↦ by simp [outcomeAt_zero, stateOutcome_def, t]⟩)
      zero_le
  exact ⟨hl1, hl, hdur⟩

/-- On the zero-weight infinite binary tree with `κ = 2` and capitals `(1, 1)`, the game is a
draw of infinite duration. -/
theorem zeroWeightBinaryTree_root_draw :
    let t : GameTree := (fun _ ↦ 2, fun _ ↦ 0)
    [] ∈ drawSet t 2 1 1 ∧ gameDuration t 2 1 1 [] = ⊤ := by
  intro t
  have hnot : ∀ n, [] ∉ winFinSet t 2 n 1 1 ∧ [] ∉ lossFinSet t 2 n 1 1 := by
    intro n; suffices h : ∀ u, u ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 →
        u ∉ winFinSet t 2 n 1 1 ∧ u ∉ lossFinSet t 2 n 1 1 from
      h [] (ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1)
    induction n with
    | zero => intro u _; simp [winFinSet_zero, lossFinSet_zero]
    | succ m ih =>
      intro u hu
      rw [mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega),
        mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)]
      refine ⟨fun ⟨_, k, hk, hvk⟩ ↦ ?_, fun ⟨_, hall⟩ ↦ ?_⟩
      · have hstep : capStep 1 (t.2 (u ++ [k])) = 1 := by simp [t, capStep_def]
        rw [hstep] at hvk
        exact (ih (u ++ [k]) (ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr
          ⟨hu, hk⟩)).2 hvk
      · have hstep : capStep 1 (t.2 (u ++ [0])) = 1 := by simp [t, capStep_def]
        have h0 := hall 0 (by simp [t])
        rw [hstep] at h0
        exact (ih (u ++ [0]) (ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr
          ⟨hu, by simp [t]⟩)).1 h0
  have hd : [] ∈ drawSet t 2 1 1 := by
    rw [mem_drawSet_iff, winSet_eq_iUnion_winFinSet, lossSet_eq_iUnion_lossFinSet]
    exact ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1,
      by simp [fun n ↦ (hnot n).1], by simp [fun n ↦ (hnot n).2]⟩
  exact ⟨hd, (root_gameDuration_eq_top_iff t 2 1 1).mpr hd⟩

/-- On a binary tree whose `[0]`-edge has weight `1`, `P_1` wins in exactly `1` round from
capitals `(1, 1)` with `κ = 2`. -/
theorem oneStepWinTree_root_win :
    let t : GameTree := (fun _ ↦ 2, fun u ↦ if u = [0] then 1 else -1)
    [] ∈ winFinSet t 2 1 1 1 ∧ [] ∈ winSet t 2 1 1 ∧ gameDuration t 2 1 1 [] = 1 := by
  classical
  intro t
  have hw1 : [] ∈ winFinSet t 2 1 1 1 := by
    rw [mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)]
    refine ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, 0, by simp [t], ?_⟩
    have hstep : capStep 1 (t.2 [0]) = 2 := by simp [t, capStep_def]
    rw [List.nil_append, hstep, lossFinSet_of_loss_boundary t 2 0 (by omega) (by omega)]
    exact ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr
      ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, by simp [t]⟩
  have hw := winFinSet_subset_winSet t 2 1 1 1 hw1
  have hge1 : 1 ≤ gameDuration t 2 1 1 [] := by
    rw [gameDuration_def, ite_eq_left hw]; refine le_iInf₂ fun n ⟨_, hσ⟩ ↦ ?_
    cases n with
    | zero => have h0 := hσ (fun _ ↦ 0); simp [outcomeAt_zero, stateOutcome_def, t] at h0
    | succ m => exact_mod_cast Nat.succ_pos m
  exact ⟨hw1, hw, le_antisymm ((finSets_subset_gameDuration_le_natCast t 2 1 1 1 (Or.inl hw1)).2)
    hge1⟩

end BenchmarkChecks

end Papers.arxiv_2406_00831
