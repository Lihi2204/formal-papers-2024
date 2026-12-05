module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Galindo, Jessica McDonald, "On
   graphs with chromatic number and maximum degree both equal to nine", arXiv:2408.12693 (v1),
   https://arxiv.org/abs/2408.12693v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12693.SwapSequence

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Algorithm 3 and Theorem `\label{minus6strong}` (`(K₃ ∨ E₆)^{-6}` Containment)

Formalization of Algorithm 3, Claims 12–17, Theorem `\label{minus6strong}`, and Corollary
`\label{minus6cor2}` from Rachel Galindo and Jessica McDonald, *"On graphs with chromatic number
and maximum degree both equal to nine"* (`arXiv:2408.12693`, Section 1 and Section 4),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_12693.SwapTrace.swapCliques`: clique-part symmetry involution on finite
  swap traces.
- `Papers.arxiv_2408_12693.IsAlgo3Trace`, `Papers.arxiv_2408_12693.Algo3Stops`,
  `Papers.arxiv_2408_12693.exists_algo3_termination`: Algorithm 3 swap-trace specification,
  stopping conditions, and finite-graph termination from any proper `(2, 3, 3)`-partition under
  `¬ ContainsR1 G`, `¬ ContainsR3 G`, `¬ ContainsR10 G`.
- `Papers.arxiv_2408_12693.algo3_not_stop_1b`: impossibility of stopping condition `(1b)`
  (Case 1).
- `Papers.arxiv_2408_12693.algo3_case2`: extraction of `(K₃ ∨ E₆)^{-6}` (or `(K₃ ∨ E₆)^{-4}`
  in the clique-target subcase) from stopping conditions `(1a)` and `(2)` (Case 2, Claims 12–17).
- `Papers.arxiv_2408_12693.theorem_minus6strong`: Theorem `\label{minus6strong}`, showing that
  every finite `9`-vertex-critical graph with `Δ(G) = 9` forbidding `F, R₁, R₃, R₁₀` contains
  `(K₃ ∨ E₆)^{-6}` as a subgraph.
- `Papers.arxiv_2408_12693.theorem_minus6cor2`: Corollary `\label{minus6cor2}`, showing that
  every finite `9`-vertex-critical graph with `Δ(G) = 9` forbidding `F, Q` contains
  `(K₃ ∨ E₆)^{-6}` as a subgraph.

## Source correspondence

Corresponds to `main.tex` (L182–195 and L555–728, Section 4):
- Algorithm 3: `IsAlgo3Trace`, `Algo3Stops`, `exists_algo3_termination`.
- Case 1 (stopping condition `(1b)`): `algo3_not_stop_1b`.
- Case 2 (stopping conditions `(1a)` and `(2)`):
  - Claim `\label{thm 3 case 2 adjacencies 1}`: `algo3_m_never_moves` (`m` never moves and
    `a ~ m`).
  - Claim (unnamed, `a` in `Z`-set gives `(K₃ ∨ E₆)^{-4}`): `algo3_case2_dir_two`.
  - Claim `\label{thm 3 subcase 1 adjacency 1}`: `algo3_a_adj_vi` (`a ~ v_i`).
  - Claim `\label{x is in X}`: `algo3_dir_last_zero` (`v_i` started in `X` before moving).
  - Claim `\label{a swaps with vi}`: `algo3_a_swaps_with_vi` (`a` swapped with `v_i` into `X`).
  - Claim `\label{thm 3 subcase 1 adjacencies 2}`: `algo3_vi_adj_u1` (`v_i ~ u₁`).
  - Final `(K₃ ∨ E₆)^{-6}` assembly: `algo3_case2_dir_zero`, `algo3_case2`.
- Theorem `\label{minus6strong}`: `theorem_minus6strong`.
- Corollary `\label{minus6cor2}`: `theorem_minus6cor2`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2408_12693

@[expose] public section

open scoped Finset

/-! ### 1. `SwapTrace` Extension Helpers and Clique-Part Symmetry -/

section TraceHelpers

variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}

private lemma movedAt_iff_mem {T : SwapTrace hG} {k : ℕ} {u : V} :
    T.MovedAt k u ↔
      0 < k ∧ (u = (T.partAt 0).special ∨ ∃ s, s < k ∧ T.targetAt s = u) :=
  Iff.rfl

private lemma not_movedAt_iff_ne {T : SwapTrace hG} {k : ℕ} (hk : 0 < k) {u : V} :
    ¬ T.MovedAt k u ↔ u ≠ (T.partAt 0).special ∧ ∀ s, s < k → T.targetAt s ≠ u := by
  rw [movedAt_iff_mem]
  exact ⟨fun h ↦ ⟨fun h0 ↦ h ⟨hk, Or.inl h0⟩, fun s hs hsu ↦ h ⟨hk, Or.inr ⟨s, hs, hsu⟩⟩⟩,
    fun ⟨h0, hs⟩ ⟨_, h⟩ ↦ h.elim h0 (fun ⟨s, hslt, hsu⟩ ↦ hs s hslt hsu)⟩

private lemma snoc_len (T : SwapTrace hG) (j : Fin 3) (w : V) {hw_p hw_a hw_l hne0 hner} :
    (T.snoc j w hw_p hw_a hw_l hne0 hner).len = T.len + 1 := rfl

private lemma snoc_partAt_le (T : SwapTrace hG) {j : Fin 3} {w : V}
    {hw_p hw_a hw_l hne0 hner} {k : ℕ} (hk : k ≤ T.len) :
    (T.snoc j w hw_p hw_a hw_l hne0 hner).partAt k = T.partAt k := by
  change (if k ≤ T.len then T.partAt k else _) = T.partAt k; split_ifs; rfl

private lemma snoc_dirAt_lt (T : SwapTrace hG) {j : Fin 3} {w : V}
    {hw_p hw_a hw_l hne0 hner} {s : ℕ} (hs : s < T.len) :
    (T.snoc j w hw_p hw_a hw_l hne0 hner).dirAt s = T.dirAt s := by
  change (if s < T.len then T.dirAt s else j) = T.dirAt s; split_ifs; rfl

private lemma snoc_dirAt_len (T : SwapTrace hG) {j : Fin 3} {w : V} {hw_p hw_a hw_l hne0 hner} :
    (T.snoc j w hw_p hw_a hw_l hne0 hner).dirAt T.len = j := by
  change (if T.len < T.len then T.dirAt T.len else j) = j
  split_ifs with h <;> [exact absurd h (lt_irrefl _); rfl]

private lemma snoc_targetAt_lt (T : SwapTrace hG) {j : Fin 3} {w : V}
    {hw_p hw_a hw_l hne0 hner} {s : ℕ} (hs : s < T.len) :
    (T.snoc j w hw_p hw_a hw_l hne0 hner).targetAt s = T.targetAt s := by
  change (if s < T.len then T.targetAt s else w) = T.targetAt s; split_ifs; rfl

private lemma snoc_targetAt_len (T : SwapTrace hG) {j : Fin 3} {w : V} {hw_p hw_a hw_l hne0 hner} :
    (T.snoc j w hw_p hw_a hw_l hne0 hner).targetAt T.len = w := by
  change (if T.len < T.len then T.targetAt T.len else w) = w
  split_ifs with h <;> [exact absurd h (lt_irrefl _); rfl]

private lemma snoc_movedAt_iff_of_le (T : SwapTrace hG) {j : Fin 3} {w : V}
    {hw_p hw_a hw_l hne0 hner} {k : ℕ} (hk : k ≤ T.len) (u : V) :
    (T.snoc j w hw_p hw_a hw_l hne0 hner).MovedAt k u ↔ T.MovedAt k u := by
  simp only [movedAt_iff_mem, snoc_partAt_le T (Nat.zero_le _)]
  refine ⟨fun ⟨hkpos, h⟩ ↦ ⟨hkpos, h.elim Or.inl fun ⟨s, hs, hsu⟩ ↦ ?_⟩,
    fun ⟨hkpos, h⟩ ↦ ⟨hkpos, h.elim Or.inl fun ⟨s, hs, hsu⟩ ↦ ?_⟩⟩
  · rw [snoc_targetAt_lt T (lt_of_lt_of_le hs hk)] at hsu; exact Or.inr ⟨s, hs, hsu⟩
  · refine Or.inr ⟨s, hs, ?_⟩
    rw [snoc_targetAt_lt T (lt_of_lt_of_le hs hk)]; exact hsu

private lemma swapIdx_swapIdx (j : Fin 3) : swapIdx (swapIdx j) = j :=
  swapIdx_involutive j

private lemma swapCliqueParts_swap233 (P : Partition233 G) (hopt : P.IsOptimal)
    (j : Fin 3) (hdeg : G.partDegree P.special (P.part j) = t233 j)
    {y : V} (hy : y ∈ P.partCompSet j \ {P.special})
    (hdeg' : G.partDegree (swapCliqueParts P).special
      ((swapCliqueParts P).part (swapIdx j)) = t233 (swapIdx j))
    (hy' : y ∈ (swapCliqueParts P).partCompSet (swapIdx j) \
      {(swapCliqueParts P).special}) :
    swapCliqueParts (swap233 hG P hopt j hdeg hy) =
      swap233 hG (swapCliqueParts P) ((swapCliqueParts_isOptimal P).mpr hopt)
        (swapIdx j) hdeg' hy' := by
  ext1
  · simp only [swapCliqueParts_special, swap233_special]
  · funext i
    rw [swapCliqueParts_part]
    by_cases hij : i = swapIdx j
    · subst hij
      rw [swapIdx_swapIdx, swap233_part_self, swap233_part_self,
        swapCliqueParts_special, swapCliqueParts_part, swapIdx_swapIdx]
    · have his : swapIdx i ≠ j := fun h ↦ hij (by rw [← h, swapIdx_swapIdx])
      rw [swap233_part_ne _ _ _ _ _ _ his, swap233_part_ne _ _ _ _ _ _ hij,
        swapCliqueParts_part]

/-- Swap the two clique parts `1` (`Y`) and `2` (`Z`) uniformly along an entire `SwapTrace`. -/
noncomputable def SwapTrace.swapCliques (T : SwapTrace hG) : SwapTrace hG where
  len := T.len
  partAt k := swapCliqueParts (T.partAt k)
  properAt k hk := (swapCliqueParts_isProper (T.partAt k)).mpr (T.properAt k hk)
  dirAt s := swapIdx (T.dirAt s)
  targetAt s := T.targetAt s
  targetPart s hs := by
    rw [swapCliqueParts_part, swapIdx_swapIdx]
    exact T.targetPart s hs
  targetAdj s hs := by
    rw [swapCliqueParts_special]
    exact T.targetAdj s hs
  targetLow s hs := T.targetLow s hs
  stepEq s hs := by
    rw [T.stepEq s hs]
    exact swapCliqueParts_swap233 (T.partAt s) (T.properAt s hs.le).isOptimal (T.dirAt s)
      (partDegree_eq_of_isProper hG (T.partAt s) (T.properAt s hs.le) (T.dirAt s))
      (T.targetMemComp hs) _ _
  fresh_ne_init s hs := by
    rw [swapCliqueParts_special]
    exact T.fresh_ne_init s hs
  fresh_lt r s hrs hs := T.fresh_lt r s hrs hs

@[simp] theorem SwapTrace.swapCliques_len (T : SwapTrace hG) : T.swapCliques.len = T.len := rfl
@[simp] theorem SwapTrace.swapCliques_partAt (T : SwapTrace hG) (k : ℕ) :
    T.swapCliques.partAt k = swapCliqueParts (T.partAt k) := rfl
@[simp] theorem SwapTrace.swapCliques_dirAt (T : SwapTrace hG) (s : ℕ) :
    T.swapCliques.dirAt s = swapIdx (T.dirAt s) := rfl
@[simp] theorem SwapTrace.swapCliques_targetAt (T : SwapTrace hG) (s : ℕ) :
    T.swapCliques.targetAt s = T.targetAt s := rfl
@[simp] theorem SwapTrace.swapCliques_movedAt_iff (T : SwapTrace hG) (k : ℕ) (u : V) :
    T.swapCliques.MovedAt k u ↔ T.MovedAt k u := Iff.rfl

end TraceHelpers

/-! ### 2. Algorithm 3 Rules, Stopping Conditions, and Termination -/

section Algo3Spec

variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}

/-- Step `0` rule of Algorithm 3: if the first swap enters the cycle part (`0`), then the initial
special vertex has no low neighbor in either clique part (`1` or `2`); if it enters a clique
part (`1` or `2`), it prioritizes a low neighbor that itself has a low neighbor in the opposite
clique part. -/
def Algo3StepZero (T : SwapTrace hG) : Prop :=
  0 < T.len →
    (T.dirAt 0 = 0 → ∀ j : Fin 3, (j = 1 ∨ j = 2) →
      ∀ w ∈ (T.partAt 0).part j, G.Adj (T.partAt 0).special w → ¬ G.IsLowVertex w) ∧
    ((T.dirAt 0 = 1 ∨ T.dirAt 0 = 2) →
      (∃ j' : Fin 3, (j' = 1 ∨ j' = 2) ∧ ∃ w' ∈ (T.partAt 0).part j',
        G.Adj (T.partAt 0).special w' ∧ G.IsLowVertex w' ∧
        ∃ z ∈ (T.partAt 0).part (swapIdx j'), G.Adj w' z ∧ G.IsLowVertex z) →
      ∃ z ∈ (T.partAt 0).part (swapIdx (T.dirAt 0)),
        G.Adj (T.targetAt 0) z ∧ G.IsLowVertex z)

/-- Step `s ≥ 1` rule of Algorithm 3:
- `(1a)`/`(1b)` when `T.dirAt (s - 1) ∈ {1, 2}` (`other := swapIdx (T.dirAt (s - 1))`): either
  swap into `other` when every low neighbor of `(T.partAt s).special` in `part other` is unmoved
  (prioritizing one with a low neighbor in `part (T.dirAt (s - 1))`), or if `(T.partAt s).special`
  has no low neighbor in `part other`, swap into `0` when every low neighbor in `part 0` is
  unmoved.
- `(2)` when `T.dirAt (s - 1) = 0`: swap into `1` or `2` when every low neighbor in both
  `part 1` and `part 2` is unmoved (prioritizing one with a low neighbor in the opposite clique
  part). -/
def Algo3StepSucc (T : SwapTrace hG) (s : ℕ) : Prop :=
  ((T.dirAt (s - 1) = 1 ∨ T.dirAt (s - 1) = 2) →
    let other := swapIdx (T.dirAt (s - 1))
    (T.dirAt s = other ∧
      (∀ w ∈ (T.partAt s).part other, G.Adj (T.partAt s).special w → G.IsLowVertex w →
        ¬ T.MovedAt s w) ∧
      ((∃ w' ∈ (T.partAt s).part other, G.Adj (T.partAt s).special w' ∧ G.IsLowVertex w' ∧
        ∃ z ∈ (T.partAt s).part (T.dirAt (s - 1)), G.Adj w' z ∧ G.IsLowVertex z) →
        ∃ z ∈ (T.partAt s).part (T.dirAt (s - 1)), G.Adj (T.targetAt s) z ∧ G.IsLowVertex z)) ∨
    (T.dirAt s = 0 ∧
      (∀ w ∈ (T.partAt s).part other, G.Adj (T.partAt s).special w → ¬ G.IsLowVertex w) ∧
      (∀ w ∈ (T.partAt s).part 0, G.Adj (T.partAt s).special w → G.IsLowVertex w →
        ¬ T.MovedAt s w))) ∧
  (T.dirAt (s - 1) = 0 →
    (T.dirAt s = 1 ∨ T.dirAt s = 2) ∧
    (∀ j : Fin 3, (j = 1 ∨ j = 2) → ∀ w ∈ (T.partAt s).part j,
      G.Adj (T.partAt s).special w → G.IsLowVertex w → ¬ T.MovedAt s w) ∧
    ((∃ j' : Fin 3, (j' = 1 ∨ j' = 2) ∧ ∃ w' ∈ (T.partAt s).part j',
      G.Adj (T.partAt s).special w' ∧ G.IsLowVertex w' ∧
      ∃ z ∈ (T.partAt s).part (swapIdx j'), G.Adj w' z ∧ G.IsLowVertex z) →
      ∃ z ∈ (T.partAt s).part (swapIdx (T.dirAt s)),
        G.Adj (T.targetAt s) z ∧ G.IsLowVertex z))

/-- Predicate asserting that `T` is a valid partial execution trace of Algorithm 3. -/
def IsAlgo3Trace (T : SwapTrace hG) : Prop :=
  Algo3StepZero T ∧ ∀ s, 0 < s → s < T.len → Algo3StepSucc T s

/-- Definitional expansion of `IsAlgo3Trace`. -/
theorem isAlgo3Trace_def (T : SwapTrace hG) :
    IsAlgo3Trace T = (Algo3StepZero T ∧ ∀ s, 0 < s → s < T.len → Algo3StepSucc T s) := rfl

/-- Logical characterization of `IsAlgo3Trace`. -/
@[grind =]
theorem isAlgo3Trace_iff (T : SwapTrace hG) :
    IsAlgo3Trace T ↔ Algo3StepZero T ∧ ∀ s, 0 < s → s < T.len → Algo3StepSucc T s := Iff.rfl

/-- Termination condition of Algorithm 3 at the final partition `(T.partAt T.len)` (`T.len > 0`):
- Stopping `(1a)`: `T.dirAt (T.len - 1) ∈ {1, 2}` and the opposite clique part contains a moved
  low neighbor of `(T.partAt T.len).special`.
- Stopping `(1b)`: `T.dirAt (T.len - 1) ∈ {1, 2}`, the opposite clique part contains no low
  neighbor of `(T.partAt T.len).special`, and `part 0` contains a moved low neighbor.
- Stopping `(2)`: `T.dirAt (T.len - 1) = 0` and `part 1 ∪ part 2` contains a moved low neighbor.
-/
def Algo3Stops (T : SwapTrace hG) : Prop :=
  0 < T.len ∧
  (((T.dirAt (T.len - 1) = 1 ∨ T.dirAt (T.len - 1) = 2) ∧
    let other := swapIdx (T.dirAt (T.len - 1))
    ((∃ a' ∈ (T.partAt T.len).part other,
        G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a') ∨
     ((∀ w ∈ (T.partAt T.len).part other, G.Adj (T.partAt T.len).special w → ¬ G.IsLowVertex w) ∧
      ∃ a ∈ (T.partAt T.len).part 0,
        G.Adj (T.partAt T.len).special a ∧ G.IsLowVertex a ∧ T.MovedAt T.len a))) ∨
   (T.dirAt (T.len - 1) = 0 ∧
    ∃ j : Fin 3, (j = 1 ∨ j = 2) ∧ ∃ a' ∈ (T.partAt T.len).part j,
      G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a'))

/-- Definitional expansion of `Algo3Stops`. -/
theorem algo3Stops_def (T : SwapTrace hG) :
    Algo3Stops T =
      (0 < T.len ∧
      (((T.dirAt (T.len - 1) = 1 ∨ T.dirAt (T.len - 1) = 2) ∧
        let other := swapIdx (T.dirAt (T.len - 1))
        ((∃ a' ∈ (T.partAt T.len).part other,
            G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a') ∨
         ((∀ w ∈ (T.partAt T.len).part other,
            G.Adj (T.partAt T.len).special w → ¬ G.IsLowVertex w) ∧
          ∃ a ∈ (T.partAt T.len).part 0,
            G.Adj (T.partAt T.len).special a ∧ G.IsLowVertex a ∧ T.MovedAt T.len a))) ∨
       (T.dirAt (T.len - 1) = 0 ∧
        ∃ j : Fin 3, (j = 1 ∨ j = 2) ∧ ∃ a' ∈ (T.partAt T.len).part j,
          G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a'))) := rfl

/-- Logical characterization of `Algo3Stops`. -/
@[grind =]
theorem algo3Stops_iff (T : SwapTrace hG) :
    Algo3Stops T ↔
      0 < T.len ∧
      (((T.dirAt (T.len - 1) = 1 ∨ T.dirAt (T.len - 1) = 2) ∧
        let other := swapIdx (T.dirAt (T.len - 1))
        ((∃ a' ∈ (T.partAt T.len).part other,
            G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a') ∨
         ((∀ w ∈ (T.partAt T.len).part other,
            G.Adj (T.partAt T.len).special w → ¬ G.IsLowVertex w) ∧
          ∃ a ∈ (T.partAt T.len).part 0,
            G.Adj (T.partAt T.len).special a ∧ G.IsLowVertex a ∧ T.MovedAt T.len a))) ∨
       (T.dirAt (T.len - 1) = 0 ∧
        ∃ j : Fin 3, (j = 1 ∨ j = 2) ∧ ∃ a' ∈ (T.partAt T.len).part j,
          G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a')) := Iff.rfl

private lemma swapIdx_clique_iff {j : Fin 3} :
    (swapIdx j = 1 ∨ swapIdx j = 2) ↔ (j = 1 ∨ j = 2) := by fin_cases j <;> decide

private lemma swapIdx_eq_zero_iff {j : Fin 3} : swapIdx j = 0 ↔ j = 0 := by fin_cases j <;> decide

private lemma swapIdx_eq_iff {a b : Fin 3} : swapIdx a = b ↔ a = swapIdx b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma isAlgo3Trace_swapCliques {T : SwapTrace hG} (hT : IsAlgo3Trace T) :
    IsAlgo3Trace T.swapCliques := by
  rw [isAlgo3Trace_iff] at hT ⊢
  simp only [Algo3StepZero, Algo3StepSucc, SwapTrace.swapCliques_len, SwapTrace.swapCliques_dirAt,
    SwapTrace.swapCliques_partAt, SwapTrace.swapCliques_targetAt,
    SwapTrace.swapCliques_movedAt_iff, swapCliqueParts_part, swapCliqueParts_special,
    swapIdx_eq_zero_iff, swapIdx_clique_iff, swapIdx_swapIdx, swapIdx_zero]
  refine ⟨fun hlen ↦ ⟨fun h0 j hj ↦ (hT.1 hlen).1 h0 (swapIdx j) (swapIdx_clique_iff.mpr hj),
    fun h12 ⟨j', hj', w', hw', hadjw, hw'_low, z', hz', hadjz, hz'_low⟩ ↦
      (hT.1 hlen).2 h12 ⟨swapIdx j', swapIdx_clique_iff.mpr hj', w', hw', hadjw, hw'_low,
        z', by rwa [swapIdx_swapIdx], hadjz, hz'_low⟩⟩, fun s hs0 hslen ↦ ?_⟩
  obtain ⟨hs12, hs0'⟩ := hT.2 s hs0 hslen
  refine ⟨fun hprev ↦ by simpa only [swapIdx_eq_iff, swapIdx_swapIdx] using hs12 hprev,
    fun hp0 ↦ ?_⟩
  obtain ⟨hd, hunm, hpref⟩ := hs0' hp0
  exact ⟨hd, fun j hj ↦ hunm (swapIdx j) (swapIdx_clique_iff.mpr hj),
    fun ⟨j', hj', w', hw', hadjw, hw'_low, z', hz', hadjz, hz'_low⟩ ↦
      hpref ⟨swapIdx j', swapIdx_clique_iff.mpr hj', w', hw', hadjw, hw'_low,
        z', by rwa [swapIdx_swapIdx], hadjz, hz'_low⟩⟩

private lemma isAlgo3Trace_snoc_of_zero {T : SwapTrace hG} (hlen : T.len = 0)
    (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j) (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w) (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w)
    (h0 : j = 0 → ∀ j' : Fin 3, (j' = 1 ∨ j' = 2) →
      ∀ u ∈ (T.partAt 0).part j', G.Adj (T.partAt 0).special u → ¬ G.IsLowVertex u)
    (h12 : (j = 1 ∨ j = 2) →
      (∃ j' : Fin 3, (j' = 1 ∨ j' = 2) ∧ ∃ w' ∈ (T.partAt 0).part j',
        G.Adj (T.partAt 0).special w' ∧ G.IsLowVertex w' ∧
        ∃ z ∈ (T.partAt 0).part (swapIdx j'), G.Adj w' z ∧ G.IsLowVertex z) →
      ∃ z ∈ (T.partAt 0).part (swapIdx j), G.Adj w z ∧ G.IsLowVertex z) :
    IsAlgo3Trace (T.snoc j w hw_part hw_adj hw_low hne0 hner) := by
  let T' := T.snoc j w hw_part hw_adj hw_low hne0 hner
  have hp0 : T'.partAt 0 = T.partAt 0 := snoc_partAt_le _ (Nat.zero_le _)
  have hd0 : T'.dirAt 0 = j := by rw [← hlen]; exact snoc_dirAt_len ..
  have ht0 : T'.targetAt 0 = w := by rw [← hlen]; exact snoc_targetAt_len ..
  have hlen' : T'.len = 1 := by rw [snoc_len, hlen]
  rw [isAlgo3Trace_iff]
  refine ⟨fun _ ↦ ⟨fun hdir ↦ ?_, fun hdir hpref ↦ ?_⟩, fun s _ hslen ↦ ?_⟩
  · rw [hd0] at hdir; rw [hp0]; exact h0 hdir
  · rw [hd0] at hdir ⊢; rw [hp0] at hpref ⊢; rw [ht0]; exact h12 hdir hpref
  · exact absurd (hlen' ▸ hslen) (by omega)

private lemma isAlgo3Trace_snoc_of_pos {T : SwapTrace hG} (hT : IsAlgo3Trace T)
    (hlen : 0 < T.len) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j) (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w) (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w)
    (hstep :
      ((T.dirAt (T.len - 1) = 1 ∨ T.dirAt (T.len - 1) = 2) →
        let other := swapIdx (T.dirAt (T.len - 1))
        (j = other ∧
          (∀ u ∈ (T.partAt T.len).part other, G.Adj (T.partAt T.len).special u →
            G.IsLowVertex u → ¬ T.MovedAt T.len u) ∧
          ((∃ w' ∈ (T.partAt T.len).part other, G.Adj (T.partAt T.len).special w' ∧
            G.IsLowVertex w' ∧ ∃ z ∈ (T.partAt T.len).part (T.dirAt (T.len - 1)),
              G.Adj w' z ∧ G.IsLowVertex z) →
            ∃ z ∈ (T.partAt T.len).part (T.dirAt (T.len - 1)),
              G.Adj w z ∧ G.IsLowVertex z)) ∨
        (j = 0 ∧
          (∀ u ∈ (T.partAt T.len).part other, G.Adj (T.partAt T.len).special u →
            ¬ G.IsLowVertex u) ∧
          (∀ u ∈ (T.partAt T.len).part 0, G.Adj (T.partAt T.len).special u →
            G.IsLowVertex u → ¬ T.MovedAt T.len u))) ∧
      (T.dirAt (T.len - 1) = 0 →
        (j = 1 ∨ j = 2) ∧
        (∀ j' : Fin 3, (j' = 1 ∨ j' = 2) → ∀ u ∈ (T.partAt T.len).part j',
          G.Adj (T.partAt T.len).special u → G.IsLowVertex u → ¬ T.MovedAt T.len u) ∧
        ((∃ j' : Fin 3, (j' = 1 ∨ j' = 2) ∧ ∃ w' ∈ (T.partAt T.len).part j',
          G.Adj (T.partAt T.len).special w' ∧ G.IsLowVertex w' ∧
          ∃ z ∈ (T.partAt T.len).part (swapIdx j'), G.Adj w' z ∧ G.IsLowVertex z) →
          ∃ z ∈ (T.partAt T.len).part (swapIdx j), G.Adj w z ∧ G.IsLowVertex z))) :
    IsAlgo3Trace (T.snoc j w hw_part hw_adj hw_low hne0 hner) := by
  let T' := T.snoc j w hw_part hw_adj hw_low hne0 hner
  rw [isAlgo3Trace_iff] at hT ⊢
  refine ⟨fun _ ↦ ?_, fun s hs0 hslen ↦ ?_⟩
  · rw [snoc_partAt_le _ (Nat.zero_le _), snoc_dirAt_lt _ hlen, snoc_targetAt_lt _ hlen]
    exact hT.1 hlen
  · have hs_le : s ≤ T.len := by rw [snoc_len] at hslen; omega
    simp only [Algo3StepSucc, snoc_partAt_le _ hs_le,
      snoc_dirAt_lt _ (show s - 1 < T.len by omega), snoc_movedAt_iff_of_le _ hs_le]
    rcases lt_or_eq_of_le hs_le with hslt | rfl
    · simp only [snoc_dirAt_lt _ hslt, snoc_targetAt_lt _ hslt]; exact hT.2 s hs0 hslt
    · simp only [snoc_dirAt_len, snoc_targetAt_len]; exact hstep

private lemma fin3_eq_cases (x : Fin 3) : (x = 1 ∨ x = 2) ∨ x = 0 := by fin_cases x <;> simp

end Algo3Spec

section Algo3Termination

/-- Existence and termination of Algorithm 3: from any proper `(2, 3, 3)`-partition `P₀` of a
finite `9`-vertex-critical graph `G` with `G.maxDegree = 9` forbidding `R₁`, `R₃`, and `R₁₀`,
there exists a finite Algorithm 3 trace starting at `P₀` and terminating under `Algo3Stops`. -/
theorem exists_algo3_termination {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotR1 : ¬ ContainsR1 G) (hnotR3 : ¬ ContainsR3 G) (hnotR10 : ¬ ContainsR10 G)
    (P₀ : Partition233 G) (hP₀ : P₀.IsProper) :
    ∃ T : SwapTrace hG, T.partAt 0 = P₀ ∧ IsAlgo3Trace T ∧ Algo3Stops T := by
  classical
  have hinit : IsAlgo3Trace (SwapTrace.init hG P₀ hP₀) := by
    rw [isAlgo3Trace_iff]
    refine ⟨fun h ↦ absurd h (lt_irrefl _), fun s _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
  have hext : ∀ T : SwapTrace hG, IsAlgo3Trace T → ¬ Algo3Stops T →
      ∃ (j : Fin 3) (w : V) (hw_part : w ∈ (T.partAt T.len).part j)
        (hw_adj : G.Adj (T.partAt T.len).special w) (hw_low : G.IsLowVertex w)
        (hne0 : w ≠ (T.partAt 0).special) (hner : ∀ r, r < T.len → T.targetAt r ≠ w),
        IsAlgo3Trace (T.snoc j w hw_part hw_adj hw_low hne0 hner) := by
    intro T hT hnot_stop
    let P_last := T.partAt T.len
    have hP_last : P_last.IsProper := T.properAt T.len le_rfl
    rcases Nat.eq_zero_or_pos T.len with hlen0 | hlen
    · have hex_nbr := exists_low_neighbor_of_not_containsR1 hG hΔ hnotR1 P_last hP_last
      by_cases hcl : ∃ j : Fin 3, (j = 1 ∨ j = 2) ∧ ∃ w ∈ P_last.part j,
          G.Adj P_last.special w ∧ G.IsLowVertex w
      · have hne0 : ∀ {j' : Fin 3} {w' : V}, w' ∈ P_last.part j' → w' ≠ (T.partAt 0).special :=
          fun {j'} {w'} hw' ↦ by rw [← hlen0]; exact P_last.ne_special_of_mem_part hw'
        have hner : ∀ {w' : V}, ∀ r, r < T.len → T.targetAt r ≠ w' := fun _ hr ↦ by omega
        let P_cl := ∃ j' : Fin 3, (j' = 1 ∨ j' = 2) ∧ ∃ w' ∈ P_last.part j',
          G.Adj P_last.special w' ∧ G.IsLowVertex w' ∧
          ∃ z ∈ P_last.part (swapIdx j'), G.Adj w' z ∧ G.IsLowVertex z
        have hpick : ∃ j : Fin 3, (j = 1 ∨ j = 2) ∧ ∃ w ∈ P_last.part j,
            G.Adj P_last.special w ∧ G.IsLowVertex w ∧
            (P_cl → ∃ z ∈ P_last.part (swapIdx j), G.Adj w z ∧ G.IsLowVertex z) := by
          by_cases hpref : P_cl
          · obtain ⟨j, hj, w, hw_p, hw_a, hw_l, hz⟩ := hpref
            exact ⟨j, hj, w, hw_p, hw_a, hw_l, fun _ ↦ hz⟩
          · obtain ⟨j, hj, w, hw_p, hw_a, hw_l⟩ := hcl
            exact ⟨j, hj, w, hw_p, hw_a, hw_l, fun h ↦ absurd h hpref⟩
        obtain ⟨j, hj, w, hw_part, hw_adj, hw_low, hz⟩ := hpick
        refine ⟨j, w, hw_part, hw_adj, hw_low, hne0 hw_part, hner,
          isAlgo3Trace_snoc_of_zero hlen0 j w hw_part hw_adj hw_low (hne0 hw_part) hner
            (fun hj0 ↦ by rcases hj with rfl | rfl <;> simp at hj0)
            (fun _ hpref' ↦ by
              dsimp [P_last, P_cl] at hz ⊢; rw [hlen0] at hz; exact hz hpref')⟩
      · push Not at hcl
        obtain ⟨j, w, hw_part, hw_adj, hw_low⟩ := hex_nbr
        have hj0 : j = 0 := by
          fin_cases j
          · rfl
          · exact absurd hw_low (hcl 1 (Or.inl rfl) w hw_part hw_adj)
          · exact absurd hw_low (hcl 2 (Or.inr rfl) w hw_part hw_adj)
        subst hj0
        have hne0 : w ≠ (T.partAt 0).special := by
          rw [← hlen0]; exact P_last.ne_special_of_mem_part hw_part
        have hner : ∀ r, r < T.len → T.targetAt r ≠ w := fun _ hr ↦ by omega
        refine ⟨0, w, hw_part, hw_adj, hw_low, hne0, hner,
          isAlgo3Trace_snoc_of_zero hlen0 0 w hw_part hw_adj hw_low hne0 hner
            (fun _ j' hj' u hu hadj ↦ hcl j' hj' u (by simpa [P_last, hlen0] using hu)
              (by simpa [P_last, hlen0] using hadj))
            (fun h ↦ by rcases h with h | h <;> simp at h)⟩
    · have hs_lt : T.len - 1 < T.len := Nat.sub_lt hlen Nat.one_pos
      have hs1_eq : (T.len - 1) + 1 = T.len := Nat.sub_add_cancel hlen
      have hsp_last : P_last.special = T.targetAt (T.len - 1) := by
        simpa [P_last, hs1_eq] using T.special_succ hs_lt
      have hprev_mem : (T.partAt (T.len - 1)).special ∈ P_last.part (T.dirAt (T.len - 1)) := by
        simpa [P_last] using T.special_enters_part_and_stays hs_lt T.len (by omega) le_rfl
      have hprev_adj : G.Adj P_last.special (T.partAt (T.len - 1)).special := by
        rw [hsp_last]; exact (T.targetAdj (T.len - 1) hs_lt).symm
      have hprev_low : G.IsLowVertex (T.partAt (T.len - 1)).special :=
        (T.properAt (T.len - 1) hs_lt.le).isLowVertex
      rw [algo3Stops_iff] at hnot_stop
      push Not at hnot_stop
      have hstop' := hnot_stop hlen
      rcases fin3_eq_cases (T.dirAt (T.len - 1)) with hcl | h0
      · let other := swapIdx (T.dirAt (T.len - 1))
        have hstop1 := not_or.mp (hstop'.1 hcl)
        by_cases hex_other : ∃ w ∈ P_last.part other, G.Adj P_last.special w ∧ G.IsLowVertex w
        · have hunm_other : ∀ u ∈ P_last.part other, G.Adj P_last.special u → G.IsLowVertex u →
              ¬ T.MovedAt T.len u :=
            fun u hu hadj hu_low hm ↦ hstop1.1 ⟨u, hu, hadj, hu_low, hm⟩
          let P_o := ∃ w' ∈ P_last.part other, G.Adj P_last.special w' ∧
            G.IsLowVertex w' ∧ ∃ z ∈ P_last.part (T.dirAt (T.len - 1)),
              G.Adj w' z ∧ G.IsLowVertex z
          have hpick : ∃ w ∈ P_last.part other, G.Adj P_last.special w ∧ G.IsLowVertex w ∧
              (P_o → ∃ z ∈ P_last.part (T.dirAt (T.len - 1)), G.Adj w z ∧ G.IsLowVertex z) := by
            by_cases hpref : P_o
            · obtain ⟨w, hw_p, hw_a, hw_l, hz⟩ := hpref
              exact ⟨w, hw_p, hw_a, hw_l, fun _ ↦ hz⟩
            · obtain ⟨w, hw_p, hw_a, hw_l⟩ := hex_other
              exact ⟨w, hw_p, hw_a, hw_l, fun h ↦ absurd h hpref⟩
          obtain ⟨w, hw_part, hw_adj, hw_low, hz⟩ := hpick
          have hne := (not_movedAt_iff_ne hlen).mp (hunm_other w hw_part hw_adj hw_low)
          refine ⟨other, w, hw_part, hw_adj, hw_low, hne.1, hne.2,
            isAlgo3Trace_snoc_of_pos hT hlen other w hw_part hw_adj hw_low hne.1 hne.2
              ⟨fun _ ↦ Or.inl ⟨rfl, hunm_other, hz⟩,
                fun h0' ↦ by rcases hcl with h | h <;> simp [h0'] at h⟩⟩
        · push Not at hex_other
          obtain ⟨x, hx_part, hx_adj, hx_low⟩ :=
            exists_low_cycle_neighbor_of_no_other_clique_low_of_not_containsR10
              hG hΔ hnotR10 P_last hP_last (T.dirAt (T.len - 1)) hcl
              (T.partAt (T.len - 1)).special hprev_mem hprev_adj hprev_low hex_other
          have hunm_0 : ∀ u ∈ P_last.part 0, G.Adj P_last.special u → G.IsLowVertex u →
              ¬ T.MovedAt T.len u :=
            fun u hu hadj hu_low hm ↦ hstop1.2 ⟨hex_other, u, hu, hadj, hu_low, hm⟩
          have hne := (not_movedAt_iff_ne hlen).mp (hunm_0 x hx_part hx_adj hx_low)
          refine ⟨0, x, hx_part, hx_adj, hx_low, hne.1, hne.2,
            isAlgo3Trace_snoc_of_pos hT hlen 0 x hx_part hx_adj hx_low hne.1 hne.2
              ⟨fun _ ↦ Or.inr ⟨rfl, hex_other, hunm_0⟩,
                fun h0' ↦ by rcases hcl with h | h <;> simp [h0'] at h⟩⟩
      · have hprev0_mem : (T.partAt (T.len - 1)).special ∈ P_last.part 0 := h0 ▸ hprev_mem
        obtain ⟨j, hj, w, hw_part, hw_adj, hw_low⟩ :=
          exists_low_clique_neighbor_of_cycle_low_of_not_containsR3 hG hΔ hnotR3 P_last hP_last
            (T.partAt (T.len - 1)).special hprev0_mem hprev_adj hprev_low
        have hunm_cl : ∀ j' : Fin 3, (j' = 1 ∨ j' = 2) → ∀ u ∈ P_last.part j',
            G.Adj P_last.special u → G.IsLowVertex u → ¬ T.MovedAt T.len u :=
          fun j' hj' u hu hadj hu_low hm ↦ hstop'.2 h0 j' hj' u hu hadj hu_low hm
        let P_cl := ∃ j' : Fin 3, (j' = 1 ∨ j' = 2) ∧ ∃ w' ∈ P_last.part j',
          G.Adj P_last.special w' ∧ G.IsLowVertex w' ∧
          ∃ z ∈ P_last.part (swapIdx j'), G.Adj w' z ∧ G.IsLowVertex z
        have hpick : ∃ j' : Fin 3, (j' = 1 ∨ j' = 2) ∧ ∃ w' ∈ P_last.part j',
            G.Adj P_last.special w' ∧ G.IsLowVertex w' ∧
            (P_cl → ∃ z ∈ P_last.part (swapIdx j'), G.Adj w' z ∧ G.IsLowVertex z) := by
          by_cases hpref : P_cl
          · obtain ⟨j', hj', w', hw'_p, hw'_a, hw'_l, hz'⟩ := hpref
            exact ⟨j', hj', w', hw'_p, hw'_a, hw'_l, fun _ ↦ hz'⟩
          · exact ⟨j, hj, w, hw_part, hw_adj, hw_low, fun h ↦ absurd h hpref⟩
        obtain ⟨j', hj', w', hw'_part, hw'_adj, hw'_low, hz'⟩ := hpick
        have hne := (not_movedAt_iff_ne hlen).mp (hunm_cl j' hj' w' hw'_part hw'_adj hw'_low)
        refine ⟨j', w', hw'_part, hw'_adj, hw'_low, hne.1, hne.2,
          isAlgo3Trace_snoc_of_pos hT hlen j' w' hw'_part hw'_adj hw'_low hne.1 hne.2
            ⟨fun hcl' ↦ by rcases hcl' with h | h <;> simp [h0] at h,
              fun _ ↦ ⟨hj', hunm_cl, hz'⟩⟩⟩
  obtain ⟨T, ⟨hpart0, hvalid⟩, hstop⟩ := SwapTrace.exists_maximal_swapTrace P₀ hP₀
    (fun T ↦ T.partAt 0 = P₀ ∧ IsAlgo3Trace T) Algo3Stops ⟨rfl, hinit⟩
    fun T ⟨hT0, hT⟩ hns ↦ by
      obtain ⟨j, w, hw_part, hw_adj, hw_low, hne0, hner, hvalid'⟩ := hext T hT hns
      refine ⟨j, w, hw_part, hw_adj, hw_low, hne0, hner, ?_, hvalid'⟩
      rw [snoc_partAt_le _ (Nat.zero_le _)]; exact hT0
  exact ⟨T, hpart0, hvalid, hstop⟩

end Algo3Termination

/-! ### 3. Impossibility of Stopping Condition `(1b)` (Case 1) -/

section Case1

variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}

private lemma movedAt_special_lt {T : SwapTrace hG} {r k : ℕ} (hrk : r < k) (hk : k ≤ T.len) :
    T.MovedAt k (T.partAt r).special := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact T.movedAt_init_special_of_pos hrk
  · exact T.movedAt_mono hrk.le (T.movedAt_special_of_pos hrpos (hrk.le.trans hk))

private lemma no_moved_low_of_clique_dir {T : SwapTrace hG} (hT : IsAlgo3Trace T)
    {s : ℕ} (hs0 : 0 < s) (hslen : s < T.len)
    (hdir : T.dirAt s = 1 ∨ T.dirAt s = 2)
    {w : V} (hw_part : w ∈ (T.partAt s).part (T.dirAt s))
    (hw_adj : G.Adj (T.partAt s).special w) (hw_low : G.IsLowVertex w)
    (hw_mov : T.MovedAt s w) : False := by
  rw [isAlgo3Trace_iff] at hT
  obtain ⟨hs12, hs0'⟩ := hT.2 s hs0 hslen
  rcases fin3_eq_cases (T.dirAt (s - 1)) with (hprev | hprev) | hprev
  · rcases hs12 (Or.inl hprev) with ⟨hds, hunm, _⟩ | ⟨hds, _, _⟩
    · exact (hds ▸ hunm) w hw_part hw_adj hw_low hw_mov
    · rcases hdir with h | h <;> simp [hds] at h
  · rcases hs12 (Or.inr hprev) with ⟨hds, hunm, _⟩ | ⟨hds, _, _⟩
    · exact (hds ▸ hunm) w hw_part hw_adj hw_low hw_mov
    · rcases hdir with h | h <;> simp [hds] at h
  · exact (hs0' hprev).2.1 (T.dirAt s) hdir w hw_part hw_adj hw_low hw_mov

/-- Algorithm 3 cannot terminate under stopping condition `(1b)`, i.e., with
`T.dirAt (T.len - 1) ∈ {1, 2}` and a moved low neighbor `a` of `(T.partAt T.len).special` in
`(T.partAt T.len).part 0`. -/
theorem algo3_not_stop_1b {T : SwapTrace hG} (hT : IsAlgo3Trace T) (hlen : 0 < T.len)
    (hdir_last : T.dirAt (T.len - 1) = 1 ∨ T.dirAt (T.len - 1) = 2)
    (ha : ∃ a ∈ (T.partAt T.len).part 0,
      G.Adj (T.partAt T.len).special a ∧ G.IsLowVertex a ∧ T.MovedAt T.len a) :
    False := by
  obtain ⟨a, ha_part, ha_adj, ha_low, ha_mov⟩ := ha
  let P_f := T.partAt T.len
  let v_i := P_f.special
  obtain ⟨j_a, k_a, hk_a_lt, hsp_a, hdir_a, _, _, hstays_a⟩ :=
    T.exists_special_of_moved_ne_special le_rfl ha_mov (P_f.ne_special_of_mem_part ha_part)
  have hj_a : j_a = 0 := by_contra fun hne ↦
    Set.disjoint_left.mp (P_f.pairwise_disjoint hne) (hstays_a T.len hk_a_lt le_rfl) ha_part
  subst hj_a
  have hs_lt : T.len - 1 < T.len := Nat.sub_lt hlen Nat.one_pos
  have hs1 : (T.len - 1) + 1 = T.len := Nat.sub_add_cancel hlen
  have hv_eq : v_i = T.targetAt (T.len - 1) := by
    simpa [v_i, P_f, hs1] using T.special_succ hs_lt
  have hv_unm : ¬ T.MovedAt (T.len - 1) v_i := hv_eq ▸ T.not_movedAt_target hs_lt
  have hv_low : G.IsLowVertex v_i := (T.properAt T.len le_rfl).isLowVertex
  have hv_part_pred : v_i ∈ (T.partAt (T.len - 1)).part (T.dirAt (T.len - 1)) :=
    hv_eq ▸ T.targetPart (T.len - 1) hs_lt
  rcases Nat.eq_zero_or_pos k_a with rfl | hk_a_pos
  · have hv_part0 : v_i ∈ (T.partAt 0).part (T.dirAt (T.len - 1)) := by
      rw [T.unmoved_mem_part_iff hs_lt.le hv_unm 0 (Nat.zero_le _),
        ← T.unmoved_mem_part_iff hs_lt.le hv_unm (T.len - 1) le_rfl]
      exact hv_part_pred
    rw [isAlgo3Trace_iff] at hT
    exact (hT.1 hlen).1 hdir_a (T.dirAt (T.len - 1)) hdir_last v_i hv_part0
      (hsp_a ▸ ha_adj.symm) hv_low
  · have hj_prev : T.dirAt (k_a - 1) = 1 ∨ T.dirAt (k_a - 1) = 2 := by
      rw [isAlgo3Trace_iff] at hT
      rcases fin3_eq_cases (T.dirAt (k_a - 1)) with hcl | hp0
      · exact hcl
      · exfalso; rcases ((hT.2 k_a hk_a_pos hk_a_lt).2 hp0).1 with h | h <;> simp [hdir_a] at h
    have hk_ne_pred : k_a ≠ T.len - 1 := fun h ↦ by
      rw [h] at hdir_a; rcases hdir_last with h1 | h1 <;> simp [hdir_a] at h1
    have hk_lt_pred : k_a < T.len - 1 := lt_of_le_of_ne (Nat.le_pred_of_lt hk_a_lt) hk_ne_pred
    have hk_pred_lt : k_a - 1 < T.len - 1 := by omega
    let a' := (T.partAt (k_a - 1)).special
    have ha'_low : G.IsLowVertex a' := (T.properAt (k_a - 1) (by omega)).isLowVertex
    have hka_succ : (k_a - 1) + 1 = k_a := Nat.sub_add_cancel hk_a_pos
    have ha_targ : a = T.targetAt (k_a - 1) := by
      have hsp' := T.special_succ (show k_a - 1 < T.len by omega)
      rw [hka_succ, hsp_a] at hsp'; exact hsp'
    have ha_part_prev : a ∈ (T.partAt (k_a - 1)).part (T.dirAt (k_a - 1)) :=
      ha_targ ▸ T.targetPart (k_a - 1) (by omega)
    have ha'_adj_a : G.Adj a' a := ha_targ ▸ T.targetAdj (k_a - 1) (by omega)
    have ha'_stays : ∀ r, k_a ≤ r → r ≤ T.len → a' ∈ (T.partAt r).part (T.dirAt (k_a - 1)) :=
      fun r hr1 hr2 ↦ T.special_enters_part_and_stays (by omega) r (by omega) hr2
    by_cases hsame : T.dirAt (T.len - 1) = T.dirAt (k_a - 1)
    · have hv_part_prev : v_i ∈ (T.partAt (k_a - 1)).part (T.dirAt (k_a - 1)) := by
        rw [← hsame, T.unmoved_mem_part_iff hs_lt.le hv_unm (k_a - 1) hk_pred_lt.le,
          ← T.unmoved_mem_part_iff hs_lt.le hv_unm (T.len - 1) le_rfl]
        exact hv_part_pred
      have ha_comp : a ∈ (T.partAt (k_a - 1)).partCompSet (T.dirAt (k_a - 1)) :=
        (mem_partCompSet_of_mem_part_adj (T.partAt (k_a - 1)) ha_part_prev ha'_adj_a).1
      have hv_comp_sdiff :
          v_i ∈ (T.partAt (k_a - 1)).partCompSet (T.dirAt (k_a - 1)) \ {a'} :=
        ⟨(T.partAt (k_a - 1)).mem_partCompSet_of_adj (T.dirAt (k_a - 1)) ha_comp
            (Set.mem_insert_of_mem _ hv_part_prev) ha_adj.symm,
          (T.partAt (k_a - 1)).ne_special_of_mem_part hv_part_prev⟩
      have ha'_adj_vi : G.Adj a' v_i :=
        (mem_part_and_adj_of_mem_clique_partCompSet hG (T.partAt (k_a - 1))
          (T.properAt (k_a - 1) (by omega)) hj_prev hv_comp_sdiff).2
      have hv_comp : v_i ∈ (T.partAt (T.len - 1)).partCompSet (T.dirAt (T.len - 1)) :=
        hv_eq ▸ (T.targetMemComp hs_lt).1
      have ha'_part_pred : a' ∈ (T.partAt (T.len - 1)).part (T.dirAt (T.len - 1)) :=
        hsame ▸ ha'_stays (T.len - 1) hk_lt_pred.le hs_lt.le
      have ha'_comp_sdiff :
          a' ∈ (T.partAt (T.len - 1)).partCompSet (T.dirAt (T.len - 1)) \
            {(T.partAt (T.len - 1)).special} :=
        ⟨(T.partAt (T.len - 1)).mem_partCompSet_of_adj (T.dirAt (T.len - 1)) hv_comp
            (Set.mem_insert_of_mem _ ha'_part_pred) (hv_eq ▸ ha'_adj_vi.symm),
          (T.partAt (T.len - 1)).ne_special_of_mem_part ha'_part_pred⟩
      have hsp_adj_a' : G.Adj (T.partAt (T.len - 1)).special a' :=
        (mem_part_and_adj_of_mem_clique_partCompSet hG (T.partAt (T.len - 1))
          (T.properAt (T.len - 1) hs_lt.le) hdir_last ha'_comp_sdiff).2
      exact no_moved_low_of_clique_dir hT (by omega) hs_lt hdir_last ha'_part_pred
        hsp_adj_a' ha'_low (movedAt_special_lt hk_pred_lt hs_lt.le)
    · have hother : T.dirAt (T.len - 1) = swapIdx (T.dirAt (k_a - 1)) := by
        rcases hj_prev with h1 | h2 <;> rcases hdir_last with l1 | l2
        · exact absurd (l1.trans h1.symm) hsame
        · rw [h1, l2, swapIdx_one]
        · rw [h2, l1, swapIdx_two]
        · exact absurd (l2.trans h2.symm) hsame
      have hv_part_ka : v_i ∈ (T.partAt k_a).part (swapIdx (T.dirAt (k_a - 1))) := by
        rw [← hother, T.unmoved_mem_part_iff hs_lt.le hv_unm k_a hk_lt_pred.le,
          ← T.unmoved_mem_part_iff hs_lt.le hv_unm (T.len - 1) le_rfl]
        exact hv_part_pred
      rw [isAlgo3Trace_iff] at hT
      rcases (hT.2 k_a hk_a_pos hk_a_lt).1 hj_prev with ⟨h, _⟩ | ⟨_, hno, _⟩
      · rcases hj_prev with hp | hp <;> simp [hp, hdir_a] at h
      · exact hno v_i hv_part_ka (hsp_a ▸ ha_adj.symm) hv_low

end Case1

/-! ### 4. Case 2: Stopping Conditions `(1a)` and `(2)` (`Claims 12–17`) -/

section Case2Helpers

variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}

private lemma extract_clique_third_of_isProper (hG : G.IsVertexCritical 9)
    (P : Partition233 G) (hP : P.IsProper) (j : Fin 3) (hj : t233 j = 3)
    {x z : V} (hx_part : x ∈ P.part j) (hx_adj : G.Adj P.special x)
    (hz_part : z ∈ P.part j) (hz_adj : G.Adj P.special z) (hxz : x ≠ z) :
    ∃ u : V, u ∈ P.part j ∧ P.special ≠ u ∧ x ≠ u ∧ z ≠ u ∧
      G.Adj P.special u ∧ G.Adj x u ∧ G.Adj z u := by
  obtain ⟨y₁, y₂, y₃, hnodup, _, _, hnbr, hcl⟩ := partCompSet_clique_of_isProper hG P hP j hj
  have hx_mem : x ∈ ({y₁, y₂, y₃} : Set V) := hnbr ▸ ⟨hx_adj, hx_part⟩
  have hz_mem : z ∈ ({y₁, y₂, y₃} : Set V) := hnbr ▸ ⟨hz_adj, hz_part⟩
  have h1 : y₁ ∈ P.part j := (hnbr.symm.subset (by simp)).2
  have h2 : y₂ ∈ P.part j := (hnbr.symm.subset (by simp)).2
  have h3 : y₃ ∈ P.part j := (hnbr.symm.subset (by simp)).2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hs1, hs2, hs3⟩, ⟨h12, h13⟩, ⟨h23, _⟩⟩
  rcases hx_mem with rfl | rfl | rfl <;> rcases hz_mem with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxz
    | exact ⟨y₃, h3, hs3, h13, h23, hcl (by simp) (by simp) hs3,
        hcl (by simp) (by simp) h13, hcl (by simp) (by simp) h23⟩
    | exact ⟨y₃, h3, hs3, h23, h13, hcl (by simp) (by simp) hs3,
        hcl (by simp) (by simp) h23, hcl (by simp) (by simp) h13⟩
    | exact ⟨y₂, h2, hs2, h12, Ne.symm h23, hcl (by simp) (by simp) hs2,
        hcl (by simp) (by simp) h12, hcl (by simp) (by simp) (Ne.symm h23)⟩
    | exact ⟨y₂, h2, hs2, Ne.symm h23, h12, hcl (by simp) (by simp) hs2,
        hcl (by simp) (by simp) (Ne.symm h23), hcl (by simp) (by simp) h12⟩
    | exact ⟨y₁, h1, hs1, Ne.symm h12, Ne.symm h13, hcl (by simp) (by simp) hs1,
        hcl (by simp) (by simp) (Ne.symm h12), hcl (by simp) (by simp) (Ne.symm h13)⟩
    | exact ⟨y₁, h1, hs1, Ne.symm h13, Ne.symm h12, hcl (by simp) (by simp) hs1,
        hcl (by simp) (by simp) (Ne.symm h13), hcl (by simp) (by simp) (Ne.symm h12)⟩

private lemma extract_clique_pair_of_isProper (hG : G.IsVertexCritical 9)
    (P : Partition233 G) (hP : P.IsProper) (j : Fin 3) (hj : t233 j = 3)
    {x : V} (hx_part : x ∈ P.part j) (hx_adj : G.Adj P.special x) :
    ∃ u w : V, u ∈ P.part j ∧ w ∈ P.part j ∧
      P.special ≠ u ∧ P.special ≠ w ∧ x ≠ u ∧ x ≠ w ∧ u ≠ w ∧
      G.Adj P.special u ∧ G.Adj P.special w ∧ G.Adj x u ∧ G.Adj x w ∧ G.Adj u w := by
  obtain ⟨y₁, y₂, y₃, hnodup, _, _, hnbr, hcl⟩ := partCompSet_clique_of_isProper hG P hP j hj
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  have hx_mem : x ∈ ({y₁, y₂, y₃} : Set V) := hnbr ▸ ⟨hx_adj, hx_part⟩
  obtain ⟨u, hu_mem, hxu⟩ : ∃ u ∈ ({y₁, y₂, y₃} : Set V), x ≠ u := by
    by_cases h : x = y₁
    · exact ⟨y₂, by simp, h ▸ hnodup.2.1.1⟩
    · exact ⟨y₁, by simp, h⟩
  have hu_nbr : G.Adj P.special u ∧ u ∈ P.part j := hnbr.symm.subset hu_mem
  have hxu_adj : G.Adj x u :=
    hcl (Set.mem_insert_of_mem _ hx_mem) (Set.mem_insert_of_mem _ hu_mem) hxu
  obtain ⟨w, hw_part, hsw, hxw, huw, hsw_adj, hxw_adj, huw_adj⟩ :=
    extract_clique_third_of_isProper hG P hP j hj hx_part hx_adj hu_nbr.2 hu_nbr.1 hxu
  exact ⟨u, w, hu_nbr.2, hw_part, (P.ne_special_of_mem_part hu_nbr.2).symm, hsw,
    hxu, hxw, huw, hu_nbr.1, hsw_adj, hxu_adj, hxw_adj, huw_adj⟩

private def k3E6Map (k0 k1 k2 e0 e1 e2 e3 e4 e5 : V) : Fin 3 ⊕ Fin 6 → V
  | .inl 0 => k0 | .inl 1 => k1 | .inl 2 => k2
  | .inr 0 => e0 | .inr 1 => e1 | .inr 2 => e2 | .inr 3 => e3 | .inr 4 => e4 | .inr 5 => e5

omit [Finite V] in
private lemma injective_of_buckets (P : Partition233 G) (f : Fin 3 ⊕ Fin 6 → V)
    (b : Fin 3 ⊕ Fin 6 → Fin 4)
    (h0 : ∀ x, b x = 0 → f x ∈ P.part 0) (h1 : ∀ x, b x = 1 → f x ∈ P.part 1)
    (h2 : ∀ x, b x = 2 → f x ∈ P.part 2) (h3 : ∀ x, b x = 3 → f x = P.special)
    (hsame : ∀ x y, x ≠ y → b x = b y → f x ≠ f y) :
    Function.Injective f := by
  intro x y hxy; by_contra hne
  by_cases hb : b x = b y
  · exact hsame x y hne hb hxy
  · generalize hbx : b x = bx at hb; generalize hby : b y = by_ at hb
    fin_cases bx <;> fin_cases by_
    all_goals first
      | exact absurd rfl hb
      | exact P.ne_of_mem_part_of_mem_part (by decide) (h0 x hbx) (h1 y hby) hxy
      | exact P.ne_of_mem_part_of_mem_part (by decide) (h0 x hbx) (h2 y hby) hxy
      | exact P.ne_of_mem_part_of_mem_part (by decide) (h1 x hbx) (h0 y hby) hxy
      | exact P.ne_of_mem_part_of_mem_part (by decide) (h1 x hbx) (h2 y hby) hxy
      | exact P.ne_of_mem_part_of_mem_part (by decide) (h2 x hbx) (h0 y hby) hxy
      | exact P.ne_of_mem_part_of_mem_part (by decide) (h2 x hbx) (h1 y hby) hxy
      | exact P.ne_special_of_mem_part (h0 x hbx) (h3 y hby ▸ hxy)
      | exact P.ne_special_of_mem_part (h1 x hbx) (h3 y hby ▸ hxy)
      | exact P.ne_special_of_mem_part (h2 x hbx) (h3 y hby ▸ hxy)
      | exact (P.ne_special_of_mem_part (h0 y hby)).symm (h3 x hbx ▸ hxy)
      | exact (P.ne_special_of_mem_part (h1 y hby)).symm (h3 x hbx ▸ hxy)
      | exact (P.ne_special_of_mem_part (h2 y hby)).symm (h3 x hbx ▸ hxy)

private def minus4Bucket : Fin 3 ⊕ Fin 6 → Fin 4
  | .inl 0 => 3 | .inl 1 => 2 | .inl 2 => 1
  | .inr 0 => 1 | .inr 1 => 0 | .inr 2 => 0 | .inr 3 => 1 | .inr 4 => 2 | .inr 5 => 2

private def minus4MissingFinset : Finset (Sym2 (Fin 3 ⊕ Fin 6)) :=
  {s(.inl 1, .inr 1), s(.inl 1, .inr 2), s(.inl 2, .inr 1), s(.inl 2, .inr 2)}

private lemma card_minus4MissingFinset_le : #minus4MissingFinset ≤ 4 := by decide

private def minus6Bucket : Fin 3 ⊕ Fin 6 → Fin 4
  | .inl 0 => 3 | .inl 1 => 1 | .inl 2 => 0
  | .inr 0 => 1 | .inr 1 => 0 | .inr 2 => 1 | .inr 3 => 2 | .inr 4 => 2 | .inr 5 => 2

private def minus6MissingFinset : Finset (Sym2 (Fin 3 ⊕ Fin 6)) :=
  { s(.inl 1, .inr 3), s(.inl 1, .inr 4), s(.inl 1, .inr 5),
    s(.inl 2, .inr 3), s(.inl 2, .inr 4), s(.inl 2, .inr 5) }

private lemma card_minus6MissingFinset_le : #minus6MissingFinset ≤ 6 := by decide

private noncomputable def swapProp (hG : G.IsVertexCritical 9)
    (P : Partition233 G) (hP : P.IsProper) (j : Fin 3) {x : V}
    (hx_part : x ∈ P.part j) (hx_adj : G.Adj P.special x) : Partition233 G :=
  swap233 hG P hP.isOptimal j (partDegree_eq_of_isProper hG P hP j)
    (mem_partCompSet_of_mem_part_adj P hx_part hx_adj)

private lemma swapProp_isProper (hG : G.IsVertexCritical 9)
    (P : Partition233 G) (hP : P.IsProper) (j : Fin 3) {x : V}
    (hx_part : x ∈ P.part j) (hx_adj : G.Adj P.special x) (hx_low : G.IsLowVertex x) :
    (swapProp hG P hP j hx_part hx_adj).IsProper :=
  swap233_isProper hG P hP j (mem_partCompSet_of_mem_part_adj P hx_part hx_adj) hx_low

private lemma swapProp_special (hG : G.IsVertexCritical 9)
    (P : Partition233 G) (hP : P.IsProper) (j : Fin 3) {x : V}
    (hx_part : x ∈ P.part j) (hx_adj : G.Adj P.special x) :
    (swapProp hG P hP j hx_part hx_adj).special = x := swap233_special _ _ _ _ _ _

private lemma swapProp_part_self (hG : G.IsVertexCritical 9)
    (P : Partition233 G) (hP : P.IsProper) (j : Fin 3) {x : V}
    (hx_part : x ∈ P.part j) (hx_adj : G.Adj P.special x) :
    (swapProp hG P hP j hx_part hx_adj).part j = insert P.special (P.part j \ {x}) :=
  swap233_part_self _ _ _ _ _ _

private lemma swapProp_part_ne (hG : G.IsVertexCritical 9)
    (P : Partition233 G) (hP : P.IsProper) (j : Fin 3) {x : V}
    (hx_part : x ∈ P.part j) (hx_adj : G.Adj P.special x) {i : Fin 3} (hij : i ≠ j) :
    (swapProp hG P hP j hx_part hx_adj).part i = P.part i := swap233_part_ne _ _ _ _ _ _ hij

omit [Finite V] in
private lemma walk_mem_of_closed {S₀ T : Set V}
    (hclosed : ∀ x ∈ S₀, ∀ y ∈ T, G.Adj x y → y ∈ S₀)
    {u v : T} (p : (G.induce T).Walk u v) (hu : u.1 ∈ S₀) : v.1 ∈ S₀ := by
  induction p with
  | nil => exact hu
  | @cons a b _ hab _ ih => exact ih (hclosed a.1 hu b.1 b.2 hab)

omit [Finite V] in
private lemma walk_mem_partCompSet (P : Partition233 G) {S₀ : Set V} (hsub : S₀ ⊆ P.part 0)
    {u v : S₀} (q : (G.induce S₀).Walk u v) (hu : u.1 ∈ P.partCompSet 0) :
    v.1 ∈ P.partCompSet 0 := by
  induction q with
  | nil => exact hu
  | @cons a b _ hab _ ih =>
    exact ih (P.mem_partCompSet_of_adj 0 hu (Set.mem_insert_of_mem _ (hsub b.2)) hab)

end Case2Helpers

section Case2

variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}

/-- In an Algorithm 3 trace `T`, if `a'` swaps into part `1` at step `k < T.len` and
`m ∈ (T.partAt T.len).part 1` is a neighbor of `a'` distinct from `a'`, then `m` never moves
during `T` and is adjacent to `a := T.targetAt k`. -/
theorem algo3_m_never_moves {T : SwapTrace hG} (hT : IsAlgo3Trace T)
    {k : ℕ} (hk : k < T.len) (hdir : T.dirAt k = 1)
    {m : V} (hm_part : m ∈ (T.partAt T.len).part 1) (hm_ne : m ≠ (T.partAt k).special)
    (hm_adj : G.Adj (T.partAt k).special m) :
    ¬ T.MovedAt T.len m ∧ G.Adj (T.targetAt k) m := by
  have hm_not_mov : ¬ T.MovedAt T.len m := by
    intro hm_mov
    obtain ⟨km, hkm_lt, hkm_sp, hkm_dir, _, _, hkm_stays⟩ :=
      T.exists_special_when_entered_part le_rfl hm_part hm_mov
    have hkm_ne : km ≠ k := fun heq ↦ hm_ne (heq ▸ hkm_sp.symm)
    rcases lt_or_gt_of_ne hkm_ne with hlt | hgt
    · exact no_moved_low_of_clique_dir hT (by omega) hk (Or.inl hdir)
        (hdir ▸ hkm_stays k hlt hk.le) hm_adj
        (hkm_sp ▸ (T.properAt km hkm_lt.le).isLowVertex) (hkm_sp ▸ movedAt_special_lt hlt hk.le)
    · have ha'_km_part : (T.partAt k).special ∈ (T.partAt km).part (T.dirAt km) := by
        rw [hkm_dir, ← hdir]
        exact T.special_enters_part_and_stays hk km hgt hkm_lt.le
      exact no_moved_low_of_clique_dir hT (by omega) hkm_lt (Or.inl hkm_dir) ha'_km_part
        (hkm_sp ▸ hm_adj.symm) (T.properAt k hk.le).isLowVertex (movedAt_special_lt hgt hkm_lt.le)
  have hm_k_part : m ∈ (T.partAt k).part 1 := by
    rw [T.unmoved_mem_part_iff le_rfl hm_not_mov k hk.le 1,
      ← T.unmoved_mem_part_iff le_rfl hm_not_mov T.len le_rfl 1]
    exact hm_part
  have ham : G.Adj (T.targetAt k) m :=
    adj_of_mem_cliquePart hG (T.partAt k) (T.properAt k hk.le) rfl
      (hdir ▸ T.targetPart k hk) hm_k_part (fun heq ↦ hm_not_mov (heq ▸ T.movedAt_target hk))
      (T.targetAdj k hk) hm_adj
  exact ⟨hm_not_mov, ham⟩

private lemma algo3_case2_dir_two_of_le (r : ℕ) (hr4 : 4 ≤ r) (hr21 : r ≤ 21)
    {T : SwapTrace hG} (hT : IsAlgo3Trace T) {k : ℕ} (hk : k < T.len) (hk1 : k + 1 < T.len)
    (hdir_k : T.dirAt k = 1) (hdir_k1 : T.dirAt (k + 1) = 2)
    {a' : V} (ha'_sp : (T.partAt k).special = a')
    (ha'_part : a' ∈ (T.partAt T.len).part 1)
    (ha'_adj : G.Adj (T.partAt T.len).special a') (ha'_low : G.IsLowVertex a') :
    k3JoinE6Minus r G := by
  let P_f := T.partAt T.len
  let v_i := P_f.special
  have hP_f : P_f.IsProper := T.properAt T.len le_rfl
  obtain ⟨m, u₃, hm_part, hu3_part, hv_ne_m, hv_ne_u3, ha'_ne_m, ha'_ne_u3, hm_ne_u3,
      hvim, hviu3, ha'm, ha'u3, _⟩ :=
    extract_clique_pair_of_isProper hG P_f hP_f 1 rfl ha'_part ha'_adj
  let a := T.targetAt k
  have ha_low : G.IsLowVertex a := T.targetLow k hk
  have ha'a : G.Adj a' a := ha'_sp ▸ T.targetAdj k hk
  obtain ⟨_, ham⟩ := algo3_m_never_moves hT hk hdir_k hm_part
    (ha'_sp ▸ (Ne.symm ha'_ne_m)) (ha'_sp ▸ ha'm)
  have ha_part_f : a ∈ P_f.part 2 := by
    have hst := T.special_enters_part_and_stays hk1 T.len hk1 le_rfl
    rw [T.special_succ hk, hdir_k1] at hst; exact hst
  let P' := swapProp hG P_f hP_f 1 ha'_part ha'_adj
  have hP' : P'.IsProper := swapProp_isProper hG P_f hP_f 1 ha'_part ha'_adj ha'_low
  have hP'_sp : P'.special = a' := swapProp_special hG P_f hP_f 1 ha'_part ha'_adj
  have hv_part' : v_i ∈ P'.part 1 := by
    rw [swapProp_part_self]; exact Set.mem_insert _ _
  have hm_part' : m ∈ P'.part 1 := by
    rw [swapProp_part_self]; exact Set.mem_insert_of_mem _ ⟨hm_part, Ne.symm ha'_ne_m⟩
  have hu3_part' : u₃ ∈ P'.part 1 := by
    rw [swapProp_part_self]; exact Set.mem_insert_of_mem _ ⟨hu3_part, Ne.symm ha'_ne_u3⟩
  have ha_part' : a ∈ P'.part 2 := by
    rw [swapProp_part_ne _ _ _ _ _ _ (by decide : (2 : Fin 3) ≠ 1)]; exact ha_part_f
  obtain ⟨u₁, u₂, _, _, hu12, _, _, _, _, _, _, hnbr0'⟩ :=
    partCompSet_oddCycle_of_isProper hG P' hP'
  rw [hP'_sp] at hnbr0'
  have hu1_mem0 : u₁ ∈ G.neighborSet a' ∩ P'.part 0 := hnbr0'.symm.subset (by simp)
  have hu2_mem0 : u₂ ∈ G.neighborSet a' ∩ P'.part 0 := hnbr0'.symm.subset (by simp)
  obtain ⟨u₄, u₅, hu4_part', hu5_part', _, _, ha_ne_u4, ha_ne_u5, hu4_ne_u5,
      ha'u4', ha'u5', hau4, hau5, _⟩ :=
    extract_clique_pair_of_isProper hG P' hP' 2 rfl ha_part' (hP'_sp ▸ ha'a)
  have ha'u4 : G.Adj a' u₄ := hP'_sp ▸ ha'u4'
  have ha'u5 : G.Adj a' u₅ := hP'_sp ▸ ha'u5'
  have ha_comp' : a ∈ P'.partCompSet 2 \ {P'.special} :=
    mem_partCompSet_of_mem_part_adj P' ha_part' (hP'_sp ▸ ha'a)
  have hm_comp' : m ∈ P'.partCompSet 1 \ {P'.special} :=
    mem_partCompSet_of_mem_part_adj P' hm_part' (hP'_sp ▸ ha'm)
  have hv_comp' : v_i ∈ P'.partCompSet 1 \ {P'.special} :=
    mem_partCompSet_of_mem_part_adj P' hv_part' (hP'_sp ▸ ha'_adj.symm)
  have hav_i : G.Adj a v_i :=
    adj_of_shared_neighborhoods hG P' hP' (by decide : (2 : Fin 3) ≠ 1)
      ha_comp' ha_low hm_comp' ham hv_part' (hP'_sp ▸ ha'_adj.symm)
  have hau3 : G.Adj a u₃ :=
    adj_of_shared_neighborhoods hG P' hP' (by decide : (2 : Fin 3) ≠ 1)
      ha_comp' ha_low hm_comp' ham hu3_part' (hP'_sp ▸ ha'u3)
  have hviu4 : G.Adj v_i u₄ :=
    adj_of_shared_neighborhoods hG P' hP' (by decide : (1 : Fin 3) ≠ 2)
      hv_comp' hP_f.isLowVertex ha_comp' hav_i.symm hu4_part' ha'u4'
  have hviu5 : G.Adj v_i u₅ :=
    adj_of_shared_neighborhoods hG P' hP' (by decide : (1 : Fin 3) ≠ 2)
      hv_comp' hP_f.isLowVertex ha_comp' hav_i.symm hu5_part' ha'u5'
  have hinj : Function.Injective (k3E6Map a' a v_i m u₁ u₂ u₃ u₄ u₅) := by
    refine injective_of_buckets P' _ minus4Bucket
      (fun x h ↦ by rcases x with x | x <;> fin_cases x <;> dsimp [minus4Bucket] at h <;>
        first | exact absurd h (by decide) | exact hu1_mem0.2 | exact hu2_mem0.2)
      (fun x h ↦ by rcases x with x | x <;> fin_cases x <;> dsimp [minus4Bucket] at h <;>
        first | exact absurd h (by decide) | exact hv_part' | exact hm_part' | exact hu3_part')
      (fun x h ↦ by rcases x with x | x <;> fin_cases x <;> dsimp [minus4Bucket] at h <;>
        first | exact absurd h (by decide) | exact ha_part' | exact hu4_part' | exact hu5_part')
      (fun x h ↦ by rcases x with x | x <;> fin_cases x <;> dsimp [minus4Bucket] at h <;>
        first | exact absurd h (by decide) | exact hP'_sp.symm) ?_
    rintro (x | x) (y | y) hne hb <;> fin_cases x <;> fin_cases y <;>
      simp only [minus4Bucket] at hb <;>
      first | exact absurd rfl hne | exact absurd hb (by decide) |
        exact hu12 | exact Ne.symm hu12 | exact hv_ne_m | exact Ne.symm hv_ne_m |
        exact hv_ne_u3 | exact Ne.symm hv_ne_u3 | exact hm_ne_u3 | exact Ne.symm hm_ne_u3 |
        exact ha_ne_u4 | exact Ne.symm ha_ne_u4 | exact ha_ne_u5 | exact Ne.symm ha_ne_u5 |
        exact hu4_ne_u5 | exact Ne.symm hu4_ne_u5
  let f : Fin 3 ⊕ Fin 6 ↪ V := ⟨k3E6Map a' a v_i m u₁ u₂ u₃ u₄ u₅, hinj⟩
  refine k3JoinE6Minus_of_missing_finset hr21 f minus4MissingFinset
    (card_minus4MissingFinset_le.trans hr4) ?_
  intro x y hadj hnot
  rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
    dsimp [f, k3E6Map] at hadj hnot ⊢
  all_goals first
    | exact absurd hadj (by decide) | exact absurd (by decide) hnot
    | exact ha'a | exact ha'a.symm | exact ha'_adj.symm | exact ha'_adj
    | exact hav_i | exact hav_i.symm | exact ha'm | exact ha'm.symm
    | exact hu1_mem0.1 | exact hu1_mem0.1.symm | exact hu2_mem0.1 | exact hu2_mem0.1.symm
    | exact ha'u3 | exact ha'u3.symm | exact ha'u4 | exact ha'u4.symm
    | exact ha'u5 | exact ha'u5.symm | exact ham | exact ham.symm
    | exact hau3 | exact hau3.symm | exact hau4 | exact hau4.symm
    | exact hau5 | exact hau5.symm | exact hvim | exact hvim.symm
    | exact hviu3 | exact hviu3.symm | exact hviu4 | exact hviu4.symm
    | exact hviu5 | exact hviu5.symm

/-- In an Algorithm 3 trace `T`, if `a := T.targetAt k` swaps into part `2` (`Z`) at step
`k + 1 < T.len` after `a' := (T.partAt k).special` swapped into part `1`, then `G` contains
`(K₃ ∨ E₆)^{-4}` as a subgraph. -/
theorem algo3_case2_dir_two {T : SwapTrace hG} (hT : IsAlgo3Trace T)
    {k : ℕ} (hk : k < T.len) (hk1 : k + 1 < T.len)
    (hdir_k : T.dirAt k = 1) (hdir_k1 : T.dirAt (k + 1) = 2)
    {a' : V} (ha'_sp : (T.partAt k).special = a')
    (ha'_part : a' ∈ (T.partAt T.len).part 1)
    (ha'_adj : G.Adj (T.partAt T.len).special a') (ha'_low : G.IsLowVertex a') :
    k3JoinE6Minus 4 G :=
  algo3_case2_dir_two_of_le 4 le_rfl (by decide) hT hk hk1 hdir_k hdir_k1
    ha'_sp ha'_part ha'_adj ha'_low

/-- When `a := T.targetAt k` swaps into part `0` (`X`) at step `k + 1 < T.len` and ends in
`(T.partAt T.len).part 0`, swapping `v_i` with `a'` in `T.partAt T.len` and applying shared
neighborhoods yields `G.Adj a v_i`. -/
theorem algo3_a_adj_vi {T : SwapTrace hG} {k : ℕ} (hk : k < T.len) (hk1 : k + 1 < T.len)
    (hdir_k1 : T.dirAt (k + 1) = 0)
    {a' m : V} (ha'_part : a' ∈ (T.partAt T.len).part 1)
    (ha'_adj : G.Adj (T.partAt T.len).special a') (ha'_low : G.IsLowVertex a')
    (hm_part : m ∈ (T.partAt T.len).part 1) (hm_ne : m ≠ a') (ha'm : G.Adj a' m)
    (ha'a : G.Adj a' (T.targetAt k)) (ham : G.Adj (T.targetAt k) m) :
    G.Adj (T.targetAt k) (T.partAt T.len).special := by
  let P_f := T.partAt T.len
  let v_i := P_f.special
  have hP_f : P_f.IsProper := T.properAt T.len le_rfl
  let a := T.targetAt k
  have ha_part_f : a ∈ P_f.part 0 := by
    have hst := T.special_enters_part_and_stays hk1 T.len hk1 le_rfl
    rw [T.special_succ hk, hdir_k1] at hst; exact hst
  let P' := swapProp hG P_f hP_f 1 ha'_part ha'_adj
  have hP' : P'.IsProper := swapProp_isProper hG P_f hP_f 1 ha'_part ha'_adj ha'_low
  have hP'_sp : P'.special = a' := swapProp_special hG P_f hP_f 1 ha'_part ha'_adj
  have hv_part' : v_i ∈ P'.part 1 := by
    rw [swapProp_part_self]; exact Set.mem_insert _ _
  have hm_part' : m ∈ P'.part 1 := by
    rw [swapProp_part_self]; exact Set.mem_insert_of_mem _ ⟨hm_part, hm_ne⟩
  have ha_part' : a ∈ P'.part 0 := by
    rw [swapProp_part_ne _ _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 1)]; exact ha_part_f
  exact adj_of_shared_neighborhoods hG P' hP' (by decide : (0 : Fin 3) ≠ 1)
    (mem_partCompSet_of_mem_part_adj P' ha_part' (hP'_sp ▸ ha'a)) (T.targetLow k hk)
    (mem_partCompSet_of_mem_part_adj P' hm_part' (hP'_sp ▸ ha'm)) ham
    hv_part' (hP'_sp ▸ ha'_adj.symm)

/-- When `T.dirAt k = 1`, `T.dirAt (k + 1) = 0`, `T.dirAt (T.len - 1) ≠ 1`, and
`G.Adj (T.targetAt k) (T.partAt T.len).special`, the final swap of Algorithm 3 must come from
part `0` (`T.dirAt (T.len - 1) = 0`). -/
theorem algo3_dir_last_zero {T : SwapTrace hG} (hT : IsAlgo3Trace T) (hlen : 0 < T.len)
    (hdir_ne : T.dirAt (T.len - 1) ≠ 1) {k : ℕ} (hk1 : k + 1 < T.len)
    (hdir_k : T.dirAt k = 1) (hdir_k1 : T.dirAt (k + 1) = 0)
    (havi : G.Adj (T.targetAt k) (T.partAt T.len).special) :
    T.dirAt (T.len - 1) = 0 := by
  rcases fin3_eq_cases (T.dirAt (T.len - 1)) with (h1 | h2) | h0
  · exact absurd h1 hdir_ne
  · exfalso
    have hs_lt : T.len - 1 < T.len := Nat.sub_lt hlen Nat.one_pos
    have hs1 : (T.len - 1) + 1 = T.len := Nat.sub_add_cancel hlen
    have hv_eq : (T.partAt T.len).special = T.targetAt (T.len - 1) := by
      simpa [hs1] using T.special_succ hs_lt
    have hv_unm : ¬ T.MovedAt (T.len - 1) (T.partAt T.len).special :=
      hv_eq ▸ T.not_movedAt_target hs_lt
    have hv_part_k1 : (T.partAt T.len).special ∈ (T.partAt (k + 1)).part 2 := by
      rw [T.unmoved_mem_part_iff hs_lt.le hv_unm (k + 1) (by omega),
        ← T.unmoved_mem_part_iff hs_lt.le hv_unm (T.len - 1) le_rfl]
      exact h2 ▸ (hv_eq ▸ T.targetPart (T.len - 1) hs_lt)
    rw [isAlgo3Trace_iff] at hT
    have hprev1 : T.dirAt ((k + 1) - 1) = 1 := by simpa using hdir_k
    rcases (hT.2 (k + 1) (Nat.succ_pos k) hk1).1 (Or.inl hprev1) with ⟨h, _⟩ | ⟨_, hno, _⟩
    · rw [hdir_k1, hprev1, swapIdx_one] at h; exact absurd h (by decide)
    · rw [hprev1, swapIdx_one] at hno
      have hsp_k1 : (T.partAt (k + 1)).special = T.targetAt k := T.special_succ (by omega)
      exact hno (T.partAt T.len).special hv_part_k1 (hsp_k1 ▸ havi)
        (T.properAt T.len le_rfl).isLowVertex
  · exact h0

private lemma cycleSdiff_connected {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper) :
    (G.induce (P.partCompSet 0 \ {P.special})).Connected := by
  obtain ⟨_, _, m, e, _, _, _, _, he1, _, hrange, _⟩ :=
    partCompSet_oddCycle_of_isProper hG P hP
  let S := P.partCompSet 0 \ {P.special}
  let idx : ℕ → Fin (2 * m + 3) := fun t ↦ ⟨(2 + t) % (2 * m + 3), Nat.mod_lt _ (by omega)⟩
  have hnot1 : ∀ t < 2 * m + 2, idx t ≠ 1 := by
    intro t ht heq
    have hv : (2 + t) % (2 * m + 3) = 1 % (2 * m + 3) := congrArg Fin.val heq
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 3)] at hv
    rcases lt_or_eq_of_le (show 2 + t ≤ 2 * m + 3 by omega) with hlt | heq2
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [heq2, Nat.mod_self] at hv; exact absurd hv (by decide)
  have hmemS : ∀ t : ℕ, (ht : t < 2 * m + 2) → e (idx t) ∈ S :=
    fun t ht ↦ ⟨hrange ▸ ⟨_, rfl⟩, fun hsp ↦ hnot1 t ht (e.injective (hsp.trans he1.symm))⟩
  have hidx0 : idx 0 = 2 := Fin.ext (by dsimp [idx])
  have h2S : e 2 ∈ S := hidx0 ▸ hmemS 0 (by omega)
  have hreach_t : ∀ t : ℕ, (ht : t < 2 * m + 2) →
      (G.induce S).Reachable ⟨e 2, h2S⟩ ⟨e (idx t), hmemS t ht⟩ := by
    intro t ht
    induction t with
    | zero =>
      have heq : (⟨e 2, h2S⟩ : S) = ⟨e (idx 0), hmemS 0 (by omega)⟩ :=
        Subtype.ext (congrArg e hidx0.symm)
      rw [← heq]
    | succ s ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      change G.Adj (e (idx s)) (e (idx (s + 1)))
      rw [e.map_adj_iff, SimpleGraph.cycleGraph_adj]
      right
      refine Fin.ext ?_
      rw [Fin.val_sub]
      change (2 * m + 3 - (2 + s) % (2 * m + 3) + (2 + (s + 1)) % (2 * m + 3)) %
        (2 * m + 3) = 1 % (2 * m + 3)
      rw [Nat.mod_eq_of_lt (by omega : 2 + s < 2 * m + 3)]
      rcases lt_or_eq_of_le (show 2 + (s + 1) ≤ 2 * m + 3 by omega) with hlt | heq2
      · rw [Nat.mod_eq_of_lt hlt,
          show 2 * m + 3 - (2 + s) + (2 + (s + 1)) = 1 + (2 * m + 3) by omega,
          Nat.add_mod_right]
      · rw [heq2, Nat.mod_self,
          show 2 * m + 3 - (2 + s) + 0 = 1 by omega]
  have hpre : (G.induce S).Preconnected := by
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have hfrom2 : ∀ (w : V) (hw : w ∈ S), (G.induce S).Reachable ⟨e 2, h2S⟩ ⟨w, hw⟩ := by
      intro w hw
      obtain ⟨i, rfl⟩ := Set.mem_range.mp (hrange ▸ hw.1)
      have hne1 : i.val ≠ 1 := fun hv1 ↦ hw.2 (by
        have hi1 : i = 1 := Fin.ext (hv1.trans (Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 3)).symm)
        rw [hi1, he1]; rfl)
      let t := (i.val + (2 * m + 1)) % (2 * m + 3)
      have hcases : i.val = 0 ∨ 2 ≤ i.val := by omega
      have ht : t < 2 * m + 2 := by
        dsimp [t]
        rcases hcases with h0 | h2
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have heq_add : i.val + (2 * m + 1) = (i.val - 2) + (2 * m + 3) := by omega
          rw [heq_add, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hid : idx t = i := by
        refine Fin.ext ?_
        change (2 + t) % (2 * m + 3) = i.val
        dsimp [t]
        rcases hcases with h0 | h2
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : 2 * m + 1 < 2 * m + 3),
            show 2 + (2 * m + 1) = 2 * m + 3 by omega, Nat.mod_self]
        · have heq_add : i.val + (2 * m + 1) = (i.val - 2) + (2 * m + 3) := by omega
          rw [heq_add, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 2 < 2 * m + 3),
            show 2 + (i.val - 2) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      have hr := hreach_t t ht
      have heq_sub : (⟨e (idx t), hmemS t ht⟩ : S) = ⟨e i, hw⟩ := Subtype.ext (congrArg e hid)
      rwa [heq_sub] at hr
    exact (hfrom2 u hu).symm.trans (hfrom2 v hv)
  have : Nonempty S := ⟨⟨e 2, h2S⟩⟩
  exact ⟨hpre⟩

/-- When `a := T.targetAt k` swaps into part `0` (`X`) at step `k + 1 < T.len`,
`T.dirAt (T.len - 1) = 0`, and `G.Adj a v_i`, `a` must swap directly with `v_i`
(`T.targetAt (k + 1) = v_i`). -/
theorem algo3_a_swaps_with_vi {T : SwapTrace hG} (hT : IsAlgo3Trace T)
    {k : ℕ} (hk : k < T.len) (hk1 : k + 1 < T.len)
    (hdir_k1 : T.dirAt (k + 1) = 0) (hdir_last : T.dirAt (T.len - 1) = 0)
    (havi : G.Adj (T.targetAt k) (T.partAt T.len).special) :
    T.targetAt (k + 1) = (T.partAt T.len).special := by
  by_contra hne_vi
  let P_f := T.partAt T.len
  let v_i := P_f.special
  let a := T.targetAt k
  let k1 := k + 1
  let k2 := k1 + 1
  have hk2_le : k2 ≤ T.len := hk1
  let P2 := T.partAt k2
  let S₀ : Set V := P2.partCompSet 0 \ {P2.special}
  have hS₀_conn : (G.induce S₀).Connected := cycleSdiff_connected hG P2 (T.properAt k2 hk2_le)
  have hsp_k1 : (T.partAt k1).special = a := T.special_succ hk
  have ha_P2 : a ∈ P2.part 0 := by
    have hst := T.special_enters_part_and_stays hk1 k2 le_rfl hk2_le
    rwa [hsp_k1, hdir_k1] at hst
  have hP2_adj_a : G.Adj P2.special a := by
    rw [T.special_succ hk1, ← hsp_k1]; exact (T.targetAdj k1 hk1).symm
  have ha_S₀ : a ∈ S₀ := mem_partCompSet_of_mem_part_adj P2 ha_P2 hP2_adj_a
  have hlen_pos : 0 < T.len := by omega
  have hs_lt : T.len - 1 < T.len := Nat.sub_lt hlen_pos Nat.one_pos
  have hs1 : (T.len - 1) + 1 = T.len := Nat.sub_add_cancel hlen_pos
  have hv_eq : v_i = T.targetAt (T.len - 1) := by
    simpa [v_i, P_f, hs1] using T.special_succ hs_lt
  have hv_unm : ¬ T.MovedAt (T.len - 1) v_i := hv_eq ▸ T.not_movedAt_target hs_lt
  have hv_k1 : v_i ∈ (T.partAt k1).part 0 := by
    rw [T.unmoved_mem_part_iff hs_lt.le hv_unm k1 (by omega),
      ← T.unmoved_mem_part_iff hs_lt.le hv_unm (T.len - 1) le_rfl, ← hdir_last]
    exact hv_eq ▸ T.targetPart (T.len - 1) hs_lt
  have hv_P2 : v_i ∈ P2.part 0 := by
    rw [← hdir_k1, T.part_succ_self hk1, hdir_k1]
    exact Set.mem_insert_of_mem _ ⟨hv_k1, fun h ↦ hne_vi h.symm⟩
  have hv_S₀ : v_i ∈ S₀ :=
    ⟨P2.mem_partCompSet_of_adj 0 ha_S₀.1 (Set.mem_insert_of_mem _ hv_P2) havi,
      fun h ↦ hne_vi ((T.special_succ hk1).symm.trans h.symm)⟩
  have ha_low : G.IsLowVertex a := T.targetLow k hk
  have hinv : ∀ r, k2 ≤ r → r ≤ T.len →
      S₀ ⊆ (T.partAt r).part 0 ∧
      (∀ x ∈ S₀, ∀ y ∈ (T.partAt r).part 0, G.Adj x y → y ∈ S₀) ∧
      ((∀ x ∈ S₀, ¬ G.Adj (T.partAt r).special x) ∨
        S₀ = (T.partAt r).partCompSet 0 \ {(T.partAt r).special}) := by
    intro r hr_ge hr_le
    induction r with
    | zero => omega
    | succ q ih =>
      rcases eq_or_lt_of_le hr_ge with hq_eq | hq_gt
      · have hqk : q + 1 = k2 := hq_eq.symm
        rw [hqk]
        exact ⟨P2.sdiff_singleton_partCompSet_subset 0, fun x hx y hy hxy ↦
          ⟨P2.mem_partCompSet_of_adj 0 hx.1 (Set.mem_insert_of_mem _ hy) hxy,
            P2.ne_special_of_mem_part hy⟩, Or.inr rfl⟩
      · have hq_lt : q < T.len := by omega
        obtain ⟨hsub_q, hclosed_q, hdisj_q⟩ := ih (by omega) hq_lt.le
        have hno_edge_dir0 : T.dirAt q = 0 → ∀ x ∈ S₀, ¬ G.Adj (T.partAt q).special x := by
          intro hdir_q0
          refine hdisj_q.elim id (fun hS_eq ↦ False.elim ?_)
          have hadj_qa : G.Adj (T.partAt q).special a :=
            (cycle_swap_shared_neighbors_invariant hG (T.partAt q) P2
              (T.properAt q hq_lt.le) (T.properAt k2 hk2_le) S₀ hS_eq rfl ha_S₀).mpr hP2_adj_a
          rw [isAlgo3Trace_iff] at hT
          obtain ⟨hq12, hq0⟩ := hT.2 q (by omega) hq_lt
          rcases fin3_eq_cases (T.dirAt (q - 1)) with hcl | hp0
          · rcases hq12 hcl with ⟨hd, _⟩ | ⟨_, _, hunm⟩
            · rcases hcl with h1 | h2
              · rw [h1, swapIdx_one, hdir_q0] at hd; exact absurd hd (by decide)
              · rw [h2, swapIdx_two, hdir_q0] at hd; exact absurd hd (by decide)
            · exact hunm a (hsub_q ha_S₀) hadj_qa ha_low (T.movedAt_target (by omega))
          · rcases (hq0 hp0).1 with h1 | h2
            · exact absurd (hdir_q0.symm.trans h1) (by decide)
            · exact absurd (hdir_q0.symm.trans h2) (by decide)
        have hsub_next : S₀ ⊆ (T.partAt (q + 1)).part 0 := by
          by_cases hdir_q0 : T.dirAt q = 0
          · intro x hx
            rw [← hdir_q0, T.part_succ_self hq_lt, hdir_q0]
            exact Set.mem_insert_of_mem _ ⟨hsub_q hx, fun heq ↦
              hno_edge_dir0 hdir_q0 x hx (heq ▸ T.targetAdj q hq_lt)⟩
          · rw [T.part_succ_ne hq_lt (Ne.symm hdir_q0)]; exact hsub_q
        have hclosed_next : ∀ x ∈ S₀, ∀ y ∈ (T.partAt (q + 1)).part 0, G.Adj x y → y ∈ S₀ := by
          intro x hx y hy hxy
          by_cases hdir_q0 : T.dirAt q = 0
          · rw [← hdir_q0, T.part_succ_self hq_lt, hdir_q0] at hy
            rcases hy with rfl | ⟨hy_q, _⟩
            · exact absurd hxy.symm (hno_edge_dir0 hdir_q0 x hx)
            · exact hclosed_q x hx y hy_q hxy
          · rw [T.part_succ_ne hq_lt (Ne.symm hdir_q0)] at hy
            exact hclosed_q x hx y hy hxy
        refine ⟨hsub_next, hclosed_next, ?_⟩
        by_cases hex : ∃ x ∈ S₀, G.Adj (T.partAt (q + 1)).special x
        · right
          obtain ⟨x, hx_S₀, hx_adj⟩ := hex
          let T_comp := (T.partAt (q + 1)).partCompSet 0 \ {(T.partAt (q + 1)).special}
          have hx_T : x ∈ T_comp := mem_partCompSet_of_mem_part_adj _ (hsub_next hx_S₀) hx_adj
          have hT_conn : (G.induce T_comp).Connected :=
            cycleSdiff_connected hG (T.partAt (q + 1)) (T.properAt (q + 1) hr_le)
          have hT_sub : T_comp ⊆ (T.partAt (q + 1)).part 0 :=
            (T.partAt (q + 1)).sdiff_singleton_partCompSet_subset 0
          ext w
          refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
          · exact ⟨walk_mem_partCompSet (T.partAt (q + 1)) hsub_next
              (hS₀_conn.preconnected ⟨x, hx_S₀⟩ ⟨w, hw⟩).some hx_T.1,
              (T.partAt (q + 1)).ne_special_of_mem_part (hsub_next hw)⟩
          · exact walk_mem_of_closed
              (fun u hu v hv huv ↦ hclosed_next u hu v (hT_sub hv) huv)
              (hT_conn.preconnected ⟨x, hx_T⟩ ⟨w, hw⟩).some hx_S₀
        · left; push Not at hex; exact hex
  exact P_f.special_notMem 0 ((hinv T.len hk2_le le_rfl).1 hv_S₀)

/-- After swapping `v_i ↔ a'` in `P_f` and then `a' ↔ a` in part `0`, shared neighborhoods
establish `G.Adj v_i u₁`. -/
theorem algo3_vi_adj_u1 (hG : G.IsVertexCritical 9) {P_f : Partition233 G} (hP_f : P_f.IsProper)
    {a' a u₁ : V} (ha'_part : a' ∈ P_f.part 1) (ha'_adj : G.Adj P_f.special a')
    (ha'_low : G.IsLowVertex a') (ha_part : a ∈ P_f.part 0) (ha_low : G.IsLowVertex a)
    (ha'a : G.Adj a' a) (havi : G.Adj a P_f.special)
    (hu1_part : u₁ ∈ P_f.part 0) (hu1_ne : u₁ ≠ a) (hau1 : G.Adj a u₁) :
    G.Adj P_f.special u₁ := by
  let v_i := P_f.special
  let P' := swapProp hG P_f hP_f 1 ha'_part ha'_adj
  have hP' : P'.IsProper := swapProp_isProper hG P_f hP_f 1 ha'_part ha'_adj ha'_low
  have hP'_sp : P'.special = a' := swapProp_special hG P_f hP_f 1 ha'_part ha'_adj
  have ha_part' : a ∈ P'.part 0 := by
    rw [swapProp_part_ne _ _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 1)]; exact ha_part
  have hu1_part' : u₁ ∈ P'.part 0 := by
    rw [swapProp_part_ne _ _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 1)]; exact hu1_part
  have hv_part' : v_i ∈ P'.part 1 := by
    rw [swapProp_part_self]; exact Set.mem_insert _ _
  let P'' := swapProp hG P' hP' 0 ha_part' (hP'_sp ▸ ha'a)
  have hP'' : P''.IsProper := swapProp_isProper hG P' hP' 0 ha_part' (hP'_sp ▸ ha'a) ha_low
  have hP''_sp : P''.special = a := swapProp_special hG P' hP' 0 ha_part' (hP'_sp ▸ ha'a)
  have hu1_part'' : u₁ ∈ P''.part 0 := by
    rw [swapProp_part_self]; exact Set.mem_insert_of_mem _ ⟨hu1_part', hu1_ne⟩
  have ha'_part'' : a' ∈ P''.part 0 := by
    rw [swapProp_part_self, hP'_sp]; exact Set.mem_insert _ _
  have hv_part'' : v_i ∈ P''.part 1 := by
    rw [swapProp_part_ne _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0)]; exact hv_part'
  exact adj_of_shared_neighborhoods hG P'' hP'' (by decide : (1 : Fin 3) ≠ 0)
    (mem_partCompSet_of_mem_part_adj P'' hv_part'' (hP''_sp ▸ havi)) hP_f.isLowVertex
    (mem_partCompSet_of_mem_part_adj P'' ha'_part'' (hP''_sp ▸ ha'a.symm)) ha'_adj
    hu1_part'' (hP''_sp ▸ hau1)

/-- Final `(K₃ ∨ E₆)^{-6}` extraction when `a := T.targetAt k` swaps into part `0` after
`a' := (T.partAt k).special` swapped into part `1`. -/
theorem algo3_case2_dir_zero {T : SwapTrace hG} (hT : IsAlgo3Trace T) (hlen : 0 < T.len)
    (hdir_ne : T.dirAt (T.len - 1) ≠ 1) {k : ℕ} (hk : k < T.len) (hk1 : k + 1 < T.len)
    (hdir_k : T.dirAt k = 1) (hdir_k1 : T.dirAt (k + 1) = 0)
    {a' : V} (ha'_sp : (T.partAt k).special = a')
    (ha'_part : a' ∈ (T.partAt T.len).part 1)
    (ha'_adj : G.Adj (T.partAt T.len).special a') (ha'_low : G.IsLowVertex a') :
    k3JoinE6Minus 6 G := by
  let P_f := T.partAt T.len
  let v_i := P_f.special
  have hP_f : P_f.IsProper := T.properAt T.len le_rfl
  obtain ⟨m, _, hm_part, _, _, _, ha'_ne_m, _, _, hvim, _, ha'm, _, _⟩ :=
    extract_clique_pair_of_isProper hG P_f hP_f 1 rfl ha'_part ha'_adj
  let a := T.targetAt k
  have ha_low : G.IsLowVertex a := T.targetLow k hk
  have ha'a : G.Adj a' a := ha'_sp ▸ T.targetAdj k hk
  obtain ⟨hm_not_mov, ham⟩ := algo3_m_never_moves hT hk hdir_k hm_part
    (ha'_sp ▸ (Ne.symm ha'_ne_m)) (ha'_sp ▸ ha'm)
  have havi : G.Adj a v_i :=
    algo3_a_adj_vi hk hk1 hdir_k1 ha'_part ha'_adj ha'_low hm_part
      (Ne.symm ha'_ne_m) ha'm ha'a ham
  have hdir_last : T.dirAt (T.len - 1) = 0 :=
    algo3_dir_last_zero hT hlen hdir_ne hk1 hdir_k hdir_k1 havi
  have hswap_vi : T.targetAt (k + 1) = v_i :=
    algo3_a_swaps_with_vi hT hk hk1 hdir_k1 hdir_last havi
  have hlen_eq : T.len = (k + 1) + 1 := by
    have hs1 : (T.len - 1) + 1 = T.len := Nat.sub_add_cancel hlen
    have hv_sp : (T.partAt ((k + 1) + 1)).special = v_i := (T.special_succ hk1).trans hswap_vi
    have hsp_f : (T.partAt ((T.len - 1) + 1)).special = v_i := by rw [hs1]
    have heq := T.special_inj hk1 hs1.le (hv_sp.trans hsp_f.symm)
    omega
  let P_a := T.partAt (k + 1)
  have hP_a : P_a.IsProper := T.properAt (k + 1) hk1.le
  have hP_a_sp : P_a.special = a := T.special_succ hk
  have hv_part_a : v_i ∈ P_a.part 0 := hswap_vi ▸ (hdir_k1 ▸ T.targetPart (k + 1) hk1)
  have ha_part_f : a ∈ P_f.part 0 := by
    have hst := T.special_enters_part_and_stays hk1 T.len hk1 le_rfl
    rw [hP_a_sp, hdir_k1] at hst; exact hst
  obtain ⟨x₁, x₂, _, _, hx12, _, _, _, _, _, _, hnbr0_a⟩ :=
    partCompSet_oddCycle_of_isProper hG P_a hP_a
  rw [hP_a_sp] at hnbr0_a
  obtain ⟨u₁, hv_ne_u1, hu1_mem0⟩ :
      ∃ u₁ : V, v_i ≠ u₁ ∧ u₁ ∈ G.neighborSet a ∩ P_a.part 0 := by
    rcases (hnbr0_a ▸ ⟨havi, hv_part_a⟩ : v_i ∈ ({x₁, x₂} : Set V)) with rfl | rfl
    · exact ⟨x₂, hx12, hnbr0_a.symm.subset (by simp)⟩
    · exact ⟨x₁, hx12.symm, hnbr0_a.symm.subset (by simp)⟩
  have hu1_part_f : u₁ ∈ P_f.part 0 := by
    have hpf_eq : P_f = T.partAt ((k + 1) + 1) := congrArg T.partAt hlen_eq
    rw [hpf_eq, ← hdir_k1, T.part_succ_self hk1, hdir_k1]
    exact Set.mem_insert_of_mem _ ⟨hu1_mem0.2, fun h ↦ hv_ne_u1 (h.trans hswap_vi).symm⟩
  have hviu1 : G.Adj v_i u₁ :=
    algo3_vi_adj_u1 hG hP_f ha'_part ha'_adj ha'_low ha_part_f ha_low ha'a havi
      hu1_part_f (hP_a_sp ▸ P_a.ne_special_of_mem_part hu1_mem0.2) hu1_mem0.1
  have ha'_part_a : a' ∈ P_a.part 1 := by
    rw [← ha'_sp, ← hdir_k]; exact T.special_enters_part_and_stays hk (k + 1) le_rfl hk1.le
  have hm_part_a : m ∈ P_a.part 1 := by
    rw [T.unmoved_mem_part_iff le_rfl hm_not_mov (k + 1) hk1.le 1,
      ← T.unmoved_mem_part_iff le_rfl hm_not_mov T.len le_rfl 1]
    exact hm_part
  obtain ⟨u₂, hu2_part_a, _, ha'_ne_u2, hm_ne_u2, hau2', ha'u2, hmu2⟩ :=
    extract_clique_third_of_isProper hG P_a hP_a 1 rfl ha'_part_a
      (hP_a_sp ▸ ha'a.symm) hm_part_a (hP_a_sp ▸ ham) ha'_ne_m
  have hau2 : G.Adj a u₂ := hP_a_sp ▸ hau2'
  obtain ⟨u₃, u₄, u₅, hnodup_z, _, _, hnbr2_a, _⟩ :=
    partCompSet_clique_of_isProper hG P_a hP_a 2 rfl
  rw [hP_a_sp] at hnodup_z hnbr2_a
  have hu3_mem2 : u₃ ∈ G.neighborSet a ∩ P_a.part 2 := hnbr2_a.symm.subset (by simp)
  have hu4_mem2 : u₄ ∈ G.neighborSet a ∩ P_a.part 2 := hnbr2_a.symm.subset (by simp)
  have hu5_mem2 : u₅ ∈ G.neighborSet a ∩ P_a.part 2 := hnbr2_a.symm.subset (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup_z
  rcases hnodup_z with ⟨_, ⟨hu3_ne_u4, hu3_ne_u5⟩, ⟨hu4_ne_u5, _⟩⟩
  have hv_comp_a : v_i ∈ P_a.partCompSet 0 \ {P_a.special} :=
    mem_partCompSet_of_mem_part_adj P_a hv_part_a (hP_a_sp ▸ havi)
  have ha'_comp_a : a' ∈ P_a.partCompSet 1 \ {P_a.special} :=
    mem_partCompSet_of_mem_part_adj P_a ha'_part_a (hP_a_sp ▸ ha'a.symm)
  have hviu2 : G.Adj v_i u₂ :=
    adj_of_shared_neighborhoods hG P_a hP_a (by decide : (0 : Fin 3) ≠ 1)
      hv_comp_a hP_f.isLowVertex ha'_comp_a ha'_adj hu2_part_a hau2'
  have ha'u1 : G.Adj a' u₁ :=
    adj_of_shared_neighborhoods hG P_a hP_a (by decide : (1 : Fin 3) ≠ 0)
      ha'_comp_a ha'_low hv_comp_a ha'_adj.symm hu1_mem0.2 (hP_a_sp ▸ hu1_mem0.1)
  have hinj : Function.Injective (k3E6Map a a' v_i m u₁ u₂ u₃ u₄ u₅) := by
    refine injective_of_buckets P_a _ minus6Bucket
      (fun x h ↦ by rcases x with x | x <;> fin_cases x <;> dsimp [minus6Bucket] at h <;>
        first | exact absurd h (by decide) | exact hv_part_a | exact hu1_mem0.2)
      (fun x h ↦ by rcases x with x | x <;> fin_cases x <;> dsimp [minus6Bucket] at h <;>
        first | exact absurd h (by decide) |
          exact ha'_part_a | exact hm_part_a | exact hu2_part_a)
      (fun x h ↦ by rcases x with x | x <;> fin_cases x <;> dsimp [minus6Bucket] at h <;>
        first | exact absurd h (by decide) |
          exact hu3_mem2.2 | exact hu4_mem2.2 | exact hu5_mem2.2)
      (fun x h ↦ by rcases x with x | x <;> fin_cases x <;> dsimp [minus6Bucket] at h <;>
        first | exact absurd h (by decide) | exact hP_a_sp.symm) ?_
    rintro (x | x) (y | y) hne hb <;> fin_cases x <;> fin_cases y <;>
      simp only [minus6Bucket] at hb <;>
      first | exact absurd rfl hne | exact absurd hb (by decide) |
        exact hv_ne_u1 | exact Ne.symm hv_ne_u1 | exact ha'_ne_m | exact Ne.symm ha'_ne_m |
        exact ha'_ne_u2 | exact Ne.symm ha'_ne_u2 | exact hm_ne_u2 | exact Ne.symm hm_ne_u2 |
        exact hu3_ne_u4 | exact Ne.symm hu3_ne_u4 | exact hu3_ne_u5 | exact Ne.symm hu3_ne_u5 |
        exact hu4_ne_u5 | exact Ne.symm hu4_ne_u5
  let f : Fin 3 ⊕ Fin 6 ↪ V := ⟨k3E6Map a a' v_i m u₁ u₂ u₃ u₄ u₅, hinj⟩
  refine k3JoinE6Minus_of_missing_finset (by decide) f minus6MissingFinset
    card_minus6MissingFinset_le ?_
  intro x y hadj hnot
  rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
    dsimp [f, k3E6Map] at hadj hnot ⊢
  all_goals first
    | exact absurd hadj (by decide) | exact absurd (by decide) hnot
    | exact ha'a.symm | exact ha'a | exact havi | exact havi.symm
    | exact ha'_adj.symm | exact ha'_adj | exact ham | exact ham.symm
    | exact hu1_mem0.1 | exact hu1_mem0.1.symm | exact hau2 | exact hau2.symm
    | exact hu3_mem2.1 | exact hu3_mem2.1.symm | exact hu4_mem2.1 | exact hu4_mem2.1.symm
    | exact hu5_mem2.1 | exact hu5_mem2.1.symm | exact ha'm | exact ha'm.symm
    | exact ha'u1 | exact ha'u1.symm | exact ha'u2 | exact ha'u2.symm
    | exact hvim | exact hvim.symm | exact hviu1 | exact hviu1.symm
    | exact hviu2 | exact hviu2.symm

private lemma algo3_case2_left {T : SwapTrace hG} (hT : IsAlgo3Trace T) (hlen : 0 < T.len)
    (hdir_ne : T.dirAt (T.len - 1) ≠ 1)
    (ha' : ∃ a' ∈ (T.partAt T.len).part 1,
      G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a') :
    k3JoinE6Minus 6 G := by
  obtain ⟨a', ha'_part, ha'_adj, ha'_low, ha'_mov⟩ := ha'
  obtain ⟨k, hk_lt, hk_sp, hk_dir, _, _, _⟩ :=
    T.exists_special_when_entered_part le_rfl ha'_part ha'_mov
  have hk_ne_pred : k ≠ T.len - 1 := fun h ↦ hdir_ne (h ▸ hk_dir)
  have hk1_lt : k + 1 < T.len := by omega
  have hprev1 : T.dirAt ((k + 1) - 1) = 1 := by simpa using hk_dir
  rcases (hT.2 (k + 1) (Nat.succ_pos k) hk1_lt).1 (Or.inl hprev1) with
    ⟨hdir2, _⟩ | ⟨hdir0, _⟩
  · rw [hprev1, swapIdx_one] at hdir2
    exact algo3_case2_dir_two_of_le 6 (by decide) (by decide) hT hk_lt hk1_lt
      hk_dir hdir2 hk_sp ha'_part ha'_adj ha'_low
  · exact algo3_case2_dir_zero hT hlen hdir_ne hk_lt hk1_lt
      hk_dir hdir0 hk_sp ha'_part ha'_adj ha'_low

/-- If Algorithm 3 terminates under stopping condition `(1a)` or `(2)`, then `G` contains
`(K₃ ∨ E₆)^{-6}` as a subgraph. -/
theorem algo3_case2 {T : SwapTrace hG} (hT : IsAlgo3Trace T) (hlen : 0 < T.len)
    (h1a2 :
      ((T.dirAt (T.len - 1) = 1 ∨ T.dirAt (T.len - 1) = 2) ∧
        ∃ a' ∈ (T.partAt T.len).part (swapIdx (T.dirAt (T.len - 1))),
          G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a') ∨
      (T.dirAt (T.len - 1) = 0 ∧
        ∃ j : Fin 3, (j = 1 ∨ j = 2) ∧ ∃ a' ∈ (T.partAt T.len).part j,
          G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a')) :
    k3JoinE6Minus 6 G := by
  have hright : T.dirAt (T.len - 1) ≠ 2 →
      (∃ a' ∈ (T.partAt T.len).part 2,
        G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a') →
      k3JoinE6Minus 6 G := fun hne ⟨a', hp, ha, hl, hm⟩ ↦
    algo3_case2_left (isAlgo3Trace_swapCliques hT) hlen
      (fun h ↦ hne (swapIdx_injective (h.trans swapIdx_two.symm)))
      ⟨a', by simpa using hp, ha, hl, hm⟩
  rcases h1a2 with ⟨h1 | h2, ha'⟩ | ⟨h0, j, rfl | rfl, ha'⟩
  · exact hright (by simp [h1]) (by rwa [h1, swapIdx_one] at ha')
  · exact algo3_case2_left hT hlen (by simp [h2]) (by rwa [h2, swapIdx_two] at ha')
  · exact algo3_case2_left hT hlen (by simp [h0]) ha'
  · exact hright (by simp [h0]) ha'

end Case2

/-! ### 5. Main Theorems: `\label{minus6strong}` and `\label{minus6cor2}` -/

section MainTheorems

/-- Every finite `9`-vertex-critical simple graph `G` with `G.maxDegree = 9` containing none
of `F`, `R₁`, `R₃`, and `R₁₀` contains `(K₃ ∨ E₆)^{-6}` as a subgraph. -/
theorem theorem_minus6strong {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotF : ¬ ContainsF G) (hnotR1 : ¬ ContainsR1 G)
    (hnotR3 : ¬ ContainsR3 G) (hnotR10 : ¬ ContainsR10 G) :
    k3JoinE6Minus 6 G := by
  obtain ⟨P₀, hP₀⟩ := exists_proper_partition233_of_not_containsF hG hΔ hnotF
  obtain ⟨T, _, hT, hstop⟩ := exists_algo3_termination hG hΔ hnotR1 hnotR3 hnotR10 P₀ hP₀
  rw [algo3Stops_iff] at hstop
  obtain ⟨hlen, ⟨hcl, h1a | ⟨_, ha⟩⟩ | h2⟩ := hstop
  · exact algo3_case2 hT hlen (Or.inl ⟨hcl, h1a⟩)
  · exact absurd (algo3_not_stop_1b hT hlen hcl ha) False.elim
  · exact algo3_case2 hT hlen (Or.inr h2)

/-- Every finite `9`-vertex-critical simple graph `G` with `G.maxDegree = 9` containing
neither `F` nor `Q` contains `(K₃ ∨ E₆)^{-6}` as a subgraph. -/
theorem theorem_minus6cor2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotF : ¬ ContainsF G) (hnotQ : ¬ ContainsQ G) :
    k3JoinE6Minus 6 G :=
  theorem_minus6strong hG hΔ hnotF
    (fun h ↦ hnotQ (containsQ_of_containsR1 h))
    (fun h ↦ hnotQ (containsQ_of_containsR3 h))
    (fun h ↦ hnotQ (containsQ_of_containsR10 h))

end MainTheorems

end

end Papers.arxiv_2408_12693

