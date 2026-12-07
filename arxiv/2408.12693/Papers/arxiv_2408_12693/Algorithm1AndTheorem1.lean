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
# Algorithm 1, Theorem 3, and Repaired Corollary 4

Formalization of Algorithm 1, its finite termination, both terminal cases, and the resulting
`K₃ ∨ E₆` subgraph theorems from Section 1 and Section 3 of Rachel Galindo and Jessica McDonald,
*"On graphs with chromatic number and maximum degree both equal to nine"* (`arXiv:2408.12693`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsAlgo1Trace`, `Algo1Stops`, `exists_algo1_termination`: trace characterization and guaranteed
  termination of Algorithm 1 on any `9`-vertex-critical graph with `Δ = 9` forbidding
  `R₁, R₅, R₇`.
- `algo1_case1_m_not_moved_after`, `algo1_case1_adj_special_prev`, `theorem_fullstrong_case1`:
  analysis of termination with `dirAt (T.len - 1) = 1` (covering both chronological orders
  between the `X`- and `Z`-neighbors without assuming the fourth clique vertex `m` is low).
- `algo1_case2_clique_ab`, `algo1_case2_dirs`, `algo1_case2_m_never_moves`,
  `theorem_fullstrong_case2`: analysis of termination with `dirAt (T.len - 1) ≠ 1`.
- `theorem_fullstrong`: every finite `9`-vertex-critical graph with `G.maxDegree = 9` forbidding
  `F, R₁, R₄, R₅, R₇, R₈, R₉` contains `SimpleGraph.k3JoinE6` as a subgraph.
- `theorem_fullcor_repaired`: repaired corollary forbidding `F, R₁, S` together with explicit
  `¬ ContainsR4 G`, `¬ ContainsR5 G`, and `¬ ContainsR7 G` under the three-triangle reading
  `ContainsS`.
- `theorem_fullcor`: verbatim Corollary 4 forbidding `F, R₁, S` under the induced-odd-cycle
  reading `ContainsSOdd`.

## Source correspondence

Corresponds to `main.tex`:
- Algorithm 1 & termination (lines 295–329): `IsAlgo1Trace`, `Algo1Stops`,
  `exists_algo1_termination`.
- Case 1 (lines 332–385, Claims 2–5):
  `algo1_case1_m_not_moved_after`, `algo1_case1_adj_special_prev`, `theorem_fullstrong_case1`.
- Case 2 (lines 389–466, Claims 6–9):
  `algo1_case2_clique_ab`, `algo1_case2_dirs`, `algo1_case2_m_never_moves`,
  `theorem_fullstrong_case2`.
- Theorem 3 (lines 160–162, 274–276): `theorem_fullstrong`.
- Corollary 4 (lines 168–170): `theorem_fullcor_repaired` (three-triangle `ContainsS`) and
  `theorem_fullcor` (three-induced-odd-cycles `ContainsSOdd`).

## Formalization notes

1. In `main.tex` (Case 1, Claim 5, lines 382 and 384),
   the proof applies Mozhan's shared-neighborhoods lemma assuming the fourth vertex `m` of `Y_a^*`
   is low, although `m` may initially be a high vertex in `Y` that never moves. The formalization
   in `theorem_fullstrong_case1` avoids this assumption by extracting `K₃ = {v_i, b, b'}` (or
   `{v_i, b, a'}` when `b` moves before `a`) and proving all required `K₃ ∨ E₆` edges using only
   the low vertices `a`, `b`, and `b'` (or `a'`).
2. In `main.tex` (lines 166–170), Corollary 4 omits `R₄, R₅, R₇` assuming they
   each contain `S`. Under the literal three-triangle reading `ContainsS`, as witnessed by
   `not_forall_containsS_of_containsR4`, `not_forall_containsS_of_containsR5`, and
   `not_forall_containsS_of_containsR7` in `ForbiddenSubstructures.lean`, `R₄, R₅, R₇` do not
   imply `S`; accordingly `theorem_fullcor_repaired` retains `¬ ContainsR4 G`, `¬ ContainsR5 G`, and
   `¬ ContainsR7 G` explicitly while discharging `R₈` and `R₉` from `¬ ContainsS G`. Under the
   induced-odd-cycle reading `ContainsSOdd`, `R₄, R₅, R₇, R₈, R₉` all imply `ContainsSOdd`, and
   `theorem_fullcor` establishes Corollary 4 verbatim without extra hypotheses.
-/

namespace Papers.arxiv_2408_12693

public section

open scoped Finset SimpleGraph SimpleGraph.Copy

/-! ### 1. Algorithm 1 Trace Predicates and Termination -/

section Algo1Def

variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}

private lemma movedAt_iff_spec (T : SwapTrace hG) (k : ℕ) (u : V) :
    T.MovedAt k u ↔ 0 < k ∧ (u = (T.partAt 0).special ∨ ∃ s, s < k ∧ T.targetAt s = u) :=
  Iff.rfl

private lemma init_len (P₀ : Partition233 G) (hP₀ : P₀.IsProper) :
    (SwapTrace.init hG P₀ hP₀).len = 0 := rfl

private lemma init_partAt (P₀ : Partition233 G) (hP₀ : P₀.IsProper) (k : ℕ) :
    (SwapTrace.init hG P₀ hP₀).partAt k = P₀ := rfl

private lemma snoc_len (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j) (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w) (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).len = T.len + 1 := rfl

private lemma snoc_partAt_le (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j) (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w) (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w) {k : ℕ} (hk : k ≤ T.len) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).partAt k = T.partAt k := by
  change (if k ≤ T.len then T.partAt k else _) = T.partAt k
  simp [hk]

private lemma snoc_dirAt (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j) (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w) (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w) (s : ℕ) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).dirAt s =
      if s < T.len then T.dirAt s else j := rfl

private lemma snoc_targetAt (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j) (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w) (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w) (s : ℕ) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).targetAt s =
      if s < T.len then T.targetAt s else w := rfl

private lemma movedAt_snoc_le_iff (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j) (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w) (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w) {k : ℕ} (hk : k ≤ T.len) (u : V) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).MovedAt k u ↔ T.MovedAt k u := by
  rw [movedAt_iff_spec, movedAt_iff_spec, snoc_partAt_le _ _ _ _ _ _ _ _ (Nat.zero_le _)]
  refine and_congr_right fun _ ↦ or_congr_right ?_
  refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
  simp only [snoc_targetAt, hs.trans_le hk, ↓reduceIte]

private lemma movedAt_special_of_lt (T : SwapTrace hG) {k r : ℕ} (hkr : k < r)
    (hr : r ≤ T.len) : T.MovedAt r (T.partAt k).special := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact T.movedAt_init_special_of_pos hkr
  · exact T.movedAt_mono hkr.le
      (T.movedAt_special_of_pos (Nat.pos_of_ne_zero hk0) (hkr.le.trans hr))

private lemma special_pred (T : SwapTrace hG) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ T.len) :
    (T.partAt k).special = T.targetAt (k - 1) := by
  have hsp := T.special_succ (s := k - 1) (by omega)
  rwa [Nat.sub_add_cancel hk0] at hsp

private lemma not_moved_fresh_of_pos (T : SwapTrace hG) (hlen : 0 < T.len) {w : V}
    (hunm : ¬ T.MovedAt T.len w) :
    w ≠ (T.partAt 0).special ∧ ∀ r, r < T.len → T.targetAt r ≠ w :=
  ⟨fun h ↦ hunm ((movedAt_iff_spec T T.len w).mpr ⟨hlen, Or.inl h⟩),
   fun r hr heq ↦ hunm ((movedAt_iff_spec T T.len w).mpr ⟨hlen, Or.inr ⟨r, hr, heq⟩⟩)⟩

private lemma mem_part_at_len_of_not_moved_after (T : SwapTrace hG) {k : ℕ} (hk : k ≤ T.len)
    {j : Fin 3} {m : V} (hm : m ∈ (T.partAt k).part j)
    (hno : ∀ r, k ≤ r → r < T.len → T.targetAt r ≠ m) :
    m ∈ (T.partAt T.len).part j := by
  by_cases hmov : T.MovedAt k m
  · obtain ⟨k_m, hk_m, hsp_m, hd_m, _, _, _⟩ := T.exists_special_when_entered_part hk hm hmov
    rw [← hsp_m, ← hd_m]
    exact T.special_enters_part_and_stays (hk_m.trans_le hk) T.len (by omega) le_rfl
  · have hne0 : m ≠ (T.partAt 0).special := by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact (T.partAt 0).ne_special_of_mem_part hm
      · exact fun h ↦ hmov ((movedAt_iff_spec T k m).mpr ⟨Nat.pos_of_ne_zero hk0, Or.inl h⟩)
    have hunm_len : ¬ T.MovedAt T.len m := by
      rintro ⟨_, h0 | ⟨r, hr, rfl⟩⟩
      · exact hne0 h0
      · by_cases hrk : r < k
        · exact hmov ((movedAt_iff_spec T k _).mpr ⟨by omega, Or.inr ⟨r, hrk, rfl⟩⟩)
        · exact hno r (by omega) hr rfl
    rw [T.unmoved_mem_part_iff_zero le_rfl hunm_len j]
    exact (T.unmoved_mem_part_iff le_rfl hunm_len k hk j).mp hm

/-- Predicate asserting that a `SwapTrace` follows the transition rules of Algorithm 1:
after step `0`, steps alternate between swapping into part `1` (`Y`) and swapping into part `0`
(`X`) when no low neighbor in `X` has moved, or part `2` (`Z`) when some low neighbor in `X`
has moved and no low neighbor in `Z` has moved. -/
@[expose] def IsAlgo1Trace (T : SwapTrace hG) : Prop :=
  ∀ s : ℕ, 0 < s → s < T.len →
    (T.dirAt (s - 1) ≠ 1 → T.dirAt s = 1) ∧
    (T.dirAt (s - 1) = 1 →
      (T.dirAt s = 0 ∧
        ∀ w ∈ (T.partAt s).part 0, G.Adj (T.partAt s).special w → G.IsLowVertex w →
          ¬ T.MovedAt s w) ∨
      (T.dirAt s = 2 ∧
        (∃ x ∈ (T.partAt s).part 0, G.Adj (T.partAt s).special x ∧ G.IsLowVertex x ∧
          T.MovedAt s x) ∧
        ∀ w ∈ (T.partAt s).part 2, G.Adj (T.partAt s).special w → G.IsLowVertex w →
          ¬ T.MovedAt s w))

/-- Definitional expansion of `IsAlgo1Trace`. -/
theorem isAlgo1Trace_def (T : SwapTrace hG) :
    IsAlgo1Trace T =
      (∀ s : ℕ, 0 < s → s < T.len →
        (T.dirAt (s - 1) ≠ 1 → T.dirAt s = 1) ∧
        (T.dirAt (s - 1) = 1 →
          (T.dirAt s = 0 ∧
            ∀ w ∈ (T.partAt s).part 0, G.Adj (T.partAt s).special w → G.IsLowVertex w →
              ¬ T.MovedAt s w) ∨
          (T.dirAt s = 2 ∧
            (∃ x ∈ (T.partAt s).part 0, G.Adj (T.partAt s).special x ∧ G.IsLowVertex x ∧
              T.MovedAt s x) ∧
            ∀ w ∈ (T.partAt s).part 2, G.Adj (T.partAt s).special w → G.IsLowVertex w →
              ¬ T.MovedAt s w))) := rfl

/-- Logical characterization of `IsAlgo1Trace`. -/
@[simp, grind =]
theorem isAlgo1Trace_iff (T : SwapTrace hG) :
    IsAlgo1Trace T ↔
      ∀ s : ℕ, 0 < s → s < T.len →
        (T.dirAt (s - 1) ≠ 1 → T.dirAt s = 1) ∧
        (T.dirAt (s - 1) = 1 →
          (T.dirAt s = 0 ∧
            ∀ w ∈ (T.partAt s).part 0, G.Adj (T.partAt s).special w → G.IsLowVertex w →
              ¬ T.MovedAt s w) ∨
          (T.dirAt s = 2 ∧
            (∃ x ∈ (T.partAt s).part 0, G.Adj (T.partAt s).special x ∧ G.IsLowVertex x ∧
              T.MovedAt s x) ∧
            ∀ w ∈ (T.partAt s).part 2, G.Adj (T.partAt s).special w → G.IsLowVertex w →
              ¬ T.MovedAt s w)) := by rfl

/-- Stopping condition for Algorithm 1 on a nonempty trace `T`:
- if `T.dirAt (T.len - 1) ≠ 1`, every low neighbor of `(T.partAt T.len).special` in part `1`
  has already moved;
- if `T.dirAt (T.len - 1) = 1`, `(T.partAt T.len).special` has at least one moved low neighbor
  in part `0` and at least one moved low neighbor in part `2`. -/
@[expose] def Algo1Stops (T : SwapTrace hG) : Prop :=
  0 < T.len ∧
    (T.dirAt (T.len - 1) ≠ 1 →
      ∀ w ∈ (T.partAt T.len).part 1, G.Adj (T.partAt T.len).special w → G.IsLowVertex w →
        T.MovedAt T.len w) ∧
    (T.dirAt (T.len - 1) = 1 →
      (∃ a ∈ (T.partAt T.len).part 0, G.Adj (T.partAt T.len).special a ∧ G.IsLowVertex a ∧
        T.MovedAt T.len a) ∧
      (∃ b ∈ (T.partAt T.len).part 2, G.Adj (T.partAt T.len).special b ∧ G.IsLowVertex b ∧
        T.MovedAt T.len b))

/-- Definitional expansion of `Algo1Stops`. -/
theorem algo1Stops_def (T : SwapTrace hG) :
    Algo1Stops T =
      (0 < T.len ∧
        (T.dirAt (T.len - 1) ≠ 1 →
          ∀ w ∈ (T.partAt T.len).part 1, G.Adj (T.partAt T.len).special w → G.IsLowVertex w →
            T.MovedAt T.len w) ∧
        (T.dirAt (T.len - 1) = 1 →
          (∃ a ∈ (T.partAt T.len).part 0, G.Adj (T.partAt T.len).special a ∧ G.IsLowVertex a ∧
            T.MovedAt T.len a) ∧
          (∃ b ∈ (T.partAt T.len).part 2, G.Adj (T.partAt T.len).special b ∧ G.IsLowVertex b ∧
            T.MovedAt T.len b))) := rfl

/-- Logical characterization of `Algo1Stops`. -/
@[simp, grind =]
theorem algo1Stops_iff (T : SwapTrace hG) :
    Algo1Stops T ↔
      0 < T.len ∧
        (T.dirAt (T.len - 1) ≠ 1 →
          ∀ w ∈ (T.partAt T.len).part 1, G.Adj (T.partAt T.len).special w → G.IsLowVertex w →
            T.MovedAt T.len w) ∧
        (T.dirAt (T.len - 1) = 1 →
          (∃ a ∈ (T.partAt T.len).part 0, G.Adj (T.partAt T.len).special a ∧ G.IsLowVertex a ∧
            T.MovedAt T.len a) ∧
          (∃ b ∈ (T.partAt T.len).part 2, G.Adj (T.partAt T.len).special b ∧ G.IsLowVertex b ∧
            T.MovedAt T.len b)) := by rfl

private lemma algo1_dirAt_succ_of_ne_one {T : SwapTrace hG} (hA : IsAlgo1Trace T)
    {s : ℕ} (hs : s + 1 < T.len) (hne : T.dirAt s ≠ 1) : T.dirAt (s + 1) = 1 :=
  ((isAlgo1Trace_iff T).mp hA (s + 1) (Nat.succ_pos _) hs).1 hne

private lemma algo1_dirAt_prev_eq_one {T : SwapTrace hG} (hA : IsAlgo1Trace T)
    {s : ℕ} (hs0 : 0 < s) (hs : s < T.len) (hne : T.dirAt s ≠ 1) : T.dirAt (s - 1) = 1 := by
  by_contra hprev
  exact hne (((isAlgo1Trace_iff T).mp hA s hs0 hs).1 hprev)

private lemma algo1_no_early_stop {T : SwapTrace hG} (hA : IsAlgo1Trace T)
    {s : ℕ} (hs0 : 0 < s) (hs : s < T.len) (hprev : T.dirAt (s - 1) = 1)
    (ha : ∃ a ∈ (T.partAt s).part 0, G.Adj (T.partAt s).special a ∧ G.IsLowVertex a ∧
      T.MovedAt s a)
    (hb : ∃ b ∈ (T.partAt s).part 2, G.Adj (T.partAt s).special b ∧ G.IsLowVertex b ∧
      T.MovedAt s b) : False := by
  rcases ((isAlgo1Trace_iff T).mp hA s hs0 hs).2 hprev with ⟨_, hno0⟩ | ⟨_, _, hno2⟩
  · obtain ⟨a, ha_p, ha_adj, ha_low, ha_mov⟩ := ha
    exact hno0 a ha_p ha_adj ha_low ha_mov
  · obtain ⟨b, hb_p, hb_adj, hb_low, hb_mov⟩ := hb
    exact hno2 b hb_p hb_adj hb_low hb_mov

private lemma isAlgo1Trace_snoc_of (T : SwapTrace hG) (hA : IsAlgo1Trace T) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j) (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w) (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w)
    (hstep : 0 < T.len →
      (T.dirAt (T.len - 1) ≠ 1 → j = 1) ∧
      (T.dirAt (T.len - 1) = 1 →
        (j = 0 ∧ ∀ u ∈ (T.partAt T.len).part 0, G.Adj (T.partAt T.len).special u →
          G.IsLowVertex u → ¬ T.MovedAt T.len u) ∨
        (j = 2 ∧
          (∃ x ∈ (T.partAt T.len).part 0, G.Adj (T.partAt T.len).special x ∧
            G.IsLowVertex x ∧ T.MovedAt T.len x) ∧
          ∀ u ∈ (T.partAt T.len).part 2, G.Adj (T.partAt T.len).special u →
            G.IsLowVertex u → ¬ T.MovedAt T.len u))) :
    IsAlgo1Trace (T.snoc j w hw_part hw_adj hw_low hne0 hner) := by
  rw [isAlgo1Trace_iff]
  intro s hs0 hs
  rw [snoc_len] at hs
  have hs_le : s ≤ T.len := Nat.lt_succ_iff.mp hs
  have hsm : s - 1 < T.len := by omega
  have hp : (T.snoc j w hw_part hw_adj hw_low hne0 hner).partAt s = T.partAt s :=
    snoc_partAt_le _ _ _ _ _ _ _ _ hs_le
  have hm : ∀ u, (T.snoc j w hw_part hw_adj hw_low hne0 hner).MovedAt s u ↔ T.MovedAt s u :=
    movedAt_snoc_le_iff _ _ _ _ _ _ _ _ hs_le
  rcases lt_or_eq_of_le hs_le with hs_lt | rfl
  · refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
    · simp only [snoc_dirAt, hsm, hs_lt, ↓reduceIte] at hne ⊢
      exact ((isAlgo1Trace_iff T).mp hA s hs0 hs_lt).1 hne
    · simp only [snoc_dirAt, hsm, ↓reduceIte] at heq
      rcases ((isAlgo1Trace_iff T).mp hA s hs0 hs_lt).2 heq with
        ⟨hd0, hall⟩ | ⟨hd2, ⟨x, hx_p, hx_adj, hx_low, hx_mov⟩, hall⟩
      · exact Or.inl ⟨by simp only [snoc_dirAt, hs_lt, ↓reduceIte, hd0],
          fun u hu hadj hlow hmov ↦ hall u (hp ▸ hu) (hp ▸ hadj) hlow ((hm u).mp hmov)⟩
      · exact Or.inr ⟨by simp only [snoc_dirAt, hs_lt, ↓reduceIte, hd2],
          ⟨x, hp.symm ▸ hx_p, hp.symm ▸ hx_adj, hx_low, (hm x).mpr hx_mov⟩,
          fun u hu hadj hlow hmov ↦ hall u (hp ▸ hu) (hp ▸ hadj) hlow ((hm u).mp hmov)⟩
  · obtain ⟨h1, h2⟩ := hstep hs0
    refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
    · simp only [snoc_dirAt, hsm, lt_irrefl, ↓reduceIte] at hne ⊢
      exact h1 hne
    · simp only [snoc_dirAt, hsm, ↓reduceIte] at heq
      rcases h2 heq with ⟨hj0, hall⟩ | ⟨hj2, ⟨x, hx_p, hx_adj, hx_low, hx_mov⟩, hall⟩
      · exact Or.inl ⟨by simp only [snoc_dirAt, lt_irrefl, ↓reduceIte, hj0],
          fun u hu hadj hlow hmov ↦ hall u (hp ▸ hu) (hp ▸ hadj) hlow ((hm u).mp hmov)⟩
      · exact Or.inr ⟨by simp only [snoc_dirAt, lt_irrefl, ↓reduceIte, hj2],
          ⟨x, hp.symm ▸ hx_p, hp.symm ▸ hx_adj, hx_low, (hm x).mpr hx_mov⟩,
          fun u hu hadj hlow hmov ↦ hall u (hp ▸ hu) (hp ▸ hadj) hlow ((hm u).mp hmov)⟩

/-- In any finite `9`-vertex-critical graph with `G.maxDegree = 9` forbidding `R₁, R₅, R₇`,
Algorithm 1 started from any proper `(2, 3, 3)`-partition `P₀` terminates at a valid trace `T`
satisfying `T.partAt 0 = P₀`, `IsAlgo1Trace T`, and `Algo1Stops T`. -/
theorem exists_algo1_termination {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hH : H.IsVertexCritical 9) (hΔ : H.maxDegree = 9)
    (hnotR1 : ¬ ContainsR1 H) (hnotR5 : ¬ ContainsR5 H) (hnotR7 : ¬ ContainsR7 H)
    (P₀ : Partition233 H) (hP₀ : P₀.IsProper) :
    ∃ T : SwapTrace hH, T.partAt 0 = P₀ ∧ IsAlgo1Trace T ∧ Algo1Stops T := by
  let Valid : SwapTrace hH → Prop := fun T ↦ T.partAt 0 = P₀ ∧ IsAlgo1Trace T
  have hinit : Valid (SwapTrace.init hH P₀ hP₀) := by
    refine ⟨init_partAt P₀ hP₀ 0, (isAlgo1Trace_iff _).mpr fun s hs0 hs ↦ ?_⟩
    rw [init_len] at hs
    omega
  have hext : ∀ T : SwapTrace hH, Valid T → ¬ Algo1Stops T →
      ∃ (j : Fin 3) (w : W) (hw_part : w ∈ (T.partAt T.len).part j)
        (hw_adj : H.Adj (T.partAt T.len).special w) (hw_low : H.IsLowVertex w)
        (hne0 : w ≠ (T.partAt 0).special) (hner : ∀ r, r < T.len → T.targetAt r ≠ w),
        Valid (T.snoc j w hw_part hw_adj hw_low hne0 hner) := by
    rintro T ⟨hpart0, hA⟩ hstop
    rcases eq_or_ne T.len 0 with hlen0 | hlen_ne
    · have h0_le : 0 ≤ T.len := Nat.zero_le _
      obtain ⟨j, w, hw_part, hw_adj, hw_low⟩ := exists_low_neighbor_of_not_containsR1 hH hΔ
        hnotR1 (T.partAt 0) (T.properAt 0 h0_le)
      have hw_part' : w ∈ (T.partAt T.len).part j := hlen0 ▸ hw_part
      have hw_adj' : H.Adj (T.partAt T.len).special w := hlen0 ▸ hw_adj
      have hne0 : w ≠ (T.partAt 0).special := (T.partAt 0).ne_special_of_mem_part hw_part
      have hner : ∀ r, r < T.len → T.targetAt r ≠ w := fun r hr ↦ by omega
      refine ⟨j, w, hw_part', hw_adj', hw_low, hne0, hner, ?_, ?_⟩
      · rw [snoc_partAt_le _ _ _ _ _ _ _ _ h0_le, hpart0]
      · exact isAlgo1Trace_snoc_of T hA j w hw_part' hw_adj' hw_low hne0 hner
          (fun _ ↦ by omega)
    · have hlen : 0 < T.len := Nat.pos_of_ne_zero hlen_ne
      rw [algo1Stops_iff] at hstop
      by_cases hprev : T.dirAt (T.len - 1) = 1
      · have hnot_both : ¬ ((∃ a ∈ (T.partAt T.len).part 0,
            H.Adj (T.partAt T.len).special a ∧ H.IsLowVertex a ∧ T.MovedAt T.len a) ∧
            (∃ b ∈ (T.partAt T.len).part 2,
              H.Adj (T.partAt T.len).special b ∧ H.IsLowVertex b ∧ T.MovedAt T.len b)) := by
          intro hboth
          exact hstop ⟨hlen, fun hne ↦ absurd hprev hne, fun _ ↦ hboth⟩
        let P := T.partAt T.len
        have hP : P.IsProper := T.properAt T.len le_rfl
        let wcl := (T.partAt (T.len - 1)).special
        have hwcl_part : wcl ∈ P.part 1 := by
          simpa [P, hprev] using T.special_enters_part_and_stays (s := T.len - 1)
            (by omega) T.len (by omega) le_rfl
        have hwcl_adj : H.Adj P.special wcl := by
          have hsp : P.special = T.targetAt (T.len - 1) := special_pred T hlen le_rfl
          rw [hsp]
          exact (T.targetAdj (T.len - 1) (by omega)).symm
        have hwcl_low : H.IsLowVertex wcl := (T.properAt (T.len - 1) (by omega)).isLowVertex
        by_cases h0mov : ∃ a ∈ P.part 0, H.Adj P.special a ∧ H.IsLowVertex a ∧ T.MovedAt T.len a
        · have hno2 : ∀ b ∈ P.part 2, H.Adj P.special b → H.IsLowVertex b →
              ¬ T.MovedAt T.len b := by
            intro b hb_p hb_adj hb_low hb_mov
            exact hnot_both ⟨h0mov, ⟨b, hb_p, hb_adj, hb_low, hb_mov⟩⟩
          obtain ⟨z0, hz0_p, hz0_adj, hz0_low⟩ :=
            exists_low_other_clique_neighbor_of_clique_low_of_not_containsR5 hH hΔ hnotR5
              P hP 1 (Or.inl rfl) wcl hwcl_part hwcl_adj hwcl_low
          have hz0_p2 : z0 ∈ P.part 2 := by simpa using hz0_p
          have hz0_unm : ¬ T.MovedAt T.len z0 := hno2 z0 hz0_p2 hz0_adj hz0_low
          obtain ⟨hne0, hner⟩ := not_moved_fresh_of_pos T hlen hz0_unm
          refine ⟨2, z0, hz0_p2, hz0_adj, hz0_low, hne0, hner, ?_, ?_⟩
          · rw [snoc_partAt_le _ _ _ _ _ _ _ _ (Nat.zero_le _), hpart0]
          · exact isAlgo1Trace_snoc_of T hA 2 z0 hz0_p2 hz0_adj hz0_low hne0 hner
              (fun _ ↦ ⟨fun hne ↦ absurd hprev hne, fun _ ↦ Or.inr ⟨rfl, h0mov, hno2⟩⟩)
        · have hno0 : ∀ a ∈ P.part 0, H.Adj P.special a → H.IsLowVertex a →
              ¬ T.MovedAt T.len a := by
            intro a ha_p ha_adj ha_low ha_mov
            exact h0mov ⟨a, ha_p, ha_adj, ha_low, ha_mov⟩
          obtain ⟨x0, hx0_p, hx0_adj, hx0_low⟩ :=
            exists_low_cycle_neighbor_of_clique_low_of_not_containsR7 hH hΔ hnotR7
              P hP 1 (Or.inl rfl) wcl hwcl_part hwcl_adj hwcl_low
          have hx0_unm : ¬ T.MovedAt T.len x0 := hno0 x0 hx0_p hx0_adj hx0_low
          obtain ⟨hne0, hner⟩ := not_moved_fresh_of_pos T hlen hx0_unm
          refine ⟨0, x0, hx0_p, hx0_adj, hx0_low, hne0, hner, ?_, ?_⟩
          · rw [snoc_partAt_le _ _ _ _ _ _ _ _ (Nat.zero_le _), hpart0]
          · exact isAlgo1Trace_snoc_of T hA 0 x0 hx0_p hx0_adj hx0_low hne0 hner
              (fun _ ↦ ⟨fun hne ↦ absurd hprev hne, fun _ ↦ Or.inl ⟨rfl, hno0⟩⟩)
      · have hex_unm : ¬ ∀ w ∈ (T.partAt T.len).part 1,
            H.Adj (T.partAt T.len).special w → H.IsLowVertex w → T.MovedAt T.len w := by
          intro hall
          exact hstop ⟨hlen, fun _ ↦ hall, fun heq ↦ absurd heq hprev⟩
        push Not at hex_unm
        obtain ⟨w, hw_p, hw_adj, hw_low, hw_unm⟩ := hex_unm
        obtain ⟨hne0, hner⟩ := not_moved_fresh_of_pos T hlen hw_unm
        refine ⟨1, w, hw_p, hw_adj, hw_low, hne0, hner, ?_, ?_⟩
        · rw [snoc_partAt_le _ _ _ _ _ _ _ _ (Nat.zero_le _), hpart0]
        · exact isAlgo1Trace_snoc_of T hA 1 w hw_p hw_adj hw_low hne0 hner
            (fun _ ↦ ⟨fun _ ↦ rfl, fun heq ↦ absurd heq hprev⟩)
  obtain ⟨T, ⟨hpart0, hA⟩, hstop⟩ :=
    SwapTrace.exists_maximal_swapTrace P₀ hP₀ Valid Algo1Stops hinit hext
  exact ⟨T, hpart0, hA, hstop⟩

end Algo1Def

/-! ### 2. Shared Partition-Component Extraction and `K₃ ∨ E₆` Assembly Helpers -/

section SharedHelpers

private lemma adj_of_mem_part_adj_clique {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    {j : Fin 3} (hj : j = 1 ∨ j = 2) {u w : V}
    (hu : u ∈ P.part j) (hw : w ∈ P.part j) (hsu : G.Adj P.special u) (huw : G.Adj u w) :
    G.Adj P.special w := by
  have hu_comp : u ∈ P.partCompSet j := (mem_partCompSet_of_mem_part_adj P hu hsu).1
  have hw_comp : w ∈ P.partCompSet j :=
    P.mem_partCompSet_of_adj j hu_comp (Set.mem_insert_of_mem P.special hw) huw
  have hne : w ≠ P.special := P.ne_special_of_mem_part hw
  exact (mem_part_and_adj_of_mem_clique_partCompSet hG P hP hj ⟨hw_comp, hne⟩).2

private lemma exists_other_cycle_neighbor {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    {a : V} (ha : a ∈ P.part 0) (hsa : G.Adj P.special a) :
    ∃ u : V, u ∈ P.part 0 ∧ u ≠ a ∧ G.Adj P.special u := by
  obtain ⟨x₁, x₂, _, _, hx12, _, _, _, _, _, _, hnbr0⟩ :=
    partCompSet_oddCycle_of_isProper hG P hP
  have ha_mem : a ∈ ({x₁, x₂} : Set V) := hnbr0 ▸ ⟨hsa, ha⟩
  rcases ha_mem with rfl | rfl
  · have hx2_mem : x₂ ∈ G.neighborSet P.special ∩ P.part 0 := hnbr0.symm ▸ (by simp)
    exact ⟨x₂, hx2_mem.2, hx12.symm, hx2_mem.1⟩
  · have hx1_mem : x₁ ∈ G.neighborSet P.special ∩ P.part 0 := hnbr0.symm ▸ (by simp)
    exact ⟨x₁, hx1_mem.2, hx12, hx1_mem.1⟩

private lemma list_nodup_triple {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : [a, b, c].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hab, hac⟩, hbc⟩

private lemma exists_other_two_clique_neighbors {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    {j : Fin 3} (hj : t233 j = 3) {w : V} (hw : w ∈ P.part j) (hsw : G.Adj P.special w) :
    ∃ u₁ u₂ : V, u₁ ∈ P.part j ∧ u₂ ∈ P.part j ∧ [w, u₁, u₂].Nodup ∧
      G.Adj P.special u₁ ∧ G.Adj P.special u₂ := by
  obtain ⟨y₁, y₂, y₃, hnodup, _, _, hnbr, _⟩ := partCompSet_clique_of_isProper hG P hP j hj
  have hy1 : y₁ ∈ G.neighborSet P.special ∩ P.part j := hnbr.symm ▸ (by simp)
  have hy2 : y₂ ∈ G.neighborSet P.special ∩ P.part j := hnbr.symm ▸ (by simp)
  have hy3 : y₃ ∈ G.neighborSet P.special ∩ P.part j := hnbr.symm ▸ (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨_, ⟨h12, h13⟩, h23⟩
  have hw_mem : w ∈ ({y₁, y₂, y₃} : Set V) := hnbr ▸ ⟨hsw, hw⟩
  rcases hw_mem with rfl | rfl | rfl
  · exact ⟨y₂, y₃, hy2.2, hy3.2, list_nodup_triple h12 h13 h23, hy2.1, hy3.1⟩
  · exact ⟨y₁, y₃, hy1.2, hy3.2, list_nodup_triple (Ne.symm h12) h23 h13, hy1.1, hy3.1⟩
  · exact ⟨y₁, y₂, hy1.2, hy2.2,
      list_nodup_triple (Ne.symm h13) (Ne.symm h23) h12, hy1.1, hy2.1⟩

private lemma exists_third_clique_neighbor {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    {j : Fin 3} (hj : t233 j = 3) {u w : V} (hu : u ∈ P.part j) (hw : w ∈ P.part j)
    (hsu : G.Adj P.special u) (hsw : G.Adj P.special w) (huw : u ≠ w) :
    ∃ m : V, m ∈ P.part j ∧ [u, w, m].Nodup ∧
      G.Adj P.special m ∧ G.Adj u m ∧ G.Adj w m := by
  obtain ⟨u₁, u₂, hu1, hu2, hnodup, hsu1, hsu2⟩ :=
    exists_other_two_clique_neighbors hG P hP hj hu hsu
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hu_1, hu_2⟩, h12⟩
  have h1 : u₁ ∈ P.partCompSet j := (mem_partCompSet_of_mem_part_adj P hu1 hsu1).1
  have h2 : u₂ ∈ P.partCompSet j := (mem_partCompSet_of_mem_part_adj P hu2 hsu2).1
  have hu_comp : u ∈ P.partCompSet j := (mem_partCompSet_of_mem_part_adj P hu hsu).1
  have hw_comp : w ∈ P.partCompSet j := (mem_partCompSet_of_mem_part_adj P hw hsw).1
  obtain ⟨y₁, y₂, y₃, hnodup_y, hcomp, _, hnbr, hcl⟩ :=
    partCompSet_clique_of_isProper hG P hP j hj
  have hy_u1 : u₁ ∈ ({y₁, y₂, y₃} : Set V) := hnbr ▸ ⟨hsu1, hu1⟩
  have hy_u2 : u₂ ∈ ({y₁, y₂, y₃} : Set V) := hnbr ▸ ⟨hsu2, hu2⟩
  have hy_u : u ∈ ({y₁, y₂, y₃} : Set V) := hnbr ▸ ⟨hsu, hu⟩
  have hy_w : w ∈ ({y₁, y₂, y₃} : Set V) := hnbr ▸ ⟨hsw, hw⟩
  have hw_eq : w = u₁ ∨ w = u₂ := by
    rcases hy_u with rfl | rfl | rfl <;> rcases hy_w with rfl | rfl | rfl <;>
      rcases hy_u1 with rfl | rfl | rfl <;> rcases hy_u2 with rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl huw |
        exact absurd rfl hu_1 | exact absurd rfl hu_2 | exact absurd rfl h12
  rcases hw_eq with rfl | rfl
  · refine ⟨u₂, hu2, list_nodup_triple huw hu_2 h12, hsu2, ?_, ?_⟩
    · exact adj_of_mem_cliquePart hG P hP hj hu hu2 hu_2 hsu hsu2
    · exact adj_of_mem_cliquePart hG P hP hj hu1 hu2 h12 hsu1 hsu2
  · refine ⟨u₁, hu1, list_nodup_triple huw hu_1 (Ne.symm h12), hsu1, ?_, ?_⟩
    · exact adj_of_mem_cliquePart hG P hP hj hu hu1 hu_1 hsu hsu1
    · exact adj_of_mem_cliquePart hG P hP hj hu2 hu1 (Ne.symm h12) hsu2 hsu1

private lemma copy_k3JoinE6_of_parts {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    {x0 x1 k1 y0 y1 k2 z0 z1 : V}
    (hx0 : x0 ∈ P.part 0) (hx1 : x1 ∈ P.part 0) (hx01 : x0 ≠ x1)
    (hsx0 : G.Adj P.special x0) (hsx1 : G.Adj P.special x1) (hx0_low : G.IsLowVertex x0)
    (hk1 : k1 ∈ P.part 1) (hy0 : y0 ∈ P.part 1) (hy1 : y1 ∈ P.part 1)
    (hy_nodup : [k1, y0, y1].Nodup)
    (hsk1 : G.Adj P.special k1) (hsy0 : G.Adj P.special y0) (hsy1 : G.Adj P.special y1)
    (hk1_low : G.IsLowVertex k1)
    (hk2 : k2 ∈ P.part 2) (hz0 : z0 ∈ P.part 2) (hz1 : z1 ∈ P.part 2)
    (hz_nodup : [k2, z0, z1].Nodup)
    (hsk2 : G.Adj P.special k2) (hsz0 : G.Adj P.special z0) (hsz1 : G.Adj P.special z1)
    (hk2_low : G.IsLowVertex k2)
    (hx0y0 : G.Adj x0 y0) (hk2x0 : G.Adj k2 x0) (hk2y : G.Adj k2 y0 ∨ G.Adj k2 k1) :
    SimpleGraph.k3JoinE6 ⊑ G := by
  have hx0c : x0 ∈ P.partCompSet 0 \ {P.special} := mem_partCompSet_of_mem_part_adj P hx0 hsx0
  have hk1c : k1 ∈ P.partCompSet 1 \ {P.special} := mem_partCompSet_of_mem_part_adj P hk1 hsk1
  have hy0c : y0 ∈ P.partCompSet 1 \ {P.special} := mem_partCompSet_of_mem_part_adj P hy0 hsy0
  have hk2c : k2 ∈ P.partCompSet 2 \ {P.special} := mem_partCompSet_of_mem_part_adj P hk2 hsk2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hy_nodup hz_nodup
  rcases hy_nodup with ⟨⟨hk1y0, hk1y1⟩, hy01⟩
  rcases hz_nodup with ⟨⟨hk2z0, hk2z1⟩, hz01⟩
  have hk1y0_adj : G.Adj k1 y0 := adj_of_mem_cliquePart hG P hP t233_one hk1 hy0 hk1y0 hsk1 hsy0
  have hk1y1_adj : G.Adj k1 y1 := adj_of_mem_cliquePart hG P hP t233_one hk1 hy1 hk1y1 hsk1 hsy1
  have hk2z0_adj : G.Adj k2 z0 := adj_of_mem_cliquePart hG P hP t233_two hk2 hz0 hk2z0 hsk2 hsz0
  have hk2z1_adj : G.Adj k2 z1 := adj_of_mem_cliquePart hG P hP t233_two hk2 hz1 hk2z1 hsk2 hsz1
  have hk2k1_adj : G.Adj k2 k1 := hk2y.elim
    (fun h ↦ adj_of_shared_neighborhoods hG P hP (by decide) hk2c hk2_low hy0c h hk1 hsk1) id
  have hk2y0_adj : G.Adj k2 y0 := hk2y.elim id
    (fun h ↦ adj_of_shared_neighborhoods hG P hP (by decide) hk2c hk2_low hk1c h hy0 hsy0)
  have hk2y1_adj : G.Adj k2 y1 :=
    adj_of_shared_neighborhoods hG P hP (by decide) hk2c hk2_low hk1c hk2k1_adj hy1 hsy1
  have hk2x1_adj : G.Adj k2 x1 :=
    adj_of_shared_neighborhoods hG P hP (by decide) hk2c hk2_low hx0c hk2x0 hx1 hsx1
  have hx0k1_adj : G.Adj x0 k1 :=
    adj_of_shared_neighborhoods hG P hP (by decide) hx0c hx0_low hy0c hx0y0 hk1 hsk1
  have hk1x0_adj : G.Adj k1 x0 := hx0k1_adj.symm
  have hk1x1_adj : G.Adj k1 x1 :=
    adj_of_shared_neighborhoods hG P hP (by decide) hk1c hk1_low hx0c hk1x0_adj hx1 hsx1
  have hk1z0_adj : G.Adj k1 z0 :=
    adj_of_shared_neighborhoods hG P hP (by decide) hk1c hk1_low hk2c hk2k1_adj.symm hz0 hsz0
  have hk1z1_adj : G.Adj k1 z1 :=
    adj_of_shared_neighborhoods hG P hP (by decide) hk1c hk1_low hk2c hk2k1_adj.symm hz1 hsz1
  let kVec : Fin 3 → V := ![P.special, k1, k2]
  let eVec : Fin 6 → V := ![x0, x1, y0, y1, z0, z1]
  let f : Fin 3 ⊕ Fin 6 → V := Sum.elim kVec eVec
  have hnodup : [P.special, k1, k2, x0, x1, y0, y1, z0, z1].Nodup := by
    have s00 := (P.ne_special_of_mem_part hx0).symm
    have s01 := (P.ne_special_of_mem_part hx1).symm
    have s10 := (P.ne_special_of_mem_part hk1).symm
    have s11 := (P.ne_special_of_mem_part hy0).symm
    have s12 := (P.ne_special_of_mem_part hy1).symm
    have s20 := (P.ne_special_of_mem_part hk2).symm
    have s21 := (P.ne_special_of_mem_part hz0).symm
    have s22 := (P.ne_special_of_mem_part hz1).symm
    have d01 : ∀ {u v}, u ∈ P.part 0 → v ∈ P.part 1 → u ≠ v :=
      P.ne_of_mem_part_of_mem_part (by decide)
    have d02 : ∀ {u v}, u ∈ P.part 0 → v ∈ P.part 2 → u ≠ v :=
      P.ne_of_mem_part_of_mem_part (by decide)
    have d12 : ∀ {u v}, u ∈ P.part 1 → v ∈ P.part 2 → u ≠ v :=
      P.ne_of_mem_part_of_mem_part (by decide)
    have a01 := d01 hx0 hk1; have a02 := d01 hx0 hy0; have a03 := d01 hx0 hy1
    have a04 := d01 hx1 hk1; have a05 := d01 hx1 hy0; have a06 := d01 hx1 hy1
    have b01 := d02 hx0 hk2; have b02 := d02 hx0 hz0; have b03 := d02 hx0 hz1
    have b04 := d02 hx1 hk2; have b05 := d02 hx1 hz0; have b06 := d02 hx1 hz1
    have c01 := d12 hk1 hk2; have c02 := d12 hk1 hz0; have c03 := d12 hk1 hz1
    have c04 := d12 hy0 hk2; have c05 := d12 hy0 hz0; have c06 := d12 hy0 hz1
    have c07 := d12 hy1 hk2; have c08 := d12 hy1 hz0; have c09 := d12 hy1 hz1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    tauto
  have hinj : Function.Injective f := by
    let idx : Fin 3 ⊕ Fin 6 → Fin 9
      | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2
      | .inr 0 => 3 | .inr 1 => 4 | .inr 2 => 5 | .inr 3 => 6 | .inr 4 => 7 | .inr 5 => 8
    have hidx_inj : Function.Injective idx := by
      intro a b h
      rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd h (by decide)
    let L : List V := [P.special, k1, k2, x0, x1, y0, y1, z0, z1]
    have hf_eq : ∀ u : Fin 3 ⊕ Fin 6, f u = L[idx u] := by
      intro u
      rcases u with u | u <;> fin_cases u <;> rfl
    have hL_inj : Function.Injective (fun i : Fin 9 ↦ L[i]) :=
      List.nodup_iff_injective_get.mp hnodup
    intro a b hab
    exact hidx_inj (hL_inj ((hf_eq a).symm.trans (hab.trans (hf_eq b))))
  have hlr : ∀ (u : Fin 3) (w : Fin 6), G.Adj (kVec u) (eVec w) := by
    intro u w
    fin_cases u <;> fin_cases w <;> simp only [kVec, eVec]
    · exact hsx0
    · exact hsx1
    · exact hsy0
    · exact hsy1
    · exact hsz0
    · exact hsz1
    · exact hk1x0_adj
    · exact hk1x1_adj
    · exact hk1y0_adj
    · exact hk1y1_adj
    · exact hk1z0_adj
    · exact hk1z1_adj
    · exact hk2x0
    · exact hk2x1_adj
    · exact hk2y0_adj
    · exact hk2y1_adj
    · exact hk2z0_adj
    · exact hk2z1_adj
  have hrel : ∀ {u w : Fin 3 ⊕ Fin 6}, SimpleGraph.k3JoinE6.Adj u w → G.Adj (f u) (f w) := by
    intro u w huw
    rcases u with u | u <;> rcases w with w | w
    · have hne : u ≠ w := SimpleGraph.k3JoinE6_adj_inl.mp huw
      fin_cases u <;> fin_cases w <;> simp only [f, Sum.elim_inl, kVec]
      · exact absurd rfl hne
      · exact hsk1
      · exact hsk2
      · exact hsk1.symm
      · exact absurd rfl hne
      · exact hk2k1_adj.symm
      · exact hsk2.symm
      · exact hk2k1_adj
      · exact absurd rfl hne
    · exact hlr u w
    · exact (hlr w u).symm
    · exact absurd huw SimpleGraph.not_k3JoinE6_adj_inr
  exact ⟨⟨⟨f, @hrel⟩, hinj⟩⟩

end SharedHelpers

/-! ### 3. Case 1 of Theorem 3 (`dirAt (T.len - 1) = 1`) -/

section Case1

variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}

/-- When `a` enters part `0` at step `k_a < k_b` and `b` enters part `2` at step `k_b < T.len`,
any vertex `m ∈ (T.partAt k_a).part 1 \ {b}` adjacent to `a`, `b`, and `(T.partAt T.len).special`
cannot swap at any step `r ≥ k_a` and hence remains in `(T.partAt T.len).part 1`. -/
theorem algo1_case1_m_not_moved_after {T : SwapTrace hG} (hA : IsAlgo1Trace T)
    {k_a k_b : ℕ} {a b m : V} (hkab : k_a < k_b) (hkb : k_b < T.len)
    (hsa : (T.partAt k_a).special = a) (hsb : (T.partAt k_b).special = b)
    (hda : T.dirAt k_a = 0) (hdb : T.dirAt k_b = 2)
    (hm_part : m ∈ (T.partAt k_a).part 1) (hmb : m ≠ b)
    (ham : G.Adj a m) (hbm : G.Adj b m) (hvm : G.Adj (T.partAt T.len).special m) :
    (∀ r, k_a ≤ r → r < T.len → T.targetAt r ≠ m) ∧ m ∈ (T.partAt T.len).part 1 := by
  have ha_low : G.IsLowVertex a := hsa ▸ (T.properAt k_a (hkab.le.trans hkb.le)).isLowVertex
  have hb_low : G.IsLowVertex b := hsb ▸ (T.properAt k_b hkb.le).isLowVertex
  have ha_stays : ∀ q, k_a + 1 ≤ q → q ≤ T.len → a ∈ (T.partAt q).part 0 := fun q hq1 hq2 ↦ by
    rw [← hsa, ← hda]
    exact T.special_enters_part_and_stays (hkab.trans hkb) q hq1 hq2
  have hb_stays : ∀ q, k_b + 1 ≤ q → q ≤ T.len → b ∈ (T.partAt q).part 2 := fun q hq1 hq2 ↦ by
    rw [← hsb, ← hdb]
    exact T.special_enters_part_and_stays hkb q hq1 hq2
  have hprev_kb : T.dirAt (k_b - 1) = 1 :=
    algo1_dirAt_prev_eq_one hA (Nat.lt_of_le_of_lt (Nat.zero_le _) hkab) hkb (by omega)
  have hne_prev : k_a ≠ k_b - 1 := fun h ↦ by
    rw [← h, hda] at hprev_kb
    exact absurd hprev_kb (by decide)
  have hka_lt_prev : k_a < k_b - 1 := by omega
  have hb_ka : b ∈ (T.partAt k_a).part 1 := by
    have ht : b = T.targetAt (k_b - 1) := hsb.symm.trans (special_pred T (by omega) hkb.le)
    rw [ht, ← hprev_kb]
    exact T.target_mem_part_before (by omega) hka_lt_prev.le
  have hab : G.Adj a b := hsa ▸ adj_of_mem_part_adj_clique hG (T.partAt k_a)
    (T.properAt k_a (hkab.le.trans hkb.le)) (Or.inl rfl) hm_part hb_ka
    (hsa.symm ▸ ham) hbm.symm
  have hno : ∀ r, k_a ≤ r → r < T.len → T.targetAt r ≠ m := by
    intro r hr1 hr2 heq
    have hunm_r : ¬ T.MovedAt r m := heq ▸ T.not_movedAt_target hr2
    have hm_r : m ∈ (T.partAt r).part 1 := by
      rw [T.unmoved_mem_part_iff hr2.le hunm_r r le_rfl 1,
        ← T.unmoved_mem_part_iff hr2.le hunm_r k_a hr1 1]
      exact hm_part
    have hdir_r : T.dirAt r = 1 := by
      by_contra hne
      exact Set.disjoint_left.mp ((T.partAt r).pairwise_disjoint hne)
        (heq ▸ T.targetPart r hr2) hm_r
    have hr_gt_ka : k_a < r := by
      rcases eq_or_lt_of_le hr1 with rfl | hlt
      · rw [hda] at hdir_r; exact absurd hdir_r (by decide)
      · exact hlt
    have hr1_lt : r + 1 < T.len := by
      by_contra hge
      have hreq : r + 1 = T.len := by omega
      have hsp_eq : (T.partAt T.len).special = m := by
        rw [← hreq, T.special_succ hr2, heq]
      exact G.ne_of_adj hvm hsp_eq
    have hsp_r1 : (T.partAt (r + 1)).special = m := (T.special_succ hr2).trans heq
    have hm_low : G.IsLowVertex m := heq ▸ T.targetLow r hr2
    have hr_ne_prev : r ≠ k_b - 1 := fun h ↦ by
      have ht : T.targetAt (k_b - 1) = b := (special_pred T (by omega) hkb.le).symm.trans hsb
      exact hmb (heq.symm.trans (h ▸ ht))
    rcases lt_or_gt_of_ne hr_ne_prev with hlt_prev | hgt_prev
    · have hr1_lt_kb : r + 1 < k_b := by omega
      have hdir_r1 : T.dirAt (r + 1) = 2 := by
        rcases ((isAlgo1Trace_iff T).mp hA (r + 1) (Nat.succ_pos _) hr1_lt).2
            hdir_r with ⟨_, hno0⟩ | ⟨hd2, _, _⟩
        · have hmov_a : T.MovedAt (r + 1) a :=
            hsa ▸ movedAt_special_of_lt T (by omega : k_a < r + 1) hr1_lt.le
          exact absurd hmov_a
            (hno0 a (ha_stays (r + 1) (by omega) hr1_lt.le) (hsp_r1 ▸ ham.symm) ha_low)
        · exact hd2
      have hm_kb : m ∈ (T.partAt k_b).part 2 := by
        rw [← hsp_r1, ← hdir_r1]
        exact T.special_enters_part_and_stays hr1_lt k_b (by omega) hkb.le
      have hm_mov : T.MovedAt k_b m :=
        hsp_r1 ▸ movedAt_special_of_lt T (by omega : r + 1 < k_b) hkb.le
      have ha_mov : T.MovedAt k_b a := hsa ▸ movedAt_special_of_lt T hkab hkb.le
      exact algo1_no_early_stop hA (by omega : 0 < k_b) hkb hprev_kb
        ⟨a, ha_stays k_b (by omega) hkb.le, hsb ▸ hab.symm, ha_low, ha_mov⟩
        ⟨m, hm_kb, hsb ▸ hbm, hm_low, hm_mov⟩
    · have hkb_lt_r1 : k_b < r + 1 := by omega
      have ha_mov : T.MovedAt (r + 1) a :=
        hsa ▸ movedAt_special_of_lt T (by omega : k_a < r + 1) hr1_lt.le
      have hb_mov : T.MovedAt (r + 1) b :=
        hsb ▸ movedAt_special_of_lt T hkb_lt_r1 hr1_lt.le
      exact algo1_no_early_stop hA (Nat.succ_pos _) hr1_lt hdir_r
        ⟨a, ha_stays (r + 1) (by omega) hr1_lt.le, hsp_r1 ▸ ham.symm, ha_low, ha_mov⟩
        ⟨b, hb_stays (r + 1) (by omega) hr1_lt.le, hsp_r1 ▸ hbm.symm, hb_low, hb_mov⟩
  exact ⟨hno, mem_part_at_len_of_not_moved_after T (hkab.le.trans hkb.le) hm_part hno⟩

private theorem algo1_case1_m_not_moved_after_of_gt {T : SwapTrace hG} (hA : IsAlgo1Trace T)
    {k_a k_b : ℕ} {a b m : V} (hkba : k_b < k_a) (hka : k_a < T.len)
    (hsa : (T.partAt k_a).special = a) (hsb : (T.partAt k_b).special = b)
    (hda : T.dirAt k_a = 0) (hdb : T.dirAt k_b = 2)
    (hm_part : m ∈ (T.partAt k_b).part 1) (hma : m ≠ a)
    (ham : G.Adj a m) (hbm : G.Adj b m) (hvm : G.Adj (T.partAt T.len).special m) :
    (∀ r, k_b ≤ r → r < T.len → T.targetAt r ≠ m) ∧ m ∈ (T.partAt T.len).part 1 := by
  have ha_low : G.IsLowVertex a := hsa ▸ (T.properAt k_a hka.le).isLowVertex
  have hb_low : G.IsLowVertex b := hsb ▸ (T.properAt k_b (hkba.le.trans hka.le)).isLowVertex
  have ha_stays : ∀ q, k_a + 1 ≤ q → q ≤ T.len → a ∈ (T.partAt q).part 0 := fun q hq1 hq2 ↦ by
    rw [← hsa, ← hda]
    exact T.special_enters_part_and_stays hka q hq1 hq2
  have hb_stays : ∀ q, k_b + 1 ≤ q → q ≤ T.len → b ∈ (T.partAt q).part 2 := fun q hq1 hq2 ↦ by
    rw [← hsb, ← hdb]
    exact T.special_enters_part_and_stays (hkba.trans hka) q hq1 hq2
  have hprev_ka : T.dirAt (k_a - 1) = 1 :=
    algo1_dirAt_prev_eq_one hA (Nat.lt_of_le_of_lt (Nat.zero_le _) hkba) hka (by omega)
  have hne_prev : k_b ≠ k_a - 1 := fun h ↦ by
    rw [← h, hdb] at hprev_ka
    exact absurd hprev_ka (by decide)
  have hkb_lt_prev : k_b < k_a - 1 := by omega
  have ha_kb : a ∈ (T.partAt k_b).part 1 := by
    have ht : a = T.targetAt (k_a - 1) := hsa.symm.trans (special_pred T (by omega) hka.le)
    rw [ht, ← hprev_ka]
    exact T.target_mem_part_before (by omega) hkb_lt_prev.le
  have hba : G.Adj b a := hsb ▸ adj_of_mem_part_adj_clique hG (T.partAt k_b)
    (T.properAt k_b (hkba.le.trans hka.le)) (Or.inl rfl) hm_part ha_kb
    (hsb.symm ▸ hbm) ham.symm
  have hno : ∀ r, k_b ≤ r → r < T.len → T.targetAt r ≠ m := by
    intro r hr1 hr2 heq
    have hunm_r : ¬ T.MovedAt r m := heq ▸ T.not_movedAt_target hr2
    have hm_r : m ∈ (T.partAt r).part 1 := by
      rw [T.unmoved_mem_part_iff hr2.le hunm_r r le_rfl 1,
        ← T.unmoved_mem_part_iff hr2.le hunm_r k_b hr1 1]
      exact hm_part
    have hdir_r : T.dirAt r = 1 := by
      by_contra hne
      exact Set.disjoint_left.mp ((T.partAt r).pairwise_disjoint hne)
        (heq ▸ T.targetPart r hr2) hm_r
    have hr_gt_kb : k_b < r := by
      rcases eq_or_lt_of_le hr1 with rfl | hlt
      · rw [hdb] at hdir_r; exact absurd hdir_r (by decide)
      · exact hlt
    have hr1_lt : r + 1 < T.len := by
      by_contra hge
      have hreq : r + 1 = T.len := by omega
      have hsp_eq : (T.partAt T.len).special = m := by
        rw [← hreq, T.special_succ hr2, heq]
      exact G.ne_of_adj hvm hsp_eq
    have hsp_r1 : (T.partAt (r + 1)).special = m := (T.special_succ hr2).trans heq
    have hm_low : G.IsLowVertex m := heq ▸ T.targetLow r hr2
    have hr_ne_prev : r ≠ k_a - 1 := fun h ↦ by
      have ht : T.targetAt (k_a - 1) = a := (special_pred T (by omega) hka.le).symm.trans hsa
      exact hma (heq.symm.trans (h ▸ ht))
    rcases lt_or_gt_of_ne hr_ne_prev with hlt_prev | hgt_prev
    · have hr1_lt_ka : r + 1 < k_a := by omega
      have hdir_r1 : T.dirAt (r + 1) = 0 := by
        rcases ((isAlgo1Trace_iff T).mp hA (r + 1) (Nat.succ_pos _) hr1_lt).2
            hdir_r with ⟨hd0, _⟩ | ⟨_, _, hno2⟩
        · exact hd0
        · have hmov_b : T.MovedAt (r + 1) b :=
            hsb ▸ movedAt_special_of_lt T (Nat.lt_succ_of_lt hr_gt_kb) hr1_lt.le
          exact absurd hmov_b
            (hno2 b (hb_stays (r + 1) (by omega) hr1_lt.le) (hsp_r1 ▸ hbm.symm) hb_low)
      have hm_ka : m ∈ (T.partAt k_a).part 0 := by
        rw [← hsp_r1, ← hdir_r1]
        exact T.special_enters_part_and_stays hr1_lt k_a (by omega) hka.le
      have hm_mov : T.MovedAt k_a m :=
        hsp_r1 ▸ movedAt_special_of_lt T hr1_lt_ka hka.le
      have hb_mov : T.MovedAt k_a b := hsb ▸ movedAt_special_of_lt T hkba hka.le
      exact algo1_no_early_stop hA (by omega : 0 < k_a) hka hprev_ka
        ⟨m, hm_ka, hsa ▸ ham, hm_low, hm_mov⟩
        ⟨b, hb_stays k_a (by omega) hka.le, hsa ▸ hba.symm, hb_low, hb_mov⟩
    · have hka_lt_r1 : k_a < r + 1 := by omega
      have ha_mov : T.MovedAt (r + 1) a :=
        hsa ▸ movedAt_special_of_lt T hka_lt_r1 hr1_lt.le
      have hb_mov : T.MovedAt (r + 1) b :=
        hsb ▸ movedAt_special_of_lt T (by omega : k_b < r + 1) hr1_lt.le
      exact algo1_no_early_stop hA (Nat.succ_pos _) hr1_lt hdir_r
        ⟨a, ha_stays (r + 1) (by omega) hr1_lt.le, hsp_r1 ▸ ham.symm, ha_low, ha_mov⟩
        ⟨b, hb_stays (r + 1) (by omega) hr1_lt.le, hsp_r1 ▸ hbm.symm, hb_low, hb_mov⟩
  exact ⟨hno, mem_part_at_len_of_not_moved_after T (hkba.le.trans hka.le) hm_part hno⟩

/-- If `(T.partAt k).special` (`0 < k < T.len`) entered from part `1` at step `k - 1`, the final
step `T.len - 1` also swaps into part `1`, and `G.Adj (T.partAt T.len).special`
`(T.partAt k).special`, then `(T.partAt (k - 1)).special` remains in `(T.partAt T.len).part 1`,
is low, and is adjacent to `(T.partAt T.len).special`. -/
theorem algo1_case1_adj_special_prev {T : SwapTrace hG} {k : ℕ} (hk0 : 0 < k) (hk : k < T.len)
    (hprev : T.dirAt (k - 1) = 1) (hlast : T.dirAt (T.len - 1) = 1)
    (hadj : G.Adj (T.partAt T.len).special (T.partAt k).special) :
    (T.partAt (k - 1)).special ∈ (T.partAt T.len).part 1 ∧
      G.Adj (T.partAt T.len).special (T.partAt (k - 1)).special ∧
      G.IsLowVertex (T.partAt (k - 1)).special := by
  let w := (T.partAt (k - 1)).special
  let v_i := (T.partAt T.len).special
  have hlen : 0 < T.len := hk0.trans hk
  have hw_len : w ∈ (T.partAt T.len).part 1 := by
    rw [← hprev]
    exact T.special_enters_part_and_stays (by omega) T.len (by omega) le_rfl
  have hw_k : w ∈ (T.partAt k).part 1 := by
    rw [← hprev]
    exact T.special_enters_part_and_stays (by omega) k (by omega) hk.le
  have hw_low : G.IsLowVertex w := (T.properAt (k - 1) (by omega)).isLowVertex
  have hv_target : v_i = T.targetAt (T.len - 1) := special_pred T hlen le_rfl
  have hv_k : v_i ∈ (T.partAt k).part 1 := by
    rw [hv_target, ← hlast]
    exact T.target_mem_part_before (by omega) (by omega : k ≤ T.len - 1)
  have hne : w ≠ v_i := (T.partAt T.len).ne_special_of_mem_part hw_len
  have hkw : G.Adj (T.partAt k).special w := by
    have hsp : (T.partAt k).special = T.targetAt (k - 1) := special_pred T hk0 hk.le
    rw [hsp]
    exact (T.targetAdj (k - 1) (by omega)).symm
  have hkv : G.Adj (T.partAt k).special v_i := hadj.symm
  have hadj_vw : G.Adj v_i w :=
    (adj_of_mem_cliquePart hG (T.partAt k) (T.properAt k hk.le) t233_one
      hw_k hv_k hne hkw hkv).symm
  exact ⟨hw_len, hadj_vw, hw_low⟩

/-- If an Algorithm 1 swap trace `T` terminates with `T.dirAt (T.len - 1) = 1`, then
`SimpleGraph.k3JoinE6 ⊑ G`. -/
theorem theorem_fullstrong_case1 {T : SwapTrace hG} (hA : IsAlgo1Trace T) (hstop : Algo1Stops T)
    (hlast : T.dirAt (T.len - 1) = 1) :
    SimpleGraph.k3JoinE6 ⊑ G := by
  let P_f := T.partAt T.len
  let v_i := P_f.special
  have hP_f : P_f.IsProper := T.properAt T.len le_rfl
  obtain ⟨hlen, _, hst1⟩ := (algo1Stops_iff T).mp hstop
  obtain ⟨⟨a, ha_p, ha_adj, ha_low, ha_mov⟩, ⟨b, hb_p, hb_adj, hb_low, hb_mov⟩⟩ := hst1 hlast
  obtain ⟨k_a, hka_lt, hsa, hda, _, _, ha_stays⟩ :=
    T.exists_special_when_entered_part le_rfl ha_p ha_mov
  obtain ⟨k_b, hkb_lt, hsb, hdb, _, _, hb_stays⟩ :=
    T.exists_special_when_entered_part le_rfl hb_p hb_mov
  have hkab_ne : k_a ≠ k_b := fun h ↦ by
    rw [h, hdb] at hda
    exact absurd hda (by decide)
  have hv_target : v_i = T.targetAt (T.len - 1) := special_pred T hlen le_rfl
  obtain ⟨u1, hu1_p, hu1a, hvu1⟩ := exists_other_cycle_neighbor hG P_f hP_f ha_p ha_adj
  obtain ⟨u3, u4, hu3_p, hu4_p, hnodup_z, hvu3, hvu4⟩ :=
    exists_other_two_clique_neighbors hG P_f hP_f t233_two hb_p hb_adj
  rcases lt_or_gt_of_ne hkab_ne with hkab | hkba
  · have hkb0 : 0 < k_b := Nat.lt_of_le_of_lt (Nat.zero_le _) hkab
    have hprev_kb : T.dirAt (k_b - 1) = 1 :=
      algo1_dirAt_prev_eq_one hA hkb0 hkb_lt (by omega)
    have hka_lt_prev : k_a < k_b - 1 := by
      have hne : k_a ≠ k_b - 1 := fun h ↦ by
        rw [← h, hda] at hprev_kb
        exact absurd hprev_kb (by decide)
      omega
    obtain ⟨hb'_p, hvb', hb'_low⟩ :=
      algo1_case1_adj_special_prev hkb0 hkb_lt hprev_kb hlast (hsb ▸ hb_adj)
    have hv_ka : v_i ∈ (T.partAt k_a).part 1 := by
      rw [hv_target, ← hlast]
      exact T.target_mem_part_before (by omega) (by omega : k_a ≤ T.len - 1)
    have hb_ka : b ∈ (T.partAt k_a).part 1 := by
      have ht : b = T.targetAt (k_b - 1) := hsb.symm.trans (special_pred T hkb0 hkb_lt.le)
      rw [ht, ← hprev_kb]
      exact T.target_mem_part_before (by omega) hka_lt_prev.le
    have hvb_adj : G.Adj v_i b := hb_adj
    have hab_adj : G.Adj a b := hsa ▸ adj_of_mem_part_adj_clique hG (T.partAt k_a)
      (T.properAt k_a hka_lt.le) (Or.inl rfl) hv_ka hb_ka (hsa.symm ▸ ha_adj.symm) hvb_adj
    obtain ⟨m, hm_ka, hnodup_m, ham, hvm, hbm⟩ := exists_third_clique_neighbor hG (T.partAt k_a)
      (T.properAt k_a hka_lt.le) t233_one hv_ka hb_ka (hsa.symm ▸ ha_adj.symm)
      (hsa.symm ▸ hab_adj) hvb_adj.ne
    have hmb : m ≠ b := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hnodup_m
      exact Ne.symm hnodup_m.2
    obtain ⟨hno_m, hm_pf⟩ := algo1_case1_m_not_moved_after hA hkab hkb_lt hsa hsb hda hdb
      hm_ka hmb (hsa ▸ ham) hbm hvm
    have hmb' : m ≠ (T.partAt (k_b - 1)).special := fun heq ↦ by
      have ht : (T.partAt (k_b - 1)).special = T.targetAt (k_b - 2) :=
        special_pred T (by omega) (by omega)
      exact hno_m (k_b - 2) (by omega) (by omega) (ht.symm.trans heq.symm)
    obtain ⟨u2, hu2_p, hnodup_y, hvu2, _, _⟩ := exists_third_clique_neighbor hG P_f hP_f t233_one
      hb'_p hm_pf hvb' hvm hmb'.symm
    exact copy_k3JoinE6_of_parts hG P_f hP_f ha_p hu1_p hu1a.symm ha_adj hvu1 ha_low
      hb'_p hm_pf hu2_p hnodup_y hvb' hvm hvu2 hb'_low
      hb_p hu3_p hu4_p hnodup_z hb_adj hvu3 hvu4 hb_low
      (hsa ▸ ham) hab_adj.symm (Or.inl hbm)
  · have hka0 : 0 < k_a := Nat.lt_of_le_of_lt (Nat.zero_le _) hkba
    have hprev_ka : T.dirAt (k_a - 1) = 1 :=
      algo1_dirAt_prev_eq_one hA hka0 hka_lt (by omega)
    have hkb_lt_prev : k_b < k_a - 1 := by
      have hne : k_b ≠ k_a - 1 := fun h ↦ by
        rw [← h, hdb] at hprev_ka
        exact absurd hprev_ka (by decide)
      omega
    obtain ⟨ha'_p, hva', ha'_low⟩ :=
      algo1_case1_adj_special_prev hka0 hka_lt hprev_ka hlast (hsa ▸ ha_adj)
    have hv_kb : v_i ∈ (T.partAt k_b).part 1 := by
      rw [hv_target, ← hlast]
      exact T.target_mem_part_before (by omega) (by omega : k_b ≤ T.len - 1)
    have ha_kb : a ∈ (T.partAt k_b).part 1 := by
      have ht : a = T.targetAt (k_a - 1) := hsa.symm.trans (special_pred T hka0 hka_lt.le)
      rw [ht, ← hprev_ka]
      exact T.target_mem_part_before (by omega) hkb_lt_prev.le
    have hva_adj : G.Adj v_i a := ha_adj
    have hba_adj : G.Adj b a := hsb ▸ adj_of_mem_part_adj_clique hG (T.partAt k_b)
      (T.properAt k_b hkb_lt.le) (Or.inl rfl) hv_kb ha_kb (hsb.symm ▸ hb_adj.symm) hva_adj
    obtain ⟨m, hm_kb, hnodup_m, hbm, hvm, ham⟩ := exists_third_clique_neighbor hG (T.partAt k_b)
      (T.properAt k_b hkb_lt.le) t233_one hv_kb ha_kb (hsb.symm ▸ hb_adj.symm)
      (hsb.symm ▸ hba_adj) hva_adj.ne
    have hma : m ≠ a := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hnodup_m
      exact Ne.symm hnodup_m.2
    obtain ⟨hno_m, hm_pf⟩ := algo1_case1_m_not_moved_after_of_gt hA hkba hka_lt hsa hsb hda hdb
      hm_kb hma ham (hsb ▸ hbm) hvm
    have hma' : m ≠ (T.partAt (k_a - 1)).special := fun heq ↦ by
      have ht : (T.partAt (k_a - 1)).special = T.targetAt (k_a - 2) :=
        special_pred T (by omega) (by omega)
      exact hno_m (k_a - 2) (by omega) (by omega) (ht.symm.trans heq.symm)
    obtain ⟨u2, hu2_p, hnodup_y, hvu2, _, _⟩ := exists_third_clique_neighbor hG P_f hP_f t233_one
      ha'_p hm_pf hva' hvm hma'.symm
    exact copy_k3JoinE6_of_parts hG P_f hP_f ha_p hu1_p hu1a.symm ha_adj hvu1 ha_low
      ha'_p hm_pf hu2_p hnodup_y hva' hvm hvu2 ha'_low
      hb_p hu3_p hu4_p hnodup_z hb_adj hvu3 hvu4 hb_low
      ham hba_adj (Or.inl (hsb ▸ hbm))

end Case1

/-! ### 4. Case 2 of Theorem 3 (`dirAt (T.len - 1) ≠ 1`) -/

section Case2

section Case2Helpers

variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}

/-- Given two steps `s_a' < s_b' < T.len` where `a' = (T.partAt s_a').special` and
`b' = (T.partAt s_b').special` swap into part `1` with `a = T.targetAt s_a'` and
`b = T.targetAt s_b'` and both `a', b'` are neighbors of `(T.partAt T.len).special` in
`(T.partAt T.len).part 1`, we have `s_a' + 1 < s_b'` and `{a, a', b, b'}` induces a clique
except possibly for the edge `a b'`. -/
theorem algo1_case2_clique_ab {T : SwapTrace hG} (hA : IsAlgo1Trace T)
    {s_a' s_b' : ℕ} (hsab : s_a' < s_b') (hsb : s_b' < T.len)
    (hda : T.dirAt s_a' = 1) (hdb : T.dirAt s_b' = 1)
    (ha'_mem : (T.partAt s_a').special ∈ (T.partAt T.len).part 1)
    (hb'_mem : (T.partAt s_b').special ∈ (T.partAt T.len).part 1)
    (ha'_adj : G.Adj (T.partAt T.len).special (T.partAt s_a').special)
    (hb'_adj : G.Adj (T.partAt T.len).special (T.partAt s_b').special) :
    s_a' + 1 < s_b' ∧
      G.Adj (T.partAt s_a').special (T.targetAt s_a') ∧
      G.Adj (T.partAt s_b').special (T.targetAt s_b') ∧
      G.Adj (T.partAt s_a').special (T.partAt s_b').special ∧
      G.Adj (T.partAt s_a').special (T.targetAt s_b') ∧
      G.Adj (T.targetAt s_a') (T.targetAt s_b') := by
  let a' := (T.partAt s_a').special
  let b' := (T.partAt s_b').special
  let a := T.targetAt s_a'
  let b := T.targetAt s_b'
  have hsa : s_a' < T.len := hsab.trans hsb
  have hsab1 : s_a' + 1 < s_b' := by
    have hne : s_a' + 1 ≠ s_b' := fun heq ↦ by
      rcases ((isAlgo1Trace_iff T).mp hA s_b' (by omega) hsb).2
          (by rw [← heq]; simpa using hda) with ⟨hd, _⟩ | ⟨hd, _⟩
      · rw [hdb] at hd; exact absurd hd (by decide)
      · rw [hdb] at hd; exact absurd hd (by decide)
    omega
  have ha'a : G.Adj a' a := T.targetAdj s_a' hsa
  have hb'b : G.Adj b' b := T.targetAdj s_b' hsb
  have ha'ne_b' : a' ≠ b' := fun h ↦ by
    have := T.special_inj hsa.le hsb.le h
    omega
  have ha'b' : G.Adj a' b' := adj_of_mem_cliquePart hG (T.partAt T.len) (T.properAt T.len le_rfl)
    t233_one ha'_mem hb'_mem ha'ne_b' ha'_adj hb'_adj
  have ha'_sb : a' ∈ (T.partAt s_b').part 1 := by
    rw [← hda]
    exact T.special_enters_part_and_stays hsa s_b' hsab hsb.le
  have ha'ne_b : a' ≠ b := fun h ↦ by
    have hmov : T.MovedAt s_b' a' := movedAt_special_of_lt T hsab hsb.le
    rw [h] at hmov
    exact T.not_movedAt_target hsb hmov
  have hb_sb' : b ∈ (T.partAt s_b').part 1 := hdb ▸ T.targetPart s_b' hsb
  have ha'b : G.Adj a' b := adj_of_mem_cliquePart hG (T.partAt s_b') (T.properAt s_b' hsb.le)
    t233_one ha'_sb hb_sb' ha'ne_b ha'b'.symm hb'b
  have hb_sa : b ∈ (T.partAt s_a').part 1 := by
    rw [← hdb]
    exact T.target_mem_part_before hsb hsab.le
  have ha_sa : a ∈ (T.partAt s_a').part 1 := hda ▸ T.targetPart s_a' hsa
  have hane_b : a ≠ b := T.fresh_lt s_a' s_b' hsab hsb
  have hab : G.Adj a b := adj_of_mem_cliquePart hG (T.partAt s_a') (T.properAt s_a' hsa.le)
    t233_one ha_sa hb_sa hane_b ha'a ha'b
  exact ⟨hsab1, ha'a, hb'b, ha'b', ha'b, hab⟩

/-- After `a = T.targetAt s_a'` swaps out of part `1`, Algorithm 1 swaps it into part `0`
(`T.dirAt (s_a' + 1) = 0`), and after `b = T.targetAt s_b'` swaps out of part `1`, Algorithm 1
swaps it into part `2` (`T.dirAt (s_b' + 1) = 2`). -/
theorem algo1_case2_dirs {T : SwapTrace hG} (hA : IsAlgo1Trace T)
    (hlast : T.dirAt (T.len - 1) ≠ 1) {s_a' s_b' : ℕ} (hsab1 : s_a' + 1 < s_b')
    (hsb : s_b' < T.len) (hda : T.dirAt s_a' = 1) (hdb : T.dirAt s_b' = 1)
    (hab : G.Adj (T.targetAt s_a') (T.targetAt s_b')) :
    T.dirAt (s_a' + 1) = 0 ∧ T.dirAt (s_b' + 1) = 2 := by
  let a := T.targetAt s_a'
  let b := T.targetAt s_b'
  have hsa : s_a' < T.len := by omega
  have hsa1_lt : s_a' + 1 < T.len := by
    have hne : s_a' ≠ T.len - 1 := fun h ↦ hlast (h ▸ hda)
    omega
  have hsb1_lt : s_b' + 1 < T.len := by
    have hne : s_b' ≠ T.len - 1 := fun h ↦ hlast (h ▸ hdb)
    omega
  have ha_sp : (T.partAt (s_a' + 1)).special = a := T.special_succ hsa
  have hb_sp : (T.partAt (s_b' + 1)).special = b := T.special_succ hsb
  have ha_low : G.IsLowVertex a := T.targetLow s_a' hsa
  have hb_low : G.IsLowVertex b := T.targetLow s_b' hsb
  have hda1 : T.dirAt (s_a' + 1) = 0 := by
    rcases ((isAlgo1Trace_iff T).mp hA (s_a' + 1) (Nat.succ_pos _) hsa1_lt).2
        (by simpa using hda) with ⟨hd0, _⟩ | ⟨hd2, ⟨c, hc_p, hc_adj, hc_low, hc_mov⟩, _⟩
    · exact hd0
    · obtain ⟨k_c, hkc_lt, hsc, hdc, _, _, hc_stays⟩ :=
        T.exists_special_when_entered_part hsa1_lt.le hc_p hc_mov
      have hkc_lt_sa : k_c < s_a' := by
        have hne : k_c ≠ s_a' := fun h ↦ by
          rw [h, hda] at hdc
          exact absurd hdc (by decide)
        omega
      have ha_kc : a ∈ (T.partAt k_c).part 1 := by
        rw [← hda]
        exact T.target_mem_part_before hsa hkc_lt_sa.le
      have hb_kc : b ∈ (T.partAt k_c).part 1 := by
        rw [← hdb]
        exact T.target_mem_part_before hsb (hkc_lt_sa.le.trans (by omega : s_a' ≤ s_b'))
      have hca_eq : G.Adj c a := by
        rw [← ha_sp]
        exact hc_adj.symm
      have hca : G.Adj (T.partAt k_c).special a := hsc.symm ▸ hca_eq
      have hcb : G.Adj c b := hsc ▸ adj_of_mem_part_adj_clique hG (T.partAt k_c)
        (T.properAt k_c (hkc_lt.le.trans hsa1_lt.le)) (Or.inl rfl) ha_kc hb_kc hca hab
      have hc_sb : c ∈ (T.partAt (s_b' + 1)).part 0 := by
        rw [← hsc, ← hdc]
        exact T.special_enters_part_and_stays (hkc_lt.trans hsa1_lt) (s_b' + 1)
          (by omega) hsb1_lt.le
      have ha_sb : a ∈ (T.partAt (s_b' + 1)).part 2 := by
        rw [← ha_sp, ← hd2]
        exact T.special_enters_part_and_stays hsa1_lt (s_b' + 1) (by omega) hsb1_lt.le
      have hc_mov_sb : T.MovedAt (s_b' + 1) c :=
        hsc ▸ movedAt_special_of_lt T (by omega : k_c < s_b' + 1) hsb1_lt.le
      have ha_mov_sb : T.MovedAt (s_b' + 1) a :=
        ha_sp ▸ movedAt_special_of_lt T (by omega : s_a' + 1 < s_b' + 1) hsb1_lt.le
      exact False.elim (algo1_no_early_stop hA (Nat.succ_pos _) hsb1_lt (by simpa using hdb)
        ⟨c, hc_sb, hb_sp ▸ hcb.symm, hc_low, hc_mov_sb⟩
        ⟨a, ha_sb, hb_sp ▸ hab.symm, ha_low, ha_mov_sb⟩)
  have hdb1 : T.dirAt (s_b' + 1) = 2 := by
    have ha_sb : a ∈ (T.partAt (s_b' + 1)).part 0 := by
      rw [← ha_sp, ← hda1]
      exact T.special_enters_part_and_stays hsa1_lt (s_b' + 1) (by omega) hsb1_lt.le
    have ha_mov_sb : T.MovedAt (s_b' + 1) a :=
      ha_sp ▸ movedAt_special_of_lt T (by omega : s_a' + 1 < s_b' + 1) hsb1_lt.le
    rcases ((isAlgo1Trace_iff T).mp hA (s_b' + 1) (Nat.succ_pos _) hsb1_lt).2
        (by simpa using hdb) with ⟨_, hno0⟩ | ⟨hd2, _, _⟩
    · exact absurd ha_mov_sb (hno0 a ha_sb (hb_sp ▸ hab.symm) ha_low)
    · exact hd2
  exact ⟨hda1, hdb1⟩

/-- Under the minimal-choice conditions at step `s_b'`, the fourth vertex `m` of
`(T.partAt s_b').partCompSet 1 = {b', a', b, m}` never moves (`¬ T.MovedAt T.len m`),
satisfies `G.Adj m a`, and remains in `(T.partAt T.len).part 1`. -/
theorem algo1_case2_m_never_moves {T : SwapTrace hG} (hA : IsAlgo1Trace T)
    (hlast : T.dirAt (T.len - 1) ≠ 1) {s_a' s_b' : ℕ} (hsab1 : s_a' + 1 < s_b')
    (hsb : s_b' < T.len) (hda : T.dirAt s_a' = 1) (hdb : T.dirAt s_b' = 1)
    (ha'_mem : (T.partAt s_a').special ∈ (T.partAt T.len).part 1)
    (ha'_adj : G.Adj (T.partAt T.len).special (T.partAt s_a').special)
    (ha'b : G.Adj (T.partAt s_a').special (T.targetAt s_b'))
    (hda1 : T.dirAt (s_a' + 1) = 0) (hdb1 : T.dirAt (s_b' + 1) = 2)
    (hmin : ∀ s, s < s_b' → s ≠ s_a' → T.dirAt s = 1 →
      (T.partAt s).special ∈ (T.partAt T.len).part 1 →
      G.Adj (T.partAt T.len).special (T.partAt s).special →
      ¬ G.IsLowVertex (T.partAt s).special) :
    let a' := (T.partAt s_a').special
    let b' := (T.partAt s_b').special
    let a := T.targetAt s_a'
    let b := T.targetAt s_b'
    ∃ m : V,
      m ∈ (T.partAt T.len).part 1 ∧
      ¬ T.MovedAt T.len m ∧
      G.Adj b' m ∧ G.Adj a' m ∧ G.Adj b m ∧ G.Adj m a ∧
      m ≠ (T.partAt T.len).special ∧ m ≠ a' ∧ m ≠ b' := by
  let a' := (T.partAt s_a').special
  let b' := (T.partAt s_b').special
  let a := T.targetAt s_a'
  let b := T.targetAt s_b'
  have hsa : s_a' < T.len := by omega
  have hsa1_lt : s_a' + 1 < T.len := by
    have hne : s_a' ≠ T.len - 1 := fun h ↦ hlast (h ▸ hda)
    omega
  have hsb1_lt : s_b' + 1 < T.len := by
    have hne : s_b' ≠ T.len - 1 := fun h ↦ hlast (h ▸ hdb)
    omega
  have ha'_sb : a' ∈ (T.partAt s_b').part 1 := by
    rw [← hda]
    exact T.special_enters_part_and_stays hsa s_b' (by omega) hsb.le
  have hb_sb : b ∈ (T.partAt s_b').part 1 := hdb ▸ T.targetPart s_b' hsb
  have ha'ne_b : a' ≠ b := fun h ↦ by
    have hmov : T.MovedAt s_b' a' := movedAt_special_of_lt T (by omega : s_a' < s_b') hsb.le
    rw [h] at hmov
    exact T.not_movedAt_target hsb hmov
  have hb'b : G.Adj b' b := T.targetAdj s_b' hsb
  have hb'a' : G.Adj b' a' :=
    adj_of_mem_part_adj_clique hG (T.partAt s_b') (T.properAt s_b' hsb.le)
      (Or.inl rfl) hb_sb ha'_sb hb'b ha'b.symm
  obtain ⟨m, hm_sb, hnodup_m, hb'm, ha'm, hbm⟩ := exists_third_clique_neighbor hG (T.partAt s_b')
    (T.properAt s_b' hsb.le) t233_one ha'_sb hb_sb hb'a' hb'b ha'ne_b
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnodup_m
  rcases hnodup_m with ⟨⟨_, hma'_ne⟩, hmb_ne⟩
  have hmb'_ne : m ≠ b' := (T.partAt s_b').ne_special_of_mem_part hm_sb
  have hunm_sb : ¬ T.MovedAt s_b' m := by
    intro hmov
    obtain ⟨k_m, hkm_lt, hsm, hdm, _, _, hm_stays⟩ :=
      T.exists_special_when_entered_part hsb.le hm_sb hmov
    have hm_len : m ∈ (T.partAt T.len).part 1 := by
      rw [← hsm, ← hdm]
      exact T.special_enters_part_and_stays (hkm_lt.trans hsb) T.len (by omega) le_rfl
    have hvm : G.Adj (T.partAt T.len).special m :=
      adj_of_mem_part_adj_clique hG (T.partAt T.len) (T.properAt T.len le_rfl)
        (Or.inl rfl) ha'_mem hm_len ha'_adj ha'm
    have hkm_ne : k_m ≠ s_a' := fun h ↦ hma'_ne (by rw [← hsm, h])
    have hm_low : G.IsLowVertex m := hsm ▸ (T.properAt k_m (hkm_lt.le.trans hsb.le)).isLowVertex
    exact hmin k_m hkm_lt hkm_ne hdm (hsm.symm ▸ hm_len) (hsm.symm ▸ hvm) (hsm.symm ▸ hm_low)
  have hm_sa : m ∈ (T.partAt s_a').part 1 := by
    rw [T.unmoved_mem_part_iff hsb.le hunm_sb s_a' (by omega) 1,
      ← T.unmoved_mem_part_iff hsb.le hunm_sb s_b' le_rfl 1]
    exact hm_sb
  have hma_ne : m ≠ a := fun h ↦
    hunm_sb (h ▸ T.movedAt_target (by omega : s_a' < s_b'))
  have ha'a : G.Adj a' a := T.targetAdj s_a' hsa
  have hma : G.Adj m a :=
    adj_of_mem_cliquePart hG (T.partAt s_a') (T.properAt s_a' hsa.le)
      t233_one hm_sa (hda ▸ T.targetPart s_a' hsa) hma_ne ha'm ha'a
  have ha_sp : (T.partAt (s_a' + 1)).special = a := T.special_succ hsa
  have hb_sp : (T.partAt (s_b' + 1)).special = b := T.special_succ hsb
  have hno_after : ∀ r, s_b' ≤ r → r < T.len → T.targetAt r ≠ m := by
    intro r hr1 hr2 heq
    have hunm_r : ¬ T.MovedAt r m := heq ▸ T.not_movedAt_target hr2
    have hm_r : m ∈ (T.partAt r).part 1 := by
      rw [T.unmoved_mem_part_iff hr2.le hunm_r r le_rfl 1,
        ← T.unmoved_mem_part_iff hr2.le hunm_r s_b' hr1 1]
      exact hm_sb
    have hdir_r : T.dirAt r = 1 := by
      by_contra hne
      exact Set.disjoint_left.mp ((T.partAt r).pairwise_disjoint hne)
        (heq ▸ T.targetPart r hr2) hm_r
    have hr_gt_sb : s_b' < r := by
      rcases eq_or_lt_of_le hr1 with rfl | hlt
      · exact absurd heq hmb_ne
      · exact hlt
    have hr1_lt : r + 1 < T.len := by
      by_contra hge
      have hreq : r = T.len - 1 := by omega
      exact hlast (hreq ▸ hdir_r)
    have hsp_r1 : (T.partAt (r + 1)).special = m := (T.special_succ hr2).trans heq
    have ha_r1 : a ∈ (T.partAt (r + 1)).part 0 := by
      rw [← ha_sp, ← hda1]
      exact T.special_enters_part_and_stays hsa1_lt (r + 1) (by omega) hr1_lt.le
    have hb_r1 : b ∈ (T.partAt (r + 1)).part 2 := by
      rw [← hb_sp, ← hdb1]
      exact T.special_enters_part_and_stays hsb1_lt (r + 1) (by omega) hr1_lt.le
    have ha_mov : T.MovedAt (r + 1) a :=
      ha_sp ▸ movedAt_special_of_lt T (by omega : s_a' + 1 < r + 1) hr1_lt.le
    have hb_mov : T.MovedAt (r + 1) b :=
      hb_sp ▸ movedAt_special_of_lt T (by omega : s_b' + 1 < r + 1) hr1_lt.le
    exact algo1_no_early_stop hA (Nat.succ_pos _) hr1_lt (by simpa using hdir_r)
      ⟨a, ha_r1, hsp_r1 ▸ hma, T.targetLow s_a' hsa, ha_mov⟩
      ⟨b, hb_r1, hsp_r1 ▸ hbm.symm, T.targetLow s_b' hsb, hb_mov⟩
  have hne0 : m ≠ (T.partAt 0).special := by
    rcases eq_or_ne s_b' 0 with hsb0 | hsb0
    · exact (T.partAt 0).ne_special_of_mem_part (hsb0 ▸ hm_sb)
    · exact fun h ↦ hunm_sb
        ((movedAt_iff_spec T s_b' m).mpr ⟨Nat.pos_of_ne_zero hsb0, Or.inl h⟩)
  have hunm_len : ¬ T.MovedAt T.len m := by
    rintro ⟨_, h0 | ⟨r, hr, rfl⟩⟩
    · exact hne0 h0
    · by_cases hrsb : r < s_b'
      · exact hunm_sb ((movedAt_iff_spec T s_b' _).mpr ⟨by omega, Or.inr ⟨r, hrsb, rfl⟩⟩)
      · exact hno_after r (by omega) hr rfl
  have hm_len : m ∈ (T.partAt T.len).part 1 :=
    mem_part_at_len_of_not_moved_after T hsb.le hm_sb hno_after
  exact ⟨m, hm_len, hunm_len, hb'm, ha'm, hbm, hma,
    (T.partAt T.len).ne_special_of_mem_part hm_len, Ne.symm hma'_ne, hmb'_ne⟩

end Case2Helpers

/-- If an Algorithm 1 swap trace `T` terminates with `T.dirAt (T.len - 1) ≠ 1`, then under
`¬ ContainsR4 G`, `¬ ContainsR5 G`, `¬ ContainsR8 G`, and `¬ ContainsR9 G`, we have
`SimpleGraph.k3JoinE6 ⊑ G`. -/
theorem theorem_fullstrong_case2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.IsVertexCritical 9}
    (hΔ : G.maxDegree = 9) (hnotR4 : ¬ ContainsR4 G) (hnotR5 : ¬ ContainsR5 G)
    (hnotR8 : ¬ ContainsR8 G) (hnotR9 : ¬ ContainsR9 G)
    {T : SwapTrace hG} (hA : IsAlgo1Trace T) (hstop : Algo1Stops T)
    (hlast : T.dirAt (T.len - 1) ≠ 1) :
    SimpleGraph.k3JoinE6 ⊑ G := by
  classical
  let P_f := T.partAt T.len
  let v_i := P_f.special
  have hP_f : P_f.IsProper := T.properAt T.len le_rfl
  obtain ⟨hlen, hst0, _⟩ := (algo1Stops_iff T).mp hstop
  have hall_mov := hst0 hlast
  let j_prev := T.dirAt (T.len - 1)
  let w_prev := (T.partAt (T.len - 1)).special
  have hw_prev_p : w_prev ∈ P_f.part j_prev :=
    T.special_enters_part_and_stays (by omega) T.len (by rw [Nat.sub_add_cancel hlen]) le_rfl
  have hw_prev_adj : G.Adj v_i w_prev := by
    have hv_eq : v_i = T.targetAt (T.len - 1) := special_pred T hlen le_rfl
    rw [hv_eq]
    exact (T.targetAdj (T.len - 1) (by omega)).symm
  have hw_prev_low : G.IsLowVertex w_prev := (T.properAt (T.len - 1) (by omega)).isLowVertex
  obtain ⟨y₁, y₂, hy12, hy1_p, hy2_p, hy1_adj, hy2_adj, hy1_low, hy2_low⟩ :=
    exists_two_low_clique_neighbors_of_not_containsR4589 hG hΔ hnotR4 hnotR5 hnotR8 hnotR9
      P_f hP_f j_prev hlast w_prev hw_prev_p hw_prev_adj hw_prev_low
  let S : Finset ℕ := (Finset.range T.len).filter fun s ↦
    T.dirAt s = 1 ∧ (T.partAt s).special ∈ P_f.part 1 ∧
    G.Adj v_i (T.partAt s).special ∧ G.IsLowVertex (T.partAt s).special
  have mem_S_of : ∀ {u : V}, u ∈ P_f.part 1 → G.Adj v_i u → G.IsLowVertex u →
      ∃ s ∈ S, (T.partAt s).special = u := by
    intro u hu_p hu_adj hu_low
    have hu_mov := hall_mov u hu_p hu_adj hu_low
    obtain ⟨s, hs_lt, hsp, hdir, _, _, _⟩ :=
      T.exists_special_when_entered_part le_rfl hu_p hu_mov
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt,
      hdir, hsp.symm ▸ hu_p, hsp.symm ▸ hu_adj, hsp.symm ▸ hu_low⟩, hsp⟩
  obtain ⟨s₁, hs₁, hsp₁⟩ := mem_S_of hy1_p hy1_adj hy1_low
  obtain ⟨s₂, hs₂, hsp₂⟩ := mem_S_of hy2_p hy2_adj hy2_low
  have hs12 : s₁ ≠ s₂ := fun h ↦ hy12 (by rw [← hsp₁, ← hsp₂, h])
  have hS_ne : S.Nonempty := ⟨s₁, hs₁⟩
  let s_a' := S.min' hS_ne
  have hs_a' : s_a' ∈ S := S.min'_mem hS_ne
  have hS_erase_ne : (S.erase s_a').Nonempty := by
    by_cases h1 : s₁ = s_a'
    · exact ⟨s₂, Finset.mem_erase.mpr ⟨h1 ▸ hs12.symm, hs₂⟩⟩
    · exact ⟨s₁, Finset.mem_erase.mpr ⟨h1, hs₁⟩⟩
  let s_b' := (S.erase s_a').min' hS_erase_ne
  have hs_b'_er : s_b' ∈ S.erase s_a' := (S.erase s_a').min'_mem hS_erase_ne
  have hs_b' : s_b' ∈ S := (Finset.mem_erase.mp hs_b'_er).2
  have hsab_ne : s_a' ≠ s_b' := (Finset.mem_erase.mp hs_b'_er).1.symm
  have hsab_le : s_a' ≤ s_b' := S.min'_le s_b' hs_b'
  have hsab : s_a' < s_b' := lt_of_le_of_ne hsab_le hsab_ne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hs_a' hs_b'
  rcases hs_a' with ⟨hs_a'_lt, hda, ha'_mem, ha'_adj, ha'_low⟩
  rcases hs_b' with ⟨hs_b'_lt, hdb, hb'_mem, hb'_adj, hb'_low⟩
  have hmin : ∀ s, s < s_b' → s ≠ s_a' → T.dirAt s = 1 →
      (T.partAt s).special ∈ P_f.part 1 →
      G.Adj v_i (T.partAt s).special → ¬ G.IsLowVertex (T.partAt s).special := by
    intro s hs_lt hs_ne hds hsm hsa hs_low
    have hs_mem : s ∈ S.erase s_a' := Finset.mem_erase.mpr ⟨hs_ne, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hs_lt.trans hs_b'_lt), hds, hsm, hsa, hs_low⟩⟩
    have hle := Finset.min'_le (S.erase s_a') s hs_mem
    exact absurd hle (not_le_of_gt hs_lt)
  obtain ⟨hsab1, ha'a, hb'b, ha'b', ha'b, hab⟩ :=
    algo1_case2_clique_ab hA hsab hs_b'_lt hda hdb ha'_mem hb'_mem ha'_adj hb'_adj
  obtain ⟨hda1, hdb1⟩ := algo1_case2_dirs hA hlast hsab1 hs_b'_lt hda hdb hab
  obtain ⟨m, hm_len, _, hb'm, ha'm, hbm, hma, hmv_ne, hma'_ne, hmb'_ne⟩ :=
    algo1_case2_m_never_moves hA hlast hsab1 hs_b'_lt hda hdb ha'_mem ha'_adj ha'b
      hda1 hdb1 hmin
  let a' := (T.partAt s_a').special
  let b' := (T.partAt s_b').special
  let a := T.targetAt s_a'
  let b := T.targetAt s_b'
  have hsa1_lt : s_a' + 1 < T.len := by
    have hne : s_a' ≠ T.len - 1 := fun h ↦ hlast (h ▸ hda)
    omega
  have hsb1_lt : s_b' + 1 < T.len := by
    have hne : s_b' ≠ T.len - 1 := fun h ↦ hlast (h ▸ hdb)
    omega
  have ha_sp : (T.partAt (s_a' + 1)).special = a := T.special_succ (hsab.trans hs_b'_lt)
  have hb_sp : (T.partAt (s_b' + 1)).special = b := T.special_succ hs_b'_lt
  have ha_len : a ∈ P_f.part 0 := by
    rw [← ha_sp, ← hda1]
    exact T.special_enters_part_and_stays hsa1_lt T.len (by omega) le_rfl
  have hb_len : b ∈ P_f.part 2 := by
    rw [← hb_sp, ← hdb1]
    exact T.special_enters_part_and_stays hsb1_lt T.len (by omega) le_rfl
  have ha_low : G.IsLowVertex a := T.targetLow s_a' (hsab.trans hs_b'_lt)
  have hb_low : G.IsLowVertex b := T.targetLow s_b' hs_b'_lt
  have ha'_comp : a' ∈ P_f.partCompSet 1 \ {v_i} :=
    mem_partCompSet_of_mem_part_adj P_f ha'_mem ha'_adj
  let P_a' := swap233 hG P_f hP_f.isOptimal 1 (partDegree_eq_of_isProper hG P_f hP_f 1) ha'_comp
  have hP_a' : P_a'.IsProper := swap233_isProper hG P_f hP_f 1 ha'_comp ha'_low
  have hPa'_sp : P_a'.special = a' := swap233_special _ _ _ _ _ _
  have hPa'_p0 : P_a'.part 0 = P_f.part 0 :=
    swap233_part_ne hG P_f hP_f.isOptimal 1 _ ha'_comp (by decide)
  have hPa'_p1 : P_a'.part 1 = insert v_i (P_f.part 1 \ {a'}) :=
    swap233_part_self hG P_f hP_f.isOptimal 1 _ ha'_comp
  have hPa'_p2 : P_a'.part 2 = P_f.part 2 :=
    swap233_part_ne hG P_f hP_f.isOptimal 1 _ ha'_comp (by decide)
  have ha_p0' : a ∈ P_a'.part 0 := hPa'_p0 ▸ ha_len
  have hv_p1' : v_i ∈ P_a'.part 1 := hPa'_p1 ▸ Set.mem_insert _ _
  have hm_p1' : m ∈ P_a'.part 1 := hPa'_p1 ▸ Set.mem_insert_of_mem _ ⟨hm_len, hma'_ne⟩
  have hb'_p1' : b' ∈ P_a'.part 1 := by
    have hne : b' ≠ a' := fun h ↦ by
      have := T.special_inj (hsab.trans hs_b'_lt).le hs_b'_lt.le h.symm
      omega
    exact hPa'_p1 ▸ Set.mem_insert_of_mem _ ⟨hb'_mem, hne⟩
  have hb_p2' : b ∈ P_a'.part 2 := hPa'_p2 ▸ hb_len
  have ha'v : G.Adj P_a'.special v_i := hPa'_sp ▸ ha'_adj.symm
  have ha'm' : G.Adj P_a'.special m := hPa'_sp ▸ ha'm
  have ha'b'' : G.Adj P_a'.special b' := hPa'_sp ▸ ha'b'
  have ha'a' : G.Adj P_a'.special a := hPa'_sp ▸ ha'a
  have ha'b_adj : G.Adj P_a'.special b := hPa'_sp ▸ ha'b
  obtain ⟨u1, hu1_p, hu1a, ha'u1⟩ := exists_other_cycle_neighbor hG P_a' hP_a' ha_p0' ha'a'
  obtain ⟨u2, u3, hu2_p, hu3_p, hnodup_z, ha'u2, ha'u3⟩ :=
    exists_other_two_clique_neighbors hG P_a' hP_a' t233_two hb_p2' ha'b_adj
  have hvm_adj : G.Adj v_i m :=
    adj_of_mem_part_adj_clique hG P_f hP_f (Or.inl rfl) ha'_mem hm_len ha'_adj ha'm
  have hnodup_y : [b', m, v_i].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨Ne.symm hmb'_ne, hb'_adj.ne'⟩, hmv_ne⟩
  exact copy_k3JoinE6_of_parts hG P_a' hP_a' ha_p0' hu1_p hu1a.symm ha'a' ha'u1 ha_low
    hb'_p1' hm_p1' hv_p1' hnodup_y ha'b'' ha'm' ha'v hb'_low
    hb_p2' hu2_p hu3_p hnodup_z ha'b_adj ha'u2 ha'u3 hb_low
    hma.symm hab.symm (Or.inr hb'b.symm)

end Case2

/-! ### 5. Main Theorems: Theorem 3 and Repaired Corollary 4 -/

section MainTheorems

/-- Every finite `9`-vertex-critical simple graph `G` with `G.maxDegree = 9` containing none of
`F, R₁, R₄, R₅, R₇, R₈, R₉` contains `SimpleGraph.k3JoinE6` (`K₃ ∨ E₆`) as a subgraph. -/
theorem theorem_fullstrong {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotF : ¬ ContainsF G) (hnotR1 : ¬ ContainsR1 G) (hnotR4 : ¬ ContainsR4 G)
    (hnotR5 : ¬ ContainsR5 G) (hnotR7 : ¬ ContainsR7 G) (hnotR8 : ¬ ContainsR8 G)
    (hnotR9 : ¬ ContainsR9 G) :
    SimpleGraph.k3JoinE6 ⊑ G := by
  obtain ⟨P₀, hP₀⟩ := exists_proper_partition233_of_not_containsF hG hΔ hnotF
  obtain ⟨T, _, hA, hstop⟩ :=
    exists_algo1_termination hG hΔ hnotR1 hnotR5 hnotR7 P₀ hP₀
  by_cases hlast : T.dirAt (T.len - 1) = 1
  · exact theorem_fullstrong_case1 hA hstop hlast
  · exact theorem_fullstrong_case2 hΔ hnotR4 hnotR5 hnotR8 hnotR9 hA hstop hlast

/-- Every finite `9`-vertex-critical simple graph `G` with `G.maxDegree = 9` containing none of
`F, R₁, S, R₄, R₅, R₇` contains `SimpleGraph.k3JoinE6` as a subgraph. (Explicit
`¬ ContainsR4 G`, `¬ ContainsR5 G`, and `¬ ContainsR7 G` are retained since `R₄, R₅, R₇` do
not imply `S` in general, while `¬ ContainsR8 G` and `¬ ContainsR9 G` follow from
`¬ ContainsS G`.) -/
theorem theorem_fullcor_repaired {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotF : ¬ ContainsF G) (hnotR1 : ¬ ContainsR1 G) (hnotS : ¬ ContainsS G)
    (hnotR4 : ¬ ContainsR4 G) (hnotR5 : ¬ ContainsR5 G) (hnotR7 : ¬ ContainsR7 G) :
    SimpleGraph.k3JoinE6 ⊑ G :=
  theorem_fullstrong hG hΔ hnotF hnotR1 hnotR4 hnotR5 hnotR7
    (fun h ↦ hnotS (containsS_of_containsR8 h))
    (fun h ↦ hnotS (containsS_of_containsR9 h))

/-- Every finite `9`-vertex-critical simple graph `G` with `G.maxDegree = 9` containing none of
`F, R₁, S` (under the three-induced-odd-cycles reading `ContainsSOdd`) contains
`SimpleGraph.k3JoinE6` (`K₃ ∨ E₆`) as a subgraph. -/
theorem theorem_fullcor {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotF : ¬ ContainsF G) (hnotR1 : ¬ ContainsR1 G) (hnotS : ¬ ContainsSOdd G) :
    SimpleGraph.k3JoinE6 ⊑ G :=
  theorem_fullstrong hG hΔ hnotF hnotR1
    (fun h ↦ hnotS (containsSOdd_of_containsR4 h))
    (fun h ↦ hnotS (containsSOdd_of_containsR5 h))
    (fun h ↦ hnotS (containsSOdd_of_containsR7 h))
    (fun h ↦ hnotS (containsSOdd_of_containsR8 h))
    (fun h ↦ hnotS (containsSOdd_of_containsR9 h))

end MainTheorems

end

end Papers.arxiv_2408_12693
