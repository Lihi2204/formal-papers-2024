module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Bordihn, Helena Schulz,
   "Determinism in Multi-Soliton Automata", arXiv:2409.06969, https://arxiv.org/abs/2409.06969,
   DOI: https://doi.org/10.4204/EPTCS.407.4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06969.Lasso

/-!
# Even-Cycle Alternating Lassos and Unified Non-Determinism

This module proves that any soliton graph containing an even-cycle alternating lasso (`L ≥ 4`
even) fails to be strongly deterministic, via the two-soliton burst `(u₀, u₀) ‖_1 (u₀, u₀)⊥`
admitting distinct total legal configuration trails of lengths `2p + 2L + 2` and `2p + 3L + 2`.
Combining this with `Lasso.lean` yields the unified alternating-lasso obstruction
`not_stronglyDeterministic_of_hasAlternatingLasso`.

## Main results

- `Papers.arxiv_2409_06969.AlternatingLasso.not_stronglyDeterministic_of_evenLasso`: even
  alternating lassos break strong determinism.
- `Papers.arxiv_2409_06969.not_stronglyDeterministic_of_hasAlternatingLasso`: every soliton
  graph with an alternating lasso (odd or even) is not strongly deterministic.
-/

public section

namespace Papers.arxiv_2409_06969

namespace AlternatingLasso

variable {N : Type*} {G : WeightedGraph N} (L : AlternatingLasso G)

private theorem stem_getElem_eq {a b : ℕ} (ha : a < L.stem.length) (hb : b < L.stem.length)
    (h : a = b) : L.stem[a]'ha = L.stem[b]'hb := by
  subst h; rfl

private theorem cyc_getElem_eq {a b : ℕ} (ha : a < L.cyc.length) (hb : b < L.cyc.length)
    (h : a = b) : L.cyc[a]'ha = L.cyc[b]'hb := by
  subst h; rfl

private theorem mod_add_one_ne {n x : ℕ} (hn : 3 ≤ n) (hx : x < n) : (x + 1) % n ≠ x := by
  by_cases hlast : x + 1 = n
  · rw [hlast, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem mod_add_two_ne {n x : ℕ} (hn : 4 ≤ n) (hx : x < n) : (x + 2) % n ≠ x := by
  by_cases hlt : x + 2 < n
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have : (x + 2) % n = x + 2 - n := by
      have hadd : x + 2 = (x + 2 - n) + n := by omega
      conv_lhs => rw [hadd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem node_pair_iff_edgeEq (u v u' v' : N) :
    ((SolitonPos.node u' = .node u ∧ SolitonPos.node v' = .node v) ∨
      (SolitonPos.node u' = .node v ∧ SolitonPos.node v' = .node u)) ↔
    edgeEq u v u' v' := by
  rw [edgeEq_iff]
  simp only [SolitonPos.node.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Position of soliton `0` at time `t` in the `m`-lap even-lasso trail (`m ≥ 1`). -/
private def evenPos0 (m t : ℕ) : SolitonPos N :=
  if ht1 : t ≤ L.tail.length then
    .node (L.stem[t]'(by rw [L.stem_length]; omega))
  else if ht2 : t ≤ L.tail.length + (m + 1) * L.cyc.length then
    .node (L.cyc[(t - L.tail.length) % L.cyc.length]'
      (Nat.mod_lt _ (by have := L.cyc_ge_three; omega)))
  else if ht3 : t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length then
    .node (L.stem[2 * L.tail.length + (m + 1) * L.cyc.length - t]'
      (by rw [L.stem_length]; omega))
  else
    .wait 0

/-- Position of soliton `1` at time `t` in the `m`-lap even-lasso trail (`m ≥ 1`). -/
private def evenPos1 (m t : ℕ) : SolitonPos N :=
  if ht0 : t = 0 then
    .wait 1
  else if ht1 : t ≤ L.tail.length + 1 then
    .node (L.stem[t - 1]'(by rw [L.stem_length]; omega))
  else if ht2 : t ≤ L.tail.length + m * L.cyc.length + 1 then
    .node (L.cyc[(t - L.tail.length - 1) % L.cyc.length]'
      (Nat.mod_lt _ (by have := L.cyc_ge_three; omega)))
  else if ht3 : t ≤ 2 * L.tail.length + m * L.cyc.length + 1 then
    .node (L.stem[2 * L.tail.length + m * L.cyc.length + 1 - t]'
      (by rw [L.stem_length]; omega))
  else
    .wait 0

/-- Combined position map for the 2-soliton burst `(u₀, u₀) ‖_1 (u₀, u₀)⊥`. -/
private def evenPos (m t : ℕ) : PositionMap N 2 :=
  fun i ↦ if i.val = 0 then L.evenPos0 m t else L.evenPos1 m t

private theorem evenPos0_wait0 {m t : ℕ} (ht : 2 * L.tail.length + (m + 1) * L.cyc.length < t) :
    L.evenPos0 m t = .wait 0 := by
  simp [evenPos0, show ¬ (t ≤ L.tail.length) by omega,
    show ¬ (t ≤ L.tail.length + (m + 1) * L.cyc.length) by omega,
    show ¬ (t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length) by omega]

private theorem evenPos1_wait0 {m t : ℕ} (ht : 2 * L.tail.length + m * L.cyc.length + 1 < t) :
    L.evenPos1 m t = .wait 0 := by
  simp [evenPos1, show t ≠ 0 by omega, show ¬ (t ≤ L.tail.length + 1) by omega,
    show ¬ (t ≤ L.tail.length + m * L.cyc.length + 1) by omega,
    show ¬ (t ≤ 2 * L.tail.length + m * L.cyc.length + 1) by omega]

private theorem evenPos0_ne_wait_one {m t : ℕ} : L.evenPos0 m t ≠ .wait 1 := by
  unfold evenPos0; split_ifs <;> (intro h; cases h)

private theorem evenPos0_ne_wait0 {m t : ℕ}
    (ht : t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length) : L.evenPos0 m t ≠ .wait 0 := by
  unfold evenPos0; split_ifs; all_goals (intro h; cases h)

private theorem evenPos1_eq_wait_one {m t : ℕ} (h : L.evenPos1 m t = .wait 1) : t = 0 := by
  by_contra hne; unfold evenPos1 at h; simp only [hne, ↓reduceDIte] at h
  split_ifs at h; cases h

/-- Closed-form edge-flip predicate at time `t` in the `m`-lap even-lasso trail. -/
private def evenIsFlipped (m t : ℕ) (u v : N) : Prop :=
  (∃ (i : ℕ) (hi : i < L.tail.length),
    edgeEq u v (L.stem[i]'(by rw [L.stem_length]; omega))
      (L.stem[i + 1]'(by rw [L.stem_length]; omega)) ∧
    (t = i + 1 ∨
      (2 * L.tail.length + m * L.cyc.length - i < t ∧
       t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - i))) ∨
  (∃ (r : ℕ) (hr : r < L.cyc.length),
    edgeEq u v (L.cyc[r]'hr)
      (L.cyc[(r + 1) % L.cyc.length]'(Nat.mod_lt _ (by have := L.cyc_ge_three; omega))) ∧
    ((∃ q, q < m ∧ t = L.tail.length + q * L.cyc.length + r + 1) ∨
      L.tail.length + m * L.cyc.length + r < t))

private theorem evenIsFlipped_symm (m t : ℕ) (u v : N) :
    L.evenIsFlipped m t u v ↔ L.evenIsFlipped m t v u := by
  constructor <;> rintro (⟨i, hi, he, ht⟩ | ⟨r, hr, he, ht⟩)
  · exact Or.inl ⟨i, hi, edgeEq_symm_left he, ht⟩
  · exact Or.inr ⟨r, hr, edgeEq_symm_left he, ht⟩
  · exact Or.inl ⟨i, hi, edgeEq_symm_left he, ht⟩
  · exact Or.inr ⟨r, hr, edgeEq_symm_left he, ht⟩

private theorem evenIsFlipped_adj (m t : ℕ) {u v : N} (h : L.evenIsFlipped m t u v) :
    G.graph.Adj u v := by
  rcases h with ⟨i, hi, he, _⟩ | ⟨r, hr, he, _⟩
  · rcases (edgeEq_iff _ _ _ _).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact L.stem_adj hi
    · exact (L.stem_adj hi).symm
  · rcases (edgeEq_iff _ _ _ _).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact L.cyc_adj r hr
    · exact (L.cyc_adj r hr).symm

/-- Closed-form weighted graph at time `t` in the `m`-lap even-lasso trail. -/
private noncomputable def evenGraph (hG : G.IsSolitonGraph) (m t : ℕ) : WeightedGraph N := by
  classical
  exact {
    graph := G.graph
    weight := fun u v ↦ if L.evenIsFlipped m t u v then 3 - G.weight u v else G.weight u v
    weight_symm := fun u v ↦ by
      simp only [L.evenIsFlipped_symm m t u v, G.weight_symm u v]
    weight_pos_iff := fun u v ↦ by
      split_ifs with h
      · have ha := L.evenIsFlipped_adj m t h
        have h12 := (WeightedGraph.isBinaryWeighted_iff _).mp hG.isBinaryWeighted u v ha
        rcases h12 with hw | hw <;> simp [hw, ha]
      · exact G.weight_pos_iff u v
  }

private theorem evenGraph_weight_stem (hG : G.IsSolitonGraph) {m t i : ℕ} (hi : i < L.tail.length) :
    (L.evenGraph hG m t).weight (L.stem[i]'(by rw [L.stem_length]; omega))
      (L.stem[i + 1]'(by rw [L.stem_length]; omega)) =
    if t = i + 1 ∨
        (2 * L.tail.length + m * L.cyc.length - i < t ∧
         t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - i)
    then 3 - G.weight (L.stem[i]'(by rw [L.stem_length]; omega))
      (L.stem[i + 1]'(by rw [L.stem_length]; omega))
    else G.weight (L.stem[i]'(by rw [L.stem_length]; omega))
      (L.stem[i + 1]'(by rw [L.stem_length]; omega)) := by
  classical
  dsimp only [evenGraph]
  have hiff : L.evenIsFlipped m t (L.stem[i]'(by rw [L.stem_length]; omega))
      (L.stem[i + 1]'(by rw [L.stem_length]; omega)) ↔
      (t = i + 1 ∨
        (2 * L.tail.length + m * L.cyc.length - i < t ∧
         t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - i)) := by
    constructor
    · rintro (⟨i', hi', heq, ht⟩ | ⟨r, hr, heq, _⟩)
      · have := L.stem_edge_inj hi hi' heq; subst this; exact ht
      · exact absurd heq (L.stem_edge_ne_cyc_edge hi hr)
    · intro ht
      exact Or.inl ⟨i, hi, edgeEq_refl _ _, ht⟩
  simp only [hiff]

private theorem evenGraph_weight_cyc (hG : G.IsSolitonGraph) {m t r : ℕ} (hr : r < L.cyc.length) :
    (L.evenGraph hG m t).weight (L.cyc[r]'hr)
      (L.cyc[(r + 1) % L.cyc.length]'(Nat.mod_lt _ (by have := L.cyc_ge_three; omega))) =
    if (∃ q, q < m ∧ t = L.tail.length + q * L.cyc.length + r + 1) ∨
        L.tail.length + m * L.cyc.length + r < t
    then 3 - G.weight (L.cyc[r]'hr)
      (L.cyc[(r + 1) % L.cyc.length]'(Nat.mod_lt _ (by have := L.cyc_ge_three; omega)))
    else G.weight (L.cyc[r]'hr)
      (L.cyc[(r + 1) % L.cyc.length]'(Nat.mod_lt _ (by have := L.cyc_ge_three; omega))) := by
  classical
  dsimp only [evenGraph]
  have hiff : L.evenIsFlipped m t (L.cyc[r]'hr)
      (L.cyc[(r + 1) % L.cyc.length]'(Nat.mod_lt _ (by have := L.cyc_ge_three; omega))) ↔
      ((∃ q, q < m ∧ t = L.tail.length + q * L.cyc.length + r + 1) ∨
        L.tail.length + m * L.cyc.length + r < t) := by
    constructor
    · rintro (⟨i, hi, heq, _⟩ | ⟨r', hr', heq, ht⟩)
      · exact absurd (edgeEq_comm.mp heq) (L.stem_edge_ne_cyc_edge hi hr)
      · have := L.cyc_edge_inj hr hr' heq; subst this; exact ht
    · intro ht
      exact Or.inr ⟨r, hr, edgeEq_refl _ _, ht⟩
  simp only [hiff]

/-- The explicit `m`-lap two-soliton configuration trail of length `2p + (m + 1)L + 2`. -/
private noncomputable def evenLassoTrail (hG : G.IsSolitonGraph) (m : ℕ) :
    List (Configuration N 2) :=
  (List.finRange (2 * L.tail.length + (m + 1) * L.cyc.length + 2)).map fun t ↦
    ⟨L.evenGraph hG m t.val, L.evenPos m t.val⟩

private theorem evenLassoTrail_length (hG : G.IsSolitonGraph) (m : ℕ) :
    (L.evenLassoTrail hG m).length = 2 * L.tail.length + (m + 1) * L.cyc.length + 2 := by
  simp [evenLassoTrail]

private theorem evenPos0_cyc_eq {m t : ℕ} (ht1 : L.tail.length ≤ t)
    (ht2 : t ≤ L.tail.length + (m + 1) * L.cyc.length) :
    L.evenPos0 m t =
      .node (L.cyc[(t - L.tail.length) % L.cyc.length]'
        (Nat.mod_lt _ (by have := L.cyc_ge_three; omega))) := by
  by_cases hteq : t = L.tail.length
  · subst hteq; simp [evenPos0, L.stem_getElem_last]
  · simp [evenPos0, show ¬ (t ≤ L.tail.length) by omega, ht2]

private theorem evenPos0_stem2_eq {m t : ℕ}
    (ht1 : L.tail.length + (m + 1) * L.cyc.length ≤ t)
    (ht2 : t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length) :
    L.evenPos0 m t =
      .node (L.stem[2 * L.tail.length + (m + 1) * L.cyc.length - t]'
        (by rw [L.stem_length]; omega)) := by
  by_cases hteq : t = L.tail.length + (m + 1) * L.cyc.length
  · subst hteq
    rw [L.evenPos0_cyc_eq (by omega) le_rfl]
    have hmod : (L.tail.length + (m + 1) * L.cyc.length - L.tail.length) % L.cyc.length = 0 := by
      rw [show L.tail.length + (m + 1) * L.cyc.length - L.tail.length = (m + 1) * L.cyc.length
        by omega, Nat.mul_mod_left]
    have hidx : 2 * L.tail.length + (m + 1) * L.cyc.length -
        (L.tail.length + (m + 1) * L.cyc.length) = L.tail.length := by omega
    simp only [hmod, hidx, L.stem_getElem_last]
  · simp [evenPos0, show ¬ (t ≤ L.tail.length) by omega,
      show ¬ (t ≤ L.tail.length + (m + 1) * L.cyc.length) by omega, ht2]

private theorem evenPos1_cyc_eq {m t : ℕ} (ht1 : L.tail.length + 1 ≤ t)
    (ht2 : t ≤ L.tail.length + m * L.cyc.length + 1) :
    L.evenPos1 m t =
      .node (L.cyc[(t - L.tail.length - 1) % L.cyc.length]'
        (Nat.mod_lt _ (by have := L.cyc_ge_three; omega))) := by
  have hp := L.tail_pos
  by_cases hteq : t = L.tail.length + 1
  · subst hteq; simp [evenPos1, L.stem_getElem_last]
  · simp [evenPos1, show t ≠ 0 by omega, show ¬ (t ≤ L.tail.length + 1) by omega, ht2]

private theorem evenPos1_stem2_eq {m t : ℕ}
    (ht1 : L.tail.length + m * L.cyc.length + 1 ≤ t)
    (ht2 : t ≤ 2 * L.tail.length + m * L.cyc.length + 1) :
    L.evenPos1 m t =
      .node (L.stem[2 * L.tail.length + m * L.cyc.length + 1 - t]'
        (by rw [L.stem_length]; omega)) := by
  have hp := L.tail_pos
  by_cases hteq : t = L.tail.length + m * L.cyc.length + 1
  · subst hteq
    rw [L.evenPos1_cyc_eq (by omega) le_rfl]
    have hmod : (L.tail.length + m * L.cyc.length + 1 - L.tail.length - 1) % L.cyc.length = 0 := by
      rw [show L.tail.length + m * L.cyc.length + 1 - L.tail.length - 1 = m * L.cyc.length
        by omega, Nat.mul_mod_left]
    have hidx : 2 * L.tail.length + m * L.cyc.length + 1 -
        (L.tail.length + m * L.cyc.length + 1) = L.tail.length := by omega
    simp only [hmod, hidx, L.stem_getElem_last]
  · simp [evenPos1, show t ≠ 0 by omega, show ¬ (t ≤ L.tail.length + 1) by omega,
      show ¬ (t ≤ L.tail.length + m * L.cyc.length + 1) by omega, ht2]

/-- Edge traversed by soliton `0` on step `t → t + 1`. -/
private theorem evenPos0_step_edge {m t : ℕ} (ht : t < 2 * L.tail.length + (m + 1) * L.cyc.length) :
    ∃ u v, L.evenPos0 m t = .node u ∧ L.evenPos0 m (t + 1) = .node v ∧ G.graph.Adj u v ∧
      ((∃ h1 : t < L.tail.length,
        edgeEq u v (L.stem[t]'(by rw [L.stem_length]; omega))
          (L.stem[t + 1]'(by rw [L.stem_length]; omega))) ∨
       (L.tail.length ≤ t ∧ t < L.tail.length + (m + 1) * L.cyc.length ∧
        edgeEq u v (L.cyc[(t - L.tail.length) % L.cyc.length]'
          (Nat.mod_lt _ (by have := L.cyc_ge_three; omega)))
          (L.cyc[((t - L.tail.length) % L.cyc.length + 1) % L.cyc.length]'
            (Nat.mod_lt _ (by have := L.cyc_ge_three; omega)))) ∨
       (∃ h1 : L.tail.length + (m + 1) * L.cyc.length ≤ t,
        edgeEq u v
          (L.stem[2 * L.tail.length + (m + 1) * L.cyc.length - 1 - t]'
            (by rw [L.stem_length]; omega))
          (L.stem[2 * L.tail.length + (m + 1) * L.cyc.length - 1 - t + 1]'
            (by rw [L.stem_length]; omega)))) := by
  have hL := L.cyc_ge_three
  by_cases h1 : t < L.tail.length
  · refine ⟨L.stem[t]'(by rw [L.stem_length]; omega),
      L.stem[t + 1]'(by rw [L.stem_length]; omega),
      by simp [evenPos0, show t ≤ L.tail.length by omega],
      by simp [evenPos0, show t + 1 ≤ L.tail.length by omega],
      L.stem_adj h1, Or.inl ⟨h1, edgeEq_refl _ _⟩⟩
  · by_cases h2 : t < L.tail.length + (m + 1) * L.cyc.length
    · have hmod : (t + 1 - L.tail.length) % L.cyc.length =
          ((t - L.tail.length) % L.cyc.length + 1) % L.cyc.length := by
        rw [show t + 1 - L.tail.length = (t - L.tail.length) + 1 by omega]
        exact ((Nat.mod_modEq _ _).add_right 1).symm
      refine ⟨L.cyc[(t - L.tail.length) % L.cyc.length]'(Nat.mod_lt _ (by omega)),
        L.cyc[((t - L.tail.length) % L.cyc.length + 1) % L.cyc.length]'(Nat.mod_lt _ (by omega)),
        L.evenPos0_cyc_eq (by omega) (by omega),
        by rw [L.evenPos0_cyc_eq (by omega) (by omega)]; simp only [hmod],
        L.cyc_adj _ (Nat.mod_lt _ (by omega)),
        Or.inr (Or.inl ⟨by omega, h2, edgeEq_refl _ _⟩)⟩
    · set i := 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - t
      have hi : i < L.tail.length := by omega
      have heq1 : 2 * L.tail.length + (m + 1) * L.cyc.length - t = i + 1 := by omega
      have heq2 : 2 * L.tail.length + (m + 1) * L.cyc.length - (t + 1) = i := by omega
      refine ⟨L.stem[i + 1]'(by rw [L.stem_length]; omega),
        L.stem[i]'(by rw [L.stem_length]; omega),
        by rw [L.evenPos0_stem2_eq (by omega) (by omega)]; simp only [heq1],
        by rw [L.evenPos0_stem2_eq (by omega) (by omega)]; simp only [heq2],
        (L.stem_adj hi).symm, Or.inr (Or.inr ⟨by omega, edgeEq_swap _ _⟩)⟩

/-- Edge traversed by soliton `1` on step `t → t + 1` (for `1 ≤ t < 2p + mL + 1`). -/
private theorem evenPos1_step_edge {m t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t < 2 * L.tail.length + m * L.cyc.length + 1) :
    ∃ u v, L.evenPos1 m t = .node u ∧ L.evenPos1 m (t + 1) = .node v ∧ G.graph.Adj u v ∧
      ((∃ h1 : t < L.tail.length + 1,
        edgeEq u v (L.stem[t - 1]'(by rw [L.stem_length]; omega))
          (L.stem[t - 1 + 1]'(by rw [L.stem_length]; omega))) ∨
       (L.tail.length + 1 ≤ t ∧ t < L.tail.length + m * L.cyc.length + 1 ∧
        edgeEq u v (L.cyc[(t - L.tail.length - 1) % L.cyc.length]'
          (Nat.mod_lt _ (by have := L.cyc_ge_three; omega)))
          (L.cyc[((t - L.tail.length - 1) % L.cyc.length + 1) % L.cyc.length]'
            (Nat.mod_lt _ (by have := L.cyc_ge_three; omega)))) ∨
       (∃ h1 : L.tail.length + m * L.cyc.length + 1 ≤ t,
        edgeEq u v
          (L.stem[2 * L.tail.length + m * L.cyc.length - t]'
            (by rw [L.stem_length]; omega))
          (L.stem[2 * L.tail.length + m * L.cyc.length - t + 1]'
            (by rw [L.stem_length]; omega)))) := by
  have hL := L.cyc_ge_three
  by_cases h1 : t < L.tail.length + 1
  · have hi : t - 1 < L.tail.length := by omega
    have hts : t - 1 + 1 = t := by omega
    refine ⟨L.stem[t - 1]'(by rw [L.stem_length]; omega),
      L.stem[t - 1 + 1]'(by rw [L.stem_length]; omega),
      by simp [evenPos1, show t ≠ 0 by omega, show t ≤ L.tail.length + 1 by omega],
      by simp [evenPos1, show t + 1 ≤ L.tail.length + 1 by omega, hts],
      L.stem_adj hi, Or.inl ⟨h1, edgeEq_refl _ _⟩⟩
  · by_cases h2 : t < L.tail.length + m * L.cyc.length + 1
    · have hmod : (t + 1 - L.tail.length - 1) % L.cyc.length =
          ((t - L.tail.length - 1) % L.cyc.length + 1) % L.cyc.length := by
        rw [show t + 1 - L.tail.length - 1 = (t - L.tail.length - 1) + 1 by omega]
        exact ((Nat.mod_modEq _ _).add_right 1).symm
      refine ⟨L.cyc[(t - L.tail.length - 1) % L.cyc.length]'(Nat.mod_lt _ (by omega)),
        L.cyc[((t - L.tail.length - 1) % L.cyc.length + 1) % L.cyc.length]'
          (Nat.mod_lt _ (by omega)),
        L.evenPos1_cyc_eq (by omega) (by omega),
        by rw [L.evenPos1_cyc_eq (by omega) (by omega)]; simp only [hmod],
        L.cyc_adj _ (Nat.mod_lt _ (by omega)),
        Or.inr (Or.inl ⟨by omega, h2, edgeEq_refl _ _⟩)⟩
    · set i := 2 * L.tail.length + m * L.cyc.length - t
      have hi : i < L.tail.length := by omega
      have heq1 : 2 * L.tail.length + m * L.cyc.length + 1 - t = i + 1 := by omega
      have heq2 : 2 * L.tail.length + m * L.cyc.length + 1 - (t + 1) = i := by omega
      refine ⟨L.stem[i + 1]'(by rw [L.stem_length]; omega),
        L.stem[i]'(by rw [L.stem_length]; omega),
        by rw [L.evenPos1_stem2_eq (by omega) (by omega)]; simp only [heq1],
        by rw [L.evenPos1_stem2_eq (by omega) (by omega)]; simp only [heq2],
        (L.stem_adj hi).symm, Or.inr (Or.inr ⟨by omega, edgeEq_swap _ _⟩)⟩

/-- Helper lemma: weight update holds at every step `t → t + 1` of `evenLassoTrail hG m`. -/
private theorem evenLasso_weightUpdate (hG : G.IsSolitonGraph)
    (heven : L.cyc.length % 2 = 0) {m t : ℕ} (hm : 1 ≤ m)
    (ht : t + 1 < 2 * L.tail.length + (m + 1) * L.cyc.length + 2) :
    IsWeightUpdate (L.evenGraph hG m t) (L.evenGraph hG m (t + 1))
      (L.evenPos m t) (L.evenPos m (t + 1)) := by
  have hp := L.tail_pos
  have hL4 : 4 ≤ L.cyc.length := (L.even_weights hG heven).1
  have htrav : ∀ u v,
      ((∃ i : Fin 2, (L.evenPos m t i = .node u ∧ L.evenPos m (t + 1) i = .node v) ∨
          (L.evenPos m t i = .node v ∧ L.evenPos m (t + 1) i = .node u)) ∧ G.graph.Adj u v) ↔
      (L.evenIsFlipped m t u v ≠ L.evenIsFlipped m (t + 1) u v) := by
    intro u v
    have hsol0 : (L.evenPos0 m t = .node u ∧ L.evenPos0 m (t + 1) = .node v) ∨
        (L.evenPos0 m t = .node v ∧ L.evenPos0 m (t + 1) = .node u) ↔
        (∃ h1 : t < L.tail.length, edgeEq u v (L.stem[t]'(by rw [L.stem_length]; omega))
          (L.stem[t + 1]'(by rw [L.stem_length]; omega))) ∨
        (L.tail.length ≤ t ∧ t < L.tail.length + (m + 1) * L.cyc.length ∧
          edgeEq u v (L.cyc[(t - L.tail.length) % L.cyc.length]'(Nat.mod_lt _ (by omega)))
            (L.cyc[((t - L.tail.length) % L.cyc.length + 1) % L.cyc.length]'
              (Nat.mod_lt _ (by omega)))) ∨
        (∃ (h1 : L.tail.length + (m + 1) * L.cyc.length ≤ t)
          (h2 : t < 2 * L.tail.length + (m + 1) * L.cyc.length),
          edgeEq u v
            (L.stem[2 * L.tail.length + (m + 1) * L.cyc.length - 1 - t]'
              (by rw [L.stem_length]; omega))
            (L.stem[2 * L.tail.length + (m + 1) * L.cyc.length - 1 - t + 1]'
              (by rw [L.stem_length]; omega))) := by
      by_cases hlt0 : t < 2 * L.tail.length + (m + 1) * L.cyc.length
      · obtain ⟨u₀', v₀', hu0, hv0, _, hcase⟩ := L.evenPos0_step_edge hlt0
        rw [hu0, hv0, node_pair_iff_edgeEq]
        rcases hcase with ⟨h1, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, he⟩
        · constructor
          · intro h; left; exact ⟨h1, edgeEq_trans h he⟩
          · rintro (⟨_, h⟩ | ⟨h', _, _⟩ | ⟨h', _, _⟩)
            · exact edgeEq_trans h (edgeEq_comm.mp he)
            · omega
            · omega
        · constructor
          · intro h; right; left; exact ⟨h1, h2, edgeEq_trans h he⟩
          · rintro (⟨h', _⟩ | ⟨_, _, h⟩ | ⟨h', _, _⟩)
            · omega
            · exact edgeEq_trans h (edgeEq_comm.mp he)
            · omega
        · constructor
          · intro h; right; right; exact ⟨h1, hlt0, edgeEq_trans h he⟩
          · rintro (⟨h', _⟩ | ⟨_, h', _⟩ | ⟨_, _, h⟩)
            · omega
            · omega
            · exact edgeEq_trans h (edgeEq_comm.mp he)
      · rw [L.evenPos0_wait0 (t := t + 1) (by omega)]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
        · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> omega
    have hsol1 : (L.evenPos1 m t = .node u ∧ L.evenPos1 m (t + 1) = .node v) ∨
        (L.evenPos1 m t = .node v ∧ L.evenPos1 m (t + 1) = .node u) ↔
        (∃ (h0 : 1 ≤ t) (h1 : t < L.tail.length + 1),
          edgeEq u v (L.stem[t - 1]'(by rw [L.stem_length]; omega))
            (L.stem[t - 1 + 1]'(by rw [L.stem_length]; omega))) ∨
        (L.tail.length + 1 ≤ t ∧ t < L.tail.length + m * L.cyc.length + 1 ∧
          edgeEq u v (L.cyc[(t - L.tail.length - 1) % L.cyc.length]'(Nat.mod_lt _ (by omega)))
            (L.cyc[((t - L.tail.length - 1) % L.cyc.length + 1) % L.cyc.length]'
              (Nat.mod_lt _ (by omega)))) ∨
        (∃ (h1 : L.tail.length + m * L.cyc.length + 1 ≤ t)
          (h2 : t < 2 * L.tail.length + m * L.cyc.length + 1),
          edgeEq u v
            (L.stem[2 * L.tail.length + m * L.cyc.length - t]'
              (by rw [L.stem_length]; omega))
            (L.stem[2 * L.tail.length + m * L.cyc.length - t + 1]'
              (by rw [L.stem_length]; omega))) := by
      by_cases ht0 : t = 0
      · subst ht0
        have hwait : L.evenPos1 m 0 = .wait 1 := by simp [evenPos1]
        rw [hwait]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
        · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;> omega
      · by_cases hlt1 : t < 2 * L.tail.length + m * L.cyc.length + 1
        · obtain ⟨u₁', v₁', hu1, hv1, _, hcase⟩ := L.evenPos1_step_edge (by omega) hlt1
          rw [hu1, hv1, node_pair_iff_edgeEq]
          rcases hcase with ⟨h1, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, he⟩
          · constructor
            · intro h; left; exact ⟨by omega, h1, edgeEq_trans h he⟩
            · rintro (⟨_, _, h⟩ | ⟨h', _, _⟩ | ⟨h', _, _⟩)
              · exact edgeEq_trans h (edgeEq_comm.mp he)
              · omega
              · omega
          · constructor
            · intro h; right; left; exact ⟨h1, h2, edgeEq_trans h he⟩
            · rintro (⟨_, h', _⟩ | ⟨_, _, h⟩ | ⟨h', _, _⟩)
              · omega
              · exact edgeEq_trans h (edgeEq_comm.mp he)
              · omega
          · constructor
            · intro h; right; right; exact ⟨h1, hlt1, edgeEq_trans h he⟩
            · rintro (⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, _, h⟩)
              · omega
              · omega
              · exact edgeEq_trans h (edgeEq_comm.mp he)
        · rw [L.evenPos1_wait0 (t := t + 1) (by omega)]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
          · rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> omega
    have hex_i : (∃ i : Fin 2, (L.evenPos m t i = .node u ∧ L.evenPos m (t + 1) i = .node v) ∨
          (L.evenPos m t i = .node v ∧ L.evenPos m (t + 1) i = .node u)) ↔
        ((L.evenPos0 m t = .node u ∧ L.evenPos0 m (t + 1) = .node v) ∨
          (L.evenPos0 m t = .node v ∧ L.evenPos0 m (t + 1) = .node u)) ∨
        ((L.evenPos1 m t = .node u ∧ L.evenPos1 m (t + 1) = .node v) ∨
          (L.evenPos1 m t = .node v ∧ L.evenPos1 m (t + 1) = .node u)) := by
      constructor
      · rintro ⟨i, hi⟩; fin_cases i
        · left; exact hi
        · right; exact hi
      · rintro (h | h)
        · exact ⟨⟨0, by omega⟩, h⟩
        · exact ⟨⟨1, by omega⟩, h⟩
    by_cases hst : ∃ (i : ℕ) (hi : i < L.tail.length),
        edgeEq u v (L.stem[i]'(by rw [L.stem_length]; omega))
          (L.stem[i + 1]'(by rw [L.stem_length]; omega))
    · rcases hst with ⟨i, hi, heq⟩
      have hadj_uv : G.graph.Adj u v := by
        rcases (edgeEq_iff _ _ _ _).mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact L.stem_adj hi
        · exact (L.stem_adj hi).symm
      have hfl : ∀ s, L.evenIsFlipped m s u v ↔
          (s = i + 1 ∨
            (2 * L.tail.length + m * L.cyc.length - i < s ∧
             s ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - i)) := by
        intro s
        constructor
        · rintro (⟨i', hi', he', hs⟩ | ⟨r, hr, he', _⟩)
          · have := L.stem_edge_inj hi hi' (edgeEq_trans (edgeEq_comm.mp heq) he')
            subst this; exact hs
          · exact absurd (edgeEq_trans (edgeEq_comm.mp heq) he') (L.stem_edge_ne_cyc_edge hi hr)
        · intro hs; exact Or.inl ⟨i, hi, heq, hs⟩
      have htr_st : (∃ j : Fin 2, (L.evenPos m t j = .node u ∧ L.evenPos m (t + 1) j = .node v) ∨
            (L.evenPos m t j = .node v ∧ L.evenPos m (t + 1) j = .node u)) ↔
          (t = i ∨ t = i + 1 ∨ t = 2 * L.tail.length + m * L.cyc.length - i ∨
            t = 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - i) := by
        rw [hex_i, hsol0, hsol1]
        constructor
        · rintro ((⟨h1, he'⟩ | ⟨_, _, he'⟩ | ⟨_, _, he'⟩) |
            (⟨_, _, he'⟩ | ⟨_, _, he'⟩ | ⟨_, _, he'⟩))
          · have := L.stem_edge_inj hi h1 (edgeEq_trans (edgeEq_comm.mp heq) he'); left; omega
          · exact absurd (edgeEq_trans (edgeEq_comm.mp heq) he')
              (L.stem_edge_ne_cyc_edge hi (Nat.mod_lt _ (by omega)))
          · have := L.stem_edge_inj hi (by omega) (edgeEq_trans (edgeEq_comm.mp heq) he')
            right; right; right; omega
          · have := L.stem_edge_inj hi (by omega) (edgeEq_trans (edgeEq_comm.mp heq) he')
            right; left; omega
          · exact absurd (edgeEq_trans (edgeEq_comm.mp heq) he')
              (L.stem_edge_ne_cyc_edge hi (Nat.mod_lt _ (by omega)))
          · have := L.stem_edge_inj hi (by omega) (edgeEq_trans (edgeEq_comm.mp heq) he')
            right; right; left; omega
        · rintro (rfl | rfl | rfl | rfl)
          · left; left; exact ⟨hi, heq⟩
          · right; left; refine ⟨by omega, by omega, ?_⟩
            convert heq using 1 <;> (apply L.stem_getElem_eq; omega)
          · right; right; right; refine ⟨by omega, by omega, ?_⟩
            convert heq using 1 <;> (apply L.stem_getElem_eq; omega)
          · left; right; right; refine ⟨by omega, by omega, ?_⟩
            convert heq using 1 <;> (apply L.stem_getElem_eq; omega)
      rw [htr_st, and_iff_left hadj_uv, hfl t, hfl (t + 1)]
      have hm1 : 1 * L.cyc.length ≤ m * L.cyc.length := Nat.mul_le_mul_right _ hm
      have hml : (m + 1) * L.cyc.length = m * L.cyc.length + L.cyc.length := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [ne_eq, propext_iff]
      constructor
      · intro h hiff
        rcases h with rfl | rfl | rfl | rfl
        · have := hiff.mpr (Or.inl rfl); omega
        · have := hiff.mp (Or.inl rfl); omega
        · have := hiff.mpr (Or.inr ⟨by omega, by omega⟩); omega
        · have := hiff.mp (Or.inr ⟨by omega, by omega⟩); omega
      · intro hne
        by_contra hnot
        apply hne
        constructor <;> intro h <;> rcases h with h | ⟨h1, h2⟩ <;> omega
    · by_cases hcy : ∃ (r : ℕ) (hr : r < L.cyc.length),
          edgeEq u v (L.cyc[r]'hr) (L.cyc[(r + 1) % L.cyc.length]'(Nat.mod_lt _ (by omega)))
      · rcases hcy with ⟨r, hr, heq⟩
        have hadj_uv : G.graph.Adj u v := by
          rcases (edgeEq_iff _ _ _ _).mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact L.cyc_adj r hr
          · exact (L.cyc_adj r hr).symm
        have hfl : ∀ s, L.evenIsFlipped m s u v ↔
            ((∃ q, q < m ∧ s = L.tail.length + q * L.cyc.length + r + 1) ∨
              L.tail.length + m * L.cyc.length + r < s) := by
          intro s
          constructor
          · rintro (⟨i, hi, he', _⟩ | ⟨r', hr', he', hs⟩)
            · exact absurd (edgeEq_trans (edgeEq_comm.mp he') heq) (L.stem_edge_ne_cyc_edge hi hr)
            · have := L.cyc_edge_inj hr hr' (edgeEq_trans (edgeEq_comm.mp heq) he')
              subst this; exact hs
          · intro hs; exact Or.inr ⟨r, hr, heq, hs⟩
        have htr_cy : (∃ j : Fin 2, (L.evenPos m t j = .node u ∧ L.evenPos m (t + 1) j = .node v) ∨
              (L.evenPos m t j = .node v ∧ L.evenPos m (t + 1) j = .node u)) ↔
            (∃ q, q < m + 1 ∧ t = L.tail.length + q * L.cyc.length + r) ∨
            (∃ q, q < m ∧ t = L.tail.length + q * L.cyc.length + r + 1) := by
          rw [hex_i, hsol0, hsol1]
          constructor
          · rintro ((⟨h1, he'⟩ | ⟨h1, h2, he'⟩ | ⟨_, _, he'⟩) |
              (⟨_, _, he'⟩ | ⟨h1, h2, he'⟩ | ⟨_, _, he'⟩))
            · exact absurd ⟨t, h1, he'⟩ hst
            · have hrem := L.cyc_edge_inj hr (Nat.mod_lt _ (by omega))
                (edgeEq_trans (edgeEq_comm.mp heq) he')
              left; refine ⟨(t - L.tail.length) / L.cyc.length, ?_, ?_⟩
              · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              · have hdiv := Nat.div_add_mod (t - L.tail.length) L.cyc.length
                rw [Nat.mul_comm] at hdiv; omega
            · exact absurd ⟨2 * L.tail.length + (m + 1) * L.cyc.length - 1 - t, by omega, he'⟩ hst
            · exact absurd ⟨t - 1, by omega, he'⟩ hst
            · have hrem := L.cyc_edge_inj hr (Nat.mod_lt _ (by omega))
                (edgeEq_trans (edgeEq_comm.mp heq) he')
              right; refine ⟨(t - L.tail.length - 1) / L.cyc.length, ?_, ?_⟩
              · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              · have hdiv := Nat.div_add_mod (t - L.tail.length - 1) L.cyc.length
                rw [Nat.mul_comm] at hdiv; omega
            · exact absurd ⟨2 * L.tail.length + m * L.cyc.length - t, by omega, he'⟩ hst
          · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
            · left; right; left
              have hqle : q * L.cyc.length + r < (m + 1) * L.cyc.length := by
                have hmul : (q + 1) * L.cyc.length ≤ (m + 1) * L.cyc.length :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hmul; omega
              refine ⟨by omega, by omega, ?_⟩
              have hm' : (L.tail.length + q * L.cyc.length + r - L.tail.length) % L.cyc.length =
                  r := by
                rw [show L.tail.length + q * L.cyc.length + r - L.tail.length =
                  r + q * L.cyc.length by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
              convert heq using 2; simp [hm']
            · right; right; left
              have hqle : q * L.cyc.length + r < m * L.cyc.length := by
                have hmul : (q + 1) * L.cyc.length ≤ m * L.cyc.length :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hmul; omega
              refine ⟨by omega, by omega, ?_⟩
              have hm' : (L.tail.length + q * L.cyc.length + r + 1 - L.tail.length - 1) %
                  L.cyc.length = r := by
                rw [show L.tail.length + q * L.cyc.length + r + 1 - L.tail.length - 1 =
                  r + q * L.cyc.length by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
              convert heq using 2; simp [hm']
        rw [htr_cy, and_iff_left hadj_uv, hfl t, hfl (t + 1), ne_eq, propext_iff]
        constructor
        · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) hiff
          · have hqle : q * L.cyc.length ≤ m * L.cyc.length := Nat.mul_le_mul_right _ (by omega)
            have hfl1 : (∃ q', q' < m ∧ L.tail.length + q * L.cyc.length + r + 1 =
                  L.tail.length + q' * L.cyc.length + r + 1) ∨
                L.tail.length + m * L.cyc.length + r <
                  L.tail.length + q * L.cyc.length + r + 1 := by
              by_cases hqm : q < m
              · left; exact ⟨q, hqm, rfl⟩
              · right; have hqm' : q = m := by omega
                rw [hqm']; omega
            rcases hiff.mpr hfl1 with ⟨q', _, hqeq⟩ | hgt
            · have hdiv : q * L.cyc.length = q' * L.cyc.length + 1 := by omega
              have hmod := congrArg (· % L.cyc.length) hdiv
              rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt (by omega)] at hmod
              omega
            · omega
          · have hqle : (q + 1) * L.cyc.length ≤ m * L.cyc.length :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hqle
            rcases hiff.mp (Or.inl ⟨q, hq, rfl⟩) with ⟨q', _, hqeq⟩ | hgt
            · have hdiv : q' * L.cyc.length = q * L.cyc.length + 1 := by omega
              have hmod := congrArg (· % L.cyc.length) hdiv
              rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt (by omega)] at hmod
              omega
            · omega
        · intro hne
          by_contra hnot
          apply hne
          constructor
          · rintro (⟨q, hq, rfl⟩ | hgt)
            · exact absurd (Or.inr ⟨q, hq, rfl⟩) hnot
            · right; omega
          · rintro (⟨q, hq, heq_t⟩ | hgt)
            · exact absurd (Or.inl ⟨q, by omega, by omega⟩) hnot
            · by_cases heqm : t = L.tail.length + m * L.cyc.length + r
              · exact absurd (Or.inl ⟨m, Nat.lt_succ_self m, heqm⟩) hnot
              · right; omega
      · have hnf : ∀ s, ¬ L.evenIsFlipped m s u v := by
          intro s h
          rcases h with ⟨i, hi, he, _⟩ | ⟨r, hr, he, _⟩
          · exact hst ⟨i, hi, he⟩
          · exact hcy ⟨r, hr, he⟩
        have hnt : ¬ (∃ j : Fin 2, (L.evenPos m t j = .node u ∧ L.evenPos m (t + 1) j = .node v) ∨
            (L.evenPos m t j = .node v ∧ L.evenPos m (t + 1) j = .node u)) := by
          rw [hex_i, hsol0, hsol1]
          rintro ((⟨h1, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩) |
            (⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩))
          · exact hst ⟨t, h1, he⟩
          · exact hcy ⟨(t - L.tail.length) % L.cyc.length, Nat.mod_lt _ (by omega), he⟩
          · exact hst ⟨2 * L.tail.length + (m + 1) * L.cyc.length - 1 - t, by omega, he⟩
          · exact hst ⟨t - 1, by omega, he⟩
          · exact hcy ⟨(t - L.tail.length - 1) % L.cyc.length, Nat.mod_lt _ (by omega), he⟩
          · exact hst ⟨2 * L.tail.length + m * L.cyc.length - t, by omega, he⟩
        simp [hnt, hnf]
  rw [isWeightUpdate_iff]
  refine ⟨rfl, fun u v ↦ ?_⟩
  classical
  dsimp only [evenGraph]
  have htr := htrav u v
  constructor
  · intro h
    have hne := htr.mp h
    have h12 := (WeightedGraph.isBinaryWeighted_iff _).mp hG.isBinaryWeighted u v h.2
    by_cases h1 : L.evenIsFlipped m t u v <;> by_cases h2 : L.evenIsFlipped m (t + 1) u v
    · exact absurd (propext ⟨fun _ ↦ h2, fun _ ↦ h1⟩) hne
    · simp only [h1, h2, ↓reduceIte]; rcases h12 with hw1 | hw2 <;> omega
    · simp only [h1, h2, ↓reduceIte]
    · exact absurd (propext ⟨fun x ↦ absurd x h1, fun x ↦ absurd x h2⟩) hne
  · intro h
    have hiff : L.evenIsFlipped m t u v ↔ L.evenIsFlipped m (t + 1) u v := by
      by_contra hne
      exact h (htr.mpr (fun heq ↦ hne (by rw [heq])))
    simp only [hiff]

/-- Helper lemma: weight alternation holds at step `(t, t + 1, t + 2)` of `evenLassoTrail hG m`. -/
private theorem evenLasso_alt (hG : G.IsSolitonGraph) (heven : L.cyc.length % 2 = 0)
    {m t : ℕ} (hm : 1 ≤ m) (i : Fin 2) {u v w : N}
    (hu : L.evenPos m t i = .node u) (hv : L.evenPos m (t + 1) i = .node v)
    (hw_pos : L.evenPos m (t + 2) i = .node w) :
    (L.evenGraph hG m t).weight u v ≠ (L.evenGraph hG m (t + 1)).weight v w := by
  have hp := L.tail_pos
  have hw := L.even_weights hG heven
  have hL4 : 4 ≤ L.cyc.length := hw.1
  have hm1 : 1 * L.cyc.length ≤ m * L.cyc.length := Nat.mul_le_mul_right _ hm
  have hml : (m + 1) * L.cyc.length = m * L.cyc.length + L.cyc.length := by
    rw [Nat.add_mul, Nat.one_mul]
  fin_cases i
  · simp only [evenPos, ↓reduceIte] at hu hv hw_pos
    have hlt : t + 2 ≤ 2 * L.tail.length + (m + 1) * L.cyc.length := by
      by_contra hgt; rw [L.evenPos0_wait0 (by omega)] at hw_pos; cases hw_pos
    by_cases h1 : t + 1 < L.tail.length
    · simp only [evenPos0, show t ≤ L.tail.length by omega, show t + 1 ≤ L.tail.length by omega,
        show t + 2 ≤ L.tail.length by omega, ↓reduceDIte] at hu hv hw_pos
      rw [← SolitonPos.node.inj hu, ← SolitonPos.node.inj hv, ← SolitonPos.node.inj hw_pos,
        L.evenGraph_weight_stem hG (by omega), L.evenGraph_weight_stem hG h1,
        hw.2.2.2.2 t (by omega), hw.2.2.2.2 (t + 1) h1]
      split_ifs <;> omega
    · by_cases h2 : t + 1 = L.tail.length
      · simp only [evenPos0, show t ≤ L.tail.length by omega, ↓reduceDIte] at hu
        rw [L.evenPos0_cyc_eq (by omega) (by omega)] at hv hw_pos
        have hm0 : (t + 1 - L.tail.length) % L.cyc.length = 0 := by
          rw [h2, Nat.sub_self, Nat.zero_mod]
        have hm1' : (t + 2 - L.tail.length) % L.cyc.length = 1 := by
          rw [show t + 2 - L.tail.length = 1 by omega, Nat.mod_eq_of_lt (by omega)]
        simp only [hm0] at hv; simp only [hm1'] at hw_pos
        rw [← SolitonPos.node.inj hu, ← SolitonPos.node.inj hv, ← SolitonPos.node.inj hw_pos]
        have hst_e : L.cyc[0]'(by omega) = L.stem[t + 1]'(by rw [L.stem_length]; omega) :=
          L.stem_getElem_last.symm.trans (L.stem_getElem_eq _ _ h2.symm)
        have hcyc_1 : L.cyc[1]'(by omega) =
            L.cyc[(0 + 1) % L.cyc.length]'(Nat.mod_lt _ (by omega)) :=
          L.cyc_getElem_eq _ _ (Nat.mod_eq_of_lt (by omega)).symm
        have he1 : (L.evenGraph hG m t).weight (L.stem[t]'(by rw [L.stem_length]; omega))
            (L.cyc[0]'(by omega)) = 1 := by
          rw [hst_e, L.evenGraph_weight_stem hG (by omega), hw.2.2.2.2 t (by omega)]
          have : ¬ (t = t + 1 ∨ (2 * L.tail.length + m * L.cyc.length - t < t ∧
              t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - t)) := by omega
          simp only [this, ↓reduceIte, show L.tail.length - 1 - t = 0 by omega, Nat.zero_mod]
        have he2 : (L.evenGraph hG m (t + 1)).weight (L.cyc[0]'(by omega))
            (L.cyc[1]'(by omega)) = 2 := by
          rw [hcyc_1, L.evenGraph_weight_cyc hG (by omega), hw.2.2.2.1 0 (by omega)]
          have hnf : ¬ ((∃ q, q < m ∧ t + 1 = L.tail.length + q * L.cyc.length + 0 + 1) ∨
              L.tail.length + m * L.cyc.length + 0 < t + 1) := by
            rintro (⟨q, _, hqeq⟩ | hgt) <;> omega
          simp only [hnf, ↓reduceIte, Nat.zero_mod]
        rw [he1, he2]; omega
      · by_cases h3 : t + 1 < L.tail.length + (m + 1) * L.cyc.length
        · rw [L.evenPos0_cyc_eq (by omega) (by omega)] at hu hv hw_pos
          rw [← SolitonPos.node.inj hu, ← SolitonPos.node.inj hv, ← SolitonPos.node.inj hw_pos]
          set r₁ := (t - L.tail.length) % L.cyc.length
          set r₂ := (t + 1 - L.tail.length) % L.cyc.length
          have hr1 : r₁ < L.cyc.length := Nat.mod_lt _ (by omega)
          have hr2 : r₂ < L.cyc.length := Nat.mod_lt _ (by omega)
          have hm2 : r₂ = (r₁ + 1) % L.cyc.length := by
            dsimp only [r₁, r₂]
            rw [show t + 1 - L.tail.length = (t - L.tail.length) + 1 by omega]
            exact ((Nat.mod_modEq _ _).add_right 1).symm
          have hm3 : (t + 2 - L.tail.length) % L.cyc.length = (r₂ + 1) % L.cyc.length := by
            dsimp only [r₂]
            rw [show t + 2 - L.tail.length = (t + 1 - L.tail.length) + 1 by omega]
            exact ((Nat.mod_modEq _ _).add_right 1).symm
          have hnf_gen : ∀ s, L.tail.length ≤ s → s < L.tail.length + (m + 1) * L.cyc.length →
              ¬ ((∃ q, q < m ∧ s = L.tail.length + q * L.cyc.length +
                    (s - L.tail.length) % L.cyc.length + 1) ∨
                L.tail.length + m * L.cyc.length + (s - L.tail.length) % L.cyc.length < s) := by
            intro s hs1 hs2
            set r := (s - L.tail.length) % L.cyc.length
            have hr : r < L.cyc.length := Nat.mod_lt _ (by omega)
            rintro (⟨q, _, hqeq⟩ | hgt)
            · have hsub : s - L.tail.length = q * L.cyc.length + r + 1 := by omega
              have hmod := congrArg (· % L.cyc.length) hsub
              change r = _ at hmod
              rw [show q * L.cyc.length + r + 1 = (r + 1) + q * L.cyc.length by omega,
                Nat.add_mul_mod_self_right] at hmod
              by_cases hlast : r + 1 = L.cyc.length
              · rw [hlast, Nat.mod_self] at hmod; omega
              · rw [Nat.mod_eq_of_lt (show r + 1 < L.cyc.length by omega)] at hmod; omega
            · have hdiv := Nat.div_add_mod (s - L.tail.length) L.cyc.length
              have hqlt : (s - L.tail.length) / L.cyc.length ≤ m := by
                have := Nat.div_lt_of_lt_mul (m := s - L.tail.length) (n := L.cyc.length)
                  (k := m + 1) (by rw [Nat.mul_comm]; omega)
                omega
              have hmul : (s - L.tail.length) / L.cyc.length * L.cyc.length ≤ m * L.cyc.length :=
                Nat.mul_le_mul_right _ hqlt
              rw [Nat.mul_comm] at hdiv; omega
          have he1 : (L.evenGraph hG m t).weight (L.cyc[r₁]'hr1) (L.cyc[r₂]'hr2) =
              if r₁ % 2 = 0 then 2 else 1 := by
            simp only [hm2]
            rw [L.evenGraph_weight_cyc hG hr1,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (hnf_gen t (by omega) (by omega))),
              hw.2.2.2.1 r₁ hr1]
          have he2 : (L.evenGraph hG m (t + 1)).weight (L.cyc[r₂]'hr2)
              (L.cyc[(t + 2 - L.tail.length) % L.cyc.length]'(Nat.mod_lt _ (by omega))) =
              if r₂ % 2 = 0 then 2 else 1 := by
            simp only [hm3]
            rw [L.evenGraph_weight_cyc hG hr2,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (hnf_gen (t + 1) (by omega) h3)),
              hw.2.2.2.1 r₂ hr2]
          rw [he1, he2]
          have hpar : r₂ % 2 ≠ r₁ % 2 := by
            rw [hm2]
            by_cases hlast : r₁ + 1 = L.cyc.length
            · rw [hlast, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (show r₁ + 1 < L.cyc.length by omega)]; omega
          split_ifs <;> omega
        · by_cases h4 : t + 1 = L.tail.length + (m + 1) * L.cyc.length
          · rw [L.evenPos0_cyc_eq (by omega) (by omega)] at hu hv
            rw [L.evenPos0_stem2_eq (by omega) hlt] at hw_pos
            have hm1' : (t - L.tail.length) % L.cyc.length = L.cyc.length - 1 := by
              have : t - L.tail.length = (L.cyc.length - 1) + m * L.cyc.length := by omega
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hm2' : (t + 1 - L.tail.length) % L.cyc.length = 0 := by
              rw [show t + 1 - L.tail.length = (m + 1) * L.cyc.length by omega, Nat.mul_mod_left]
            have hidx : 2 * L.tail.length + (m + 1) * L.cyc.length - (t + 2) =
                L.tail.length - 1 := by omega
            simp only [hm1'] at hu; simp only [hm2'] at hv; simp only [hidx] at hw_pos
            rw [← SolitonPos.node.inj hu, ← SolitonPos.node.inj hv, ← SolitonPos.node.inj hw_pos]
            have h0mod : L.cyc[0]'(by omega) =
                L.cyc[(L.cyc.length - 1 + 1) % L.cyc.length]'(Nat.mod_lt _ (by omega)) :=
              L.cyc_getElem_eq _ _ (by rw [show L.cyc.length - 1 + 1 = L.cyc.length by omega,
                Nat.mod_self])
            have hnf : ¬ ((∃ q, q < m ∧ t = L.tail.length + q * L.cyc.length +
                  (L.cyc.length - 1) + 1) ∨
                L.tail.length + m * L.cyc.length + (L.cyc.length - 1) < t) := by
              rintro (⟨q, hq, hqeq⟩ | hgt)
              · have : (q + 1) * L.cyc.length ≤ m * L.cyc.length :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at this; omega
              · omega
            have he1 : (L.evenGraph hG m t).weight (L.cyc[L.cyc.length - 1]'(by omega))
                (L.cyc[0]'(by omega)) = 1 := by
              rw [h0mod, L.evenGraph_weight_cyc hG (by omega),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hnf),
                hw.2.2.2.1 (L.cyc.length - 1) (by omega)]
              have : ¬ ((L.cyc.length - 1) % 2 = 0) := by omega
              simp [this]
            have he2 : (L.evenGraph hG m (t + 1)).weight (L.cyc[0]'(by omega))
                (L.stem[L.tail.length - 1]'(by rw [L.stem_length]; omega)) = 2 := by
              rw [(L.evenGraph hG m (t + 1)).weight_symm]
              have hlast_st : L.cyc[0]'(by omega) =
                  L.stem[L.tail.length - 1 + 1]'(by rw [L.stem_length]; omega) :=
                L.stem_getElem_last.symm.trans (L.stem_getElem_eq _ _ (by omega))
              rw [hlast_st, L.evenGraph_weight_stem hG (by omega),
                hw.2.2.2.2 (L.tail.length - 1) (by omega)]
              have hcond : t + 1 = L.tail.length - 1 + 1 ∨
                  (2 * L.tail.length + m * L.cyc.length - (L.tail.length - 1) < t + 1 ∧
                    t + 1 ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - (L.tail.length - 1)) :=
                Or.inr ⟨by omega, by omega⟩
              simp only [hcond, ↓reduceIte, Nat.sub_self, Nat.zero_mod]
            rw [he1, he2]; omega
          · rw [L.evenPos0_stem2_eq (by omega) (by omega)] at hu hv hw_pos
            rw [← SolitonPos.node.inj hu, ← SolitonPos.node.inj hv, ← SolitonPos.node.inj hw_pos]
            set k := 2 * L.tail.length + (m + 1) * L.cyc.length - (t + 2)
            have hk1 : k + 1 < L.tail.length := by omega
            have hidx0 : 2 * L.tail.length + (m + 1) * L.cyc.length - t = k + 2 := by omega
            have hidx1 : 2 * L.tail.length + (m + 1) * L.cyc.length - (t + 1) = k + 1 := by omega
            have hidx2 : 2 * L.tail.length + (m + 1) * L.cyc.length - (t + 2) = k := rfl
            simp only [hidx0, hidx1, hidx2]
            rw [(L.evenGraph hG m t).weight_symm, (L.evenGraph hG m (t + 1)).weight_symm,
              L.evenGraph_weight_stem hG hk1, L.evenGraph_weight_stem hG (by omega),
              hw.2.2.2.2 (k + 1) hk1, hw.2.2.2.2 k (by omega)]
            have hc1 : t = k + 1 + 1 ∨ (2 * L.tail.length + m * L.cyc.length - (k + 1) < t ∧
                t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - (k + 1)) :=
              Or.inr ⟨by omega, by omega⟩
            have hc2 : t + 1 = k + 1 ∨ (2 * L.tail.length + m * L.cyc.length - k < t + 1 ∧
                t + 1 ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - k) :=
              Or.inr ⟨by omega, by omega⟩
            simp only [hc1, hc2, ↓reduceIte]
            split_ifs <;> omega
  · simp only [evenPos, one_ne_zero, ↓reduceIte] at hu hv hw_pos
    have ht_ge1 : 1 ≤ t := by
      by_contra h0; rw [show t = 0 by omega] at hu; simp [evenPos1] at hu
    have hlt : t + 2 ≤ 2 * L.tail.length + m * L.cyc.length + 1 := by
      by_contra hgt; rw [L.evenPos1_wait0 (by omega)] at hw_pos; cases hw_pos
    by_cases h1 : t + 1 < L.tail.length + 1
    · simp only [evenPos1, show t ≠ 0 by omega, show t + 1 ≠ 0 by omega,
        show t ≤ L.tail.length + 1 by omega, show t + 1 ≤ L.tail.length + 1 by omega,
        show t + 2 ≤ L.tail.length + 1 by omega, ↓reduceDIte] at hu hv hw_pos
      rw [← SolitonPos.node.inj hu, ← SolitonPos.node.inj hv, ← SolitonPos.node.inj hw_pos]
      have hts1 : t - 1 + 1 = t := by omega
      have hts2 : t + 1 - 1 = t := by omega
      have hts3 : t + 2 - 1 = t + 1 := by omega
      simp only [hts2, hts3]
      have he1 : (L.evenGraph hG m t).weight (L.stem[t - 1]'(by rw [L.stem_length]; omega))
          (L.stem[t]'(by rw [L.stem_length]; omega)) =
          3 - (if (L.tail.length - 1 - (t - 1)) % 2 = 0 then 1 else 2) := by
        rw [L.stem_getElem_eq (a := t) (b := t - 1 + 1) _ (by rw [L.stem_length]; omega) hts1.symm,
          L.evenGraph_weight_stem hG (by omega), hw.2.2.2.2 (t - 1) (by omega)]
        have hc1 : t = t - 1 + 1 ∨ (2 * L.tail.length + m * L.cyc.length - (t - 1) < t ∧
            t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - (t - 1)) := Or.inl (by omega)
        simp only [hc1, ↓reduceIte]
      have he2 : (L.evenGraph hG m (t + 1)).weight (L.stem[t]'(by rw [L.stem_length]; omega))
          (L.stem[t + 1]'(by rw [L.stem_length]; omega)) =
          3 - (if (L.tail.length - 1 - t) % 2 = 0 then 1 else 2) := by
        rw [L.evenGraph_weight_stem hG (by omega), hw.2.2.2.2 t (by omega)]
        simp
      rw [he1, he2]; split_ifs <;> omega
    · by_cases h2 : t + 1 = L.tail.length + 1
      · simp only [evenPos1, show t ≠ 0 by omega, show t ≤ L.tail.length + 1 by omega,
          ↓reduceDIte] at hu
        rw [L.evenPos1_cyc_eq (by omega) (by omega)] at hv hw_pos
        have hm0 : (t + 1 - L.tail.length - 1) % L.cyc.length = 0 := by
          rw [show t + 1 - L.tail.length - 1 = 0 by omega, Nat.zero_mod]
        have hm1' : (t + 2 - L.tail.length - 1) % L.cyc.length = 1 := by
          rw [show t + 2 - L.tail.length - 1 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
        simp only [hm0] at hv; simp only [hm1'] at hw_pos
        rw [← SolitonPos.node.inj hu, ← SolitonPos.node.inj hv, ← SolitonPos.node.inj hw_pos]
        have hst_e : L.cyc[0]'(by omega) =
            L.stem[t - 1 + 1]'(by rw [L.stem_length]; omega) :=
          L.stem_getElem_last.symm.trans (L.stem_getElem_eq _ _ (by omega))
        have hcyc_1 : L.cyc[1]'(by omega) =
            L.cyc[(0 + 1) % L.cyc.length]'(Nat.mod_lt _ (by omega)) :=
          L.cyc_getElem_eq _ _ (Nat.mod_eq_of_lt (by omega)).symm
        have he1 : (L.evenGraph hG m t).weight (L.stem[t - 1]'(by rw [L.stem_length]; omega))
            (L.cyc[0]'(by omega)) = 2 := by
          rw [hst_e, L.evenGraph_weight_stem hG (by omega), hw.2.2.2.2 (t - 1) (by omega)]
          have hc1 : t = t - 1 + 1 ∨ (2 * L.tail.length + m * L.cyc.length - (t - 1) < t ∧
              t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - (t - 1)) := Or.inl (by omega)
          simp only [hc1, ↓reduceIte, show L.tail.length - 1 - (t - 1) = 0 by omega, Nat.zero_mod]
        have he2 : (L.evenGraph hG m (t + 1)).weight (L.cyc[0]'(by omega))
            (L.cyc[1]'(by omega)) = 1 := by
          rw [hcyc_1, L.evenGraph_weight_cyc hG (by omega), hw.2.2.2.1 0 (by omega)]
          have hc2 : (∃ q, q < m ∧ t + 1 = L.tail.length + q * L.cyc.length + 0 + 1) ∨
              L.tail.length + m * L.cyc.length + 0 < t + 1 := Or.inl ⟨0, by omega, by omega⟩
          simp only [hc2, ↓reduceIte, Nat.zero_mod]
        rw [he1, he2]; omega
      · by_cases h3 : t + 1 < L.tail.length + m * L.cyc.length + 1
        · rw [L.evenPos1_cyc_eq (by omega) (by omega)] at hu hv hw_pos
          rw [← SolitonPos.node.inj hu, ← SolitonPos.node.inj hv, ← SolitonPos.node.inj hw_pos]
          set r₁ := (t - L.tail.length - 1) % L.cyc.length
          set r₂ := (t + 1 - L.tail.length - 1) % L.cyc.length
          have hr1 : r₁ < L.cyc.length := Nat.mod_lt _ (by omega)
          have hr2 : r₂ < L.cyc.length := Nat.mod_lt _ (by omega)
          have hm2 : r₂ = (r₁ + 1) % L.cyc.length := by
            dsimp only [r₁, r₂]
            rw [show t + 1 - L.tail.length - 1 = (t - L.tail.length - 1) + 1 by omega]
            exact ((Nat.mod_modEq _ _).add_right 1).symm
          have hm3 : (t + 2 - L.tail.length - 1) % L.cyc.length = (r₂ + 1) % L.cyc.length := by
            dsimp only [r₂]
            rw [show t + 2 - L.tail.length - 1 = (t + 1 - L.tail.length - 1) + 1 by omega]
            exact ((Nat.mod_modEq _ _).add_right 1).symm
          have hfl1 : (∃ q, q < m ∧ t = L.tail.length + q * L.cyc.length + r₁ + 1) ∨
              L.tail.length + m * L.cyc.length + r₁ < t := by
            left
            refine ⟨(t - L.tail.length - 1) / L.cyc.length,
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega), ?_⟩
            have hdiv := Nat.div_add_mod (t - L.tail.length - 1) L.cyc.length
            rw [Nat.mul_comm] at hdiv; omega
          have hfl2 : (∃ q, q < m ∧ t + 1 = L.tail.length + q * L.cyc.length + r₂ + 1) ∨
              L.tail.length + m * L.cyc.length + r₂ < t + 1 := by
            left
            refine ⟨(t + 1 - L.tail.length - 1) / L.cyc.length,
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega), ?_⟩
            have hdiv := Nat.div_add_mod (t + 1 - L.tail.length - 1) L.cyc.length
            rw [Nat.mul_comm] at hdiv; omega
          have he1 : (L.evenGraph hG m t).weight (L.cyc[r₁]'hr1) (L.cyc[r₂]'hr2) =
              if r₁ % 2 = 0 then 1 else 2 := by
            simp only [hm2]
            rw [L.evenGraph_weight_cyc hG hr1,
              ite_eq_left_iff.mpr (fun h ↦ absurd hfl1 h), hw.2.2.2.1 r₁ hr1]
            split_ifs <;> rfl
          have he2 : (L.evenGraph hG m (t + 1)).weight (L.cyc[r₂]'hr2)
              (L.cyc[(t + 2 - L.tail.length - 1) % L.cyc.length]'(Nat.mod_lt _ (by omega))) =
              if r₂ % 2 = 0 then 1 else 2 := by
            simp only [hm3]
            rw [L.evenGraph_weight_cyc hG hr2,
              ite_eq_left_iff.mpr (fun h ↦ absurd hfl2 h), hw.2.2.2.1 r₂ hr2]
            split_ifs <;> rfl
          rw [he1, he2]
          have hpar : r₂ % 2 ≠ r₁ % 2 := by
            rw [hm2]
            by_cases hlast : r₁ + 1 = L.cyc.length
            · rw [hlast, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (show r₁ + 1 < L.cyc.length by omega)]; omega
          split_ifs <;> omega
        · by_cases h4 : t + 1 = L.tail.length + m * L.cyc.length + 1
          · rw [L.evenPos1_cyc_eq (by omega) (by omega)] at hu hv
            rw [L.evenPos1_stem2_eq (by omega) hlt] at hw_pos
            have hml_sub : m * L.cyc.length = (m - 1) * L.cyc.length + L.cyc.length := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega]
              rw [Nat.add_mul, Nat.one_mul]
            have hm1' : (t - L.tail.length - 1) % L.cyc.length = L.cyc.length - 1 := by
              have : t - L.tail.length - 1 = (L.cyc.length - 1) + (m - 1) * L.cyc.length := by
                omega
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hm2' : (t + 1 - L.tail.length - 1) % L.cyc.length = 0 := by
              rw [show t + 1 - L.tail.length - 1 = m * L.cyc.length by omega, Nat.mul_mod_left]
            have hidx : 2 * L.tail.length + m * L.cyc.length + 1 - (t + 2) =
                L.tail.length - 1 := by omega
            simp only [hm1'] at hu; simp only [hm2'] at hv; simp only [hidx] at hw_pos
            rw [← SolitonPos.node.inj hu, ← SolitonPos.node.inj hv, ← SolitonPos.node.inj hw_pos]
            have h0mod : L.cyc[0]'(by omega) =
                L.cyc[(L.cyc.length - 1 + 1) % L.cyc.length]'(Nat.mod_lt _ (by omega)) :=
              L.cyc_getElem_eq _ _ (by rw [show L.cyc.length - 1 + 1 = L.cyc.length by omega,
                Nat.mod_self])
            have he1 : (L.evenGraph hG m t).weight (L.cyc[L.cyc.length - 1]'(by omega))
                (L.cyc[0]'(by omega)) = 2 := by
              have hfl1 : (∃ q, q < m ∧ t = L.tail.length + q * L.cyc.length +
                    (L.cyc.length - 1) + 1) ∨
                  L.tail.length + m * L.cyc.length + (L.cyc.length - 1) < t :=
                Or.inl ⟨m - 1, by omega, by omega⟩
              rw [h0mod, L.evenGraph_weight_cyc hG (by omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd hfl1 h),
                hw.2.2.2.1 (L.cyc.length - 1) (by omega)]
              have : ¬ ((L.cyc.length - 1) % 2 = 0) := by omega
              simp [this]
            have he2 : (L.evenGraph hG m (t + 1)).weight (L.cyc[0]'(by omega))
                (L.stem[L.tail.length - 1]'(by rw [L.stem_length]; omega)) = 1 := by
              rw [(L.evenGraph hG m (t + 1)).weight_symm]
              have hlast_st : L.cyc[0]'(by omega) =
                  L.stem[L.tail.length - 1 + 1]'(by rw [L.stem_length]; omega) :=
                L.stem_getElem_last.symm.trans (L.stem_getElem_eq _ _ (by omega))
              rw [hlast_st, L.evenGraph_weight_stem hG (by omega),
                hw.2.2.2.2 (L.tail.length - 1) (by omega)]
              have hnf : ¬ (t + 1 = L.tail.length - 1 + 1 ∨
                  (2 * L.tail.length + m * L.cyc.length - (L.tail.length - 1) < t + 1 ∧
                    t + 1 ≤
                      2 * L.tail.length + (m + 1) * L.cyc.length - 1 - (L.tail.length - 1))) := by
                rintro (h | ⟨h', _⟩) <;> omega
              simp only [hnf, ↓reduceIte, Nat.sub_self, Nat.zero_mod]
            rw [he1, he2]; omega
          · rw [L.evenPos1_stem2_eq (by omega) (by omega)] at hu hv hw_pos
            rw [← SolitonPos.node.inj hu, ← SolitonPos.node.inj hv, ← SolitonPos.node.inj hw_pos]
            set k := 2 * L.tail.length + m * L.cyc.length + 1 - (t + 2)
            have hk1 : k + 1 < L.tail.length := by omega
            have hidx0 : 2 * L.tail.length + m * L.cyc.length + 1 - t = k + 2 := by omega
            have hidx1 : 2 * L.tail.length + m * L.cyc.length + 1 - (t + 1) = k + 1 := by omega
            have hidx2 : 2 * L.tail.length + m * L.cyc.length + 1 - (t + 2) = k := rfl
            simp only [hidx0, hidx1, hidx2]
            rw [(L.evenGraph hG m t).weight_symm, (L.evenGraph hG m (t + 1)).weight_symm,
              L.evenGraph_weight_stem hG hk1, L.evenGraph_weight_stem hG (by omega),
              hw.2.2.2.2 (k + 1) hk1, hw.2.2.2.2 k (by omega)]
            have hnf1 : ¬ (t = k + 1 + 1 ∨ (2 * L.tail.length + m * L.cyc.length - (k + 1) < t ∧
                t ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - (k + 1))) := by omega
            have hnf2 : ¬ (t + 1 = k + 1 ∨ (2 * L.tail.length + m * L.cyc.length - k < t + 1 ∧
                t + 1 ≤ 2 * L.tail.length + (m + 1) * L.cyc.length - 1 - k)) := by omega
            simp only [hnf1, hnf2, ↓reduceIte]
            split_ifs <;> omega

/-- Verification that `evenLassoTrail hG m` is a total legal configuration trail for
`(u₀, u₀) ‖_1 (u₀, u₀)⊥` whenever `m ≥ 1` and `L.cyc.length` is even. -/
private theorem evenLassoTrail_isTotalLegal (hG : G.IsSolitonGraph)
    (heven : L.cyc.length % 2 = 0) {m : ℕ} (hm : 1 ≤ m) :
    IsTotalLegalConfigTrail G
      (Burst.pair (L.tail[0]'(by have := L.tail_pos; omega),
        L.tail[0]'(by have := L.tail_pos; omega)) 1
        (L.tail[0]'(by have := L.tail_pos; omega),
          L.tail[0]'(by have := L.tail_pos; omega)))
      (L.evenLassoTrail hG m) := by
  have hp := L.tail_pos
  have hL4 : 4 ≤ L.cyc.length := (L.even_weights hG heven).1
  set u₀ := L.tail[0]'(by omega)
  set b := Burst.pair (u₀, u₀) 1 (u₀, u₀)
  set C := L.evenLassoTrail hG m
  have hClen : C.length = 2 * L.tail.length + (m + 1) * L.cyc.length + 2 :=
    L.evenLassoTrail_length hG m
  have hCget : ∀ t (ht : t < C.length), C[t]'ht = ⟨L.evenGraph hG m t, L.evenPos m t⟩ := by
    intro t ht; simp [C, evenLassoTrail]
  have hbin_t : ∀ t, (L.evenGraph hG m t).IsBinaryWeighted := by
    intro t
    rw [WeightedGraph.isBinaryWeighted_iff]
    intro u v hadj
    classical
    dsimp only [evenGraph]
    have h12 := (WeightedGraph.isBinaryWeighted_iff _).mp hG.isBinaryWeighted u v hadj
    split_ifs <;> rcases h12 with h1 | h2 <;> omega
  have hfin_b : ∀ i : Fin b.length,
      i = ⟨0, Nat.zero_lt_succ 1⟩ ∨ i = ⟨1, Nat.lt_succ_self 1⟩ := by
    rintro ⟨idx, hk⟩
    have : b.length = 2 := rfl
    rcases (show idx = 0 ∨ idx = 1 by omega) with rfl | rfl <;> simp
  have hpot_step : ∀ t (ht : t + 1 < C.length),
      IsPotentialSuccessor G b (L.evenPos m t) (L.evenPos m (t + 1)) := by
    intro t ht
    rw [isPotentialSuccessor_iff]
    intro i
    rcases hfin_b i with rfl | rfl
    · simp only [evenPos, ↓reduceIte]
      by_cases hlt0 : t < 2 * L.tail.length + (m + 1) * L.cyc.length
      · obtain ⟨u, v, hu, hv, hadj, _⟩ := L.evenPos0_step_edge hlt0
        rw [hu, hv]; exact Or.inl ⟨v, hadj, rfl⟩
      · have hteq : t = 2 * L.tail.length + (m + 1) * L.cyc.length := by omega
        subst hteq
        have hu : L.evenPos0 m (2 * L.tail.length + (m + 1) * L.cyc.length) = .node u₀ := by
          rw [L.evenPos0_stem2_eq (by omega) le_rfl]
          have : 2 * L.tail.length + (m + 1) * L.cyc.length -
              (2 * L.tail.length + (m + 1) * L.cyc.length) = 0 := Nat.sub_self _
          simp only [this, L.stem_getElem_lt (i := 0) (by omega)]; rfl
        rw [hu, L.evenPos0_wait0 (by omega)]; right
        exact ⟨(congrArg Prod.snd (Burst.pair_symbol_zero (u₀, u₀) 1 (u₀, u₀))).symm, rfl⟩
    · simp only [evenPos, one_ne_zero, ↓reduceIte]
      by_cases ht0 : t = 0
      · subst ht0
        have h0 : L.evenPos1 m 0 = .wait 1 := by simp [evenPos1]
        have h1 : L.evenPos1 m 1 = .node u₀ := by
          simp only [evenPos1, one_ne_zero, ↓reduceDIte, show 1 ≤ L.tail.length + 1 by omega,
            Nat.sub_self, L.stem_getElem_lt (i := 0) (by omega)]; rfl
        rw [h0, h1]
        exact congrArg SolitonPos.node
          (congrArg Prod.fst (Burst.pair_symbol_one (u₀, u₀) 1 (u₀, u₀))).symm
      · by_cases hlt1 : t < 2 * L.tail.length + m * L.cyc.length + 1
        · obtain ⟨u, v, hu, hv, hadj, _⟩ := L.evenPos1_step_edge (by omega) hlt1
          rw [hu, hv]; exact Or.inl ⟨v, hadj, rfl⟩
        · by_cases hteq : t = 2 * L.tail.length + m * L.cyc.length + 1
          · subst hteq
            have hu : L.evenPos1 m (2 * L.tail.length + m * L.cyc.length + 1) = .node u₀ := by
              rw [L.evenPos1_stem2_eq (by omega) le_rfl]
              have : 2 * L.tail.length + m * L.cyc.length + 1 -
                  (2 * L.tail.length + m * L.cyc.length + 1) = 0 := Nat.sub_self _
              simp only [this, L.stem_getElem_lt (i := 0) (by omega)]; rfl
            rw [hu, L.evenPos1_wait0 (by omega)]; right
            exact ⟨(congrArg Prod.snd (Burst.pair_symbol_one (u₀, u₀) 1 (u₀, u₀))).symm, rfl⟩
          · rw [L.evenPos1_wait0 (t := t) (by omega), L.evenPos1_wait0 (t := t + 1) (by omega)]
  rw [isTotalLegalConfigTrail_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine {
      nonempty := by rw [hClen]; omega
      all_config := fun c hc ↦ by
        rw [List.mem_iff_getElem] at hc
        rcases hc with ⟨t, ht, rfl⟩
        rw [hCget t ht, isConfigurationFor_iff]
        exact ⟨rfl, hbin_t t⟩
      init := by
        rw [hCget 0 (by rw [hClen]; omega)]
        apply Configuration.ext
        · dsimp only
          apply WeightedGraph.ext
          · rfl
          · funext u v
            classical
            dsimp only [evenGraph]
            have hnf : ¬ L.evenIsFlipped m 0 u v := by
              rintro (⟨i, _, _, h | ⟨h1, _⟩⟩ | ⟨r, _, _, ⟨q, _, h⟩ | h⟩) <;> omega
            simp [hnf]
        · funext i
          rcases hfin_b i with rfl | rfl
          · simp only [evenPos, evenPos0, ↓reduceIte, Nat.zero_le, ↓reduceDIte,
              L.stem_getElem_lt (i := 0) (by omega)]
            rw [initialPosMap_eq, Burst.arrivalTime_zero]
            simp only [↓reduceIte]
            exact congrArg SolitonPos.node
              (congrArg Prod.fst (Burst.pair_symbol_zero (u₀, u₀) 1 (u₀, u₀))).symm
          · simp only [evenPos, evenPos1, one_ne_zero, ↓reduceIte, ↓reduceDIte]
            rw [initialPosMap_eq]
            have h1 : b.arrivalTime ⟨1, Nat.lt_succ_self 1⟩ = 1 := Burst.pair_arrivalTime_one _ 1 _
            rw [h1]; simp
      step_one := fun h1 ↦ by
        rw [hCget 0 _, hCget 1 h1]
        refine ⟨hpot_step 0 h1, fun i v hv ↦ ?_, L.evenLasso_weightUpdate hG heven hm (by omega)⟩
        rcases hfin_b i with rfl | rfl
        · obtain ⟨_, w, _, hw, _, _⟩ := L.evenPos0_step_edge (m := m) (t := 0) (by omega)
          exact ⟨w, hw⟩
        · simp [evenPos, evenPos1] at hv
      step_ge_two := fun j hj hj2 ↦ by
        have hm1 : L.cyc.length ≤ m * L.cyc.length := by
          simpa using Nat.mul_le_mul_right L.cyc.length hm
        have hml : (m + 1) * L.cyc.length = m * L.cyc.length + L.cyc.length := by
          rw [Nat.add_mul, Nat.one_mul]
        set t := j - 2; have hj_eq : j = t + 2 := by omega
        have ht1 : t + 2 - 1 = t + 1 := rfl; have ht2 : t + 2 - 2 = t := rfl
        rw [hCget (j - 2) (by omega), hCget (j - 1) (by omega), hCget j hj]
        simp only [hj_eq, ht1, ht2]
        refine ⟨?_, hpot_step (t + 1) (by omega), ?_, ?_, ?_, ?_,
          L.evenLasso_weightUpdate hG heven hm (by omega)⟩
        · intro hfin
          exact L.evenPos0_ne_wait0 (by omega)
            ((isFinalPosMap_iff _).mp hfin ⟨0, Nat.zero_lt_succ 1⟩)
        · intro i v _ _ hw1
          rcases hfin_b i with rfl | rfl
          · exact absurd hw1 L.evenPos0_ne_wait_one
          · simp only [evenPos, one_ne_zero, ↓reduceIte] at hw1 ⊢
            have ht0 : t = 0 := L.evenPos1_eq_wait_one hw1
            rw [ht0]
            obtain ⟨_, w, _, hw, _, _⟩ := L.evenPos1_step_edge (m := m) (t := 1) le_rfl (by omega)
            exact ⟨w, hw⟩
        · intro i v hv1 hex _ ⟨w, hw⟩
          rcases hfin_b i with rfl | rfl
          · simp only [evenPos, ↓reduceIte] at hv1 hw ⊢
            have ht_end : t + 1 = 2 * L.tail.length + (m + 1) * L.cyc.length := by
              by_contra hne
              have hlt0 : t + 1 < 2 * L.tail.length + (m + 1) * L.cyc.length := by
                by_contra hge; rw [L.evenPos0_wait0 (by omega)] at hv1; cases hv1
              have hint_v : G.IsInterior v := by
                by_cases h1 : t + 1 < L.tail.length
                · simp only [evenPos0, show t + 1 ≤ L.tail.length by omega, ↓reduceDIte] at hv1
                  rw [← SolitonPos.node.inj hv1, L.stem_getElem_lt h1]
                  exact L.tail_mid_isInterior hG (by omega) h1
                · by_cases h2 : t + 1 ≤ L.tail.length + (m + 1) * L.cyc.length
                  · rw [L.evenPos0_cyc_eq (by omega) h2] at hv1
                    rw [← SolitonPos.node.inj hv1]
                    exact L.cyc_isInterior hG (Nat.mod_lt _ (by omega))
                  · rw [L.evenPos0_stem2_eq (by omega) (by omega)] at hv1
                    rw [← SolitonPos.node.inj hv1, L.stem_getElem_lt (by omega)]
                    exact L.tail_mid_isInterior hG (by omega) (by omega)
              rw [WeightedGraph.isExterior_iff] at hex
              rw [WeightedGraph.isInterior_iff] at hint_v; omega
            exact L.evenPos0_wait0 (by omega)
          · simp only [evenPos, one_ne_zero, ↓reduceIte] at hv1 hw ⊢
            have ht_ge1 : 1 ≤ t := by
              by_contra h0; rw [show t = 0 by omega] at hw; simp [evenPos1] at hw
            have ht_end : t + 1 = 2 * L.tail.length + m * L.cyc.length + 1 := by
              by_contra hne
              have hlt1 : t + 1 < 2 * L.tail.length + m * L.cyc.length + 1 := by
                by_contra hge; rw [L.evenPos1_wait0 (by omega)] at hv1; cases hv1
              have hint_v : G.IsInterior v := by
                by_cases h1 : t + 1 < L.tail.length + 1
                · simp only [evenPos1, show t + 1 ≠ 0 by omega,
                    show t + 1 ≤ L.tail.length + 1 by omega, ↓reduceDIte] at hv1
                  rw [← SolitonPos.node.inj hv1, L.stem_getElem_lt (by omega)]
                  exact L.tail_mid_isInterior hG (by omega) (by omega)
                · by_cases h2 : t + 1 ≤ L.tail.length + m * L.cyc.length + 1
                  · rw [L.evenPos1_cyc_eq (by omega) h2] at hv1
                    rw [← SolitonPos.node.inj hv1]
                    exact L.cyc_isInterior hG (Nat.mod_lt _ (by omega))
                  · rw [L.evenPos1_stem2_eq (by omega) (by omega)] at hv1
                    rw [← SolitonPos.node.inj hv1, L.stem_getElem_lt (by omega)]
                    exact L.tail_mid_isInterior hG (by omega) (by omega)
              rw [WeightedGraph.isExterior_iff] at hex
              rw [WeightedGraph.isInterior_iff] at hint_v; omega
            exact L.evenPos1_wait0 (by omega)
        · intro i u v w hu hv _ hw_pos
          exact L.evenLasso_alt hG heven hm i hu hv hw_pos
        · intro i hne0
          rcases hfin_b i with rfl | rfl
          · simp only [evenPos, ↓reduceIte] at hne0 ⊢
            have hle : t + 2 ≤ 2 * L.tail.length + (m + 1) * L.cyc.length := by
              by_contra hgt; exact hne0 (L.evenPos0_wait0 (by omega))
            constructor
            · obtain ⟨u, v, hu, hv, hadj, _⟩ :=
                L.evenPos0_step_edge (m := m) (t := t + 1) (by omega)
              rw [hu, hv]; intro h
              exact G.graph.loopless.irrefl u (SolitonPos.node.inj h ▸ hadj)
            · by_cases h1 : t + 2 ≤ L.tail.length
              · simp only [evenPos0, show t ≤ L.tail.length by omega, h1, ↓reduceDIte]
                intro h; have := L.stem_inj (by rw [L.stem_length]; omega)
                  (by rw [L.stem_length]; omega) (SolitonPos.node.inj h); omega
              · by_cases h2 : t + 1 = L.tail.length
                · rw [L.evenPos0_cyc_eq (t := t + 2) (by omega) (by omega)]
                  simp only [evenPos0, show t ≤ L.tail.length by omega, ↓reduceDIte,
                    L.stem_getElem_lt (i := t) (by omega)]
                  intro h; exact L.tail_disjoint_cyc (by omega) (Nat.mod_lt _ (by omega))
                    (SolitonPos.node.inj h).symm
                · by_cases h3 : t + 2 ≤ L.tail.length + (m + 1) * L.cyc.length
                  · rw [L.evenPos0_cyc_eq (t := t + 2) (by omega) h3,
                      L.evenPos0_cyc_eq (t := t) (by omega) (by omega)]
                    intro h
                    have hidx := L.cyc_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                      (SolitonPos.node.inj h)
                    have hm' : (t + 2 - L.tail.length) % L.cyc.length =
                        ((t - L.tail.length) % L.cyc.length + 2) % L.cyc.length := by
                      rw [show t + 2 - L.tail.length = (t - L.tail.length) + 2 by omega]
                      exact ((Nat.mod_modEq _ _).add_right 2).symm
                    rw [hm'] at hidx
                    exact mod_add_two_ne hL4 (Nat.mod_lt _ (by omega)) hidx
                  · by_cases h4 : t + 1 = L.tail.length + (m + 1) * L.cyc.length
                    · rw [L.evenPos0_stem2_eq (t := t + 2) (by omega) hle,
                        L.evenPos0_cyc_eq (t := t) (by omega) (by omega),
                        L.stem_getElem_lt (by omega)]
                      intro h; exact L.tail_disjoint_cyc (by omega) (Nat.mod_lt _ (by omega))
                        (SolitonPos.node.inj h)
                    · rw [L.evenPos0_stem2_eq (t := t + 2) (by omega) hle,
                        L.evenPos0_stem2_eq (t := t) (by omega) (by omega)]
                      intro h; have := L.stem_inj (by rw [L.stem_length]; omega)
                        (by rw [L.stem_length]; omega) (SolitonPos.node.inj h); omega
          · simp only [evenPos, one_ne_zero, ↓reduceIte] at hne0 ⊢
            have hle : t + 2 ≤ 2 * L.tail.length + m * L.cyc.length + 1 := by
              by_contra hgt; exact hne0 (L.evenPos1_wait0 (by omega))
            constructor
            · obtain ⟨u, v, hu, hv, hadj, _⟩ :=
                L.evenPos1_step_edge (m := m) (t := t + 1) (by omega) (by omega)
              rw [hu, hv]; intro h
              exact G.graph.loopless.irrefl u (SolitonPos.node.inj h ▸ hadj)
            · by_cases ht0 : t = 0
              · rw [ht0]
                have h0 : L.evenPos1 m 0 = .wait 1 := by simp [evenPos1]
                obtain ⟨_, v, _, hv, _, _⟩ :=
                  L.evenPos1_step_edge (m := m) (t := 1) le_rfl (by omega)
                rw [h0, hv]; intro h; cases h
              · by_cases h1 : t + 2 ≤ L.tail.length + 1
                · simp only [evenPos1, ht0, show t ≤ L.tail.length + 1 by omega, h1, ↓reduceDIte]
                  intro h; have := L.stem_inj (by rw [L.stem_length]; omega)
                    (by rw [L.stem_length]; omega) (SolitonPos.node.inj h); omega
                · by_cases h2 : t + 1 = L.tail.length + 1
                  · rw [L.evenPos1_cyc_eq (t := t + 2) (by omega) (by omega)]
                    simp only [evenPos1, ht0, show t ≤ L.tail.length + 1 by omega, ↓reduceDIte,
                      L.stem_getElem_lt (i := t - 1) (by omega)]
                    intro h; exact L.tail_disjoint_cyc (by omega) (Nat.mod_lt _ (by omega))
                      (SolitonPos.node.inj h).symm
                  · by_cases h3 : t + 2 ≤ L.tail.length + m * L.cyc.length + 1
                    · rw [L.evenPos1_cyc_eq (t := t + 2) (by omega) h3,
                        L.evenPos1_cyc_eq (t := t) (by omega) (by omega)]
                      intro h
                      have hidx := L.cyc_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                        (SolitonPos.node.inj h)
                      have hm' : (t + 2 - L.tail.length - 1) % L.cyc.length =
                          ((t - L.tail.length - 1) % L.cyc.length + 2) % L.cyc.length := by
                        rw [show t + 2 - L.tail.length - 1 = (t - L.tail.length - 1) + 2 by omega]
                        exact ((Nat.mod_modEq _ _).add_right 2).symm
                      rw [hm'] at hidx
                      exact mod_add_two_ne hL4 (Nat.mod_lt _ (by omega)) hidx
                    · by_cases h4 : t + 1 = L.tail.length + m * L.cyc.length + 1
                      · rw [L.evenPos1_stem2_eq (t := t + 2) (by omega) hle,
                          L.evenPos1_cyc_eq (t := t) (by omega) (by omega),
                          L.stem_getElem_lt (by omega)]
                        intro h; exact L.tail_disjoint_cyc (by omega) (Nat.mod_lt _ (by omega))
                          (SolitonPos.node.inj h)
                      · rw [L.evenPos1_stem2_eq (t := t + 2) (by omega) hle,
                          L.evenPos1_stem2_eq (t := t) (by omega) (by omega)]
                        intro h; have := L.stem_inj (by rw [L.stem_length]; omega)
                          (by rw [L.stem_length]; omega) (SolitonPos.node.inj h); omega
    }
  · rw [isLegalTrail_iff]
    intro j hj hj1
    set t := j - 1
    have hj_eq : j = t + 1 := by omega
    rw [hCget (j - 1) (by omega), hCget j hj]
    simp only [hj_eq]
    have hml : (m + 1) * L.cyc.length = m * L.cyc.length + L.cyc.length := by
      rw [Nat.add_mul, Nat.one_mul]
    have hpos_ne : ∀ v, L.evenPos0 m t = .node v → L.evenPos1 m t = .node v → False := by
      intro v h0 h1
      have ht_pos : 1 ≤ t := by
        by_contra hlt; rw [show t = 0 by omega] at h1; simp [evenPos1] at h1
      have ht_le : t ≤ 2 * L.tail.length + m * L.cyc.length + 1 := by
        by_contra hgt; rw [L.evenPos1_wait0 (by omega)] at h1; cases h1
      by_cases ha : t ≤ L.tail.length
      · simp only [evenPos0, ha, ↓reduceDIte] at h0
        simp only [evenPos1, show t ≠ 0 by omega, show t ≤ L.tail.length + 1 by omega,
          ↓reduceDIte] at h1
        have := L.stem_inj (by rw [L.stem_length]; omega) (by rw [L.stem_length]; omega)
          (SolitonPos.node.inj (h0.trans h1.symm)); omega
      · by_cases hb : t = L.tail.length + 1
        · rw [hb] at h0 h1
          rw [L.evenPos0_cyc_eq (by omega) (by omega)] at h0
          rw [L.evenPos1_cyc_eq le_rfl (by omega)] at h1
          have hm1 : (L.tail.length + 1 - L.tail.length) % L.cyc.length = 1 := by
            rw [show L.tail.length + 1 - L.tail.length = 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have hm0 : (L.tail.length + 1 - L.tail.length - 1) % L.cyc.length = 0 := by
            rw [show L.tail.length + 1 - L.tail.length - 1 = 0 by omega, Nat.zero_mod]
          simp only [hm1] at h0; simp only [hm0] at h1
          have := L.cyc_inj (by omega) (by omega) (SolitonPos.node.inj (h0.trans h1.symm)); omega
        · by_cases hc : t ≤ L.tail.length + m * L.cyc.length + 1
          · rw [L.evenPos0_cyc_eq (by omega) (by omega)] at h0
            rw [L.evenPos1_cyc_eq (by omega) hc] at h1
            have hidx := L.cyc_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
              (SolitonPos.node.inj (h0.trans h1.symm))
            have hm' : (t - L.tail.length) % L.cyc.length =
                ((t - L.tail.length - 1) % L.cyc.length + 1) % L.cyc.length := by
              rw [show t - L.tail.length = (t - L.tail.length - 1) + 1 by omega]
              exact ((Nat.mod_modEq _ _).add_right 1).symm
            rw [hm'] at hidx; exact mod_add_one_ne (by omega) (Nat.mod_lt _ (by omega)) hidx
          · rw [L.evenPos1_stem2_eq (by omega) ht_le, L.stem_getElem_lt (by omega)] at h1
            by_cases hd : t ≤ L.tail.length + (m + 1) * L.cyc.length
            · rw [L.evenPos0_cyc_eq (by omega) hd] at h0
              exact L.tail_disjoint_cyc (by omega) (Nat.mod_lt _ (by omega))
                (SolitonPos.node.inj (h1.trans h0.symm))
            · rw [L.evenPos0_stem2_eq (by omega) (by omega)] at h0
              rw [← L.stem_getElem_lt (by omega)] at h1
              have := L.stem_inj (by rw [L.stem_length]; omega) (by rw [L.stem_length]; omega)
                (SolitonPos.node.inj (h0.trans h1.symm)); omega
    have hno_swap : ∀ u v, L.evenPos0 m t = .node u → L.evenPos1 m t = .node v →
        L.evenPos0 m (t + 1) = .node v → L.evenPos1 m (t + 1) = .node u → False := by
      intro u v _ h1 h0' h1'
      have ht_pos : 1 ≤ t := by
        by_contra hlt; rw [show t = 0 by omega] at h1; simp [evenPos1] at h1
      have ht_lt : t < 2 * L.tail.length + m * L.cyc.length + 1 := by
        by_contra hge; rw [L.evenPos1_wait0 (by omega)] at h1'; cases h1'
      have h01 : L.evenPos0 m (t + 1) = L.evenPos1 m t := h0'.trans h1.symm
      by_cases ha : t + 1 ≤ L.tail.length
      · simp only [evenPos0, ha, ↓reduceDIte] at h01
        simp only [evenPos1, show t ≠ 0 by omega, show t ≤ L.tail.length + 1 by omega,
          ↓reduceDIte] at h01
        have := L.stem_inj (by rw [L.stem_length]; omega) (by rw [L.stem_length]; omega)
          (SolitonPos.node.inj h01)
        omega
      · by_cases hb : t = L.tail.length
        · rw [hb] at h01
          rw [L.evenPos0_cyc_eq (by omega) (by omega)] at h01
          simp only [evenPos1, show L.tail.length ≠ 0 by omega,
            show L.tail.length ≤ L.tail.length + 1 by omega, ↓reduceDIte,
            L.stem_getElem_lt (i := L.tail.length - 1) (by omega)] at h01
          exact L.tail_disjoint_cyc (a := L.tail.length - 1) (by omega) (Nat.mod_lt _ (by omega))
            (SolitonPos.node.inj h01).symm
        · by_cases hc : t ≤ L.tail.length + m * L.cyc.length + 1
          · rw [L.evenPos0_cyc_eq (by omega) (by omega)] at h01
            rw [L.evenPos1_cyc_eq (by omega) hc] at h01
            have hidx := L.cyc_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
              (SolitonPos.node.inj h01)
            have hm' : (t + 1 - L.tail.length) % L.cyc.length =
                ((t - L.tail.length - 1) % L.cyc.length + 2) % L.cyc.length := by
              rw [show t + 1 - L.tail.length = (t - L.tail.length - 1) + 2 by omega]
              exact ((Nat.mod_modEq _ _).add_right 2).symm
            rw [hm'] at hidx
            exact mod_add_two_ne hL4 (Nat.mod_lt _ (by omega)) hidx
          · rw [L.evenPos1_stem2_eq (by omega) (by omega), L.stem_getElem_lt (by omega)] at h01
            by_cases hd : t + 1 ≤ L.tail.length + (m + 1) * L.cyc.length
            · rw [L.evenPos0_cyc_eq (by omega) hd] at h01
              exact L.tail_disjoint_cyc (by omega) (Nat.mod_lt _ (by omega))
                (SolitonPos.node.inj h01).symm
            · rw [L.evenPos0_stem2_eq (by omega) (by omega)] at h01
              rw [← L.stem_getElem_lt (by omega)] at h01
              have := L.stem_inj (by rw [L.stem_length]; omega) (by rw [L.stem_length]; omega)
                (SolitonPos.node.inj h01)
              omega
    constructor
    · intro i i' v hne hi hi'
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hne
      · exact absurd (hpos_ne v hi hi') id
      · exact absurd (hpos_ne v hi' hi) id
      · exact absurd rfl hne
    · intro i i' u v hi hi' hadj
      by_cases heq_i : i = i'
      · subst heq_i
        have : u = v := SolitonPos.node.inj (hi.symm.trans hi')
        subst this; exact absurd hadj (G.graph.loopless.irrefl u)
      · fin_cases i <;> fin_cases i'
        · exact absurd rfl heq_i
        · by_contra hboth; push Not at hboth
          exact hno_swap u v hi hi' hboth.1 hboth.2
        · by_contra hboth; push Not at hboth
          exact hno_swap v u hi' hi hboth.2 hboth.1
        · exact absurd rfl heq_i
  · rw [isTotalTrail_iff]
    have hne : C ≠ [] := by intro h; rw [h] at hClen; simp at hClen
    refine ⟨hne, ?_⟩
    rw [isFinalPosMap_iff]
    intro i
    rcases hfin_b i with rfl | rfl
    · rw [List.getLast_eq_getElem, hCget (C.length - 1) (by omega)]
      simp only [evenPos, ↓reduceIte]
      exact L.evenPos0_wait0 (by omega)
    · rw [List.getLast_eq_getElem, hCget (C.length - 1) (by omega)]
      have hml : (m + 1) * L.cyc.length = m * L.cyc.length + L.cyc.length := by
        rw [Nat.add_mul, Nat.one_mul]
      simp only [evenPos, one_ne_zero, ↓reduceIte]
      exact L.evenPos1_wait0 (by omega)

/-- An even-cycle alternating lasso implies `¬ G.IsStronglyDeterministic`. -/
public theorem not_stronglyDeterministic_of_evenLasso (hG : G.IsSolitonGraph)
    (heven : L.cyc.length % 2 = 0) : ¬ G.IsStronglyDeterministic := by
  intro hdet
  rw [WeightedGraph.isStronglyDeterministic_iff] at hdet
  let u₀ := L.tail[0]'(by have := L.tail_pos; omega)
  let b := Burst.pair (u₀, u₀) 1 (u₀, u₀)
  have hb_for : IsBurstFor G b := by
    rw [isBurstFor_iff]
    rintro ⟨idx, hk⟩
    have : b.length = 2 := rfl
    rcases (show idx = 0 ∨ idx = 1 by omega) with rfl | rfl
    · rw [Burst.pair_symbol_zero]; exact ⟨L.first_exterior, L.first_exterior⟩
    · rw [Burst.pair_symbol_one]; exact ⟨L.first_exterior, L.first_exterior⟩
  have htr1 := L.evenLassoTrail_isTotalLegal hG heven (m := 1) le_rfl
  have htr2 := L.evenLassoTrail_isTotalLegal hG heven (m := 2) (by omega)
  have hB_for : IsBurstSetFor G {b} :=
    (isBurstSetFor_iff G {b}).mpr fun _ h ↦ by
      rw [Set.mem_singleton_iff] at h; subst h; exact hb_for
  have hauto := (automatonIsStronglyDeterministic_iff G {b}).mp (hdet {b} hB_for)
  have heq : L.evenLassoTrail hG 1 = L.evenLassoTrail hG 2 :=
    hauto G (self_mem_states _ _) b (Set.mem_singleton b) _ _ htr1 htr2
  have hlen_eq := congrArg List.length heq
  rw [L.evenLassoTrail_length hG 1, L.evenLassoTrail_length hG 2] at hlen_eq
  have hL := L.cyc_ge_three
  omega

end AlternatingLasso

/-- Any soliton graph containing an alternating lasso (odd or even) is not strongly
deterministic. -/
public theorem not_stronglyDeterministic_of_hasAlternatingLasso {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) (hL : HasAlternatingLasso G) : ¬ G.IsStronglyDeterministic := by
  rcases (hasAlternatingLasso_iff G).mp hL with ⟨L⟩
  by_cases heven : L.cyc.length % 2 = 0
  · exact L.not_stronglyDeterministic_of_evenLasso hG heven
  · exact L.not_stronglyDeterministic_of_oddLasso hG (by omega)

end Papers.arxiv_2409_06969

end
