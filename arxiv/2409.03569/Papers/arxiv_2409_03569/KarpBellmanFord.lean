module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "QuAK: Quantitative Automata Kit", arXiv:2409.03569,
   https://arxiv.org/abs/2409.03569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
public import Papers.arxiv_2409_03569.SafetyLivenessConstructions

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.BigOperators.Fin

/-!
# Karp's Maximum Mean Cycle Theorem and Johnson Reweighting via Bellman–Ford

This module establishes the graph-theoretic core needed by Section 2 and Section 3.2.2 of
*QuAK: Quantitative Automata Kit* (`arXiv:2409.03569`):

* `QuantAutomaton.maxReachableCycleMean`: the maximum rational mean weight among all reachable
  bounded-length cycles (`1 ≤ len ≤ |Q|`).
* `QuantAutomaton.toBellmanFordAdj`: bridge from a quantitative automaton to the adjacency-list
  representation of `Cslib.Algorithms.Lean.BellmanFord`.
* `QuantAutomaton.johnsonPotential`: rational shortest-path potential extracted from
  `Cslib.Algorithms.Lean.BellmanFord.bellmanFord` on the shifted-and-negated automaton
  (`main.tex:698`).
* Karp's theorem (`topVal_valLimInfAvg_eq_maxReachableCycleMean`,
  `topVal_valLimSupAvg_eq_maxReachableCycleMean`): the top value of a `LimInfAvg` or `LimSupAvg`
  automaton is rational, equals `maxReachableCycleMean`, and is attained by a lasso word.
* Non-emptiness (`main.tex:388`), `sup`-closedness (`main.tex:374`), and `incomingTopAuto`
  safety-closure instantiation (`main.tex:441`) for `LimInfAvg` and `LimSupAvg` automata.
-/

public section

namespace Papers.arxiv_2409_03569

open Cslib Cslib.Algorithms.Lean.BellmanFord Filter
open scoped BigOperators

namespace QuantAutomaton

variable {α Q : Type*}

/-! ### Bounded-length reachable cycles and maximum cycle mean -/

/-- Exact set of rational mean weights of reachable cycles of length `1 ≤ len ≤ |Q|`. -/
noncomputable def reachableCycleMeans [Fintype Q] [Fintype α] (A : QuantAutomaton α Q) :
    Finset ℚ := by
  classical
  -- Every reachable cycle of length `1 ≤ L ≤ |Q|` has weight sum in the finite set of sums of
  -- length-`L` lists drawn from `A.weights`.
  let rec weightSums : ℕ → Finset ℚ
    | 0 => {0}
    | k + 1 => (A.weights ×ˢ weightSums k).image fun p ↦ p.1 + p.2
  let candidates : Finset ℚ :=
    (Finset.Icc 1 (Fintype.card Q)).biUnion fun L ↦
      (weightSums L).image fun s ↦ s / (L : ℚ)
  exact candidates.filter fun μ ↦
    ∃ (q : Q) (u : List α) (r : FinRun A q u q),
      A.Reachable q ∧ 1 ≤ u.length ∧ u.length ≤ Fintype.card Q ∧
      r.sumWeight / (u.length : ℚ) = μ

private lemma sumWeight_mem_weightSums_aux [Fintype Q] [Fintype α] (A : QuantAutomaton α Q)
    (weightSums : ℕ → Finset ℚ)
    (h0 : weightSums 0 = {0})
    (hsucc : ∀ k, weightSums (k + 1) = (A.weights ×ˢ weightSums k).image fun p ↦ p.1 + p.2)
    {q₁ q₂ : Q} {u : List α} (r : FinRun A q₁ u q₂) :
    r.sumWeight ∈ weightSums u.length := by
  classical
  induction r with
  | nil _ => simp [h0]
  | cons x h rest ih =>
    simp only [List.length_cons, FinRun.sumWeight_cons, hsucc, Finset.mem_image,
      Finset.mem_product]
    exact ⟨(x, rest.sumWeight), ⟨A.mem_weights_of_mem_delta h, ih⟩, rfl⟩

lemma mem_reachableCycleMeans [Fintype Q] [Fintype α] (A : QuantAutomaton α Q) {μ : ℚ} :
    μ ∈ A.reachableCycleMeans ↔
      ∃ (q : Q) (u : List α) (r : FinRun A q u q),
        A.Reachable q ∧ 1 ≤ u.length ∧ u.length ≤ Fintype.card Q ∧
        r.sumWeight / (u.length : ℚ) = μ := by
  classical
  unfold reachableCycleMeans
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨q, u, r, hreach, hlo, hhi, hμ⟩
    refine ⟨⟨u.length, ⟨hlo, hhi⟩, r.sumWeight, ?_, hμ⟩, q, u, r, hreach, hlo, hhi, hμ⟩
    exact A.sumWeight_mem_weightSums_aux _ rfl (fun _ ↦ rfl) r

lemma reachableCycleMeans_nonempty [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) : A.reachableCycleMeans.Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨ρ⟩ := A.run_nonempty (ωSequence.const a)
  have hlt : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
    simp
  obtain ⟨i, j, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card Q + 1) ↦ ρ.states k.1) hlt
  obtain ⟨i', j', hlt', heq'⟩ : ∃ i' j' : ℕ, i' < j' ∧ j' ≤ Fintype.card Q ∧
      ρ.states i' = ρ.states j' := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨i.1, j.1, h, Nat.le_of_lt_succ j.2, heq⟩
    · exact ⟨j.1, i.1, h, Nat.le_of_lt_succ i.2, heq.symm⟩
  obtain ⟨hreach_len, hst_eq⟩ := heq'
  obtain ⟨r_pre, _⟩ := ρ.exists_extractFinRun 0 i'
  have hreach : A.Reachable (ρ.states i') :=
    reachable_iff.mpr (canReach_iff.mpr ⟨_, ⟨r_pre.cast ρ.start rfl (by simp)⟩⟩)
  obtain ⟨r_cyc, _⟩ := ρ.exists_extractFinRun i' (j' - i')
  have hend : i' + (j' - i') = j' := Nat.add_sub_of_le hlt'.le
  let r' : FinRun A (ρ.states i') ((ωSequence.const a).extract i' (i' + (j' - i'))) (ρ.states i') :=
    r_cyc.cast rfl rfl (by rw [hend]; exact hst_eq.symm)
  have hlen : ((ωSequence.const a).extract i' (i' + (j' - i'))).length = j' - i' := by
    simp [ωSequence.length_extract]
  refine ⟨r'.sumWeight / (((ωSequence.const a).extract i' (i' + (j' - i'))).length : ℚ), ?_⟩
  rw [A.mem_reachableCycleMeans]
  exact ⟨ρ.states i', _, r', hreach, by omega, by omega, rfl⟩

private lemma list_sum_ofFn {n : ℕ} (f : Fin n → ℚ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- Maximum rational mean weight over all reachable bounded-length cycles of `A`. -/
noncomputable def maxReachableCycleMean [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) : ℚ :=
  A.reachableCycleMeans.max' A.reachableCycleMeans_nonempty

lemma exists_cycle_eq_maxReachableCycleMean [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    ∃ (q : Q) (u : List α) (r : FinRun A q u q),
      A.Reachable q ∧ u ≠ [] ∧ r.sumWeight / (u.length : ℚ) = A.maxReachableCycleMean := by
  have hmem := Finset.max'_mem A.reachableCycleMeans A.reachableCycleMeans_nonempty
  obtain ⟨q, u, r, hreach, hlo, _, hμ⟩ := A.mem_reachableCycleMeans.mp hmem
  exact ⟨q, u, r, hreach, List.ne_nil_of_length_pos (by omega), hμ⟩

/-- Every reachable nonempty cycle of `A` (of arbitrary length) has mean weight at most
`A.maxReachableCycleMean`. -/
theorem cycle_sumWeight_le_maxReachableCycleMean [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {q : Q} (hreach : A.Reachable q) {u : List α} (hu : u ≠ [])
    (r : FinRun A q u q) :
    r.sumWeight ≤ (u.length : ℚ) * A.maxReachableCycleMean := by
  -- Strong induction on `u.length`.
  suffices hgen : ∀ (n : ℕ) (q : Q) (u : List α), u.length = n → A.Reachable q → u ≠ [] →
      ∀ r : FinRun A q u q, r.sumWeight ≤ (u.length : ℚ) * A.maxReachableCycleMean from
    hgen u.length q u rfl hreach hu r
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q u hlen hreach hu r
    have hpos : (0 : ℚ) < (u.length : ℚ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hu)
    by_cases hle : u.length ≤ Fintype.card Q
    · have hmem : r.sumWeight / (u.length : ℚ) ∈ A.reachableCycleMeans :=
        A.mem_reachableCycleMeans.mpr ⟨q, u, r, hreach, List.length_pos_iff.mpr hu, hle, rfl⟩
      have hdiv : r.sumWeight / (u.length : ℚ) ≤ A.maxReachableCycleMean :=
        Finset.le_max' A.reachableCycleMeans _ hmem
      rwa [div_le_iff₀ hpos, mul_comm] at hdiv
    · push Not at hle
      -- Among the `|Q| + 1` states `r.stateAt 0, ..., r.stateAt |Q|`, two coincide: `i < j ≤ |Q|`.
      have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by simp
      obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (Fintype.card Q + 1) ↦ r.stateAt k.1) hcard
      obtain ⟨i, j, hij, hj_le, hst_eq⟩ :
          ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card Q ∧ r.stateAt i = r.stateAt j := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact ⟨a.1, b.1, h, Nat.le_of_lt_succ b.2, hab⟩
        · exact ⟨b.1, a.1, h, Nat.le_of_lt_succ a.2, hab.symm⟩
      -- Split `u = u₁ ++ u₂ ++ u₃` with `|u₁| = i`, `|u₂| = j - i`, `|u₃| = n - j`.
      let u₁ := u.take i
      let u₂ := (u.drop i).take (j - i)
      let u₃ := u.drop j
      have hu_eq : u = u₁ ++ (u₂ ++ u₃) := by
        have h1 : u = u.take i ++ u.drop i := (List.take_append_drop i u).symm
        have h2 : u.drop i = (u.drop i).take (j - i) ++ (u.drop i).drop (j - i) :=
          (List.take_append_drop (j - i) (u.drop i)).symm
        have h3 : (u.drop i).drop (j - i) = u.drop j := by
          rw [List.drop_drop, Nat.add_sub_of_le hij.le]
        rw [h3] at h2
        rw [h1, h2]
      have hu₁_len : u₁.length = i := List.length_take_of_le (by omega)
      have hu₂_len : u₂.length = j - i := by
        simp only [u₂, List.length_take, List.length_drop]; omega
      have hu₃_len : u₃.length = u.length - j := List.length_drop
      obtain ⟨qi, r₁, r₂₃, hw₁⟩ := (r.cast rfl hu_eq rfl).exists_split_append
      obtain ⟨qj, r₂, r₃, hw₂⟩ := r₂₃.exists_split_append
      -- Show `qi = r.stateAt i` and `qj = r.stateAt j` via step-by-step agreement on `r`.
      -- Wait: `exists_split_append` only preserves `weights`, NOT `qi = r.stateAt i`!
      -- Instead extract `r₁, r₂, r₃` directly from `r.stateAt` and `r.step_at`!
      have hex_seg : ∀ (k m : ℕ) (hkm : k + m ≤ u.length),
          ∃ r_seg : FinRun A (r.stateAt k) ((u.drop k).take m) (r.stateAt (k + m)),
            r_seg.weights = List.ofFn fun t : Fin m ↦
              r.weights[k + t.1]'(by rw [r.length_weights]; omega) := by
        intro k m
        induction m generalizing k with
        | zero =>
          intro _
          simp only [List.take_zero, Nat.add_zero]
          exact ⟨.nil (r.stateAt k), by simp⟩
        | succ m ih_m =>
          intro hkm
          have hk_lt : k < u.length := by omega
          have hcons : (u.drop k).take (m + 1) = u[k]'hk_lt :: (u.drop (k + 1)).take m := by
            apply List.ext_getElem
            · simp [List.length_take, List.length_drop]; omega
            · intro t ht₁ ht₂
              cases t with
              | zero => simp
              | succ t' =>
                simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ]
                congr 1; omega
          obtain ⟨rest, hrest⟩ := ih_m (k + 1) (by omega)
          have hst_add : k + (m + 1) = k + 1 + m := by omega
          rw [hcons, hst_add]
          refine ⟨.cons (r.weights[k]'(by rw [r.length_weights]; exact hk_lt))
            (r.step_at hk_lt) rest, ?_⟩
          rw [FinRun.weights_cons, hrest, List.ofFn_succ]
          refine congrArg₂ List.cons (by simp) ?_
          congr 1
          funext t
          congr 1
          simp only [Fin.val_succ]
          omega
      obtain ⟨s₁, hs₁⟩ := hex_seg 0 i (by omega)
      obtain ⟨s₂, hs₂⟩ := hex_seg i (j - i) (by omega)
      obtain ⟨s₃, hs₃⟩ := hex_seg j (u.length - j) (by omega)
      have hs₁_u : (u.drop 0).take i = u₁ := by simp [u₁]
      have hs₃_u : (u.drop j).take (u.length - j) = u₃ := by
        simp [u₃, List.take_of_length_le]
      have hq0 : r.stateAt 0 = q := r.stateAt_zero
      have hqn : r.stateAt (j + (u.length - j)) = q := by
        rw [Nat.add_sub_of_le (by omega), r.stateAt_length]
      let f₁ : FinRun A q u₁ (r.stateAt i) := s₁.cast hq0 hs₁_u (by simp)
      let f₂ : FinRun A (r.stateAt i) u₂ (r.stateAt i) :=
        s₂.cast rfl rfl (by rw [Nat.add_sub_of_le hij.le, hst_eq])
      let f₃ : FinRun A (r.stateAt i) u₃ q := s₃.cast hst_eq.symm hs₃_u hqn
      have hreach_i : A.Reachable (r.stateAt i) :=
        reachable_iff.mpr (A.canReach_trans (reachable_iff.mp hreach)
          (canReach_iff.mpr ⟨u₁, ⟨f₁⟩⟩))
      have hsum_split : r.sumWeight = f₂.sumWeight + (f₁.comp f₃).sumWeight := by
        have hsum_eq : ∀ {qa qb : Q} {w_l : List α} (r₀ : FinRun A qa w_l qb),
            r₀.sumWeight = r₀.weights.sum := by
          intro qa qb w_l r₀
          induction r₀ with
          | nil _ => simp
          | cons _ _ _ ih_r => simp [ih_r]
        have hlen_w : r.weights.length = u.length := r.length_weights
        have hsum_ofFn : ∀ (k m : ℕ) (hkm : k + m ≤ u.length),
            (List.ofFn fun t : Fin m ↦
              r.weights[k + t.1]'(by rw [r.length_weights]; omega)).sum =
              ∑ t ∈ Finset.range m, r.weights.getD (k + t) 0 := by
          intro k m hkm
          rw [list_sum_ofFn, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have ht' : k + t.1 < r.weights.length := by rw [hlen_w]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']
          rfl
        have hf₁_sum : f₁.sumWeight = ∑ t ∈ Finset.range i, r.weights.getD t 0 := by
          rw [hsum_eq f₁]
          have : f₁.weights = s₁.weights := FinRun.weights_cast _ _ _ _
          rw [this, hs₁]
          simpa using hsum_ofFn 0 i (by omega)
        have hf₂_sum : f₂.sumWeight =
            ∑ t ∈ Finset.range (j - i), r.weights.getD (i + t) 0 := by
          rw [hsum_eq f₂]
          have : f₂.weights = s₂.weights := FinRun.weights_cast _ _ _ _
          rw [this, hs₂]
          exact hsum_ofFn i (j - i) (by omega)
        have hf₃_sum : f₃.sumWeight =
            ∑ t ∈ Finset.range (u.length - j), r.weights.getD (j + t) 0 := by
          rw [hsum_eq f₃]
          have : f₃.weights = s₃.weights := FinRun.weights_cast _ _ _ _
          rw [this, hs₃]
          exact hsum_ofFn j (u.length - j) (by omega)
        have hr_sum : r.sumWeight = ∑ t ∈ Finset.range u.length, r.weights.getD t 0 := by
          have hrew : r.weights = List.ofFn fun t : Fin u.length ↦
              r.weights[0 + t.1]'(by rw [hlen_w]; omega) := by
            apply List.ext_getElem
            · simp [hlen_w]
            · intro t ht₁ ht₂; simp
          rw [hsum_eq r]
          conv_lhs => rw [hrew]
          simpa using hsum_ofFn 0 u.length (by omega)
        rw [FinRun.sumWeight_comp, hr_sum, hf₁_sum, hf₂_sum, hf₃_sum]
        have hadd1 : j + (u.length - j) = u.length := Nat.add_sub_of_le (by omega)
        have hadd2 : i + (j - i) = j := Nat.add_sub_of_le hij.le
        have hsplit1 : ∑ t ∈ Finset.range u.length, r.weights.getD t 0 =
            (∑ t ∈ Finset.range j, r.weights.getD t 0) +
            ∑ t ∈ Finset.range (u.length - j), r.weights.getD (j + t) 0 := by
          conv_lhs => rw [← hadd1, Finset.sum_range_add]
        have hsplit2 : ∑ t ∈ Finset.range j, r.weights.getD t 0 =
            (∑ t ∈ Finset.range i, r.weights.getD t 0) +
            ∑ t ∈ Finset.range (j - i), r.weights.getD (i + t) 0 := by
          conv_lhs => rw [← hadd2, Finset.sum_range_add]
        linarith
      -- Bound both `f₂` (length `1 ≤ j - i ≤ |Q|`) and `f₁.comp f₃` (strictly shorter nonempty!).
      have hf₂_ne : u₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hf₂_le : f₂.sumWeight ≤ (u₂.length : ℚ) * A.maxReachableCycleMean := by
        have hmem : f₂.sumWeight / (u₂.length : ℚ) ∈ A.reachableCycleMeans :=
          A.mem_reachableCycleMeans.mpr ⟨r.stateAt i, u₂, f₂, hreach_i, by omega, by omega, rfl⟩
        have hdiv : f₂.sumWeight / (u₂.length : ℚ) ≤ A.maxReachableCycleMean :=
          Finset.le_max' A.reachableCycleMeans _ hmem
        have hpos₂ : (0 : ℚ) < (u₂.length : ℚ) := Nat.cast_pos.mpr (by omega)
        rwa [div_le_iff₀ hpos₂, mul_comm] at hdiv
      have hf₁₃_len : (u₁ ++ u₃).length = u.length - (j - i) := by
        rw [List.length_append, hu₁_len, hu₃_len]; omega
      have hf₁₃_lt : (u₁ ++ u₃).length < n := by omega
      have hf₁₃_ne : u₁ ++ u₃ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hf₁₃_le : (f₁.comp f₃).sumWeight ≤
          ((u₁ ++ u₃).length : ℚ) * A.maxReachableCycleMean :=
        ih (u₁ ++ u₃).length hf₁₃_lt q (u₁ ++ u₃) rfl hreach hf₁₃_ne (f₁.comp f₃)
      have hlen_add : (u₂.length : ℚ) + ((u₁ ++ u₃).length : ℚ) = (u.length : ℚ) := by
        have hnat : u₂.length + (u₁ ++ u₃).length = u.length := by omega
        exact_mod_cast hnat
      rw [hsum_split]
      calc f₂.sumWeight + (f₁.comp f₃).sumWeight
          ≤ (u₂.length : ℚ) * A.maxReachableCycleMean +
            ((u₁ ++ u₃).length : ℚ) * A.maxReachableCycleMean := add_le_add hf₂_le hf₁₃_le
        _ = ((u₂.length : ℚ) + ((u₁ ++ u₃).length : ℚ)) * A.maxReachableCycleMean := by ring
        _ = (u.length : ℚ) * A.maxReachableCycleMean := by rw [hlen_add]

/-! ### Bridge to `CslibFrontier.Algorithms.Lean.BellmanFord` -/

/-- Weighted directed graph adjacency list of a quantitative automaton `A` for
`Cslib.Algorithms.Lean.BellmanFord`: every transition `(x, q') ∈ A.delta q a` induces an edge
`(q', x) ∈ toBellmanFordAdj A q`. -/
noncomputable def toBellmanFordAdj [Fintype α] (A : QuantAutomaton α Q) :
    Q → List (Q × ℚ) := fun q ↦
  (Finset.univ : Finset α).toList.flatMap fun a ↦
    (A.delta q a).toList.map fun p ↦ (p.2, p.1)

lemma mem_toBellmanFordAdj [Fintype α] (A : QuantAutomaton α Q) {q q' : Q} {x : ℚ} :
    (q', x) ∈ A.toBellmanFordAdj q ↔ ∃ a : α, (x, q') ∈ A.delta q a := by
  simp only [toBellmanFordAdj, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, y, r, hr, rfl, rfl⟩
    exact ⟨a, hr⟩
  · rintro ⟨a, h⟩
    exact ⟨a, x, q', h, rfl, rfl⟩

/-- Every Bellman–Ford walk in `toBellmanFordAdj A` lifts to a `FinRun` of `A` with the same
length and sum of weights. -/
lemma exists_finRun_of_bellmanFord_walk [Fintype α] (A : QuantAutomaton α Q) {q₁ q₂ : Q}
    (p : Walk A.toBellmanFordAdj q₁ q₂) :
    ∃ (u : List α) (r : FinRun A q₁ u q₂),
      u.length = p.length ∧ r.sumWeight = walkWeight p := by
  induction p using Walk.induction with
  | nil => exact ⟨[], .nil q₁, rfl, by simp⟩
  | @snoc v q' x p' h ih =>
    obtain ⟨u, r, hlen, hsum⟩ := ih
    obtain ⟨a, ha⟩ := (A.mem_toBellmanFordAdj).mp h
    refine ⟨u ++ [a], r.comp (.cons x ha (.nil q')), ?_, ?_⟩
    · simp [hlen]; rfl
    · simp [hsum, walkWeight_snoc]

/-- Every `FinRun` of `A` projects to a Bellman–Ford walk in `toBellmanFordAdj A` with the same
length and weight. -/
lemma exists_bellmanFord_walk_of_finRun [Fintype α] (A : QuantAutomaton α Q) {q₁ q₂ : Q}
    {u : List α} (r : FinRun A q₁ u q₂) :
    ∃ p : Walk A.toBellmanFordAdj q₁ q₂,
      p.length = u.length ∧ walkWeight p = r.sumWeight := by
  induction r with
  | nil q₀ => exact ⟨.nil, rfl, by simp⟩
  | @cons qa qb qc a' u' x h rest ih =>
    obtain ⟨p, hlen, hsum⟩ := ih
    have hedge : (qb, x) ∈ A.toBellmanFordAdj qa := (A.mem_toBellmanFordAdj).mpr ⟨a', h⟩
    let e : Walk A.toBellmanFordAdj qa qb := Walk.snoc Quiver.Path.nil hedge
    refine ⟨e.comp p, ?_, ?_⟩
    · have he_len : e.length = 1 := rfl
      rw [Quiver.Path.length_comp (V := Vertex A.toBellmanFordAdj) e p, he_len, hlen,
        List.length_cons, Nat.add_comm]
    · simp [e, walkWeight_comp, walkWeight_snoc, hsum]

/-- The shifted-and-negated automaton `A₂` (weights `μ* - x`) has no negative cycle reachable
from `A.init` in the Bellman–Ford digraph (`main.tex:698`). -/
theorem not_negCycleReachable_shiftedNeg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    ¬ NegCycleReachable ((A.shiftWeights (-A.maxReachableCycleMean)).negWeights).toBellmanFordAdj
        A.init := by
  rintro ⟨v, ⟨p_reach⟩, c, hc_lt⟩
  let A₂ := (A.shiftWeights (-A.maxReachableCycleMean)).negWeights
  have hweight_rel : ∀ {q₁ q₂ : Q} {u : List α} (r : FinRun A₂ q₁ u q₂),
      ∃ rA : FinRun A q₁ u q₂,
        r.sumWeight = (u.length : ℚ) * A.maxReachableCycleMean - rA.sumWeight := by
    intro q₁ q₂ u r
    induction r with
    | nil q₀ => exact ⟨.nil q₀, by simp⟩
    | @cons qa qb qc a' u' y h rest ih =>
      obtain ⟨rA, hrA⟩ := ih
      have hstep : ∃ x, (x, qb) ∈ A.delta qa a' ∧ y = A.maxReachableCycleMean - x := by
        obtain ⟨z, hz, hzy⟩ := (mem_negWeights_delta _).mp h
        obtain ⟨x, hx, hxz⟩ := (mem_shiftWeights_delta _ _).mp hz
        exact ⟨x, hx, by linarith⟩
      obtain ⟨x, hx, hy⟩ := hstep
      refine ⟨.cons x hx rA, ?_⟩
      simp only [FinRun.sumWeight_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨u_r, r_r, _, _⟩ := A₂.exists_finRun_of_bellmanFord_walk p_reach
  obtain ⟨rA_r, _⟩ := hweight_rel r_r
  have hreach_v : A.Reachable v := reachable_iff.mpr (canReach_iff.mpr ⟨u_r, ⟨rA_r⟩⟩)
  obtain ⟨u_c, r_c, _, hsum_c⟩ := A₂.exists_finRun_of_bellmanFord_walk c
  obtain ⟨rA_c, hrA_c⟩ := hweight_rel r_c
  by_cases hu_nil : u_c = []
  · subst hu_nil
    cases r_c
    simp at hsum_c
    linarith
  · have hle := A.cycle_sumWeight_le_maxReachableCycleMean hreach_v hu_nil rA_c
    linarith

/-- Johnson's shortest-path potential `h : Q → ℚ` computed by
`Cslib.Algorithms.Lean.BellmanFord.bellmanFord` on `(A.shiftWeights (-μ*)).negWeights`
(`main.tex:698`). Reachable states receive their shortest-path distance from `A.init`;
unreachable states receive `0`. -/
noncomputable def johnsonPotential [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (q : Q) : ℚ := by
  classical
  let A₂ := (A.shiftWeights (-A.maxReachableCycleMean)).negWeights
  let d : Q → WithTop ℚ :=
    (bellmanFord A₂.toBellmanFordAdj (Finset.univ : Finset Q).toList A.init).getD (fun _ ↦ 0)
  exact (d q).untopD 0

/-- Key Bellman–Ford potential inequality (`main.tex:698`): for every reachable state `q` and every
transition `(x, q') ∈ A.delta q a`, `h(q') ≤ h(q) + (μ* - x)`, i.e.
`x + (h(q') - h(q)) ≤ μ*`. -/
theorem johnsonPotential_edge_ineq [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {q q' : Q} {a : α} {x : ℚ}
    (hreach : A.Reachable q) (h : (x, q') ∈ A.delta q a) :
    A.johnsonPotential q' ≤ A.johnsonPotential q + (A.maxReachableCycleMean - x) := by
  classical
  let A₂ := (A.shiftWeights (-A.maxReachableCycleMean)).negWeights
  let vs : List Q := (Finset.univ : Finset Q).toList
  have hvs : ∀ v : Q, v ∈ vs := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
  have hneg := A.not_negCycleReachable_shiftedNeg
  have hbf : bellmanFord A₂.toBellmanFordAdj vs A.init =
      some (distances A₂.toBellmanFordAdj vs A.init) := bellmanFord_eq_some hvs hneg
  have hchk : check A₂.toBellmanFordAdj vs (distances A₂.toBellmanFordAdj vs A.init) = true :=
    check_distances hvs hneg
  have hreach_A₂ : ∀ {r : Q}, A.Reachable r →
      Nonempty (Walk A₂.toBellmanFordAdj A.init r) := by
    intro r hr
    obtain ⟨u, ⟨runA⟩⟩ := canReach_iff.mp (reachable_iff.mp hr)
    have hlift : ∀ {q₁ q₂ : Q} {u : List α}, FinRun A q₁ u q₂ → Nonempty (FinRun A₂ q₁ u q₂) := by
      intro q₁ q₂ u run
      induction run with
      | nil q₀ => exact ⟨.nil q₀⟩
      | @cons qa qb qc a' u' z hz _ ih =>
        obtain ⟨r'⟩ := ih
        have hz₁ : (z + -A.maxReachableCycleMean, qb) ∈
            (A.shiftWeights (-A.maxReachableCycleMean)).delta qa a' :=
          (mem_shiftWeights_delta A _).mpr ⟨z, hz, rfl⟩
        have hz₂ : (-(z + -A.maxReachableCycleMean), qb) ∈ A₂.delta qa a' :=
          (mem_negWeights_delta _).mpr ⟨_, hz₁, rfl⟩
        exact ⟨.cons _ hz₂ r'⟩
    obtain ⟨run₂⟩ := hlift runA
    obtain ⟨p, _, _⟩ := A₂.exists_bellmanFord_walk_of_finRun run₂
    exact ⟨p⟩
  have hne_top : ∀ {r : Q}, A.Reachable r →
      distances A₂.toBellmanFordAdj vs A.init r ≠ ⊤ := by
    intro r hr
    obtain ⟨p⟩ := hreach_A₂ hr
    have hle := distances_le_walkWeight hvs hneg p
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  have hreach' : A.Reachable q' :=
    reachable_iff.mpr (A.canReach_trans (reachable_iff.mp hreach) (A.canReach_of_mem_delta h))
  obtain ⟨dq, hdq⟩ := WithTop.ne_top_iff_exists.mp (hne_top hreach)
  obtain ⟨dq', hdq'⟩ := WithTop.ne_top_iff_exists.mp (hne_top hreach')
  have hpot_eq : ∀ {r : Q} {dr : ℚ}, (dr : WithTop ℚ) = distances A₂.toBellmanFordAdj vs A.init r →
      A.johnsonPotential r = dr := by
    intro r dr hdr
    simp only [johnsonPotential]
    have hbf' : bellmanFord A₂.toBellmanFordAdj (Finset.univ : Finset Q).toList A.init =
        some (distances A₂.toBellmanFordAdj vs A.init) := hbf
    rw [hbf', Option.getD_some, ← hdr]
    rfl
  rw [hpot_eq hdq', hpot_eq hdq]
  have hedge : (q', A.maxReachableCycleMean - x) ∈ A₂.toBellmanFordAdj q := by
    rw [A₂.mem_toBellmanFordAdj]
    refine ⟨a, ?_⟩
    have hx₁ : (x + -A.maxReachableCycleMean, q') ∈
        (A.shiftWeights (-A.maxReachableCycleMean)).delta q a :=
      (mem_shiftWeights_delta A _).mpr ⟨x, h, rfl⟩
    exact (mem_negWeights_delta _).mpr ⟨_, hx₁, by ring⟩
  have hineq := (check_iff _).mp hchk q (hvs q) q' (A.maxReachableCycleMean - x) hedge
  rw [← hdq', ← hdq, ← WithTop.coe_add, WithTop.coe_le_coe] at hineq
  exact hineq

/-! ### Karp's Maximum Mean Cycle Theorem and corollaries (`main.tex:374, 388, 441`) -/

/-- Upper bound half of Karp's theorem: every run of `A` has `valLimSupAvg ≤ maxReachableCycleMean`.
-/
theorem valLimSupAvg_run_le_maxReachableCycleMean [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {w : ωSequence α} (ρ : A.Run w) :
    valLimSupAvg ρ.weights ≤ (A.maxReachableCycleMean : ℝ) := by
  let h : ℕ → ℚ := fun i ↦ A.johnsonPotential (ρ.states i)
  let v₂ : ℕ → ℚ := fun i ↦ ρ.weights i + (h (i + 1) - h i)
  have hreach_st : ∀ i : ℕ, A.Reachable (ρ.states i) := fun i ↦ by
    obtain ⟨r, _⟩ := ρ.exists_extractFinRun 0 i
    exact reachable_iff.mpr (canReach_iff.mpr ⟨_, ⟨r.cast ρ.start rfl (by simp)⟩⟩)
  have hv₂_le : ∀ i : ℕ, v₂ i ≤ A.maxReachableCycleMean := fun i ↦ by
    have hineq := A.johnsonPotential_edge_ineq (hreach_st i) (ρ.step i)
    simp only [v₂, h]
    linarith
  let hvals : Finset ℚ := (Finset.univ : Finset Q).image A.johnsonPotential
  have hh_ne : hvals.Nonempty :=
    ⟨A.johnsonPotential A.init, Finset.mem_image.mpr ⟨A.init, Finset.mem_univ _, rfl⟩⟩
  have hh_bdd : SeqBounded h (hvals.min' hh_ne) (hvals.max' hh_ne) := seqBounded_iff.mpr fun i ↦
    ⟨Finset.min'_le hvals _ (Finset.mem_image.mpr ⟨ρ.states i, Finset.mem_univ _, rfl⟩),
     Finset.le_max' hvals _ (Finset.mem_image.mpr ⟨ρ.states i, Finset.mem_univ _, rfl⟩)⟩
  have hv₂_bdd : SeqBounded v₂
      (A.minWeight + (hvals.min' hh_ne - hvals.max' hh_ne)) A.maxReachableCycleMean :=
    seqBounded_iff.mpr fun i ↦
      ⟨by
        have h1 := (seqBounded_iff.mp (A.run_seqBounded ρ) i).1
        have h2 := (seqBounded_iff.mp hh_bdd (i + 1)).1
        have h3 := (seqBounded_iff.mp hh_bdd i).2
        simp only [v₂]; linarith,
       hv₂_le i⟩
  have htel : valLimSupAvg v₂ = valLimSupAvg ρ.weights :=
    valLimSupAvg_eq_of_telescoping (A.run_seqBounded ρ) hv₂_bdd hh_bdd (fun _ ↦ rfl)
  rw [← htel]
  exact (valLimSupAvg_bounds hv₂_bdd).2

/-- Attainment half of Karp's theorem: there is a lasso word whose `LimInfAvg` and `LimSupAvg`
values both equal `A.maxReachableCycleMean`. -/
theorem exists_lasso_eval_eq_maxReachableCycleMean [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    ∃ (u v : List α) (hv : v ≠ []),
      A.eval valLimInfAvg (lasso u v hv) = (A.maxReachableCycleMean : ℝ) ∧
      A.eval valLimSupAvg (lasso u v hv) = (A.maxReachableCycleMean : ℝ) := by
  obtain ⟨q, v, r_cyc, hreach, hv, hmean⟩ := A.exists_cycle_eq_maxReachableCycleMean
  obtain ⟨u, ⟨r_stem⟩⟩ := canReach_iff.mp (reachable_iff.mp hreach)
  let ρ : A.Run (lasso u v hv) := FinRun.chainLasso hv (fun _ ↦ q) r_stem (fun _ ↦ r_cyc)
  have hshift : ∀ (k r : ℕ) (hr : r < v.length),
      ρ.weights (u.length + (k * v.length + r)) =
        r_cyc.weights[r]'(by rw [r_cyc.length_weights]; exact hr) := fun k r hr ↦
    FinRun.chainLasso_weights_period hv (fun _ ↦ q) r_stem (fun _ ↦ r_cyc) k r hr
  let v_tail : ℕ → ℚ := fun i ↦ ρ.weights (i + u.length)
  have hv_per : ∀ k r : ℕ, r < v.length → v_tail (k * v.length + r) = v_tail r := fun k r hr ↦ by
    simp only [v_tail]
    have h1 : k * v.length + r + u.length = u.length + (k * v.length + r) := by omega
    have h2 : r + u.length = u.length + (0 * v.length + r) := by omega
    rw [h1, h2, hshift k r hr, hshift 0 r hr]
  have hsum_v : ∑ i ∈ Finset.range v.length, (v_tail i : ℝ) = (r_cyc.sumWeight : ℝ) := by
    have hsum_eq : ∀ {qa qb : Q} {w_l : List α} (r₀ : FinRun A qa w_l qb),
        r₀.sumWeight = r₀.weights.sum := by
      intro qa qb w_l r₀
      induction r₀ with
      | nil _ => simp
      | cons _ _ _ ih_r => simp [ih_r]
    have hrew : r_cyc.weights = List.ofFn fun i : Fin v.length ↦
        r_cyc.weights[i.1]'(by rw [r_cyc.length_weights]; exact i.2) := by
      apply List.ext_getElem
      · simp [r_cyc.length_weights]
      · intro i hi₁ hi₂; simp
    have hsum_q : r_cyc.sumWeight = ∑ i : Fin v.length,
        r_cyc.weights[i.1]'(by rw [r_cyc.length_weights]; exact i.2) := by
      rw [hsum_eq r_cyc]
      conv_lhs => rw [hrew]
      rw [list_sum_ofFn]
    rw [hsum_q, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [v_tail]
    have h2 : i.1 + u.length = u.length + (0 * v.length + i.1) := by omega
    rw [h2, hshift 0 i.1 i.2]
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  have hval_inf : valLimInfAvg ρ.weights = (A.maxReachableCycleMean : ℝ) := by
    have hpi := isPrefixIndep_iff.mp isPrefixIndep_valLimInfAvg ρ.weights A.minWeight A.maxWeight
      (A.run_seqBounded ρ) u.length
    rw [← hpi, valLimInfAvg_periodic hvpos hv_per, hsum_v, ← hmean]
    push_cast
    rfl
  have hval_sup : valLimSupAvg ρ.weights = (A.maxReachableCycleMean : ℝ) := by
    have hpi := isPrefixIndep_iff.mp isPrefixIndep_valLimSupAvg ρ.weights A.minWeight A.maxWeight
      (A.run_seqBounded ρ) u.length
    rw [← hpi, valLimSupAvg_periodic hvpos hv_per, hsum_v, ← hmean]
    push_cast
    rfl
  refine ⟨u, v, hv, ?_, ?_⟩
  · apply le_antisymm
    · refine A.eval_le_of_forall_run fun ρ' ↦
        (valLimInfAvg_le_valLimSupAvg (A.run_seqBounded ρ')).trans
          (A.valLimSupAvg_run_le_maxReachableCycleMean ρ')
    · rw [← hval_inf]
      exact A.le_eval_of_run valBounded_valLimInfAvg ρ
  · apply le_antisymm
    · exact A.eval_le_of_forall_run fun ρ' ↦ A.valLimSupAvg_run_le_maxReachableCycleMean ρ'
    · rw [← hval_sup]
      exact A.le_eval_of_run valBounded_valLimSupAvg ρ

/-- Karp's Maximum Mean Cycle Theorem for `LimInfAvg`: `⊤_A = maxReachableCycleMean A`. -/
theorem topVal_valLimInfAvg_eq_maxReachableCycleMean [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    A.topVal valLimInfAvg = (A.maxReachableCycleMean : ℝ) := by
  apply le_antisymm
  · refine A.topVal_le_of_forall_eval fun w ↦ A.eval_le_of_forall_run fun ρ ↦
      (valLimInfAvg_le_valLimSupAvg (A.run_seqBounded ρ)).trans
        (A.valLimSupAvg_run_le_maxReachableCycleMean ρ)
  · obtain ⟨u, v, hv, hinf, _⟩ := A.exists_lasso_eval_eq_maxReachableCycleMean
    rw [← hinf]
    exact A.eval_le_topVal valBounded_valLimInfAvg (lasso u v hv)

/-- Karp's Maximum Mean Cycle Theorem for `LimSupAvg`: `⊤_A = maxReachableCycleMean A`. -/
theorem topVal_valLimSupAvg_eq_maxReachableCycleMean [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    A.topVal valLimSupAvg = (A.maxReachableCycleMean : ℝ) := by
  apply le_antisymm
  · refine A.topVal_le_of_forall_eval fun w ↦ A.eval_le_of_forall_run fun ρ ↦
      A.valLimSupAvg_run_le_maxReachableCycleMean ρ
  · obtain ⟨u, v, hv, _, hsup⟩ := A.exists_lasso_eval_eq_maxReachableCycleMean
    rw [← hsup]
    exact A.eval_le_topVal valBounded_valLimSupAvg (lasso u v hv)

/-- Non-emptiness of a `LimInfAvg` automaton is equivalent to `v ≤ topVal A valLimInfAvg`
(`main.tex:388`). -/
theorem isNonEmpty_valLimInfAvg_iff [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) (v : ℚ) :
    A.IsNonEmpty valLimInfAvg v ↔ (v : ℝ) ≤ A.topVal valLimInfAvg := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  refine A.isNonEmpty_iff_le_topVal_of_attained valBounded_valLimInfAvg ?_ v
  obtain ⟨u, p, hp, hinf, _⟩ := A.exists_lasso_eval_eq_maxReachableCycleMean
  exact ⟨lasso u p hp, hinf.trans A.topVal_valLimInfAvg_eq_maxReachableCycleMean.symm⟩

/-- Non-emptiness of a `LimSupAvg` automaton is equivalent to `v ≤ topVal A valLimSupAvg`
(`main.tex:388`). -/
theorem isNonEmpty_valLimSupAvg_iff [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) (v : ℚ) :
    A.IsNonEmpty valLimSupAvg v ↔ (v : ℝ) ≤ A.topVal valLimSupAvg := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  refine A.isNonEmpty_iff_le_topVal_of_attained valBounded_valLimSupAvg ?_ v
  obtain ⟨u, p, hp, _, hsup⟩ := A.exists_lasso_eval_eq_maxReachableCycleMean
  exact ⟨lasso u p hp, hsup.trans A.topVal_valLimSupAvg_eq_maxReachableCycleMean.symm⟩

private lemma isSupClosed_of_prefixIndep_attained [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) (hpi : IsPrefixIndep val)
    (hatt : ∀ q : Q, ∃ w : ωSequence α, (A.fromState q).eval val w = (A.fromState q).topVal val) :
    IsSupClosed (A.toProp hb) := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  classical
  rw [isSupClosed_iff]
  intro u
  let R : Finset Q := Finset.univ.filter fun q ↦ Nonempty (FinRun A A.init u q)
  obtain ⟨r₀⟩ := detRunState_exists_finRun A A.init u
  have hRne : R.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₀⟩⟩⟩
  let topR : Finset ℝ := R.image fun q ↦ (A.fromState q).topVal val
  have htopR_ne : topR.Nonempty := hRne.image _
  obtain ⟨qStar, hqStarR, hqStarMax⟩ := Finset.mem_image.mp (Finset.max'_mem topR htopR_ne)
  obtain ⟨rStar⟩ := (Finset.mem_filter.mp hqStarR).2
  obtain ⟨wStar, hwStar⟩ := hatt qStar
  refine ⟨wStar, le_antisymm (le_iSup (fun w' ↦ A.toProp hb (u ++ω w')) wStar) ?_⟩
  have hge_top : (A.fromState qStar).topVal val ≤ A.eval val (u ++ω wStar) := by
    rw [← hwStar]
    refine (A.fromState qStar).eval_le_of_forall_run fun ρ' ↦ ?_
    let ρ : A.Run (u ++ω wStar) := rStar.prependRun ρ'
    have hsh : (fun i ↦ ρ.weights (i + u.length)) = ρ'.weights := funext fun i ↦ by
      rw [FinRun.prependRun_weights_ge rStar ρ' (Nat.le_add_left _ _), Nat.add_sub_cancel]
    have hveq : val ρ'.weights = val ρ.weights := by
      rw [← hsh]
      exact isPrefixIndep_iff.mp hpi ρ.weights A.minWeight A.maxWeight (A.run_seqBounded ρ) u.length
    rw [hveq]
    exact A.le_eval_of_run hb ρ
  refine iSup_le fun w' ↦ ?_
  rw [BoundedDomain.le_iff, A.toProp_val hb, A.toProp_val hb, EReal.coe_le_coe_iff]
  refine (A.eval_le_of_forall_run fun ρ ↦ ?_).trans hge_top
  obtain ⟨r, _⟩ := ρ.exists_extractFinRun 0 u.length
  have htake : (u ++ω w').extract 0 (0 + u.length) = u := by
    rw [Nat.zero_add, ωSequence.extract_eq_take,
      ωSequence.take_append_of_le_length (h := le_rfl), List.take_length]
  let rA : FinRun A A.init u (ρ.states u.length) := r.cast ρ.start htake (by simp)
  let ρ_tail : (A.fromState (ρ.states u.length)).Run w' := {
    states := fun i ↦ ρ.states (i + u.length)
    weights := fun i ↦ ρ.weights (i + u.length)
    start := by simp
    step := fun i ↦ by
      have hget : (u ++ω w') (i + u.length) = w' i := by
        rw [ωSequence.get_append_right' (Nat.le_add_left _ _), Nat.add_sub_cancel]
      have hadd : i + 1 + u.length = i + u.length + 1 := by omega
      simpa [fromState_delta, hget, hadd] using ρ.step (i + u.length)
  }
  have hveq : val ρ.weights = val ρ_tail.weights :=
    (isPrefixIndep_iff.mp hpi ρ.weights A.minWeight A.maxWeight (A.run_seqBounded ρ) u.length).symm
  rw [hveq]
  have hle_q : val ρ_tail.weights ≤ (A.fromState (ρ.states u.length)).topVal val :=
    ((A.fromState _).le_eval_of_run hb ρ_tail).trans ((A.fromState _).eval_le_topVal hb w')
  have hmem_topR : (A.fromState (ρ.states u.length)).topVal val ∈ topR :=
    Finset.mem_image.mpr ⟨ρ.states u.length,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rA⟩⟩, rfl⟩
  exact hle_q.trans (hqStarMax ▸ Finset.le_max' topR _ hmem_topR)

/-- Every `LimInfAvg` automaton is `sup`-closed (`main.tex:374`). -/
theorem isSupClosed_valLimInfAvg [Finite Q] [Finite α] [Nonempty α] (A : QuantAutomaton α Q) :
    IsSupClosed (A.toProp valBounded_valLimInfAvg) := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  exact A.isSupClosed_of_prefixIndep_attained valBounded_valLimInfAvg isPrefixIndep_valLimInfAvg
    fun q ↦ by
      obtain ⟨u, v, hv, hinf, _⟩ := (A.fromState q).exists_lasso_eval_eq_maxReachableCycleMean
      exact ⟨lasso u v hv,
        hinf.trans (A.fromState q).topVal_valLimInfAvg_eq_maxReachableCycleMean.symm⟩

/-- Every `LimSupAvg` automaton is `sup`-closed (`main.tex:374`). -/
theorem isSupClosed_valLimSupAvg [Finite Q] [Finite α] [Nonempty α] (A : QuantAutomaton α Q) :
    IsSupClosed (A.toProp valBounded_valLimSupAvg) := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  exact A.isSupClosed_of_prefixIndep_attained valBounded_valLimSupAvg isPrefixIndep_valLimSupAvg
    fun q ↦ by
      obtain ⟨u, v, hv, _, hsup⟩ := (A.fromState q).exists_lasso_eval_eq_maxReachableCycleMean
      exact ⟨lasso u v hv,
        hsup.trans (A.fromState q).topVal_valLimSupAvg_eq_maxReachableCycleMean.symm⟩

/-- Concrete safety-closure automaton instantiation for `LimInfAvg` (`main.tex:441`). -/
theorem eval_incomingTopAuto_valLimInfAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.incomingTopAuto fun q ↦ (A.fromState q).maxReachableCycleMean).eval valInf w =
      A.realSafetyClosure valLimInfAvg w :=
  A.eval_incomingTopAuto_valInf_eq_realSafetyClosure valBounded_valLimInfAvg
    isPrefixIndep_valLimInfAvg (fun q ↦ (A.fromState q).maxReachableCycleMean)
    (fun q ↦ (A.fromState q).topVal_valLimInfAvg_eq_maxReachableCycleMean.symm) w

/-- Concrete safety-closure automaton instantiation for `LimSupAvg` (`main.tex:441`). -/
theorem eval_incomingTopAuto_valLimSupAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.incomingTopAuto fun q ↦ (A.fromState q).maxReachableCycleMean).eval valInf w =
      A.realSafetyClosure valLimSupAvg w :=
  A.eval_incomingTopAuto_valInf_eq_realSafetyClosure valBounded_valLimSupAvg
    isPrefixIndep_valLimSupAvg (fun q ↦ (A.fromState q).maxReachableCycleMean)
    (fun q ↦ (A.fromState q).topVal_valLimSupAvg_eq_maxReachableCycleMean.symm) w

end QuantAutomaton

end Papers.arxiv_2409_03569
