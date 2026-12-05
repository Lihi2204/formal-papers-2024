module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Leader, Ta Sheng Tan, "Odd covers of
   complete graphs and hypergraphs", arXiv:2408.05053, https://arxiv.org/abs/2408.05053, DOI:
   https://doi.org/10.1016/j.ejc.2025.104299. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CompletePartiteCover
public import PaperLib.Combinatorics.Hypergraph.GrahamPollak

/-!
# Skew-Sign Odd Covers of Complete 3-Graphs and the `8k + 1` Construction

This module formalizes the skew-sign construction for complete `3`-uniform hypergraphs on `2m`
vertices and its specialization to Buchanan et al.'s `4k × 4k` skew-sign matrix, establishing
`b_3(8k + 1) = 4k` for every `k ≥ 1` under standard Lean axioms.

## Main declarations

- `IsSkewSignMatrix`, `skewSignTripartition`, `isCompletePartiteOddCover_skewSignTripartition`:
  any `m × m` skew-symmetric `{-1, 0, 1}` matrix with zero diagonal induces a complete-`3`-partite
  odd cover of `K_{2m}^{(3)}` of size `m`.
- `buchananMatrix`, `isSkewSignMatrix_buchananMatrix`, `isBicliqueOddCover_buchanan`:
  Buchanan et al.'s `4k × 4k` skew-sign matrix yields both an odd cover of `K_{8k}^{(3)}` and a
  biclique odd cover of `K_{8k}` of size `4k`.
- `extendedSkewSignTripartition`, `oddCoverNumber_eight_mul_add_one_le`,
  `oddCoverNumber_eight_mul_add_one`: adjoining one apex vertex to the zero color classes gives
  an odd cover of `K_{8k + 1}^{(3)}` of size `4k`, matching the lower bound `b_3(8k + 1) ≥ 4k`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2408_05053

section GeneralSkewSign

/-- An `m × m` skew-sign matrix: a matrix over `ℤ` with entries in `{-1, 0, 1}`, zeros precisely
on the diagonal, and antisymmetry `M i j = -M j i` off the diagonal. -/
structure IsSkewSignMatrix (m : ℕ) (M : Fin m → Fin m → ℤ) : Prop where
  entries_mem : ∀ i j, M i j ∈ ({-1, 0, 1} : Set ℤ)
  zero_iff : ∀ i j, M i j = 0 ↔ i = j
  skew_symm : ∀ i j, i ≠ j → M i j = -M j i

/-- Definitional unfolding of `IsSkewSignMatrix`. -/
lemma isSkewSignMatrix_def (m : ℕ) (M : Fin m → Fin m → ℤ) :
    IsSkewSignMatrix m M ↔
      (∀ i j, M i j ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ i j, M i j = 0 ↔ i = j) ∧
      (∀ i j, i ≠ j → M i j = -M j i) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Coordinate of the `2m` signed row vectors `±a^{(i)}` (`v : Fin m ⊕ Fin m`) at column `j`. -/
def skewSignCoord {m : ℕ} (M : Fin m → Fin m → ℤ) (v : Fin m ⊕ Fin m) (j : Fin m) : ℤ :=
  match v with
  | Sum.inl i => M i j
  | Sum.inr i => -M i j

private def skewSignIdx {m : ℕ} : Fin m ⊕ Fin m → Fin m
  | Sum.inl i => i
  | Sum.inr i => i

private def skewSignVal {m : ℕ} : Fin m ⊕ Fin m → ℤ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

private lemma skewSignCoord_eq_mul {m : ℕ} (M : Fin m → Fin m → ℤ)
    (v : Fin m ⊕ Fin m) (j : Fin m) :
    skewSignCoord M v j = skewSignVal v * M (skewSignIdx v) j := by
  cases v <;> simp [skewSignCoord, skewSignVal, skewSignIdx]

private lemma skewSignVal_sq {m : ℕ} (v : Fin m ⊕ Fin m) : skewSignVal v ^ 2 = 1 := by
  cases v <;> rfl

private lemma skewSignVal_ne_zero {m : ℕ} (v : Fin m ⊕ Fin m) : skewSignVal v ≠ 0 := by
  cases v <;> norm_num [skewSignVal]

private lemma skewSignCoord_mem {m : ℕ} {M : Fin m → Fin m → ℤ} (hM : IsSkewSignMatrix m M)
    (v : Fin m ⊕ Fin m) (j : Fin m) :
    skewSignCoord M v j ∈ ({-1, 0, 1} : Set ℤ) := by
  have hm := hM.entries_mem (skewSignIdx v) j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
  rw [skewSignCoord_eq_mul]
  cases v <;> simp only [skewSignVal, one_mul, neg_mul] <;> omega

private lemma skewSignCoord_eq_zero_iff {m : ℕ} {M : Fin m → Fin m → ℤ}
    (hM : IsSkewSignMatrix m M) (v : Fin m ⊕ Fin m) (j : Fin m) :
    skewSignCoord M v j = 0 ↔ skewSignIdx v = j := by
  rw [skewSignCoord_eq_mul, mul_eq_zero, or_iff_right (skewSignVal_ne_zero v)]
  exact hM.zero_iff (skewSignIdx v) j

private lemma skewSignCoord_sq_eq_one {m : ℕ} {M : Fin m → Fin m → ℤ}
    (hM : IsSkewSignMatrix m M) {v : Fin m ⊕ Fin m} {j : Fin m} (hj : skewSignIdx v ≠ j) :
    skewSignCoord M v j ^ 2 = 1 := by
  have hmem := skewSignCoord_mem hM v j
  have hne : skewSignCoord M v j ≠ 0 := fun h ↦ hj ((skewSignCoord_eq_zero_iff hM v j).mp h)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h0 | h2
  · rw [h1]; decide
  · exact absurd h0 hne
  · rw [h2]; decide

private lemma skewSign_mul_symm {m : ℕ} {M : Fin m → Fin m → ℤ}
    (hM : IsSkewSignMatrix m M) {a b : Fin m} (hab : a ≠ b) :
    M a b * M b a = -1 := by
  have ha : M a b ≠ 0 := fun h ↦ hab ((hM.zero_iff a b).mp h)
  have hmem := hM.entries_mem a b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rw [hM.skew_symm b a hab.symm]
  rcases hmem with h1 | h0 | h2 <;> simp_all

/-- The `j`-th tripartition `(A_j, B_j, C_j)` of `Fin m ⊕ Fin m` into vertices whose `j`-th
coordinate is `1`, `-1`, and `0`, respectively. -/
def skewSignTripartition {m : ℕ} (M : Fin m → Fin m → ℤ) (j : Fin m) :
    Fin 3 → Finset (Fin m ⊕ Fin m) :=
  fun c ↦
    if c = 0 then Finset.univ.filter (fun v ↦ skewSignCoord M v j = 1)
    else if c = 1 then Finset.univ.filter (fun v ↦ skewSignCoord M v j = -1)
    else Finset.univ.filter (fun v ↦ skewSignCoord M v j = 0)

private lemma pairwise_disjoint_skewSignTripartition {m : ℕ}
    (M : Fin m → Fin m → ℤ) (j : Fin m) :
    Pairwise (Function.onFun Disjoint (skewSignTripartition M j)) := by
  intro a b hab
  rw [Function.onFun, Finset.disjoint_left]
  intro v hva hvb
  fin_cases a <;> fin_cases b <;>
    simp only [skewSignTripartition, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb hab <;>
    omega

private lemma mem_completePartite_skewSignTripartition_iff {m : ℕ}
    {M : Fin m → Fin m → ℤ} (hM : IsSkewSignMatrix m M) (j : Fin m)
    {u v w : Fin m ⊕ Fin m} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w} : Finset (Fin m ⊕ Fin m)) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts (skewSignTripartition M j)).edges ↔
      (skewSignCoord M u j = 0 ∧ skewSignCoord M v j + skewSignCoord M w j = 0 ∧
        skewSignCoord M v j ≠ 0) ∨
      (skewSignCoord M v j = 0 ∧ skewSignCoord M u j + skewSignCoord M w j = 0 ∧
        skewSignCoord M u j ≠ 0) ∨
      (skewSignCoord M w j = 0 ∧ skewSignCoord M u j + skewSignCoord M v j = 0 ∧
        skewSignCoord M u j ≠ 0) := by
  rw [TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges]
  have hcard : ({u, v, w} : Finset (Fin m ⊕ Fin m)).card = 3 :=
    Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩
  simp only [hcard, pairwise_disjoint_skewSignTripartition M j, true_and]
  have hu := skewSignCoord_mem hM u j
  have hv := skewSignCoord_mem hM v j
  have hw := skewSignCoord_mem hM w j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv hw
  have hfin : (∀ c : Fin 3, (({u, v, w} : Finset (Fin m ⊕ Fin m)) ∩
      skewSignTripartition M j c).Nonempty) ↔
      (skewSignCoord M u j = 1 ∨ skewSignCoord M v j = 1 ∨ skewSignCoord M w j = 1) ∧
      (skewSignCoord M u j = -1 ∨ skewSignCoord M v j = -1 ∨ skewSignCoord M w j = -1) ∧
      (skewSignCoord M u j = 0 ∨ skewSignCoord M v j = 0 ∨ skewSignCoord M w j = 0) := by
    constructor
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := hall 0
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          skewSignTripartition, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨hx0 | hx0 | hx0, h1⟩ <;> rw [hx0] at h1 <;> simp [h1]
      · obtain ⟨x, hx⟩ := hall 1
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          skewSignTripartition, (by decide : (1 : Fin 3) ≠ 0), ↓reduceIte,
          Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨hx0 | hx0 | hx0, h1⟩ <;> rw [hx0] at h1 <;> simp [h1]
      · obtain ⟨x, hx⟩ := hall 2
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          skewSignTripartition, Fin.reduceEq, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx
        rcases hx with ⟨hx0 | hx0 | hx0, h1⟩ <;> rw [hx0] at h1 <;> simp [h1]
    · rintro ⟨h0, h1, h2⟩ c
      fin_cases c
      · rcases h0 with h | h | h
        · exact ⟨u, by simp [skewSignTripartition, h]⟩
        · exact ⟨v, by simp [skewSignTripartition, h]⟩
        · exact ⟨w, by simp [skewSignTripartition, h]⟩
      · have h10 : (1 : Fin 3) ≠ 0 := by decide
        rcases h1 with h | h | h
        · exact ⟨u, by simp [skewSignTripartition, h10, h]⟩
        · exact ⟨v, by simp [skewSignTripartition, h10, h]⟩
        · exact ⟨w, by simp [skewSignTripartition, h10, h]⟩
      · have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        rcases h2 with h | h | h
        · exact ⟨u, by simp [skewSignTripartition, h20, h21, h]⟩
        · exact ⟨v, by simp [skewSignTripartition, h20, h21, h]⟩
        · exact ⟨w, by simp [skewSignTripartition, h20, h21, h]⟩
  rw [hfin]
  rcases hu with ha | ha | ha <;> rcases hv with hb | hb | hb <;> rcases hw with hc | hc | hc <;>
    simp [ha, hb, hc]

private lemma odd_cover_antipodal_triple {m : ℕ} {M : Fin m → Fin m → ℤ}
    (hM : IsSkewSignMatrix m M) {u v w : Fin m ⊕ Fin m}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hidx : skewSignIdx u = skewSignIdx v) :
    #{j : Fin m | ({u, v, w} : Finset (Fin m ⊕ Fin m)) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts
          (skewSignTripartition M j)).edges} % 2 = 1 := by
  have hsgn : skewSignVal u + skewSignVal v = 0 := by
    cases u <;> cases v <;> simp_all [skewSignIdx, skewSignVal]
  have hwi : skewSignIdx w ≠ skewSignIdx u := by
    intro h
    cases u <;> cases v <;> cases w <;> simp_all [skewSignIdx]
  have hfilt :
      Finset.univ.filter (fun j : Fin m ↦ ({u, v, w} : Finset (Fin m ⊕ Fin m)) ∈
          (TauCeti.UniformHypergraph.completePartiteOfParts (skewSignTripartition M j)).edges) =
        {skewSignIdx w} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      mem_completePartite_skewSignTripartition_iff hM j huv huw hvw,
      skewSignCoord_eq_zero_iff hM]
    constructor
    · rintro (⟨hju, _, h_neq⟩ | ⟨hjv, _, h_neq⟩ | ⟨hjw, _, _⟩)
      · exact absurd (hidx.symm.trans hju) ((skewSignCoord_eq_zero_iff hM v j).not.mp h_neq)
      · exact absurd (hidx.trans hjv) ((skewSignCoord_eq_zero_iff hM u j).not.mp h_neq)
      · exact hjw.symm
    · rintro rfl
      right; right
      refine ⟨rfl, ?_, ?_⟩
      · rw [skewSignCoord_eq_mul, skewSignCoord_eq_mul, ← hidx, ← add_mul, hsgn, zero_mul]
      · intro h0
        exact hwi ((skewSignCoord_eq_zero_iff hM u (skewSignIdx w)).mp h0).symm
  rw [hfilt, Finset.card_singleton]

private lemma mem_skewSignTripartition_at_idx_iff {m : ℕ} {M : Fin m → Fin m → ℤ}
    (hM : IsSkewSignMatrix m M) {x y z : Fin m ⊕ Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h12 : skewSignIdx x ≠ skewSignIdx y) (h13 : skewSignIdx x ≠ skewSignIdx z) :
    ({x, y, z} : Finset (Fin m ⊕ Fin m)) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts
          (skewSignTripartition M (skewSignIdx x))).edges ↔
      skewSignCoord M y (skewSignIdx x) * skewSignCoord M z (skewSignIdx x) = -1 := by
  rw [mem_completePartite_skewSignTripartition_iff hM (skewSignIdx x) hxy hxz hyz]
  simp only [skewSignCoord_eq_zero_iff hM, true_and, h12.symm, h13.symm, false_and, or_false]
  have hy := skewSignCoord_mem hM y (skewSignIdx x)
  have hz := skewSignCoord_mem hM z (skewSignIdx x)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
  rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;> simp [hy, hz]

private lemma card_filter_triple {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #(({a, b, c} : Finset α).filter P) =
      (if P a then 1 else 0) + (if P b then 1 else 0) + (if P c then 1 else 0) := by
  have ha : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  have ha1 : a ∉ insert b (∅ : Finset α) := by simp [hab]
  have ha2 : a ∉ ({c} : Finset α) := by simp [hac]
  have hb1 : b ∉ ({c} : Finset α) := by simp [hbc]
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  split_ifs
  · rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb1, Finset.card_singleton]
  · rw [Finset.card_insert_of_notMem ha1, Finset.card_insert_of_notMem (by simp), Finset.card_empty]
  · rw [Finset.card_insert_of_notMem ha2, Finset.card_singleton]
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_empty]
  · rw [Finset.card_insert_of_notMem hb1, Finset.card_singleton]
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_empty]
  · rw [Finset.card_singleton]
  · rw [Finset.card_empty]

private lemma triple_swap_first {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact or_left_comm

private lemma triple_cycle_last {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

private lemma odd_cover_distinct_idx_triple {m : ℕ} {M : Fin m → Fin m → ℤ}
    (hM : IsSkewSignMatrix m M) {u v w : Fin m ⊕ Fin m}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h12 : skewSignIdx u ≠ skewSignIdx v)
    (h13 : skewSignIdx u ≠ skewSignIdx w)
    (h23 : skewSignIdx v ≠ skewSignIdx w) :
    #{j : Fin m | ({u, v, w} : Finset (Fin m ⊕ Fin m)) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts
          (skewSignTripartition M j)).edges} % 2 = 1 := by
  let S : Finset (Fin m) := {skewSignIdx u, skewSignIdx v, skewSignIdx w}
  have hsub :
      Finset.univ.filter (fun j : Fin m ↦ ({u, v, w} : Finset (Fin m ⊕ Fin m)) ∈
          (TauCeti.UniformHypergraph.completePartiteOfParts (skewSignTripartition M j)).edges) =
        S.filter (fun j : Fin m ↦ ({u, v, w} : Finset (Fin m ⊕ Fin m)) ∈
          (TauCeti.UniformHypergraph.completePartiteOfParts (skewSignTripartition M j)).edges) := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mem_completePartite_skewSignTripartition_iff hM j huv huw hvw,
      skewSignCoord_eq_zero_iff hM]
    tauto
  rw [hsub]
  let p₁ : ℤ := skewSignCoord M v (skewSignIdx u) * skewSignCoord M w (skewSignIdx u)
  let p₂ : ℤ := skewSignCoord M u (skewSignIdx v) * skewSignCoord M w (skewSignIdx v)
  let p₃ : ℤ := skewSignCoord M u (skewSignIdx w) * skewSignCoord M v (skewSignIdx w)
  have h_iff₁ := mem_skewSignTripartition_at_idx_iff hM huv huw hvw h12 h13
  have h_iff₂ :
      ({u, v, w} : Finset (Fin m ⊕ Fin m)) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts
          (skewSignTripartition M (skewSignIdx v))).edges ↔ p₂ = -1 := by
    rw [triple_swap_first u v w]
    exact mem_skewSignTripartition_at_idx_iff hM huv.symm hvw huw h12.symm h23
  have h_iff₃ :
      ({u, v, w} : Finset (Fin m ⊕ Fin m)) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts
          (skewSignTripartition M (skewSignIdx w))).edges ↔ p₃ = -1 := by
    rw [triple_cycle_last u v w]
    exact mem_skewSignTripartition_at_idx_iff hM huw.symm hvw.symm huv h13.symm h23.symm
  rw [card_filter_triple _ h12 h13 h23]
  simp only [h_iff₁, h_iff₂, h_iff₃]
  have hp1_sq : p₁ ^ 2 = 1 := by
    dsimp only [p₁]
    rw [mul_pow, skewSignCoord_sq_eq_one hM h12.symm, skewSignCoord_sq_eq_one hM h13.symm, one_mul]
  have hp2_sq : p₂ ^ 2 = 1 := by
    dsimp only [p₂]
    rw [mul_pow, skewSignCoord_sq_eq_one hM h12, skewSignCoord_sq_eq_one hM h23.symm, one_mul]
  have hp3_sq : p₃ ^ 2 = 1 := by
    dsimp only [p₃]
    rw [mul_pow, skewSignCoord_sq_eq_one hM h13, skewSignCoord_sq_eq_one hM h23, one_mul]
  have hprod : p₁ * p₂ * p₃ = -1 := by
    dsimp only [p₁, p₂, p₃]
    simp only [skewSignCoord_eq_mul]
    calc
      (skewSignVal v * M (skewSignIdx v) (skewSignIdx u)) *
          (skewSignVal w * M (skewSignIdx w) (skewSignIdx u)) *
          ((skewSignVal u * M (skewSignIdx u) (skewSignIdx v)) *
            (skewSignVal w * M (skewSignIdx w) (skewSignIdx v))) *
          ((skewSignVal u * M (skewSignIdx u) (skewSignIdx w)) *
            (skewSignVal v * M (skewSignIdx v) (skewSignIdx w)))
          = (skewSignVal u ^ 2) * (skewSignVal v ^ 2) * (skewSignVal w ^ 2) *
              (M (skewSignIdx u) (skewSignIdx v) * M (skewSignIdx v) (skewSignIdx u)) *
              (M (skewSignIdx u) (skewSignIdx w) * M (skewSignIdx w) (skewSignIdx u)) *
              (M (skewSignIdx v) (skewSignIdx w) * M (skewSignIdx w) (skewSignIdx v)) := by ring
      _ = 1 * 1 * 1 * (-1) * (-1) * (-1) := by
          rw [skewSignVal_sq, skewSignVal_sq, skewSignVal_sq,
            skewSign_mul_symm hM h12, skewSign_mul_symm hM h13, skewSign_mul_symm hM h23]
      _ = -1 := by decide
  rcases sq_eq_one_iff.mp hp1_sq with h1 | h1 <;>
    rcases sq_eq_one_iff.mp hp2_sq with h2 | h2 <;>
    rcases sq_eq_one_iff.mp hp3_sq with h3 | h3
  all_goals
    simp only [p₁, p₂, p₃] at h1 h2 h3
    dsimp only [p₁, p₂, p₃] at hprod ⊢
    simp [h1, h2, h3] at hprod ⊢

private lemma filter_completePartite_eq_empty_of_card_ne {V : Type*} [Fintype V] [DecidableEq V]
    {m r : ℕ} (P : Fin m → Fin r → Finset V) {e : Finset V} (hcard : e.card ≠ r) :
    #{j : Fin m | e ∈ (TauCeti.UniformHypergraph.completePartiteOfParts (P j)).edges} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hm
  exact hcard (TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges.mp hm).1

/-- Any `m × m` skew-sign matrix induces a complete-`3`-partite odd cover of `K_{2m}^{(3)}`
of size `m`. -/
theorem isCompletePartiteOddCover_skewSignTripartition {m : ℕ} {M : Fin m → Fin m → ℤ}
    (hM : IsSkewSignMatrix m M) :
    TauCeti.UniformHypergraph.IsCompletePartiteOddCover Finset.univ
      (skewSignTripartition M)
      (TauCeti.UniformHypergraph.complete 3 (Fin m ⊕ Fin m)) := by
  refine ⟨fun j _ ↦ pairwise_disjoint_skewSignTripartition M j, fun e ↦ ?_⟩
  by_cases hcard : e.card = 3
  · have hmem : e ∈ (TauCeti.UniformHypergraph.complete 3 (Fin m ⊕ Fin m)).edges :=
      TauCeti.UniformHypergraph.mem_edges_complete.mpr hcard
    simp only [hmem, ↓reduceIte]
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    by_cases h12 : skewSignIdx u = skewSignIdx v
    · exact odd_cover_antipodal_triple hM huv huw hvw h12
    · by_cases h13 : skewSignIdx u = skewSignIdx w
      · rw [triple_cycle_last u v w]
        exact odd_cover_antipodal_triple hM huw.symm hvw.symm huv h13.symm
      · by_cases h23 : skewSignIdx v = skewSignIdx w
        · rw [triple_cycle_last u v w, triple_cycle_last w u v]
          exact odd_cover_antipodal_triple hM hvw huv.symm huw.symm h23
        · exact odd_cover_distinct_idx_triple hM huv huw hvw h12 h13 h23
  · have hnot : e ∉ (TauCeti.UniformHypergraph.complete 3 (Fin m ⊕ Fin m)).edges := by simp [hcard]
    simp [hnot, filter_completePartite_eq_empty_of_card_ne (skewSignTripartition M) hcard]

/-- Upper bound `b_3(2m) ≤ m` whenever an `m × m` skew-sign matrix exists. -/
theorem oddCoverNumber_two_mul_le_of_isSkewSignMatrix {m : ℕ} {M : Fin m → Fin m → ℤ}
    (hM : IsSkewSignMatrix m M) :
    TauCeti.UniformHypergraph.oddCoverNumber 3 (2 * m) ≤ m :=
  TauCeti.UniformHypergraph.oddCoverNumber_le_of_isCompletePartiteOddCover
    (by simp [Nat.two_mul]) (isCompletePartiteOddCover_skewSignTripartition hM)

end GeneralSkewSign

section BuchananMatrix

/-- Superdiagonal step sign `s(i) ∈ {-1, 1}` in Buchanan et al.'s `4k × 4k` skew-sign matrix:
`-1` when `i ≡ 0, 3 (mod 4)` (corresponding to `1`-based `i + 1 ≡ 0, 1 (mod 4)`), and `1`
otherwise. -/
def buchananStepSign (i : ℕ) : ℤ :=
  if i % 4 = 0 ∨ i % 4 = 3 then -1 else 1

/-- Unbounded integer entry `(i, j)` of Buchanan et al.'s skew-sign matrix. -/
def rawBuchanan (i j : ℕ) : ℤ :=
  if i = j then 0
  else if i < j then
    if j = i + 1 then buchananStepSign i else -1
  else
    if i = j + 1 then -buchananStepSign j else 1

/-- Buchanan et al.'s `4k × 4k` skew-sign matrix over `ℤ`. -/
def buchananMatrix (k : ℕ) (i j : Fin (4 * k)) : ℤ :=
  rawBuchanan i.1 j.1

/-- `buchananMatrix k` is a `4k × 4k` skew-sign matrix for every `k : ℕ`. -/
theorem isSkewSignMatrix_buchananMatrix (k : ℕ) :
    IsSkewSignMatrix (4 * k) (buchananMatrix k) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [buchananMatrix, rawBuchanan, buchananStepSign]
    split_ifs <;> simp
  · simp only [buchananMatrix, rawBuchanan, buchananStepSign, Fin.ext_iff]
    by_cases hij : i.1 = j.1
    · simp [hij]
    · simp only [hij, ↓reduceIte, iff_false]
      split_ifs <;> norm_num
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp only [buchananMatrix, rawBuchanan]
    split_ifs <;> omega

private lemma sum_rawBuchanan_prefix {a b : ℕ} (hab : a < b) :
    ∑ j ∈ Finset.range a, rawBuchanan a j * rawBuchanan b j =
      if a = 0 then 0 else (a : ℤ) - 1 - buchananStepSign (a - 1) := by
  rcases a with _ | a'
  · simp
  · rw [Finset.sum_range_succ]
    have hprev :
        ∑ j ∈ Finset.range a', rawBuchanan (a' + 1) j * rawBuchanan b j = (a' : ℤ) := by
      have h1 : ∀ j ∈ Finset.range a', rawBuchanan (a' + 1) j * rawBuchanan b j = 1 := by
        intro j hj; have hja : j < a' := Finset.mem_range.mp hj
        simp only [rawBuchanan]; split_ifs <;> norm_num <;> omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hlast : rawBuchanan (a' + 1) a' * rawBuchanan b a' = -buchananStepSign a' := by
      simp only [rawBuchanan]; split_ifs <;> norm_num <;> omega
    rw [hprev, hlast]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]
    ring

private lemma sum_rawBuchanan_middle {a b : ℕ} (hab : a < b) :
    ∑ j ∈ Finset.Ico (a + 1) b, rawBuchanan a j * rawBuchanan b j =
      if b = a + 1 then 0
      else if b = a + 2 then -buchananStepSign a * buchananStepSign (a + 1)
      else buchananStepSign a + buchananStepSign (b - 1) - ((b : ℤ) - (a : ℤ) - 3) := by
  split_ifs with h1 h2
  · subst h1; simp
  · subst h2
    have hico : Finset.Ico (a + 1) (a + 2) = {a + 1} := by ext x; simp
    have h1' : rawBuchanan a (a + 1) = buchananStepSign a := by
      simp only [rawBuchanan]; split_ifs <;> omega
    have h2' : rawBuchanan (a + 2) (a + 1) = -buchananStepSign (a + 1) := by
      simp only [rawBuchanan]; split_ifs <;> omega
    rw [hico, Finset.sum_singleton, h1', h2']
    ring
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [Finset.sum_Ico_succ_top (by omega : a + 1 ≤ c),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : a + 1 < c)]
    have hfirst : rawBuchanan a (a + 1) * rawBuchanan (c + 1) (a + 1) = buchananStepSign a := by
      simp only [rawBuchanan]; split_ifs <;> norm_num <;> omega
    have hlast : rawBuchanan a c * rawBuchanan (c + 1) c = buchananStepSign c := by
      simp only [rawBuchanan]; split_ifs <;> norm_num <;> omega
    have hmid :
        ∑ j ∈ Finset.Ico (a + 2) c, rawBuchanan a j * rawBuchanan (c + 1) j =
          -((c - (a + 2) : ℕ) : ℤ) := by
      have h1 : ∀ j ∈ Finset.Ico (a + 2) c, rawBuchanan a j * rawBuchanan (c + 1) j = -1 := by
        intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hja, hjc⟩
        simp only [rawBuchanan]; split_ifs <;> norm_num <;> omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg_one]
    rw [hfirst, hlast, hmid]
    have hcast : ((c - (a + 2) : ℕ) : ℤ) = (c : ℤ) - ((a + 2 : ℕ) : ℤ) :=
      Nat.cast_sub (by omega)
    rw [hcast]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

/-- The inner product over `ℤ` of any two distinct rows of `buchananMatrix k` is divisible by `4`.
-/
theorem exists_sum_buchananMatrix_mul_eq_four_mul (k : ℕ) {i₁ i₂ : Fin (4 * k)} (hne : i₁ ≠ i₂) :
    ∃ d : ℤ, ∑ j : Fin (4 * k), buchananMatrix k i₁ j * buchananMatrix k i₂ j = 4 * d := by
  suffices h : ∀ a b : ℕ, a < b → b < 4 * k →
      (∑ j ∈ Finset.range (4 * k), rawBuchanan a j * rawBuchanan b j) % 4 = 0 by
    have hsum1 :
        ∑ j : Fin (4 * k), buchananMatrix k i₁ j * buchananMatrix k i₂ j =
          ∑ j ∈ Finset.range (4 * k), rawBuchanan i₁.1 j * rawBuchanan i₂.1 j :=
      Fin.sum_univ_eq_sum_range (fun j ↦ rawBuchanan i₁.1 j * rawBuchanan i₂.1 j) (4 * k)
    have hsum2 :
        ∑ j ∈ Finset.range (4 * k), rawBuchanan i₁.1 j * rawBuchanan i₂.1 j =
          ∑ j ∈ Finset.range (4 * k),
            rawBuchanan (min i₁.1 i₂.1) j * rawBuchanan (max i₁.1 i₂.1) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · simp [Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le]
      · simp [Nat.min_eq_right hgt.le, Nat.max_eq_left hgt.le, mul_comm]
    have hab : min i₁.1 i₂.1 < max i₁.1 i₂.1 := by
      have := Fin.val_ne_of_ne hne; omega
    have hmod := h (min i₁.1 i₂.1) (max i₁.1 i₂.1) hab (max_lt i₁.2 i₂.2)
    rw [hsum1, hsum2]
    set S := ∑ j ∈ Finset.range (4 * k),
      rawBuchanan (min i₁.1 i₂.1) j * rawBuchanan (max i₁.1 i₂.1) j
    exact ⟨S / 4, by omega⟩
  intro a b hab hb
  have hk4 : 4 ≤ 4 * k := by omega
  have hsplit1 :
      ∑ j ∈ Finset.range (4 * k), rawBuchanan a j * rawBuchanan b j =
        (∑ j ∈ Finset.range (b + 2), rawBuchanan a j * rawBuchanan b j) +
          (∑ j ∈ Finset.Ico (b + 2) (4 * k), rawBuchanan a j * rawBuchanan b j) -
          (if b = 4 * k - 1 then 1 else 0) := by
    by_cases htop : b + 2 ≤ 4 * k
    · have hne_top : b ≠ 4 * k - 1 := by omega
      simp [hne_top, (Finset.sum_range_add_sum_Ico _ htop).symm]
    · have hbeq : b = 4 * k - 1 := by omega
      subst hbeq
      have hico : Finset.Ico (4 * k - 1 + 2) (4 * k) = ∅ := by ext x; simp; omega
      have hr : 4 * k - 1 + 2 = (4 * k) + 1 := by omega
      have h1 : rawBuchanan a (4 * k) = -1 := by
        simp only [rawBuchanan]; split_ifs <;> omega
      have h2 : rawBuchanan (4 * k - 1) (4 * k) = -1 := by
        simp only [rawBuchanan, buchananStepSign]; split_ifs <;> omega
      rw [hico, Finset.sum_empty, add_zero, hr, Finset.sum_range_succ, h1, h2]
      simp only [↓reduceIte]
      ring
  have htail :
      (∑ j ∈ Finset.Ico (b + 2) (4 * k), rawBuchanan a j * rawBuchanan b j) -
        (if b = 4 * k - 1 then 1 else 0) = 4 * (k : ℤ) - ((b : ℤ) + 2) := by
    have h1 : ∀ j ∈ Finset.Ico (b + 2) (4 * k), rawBuchanan a j * rawBuchanan b j = 1 := by
      intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hjb, _⟩
      simp only [rawBuchanan]; split_ifs <;> norm_num <;> omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    by_cases htop : b + 2 ≤ 4 * k
    · have hne_top : b ≠ 4 * k - 1 := by omega
      have hcast : ((4 * k - (b + 2) : ℕ) : ℤ) = ((4 * k : ℕ) : ℤ) - ((b + 2 : ℕ) : ℤ) :=
        Nat.cast_sub htop
      simp only [hne_top, ↓reduceIte, hcast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, sub_zero]
    · have hbeq : b = 4 * k - 1 := by omega
      subst hbeq
      have h0 : 4 * k - (4 * k - 1 + 2) = 0 := by omega
      simp only [↓reduceIte, h0, Nat.cast_zero]
      omega
  have hsplit2 :
      ∑ j ∈ Finset.range (b + 2), rawBuchanan a j * rawBuchanan b j =
        (∑ j ∈ Finset.range a, rawBuchanan a j * rawBuchanan b j) +
          (∑ j ∈ Finset.Ico (a + 1) b, rawBuchanan a j * rawBuchanan b j) -
          buchananStepSign b := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hbb1 : rawBuchanan a (b + 1) * rawBuchanan b (b + 1) = -buchananStepSign b := by
      simp only [rawBuchanan]; split_ifs <;> norm_num <;> omega
    have hbb : rawBuchanan a b * rawBuchanan b b = 0 := by simp [rawBuchanan]
    rw [hbb1, hbb, add_zero, ← Finset.sum_range_add_sum_Ico _ (by omega : a + 1 ≤ b),
      Finset.sum_range_succ]
    have haa : rawBuchanan a a * rawBuchanan b a = 0 := by simp [rawBuchanan]
    rw [haa, add_zero]; ring
  have hpair : ∀ x : ℕ,
      (x % 4 = 0 ∧ buchananStepSign x = -1 ∧ buchananStepSign (x + 1) = 1) ∨
      (x % 4 = 1 ∧ buchananStepSign x = 1 ∧ buchananStepSign (x + 1) = 1) ∨
      (x % 4 = 2 ∧ buchananStepSign x = 1 ∧ buchananStepSign (x + 1) = -1) ∨
      (x % 4 = 3 ∧ buchananStepSign x = -1 ∧ buchananStepSign (x + 1) = -1) := fun x ↦ by
    simp only [buchananStepSign]; split_ifs <;> omega
  have hcombine :
      ∑ j ∈ Finset.range (4 * k), rawBuchanan a j * rawBuchanan b j =
        (∑ j ∈ Finset.range a, rawBuchanan a j * rawBuchanan b j) +
          (∑ j ∈ Finset.Ico (a + 1) b, rawBuchanan a j * rawBuchanan b j) -
          buchananStepSign b + (4 * (k : ℤ) - ((b : ℤ) + 2)) := by
    rw [hsplit1, add_sub_assoc, htail, ← add_sub_assoc, hsplit2, add_sub_assoc]
  rw [hcombine, sum_rawBuchanan_prefix hab, sum_rawBuchanan_middle hab]
  by_cases hb1 : b = a + 1
  · subst hb1
    simp only [↓reduceIte]
    rcases a with _ | a'
    · rcases hpair 0 with ⟨_, _, hs1⟩ | ⟨_, _, hs1⟩ | ⟨_, _, hs1⟩ | ⟨_, _, hs1⟩ <;>
        simp only [hs1, Nat.cast_zero, Nat.cast_add, Nat.cast_one, ↓reduceIte] <;> omega
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rcases hpair a' with ⟨_, hs0, _⟩ | ⟨_, hs0, _⟩ | ⟨_, hs0, _⟩ | ⟨_, hs0, _⟩ <;>
        rcases hpair (a' + 2) with ⟨_, hs2, _⟩ | ⟨_, hs2, _⟩ | ⟨_, hs2, _⟩ | ⟨_, hs2, _⟩ <;>
        simp only [hs0, hs2, Nat.cast_add, Nat.cast_one] <;> omega
  · by_cases hb2 : b = a + 2
    · subst hb2
      simp only [hb1, ↓reduceIte]
      rcases a with _ | a'
      · rcases hpair 0 with ⟨_, hs0, hs1⟩ | ⟨_, hs0, hs1⟩ | ⟨_, hs0, hs1⟩ | ⟨_, hs0, hs1⟩ <;>
          rcases hpair 2 with ⟨_, hs2, _⟩ | ⟨_, hs2, _⟩ | ⟨_, hs2, _⟩ | ⟨_, hs2, _⟩ <;>
          simp only [hs0, hs1, hs2, Nat.cast_zero] <;> omega
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rcases hpair a' with ⟨_, hsp, hs0⟩ | ⟨_, hsp, hs0⟩ | ⟨_, hsp, hs0⟩ | ⟨_, hsp, hs0⟩ <;>
          rcases hpair (a' + 2) with
            ⟨_, hs1, hs2⟩ | ⟨_, hs1, hs2⟩ | ⟨_, hs1, hs2⟩ | ⟨_, hs1, hs2⟩ <;>
          simp only [hsp, hs0, hs1, hs2, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;> omega
    · simp only [hb1, hb2, ↓reduceIte]
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rcases a with _ | a'
      · rcases hpair 0 with ⟨_, hs0, _⟩ | ⟨_, hs0, _⟩ | ⟨_, hs0, _⟩ | ⟨_, hs0, _⟩ <;>
          rcases hpair b' with
            ⟨_, hsb0, hsb1⟩ | ⟨_, hsb0, hsb1⟩ | ⟨_, hsb0, hsb1⟩ | ⟨_, hsb0, hsb1⟩ <;>
          simp only [hs0, hsb0, hsb1, Nat.cast_zero, Nat.cast_add, Nat.cast_one] <;>
          omega
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rcases hpair a' with
            ⟨_, hsa0, hsa1⟩ | ⟨_, hsa0, hsa1⟩ | ⟨_, hsa0, hsa1⟩ | ⟨_, hsa0, hsa1⟩ <;>
          rcases hpair b' with
            ⟨_, hsb0, hsb1⟩ | ⟨_, hsb0, hsb1⟩ | ⟨_, hsb0, hsb1⟩ | ⟨_, hsb0, hsb1⟩ <;>
          simp only [hsa0, hsa1, hsb0, hsb1, Nat.cast_add, Nat.cast_one] <;> omega

end BuchananMatrix

section BicliqueAndExtension

/-- The positive color class `A_j` of `skewSignTripartition M j`. -/
def skewSignLeftPart {m : ℕ} (M : Fin m → Fin m → ℤ) (j : Fin m) : Finset (Fin m ⊕ Fin m) :=
  skewSignTripartition M j 0

/-- The negative color class `B_j` of `skewSignTripartition M j`. -/
def skewSignRightPart {m : ℕ} (M : Fin m → Fin m → ℤ) (j : Fin m) : Finset (Fin m ⊕ Fin m) :=
  skewSignTripartition M j 1

private lemma mem_biclique_skewSign_iff {m : ℕ} {M : Fin m → Fin m → ℤ}
    (hM : IsSkewSignMatrix m M) (j : Fin m) (u w : Fin m ⊕ Fin m) :
    ((u ∈ skewSignLeftPart M j ∧ w ∈ skewSignRightPart M j) ∨
      (w ∈ skewSignLeftPart M j ∧ u ∈ skewSignRightPart M j)) ↔
      skewSignCoord M u j * skewSignCoord M w j = -1 := by
  simp only [skewSignLeftPart, skewSignRightPart, skewSignTripartition, ↓reduceIte,
    (by decide : (1 : Fin 3) ≠ 0), Finset.mem_filter, Finset.mem_univ, true_and]
  have hu := skewSignCoord_mem hM u j
  have hw := skewSignCoord_mem hM w j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
  rcases hu with h | h | h <;> rcases hw with k | k | k <;> simp [h, k]

/-- The `4k` bicliques `(A_j, B_j)` from Buchanan et al.'s `4k × 4k` skew-sign matrix form a
biclique odd cover of `K_{8k}` for every `k ≥ 1`. -/
theorem isBicliqueOddCover_buchanan {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.IsBicliqueOddCover Finset.univ
      (skewSignLeftPart (buchananMatrix k))
      (skewSignRightPart (buchananMatrix k))
      (⊤ : SimpleGraph (Fin (4 * k) ⊕ Fin (4 * k))) := by
  have hM := isSkewSignMatrix_buchananMatrix k
  refine ⟨fun j _ ↦ pairwise_disjoint_skewSignTripartition (buchananMatrix k) j (by decide),
    fun u w huw ↦ ?_⟩
  simp only [SimpleGraph.top_adj]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd huw h)]
  have hcongr :
      #{j : Fin (4 * k) | (u ∈ skewSignLeftPart (buchananMatrix k) j ∧
            w ∈ skewSignRightPart (buchananMatrix k) j) ∨
          (w ∈ skewSignLeftPart (buchananMatrix k) j ∧
            u ∈ skewSignRightPart (buchananMatrix k) j)} =
        #{j : Fin (4 * k) |
          skewSignCoord (buchananMatrix k) u j * skewSignCoord (buchananMatrix k) w j = -1} := by
    congr 1; ext j; simp [mem_biclique_skewSign_iff hM]
  rw [hcongr]
  by_cases hidx : skewSignIdx u = skewSignIdx w
  · have hsgn : skewSignVal u * skewSignVal w = -1 := by
      cases u <;> cases w <;> simp_all [skewSignIdx, skewSignVal]
    have hfilt :
        Finset.univ.filter (fun j : Fin (4 * k) ↦
            skewSignCoord (buchananMatrix k) u j * skewSignCoord (buchananMatrix k) w j = -1) =
          Finset.univ.erase (skewSignIdx u) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        skewSignCoord_eq_mul, ← hidx, and_true]
      have hmul :
          (skewSignVal u * buchananMatrix k (skewSignIdx u) j) *
              (skewSignVal w * buchananMatrix k (skewSignIdx u) j) =
            -(buchananMatrix k (skewSignIdx u) j ^ 2) := by
        calc
          (skewSignVal u * buchananMatrix k (skewSignIdx u) j) *
              (skewSignVal w * buchananMatrix k (skewSignIdx u) j)
              = (skewSignVal u * skewSignVal w) * buchananMatrix k (skewSignIdx u) j ^ 2 := by ring
          _ = -(buchananMatrix k (skewSignIdx u) j ^ 2) := by rw [hsgn]; ring
      rw [hmul]
      constructor
      · intro h0 hj; subst hj; rw [(hM.zero_iff _ _).mpr rfl] at h0; norm_num at h0
      · intro hj
        have hsq := skewSignCoord_sq_eq_one hM (v := Sum.inl (skewSignIdx u)) hj.symm
        simp only [skewSignCoord] at hsq; rw [hsq]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · obtain ⟨d, hd⟩ := exists_sum_buchananMatrix_mul_eq_four_mul k hidx
    let S := Finset.univ.filter (fun j : Fin (4 * k) ↦
      skewSignCoord (buchananMatrix k) u j * skewSignCoord (buchananMatrix k) w j = -1)
    let P : Finset (Fin (4 * k)) := {skewSignIdx u, skewSignIdx w}
    have hPcard : #P = 2 := Finset.card_pair hidx
    have hsum1 :
        ∑ j : Fin (4 * k),
            skewSignCoord (buchananMatrix k) u j * skewSignCoord (buchananMatrix k) w j =
          4 * (skewSignVal u * skewSignVal w * d) := by
      simp_rw [skewSignCoord_eq_mul]
      calc
        ∑ j : Fin (4 * k),
            (skewSignVal u * buchananMatrix k (skewSignIdx u) j) *
              (skewSignVal w * buchananMatrix k (skewSignIdx w) j)
            = (skewSignVal u * skewSignVal w) *
                ∑ j : Fin (4 * k),
                  buchananMatrix k (skewSignIdx u) j * buchananMatrix k (skewSignIdx w) j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        _ = 4 * (skewSignVal u * skewSignVal w * d) := by rw [hd]; ring
    have hsum2 :
        ∑ j : Fin (4 * k),
            skewSignCoord (buchananMatrix k) u j * skewSignCoord (buchananMatrix k) w j =
          ((4 * k - 2 : ℕ) : ℤ) - 2 * (#S : ℤ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ P)]
      have hP0 :
          ∑ j ∈ P, skewSignCoord (buchananMatrix k) u j * skewSignCoord (buchananMatrix k) w j =
            0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · rw [(skewSignCoord_eq_zero_iff hM u (skewSignIdx u)).mpr rfl, zero_mul]
        · rw [(skewSignCoord_eq_zero_iff hM w (skewSignIdx w)).mpr rfl, mul_zero]
      have hsub_S : S ⊆ Finset.univ \ P := by
        intro j hj
        have hneg :
            skewSignCoord (buchananMatrix k) u j * skewSignCoord (buchananMatrix k) w j = -1 :=
          (Finset.mem_filter.mp hj).2
        simp only [P, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or]
        refine ⟨fun hju ↦ ?_, fun hjw ↦ ?_⟩
        · rw [hju, (skewSignCoord_eq_zero_iff hM u (skewSignIdx u)).mpr rfl, zero_mul] at hneg
          norm_num at hneg
        · rw [hjw, (skewSignCoord_eq_zero_iff hM w (skewSignIdx w)).mpr rfl, mul_zero] at hneg
          norm_num at hneg
      have hdiff :
          ∑ j ∈ Finset.univ \ P,
              skewSignCoord (buchananMatrix k) u j * skewSignCoord (buchananMatrix k) w j =
            ∑ j ∈ Finset.univ \ P, (1 - 2 * if j ∈ S then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [P, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hj
        by_cases hjS : j ∈ S
        · simp [hjS, (Finset.mem_filter.mp hjS).2]
        · have hne_neg :
              skewSignCoord (buchananMatrix k) u j * skewSignCoord (buchananMatrix k) w j ≠ -1 :=
            fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have hsq :
              (skewSignCoord (buchananMatrix k) u j * skewSignCoord (buchananMatrix k) w j) ^ 2 =
                1 := by
            rw [mul_pow, skewSignCoord_sq_eq_one hM (Ne.symm hj.1),
              skewSignCoord_sq_eq_one hM (Ne.symm hj.2), one_mul]
          rcases sq_eq_one_iff.mp hsq with h1 | hm1
          · simp [hjS, h1]
          · exact absurd hm1 hne_neg
      rw [hP0, add_zero, hdiff, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin,
        hPcard, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_S, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have heq : 4 * (skewSignVal u * skewSignVal w * d) = ((4 * k - 2 : ℕ) : ℤ) - 2 * (#S : ℤ) :=
      hsum1.symm.trans hsum2
    change #S % 2 = 1
    omega

/-- Exact biclique odd cover number `b(8k) = 4k` for every `k ≥ 1`. -/
theorem bicliqueOddCoverNumber_eight_mul {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.bicliqueOddCoverNumber (8 * k) = 4 * k := by
  apply le_antisymm
  · exact SimpleGraph.bicliqueOddCoverNumber_le_of_isBicliqueOddCover
      (by simp; omega) (isBicliqueOddCover_buchanan hk)
  · have hbf := SimpleGraph.babaiFrankl_bicliqueOddCoverNumber (8 * k)
    omega

/-- Exact `3`-uniform odd cover number `b_3(8k) = 4k` for every `k ≥ 1`. -/
theorem oddCoverNumber_eight_mul {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.UniformHypergraph.oddCoverNumber 3 (8 * k) = 4 * k := by
  apply le_antisymm
  · have hle := oddCoverNumber_two_mul_le_of_isSkewSignMatrix (isSkewSignMatrix_buchananMatrix k)
    have h8 : 2 * (4 * k) = 8 * k := by omega
    rwa [h8] at hle
  · have hge := TauCeti.UniformHypergraph.threeUniform_oddCoverNumber_ge_half (by omega : 3 ≤ 8 * k)
    omega

/-- Vertex extension of `skewSignTripartition M` to `Option (Fin m ⊕ Fin m)`, adding `none` to
the zero color class `C_j`. -/
def extendedSkewSignTripartition {m : ℕ} (M : Fin m → Fin m → ℤ) (j : Fin m) :
    Fin 3 → Finset (Option (Fin m ⊕ Fin m)) :=
  fun c ↦
    if c = 2 then insert none ((skewSignTripartition M j 2).map Embedding.some)
    else (skewSignTripartition M j c).map Embedding.some

private lemma pairwise_disjoint_extendedSkewSignTripartition {m : ℕ}
    (M : Fin m → Fin m → ℤ) (j : Fin m) :
    Pairwise (Function.onFun Disjoint (extendedSkewSignTripartition M j)) := by
  have hd : ∀ x y : Fin 3, x ≠ y →
      Disjoint (skewSignTripartition M j x) (skewSignTripartition M j y) :=
    fun x y hxy ↦ pairwise_disjoint_skewSignTripartition M j hxy
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp only [extendedSkewSignTripartition, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte, Function.onFun, Finset.disjoint_insert_left,
      Finset.disjoint_insert_right, Finset.mem_map, Embedding.some_apply, reduceCtorEq,
      and_false, exists_false, not_false_eq_true, true_and] at hab ⊢ <;>
    first
    | exact absurd rfl hab
    | exact (Finset.disjoint_map Embedding.some).mpr (hd _ _ (by decide))

private lemma mem_extendedSkewSignTripartition_map_some_iff {m : ℕ}
    (M : Fin m → Fin m → ℤ) (j : Fin m) (e' : Finset (Fin m ⊕ Fin m)) :
    e'.map Embedding.some ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts
          (extendedSkewSignTripartition M j)).edges ↔
      e' ∈ (TauCeti.UniformHypergraph.completePartiteOfParts (skewSignTripartition M j)).edges := by
  rw [TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges,
    TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges]
  simp only [Finset.card_map, pairwise_disjoint_extendedSkewSignTripartition,
    pairwise_disjoint_skewSignTripartition, true_and]
  refine and_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  fin_cases c <;>
    simp [extendedSkewSignTripartition, ← Finset.map_inter, Finset.map_nonempty]

private lemma mem_extendedSkewSignTripartition_insert_none_iff {m : ℕ}
    (M : Fin m → Fin m → ℤ) (j : Fin m) {u w : Fin m ⊕ Fin m} (huw : u ≠ w) :
    insert (none : Option (Fin m ⊕ Fin m)) ({some u, some w} : Finset (Option (Fin m ⊕ Fin m))) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts
          (extendedSkewSignTripartition M j)).edges ↔
      (u ∈ skewSignLeftPart M j ∧ w ∈ skewSignRightPart M j) ∨
        (w ∈ skewSignLeftPart M j ∧ u ∈ skewSignRightPart M j) := by
  rw [TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges]
  have hnot : (none : Option (Fin m ⊕ Fin m)) ∉ ({some u, some w} : Finset _) := by simp
  have hcard :
      (insert (none : Option (Fin m ⊕ Fin m))
        ({some u, some w} : Finset (Option (Fin m ⊕ Fin m)))).card = 3 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (Option.some_inj.ne.mpr huw)]
  simp only [hcard, pairwise_disjoint_extendedSkewSignTripartition, true_and]
  have hc2 :
      ((insert none ({some u, some w} : Finset (Option (Fin m ⊕ Fin m)))) ∩
        extendedSkewSignTripartition M j 2).Nonempty :=
    ⟨none, Finset.mem_inter.mpr
      ⟨Finset.mem_insert_self _ _, by simp [extendedSkewSignTripartition]⟩⟩
  have hfin :
      (∀ c : Fin 3, ((insert none ({some u, some w} : Finset (Option (Fin m ⊕ Fin m)))) ∩
        extendedSkewSignTripartition M j c).Nonempty) ↔
      ((insert none ({some u, some w} : Finset (Option (Fin m ⊕ Fin m)))) ∩
        extendedSkewSignTripartition M j 0).Nonempty ∧
      ((insert none ({some u, some w} : Finset (Option (Fin m ⊕ Fin m)))) ∩
        extendedSkewSignTripartition M j 1).Nonempty :=
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ c ↦ by fin_cases c <;> assumption⟩
  rw [hfin]
  have hd01 := pairwise_disjoint_skewSignTripartition M j (by decide : (0 : Fin 3) ≠ 1)
  simp only [Function.onFun, Finset.disjoint_left] at hd01
  simp only [extendedSkewSignTripartition, (by decide : (0 : Fin 3) ≠ 2),
    (by decide : (1 : Fin 3) ≠ 2), ↓reduceIte, skewSignLeftPart, skewSignRightPart,
    Finset.Nonempty, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x, ⟨rfl | rfl | rfl, hx0⟩⟩, ⟨y, ⟨rfl | rfl | rfl, hy1⟩⟩⟩ <;>
      simp only [Finset.mem_map, Embedding.some_apply, reduceCtorEq, and_false, exists_false,
        Option.some.injEq, exists_eq_right] at hx0 hy1
    · exact absurd hy1 (hd01 hx0)
    · exact Or.inl ⟨hx0, hy1⟩
    · exact Or.inr ⟨hx0, hy1⟩
    · exact absurd hy1 (hd01 hx0)
  · rintro (⟨hu0, hw1⟩ | ⟨hw0, hu1⟩)
    · exact ⟨⟨some u, Or.inr (Or.inl rfl), by simp [hu0]⟩,
        ⟨some w, Or.inr (Or.inr rfl), by simp [hw1]⟩⟩
    · exact ⟨⟨some w, Or.inr (Or.inr rfl), by simp [hw0]⟩,
        ⟨some u, Or.inr (Or.inl rfl), by simp [hu1]⟩⟩

/-- Adjoining `none` to the zero classes of Buchanan et al.'s `4k` tripartitions yields a
complete-`3`-partite odd cover of `K_{8k + 1}^{(3)}` of size `4k` for every `k ≥ 1`. -/
theorem isCompletePartiteOddCover_extendedBuchanan {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.UniformHypergraph.IsCompletePartiteOddCover Finset.univ
      (extendedSkewSignTripartition (buchananMatrix k))
      (TauCeti.UniformHypergraph.complete 3 (Option (Fin (4 * k) ⊕ Fin (4 * k)))) := by
  have hM := isSkewSignMatrix_buchananMatrix k
  have h3 := isCompletePartiteOddCover_skewSignTripartition hM
  have h2 := isBicliqueOddCover_buchanan hk
  refine ⟨fun j _ ↦ pairwise_disjoint_extendedSkewSignTripartition (buchananMatrix k) j, fun e ↦ ?_⟩
  by_cases hcard : e.card = 3
  · have hmem : e ∈ (TauCeti.UniformHypergraph.complete 3
        (Option (Fin (4 * k) ⊕ Fin (4 * k)))).edges :=
      TauCeti.UniformHypergraph.mem_edges_complete.mpr hcard
    simp only [hmem, ↓reduceIte]
    by_cases hnone : none ∈ e
    · have herase_card : (e.erase none).card = 2 := by
        rw [Finset.card_erase_of_mem hnone, hcard]
      obtain ⟨x, y, hxy, herase_eq⟩ := Finset.card_eq_two.mp herase_card
      have hx_ne : x ≠ none := by
        intro hx
        have hxmem : x ∈ e.erase none := by rw [herase_eq]; exact Finset.mem_insert_self x {y}
        exact Finset.notMem_erase none e (hx ▸ hxmem)
      have hy_ne : y ≠ none := by
        intro hy
        have hymem : y ∈ e.erase none := by
          rw [herase_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        exact Finset.notMem_erase none e (hy ▸ hymem)
      obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.mp hx_ne
      obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.mp hy_ne
      have huw : u ≠ w := fun h ↦ hxy (congrArg some h)
      have he_eq : e = insert none {some u, some w} := by
        rw [← Finset.insert_erase hnone, herase_eq]
      rw [he_eq]
      have hcongr :
          #{j : Fin (4 * k) | insert none ({some u, some w} : Finset _) ∈
              (TauCeti.UniformHypergraph.completePartiteOfParts
                (extendedSkewSignTripartition (buchananMatrix k) j)).edges} =
            #{j : Fin (4 * k) | (u ∈ skewSignLeftPart (buchananMatrix k) j ∧
                  w ∈ skewSignRightPart (buchananMatrix k) j) ∨
                (w ∈ skewSignLeftPart (buchananMatrix k) j ∧
                  u ∈ skewSignRightPart (buchananMatrix k) j)} := by
        congr 1; ext j; simp [mem_extendedSkewSignTripartition_insert_none_iff _ j huw]
      rw [hcongr]
      have hodd2 := h2.2 u w huw
      simp only [SimpleGraph.top_adj] at hodd2
      rwa [ite_eq_left_iff.mpr (fun h ↦ absurd huw h)] at hodd2
    · let e' : Finset (Fin (4 * k) ⊕ Fin (4 * k)) :=
        e.preimage Option.some (Option.some_injective (α := Fin (4 * k) ⊕ Fin (4 * k))).injOn
      have he_eq : e = e'.map Embedding.some := by
        ext x; cases x with | none => simp [hnone] | some v => simp [e']
      rw [he_eq]
      have hcongr :
          #{j : Fin (4 * k) | e'.map Embedding.some ∈
              (TauCeti.UniformHypergraph.completePartiteOfParts
                (extendedSkewSignTripartition (buchananMatrix k) j)).edges} =
            #{j : Fin (4 * k) | e' ∈
              (TauCeti.UniformHypergraph.completePartiteOfParts
                (skewSignTripartition (buchananMatrix k) j)).edges} := by
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_extendedSkewSignTripartition_map_some_iff]
      rw [hcongr, h3.2 e']
      have he'card : e'.card = 3 := by
        have hc := hcard; rw [he_eq, Finset.card_map] at hc; exact hc
      simp [he'card]
  · have hnot : e ∉ (TauCeti.UniformHypergraph.complete 3
        (Option (Fin (4 * k) ⊕ Fin (4 * k)))).edges := by simp [hcard]
    simp [hnot, filter_completePartite_eq_empty_of_card_ne
      (extendedSkewSignTripartition (buchananMatrix k)) hcard]

/-- Upper bound `b_3(8k + 1) ≤ 4k` for every `k ≥ 1`. -/
theorem oddCoverNumber_eight_mul_add_one_le {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.UniformHypergraph.oddCoverNumber 3 (8 * k + 1) ≤ 4 * k :=
  TauCeti.UniformHypergraph.oddCoverNumber_le_of_isCompletePartiteOddCover
    (by simp; omega) (isCompletePartiteOddCover_extendedBuchanan hk)

/-- Exact odd cover number `b_3(8k + 1) = 4k` for every `k ≥ 1`. -/
theorem oddCoverNumber_eight_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.UniformHypergraph.oddCoverNumber 3 (8 * k + 1) = 4 * k := by
  apply le_antisymm (oddCoverNumber_eight_mul_add_one_le hk)
  have hge :=
    TauCeti.UniformHypergraph.threeUniform_oddCoverNumber_ge_half (by omega : 3 ≤ 8 * k + 1)
  omega

end BicliqueAndExtension

end Papers.arxiv_2408_05053
