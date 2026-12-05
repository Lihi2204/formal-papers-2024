module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boniface Yogendran, Daniel Charlton, Miriam
   Beddig, Ioannis Kolotouros, Petros Wallden, "Big data applications on small quantum
   computers", arXiv:2402.01529, https://arxiv.org/abs/2402.01529. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

import Mathlib.Tactic.Linarith

/-!
# Divisive Clustering Algorithm (Appendix B, Algorithm 3)

This module formalizes the hierarchical divisive clustering procedure `algo-DS`
(Algorithm 3, `main.tex:515-573`) of Yogendran, Charlton, Beddig, Kolotouros, and Wallden,
*"Big data applications on small quantum computers"* (`arXiv:2402.01529`).

## Main definitions

* `Papers.arxiv_2402_01529.DivisiveState`: execution state `(hc, idx, singletons)` of
  Algorithm 3 (`main.tex:541-544`).
* `Papers.arxiv_2402_01529.SplitOracle`: a valid binary cluster-splitting oracle (such as
  2-means / MaxCut) splitting every cluster of size at least `2` into two nonempty disjoint
  subclusters.
* `Papers.arxiv_2402_01529.divisiveInit`, `Papers.arxiv_2402_01529.divisiveStep`,
  `Papers.arxiv_2402_01529.divisiveRun`: state initialization, single loop step, and `t`-step
  execution of Algorithm 3 (`main.tex:541-569`).
* `Papers.arxiv_2402_01529.DivisiveInvariant`: structural loop invariant tracking cluster
  nonemptiness, the exact queue-length identity `hc.length + 2 * singletons = 2 * idx + 1`,
  remaining element count, and the disjoint partition of `Fin m`.

## Main results

* `Papers.arxiv_2402_01529.divisiveRun_invariant`: `DivisiveInvariant` holds at every step.
* `Papers.arxiv_2402_01529.divisiveRun_terminates_exact`: for `m > 0`, Algorithm 3 produces
  all `m` singleton clusters in exactly `2 * m - 1` iterations, with `m - 1` binary splits,
  final hierarchy length `2 * m - 1`, and strictly in-bounds indexing `idx < hc.length` at every
  step `t < 2 * m - 1`.
* `Papers.arxiv_2402_01529.divisiveRun_leaves_partition`: the `m` singleton leaves produced at
  termination form a pairwise-disjoint partition of `Finset.univ : Finset (Fin m)`.
* `Papers.arxiv_2402_01529.algo3_le_loop_condition_out_of_bounds`: formal witness for the
  off-by-one loop condition `singleton_clusters <= coreset_size` at `main.tex:547`.
-/

public section

namespace Papers.arxiv_2402_01529

open Finset

/-- Execution state `(hc, idx, singletons)` of Algorithm 3 (`algo-DS`, `main.tex:541-544`). -/
@[ext]
structure DivisiveState (m : ℕ) where
  /-- Hierarchical cluster list `hc`. -/
  hc : List (Finset (Fin m))
  /-- Current iteration index `i` into `hc`. -/
  idx : ℕ
  /-- Count `singleton_clusters` of singleton clusters encountered so far. -/
  singletons : ℕ

/-- A valid binary splitting oracle splitting every cluster of cardinality `≥ 2` into two nonempty
disjoint subclusters whose union is the original cluster. -/
structure SplitOracle (m : ℕ) where
  /-- Splitting function applied to clusters of size at least `2`. -/
  split : (C : Finset (Fin m)) → 2 ≤ C.card → Finset (Fin m) × Finset (Fin m)
  /-- Left child cluster is nonempty. -/
  left_nonempty : ∀ C hC, (split C hC).1.Nonempty
  /-- Right child cluster is nonempty. -/
  right_nonempty : ∀ C hC, (split C hC).2.Nonempty
  /-- Child clusters are disjoint. -/
  disjoint : ∀ C hC, Disjoint (split C hC).1 (split C hC).2
  /-- Child clusters cover the parent cluster. -/
  union_eq : ∀ C hC, (split C hC).1 ∪ (split C hC).2 = C

/-- Concrete canonical `SplitOracle m` peeling off the minimum element of every cluster of size
at least `2` (establishes non-vacuity of `SplitOracle m` for all `m`). -/
def minSplitOracle (m : ℕ) : SplitOracle m where
  split C hC :=
    let a := C.min' (Finset.card_pos.mp (by omega))
    ({a}, C.erase a)
  left_nonempty _ _ := Finset.singleton_nonempty _
  right_nonempty C hC := by
    have hpos : C.Nonempty := Finset.card_pos.mp (by omega)
    have hmem : C.min' hpos ∈ C := Finset.min'_mem C hpos
    have hcard : (C.erase (C.min' hpos)).card = C.card - 1 := Finset.card_erase_of_mem hmem
    rw [← Finset.card_pos, hcard]
    omega
  disjoint C hC := by
    simp [Finset.disjoint_singleton_left]
  union_eq C hC := by
    have hpos : C.Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.insert_erase (Finset.min'_mem C hpos)

/-- Initial state of Algorithm 3 (`main.tex:541-544`): `hc = [univ]`, `idx = 0`,
`singletons = 0`. -/
def divisiveInit (m : ℕ) : DivisiveState m :=
  ⟨[Finset.univ], 0, 0⟩

/-- Single loop iteration of Algorithm 3 (`main.tex:549-568`). -/
def divisiveStep {m : ℕ} (oracle : SplitOracle m) (st : DivisiveState m) : DivisiveState m :=
  match st.hc[st.idx]? with
  | none => st
  | some C =>
      if h : 2 ≤ C.card then
        let p := oracle.split C h
        ⟨st.hc ++ [p.1, p.2], st.idx + 1, st.singletons⟩
      else
        ⟨st.hc, st.idx + 1, st.singletons + 1⟩

/-- State of Algorithm 3 after `t` iterations of `divisiveStep`. -/
def divisiveRun {m : ℕ} (oracle : SplitOracle m) (t : ℕ) : DivisiveState m :=
  (divisiveStep oracle)^[t] (divisiveInit m)

/-- Active frontier of `st`: processed singleton leaves together with unprocessed clusters in
`hc.drop idx`. -/
def divisiveFrontier {m : ℕ} (st : DivisiveState m) : List (Finset (Fin m)) :=
  (st.hc.take st.idx).filter (fun C ↦ C.card = 1) ++ st.hc.drop st.idx

/-- Structural loop invariant maintained by every iteration of Algorithm 3. -/
structure DivisiveInvariant (m : ℕ) (st : DivisiveState m) : Prop where
  /-- Queue index never exceeds `hc.length`. -/
  idx_le : st.idx ≤ st.hc.length
  /-- Singleton count never exceeds the number of processed steps. -/
  singletons_le : st.singletons ≤ st.idx
  /-- Exact binary-tree queue length relation `hc.length + 2 * singletons = 2 * idx + 1`. -/
  length_eq : st.hc.length + 2 * st.singletons = 2 * st.idx + 1
  /-- Every cluster stored in `hc` is nonempty. -/
  nonempty_mem : ∀ C ∈ st.hc, C.Nonempty
  /-- Processed singletons plus cardinalities of unprocessed clusters sum to `m`. -/
  rem_card_sum : st.singletons + ((st.hc.drop st.idx).map Finset.card).sum = m
  /-- Processed singleton count matches the number of size-`1` clusters in `hc.take idx`. -/
  processed_singletons :
    ((st.hc.take st.idx).filter (fun C ↦ C.card = 1)).length = st.singletons
  /-- The active frontier covers all of `Fin m`. -/
  frontier_union : (divisiveFrontier st).foldr (· ∪ ·) ∅ = Finset.univ
  /-- Clusters in the active frontier are pairwise disjoint. -/
  frontier_disjoint : (divisiveFrontier st).Pairwise Disjoint

private lemma list_sum_ge_length {α : Type*} (l : List α) (f : α → ℕ)
    (hf : ∀ a ∈ l, 1 ≤ f a) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have ha : 1 ≤ f a := hf a List.mem_cons_self
      have ht : t.length ≤ (t.map f).sum := ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
      omega

private lemma foldr_union_append {α : Type*} [DecidableEq α] (l₁ l₂ : List (Finset α)) :
    (l₁ ++ l₂).foldr (· ∪ ·) ∅ = l₁.foldr (· ∪ ·) ∅ ∪ l₂.foldr (· ∪ ·) ∅ := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih, Finset.union_assoc]

/-- `divisiveInit m` satisfies `DivisiveInvariant m` whenever `0 < m`. -/
theorem divisiveInit_invariant {m : ℕ} (hm : 0 < m) :
    DivisiveInvariant m (divisiveInit m) where
  idx_le := by simp [divisiveInit]
  singletons_le := by simp [divisiveInit]
  length_eq := by simp [divisiveInit]
  nonempty_mem C hC := by
    simp only [divisiveInit, List.mem_singleton] at hC
    subst hC
    exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  rem_card_sum := by simp [divisiveInit]
  processed_singletons := by simp [divisiveInit]
  frontier_union := by simp [divisiveFrontier, divisiveInit]
  frontier_disjoint := by simp [divisiveFrontier, divisiveInit]

private lemma DivisiveInvariant.rem_len_le {m : ℕ} {st : DivisiveState m}
    (hinv : DivisiveInvariant m st) :
    st.singletons + (st.hc.length - st.idx) ≤ m := by
  have hrem_ge : (st.hc.drop st.idx).length ≤ ((st.hc.drop st.idx).map Finset.card).sum :=
    list_sum_ge_length _ Finset.card fun C hC ↦
      Finset.card_pos.mpr (hinv.nonempty_mem C (List.mem_of_mem_drop hC))
  have hdrop_len : (st.hc.drop st.idx).length = st.hc.length - st.idx := List.length_drop
  have hrem := hinv.rem_card_sum
  omega

/-- Every invariant state satisfies `st.idx ≤ 2 * m - 1` and `st.singletons ≤ m`. -/
theorem DivisiveInvariant.idx_le_two_mul_sub_one {m : ℕ} {st : DivisiveState m}
    (hinv : DivisiveInvariant m st) (hm : 0 < m) :
    st.idx ≤ 2 * m - 1 ∧ st.singletons ≤ m := by
  have h0 := hinv.rem_len_le
  have h1 := hinv.idx_le
  have h2 := hinv.length_eq
  omega

/-- Under `DivisiveInvariant m st`, `st.idx < st.hc.length` holds if and only if
`st.idx < 2 * m - 1`, and equivalently `st.singletons < m`. -/
theorem DivisiveInvariant.lt_length_iff {m : ℕ} {st : DivisiveState m}
    (hinv : DivisiveInvariant m st) (hm : 0 < m) :
    st.idx < st.hc.length ↔ st.idx < 2 * m - 1 := by
  have h0 := hinv.rem_len_le
  have h1 := hinv.idx_le
  have h2 := hinv.length_eq
  have h3 := hinv.rem_card_sum
  constructor
  · intro hlt
    omega
  · intro hlt
    by_contra hge
    have hdrop : st.hc.drop st.idx = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdrop] at h3
    simp only [List.map_nil, List.sum_nil, add_zero] at h3
    omega

/-- Under `DivisiveInvariant m st`, `st.singletons = m` holds if and only if `st.idx = 2 * m - 1`
(and at that point `st.hc.length = 2 * m - 1`). -/
theorem DivisiveInvariant.singletons_eq_iff {m : ℕ} {st : DivisiveState m}
    (hinv : DivisiveInvariant m st) (hm : 0 < m) :
    st.singletons = m ↔ st.idx = 2 * m - 1 := by
  have h0 := hinv.rem_len_le
  have h1 := hinv.idx_le
  have h2 := hinv.length_eq
  constructor <;> intro h <;> omega

/-- `divisiveStep` preserves `DivisiveInvariant m`. -/
theorem divisiveStep_invariant {m : ℕ} (oracle : SplitOracle m) {st : DivisiveState m}
    (hinv : DivisiveInvariant m st) :
    DivisiveInvariant m (divisiveStep oracle st) := by
  unfold divisiveStep
  cases hget : st.hc[st.idx]? with
  | none => exact hinv
  | some C =>
      have hidx_lt : st.idx < st.hc.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget
        cases hget
      have hC_eq : st.hc[st.idx] = C := by
        rw [List.getElem?_eq_getElem hidx_lt] at hget
        exact Option.some.inj hget
      have hC_mem : C ∈ st.hc := hC_eq ▸ List.getElem_mem hidx_lt
      have hC_ne : C.Nonempty := hinv.nonempty_mem C hC_mem
      have hdrop_cons : st.hc.drop st.idx = C :: st.hc.drop (st.idx + 1) := by
        rw [List.drop_eq_getElem_cons hidx_lt, hC_eq]
      have htake_succ : st.hc.take (st.idx + 1) = st.hc.take st.idx ++ [C] := by
        rw [List.take_add_one, hget, Option.toList_some]
      dsimp only
      split_ifs with hcard
      · -- Split branch: `2 ≤ C.card`
        set p := oracle.split C hcard
        have hp1_ne : p.1.Nonempty := oracle.left_nonempty C hcard
        have hp2_ne : p.2.Nonempty := oracle.right_nonempty C hcard
        have hp_disj : Disjoint p.1 p.2 := oracle.disjoint C hcard
        have hp_union : p.1 ∪ p.2 = C := oracle.union_eq C hcard
        have hp_card : p.1.card + p.2.card = C.card := by
          rw [← Finset.card_union_of_disjoint hp_disj, hp_union]
        have htake_app : (st.hc ++ [p.1, p.2]).take (st.idx + 1) = st.hc.take st.idx ++ [C] := by
          rw [List.take_append_of_le_length (by omega), htake_succ]
        have hdrop_app :
            (st.hc ++ [p.1, p.2]).drop (st.idx + 1) = st.hc.drop (st.idx + 1) ++ [p.1, p.2] := by
          rw [List.drop_append_of_le_length (by omega)]
        have hfilt_eq :
            ((st.hc ++ [p.1, p.2]).take (st.idx + 1)).filter (fun D ↦ D.card = 1) =
              (st.hc.take st.idx).filter (fun D ↦ D.card = 1) := by
          rw [htake_app, List.filter_append]
          have hC1 : decide (C.card = 1) = false := by
            simp only [decide_eq_false_iff_not]
            omega
          simp [hC1]
        have hfront_old :
            divisiveFrontier st =
              (st.hc.take st.idx).filter (fun D ↦ D.card = 1) ++
                (C :: st.hc.drop (st.idx + 1)) := by
          rw [divisiveFrontier, hdrop_cons]
        have hfront_new :
            divisiveFrontier ⟨st.hc ++ [p.1, p.2], st.idx + 1, st.singletons⟩ =
              ((st.hc.take st.idx).filter (fun D ↦ D.card = 1) ++
                st.hc.drop (st.idx + 1)) ++ [p.1, p.2] := by
          rw [divisiveFrontier, hfilt_eq, hdrop_app, List.append_assoc]
        refine
          { idx_le := by simp; omega
            singletons_le := by dsimp only; have := hinv.singletons_le; omega
            length_eq := by simp; have := hinv.length_eq; omega
            nonempty_mem := fun D hD ↦ by
              rcases List.mem_append.mp hD with hD1 | hD2
              · exact hinv.nonempty_mem D hD1
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD2
                rcases hD2 with rfl | rfl
                · exact hp1_ne
                · exact hp2_ne
            rem_card_sum := by
              rw [hdrop_app, List.map_append, List.sum_append]
              have hrem := hinv.rem_card_sum
              rw [hdrop_cons, List.map_cons, List.sum_cons] at hrem
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              omega
            processed_singletons := by
              rw [hfilt_eq]
              exact hinv.processed_singletons
            frontier_union := by
              rw [hfront_new, foldr_union_append, foldr_union_append]
              have hu := hinv.frontier_union
              rw [hfront_old, foldr_union_append] at hu
              simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty] at hu ⊢
              rw [hp_union]
              rw [← hu]
              ext x
              simp only [Finset.mem_union]
              tauto
            frontier_disjoint := by
              rw [hfront_new]
              have hd := hinv.frontier_disjoint
              rw [hfront_old] at hd
              have hd_split := List.pairwise_append.mp hd
              have hd_tail := List.pairwise_cons.mp hd_split.2.1
              have hp1_sub : p.1 ⊆ C := hp_union ▸ Finset.subset_union_left
              have hp2_sub : p.2 ⊆ C := hp_union ▸ Finset.subset_union_right
              rw [List.pairwise_append]
              refine ⟨?_, ?_, ?_⟩
              · rw [List.pairwise_append]
                exact ⟨hd_split.1, hd_tail.2, fun a ha b hb ↦
                  hd_split.2.2 a ha b (List.mem_cons_of_mem C hb)⟩
              · simp [hp_disj]
              · intro a ha b hb
                have haC : Disjoint a C := by
                  rcases List.mem_append.mp ha with ha1 | ha2
                  · exact hd_split.2.2 a ha1 C List.mem_cons_self
                  · exact (hd_tail.1 a ha2).symm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl
                · exact Disjoint.mono_right hp1_sub haC
                · exact Disjoint.mono_right hp2_sub haC }
      · -- Singleton branch: `C.card = 1`
        have hC1 : C.card = 1 := by
          have := Finset.card_pos.mpr hC_ne
          omega
        have hfilt_eq :
            (st.hc.take (st.idx + 1)).filter (fun D ↦ D.card = 1) =
              (st.hc.take st.idx).filter (fun D ↦ D.card = 1) ++ [C] := by
          rw [htake_succ, List.filter_append]
          simp [hC1]
        have hfront_eq :
            divisiveFrontier ⟨st.hc, st.idx + 1, st.singletons + 1⟩ = divisiveFrontier st := by
          rw [divisiveFrontier, divisiveFrontier, hfilt_eq, hdrop_cons, List.append_assoc,
            List.singleton_append]
        refine
          { idx_le := by dsimp only; omega
            singletons_le := by dsimp only; have := hinv.singletons_le; omega
            length_eq := by dsimp only; have := hinv.length_eq; omega
            nonempty_mem := hinv.nonempty_mem
            rem_card_sum := by
              dsimp only
              have hrem := hinv.rem_card_sum
              rw [hdrop_cons, List.map_cons, List.sum_cons, hC1] at hrem
              omega
            processed_singletons := by
              rw [hfilt_eq, List.length_append, List.length_singleton, hinv.processed_singletons]
            frontier_union := by rw [hfront_eq]; exact hinv.frontier_union
            frontier_disjoint := by rw [hfront_eq]; exact hinv.frontier_disjoint }

/-- `divisiveRun oracle t` preserves `DivisiveInvariant m` for all `t` when `0 < m`. -/
theorem divisiveRun_invariant {m : ℕ} (hm : 0 < m) (oracle : SplitOracle m) (t : ℕ) :
    DivisiveInvariant m (divisiveRun oracle t) := by
  induction t with
  | zero => exact divisiveInit_invariant hm
  | succ t ih =>
      rw [divisiveRun, Function.iterate_succ_apply']
      exact divisiveStep_invariant oracle ih

/-- For every `t ≤ 2 * m - 1`, the iteration counter of `divisiveRun oracle t` equals `t`. -/
theorem divisiveRun_idx_eq {m : ℕ} (hm : 0 < m) (oracle : SplitOracle m) {t : ℕ}
    (ht : t ≤ 2 * m - 1) :
    (divisiveRun oracle t).idx = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have ht' : t ≤ 2 * m - 1 := by omega
      have hidx : (divisiveRun oracle t).idx = t := ih ht'
      have hinv := divisiveRun_invariant hm oracle t
      have hlt : (divisiveRun oracle t).idx < (divisiveRun oracle t).hc.length :=
        (hinv.lt_length_iff hm).mpr (by omega)
      rw [divisiveRun, Function.iterate_succ_apply']
      change (divisiveStep oracle (divisiveRun oracle t)).idx = t + 1
      unfold divisiveStep
      rw [List.getElem?_eq_getElem hlt]
      dsimp only
      split_ifs <;> simp [hidx]

/-- Exact termination theorem for Algorithm 3 (`main.tex:519,547-569`): for any coreset size
`m > 0` and any valid binary splitter `oracle`, Algorithm 3 reaches `singletons = m` in exactly
`2 * m - 1` iterations, with `hc.length = 2 * m - 1`, exactly `m - 1` MaxCut/2-means splits
(`idx - singletons = m - 1`), and strictly in-bounds `idx < hc.length` at every earlier step. -/
theorem divisiveRun_terminates_exact {m : ℕ} (hm : 0 < m) (oracle : SplitOracle m) :
    let st := divisiveRun oracle (2 * m - 1)
    st.singletons = m ∧
      st.idx = 2 * m - 1 ∧
      st.hc.length = 2 * m - 1 ∧
      st.idx - st.singletons = m - 1 ∧
      (∀ t < 2 * m - 1,
        (divisiveRun oracle t).singletons < m ∧
        (divisiveRun oracle t).idx < (divisiveRun oracle t).hc.length) := by
  have hinv := divisiveRun_invariant hm oracle (2 * m - 1)
  have hidx : (divisiveRun oracle (2 * m - 1)).idx = 2 * m - 1 :=
    divisiveRun_idx_eq hm oracle le_rfl
  have hsing : (divisiveRun oracle (2 * m - 1)).singletons = m :=
    (hinv.singletons_eq_iff hm).mpr hidx
  have hlen : (divisiveRun oracle (2 * m - 1)).hc.length = 2 * m - 1 := by
    have := hinv.length_eq
    omega
  refine ⟨hsing, hidx, hlen, by omega, fun t ht ↦ ?_⟩
  have hinv_t := divisiveRun_invariant hm oracle t
  have hidx_t : (divisiveRun oracle t).idx = t := divisiveRun_idx_eq hm oracle (by omega)
  have hlt_len : (divisiveRun oracle t).idx < (divisiveRun oracle t).hc.length :=
    (hinv_t.lt_length_iff hm).mpr (by omega)
  have hsing_le := (hinv_t.idx_le_two_mul_sub_one hm).2
  have hsing_ne : (divisiveRun oracle t).singletons ≠ m := by
    intro heq
    have := (hinv_t.singletons_eq_iff hm).mp heq
    omega
  exact ⟨by omega, hlt_len⟩

/-- At termination (`t = 2 * m - 1`), the `m` singleton clusters in `hc` form a pairwise-disjoint
partition covering all `m` coreset indices `Finset.univ : Finset (Fin m)`. -/
theorem divisiveRun_leaves_partition {m : ℕ} (hm : 0 < m) (oracle : SplitOracle m) :
    let leaves := (divisiveRun oracle (2 * m - 1)).hc.filter (fun C ↦ C.card = 1)
    leaves.length = m ∧
      leaves.foldr (· ∪ ·) ∅ = Finset.univ ∧
      leaves.Pairwise Disjoint := by
  have hinv := divisiveRun_invariant hm oracle (2 * m - 1)
  have hterm := divisiveRun_terminates_exact hm oracle
  have hidx_eq_len : (divisiveRun oracle (2 * m - 1)).idx =
      (divisiveRun oracle (2 * m - 1)).hc.length := by
    rw [hterm.2.1, hterm.2.2.1]
  have htake : (divisiveRun oracle (2 * m - 1)).hc.take
      (divisiveRun oracle (2 * m - 1)).idx = (divisiveRun oracle (2 * m - 1)).hc := by
    rw [hidx_eq_len, List.take_length]
  have hdrop : (divisiveRun oracle (2 * m - 1)).hc.drop
      (divisiveRun oracle (2 * m - 1)).idx = [] := by
    rw [hidx_eq_len, List.drop_length]
  have hfront :
      divisiveFrontier (divisiveRun oracle (2 * m - 1)) =
        (divisiveRun oracle (2 * m - 1)).hc.filter (fun C ↦ C.card = 1) := by
    rw [divisiveFrontier, htake, hdrop, List.append_nil]
  refine ⟨?_, ?_, ?_⟩
  · have := hinv.processed_singletons
    rw [htake, hterm.1] at this
    exact this
  · rw [← hfront]
    exact hinv.frontier_union
  · rw [← hfront]
    exact hinv.frontier_disjoint

/-- Source note witness (`main.tex:547`): at step `t = 2 * m - 1` (`0 < m`), the literal loop
condition `singleton_clusters ≤ m` of Algorithm 3 (`main.tex:547`) is still true (`m ≤ m`), yet
the array access `hc[i]` is out of bounds (`st.hc[st.idx]? = none`). -/
theorem algo3_le_loop_condition_out_of_bounds {m : ℕ} (hm : 0 < m) (oracle : SplitOracle m) :
    let st := divisiveRun oracle (2 * m - 1)
    st.singletons ≤ m ∧ st.hc[st.idx]? = none := by
  have hterm := divisiveRun_terminates_exact hm oracle
  refine ⟨le_of_eq hterm.1, ?_⟩
  rw [List.getElem?_eq_none (by rw [hterm.2.1, hterm.2.2.1])]

/-- Non-vacuity witness instantiating `divisiveRun_terminates_exact` on a concrete `m = 4`
coreset with `minSplitOracle 4`. -/
theorem divisiveRun_nonvacuity :
    let st := divisiveRun (minSplitOracle 4) 7
    st.singletons = 4 ∧ st.idx = 7 ∧ st.hc.length = 7 ∧ st.idx - st.singletons = 3 := by
  have h := divisiveRun_terminates_exact (m := 4) (by norm_num) (minSplitOracle 4)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Papers.arxiv_2402_01529
