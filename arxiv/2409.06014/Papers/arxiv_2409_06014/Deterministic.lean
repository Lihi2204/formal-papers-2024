module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Zhiyi Huang, "Robust Max
   Selection", arXiv:2409.06014, https://arxiv.org/abs/2409.06014. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06014.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robust Max Selection: Deterministic Bounds and `DetMaxFind` (Section 3)

This module formalizes Section 3 ("Deterministic Algorithm") of Trung Dang and Zhiyi Huang,
*"Robust Max Selection"* (`arXiv:2409.06014`).

## Main definitions

* `detMaxFindStep`, `detMaxFind`: pure specification of Algorithm 1 (`DetMaxFind`, `alg:det`,
  `main.tex:281-296`).
* `detMaxFindTree`: explicit `Cslib.DecisionTree` implementation of `DetMaxFind` built via
  `DecisionTree.graft`, comparing each arriving element `x_i` against the cached working set `S`
  and evicting an element losing to at least `k + 1` elements of `S` using zero extra queries.

## Main results

* `det_query_lower_bound` (`t:detlb`, `main.tex:250-253`): under `2 * k + 1 < n`, every
  correct deterministic algorithm outputting sets of size at most `2 * k + 1` requires at least
  `(n - (2 * k + 1)) * (k + 1)` queries (in fact, on the transitive comparison graph alone).
* `detMaxFindTree_correct` (`lem:detoutputmax`, `main.tex:300-303`): `DetMaxFind` always
  includes the uncorrupted maximum in its output set of size `2 * k + 1`.
* `detMaxFindTree_depth_eq` and `detMaxFindTree_card_queries_eq` (`t:detquerynum`,
  `main.tex:311-314`): `DetMaxFind` makes exactly `(n - (k + 1)) * (2 * k + 1)` queries.
* `exists_det_alg` (`t:det`, `main.tex:273-277`): combined existence of a deterministic
  algorithm outputting a set of size `2 * k + 1` containing the maximum with
  `(n - (k + 1)) * (2 * k + 1)` queries.
-/

public section

namespace Papers.arxiv_2409_06014

open Cslib

/-! ### Section 3.1: Deterministic Lower Bound (`t:detlb`) -/

/-- Exact integer algebraic identity from Theorem 3 (`t:detlb`, `main.tex:252`). -/
theorem det_lower_bound_formula (n k : ℕ) :
    ((n : ℤ) - (2 * k + 1)) * (k + 1) =
      (n : ℤ) * k + ((n : ℤ) - 2 * (k : ℤ) ^ 2 - 3 * k - 1) := by
  ring

/-- **Theorem 3** (`t:detlb`, `main.tex:250-253`, query-count form): on the transitive
comparison graph, any correct deterministic algorithm outputting sets of size at most `2k + 1`
must make at least `(n - (2k + 1))(k + 1)` distinct pairwise comparisons. -/
theorem det_query_lower_bound_queries {n k : ℕ} (hkn : 2 * k + 1 < n) (t : DetAlg n)
    (hsize : t.OutputsSizeLe (2 * k + 1)) (hcorr : t.Correct k (by omega)) :
    (n - (2 * k + 1)) * (k + 1) ≤ (t.queries (CompGraph.transitive n)).card := by
  classical
  set G := CompGraph.transitive n
  set Q := t.queries G
  set S := t.eval G
  by_contra hlt
  push Not at hlt
  set R := Sᶜ
  have hS_le : S.card ≤ 2 * k + 1 := hsize G
  have hR_ge : n - (2 * k + 1) ≤ R.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  -- Pigeonhole: find m ∉ S that is the smaller endpoint of at most k queries in Q.
  have hsum_le : ∑ u ∈ R, (Q.filter fun p ↦ p.fst = u).card ≤ Q.card := by
    have hdisj : (R : Set (Fin n)).PairwiseDisjoint fun u ↦ Q.filter fun p ↦ p.fst = u := by
      intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpu hpv
      have h1 := (Finset.mem_filter.mp hpu).2
      have h2 := (Finset.mem_filter.mp hpv).2
      exact huv (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun p hp ↦ ?_
    obtain ⟨u, _, hpu⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpu).1
  have hex_m : ∃ m ∈ R, (Q.filter fun p ↦ p.fst = m).card ≤ k := by
    by_contra hall
    push Not at hall
    have hge : R.card * (k + 1) ≤ ∑ u ∈ R, (Q.filter fun p ↦ p.fst = u).card := by
      calc R.card * (k + 1) = ∑ _u ∈ R, (k + 1) := by simp
        _ ≤ ∑ u ∈ R, (Q.filter fun p ↦ p.fst = u).card :=
            Finset.sum_le_sum fun u hu ↦ hall u hu
    have hmul : (n - (2 * k + 1)) * (k + 1) ≤ R.card * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) hR_ge
    omega
  obtain ⟨m, hmR, hm_le⟩ := hex_m
  have hm_notS : m ∉ S := Finset.mem_compl.mp hmR
  -- C₀ is the set of elements queried against m and found larger than m in G.
  set C0 : Finset (Fin n) := (Q.filter fun p ↦ p.fst = m).image Pair.snd
  have hC0_card : C0.card ≤ k := le_trans Finset.card_image_le hm_le
  have hm_notC0 : m ∉ C0 := by
    intro hmC
    obtain ⟨p, hp, hpsnd⟩ := Finset.mem_image.mp hmC
    have hpfst : p.fst = m := (Finset.mem_filter.mp hp).2
    exact ne_of_lt p.lt (hpfst.trans hpsnd.symm)
  have hC0_sub : C0 ⊆ Finset.univ.erase m := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
    intro hxm
    exact hm_notC0 (hxm ▸ hx)
  -- Extend C₀ to a corrupted set B of size k not containing m.
  have hrem_ge : k - C0.card ≤ ((Finset.univ.erase m) \ C0).card := by
    rw [Finset.card_sdiff_of_subset hC0_sub, Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hrem_ge
  set B : Finset (Fin n) := C0 ∪ extra
  have hdisj_extra : Disjoint C0 extra :=
    Disjoint.mono_right hextra_sub disjoint_sdiff_self_right
  have hB_card : B.card = k := by
    rw [Finset.card_union_of_disjoint hdisj_extra, hextra_card]
    omega
  have hm_notB : m ∉ B := by
    intro hmB
    rcases Finset.mem_union.mp hmB with hmC | hme
    · exact hm_notC0 hmC
    · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hextra_sub hme)).1).1 rfl
  -- Second comparison graph G': m is larger than every element outside C₀.
  set G' : CompGraph n := fun p ↦ if p.fst = m ∧ p.snd ∉ C0 then false else true
  have hG'_gt_m : ∀ w : Fin n, w ∉ C0 → w ≠ m → G'.gt m w := by
    intro w hw hwm
    rcases lt_or_gt_of_ne hwm.symm with hlt | hgt
    · rw [CompGraph.gt_of_lt_iff _ hlt]
      simp [G', hw]
    · rw [CompGraph.gt_of_gt_iff _ hgt]
      simp [G', ne_of_lt hgt]
  have hG'_gt_ne_m : ∀ u v : Fin n, u ≠ m → v ≠ m → (G'.gt u v ↔ v < u) := by
    intro u v hum hvm
    by_cases hlt : u < v
    · rw [CompGraph.gt_of_lt_iff _ hlt]
      simp [G', hum, not_lt.mpr (le_of_lt hlt)]
    · by_cases hgt : v < u
      · rw [CompGraph.gt_of_gt_iff _ hgt]
        simp [G', hvm, hgt]
      · have heq : u = v := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst heq
        simp [CompGraph.gt_irrefl]
  -- Construct the valid second instance I' with uncorrupted maximum m.
  let I' : Instance n k := {
    graph := G'
    corrupted := B
    card_corrupted := hB_card
    uncorrupted_trans := by
      intro u hu v hv w hw huv hvw
      have huC : u ∉ C0 := fun h ↦ hu (Finset.mem_union_left _ h)
      have hvC : v ∉ C0 := fun h ↦ hv (Finset.mem_union_left _ h)
      have hwC : w ∉ C0 := fun h ↦ hw (Finset.mem_union_left _ h)
      by_cases hum : u = m
      · subst u
        have hwm : w ≠ m := by
          intro heq
          subst w
          have hvm : v ≠ m := G'.gt_ne hvw
          exact G'.gt_asymm (hG'_gt_m v hvC hvm) hvw
        exact hG'_gt_m w hwC hwm
      · by_cases hvm : v = m
        · subst v
          exact (G'.gt_asymm (hG'_gt_m u huC hum) huv).elim
        · by_cases hwm : w = m
          · subst w
            exact (G'.gt_asymm (hG'_gt_m v hvC hvm) hvw).elim
          · rw [hG'_gt_ne_m u v hum hvm] at huv
            rw [hG'_gt_ne_m v w hvm hwm] at hvw
            rw [hG'_gt_ne_m u w hum hwm]
            exact lt_trans hvw huv
  }
  have hI'_max : I'.max (by omega) = m := by
    symm
    refine Instance.eq_max_of_gt_uncorrupted I' (by omega) hm_notB fun u hu hum ↦ ?_
    exact hG'_gt_m u (fun h ↦ hu (Finset.mem_union_left _ h)) hum
  -- Every query made by t on G receives the identical answer under G'.
  have hagree : ∀ p ∈ Q, G' p = G p := by
    intro p hp
    simp only [G', G, CompGraph.transitive_apply]
    by_cases hpf : p.fst = m
    · have hps : p.snd ∈ C0 := Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpf⟩, rfl⟩
      simp [hpf, hps]
    · simp [hpf]
  have heval_eq : t.eval G' = S :=
    DecisionTree.eval_eq_of_forall_mem_queries t hagree
  have hm_mem : m ∈ S := by
    rw [← heval_eq, ← hI'_max]
    exact hcorr I'
  exact hm_notS hm_mem

/-- **Theorem 3** (`t:detlb`, `main.tex:250-253`, depth form): under `2 * k + 1 < n`, any
correct deterministic algorithm outputting sets of size at most `2 * k + 1` has query depth at
least `(n - (2 * k + 1)) * (k + 1)`. -/
theorem det_query_lower_bound {n k : ℕ} (hkn : 2 * k + 1 < n) (t : DetAlg n)
    (hsize : t.OutputsSizeLe (2 * k + 1)) (hcorr : t.Correct k (by omega)) :
    (n - (2 * k + 1)) * (k + 1) ≤ t.depth :=
  le_trans (det_query_lower_bound_queries hkn t hsize hcorr)
    (DecisionTree.card_queries_le_depth t (CompGraph.transitive n))

/-! ### Section 3.2: Deterministic Upper Bound & `DetMaxFind` (`alg:det`, `lem:detoutputmax`,
`t:detquerynum`, `t:det`) -/

/-- Exact integer algebraic identity from Theorems 4 and 6 (`t:det`, `t:detquerynum`,
`main.tex:275, 313`). -/
theorem det_upper_bound_formula (n k : ℕ) :
    ((n : ℤ) - (k + 1)) * (2 * k + 1) =
      2 * (n : ℤ) * k + ((n : ℤ) - 2 * (k : ℤ) ^ 2 - 3 * k - 1) := by
  ring

/-- Canonical choice of an element in `S` that is smaller than at least `k + 1` other elements
of `S` (line 6 of Algorithm 1). -/
def detEvictElem {n : ℕ} (G : CompGraph n) (k : ℕ) (S : Finset (Fin n)) : Option (Fin n) :=
  (S.sort (· ≤ ·)).find? fun u ↦ decide (k + 1 ≤ G.inDeg S u)

private theorem detEvictElem_congr {n : ℕ} {G G' : CompGraph n} {k : ℕ} {S : Finset (Fin n)}
    (h : ∀ p : Pair n, p.fst ∈ S → p.snd ∈ S → G p = G' p) :
    detEvictElem G k S = detEvictElem G' k S := by
  unfold detEvictElem
  have hmem : ∀ u ∈ S.sort (· ≤ ·),
      decide (k + 1 ≤ G.inDeg S u) = decide (k + 1 ≤ G'.inDeg S u) := by
    intro u hu
    have huS : u ∈ S := (Finset.mem_sort (· ≤ ·)).mp hu
    congr 1
    have hdeg : G.inDeg S u = G'.inDeg S u := by
      refine CompGraph.inDeg_congr_on fun v hv ↦ ?_
      by_cases hvu : v = u
      · subst hvu
        simp [CompGraph.gt_irrefl]
      · refine CompGraph.gt_congr_of_pair_eq hvu (h (Pair.ofNe hvu) ?_ ?_)
        · rcases lt_or_gt_of_ne hvu with hlt | hgt
          · rw [Pair.ofNe_lt hlt]; exact hv
          · rw [Pair.ofNe_gt hgt]; exact huS
        · rcases lt_or_gt_of_ne hvu with hlt | hgt
          · rw [Pair.ofNe_lt hlt]; exact huS
          · rw [Pair.ofNe_gt hgt]; exact hv
    rw [hdeg]
  clear h
  generalize hL : S.sort (· ≤ ·) = L at hmem ⊢
  clear hL
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons]
    rw [hmem a List.mem_cons_self]
    cases decide (k + 1 ≤ G'.inDeg S a)
    · exact ih fun u hu ↦ hmem u (List.mem_cons_of_mem a hu)
    · rfl

private theorem detEvictElem_spec {n : ℕ} {G : CompGraph n} {k : ℕ} {S : Finset (Fin n)}
    {x : Fin n} (hx : detEvictElem G k S = some x) :
    x ∈ S ∧ k + 1 ≤ G.inDeg S x := by
  unfold detEvictElem at hx
  have hmem : x ∈ S.sort (· ≤ ·) := List.mem_of_find?_eq_some hx
  have hpred : decide (k + 1 ≤ G.inDeg S x) = true :=
    List.find?_some (p := fun u ↦ decide (k + 1 ≤ G.inDeg S u)) hx
  exact ⟨(Finset.mem_sort (· ≤ ·)).mp hmem, decide_eq_true_eq.mp hpred⟩

private theorem detEvictElem_isSome {n : ℕ} (G : CompGraph n) (k : ℕ) {S : Finset (Fin n)}
    (hcard : S.card = 2 * k + 2) : ∃ x, detEvictElem G k S = some x := by
  obtain ⟨u, huS, hdeg⟩ := G.exists_inDeg_ge hcard
  have haux : ∀ (L : List (Fin n)) (p : Fin n → Bool),
      (∃ v ∈ L, p v = true) → ∃ x, L.find? p = some x := by
    intro L p
    induction L with
    | nil => rintro ⟨v, hv, _⟩; simp at hv
    | cons a l ih =>
      rintro ⟨v, hv, hpv⟩
      simp only [List.find?_cons]
      cases hpa : p a
      · rcases List.mem_cons.mp hv with rfl | hvl
        · simp [hpa] at hpv
        · exact ih ⟨v, hvl, hpv⟩
      · exact ⟨a, rfl⟩
  exact haux (S.sort (· ≤ ·)) (fun v ↦ decide (k + 1 ≤ G.inDeg S v))
    ⟨u, (Finset.mem_sort (· ≤ ·)).mpr huS, decide_eq_true hdeg⟩

/-- One iteration of Algorithm 1 (`DetMaxFind`): insert `i` into `S`, and if `|S| > 2k + 1`,
remove `detEvictElem G k (insert i S)`. -/
def detMaxFindStep {n : ℕ} (G : CompGraph n) (k : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    Finset (Fin n) :=
  let S1 := insert i S
  if 2 * k + 1 < S1.card then
    match detEvictElem G k S1 with
    | some x => S1.erase x
    | none => S1
  else S1

private theorem detMaxFindStep_congr {n : ℕ} {G G' : CompGraph n} {k : ℕ} {S : Finset (Fin n)}
    {i : Fin n} (h : ∀ p : Pair n, p.fst ∈ insert i S → p.snd ∈ insert i S → G p = G' p) :
    detMaxFindStep G k S i = detMaxFindStep G' k S i := by
  unfold detMaxFindStep
  dsimp only
  rw [detEvictElem_congr h]

private theorem detMaxFindStep_subset {n : ℕ} (G : CompGraph n) (k : ℕ) (S : Finset (Fin n))
    (i : Fin n) : detMaxFindStep G k S i ⊆ insert i S := by
  unfold detMaxFindStep
  dsimp only
  split_ifs
  · cases detEvictElem G k (insert i S) with
    | none => exact Finset.Subset.refl _
    | some x => exact Finset.erase_subset _ _
  · exact Finset.Subset.refl _

private theorem detMaxFindStep_card {n : ℕ} (G : CompGraph n) (k : ℕ) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ S) (hcard : S.card ≤ 2 * k + 1) :
    (detMaxFindStep G k S i).card = min (S.card + 1) (2 * k + 1) := by
  unfold detMaxFindStep
  dsimp only
  have h1 : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
  by_cases hgt : 2 * k + 1 < (insert i S).card
  · simp only [hgt, ↓reduceIte]
    have h2 : (insert i S).card = 2 * k + 2 := by omega
    obtain ⟨x, hx⟩ := detEvictElem_isSome G k h2
    rw [hx]
    have hxmem : x ∈ insert i S := (detEvictElem_spec hx).1
    rw [Finset.card_erase_of_mem hxmem, h2]
    omega
  · simp only [hgt, ↓reduceIte]
    rw [h1]
    omega

/-- Pure loop specification of `DetMaxFind` after processing the first `m` elements. -/
def detMaxFindLoop {n : ℕ} (G : CompGraph n) (k : ℕ) : (m : ℕ) → m ≤ n → Finset (Fin n)
  | 0, _ => ∅
  | m + 1, hm => detMaxFindStep G k (detMaxFindLoop G k m (by omega)) ⟨m, hm⟩

/-- Pure output specification of Algorithm 1 (`DetMaxFind`, `alg:det`). -/
def detMaxFind (n k : ℕ) (G : CompGraph n) : Finset (Fin n) :=
  detMaxFindLoop G k n le_rfl

private theorem detMaxFindLoop_lt {n : ℕ} (G : CompGraph n) (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), ∀ x ∈ detMaxFindLoop G k m hm, x.val < m
  | 0, _, _, hx => by simp [detMaxFindLoop] at hx
  | m + 1, hm, x, hx => by
    have hsub := detMaxFindStep_subset G k (detMaxFindLoop G k m (by omega)) ⟨m, hm⟩ hx
    rcases Finset.mem_insert.mp hsub with rfl | hxm
    · simp
    · exact Nat.lt_succ_of_lt (detMaxFindLoop_lt G k m (by omega) x hxm)

private theorem detMaxFindLoop_card {n : ℕ} (G : CompGraph n) (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), (detMaxFindLoop G k m hm).card = min m (2 * k + 1)
  | 0, _ => by simp [detMaxFindLoop]
  | m + 1, hm => by
    have ih := detMaxFindLoop_card G k m (by omega)
    have hnot : (⟨m, hm⟩ : Fin n) ∉ detMaxFindLoop G k m (by omega) := by
      intro hmem
      have hlt := detMaxFindLoop_lt G k m (by omega) ⟨m, hm⟩ hmem
      exact Nat.lt_irrefl m hlt
    have hle : (detMaxFindLoop G k m (by omega)).card ≤ 2 * k + 1 := by
      rw [ih]
      exact min_le_right _ _
    simp only [detMaxFindLoop]
    rw [detMaxFindStep_card G k hnot hle, ih]
    omega

private theorem detMaxFindLoop_mem_max {n k : ℕ} (hkn : k < n) (I : Instance n k) :
    ∀ (m : ℕ) (hm : m ≤ n), (I.max hkn).val < m → I.max hkn ∈ detMaxFindLoop I.graph k m hm
  | 0, _, hlt => by omega
  | m + 1, hm, hlt => by
    set Sprev := detMaxFindLoop I.graph k m (by omega)
    have hinS1 : I.max hkn ∈ insert (⟨m, hm⟩ : Fin n) Sprev := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact Finset.mem_insert_of_mem (detMaxFindLoop_mem_max hkn I m (by omega) hlt')
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext heq))
    simp only [detMaxFindLoop, detMaxFindStep]
    split_ifs with hgt
    · cases hx : detEvictElem I.graph k (insert ⟨m, hm⟩ Sprev) with
      | none => exact hinS1
      | some x =>
        refine Finset.mem_erase.mpr ⟨?_, hinS1⟩
        intro heq
        subst heq
        have hdeg := (detEvictElem_spec hx).2
        have hle := I.inDeg_max_le hkn (insert ⟨m, hm⟩ Sprev)
        omega
    · exact hinS1

/-! #### Explicit `Cslib.DecisionTree` Construction of `DetMaxFind` -/

private theorem depth_graft_eq {ι β : Type*} [DecidableEq ι] (l : List ι)
    (k : (ι → Bool) → DecisionTree ι β) (a : ι → Bool) (d : ℕ) (hk : ∀ b, (k b).depth = d) :
    (DecisionTree.graft l k a).depth = l.length + d := by
  induction l generalizing a with
  | nil => simp [DecisionTree.graft_nil, hk]
  | cons i l ih =>
    rw [DecisionTree.graft_cons, DecisionTree.depth_node, ih, ih]
    simp [Nat.add_assoc, Nat.add_comm]

private theorem queries_graft {ι β : Type*} [DecidableEq ι] (l : List ι)
    (k : (ι → Bool) → DecisionTree ι β) (a x : ι → Bool) :
    (DecisionTree.graft l k a).queries x =
      l.toFinset ∪ (k fun j ↦ if j ∈ l then x j else a j).queries x := by
  induction l generalizing a with
  | nil => simp [DecisionTree.graft_nil]
  | cons i l ih =>
    rw [DecisionTree.graft_cons, DecisionTree.queries_node]
    cases hxi : x i
    · simp only [Bool.cond_false]
      rw [ih, List.toFinset_cons, Finset.insert_union]
      have hfn : (fun j ↦ if j ∈ l then x j else Function.update a i false j) =
          (fun j ↦ if j ∈ i :: l then x j else a j) := by
        funext j
        by_cases hjl : j ∈ l
        · simp [hjl]
        · by_cases hji : j = i
          · subst hji; simp [hjl, hxi]
          · simp [hjl, hji]
      rw [hfn]
    · simp only [Bool.cond_true]
      rw [ih, List.toFinset_cons, Finset.insert_union]
      have hfn : (fun j ↦ if j ∈ l then x j else Function.update a i true j) =
          (fun j ↦ if j ∈ i :: l then x j else a j) := by
        funext j
        by_cases hjl : j ∈ l
        · simp [hjl]
        · by_cases hji : j = i
          · subst hji; simp [hjl, hxi]
          · simp [hjl, hji]
      rw [hfn]

/-- Pairs comparing all elements of `S` (assumed `< i`) against the newly arriving element `i`. -/
private def incomingPairs {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : List (Pair n) :=
  (S.sort (· ≤ ·)).filterMap fun s ↦ if hlt : s < i then some ⟨s, i, hlt⟩ else none

private theorem length_incomingPairs {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hS : ∀ s ∈ S, s.val < i.val) : (incomingPairs S i).length = S.card := by
  unfold incomingPairs
  have hall : ∀ s ∈ S.sort (· ≤ ·), s < i := fun s hs ↦ hS s ((Finset.mem_sort (· ≤ ·)).mp hs)
  have hmap : ∀ l : List (Fin n), (∀ s ∈ l, s < i) →
      (l.filterMap fun s ↦ if hlt : s < i then some (⟨s, i, hlt⟩ : Pair n) else none).length =
        l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : a < i := hl a List.mem_cons_self
      simp only [List.filterMap_cons, ha, ↓reduceDIte, List.length_cons]
      rw [ih fun s hs ↦ hl s (List.mem_cons_of_mem a hs)]
  rw [hmap _ hall, Finset.length_sort]

private theorem mem_incomingPairs_iff {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    {p : Pair n} : p ∈ incomingPairs S i ↔ p.fst ∈ S ∧ p.snd = i := by
  unfold incomingPairs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, heq⟩
    have hsS : s ∈ S := (Finset.mem_sort (· ≤ ·)).mp hs
    split_ifs at heq with hlt
    · cases heq
      exact ⟨hsS, rfl⟩
  · rintro ⟨hfst, hsnd⟩
    refine ⟨p.fst, (Finset.mem_sort (· ≤ ·)).mpr hfst, ?_⟩
    have hlt : p.fst < i := hsnd ▸ p.lt
    simp only [hlt, ↓reduceDIte]
    congr 1
    exact Pair.ext rfl hsnd.symm

private theorem nodup_incomingPairs {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (incomingPairs S i).Nodup := by
  unfold incomingPairs
  have hnodup : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have haux : ∀ l : List (Fin n), l.Nodup →
      (l.filterMap fun s ↦ if hlt : s < i then some (⟨s, i, hlt⟩ : Pair n) else none).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      obtain ⟨hat, ht⟩ := List.nodup_cons.mp hl
      simp only [List.filterMap_cons]
      split_ifs with hlt
      · refine List.nodup_cons.mpr ⟨?_, ih ht⟩
        intro hmem
        obtain ⟨b, hb, hbe⟩ := List.mem_filterMap.mp hmem
        split_ifs at hbe with hltb
        have : b = a := congrArg Pair.fst (Option.some.inj hbe)
        exact hat (this ▸ hb)
      · exact ih ht
  exact haux _ hnodup

/-- Recursive decision tree implementing `DetMaxFind` from step `idx = n - rem` onward,
using the cached comparison outcomes `cache` for all pairs already inside `S`. -/
def detMaxFindTreeFrom (n k : ℕ) :
    (rem : ℕ) → rem ≤ n → Finset (Fin n) → CompGraph n → DetAlg n
  | 0, _, S, _ => DecisionTree.leaf S
  | rem + 1, hrem, S, cache =>
    let i : Fin n := ⟨n - (rem + 1), by omega⟩
    DecisionTree.graft (incomingPairs S i)
      (fun cache' ↦
        let S' := detMaxFindStep cache' k S i
        detMaxFindTreeFrom n k rem (by omega) S' cache')
      cache

/-- **Algorithm 1** (`alg:det`, `main.tex:281-296`): explicit `Cslib.DecisionTree` realizing
`DetMaxFind(X = {x_1, ..., x_n})` with cached pairwise comparisons. -/
def detMaxFindTree (n k : ℕ) : DetAlg n :=
  detMaxFindTreeFrom n k n le_rfl ∅ (fun _ ↦ false)

private theorem detMaxFindTreeFrom_eval {n k : ℕ} (G : CompGraph n) :
    ∀ (rem : ℕ) (hrem : rem ≤ n) (S : Finset (Fin n)) (cache : CompGraph n),
      S = detMaxFindLoop G k (n - rem) (by omega) →
      (∀ p : Pair n, p.fst ∈ S → p.snd ∈ S → cache p = G p) →
      (detMaxFindTreeFrom n k rem hrem S cache).eval G = detMaxFind n k G
  | 0, _, S, _, hS, _ => by
    simp only [detMaxFindTreeFrom, DecisionTree.eval_leaf, detMaxFind]
    simpa using hS
  | rem + 1, hrem, S, cache, hS, hcache => by
    simp only [detMaxFindTreeFrom, DecisionTree.eval_graft]
    set i : Fin n := ⟨n - (rem + 1), by omega⟩
    set cache' : CompGraph n := fun p ↦ if p ∈ incomingPairs S i then G p else cache p
    have hcache'_ins : ∀ p : Pair n, p.fst ∈ insert i S → p.snd ∈ insert i S →
        cache' p = G p := by
      intro p hpf hps
      rcases Finset.mem_insert.mp hps with hps_eq | hpsS
      · have hpfS : p.fst ∈ S := by
          rcases Finset.mem_insert.mp hpf with hfeq | hpfS
          · exact (ne_of_lt p.lt (hfeq.trans hps_eq.symm)).elim
          · exact hpfS
        have hpin : p ∈ incomingPairs S i := mem_incomingPairs_iff.mpr ⟨hpfS, hps_eq⟩
        simp [cache', hpin]
      · have hpfS : p.fst ∈ S := by
          rcases Finset.mem_insert.mp hpf with hfeq | hpfS
          · have hlt : p.snd.val < n - (rem + 1) := by
              rw [hS] at hpsS
              exact detMaxFindLoop_lt G k (n - (rem + 1)) (by omega) p.snd hpsS
            have hlt2 : p.fst.val < p.snd.val := p.lt
            rw [hfeq] at hlt2
            dsimp [i] at hlt2
            omega
          · exact hpfS
        by_cases hpin : p ∈ incomingPairs S i
        · simp [cache', hpin]
        · simp only [cache', hpin, ↓reduceIte]
          exact hcache p hpfS hpsS
    have hstep_eq : detMaxFindStep cache' k S i = detMaxFindStep G k S i :=
      detMaxFindStep_congr hcache'_ins
    have hnext_eq : detMaxFindStep cache' k S i = detMaxFindLoop G k (n - rem) (by omega) := by
      rw [hstep_eq]
      have hidx : n - rem = (n - (rem + 1)) + 1 := by omega
      have hloop_gen : ∀ m (hm : m ≤ n), m = (n - (rem + 1)) + 1 →
          detMaxFindLoop G k m hm =
            detMaxFindStep G k (detMaxFindLoop G k (n - (rem + 1)) (by omega)) i := by
        rintro _ hm rfl
        rfl
      have hloop := hloop_gen (n - rem) (by omega) hidx
      rw [hloop, ← hS]
    refine detMaxFindTreeFrom_eval G rem (by omega) (detMaxFindStep cache' k S i) cache'
      hnext_eq fun p hpf hps ↦ ?_
    have hsub := detMaxFindStep_subset cache' k S i
    exact hcache'_ins p (hsub hpf) (hsub hps)

/-- `detMaxFindTree` evaluates identically to the pure specification `detMaxFind`. -/
theorem detMaxFindTree_eval (n k : ℕ) (G : CompGraph n) :
    (detMaxFindTree n k).eval G = detMaxFind n k G :=
  detMaxFindTreeFrom_eval G n le_rfl ∅ (fun _ ↦ false) (by simp [detMaxFindLoop])
    (fun _ h _ ↦ (Finset.notMem_empty _ h).elim)

/-- Output size of `DetMaxFind`: `min n (2 * k + 1)` in general, and `2 * k + 1` when
`2 * k + 1 ≤ n`. -/
theorem detMaxFindTree_outputsSize_min (n k : ℕ) :
    (detMaxFindTree n k).OutputsSize (min n (2 * k + 1)) := by
  intro G
  rw [detMaxFindTree_eval, detMaxFind]
  exact detMaxFindLoop_card G k n le_rfl

theorem detMaxFindTree_outputsSize {n k : ℕ} (hkn : 2 * k + 1 ≤ n) :
    (detMaxFindTree n k).OutputsSize (2 * k + 1) := by
  intro G
  rw [detMaxFindTree_outputsSize_min n k G, min_eq_right hkn]

/-- **Lemma 5** (`lem:detoutputmax`, `main.tex:300-303`): the output set of Algorithm 1
(`DetMaxFind`) always contains the uncorrupted maximum element. -/
theorem detMaxFindTree_correct {n k : ℕ} (hkn : k < n) :
    (detMaxFindTree n k).Correct k hkn := by
  intro I
  rw [detMaxFindTree_eval, detMaxFind]
  exact detMaxFindLoop_mem_max hkn I n le_rfl (I.max hkn).isLt

private theorem detMaxFindTreeFrom_depth (n k : ℕ) :
    ∀ (rem : ℕ) (hrem : rem ≤ n) (S : Finset (Fin n)) (cache : CompGraph n),
      S.card = min (n - rem) (2 * k + 1) →
      (∀ s ∈ S, s.val < n - rem) →
      (detMaxFindTreeFrom n k rem hrem S cache).depth =
        ∑ j ∈ Finset.Ico (n - rem) n, min j (2 * k + 1)
  | 0, _, S, _, _, _ => by
    simp [detMaxFindTreeFrom, DecisionTree.depth_leaf]
  | rem + 1, hrem, S, cache, hcard, hlt => by
    simp only [detMaxFindTreeFrom]
    set i : Fin n := ⟨n - (rem + 1), by omega⟩
    have hlen : (incomingPairs S i).length = min (n - (rem + 1)) (2 * k + 1) := by
      rw [length_incomingPairs hlt, hcard]
    have hchild : ∀ cache' : CompGraph n,
        (detMaxFindTreeFrom n k rem (by omega) (detMaxFindStep cache' k S i) cache').depth =
          ∑ j ∈ Finset.Ico (n - rem) n, min j (2 * k + 1) := by
      intro cache'
      refine detMaxFindTreeFrom_depth n k rem (by omega) _ cache' ?_ ?_
      · have hnot : i ∉ S := fun hm ↦ Nat.lt_irrefl _ (hlt i hm)
        have hle : S.card ≤ 2 * k + 1 := by rw [hcard]; exact min_le_right _ _
        rw [detMaxFindStep_card cache' k hnot hle, hcard]
        omega
      · intro s hs
        have hsub := detMaxFindStep_subset cache' k S i hs
        rcases Finset.mem_insert.mp hsub with rfl | hsS
        · dsimp [i]; omega
        · have := hlt s hsS; omega
    rw [depth_graft_eq _ _ _ _ hchild, hlen]
    have hsplit : Finset.Ico (n - (rem + 1)) n =
        insert (n - (rem + 1)) (Finset.Ico (n - rem) n) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : n - (rem + 1) ∉ Finset.Ico (n - rem) n := by
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]

private theorem sum_range_min_eq {n k : ℕ} (hkn : 2 * k + 1 ≤ n) :
    ∑ j ∈ Finset.range n, min j (2 * k + 1) = (n - (k + 1)) * (2 * k + 1) := by
  have hsplit : Finset.range n = Finset.range (2 * k + 1) ∪ Finset.Ico (2 * k + 1) n := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (2 * k + 1)) (Finset.Ico (2 * k + 1) n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ico] at hj2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ j ∈ Finset.range (2 * k + 1), min j (2 * k + 1) = k * (2 * k + 1) := by
    have hcongr : ∑ j ∈ Finset.range (2 * k + 1), min j (2 * k + 1) =
        ∑ j ∈ Finset.range (2 * k + 1), j := by
      refine Finset.sum_congr rfl fun j hj ↦ min_eq_left (le_of_lt (Finset.mem_range.mp hj))
    rw [hcongr]
    have htwo := Finset.sum_range_id_mul_two (2 * k + 1)
    simp only [Nat.add_sub_cancel] at htwo
    have hmul : (2 * k + 1) * (2 * k) = (k * (2 * k + 1)) * 2 := by ring
    omega
  have h2 : ∑ j ∈ Finset.Ico (2 * k + 1) n, min j (2 * k + 1) =
      (n - (2 * k + 1)) * (2 * k + 1) := by
    have hcongr : ∑ j ∈ Finset.Ico (2 * k + 1) n, min j (2 * k + 1) =
        ∑ _j ∈ Finset.Ico (2 * k + 1) n, (2 * k + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ min_eq_right (Finset.mem_Ico.mp hj).1
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [h1, h2, ← Nat.add_mul]
  congr 1
  omega

/-- **Theorem 6** (`t:detquerynum`, `main.tex:311-314`, depth form): when `2 * k + 1 ≤ n`,
Algorithm 1 (`DetMaxFind`) has exact query depth `(n - (k + 1)) * (2 * k + 1)`. -/
theorem detMaxFindTree_depth_eq {n k : ℕ} (hkn : 2 * k + 1 ≤ n) :
    (detMaxFindTree n k).depth = (n - (k + 1)) * (2 * k + 1) := by
  have h := detMaxFindTreeFrom_depth n k n le_rfl ∅ (fun _ ↦ false) (by simp)
    (fun _ hx ↦ (Finset.notMem_empty _ hx).elim)
  simp only [Nat.sub_self, Nat.Ico_zero_eq_range] at h
  rw [detMaxFindTree, h, sum_range_min_eq hkn]

private theorem detMaxFindTreeFrom_queries_card (n k : ℕ) (G : CompGraph n) :
    ∀ (rem : ℕ) (hrem : rem ≤ n) (S : Finset (Fin n)) (cache : CompGraph n),
      S.card = min (n - rem) (2 * k + 1) →
      (∀ s ∈ S, s.val < n - rem) →
      ((detMaxFindTreeFrom n k rem hrem S cache).queries G).card =
        ∑ j ∈ Finset.Ico (n - rem) n, min j (2 * k + 1) ∧
      ∀ p ∈ (detMaxFindTreeFrom n k rem hrem S cache).queries G, n - rem ≤ p.snd.val
  | 0, _, S, _, _, _ => by
    simp [detMaxFindTreeFrom, DecisionTree.queries_leaf]
  | rem + 1, hrem, S, cache, hcard, hlt => by
    simp only [detMaxFindTreeFrom]
    rw [queries_graft]
    set i : Fin n := ⟨n - (rem + 1), by omega⟩
    set cache' : CompGraph n := fun p ↦ if p ∈ incomingPairs S i then G p else cache p
    have hnot : i ∉ S := fun hm ↦ Nat.lt_irrefl _ (hlt i hm)
    have hle : S.card ≤ 2 * k + 1 := by rw [hcard]; exact min_le_right _ _
    have hchild_card : (detMaxFindStep cache' k S i).card = min (n - rem) (2 * k + 1) := by
      rw [detMaxFindStep_card cache' k hnot hle, hcard]
      omega
    have hchild_lt : ∀ s ∈ detMaxFindStep cache' k S i, s.val < n - rem := by
      intro s hs
      have hsub := detMaxFindStep_subset cache' k S i hs
      rcases Finset.mem_insert.mp hsub with rfl | hsS
      · dsimp [i]; omega
      · have := hlt s hsS; omega
    obtain ⟨ih_card, ih_ge⟩ :=
      detMaxFindTreeFrom_queries_card n k G rem (by omega) (detMaxFindStep cache' k S i) cache'
        hchild_card hchild_lt
    have hdisj : Disjoint (incomingPairs S i).toFinset
        ((detMaxFindTreeFrom n k rem (by omega)
          (detMaxFindStep cache' k S i) cache').queries G) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hpsnd : p.snd = i := (mem_incomingPairs_iff.mp (List.mem_toFinset.mp hp1)).2
      have hge := ih_ge p hp2
      rw [hpsnd] at hge
      dsimp [i] at hge
      omega
    constructor
    · rw [Finset.card_union_of_disjoint hdisj,
        List.toFinset_card_of_nodup (nodup_incomingPairs S i),
        length_incomingPairs hlt, hcard, ih_card]
      have hsplit : Finset.Ico (n - (rem + 1)) n =
          insert (n - (rem + 1)) (Finset.Ico (n - rem) n) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : n - (rem + 1) ∉ Finset.Ico (n - rem) n := by
        simp only [Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
    · intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · have hpsnd : p.snd = i := (mem_incomingPairs_iff.mp (List.mem_toFinset.mp hp1)).2
        rw [hpsnd]
      · have := ih_ge p hp2
        omega

/-- **Theorem 6** (`t:detquerynum`, `main.tex:311-314`, per-instance query count): for every
comparison graph `G`, Algorithm 1 (`DetMaxFind`) makes exactly `(n - (k + 1)) * (2 * k + 1)`
distinct pairwise comparisons. -/
theorem detMaxFindTree_card_queries_eq {n k : ℕ} (hkn : 2 * k + 1 ≤ n) (G : CompGraph n) :
    ((detMaxFindTree n k).queries G).card = (n - (k + 1)) * (2 * k + 1) := by
  have h := (detMaxFindTreeFrom_queries_card n k G n le_rfl ∅ (fun _ ↦ false) (by simp)
    (fun _ hx ↦ (Finset.notMem_empty _ hx).elim)).1
  simp only [Nat.sub_self, Nat.Ico_zero_eq_range] at h
  rw [detMaxFindTree, h, sum_range_min_eq hkn]

/-- **Theorem 4** (`t:det`, `main.tex:273-277`): under `2 * k + 1 < n` (in fact `2 * k + 1 ≤ n`),
there exists a deterministic algorithm that outputs a set of size `2 * k + 1` containing the
uncorrupted maximum and uses exactly `(n - (k + 1)) * (2 * k + 1)` comparison queries. -/
theorem exists_det_alg {n k : ℕ} (hkn : 2 * k + 1 ≤ n) :
    ∃ t : DetAlg n,
      t.OutputsSize (2 * k + 1) ∧
      t.Correct k (by omega) ∧
      t.depth = (n - (k + 1)) * (2 * k + 1) ∧
      ∀ G : CompGraph n, (t.queries G).card = (n - (k + 1)) * (2 * k + 1) :=
  ⟨detMaxFindTree n k,
   detMaxFindTree_outputsSize hkn,
   detMaxFindTree_correct (by omega),
   detMaxFindTree_depth_eq hkn,
   detMaxFindTree_card_queries_eq hkn⟩

/-- Concrete non-vacuity witness for the deterministic lower and upper bounds on
`(n = 10, k = 2)`: `DetMaxFind` outputs 5 elements, includes the maximum on a nontrivial
instance, and makes `35` queries (strictly above the lower bound `15`). -/
theorem deterministic_nonvacuity_witness :
    ∃ (I : Instance 10 2) (hkn : 2 < 10) (t : DetAlg 10),
      t.OutputsSize 5 ∧ t.Correct 2 hkn ∧
      15 ≤ t.depth ∧ t.depth = 35 ∧ I.max hkn ∈ t.eval I.graph := by
  refine ⟨Instance.transitive 10 2 (by omega), by omega, detMaxFindTree 10 2, ?_, ?_, ?_, ?_, ?_⟩
  · exact detMaxFindTree_outputsSize (by omega)
  · exact detMaxFindTree_correct (by omega)
  · exact det_query_lower_bound (by omega) (detMaxFindTree 10 2)
      (fun G ↦ le_of_eq (detMaxFindTree_outputsSize (n := 10) (k := 2) (by omega) G))
      (detMaxFindTree_correct (n := 10) (k := 2) (by omega))
  · exact detMaxFindTree_depth_eq (by omega)
  · exact detMaxFindTree_correct (n := 10) (k := 2) (by omega) _

end Papers.arxiv_2409_06014

end
