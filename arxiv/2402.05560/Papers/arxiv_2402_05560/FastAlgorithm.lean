module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, "Tight Approximation Bounds
   on a Simple Algorithm for Minimum Average Search Time in Trees", arXiv:2402.05560,
   https://arxiv.org/abs/2402.05560. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05560.SizedTree
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fast $O(n \log n)$ Balanced Cut Algorithm (Theorem 1)

This module completes the implementation and verification of the $O(n \log n)$ algorithm for
computing an unweighted balanced edge-partition tree of a finite tree from Section 2.1 of
`arXiv:2402.05560` (`thm:runtime`, `main.tex:136-179`), building on `SizedTree.lean`.

## Main definitions

* `Papers.arxiv_2402_05560.fastBalancedEPT`: the complete 5-step centroid + bucket-sort +
  caterpillar balanced-cut algorithm in `Cslib.Algorithms.Lean.TimeM ℕ (FullEPT V)`.

## Main results

* `Papers.arxiv_2402_05560.fastBalancedEPT_correct`: `fastBalancedEPT` always outputs a valid
  unweighted balanced EPT of `G`.
* `Papers.arxiv_2402_05560.fastBalancedEPT_time_le`: explicit `24 * n * (Nat.clog 2 n + 1)`
  time bound for every `n`-vertex tree.
* `Papers.arxiv_2402_05560.exists_fast_balancedEPT`: existential single-tree form of Theorem 1.
* `Papers.arxiv_2402_05560.fastBalancedEPT_isBigO` (**Theorem 1**, `thm:runtime`): for every
  family of `n`-vertex trees, `fastBalancedEPT` outputs a balanced EPT in time `O(n log n)`.
* `Papers.arxiv_2402_05560.nonvacuity_fastBalancedEPT_pathGraph_four`: concrete non-vacuity
  witness on `SimpleGraph.pathGraph 4`.
-/

public section

namespace Papers.arxiv_2402_05560

open SimpleGraph Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

section CaterpillarAlgorithm

variable {V : Type*}

/-- Step 3 (`main.tex:158`): split the decreasingly sorted children `cs` at the minimum prefix
`[ch₁, ..., ch_s]` such that `m - ∑_{i=1}^s ch_i.size < 2 * ch_s.size`. -/
private def splitPrefixM :
    ℕ → List (SizedTree V) → TimeM ℕ (List (SizedTree V) × List (SizedTree V) × ℕ)
  | rem, [] => return ([], [], rem)
  | rem, ch :: rest => do
      TimeM.tick 1
      let rem' := rem - ch.size
      if rem' < 2 * ch.size then
        return ([ch], rest, rem')
      else
        let (pref, suff, finalRem) ← splitPrefixM rem' rest
        return (ch :: pref, suff, finalRem)

/-- Steps 4–5 (`main.tex:159-160`): recursively build each prefix subtree via `recStep` and
assemble the caterpillar with `s(ch₁.root, c)` at the root down to `acc`. -/
private def buildCaterpillarM (recStep : SizedTree V → TimeM ℕ (FullEPT V)) (c : V) :
    List (SizedTree V) → FullEPT V → TimeM ℕ (FullEPT V)
  | [], acc => return acc
  | ch :: rest, acc => do
      TimeM.tick 1
      let tRest ← buildCaterpillarM recStep c rest acc
      let tCh ← recStep ch
      return .node s(ch.root, c) tCh tRest

/-- Main recursive phase of the fast balanced-cut algorithm (`main.tex:153-161`). -/
private def fastBalancedEPTRecM : ℕ → SizedTree V → TimeM ℕ (FullEPT V)
  | 0, t => do
      TimeM.tick 1
      return .leaf t.root
  | fuel + 1, t => do
      TimeM.tick 1
      if t.size ≤ 1 then
        return .leaf t.root
      else
        let m := t.size
        let ct ← walkCentroidM m m none t
        let sorted ← sortChildrenBucketM m ct.children
        let (pref, suff, finalRem) ← splitPrefixM m sorted
        let tRem ← fastBalancedEPTRecM fuel (.mk ct.root suff finalRem)
        buildCaterpillarM (fastBalancedEPTRecM fuel) ct.root pref tRem

/-- **Fast Balanced Cut Algorithm** (`thm:runtime`, `main.tex:153-178`):
Given vertex count `n`, a root vertex `r`, and an adjacency list `adj`, roots the tree in `O(n)`
time and recursively builds an unweighted balanced EPT in `O(n log n)` time. -/
def fastBalancedEPT [DecidableEq V] (n : ℕ) (r : V) (adj : V → List V) :
    TimeM ℕ (FullEPT V) := do
  let t ← rootSizedTreeM adj n none r
  fastBalancedEPTRecM n t

end CaterpillarAlgorithm

section PrefixAndCaterpillarVerification

variable {V : Type*}

/-- Specification of Step 3 (`splitPrefixM`, `main.tex:158`): splits nonempty `cs` into
`pref ++ suff = cs` with `pref ≠ []`, `finalRem = 1 + ∑_{c ∈ suff} c.size`,
`3 * finalRem < 2 * rem`, centroid preservation at every prefix position, and
`time = pref.length`. -/
private lemma splitPrefixM_spec :
    ∀ (cs : List (SizedTree V)) (rem : ℕ),
      cs ≠ [] →
      (∀ ch ∈ cs, 1 ≤ ch.size) →
      rem = 1 + (cs.map SizedTree.size).sum →
      let res := splitPrefixM rem cs
      ⟪res⟫.1 ++ ⟪res⟫.2.1 = cs ∧
      ⟪res⟫.1 ≠ [] ∧
      ⟪res⟫.2.2 = 1 + (⟪res⟫.2.1.map SizedTree.size).sum ∧
      3 * ⟪res⟫.2.2 < 2 * rem ∧
      (∀ i (hi : i + 1 < ⟪res⟫.1.length),
        2 * (⟪res⟫.1[i]'(by omega)).size ≤
          1 + ((cs.drop (i + 1)).map SizedTree.size).sum) ∧
      res.time = ⟪res⟫.1.length := by
  intro cs
  induction cs with
  | nil => intro _ hne; exact False.elim (hne rfl)
  | cons ch rest ih =>
    intro rem _ hpos hrem
    simp only [splitPrefixM, ret_bind, time_bind, time_tick]
    by_cases hstop : rem - ch.size < 2 * ch.size
    · simp only [hstop, ↓reduceIte, ret_pure, time_pure, add_zero]
      have hch_pos := hpos ch (by simp)
      simp only [List.map_cons, List.sum_cons] at hrem
      refine ⟨rfl, by simp, by omega, by omega, fun i hi ↦ by simp at hi, rfl⟩
    · simp only [hstop, ↓reduceIte, ret_bind, ret_pure, time_bind, time_pure, add_zero]
      have hrest_ne : rest ≠ [] := by
        intro hnil
        subst hnil
        have hch_pos := hpos ch (by simp)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hrem
        omega
      simp only [List.map_cons, List.sum_cons] at hrem
      obtain ⟨happ, hpne, hfin, h32, hstep, htime⟩ :=
        ih (rem - ch.size) hrest_ne (fun c hc ↦ hpos c (by simp [hc])) (by omega)
      have h2le : 2 * (rem - ch.size) ≤ 2 * rem := by omega
      refine ⟨by simpa using happ, by simp, hfin, lt_of_lt_of_le h32 h2le, ?_,
        by simp [htime]; omega⟩
      intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
        omega
      | succ j =>
        simp only [List.length_cons] at hi
        simpa only [List.getElem_cons_succ, List.drop_succ_cons] using hstep j (by omega)

/-- Exact time formula for `buildCaterpillarM`. -/
private lemma buildCaterpillarM_time (recStep : SizedTree V → TimeM ℕ (FullEPT V)) (c : V)
    (pref : List (SizedTree V)) (acc : FullEPT V) :
    (buildCaterpillarM recStep c pref acc).time =
      pref.length + (pref.map (fun ch ↦ (recStep ch).time)).sum := by
  induction pref with
  | nil => simp [buildCaterpillarM]
  | cons ch rest ih =>
    simp only [buildCaterpillarM, time_bind, time_tick, time_pure, List.length_cons,
      List.map_cons, List.sum_cons, ih]
    omega

/-- Master-recurrence step in `ℕ`: if `2 ≤ m` and `3 * a ≤ 2 * m`, then `2 * a ^ 2 ≤ m ^ 2`, so
`Nat.clog 2 (a ^ 2) + 1 ≤ Nat.clog 2 (m ^ 2)`. -/
private lemma clog2_sq_step {a m : ℕ} (hm : 2 ≤ m) (h32 : 3 * a ≤ 2 * m) :
    Nat.clog 2 (a ^ 2) + 1 ≤ Nat.clog 2 (m ^ 2) := by
  have hsq : 2 * a ^ 2 ≤ m ^ 2 := by nlinarith
  have hk : 1 ≤ Nat.clog 2 (m ^ 2) := Nat.clog_pos (by omega) (by nlinarith)
  have hle : m ^ 2 ≤ 2 ^ Nat.clog 2 (m ^ 2) := Nat.le_pow_clog (by omega) (m ^ 2)
  have hpow : 2 ^ Nat.clog 2 (m ^ 2) = 2 * 2 ^ (Nat.clog 2 (m ^ 2) - 1) := by
    calc 2 ^ Nat.clog 2 (m ^ 2)
        = 2 ^ (Nat.clog 2 (m ^ 2) - 1 + 1) := by rw [Nat.sub_add_cancel hk]
      _ = 2 * 2 ^ (Nat.clog 2 (m ^ 2) - 1) := by rw [Nat.pow_succ']
  have ha_pow : a ^ 2 ≤ 2 ^ (Nat.clog 2 (m ^ 2) - 1) := by omega
  have hclog : Nat.clog 2 (a ^ 2) ≤ Nat.clog 2 (m ^ 2) - 1 := Nat.clog_le_of_le_pow ha_pow
  omega

/-- Elementary bound: `Nat.clog 2 (m ^ 2) ≤ 2 * Nat.clog 2 m`. -/
private lemma clog2_sq_le_two_mul_clog2 (m : ℕ) :
    Nat.clog 2 (m ^ 2) ≤ 2 * Nat.clog 2 m := by
  have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by omega) m
  have h2 : m ^ 2 ≤ 2 ^ (2 * Nat.clog 2 m) := by
    rw [Nat.mul_comm, pow_mul, sq, sq]
    exact Nat.mul_le_mul h1 h1
  exact Nat.clog_le_of_le_pow h2

private lemma sum_map_time_le {f : SizedTree V → ℕ} {k : ℕ} :
    ∀ (l : List (SizedTree V)), (∀ ch ∈ l, f ch ≤ k * ch.size) →
      (l.map f).sum ≤ k * (l.map SizedTree.size).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons ch rest ih =>
    intro hle
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle ch (by simp)
    have h2 := ih (fun x hx ↦ hle x (by simp [hx]))
    nlinarith

private lemma length_le_sum_size_pref :
    ∀ (l : List (SizedTree V)), (∀ ch ∈ l, 1 ≤ ch.size) →
      l.length ≤ (l.map SizedTree.size).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons ch rest ih =>
    intro hp
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := hp ch (by simp)
    have h2 := ih (fun x hx ↦ hp x (by simp [hx]))
    omega

end PrefixAndCaterpillarVerification

section MainRecurrenceVerification

variable {V : Type*} [Fintype V]

/-- Correctness of `buildCaterpillarM`: assuming `pref ++ suff` is sorted decreasingly,
every prefix element `ch_i` satisfies `2 * ch_i.size ≤ rem_i` (centroid property on the remaining
subtree), `acc` is a balanced EPT of `subSet G S c suff`, and `recStep ch` returns a balanced EPT
of `S ∩ compSide G ch.root c`, the output is a balanced EPT of `subSet G S c (pref ++ suff)`. -/
private lemma buildCaterpillarM_correct {G : SimpleGraph V} (hG : G.IsTree) {S : Set V}
    {c : V} (hc : c ∈ S) {recStep : SizedTree V → TimeM ℕ (FullEPT V)}
    {pref suff : List (SizedTree V)} {acc : FullEPT V}
    (hnd : ((pref ++ suff).map SizedTree.root).Nodup)
    (hadj : ∀ ch ∈ pref ++ suff, G.Adj c ch.root)
    (hval : ∀ ch ∈ pref ++ suff, IsValidSizedTree G (S ∩ compSide G ch.root c) ch)
    (hpw : (pref ++ suff).Pairwise (fun a b ↦ b.size ≤ a.size))
    (hcent_head : ∀ ch ∈ pref, 2 * ch.size ≤ 1 + ((pref ++ suff).map SizedTree.size).sum)
    (hstep : ∀ i (hi : i + 1 < pref.length),
      2 * (pref[i]'(by omega)).size ≤
        1 + (((pref ++ suff).drop (i + 1)).map SizedTree.size).sum)
    (hrec : ∀ ch ∈ pref,
      IsBalancedEPTOn G (fun _ ↦ (1 : ℝ)) (S ∩ compSide G ch.root c) ⟪recStep ch⟫)
    (hacc : IsBalancedEPTOn G (fun _ ↦ (1 : ℝ)) (subSet G S c suff) acc) :
    IsBalancedEPTOn G (fun _ ↦ (1 : ℝ)) (subSet G S c (pref ++ suff))
      ⟪buildCaterpillarM recStep c pref acc⟫ := by
  induction pref with
  | nil =>
    simpa [buildCaterpillarM] using hacc
  | cons ch rest ih =>
    simp only [buildCaterpillarM, ret_bind, ret_pure]
    have hnd_cons : ch.root ∉ ((rest ++ suff).map SizedTree.root) ∧
        ((rest ++ suff).map SizedTree.root).Nodup := by
      rw [List.cons_append, List.map_cons, List.nodup_cons] at hnd
      exact hnd
    have hpw_cons : (∀ b ∈ rest ++ suff, b.size ≤ ch.size) ∧
        (rest ++ suff).Pairwise (fun a b ↦ b.size ≤ a.size) := by
      rw [List.cons_append, List.pairwise_cons] at hpw
      exact hpw
    have hrest_bal : IsBalancedEPTOn G (fun _ ↦ (1 : ℝ)) (subSet G S c (rest ++ suff))
        ⟪buildCaterpillarM recStep c rest acc⟫ := by
      refine ih hnd_cons.2 (fun x hx ↦ hadj x (by simp [hx]))
        (fun x hx ↦ hval x (by simp [hx])) hpw_cons.2 ?_ ?_
        (fun x hx ↦ hrec x (by simp [hx]))
      · intro x hx
        have hle_ch : x.size ≤ ch.size := hpw_cons.1 x (by simp [hx])
        have h0 := hstep 0 (by
          have : 0 < rest.length := List.length_pos_of_mem hx
          simp; omega)
        simp only [List.getElem_cons_zero, List.cons_append, List.drop_succ_cons,
          List.drop_zero] at h0
        omega
      · intro i hi
        have hi' : (i + 1) + 1 < (ch :: rest).length := by simp; omega
        simpa only [List.getElem_cons_succ, List.cons_append, List.drop_succ_cons] using
          hstep (i + 1) hi'
    set S_cur := subSet G S c (ch :: (rest ++ suff))
    have hnd_cur : ((ch :: (rest ++ suff)).map SizedTree.root).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      exact hnd_cons
    have hadj_cur : ∀ x ∈ ch :: (rest ++ suff), G.Adj c x.root := fun x hx ↦
      hadj x (by simpa [List.cons_append] using hx)
    have hval_cur : ∀ x ∈ ch :: (rest ++ suff),
        IsValidSizedTree G (S ∩ compSide G x.root c) x := fun x hx ↦
      hval x (by simpa [List.cons_append] using hx)
    have hS_valid := isValidSizedTree_subSet hG hc hnd_cur hadj_cur hval_cur
    have hc_cur : c ∈ S_cur := by simpa using hS_valid.root_mem
    have hch_adj : G.Adj c ch.root := hadj ch (by simp)
    have hch_mem : ch.root ∈ S_cur := by
      dsimp only [S_cur]
      rw [subSet_cons]
      exact Or.inl (hval ch (by simp)).root_mem
    have hleft_eq : S_cur ∩ compSide G ch.root c = S ∩ compSide G ch.root c := by
      ext x
      constructor
      · rintro ⟨hx, hxc⟩; exact ⟨subSet_subset G hc _ hx, hxc⟩
      · rintro ⟨hxS, hxc⟩
        exact ⟨by dsimp only [S_cur]; rw [subSet_cons]; exact Or.inl ⟨hxS, hxc⟩, hxc⟩
    have hright_eq : S_cur ∩ compSide G c ch.root = subSet G S c (rest ++ suff) := by
      have hdisj1 := disjoint_compSide_subSet hG (S := S) hch_adj
        (fun x hx ↦ hadj x (by simp [hx])) hnd_cons.1
      have hdisj2 : Disjoint (S ∩ compSide G ch.root c) (S ∩ compSide G c ch.root) :=
        (disjoint_compSide hG hch_adj.symm).mono Set.inter_subset_right Set.inter_subset_right
      ext x
      constructor
      · rintro ⟨hx, hxc⟩
        dsimp only [S_cur] at hx
        rw [subSet_cons] at hx
        rcases hx with hx1 | hx2
        · exact False.elim (Set.disjoint_left.mp hdisj2 hx1 ⟨hx1.1, hxc⟩)
        · exact hx2
      · intro hx2
        refine ⟨by dsimp only [S_cur]; rw [subSet_cons]; exact Or.inr hx2, ?_⟩
        have hxS : x ∈ S := subSet_subset G hc _ hx2
        rcases mem_compSide_or_swap hG hch_adj x with hx1 | hx1
        · exact hx1
        · exact False.elim (Set.disjoint_left.mp hdisj1 ⟨hxS, hx1⟩ hx2)
    have hbal_edge : IsBalancedEdgeOn G (fun _ ↦ (1 : ℝ)) S_cur s(ch.root, c) := by
      rw [Sym2.eq_swap]
      refine isBalancedEdgeOn_of_centroid_max_child hG hS_valid.connected hc_cur hch_mem
        hch_adj ?_ ?_
      · intro y hyS hcy
        have hy_mem : y ∈ (ch :: (rest ++ suff)).map SizedTree.root := by
          simpa using (hS_valid.children_mem_iff y).mpr ⟨hyS, by simpa using hcy⟩
        rcases List.mem_map.mp hy_mem with ⟨b, hb, rfl⟩
        have hb_sz : (S_cur ∩ compSide G b.root c).ncard = b.size := by
          simpa using (hS_valid.children_valid (by simpa using hb)).size_eq.symm
        have hch_sz : (S_cur ∩ compSide G ch.root c).ncard = ch.size := by
          simpa using (hS_valid.children_valid (by simp)).size_eq.symm
        rw [hb_sz, hch_sz]
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_rfl
        · exact hpw_cons.1 b hb'
      · have hch_sz : (S_cur ∩ compSide G ch.root c).ncard = ch.size := by
          simpa using (hS_valid.children_valid (by simp)).size_eq.symm
        have hS_sz : S_cur.ncard = 1 + ((ch :: (rest ++ suff)).map SizedTree.size).sum := by
          simpa using hS_valid.size_eq.symm
        rw [hch_sz, hS_sz]
        simpa [List.cons_append] using hcent_head ch (by simp)
    simpa [List.cons_append] using IsBalancedEPTOn.node hch_mem hc_cur hch_adj.symm
      hbal_edge (hleft_eq.symm ▸ hrec ch (by simp)) (hright_eq.symm ▸ hrest_bal)

/-- Full correctness and `12 * m * (Nat.clog 2 (m ^ 2) + 1)` time bound for
`fastBalancedEPTRecM`. -/
private lemma fastBalancedEPTRecM_spec {G : SimpleGraph V} (hG : G.IsTree) :
    ∀ (fuel : ℕ) (S : Set V) (t : SizedTree V),
      IsValidSizedTree G S t →
      t.size ≤ fuel + 1 →
      let out := fastBalancedEPTRecM fuel t
      IsBalancedEPTOn G (fun _ ↦ (1 : ℝ)) S ⟪out⟫ ∧
        out.time ≤ 12 * t.size * (Nat.clog 2 (t.size ^ 2) + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S t ht hcard
    have hpos := ht.size_pos
    have hsz1 : t.size = 1 := by omega
    have hS_sing : S = {t.root} := by
      apply Set.eq_singleton_iff_unique_mem.mpr ⟨ht.root_mem, fun x hx ↦ ?_⟩
      by_contra hne
      have h2 : 2 ≤ S.ncard := by
        have hsub : ({t.root, x} : Set V) ⊆ S := Set.pair_subset ht.root_mem hx
        have hcard2 : ({t.root, x} : Set V).ncard = 2 := Set.ncard_pair (Ne.symm hne)
        rw [← hcard2]
        exact Set.ncard_le_ncard hsub (Set.toFinite S)
      have := ht.size_eq
      omega
    simp only [fastBalancedEPTRecM, ret_bind, ret_pure, time_bind, time_tick, time_pure,
      add_zero, hsz1]
    exact ⟨hS_sing ▸ IsBalancedEPTOn.leaf t.root, by norm_num⟩
  | succ fuel ih =>
    intro S t ht hcard
    simp only [fastBalancedEPTRecM, ret_bind, time_bind, time_tick]
    by_cases hle1 : t.size ≤ 1
    · have hpos := ht.size_pos
      have hsz1 : t.size = 1 := by omega
      have hS_sing : S = {t.root} := by
        apply Set.eq_singleton_iff_unique_mem.mpr ⟨ht.root_mem, fun x hx ↦ ?_⟩
        by_contra hne
        have h2 : 2 ≤ S.ncard := by
          have hsub : ({t.root, x} : Set V) ⊆ S := Set.pair_subset ht.root_mem hx
          have hcard2 : ({t.root, x} : Set V).ncard = 2 := Set.ncard_pair (Ne.symm hne)
          rw [← hcard2]
          exact Set.ncard_le_ncard hsub (Set.toFinite S)
        have := ht.size_eq
        omega
      simp only [hsz1]
      exact ⟨hS_sing ▸ IsBalancedEPTOn.leaf t.root, by norm_num⟩
    · simp only [hle1, ↓reduceIte, ret_bind, time_bind]
      set m := t.size
      have hm2 : 2 ≤ m := by omega
      have hm_eq : m = S.ncard := ht.size_eq
      have hwalk := walkCentroidM_spec hG ht.connected m none t S ht (Or.inl ⟨rfl, rfl⟩) (by omega)
      rw [← hm_eq] at hwalk
      obtain ⟨hct_val, hct_cent, hwalk_time⟩ := hwalk
      set ct := ⟪walkCentroidM m m none t⟫
      have hct_sum : m = 1 + (ct.children.map SizedTree.size).sum := by
        cases hct_eq : ct with
        | mk c cs sz =>
          have hsz := hct_val.size_eq
          rw [hct_eq] at hsz hct_val
          have hsz' : sz = S.ncard := by simpa using hsz
          have := size_eq_one_add_sum_children hG hct_val
          simp only [SizedTree.children_mk]
          omega
      have hch_bounds : ∀ ch ∈ ct.children, 1 ≤ ch.size ∧ ch.size ≤ m / 2 := fun ch hch ↦
        ⟨(hct_val.children_valid hch).size_pos, by have := hct_cent ch hch; omega⟩
      obtain ⟨hsort_perm, hsort_pw, hsort_time⟩ :=
        sortChildrenBucketM_spec hm2 ct.children hch_bounds (by omega)
      set sorted := ⟪sortChildrenBucketM m ct.children⟫
      have hct_sorted_val : IsValidSizedTree G S (.mk ct.root sorted m) := by
        cases hct_eq : ct with
        | mk c cs sz =>
          rw [hct_eq] at hct_val hsort_perm
          simp only [SizedTree.children_mk] at hsort_perm
          have hsz : sz = m := by
            have := hct_val.size_eq
            simp only [SizedTree.size_mk] at this
            omega
          subst hsz
          simpa using hct_val.perm_children hsort_perm.symm
      have hsorted_ne : sorted ≠ [] := by
        intro hnil
        have h0 := (hsort_perm.map SizedTree.size).sum_eq
        rw [hnil] at h0
        simp only [List.map_nil, List.sum_nil] at h0
        omega
      have hsorted_pos : ∀ ch ∈ sorted, 1 ≤ ch.size := fun ch hch ↦
        (hch_bounds ch (hsort_perm.subset hch)).1
      have hsorted_sum : m = 1 + (sorted.map SizedTree.size).sum := by
        rw [(hsort_perm.map SizedTree.size).sum_eq, ← hct_sum]
      obtain ⟨hpref_app, hpref_ne, hfin_eq, h32_rem, hstep, hsplit_time⟩ :=
        splitPrefixM_spec sorted m hsorted_ne hsorted_pos hsorted_sum
      set pref := ⟪splitPrefixM m sorted⟫.1
      set suff := ⟪splitPrefixM m sorted⟫.2.1
      set finalRem := ⟪splitPrefixM m sorted⟫.2.2
      have hnd_all : ((pref ++ suff).map SizedTree.root).Nodup := by
        rw [hpref_app]
        simpa using hct_sorted_val.children_nodup
      have hadj_all : ∀ ch ∈ pref ++ suff, G.Adj ct.root ch.root := by
        intro ch hch
        rw [hpref_app] at hch
        have := ((hct_sorted_val.children_mem_iff ch.root).mp
          (by simpa using List.mem_map_of_mem hch)).2
        simpa using this
      have hval_all : ∀ ch ∈ pref ++ suff,
          IsValidSizedTree G (S ∩ compSide G ch.root ct.root) ch := by
        intro ch hch
        rw [hpref_app] at hch
        simpa using hct_sorted_val.children_valid (by simpa using hch)
      have hnd_suff : (suff.map SizedTree.root).Nodup := by
        rw [List.map_append, List.nodup_append] at hnd_all
        exact hnd_all.2.1
      have hrem_val : IsValidSizedTree G (subSet G S ct.root suff) (.mk ct.root suff finalRem) := by
        rw [hfin_eq]
        exact isValidSizedTree_subSet hG (by simpa using hct_sorted_val.root_mem) hnd_suff
          (fun ch hch ↦ hadj_all ch (by simp [hch])) (fun ch hch ↦ hval_all ch (by simp [hch]))
      have hrem_lt : finalRem < m := by omega
      obtain ⟨htRem_bal, htRem_time⟩ := ih (subSet G S ct.root suff) (.mk ct.root suff finalRem)
        hrem_val (by simp; omega)
      have hpref_ih : ∀ ch ∈ pref,
          IsBalancedEPTOn G (fun _ ↦ (1 : ℝ)) (S ∩ compSide G ch.root ct.root)
            ⟪fastBalancedEPTRecM fuel ch⟫ ∧
          (fastBalancedEPTRecM fuel ch).time ≤
            12 * ch.size * (Nat.clog 2 (ch.size ^ 2) + 1) := by
        intro ch hch
        have hch_b := hch_bounds ch (hsort_perm.subset (hpref_app ▸ by simp [hch]))
        exact ih (S ∩ compSide G ch.root ct.root) ch (hval_all ch (by simp [hch])) (by omega)
      have hS_eq : subSet G S ct.root (pref ++ suff) = S := by
        rw [hpref_app]
        exact subSet_eq_of_isValid hct_sorted_val
      have hcorr : IsBalancedEPTOn G (fun _ ↦ (1 : ℝ)) S
          ⟪buildCaterpillarM (fastBalancedEPTRecM fuel) ct.root pref
            ⟪fastBalancedEPTRecM fuel (.mk ct.root suff finalRem)⟫⟫ := by
        rw [← hS_eq]
        refine buildCaterpillarM_correct hG (by simpa using hct_sorted_val.root_mem) hnd_all
          hadj_all hval_all (hpref_app.symm ▸ hsort_pw) ?_ ?_
          (fun ch hch ↦ (hpref_ih ch hch).1) htRem_bal
        · intro ch hch
          have hch_b := hch_bounds ch (hsort_perm.subset (hpref_app ▸ by simp [hch]))
          rw [hpref_app, ← hsorted_sum]
          omega
        · intro i hi
          rw [hpref_app]
          exact hstep i hi
      have htRem_scaled : (fastBalancedEPTRecM fuel (.mk ct.root suff finalRem)).time ≤
          12 * finalRem * Nat.clog 2 (m ^ 2) := by
        simp only [SizedTree.size_mk] at htRem_time
        have hstep_c := clog2_sq_step hm2 (by omega : 3 * finalRem ≤ 2 * m)
        exact htRem_time.trans (Nat.mul_le_mul_left _ hstep_c)
      have hpref_time_sum :
          (pref.map (fun ch ↦ (fastBalancedEPTRecM fuel ch).time)).sum ≤
            12 * (pref.map SizedTree.size).sum * Nat.clog 2 (m ^ 2) := by
        have h1 := sum_map_time_le (f := fun ch ↦ (fastBalancedEPTRecM fuel ch).time)
          (k := 12 * Nat.clog 2 (m ^ 2)) pref (fun ch hch ↦ by
            have hch_b := hch_bounds ch (hsort_perm.subset (hpref_app ▸ by simp [hch]))
            have hstep_c := clog2_sq_step hm2 (by omega : 3 * ch.size ≤ 2 * m)
            have hle := (hpref_ih ch hch).2.trans (Nat.mul_le_mul_left _ hstep_c)
            nlinarith)
        nlinarith
      have hsum_split : finalRem + (pref.map SizedTree.size).sum = m := by
        have h1 : (sorted.map SizedTree.size).sum =
            (pref.map SizedTree.size).sum + (suff.map SizedTree.size).sum := by
          rw [← hpref_app, List.map_append, List.sum_append]
        omega
      have hpref_len_le : pref.length ≤ m - 1 := by
        have h1 := length_le_sum_size_pref pref
          (fun ch hch ↦ hsorted_pos ch (hpref_app ▸ by simp [hch]))
        omega
      refine ⟨hcorr, ?_⟩
      rw [buildCaterpillarM_time]
      have hlocal : 1 + (walkCentroidM m m none t).time +
          (sortChildrenBucketM m ct.children).time +
          (splitPrefixM m sorted).time + pref.length ≤ 12 * m := by
        omega
      have hrec_sum : (fastBalancedEPTRecM fuel (.mk ct.root suff finalRem)).time +
          (pref.map (fun ch ↦ (fastBalancedEPTRecM fuel ch).time)).sum ≤
          12 * m * Nat.clog 2 (m ^ 2) := by
        nlinarith
      have hdist : 12 * m * (Nat.clog 2 (m ^ 2) + 1) =
          12 * m + 12 * m * Nat.clog 2 (m ^ 2) := by
        ring
      omega

end MainRecurrenceVerification

section PublicTheorems

variable {V : Type*} [Fintype V]

/-- **Correctness of Theorem 1** (`thm:runtime`, `main.tex:136-178`):
For any finite tree `G` with adjacency-list representation `adj` and any starting vertex `r`,
`fastBalancedEPT (Fintype.card V) r adj` outputs a valid unweighted balanced EPT of `G`. -/
theorem fastBalancedEPT_correct [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    {adj : V → List V} (hadj : IsTreeAdjList G adj) (r : V) :
    IsUnweightedBalancedEPT G ⟪fastBalancedEPT (Fintype.card V) r adj⟫ := by
  have huniv_card : (Set.univ : Set V).ncard = Fintype.card V := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  obtain ⟨ht_val, _⟩ :=
    rootSizedTreeM_spec hG hadj (Fintype.card V) none r Set.univ (Or.inl ⟨rfl, rfl⟩) (by omega)
  obtain ⟨hbal, _⟩ := fastBalancedEPTRecM_spec hG (Fintype.card V) Set.univ
    ⟪rootSizedTreeM adj (Fintype.card V) none r⟫ ht_val (by rw [ht_val.size_eq, huniv_card]; omega)
  rw [isUnweightedBalancedEPT_iff, isBalancedEPT_iff]
  simpa [fastBalancedEPT] using hbal

/-- **Explicit $O(n \log n)$ time bound for Theorem 1** (`thm:runtime`, `main.tex:136-178`):
For any finite tree `G` on `n = Fintype.card V` vertices with adjacency-list representation `adj`,
the instrumented runtime of `fastBalancedEPT n r adj` satisfies
`time ≤ 24 * n * (Nat.clog 2 n + 1)`. -/
theorem fastBalancedEPT_time_le [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    {adj : V → List V} (hadj : IsTreeAdjList G adj) (r : V) :
    (fastBalancedEPT (Fintype.card V) r adj).time ≤
      24 * Fintype.card V * (Nat.clog 2 (Fintype.card V) + 1) := by
  have huniv_card : (Set.univ : Set V).ncard = Fintype.card V := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  obtain ⟨ht_val, hroot_time⟩ :=
    rootSizedTreeM_spec hG hadj (Fintype.card V) none r Set.univ (Or.inl ⟨rfl, rfl⟩) (by omega)
  obtain ⟨_, hrec_time⟩ := fastBalancedEPTRecM_spec hG (Fintype.card V) Set.univ
    ⟪rootSizedTreeM adj (Fintype.card V) none r⟫ ht_val (by rw [ht_val.size_eq, huniv_card]; omega)
  have hsz : ⟪rootSizedTreeM adj (Fintype.card V) none r⟫.size = Fintype.card V := by
    rw [ht_val.size_eq, huniv_card]
  rw [hsz] at hrec_time
  rw [huniv_card] at hroot_time
  have hroot' : (rootSizedTreeM adj (Fintype.card V) none r).time ≤ 3 * Fintype.card V :=
    hroot_time.trans (Nat.sub_le _ _)
  have hsq := clog2_sq_le_two_mul_clog2 (Fintype.card V)
  simp only [fastBalancedEPT, time_bind]
  nlinarith

/-- **Theorem 1** (`thm:runtime`, `main.tex:136-138`, single-tree existential form):
Given any finite tree `G` with adjacency-list representation `adj`, there is an instrumented
computation `tm : TimeM ℕ (FullEPT V)` returning an unweighted balanced EPT of `G` in time at most
`24 * n * (Nat.clog 2 n + 1)`. -/
theorem exists_fast_balancedEPT {G : SimpleGraph V} (hG : G.IsTree) {adj : V → List V}
    (hadj : IsTreeAdjList G adj) :
    ∃ tm : TimeM ℕ (FullEPT V),
      IsUnweightedBalancedEPT G ⟪tm⟫ ∧
      tm.time ≤ 24 * Fintype.card V * (Nat.clog 2 (Fintype.card V) + 1) := by
  classical
  obtain ⟨r⟩ := hG.connected.nonempty
  exact ⟨fastBalancedEPT (Fintype.card V) r adj,
    fastBalancedEPT_correct hG hadj r,
    fastBalancedEPT_time_le hG hadj r⟩

/-- **Theorem 1** (`thm:runtime`, `main.tex:136-138`, asymptotic `O(n log n)` form):
For any family of finite trees `G n` on `n` vertices (with adjacency-list representations `adj n`),
`fastBalancedEPT` computes an unweighted balanced EPT of `G n` for every `n ≥ 1`, and its runtime
is `O(n log n)` (specifically `O(n * Nat.clog 2 n)`) as `n → ∞`. -/
theorem fastBalancedEPT_isBigO {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (G : ∀ n, SimpleGraph (ι n)) (adj : ∀ n, ι n → List (ι n)) (r : ∀ n, ι n)
    (hcard : ∀ n, 1 ≤ n → Fintype.card (ι n) = n)
    (hG : ∀ n, 1 ≤ n → (G n).IsTree)
    (hadj : ∀ n, 1 ≤ n → IsTreeAdjList (G n) (adj n)) :
    (∀ n, 1 ≤ n → IsUnweightedBalancedEPT (G n) ⟪fastBalancedEPT n (r n) (adj n)⟫) ∧
      (fun n : ℕ ↦ ((fastBalancedEPT n (r n) (adj n)).time : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) * (Nat.clog 2 n : ℝ)) := by
  constructor
  · intro n hn
    have hc := fastBalancedEPT_correct (hG n hn) (hadj n hn) (r n)
    rwa [hcard n hn] at hc
  · refine Asymptotics.IsBigO.of_bound 48 ?_
    rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have htime := fastBalancedEPT_time_le (hG n hn1) (hadj n hn1) (r n)
    rw [hcard n hn1] at htime
    have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
    have hnat : (fastBalancedEPT n (r n) (adj n)).time ≤ 48 * (n * Nat.clog 2 n) := by
      nlinarith
    have hcast : ((fastBalancedEPT n (r n) (adj n)).time : ℝ) ≤
        48 * ((n : ℝ) * (Nat.clog 2 n : ℝ)) := by
      exact_mod_cast hnat
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hcast

/-- Concrete non-vacuity witness for Theorem 1 (`thm:runtime`): running `fastBalancedEPT` on the
4-vertex path `SimpleGraph.pathGraph 4` produces a valid unweighted balanced EPT and obeys the
`24 * 4 * (Nat.clog 2 4 + 1)` runtime bound. -/
theorem nonvacuity_fastBalancedEPT_pathGraph_four :
    let G := SimpleGraph.pathGraph 4
    let adj : Fin 4 → List (Fin 4)
      | ⟨0, _⟩ => [1]
      | ⟨1, _⟩ => [0, 2]
      | ⟨2, _⟩ => [1, 3]
      | ⟨3, _⟩ => [2]
    G.IsTree ∧
      IsTreeAdjList G adj ∧
      IsUnweightedBalancedEPT G ⟪fastBalancedEPT 4 0 adj⟫ ∧
      (fastBalancedEPT 4 0 adj).time ≤ 24 * 4 * (Nat.clog 2 4 + 1) := by
  let G := SimpleGraph.pathGraph 4
  let adj : Fin 4 → List (Fin 4)
    | ⟨0, _⟩ => [1]
    | ⟨1, _⟩ => [0, 2]
    | ⟨2, _⟩ => [1, 3]
    | ⟨3, _⟩ => [2]
  have hG : G.IsTree := SimpleGraph.isTree_pathGraph_add_one 3
  have hadj : IsTreeAdjList G adj := by
    refine ⟨?_, ?_⟩
    · intro u; fin_cases u <;> decide
    · intro u v
      fin_cases u <;> fin_cases v <;> simp [G, adj, SimpleGraph.pathGraph_adj]
  refine ⟨hG, hadj, ?_, ?_⟩
  · simpa using fastBalancedEPT_correct hG hadj 0
  · simpa using fastBalancedEPT_time_le hG hadj 0

end PublicTheorems

end Papers.arxiv_2402_05560
