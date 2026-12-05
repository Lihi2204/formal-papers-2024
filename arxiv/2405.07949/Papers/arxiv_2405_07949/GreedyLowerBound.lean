module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07949.GreedyBadSubtree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for the Greedy Algorithm (Section 4.1, Lemma `lem:bad-tree-alone` & Theorem 2)

This module completes the formalization of Section 4.1 (`sec:lb-greedy`, `main.tex:432-453`) of
`arXiv:2405.07949`:

* **Bad tree alone** (`main.tex:432-443`): Lemma `lem:bad-tree-alone`
  (`greedy_badTree_alone_prob_ge`), proved for arbitrary bottom-to-top arrival orders and arbitrary
  vertex tie-breaking linear orders.
* **Theorem 2** (`main.tex:450-452`): `exists_tree_greedy_lower_bound`, combining exact
  bucket-arrival coupling (`lexPerm`), Lemma `lem:badsubtree` (`prob_exists_badSubtree_ge`),
  Lemma `lem:bad-tree-alone`, Greedy pointwise monotonicity (`greedyLoadList_mono_sublist`), and
  leaf padding (`paddedCompleteTree`) to obtain an `n`-node tree for every `n ≥ N₀` where `Greedy`
  incurs maximum load `≥ (1 / 5) * log n / log log n` with probability at least `1 - 1 / n`.

## Main definitions

* `Papers.arxiv_2405_07949.IsBottomToTopOrder`: bottom-to-top edge arrival order predicate
  (`main.tex:418, 434`).

## Main results

* `Papers.arxiv_2405_07949.greedy_badTree_alone_prob_ge_raw`, `greedy_badTree_alone_prob_ge`:
  Lemma `lem:bad-tree-alone` (`main.tex:432-443`).
* `Papers.arxiv_2405_07949.exists_tree_greedy_lower_bound`: Theorem 2 (`main.tex:450-452`).
-/

public section

namespace Papers.arxiv_2405_07949

/-! ### Part 3: Lemma `lem:bad-tree-alone` (`main.tex:432-443`) -/

/-- An edge arrival bijection `π : Fin m ≃ (completeTreeGraph d k).edgeSet` is **bottom-to-top**
(`main.tex:418, 434`) if for every non-root internal node `u`, every child edge of `u` arrives
strictly before `u`'s parent edge. -/
@[expose] def IsBottomToTopOrder {d k m : ℕ} (π : Fin m ≃ (completeTreeGraph d k).edgeSet) : Prop :=
  ∀ (u : TreeNode d k) (hpos : 0 < u.1.1) (hlt : u.1.1 < k) (c : Fin d),
    π.symm (childEdge u hlt c) < π.symm (parentEdge u hpos)

/-- Counting lemma for a single internal node `u` of height `h` (`1 ≤ h ≤ k`) under any
bottom-to-top arrival order `π`: the number of coin vectors `c : E → Bool` for which every child
`v` of `u` has pre-parent load `≥ h - 1` yet `u` has pre-parent load `< h` is at most
`2 ^ (h - 1) / 2 ^ (k ^ 2)` of all coin vectors. -/
private theorem card_single_internal_fail_le {k m : ℕ} (hk : 2 ≤ k)
    [LinearOrder (TreeNode (k ^ 2) k)]
    (π : Fin m ≃ (completeTreeGraph (k ^ 2) k).edgeSet)
    (hbt : IsBottomToTopOrder π)
    (u : TreeNode (k ^ 2) k) (hu : u.1.1 < k) :
    let T := completeTreeGraph (k ^ 2) k
    let E := T.edgeSet
    let prefixOf (t : ℕ) : List (TreeNode (k ^ 2) k × TreeNode (k ^ 2) k) :=
      List.ofFn fun s : Fin (min t m) =>
        sym2Ordered (π ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.min_le_right t m)⟩).1
    let cutoff (v : TreeNode (k ^ 2) k) : ℕ :=
      if hv : 0 < v.1.1 then (π.symm (parentEdge v hv)).1 else m
    let extend (c : E → Bool) : Sym2 (TreeNode (k ^ 2) k) → Bool := fun e =>
      let _ := Classical.dec (e ∈ T.edgeSet)
      if he : e ∈ T.edgeSet then c ⟨e, he⟩ else false
    let F (c : E → Bool) (v : TreeNode (k ^ 2) k) : Prop :=
      k - v.1.1 ≤ greedyLoadList (prefixOf (cutoff v)) (extend c) v
    (Nat.card {c : E → Bool //
      (∀ i : Fin (k ^ 2), F c (childNode u hu i)) ∧ ¬ F c u} : ℝ) *
        (2 : ℝ) ^ (k ^ 2 - (k - u.1.1 - 1)) ≤
      (Nat.card (E → Bool) : ℝ) := by
  classical
  dsimp only
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let T := completeTreeGraph (k ^ 2) k
  let E := T.edgeSet
  let prefixOf (t : ℕ) : List (TreeNode (k ^ 2) k × TreeNode (k ^ 2) k) :=
    List.ofFn fun s : Fin (min t m) =>
      sym2Ordered (π ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.min_le_right t m)⟩).1
  let cutoff (v : TreeNode (k ^ 2) k) : ℕ :=
    if hv : 0 < v.1.1 then (π.symm (parentEdge v hv)).1 else m
  let extend (c : E → Bool) : Sym2 (TreeNode (k ^ 2) k) → Bool :=
    fun e =>
      let _ := Classical.dec (e ∈ T.edgeSet)
      if he : e ∈ T.edgeSet then c ⟨e, he⟩ else false
  let F (c : E → Bool) (v : TreeNode (k ^ 2) k) : Prop :=
    k - v.1.1 ≤ greedyLoadList (prefixOf (cutoff v)) (extend c) v
  let h : ℕ := k - u.1.1
  have hh_lt_d : h - 1 < k ^ 2 := by
    have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    omega
  let Srest : Finset (completeTreeGraph (k ^ 2) k).edgeSet :=
    Finset.univ.filter fun e => e ∉ Set.range (childEdge u hu)
  let split : ((completeTreeGraph (k ^ 2) k).edgeSet → Bool) ≃
      (Fin (k ^ 2) → Bool) × (Srest → Bool) :=
    { toFun := fun c => (c ∘ childEdge u hu, fun e => c e.1)
      invFun := fun p e =>
        if hx : ∃ i, childEdge u hu i = e then p.1 hx.choose
        else p.2 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hx⟩⟩
      left_inv := fun c => by
        funext e
        by_cases hx : ∃ i, childEdge u hu i = e
        · simp only [hx, ↓reduceDIte, Function.comp_apply, hx.choose_spec]
        · simp [hx]
      right_inv := fun ⟨c1, c2⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun ⟨e, he⟩ => ?_)
        · have hex : ∃ j, childEdge u hu j = childEdge u hu i := ⟨i, rfl⟩
          simp only [Function.comp_apply, hex, ↓reduceDIte]
          exact congrArg c1 (childEdge_injective u hu hex.choose_spec)
        · have hnex : ¬ ∃ j, childEdge u hu j = e := (Finset.mem_filter.mp he).2
          simp [hnex] }
  have hfiber_le : ∀ c2 : Srest → Bool,
      (Finset.univ.filter fun c1 : Fin (k ^ 2) → Bool =>
        (∀ i : Fin (k ^ 2), F (split.symm (c1, c2)) (childNode u hu i)) ∧
          ¬ F (split.symm (c1, c2)) u).card ≤ 2 ^ (h - 1) := by
    intro c2
    let times : Finset ℕ := Finset.univ.image (fun i : Fin (k ^ 2) => (π.symm (childEdge u hu i)).1)
    have htimes_card : times.card = k ^ 2 := by
      rw [Finset.card_image_of_injective _ (fun i₁ i₂ hEq =>
        childEdge_injective u hu (π.symm.injective (Fin.ext hEq))),
        Finset.card_univ, Fintype.card_fin]
    let ordTime : Fin (k ^ 2) ↪o ℕ := times.orderEmbOfFin htimes_card
    have hmem_times : ∀ r : Fin (k ^ 2), ∃ i : Fin (k ^ 2),
        (π.symm (childEdge u hu i)).1 = ordTime r := fun r => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (times.orderEmbOfFin_mem htimes_card r)
      exact ⟨i, hi⟩
    let childAt (r : Fin (k ^ 2)) : Fin (k ^ 2) := (hmem_times r).choose
    have hchildAt_time : ∀ r : Fin (k ^ 2),
        (π.symm (childEdge u hu (childAt r))).1 = ordTime r := fun r => (hmem_times r).choose_spec
    have hchildAt_bij : Function.Bijective childAt := by
      refine (Fintype.bijective_iff_injective_and_card childAt).mpr ⟨fun r₁ r₂ hEq => ?_, rfl⟩
      exact ordTime.injective ((hchildAt_time r₁).symm.trans (by rw [hEq, hchildAt_time r₂]))
    let childEquiv : Fin (k ^ 2) ≃ Fin (k ^ 2) := Equiv.ofBijective childAt hchildAt_bij
    have htime_lt_cut : ∀ i : Fin (k ^ 2), (π.symm (childEdge u hu i)).1 < cutoff u := by
      intro i
      by_cases hpos : 0 < u.1.1
      · simp only [cutoff, hpos, ↓reduceDIte]
        exact hbt u hpos hu i
      · simp only [cutoff, hpos, ↓reduceDIte]
        exact (π.symm (childEdge u hu i)).2
    have hcut_le_m : cutoff u ≤ m := by
      by_cases hpos : 0 < u.1.1
      · simp only [cutoff, hpos, ↓reduceDIte]; exact (π.symm (parentEdge u hpos)).2.le
      · dsimp only [cutoff]; rw [dite_eq_right hpos]
    have hforced : ∀ (c1 : Fin (k ^ 2) → Bool),
        (∀ i : Fin (k ^ 2), F (split.symm (c1, c2)) (childNode u hu i)) →
        ¬ F (split.symm (c1, c2)) u →
        ∀ r : Fin (k ^ 2), h - 1 ≤ r.1 →
          c1 (childAt r) = decide (childNode u hu (childAt r) < u) := by
      intro c1 hch_ok hu_fail
      let cFull := extend (split.symm (c1, c2))
      let loadAt (t : ℕ) (x : TreeNode (k ^ 2) k) : ℕ := greedyLoadList (prefixOf t) cFull x
      have hload_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ m → loadAt t₁ u ≤ loadAt t₂ u := by
        intro t₁ t₂ h12 h2m
        have hsub : List.Sublist (prefixOf t₁) (prefixOf t₂) := by
          have htake : prefixOf t₁ = (prefixOf t₂).take t₁ := by
            apply List.ext_getElem
            · simp [prefixOf]; omega
            · intro n hn1 hn2
              simp [prefixOf]
          rw [htake]
          exact List.take_sublist _ _
        exact greedyLoadList_mono_sublist hsub cFull u
      have hstep_u : ∀ t (ht : t < m),
          loadAt (t + 1) u = greedyStep (loadAt t) cFull (sym2Ordered (π ⟨t, ht⟩).1) u := by
        intro t ht
        have hlist : prefixOf (t + 1) = prefixOf t ++ [sym2Ordered (π ⟨t, ht⟩).1] := by
          apply List.ext_getElem
          · simp [prefixOf]; omega
          · intro n hn1 hn2
            simp only [prefixOf, List.length_ofFn, Nat.min_eq_left (Nat.succ_le_of_lt ht)] at hn1
            by_cases hnt : n < t
            · rw [List.getElem_append_left (by simp [prefixOf]; omega)]
              simp [prefixOf]
            · have hne : n = t := by omega
              subst hne
              rw [List.getElem_append_right (by simp only [prefixOf, List.length_ofFn,
                Nat.min_eq_left (Nat.le_of_lt ht)]; exact le_rfl)]
              simp [prefixOf, Nat.min_eq_left (Nat.le_of_lt ht)]
        dsimp only [loadAt]
        rw [hlist, greedyLoadList_eq, greedyLoadFrom_append, ← greedyLoadList_eq,
          greedyLoadFrom_cons, greedyLoadFrom_nil]
      have hstep_at_r : ∀ r : Fin (k ^ 2),
          let i := childAt r
          let v := childNode u hu i
          let t := ordTime r
          (loadAt t u < h - 1 → loadAt (t + 1) u = loadAt t u + 1) ∧
          (loadAt t u = h - 1 → loadAt (t + 1) u = h - 1 → c1 i = decide (v < u)) := by
        intro r i v t
        have ht : t < m := by
          dsimp only [t]; rw [← hchildAt_time r]; exact (π.symm (childEdge u hu i)).2
        have hv_pos : 0 < v.1.1 := by rw [childNode_depth]; exact Nat.succ_pos _
        have hpar_eq : parentEdge v hv_pos = childEdge u hu i := by
          refine Subtype.ext ?_
          rw [parentEdge_val, childEdge_val, parentNode_childNode]
        have ht_eq_cut : t = cutoff v := by
          simp only [cutoff, hv_pos, ↓reduceDIte, hpar_eq, t, ← hchildAt_time r, i]
        have hv_ge : h - 1 ≤ loadAt t v := by
          have hFi := hch_ok i
          dsimp only [F] at hFi
          rw [childNode_depth] at hFi
          have hhm : k - (u.1.1 + 1) = h - 1 := by omega
          rw [hhm, ← ht_eq_cut] at hFi
          exact hFi
        have hedge_eq : π ⟨t, ht⟩ = childEdge u hu i := by
          have hfin : (⟨t, ht⟩ : Fin m) = π.symm (childEdge u hu i) :=
            Fin.ext (hchildAt_time r).symm
          rw [hfin, Equiv.apply_symm_apply]
        have hsym_eq : sym2Ordered (π ⟨t, ht⟩).1 = (min u v, max u v) := by
          rw [hedge_eq, childEdge_val, sym2Ordered_pair]
        have hne_uv : u ≠ v := by
          intro hEq
          have := congrArg (fun x : TreeNode (k ^ 2) k => x.1.1) hEq
          rw [childNode_depth] at this; omega
        have hc_val : cFull s(u, v) = c1 i := by
          have hmem : s(u, v) ∈ T.edgeSet := by
            rw [← childEdge_val u hu i]; exact (childEdge u hu i).2
          simp only [cFull, extend, hmem, ↓reduceDIte]
          have hsub : (⟨s(u, v), hmem⟩ : E) = childEdge u hu i :=
            Subtype.ext (childEdge_val u hu i).symm
          rw [hsub]
          exact congrFun (congrArg Prod.fst (split.apply_symm_apply (c1, c2))) i
        have hstep_r := hstep_u t ht
        rw [hsym_eq] at hstep_r
        constructor
        · intro hlt_u
          rw [hstep_r, greedyStep_eq]
          dsimp only
          rw [greedyTarget_min_max]
          have hpick : greedyTarget (loadAt t) cFull u v = u := by
            rw [greedyTarget_eq]
            rcases lt_or_gt_of_ne hne_uv with huv | hvu
            · rw [min_eq_left huv.le, max_eq_right huv.le, ite_eq_left (by omega)]
            · rw [min_eq_right hvu.le, max_eq_left hvu.le, ite_eq_right (by omega),
                ite_eq_left (by omega)]
          rw [hpick, @Function.update_self _ _ LinearOrder.toDecidableEq]
        · intro heq_u hstay
          rw [hstep_r, greedyStep_eq] at hstay
          dsimp only at hstay
          rw [greedyTarget_min_max] at hstay
          have hnot_u : greedyTarget (loadAt t) cFull u v ≠ u := by
            intro hpick
            rw [hpick, @Function.update_self _ _ LinearOrder.toDecidableEq] at hstay
            omega
          rw [greedyTarget_eq] at hnot_u
          rcases lt_or_gt_of_ne hne_uv with huv | hvu
          · rw [min_eq_left huv.le, max_eq_right huv.le] at hnot_u
            have hnot_lt : ¬ loadAt t u < loadAt t v := by
              intro hlt; rw [ite_eq_left hlt] at hnot_u; exact hnot_u rfl
            rw [ite_eq_right hnot_lt, ite_eq_right (by omega), hc_val] at hnot_u
            have hfalse : c1 i = false := by
              cases hc1 : c1 i
              · rfl
              · rw [hc1] at hnot_u; simp at hnot_u
            rw [hfalse, decide_eq_false (not_lt.mpr huv.le)]
          · rw [min_eq_right hvu.le, max_eq_left hvu.le] at hnot_u
            have hnot_lt1 : ¬ loadAt t v < loadAt t u := by omega
            have hnot_lt2 : ¬ loadAt t u < loadAt t v := by
              intro hlt; rw [ite_eq_right hnot_lt1, ite_eq_left hlt] at hnot_u; exact hnot_u rfl
            rw [ite_eq_right hnot_lt1, ite_eq_right hnot_lt2, hc_val] at hnot_u
            have htrue : c1 i = true := by
              cases hc1 : c1 i
              · rw [hc1] at hnot_u; simp at hnot_u
              · rfl
            rw [htrue, decide_eq_true hvu]
      have hge_after : ∀ s (hs : s ≤ h - 1),
          s ≤ loadAt (ordTime ⟨s, Nat.lt_of_le_of_lt hs hh_lt_d⟩) u := by
        intro s
        induction s with
        | zero => intro _; exact Nat.zero_le _
        | succ s ih =>
          intro hs
          have hs' : s ≤ h - 1 := by omega
          have hprev := ih hs'
          let r0 : Fin (k ^ 2) := ⟨s, Nat.lt_of_le_of_lt hs' hh_lt_d⟩
          let r1 : Fin (k ^ 2) := ⟨s + 1, Nat.lt_of_le_of_lt hs hh_lt_d⟩
          have hlt_ord : ordTime r0 < ordTime r1 := ordTime.strictMono (by simp [r0, r1])
          have hr1_lt : ordTime r1 < m := by
            rw [← hchildAt_time r1]; exact (π.symm (childEdge u hu (childAt r1))).2
          have hmono := hload_mono (ordTime r0 + 1) (ordTime r1) hlt_ord hr1_lt.le
          by_cases hbig : h - 1 ≤ loadAt (ordTime r0) u
          · have hmono0 := hload_mono (ordTime r0) (ordTime r1) hlt_ord.le hr1_lt.le
            dsimp only [r0, r1] at hbig hmono0
            omega
          · have hinc := (hstep_at_r r0).1 (not_le.mp hbig)
            dsimp only [r0, r1] at hinc hmono
            omega
      intro r hr
      have hu_lt_h : loadAt (cutoff u) u < h := not_le.mp hu_fail
      have hr_lt_cut : ordTime r < cutoff u := by
        rw [← hchildAt_time r]; exact htime_lt_cut (childAt r)
      have hge1 : h - 1 ≤ loadAt (ordTime r) u := by
        let rH : Fin (k ^ 2) := ⟨h - 1, hh_lt_d⟩
        have hle_ord : ordTime rH ≤ ordTime r := ordTime.monotone hr
        have hr_lt_m : ordTime r < m := Nat.lt_of_lt_of_le hr_lt_cut hcut_le_m
        exact (hge_after (h - 1) le_rfl).trans (hload_mono _ _ hle_ord hr_lt_m.le)
      have hle_end1 : loadAt (ordTime r) u ≤ loadAt (cutoff u) u :=
        hload_mono _ _ hr_lt_cut.le hcut_le_m
      have hle_end2 : loadAt (ordTime r + 1) u ≤ loadAt (cutoff u) u :=
        hload_mono _ _ hr_lt_cut hcut_le_m
      have hEq1 : loadAt (ordTime r) u = h - 1 := by omega
      have hEq2 : loadAt (ordTime r + 1) u = h - 1 := by
        have hm := hload_mono (ordTime r) (ordTime r + 1) (Nat.le_succ _)
          (Nat.le_trans hr_lt_cut hcut_le_m)
        omega
      exact (hstep_at_r r).2 hEq1 hEq2
    have hinj : (Finset.univ.filter fun c1 : Fin (k ^ 2) → Bool =>
          (∀ i : Fin (k ^ 2), F (split.symm (c1, c2)) (childNode u hu i)) ∧
            ¬ F (split.symm (c1, c2)) u).card ≤
        (Finset.univ : Finset (Fin (h - 1) → Bool)).card := by
      refine Finset.card_le_card_of_injOn
        (fun c1 (a : Fin (h - 1)) => c1 (childAt ⟨a.1, Nat.lt_trans a.2 hh_lt_d⟩))
        (fun _ _ => Finset.mem_univ _) ?_
      intro c1 hc1 c1' hc1' hEq
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc1').2
      funext i
      let r := childEquiv.symm i
      have hi : childAt r = i := childEquiv.apply_symm_apply i
      rw [← hi]
      by_cases hlt : r.1 < h - 1
      · exact congrFun hEq ⟨r.1, hlt⟩
      · rw [hforced c1 h1.1 h1.2 r (not_lt.mp hlt), hforced c1' h2.1 h2.2 r (not_lt.mp hlt)]
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hinj
  have hsum : (Finset.univ.filter fun c : (completeTreeGraph (k ^ 2) k).edgeSet → Bool =>
        (∀ i : Fin (k ^ 2), F c (childNode u hu i)) ∧ ¬ F c u).card ≤
      Fintype.card (Srest → Bool) * 2 ^ (h - 1) := by
    have hfib : (Finset.univ.filter fun c : (completeTreeGraph (k ^ 2) k).edgeSet → Bool =>
          (∀ i : Fin (k ^ 2), F c (childNode u hu i)) ∧ ¬ F c u).card =
        ∑ c2 : Srest → Bool,
          (Finset.univ.filter fun c1 : Fin (k ^ 2) → Bool =>
            (∀ i : Fin (k ^ 2), F (split.symm (c1, c2)) (childNode u hu i)) ∧
              ¬ F (split.symm (c1, c2)) u).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun c _ => ⟨(split c).2, (split c).1⟩) ?_ ?_ ?_
      · intro c hc
        refine Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa only [Prod.mk.eta, split.symm_apply_apply] using (Finset.mem_filter.mp hc).2
      · intro c₁ _ c₂ _ hEq
        have hs := Sigma.ext_iff.mp hEq
        exact split.injective (Prod.ext (eq_of_heq hs.2) hs.1)
      · intro ⟨c2, c1⟩ hs
        have hcond := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
        refine ⟨split.symm (c1, c2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩, ?_⟩
        exact Sigma.ext (congrArg Prod.snd (split.apply_symm_apply (c1, c2)))
          (heq_of_eq (congrArg Prod.fst (split.apply_symm_apply (c1, c2))))
    rw [hfib]
    calc _ ≤ ∑ _c2 : Srest → Bool, 2 ^ (h - 1) :=
          Finset.sum_le_sum fun c2 _ => hfiber_le c2
      _ = Fintype.card (Srest → Bool) * 2 ^ (h - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard_split : Fintype.card ((completeTreeGraph (k ^ 2) k).edgeSet → Bool) =
      2 ^ (k ^ 2) * Fintype.card (Srest → Bool) := by
    rw [Fintype.card_congr split, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hpow_mul : 2 ^ (h - 1) * 2 ^ (k ^ 2 - (h - 1)) = 2 ^ (k ^ 2) := by
    rw [← pow_add]; congr 1; omega
  have hnat : (Finset.univ.filter fun c : (completeTreeGraph (k ^ 2) k).edgeSet → Bool =>
        (∀ i : Fin (k ^ 2), F c (childNode u hu i)) ∧ ¬ F c u).card *
      2 ^ (k ^ 2 - (h - 1)) ≤ Fintype.card ((completeTreeGraph (k ^ 2) k).edgeSet → Bool) := by
    calc _ ≤ (Fintype.card (Srest → Bool) * 2 ^ (h - 1)) * 2 ^ (k ^ 2 - (h - 1)) :=
          Nat.mul_le_mul_right _ hsum
      _ = (2 ^ (h - 1) * 2 ^ (k ^ 2 - (h - 1))) * Fintype.card (Srest → Bool) := by ring
      _ = 2 ^ (k ^ 2) * Fintype.card (Srest → Bool) := by rw [hpow_mul]
      _ = Fintype.card ((completeTreeGraph (k ^ 2) k).edgeSet → Bool) := hcard_split.symm
  exact_mod_cast hnat

/-- Quantitative **Lemma `lem:bad-tree-alone`** (`main.tex:432-443`): for any `k ≥ 2`, any linear
order on `TreeNode (k ^ 2) k`, and any bottom-to-top arrival order `π`, the root receives load
at least `k` under `Greedy` with probability at least `1 - (k^2)^k / 2^(k^2 - k + 1)`. -/
theorem greedy_badTree_alone_prob_ge_raw {k m : ℕ} (hk : 2 ≤ k)
    [LinearOrder (TreeNode (k ^ 2) k)]
    (π : Fin m ≃ (completeTreeGraph (k ^ 2) k).edgeSet)
    (hbt : IsBottomToTopOrder π) :
    let T := completeTreeGraph (k ^ 2) k
    let E := T.edgeSet
    let S := List.ofFn fun t : Fin m => sym2Ordered (π t).1
    let extend (c : E → Bool) : Sym2 (TreeNode (k ^ 2) k) → Bool :=
      fun e =>
        let _ := Classical.dec (e ∈ T.edgeSet)
        if he : e ∈ T.edgeSet then c ⟨e, he⟩ else false
    1 - (((k ^ 2) ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1) ≤
      (Nat.card {c : E → Bool //
        k ≤ greedyLoadList S (extend c) (rootNode (k ^ 2) k)} : ℝ) /
        (Nat.card (E → Bool) : ℝ) := by
  classical
  dsimp only
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let T := completeTreeGraph (k ^ 2) k
  let E := T.edgeSet
  let prefixOf (t : ℕ) : List (TreeNode (k ^ 2) k × TreeNode (k ^ 2) k) :=
    List.ofFn fun s : Fin (min t m) =>
      sym2Ordered (π ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.min_le_right t m)⟩).1
  let cutoff (v : TreeNode (k ^ 2) k) : ℕ :=
    if hv : 0 < v.1.1 then (π.symm (parentEdge v hv)).1 else m
  let extend (c : E → Bool) : Sym2 (TreeNode (k ^ 2) k) → Bool :=
    fun e =>
      let _ := Classical.dec (e ∈ T.edgeSet)
      if he : e ∈ T.edgeSet then c ⟨e, he⟩ else false
  let F (c : E → Bool) (v : TreeNode (k ^ 2) k) : Prop :=
    k - v.1.1 ≤ greedyLoadList (prefixOf (cutoff v)) (extend c) v
  let S := List.ofFn fun t : Fin m => sym2Ordered (π t).1
  have hroot_F : ∀ c : E → Bool,
      F c (rootNode (k ^ 2) k) ↔ k ≤ greedyLoadList S (extend c) (rootNode (k ^ 2) k) := by
    intro c
    have hcut : cutoff (rootNode (k ^ 2) k) = m := by
      dsimp only [cutoff]
      exact dite_eq_right (by rw [rootNode_depth]; omega)
    have hpre : prefixOf m = S := by
      apply List.ext_getElem <;> simp [prefixOf, S]
    simp [F, hcut, hpre, rootNode_depth]
  have hex_witness : ∀ c : E → Bool, ¬ F c (rootNode (k ^ 2) k) →
      ∃ u : {u : TreeNode (k ^ 2) k // u.1.1 < k},
        (∀ i : Fin (k ^ 2), F c (childNode u.1 u.2 i)) ∧ ¬ F c u.1 := by
    intro c hnot
    have haux : ∀ h (u : TreeNode (k ^ 2) k), k - u.1.1 = h → ¬ F c u →
        ∃ w : {w : TreeNode (k ^ 2) k // w.1.1 < k},
          (∀ i : Fin (k ^ 2), F c (childNode w.1 w.2 i)) ∧ ¬ F c w.1 := by
      intro h
      induction h with
      | zero =>
        intro u hh hnu
        exfalso; apply hnu; dsimp only [F]; rw [hh]; exact Nat.zero_le _
      | succ h ih =>
        intro u hh hnu
        have hu : u.1.1 < k := by omega
        by_cases hall : ∀ i : Fin (k ^ 2), F c (childNode u hu i)
        · exact ⟨⟨u, hu⟩, hall, hnu⟩
        · push Not at hall
          obtain ⟨i, hi⟩ := hall
          exact ih (childNode u hu i) (by rw [childNode_depth]; omega) hi
    exact haux k (rootNode (k ^ 2) k) (by rw [rootNode_depth]; omega) hnot
  have hsub : (Finset.univ.filter fun c : E → Bool =>
        ¬ (k ≤ greedyLoadList S (extend c) (rootNode (k ^ 2) k))) ⊆
      (Finset.univ : Finset {u : TreeNode (k ^ 2) k // u.1.1 < k}).biUnion fun u =>
        Finset.univ.filter fun c : E → Bool =>
          (∀ i : Fin (k ^ 2), F c (childNode u.1 u.2 i)) ∧ ¬ F c u.1 := by
    intro c hc
    have hfail : ¬ F c (rootNode (k ^ 2) k) := by
      rw [hroot_F]; exact (Finset.mem_filter.mp hc).2
    obtain ⟨u, hu⟩ := hex_witness c hfail
    exact Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hu⟩⟩
  have hcard_int : Fintype.card {u : TreeNode (k ^ 2) k // u.1.1 < k} ≤ (k ^ 2) ^ k := by
    have hcard_eq : Fintype.card {u : TreeNode (k ^ 2) k // u.1.1 < k} =
        ∑ j : Fin k, (k ^ 2) ^ j.1 := by
      let e : {u : TreeNode (k ^ 2) k // u.1.1 < k} ≃ Σ j : Fin k, (Fin j.1 → Fin (k ^ 2)) :=
        { toFun := fun ⟨⟨⟨j, _⟩, p⟩, hlt⟩ => ⟨⟨j, hlt⟩, p⟩
          invFun := fun ⟨⟨j, hj⟩, p⟩ => ⟨⟨⟨j, Nat.lt_succ_of_lt hj⟩, p⟩, hj⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      simp [Fintype.card_fin]
    rw [hcard_eq, Fin.sum_univ_eq_sum_range (fun j => (k ^ 2) ^ j)]
    have hgeom : ∀ m, (k ^ 2 - 1) * ∑ j ∈ Finset.range m, (k ^ 2) ^ j ≤ (k ^ 2) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        have h1 : (k ^ 2 - 1) * (k ^ 2) ^ m + (k ^ 2) ^ m = (k ^ 2) ^ (m + 1) := by
          have hk2_1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
          have : k ^ 2 = (k ^ 2 - 1) + 1 := by omega
          calc (k ^ 2 - 1) * (k ^ 2) ^ m + (k ^ 2) ^ m
              = ((k ^ 2 - 1) + 1) * (k ^ 2) ^ m := by ring
            _ = k ^ 2 * (k ^ 2) ^ m := by rw [← this]
            _ = (k ^ 2) ^ (m + 1) := (pow_succ' _ _).symm
        omega
    have hk2_2 : 2 ≤ k ^ 2 := hk.trans (Nat.le_self_pow (by norm_num) k)
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (hgeom k)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k ^ 2 - k + 1) := by positivity
  have hfail_le : ((Finset.univ.filter fun c : E → Bool =>
        ¬ (k ≤ greedyLoadList S (extend c) (rootNode (k ^ 2) k))).card : ℝ) ≤
      ((((k ^ 2) ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1)) * (Fintype.card (E → Bool) : ℝ) := by
    have h1 : ((Finset.univ.filter fun c : E → Bool =>
          ¬ (k ≤ greedyLoadList S (extend c) (rootNode (k ^ 2) k))).card : ℝ) ≤
        ∑ u : {u : TreeNode (k ^ 2) k // u.1.1 < k},
          ((Finset.univ.filter fun c : E → Bool =>
            (∀ i : Fin (k ^ 2), F c (childNode u.1 u.2 i)) ∧ ¬ F c u.1).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ u : {u : TreeNode (k ^ 2) k // u.1.1 < k},
        ((Finset.univ.filter fun c : E → Bool =>
          (∀ i : Fin (k ^ 2), F c (childNode u.1 u.2 i)) ∧ ¬ F c u.1).card : ℝ) ≤
        (Fintype.card (E → Bool) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1) := by
      intro u
      have hu_bound := card_single_internal_fail_le hk π hbt u.1 u.2
      dsimp only at hu_bound
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hu_bound
      have hk2_ge : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
      have hexp_le : k ^ 2 - k + 1 ≤ k ^ 2 - (k - u.1.1.1 - 1) := by
        have := u.2; omega
      have hpow_le : (2 : ℝ) ^ (k ^ 2 - k + 1) ≤ (2 : ℝ) ^ (k ^ 2 - (k - u.1.1.1 - 1)) :=
        pow_le_pow_right₀ (by norm_num) hexp_le
      rw [le_div_iff₀ hpow_pos]
      exact (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)).trans (by convert hu_bound)
    calc _ ≤ ∑ _u : {u : TreeNode (k ^ 2) k // u.1.1 < k},
            (Fintype.card (E → Bool) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1) :=
          h1.trans (Finset.sum_le_sum fun u _ => h2 u)
      _ = (Fintype.card {u : TreeNode (k ^ 2) k // u.1.1 < k} : ℝ) *
            ((Fintype.card (E → Bool) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (((k ^ 2) ^ k : ℕ) : ℝ) *
            ((Fintype.card (E → Bool) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1)) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_int) (by positivity)
      _ = _ := by ring
  have hcomp : ((Finset.univ.filter fun c : E → Bool =>
        k ≤ greedyLoadList S (extend c) (rootNode (k ^ 2) k)).card : ℝ) +
      ((Finset.univ.filter fun c : E → Bool =>
        ¬ (k ≤ greedyLoadList S (extend c) (rootNode (k ^ 2) k))).card : ℝ) =
      (Fintype.card (E → Bool) : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not
      (fun c : E → Bool => k ≤ greedyLoadList S (extend c) (rootNode (k ^ 2) k))
  have htot_pos : (0 : ℝ) < (Fintype.card (E → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := E → Bool))
  rw [le_div_iff₀ htot_pos]
  linarith

/-! ### Part 4: Elementary numerical inequalities for `k ≥ 32` -/

private theorem pow_six_le_two_pow_sub_two {k : ℕ} (hk : 32 ≤ k) : k ^ 6 ≤ 2 ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 6 ≤ 2 * k ^ 6 := by
      have h1 : (k + 1) ^ 6 = k ^ 6 + 6 * k ^ 5 + 15 * k ^ 4 + 20 * k ^ 3 +
          15 * k ^ 2 + 6 * k + 1 := by ring
      have h2 : 6 * k ^ 5 + 15 * k ^ 4 + 20 * k ^ 3 + 15 * k ^ 2 + 6 * k + 1 ≤ k ^ 6 := by
        have h5 : 15 * k ^ 4 ≤ k ^ 5 := by nlinarith [pow_pos (by omega : 0 < k) 4]
        have h4 : 20 * k ^ 3 ≤ k ^ 5 := by nlinarith [pow_pos (by omega : 0 < k) 3]
        have h3 : 15 * k ^ 2 ≤ k ^ 5 := by nlinarith [pow_pos (by omega : 0 < k) 2]
        have h2' : 6 * k + 1 ≤ k ^ 5 := by nlinarith [pow_pos (by omega : 0 < k) 2]
        nlinarith [pow_pos (by omega : 0 < k) 4]
      omega
    have heq : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [heq, pow_succ' 2 (k - 2)]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private theorem const_mul_pow_four_le_two_pow {k : ℕ} (hk : 32 ≤ k) :
    324 * (k + 1) ^ 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
      have h1 : (k + 2) ^ 4 = (k + 1) ^ 4 + 4 * (k + 1) ^ 3 + 6 * (k + 1) ^ 2 +
          4 * (k + 1) + 1 := by ring
      have h2 : 4 * (k + 1) ^ 3 + 6 * (k + 1) ^ 2 + 4 * (k + 1) + 1 ≤ (k + 1) ^ 4 := by
        have h3 : 6 * (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by nlinarith
        have h4 : 4 * (k + 1) + 1 ≤ (k + 1) ^ 3 := by nlinarith [pow_pos (by omega : 0 < k + 1) 2]
        nlinarith [pow_pos (by omega : 0 < k + 1) 2]
      omega
    rw [pow_succ' 2 k]
    calc 324 * (k + 1 + 1) ^ 4 = 324 * (k + 2) ^ 4 := by ring
      _ ≤ 324 * (2 * (k + 1) ^ 4) := Nat.mul_le_mul_left 324 hstep
      _ = 2 * (324 * (k + 1) ^ 4) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih

private theorem fail_terms_le_half_inv_next {k : ℕ} (hk : 32 ≤ k) :
    let nextBound : ℝ := 2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1)))
    2 * (k : ℝ) ^ (2 * k) / Real.exp ((k : ℝ) ^ 3 / 8) ≤ 1 / (2 * nextBound) ∧
    (((k ^ 2) ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1) ≤ 1 / (2 * nextBound) := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1_plus : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 / (k : ℝ))
    have hpow := pow_le_pow_left₀ (by positivity) h k
    rw [← Real.exp_nat_mul] at hpow
    have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
    rw [hmul] at hpow
    simpa [add_comm] using hpow
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hnext_le : 2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))) ≤
      162 * ((k + 1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ (4 * k) := by
    have hsplit : (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))) =
        ((k + 1 : ℕ) : ℝ) ^ 4 * (((k + 1 : ℕ) : ℝ) ^ k) ^ 4 := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hratio : ((k + 1 : ℕ) : ℝ) ^ k ≤ 3 * (k : ℝ) ^ k := by
      have heq : ((k + 1 : ℕ) : ℝ) = (1 + 1 / (k : ℝ)) * (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      rw [heq, mul_pow]
      exact mul_le_mul_of_nonneg_right (h1_plus.trans hexp1_lt3.le) (by positivity)
    have hratio4 : (((k + 1 : ℕ) : ℝ) ^ k) ^ 4 ≤ 81 * (k : ℝ) ^ (4 * k) := by
      calc (((k + 1 : ℕ) : ℝ) ^ k) ^ 4 ≤ (3 * (k : ℝ) ^ k) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hratio 4
        _ = 81 * ((k : ℝ) ^ k) ^ 4 := by ring
        _ = 81 * (k : ℝ) ^ (4 * k) := by rw [← pow_mul]; congr 1; ring
    rw [hsplit]
    have hpos4 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 4 := by positivity
    nlinarith
  have hk6k : (k : ℝ) ^ (6 * k) ≤ (2 : ℝ) ^ (k ^ 2 - 2 * k) := by
    have h1 : (k ^ 6) ^ k ≤ (2 ^ (k - 2)) ^ k :=
      Nat.pow_le_pow_left (pow_six_le_two_pow_sub_two hk) k
    rw [← pow_mul, ← pow_mul] at h1
    have heq : (k - 2) * k = k ^ 2 - 2 * k := by rw [Nat.sub_mul, sq]
    rw [heq] at h1
    exact_mod_cast h1
  have hc4 : 324 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ (2 : ℝ) ^ k := by
    exact_mod_cast const_mul_pow_four_le_two_pow hk
  have hnext_pos : (0 : ℝ) < 2 * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1)))) := by positivity
  constructor
  · rw [div_le_div_iff₀ (Real.exp_pos _) hnext_pos, one_mul]
    have hprod : 2 * (k : ℝ) ^ (2 * k) * (2 * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))))) ≤
        (2 : ℝ) ^ (k ^ 2) := by
      have h1 : 2 * (k : ℝ) ^ (2 * k) * (2 * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))))) ≤
          2 * (324 * ((k + 1 : ℕ) : ℝ) ^ 4) * (k : ℝ) ^ (6 * k) := by
        have hpow6 : (k : ℝ) ^ (2 * k) * (k : ℝ) ^ (4 * k) = (k : ℝ) ^ (6 * k) := by
          rw [← pow_add]; congr 1; ring
        have hnn : (0 : ℝ) ≤ (k : ℝ) ^ (2 * k) := by positivity
        calc 2 * (k : ℝ) ^ (2 * k) * (2 * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1)))))
            = 4 * ((k : ℝ) ^ (2 * k) * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))))) := by ring
          _ ≤ 4 * ((k : ℝ) ^ (2 * k) * (162 * ((k + 1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ (4 * k))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnext_le hnn) (by norm_num)
          _ = 2 * (324 * ((k + 1 : ℕ) : ℝ) ^ 4) * ((k : ℝ) ^ (2 * k) * (k : ℝ) ^ (4 * k)) := by
              ring
          _ = 2 * (324 * ((k + 1 : ℕ) : ℝ) ^ 4) * (k : ℝ) ^ (6 * k) := by rw [hpow6]
      have h2 : 2 * (324 * ((k + 1 : ℕ) : ℝ) ^ 4) * (k : ℝ) ^ (6 * k) ≤
          2 * (2 : ℝ) ^ k * (2 : ℝ) ^ (k ^ 2 - 2 * k) := by
        have hA := mul_le_mul_of_nonneg_left hc4 (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul hA hk6k (by positivity) (by positivity)
      have h3 : 2 * (2 : ℝ) ^ k * (2 : ℝ) ^ (k ^ 2 - 2 * k) ≤ (2 : ℝ) ^ (k ^ 2) := by
        have heq : 2 * (2 : ℝ) ^ k * (2 : ℝ) ^ (k ^ 2 - 2 * k) =
            (2 : ℝ) ^ (1 + k + (k ^ 2 - 2 * k)) := by
          rw [pow_add, pow_add, pow_one]
        rw [heq]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have : 2 * k ≤ k ^ 2 := by nlinarith
        omega
      exact (h1.trans h2).trans h3
    have hexp_ge : (2 : ℝ) ^ (k ^ 2) ≤ Real.exp ((k : ℝ) ^ 3 / 8) := by
      have h1 : (2 : ℝ) ^ (k ^ 2) ≤ (Real.exp 1) ^ (k ^ 2) :=
        pow_le_pow_left₀ (by norm_num) h2_le_exp1 _
      rw [← Real.exp_nat_mul, mul_one] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hk_r : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast
      nlinarith
    exact hprod.trans hexp_ge
  · rw [div_le_div_iff₀ (by positivity) hnext_pos, one_mul]
    have hpow_cast : (((k ^ 2) ^ k : ℕ) : ℝ) = (k : ℝ) ^ (2 * k) := by
      push_cast; rw [← pow_mul]
    rw [hpow_cast]
    have h1 : (k : ℝ) ^ (2 * k) * (2 * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))))) ≤
        (324 * ((k + 1 : ℕ) : ℝ) ^ 4) * (k : ℝ) ^ (6 * k) := by
      have hpow6 : (k : ℝ) ^ (2 * k) * (k : ℝ) ^ (4 * k) = (k : ℝ) ^ (6 * k) := by
        rw [← pow_add]; congr 1; ring
      have hnn : (0 : ℝ) ≤ (k : ℝ) ^ (2 * k) := by positivity
      calc (k : ℝ) ^ (2 * k) * (2 * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1)))))
          = 2 * ((k : ℝ) ^ (2 * k) * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))))) := by ring
        _ ≤ 2 * ((k : ℝ) ^ (2 * k) * (162 * ((k + 1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ (4 * k))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnext_le hnn) (by norm_num)
        _ = (324 * ((k + 1 : ℕ) : ℝ) ^ 4) * ((k : ℝ) ^ (2 * k) * (k : ℝ) ^ (4 * k)) := by ring
        _ = (324 * ((k + 1 : ℕ) : ℝ) ^ 4) * (k : ℝ) ^ (6 * k) := by rw [hpow6]
    have h2 : (324 * ((k + 1 : ℕ) : ℝ) ^ 4) * (k : ℝ) ^ (6 * k) ≤
        (2 : ℝ) ^ k * (2 : ℝ) ^ (k ^ 2 - 2 * k) :=
      mul_le_mul hc4 hk6k (by positivity) (by positivity)
    have h3 : (2 : ℝ) ^ k * (2 : ℝ) ^ (k ^ 2 - 2 * k) ≤ (2 : ℝ) ^ (k ^ 2 - k + 1) := by
      rw [← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have : 2 * k ≤ k ^ 2 := by nlinarith
      omega
    exact (h1.trans h2).trans h3

/-- **Lemma `lem:bad-tree-alone`** (`main.tex:432-443`): for every `k ≥ 32`, on the bad `k^2`-ary
tree of height `k` with any bottom-to-top arrival order `π`, the maximum load is at least `k` with
probability at least `1 - 1 / n` where `n = Fintype.card (TreeNode (k ^ 4) k)`. -/
theorem greedy_badTree_alone_prob_ge {k m : ℕ} (hk : 32 ≤ k)
    [LinearOrder (TreeNode (k ^ 2) k)]
    (π : Fin m ≃ (completeTreeGraph (k ^ 2) k).edgeSet)
    (hbt : IsBottomToTopOrder π) :
    let T := completeTreeGraph (k ^ 2) k
    let E := T.edgeSet
    let S := List.ofFn fun t : Fin m => sym2Ordered (π t).1
    let extend (c : E → Bool) : Sym2 (TreeNode (k ^ 2) k) → Bool :=
      fun e =>
        let _ := Classical.dec (e ∈ T.edgeSet)
        if he : e ∈ T.edgeSet then c ⟨e, he⟩ else false
    let n := Fintype.card (TreeNode (k ^ 4) k)
    1 - 1 / (n : ℝ) ≤
      (Nat.card {c : E → Bool //
        k ≤ greedyLoadList S (extend c) (rootNode (k ^ 2) k)} : ℝ) /
        (Nat.card (E → Bool) : ℝ) := by
  have hraw := greedy_badTree_alone_prob_ge_raw (by omega : 2 ≤ k) π hbt
  have hfail := (fail_terms_le_half_inv_next hk).2
  have hn_le : (Fintype.card (TreeNode (k ^ 4) k) : ℝ) ≤
      2 * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1)))) := by
    have hk4 : 2 ≤ k ^ 4 := (by omega : 2 ≤ k).trans (Nat.le_self_pow (by norm_num) k)
    have hb := (card_treeNode_bounds (d := k ^ 4) (k := k) hk4).2
    have hpow : (k ^ 4) ^ k ≤ (k + 1) ^ (4 * (k + 1)) := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_left (Nat.le_succ k) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have hnat : Fintype.card (TreeNode (k ^ 4) k) ≤ 2 * (2 * (k + 1) ^ (4 * (k + 1))) := by
      omega
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (Fintype.card (TreeNode (k ^ 4) k) : ℝ) := by
    have : Nonempty (TreeNode (k ^ 4) k) := ⟨rootNode (k ^ 4) k⟩
    exact_mod_cast (Fintype.card_pos (α := TreeNode (k ^ 4) k))
  have hinv_le : 1 / (2 * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))))) ≤
      1 / (Fintype.card (TreeNode (k ^ 4) k) : ℝ) :=
    one_div_le_one_div_of_le hn_pos hn_le
  linarith

/-! ### Part 5: Size matching and Theorem 2 (`main.tex:445-452`) -/

/-- Given any `n ≥ Fintype.card (TreeNode (32 ^ 4) 32)`, there exists `k ≥ 32` with
`Fintype.card (TreeNode (k ^ 4) k) ≤ n < Fintype.card (TreeNode ((k + 1) ^ 4) (k + 1))`. -/
private theorem exists_tree_level_for_size {n : ℕ}
    (hn : Fintype.card (TreeNode (32 ^ 4) 32) ≤ n) :
    ∃ k : ℕ, 32 ≤ k ∧
      Fintype.card (TreeNode (k ^ 4) k) ≤ n ∧
      n < Fintype.card (TreeNode ((k + 1) ^ 4) (k + 1)) := by
  have hex : ∃ k : ℕ, 32 ≤ k ∧ n < Fintype.card (TreeNode ((k + 1) ^ 4) (k + 1)) := by
    refine ⟨max 32 n, le_max_left _ _, ?_⟩
    set k := max 32 n
    have hk4 : 2 ≤ (k + 1) ^ 4 := (by omega : 2 ≤ k + 1).trans (Nat.le_self_pow (by norm_num) _)
    have hlb := (card_treeNode_bounds (d := (k + 1) ^ 4) (k := k + 1) hk4).1
    have hlt : n < ((k + 1) ^ 4) ^ (k + 1) := by
      have hk1 : n < k + 1 := by omega
      have h1 : k + 1 ≤ (k + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
      have h2 : (k + 1) ^ 4 ≤ ((k + 1) ^ 4) ^ (k + 1) := Nat.le_self_pow (by omega) _
      omega
    exact lt_of_lt_of_le hlt hlb
  classical
  let k := Nat.find hex
  have hk_spec : 32 ≤ k ∧ n < Fintype.card (TreeNode ((k + 1) ^ 4) (k + 1)) := Nat.find_spec hex
  refine ⟨k, hk_spec.1, ?_, hk_spec.2⟩
  rcases Nat.eq_or_lt_of_le hk_spec.1 with hk32 | hgt
  · rw [← hk32]; exact hn
  · have hmin := Nat.find_min hex (show k - 1 < k by omega)
    have hge32 : 32 ≤ k - 1 := by omega
    have heq : k - 1 + 1 = k := by omega
    by_contra hlt
    exact hmin ⟨hge32, heq.symm ▸ not_le.mp hlt⟩

/-- Asymptotic size comparison: for `k ≥ 32` and `|V(T_k)| ≤ n < |V(T_{k+1})|`,
`(1 / 5) * (log n / log log n) ≤ k`. -/
private theorem fifth_log_div_log_log_le {k n : ℕ} (hk : 32 ≤ k)
    (hlo : Fintype.card (TreeNode (k ^ 4) k) ≤ n)
    (hhi : n < Fintype.card (TreeNode ((k + 1) ^ 4) (k + 1))) :
    (1 / 5 : ℝ) * (Real.log n / Real.log (Real.log n)) ≤ (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_r : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1_lt_logk : 1 < Real.log (k : ℝ) := by
    have h3 : Real.exp 1 < (k : ℝ) := Real.exp_one_lt_d9.trans (by linarith)
    have := Real.log_lt_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlo_pow : (k : ℝ) ^ (4 * k) ≤ (n : ℝ) := by
    have hk4 : 2 ≤ k ^ 4 := (by omega : 2 ≤ k).trans (Nat.le_self_pow (by norm_num) k)
    have h1 := (card_treeNode_bounds (d := k ^ 4) (k := k) hk4).1
    rw [← pow_mul] at h1
    exact_mod_cast h1.trans hlo
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hlo_pow
  have hlog_lo : (k : ℝ) ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) hlo_pow
    rw [Real.log_pow] at h
    push_cast at h
    nlinarith
  have hloglog_ge : Real.log k ≤ Real.log (Real.log n) :=
    Real.log_le_log hk_pos hlog_lo
  have hhi_pow : (n : ℝ) ≤ (k : ℝ) ^ (5 * k) := by
    have hk1_4 : 2 ≤ (k + 1) ^ 4 := (by omega : 2 ≤ k + 1).trans (Nat.le_self_pow (by norm_num) _)
    have hb := (card_treeNode_bounds (d := (k + 1) ^ 4) (k := k + 1) hk1_4).2
    have hnat_hi : (n : ℝ) ≤ 2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))) := by
      have h1 : n ≤ 2 * ((k + 1) ^ 4) ^ (k + 1) := hhi.le.trans hb
      rw [← pow_mul] at h1
      exact_mod_cast h1
    have h1_plus : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 / (k : ℝ))
      have hpow := pow_le_pow_left₀ (by positivity) h k
      rw [← Real.exp_nat_mul] at hpow
      have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
      rw [hmul] at hpow
      simpa [add_comm] using hpow
    have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsplit : (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))) =
        ((k + 1 : ℕ) : ℝ) ^ 4 * (((k + 1 : ℕ) : ℝ) ^ k) ^ 4 := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hratio : ((k + 1 : ℕ) : ℝ) ^ k ≤ 3 * (k : ℝ) ^ k := by
      have heq : ((k + 1 : ℕ) : ℝ) = (1 + 1 / (k : ℝ)) * (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      rw [heq, mul_pow]
      exact mul_le_mul_of_nonneg_right (h1_plus.trans hexp1_lt3.le) (by positivity)
    have hratio4 : (((k + 1 : ℕ) : ℝ) ^ k) ^ 4 ≤ 81 * (k : ℝ) ^ (4 * k) := by
      calc (((k + 1 : ℕ) : ℝ) ^ k) ^ 4 ≤ (3 * (k : ℝ) ^ k) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hratio 4
        _ = 81 * ((k : ℝ) ^ k) ^ 4 := by ring
        _ = 81 * (k : ℝ) ^ (4 * k) := by rw [← pow_mul]; congr 1; ring
    have hpref : 2 * ((k + 1 : ℕ) : ℝ) ^ 4 * 81 ≤ (k : ℝ) ^ k := by
      have h2k : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
      have hk4 : 2 * ((k + 1 : ℕ) : ℝ) ^ 4 * 81 ≤ 2592 * (k : ℝ) ^ 4 := by
        have h4 := pow_le_pow_left₀ (by positivity) h2k 4
        nlinarith
      have h2592 : (2592 : ℝ) ≤ (k : ℝ) ^ 4 := by
        calc (2592 : ℝ) ≤ 32 ^ 4 := by norm_num
          _ ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk_r 4
      have hk8 : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ k :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc 2 * ((k + 1 : ℕ) : ℝ) ^ 4 * 81 ≤ 2592 * (k : ℝ) ^ 4 := hk4
        _ ≤ (k : ℝ) ^ 4 * (k : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h2592 (by positivity)
        _ = (k : ℝ) ^ 8 := by ring
        _ ≤ (k : ℝ) ^ k := hk8
    refine hnat_hi.trans ?_
    rw [hsplit]
    calc 2 * (((k + 1 : ℕ) : ℝ) ^ 4 * (((k + 1 : ℕ) : ℝ) ^ k) ^ 4)
        ≤ 2 * (((k + 1 : ℕ) : ℝ) ^ 4 * (81 * (k : ℝ) ^ (4 * k))) := by gcongr
      _ = (2 * ((k + 1 : ℕ) : ℝ) ^ 4 * 81) * (k : ℝ) ^ (4 * k) := by ring
      _ ≤ (k : ℝ) ^ k * (k : ℝ) ^ (4 * k) :=
          mul_le_mul_of_nonneg_right hpref (by positivity)
      _ = (k : ℝ) ^ (5 * k) := by rw [← pow_add]; congr 1; ring
  have hlog_hi : Real.log n ≤ 5 * (k : ℝ) * Real.log k := by
    have h := Real.log_le_log hn_pos hhi_pow
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hloglog_pos : 0 < Real.log (Real.log n) := lt_of_lt_of_le (by linarith) hloglog_ge
  rw [mul_div_assoc', div_le_iff₀ hloglog_pos]
  calc (1 / 5 : ℝ) * Real.log n ≤ (k : ℝ) * Real.log k := by linarith
    _ ≤ (k : ℝ) * Real.log (Real.log n) := mul_le_mul_of_nonneg_left hloglog_ge hk_pos.le

/-- Two strictly increasing lists with the same membership set are equal. -/
private theorem list_eq_of_mem_iff_of_pairwise_lt {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List α) := (hmem b).mpr List.mem_cons_self
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List α) := (hmem a).mp List.mem_cons_self
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact absurd ((h1.1 b hb').trans (h2.1 a ha')) (lt_irrefl a)
      subst hab
      congr 1
      refine ih h1.2 h2.2 fun x => ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        have hne : x ≠ a := (h1.1 x hxa).ne'
        rcases hx.mp (Or.inr hxa) with rfl | hxb
        · exact absurd rfl hne
        · exact hxb
      · intro hxb
        have hne : x ≠ a := (h2.1 x hxb).ne'
        rcases hx.mpr (Or.inr hxb) with rfl | hxa
        · exact absurd rfl hne
        · exact hxa

/-- Given a fixed `n`-vertex tree `T` isomorphic to `paddedCompleteTree (k^4) k pad` and a fixed
arrival order `π` whose induced arrival order admits a bad `k^2`-ary subtree arriving
bottom-to-top, the fraction of coin functions `c : Sym2 (Fin n) → Bool` yielding `maxLoad ≥ k` is
at least `1 - (k^2)^k / 2^(k^2 - k + 1)`. -/
private theorem greedy_coins_prob_given_badSubtree {k pad n : ℕ} (hk : 32 ≤ k)
    (vEquiv : TreeNode (k ^ 4) k ⊕ Fin pad ≃ Fin n)
    (T : SimpleGraph (Fin n)) [Fintype T.edgeSet] (eEquiv : Fin (n - 1) ≃ T.edgeSet)
    (π : Equiv.Perm (Fin (n - 1)))
    (φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k)
    (hφ_inj : Function.Injective φ)
    (hφ_edge : ∀ e : (completeTreeGraph (k ^ 2) k).edgeSet,
      Sym2.map (fun u => vEquiv (Sum.inl (φ u))) e.1 ∈ T.edgeSet)
    (hφ_bt : ∀ (u : TreeNode (k ^ 2) k) (hpos : 0 < u.1.1) (hlt : u.1.1 < k) (c : Fin (k ^ 2)),
      π.symm (eEquiv.symm ⟨Sym2.map (fun w => vEquiv (Sum.inl (φ w))) (childEdge u hlt c).1,
        hφ_edge (childEdge u hlt c)⟩) <
      π.symm (eEquiv.symm ⟨Sym2.map (fun w => vEquiv (Sum.inl (φ w))) (parentEdge u hpos).1,
        hφ_edge (parentEdge u hpos)⟩)) :
    1 - (((k ^ 2) ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1) ≤
      ((Finset.univ.filter fun c : Sym2 (Fin n) → Bool =>
        k ≤ ((greedyAlg (Fin n) (n - 1) c).runOrientation
          eEquiv (Equiv.refl (Fin n)) π).maxLoad).card : ℝ) /
        (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) := by
  classical
  let ψ : TreeNode (k ^ 2) k → Fin n := fun u => vEquiv (Sum.inl (φ u))
  have hψ_inj : Function.Injective ψ := vEquiv.injective.comp (Sum.inl_injective.comp hφ_inj)
  let linOrd : LinearOrder (TreeNode (k ^ 2) k) := LinearOrder.lift' ψ hψ_inj
  let T' := completeTreeGraph (k ^ 2) k
  let E' := T'.edgeSet
  let mapEdge : E' → T.edgeSet := fun e => ⟨Sym2.map ψ e.1, hφ_edge e⟩
  have hmapEdge_inj : Function.Injective mapEdge := by
    intro e₁ e₂ hEq
    exact Subtype.ext (Sym2.map.injective hψ_inj (congrArg Subtype.val hEq))
  let m' := Fintype.card E'
  let timeOf : E' → Fin (n - 1) := fun e => π.symm (eEquiv.symm (mapEdge e))
  have htimeOf_inj : Function.Injective timeOf :=
    π.symm.injective.comp (eEquiv.symm.injective.comp hmapEdge_inj)
  let timeSet : Finset (Fin (n - 1)) := Finset.univ.image timeOf
  have htimeSet_card : timeSet.card = m' := by
    rw [Finset.card_image_of_injective _ htimeOf_inj, Finset.card_univ]
  let ordT : Fin m' ≃o timeSet := timeSet.orderIsoOfFin htimeSet_card
  let toTime : E' ≃ timeSet :=
    Equiv.ofBijective (fun e => ⟨timeOf e, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩)
      ⟨fun _ _ h => htimeOf_inj (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨e, rfl⟩⟩
  let π' : Fin m' ≃ E' := ordT.toEquiv.trans toTime.symm
  have hπ'_time : ∀ r : Fin m', timeOf (π' r) = (ordT r).1 := fun r =>
    congrArg Subtype.val (toTime.apply_symm_apply (ordT r))
  have hπ'_strict : StrictMono (fun r : Fin m' => timeOf (π' r)) := fun r₁ r₂ hlt => by
    dsimp only
    rw [hπ'_time r₁, hπ'_time r₂]
    exact ordT.strictMono hlt
  have hbt' : IsBottomToTopOrder π' := by
    intro u hpos hlt c
    have hlt_t : timeOf (childEdge u hlt c) < timeOf (parentEdge u hpos) := hφ_bt u hpos hlt c
    by_contra hge
    have hle := hπ'_strict.monotone (not_lt.mp hge)
    simp only [Equiv.apply_symm_apply] at hle
    exact not_lt.mpr hle hlt_t
  let S_full : List (Fin n × Fin n) :=
    List.ofFn fun t : Fin (n - 1) => sym2Ordered (eEquiv (π t)).1
  let S_sub : List (Fin n × Fin n) :=
    List.ofFn fun r : Fin m' => sym2Ordered (mapEdge (π' r)).1
  let S' : List (TreeNode (k ^ 2) k × TreeNode (k ^ 2) k) :=
    List.ofFn fun r : Fin m' => @sym2Ordered _ linOrd (π' r).1
  have hsublist : List.Sublist S_sub S_full := by
    have hfin : (List.finRange (n - 1)).filter (fun t => decide (t ∈ timeSet)) =
        List.ofFn (fun r : Fin m' => (ordT r).1) := by
      have hpw_fr : (List.finRange (n - 1)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp [Fin.lt_def, hij]
      have h1 : ((List.finRange (n - 1)).filter (fun t => decide (t ∈ timeSet))).Pairwise
          (· < ·) := hpw_fr.filter _
      have h2 : (List.ofFn (fun r : Fin m' => (ordT r).1)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_ofFn] at hi hj
        simp only [List.getElem_ofFn]
        exact ordT.strictMono (show (⟨i, hi⟩ : Fin m') < ⟨j, hj⟩ from hij)
      refine list_eq_of_mem_iff_of_pairwise_lt h1 h2 fun t => ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
      constructor
      · intro ht; exact ⟨ordT.symm ⟨t, ht⟩, by simp⟩
      · rintro ⟨r, rfl⟩; exact (ordT r).2
    have hS_sub_eq : S_sub =
        ((List.finRange (n - 1)).filter (fun t => decide (t ∈ timeSet))).map
          (fun t => sym2Ordered (eEquiv (π t)).1) := by
      rw [hfin, List.map_ofFn]
      dsimp only [S_sub]
      congr 1
      funext r
      simp [← hπ'_time r, timeOf]
    rw [hS_sub_eq]
    have hfull_eq : S_full =
        (List.finRange (n - 1)).map (fun t => sym2Ordered (eEquiv (π t)).1) := by
      dsimp only [S_full]
      rw [List.ofFn_eq_map]
    rw [hfull_eq]
    exact (List.filter_sublist).map _
  have hload_psi : ∀ (c : Sym2 (Fin n) → Bool),
      let c' : E' → Bool := fun e => c (Sym2.map ψ e.1)
      let extend' : Sym2 (TreeNode (k ^ 2) k) → Bool :=
        fun e => if he : e ∈ T'.edgeSet then c' ⟨e, he⟩ else false
      @greedyLoadList _ linOrd S' extend' (rootNode (k ^ 2) k) =
        greedyLoadList S_sub c (ψ (rootNode (k ^ 2) k)) := by
    intro c c' extend'
    have haux : ∀ (L : List E') (l' : TreeNode (k ^ 2) k → ℕ) (l : Fin n → ℕ),
        (∀ u, l' u = l (ψ u)) →
        ∀ u, @greedyLoadFrom _ linOrd l' (L.map fun e => @sym2Ordered _ linOrd e.1) extend' u =
          greedyLoadFrom l (L.map fun e => sym2Ordered (mapEdge e).1) c (ψ u) := by
      intro L
      induction L with
      | nil =>
        intro l' l hl u
        simp only [List.map_nil, greedyLoadFrom_nil]
        exact hl u
      | cons e L ih =>
        intro l' l hl u
        simp only [List.map_cons, greedyLoadFrom_cons]
        refine ih _ _ (fun w => ?_) u
        have hstep_ord : ∀ a b : TreeNode (k ^ 2) k,
            ψ (@min _ linOrd.toMin a b) = min (ψ a) (ψ b) ∧
            ψ (@max _ linOrd.toMax a b) = max (ψ a) (ψ b) := fun a b => by
          constructor
          · change ψ (if ψ a ≤ ψ b then a else b) = min (ψ a) (ψ b)
            split_ifs with h
            · exact (min_eq_left h).symm
            · exact (min_eq_right (le_of_not_ge h)).symm
          · change ψ (if ψ a ≤ ψ b then b else a) = max (ψ a) (ψ b)
            split_ifs with h
            · exact (max_eq_right h).symm
            · exact (max_eq_left (le_of_not_ge h)).symm
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : @sym2Ordered _ linOrd s(x, y) =
              (@min _ linOrd.toMin x y, @max _ linOrd.toMax x y) :=
            @sym2Ordered_pair _ linOrd x y
          have hmap_xy : sym2Ordered (mapEdge ⟨s(x, y), he⟩).1 =
              (min (ψ x) (ψ y), max (ψ x) (ψ y)) := by
            change sym2Ordered s(ψ x, ψ y) = _
            exact sym2Ordered_pair (ψ x) (ψ y)
          have htarg : ψ (@greedyTarget _ linOrd l' extend' (@min _ linOrd.toMin x y)
                (@max _ linOrd.toMax x y)) =
              greedyTarget l c (min (ψ x) (ψ y)) (max (ψ x) (ψ y)) := by
            rw [@greedyTarget_min_max _ linOrd, greedyTarget_min_max,
              @greedyTarget_eq _ linOrd, greedyTarget_eq]
            let a := @min _ linOrd.toMin x y
            let b := @max _ linOrd.toMax x y
            have ha : ψ a = min (ψ x) (ψ y) := (hstep_ord x y).1
            have hb : ψ b = max (ψ x) (ψ y) := (hstep_ord x y).2
            have hc_eq : extend' s(x, y) = c s(ψ x, ψ y) := by
              dsimp only [extend', c']
              rw [dite_eq_left he]
              rfl
            change ψ (if l' a < l' b then a else if l' b < l' a then b
                else if extend' s(x, y) then a else b) =
              if l (min (ψ x) (ψ y)) < l (max (ψ x) (ψ y)) then min (ψ x) (ψ y)
              else if l (max (ψ x) (ψ y)) < l (min (ψ x) (ψ y)) then max (ψ x) (ψ y)
              else if c s(ψ x, ψ y) then min (ψ x) (ψ y) else max (ψ x) (ψ y)
            rw [hl a, hl b, ha, hb, hc_eq]
            split_ifs <;> assumption
          rw [hxy, hmap_xy, @greedyStep_eq _ linOrd, greedyStep_eq]
          dsimp only
          by_cases hw : w = @greedyTarget _ linOrd l' extend'
              (@min _ linOrd.toMin x y) (@max _ linOrd.toMax x y)
          · subst hw
            rw [@Function.update_self _ _ linOrd.toDecidableEq, htarg, Function.update_self, hl]
            rw [htarg]
          · have hne : ψ w ≠ greedyTarget l c (min (ψ x) (ψ y)) (max (ψ x) (ψ y)) := by
              rw [← htarg]; exact fun h => hw (hψ_inj h)
            rw [@Function.update_of_ne _ _ linOrd.toDecidableEq _ _ hw _ _,
              Function.update_of_ne hne, hl]
    have hL : S' = (List.ofFn π').map (fun e => @sym2Ordered _ linOrd e.1) := by
      dsimp only [S']; rw [List.map_ofFn]; rfl
    have hL2 : S_sub = (List.ofFn π').map (fun e => sym2Ordered (mapEdge e).1) := by
      dsimp only [S_sub]; rw [List.map_ofFn]; rfl
    rw [@greedyLoadList_eq _ linOrd, greedyLoadList_eq, hL, hL2]
    exact haux (List.ofFn π') (fun _ => 0) (fun _ => 0) (fun _ => rfl) (rootNode (k ^ 2) k)
  have hraw := @greedy_badTree_alone_prob_ge_raw k m' (by omega) linOrd π' hbt'
  dsimp only at hraw
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hraw
  let fCoin : E' → Sym2 (Fin n) := fun e => (mapEdge e).1
  have hfCoin_inj : Function.Injective fCoin := fun e₁ e₂ hEq =>
    hmapEdge_inj (Subtype.ext hEq)
  have hproj := card_filter_proj_eq (β := Bool) fCoin hfCoin_inj
    (fun c' : E' → Bool => k ≤ @greedyLoadList _ linOrd S'
      (fun e => if he : e ∈ T'.edgeSet then c' ⟨e, he⟩ else false) (rootNode (k ^ 2) k))
  have hsub_coins : (Finset.univ.filter fun c : Sym2 (Fin n) → Bool =>
        k ≤ @greedyLoadList _ linOrd S'
          (fun e => if he : e ∈ T'.edgeSet then (c ∘ fCoin) ⟨e, he⟩ else false)
          (rootNode (k ^ 2) k)) ⊆
      (Finset.univ.filter fun c : Sym2 (Fin n) → Bool =>
        k ≤ ((greedyAlg (Fin n) (n - 1) c).runOrientation
          eEquiv (Equiv.refl (Fin n)) π).maxLoad) := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
    have h1 := (Finset.mem_filter.mp hc).2
    have hfun : (fun e => if he : e ∈ T'.edgeSet then (c ∘ fCoin) ⟨e, he⟩ else false) =
        (fun e => if he : e ∈ T'.edgeSet then c (Sym2.map ψ e) else false) := by
      funext e
      by_cases he : e ∈ T'.edgeSet
      · simp only [he, ↓reduceDIte, Function.comp_apply, fCoin, mapEdge]
      · simp only [he, ↓reduceDIte]
    rw [hfun] at h1
    have h1' : k ≤ greedyLoadList S_sub c (ψ (rootNode (k ^ 2) k)) := by
      rw [← hload_psi c]; exact h1
    have h2 : greedyLoadList S_sub c (ψ (rootNode (k ^ 2) k)) ≤
        greedyLoadList (List.ofFn fun t : Fin (n - 1) => sym2Ordered (eEquiv (π t)).1)
          c (ψ (rootNode (k ^ 2) k)) :=
      greedyLoadList_mono_sublist hsublist c (ψ (rootNode (k ^ 2) k))
    have h3 := greedyAlg_inDegree_eq eEquiv π c (ψ (rootNode (k ^ 2) k))
    have h4 := ((greedyAlg (Fin n) (n - 1) c).runOrientation
      eEquiv (Equiv.refl (Fin n)) π).inDegree_le_maxLoad (ψ (rootNode (k ^ 2) k))
    omega
  have htot_pos : (0 : ℝ) < (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Sym2 (Fin n) → Bool))
  have he'_pos : (0 : ℝ) < (Fintype.card (E' → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := E' → Bool))
  have hproj_r : ((Finset.univ.filter fun c : Sym2 (Fin n) → Bool =>
        k ≤ @greedyLoadList _ linOrd S'
          (fun e => if he : e ∈ T'.edgeSet then (c ∘ fCoin) ⟨e, he⟩ else false)
          (rootNode (k ^ 2) k)).card : ℝ) / (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) =
      ((Finset.univ.filter fun c' : E' → Bool =>
        k ≤ @greedyLoadList _ linOrd S'
          (fun e => if he : e ∈ T'.edgeSet then c' ⟨e, he⟩ else false)
          (rootNode (k ^ 2) k)).card : ℝ) / (Fintype.card (E' → Bool) : ℝ) := by
    rw [div_eq_div_iff htot_pos.ne' he'_pos.ne']
    exact_mod_cast hproj
  have hmono_div : ((Finset.univ.filter fun c : Sym2 (Fin n) → Bool =>
        k ≤ @greedyLoadList _ linOrd S'
          (fun e => if he : e ∈ T'.edgeSet then (c ∘ fCoin) ⟨e, he⟩ else false)
          (rootNode (k ^ 2) k)).card : ℝ) / (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) ≤
      ((Finset.univ.filter fun c : Sym2 (Fin n) → Bool =>
        k ≤ ((greedyAlg (Fin n) (n - 1) c).runOrientation
          eEquiv (Equiv.refl (Fin n)) π).maxLoad).card : ℝ) /
        (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_coins) htot_pos.le
  have hraw' : 1 - (((k ^ 2) ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1) ≤
      ((Finset.univ.filter fun c' : E' → Bool =>
        k ≤ @greedyLoadList _ linOrd S'
          (fun e => if he : e ∈ T'.edgeSet then c' ⟨e, he⟩ else false)
          (rootNode (k ^ 2) k)).card : ℝ) / (Fintype.card (E' → Bool) : ℝ) := by
    refine hraw.trans_eq ?_
    congr 1
    congr 1
    refine congrArg Finset.card ?_
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfn : (fun e =>
          let _ := Classical.dec (e ∈ (completeTreeGraph (k ^ 2) k).edgeSet)
          if he : e ∈ (completeTreeGraph (k ^ 2) k).edgeSet then c' ⟨e, he⟩ else false) =
        (fun e => if he : e ∈ T'.edgeSet then c' ⟨e, he⟩ else false) := by
      funext e
      by_cases he : e ∈ T'.edgeSet <;> simp [T', he]
    rw [hfn]
  exact (hraw'.trans_eq hproj_r.symm).trans hmono_div

/-- Helper: lifting a bucket-event subset through `lexPerm` to an arrival-order count bound. -/
private theorem card_filter_le_of_lexPerm_subset {k m : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (eEquiv : Fin m ≃ E) (Q : (E → Fin k) → Prop) [DecidablePred Q]
    (P : (Fin m ≃ E) → Prop) [DecidablePred P]
    (himp : ∀ (b : E → Fin k) (τ : Equiv.Perm E), Q b → P (lexPerm eEquiv b τ)) :
    (Finset.univ.filter Q).card * Fintype.card (Equiv.Perm E) ≤
      Fintype.card (E → Fin k) * (Finset.univ.filter P).card := by
  have hsub : (Finset.univ.filter Q) ×ˢ (Finset.univ : Finset (Equiv.Perm E)) ⊆
      Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E => P (lexPerm eEquiv p.1 p.2) := by
    intro ⟨b, τ⟩ hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, himp b τ (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩
  have hnat := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_univ, card_filter_lexPerm eEquiv P] at hnat
  exact hnat

/-- **Theorem 2** (`main.tex:450-452`):
there exists a universal constant `C > 0` (namely `C = 1 / 5`) and threshold `N₀` such that for
every `n ≥ N₀`, there exists an `n`-node tree `T` on `Fin n` where under uniformly random edge
arrivals and uniform fair tie-breaking coins, `Greedy` outputs an orientation with maximum load at
least `C * log n / log log n` with probability at least `1 - 1 / n`. -/
theorem exists_tree_greedy_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (T : SimpleGraph (Fin n)) (_ : Fintype T.edgeSet)
        (eEquiv : Fin (n - 1) ≃ T.edgeSet),
        T.IsTree ∧
        1 - 1 / (n : ℝ) ≤
          (Nat.card {p : Equiv.Perm (Fin (n - 1)) × (Sym2 (Fin n) → Bool) //
            C * (Real.log n / Real.log (Real.log n)) ≤
              (((greedyAlg (Fin n) (n - 1) p.2).runOrientation
                eEquiv (Equiv.refl (Fin n)) p.1).maxLoad : ℝ)} : ℝ) /
            (Fintype.card (Equiv.Perm (Fin (n - 1)) × (Sym2 (Fin n) → Bool)) : ℝ) := by
  classical
  refine ⟨1 / 5, by norm_num, Fintype.card (TreeNode (32 ^ 4) 32), fun n hn => ?_⟩
  obtain ⟨k, hk32, hlo, hhi⟩ := exists_tree_level_for_size hn
  let pad : ℕ := n - Fintype.card (TreeNode (k ^ 4) k)
  have hcard_eq : Fintype.card (TreeNode (k ^ 4) k ⊕ Fin pad) = Fintype.card (Fin n) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  let vEquiv : TreeNode (k ^ 4) k ⊕ Fin pad ≃ Fin n := Fintype.equivOfCardEq hcard_eq
  let T : SimpleGraph (Fin n) := (paddedCompleteTree (k ^ 4) k pad).map vEquiv.toEmbedding
  let hT_iso : paddedCompleteTree (k ^ 4) k pad ≃g T :=
    SimpleGraph.Iso.map vEquiv (paddedCompleteTree (k ^ 4) k pad)
  have hT_tree : T.IsTree := by
    have hPT := isTree_paddedCompleteTree (k ^ 4) k pad
    rw [SimpleGraph.isTree_iff_connected_and_card] at hPT ⊢
    constructor
    · exact
        { preconnected := fun u v => by
            obtain ⟨w⟩ := hPT.1.preconnected (hT_iso.symm u) (hT_iso.symm v)
            have hw : T.Reachable (hT_iso (hT_iso.symm u)) (hT_iso (hT_iso.symm v)) :=
              (w.map hT_iso.toHom).reachable
            rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hw
          nonempty := ⟨hT_iso (Sum.inl (rootNode (k ^ 4) k))⟩ }
    · have hE := Nat.card_congr hT_iso.mapEdgeSet
      have hV := Nat.card_congr hT_iso.toEquiv
      omega
  have hcard_edges : Fintype.card T.edgeSet = n - 1 := by
    have htc := (SimpleGraph.isTree_iff_connected_and_card.mp hT_tree).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at htc
    omega
  let eEquiv : Fin (n - 1) ≃ T.edgeSet :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_edges])
  refine ⟨T, inferInstance, eEquiv, hT_tree, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let Ehost := (completeTreeGraph (k ^ 4) k).edgeSet
  let hostEdge : Ehost → T.edgeSet := fun e =>
    ⟨Sym2.map (fun u => vEquiv (Sum.inl u)) e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        change T.Adj (vEquiv (Sum.inl x)) (vEquiv (Sum.inl y))
        exact (RelIso.map_rel_iff hT_iso).mpr (paddedCompleteTree_adj_inl he)⟩
  have hhostEdge_inj : Function.Injective hostEdge := fun e₁ e₂ hEq =>
    Subtype.ext (Sym2.map.injective (vEquiv.injective.comp Sum.inl_injective)
      (congrArg Subtype.val hEq))
  let GoodPerm (π : Equiv.Perm (Fin (n - 1))) : Prop :=
    ∃ (φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k)
      (hinj : Function.Injective φ)
      (hedge : ∀ e : (completeTreeGraph (k ^ 2) k).edgeSet,
        Sym2.map (fun u => vEquiv (Sum.inl (φ u))) e.1 ∈ T.edgeSet),
      ∀ (u : TreeNode (k ^ 2) k) (hpos : 0 < u.1.1) (hlt : u.1.1 < k) (c : Fin (k ^ 2)),
        π.symm (eEquiv.symm ⟨Sym2.map (fun w => vEquiv (Sum.inl (φ w))) (childEdge u hlt c).1,
          hedge (childEdge u hlt c)⟩) <
        π.symm (eEquiv.symm ⟨Sym2.map (fun w => vEquiv (Sum.inl (φ w))) (parentEdge u hpos).1,
          hedge (parentEdge u hpos)⟩)
  have hgoodPerm_prob :
      1 - 2 * (k : ℝ) ^ (2 * k) / Real.exp ((k : ℝ) ^ 3 / 8) ≤
        ((Finset.univ.filter GoodPerm).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ) := by
    let P_ord (σ : Fin (n - 1) ≃ T.edgeSet) : Prop := GoodPerm (σ.trans eEquiv.symm)
    have hbij_perm : (Finset.univ.filter GoodPerm).card = (Finset.univ.filter P_ord).card := by
      refine Finset.card_bij (fun π _ => π.trans eEquiv) ?_ ?_ ?_
      · intro π hπ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [P_ord]
        have heq : (π.trans eEquiv).trans eEquiv.symm = π := by ext t; simp
        rw [heq]
        exact (Finset.mem_filter.mp hπ).2
      · intro π₁ _ π₂ _ hEq
        ext t
        exact congrArg Fin.val (eEquiv.injective (Equiv.congr_fun hEq t))
      · intro σ hσ
        refine ⟨σ.trans eEquiv.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hσ).2⟩, ?_⟩
        ext t; simp
    have hnat_lex : (Finset.univ.filter fun b : T.edgeSet → Fin k =>
          ∃ φ, IsBadSubtree k (b ∘ hostEdge) φ).card * Fintype.card (Equiv.Perm T.edgeSet) ≤
        Fintype.card (T.edgeSet → Fin k) * (Finset.univ.filter P_ord).card := by
      refine card_filter_le_of_lexPerm_subset eEquiv
        (fun b : T.edgeSet → Fin k => ∃ φ, IsBadSubtree k (b ∘ hostEdge) φ) P_ord ?_
      intro b τ ⟨φ, hφ⟩
      have hφ_adj : ∀ {x y : TreeNode (k ^ 2) k},
          (completeTreeGraph (k ^ 2) k).Adj x y →
            (completeTreeGraph (k ^ 4) k).Adj (φ x) (φ y) := by
        intro x y hadj
        rw [completeTreeGraph_adj_iff] at hadj ⊢
        rcases hadj with ⟨hx, c, rfl⟩ | ⟨hy, c, rfl⟩
        · obtain ⟨f, hf⟩ := hφ.2.2 x hx
          obtain ⟨hφx, hch, _⟩ := hf c
          exact Or.inl ⟨hφx, f c, hch.symm⟩
        · obtain ⟨f, hf⟩ := hφ.2.2 y hy
          obtain ⟨hφy, hch, _⟩ := hf c
          exact Or.inr ⟨hφy, f c, hch.symm⟩
      have hedge : ∀ e : (completeTreeGraph (k ^ 2) k).edgeSet,
          Sym2.map (fun u => vEquiv (Sum.inl (φ u))) e.1 ∈ T.edgeSet := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          exact (hostEdge ⟨s(φ x, φ y), hφ_adj he⟩).2
      refine ⟨φ, hφ.injective, hedge, ?_⟩
      intro u hpos hlt c
      obtain ⟨fu, hfu⟩ := hφ.2.2 u hlt
      obtain ⟨hφu, hch_u, hb_u⟩ := hfu c
      let p := parentNode u hpos
      have hp_lt : p.1.1 < k := by rw [parentNode_depth]; omega
      obtain ⟨fp, hfp⟩ := hφ.2.2 p hp_lt
      obtain ⟨hφp, hch_p, hb_p⟩ := hfp (childIndex u hpos)
      rw [childNode_parentNode] at hch_p
      let e1 : T.edgeSet := ⟨Sym2.map (fun w => vEquiv (Sum.inl (φ w))) (childEdge u hlt c).1,
        hedge (childEdge u hlt c)⟩
      let e2 : T.edgeSet := ⟨Sym2.map (fun w => vEquiv (Sum.inl (φ w))) (parentEdge u hpos).1,
        hedge (parentEdge u hpos)⟩
      have he1_eq : e1 = hostEdge (childEdge (φ u) hφu (fu c)) := by
        refine Subtype.ext ?_
        dsimp only [e1, hostEdge]
        rw [childEdge_val, childEdge_val]
        change s(vEquiv (Sum.inl (φ u)), vEquiv (Sum.inl (φ (childNode u hlt c)))) =
          s(vEquiv (Sum.inl (φ u)), vEquiv (Sum.inl (childNode (φ u) hφu (fu c))))
        rw [hch_u]
      have he2_eq : e2 = hostEdge (childEdge (φ p) hφp (fp (childIndex u hpos))) := by
        refine Subtype.ext ?_
        dsimp only [e2, hostEdge]
        rw [parentEdge_val, childEdge_val]
        change s(vEquiv (Sum.inl (φ p)), vEquiv (Sum.inl (φ u))) =
          s(vEquiv (Sum.inl (φ p)), vEquiv (Sum.inl (childNode (φ p) hφp (fp (childIndex u hpos)))))
        rw [hch_p]
      have hblt : b e1 < b e2 := by
        rw [he1_eq, he2_eq]
        change (b ∘ hostEdge) _ < (b ∘ hostEdge) _
        rw [hb_u, hb_p]
        have hp_d : p.1.1 = u.1.1 - 1 := parentNode_depth u hpos
        simp only [Fin.lt_def, targetBucket_val, hφ.2.1]
        omega
      have hlt_lex := lexPerm_symm_lt_of_bucket_lt eEquiv b τ hblt
      simpa only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using hlt_lex
    have hproj_b := card_filter_proj_eq (β := Fin k) hostEdge hhostEdge_inj
      (fun b0 : Ehost → Fin k => ∃ φ, IsBadSubtree k b0 φ)
    have hsub_bad : 1 - 2 * (k : ℝ) ^ (2 * k) / Real.exp ((k : ℝ) ^ 3 / 8) ≤
        ((Finset.univ.filter fun b0 : Ehost → Fin k =>
          ∃ φ, IsBadSubtree k b0 φ).card : ℝ) /
          (Fintype.card (Ehost → Fin k) : ℝ) := by
      have h0 := prob_exists_badSubtree_ge (by omega : 1 ≤ k)
      have hcard_num : Nat.card {b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k //
            ∃ φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k, IsBadSubtree k b φ} =
          (Finset.univ.filter fun b0 : Ehost → Fin k => ∃ φ, IsBadSubtree k b0 φ).card := by
        let _ : Fintype {b : Ehost → Fin k // ∃ φ, IsBadSubtree k b φ} :=
          @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) inferInstance
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcard_den : Nat.card ((completeTreeGraph (k ^ 4) k).edgeSet → Fin k) =
          Fintype.card (Ehost → Fin k) := Nat.card_eq_fintype_card
      rwa [hcard_num, hcard_den] at h0
    have hne_k : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have hcard_T : (0 : ℝ) < (Fintype.card (T.edgeSet → Fin k) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := T.edgeSet → Fin k))
    have hcard_H : (0 : ℝ) < (Fintype.card (Ehost → Fin k) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := Ehost → Fin k))
    have hcard_P : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin (n - 1))))
    have hcard_PE : Fintype.card (Equiv.Perm T.edgeSet) =
        Fintype.card (Equiv.Perm (Fin (n - 1))) :=
      Fintype.card_congr (Equiv.permCongr eEquiv).symm
    have h1 : ((Finset.univ.filter fun b : T.edgeSet → Fin k =>
          ∃ φ, IsBadSubtree k (b ∘ hostEdge) φ).card : ℝ) *
        (Fintype.card (Equiv.Perm T.edgeSet) : ℝ) ≤
        (Fintype.card (T.edgeSet → Fin k) : ℝ) * ((Finset.univ.filter GoodPerm).card : ℝ) := by
      rw [hbij_perm]
      exact_mod_cast hnat_lex
    rw [hcard_PE] at h1
    have h2 : ((Finset.univ.filter fun b : T.edgeSet → Fin k =>
          ∃ φ, IsBadSubtree k (b ∘ hostEdge) φ).card : ℝ) /
        (Fintype.card (T.edgeSet → Fin k) : ℝ) ≤
        ((Finset.univ.filter GoodPerm).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ) := by
      rw [div_le_div_iff₀ hcard_T hcard_P, mul_comm ((Finset.univ.filter GoodPerm).card : ℝ)]
      exact h1
    have h3 : ((Finset.univ.filter fun b0 : Ehost → Fin k => ∃ φ, IsBadSubtree k b0 φ).card : ℝ) /
        (Fintype.card (Ehost → Fin k) : ℝ) =
        ((Finset.univ.filter fun b : T.edgeSet → Fin k =>
          ∃ φ, IsBadSubtree k (b ∘ hostEdge) φ).card : ℝ) /
        (Fintype.card (T.edgeSet → Fin k) : ℝ) := by
      rw [div_eq_div_iff hcard_H.ne' hcard_T.ne']
      exact_mod_cast hproj_b.symm
    exact (hsub_bad.trans_eq h3).trans h2
  have hthresh : (1 / 5 : ℝ) * (Real.log n / Real.log (Real.log n)) ≤ (k : ℝ) :=
    fifth_log_div_log_log_le hk32 hlo hhi
  have hpair_ge :
      ((Finset.univ.filter GoodPerm).card : ℝ) *
          ((1 - (((k ^ 2) ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1)) *
            (Fintype.card (Sym2 (Fin n) → Bool) : ℝ)) ≤
        ((Finset.univ.filter fun p : Equiv.Perm (Fin (n - 1)) × (Sym2 (Fin n) → Bool) =>
          (1 / 5 : ℝ) * (Real.log n / Real.log (Real.log n)) ≤
            (((greedyAlg (Fin n) (n - 1) p.2).runOrientation
              eEquiv (Equiv.refl (Fin n)) p.1).maxLoad : ℝ)).card : ℝ) := by
    have hfib_le : ∑ π ∈ Finset.univ.filter GoodPerm,
          ((Finset.univ.filter fun c : Sym2 (Fin n) → Bool =>
            k ≤ ((greedyAlg (Fin n) (n - 1) c).runOrientation
              eEquiv (Equiv.refl (Fin n)) π).maxLoad).card : ℝ) ≤
        ((Finset.univ.filter fun p : Equiv.Perm (Fin (n - 1)) × (Sym2 (Fin n) → Bool) =>
          (1 / 5 : ℝ) * (Real.log n / Real.log (Real.log n)) ≤
            (((greedyAlg (Fin n) (n - 1) p.2).runOrientation
              eEquiv (Equiv.refl (Fin n)) p.1).maxLoad : ℝ)).card : ℝ) := by
      have hnat : ∑ π ∈ Finset.univ.filter GoodPerm,
            (Finset.univ.filter fun c : Sym2 (Fin n) → Bool =>
              k ≤ ((greedyAlg (Fin n) (n - 1) c).runOrientation
                eEquiv (Equiv.refl (Fin n)) π).maxLoad).card ≤
          (Finset.univ.filter fun p : Equiv.Perm (Fin (n - 1)) × (Sym2 (Fin n) → Bool) =>
            (1 / 5 : ℝ) * (Real.log n / Real.log (Real.log n)) ≤
              (((greedyAlg (Fin n) (n - 1) p.2).runOrientation
                eEquiv (Equiv.refl (Fin n)) p.1).maxLoad : ℝ)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2)) ?_ ?_
        · intro ⟨π, c⟩ hx
          have hc := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact hthresh.trans (by exact_mod_cast hc)
        · intro ⟨_, _⟩ _ ⟨_, _⟩ _ hEq
          simp only [Prod.mk.injEq] at hEq
          exact Sigma.ext hEq.1 (heq_of_eq hEq.2)
      exact_mod_cast hnat
    have hcoins_pos : (0 : ℝ) < (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := Sym2 (Fin n) → Bool))
    have heach : ∀ π ∈ Finset.univ.filter GoodPerm,
        (1 - (((k ^ 2) ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1)) *
          (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) ≤
        ((Finset.univ.filter fun c : Sym2 (Fin n) → Bool =>
          k ≤ ((greedyAlg (Fin n) (n - 1) c).runOrientation
            eEquiv (Equiv.refl (Fin n)) π).maxLoad).card : ℝ) := by
      intro π hπ
      obtain ⟨φ, hinj, hedge, hbt⟩ := (Finset.mem_filter.mp hπ).2
      have hb := greedy_coins_prob_given_badSubtree hk32 vEquiv T eEquiv π φ hinj hedge hbt
      exact (le_div_iff₀ hcoins_pos).mp hb
    calc _ = ∑ _π ∈ Finset.univ.filter GoodPerm,
            (1 - (((k ^ 2) ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1)) *
              (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := (Finset.sum_le_sum heach).trans hfib_le
  obtain ⟨hα_le, hβ_le⟩ := fail_terms_le_half_inv_next hk32
  have hk4_ge2 : 2 ≤ k ^ 4 := (by omega : 2 ≤ k).trans (Nat.le_self_pow (by norm_num) k)
  have hk1_4_ge2 : 2 ≤ (k + 1) ^ 4 :=
    (by omega : 2 ≤ k + 1).trans (Nat.le_self_pow (by norm_num) _)
  have hn_le_next : (n : ℝ) ≤ 2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))) := by
    have hb := (card_treeNode_bounds (d := (k + 1) ^ 4) (k := k + 1) hk1_4_ge2).2
    have h1 : n ≤ 2 * ((k + 1) ^ 4) ^ (k + 1) := hhi.le.trans hb
    rw [← pow_mul] at h1
    exact_mod_cast h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 := (card_treeNode_bounds (d := k ^ 4) (k := k) hk4_ge2).1
    have : 0 < n := lt_of_lt_of_le (by positivity) (h1.trans hlo)
    exact_mod_cast this
  have hinv_le : 1 / (2 * (2 * (((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1))))) ≤ 1 / (2 * (n : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  let α : ℝ := 2 * (k : ℝ) ^ (2 * k) / Real.exp ((k : ℝ) ^ 3 / 8)
  let β : ℝ := (((k ^ 2) ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k ^ 2 - k + 1)
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  have hα_half : α ≤ 1 / (2 * (n : ℝ)) := hα_le.trans hinv_le
  have hβ_half : β ≤ 1 / (2 * (n : ℝ)) := hβ_le.trans hinv_le
  have h1_sub_β_nn : 0 ≤ 1 - β := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := by
        have h1 := (card_treeNode_bounds (d := k ^ 4) (k := k) hk4_ge2).1
        exact (Nat.one_le_pow _ _ (by positivity)).trans (h1.trans hlo)
      exact_mod_cast this
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hprod_ge : 1 - 1 / (n : ℝ) ≤ (1 - α) * (1 - β) := by
    have hαβ : α + β ≤ 1 / (n : ℝ) := by
      have : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      linarith
    calc 1 - 1 / (n : ℝ) ≤ 1 - (α + β) := by linarith
      _ ≤ 1 - (α + β) + α * β := le_add_of_nonneg_right (mul_nonneg hα_nn hβ_nn)
      _ = (1 - α) * (1 - β) := by ring
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin (n - 1))))
  have hC_pos : (0 : ℝ) < (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Sym2 (Fin n) → Bool))
  rw [Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (mul_pos hP_pos hC_pos)]
  have hgp := (le_div_iff₀ hP_pos).mp hgoodPerm_prob
  calc (1 - 1 / (n : ℝ)) * ((Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ) *
          (Fintype.card (Sym2 (Fin n) → Bool) : ℝ))
      ≤ ((1 - α) * (1 - β)) * ((Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ) *
          (Fintype.card (Sym2 (Fin n) → Bool) : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod_ge (mul_pos hP_pos hC_pos).le
    _ = ((1 - α) * (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ)) *
          ((1 - β) * (Fintype.card (Sym2 (Fin n) → Bool) : ℝ)) := by ring
    _ ≤ ((Finset.univ.filter GoodPerm).card : ℝ) *
          ((1 - β) * (Fintype.card (Sym2 (Fin n) → Bool) : ℝ)) :=
        mul_le_mul_of_nonneg_right hgp (mul_nonneg h1_sub_β_nn hC_pos.le)
    _ ≤ _ := hpair_ge

end Papers.arxiv_2405_07949
