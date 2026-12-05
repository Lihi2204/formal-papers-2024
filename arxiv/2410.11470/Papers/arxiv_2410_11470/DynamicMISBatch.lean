module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2410_11470.DynamicMISExec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Batch Execution and Expected Work of Dynamic MIS (`lem:soheil`, Part 3)

This module lifts the single-vertex executable `stepMISDelete` and `stepMISInsert` guarantees from
`DynamicMISExec.lean` to sequential batch updates (`batchMISExec`) moving an active vertex set
from `A` to `B` along duplicate-free deletion and insertion lists, proving invariant preservation
and expected operational work at most `6 * (n + 1) * |A ∆ B|`.

## Main definitions

* `Papers.arxiv_2410_11470.batchMISExec`: sequential batch deletion + insertion execution on
  `MISState`.

## Main results

* `avgPerm_batchMISExec_spec`: batch update from `A` to `B` preserves `MISState.Valid` and incurs
  expected work at most `6 * (n + 1) * |A ∆ B|`.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped symmDiff

variable {V : Type*} [DecidableEq V]

/-- Sequential execution of deleting a deterministic list `dlist` of vertices and then inserting
a deterministic list `ilist` of vertices from `st0`, tracking the target priority order `π` on the
ground universe and accumulating the exact operational work count. -/
def batchMISExec (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : List V) (st0 : MISState V) (dlist ilist : List V) : MISState V × ℕ :=
  let (stMid, delWork) := dlist.foldl (fun (acc : MISState V × ℕ) v =>
    let res := stepMISDelete G acc.1 v
    (res.1, acc.2 + res.2)) (st0, 0)
  ilist.foldl (fun (acc : MISState V × ℕ) v =>
    let curSet := insert v acc.1.order.toFinset
    let targetOrd := π.filter fun z => decide (z ∈ curSet)
    let pos := (targetOrd.takeWhile (· != v)).length
    let res := stepMISInsert G acc.1 v pos
    (res.1, acc.2 + res.2)) (stMid, delWork)

private theorem avgPerm_foldl_delete_work (G : SimpleGraph V) [DecidableRel G.Adj]
    {U A : Finset V} (hAU : A ⊆ U) (D : Finset V) (hDA : D ⊆ A) :
    ∀ (dlist : List V), dlist.Nodup → dlist.toFinset = D →
      (∀ π ∈ permsFinset U,
        let res := dlist.foldl (fun (acc : MISState V × ℕ) v =>
          let r := stepMISDelete G acc.1 v
          (r.1, acc.2 + r.2)) (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)
        res.1.Valid G ∧ res.1.order = π.filter fun z => decide (z ∈ A \ D)) ∧
      avgPerm U (fun π =>
        ((dlist.foldl (fun (acc : MISState V × ℕ) v =>
          let r := stepMISDelete G acc.1 v
          (r.1, acc.2 + r.2)) (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)).2 : ℝ))
        ≤ 6 * ((A.card : ℝ) + 1) * (D.card : ℝ) := by
  intro dlist
  induction dlist using List.reverseRecOn generalizing D with
  | nil =>
    intro _ hD
    have hDe : D = ∅ := by simpa using hD.symm
    subst hDe
    refine ⟨fun π hπ => ?_, ?_⟩
    · have hnd := ((mem_permsFinset_iff U π).1 hπ).1
      refine ⟨mkMISState_valid G (hnd.filter _), ?_⟩
      simp [mkMISState_order]
    · simp [avgPerm_const]
  | append_singleton init v ih =>
    intro hnd hD
    have hvnot : v ∉ init := fun hm => (List.nodup_append.1 hnd).2.2 v hm v List.mem_cons_self rfl
    have hnd_init : init.Nodup := (List.nodup_append.1 hnd).1
    let D' : Finset V := init.toFinset
    have hD_eq : D = insert v D' := by rw [← hD]; ext x; simp [D']
    have hvnotD' : v ∉ D' := by simpa [D'] using hvnot
    have hD'A : D' ⊆ A := fun x hx => hDA (hD_eq ▸ Finset.mem_insert_of_mem hx)
    have hvA : v ∈ A := hDA (hD_eq ▸ Finset.mem_insert_self v D')
    have hvAD' : v ∈ A \ D' := Finset.mem_sdiff.2 ⟨hvA, hvnotD'⟩
    have hAD'U : A \ D' ⊆ U := Finset.sdiff_subset.trans hAU
    obtain ⟨hinv_init, hwork_init⟩ := ih D' hD'A hnd_init rfl
    have hfilt_eq : ∀ π : List V,
        (π.filter fun z => decide (z ∈ A \ D')).filter (fun z => decide (z ≠ v)) =
          π.filter fun z => decide (z ∈ A \ D) := by
      intro π
      rw [List.filter_filter]
      congr 1; funext z
      by_cases hzA : z ∈ A <;> by_cases hzD' : z ∈ D' <;> by_cases hzv : z = v <;>
        simp [hD_eq, hzA, hzD', hzv]
    have hstep_spec : ∀ π ∈ permsFinset U,
        let r0 := init.foldl (fun (acc : MISState V × ℕ) w =>
          let r := stepMISDelete G acc.1 w
          (r.1, acc.2 + r.2)) (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)
        let r1 := stepMISDelete G r0.1 v
        r1.1.Valid G ∧ r1.1.order = π.filter (fun z => decide (z ∈ A \ D)) ∧
        r1.2 ≤ 3 * (A.card + 1) *
          (1 + (lexMIS G (π.filter fun z => decide (z ∈ A \ D')) ∆
            lexMIS G ((π.filter fun z => decide (z ∈ A \ D')).filter
              fun z => decide (z ≠ v))).card) := by
      intro π hπ
      obtain ⟨hv0, hord0⟩ := hinv_init π hπ
      have hfinU := ((mem_permsFinset_iff U π).1 hπ).2
      set r0 := init.foldl (fun (acc : MISState V × ℕ) w =>
        let r := stepMISDelete G acc.1 w
        (r.1, acc.2 + r.2)) (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)
      have hv_ord0 : v ∈ r0.1.order := by
        rw [hord0, List.mem_filter]
        exact ⟨List.mem_toFinset.1 (hfinU.symm ▸ hAD'U hvAD'), decide_eq_true hvAD'⟩
      have hs := stepMISDelete_spec G r0.1 hv0 hv_ord0
      have hlen_le : r0.1.order.length ≤ A.card := by
        have hsubf : r0.1.order.toFinset ⊆ A := by
          intro z hz
          rw [hord0, List.mem_toFinset, List.mem_filter] at hz
          exact (Finset.mem_sdiff.1 (of_decide_eq_true hz.2)).1
        rw [← List.toFinset_card_of_nodup hv0.nodup]
        exact Finset.card_le_card hsubf
      have hmis0 : r0.1.mis = lexMIS G (π.filter fun z => decide (z ∈ A \ D')) := by
        rw [hv0.mis_eq, hord0]
      have hmis1 : (stepMISDelete G r0.1 v).1.mis =
          lexMIS G ((π.filter fun z => decide (z ∈ A \ D')).filter fun z => decide (z ≠ v)) := by
        rw [hs.1.mis_eq, hs.2.1, hord0]
      refine ⟨hs.1, hs.2.1.trans (by rw [hord0]; exact hfilt_eq π), ?_⟩
      rw [← hmis0, ← hmis1]
      exact hs.2.2.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hlen_le 1)))
    refine ⟨fun π hπ => ?_, ?_⟩
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨(hstep_spec π hπ).1, (hstep_spec π hπ).2.1⟩
    · have hrec_last :
          avgPerm U (fun π =>
            ((lexMIS G (π.filter fun z => decide (z ∈ A \ D')) ∆
              lexMIS G ((π.filter fun z => decide (z ∈ A \ D')).filter
                fun z => decide (z ≠ v))).card : ℝ)) ≤ 1 := by
        rw [avgPerm_filter_subset hAD'U (fun l =>
          ((lexMIS G l ∆ lexMIS G (l.filter fun z => decide (z ≠ v))).card : ℝ))]
        exact avgPerm_lexMIS_delete_recourse_le_one G (A \ D') hvAD'
      have hstep_avg :
          avgPerm U (fun π =>
            (((stepMISDelete G (init.foldl (fun (acc : MISState V × ℕ) w =>
              let r := stepMISDelete G acc.1 w
              (r.1, acc.2 + r.2))
              (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)).1 v).2 : ℝ))) ≤
            6 * ((A.card : ℝ) + 1) := by
        calc avgPerm U (fun π =>
                (((stepMISDelete G (init.foldl (fun (acc : MISState V × ℕ) w =>
                  let r := stepMISDelete G acc.1 w
                  (r.1, acc.2 + r.2))
                  (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)).1 v).2 : ℝ)))
            ≤ avgPerm U (fun π =>
                3 * ((A.card : ℝ) + 1) *
                  (1 + ((lexMIS G (π.filter fun z => decide (z ∈ A \ D')) ∆
                    lexMIS G ((π.filter fun z => decide (z ∈ A \ D')).filter
                      fun z => decide (z ≠ v))).card : ℝ))) := by
              refine avgPerm_mono fun π hπ => ?_
              dsimp only
              exact_mod_cast (hstep_spec π hπ).2.2
          _ = 3 * ((A.card : ℝ) + 1) *
                (1 + avgPerm U (fun π =>
                  ((lexMIS G (π.filter fun z => decide (z ∈ A \ D')) ∆
                    lexMIS G ((π.filter fun z => decide (z ∈ A \ D')).filter
                      fun z => decide (z ≠ v))).card : ℝ))) := by
              rw [avgPerm_const_mul, avgPerm_add, avgPerm_const]
          _ ≤ 3 * ((A.card : ℝ) + 1) * (1 + 1) := by
              have hpos : (0 : ℝ) ≤ 3 * ((A.card : ℝ) + 1) := by positivity
              nlinarith
          _ = 6 * ((A.card : ℝ) + 1) := by ring
      have hsplit_avg :
          avgPerm U (fun π =>
            (((init ++ [v]).foldl (fun (acc : MISState V × ℕ) w =>
              let r := stepMISDelete G acc.1 w
              (r.1, acc.2 + r.2))
              (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)).2 : ℝ)) =
          avgPerm U (fun π =>
            ((init.foldl (fun (acc : MISState V × ℕ) w =>
              let r := stepMISDelete G acc.1 w
              (r.1, acc.2 + r.2))
              (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)).2 : ℝ)) +
          avgPerm U (fun π =>
            (((stepMISDelete G (init.foldl (fun (acc : MISState V × ℕ) w =>
              let r := stepMISDelete G acc.1 w
              (r.1, acc.2 + r.2))
              (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)).1 v).2 : ℝ))) := by
        rw [← avgPerm_add]
        refine avgPerm_congr fun π _ => ?_
        simp [List.foldl_append]
      rw [hsplit_avg, hD_eq, Finset.card_insert_of_notMem hvnotD']
      push_cast
      linarith

private theorem avgPerm_foldl_insert_work (G : SimpleGraph V) [DecidableRel G.Adj]
    {U C : Finset V} (hCU : C ⊆ U) (K : Finset V) (hKU : K ⊆ U) (hdisj : Disjoint C K)
    (stOf : List V → MISState V)
    (hst : ∀ π ∈ permsFinset U,
      (stOf π).Valid G ∧ (stOf π).order = π.filter fun z => decide (z ∈ C)) :
    ∀ (ilist : List V), ilist.Nodup → ilist.toFinset = K →
      (∀ π ∈ permsFinset U,
        let res := ilist.foldl (fun (acc : MISState V × ℕ) v =>
          let curSet := insert v acc.1.order.toFinset
          let targetOrd := π.filter fun z => decide (z ∈ curSet)
          let pos := (targetOrd.takeWhile (· != v)).length
          let r := stepMISInsert G acc.1 v pos
          (r.1, acc.2 + r.2)) (stOf π, 0)
        res.1.Valid G ∧ res.1.order = π.filter fun z => decide (z ∈ C ∪ K)) ∧
      avgPerm U (fun π =>
        ((ilist.foldl (fun (acc : MISState V × ℕ) v =>
          let curSet := insert v acc.1.order.toFinset
          let targetOrd := π.filter fun z => decide (z ∈ curSet)
          let pos := (targetOrd.takeWhile (· != v)).length
          let r := stepMISInsert G acc.1 v pos
          (r.1, acc.2 + r.2)) (stOf π, 0)).2 : ℝ))
        ≤ 6 * (((C ∪ K).card : ℝ) + 1) * (K.card : ℝ) := by
  intro ilist
  induction ilist using List.reverseRecOn generalizing K with
  | nil =>
    intro _ hK
    have hKe : K = ∅ := by simpa using hK.symm
    subst hKe
    refine ⟨fun π hπ => ?_, ?_⟩
    · simpa using hst π hπ
    · simp [avgPerm_const]
  | append_singleton init v ih =>
    intro hnd hK
    have hvnot : v ∉ init := fun hm => (List.nodup_append.1 hnd).2.2 v hm v List.mem_cons_self rfl
    have hnd_init : init.Nodup := (List.nodup_append.1 hnd).1
    let K' : Finset V := init.toFinset
    have hK_eq : K = insert v K' := by rw [← hK]; ext x; simp [K']
    have hvnotK' : v ∉ K' := by simpa [K'] using hvnot
    have hK'U : K' ⊆ U := fun x hx => hKU (hK_eq ▸ Finset.mem_insert_of_mem hx)
    have hdisj' : Disjoint C K' :=
      Finset.disjoint_right.2 fun _ hx =>
        Finset.disjoint_right.1 hdisj (hK_eq ▸ Finset.mem_insert_of_mem hx)
    have hvU : v ∈ U := hKU (hK_eq ▸ Finset.mem_insert_self v K')
    have hvnotC : v ∉ C := Finset.disjoint_right.1 hdisj (hK_eq ▸ Finset.mem_insert_self v K')
    have hvnotCK' : v ∉ C ∪ K' := by simp [hvnotC, hvnotK']
    have hCUK : C ∪ K = insert v (C ∪ K') := by rw [hK_eq]; ext x; simp
    have hCUK_U : C ∪ K ⊆ U := Finset.union_subset hCU hKU
    obtain ⟨hinv_init, hwork_init⟩ := ih K' hK'U hdisj' hnd_init rfl
    have hstep_spec : ∀ π ∈ permsFinset U,
        let r0 := init.foldl (fun (acc : MISState V × ℕ) w =>
          let curSet := insert w acc.1.order.toFinset
          let targetOrd := π.filter fun z => decide (z ∈ curSet)
          let pos := (targetOrd.takeWhile (· != w)).length
          let r := stepMISInsert G acc.1 w pos
          (r.1, acc.2 + r.2)) (stOf π, 0)
        let curSet := insert v r0.1.order.toFinset
        let targetOrd := π.filter fun z => decide (z ∈ curSet)
        let pos := (targetOrd.takeWhile (· != v)).length
        let r1 := stepMISInsert G r0.1 v pos
        r1.1.Valid G ∧ r1.1.order = π.filter (fun z => decide (z ∈ C ∪ K)) ∧
        r1.2 ≤ 3 * ((C ∪ K).card + 1) *
          (1 + (lexMIS G (π.filter fun z => decide (z ∈ C ∪ K)) ∆
            lexMIS G ((π.filter fun z => decide (z ∈ C ∪ K)).filter
              fun z => decide (z ≠ v))).card) := by
      intro π hπ
      obtain ⟨hv0, hord0⟩ := hinv_init π hπ
      have hndU := ((mem_permsFinset_iff U π).1 hπ).1
      have hfinU := ((mem_permsFinset_iff U π).1 hπ).2
      set r0 := init.foldl (fun (acc : MISState V × ℕ) w =>
        let curSet := insert w acc.1.order.toFinset
        let targetOrd := π.filter fun z => decide (z ∈ curSet)
        let pos := (targetOrd.takeWhile (· != w)).length
        let r := stepMISInsert G acc.1 w pos
        (r.1, acc.2 + r.2)) (stOf π, 0)
      have htoFin0 : r0.1.order.toFinset = C ∪ K' := by
        rw [hord0]
        ext z
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨And.right, fun hz =>
          ⟨List.mem_toFinset.1 (hfinU.symm ▸ (Finset.union_subset hCU hK'U hz)), hz⟩⟩
      have hcurSet : insert v r0.1.order.toFinset = C ∪ K := by rw [htoFin0, ← hCUK]
      set targetOrd := π.filter fun z => decide (z ∈ C ∪ K)
      have htarget_nd : targetOrd.Nodup := hndU.filter _
      have hv_target : v ∈ targetOrd := by
        rw [List.mem_filter]
        exact ⟨List.mem_toFinset.1 (hfinU.symm ▸ hvU),
          decide_eq_true (hCUK ▸ Finset.mem_insert_self v _)⟩
      obtain ⟨hfull_t, hfilt_t⟩ := split_takeWhile_dropWhile htarget_nd hv_target
      have hord0_eq : r0.1.order = targetOrd.filter fun z => decide (z ≠ v) := by
        rw [hord0]
        simp only [targetOrd, List.filter_filter]
        congr 1; funext z
        by_cases hzv : z = v
        · subst hzv; simp [hvnotCK']
        · simp [hCUK, hzv]
      have hvnot_ord0 : v ∉ r0.1.order := by rw [hord0_eq]; simp
      set pos := (targetOrd.takeWhile (· != v)).length
      have hs := stepMISInsert_spec G r0.1 hv0 hvnot_ord0 pos
      have hord1 : (stepMISInsert G r0.1 v pos).1.order = targetOrd := by
        have htake : r0.1.order.take pos = targetOrd.takeWhile (· != v) := by
          rw [hord0_eq, hfilt_t]; simp [pos]
        have hdrop : r0.1.order.drop pos = (targetOrd.dropWhile (· != v)).tail := by
          rw [hord0_eq, hfilt_t]; simp [pos]
        rw [hs.2.1, htake, hdrop, ← hfull_t]
      have hlen1 : (stepMISInsert G r0.1 v pos).1.order.length = (C ∪ K).card := by
        rw [hord1, ← List.toFinset_card_of_nodup htarget_nd]
        congr 1; ext z
        simp only [targetOrd, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨And.right, fun hz => ⟨List.mem_toFinset.1 (hfinU.symm ▸ hCUK_U hz), hz⟩⟩
      have hmis0 : r0.1.mis = lexMIS G (targetOrd.filter fun z => decide (z ≠ v)) := by
        rw [hv0.mis_eq, hord0_eq]
      have hmis1 : (stepMISInsert G r0.1 v pos).1.mis = lexMIS G targetOrd := by
        rw [hs.1.mis_eq, hord1]
      dsimp only
      rw [hcurSet]
      refine ⟨hs.1, hord1, ?_⟩
      have hbound := hs.2.2
      rw [hlen1, hmis0, hmis1, symmDiff_comm] at hbound
      exact hbound
    refine ⟨fun π hπ => ?_, ?_⟩
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨(hstep_spec π hπ).1, (hstep_spec π hπ).2.1⟩
    · have hv_in_CUK : v ∈ C ∪ K := hCUK ▸ Finset.mem_insert_self v _
      have hrec_last :
          avgPerm U (fun π =>
            ((lexMIS G (π.filter fun z => decide (z ∈ C ∪ K)) ∆
              lexMIS G ((π.filter fun z => decide (z ∈ C ∪ K)).filter
                fun z => decide (z ≠ v))).card : ℝ)) ≤ 1 := by
        rw [avgPerm_filter_subset hCUK_U (fun l =>
          ((lexMIS G l ∆ lexMIS G (l.filter fun z => decide (z ≠ v))).card : ℝ))]
        exact avgPerm_lexMIS_delete_recourse_le_one G (C ∪ K) hv_in_CUK
      have hstep_avg :
          avgPerm U (fun π =>
            let r0 := init.foldl (fun (acc : MISState V × ℕ) w =>
              let curSet := insert w acc.1.order.toFinset
              let targetOrd := π.filter fun z => decide (z ∈ curSet)
              let pos := (targetOrd.takeWhile (· != w)).length
              let r := stepMISInsert G acc.1 w pos
              (r.1, acc.2 + r.2)) (stOf π, 0)
            let curSet := insert v r0.1.order.toFinset
            let targetOrd := π.filter fun z => decide (z ∈ curSet)
            let pos := (targetOrd.takeWhile (· != v)).length
            ((stepMISInsert G r0.1 v pos).2 : ℝ)) ≤ 6 * (((C ∪ K).card : ℝ) + 1) := by
        calc avgPerm U (fun π => _)
            ≤ avgPerm U (fun π =>
                3 * (((C ∪ K).card : ℝ) + 1) *
                  (1 + ((lexMIS G (π.filter fun z => decide (z ∈ C ∪ K)) ∆
                    lexMIS G ((π.filter fun z => decide (z ∈ C ∪ K)).filter
                      fun z => decide (z ≠ v))).card : ℝ))) := by
              refine avgPerm_mono fun π hπ => ?_
              dsimp only
              exact_mod_cast (hstep_spec π hπ).2.2
          _ = 3 * (((C ∪ K).card : ℝ) + 1) *
                (1 + avgPerm U (fun π =>
                  ((lexMIS G (π.filter fun z => decide (z ∈ C ∪ K)) ∆
                    lexMIS G ((π.filter fun z => decide (z ∈ C ∪ K)).filter
                      fun z => decide (z ≠ v))).card : ℝ))) := by
              rw [avgPerm_const_mul, avgPerm_add, avgPerm_const]
          _ ≤ 3 * (((C ∪ K).card : ℝ) + 1) * (1 + 1) := by
              have hpos : (0 : ℝ) ≤ 3 * (((C ∪ K).card : ℝ) + 1) := by positivity
              nlinarith
          _ = 6 * (((C ∪ K).card : ℝ) + 1) := by ring
      have hsplit_avg :
          avgPerm U (fun π =>
            (((init ++ [v]).foldl (fun (acc : MISState V × ℕ) w =>
              let curSet := insert w acc.1.order.toFinset
              let targetOrd := π.filter fun z => decide (z ∈ curSet)
              let pos := (targetOrd.takeWhile (· != w)).length
              let r := stepMISInsert G acc.1 w pos
              (r.1, acc.2 + r.2)) (stOf π, 0)).2 : ℝ)) =
          avgPerm U (fun π =>
            ((init.foldl (fun (acc : MISState V × ℕ) w =>
              let curSet := insert w acc.1.order.toFinset
              let targetOrd := π.filter fun z => decide (z ∈ curSet)
              let pos := (targetOrd.takeWhile (· != w)).length
              let r := stepMISInsert G acc.1 w pos
              (r.1, acc.2 + r.2)) (stOf π, 0)).2 : ℝ)) +
          avgPerm U (fun π =>
            let r0 := init.foldl (fun (acc : MISState V × ℕ) w =>
              let curSet := insert w acc.1.order.toFinset
              let targetOrd := π.filter fun z => decide (z ∈ curSet)
              let pos := (targetOrd.takeWhile (· != w)).length
              let r := stepMISInsert G acc.1 w pos
              (r.1, acc.2 + r.2)) (stOf π, 0)
            let curSet := insert v r0.1.order.toFinset
            let targetOrd := π.filter fun z => decide (z ∈ curSet)
            let pos := (targetOrd.takeWhile (· != v)).length
            ((stepMISInsert G r0.1 v pos).2 : ℝ)) := by
        rw [← avgPerm_add]
        refine avgPerm_congr fun π _ => ?_
        simp [List.foldl_append]
      have hcard_mono : ((C ∪ K').card : ℝ) ≤ ((C ∪ K).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.union_subset_union_right (by
          rw [hK_eq]; exact Finset.subset_insert v K'))
      have hwork_init' :
          avgPerm U (fun π =>
            ((init.foldl (fun (acc : MISState V × ℕ) w =>
              let curSet := insert w acc.1.order.toFinset
              let targetOrd := π.filter fun z => decide (z ∈ curSet)
              let pos := (targetOrd.takeWhile (· != w)).length
              let r := stepMISInsert G acc.1 w pos
              (r.1, acc.2 + r.2)) (stOf π, 0)).2 : ℝ)) ≤
            6 * (((C ∪ K).card : ℝ) + 1) * (K'.card : ℝ) := by
        have hK'nn : (0 : ℝ) ≤ (K'.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hK_card : (K.card : ℝ) = (K'.card : ℝ) + 1 := by
        rw [hK_eq, Finset.card_insert_of_notMem hvnotK']
        push_cast; ring
      rw [hsplit_avg, hK_card]
      linarith

/-- Batch update theorem for `batchMISExec`: moving from `A` to `B` (both subsets of `U`, each of
size at most `n`) via deterministic duplicate-free lists of `A \ B` and `B \ A` preserves
`MISState.Valid G` and incurs expected work at most `6 * (n + 1) * |A ∆ B|`. -/
theorem avgPerm_batchMISExec_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    {U A B : Finset V} {n : ℕ} (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hAn : A.card ≤ n) (hBn : B.card ≤ n)
    {dlist ilist : List V} (hdnd : dlist.Nodup) (hd : dlist.toFinset = A \ B)
    (hind : ilist.Nodup) (hi : ilist.toFinset = B \ A) :
    (∀ π ∈ permsFinset U,
      let res := batchMISExec G π (mkMISState G (π.filter fun z => decide (z ∈ A))) dlist ilist
      res.1.Valid G ∧ res.1.order = π.filter fun z => decide (z ∈ B)) ∧
    avgPerm U (fun π =>
      ((batchMISExec G π (mkMISState G (π.filter fun z => decide (z ∈ A))) dlist ilist).2 : ℝ))
      ≤ 6 * ((n : ℝ) + 1) * ((A ∆ B).card : ℝ) := by
  have hAB_eq : A \ (A \ B) = A ∩ B := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hBU_eq : (A ∩ B) ∪ (B \ A) = B := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.1 hx2).2 (Finset.mem_inter.1 hx1).1
  obtain ⟨hdel_inv, hdel_work⟩ := avgPerm_foldl_delete_work G hAU (A \ B) Finset.sdiff_subset
    dlist hdnd hd
  let stOf : List V → MISState V := fun π =>
    (dlist.foldl (fun (acc : MISState V × ℕ) v =>
      let r := stepMISDelete G acc.1 v
      (r.1, acc.2 + r.2)) (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)).1
  have hstOf : ∀ π ∈ permsFinset U,
      (stOf π).Valid G ∧ (stOf π).order = π.filter fun z => decide (z ∈ A ∩ B) := by
    intro π hπ
    have h := hdel_inv π hπ
    simpa [stOf, hAB_eq] using h
  obtain ⟨hins_inv, hins_work⟩ := avgPerm_foldl_insert_work G
    (Finset.inter_subset_left.trans hAU) (B \ A) (Finset.sdiff_subset.trans hBU) hdisj
    stOf hstOf ilist hind hi
  have hfold_shift : ∀ (l : List V) (π : List V) (st : MISState V) (c : ℕ),
      l.foldl (fun (acc : MISState V × ℕ) v =>
        let curSet := insert v acc.1.order.toFinset
        let targetOrd := π.filter fun z => decide (z ∈ curSet)
        let pos := (targetOrd.takeWhile (· != v)).length
        let r := stepMISInsert G acc.1 v pos
        (r.1, acc.2 + r.2)) (st, c) =
      let res0 := l.foldl (fun (acc : MISState V × ℕ) v =>
        let curSet := insert v acc.1.order.toFinset
        let targetOrd := π.filter fun z => decide (z ∈ curSet)
        let pos := (targetOrd.takeWhile (· != v)).length
        let r := stepMISInsert G acc.1 v pos
        (r.1, acc.2 + r.2)) (st, 0)
      (res0.1, c + res0.2) := by
    intro l π
    induction l with
    | nil => intro st c; simp
    | cons a rest ihr =>
      intro st c
      simp only [List.foldl_cons]
      rw [ihr _ (c + _), ihr _ (0 + _)]
      simp [Nat.add_assoc]
  refine ⟨fun π hπ => ?_, ?_⟩
  · have h := hins_inv π hπ
    rw [hBU_eq] at h
    unfold batchMISExec
    dsimp only
    rw [hfold_shift]
    exact h
  · have hsplit :
        avgPerm U (fun π =>
          ((batchMISExec G π (mkMISState G (π.filter fun z => decide (z ∈ A)))
            dlist ilist).2 : ℝ)) =
        avgPerm U (fun π =>
          ((dlist.foldl (fun (acc : MISState V × ℕ) v =>
            let r := stepMISDelete G acc.1 v
            (r.1, acc.2 + r.2)) (mkMISState G (π.filter fun z => decide (z ∈ A)), 0)).2 : ℝ)) +
        avgPerm U (fun π =>
          ((ilist.foldl (fun (acc : MISState V × ℕ) v =>
            let curSet := insert v acc.1.order.toFinset
            let targetOrd := π.filter fun z => decide (z ∈ curSet)
            let pos := (targetOrd.takeWhile (· != v)).length
            let r := stepMISInsert G acc.1 v pos
            (r.1, acc.2 + r.2)) (stOf π, 0)).2 : ℝ)) := by
      rw [← avgPerm_add]
      refine avgPerm_congr fun π _ => ?_
      unfold batchMISExec
      dsimp only
      rw [hfold_shift]
      simp [stOf]
    have hcardAB : ((A ∆ B).card : ℝ) = ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
      have hdj : Disjoint (A \ B) (B \ A) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
      have hEq : A ∆ B = (A \ B) ∪ (B \ A) := by ext x; simp [Finset.mem_symmDiff]
      rw [hEq, Finset.card_union_of_disjoint hdj]; push_cast; rfl
    rw [hsplit, hcardAB]
    rw [hBU_eq] at hins_work
    have hAn' : (A.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hAn
    have hBn' : (B.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hBn
    have h1 : (0 : ℝ) ≤ ((A \ B).card : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((B \ A).card : ℝ) := Nat.cast_nonneg _
    nlinarith

end Papers.arxiv_2410_11470
