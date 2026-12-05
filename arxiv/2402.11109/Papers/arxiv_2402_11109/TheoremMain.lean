module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_11109.Defs
public import Papers.arxiv_2402_11109.MainAlgorithm
public import Papers.arxiv_2402_11109.MainAlgorithmRuntime
public import Papers.arxiv_2402_11109.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-End `O(n log n)` Realization and Theorem `thm: main`

This module combines the `O(n log n)` `Pow2MachineSpec` implementation `mainPow2RawTimed` from
`MainAlgorithmRuntime` with linear-time virtual-to-original batch translation using
`MachineSpec.virtualOrigType` / `MachineSpec.virtualOrigCount` from `Reduction`, establishing the
full statement of Theorem `thm: main` (`main.tex:177-180`): an 8-competitive deterministic online
algorithm (`mainOnlineAlg`) with an `O(n log n)` `TimeM ℕ` realization (`mainTimed`).

## Main definitions

- `mainTimed`: end-to-end `TimeM ℕ` realization of Algorithm `alg: main` on any heterogeneous
  `MachineSpec`.

## Main results

- `mainTimed_spec`: `mainTimed` outputs a valid 8-competitive schedule in `O(n log n)` ticks.
- `theorem_main`: Theorem `thm: main` — combines 8-competitiveness of `mainOnlineAlg M` with the
  verified `O(n log n)` `TimeM ℕ` realization `mainTimed M`.
-/

public section

namespace Papers.arxiv_2402_11109

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-- Helper adding `t` ticks to a `TimeM ℕ` computation without hiding recursive calls in bind. -/
private def addTimeTr {α : Type*} (t : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, t + m.time⟩

@[simp] private theorem addTimeTr_ret {α : Type*} (t : ℕ) (m : TimeM ℕ α) :
    (addTimeTr t m).ret = m.ret := rfl

@[simp] private theorem addTimeTr_time {α : Type*} (t : ℕ) (m : TimeM ℕ α) :
    (addTimeTr t m).time = t + m.time := rfl

/-- Take up to `cap` elements from `ids`, charging `1` tick per element taken plus `1`. -/
private def takeChunkTimed : ℕ → List ℕ → TimeM ℕ (List ℕ × List ℕ)
  | 0, ids => do ✓ return ([], ids)
  | _ + 1, [] => do ✓ return ([], [])
  | cap + 1, x :: tl => do
    ✓
    let res ← takeChunkTimed cap tl
    return (x :: res.1, res.2)

private theorem takeChunkTimed_spec :
    ∀ (cap : ℕ) (ids : List ℕ),
      let res := (takeChunkTimed cap ids).ret
      res.1 ++ res.2 = ids ∧
      res.1.length = min cap ids.length ∧
      (takeChunkTimed cap ids).time = res.1.length + 1
  | 0, ids => by simp [takeChunkTimed]
  | _ + 1, [] => by simp [takeChunkTimed]
  | cap + 1, x :: tl => by
    obtain ⟨happ, hlen, ht⟩ := takeChunkTimed_spec cap tl
    simp only [takeChunkTimed, ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero,
      List.cons_append, List.length_cons, happ, hlen, ht, true_and]
    exact ⟨(Nat.succ_min_succ _ _).symm, by omega⟩

/-- Partition `ids` into chunks of size at most `M.capacity k` on machine type `k` at time `τ`. -/
private def chunkTimed (M : MachineSpec) (k : Fin M.numTypes) (τ : ℕ) :
    List ℕ → TimeM ℕ (List (Batch ℕ (Fin M.numTypes)))
  | [] => do ✓ return []
  | x :: tl =>
    let tk := takeChunkTimed (M.capacity k) (x :: tl)
    if hlt : tk.ret.2.length < (x :: tl).length then
      let rest := chunkTimed M k τ tk.ret.2
      addTimeTr (1 + tk.time) ⟨⟨tk.ret.1.toFinset, k, τ⟩ :: rest.ret, rest.time⟩
    else
      addTimeTr (1 + tk.time) ⟨[⟨tk.ret.1.toFinset, k, τ⟩], 0⟩
termination_by ids => ids.length
decreasing_by
  simpa [tk] using hlt

private theorem chunkTimed_nil (M : MachineSpec) (k : Fin M.numTypes) (τ : ℕ) :
    chunkTimed M k τ [] = (do ✓ return []) := by
  unfold chunkTimed; rfl

private theorem chunkTimed_spec (M : MachineSpec) (k : Fin M.numTypes) (τ : ℕ) :
    ∀ (ids : List ℕ),
      ids.Nodup →
      let out := (chunkTimed M k τ ids).ret
      (∀ X ∈ out, X.machineType = k ∧ X.time = τ ∧
        X.jobs ⊆ ids.toFinset ∧ X.jobs.card ≤ M.capacity k) ∧
      out.Pairwise (fun X Y ↦ Disjoint X.jobs Y.jobs) ∧
      (∀ j ∈ ids, ∃ X ∈ out, j ∈ X.jobs) ∧
      (∀ cnt : ℕ, ids.length ≤ cnt * M.capacity k → out.length ≤ cnt) ∧
      (chunkTimed M k τ ids).time ≤ 3 * ids.length + 1 := by
  intro ids hnd
  cases ids with
  | nil => simp [chunkTimed_nil]
  | cons x tl =>
    set tk := takeChunkTimed (M.capacity k) (x :: tl)
    obtain ⟨happ, hlen, htk_t⟩ := takeChunkTimed_spec (M.capacity k) (x :: tl)
    have hcap_pos : 1 ≤ M.capacity k := M.capacity_pos k
    have hlen_sum : tk.ret.1.length + tk.ret.2.length = (x :: tl).length := by
      rw [← List.length_append, happ]
    have htk1_pos : 1 ≤ tk.ret.1.length := by
      rw [hlen]; simp only [List.length_cons]; omega
    have hlt : tk.ret.2.length < (x :: tl).length := by omega
    have hnd_app : (tk.ret.1 ++ tk.ret.2).Nodup := happ.symm ▸ hnd
    have hnd2 : tk.ret.2.Nodup := (List.nodup_append.mp hnd_app).2.1
    have hdisj_l : ∀ a ∈ tk.ret.1, a ∉ tk.ret.2 :=
      fun a ha hb ↦ (List.nodup_append.mp hnd_app).2.2 a ha a hb rfl
    obtain ⟨ih_all, ih_pw, ih_cov, ih_cnt, ih_t⟩ := chunkTimed_spec M k τ tk.ret.2 hnd2
    have hfold : chunkTimed M k τ (x :: tl) =
        addTimeTr (1 + tk.time)
          ⟨⟨tk.ret.1.toFinset, k, τ⟩ :: (chunkTimed M k τ tk.ret.2).ret,
           (chunkTimed M k τ tk.ret.2).time⟩ := by
      conv_lhs => unfold chunkTimed
      dsimp only [tk]
      rw [dite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    rw [hfold, addTimeTr_ret, addTimeTr_time]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hXr
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · intro j hj
          exact List.mem_toFinset.mpr
            (happ ▸ List.mem_append_left _ (List.mem_toFinset.mp hj))
        · exact le_trans (List.toFinset_card_le _) (by rw [hlen]; exact min_le_left _ _)
      · obtain ⟨hmt, htm, hsub, hcard⟩ := ih_all X hXr
        refine ⟨hmt, htm, ?_, hcard⟩
        intro j hj
        exact List.mem_toFinset.mpr
          (happ ▸ List.mem_append_right _ (List.mem_toFinset.mp (hsub hj)))
    · rw [List.pairwise_cons]
      refine ⟨?_, ih_pw⟩
      intro Y hY
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact hdisj_l j (List.mem_toFinset.mp hj1)
        (List.mem_toFinset.mp ((ih_all Y hY).2.2.1 hj2))
    · intro j hj
      rw [← happ, List.mem_append] at hj
      rcases hj with hj1 | hj2
      · exact ⟨⟨tk.ret.1.toFinset, k, τ⟩, List.mem_cons_self, List.mem_toFinset.mpr hj1⟩
      · obtain ⟨Y, hY, hjY⟩ := ih_cov j hj2
        exact ⟨Y, List.mem_cons_of_mem _ hY, hjY⟩
    · intro cnt hle_cnt
      simp only [List.length_cons]
      cases h2 : tk.ret.2 with
      | nil =>
        have hnil : (chunkTimed M k τ []).ret = [] := by simp [chunkTimed_nil]
        rw [hnil]; simp only [List.length_nil]
        have hcnt_pos : 1 ≤ cnt := by
          by_contra h0
          simp only [not_le, Nat.lt_one_iff] at h0
          subst h0
          simp only [List.length_cons, zero_mul] at hle_cnt
          omega
        omega
      | cons y ys =>
        have h2_pos : 1 ≤ tk.ret.2.length := by rw [h2]; simp
        have htk1_eq : tk.ret.1.length = M.capacity k := by
          have : tk.ret.1.length < (x :: tl).length := by omega
          rw [hlen] at this ⊢; omega
        have hcnt_pos : 1 ≤ cnt := by
          by_contra h0
          simp only [not_le, Nat.lt_one_iff] at h0
          subst h0
          simp only [List.length_cons, zero_mul] at hle_cnt
          omega
        have h2_le : tk.ret.2.length ≤ (cnt - 1) * M.capacity k := by
          have hmul : (cnt - 1) * M.capacity k + M.capacity k = cnt * M.capacity k := by
            rw [Nat.sub_mul, one_mul]
            have : M.capacity k ≤ cnt * M.capacity k := Nat.le_mul_of_pos_left _ hcnt_pos
            omega
          omega
        have hrc := ih_cnt (cnt - 1) h2_le
        rw [← h2]
        omega
    · dsimp only
      have htk_t' : tk.time = tk.ret.1.length + 1 := htk_t
      omega
termination_by ids => ids.length

private theorem mem_foldr_raw_union_iff (l : List (List ℕ × ℕ × ℕ)) (j : ℕ) :
    j ∈ l.foldr (fun b acc ↦ b.1.toFinset ∪ acc) ∅ ↔ ∃ b ∈ l, j ∈ b.1.toFinset := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- Translate raw virtual batches `(ids, p, τ)` into original machine batches in linear time
`O(∑ |ids| + |raw|)` using `M.virtualOrigType p` and `chunkTimed`. -/
private noncomputable def translateRawTimed (M : MachineSpec) :
    List (List ℕ × ℕ × ℕ) → TimeM ℕ (List (Batch ℕ (Fin M.numTypes)))
  | [] => do ✓ return []
  | (ids, p, τ) :: tl => do
    ✓
    let hd ← chunkTimed M (M.virtualOrigType p) τ ids
    let rest ← translateRawTimed M tl
    return hd ++ rest

private theorem translateRawTimed_spec (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    ∀ raw : List (List ℕ × ℕ × ℕ),
      (∀ b ∈ raw, b.1.Nodup ∧ b.1.length ≤ M.toPow2Spec.capacity b.2.1 ∧
        ∀ j ∈ b.1, j ∈ J ∧ (job j).release ≤ b.2.2 ∧ b.2.2 ≤ (job j).deadline) →
      raw.Pairwise (fun a b ↦ Disjoint a.1.toFinset b.1.toFinset) →
      let out := (translateRawTimed M raw).ret
      (∀ X ∈ out, X.jobs ⊆ raw.foldr (fun b acc ↦ b.1.toFinset ∪ acc) ∅ ∧
        X.jobs ⊆ J ∧ X.jobs.card ≤ M.capacity X.machineType ∧
        ∀ j ∈ X.jobs, (job j).release ≤ X.time ∧ X.time ≤ (job j).deadline) ∧
      out.Pairwise (fun X Y ↦ Disjoint X.jobs Y.jobs) ∧
      (∀ b ∈ raw, ∀ j ∈ b.1, ∃ X ∈ out, j ∈ X.jobs) ∧
      scheduleCost M.cost out ≤
        M.cost M.typeZero *
          scheduleCost Pow2MachineSpec.cost (raw.map fun b ↦ ⟨b.1.toFinset, b.2.1, b.2.2⟩) ∧
      (translateRawTimed M raw).time ≤
        3 * (raw.map fun b ↦ b.1.length).sum + 2 * raw.length + 1
  | [], _, _ => by simp [translateRawTimed, scheduleCost_eq_sum]
  | (ids, p, τ) :: tl, hall, hpw => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨hnd, hlen_cap, hwin⟩ := hall (ids, p, τ) List.mem_cons_self
    obtain ⟨hch_all, hch_pw, hch_cov, hch_cnt, hch_t⟩ :=
      chunkTimed_spec M (M.virtualOrigType p) τ ids hnd
    obtain ⟨ih_all, ih_pw, ih_cov, ih_cost, ih_t⟩ := translateRawTimed_spec M job J tl
      (fun b hb ↦ hall b (List.mem_cons_of_mem _ hb)) hpw.2
    have hret : (translateRawTimed M ((ids, p, τ) :: tl)).ret =
        (chunkTimed M (M.virtualOrigType p) τ ids).ret ++ (translateRawTimed M tl).ret := by
      simp [translateRawTimed]
    have htime : (translateRawTimed M ((ids, p, τ) :: tl)).time =
        1 + (chunkTimed M (M.virtualOrigType p) τ ids).time + (translateRawTimed M tl).time := by
      simp [translateRawTimed, add_assoc]
    rw [hret]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X hX
      rcases List.mem_append.mp hX with hXh | hXt
      · obtain ⟨hmt, htm, hsub, hcard⟩ := hch_all X hXh
        refine ⟨fun j hj ↦ Finset.mem_union_left _ (hsub hj),
          fun j hj ↦ (hwin j (List.mem_toFinset.mp (hsub hj))).1,
          hmt.symm ▸ hcard,
          fun j hj ↦ htm.symm ▸ (hwin j (List.mem_toFinset.mp (hsub hj))).2⟩
      · obtain ⟨hsub, hsubJ, hcard, hwin'⟩ := ih_all X hXt
        exact ⟨fun j hj ↦ Finset.mem_union_right _ (hsub hj), hsubJ, hcard, hwin'⟩
    · rw [List.pairwise_append]
      refine ⟨hch_pw, ih_pw, fun X hX Y hY ↦ ?_⟩
      rw [Finset.disjoint_left]
      intro j hjX hjY
      have hj1 : j ∈ ids.toFinset := (hch_all X hX).2.2.1 hjX
      obtain ⟨b, hb, hjb⟩ := (mem_foldr_raw_union_iff tl j).mp ((ih_all Y hY).1 hjY)
      exact Finset.disjoint_left.mp (hpw.1 b hb) hj1 hjb
    · intro b hb j hj
      rcases List.mem_cons.mp hb with rfl | hbt
      · obtain ⟨X, hX, hjX⟩ := hch_cov j hj
        exact ⟨X, List.mem_append_left _ hX, hjX⟩
      · obtain ⟨X, hX, hjX⟩ := ih_cov b hbt j hj
        exact ⟨X, List.mem_append_right _ hX, hjX⟩
    · rw [scheduleCost_append, List.map_cons, scheduleCost_cons, mul_add]
      have hhd_cost : scheduleCost M.cost (chunkTimed M (M.virtualOrigType p) τ ids).ret ≤
          M.cost M.typeZero * Pow2MachineSpec.cost p := by
        have heq_sum : scheduleCost M.cost (chunkTimed M (M.virtualOrigType p) τ ids).ret =
            ((chunkTimed M (M.virtualOrigType p) τ ids).ret.length : ℝ) *
              M.cost (M.virtualOrigType p) := by
          rw [scheduleCost_eq_sum]
          have hmap : ((chunkTimed M (M.virtualOrigType p) τ ids).ret.map
              fun X ↦ M.cost X.machineType) =
              List.replicate (chunkTimed M (M.virtualOrigType p) τ ids).ret.length
                (M.cost (M.virtualOrigType p)) := by
            apply List.eq_replicate_iff.mpr
            refine ⟨List.length_map _, fun c hc ↦ ?_⟩
            rcases List.mem_map.mp hc with ⟨X, hX, rfl⟩
            rw [(hch_all X hX).1]
          rw [hmap, List.sum_replicate, nsmul_eq_mul]
        rw [heq_sum]
        obtain ⟨hv_cap, hv_cost⟩ := M.virtualOrig_spec p
        have hcnt_le : (chunkTimed M (M.virtualOrigType p) τ ids).ret.length ≤
            M.virtualOrigCount p := hch_cnt (M.virtualOrigCount p) (hv_cap.symm ▸ hlen_cap)
        have hcnt_le_r : ((chunkTimed M (M.virtualOrigType p) τ ids).ret.length : ℝ) ≤
            (M.virtualOrigCount p : ℝ) := by exact_mod_cast hcnt_le
        exact le_trans (mul_le_mul_of_nonneg_right hcnt_le_r (M.cost_nonneg _)) hv_cost
      linarith
    · rw [htime]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- End-to-end `O(n log n)` `TimeM ℕ` realization of Algorithm `alg: main` on any heterogeneous
`MachineSpec`. -/
noncomputable def mainTimed (M : MachineSpec) (job : ℕ → Job) (JList : List ℕ) :
    TimeM ℕ (List (Batch ℕ (Fin M.numTypes))) := do
  let raw ← mainPow2RawTimed M.toPow2Spec job JList
  translateRawTimed M raw

/-- Correctness, 8-competitiveness, and `O(n log n)` time bound for `mainTimed`. -/
theorem mainTimed_spec (M : MachineSpec) (job : ℕ → Job) (JList : List ℕ) (hnd : JList.Nodup) :
    IsValidSchedule M.capacity job JList.toFinset (mainTimed M job JList).ret ∧
    scheduleCost M.cost (mainTimed M job JList).ret ≤
      8 * optCost M.capacity M.cost job JList.toFinset ∧
    (mainTimed M job JList).time ≤
      JList.length * Nat.clog 2 JList.length +
        JList.length * (5 * Nat.clog 2 (JList.length + 1) + 22) + 2 := by
  obtain ⟨hev_ret, hev_nd, hev_len, hev_sum, hev_time⟩ :=
    mainPow2RawTimed_spec M.toPow2Spec job JList hnd
  set raw := (mainPow2RawTimed M.toPow2Spec job JList).ret
  have hcomp4 := (OnlineAlgorithm.isCompetitiveOn_iff _ _ _ _ _).mp
    (mainPow2Alg_four_competitive M.toPow2Spec) job JList.toFinset trivial
  obtain ⟨hval_p, hcost_p⟩ := hcomp4
  rw [← hev_ret] at hval_p hcost_p
  have hraw_all : ∀ b ∈ raw, b.1.Nodup ∧ b.1.length ≤ M.toPow2Spec.capacity b.2.1 ∧
      ∀ j ∈ b.1, j ∈ JList.toFinset ∧ (job j).release ≤ b.2.2 ∧ b.2.2 ≤ (job j).deadline := by
    intro b hb
    have hX : (⟨b.1.toFinset, b.2.1, b.2.2⟩ : Batch ℕ ℕ) ∈
        raw.map (fun b ↦ (⟨b.1.toFinset, b.2.1, b.2.2⟩ : Batch ℕ ℕ)) :=
      List.mem_map.mpr ⟨b, hb, rfl⟩
    have hnd_b := hev_nd b hb
    refine ⟨hnd_b, ?_, fun j hj ↦ ?_⟩
    · rw [← List.toFinset_card_of_nodup hnd_b]
      exact hval_p.card_le _ hX
    · have hjf : j ∈ b.1.toFinset := List.mem_toFinset.mpr hj
      exact ⟨hval_p.subset _ hX hjf, hval_p.in_window _ hX j hjf⟩
  have hraw_pw : raw.Pairwise (fun a b ↦ Disjoint a.1.toFinset b.1.toFinset) := by
    simpa [List.pairwise_map] using hval_p.pairwise_disjoint
  obtain ⟨htr_all, htr_pw, htr_cov, htr_cost, htr_t⟩ :=
    translateRawTimed_spec M job JList.toFinset raw hraw_all hraw_pw
  have hret_eq : (mainTimed M job JList).ret = (translateRawTimed M raw).ret := by
    simp [mainTimed, raw]
  have htime_eq : (mainTimed M job JList).time =
      (mainPow2RawTimed M.toPow2Spec job JList).time + (translateRawTimed M raw).time := by
    simp [mainTimed, raw]
  refine ⟨?_, ?_, ?_⟩
  · rw [hret_eq]
    refine ⟨fun X hX ↦ (htr_all X hX).2.1, fun X hX ↦ (htr_all X hX).2.2.1,
      fun X hX j hj ↦ (htr_all X hX).2.2.2 j hj, htr_pw, fun j hj ↦ ?_⟩
    obtain ⟨X, hX, hjX⟩ := hval_p.covers j hj
    rcases List.mem_map.mp hX with ⟨b, hb, rfl⟩
    exact htr_cov b hb j (List.mem_toFinset.mp hjX)
  · rw [hret_eq]
    have hc0 : 0 ≤ M.cost M.typeZero := M.cost_nonneg M.typeZero
    have hopt := M.toPow2Spec_optCost_le job JList.toFinset
    calc
      scheduleCost M.cost (translateRawTimed M raw).ret
          ≤ M.cost M.typeZero *
              scheduleCost Pow2MachineSpec.cost
                (raw.map fun b ↦ ⟨b.1.toFinset, b.2.1, b.2.2⟩) := htr_cost
      _ ≤ M.cost M.typeZero *
            (4 * optCost M.toPow2Spec.capacity Pow2MachineSpec.cost job JList.toFinset) :=
            mul_le_mul_of_nonneg_left hcost_p hc0
      _ = 4 * (M.cost M.typeZero *
            optCost M.toPow2Spec.capacity Pow2MachineSpec.cost job JList.toFinset) := by ring
      _ ≤ 4 * (2 * optCost M.capacity M.cost job JList.toFinset) := by linarith
      _ = 8 * optCost M.capacity M.cost job JList.toFinset := by ring
  · rw [htime_eq]
    linarith

/-- Theorem `thm: main`: for any heterogeneous `MachineSpec`, `mainOnlineAlg M` is an 8-competitive
deterministic online algorithm on arbitrary job instances, and its event-driven `TimeM ℕ`
realization `mainTimed M` produces a valid 8-competitive schedule in `O(n log n)` time. -/
theorem theorem_main (M : MachineSpec) :
    (mainOnlineAlg M).IsCompetitiveOn M.capacity M.cost (fun _ _ ↦ True) 8 ∧
    ∀ (job : ℕ → Job) (JList : List ℕ), JList.Nodup →
      IsValidSchedule M.capacity job JList.toFinset (mainTimed M job JList).ret ∧
      scheduleCost M.cost (mainTimed M job JList).ret ≤
        8 * optCost M.capacity M.cost job JList.toFinset ∧
      (mainTimed M job JList).time ≤
        JList.length * Nat.clog 2 JList.length +
          JList.length * (5 * Nat.clog 2 (JList.length + 1) + 22) + 2 :=
  ⟨main_eight_competitive M, fun job JList hnd ↦ mainTimed_spec M job JList hnd⟩

end Papers.arxiv_2402_11109
