module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.DyadicAPBuf
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Word RAM 2-Pass LSD Radix Sort (`arXiv:2409.14559`)

This module implements the `O(M + B)` 2-pass LSD radix sort used in Section 3 of `arXiv:2409.14559`
to sort `M` candidate starting indices `0 .. M - 1` by non-decreasing Z-value `Zval[k] < B * B`
(taking `B = 2 ^ (Nat.log 2 n / 2 + 1) = O(√n)`).

## Main definitions

* `Papers.arxiv_2409_14559.bucketSortList`: pure reference stable counting-sort permutation.
* `Papers.arxiv_2409_14559.countingSortPassProg`: single `O(M + B)` stable counting-sort pass.
* `Papers.arxiv_2409_14559.radixSortIdxProg`: 2-pass LSD radix sort returning sorted index array.

## Main results

* `Papers.arxiv_2409_14559.radixSortIdxProg_spec`: correctness, permutation, sortedness, and
  admissibility of `radixSortIdxProg`.
* `Papers.arxiv_2409_14559.realizes_radixSortIdxProg`: uniform `Realizes .exact` (`¬ReadsWidth`)
  certificate with `work = 4 * B + 5 * M`.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory

/-! ## Pure Reference Stable Bucket Sort (`bucketSortList`) -/

/-- Pure stable counting-sort permutation of `L` by key `key : ℕ → ℕ` in `[0 .. B)`. -/
@[expose] def bucketSortList (B : ℕ) (key : ℕ → ℕ) (L : List ℕ) : List ℕ :=
  (List.range B).flatMap fun b ↦ L.filter fun k ↦ key k == b

private theorem filter_lt_succ_length (key : ℕ → ℕ) (b : ℕ) (L : List ℕ) :
    (L.filter fun k ↦ decide (key k < b + 1)).length =
      (L.filter fun k ↦ decide (key k < b)).length + (L.filter fun k ↦ key k == b).length := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    simp only [List.filter_cons]
    by_cases hlt : key x < b
    · have h1 : key x < b + 1 := by omega
      have h2 : key x ≠ b := by omega
      simp only [decide_eq_true hlt, decide_eq_true h1, beq_false_of_ne h2, List.length_cons,
        ↓reduceIte, Bool.false_eq_true, ih]
      omega
    · by_cases heq : key x = b
      · have h1 : key x < b + 1 := by omega
        simp only [decide_eq_false hlt, decide_eq_true h1, List.length_cons, ↓reduceIte,
          Bool.false_eq_true]
        simp only [heq, beq_self_eq_true, ↓reduceIte, List.length_cons, ih]
        omega
      · have h1 : ¬ key x < b + 1 := by omega
        simp only [decide_eq_false hlt, decide_eq_false h1, beq_false_of_ne heq,
          Bool.false_eq_true, ↓reduceIte, ih]

private theorem bucketSortList_perm {B : ℕ} {key : ℕ → ℕ} {L : List ℕ}
    (hB : ∀ x ∈ L, key x < B) : (bucketSortList B key L).Perm L := by
  rw [List.perm_iff_count]
  intro a
  unfold bucketSortList
  rw [List.count_flatMap]
  by_cases ha : key a < B
  · have hsum : ((List.range B).map fun b ↦ (L.filter fun k ↦ key k == b).count a).sum =
        (L.filter fun k ↦ key k == key a).count a := by
      have hsingle : ∀ (R : List ℕ), R.Nodup →
          (R.map fun b ↦ (L.filter fun k ↦ key k == b).count a).sum =
            if key a ∈ R then (L.filter fun k ↦ key k == key a).count a else 0 := by
        intro R
        induction R with
        | nil => intro _; simp
        | cons x tl ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, ih hnd.2]
          by_cases hxt : x = key a
          · subst hxt
            simp only [List.mem_cons, true_or, ↓reduceIte, hnd.1, Nat.add_zero]
          · have h0 : (L.filter fun k ↦ key k == x).count a = 0 := by
              rw [List.count_eq_zero, List.mem_filter]
              rintro ⟨_, hbeq⟩
              simp only [beq_iff_eq] at hbeq
              exact hxt hbeq.symm
            rw [h0, Nat.zero_add]
            simp only [List.mem_cons, Ne.symm hxt, false_or]
      have h1 := hsingle (List.range B) List.nodup_range
      simpa [List.mem_range, ha] using h1
    simp only [Function.comp_def, hsum, List.count_filter, beq_self_eq_true]
  · have hzero : L.count a = 0 := by
      rw [List.count_eq_zero]; intro hmem; exact ha (hB a hmem)
    rw [hzero]
    apply List.sum_eq_zero
    intro c hc
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨b, _, rfl⟩ := hc
    simp only [Function.comp_def]
    rw [List.count_eq_zero]
    intro hmem
    exact ha (hB a (List.mem_filter.mp hmem).1)

private theorem bucketSortList_length {B : ℕ} {key : ℕ → ℕ} {L : List ℕ}
    (hB : ∀ x ∈ L, key x < B) : (bucketSortList B key L).length = L.length :=
  (bucketSortList_perm hB).length_eq

private theorem bucketSortList_pairwise {B : ℕ} {key : ℕ → ℕ} {L : List ℕ} :
    (bucketSortList B key L).Pairwise (fun x y ↦ key x ≤ key y) := by
  unfold bucketSortList
  rw [List.pairwise_flatMap]
  refine ⟨fun b _ ↦ ?_, ?_⟩
  · exact List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ by
      have hi' := (List.mem_filter.mp (List.getElem_mem hi)).2
      have hj' := (List.mem_filter.mp (List.getElem_mem hj)).2
      simp only [beq_iff_eq] at hi' hj'; omega
  · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro b₁ b₂ _ _ hlt x hx y hy
    have hx' := (List.mem_filter.mp hx).2
    have hy' := (List.mem_filter.mp hy).2
    simp only [beq_iff_eq] at hx' hy'; omega

private theorem bucketSortList_stable {B : ℕ} {key1 key2 : ℕ → ℕ} {L : List ℕ}
    (h1 : L.Pairwise (fun x y ↦ key1 x ≤ key1 y)) :
    (bucketSortList B key2 L).Pairwise
      (fun x y ↦ key2 x < key2 y ∨ (key2 x = key2 y ∧ key1 x ≤ key1 y)) := by
  unfold bucketSortList
  rw [List.pairwise_flatMap]
  refine ⟨fun b _ ↦ ?_, ?_⟩
  · have hpf : (L.filter fun k ↦ key2 k == b).Pairwise (fun x y ↦ key1 x ≤ key1 y) :=
      h1.filter _
    exact List.Pairwise.imp_of_mem (fun {x y} hx hy hxy ↦ by
      have hx' := (List.mem_filter.mp hx).2
      have hy' := (List.mem_filter.mp hy).2
      simp only [beq_iff_eq] at hx' hy'
      exact Or.inr ⟨hx'.trans hy'.symm, hxy⟩) hpf
  · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro b₁ b₂ _ _ hlt x hx y hy
    have hx' := (List.mem_filter.mp hx).2
    have hy' := (List.mem_filter.mp hy).2
    simp only [beq_iff_eq] at hx' hy'
    exact Or.inl (by omega)

private theorem bucketSortList_congr {B : ℕ} {k1 k2 : ℕ → ℕ} {L : List ℕ}
    (h : ∀ x ∈ L, k1 x = k2 x) : bucketSortList B k1 L = bucketSortList B k2 L := by
  unfold bucketSortList
  exact List.flatMap_congr fun _ _ ↦ List.filter_congr fun x hx ↦ by rw [h x hx]

private theorem range_flatMap_filter_length (key : ℕ → ℕ) (L : List ℕ) (m : ℕ) :
    ((List.range m).flatMap fun u ↦ L.filter fun k ↦ key k == u).length =
      (L.filter fun k ↦ decide (key k < m)).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
    exact (filter_lt_succ_length key m L).symm

private theorem range_split_at {B b : ℕ} (hb : b < B) :
    List.range B = List.range b ++ b :: (List.range (B - (b + 1))).map (b + 1 + ·) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 _
    rw [List.getElem_range]
    by_cases hib : i < b
    · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range]
      by_cases hieq : i = b
      · subst hieq; simp
      · have hpos : ∃ d, i - b = d + 1 := ⟨i - b - 1, by omega⟩
        obtain ⟨d, hd⟩ := hpos
        simp [hd]; omega

private theorem bucketSortList_getElem_offset {B : ℕ} {key : ℕ → ℕ} {L : List ℕ}
    {b r : ℕ} (hb : b < B) (hr : r < (L.filter fun k ↦ key k == b).length) :
    let off := (L.filter fun k ↦ decide (key k < b)).length
    off + r < (bucketSortList B key L).length ∧
    (bucketSortList B key L)[off + r]'(by
      unfold bucketSortList
      rw [range_split_at hb, List.flatMap_append, List.flatMap_cons, List.length_append,
        List.length_append, range_flatMap_filter_length]
      omega) = (L.filter fun k ↦ key k == b)[r]'hr := by
  have hlt :
      (L.filter fun k ↦ decide (key k < b)).length + r < (bucketSortList B key L).length := by
    unfold bucketSortList
    rw [range_split_at hb, List.flatMap_append, List.flatMap_cons, List.length_append,
      List.length_append, range_flatMap_filter_length]
    omega
  refine ⟨hlt, ?_⟩
  have heq_list : bucketSortList B key L =
      ((List.range b).flatMap fun u ↦ L.filter fun k ↦ key k == u) ++
      ((L.filter fun k ↦ key k == b) ++
        (((List.range (B - (b + 1))).map (b + 1 + ·)).flatMap
          fun u ↦ L.filter fun k ↦ key k == u)) := by
    unfold bucketSortList; rw [range_split_at hb, List.flatMap_append, List.flatMap_cons]
  have hget : (bucketSortList B key L)[(L.filter fun k ↦ decide (key k < b)).length + r]'hlt =
      (((List.range b).flatMap fun u ↦ L.filter fun k ↦ key k == u) ++
        ((L.filter fun k ↦ key k == b) ++
          (((List.range (B - (b + 1))).map (b + 1 + ·)).flatMap
            fun u ↦ L.filter fun k ↦ key k == u)))[
        (L.filter fun k ↦ decide (key k < b)).length + r]'(by rw [← heq_list]; exact hlt) := by
    simp only [heq_list]
  rw [hget, List.getElem_append_right (by rw [range_flatMap_filter_length]; omega),
    List.getElem_append_left (by rw [range_flatMap_filter_length]; omega)]
  congr 1; rw [range_flatMap_filter_length]; omega

/-! ## Word RAM 2-Pass LSD Radix Sort (`countingSortPassProg`, `radixSortIdxProg`) -/

/-- Step 1 of `countingSortPassProg`: zeros `cnt[b]`. -/
@[expose] def csZeroStep (p : ℕ × ℕ) : Memory.Prog ℕ :=
  let (cnt, b) := p
  do
    Memory.write (cnt + b) 0
    pure (b + 1)

/-- Step 2 of `countingSortPassProg`: tallies bucket frequency for `inArr[j]`. -/
@[expose] def csCountStep (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((((Zval, B), (inArr, cnt)), mode), j) := p
  do
    let k ← Memory.read (inArr + j)
    let zv ← Memory.read (Zval + k)
    let d := if mode = 0 then zv % B else zv / B
    let c ← Memory.read (cnt + d)
    Memory.write (cnt + d) (c + 1)
    pure (j + 1)

/-- Step 3 of `countingSortPassProg`: computes exclusive prefix sums in `cnt[0 .. B)`. -/
@[expose] def csPrefixStep (p : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (cnt, (b, sum)) := p
  do
    let c ← Memory.read (cnt + b)
    Memory.write (cnt + b) sum
    pure (b + 1, sum + c)

/-- Step 4 of `countingSortPassProg`: scatters `inArr[j]` into `outArr[cnt[d]]`. -/
@[expose] def csScatterStep (p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))) × ℕ) : Memory.Prog ℕ :=
  let (((((Zval, B), (inArr, outArr)), (cnt, mode))), j) := p
  do
    let k ← Memory.read (inArr + j)
    let zv ← Memory.read (Zval + k)
    let d := if mode = 0 then zv % B else zv / B
    let pos ← Memory.read (cnt + d)
    Memory.write (outArr + pos) k
    Memory.write (cnt + d) (pos + 1)
    pure (j + 1)

/-- Single stable counting-sort pass (`O(M + B)` time): stably sorts `inArr[0 .. M)` into
`outArr[0 .. M)` using scratch array `cnt[0 .. B)` by key `Zval[k] % B` (`mode = 0`) or
`Zval[k] / B` (`mode = 1`). -/
@[expose] def countingSortPassProg (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) : Memory.Prog Unit :=
  let (((Zval, B), (inArr, outArr)), ((cnt, M), mode)) := d
  do
    let _ ← iterate csZeroStep cnt B 0
    let _ ← iterate csCountStep (((Zval, B), (inArr, cnt)), mode) M 0
    let _ ← iterate csPrefixStep cnt B (0, 0)
    let _ ← iterate csScatterStep ((((Zval, B), (inArr, outArr)), (cnt, mode))) M 0
    pure ()

/-- Init step of `radixSortIdxProg`: sets `ord[j] := j`. -/
@[expose] def initRangeStep (p : ℕ × ℕ) : Memory.Prog ℕ :=
  let (ord, j) := p
  do
    Memory.write (ord + j) j
    pure (j + 1)

/-- Initializes `ord[0 .. M)` with `ord[j] = j` in `O(M)` time. -/
@[expose] def initRangeProg (d : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate initRangeStep d.1 d.2 0

/-- 2-pass LSD radix sort of `0 .. M - 1` by `Zval[0 .. M - 1]` with radix `B` (`∀ k < M,
Zval[k] < B * B`). Allocates `cnt[0..B)`, `tmp[0..M)`, `ord[0..M)`, and returns `ord`. -/
@[expose] def radixSortIdxProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((Zval, M), B) := d
  do
    let cnt ← Memory.alloc B
    let tmp ← Memory.alloc M
    let ord ← Memory.alloc M
    let _ ← iterate initRangeStep ord M 0
    countingSortPassProg (((Zval, B), (ord, tmp)), ((cnt, M), 0))
    countingSortPassProg (((Zval, B), (tmp, ord)), ((cnt, M), 1))
    pure ord

private theorem csZero_mem (cnt B : ℕ) (s : Memory.State) :
    let s1 := (Memory.spec 0).clientState s (iterate csZeroStep cnt B 0)
    s1.frontier = s.frontier ∧
    (∀ a, a < cnt ∨ cnt + B ≤ a → s1.mem a = s.mem a) ∧
    (∀ u < B, s1.mem (cnt + u) = 0) := by
  have hg : ∀ rem b (sc : Memory.State), b + rem ≤ B → sc.frontier = s.frontier →
      (∀ a, a < cnt ∨ cnt + B ≤ a → sc.mem a = s.mem a) → (∀ u < b, sc.mem (cnt + u) = 0) →
      let sEnd := (Memory.spec 0).clientState sc (iterate csZeroStep cnt rem b)
      sEnd.frontier = s.frontier ∧
      (∀ a, a < cnt ∨ cnt + B ≤ a → sEnd.mem a = s.mem a) ∧
      (∀ u < b + rem, sEnd.mem (cnt + u) = 0) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ _ hfr hp hz; simp only [iterate, Nat.add_zero]; exact ⟨hfr, hp, hz⟩
    | succ rem ih =>
      intro b sc hbr hfr hp hz
      have hst : (Memory.spec 0).clientState sc (csZeroStep (cnt, b)) =
          ⟨Function.update sc.mem (cnt + b) 0, sc.frontier⟩ := by
        unfold csZeroStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sc (csZeroStep (cnt, b)) = b + 1 := by
        unfold csZeroStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      rw [show iterate csZeroStep cnt (rem + 1) b =
            csZeroStep (cnt, b) >>= iterate csZeroStep cnt rem from rfl,
          StateTransitionSpec.clientState_bind, hst, hres]
      have h' := ih (b + 1) ⟨Function.update sc.mem (cnt + b) 0, sc.frontier⟩ (by omega) hfr
        (fun a ha ↦ by dsimp only; rw [Function.update_of_ne (by omega)]; exact hp a ha)
        (fun u hu ↦ by
          dsimp only
          by_cases hub : u = b
          · subst hub; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hz u (by omega))
      exact ⟨h'.1, h'.2.1, fun u hu ↦ h'.2.2 u (by omega)⟩
  have hB := hg B 0 s (by omega) rfl (fun _ _ ↦ rfl) (fun _ h ↦ by omega)
  exact ⟨hB.1, hB.2.1, fun u hu ↦ hB.2.2 u (by omega)⟩

private theorem csCount_mem {Zval B inArr cnt M mode : ℕ} {s : Memory.State}
    (hdisj_cnt_in : cnt + B ≤ inArr ∨ inArr + M ≤ cnt)
    (hdisj_cnt_Z : cnt + B ≤ Zval ∨ Zval + M ≤ cnt)
    (hin_lt : ∀ j < M, s.mem (inArr + j) < M)
    (hkey_lt : ∀ k < M, (if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B) < B) :
    let key : ℕ → ℕ := fun k ↦ if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B
    let inList : List ℕ := List.ofFn fun j : Fin M ↦ s.mem (inArr + j.val)
    let s1 := (Memory.spec 0).clientState s (iterate csZeroStep cnt B 0)
    let s2 := (Memory.spec 0).clientState s1
      (iterate csCountStep (((Zval, B), (inArr, cnt)), mode) M 0)
    s2.frontier = s.frontier ∧
    (∀ a, a < cnt ∨ cnt + B ≤ a → s2.mem a = s.mem a) ∧
    (∀ b < B, s2.mem (cnt + b) = (inList.filter fun k ↦ key k == b).length) := by
  set key : ℕ → ℕ := fun k ↦ if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B
  set inList : List ℕ := List.ofFn fun j : Fin M ↦ s.mem (inArr + j.val)
  have hinList_len : inList.length = M := by simp [inList]
  have h1 := csZero_mem cnt B s
  have hg : ∀ rem j (sc : Memory.State), j + rem ≤ M → sc.frontier = s.frontier →
      (∀ a, a < cnt ∨ cnt + B ≤ a → sc.mem a = s.mem a) →
      (∀ b < B, sc.mem (cnt + b) = ((inList.take j).filter fun k ↦ key k == b).length) →
      let sEnd := (Memory.spec 0).clientState sc
        (iterate csCountStep (((Zval, B), (inArr, cnt)), mode) rem j)
      sEnd.frontier = s.frontier ∧
      (∀ a, a < cnt ∨ cnt + B ≤ a → sEnd.mem a = s.mem a) ∧
      (∀ b < B, sEnd.mem (cnt + b) =
        ((inList.take (j + rem)).filter fun k ↦ key k == b).length) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ _ hfr hp hc; simp only [iterate, Nat.add_zero]; exact ⟨hfr, hp, hc⟩
    | succ rem ih =>
      intro j sc hjr hfr hp hc
      set k := s.mem (inArr + j)
      have hst_s : (Memory.spec 0).clientState sc
          (csCountStep ((((Zval, B), (inArr, cnt)), mode), j)) =
          ⟨Function.update sc.mem (cnt + key k) (sc.mem (cnt + key k) + 1), sc.frontier⟩ := by
        unfold csCountStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          hp (inArr + j) (by omega), StateTransitionSpec.clientState_bind, clientState_read,
          clientResult_read, hp (Zval + k) (by have := hin_lt j (by omega); omega),
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres_s : (Memory.spec 0).clientResult sc
          (csCountStep ((((Zval, B), (inArr, cnt)), mode), j)) = j + 1 := by
        unfold csCountStep; dsimp only
        simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have htk : inList.take (j + 1) = inList.take j ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by rw [hinList_len]; omega)]; simp [inList, k]
      rw [show iterate csCountStep (((Zval, B), (inArr, cnt)), mode) (rem + 1) j =
            csCountStep ((((Zval, B), (inArr, cnt)), mode), j) >>=
              iterate csCountStep (((Zval, B), (inArr, cnt)), mode) rem from rfl,
          StateTransitionSpec.clientState_bind, hst_s, hres_s]
      have h' := ih (j + 1)
        ⟨Function.update sc.mem (cnt + key k) (sc.mem (cnt + key k) + 1), sc.frontier⟩
        (by omega) hfr
        (fun a ha ↦ by
          dsimp only
          rw [Function.update_of_ne (by
            have hlt_k := hkey_lt k (hin_lt j (by omega)); dsimp only [key]; omega)]
          exact hp a ha)
        (fun b hb ↦ by
          dsimp only
          rw [htk, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
          by_cases hbd : b = key k
          · subst hbd; rw [Function.update_self, hc _ hb]; simp
          · rw [Function.update_of_ne (by omega), hc b hb]
            simp [beq_false_of_ne (Ne.symm hbd)])
      exact ⟨h'.1, h'.2.1, fun b hb ↦ by
        simpa only [show j + 1 + rem = j + (rem + 1) by omega] using h'.2.2 b hb⟩
  have hM := hg M 0 _ (by omega) h1.1 h1.2.1 (fun b hb ↦ by simpa using h1.2.2 b hb)
  exact ⟨hM.1, hM.2.1, fun b hb ↦ by
    have hEq := hM.2.2 b hb
    rw [Nat.zero_add, List.take_of_length_le hinList_len.le] at hEq
    exact hEq⟩

private theorem csPrefix_mem {Zval B inArr cnt M mode : ℕ} {s : Memory.State}
    (hdisj_cnt_in : cnt + B ≤ inArr ∨ inArr + M ≤ cnt)
    (hdisj_cnt_Z : cnt + B ≤ Zval ∨ Zval + M ≤ cnt)
    (hin_lt : ∀ j < M, s.mem (inArr + j) < M)
    (hkey_lt : ∀ k < M, (if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B) < B) :
    let key : ℕ → ℕ := fun k ↦ if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B
    let inList : List ℕ := List.ofFn fun j : Fin M ↦ s.mem (inArr + j.val)
    let s1 := (Memory.spec 0).clientState s (iterate csZeroStep cnt B 0)
    let s2 := (Memory.spec 0).clientState s1
      (iterate csCountStep (((Zval, B), (inArr, cnt)), mode) M 0)
    let s3 := (Memory.spec 0).clientState s2 (iterate csPrefixStep cnt B (0, 0))
    s3.frontier = s.frontier ∧
    (∀ a, a < cnt ∨ cnt + B ≤ a → s3.mem a = s.mem a) ∧
    (∀ b < B, s3.mem (cnt + b) = (inList.filter fun k ↦ decide (key k < b)).length) := by
  set key : ℕ → ℕ := fun k ↦ if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B
  set inList : List ℕ := List.ofFn fun j : Fin M ↦ s.mem (inArr + j.val)
  have h2 := csCount_mem hdisj_cnt_in hdisj_cnt_Z hin_lt hkey_lt
  have hg : ∀ rem b (sc : Memory.State), b + rem ≤ B → sc.frontier = s.frontier →
      (∀ a, a < cnt ∨ cnt + B ≤ a → sc.mem a = s.mem a) →
      (∀ u < b, sc.mem (cnt + u) = (inList.filter fun k ↦ decide (key k < u)).length) →
      (∀ u, b ≤ u → u < B → sc.mem (cnt + u) = (inList.filter fun k ↦ key k == u).length) →
      let sum0 := (inList.filter fun k ↦ decide (key k < b)).length
      let sEnd := (Memory.spec 0).clientState sc (iterate csPrefixStep cnt rem (b, sum0))
      sEnd.frontier = s.frontier ∧
      (∀ a, a < cnt ∨ cnt + B ≤ a → sEnd.mem a = s.mem a) ∧
      (∀ u < b + rem, sEnd.mem (cnt + u) =
        (inList.filter fun k ↦ decide (key k < u)).length) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ _ hfr hp hd _; simp only [iterate, Nat.add_zero]; exact ⟨hfr, hp, hd⟩
    | succ rem ih =>
      intro b sc hbr hfr hp hd ht
      set sum0 := (inList.filter fun k ↦ decide (key k < b)).length
      have hst_p : (Memory.spec 0).clientState sc (csPrefixStep (cnt, (b, sum0))) =
          ⟨Function.update sc.mem (cnt + b) sum0, sc.frontier⟩ := by
        unfold csPrefixStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres_p : (Memory.spec 0).clientResult sc (csPrefixStep (cnt, (b, sum0))) =
          (b + 1, (inList.filter fun k ↦ decide (key k < b + 1)).length) := by
        unfold csPrefixStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
          ht b le_rfl (by omega), filter_lt_succ_length]
      dsimp only
      rw [show iterate csPrefixStep cnt (rem + 1) (b, sum0) =
            csPrefixStep (cnt, (b, sum0)) >>= iterate csPrefixStep cnt rem from rfl,
          StateTransitionSpec.clientState_bind, hst_p, hres_p]
      have h' := ih (b + 1) ⟨Function.update sc.mem (cnt + b) sum0, sc.frontier⟩ (by omega) hfr
        (fun a ha ↦ by dsimp only; rw [Function.update_of_ne (by omega)]; exact hp a ha)
        (fun u hu ↦ by
          dsimp only
          by_cases hub : u = b
          · subst hub; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hd u (by omega))
        (fun u hu1 hu2 ↦ by
          dsimp only; rw [Function.update_of_ne (by omega)]; exact ht u (by omega) hu2)
      exact ⟨h'.1, h'.2.1, fun u hu ↦ h'.2.2 u (by omega)⟩
  have hB := hg B 0 _ (by omega) h2.1 h2.2.1 (fun _ h ↦ by omega) (fun u _ hu ↦ h2.2.2 u hu)
  have hsum0_zero : (inList.filter fun k ↦ decide (key k < 0)).length = 0 := by simp
  dsimp only at hB
  rw [hsum0_zero] at hB
  exact ⟨hB.1, hB.2.1, fun u hu ↦ hB.2.2 u (by omega)⟩

/-- Memory effect of initializing `ord[0 .. M)` with `ord[u] = u`. -/
theorem initRange_mem (ord M : ℕ) (s : Memory.State) :
    let sEnd := (Memory.spec 0).clientState s (iterate initRangeStep ord M 0)
    sEnd.frontier = s.frontier ∧
    (∀ a, a < ord ∨ ord + M ≤ a → sEnd.mem a = s.mem a) ∧
    (∀ u < M, sEnd.mem (ord + u) = u) := by
  have hg : ∀ rem j (sc : Memory.State), j + rem ≤ M → sc.frontier = s.frontier →
      (∀ a, a < ord ∨ ord + M ≤ a → sc.mem a = s.mem a) → (∀ u < j, sc.mem (ord + u) = u) →
      let sEnd := (Memory.spec 0).clientState sc (iterate initRangeStep ord rem j)
      sEnd.frontier = s.frontier ∧
      (∀ a, a < ord ∨ ord + M ≤ a → sEnd.mem a = s.mem a) ∧
      (∀ u < j + rem, sEnd.mem (ord + u) = u) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ _ hfr hp hi; simp only [iterate, Nat.add_zero]; exact ⟨hfr, hp, hi⟩
    | succ rem ih =>
      intro j sc hjr hfr hp hi
      have hst : (Memory.spec 0).clientState sc (initRangeStep (ord, j)) =
          ⟨Function.update sc.mem (ord + j) j, sc.frontier⟩ := by
        unfold initRangeStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sc (initRangeStep (ord, j)) = j + 1 := by
        unfold initRangeStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      rw [show iterate initRangeStep ord (rem + 1) j =
            initRangeStep (ord, j) >>= iterate initRangeStep ord rem from rfl,
          StateTransitionSpec.clientState_bind, hst, hres]
      have h' := ih (j + 1) ⟨Function.update sc.mem (ord + j) j, sc.frontier⟩ (by omega) hfr
        (fun a ha ↦ by dsimp only; rw [Function.update_of_ne (by omega)]; exact hp a ha)
        (fun u hu ↦ by
          dsimp only; by_cases huj : u = j
          · subst huj; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hi u (by omega))
      exact ⟨h'.1, h'.2.1, fun u hu ↦ h'.2.2 u (by omega)⟩
  have hM := hg M 0 s (by omega) rfl (fun _ _ ↦ rfl) (fun _ h ↦ by omega)
  exact ⟨hM.1, hM.2.1, fun u hu ↦ hM.2.2 u (by omega)⟩

/-- Validity and cost specification of `iterate initRangeStep ord M 0`. -/
theorem initRange_spec {w ord M : ℕ} {s : Memory.State}
    (hfront : ord + M ≤ s.frontier) (hfit : Fits w (ord + M + 1)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate initRangeStep ord M 0)) ∧
    memoryCost (iterate initRangeStep ord M 0) s ≤ M := by
  have hg : ∀ rem j (sc : Memory.State), j + rem ≤ M → sc.frontier = s.frontier →
      (Memory.spec w).ValidHistory sc
        ((Memory.spec w).clientHistory sc (iterate initRangeStep ord rem j)) ∧
      memoryCost (iterate initRangeStep ord rem j) sc ≤ rem := by
    intro rem; induction rem with
    | zero => intro _ _ _ _; exact ⟨validHistory_pure w _ _, by simp [iterate, memoryCost_pure]⟩
    | succ rem ih =>
      intro j sc hjr hfr
      have hhv := validHistory_write_bind (w := w) (s := sc) (a := ord + j) (v := j)
        (q := fun _ ↦ pure (j + 1)) (by omega) (hfit.of_le (by omega)) (validHistory_pure w _ _)
      have hst : (Memory.spec 0).clientState sc (initRangeStep (ord, j)) =
          ⟨Function.update sc.mem (ord + j) j, sc.frontier⟩ := by
        unfold initRangeStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sc (initRangeStep (ord, j)) = j + 1 := by
        unfold initRangeStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hcost : memoryCost (initRangeStep (ord, j)) sc = 1 := by
        unfold initRangeStep; dsimp only; rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      have ih' := ih (j + 1) ⟨Function.update sc.mem (ord + j) j, sc.frontier⟩ (by omega) hfr
      rw [show iterate initRangeStep ord (rem + 1) j =
            initRangeStep (ord, j) >>= iterate initRangeStep ord rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
        by rw [memoryCost_bind', hcost, hst, hres]; have := ih'.2; omega⟩
  exact hg M 0 s (by omega) rfl

/-- Uniform `Realizes .exact` certificate for `initRangeProg` (`work = M`). -/
theorem realizes_initRangeProg :
    Realizes .exact initRangeProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦ 1 ≤ w ∧ Fits w (d.1 + d.2 + 1))
      (fun d _ ↦ d.2) := by
  unfold initRangeProg initRangeStep
  realize
  rcases d with ⟨ord, M⟩; rcases h with ⟨_, hfit⟩
  apply iterationSafe_of_stepInv (I := fun rem (j : ℕ) _ ↦ j + rem = M)
  · intro rem j s' hj
    dsimp only
    refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, ?_⟩
    simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
    omega
  · exact Nat.zero_add _

private theorem countingSortPassProg_spec {w Zval B inArr outArr cnt M mode : ℕ} {s : Memory.State}
    (hB : 0 < B)
    (hfrontZ : Zval + M ≤ s.frontier) (hfrontIn : inArr + M ≤ s.frontier)
    (hfrontOut : outArr + M ≤ s.frontier) (hfrontCnt : cnt + B ≤ s.frontier)
    (hdisj_cnt_in : cnt + B ≤ inArr ∨ inArr + M ≤ cnt)
    (hdisj_cnt_Z : cnt + B ≤ Zval ∨ Zval + M ≤ cnt)
    (hdisj_cnt_out : cnt + B ≤ outArr ∨ outArr + M ≤ cnt)
    (hdisj_out_in : outArr + M ≤ inArr ∨ inArr + M ≤ outArr)
    (hdisj_out_Z : outArr + M ≤ Zval ∨ Zval + M ≤ outArr)
    (hin_lt : ∀ j < M, s.mem (inArr + j) < M)
    (hkey_lt : ∀ k < M, (if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B) < B)
    (hfitM : Fits w (M + 1)) :
    let d := (((Zval, B), (inArr, outArr)), ((cnt, M), mode))
    let key : ℕ → ℕ := fun k ↦ if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B
    let inList : List ℕ := List.ofFn fun j : Fin M ↦ s.mem (inArr + j.val)
    let s' := (Memory.spec 0).clientState s (countingSortPassProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (countingSortPassProg d)) ∧
    memoryCost (countingSortPassProg d) s ≤ 3 * B + 10 * M ∧
    s'.frontier = s.frontier ∧
    (∀ a, (a < cnt ∨ cnt + B ≤ a) → (a < outArr ∨ outArr + M ≤ a) → s'.mem a = s.mem a) ∧
    ∀ i (hi : i < M),
      s'.mem (outArr + i) = (bucketSortList B key inList)[i]'(by
        rw [bucketSortList_length]
        · simpa [inList] using hi
        · intro x hx
          simp only [inList, List.mem_ofFn] at hx
          obtain ⟨j, rfl⟩ := hx
          exact hkey_lt _ (hin_lt j.val j.isLt)) := by
  set key : ℕ → ℕ := fun k ↦ if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B
  set inList : List ℕ := List.ofFn fun j : Fin M ↦ s.mem (inArr + j.val)
  have hinList_len : inList.length = M := by simp [inList]
  have hinList_get : ∀ j (hj : j < M),
      inList[j]'(by rw [hinList_len]; exact hj) = s.mem (inArr + j) := by
    intro j hj; simp [inList]
  have hinList_key : ∀ x ∈ inList, key x < B := by
    intro x hx; simp only [inList, List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
    exact hkey_lt _ (hin_lt j.val j.isLt)
  -- Phase 1: zero `cnt[0 .. B)`.
  have hp1 : ∀ rem b (sCur : Memory.State), b + rem ≤ B → sCur.frontier = s.frontier →
      (Memory.spec w).ValidHistory sCur
        ((Memory.spec w).clientHistory sCur (iterate csZeroStep cnt rem b)) ∧
      memoryCost (iterate csZeroStep cnt rem b) sCur ≤ rem := by
    intro rem; induction rem with
    | zero => intro _ _ _ _; exact ⟨validHistory_pure w _ _, by simp [iterate, memoryCost_pure]⟩
    | succ rem ih =>
      intro b sCur hbrem hfr
      have hhv : (Memory.spec w).ValidHistory sCur
          ((Memory.spec w).clientHistory sCur (csZeroStep (cnt, b))) :=
        validHistory_write_bind (by omega) (hfitM.of_le (Nat.zero_le _)) (validHistory_pure w _ _)
      have hst : (Memory.spec 0).clientState sCur (csZeroStep (cnt, b)) =
          ⟨Function.update sCur.mem (cnt + b) 0, sCur.frontier⟩ := by
        unfold csZeroStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sCur (csZeroStep (cnt, b)) = b + 1 := by
        unfold csZeroStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hcost : memoryCost (csZeroStep (cnt, b)) sCur = 1 := by
        unfold csZeroStep; dsimp only
        rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      have ih' := ih (b + 1) ⟨Function.update sCur.mem (cnt + b) 0, sCur.frontier⟩ (by omega) hfr
      rw [show iterate csZeroStep cnt (rem + 1) b =
            csZeroStep (cnt, b) >>= iterate csZeroStep cnt rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
        by rw [memoryCost_bind', hcost, hst, hres]; have := ih'.2; omega⟩
  have h1 := hp1 B 0 s (by omega) rfl
  have h1m := csZero_mem cnt B s
  set s1 := (Memory.spec 0).clientState s (iterate csZeroStep cnt B 0)
  -- Phase 2: count frequencies into `cnt[0 .. B)`.
  have hp2 : ∀ rem j (sCur : Memory.State), j + rem ≤ M → sCur.frontier = s.frontier →
      (∀ a, a < cnt ∨ cnt + B ≤ a → sCur.mem a = s.mem a) →
      (∀ b < B, sCur.mem (cnt + b) ≤ j) →
      let p := iterate csCountStep (((Zval, B), (inArr, cnt)), mode) rem j
      (Memory.spec w).ValidHistory sCur ((Memory.spec w).clientHistory sCur p) ∧
      memoryCost p sCur ≤ 4 * rem := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _; exact ⟨validHistory_pure w _ _, by simp [iterate, memoryCost_pure]⟩
    | succ rem ih =>
      intro j sCur hjrem hfr hpre hcnt
      set k := s.mem (inArr + j)
      have hk_lt : k < M := hin_lt j (by omega)
      have hread_in : sCur.mem (inArr + j) = k := hpre _ (by omega)
      have hread_Z : sCur.mem (Zval + k) = s.mem (Zval + k) := hpre _ (by omega)
      set d := key k
      have hd_lt : d < B := hkey_lt k hk_lt
      have hcnt_le : sCur.mem (cnt + d) ≤ j := hcnt d hd_lt
      have hhv : (Memory.spec w).ValidHistory sCur
          ((Memory.spec w).clientHistory sCur
            (csCountStep ((((Zval, B), (inArr, cnt)), mode), j))) := by
        unfold csCountStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        rw [hread_in]
        refine validHistory_read_bind (by omega) ?_
        rw [hread_Z]
        change (Memory.spec w).ValidHistory sCur
          ((Memory.spec w).clientHistory sCur
            (do let c ← Memory.read (cnt + d)
                Memory.write (cnt + d) (c + 1)
                pure (j + 1)))
        refine validHistory_read_bind (by omega) ?_
        exact validHistory_write_bind (by omega) (hfitM.of_le (by omega)) (validHistory_pure w _ _)
      have hst : (Memory.spec 0).clientState sCur
          (csCountStep ((((Zval, B), (inArr, cnt)), mode), j)) =
          ⟨Function.update sCur.mem (cnt + d) (sCur.mem (cnt + d) + 1), sCur.frontier⟩ := by
        unfold csCountStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          hread_in, StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          hread_Z, StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sCur
          (csCountStep ((((Zval, B), (inArr, cnt)), mode), j)) = j + 1 := by
        unfold csCountStep; dsimp only
        simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hcost : memoryCost (csCountStep ((((Zval, B), (inArr, cnt)), mode), j)) sCur = 4 := by
        unfold csCountStep; dsimp only
        simp only [memoryCost_bind', memoryCost_read, memoryCost_write, memoryCost_pure]
      have ih' := ih (j + 1)
        ((Memory.spec 0).clientState sCur (csCountStep ((((Zval, B), (inArr, cnt)), mode), j)))
        (by omega) (by rw [hst]; exact hfr)
        (fun a ha ↦ by rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hpre a ha)
        (fun b hb ↦ by
          rw [hst]; dsimp only
          by_cases hbd : b = d
          · subst hbd; rw [Function.update_self]; omega
          · rw [Function.update_of_ne (by omega)]; have := hcnt b hb; omega)
      rw [show iterate csCountStep (((Zval, B), (inArr, cnt)), mode) (rem + 1) j =
            csCountStep ((((Zval, B), (inArr, cnt)), mode), j) >>=
              iterate csCountStep (((Zval, B), (inArr, cnt)), mode) rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hres]; exact ih'.1),
        by rw [memoryCost_bind', hcost, hres]; have := ih'.2; omega⟩
  have h2 := hp2 M 0 s1 (by omega) h1m.1 h1m.2.1 (fun b hb ↦ by rw [h1m.2.2 b hb])
  have h2m := csCount_mem hdisj_cnt_in hdisj_cnt_Z hin_lt hkey_lt
  set s2 := (Memory.spec 0).clientState s1
    (iterate csCountStep (((Zval, B), (inArr, cnt)), mode) M 0)
  -- Phase 3: exclusive prefix sums in `cnt[0 .. B)`.
  have hp3 : ∀ rem b (sCur : Memory.State), b + rem ≤ B → sCur.frontier = s.frontier →
      (∀ u, b ≤ u → u < B → sCur.mem (cnt + u) = (inList.filter fun k ↦ key k == u).length) →
      let sum0 := (inList.filter fun k ↦ decide (key k < b)).length
      let p := iterate csPrefixStep cnt rem (b, sum0)
      (Memory.spec w).ValidHistory sCur ((Memory.spec w).clientHistory sCur p) ∧
      memoryCost p sCur ≤ 2 * rem := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _; exact ⟨validHistory_pure w _ _, by simp [iterate, memoryCost_pure]⟩
    | succ rem ih =>
      intro b sCur hbrem hfr htodo
      set sum0 := (inList.filter fun k ↦ decide (key k < b)).length
      have hsum_le : sum0 ≤ M := (List.length_filter_le _ _).trans (by rw [hinList_len])
      have hcb : sCur.mem (cnt + b) = (inList.filter fun k ↦ key k == b).length :=
        htodo b le_rfl (by omega)
      have hhv : (Memory.spec w).ValidHistory sCur
          ((Memory.spec w).clientHistory sCur (csPrefixStep (cnt, (b, sum0)))) :=
        validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (hfitM.of_le (by omega)) (validHistory_pure w _ _))
      have hst : (Memory.spec 0).clientState sCur (csPrefixStep (cnt, (b, sum0))) =
          ⟨Function.update sCur.mem (cnt + b) sum0, sCur.frontier⟩ := by
        unfold csPrefixStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sCur (csPrefixStep (cnt, (b, sum0))) =
          (b + 1, (inList.filter fun k ↦ decide (key k < b + 1)).length) := by
        unfold csPrefixStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
          hcb, filter_lt_succ_length]
      have hcost : memoryCost (csPrefixStep (cnt, (b, sum0))) sCur = 2 := by
        unfold csPrefixStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_write, memoryCost_pure]
      have ih' := ih (b + 1) ⟨Function.update sCur.mem (cnt + b) sum0, sCur.frontier⟩ (by omega) hfr
        (fun u hu1 hu2 ↦ by
          dsimp only; rw [Function.update_of_ne (by omega)]; exact htodo u (by omega) hu2)
      dsimp only
      rw [show iterate csPrefixStep cnt (rem + 1) (b, sum0) =
            csPrefixStep (cnt, (b, sum0)) >>= iterate csPrefixStep cnt rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
        by rw [memoryCost_bind', hcost, hst, hres]; have := ih'.2; omega⟩
  have h3 := hp3 B 0 s2 (by omega) h2m.1 (fun u _ hu ↦ h2m.2.2 u hu)
  have hsum0_zero : (inList.filter fun k ↦ decide (key k < 0)).length = 0 := by simp
  dsimp only at h3
  rw [hsum0_zero] at h3
  have h3m := csPrefix_mem hdisj_cnt_in hdisj_cnt_Z hin_lt hkey_lt
  set s3 := (Memory.spec 0).clientState s2 (iterate csPrefixStep cnt B (0, 0))
  -- Phase 4: scatter `inArr[0 .. M)` into `outArr[0 .. M)`.
  have hp4 : ∀ rem j (sCur : Memory.State), j + rem ≤ M → sCur.frontier = s.frontier →
      (∀ a, (a < cnt ∨ cnt + B ≤ a) → (a < outArr ∨ outArr + M ≤ a) → sCur.mem a = s.mem a) →
      (∀ b < B, sCur.mem (cnt + b) =
        (inList.filter fun k ↦ decide (key k < b)).length +
          ((inList.take j).filter fun k ↦ key k == b).length) →
      (∀ b < B, ∀ r (hr : r < ((inList.take j).filter fun k ↦ key k == b).length),
        sCur.mem (outArr + ((inList.filter fun k ↦ decide (key k < b)).length + r)) =
          ((inList.take j).filter fun k ↦ key k == b)[r]'hr) →
      let p := iterate csScatterStep ((((Zval, B), (inArr, outArr)), (cnt, mode))) rem j
      let sEnd := (Memory.spec 0).clientState sCur p
      (Memory.spec w).ValidHistory sCur ((Memory.spec w).clientHistory sCur p) ∧
      memoryCost p sCur ≤ 5 * rem ∧
      sEnd.frontier = s.frontier ∧
      (∀ a, (a < cnt ∨ cnt + B ≤ a) → (a < outArr ∨ outArr + M ≤ a) → sEnd.mem a = s.mem a) ∧
      (∀ b < B, ∀ r (hr : r < ((inList.take (j + rem)).filter fun k ↦ key k == b).length),
        sEnd.mem (outArr + ((inList.filter fun k ↦ decide (key k < b)).length + r)) =
          ((inList.take (j + rem)).filter fun k ↦ key k == b)[r]'hr) := by
    intro rem; induction rem with
    | zero =>
      intro j sCur _ hfr hpre _ hout
      refine ⟨validHistory_pure w sCur _, by simp [iterate, memoryCost_pure], hfr, hpre, ?_⟩
      simp only [iterate, Nat.add_zero]
      exact hout
    | succ rem ih =>
      intro j sCur hjrem hfr hpre hcnt hout
      set k := s.mem (inArr + j)
      have hk_lt : k < M := hin_lt j (by omega)
      have hread_in : sCur.mem (inArr + j) = k := hpre _ (by omega) (by omega)
      have hread_Z : sCur.mem (Zval + k) = s.mem (Zval + k) := hpre _ (by omega) (by omega)
      set d := key k
      have hd_lt : d < B := hkey_lt k hk_lt
      have htake : inList.take (j + 1) = inList.take j ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by rw [hinList_len]; omega), hinList_get j (by omega)]
      set pos := sCur.mem (cnt + d)
      have hpos_eq : pos = (inList.filter fun x ↦ decide (key x < d)).length +
          ((inList.take j).filter fun x ↦ key x == d).length := hcnt d hd_lt
      have hlen_lt_full : ((inList.take j).filter fun x ↦ key x == d).length <
          (inList.filter fun x ↦ key x == d).length := by
        have hdrop : inList = inList.take (j + 1) ++ inList.drop (j + 1) :=
          (List.take_append_drop (j + 1) inList).symm
        have h1' : (inList.filter fun x ↦ key x == d).length =
            ((inList.take j).filter fun x ↦ key x == d).length + 1 +
              ((inList.drop (j + 1)).filter fun x ↦ key x == d).length := by
          conv_lhs => rw [hdrop, htake]
          simp [List.filter_append, List.length_append,
            show (key k == d) = true from beq_self_eq_true _]
          omega
        omega
      have hpos_lt : pos < M := by
        have hle := filter_lt_succ_length key d inList
        have hle_M : (inList.filter fun x ↦ decide (key x < d + 1)).length ≤ M :=
          (List.length_filter_le _ _).trans (by rw [hinList_len])
        omega
      have hhv : (Memory.spec w).ValidHistory sCur
          ((Memory.spec w).clientHistory sCur
            (csScatterStep (((((Zval, B), (inArr, outArr)), (cnt, mode))), j))) := by
        unfold csScatterStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        rw [hread_in]
        refine validHistory_read_bind (by omega) ?_
        rw [hread_Z]
        change (Memory.spec w).ValidHistory sCur
          ((Memory.spec w).clientHistory sCur
            (do let pos' ← Memory.read (cnt + d)
                Memory.write (outArr + pos') k
                Memory.write (cnt + d) (pos' + 1)
                pure (j + 1)))
        refine validHistory_read_bind (by omega) ?_
        exact validHistory_write_bind (by omega) (hfitM.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfitM.of_le (by omega))
            (validHistory_pure w _ _))
      have hst : (Memory.spec 0).clientState sCur
          (csScatterStep (((((Zval, B), (inArr, outArr)), (cnt, mode))), j)) =
          ⟨Function.update (Function.update sCur.mem (outArr + pos) k) (cnt + d) (pos + 1),
            sCur.frontier⟩ := by
        unfold csScatterStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          hread_in, StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          hread_Z, StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sCur
          (csScatterStep (((((Zval, B), (inArr, outArr)), (cnt, mode))), j)) = j + 1 := by
        unfold csScatterStep; dsimp only
        simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hcost : memoryCost
          (csScatterStep (((((Zval, B), (inArr, outArr)), (cnt, mode))), j)) sCur = 5 := by
        unfold csScatterStep; dsimp only
        simp only [memoryCost_bind', memoryCost_read, memoryCost_write, memoryCost_pure]
      have hbucket_le : ∀ b < B, ((inList.take j).filter fun x ↦ key x == b).length ≤
          (inList.filter fun x ↦ key x == b).length := fun b _ ↦ by
        have hdrop : inList = inList.take j ++ inList.drop j :=
          (List.take_append_drop j inList).symm
        conv_rhs => rw [hdrop, List.filter_append, List.length_append]
        exact Nat.le_add_right _ _
      have hmono_off : ∀ {a b : ℕ}, a ≤ b →
          (inList.filter fun x ↦ decide (key x < a)).length ≤
            (inList.filter fun x ↦ decide (key x < b)).length := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ihab => rw [filter_lt_succ_length]; omega
      have ih' := ih (j + 1)
        ((Memory.spec 0).clientState sCur
          (csScatterStep (((((Zval, B), (inArr, outArr)), (cnt, mode))), j)))
        (by omega) (by rw [hst]; exact hfr)
        (fun a ha1 ha2 ↦ by
          rw [hst]; dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hpre a ha1 ha2)
        (fun b hb ↦ by
          rw [hst]; dsimp only
          rw [htake, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
          have hkd : key k = d := rfl
          by_cases hbd : b = d
          · subst hbd; rw [Function.update_self, hkd]; simp [pos, hpos_eq]; omega
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hcnt b hb, hkd]
            simp [beq_false_of_ne (Ne.symm hbd)])
        (fun b hb r hr ↦ by
          rw [hst]; dsimp only
          have hkd : key k = d := rfl
          have hr_take : ((inList.take (j + 1)).filter fun x ↦ key x == b) =
              ((inList.take j).filter fun x ↦ key x == b) ++ if b = d then [k] else [] := by
            rw [htake, List.filter_append, List.filter_cons, List.filter_nil, hkd]
            by_cases hbd : b = d
            · subst hbd; simp
            · simp [hbd, beq_false_of_ne (Ne.symm hbd)]
          by_cases hbd : b = d
          · subst hbd
            have hr_lt : r ≤ ((inList.take j).filter fun x ↦ key x == d).length := by
              rw [hr_take] at hr; simp at hr; omega
            rcases eq_or_lt_of_le hr_lt with rfl | hrl
            · rw [Function.update_of_ne (by omega)]
              have heq_addr : outArr + ((inList.filter fun x ↦ decide (key x < d)).length +
                  ((inList.take j).filter fun x ↦ key x == d).length) = outArr + pos := by omega
              rw [heq_addr, Function.update_self]
              simp only [hr_take, ↓reduceIte]
              rw [List.getElem_append_right le_rfl]; simp
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                hout d hd_lt r hrl]
              simp only [hr_take, ↓reduceIte]
              rw [List.getElem_append_left hrl]
          · have hr' : r < ((inList.take j).filter fun x ↦ key x == b).length := by
              simpa [hr_take, hbd] using hr
            have hidx_lt : (inList.filter fun x ↦ decide (key x < b)).length + r < M := by
              have h1' := filter_lt_succ_length key b inList
              have h2' := (List.length_filter_le (fun x ↦ decide (key x < b + 1)) inList).trans
                (by rw [hinList_len])
              have h3' := hbucket_le b hb
              omega
            have hne_pos : (inList.filter fun x ↦ decide (key x < b)).length + r ≠ pos := by
              rcases lt_or_gt_of_ne hbd with hlt | hgt
              · have h1' := filter_lt_succ_length key b inList
                have h2' := hmono_off (show b + 1 ≤ d by omega)
                have h3' := hbucket_le b hb
                omega
              · have h1' := filter_lt_succ_length key d inList
                have h2' := hmono_off (show d + 1 ≤ b by omega)
                omega
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hout b hb r hr']
            simp only [hr_take, hbd, ↓reduceIte, List.append_nil])
      rw [show iterate csScatterStep ((((Zval, B), (inArr, outArr)), (cnt, mode))) (rem + 1) j =
            csScatterStep (((((Zval, B), (inArr, outArr)), (cnt, mode))), j) >>=
              iterate csScatterStep ((((Zval, B), (inArr, outArr)), (cnt, mode))) rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hres]; exact ih'.1),
        by rw [memoryCost_bind', hcost, hres]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hres]; exact ih'.2.2.1,
        fun a ha1 ha2 ↦ by
          rw [StateTransitionSpec.clientState_bind, hres]; exact ih'.2.2.2.1 a ha1 ha2,
        fun b hb r hr ↦ by
          rw [StateTransitionSpec.clientState_bind, hres]
          have h1' := ih'.2.2.2.2 b hb r
            (by simpa only [show j + 1 + rem = j + (rem + 1) by omega] using hr)
          simpa only [show j + 1 + rem = j + (rem + 1) by omega] using h1'⟩
  have h4 := hp4 M 0 s3 (by omega) h3m.1 (fun a ha _ ↦ h3m.2.1 a ha)
    (fun b hb ↦ by simpa using h3m.2.2 b hb) (fun _ _ _ h ↦ by simp at h)
  -- Assemble all 4 phases.
  unfold countingSortPassProg; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine validHistory_bind_step h1.1 ?_
    change (Memory.spec w).ValidHistory s1 _
    refine validHistory_bind_step h2.1 ?_
    change (Memory.spec w).ValidHistory s2 _
    refine validHistory_bind_step h3.1 ?_
    change (Memory.spec w).ValidHistory s3 _
    exact validHistory_bind_step h4.1 (validHistory_pure w _ ())
  · rw [memoryCost_bind']
    change memoryCost _ s + memoryCost _ s1 ≤ _
    rw [memoryCost_bind']
    change memoryCost _ s + (memoryCost _ s1 + memoryCost _ s2) ≤ _
    rw [memoryCost_bind']
    change memoryCost _ s + (memoryCost _ s1 + (memoryCost _ s2 + memoryCost _ s3)) ≤ _
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have c1 := h1.2; have c2 := h2.2; have c3 := h3.2; have c4 := h4.2.1
    omega
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
    exact h4.2.2.1
  · intro a ha1 ha2
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
    exact h4.2.2.2.1 a ha1 ha2
  · intro i hi
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
    have htotal_B : (inList.filter fun k ↦ decide (key k < B)).length = M := by
      have hall : ∀ x ∈ inList, decide (key x < B) = true :=
        fun x hx ↦ decide_eq_true (hinList_key x hx)
      rw [List.filter_eq_self.mpr hall, hinList_len]
    have hex_b : ∃ b < B, (inList.filter fun k ↦ decide (key k < b)).length ≤ i ∧
        i < (inList.filter fun k ↦ decide (key k < b + 1)).length := by
      have hgo : ∀ m, i < (inList.filter fun k ↦ decide (key k < m)).length →
          ∃ b < m, (inList.filter fun k ↦ decide (key k < b)).length ≤ i ∧
            i < (inList.filter fun k ↦ decide (key k < b + 1)).length := by
        intro m; induction m with
        | zero => intro h; simp at h
        | succ m ih =>
          intro hlt
          by_cases hle : (inList.filter fun k ↦ decide (key k < m)).length ≤ i
          · exact ⟨m, by omega, hle, hlt⟩
          · obtain ⟨b, hb, h1', h2'⟩ := ih (by omega)
            exact ⟨b, by omega, h1', h2'⟩
      exact hgo B (by omega)
    obtain ⟨b, hb, hi1, hi2⟩ := hex_b
    set off := (inList.filter fun k ↦ decide (key k < b)).length
    set r := i - off
    have hr : r < (inList.filter fun k ↦ key k == b).length := by
      rw [filter_lt_succ_length] at hi2; omega
    have htakeM : inList.take (0 + M) = inList := by
      rw [Nat.zero_add, List.take_of_length_le hinList_len.le]
    have hmem_eq := h4.2.2.2.2 b hb r (by rw [htakeM]; exact hr)
    have hget_bs := (bucketSortList_getElem_offset (B := B) (key := key) (L := inList) hb hr).2
    have hi_eq : off + r = i := by omega
    calc ((Memory.spec 0).clientState s3 _).mem (outArr + i)
        = ((Memory.spec 0).clientState s3 _).mem (outArr + (off + r)) := by rw [hi_eq]
      _ = ((inList.take (0 + M)).filter fun k ↦ key k == b)[r]'(by rw [htakeM]; exact hr) :=
          hmem_eq
      _ = (inList.filter fun k ↦ key k == b)[r]'hr := by simp only [htakeM]
      _ = (bucketSortList B key inList)[off + r]'_ := hget_bs.symm
      _ = (bucketSortList B key inList)[i]'_ := by simp only [hi_eq]

private theorem csZeroStep_eq :
    csZeroStep = (fun p : ℕ × ℕ ↦ do Memory.write (p.1 + p.2) 0; pure (p.2 + 1)) :=
  funext fun ⟨_, _⟩ ↦ rfl

private theorem csCountStep_eq :
    csCountStep = (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ ↦ do
      let k ← Memory.read (p.1.1.2.1 + p.2)
      let zv ← Memory.read (p.1.1.1.1 + k)
      let c ← Memory.read (p.1.1.2.2 + if p.1.2 = 0 then zv % p.1.1.1.2 else zv / p.1.1.1.2)
      Memory.write (p.1.1.2.2 + if p.1.2 = 0 then zv % p.1.1.1.2 else zv / p.1.1.1.2) (c + 1)
      pure (p.2 + 1)) :=
  funext fun ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, _⟩ ↦ rfl

private theorem csPrefixStep_eq :
    csPrefixStep = (fun p : ℕ × (ℕ × ℕ) ↦ do
      let c ← Memory.read (p.1 + p.2.1)
      Memory.write (p.1 + p.2.1) p.2.2
      pure (p.2.1 + 1, p.2.2 + c)) :=
  funext fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

private theorem initRangeStep_eq :
    initRangeStep = (fun p : ℕ × ℕ ↦ do Memory.write (p.1 + p.2) p.2; pure (p.2 + 1)) :=
  funext fun ⟨_, _⟩ ↦ rfl

/-- Uniform `Realizes .exact` certificate for `countingSortPassProg` (`work = 2 * B + 2 * M`). -/
theorem realizes_countingSortPassProg :
    Realizes .exact countingSortPassProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let (((Zval, B), (inArr, outArr)), ((cnt, M), mode)) := d
        1 ≤ w ∧ 0 < B ∧ Fits w (Zval + M + 1) ∧ Fits w (inArr + M + 1) ∧
        Fits w (outArr + M + 1) ∧ Fits w (cnt + B + 1) ∧ Fits w (M + 1) ∧
        (cnt + B ≤ inArr ∨ inArr + M ≤ cnt) ∧
        (cnt + B ≤ Zval ∨ Zval + M ≤ cnt) ∧
        (cnt + B ≤ outArr ∨ outArr + M ≤ cnt) ∧
        (outArr + M ≤ inArr ∨ inArr + M ≤ outArr) ∧
        (outArr + M ≤ Zval ∨ Zval + M ≤ outArr) ∧
        (∀ j < M, s.mem (inArr + j) < M) ∧
        (∀ k < M, (if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B) < B))
      (fun d _ ↦ 2 * d.1.1.2 + 2 * d.2.1.2) := by
  unfold countingSortPassProg csZeroStep csCountStep csPrefixStep csScatterStep
  realize
  -- Loop 1 (`csZeroStep`)
  · rcases d with ⟨⟨⟨Zval, B⟩, ⟨inArr, outArr⟩⟩, ⟨⟨cnt, M⟩, mode⟩⟩
    rcases h with ⟨hw1, hB, _, _, _, hfitCnt, _, _, _, _, _, _, _, _⟩
    apply iterationSafe_of_stepInv (I := fun rem (b : ℕ) _ ↦ b + rem = B)
    · intro rem b s' hb
      refine ⟨?_, ?_⟩
      · dsimp only
        repeat' first
          | apply And.intro
          | exact hfitCnt.of_le (by omega)
      · simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        omega
    · exact Nat.zero_add _
  -- Loop 2 (`csCountStep`)
  · rcases d with ⟨⟨⟨Zval, B⟩, ⟨inArr, outArr⟩⟩, ⟨⟨cnt, M⟩, mode⟩⟩
    rcases h with ⟨hw1, hB, hfitZ, hfitIn, hfitOut, hfitCnt, hfitM, hd1, hd2, hd3, hd4, hd5,
      hin, hkey⟩
    have h1m := csZero_mem cnt B s
    apply iterationSafe_of_stepInv (I := fun rem (j : ℕ) s' ↦
      j + rem = M ∧ (∀ a, a < cnt ∨ cnt + B ≤ a → s'.mem a = s.mem a) ∧
      (∀ u < B, s'.mem (cnt + u) ≤ j))
    · intro rem j s' ⟨hj, hpres, hcle⟩
      have hkin : s'.mem (inArr + j) = s.mem (inArr + j) := hpres _ (by omega)
      have hklt : s.mem (inArr + j) < M := hin j (by omega)
      have hZeq : s'.mem (Zval + s.mem (inArr + j)) = s.mem (Zval + s.mem (inArr + j)) :=
        hpres _ (by omega)
      set dd := if mode = 0 then s.mem (Zval + s.mem (inArr + j)) % B
        else s.mem (Zval + s.mem (inArr + j)) / B
      have hdlt : dd < B := hkey _ hklt
      have hcnt_le : s'.mem (cnt + dd) ≤ j := hcle dd hdlt
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [hkin, hZeq]
        by_cases hm0 : mode = 0 <;>
        · dsimp only [dd] at hdlt hcnt_le
          simp only [hm0, ↓reduceIte] at hdlt hcnt_le ⊢
          repeat' first
            | apply And.intro
            | exact Nat.ne_of_gt hB
            | exact hfitIn.of_le (by omega)
            | exact hfitZ.of_le (by omega)
            | exact hfitCnt.of_le (by omega)
      · have hst_step : (Memory.spec 0).clientState s'
            (do let k ← Memory.read (inArr + j)
                let zv ← Memory.read (Zval + k)
                let c ← Memory.read (cnt + if mode = 0 then zv % B else zv / B)
                Memory.write (cnt + if mode = 0 then zv % B else zv / B) (c + 1)
                pure (j + 1)) =
            ⟨Function.update s'.mem (cnt + dd) (s'.mem (cnt + dd) + 1), s'.frontier⟩ := by
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hkin,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hZeq,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_pure]
        simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        rw [hst_step]
        refine ⟨by omega, fun a ha ↦ ?_, fun u hu ↦ ?_⟩
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a ha
        · dsimp only
          by_cases hu_eq : u = dd
          · subst hu_eq; rw [Function.update_self]; omega
          · rw [Function.update_of_ne (by omega)]; have := hcle u hu; omega
    · dsimp only; rw [← csZeroStep_eq]
      exact ⟨Nat.zero_add _, h1m.2.1, fun u hu ↦ (h1m.2.2 u hu).le⟩
  -- Loop 3 (`csPrefixStep`)
  · rcases d with ⟨⟨⟨Zval, B⟩, ⟨inArr, outArr⟩⟩, ⟨⟨cnt, M⟩, mode⟩⟩
    rcases h with ⟨hw1, hB, hfitZ, hfitIn, hfitOut, hfitCnt, hfitM, hd1, hd2, hd3, hd4, hd5,
      hin, hkey⟩
    have h2m := csCount_mem hd1 hd2 hin hkey
    set key : ℕ → ℕ := fun k ↦ if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B
    set inList : List ℕ := List.ofFn fun j : Fin M ↦ s.mem (inArr + j.val)
    have hs2_sum : ((List.range B).map fun u ↦
        ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (iterate csZeroStep cnt B 0))
          (iterate csCountStep (((Zval, B), (inArr, cnt)), mode) M 0)).mem (cnt + u)).sum ≤ M := by
      have hcongr : ((List.range B).map fun u ↦
          ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (iterate csZeroStep cnt B 0))
            (iterate csCountStep (((Zval, B), (inArr, cnt)), mode) M 0)).mem (cnt + u)) =
          (List.range B).map fun u ↦ (inList.filter fun k ↦ key k == u).length :=
        List.map_congr_left fun u hu ↦ h2m.2.2 u (List.mem_range.mp hu)
      rw [hcongr, ← List.length_flatMap, range_flatMap_filter_length]
      exact (List.length_filter_le _ _).trans (by simp [inList])
    apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) s' ↦
      st.1 + rem = B ∧
      st.2 + (((List.range rem).map (st.1 + ·)).map fun u ↦ s'.mem (cnt + u)).sum ≤ M)
    · intro rem st s' ⟨hb, hsum⟩
      have hsplit : (List.range (rem + 1)).map (st.1 + ·) =
          st.1 :: (List.range rem).map (st.1 + 1 + ·) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
      rw [hsplit, List.map_cons, List.sum_cons] at hsum
      refine ⟨?_, ?_⟩
      · dsimp only
        repeat' first
          | apply And.intro
          | exact hfitCnt.of_le (by omega)
          | exact hfitM.of_le (by omega)
      · have hst_step : (Memory.spec 0).clientState s'
            (do let c ← Memory.read (cnt + st.1)
                Memory.write (cnt + st.1) st.2
                pure (st.1 + 1, st.2 + c)) =
            ⟨Function.update s'.mem (cnt + st.1) st.2, s'.frontier⟩ := by
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_pure]
        simp only [StateTransitionSpec.clientResult_bind, clientResult_read,
          StateTransitionSpec.clientResult_pure]
        rw [hst_step]
        refine ⟨by omega, ?_⟩
        have htl : (((List.range rem).map (st.1 + 1 + ·)).map fun u ↦
            (Function.update s'.mem (cnt + st.1) st.2) (cnt + u)) =
            (((List.range rem).map (st.1 + 1 + ·)).map fun u ↦ s'.mem (cnt + u)) :=
          List.map_congr_left fun u hu ↦ by
            simp only [List.mem_map, List.mem_range] at hu; obtain ⟨q, _, rfl⟩ := hu
            rw [Function.update_of_ne (by omega)]
        dsimp only; rw [htl]; omega
    · dsimp only; rw [← csZeroStep_eq, ← csCountStep_eq]
      refine ⟨Nat.zero_add _, ?_⟩
      simpa using hs2_sum
  -- Loop 4 (`csScatterStep`)
  · rcases d with ⟨⟨⟨Zval, B⟩, ⟨inArr, outArr⟩⟩, ⟨⟨cnt, M⟩, mode⟩⟩
    rcases h with ⟨hw1, hB, hfitZ, hfitIn, hfitOut, hfitCnt, hfitM, hd1, hd2, hd3, hd4, hd5,
      hin, hkey⟩
    have h3m := csPrefix_mem hd1 hd2 hin hkey
    set key : ℕ → ℕ := fun k ↦ if mode = 0 then s.mem (Zval + k) % B else s.mem (Zval + k) / B
    set inList : List ℕ := List.ofFn fun j : Fin M ↦ s.mem (inArr + j.val)
    have hinList_len : inList.length = M := by simp [inList]
    apply iterationSafe_of_stepInv (I := fun rem (j : ℕ) s' ↦
      j + rem = M ∧
      (∀ a, (a < cnt ∨ cnt + B ≤ a) → (a < outArr ∨ outArr + M ≤ a) → s'.mem a = s.mem a) ∧
      (∀ b < B, s'.mem (cnt + b) = (inList.filter fun k ↦ decide (key k < b)).length +
        ((inList.take j).filter fun k ↦ key k == b).length))
    · intro rem j s' ⟨hj, hpres, hcnt⟩
      set k := s.mem (inArr + j)
      have hk_lt : k < M := hin j (by omega)
      have hkin : s'.mem (inArr + j) = k := hpres _ (by omega) (by omega)
      have hZeq : s'.mem (Zval + k) = s.mem (Zval + k) := hpres _ (by omega) (by omega)
      set dd := key k
      have hdd : dd < B := hkey k hk_lt
      have htk : inList.take (j + 1) = inList.take j ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by rw [hinList_len]; omega)]; simp [inList, k]
      have hpos_lt : s'.mem (cnt + dd) < M := by
        rw [hcnt dd hdd]
        have hdrop : inList = inList.take (j + 1) ++ inList.drop (j + 1) :=
          (List.take_append_drop (j + 1) inList).symm
        have hlt_f : ((inList.take j).filter fun x ↦ key x == dd).length <
            (inList.filter fun x ↦ key x == dd).length := by
          conv_rhs => rw [hdrop, htk]
          simp [List.filter_append, List.length_append, dd]
        have hpart := filter_lt_succ_length key dd inList
        have hle_M : (inList.filter fun x ↦ decide (key x < dd + 1)).length ≤ M :=
          (List.length_filter_le _ _).trans (by rw [hinList_len])
        omega
      refine ⟨?_, ?_⟩
      · dsimp only; simp only [hkin, hZeq]
        by_cases hm0 : mode = 0 <;>
        · dsimp only [dd, key] at hdd hpos_lt
          simp only [hm0, ↓reduceIte] at hdd hpos_lt ⊢
          repeat' first
            | apply And.intro
            | exact Nat.ne_of_gt hB
            | exact hfitIn.of_le (by omega)
            | exact hfitZ.of_le (by omega)
            | exact hfitCnt.of_le (by omega)
            | exact hfitOut.of_le (by omega)
      · have hst_step : (Memory.spec 0).clientState s'
            (do let k' ← Memory.read (inArr + j)
                let zv ← Memory.read (Zval + k')
                let pos ← Memory.read (cnt + if mode = 0 then zv % B else zv / B)
                Memory.write (outArr + pos) k'
                Memory.write (cnt + if mode = 0 then zv % B else zv / B) (pos + 1)
                pure (j + 1)) =
            ⟨Function.update (Function.update s'.mem (outArr + s'.mem (cnt + dd)) k)
              (cnt + dd) (s'.mem (cnt + dd) + 1), s'.frontier⟩ := by
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hkin,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hZeq,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_pure]
        simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        rw [hst_step]
        refine ⟨by omega, fun a ha1 ha2 ↦ ?_, fun b hb ↦ ?_⟩
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hpres a ha1 ha2
        · dsimp only
          rw [htk, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
          have hkdd : key k = dd := rfl
          by_cases hbd : b = dd
          · subst hbd; rw [Function.update_self, hcnt dd hdd, hkdd]; simp; omega
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hcnt b hb, hkdd]
            simp [beq_false_of_ne (Ne.symm hbd)]
    · dsimp only; rw [← csZeroStep_eq, ← csCountStep_eq, ← csPrefixStep_eq]
      exact ⟨Nat.zero_add _, fun a ha _ ↦ h3m.2.1 a ha, fun b hb ↦ by simpa using h3m.2.2 b hb⟩

private theorem alloc_pres_mem (s : Memory.State) (k a : ℕ) (ha : a < s.frontier) :
    ((Memory.spec 0).clientState s (Memory.alloc k)).mem a = s.mem a := by
  change clear s.mem s.frontier k a = s.mem a; unfold clear; split_ifs <;> omega

/-- Combined specification of 2-pass LSD radix sort `radixSortIdxProg ((Zval, M), B)`. -/
theorem radixSortIdxProg_spec {w Zval M B : ℕ} {s : Memory.State}
    (hB : 0 < B) (hfrontZ : Zval + M ≤ s.frontier)
    (hZ_lt : ∀ k < M, s.mem (Zval + k) < B * B)
    (hfitF : Fits w (s.frontier + B + 2 * M + 2)) :
    let ord := (Memory.spec w).clientResult s (radixSortIdxProg ((Zval, M), B))
    let s' := (Memory.spec w).clientState s (radixSortIdxProg ((Zval, M), B))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (radixSortIdxProg ((Zval, M), B))) ∧
    memoryCost (radixSortIdxProg ((Zval, M), B)) s ≤ 7 * B + 23 * M + 3 ∧
    ord = s.frontier + B + M ∧
    s'.frontier = s.frontier + B + 2 * M ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    (List.ofFn fun j : Fin M ↦ s'.mem (ord + j.val)).Perm (List.range M) ∧
    (∀ i j, i ≤ j → j < M → s.mem (Zval + s'.mem (ord + i)) ≤ s.mem (Zval + s'.mem (ord + j))) := by
  set cnt := s.frontier
  set tmp := s.frontier + B
  set ord := s.frontier + B + M
  set s1 := (Memory.spec 0).clientState s (Memory.alloc B)
  set s2 := (Memory.spec 0).clientState s1 (Memory.alloc M)
  set s3 := (Memory.spec 0).clientState s2 (Memory.alloc M)
  have hs1_fr : s1.frontier = s.frontier + B := rfl
  have hs2_fr : s2.frontier = s.frontier + B + M := rfl
  have hs3_fr : s3.frontier = s.frontier + B + 2 * M := by change s.frontier + B + M + M = _; omega
  have hs3_pres : ∀ a < s.frontier, s3.mem a = s.mem a := fun a ha ↦
    (alloc_pres_mem s2 M a (by rw [hs2_fr]; omega)).trans
      ((alloc_pres_mem s1 M a (by rw [hs1_fr]; omega)).trans (alloc_pres_mem s B a ha))
  have hI := initRange_spec (w := w) (ord := ord) (M := M) (s := s3) (by omega)
    (hfitF.of_le (by omega))
  have hIm := initRange_mem ord M s3
  set s4 := (Memory.spec 0).clientState s3 (iterate initRangeStep ord M 0)
  have hs4_Z : ∀ k < M, s4.mem (Zval + k) = s.mem (Zval + k) := fun k hk ↦
    (hIm.2.1 _ (Or.inl (by omega))).trans (hs3_pres _ (by omega))
  -- Pass 1: `ord → tmp` by `% B`.
  have hP1 := countingSortPassProg_spec (w := w) (Zval := Zval) (B := B) (inArr := ord)
    (outArr := tmp) (cnt := cnt) (M := M) (mode := 0) (s := s4)
    hB (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (fun j hj ↦ by rw [hIm.2.2 j hj]; exact hj)
    (fun _ _ ↦ by simp only [↓reduceIte]; exact Nat.mod_lt _ hB) (hfitF.of_le (by omega))
  set s5 := (Memory.spec 0).clientState s4
    (countingSortPassProg (((Zval, B), (ord, tmp)), ((cnt, M), 0)))
  set key1 : ℕ → ℕ := fun k ↦ s.mem (Zval + k) % B
  set key2 : ℕ → ℕ := fun k ↦ s.mem (Zval + k) / B
  have hlist1_eq : (List.ofFn fun j : Fin M ↦ s4.mem (ord + j.val)) = List.range M := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_range]
    · intro j hj _; rw [List.length_ofFn] at hj; rw [List.getElem_ofFn, List.getElem_range]
      exact hIm.2.2 j hj
  have hL1 :
      List.ofFn (fun j : Fin M ↦ s5.mem (tmp + j.val)) = bucketSortList B key1 (List.range M) := by
    have hperm1 := bucketSortList_congr (B := B)
      (k1 := fun k ↦ if (0 : ℕ) = 0 then s4.mem (Zval + k) % B else s4.mem (Zval + k) / B)
      (k2 := key1) (L := List.range M) fun k hk ↦ by simp [key1, hs4_Z k (List.mem_range.mp hk)]
    apply List.ext_getElem
    · rw [List.length_ofFn, bucketSortList_length (fun _ _ ↦ Nat.mod_lt _ hB), List.length_range]
    · intro i hi1 _
      rw [List.length_ofFn] at hi1; rw [List.getElem_ofFn, hP1.2.2.2.2 i hi1]; congr 1
      rw [hlist1_eq, hperm1]
  have hs5_Z : ∀ k < M, s5.mem (Zval + k) = s.mem (Zval + k) := fun k hk ↦
    (hP1.2.2.2.1 _ (by omega) (by omega)).trans (hs4_Z k hk)
  have htmp_lt : ∀ j < M, s5.mem (tmp + j) < M := fun j hj ↦ by
    have hmem : s5.mem (tmp + j) ∈ List.ofFn (fun i : Fin M ↦ s5.mem (tmp + i.val)) :=
      List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩
    rw [hL1] at hmem
    exact List.mem_range.mp ((bucketSortList_perm (fun _ _ ↦ Nat.mod_lt _ hB)).subset hmem)
  -- Pass 2: `tmp → ord` by `/ B`.
  have hs5_fr : s5.frontier = s.frontier + B + 2 * M := by rw [hP1.2.2.1, hIm.1, hs3_fr]
  have hP2 := countingSortPassProg_spec (w := w) (Zval := Zval) (B := B) (inArr := tmp)
    (outArr := ord) (cnt := cnt) (M := M) (mode := 1) (s := s5)
    hB (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) htmp_lt
    (fun k hk ↦ by
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hs5_Z k hk]
      exact (Nat.div_lt_iff_lt_mul hB).mpr (hZ_lt k hk))
    (hfitF.of_le (by omega))
  set s6 := (Memory.spec 0).clientState s5
    (countingSortPassProg (((Zval, B), (tmp, ord)), ((cnt, M), 1)))
  have hL2 : List.ofFn (fun j : Fin M ↦ s6.mem (ord + j.val)) =
      bucketSortList B key2 (bucketSortList B key1 (List.range M)) := by
    have hperm2 := bucketSortList_congr (B := B)
      (k1 := fun k ↦ if (1 : ℕ) = 0 then s5.mem (Zval + k) % B else s5.mem (Zval + k) / B)
      (k2 := key2) (L := bucketSortList B key1 (List.range M)) fun k hk ↦ by
        have hkM := List.mem_range.mp ((bucketSortList_perm (fun _ _ ↦ Nat.mod_lt _ hB)).subset hk)
        simp [key2, hs5_Z k hkM]
    apply List.ext_getElem
    · rw [List.length_ofFn, bucketSortList_length,
        bucketSortList_length (fun _ _ ↦ Nat.mod_lt _ hB), List.length_range]
      intro k hk
      have hkM := List.mem_range.mp ((bucketSortList_perm (fun _ _ ↦ Nat.mod_lt _ hB)).subset hk)
      exact (Nat.div_lt_iff_lt_mul hB).mpr (hZ_lt k hkM)
    · intro i hi1 _
      rw [List.length_ofFn] at hi1; rw [List.getElem_ofFn, hP2.2.2.2.2 i hi1]
      simp only [hL1, hperm2]
  have ha1 : (Memory.spec 0).clientResult s (Memory.alloc B) = cnt := rfl
  have ha2 : (Memory.spec 0).clientResult s1 (Memory.alloc M) = tmp := rfl
  have ha3 : (Memory.spec 0).clientResult s2 (Memory.alloc M) = ord := rfl
  have hres_all : (Memory.spec w).clientResult s (radixSortIdxProg ((Zval, M), B)) = ord := by
    rw [clientResult_width]; unfold radixSortIdxProg; dsimp only
    repeat (rw [StateTransitionSpec.clientResult_bind])
    exact StateTransitionSpec.clientResult_pure _ _
  have hst_all : (Memory.spec w).clientState s (radixSortIdxProg ((Zval, M), B)) = s6 := by
    rw [clientState_width]; unfold radixSortIdxProg; dsimp only
    repeat (rw [StateTransitionSpec.clientState_bind])
    exact StateTransitionSpec.clientState_pure _ _
  refine ⟨?_, ?_, hres_all, ?_, ?_, ?_, ?_⟩
  · unfold radixSortIdxProg; dsimp only
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by omega))) ?_
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by rw [hs1_fr]; omega))) ?_
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by rw [hs2_fr]; omega))) ?_
    refine validHistory_bind_step hI.1 ?_
    refine validHistory_bind_step hP1.1 ?_
    exact validHistory_bind_step hP2.1 (validHistory_pure w _ _)
  · unfold radixSortIdxProg; dsimp only
    rw [memoryCost_bind', memoryCost_alloc, ha1, memoryCost_bind', memoryCost_alloc, ha2,
      memoryCost_bind', memoryCost_alloc, ha3, memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_pure, Nat.add_zero]
    change (B + 1) + ((M + 1) + ((M + 1) +
      (memoryCost _ s3 + (memoryCost _ s4 + memoryCost _ s5)))) ≤ _
    have cI := hI.2; have c1 := hP1.2.1; have c2 := hP2.2.1; omega
  · rw [hst_all, hP2.2.2.1, hP1.2.2.1, hIm.1, hs3_fr]
  · intro a ha
    rw [hst_all]
    exact (hP2.2.2.2.1 a (by omega) (by omega)).trans
      ((hP1.2.2.2.1 a (by omega) (by omega)).trans
        ((hIm.2.1 a (Or.inl (by omega))).trans (hs3_pres a ha)))
  · rw [hst_all, hres_all, hL2]
    exact (bucketSortList_perm (fun k hk ↦ by
      have hkM : k < M :=
        List.mem_range.mp ((bucketSortList_perm (fun _ _ ↦ Nat.mod_lt _ hB)).subset hk)
      exact (Nat.div_lt_iff_lt_mul hB).mpr (hZ_lt k hkM))).trans
      (bucketSortList_perm (fun _ _ ↦ Nat.mod_lt _ hB))
  · intro i j hij hj
    rw [hst_all, hres_all]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hpw := bucketSortList_stable (B := B) (key1 := key1) (key2 := key2)
        (bucketSortList_pairwise (B := B) (key := key1) (L := List.range M))
      rw [← hL2] at hpw
      have hrel := List.pairwise_iff_getElem.mp hpw i j
        (by rw [List.length_ofFn]; omega) (by rw [List.length_ofFn]; exact hj) hlt
      simp only [List.getElem_ofFn, key1, key2] at hrel
      set a := s.mem (Zval + s6.mem (ord + i))
      set b := s.mem (Zval + s6.mem (ord + j))
      have ha : B * (a / B) + a % B = a := Nat.div_add_mod a B
      have hb : B * (b / B) + b % B = b := Nat.div_add_mod b B
      have hma : a % B < B := Nat.mod_lt a hB
      rcases hrel with hdiv | ⟨heq, hmod⟩
      · have hle1 : a / B + 1 ≤ b / B := hdiv
        have hmul : B * (a / B + 1) ≤ B * (b / B) := Nat.mul_le_mul_left B hle1
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · rw [heq] at ha; omega

private theorem radixPass1_state_bounds {w Zval M B : ℕ} {s : Memory.State}
    (hB : 0 < B) (hfrontZ : Zval + M ≤ s.frontier)
    (hZlt : ∀ k < M, s.mem (Zval + k) < B * B) (hfitF : Fits w (s.frontier + B + 2 * M + 2)) :
    let s1 := (Memory.spec 0).clientState s (Memory.alloc B)
    let s2 := (Memory.spec 0).clientState s1 (Memory.alloc M)
    let s3 := (Memory.spec 0).clientState s2 (Memory.alloc M)
    let s4 := (Memory.spec 0).clientState s3 (iterate initRangeStep (s.frontier + B + M) M 0)
    let s5 := (Memory.spec 0).clientState s4
      (countingSortPassProg (((Zval, B), (s.frontier + B + M, s.frontier + B)),
        ((s.frontier, M), 0)))
    (∀ j < M, s5.mem (s.frontier + B + j) < M) ∧
    (∀ k < M, s5.mem (Zval + k) / B < B) := by
  set s3 := (Memory.spec 0).clientState
    ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (Memory.alloc B)) (Memory.alloc M))
    (Memory.alloc M)
  have hs3_fr : s3.frontier = s.frontier + B + 2 * M := by change s.frontier + B + M + M = _; omega
  have hs3_pres : ∀ a < s.frontier, s3.mem a = s.mem a := fun a ha ↦
    (alloc_pres_mem _ M a (by change a < s.frontier + B + M; omega)).trans
      ((alloc_pres_mem _ M a (by change a < s.frontier + B; omega)).trans (alloc_pres_mem s B a ha))
  have hIm := initRange_mem (s.frontier + B + M) M s3
  set s4 := (Memory.spec 0).clientState s3 (iterate initRangeStep (s.frontier + B + M) M 0)
  have hP1 := countingSortPassProg_spec (w := w) (Zval := Zval) (B := B)
    (inArr := s.frontier + B + M) (outArr := s.frontier + B) (cnt := s.frontier) (M := M)
    (mode := 0) (s := s4) hB (by rw [hIm.1, hs3_fr]; omega) (by rw [hIm.1, hs3_fr]; omega)
    (by rw [hIm.1, hs3_fr]; omega) (by rw [hIm.1, hs3_fr]; omega)
    (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (fun j' hj' ↦ by rw [hIm.2.2 j' hj']; exact hj')
    (fun _ _ ↦ by simp only [↓reduceIte]; exact Nat.mod_lt _ hB) (hfitF.of_le (by omega))
  refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hP1.2.2.2.2 j hj]
    have hkB : ∀ x ∈ List.ofFn fun i : Fin M ↦ s4.mem (s.frontier + B + M + i.val),
        (if (0 : ℕ) = 0 then s4.mem (Zval + x) % B else s4.mem (Zval + x) / B) < B :=
      fun _ _ ↦ by simp only [↓reduceIte]; exact Nat.mod_lt _ hB
    have hperm := (bucketSortList_perm hkB).subset (List.getElem_mem (n := j)
      (by rw [bucketSortList_length hkB, List.length_ofFn]; exact hj))
    obtain ⟨q, hq⟩ := List.mem_ofFn.mp hperm
    rw [← hq, hIm.2.2 q.val q.isLt]; exact q.isLt
  · rw [hP1.2.2.2.1 _ (by omega) (by omega), hIm.2.1 _ (Or.inl (by omega)), hs3_pres _ (by omega)]
    exact (Nat.div_lt_iff_lt_mul hB).mpr (hZlt k hk)

/-- Uniform `Realizes .exact` certificate for `radixSortIdxProg` (`work = 4 * B + 5 * M`). -/
theorem realizes_radixSortIdxProg :
    Realizes .exact radixSortIdxProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((Zval, M), B) := d
        1 ≤ w ∧ 0 < B ∧ Zval + M ≤ s.frontier ∧
        (∀ k < M, s.mem (Zval + k) < B * B) ∧
        Fits w (s.frontier + B + 2 * M + 2))
      (fun d _ ↦ 4 * d.2 + 5 * d.1.2) := by
  unfold radixSortIdxProg initRangeStep
  realize [realizes_countingSortPassProg]
  all_goals
    try (
      rcases d with ⟨⟨Zval, M⟩, B⟩
      rcases h with ⟨hw1, hB, hfrontZ, hZlt, hfitF⟩
      try dsimp only
      first
        | exact hw1
        | exact hB
        | exact Nat.one_lt_two_pow (by omega)
        | exact hfitF.of_le (by omega)
        | exact Or.inl (by omega)
        | exact Or.inr (by omega)
        | (intro _ _; simp only [↓reduceIte]; exact Nat.mod_lt _ hB))
  -- Init loop safety
  · rcases d with ⟨⟨Zval, M⟩, B⟩
    rcases h with ⟨hw1, hB, hfrontZ, hZlt, hfitF⟩
    apply iterationSafe_of_stepInv (I := fun rem (j : ℕ) _ ↦ j + rem = M)
    · intro rem j s' hj
      refine ⟨?_, ?_⟩
      · dsimp only
        repeat' first
          | apply And.intro
          | exact hfitF.of_le (by omega)
      · simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        omega
    · exact Nat.zero_add _
  -- Pass 1 `inArr` bound
  · rcases d with ⟨⟨Zval, M⟩, B⟩; rcases h with ⟨_, _, _, _, _⟩
    dsimp only; intro j hj; rw [← initRangeStep_eq]
    have hIm := initRange_mem (s.frontier + B + M) M
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (Memory.alloc B))
          (Memory.alloc M)) (Memory.alloc M))
    exact (hIm.2.2 j hj).symm ▸ hj
  -- Pass 2 `inArr` & `key` bounds
  · rcases d with ⟨⟨Zval, M⟩, B⟩; rcases h with ⟨_, hB, hfrontZ, hZlt, hfitF⟩
    dsimp only; intro j hj; rw [← initRangeStep_eq]
    exact (radixPass1_state_bounds hB hfrontZ hZlt hfitF).1 j hj
  · rcases d with ⟨⟨Zval, M⟩, B⟩; rcases h with ⟨_, hB, hfrontZ, hZlt, hfitF⟩
    dsimp only; intro k hk; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    rw [← initRangeStep_eq]
    exact (radixPass1_state_bounds hB hfrontZ hZlt hfitF).2 k hk
  · omega

end Papers.arxiv_2409_14559

end
