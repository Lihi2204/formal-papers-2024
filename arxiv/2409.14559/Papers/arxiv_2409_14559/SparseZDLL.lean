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

public import Papers.arxiv_2409_14559.RadixSort
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Doubly-Linked List Primitives for Sparse Z-Value Cover Collection (`arXiv:2409.14559`)

This module defines the Word RAM doubly-linked list engine (`dllInitStep`, `dllDeleteStep`,
`dllCoversProg`), its structural invariant `DLLInv`, phase specifications `dllInit_spec` and
`dllUnlink_spec`, and its uniform `Realizes .exact` complexity certificate
`realizes_dllCoversProg`, used by `Papers.arxiv_2409_14559.SparseZCovers`.

## Main definitions

* `Papers.arxiv_2409_14559.dllInitStep`, `dllDeleteStep`, `dllCoversProg`: `O(M + log n)` DLL
  cover collector into `apBuf`.
* `Papers.arxiv_2409_14559.nodePos`, `DLLInv`, `aliveAt`: DLL sentinel position, structural
  invariant, and active-node set.

## Main results

* `Papers.arxiv_2409_14559.dllInit_spec`: initialization phase establishing `DLLInv` on
  `Finset.range (M + 1)`.
* `Papers.arxiv_2409_14559.dllUnlink_spec`: single-node unlink preserving `DLLInv` and updating
  `maxGap`.
* `Papers.arxiv_2409_14559.realizes_dllCoversProg`: uniform `Realizes .exact` (`¬ReadsWidth`)
  certificate with telescoping work `2 * M + logn`.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory

/-! ## Doubly-Linked List Cover Collector (`dllCoversProg`) -/

/-- Init step of `dllCoversProg`: sets `prev[i + 1] := i`, `nxt[i] := i + 1`, updating `maxGap`. -/
@[expose] def dllInitStep (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((((pos, n), (prev, nxt)), M), (i, maxGap)) := p
  do
    Memory.write (prev + (i + 1)) i
    Memory.write (nxt + i) (i + 1)
    let pCur ← Memory.read (pos + i)
    let pNext ← if i + 1 = M then pure n else Memory.read (pos + (i + 1))
    let gap := pNext - pCur
    pure (i + 1, max maxGap gap)

/-- Insertion sub-step of `dllDeleteStep`: if `prevZ < z`, `lo < z`, and `maxGap ≤ z`, advances
the dyadic bucket to `Nat.log 2 z` and inserts `z` into `apBuf`. -/
@[expose] def dllInsertStep
    (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) : Memory.Prog (ℕ × ℕ) :=
  let (((apBuf, logn), (lo, prevZ)), ((maxGap, z), (curK, curPow2))) := p
  if prevZ < z then
    if lo < z then
      if maxGap ≤ z then do
        let kp ← advanceBucketProg ((z, logn), (curK, curPow2))
        insertAPSlotProg ((apBuf, kp.1), z)
        pure kp
      else pure (curK, curPow2)
    else pure (curK, curPow2)
  else pure (curK, curPow2)

/-- Unlinking sub-step of `dllDeleteStep`: if `0 < k`, unlinks node `k` from `(prev, nxt)` and
returns the updated maximum gap. -/
@[expose] def dllUnlinkStep
    (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ :=
  let (((pos, n), (prev, nxt)), ((M, k), maxGap)) := p
  if 0 < k then do
    let pr ← Memory.read (prev + k)
    let nx ← Memory.read (nxt + k)
    Memory.write (nxt + pr) nx
    Memory.write (prev + nx) pr
    let pPr ← Memory.read (pos + pr)
    let pNx ← if nx = M then pure n else Memory.read (pos + nx)
    pure (max maxGap (pNx - pPr))
  else pure maxGap

/-- Main step of `dllCoversProg`: tests the next sorted Z-value for coverhood (at the start of each
equal-`Zval` group), inserts covers into `apBuf`, and unlinks `k = ord[idx]` if `0 < k`. -/
@[expose] def dllDeleteStep
    (p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) ×
      ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ))) :
    Memory.Prog ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) :=
  let (((((pos, Zval), (ord, M)), ((prev, nxt), (n, lo))), (apBuf, logn)),
      ((idx, (maxGap, prevZ)), (curK, curPow2))) := p
  do
    let k ← Memory.read (ord + idx)
    let z ← Memory.read (Zval + k)
    let kp ← dllInsertStep (((apBuf, logn), (lo, prevZ)), ((maxGap, z), (curK, curPow2)))
    let maxGap' ← dllUnlinkStep (((pos, n), (prev, nxt)), ((M, k), maxGap))
    pure ((idx + 1, (maxGap', if prevZ < z then z else prevZ)), kp)

/-- `O(M + log n)` DLL engine: given sorted `ord[0 .. M)` ordering `Zval[0 .. M)` for strictly
increasing positions `pos[0] = 0 < ... < pos[M - 1] < n`, inserts every cover length in `(lo .. n]`
into `apBuf` in strictly increasing order. -/
@[expose] def dllCoversProg (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) : Memory.Prog Unit :=
  let (((pos, Zval), (ord, M)), ((n, lo), (apBuf, logn))) := d
  do
    let prev ← Memory.alloc (M + 1)
    let nxt ← Memory.alloc (M + 1)
    Memory.write (nxt + M) M
    let initRes ← iterate dllInitStep (((pos, n), (prev, nxt)), M) M (0, 0)
    let _ ← iterate dllDeleteStep
      (((((pos, Zval), (ord, M)), ((prev, nxt), (n, lo))), (apBuf, logn)))
      M ((0, (initRes.2, 0)), (0, 1))
    pure ()

/-! ## Shared DLL Invariants and Phase Lemmas -/

/-- Position associated with DLL node `i ≤ M` (`n` for right sentinel `M`, `mem (pos + i)` else). -/
@[expose] def nodePos (mem : ℕ → ℕ) (pos M n i : ℕ) : ℕ :=
  if i = M then n else mem (pos + i)

/-- Structural invariant of the doubly-linked list over active node set `alive ⊆ [0 .. M]`. -/
@[expose] def DLLInv (mem : ℕ → ℕ) (pos prev nxt M n maxGap : ℕ) (alive : Finset ℕ) : Prop :=
  0 ∈ alive ∧ M ∈ alive ∧ (∀ x ∈ alive, x ≤ M) ∧
  (∀ x ∈ alive, 0 < x →
    mem (prev + x) ∈ alive ∧ mem (prev + x) < x ∧
    ∀ y ∈ alive, y < x → y ≤ mem (prev + x)) ∧
  (∀ x ∈ alive, x < M →
    mem (nxt + x) ∈ alive ∧ x < mem (nxt + x) ∧
    ∀ y ∈ alive, x < y → mem (nxt + x) ≤ y) ∧
  (∀ a ∈ alive, ∀ b ∈ alive, a < b → (∀ c ∈ alive, a < c → b ≤ c) →
    nodePos mem pos M n b - nodePos mem pos M n a ≤ maxGap) ∧
  (∃ a ∈ alive, ∃ b ∈ alive, a < b ∧ (∀ c ∈ alive, a < c → b ≤ c) ∧
    nodePos mem pos M n b - nodePos mem pos M n a = maxGap)

/-- Every DLL node position is at most `n`. -/
theorem nodePos_le_n {mem : ℕ → ℕ} {pos M n u : ℕ}
    (hpos_lt : ∀ i < M, mem (pos + i) < n) (hu : u ≤ M) :
    nodePos mem pos M n u ≤ n := by
  unfold nodePos; split_ifs with h
  · exact le_rfl
  · exact (hpos_lt u (by omega)).le

/-- Right sentinel node `M` has position `n`. -/
theorem nodePos_sentinel (mem : ℕ → ℕ) (pos M n : ℕ) : nodePos mem pos M n M = n := by
  simp [nodePos]

/-- Non-sentinel node `i ≠ M` has position `mem (pos + i)`. -/
theorem nodePos_of_ne {mem : ℕ → ℕ} {pos M n i : ℕ} (hi : i ≠ M) :
    nodePos mem pos M n i = mem (pos + i) := by
  simp [nodePos, hi]

/-- Congruence for `nodePos` under memory agreement on `pos[0 .. M)`. -/
theorem nodePos_congr {mem1 mem2 : ℕ → ℕ} {pos M n u : ℕ} (hu : u ≤ M)
    (hpos : ∀ i < M, mem1 (pos + i) = mem2 (pos + i)) :
    nodePos mem1 pos M n u = nodePos mem2 pos M n u := by
  unfold nodePos; split_ifs with h
  · rfl
  · exact hpos u (by omega)

/-- Strict monotonicity of `nodePos` on `[0 .. M]`. -/
theorem nodePos_strictMono {mem : ℕ → ℕ} {pos M n a b : ℕ}
    (hpos_lt : ∀ i < M, mem (pos + i) < n)
    (hpos_mono : ∀ i j, i < j → j < M → mem (pos + i) < mem (pos + j))
    (hab : a < b) (hb : b ≤ M) :
    nodePos mem pos M n a < nodePos mem pos M n b := by
  unfold nodePos; by_cases hbM : b = M
  · subst b; simp only [↓reduceIte, show a ≠ M by omega]; exact hpos_lt a hab
  · simp only [hbM, ↓reduceIte, show a ≠ M by omega]; exact hpos_mono a b hab (by omega)

/-- `DLLInv` preserves its validity under memory modifications outside `prev`, `nxt`, and `pos`. -/
theorem dllInv_congr {mem1 mem2 : ℕ → ℕ} {pos prev nxt M n mg : ℕ} {alive : Finset ℕ}
    (hpr : ∀ u ≤ M, mem2 (prev + u) = mem1 (prev + u))
    (hnx : ∀ u ≤ M, mem2 (nxt + u) = mem1 (nxt + u))
    (hpos : ∀ u < M, mem2 (pos + u) = mem1 (pos + u))
    (hdll : DLLInv mem1 pos prev nxt M n mg alive) :
    DLLInv mem2 pos prev nxt M n mg alive := by
  have hnd : ∀ u ≤ M, nodePos mem2 pos M n u = nodePos mem1 pos M n u := fun u hu ↦ by
    unfold nodePos; split_ifs with hM
    · rfl
    · exact hpos u (by omega)
  refine ⟨hdll.1, hdll.2.1, hdll.2.2.1,
    fun x hx hxpos ↦ by rw [hpr x (hdll.2.2.1 x hx)]; exact hdll.2.2.2.1 x hx hxpos,
    fun x hx hxlt ↦ by rw [hnx x (hdll.2.2.1 x hx)]; exact hdll.2.2.2.2.1 x hx hxlt,
    fun a ha b hb hab hno ↦ by
      rw [hnd _ (hdll.2.2.1 b hb), hnd _ (hdll.2.2.1 a ha)]
      exact hdll.2.2.2.2.2.1 a ha b hb hab hno,
    by obtain ⟨a, ha, b, hb, hab, hno, heq⟩ := hdll.2.2.2.2.2.2
       exact ⟨a, ha, b, hb, hab, hno, by
         rw [hnd _ (hdll.2.2.1 b hb), hnd _ (hdll.2.2.1 a ha)]; exact heq⟩⟩

/-- Elements of a permutation of `List.range M` are strictly less than `M`. -/
theorem ordPerm_lt {M ord : ℕ} {mem : ℕ → ℕ}
    (hord : (List.ofFn fun j : Fin M ↦ mem (ord + j.val)).Perm (List.range M)) :
    ∀ j < M, mem (ord + j) < M := fun j hj ↦
  List.mem_range.mp (hord.subset (List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩))

/-- A permutation of `List.range M` stored at `ord[0 .. M)` is injective. -/
theorem ordPerm_inj {M ord : ℕ} {mem : ℕ → ℕ}
    (hord : (List.ofFn fun j : Fin M ↦ mem (ord + j.val)).Perm (List.range M)) :
    ∀ i j, i < M → j < M → mem (ord + i) = mem (ord + j) → i = j := by
  have hnd : (List.ofFn fun j : Fin M ↦ mem (ord + j.val)).Nodup :=
    hord.nodup_iff.mpr List.nodup_range
  intro i j hi hj heq
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have h1 : (⟨i, by simp [hi]⟩ : Fin (List.ofFn fun j : Fin M ↦ mem (ord + j.val)).length) =
      ⟨j, by simp [hj]⟩ := hinj (by simpa using heq)
  exact Fin.mk.inj h1

/-- A permutation of `List.range M` stored at `ord[0 .. M)` is surjective onto `[0 .. M)`. -/
theorem ordPerm_surj {M ord : ℕ} {mem : ℕ → ℕ}
    (hord : (List.ofFn fun j : Fin M ↦ mem (ord + j.val)).Perm (List.range M)) :
    ∀ k < M, ∃ j < M, mem (ord + j) = k := fun k hk ↦ by
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hord.symm.subset (List.mem_range.mpr hk))
  exact ⟨j.val, j.isLt, hj⟩

/-- Set of active DLL nodes at iteration `idx` of `dllDeleteStep`. -/
@[expose] def aliveAt (mem : ℕ → ℕ) (ord M idx : ℕ) : Finset ℕ :=
  {0, M} ∪ ((Finset.Ico idx M).image fun j ↦ mem (ord + j))

/-- Membership characterization for `aliveAt`. -/
theorem mem_aliveAt {mem : ℕ → ℕ} {ord M idx x : ℕ} :
    x ∈ aliveAt mem ord M idx ↔
      x = 0 ∨ x = M ∨ ∃ j, idx ≤ j ∧ j < M ∧ mem (ord + j) = x := by
  simp [aliveAt, and_assoc]

/-- At `idx = 0`, `aliveAt` equals `Finset.range (M + 1)`. -/
theorem aliveAt_zero {M ord : ℕ} {mem : ℕ → ℕ}
    (hord : (List.ofFn fun j : Fin M ↦ mem (ord + j.val)).Perm (List.range M)) :
    aliveAt mem ord M 0 = Finset.range (M + 1) := by
  ext x
  simp only [aliveAt, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ((rfl | rfl) | ⟨j, ⟨_, hjM⟩, rfl⟩)
    · omega
    · omega
    · have := ordPerm_lt hord j hjM; omega
  · intro hx
    by_cases hxM : x = M
    · exact Or.inl (Or.inr hxM)
    · obtain ⟨j, hjM, hjx⟩ := ordPerm_surj hord x (by omega)
      exact Or.inr ⟨j, ⟨Nat.zero_le _, hjM⟩, hjx⟩

/-- Advancing `idx` erases `mem (ord + idx)` from `aliveAt` whenever it is nonzero. -/
theorem aliveAt_succ {M ord idx : ℕ} {mem : ℕ → ℕ}
    (hord : (List.ofFn fun j : Fin M ↦ mem (ord + j.val)).Perm (List.range M))
    (hidx : idx < M) :
    aliveAt mem ord M (idx + 1) =
      if mem (ord + idx) = 0 then aliveAt mem ord M idx
      else (aliveAt mem ord M idx).erase (mem (ord + idx)) := by
  set k := mem (ord + idx)
  have hkM : k < M := ordPerm_lt hord idx hidx
  ext x
  simp only [aliveAt, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_Ico]
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro (h | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, ⟨by omega, hj2⟩, rfl⟩
    · rintro (h | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · exact Or.inl h
      · by_cases hji : j = idx
        · subst hji; exact Or.inl (Or.inl hk0)
        · exact Or.inr ⟨j, ⟨by omega, hj2⟩, rfl⟩
  · simp only [hk0, ↓reduceIte, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ((rfl | rfl) | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · exact ⟨Ne.symm hk0, Or.inl (Or.inl rfl)⟩
      · exact ⟨by omega, Or.inl (Or.inr rfl)⟩
      · exact ⟨fun heq ↦ by have := ordPerm_inj hord j idx hj2 hidx heq; omega,
          Or.inr ⟨j, ⟨by omega, hj2⟩, rfl⟩⟩
    · rintro ⟨hxk, (h | ⟨j, ⟨hj1, hj2⟩, rfl⟩)⟩
      · exact Or.inl h
      · have hne : j ≠ idx := fun h ↦ by subst h; exact hxk rfl
        exact Or.inr ⟨j, ⟨by omega, hj2⟩, rfl⟩

/-- Allocation and sentinel-write preamble of `dllCoversProg`. -/
theorem dllAlloc_pres (M : ℕ) (s : Memory.State) :
    let nxt := s.frontier + (M + 1)
    let s1 := (Memory.spec 0).clientState s (Memory.alloc (M + 1))
    let s2 := (Memory.spec 0).clientState s1 (Memory.alloc (M + 1))
    let s3 := (Memory.spec 0).clientState s2 (Memory.write (nxt + M) M)
    s1.frontier = s.frontier + (M + 1) ∧
    s2.frontier = s.frontier + 2 * M + 2 ∧
    s3.frontier = s.frontier + 2 * M + 2 ∧
    (∀ a < s.frontier, s3.mem a = s.mem a) ∧
    s3.mem (nxt + M) = M := by
  set nxt := s.frontier + (M + 1)
  set s1 := (Memory.spec 0).clientState s (Memory.alloc (M + 1))
  set s2 := (Memory.spec 0).clientState s1 (Memory.alloc (M + 1))
  set s3 := (Memory.spec 0).clientState s2 (Memory.write (nxt + M) M)
  have hs1_fr : s1.frontier = s.frontier + (M + 1) := rfl
  have hs2_fr : s2.frontier = s.frontier + 2 * M + 2 := by
    change s.frontier + (M + 1) + (M + 1) = _; omega
  have hs3_fr : s3.frontier = s.frontier + 2 * M + 2 := hs2_fr
  refine ⟨hs1_fr, hs2_fr, hs3_fr, fun a ha ↦ ?_, by
    change Function.update s2.mem (nxt + M) M (nxt + M) = M; exact Function.update_self _ _ _⟩
  have h1 : s1.mem a = s.mem a := by
    change clear s.mem s.frontier (M + 1) a = s.mem a; unfold clear; split_ifs <;> omega
  have h2 : s2.mem a = s1.mem a := by
    change clear s1.mem s1.frontier (M + 1) a = s1.mem a
    unfold clear; rw [hs1_fr]; split_ifs <;> omega
  have h3 : s3.mem a = s2.mem a := by
    change Function.update s2.mem (nxt + M) M a = s2.mem a
    rw [Function.update_of_ne (by omega)]
  exact h3.trans (h2.trans h1)

/-- Initialization phase specification: running `M` iterations of `dllInitStep` establishes
`DLLInv` on `Finset.range (M + 1)` in `≤ 4 * M` memory operations. -/
theorem dllInit_spec {w pos M n : ℕ} {s : Memory.State}
    (hM1 : 1 ≤ M) (hfrontPos : pos + M ≤ s.frontier)
    (hfitF : Fits w (s.frontier + 2 * M + 4)) :
    let prev := s.frontier
    let nxt := s.frontier + (M + 1)
    let s1 := (Memory.spec 0).clientState s (Memory.alloc (M + 1))
    let s2 := (Memory.spec 0).clientState s1 (Memory.alloc (M + 1))
    let s3 := (Memory.spec 0).clientState s2 (Memory.write (nxt + M) M)
    let p := iterate dllInitStep (((pos, n), (prev, nxt)), M) M (0, 0)
    let s4 := (Memory.spec 0).clientState s3 p
    let mg0 := ((Memory.spec 0).clientResult s3 p).2
    (Memory.spec w).ValidHistory s3 ((Memory.spec w).clientHistory s3 p) ∧
    memoryCost p s3 ≤ 4 * M ∧
    s4.frontier = s.frontier + 2 * M + 2 ∧
    (∀ a < s.frontier, s4.mem a = s.mem a) ∧
    DLLInv s4.mem pos prev nxt M n mg0 (Finset.range (M + 1)) := by
  set prev := s.frontier
  set nxt := s.frontier + (M + 1)
  set s1 := (Memory.spec 0).clientState s (Memory.alloc (M + 1))
  set s2 := (Memory.spec 0).clientState s1 (Memory.alloc (M + 1))
  set s3 := (Memory.spec 0).clientState s2 (Memory.write (nxt + M) M)
  obtain ⟨_, _, hs3_fr, hs3_pres, hs3_nxtM⟩ := dllAlloc_pres M s
  have hs3_fr' : s3.frontier = s.frontier + 2 * M + 2 := hs3_fr
  have hinit : ∀ rem i mg (sc : Memory.State), i + rem ≤ M → sc.frontier = s3.frontier →
      (∀ a < s.frontier, sc.mem a = s.mem a) →
      sc.mem (nxt + M) = M →
      (i = 0 → mg = 0) →
      (∀ u, 1 ≤ u → u ≤ i → sc.mem (prev + u) = u - 1) →
      (∀ u < i, sc.mem (nxt + u) = u + 1) →
      (∀ u < i, nodePos s.mem pos M n (u + 1) - nodePos s.mem pos M n u ≤ mg) →
      (0 < i → ∃ u < i, nodePos s.mem pos M n (u + 1) - nodePos s.mem pos M n u = mg) →
      let p := iterate dllInitStep (((pos, n), (prev, nxt)), M) rem (i, mg)
      let sEnd := (Memory.spec 0).clientState sc p
      let mgEnd := ((Memory.spec 0).clientResult sc p).2
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 4 * rem ∧
      sEnd.frontier = s3.frontier ∧
      (∀ a < s.frontier, sEnd.mem a = s.mem a) ∧
      sEnd.mem (nxt + M) = M ∧
      (∀ u, 1 ≤ u → u ≤ i + rem → sEnd.mem (prev + u) = u - 1) ∧
      (∀ u < i + rem, sEnd.mem (nxt + u) = u + 1) ∧
      (∀ u < i + rem, nodePos s.mem pos M n (u + 1) - nodePos s.mem pos M n u ≤ mgEnd) ∧
      (0 < i + rem →
        ∃ u < i + rem, nodePos s.mem pos M n (u + 1) - nodePos s.mem pos M n u = mgEnd) := by
    intro rem; induction rem with
    | zero =>
      intro i mg sc _ hfr hpre hM _ hpr hnx hmg1 hmg2
      simp only [iterate, Nat.add_zero]
      exact ⟨validHistory_pure w sc _, by simp [memoryCost_pure], hfr, hpre, hM, hpr, hnx,
        hmg1, hmg2⟩
    | succ rem ih =>
      intro i mg sc hirem hfr hpre hM hmg0 hpr hnx hmg1 hmg2
      have hhv : (Memory.spec w).ValidHistory sc
          ((Memory.spec w).clientHistory sc
            (dllInitStep ((((pos, n), (prev, nxt)), M), (i, mg)))) := by
        have hsc_fr : sc.frontier = s.frontier + 2 * M + 2 := hfr.trans hs3_fr'
        unfold dllInitStep; dsimp only
        refine validHistory_write_bind (by omega) (hfitF.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfitF.of_le (by omega))
            (validHistory_read_bind (by dsimp only; omega) ?_))
        split_ifs
        · exact validHistory_bind_step (validHistory_pure w _ n) (validHistory_pure w _ _)
        · exact validHistory_read_bind (by dsimp only; omega) (validHistory_pure w _ _)
      have hst : (Memory.spec 0).clientState sc
          (dllInitStep ((((pos, n), (prev, nxt)), M), (i, mg))) =
          ⟨Function.update (Function.update sc.mem (prev + (i + 1)) i) (nxt + i) (i + 1),
            sc.frontier⟩ := by
        unfold dllInitStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientState_read]
        split_ifs
        · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
            StateTransitionSpec.clientState_pure]
        · rw [StateTransitionSpec.clientState_bind, clientState_read,
            StateTransitionSpec.clientState_pure]
      have hgap_eq : (Memory.spec 0).clientResult sc
          (dllInitStep ((((pos, n), (prev, nxt)), M), (i, mg))) =
          (i + 1, max mg (nodePos s.mem pos M n (i + 1) - nodePos s.mem pos M n i)) := by
        unfold dllInitStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_write,
          StateTransitionSpec.clientResult_bind, clientState_write,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
        have hp_i : (Function.update (Function.update sc.mem (prev + (i + 1)) i) (nxt + i) (i + 1))
            (pos + i) = nodePos s.mem pos M n i := by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hpre _ (by omega)]
          simp [nodePos, show i ≠ M by omega]
        dsimp only; rw [hp_i]
        by_cases hiM : i + 1 = M
        · simp only [hiM, ↓reduceIte, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_pure, nodePos]
        · simp only [hiM, ↓reduceIte, StateTransitionSpec.clientResult_bind,
            clientResult_read, StateTransitionSpec.clientResult_pure, nodePos]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hpre _ (by omega)]
      have hcost : memoryCost (dllInitStep ((((pos, n), (prev, nxt)), M), (i, mg))) sc ≤ 4 := by
        unfold dllInitStep; dsimp only
        rw [memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_read, clientState_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_pure, StateTransitionSpec.clientState_pure,
            memoryCost_pure]; omega
        · rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_pure]
      set mg' := max mg (nodePos s.mem pos M n (i + 1) - nodePos s.mem pos M n i)
      have ih' := ih (i + 1) mg'
        ((Memory.spec 0).clientState sc (dllInitStep ((((pos, n), (prev, nxt)), M), (i, mg))))
        (by omega) (by rw [hst]; exact hfr)
        (fun a ha ↦ by
          rw [hst]; dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hpre a ha)
        (by
          rw [hst]; dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hM)
        (fun h ↦ by omega)
        (fun u hu1 hu2 ↦ by
          rw [hst]; dsimp only
          by_cases hui : u = i + 1
          · subst hui; rw [Function.update_of_ne (by omega), Function.update_self]; omega
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hpr u hu1 (by omega))
        (fun u hu ↦ by
          rw [hst]; dsimp only
          by_cases hui : u = i
          · subst hui; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hnx u (by omega))
        (fun u hu ↦ by
          by_cases hui : u = i
          · subst hui; exact le_max_right _ _
          · exact (hmg1 u (by omega)).trans (le_max_left _ _))
        (fun _ ↦ by
          by_cases hle : mg ≤ nodePos s.mem pos M n (i + 1) - nodePos s.mem pos M n i
          · exact ⟨i, by omega, by simp [mg', Nat.max_eq_right hle]⟩
          · have hi0 : 0 < i := by
              by_contra h0; have : i = 0 := by omega
              have := hmg0 this; omega
            obtain ⟨u, hu, heq⟩ := hmg2 hi0
            exact ⟨u, by omega, by simp [mg', Nat.max_eq_left (Nat.le_of_not_ge hle), heq]⟩)
      rw [show iterate dllInitStep (((pos, n), (prev, nxt)), M) (rem + 1) (i, mg) =
            dllInitStep ((((pos, n), (prev, nxt)), M), (i, mg)) >>=
              iterate dllInitStep (((pos, n), (prev, nxt)), M) rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hgap_eq]; exact ih'.1),
        by rw [memoryCost_bind', hgap_eq]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hgap_eq]; exact ih'.2.2.1,
        fun a ha ↦ by rw [StateTransitionSpec.clientState_bind, hgap_eq]; exact ih'.2.2.2.1 a ha,
        by rw [StateTransitionSpec.clientState_bind, hgap_eq]; exact ih'.2.2.2.2.1,
        fun u hu1 hu2 ↦ by
          rw [StateTransitionSpec.clientState_bind, hgap_eq]
          exact ih'.2.2.2.2.2.1 u hu1 (by omega),
        fun u hu ↦ by
          rw [StateTransitionSpec.clientState_bind, hgap_eq]; exact ih'.2.2.2.2.2.2.1 u (by omega),
        fun u hu ↦ by
          rw [StateTransitionSpec.clientResult_bind, hgap_eq]
          exact ih'.2.2.2.2.2.2.2.1 u (by omega),
        fun hp ↦ by
          rw [StateTransitionSpec.clientResult_bind, hgap_eq]
          obtain ⟨u, hu, heq⟩ := ih'.2.2.2.2.2.2.2.2 (by omega)
          exact ⟨u, by omega, heq⟩⟩
  have h0 := hinit M 0 0 s3 (by omega) rfl hs3_pres hs3_nxtM (fun _ ↦ rfl)
    (fun _ h1 h2 ↦ by omega) (fun _ h ↦ by omega) (fun _ h ↦ by omega) (fun h ↦ by omega)
  have hnode_eq : ∀ u ≤ M, nodePos ((Memory.spec 0).clientState s3 _).mem pos M n u =
      nodePos s.mem pos M n u := fun u hu ↦ by
    unfold nodePos; split_ifs with hM'
    · rfl
    · exact h0.2.2.2.1 _ (by omega)
  refine ⟨h0.1, h0.2.1, h0.2.2.1.trans hs3_fr, h0.2.2.2.1, ?_⟩
  refine ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega),
    fun x hx ↦ by rw [Finset.mem_range] at hx; omega, ?_, ?_, ?_, ?_⟩
  · intro x hx hxpos
    rw [Finset.mem_range] at hx
    rw [h0.2.2.2.2.2.1 x (by omega) (by omega)]
    exact ⟨Finset.mem_range.mpr (by omega), by omega, fun y hy hylt ↦ by omega⟩
  · intro x hx hxlt
    rw [Finset.mem_range] at hx
    rw [h0.2.2.2.2.2.2.1 x (by omega)]
    exact ⟨Finset.mem_range.mpr (by omega), by omega, fun y hy hylt ↦ by omega⟩
  · intro a ha b hb hab hno
    rw [Finset.mem_range] at ha hb
    have hba : b = a + 1 := by
      by_contra hne
      have := hno (a + 1) (Finset.mem_range.mpr (by omega)) (by omega)
      omega
    subst hba
    rw [hnode_eq _ (by omega), hnode_eq _ (by omega)]
    exact h0.2.2.2.2.2.2.2.1 a (by omega)
  · obtain ⟨u, hu, heq⟩ := h0.2.2.2.2.2.2.2.2 (by omega)
    refine ⟨u, Finset.mem_range.mpr (by omega), u + 1, Finset.mem_range.mpr (by omega),
      by omega, fun c _ hc ↦ by omega, ?_⟩
    rw [hnode_eq _ (by omega), hnode_eq _ (by omega)]; exact heq

/-- Single-node DLL unlink specification: unlinking `k` (if `0 < k`) preserves `DLLInv` on
`alive.erase k` and updates `maxGap` in `≤ 6` memory operations. -/
theorem dllUnlink_spec {w pos prev nxt M n k mg front0 : ℕ}
    {alive : Finset ℕ} {sMid : Memory.State}
    (hprev : prev = front0) (hnxt : nxt = front0 + (M + 1))
    (hfrontPos : pos + M ≤ front0) (hfr : sMid.frontier = front0 + 2 * M + 2)
    (hkM : k < M) (hk_al : 0 < k → k ∈ alive)
    (hnode_strict : ∀ a b, a < b → b ≤ M →
      nodePos sMid.mem pos M n a < nodePos sMid.mem pos M n b)
    (hdll : DLLInv sMid.mem pos prev nxt M n mg alive)
    (hfitF : Fits w (front0 + 2 * M + 4)) :
    let delProg : Memory.Prog ℕ :=
      if 0 < k then do
        let pr ← Memory.read (prev + k)
        let nx ← Memory.read (nxt + k)
        Memory.write (nxt + pr) nx
        Memory.write (prev + nx) pr
        let pPr ← Memory.read (pos + pr)
        let pNx ← if nx = M then pure n else Memory.read (pos + nx)
        pure (max mg (pNx - pPr))
      else pure mg
    let mg' := (Memory.spec 0).clientResult sMid delProg
    let sEnd := (Memory.spec 0).clientState sMid delProg
    (Memory.spec w).ValidHistory sMid ((Memory.spec w).clientHistory sMid delProg) ∧
    memoryCost delProg sMid ≤ 6 ∧
    sEnd.frontier = sMid.frontier ∧
    (∀ a < front0, sEnd.mem a = sMid.mem a) ∧
    DLLInv sEnd.mem pos prev nxt M n mg' (if k = 0 then alive else alive.erase k) := by
  dsimp only
  by_cases hk0 : 0 < k
  · simp only [hk0, ↓reduceIte, show ¬ k = 0 by omega]
    have hkal := hk_al hk0
    obtain ⟨hpr_al, hpr_lt, hpr_max⟩ := hdll.2.2.2.1 k hkal hk0
    obtain ⟨hnx_al, hnx_gt, hnx_min⟩ := hdll.2.2.2.2.1 k hkal hkM
    set pr := sMid.mem (prev + k)
    set nx := sMid.mem (nxt + k)
    have hpr_leM : pr < M := lt_trans hpr_lt hkM
    have hnx_leM : nx ≤ M := hdll.2.2.1 nx hnx_al
    have hhv_d : (Memory.spec w).ValidHistory sMid ((Memory.spec w).clientHistory sMid
        (do
          let pr' ← Memory.read (prev + k)
          let nx' ← Memory.read (nxt + k)
          Memory.write (nxt + pr') nx'
          Memory.write (prev + nx') pr'
          let pPr ← Memory.read (pos + pr')
          let pNx ← if nx' = M then pure n else Memory.read (pos + nx')
          pure (max mg (pNx - pPr)))) := by
      refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
      refine validHistory_write_bind (by omega) (hfitF.of_le (by omega))
        (validHistory_write_bind (by dsimp only; omega) (hfitF.of_le (by omega))
          (validHistory_read_bind (by dsimp only; omega) ?_))
      split_ifs
      · exact validHistory_bind_step (validHistory_pure w _ n) (validHistory_pure w _ _)
      · exact validHistory_read_bind (by dsimp only; omega) (validHistory_pure w _ _)
    have hcost_d : memoryCost (do
        let pr' ← Memory.read (prev + k)
        let nx' ← Memory.read (nxt + k)
        Memory.write (nxt + pr') nx'
        Memory.write (prev + nx') pr'
        let pPr ← Memory.read (pos + pr')
        let pNx ← if nx' = M then pure n else Memory.read (pos + nx')
        pure (max mg (pNx - pPr))) sMid ≤ 6 := by
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_read, clientState_read]
      dsimp only
      split_ifs
      · rw [memoryCost_bind', memoryCost_pure, StateTransitionSpec.clientState_pure,
          memoryCost_pure]; omega
      · rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_pure]
    have hst_d : (Memory.spec 0).clientState sMid (do
        let pr' ← Memory.read (prev + k)
        let nx' ← Memory.read (nxt + k)
        Memory.write (nxt + pr') nx'
        Memory.write (prev + nx') pr'
        let pPr ← Memory.read (pos + pr')
        let pNx ← if nx' = M then pure n else Memory.read (pos + nx')
        pure (max mg (pNx - pPr))) =
        ⟨Function.update (Function.update sMid.mem (nxt + pr) nx) (prev + nx) pr,
          sMid.frontier⟩ := by
      rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_write,
        StateTransitionSpec.clientState_bind, clientState_write,
        StateTransitionSpec.clientState_bind, clientState_read]
      dsimp only
      split_ifs
      · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
          StateTransitionSpec.clientState_pure]
      · rw [StateTransitionSpec.clientState_bind, clientState_read,
          StateTransitionSpec.clientState_pure]
    have hres_d : (Memory.spec 0).clientResult sMid (do
        let pr' ← Memory.read (prev + k)
        let nx' ← Memory.read (nxt + k)
        Memory.write (nxt + pr') nx'
        Memory.write (prev + nx') pr'
        let pPr ← Memory.read (pos + pr')
        let pNx ← if nx' = M then pure n else Memory.read (pos + nx')
        pure (max mg (pNx - pPr))) =
        max mg (nodePos sMid.mem pos M n nx - nodePos sMid.mem pos M n pr) := by
      rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientResult_bind, clientState_write,
        StateTransitionSpec.clientResult_bind, clientState_write,
        StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
      have h1' :
          (Function.update (Function.update sMid.mem (nxt + pr) nx) (prev + nx) pr) (pos + pr) =
          nodePos sMid.mem pos M n pr := by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        simp [nodePos, show pr ≠ M by omega]
      dsimp only; rw [h1']
      by_cases hnxM : nx = M
      · have hnxM' : sMid.mem (nxt + k) = M := hnxM
        simp only [hnxM, hnxM', ↓reduceIte, nodePos]
        rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_pure,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientResult_pure]
      · have hnxM' : ¬ sMid.mem (nxt + k) = M := hnxM
        simp only [hnxM, hnxM', ↓reduceIte, nodePos]
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_pure]
        dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    refine ⟨hhv_d, hcost_d, by rw [hst_d], fun a ha ↦ by
      rw [hst_d]; dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)], ?_⟩
    rw [hst_d, hres_d]; dsimp only
    set mem' := Function.update (Function.update sMid.mem (nxt + pr) nx) (prev + nx) pr
    have hnode' : ∀ u ≤ M, nodePos mem' pos M n u = nodePos sMid.mem pos M n u := fun u hu ↦ by
      unfold nodePos; split_ifs with hM'
      · rfl
      · dsimp only [mem']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    refine ⟨Finset.mem_erase.mpr ⟨by omega, hdll.1⟩, Finset.mem_erase.mpr ⟨by omega, hdll.2.1⟩,
      fun x hx ↦ hdll.2.2.1 x (Finset.mem_of_mem_erase hx), ?_, ?_, ?_, ?_⟩
    · intro x hx hxpos
      obtain ⟨hxk, hx_al⟩ := Finset.mem_erase.mp hx
      have hx_leM : x ≤ M := hdll.2.2.1 x hx_al
      by_cases hxnx : x = nx
      · subst hxnx
        have hval : mem' (prev + nx) = pr := Function.update_self _ _ _
        rw [hval]
        refine ⟨Finset.mem_erase.mpr ⟨by omega, hpr_al⟩, by omega, fun y hy hylt ↦ ?_⟩
        obtain ⟨hyk, hy_al⟩ := Finset.mem_erase.mp hy
        have hy_lt_k : y < k := by
          by_contra hge
          have h1' := hnx_min y hy_al (by omega)
          omega
        exact hpr_max y hy_al hy_lt_k
      · have hval : mem' (prev + x) = sMid.mem (prev + x) := by
          dsimp only [mem']
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        rw [hval]
        obtain ⟨hp1, hp2, hp3⟩ := hdll.2.2.2.1 x hx_al hxpos
        have hp_ne_k : sMid.mem (prev + x) ≠ k := by
          intro heq
          have hx_ge : nx ≤ x := hnx_min x hx_al (by omega)
          have hnx_le : nx ≤ sMid.mem (prev + x) := hp3 nx hnx_al (by omega)
          omega
        exact ⟨Finset.mem_erase.mpr ⟨hp_ne_k, hp1⟩, hp2,
          fun y hy hylt ↦ hp3 y (Finset.mem_of_mem_erase hy) hylt⟩
    · intro x hx hxlt
      obtain ⟨hxk, hx_al⟩ := Finset.mem_erase.mp hx
      by_cases hxpr : x = pr
      · subst hxpr
        have hval : mem' (nxt + pr) = nx := by
          dsimp only [mem']
          rw [Function.update_of_ne (by omega), Function.update_self]
        rw [hval]
        refine ⟨Finset.mem_erase.mpr ⟨by omega, hnx_al⟩, by omega, fun y hy hylt ↦ ?_⟩
        obtain ⟨hyk, hy_al⟩ := Finset.mem_erase.mp hy
        have hk_lt_y : k < y := by
          by_contra hle
          have h1' := hpr_max y hy_al (by omega)
          omega
        exact hnx_min y hy_al hk_lt_y
      · have hval : mem' (nxt + x) = sMid.mem (nxt + x) := by
          dsimp only [mem']
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        rw [hval]
        obtain ⟨hn1, hn2, hn3⟩ := hdll.2.2.2.2.1 x hx_al hxlt
        have hn_ne_k : sMid.mem (nxt + x) ≠ k := by
          intro heq
          have hx_le : x ≤ pr := hpr_max x hx_al (by omega)
          have hpr_ge : sMid.mem (nxt + x) ≤ pr := hn3 pr hpr_al (by omega)
          omega
        exact ⟨Finset.mem_erase.mpr ⟨hn_ne_k, hn1⟩, hn2,
          fun y hy hylt ↦ hn3 y (Finset.mem_of_mem_erase hy) hylt⟩
    · intro a ha b hb hab hno
      obtain ⟨hak, ha_al⟩ := Finset.mem_erase.mp ha
      obtain ⟨hbk, hb_al⟩ := Finset.mem_erase.mp hb
      rw [hnode' _ (hdll.2.2.1 b hb_al), hnode' _ (hdll.2.2.1 a ha_al)]
      by_cases hk_bet : a < k ∧ k < b
      · have ha_eq : a = pr := by
          have h1' := hpr_max a ha_al hk_bet.1
          by_contra hne
          have h2' := hno pr (Finset.mem_erase.mpr ⟨by omega, hpr_al⟩) (by omega)
          omega
        have hb_eq : b = nx := by
          have h1' := hnx_min b hb_al hk_bet.2
          by_contra hne
          have h2' := hno nx (Finset.mem_erase.mpr ⟨by omega, hnx_al⟩) (by omega)
          omega
        subst ha_eq; subst hb_eq; exact le_max_right _ _
      · refine (hdll.2.2.2.2.2.1 a ha_al b hb_al hab fun c hc hac ↦ ?_).trans (le_max_left _ _)
        by_cases hck : c = k
        · subst hck; omega
        · exact hno c (Finset.mem_erase.mpr ⟨hck, hc⟩) hac
    · by_cases hle_mg : mg ≤ nodePos sMid.mem pos M n nx - nodePos sMid.mem pos M n pr
      · refine ⟨pr, Finset.mem_erase.mpr ⟨by omega, hpr_al⟩,
          nx, Finset.mem_erase.mpr ⟨by omega, hnx_al⟩, by omega, fun c hc hpc ↦ ?_, ?_⟩
        · obtain ⟨hck, hc_al⟩ := Finset.mem_erase.mp hc
          have hkc : k < c := by by_contra hle; have := hpr_max c hc_al (by omega); omega
          exact hnx_min c hc_al hkc
        · rw [hnode' _ hnx_leM, hnode' _ (by omega), Nat.max_eq_right hle_mg]
      · obtain ⟨a, ha_al, b, hb_al, hab, hno_old, heq_old⟩ := hdll.2.2.2.2.2.2
        have ha_ne_k : a ≠ k := by
          intro hak
          subst a
          have hb_eq : b = nx := le_antisymm (hno_old nx hnx_al hnx_gt) (hnx_min b hb_al hab)
          subst b
          have h1' := hnode_strict pr k hpr_lt (by omega)
          omega
        have hb_ne_k : b ≠ k := by
          intro hbk
          subst b
          have ha_eq : a = pr := le_antisymm (hpr_max a ha_al hab) (by
            by_contra hlt; have := hno_old pr hpr_al (by omega); omega)
          subst a
          have h1' := hnode_strict k nx hnx_gt hnx_leM
          omega
        refine ⟨a, Finset.mem_erase.mpr ⟨ha_ne_k, ha_al⟩,
          b, Finset.mem_erase.mpr ⟨hb_ne_k, hb_al⟩, hab,
          fun c hc hac ↦ hno_old c (Finset.mem_of_mem_erase hc) hac, ?_⟩
        rw [hnode' _ (hdll.2.2.1 b hb_al), hnode' _ (hdll.2.2.1 a ha_al),
          heq_old, Nat.max_eq_left (Nat.le_of_not_ge hle_mg)]
  · have hk_eq0 : k = 0 := by omega
    simp only [hk0, ↓reduceIte]
    rw [show (if k = 0 then alive else alive.erase k) = alive by simp [hk_eq0],
      StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure, memoryCost_pure]
    exact ⟨validHistory_pure w _ _, Nat.zero_le _, rfl, fun _ _ ↦ rfl, hdll⟩

/-! ## Step Evaluation Helpers & Uniform Realization Certificate (`realizes_dllCoversProg`) -/

/-- Active branch of `dllInsertStep` when `prevZ < z`, `lo < z`, and `maxGap ≤ z`. -/
theorem dllInsertStep_eq_active {apBuf logn lo prevZ maxGap z curK curPow2 : ℕ}
    (h1 : prevZ < z) (h2 : lo < z) (h3 : maxGap ≤ z) :
    dllInsertStep (((apBuf, logn), (lo, prevZ)), ((maxGap, z), (curK, curPow2))) = (do
      let kp ← advanceBucketProg ((z, logn), (curK, curPow2))
      insertAPSlotProg ((apBuf, kp.1), z)
      pure kp) := by
  unfold dllInsertStep; dsimp only; simp only [h1, h2, h3, ↓reduceIte]

/-- No-op branch of `dllInsertStep` when any guard fails. -/
theorem dllInsertStep_eq_pure {apBuf logn lo prevZ maxGap z curK curPow2 : ℕ}
    (h : ¬ (prevZ < z ∧ lo < z ∧ maxGap ≤ z)) :
    dllInsertStep (((apBuf, logn), (lo, prevZ)), ((maxGap, z), (curK, curPow2))) =
      pure (curK, curPow2) := by
  unfold dllInsertStep; dsimp only; split_ifs with h1 h2 h3
  · exact absurd ⟨h1, h2, h3⟩ h
  · rfl
  · rfl
  · rfl

/-- Exact evaluation of `dllDeleteStep` in terms of `dllInsertStep` and `dllUnlinkStep`. -/
theorem dllDeleteStep_eval
    {w pos Zval ord M prev nxt n lo apBuf logn idx mg prevZ curK curPow2 : ℕ}
    {sc : Memory.State}
    (hord_lt : ord + idx < sc.frontier) (hZ_lt : Zval + sc.mem (ord + idx) < sc.frontier) :
    let Ddel := ((((pos, Zval), (ord, M)), ((prev, nxt), (n, lo))), (apBuf, logn))
    let k := sc.mem (ord + idx)
    let z := sc.mem (Zval + k)
    let insProg := dllInsertStep (((apBuf, logn), (lo, prevZ)), ((mg, z), (curK, curPow2)))
    let sMid := (Memory.spec 0).clientState sc insProg
    let kp := (Memory.spec 0).clientResult sc insProg
    let delProg := dllUnlinkStep (((pos, n), (prev, nxt)), ((M, k), mg))
    (Memory.spec 0).clientResult sc (dllDeleteStep (Ddel, ((idx, (mg, prevZ)), (curK, curPow2)))) =
      ((idx + 1, ((Memory.spec 0).clientResult sMid delProg, if prevZ < z then z else prevZ)), kp) ∧
    (Memory.spec 0).clientState sc (dllDeleteStep (Ddel, ((idx, (mg, prevZ)), (curK, curPow2)))) =
      (Memory.spec 0).clientState sMid delProg ∧
    memoryCost (dllDeleteStep (Ddel, ((idx, (mg, prevZ)), (curK, curPow2)))) sc =
      2 + memoryCost insProg sc + memoryCost delProg sMid ∧
    ((Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc insProg) →
      (Memory.spec w).ValidHistory sMid ((Memory.spec w).clientHistory sMid delProg) →
      (Memory.spec w).ValidHistory sc
        ((Memory.spec w).clientHistory sc
          (dllDeleteStep (Ddel, ((idx, (mg, prevZ)), (curK, curPow2)))))) := by
  dsimp only; unfold dllDeleteStep; dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]
  · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
  · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
    omega
  · intro hins hdel
    refine validHistory_read_bind hord_lt (validHistory_read_bind hZ_lt ?_)
    exact validHistory_bind_step hins (validHistory_bind_step hdel (validHistory_pure w _ _))

/-- Phase decomposition of `dllCoversProg` into allocation, sentinel write,
`iterate dllInitStep`, and `iterate dllDeleteStep`. -/
theorem dllCoversProg_eval {w pos Zval ord M n lo apBuf logn : ℕ} {s : Memory.State}
    (hfitF : Fits w (s.frontier + 2 * M + 4)) :
    let d := (((pos, Zval), (ord, M)), ((n, lo), (apBuf, logn)))
    let prev := s.frontier
    let nxt := s.frontier + (M + 1)
    let s1 := (Memory.spec 0).clientState s (Memory.alloc (M + 1))
    let s2 := (Memory.spec 0).clientState s1 (Memory.alloc (M + 1))
    let s3 := (Memory.spec 0).clientState s2 (Memory.write (nxt + M) M)
    let initP := iterate dllInitStep (((pos, n), (prev, nxt)), M) M (0, 0)
    let s4 := (Memory.spec 0).clientState s3 initP
    let mg0 := ((Memory.spec 0).clientResult s3 initP).2
    let Ddel := ((((pos, Zval), (ord, M)), ((prev, nxt), (n, lo))), (apBuf, logn))
    let delP := iterate dllDeleteStep Ddel M ((0, (mg0, 0)), (0, 1))
    (Memory.spec 0).clientState s (dllCoversProg d) = (Memory.spec 0).clientState s4 delP ∧
    memoryCost (dllCoversProg d) s =
      2 * (M + 2) + 1 + memoryCost initP s3 + memoryCost delP s4 ∧
    ((Memory.spec w).ValidHistory s3 ((Memory.spec w).clientHistory s3 initP) →
      (Memory.spec w).ValidHistory s4 ((Memory.spec w).clientHistory s4 delP) →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dllCoversProg d))) := by
  obtain ⟨hs1_fr, hs2_fr, _, _, _⟩ := dllAlloc_pres M s
  intro d prev nxt s1 s2 s3 initP s4 mg0 Ddel delP
  have ha1 : (Memory.spec 0).clientResult s (Memory.alloc (M + 1)) = prev := rfl
  have ha2 : (Memory.spec 0).clientResult s1 (Memory.alloc (M + 1)) = nxt := hs1_fr
  unfold dllCoversProg; dsimp only [d]
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, ha1]
    change (Memory.spec 0).clientState s1 _ = _
    rw [StateTransitionSpec.clientState_bind, ha2]
    change (Memory.spec 0).clientState s2 _ = _
    rw [StateTransitionSpec.clientState_bind]
    change (Memory.spec 0).clientState s3 _ = _
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
  · rw [memoryCost_bind', memoryCost_alloc, ha1]
    change (M + 1 + 1) + memoryCost _ s1 = _
    rw [memoryCost_bind', memoryCost_alloc, ha2]
    change (M + 1 + 1) + ((M + 1 + 1) + memoryCost _ s2) = _
    rw [memoryCost_bind', memoryCost_write]
    change (M + 1 + 1) + ((M + 1 + 1) + (1 + memoryCost _ s3)) = _
    rw [memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
    dsimp only [initP, delP, s4, Ddel, mg0]; omega
  · intro hI hD
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by omega))) ?_
    change (Memory.spec w).ValidHistory s1 _
    rw [ha1]
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by rw [hs1_fr]; omega))) ?_
    change (Memory.spec w).ValidHistory s2 _
    rw [ha2]
    refine validHistory_write_bind (by rw [hs2_fr]; omega) (hfitF.of_le (by omega)) ?_
    change (Memory.spec w).ValidHistory s3 _
    exact validHistory_bind_step hI (validHistory_bind_step hD (validHistory_pure w _ ()))

private theorem dllInsert_state_work {lo apBuf logn prevZ mg z curK n : ℕ} {sc : Memory.State}
    (hlogn : logn = Nat.log 2 n) (hz_le : z ≤ n) (hprevZ_le : prevZ ≤ z)
    (hpow_le : 2 ^ curK ≤ max 1 (max lo prevZ)) (hKlog : curK ≤ logn)
    (hapB : ∀ j < logn + 1, sc.mem (apBuf + 3 * j + 2) ≤ max lo prevZ ∧
      (sc.mem (apBuf + 3 * j + 2) = 1 → sc.mem (apBuf + 3 * j) ≤ max lo prevZ)) :
    let insProg : Memory.Prog (ℕ × ℕ) :=
      dllInsertStep (((apBuf, logn), (lo, prevZ)), ((mg, z), (curK, 2 ^ curK)))
    let sMid := (Memory.spec 0).clientState sc insProg
    let kp := (Memory.spec 0).clientResult sc insProg
    sMid.frontier = sc.frontier ∧
    (∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → sMid.mem a = sc.mem a) ∧
    kp.2 = 2 ^ kp.1 ∧ 2 ^ kp.1 ≤ max 1 (max lo z) ∧ kp.1 ≤ logn ∧
    (∀ j < logn + 1, sMid.mem (apBuf + 3 * j + 2) ≤ max lo z ∧
      (sMid.mem (apBuf + 3 * j + 2) = 1 → sMid.mem (apBuf + 3 * j) ≤ max lo z)) ∧
    (if prevZ < z then if lo < z then if mg ≤ z then Nat.log 2 z - curK else 0 else 0 else 0) +
      (logn - kp.1) ≤ logn - curK := by
  dsimp only; unfold dllInsertStep; dsimp only
  by_cases hcond : prevZ < z ∧ lo < z ∧ mg ≤ z
  · obtain ⟨h1', h2', h3'⟩ := hcond
    have hlog_z : Nat.log 2 z ≤ logn := by rw [hlogn]; exact Nat.log_mono_right hz_le
    have hpow_z : 2 ^ curK ≤ z := by omega
    have hK_le_lz : curK ≤ Nat.log 2 z :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hpow_z
    simp only [h1', h2', h3', ↓reduceIte]
    have hadv_res := clientResult_advanceBucketProg sc hpow_z hlog_z
    have hadv_st := clientState_advanceBucketProg sc hpow_z hlog_z
    set kz := Nat.log 2 z
    have hslot := insertAPSlotProg_state_spec (apBuf := apBuf) (k := kz) (ℓ := z) (s := sc)
    rw [StateTransitionSpec.clientState_bind, hadv_st, hadv_res,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_bind, hadv_st, hadv_res,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
    refine ⟨hslot.1, fun a ha ↦ hslot.2.1 a (by omega), rfl,
      by dsimp only; have hkz_le : 2 ^ kz ≤ z := Nat.pow_log_le_self 2 (by omega); omega, hlog_z,
      fun j hj ↦ ?_, by dsimp only; omega⟩
    by_cases hjk : j = kz
    · subst j
      have hslot_val := hslot.2.2
      have hcnt_old : (readAPSlot sc.mem apBuf kz).count ≤ max lo prevZ := by
        rw [readAPSlot_count]; exact (hapB kz hj).1
      have hst_old : (readAPSlot sc.mem apBuf kz).count = 1 →
          (readAPSlot sc.mem apBuf kz).start ≤ max lo prevZ := by
        rw [readAPSlot_count, readAPSlot_start]; exact (hapB kz hj).2
      have hc_eq : ((Memory.spec 0).clientState sc (insertAPSlotProg ((apBuf, kz), z))).mem
          (apBuf + 3 * kz + 2) =
          (mergeCanonicalAP (readAPSlot sc.mem apBuf kz) ⟨z, 0, 1⟩).count :=
        (readAPSlot_count _ apBuf kz).symm.trans (congrArg ArithProg.count hslot_val)
      have hs_eq : ((Memory.spec 0).clientState sc (insertAPSlotProg ((apBuf, kz), z))).mem
          (apBuf + 3 * kz) =
          (mergeCanonicalAP (readAPSlot sc.mem apBuf kz) ⟨z, 0, 1⟩).start :=
        (readAPSlot_start _ apBuf kz).symm.trans (congrArg ArithProg.start hslot_val)
      rw [hc_eq, hs_eq, mergeCanonicalAP_count]
      refine ⟨by dsimp only; omega, fun h1c ↦ ?_⟩
      dsimp only at h1c
      have hc0 : (readAPSlot sc.mem apBuf kz).count = 0 := by omega
      rw [mergeCanonicalAP_start_of_count_zero hc0 Nat.one_ne_zero]; dsimp only; omega
    · rw [hslot.2.1 _ (by omega), hslot.2.1 _ (by omega)]
      exact ⟨(hapB j hj).1.trans (by omega), fun h ↦ ((hapB j hj).2 h).trans (by omega)⟩
  · have hnoop :
        (if prevZ < z then if lo < z then if mg ≤ z then do
            let kp ← advanceBucketProg ((z, logn), (curK, 2 ^ curK))
            insertAPSlotProg ((apBuf, kp.1), z)
            pure kp
          else pure (curK, 2 ^ curK) else pure (curK, 2 ^ curK) else pure (curK, 2 ^ curK)) =
          pure (curK, 2 ^ curK) := by
      split_ifs with h1' h2' h3'
      · exact absurd ⟨h1', h2', h3'⟩ hcond
      · rfl
      · rfl
      · rfl
    have h0 : (if prevZ < z then if lo < z then if mg ≤ z then Nat.log 2 z - curK
        else 0 else 0 else 0) = 0 := by
      split_ifs with h1' h2' h3'
      · exact absurd ⟨h1', h2', h3'⟩ hcond
      · rfl
      · rfl
      · rfl
    rw [hnoop, h0, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
    dsimp only
    exact ⟨rfl, fun _ _ ↦ rfl, rfl, by omega, hKlog,
      fun j hj ↦ ⟨(hapB j hj).1.trans (by omega), fun h ↦ ((hapB j hj).2 h).trans (by omega)⟩,
      by omega⟩

/-- Uniform `Realizes .exact` certificate for one initialization step `dllInitStep`. -/
private theorem realizes_dllInitStep :
    Realizes .exact dllInitStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p sc ↦
        let ((((pos, n), (prev, nxt)), M), (i, _mg)) := p
        1 ≤ w ∧ i < M ∧ pos + M ≤ prev ∧ prev + (M + 1) ≤ nxt ∧
        Fits w (nxt + M + 2) ∧
        (i + 1 = M → sc.mem (pos + i) ≤ n) ∧
        (i + 1 ≠ M → sc.mem (pos + i) ≤ sc.mem (pos + (i + 1))))
      (fun _ _ ↦ 0) := by
  unfold dllInitStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨pos, n⟩, ⟨prev, nxt⟩⟩, M⟩, ⟨i, mg⟩⟩
    rcases h with ⟨hw1, hiM, hposPrev, hprevNxt, hfitF, hle_n, hle_next⟩
    dsimp only
    first
      | exact hfitF.of_le (by omega)
      | (rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
         exact hle_n (by assumption))
      | (rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
         exact hle_next (by assumption))

/-- Uniform `Realizes .exact` certificate for `dllInsertStep`. -/
private theorem realizes_dllInsertStep :
    Realizes .exact dllInsertStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p sc ↦
        let (((apBuf, logn), (lo, prevZ)), ((_mg, z), (curK, curPow2))) := p
        2 ≤ w ∧
        curPow2 = 2 ^ curK ∧ 2 ^ curK ≤ max 1 (max lo prevZ) ∧ curK ≤ logn ∧ prevZ ≤ z ∧
        (0 < z → Nat.log 2 z ≤ logn) ∧
        (∀ j < logn + 1, sc.mem (apBuf + 3 * j + 2) ≤ max lo prevZ ∧
          (sc.mem (apBuf + 3 * j + 2) = 1 → sc.mem (apBuf + 3 * j) ≤ max lo prevZ)) ∧
        Fits w (apBuf + 3 * (logn + 1) + 2) ∧ Fits w (2 * z + 2) ∧ Fits w (logn + 2))
      (fun p _ ↦
        let (((_, _), (lo, prevZ)), ((mg, z), (curK, _))) := p
        if prevZ < z then
          if lo < z then if mg ≤ z then Nat.log 2 z - curK else 0 else 0
        else 0) := by
  unfold dllInsertStep
  realize [realizes_advanceBucketProg, realizes_insertAPSlotProg]
  all_goals
    rcases d with ⟨⟨⟨apBuf, logn⟩, ⟨lo, prevZ⟩⟩, ⟨⟨mg, z⟩, ⟨curK, curPow2⟩⟩⟩
    rcases h with ⟨hw2, hpow_eq, hpow_le, hKlog, hprevZ_le, hlog_z, hapB,
      hfitBuf, hfitZ, hfitLog⟩
    dsimp only at *
    subst curPow2
    first
      | omega
      | exact hfitZ.of_le (by omega)
      | (have hlz := hlog_z (by omega)
         have hpow_z : 2 ^ curK ≤ z := by omega
         try rw [clientState_advanceBucketProg s hpow_z hlz]
         rw [clientResult_advanceBucketProg s hpow_z hlz]
         dsimp only
         have hkz := hapB (Nat.log 2 z) (by omega)
         have hkz1 := hkz.1
         first
           | exact hfitBuf.of_le (by omega)
           | exact hfitZ.of_le (by omega)
           | exact fun h1c ↦ (hkz.2 h1c).trans (by omega))
      | (split_ifs <;> omega)

/-- Uniform `Realizes .exact` certificate for `dllUnlinkStep`. -/
private theorem realizes_dllUnlinkStep :
    Realizes .exact dllUnlinkStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w p sc ↦
        let (((pos, n), (prev, nxt)), ((M, k), _mg)) := p
        1 ≤ w ∧ k < M ∧ pos + M ≤ prev ∧ prev + (M + 1) ≤ nxt ∧
        (0 < k → sc.mem (prev + k) < M ∧ sc.mem (nxt + k) ≤ M ∧
          (sc.mem (nxt + k) = M → sc.mem (pos + sc.mem (prev + k)) ≤ n) ∧
          (sc.mem (nxt + k) ≠ M →
            sc.mem (pos + sc.mem (prev + k)) ≤ sc.mem (pos + sc.mem (nxt + k)))) ∧
        Fits w (nxt + M + 2))
      (fun _ _ ↦ 0) := by
  unfold dllUnlinkStep
  realize
  all_goals
    rcases d with ⟨⟨⟨pos, n⟩, ⟨prev, nxt⟩⟩, ⟨⟨M, k⟩, _mg⟩⟩
    rcases h with ⟨hw1, hkM, hposPrev, hprevNxt, hdel_ok, hfitF⟩
    dsimp only at *
    obtain ⟨hpr_lt, hnx_le, hnx_n, hnx_pos⟩ := hdel_ok (by assumption)
    first
      | exact hfitF.of_le (by omega)
      | (rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
         exact hnx_n (by assumption))
      | (rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
         exact hnx_pos (by assumption))

/-- Uniform `Realizes .exact` certificate for one deletion step `dllDeleteStep`. -/
private theorem realizes_dllDeleteStep :
    Realizes .exact dllDeleteStep
      (WordEncoding.encode (α :=
        (((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) ×
          ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)))))
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)))
      (fun w p sc ↦
        let (((((pos, Zval), (ord, M)), ((prev, nxt), (n, lo))), (apBuf, logn)),
          ((idx, (_mg, prevZ)), (curK, curPow2))) := p
        let k := sc.mem (ord + idx)
        let z := sc.mem (Zval + k)
        2 ≤ w ∧ idx < M ∧ k < M ∧ z ≤ n ∧ logn = Nat.log 2 n ∧
        pos + M ≤ prev ∧ prev + (M + 1) ≤ nxt ∧
        (apBuf + 3 * (logn + 1) ≤ pos ∨ pos + M ≤ apBuf) ∧
        apBuf + 3 * (logn + 1) ≤ prev ∧
        curPow2 = 2 ^ curK ∧ 2 ^ curK ≤ max 1 (max lo prevZ) ∧ curK ≤ logn ∧ prevZ ≤ z ∧
        (∀ j < logn + 1, sc.mem (apBuf + 3 * j + 2) ≤ max lo prevZ ∧
          (sc.mem (apBuf + 3 * j + 2) = 1 → sc.mem (apBuf + 3 * j) ≤ max lo prevZ)) ∧
        (0 < k → sc.mem (prev + k) < M ∧ sc.mem (nxt + k) ≤ M ∧
          (sc.mem (nxt + k) = M → sc.mem (pos + sc.mem (prev + k)) ≤ n) ∧
          (sc.mem (nxt + k) ≠ M →
            sc.mem (pos + sc.mem (prev + k)) ≤ sc.mem (pos + sc.mem (nxt + k)))) ∧
        Fits w (nxt + M + 2) ∧ Fits w (Zval + M + 2) ∧ Fits w (ord + M + 2) ∧
        Fits w (2 * n + 2) ∧ Fits w (logn + 2))
      (fun p sc ↦
        let ((((_, Zval), (ord, _)), ((_, _), (_, lo))), (_, _)) := p.1
        let ((idx, (mg, prevZ)), (curK, _)) := p.2
        let k := sc.mem (ord + idx)
        let z := sc.mem (Zval + k)
        if prevZ < z then
          if lo < z then if mg ≤ z then Nat.log 2 z - curK else 0 else 0
        else 0) := by
  unfold dllDeleteStep
  realize [realizes_dllInsertStep, realizes_dllUnlinkStep]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨pos, Zval⟩, ⟨ord, M⟩⟩, ⟨⟨prev, nxt⟩, ⟨n, lo⟩⟩⟩, ⟨apBuf, logn⟩⟩,
      ⟨⟨idx, ⟨mg, prevZ⟩⟩, ⟨curK, curPow2⟩⟩⟩
    rcases h with ⟨hw2, hidx, hkM, hz_le, hlogn, hposPrev, hprevNxt, hdPos, hbufPrev,
      hpow_eq, hpow_le, hKlog, hprevZ_le, hapB, hdel_ok, hfitF, hfitZ, hfitOrd, hfitN, hfitLog⟩
    dsimp only at *
    subst curPow2
    set k := s.mem (ord + idx)
    set z := s.mem (Zval + k)
    have hins := dllInsert_state_work (lo := lo) (apBuf := apBuf) (mg := mg)
      hlogn hz_le hprevZ_le hpow_le hKlog hapB
    first
      | omega
      | exact hfitF.of_le (by omega)
      | exact hfitZ.of_le (by omega)
      | exact hfitOrd.of_le (by omega)
      | exact hfitN.of_le (by omega)
      | exact fun _ ↦ by rw [hlogn]; exact Nat.log_mono_right hz_le
      | (have hpres : ∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a →
             ((Memory.spec 0).clientState s
               (dllInsertStep (((apBuf, logn), (lo, prevZ)), ((mg, z), (curK, 2 ^ curK))))).mem a =
             s.mem a := hins.2.1
         intro hk0
         obtain ⟨hpr_lt, hnx_le, hnx_n, hnx_pos⟩ := hdel_ok hk0
         have hpr_eq := hpres (prev + k) (Or.inr (by omega))
         have hnx_eq := hpres (nxt + k) (Or.inr (by omega))
         rw [hpr_eq, hnx_eq]
         refine ⟨hpr_lt, hnx_le, fun hM ↦ ?_, fun hne ↦ ?_⟩
         · rw [hpres (pos + s.mem (prev + k))
             (by rcases hdPos with h1 | h2 <;> [right; left] <;> omega)]
           exact hnx_n hM
         · rw [hpres (pos + s.mem (prev + k))
             (by rcases hdPos with h1 | h2 <;> [right; left] <;> omega),
             hpres (pos + s.mem (nxt + k))
               (by rcases hdPos with h1 | h2 <;> [right; left] <;> omega)]
           exact hnx_pos hne)

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `dllCoversProg` with telescoping work
`2 * M + logn` (`O(M + log n)` Word RAM time). -/
theorem realizes_dllCoversProg :
    Realizes .exact dllCoversProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let (((pos, Zval), (ord, M)), ((n, lo), (apBuf, logn))) := d
        2 ≤ w ∧ 1 ≤ M ∧ 1 ≤ n ∧ lo ≤ n ∧ logn = Nat.log 2 n ∧
        pos + M ≤ s.frontier ∧ Zval + M ≤ s.frontier ∧ ord + M ≤ s.frontier ∧
        apBuf + 3 * (logn + 1) ≤ s.frontier ∧
        (apBuf + 3 * (logn + 1) ≤ pos ∨ pos + M ≤ apBuf) ∧
        (apBuf + 3 * (logn + 1) ≤ Zval ∨ Zval + M ≤ apBuf) ∧
        (apBuf + 3 * (logn + 1) ≤ ord ∨ ord + M ≤ apBuf) ∧
        (∀ i < M, s.mem (pos + i) < n) ∧
        (∀ i j, i < j → j < M → s.mem (pos + i) < s.mem (pos + j)) ∧
        (∀ k < M, s.mem (Zval + k) ≤ n) ∧
        (List.ofFn fun j : Fin M ↦ s.mem (ord + j.val)).Perm (List.range M) ∧
        (∀ i j, i ≤ j → j < M →
          s.mem (Zval + s.mem (ord + i)) ≤ s.mem (Zval + s.mem (ord + j))) ∧
        (∀ j < logn + 1, s.mem (apBuf + 3 * j + 2) ≤ lo ∧
          (s.mem (apBuf + 3 * j + 2) = 1 → s.mem (apBuf + 3 * j) ≤ lo)) ∧
        Fits w (s.frontier + 2 * M + 4) ∧ Fits w (2 * n + 2) ∧ Fits w (logn + 2))
      (fun d _ ↦ 2 * d.1.2.2 + d.2.2.2) := by
  unfold dllCoversProg
  realize [realizes_dllInitStep, realizes_dllDeleteStep]
  all_goals
    try (
      rcases d with ⟨⟨⟨pos, Zval⟩, ⟨ord, M⟩⟩, ⟨⟨n, lo⟩, ⟨apBuf, logn⟩⟩⟩
      rcases h with ⟨hw2, hM1, hn1, hlo, hlogn, hfrontPos, hfrontZ, hfrontOrd, hfrontBuf,
        hdPos, hdZ, hdOrd, hpos_lt, hpos_mono, hZ_le, hord_perm, hord_sorted, hap_bnd,
        hfitF, hfitN, hfitLog⟩
      try dsimp only
      first
        | exact Nat.one_lt_two_pow (by omega)
        | exact hfitF.of_le (by omega)
        | omega)
  -- Loop 1 (`dllInitStep`) safety
  · rcases d with ⟨⟨⟨pos, Zval⟩, ⟨ord, M⟩⟩, ⟨⟨n, lo⟩, ⟨apBuf, logn⟩⟩⟩
    rcases h with ⟨hw2, hM1, hn1, hlo, hlogn, hfrontPos, hfrontZ, hfrontOrd, hfrontBuf,
      hdPos, hdZ, hdOrd, hpos_lt, hpos_mono, hZ_le, hord_perm, hord_sorted, hap_bnd,
      hfitF, hfitN, hfitLog⟩
    obtain ⟨_, _, _, hs3_pres, _⟩ := dllAlloc_pres M s
    apply iterationSafe_of_stepInv
      (I := fun rem (st : ℕ × ℕ) s' ↦ st.1 + rem = M ∧ ∀ a < s.frontier, s'.mem a = s.mem a)
    · intro rem st s' ⟨hi, hpre⟩
      dsimp only
      have hcur_eq : s'.mem (pos + st.1) = s.mem (pos + st.1) := hpre _ (by omega)
      refine ⟨⟨by omega, by omega, hfrontPos, le_rfl, hfitF.of_le (by omega),
          fun _ ↦ by rw [hcur_eq]; exact (hpos_lt st.1 (by omega)).le,
          fun hne ↦ by
            rw [hcur_eq, hpre _ (by omega)]
            exact (hpos_mono _ _ (by omega) (by omega)).le⟩,
        ?_⟩
      unfold dllInitStep; dsimp only
      rw [StateTransitionSpec.clientResult_bind, clientState_write,
        StateTransitionSpec.clientResult_bind, clientState_write,
        StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_write,
        StateTransitionSpec.clientState_bind, clientState_write,
        StateTransitionSpec.clientState_bind, clientState_read]
      refine ⟨?_, fun a ha ↦ ?_⟩
      · split_ifs
        · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_pure,
            StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientResult_pure]; omega
        · rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientResult_pure]; omega
      · split_ifs
        · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
            StateTransitionSpec.clientState_pure]
          dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hpre a ha
        · rw [StateTransitionSpec.clientState_bind, clientState_read,
            StateTransitionSpec.clientState_pure]
          dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hpre a ha
    · exact ⟨Nat.zero_add M, hs3_pres⟩
  -- Loop 2 (`dllDeleteStep`) safety
  · rcases d with ⟨⟨⟨pos, Zval⟩, ⟨ord, M⟩⟩, ⟨⟨n, lo⟩, ⟨apBuf, logn⟩⟩⟩
    rcases h with ⟨hw2, hM1, hn1, hlo, hlogn, hfrontPos, hfrontZ, hfrontOrd, hfrontBuf,
      hdPos, hdZ, hdOrd, hpos_lt, hpos_mono, hZ_le, hord_perm, hord_sorted, hap_bnd,
      hfitF, hfitN, hfitLog⟩
    have hord_lt := ordPerm_lt hord_perm
    set prev := s.frontier
    set nxt := s.frontier + (M + 1)
    have hI0 := dllInit_spec (w := w) (pos := pos) (M := M) (n := n) (s := s) hM1 hfrontPos hfitF
    have halive0 := aliveAt_zero hord_perm
    apply iterationSafe_of_stepInv
      (I := fun rem (st : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) sc ↦
        let idx := st.1.1; let mg := st.1.2.1; let prevZ := st.1.2.2
        let curK := st.2.1; let curPow2 := st.2.2
        idx + rem = M ∧ sc.frontier = s.frontier + 2 * M + 2 ∧
        (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → sc.mem a = s.mem a) ∧
        DLLInv sc.mem pos prev nxt M n mg (aliveAt s.mem ord M idx) ∧
        (idx = 0 → prevZ = 0) ∧
        (0 < idx → prevZ = s.mem (Zval + s.mem (ord + (idx - 1)))) ∧
        curPow2 = 2 ^ curK ∧ 2 ^ curK ≤ max 1 (max lo prevZ) ∧ curK ≤ logn ∧
        (∀ j < logn + 1, sc.mem (apBuf + 3 * j + 2) ≤ max lo prevZ ∧
          (sc.mem (apBuf + 3 * j + 2) = 1 → sc.mem (apBuf + 3 * j) ≤ max lo prevZ)))
    · intro rem st sc hI
      rcases st with ⟨⟨idx, ⟨mg, prevZ⟩⟩, ⟨curK, curPow2⟩⟩
      rcases hI with ⟨hidx_eq, hfr, hpre, hdll, hpz0, hpzpos, hpow_eq, hpow_le, hKlog, hapB⟩
      dsimp only at *
      subst hpow_eq
      set k := s.mem (ord + idx)
      have hkM : k < M := hord_lt idx (by omega)
      set z := s.mem (Zval + k)
      have hz_le : z ≤ n := hZ_le k hkM
      have hread_ord : sc.mem (ord + idx) = k := hpre _ (by omega) (by omega)
      have hread_Z : sc.mem (Zval + k) = z := hpre _ (by omega) (by omega)
      have hprevZ_le : prevZ ≤ z := by
        by_cases h0 : idx = 0
        · rw [hpz0 h0]; exact Nat.zero_le _
        · rw [hpzpos (by omega)]; exact hord_sorted (idx - 1) idx (by omega) (by omega)
      have hprevZ'_eq : (if prevZ < z then z else prevZ) = z := by split_ifs <;> omega
      have hins := dllInsert_state_work (lo := lo) (apBuf := apBuf) (mg := mg)
        hlogn hz_le hprevZ_le hpow_le hKlog hapB
      let insProg : Memory.Prog (ℕ × ℕ) :=
        dllInsertStep (((apBuf, logn), (lo, prevZ)), ((mg, z), (curK, 2 ^ curK)))
      set sMid := (Memory.spec 0).clientState sc insProg
      have hpres_mid : ∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → sMid.mem a = sc.mem a :=
        hins.2.1
      have hdll_mid : DLLInv sMid.mem pos prev nxt M n mg (aliveAt s.mem ord M idx) :=
        dllInv_congr (fun u _ ↦ hpres_mid _ (Or.inr (by omega)))
          (fun u _ ↦ hpres_mid _ (Or.inr (by omega)))
          (fun u hu ↦ hpres_mid _ (by rcases hdPos with h1 | h2 <;> [right; left] <;> omega))
          hdll
      have hnode_mid : ∀ a b, a < b → b ≤ M →
          nodePos sMid.mem pos M n a < nodePos sMid.mem pos M n b := by
        intro a b hab hb
        have hpos_eq : ∀ i < M, sMid.mem (pos + i) = s.mem (pos + i) := fun i hi ↦
          (hpres_mid _ (by rcases hdPos with h1 | h2 <;> [right; left] <;> omega)).trans
            (hpre _ (by omega) (by omega))
        rw [nodePos_congr (by omega) hpos_eq, nodePos_congr hb hpos_eq]
        exact nodePos_strictMono hpos_lt hpos_mono hab hb
      have hdel_sub := dllUnlink_spec (w := w) (pos := pos) (prev := prev) (nxt := nxt)
        (M := M) (n := n) (k := k) (mg := mg) (front0 := s.frontier)
        (alive := aliveAt s.mem ord M idx) (sMid := sMid) rfl rfl hfrontPos (hins.1.trans hfr) hkM
        (fun _ ↦ Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨idx, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩))
        hnode_mid hdll_mid hfitF
      have halive_succ := aliveAt_succ hord_perm (show idx < M by omega)
      refine ⟨?_, ?_⟩
      · rw [hread_ord, hread_Z]
        refine ⟨hw2, by omega, hkM, hz_le, hlogn, hfrontPos, le_rfl, hdPos, hfrontBuf,
          rfl, hpow_le, hKlog, hprevZ_le, hapB, fun hk0 ↦ ?_,
          hfitF.of_le (by omega), hfitF.of_le (by omega), hfitF.of_le (by omega), hfitN, hfitLog⟩
        have hkal : k ∈ aliveAt s.mem ord M idx :=
          Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨idx, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩)
        obtain ⟨_, hpr_lt, _⟩ := hdll.2.2.2.1 k hkal hk0
        obtain ⟨hnx_al, hnx_gt, _⟩ := hdll.2.2.2.2.1 k hkal hkM
        have hpr_ltM : sc.mem (prev + k) < M := lt_trans hpr_lt hkM
        have hnx_leM : sc.mem (nxt + k) ≤ M := hdll.2.2.1 _ hnx_al
        refine ⟨hpr_ltM, hnx_leM, fun _ ↦ by
            rw [hpre (pos + sc.mem (prev + k)) (by omega)
              (by rcases hdPos with h1 | h2 <;> [right; left] <;> omega)]
            exact (hpos_lt _ hpr_ltM).le,
          fun hne ↦ by
            rw [hpre (pos + sc.mem (prev + k)) (by omega)
                (by rcases hdPos with h1 | h2 <;> [right; left] <;> omega),
              hpre (pos + sc.mem (nxt + k)) (by omega)
                (by rcases hdPos with h1 | h2 <;> [right; left] <;> omega)]
            exact (hpos_mono _ _ (lt_trans hpr_lt hnx_gt) (by omega)).le⟩
      · unfold dllDeleteStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
          clientState_read, clientResult_read, hread_ord,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
          clientState_read, clientResult_read, hread_Z,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
        dsimp only
        have hdel_mem : ∀ a < s.frontier,
            ((Memory.spec 0).clientState sMid
              (dllUnlinkStep (((pos, n), (prev, nxt)), ((M, k), mg)))).mem a = sMid.mem a :=
          hdel_sub.2.2.2.1
        refine ⟨by omega, hdel_sub.2.2.1.trans (hins.1.trans hfr),
          fun a ha1 ha2 ↦
            (hdel_mem a ha1).trans ((hins.2.1 a ha2).trans (hpre a ha1 ha2)),
          by rw [halive_succ]; exact hdel_sub.2.2.2.2,
          fun h ↦ by omega, fun _ ↦ by simpa [z, k] using hprevZ'_eq,
          hins.2.2.1, by rw [hprevZ'_eq]; exact hins.2.2.2.1, hins.2.2.2.2.1,
          fun j hj ↦ by
            rw [hprevZ'_eq, hdel_mem _ (by omega), hdel_mem _ (by omega)]
            exact hins.2.2.2.2.2.1 j hj⟩
    · dsimp only
      refine ⟨Nat.zero_add M, hI0.2.2.1, fun a ha _ ↦ hI0.2.2.2.1 a ha,
        by rw [halive0]; exact hI0.2.2.2.2, fun _ ↦ rfl, fun h ↦ by omega,
        rfl, by omega, Nat.zero_le _, fun j hj ↦ ?_⟩
      have hm1 : ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState ((Memory.spec 0).clientState ((Memory.spec 0).clientState s
            (Memory.alloc (M + 1))) (Memory.alloc (M + 1))) (Memory.write (nxt + M) M))
          (iterate dllInitStep (((pos, n), (prev, nxt)), M) M (0, 0))).mem (apBuf + 3 * j + 2) =
          s.mem (apBuf + 3 * j + 2) := hI0.2.2.2.1 _ (by omega)
      have hm2 : ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState ((Memory.spec 0).clientState ((Memory.spec 0).clientState s
            (Memory.alloc (M + 1))) (Memory.alloc (M + 1))) (Memory.write (nxt + M) M))
          (iterate dllInitStep (((pos, n), (prev, nxt)), M) M (0, 0))).mem (apBuf + 3 * j) =
          s.mem (apBuf + 3 * j) := hI0.2.2.2.1 _ (by omega)
      exact ⟨le_of_eq_of_le hm1 ((hap_bnd j hj).1.trans (by omega)),
        fun h1 ↦ le_of_eq_of_le hm2 (((hap_bnd j hj).2 (hm1.symm.trans h1)).trans (by omega))⟩
  -- Telescoping work bound: `iterationWork dllInitStep + iterationWork dllDeleteStep ≤ 2M + logn`.
  · rcases d with ⟨⟨⟨pos, Zval⟩, ⟨ord, M⟩⟩, ⟨⟨n, lo⟩, ⟨apBuf, logn⟩⟩⟩
    rcases h with ⟨hw2, hM1, hn1, hlo, hlogn, hfrontPos, hfrontZ, hfrontOrd, hfrontBuf,
      hdPos, hdZ, hdOrd, hpos_lt, hpos_mono, hZ_le, hord_perm, hord_sorted, hap_bnd,
      hfitF, hfitN, hfitLog⟩
    have hord_lt := ordPerm_lt hord_perm
    set prev := s.frontier
    set nxt := s.frontier + (M + 1)
    set s1 := (Memory.spec 0).clientState s (Memory.alloc (M + 1))
    set s2 := (Memory.spec 0).clientState s1 (Memory.alloc (M + 1))
    set s3 := (Memory.spec 0).clientState s2 (Memory.write (nxt + M) M)
    have hI0 := dllInit_spec (w := w) (pos := pos) (M := M) (n := n) (s := s) hM1 hfrontPos hfitF
    set s4 := (Memory.spec 0).clientState s3
      (iterate dllInitStep (((pos, n), (prev, nxt)), M) M (0, 0))
    set mg0 := ((Memory.spec 0).clientResult s3
      (iterate dllInitStep (((pos, n), (prev, nxt)), M) M (0, 0))).2
    have htele : ∀ rem idx mg prevZ curK (sc : Memory.State),
        idx + rem ≤ M →
        (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → sc.mem a = s.mem a) →
        (idx = 0 → prevZ = 0) →
        (0 < idx → prevZ = s.mem (Zval + s.mem (ord + (idx - 1)))) →
        2 ^ curK ≤ max 1 (max lo prevZ) → curK ≤ logn →
        (∀ j < logn + 1, sc.mem (apBuf + 3 * j + 2) ≤ max lo prevZ ∧
          (sc.mem (apBuf + 3 * j + 2) = 1 → sc.mem (apBuf + 3 * j) ≤ max lo prevZ)) →
        iterationWork dllDeleteStep
          (fun x sc' ↦
            if x.2.1.2.2 < sc'.mem (Zval + sc'.mem (ord + x.2.1.1)) then
              if lo < sc'.mem (Zval + sc'.mem (ord + x.2.1.1)) then
                if x.2.1.2.1 ≤ sc'.mem (Zval + sc'.mem (ord + x.2.1.1)) then
                  Nat.log 2 (sc'.mem (Zval + sc'.mem (ord + x.2.1.1))) - x.2.2.1
                else 0
              else 0
            else 0)
          (((((pos, Zval), (ord, M)), ((prev, nxt), (n, lo))), (apBuf, logn)))
          rem ((idx, (mg, prevZ)), (curK, 2 ^ curK)) sc ≤ rem + (logn - curK) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _ _ _ _ _ _ _ _ _; simp [iterationWork]
      | succ rem ih =>
        intro idx mg prevZ curK sc hirem hpre hpz0 hpzpos hpowK hKlog hapB
        set k := s.mem (ord + idx)
        have hkM : k < M := hord_lt idx (by omega)
        set z := s.mem (Zval + k)
        have hz_le : z ≤ n := hZ_le k hkM
        have hread_ord : sc.mem (ord + idx) = k := hpre _ (by omega) (by omega)
        have hread_Z : sc.mem (Zval + k) = z := hpre _ (by omega) (by omega)
        have hprevZ_le : prevZ ≤ z := by
          by_cases h0 : idx = 0
          · rw [hpz0 h0]; exact Nat.zero_le _
          · rw [hpzpos (by omega)]; exact hord_sorted (idx - 1) idx (by omega) (by omega)
        have hprevZ'_eq : (if prevZ < z then z else prevZ) = z := by split_ifs <;> omega
        have hins := dllInsert_state_work (lo := lo) (apBuf := apBuf) (mg := mg)
          hlogn hz_le hprevZ_le hpowK hKlog hapB
        let insProg : Memory.Prog (ℕ × ℕ) :=
          dllInsertStep (((apBuf, logn), (lo, prevZ)), ((mg, z), (curK, 2 ^ curK)))
        set sMid := (Memory.spec 0).clientState sc insProg
        set kp := (Memory.spec 0).clientResult sc insProg
        have hdel_pres : ∀ a < s.frontier,
            ((Memory.spec 0).clientState sMid
              (dllUnlinkStep (((pos, n), (prev, nxt)), ((M, k), mg)))).mem a = sMid.mem a := by
          intro a ha
          unfold dllUnlinkStep; dsimp only
          by_cases hk0 : 0 < k
          · simp only [hk0, ↓reduceIte]
            rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
              StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
              StateTransitionSpec.clientState_bind, clientState_write,
              StateTransitionSpec.clientState_bind, clientState_write,
              StateTransitionSpec.clientState_bind, clientState_read]
            dsimp only; split_ifs
            · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
                StateTransitionSpec.clientState_pure]
              dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            · rw [StateTransitionSpec.clientState_bind, clientState_read,
                StateTransitionSpec.clientState_pure]
              dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          · simp only [hk0, ↓reduceIte]; rw [StateTransitionSpec.clientState_pure]
        simp only [iterationWork]
        have hstep_res : (Memory.spec 0).clientResult sc (dllDeleteStep
              ((((((pos, Zval), (ord, M)), ((prev, nxt), (n, lo))), (apBuf, logn)),
                ((idx, (mg, prevZ)), (curK, 2 ^ curK))))) =
            ((idx + 1, ((Memory.spec 0).clientResult sMid
              (dllUnlinkStep (((pos, n), (prev, nxt)), ((M, k), mg))), z)), kp) := by
          unfold dllDeleteStep; dsimp only
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hread_ord,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hread_Z,
            StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_pure, hprevZ'_eq]
        have hstep_st : (Memory.spec 0).clientState sc (dllDeleteStep
              ((((((pos, Zval), (ord, M)), ((prev, nxt), (n, lo))), (apBuf, logn)),
                ((idx, (mg, prevZ)), (curK, 2 ^ curK))))) =
            (Memory.spec 0).clientState sMid
              (dllUnlinkStep (((pos, n), (prev, nxt)), ((M, k), mg))) := by
          unfold dllDeleteStep; dsimp only
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hread_ord,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hread_Z,
            StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
            StateTransitionSpec.clientState_pure]
        rw [hstep_res, hstep_st, hread_ord, hread_Z]
        have hkp_eq : kp = (kp.1, 2 ^ kp.1) := Prod.ext rfl hins.2.2.1
        set mgNext := (Memory.spec 0).clientResult sMid
          (dllUnlinkStep (((pos, n), (prev, nxt)), ((M, k), mg)))
        set sNext := (Memory.spec 0).clientState sMid
          (dllUnlinkStep (((pos, n), (prev, nxt)), ((M, k), mg)))
        have hstep_ih := ih (idx + 1) mgNext z kp.1 sNext (by omega)
          (fun a ha1 ha2 ↦ (hdel_pres a ha1).trans ((hins.2.1 a ha2).trans (hpre a ha1 ha2)))
          (fun h ↦ by omega) (fun _ ↦ rfl) hins.2.2.2.1 hins.2.2.2.2.1
          (fun j hj ↦ by
            rw [hdel_pres _ (by omega), hdel_pres _ (by omega)]
            exact hins.2.2.2.2.2.1 j hj)
        rw [← hkp_eq] at hstep_ih
        have hle_w := hins.2.2.2.2.2.2
        have hkp1_eq : ((Memory.spec 0).clientResult sc
            (dllInsertStep (((apBuf, logn), (lo, prevZ)), ((mg, z), (curK, 2 ^ curK))))).1 =
            kp.1 := rfl
        rw [hkp1_eq] at hle_w
        omega
    have hbound := htele M 0 mg0 0 0 s4 (by omega) (fun a ha _ ↦ hI0.2.2.2.1 a ha)
      (fun _ ↦ rfl) (fun h ↦ by omega) (by omega) (Nat.zero_le _)
      (fun j hj ↦ by
        rw [hI0.2.2.2.1 _ (by omega), hI0.2.2.2.1 _ (by omega)]
        simpa using hap_bnd j hj)
    have hbound' :
        iterationWork dllDeleteStep
          (fun x sc' ↦
            if x.2.1.2.2 < sc'.mem (Zval + sc'.mem (ord + x.2.1.1)) then
              if lo < sc'.mem (Zval + sc'.mem (ord + x.2.1.1)) then
                if x.2.1.2.1 ≤ sc'.mem (Zval + sc'.mem (ord + x.2.1.1)) then
                  Nat.log 2 (sc'.mem (Zval + sc'.mem (ord + x.2.1.1))) - x.2.2.1
                else 0
              else 0
            else 0)
          (((((pos, Zval), (ord, M)), ((prev, nxt), (n, lo))), (apBuf, logn)))
          M ((0, (mg0, 0)), (0, 1)) s4 ≤ M + logn := by
      simpa only [Nat.pow_zero, Nat.sub_zero] using hbound
    exact hbound'.trans (by dsimp only; omega)

end Papers.arxiv_2409_14559

end
