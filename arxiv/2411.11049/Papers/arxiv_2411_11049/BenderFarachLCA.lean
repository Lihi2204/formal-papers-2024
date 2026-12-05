module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.BenderFarachLCAProg
import Papers.arxiv_2411_11049.BenderFarachLCADfs
import Papers.arxiv_2411_11049.BenderFarachLCARmq
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.MapOp

/-!
# Bender–Farach-Colton `O(n)`/`O(1)` Pairwise LCA on the Word RAM

Full correctness and running-time proofs for the Bender–Farach-Colton (2000) `O(n)`-preprocessing,
`O(1)`-query pairwise LCA data structure on the deterministic width-blind standard-basis Word RAM
(`Program .standard r`, `¬ prog.ReadsWidth`, `prog.IsRandFree`), formalizing the LCA oracle cited
at `main.tex:392–399` completely from first principles under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2411_11049.LcaTables`: read-only memory invariant of the Bender–Farach-Colton
  header, Euler tour, depth, first-visit, floor-log, block-mask, micro-block, and sparse tables.
* `Papers.arxiv_2411_11049.PreprocessedTree`: full preprocessed rooted-tree invariant extending
  `LcaTables` with the pre-zeroed `3 * n`-word virtual-tree scratch prefix.

## Main results

* `Papers.arxiv_2411_11049.exists_bfc_lca_wordRAM`: existence of uniform deterministic
  width-blind standard-basis Word-RAM preprocessing (`O(n)` instructions) and read-only pairwise
  LCA query (`O(1)` instructions) programs.
-/

namespace Papers.arxiv_2411_11049

open SimpleGraph
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec
open BfcInternal

/-! ### Public `LcaTables` and `PreprocessedTree` Invariants -/

public section

/-- Read-only Word-RAM memory invariant of the Bender–Farach-Colton tables for `inst` rooted at
`handle`, independent of the contents of the virtual-tree scratch region `[bScratch, wsEnd)`. -/
structure LcaTables (inst : TreeInstance) (w handle : ℕ) (s : Memory.State) : Prop where
  wsEnd_le_frontier : s.mem (handle + 15) ≤ s.frontier
  fit_frontier : Fits w s.frontier
  fit_17 : Fits w 17
  hdr_n : s.mem handle = inst.n
  hdr_s : s.mem (handle + 1) = inst.s.val
  hdr_E : s.mem (handle + 2) = inst.eulerLen
  hdr_b : s.mem (handle + 3) = rmqBlockSize inst.eulerLen
  hdr_B : s.mem (handle + 4) = rmqNumBlocks inst.eulerLen
  hdr_bSq : s.mem (handle + 5) = rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen
  hdr_euler : s.mem (handle + 9) = handle + 16
  hdr_edepth : s.mem (handle + 10) = handle + 16 + 2 * inst.n
  hdr_first : s.mem (handle + 11) = handle + 16 + 4 * inst.n
  hdr_depth : s.mem (handle + 12) = handle + 16 + 5 * inst.n
  hdr_lg : s.mem (handle + 13) = handle + 16 + 6 * inst.n
  hdr_mask : s.mem (handle + 14) = handle + 16 + 8 * inst.n + 1
  bSparse_ge : handle + 14 * inst.n + 17 ≤ s.mem (handle + 6)
  bMicro_eq : s.mem (handle + 7) = s.mem (handle + 6) +
    rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1)
  bScratch_eq : s.mem (handle + 8) = s.mem (handle + 7) +
    2 ^ (rmqBlockSize inst.eulerLen - 1) * (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen)
  wsEnd_eq : s.mem (handle + 15) = s.mem (handle + 8) + 11 * inst.n + 2
  euler_mem : ∀ k : Fin inst.eulerLen, s.mem (handle + 16 + k.val) = (inst.euler k).val
  edepth_mem : ∀ k : Fin inst.eulerLen,
    s.mem (handle + 16 + 2 * inst.n + k.val) = inst.edepth k
  first_mem : ∀ v : Fin inst.n, s.mem (handle + 16 + 4 * inst.n + v.val) = inst.firstIdx v
  depth_mem : ∀ v : Fin inst.n,
    s.mem (handle + 16 + 5 * inst.n + v.val) = inst.T.vertexLength inst.s v
  lg_mem : ∀ k, 1 ≤ k → k ≤ inst.eulerLen →
    s.mem (handle + 16 + 6 * inst.n + k) = Nat.log 2 k
  mask_mem : ∀ p < rmqNumBlocks inst.eulerLen,
    s.mem (handle + 16 + 8 * inst.n + 1 + p) = rmqBlockMask inst.edepth p
  micro_mem : ∀ m < 2 ^ (rmqBlockSize inst.eulerLen - 1),
    ∀ r < rmqBlockSize inst.eulerLen, ∀ c < rmqBlockSize inst.eulerLen, r ≤ c →
      s.mem (s.mem (handle + 7) + m * (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) +
        r * rmqBlockSize inst.eulerLen + c) =
      rmqMicroArgmin (rmqBlockSize inst.eulerLen) m r (c - r)
  sparse_mem : ∀ j ≤ Nat.log 2 (rmqNumBlocks inst.eulerLen),
    ∀ i, i + 2 ^ j ≤ rmqNumBlocks inst.eulerLen →
      ∃ hc : s.mem (s.mem (handle + 6) + j * rmqNumBlocks inst.eulerLen + i) < inst.eulerLen,
        i * rmqBlockSize inst.eulerLen ≤
          s.mem (s.mem (handle + 6) + j * rmqNumBlocks inst.eulerLen + i) ∧
        s.mem (s.mem (handle + 6) + j * rmqNumBlocks inst.eulerLen + i) <
          (i + 2 ^ j) * rmqBlockSize inst.eulerLen ∧
        ∀ t : Fin inst.eulerLen,
          i * rmqBlockSize inst.eulerLen ≤ t.val →
          t.val < (i + 2 ^ j) * rmqBlockSize inst.eulerLen →
          inst.edepth ⟨s.mem (s.mem (handle + 6) + j * rmqNumBlocks inst.eulerLen + i), hc⟩ ≤
            inst.edepth t

/-- Exact Word-RAM memory invariant of a Bender–Farach-Colton preprocessed rooted tree `inst`
rooted at `handle`, extending `LcaTables` with the zeroed `3 * n`-word virtual-tree scratch
prefix so multiple queries can reuse the structure in `O(|M|)` time. -/
structure PreprocessedTree (inst : TreeInstance) (w handle : ℕ) (s : Memory.State) : Prop
    extends LcaTables inst w handle s where
  scratch_zero : ∀ i < 3 * inst.n, s.mem (s.mem (handle + 8) + i) = 0

/-- Any state mutation preserving `[0, bScratch)` and `frontier` (with `Fits w s'.frontier`)
preserves all read-only `LcaTables`. -/
theorem LcaTables.preserved_of_mem_eq_below {inst : TreeInstance} {w handle : ℕ}
    {s s' : Memory.State} (h : LcaTables inst w handle s)
    (hfr : s.frontier ≤ s'.frontier) (hfit : Fits w s'.frontier)
    (heq : ∀ x < s.mem (handle + 8), s'.mem x = s.mem x) :
    LcaTables inst w handle s' := by
  have hE_eq : inst.eulerLen = 2 * inst.n - 1 := rfl
  have hE_pos : 1 ≤ inst.eulerLen := inst.eulerLen_pos
  have hB_le : rmqNumBlocks inst.eulerLen ≤ inst.eulerLen := rmqNumBlocks_le _ hE_pos
  have hsp_ge := h.bSparse_ge
  have hmi_eq := h.bMicro_eq
  have hsc_eq := h.bScratch_eq
  have hhdr : ∀ k ≤ 15, s'.mem (handle + k) = s.mem (handle + k) := fun k hk ↦
    heq _ (by omega)
  refine
    { wsEnd_le_frontier := by rw [hhdr 15 (by omega)]; exact le_trans h.wsEnd_le_frontier hfr
      fit_frontier := hfit
      fit_17 := h.fit_17
      hdr_n := by simpa using (hhdr 0 (by omega)).trans h.hdr_n
      hdr_s := (hhdr 1 (by omega)).trans h.hdr_s
      hdr_E := (hhdr 2 (by omega)).trans h.hdr_E
      hdr_b := (hhdr 3 (by omega)).trans h.hdr_b
      hdr_B := (hhdr 4 (by omega)).trans h.hdr_B
      hdr_bSq := (hhdr 5 (by omega)).trans h.hdr_bSq
      hdr_euler := (hhdr 9 (by omega)).trans h.hdr_euler
      hdr_edepth := (hhdr 10 (by omega)).trans h.hdr_edepth
      hdr_first := (hhdr 11 (by omega)).trans h.hdr_first
      hdr_depth := (hhdr 12 (by omega)).trans h.hdr_depth
      hdr_lg := (hhdr 13 (by omega)).trans h.hdr_lg
      hdr_mask := (hhdr 14 (by omega)).trans h.hdr_mask
      bSparse_ge := by rw [hhdr 6 (by omega)]; exact hsp_ge
      bMicro_eq := by rw [hhdr 7 (by omega), hhdr 6 (by omega)]; exact hmi_eq
      bScratch_eq := by rw [hhdr 8 (by omega), hhdr 7 (by omega)]; exact hsc_eq
      wsEnd_eq := by rw [hhdr 15 (by omega), hhdr 8 (by omega)]; exact h.wsEnd_eq
      euler_mem := fun k ↦ by
        rw [heq _ (by have := k.isLt; omega)]; exact h.euler_mem k
      edepth_mem := fun k ↦ by
        rw [heq _ (by have := k.isLt; omega)]; exact h.edepth_mem k
      first_mem := fun v ↦ by
        rw [heq _ (by have := v.isLt; omega)]; exact h.first_mem v
      depth_mem := fun v ↦ by
        rw [heq _ (by have := v.isLt; omega)]; exact h.depth_mem v
      lg_mem := fun k hk1 hk2 ↦ by
        rw [heq _ (by omega)]; exact h.lg_mem k hk1 hk2
      mask_mem := fun p hp ↦ by
        rw [heq _ (by omega)]; exact h.mask_mem p hp
      micro_mem := fun m hm r hr c hc hrc ↦ by
        rw [hhdr 7 (by omega), heq]
        · exact h.micro_mem m hm r hr c hc hrc
        · set b := rmqBlockSize inst.eulerLen
          have h1 : (m + 1) * (b * b) ≤ 2 ^ (b - 1) * (b * b) := Nat.mul_le_mul_right _ (by omega)
          have h2 : (r + 1) * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1 h2
          omega
      sparse_mem := fun j hj i hi ↦ by
        rw [hhdr 6 (by omega), heq]
        · exact h.sparse_mem j hj i hi
        · set B := rmqNumBlocks inst.eulerLen
          have h1 : (j + 1) * B ≤ (Nat.log 2 B + 1) * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have h2 : 0 < 2 ^ j := Nat.two_pow_pos j
          rw [Nat.mul_comm B (Nat.log 2 B + 1)] at hmi_eq
          omega }

/-- Any scratch-only mutation preserving `[0, bScratch)`, extending/keeping `frontier`, and
re-zeroing `[bScratch, bScratch + 3 * n)` preserves `PreprocessedTree`. -/
theorem PreprocessedTree.preserved_of_scratch_write {inst : TreeInstance} {w handle : ℕ}
    {s s' : Memory.State} (h : PreprocessedTree inst w handle s)
    (hfr : s.frontier ≤ s'.frontier) (hfit : Fits w s'.frontier)
    (heq : ∀ x < s.mem (handle + 8), s'.mem x = s.mem x)
    (hzero : ∀ i < 3 * inst.n, s'.mem (s.mem (handle + 8) + i) = 0) :
    PreprocessedTree inst w handle s' := by
  have hlca := h.toLcaTables.preserved_of_mem_eq_below hfr hfit heq
  have hsc : s'.mem (handle + 8) = s.mem (handle + 8) :=
    heq (handle + 8) (by have := h.bSparse_ge; have := h.bMicro_eq; have := h.bScratch_eq; omega)
  exact ⟨hlca, fun i hi ↦ by rw [hsc]; exact hzero i hi⟩

end

/-! ### Complete Preprocessing & Query Specifications (`BfcInternal`) -/

namespace BfcInternal

private lemma clientResult_alloc (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientResult s (Memory.alloc k) = s.frontier := rfl

private lemma clientState_alloc (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientState s (Memory.alloc k) =
      ⟨clear s.mem s.frontier k, s.frontier + k⟩ := rfl

public section

private theorem rmqBuildProg_pre_of_states (inst : TreeInstance) {w base : ℕ}
    {s_lg s_alloc2 s_micro s_blk s_sp : Memory.State}
    (hfit17 : Fits w 17)
    (hbSparse_eq : s_lg.frontier = base + (14 * inst.n + 17))
    (hfit_ws : Fits w (s_lg.frontier +
      (rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1) +
        2 ^ (rmqBlockSize inst.eulerLen - 1) *
          (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen)) + 11 * inst.n + 2))
    (halloc2_below : ∀ x < s_lg.frontier, s_alloc2.mem x = s_lg.mem x)
    (halloc2_zero : ∀ x, s_lg.frontier ≤ x →
      x < s_lg.frontier +
        (rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1) +
          2 ^ (rmqBlockSize inst.eulerLen - 1) *
            (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen)) + 11 * inst.n + 2 →
      s_alloc2.mem x = 0)
    (hm_below : ∀ x < s_lg.frontier +
        rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1),
      s_micro.mem x = s_alloc2.mem x)
    (hm_above : ∀ x, s_lg.frontier +
        rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1) +
        2 ^ (rmqBlockSize inst.eulerLen - 1) *
          (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) ≤ x →
      s_micro.mem x = s_alloc2.mem x)
    (hm_vals : ∀ m < 2 ^ (rmqBlockSize inst.eulerLen - 1),
      ∀ r < rmqBlockSize inst.eulerLen, ∀ c < rmqBlockSize inst.eulerLen, r ≤ c →
        s_micro.mem (s_lg.frontier +
          rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1) +
          m * (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) +
          r * rmqBlockSize inst.eulerLen + c) =
        rmqMicroArgmin (rmqBlockSize inst.eulerLen) m r (c - r))
    (hblk_frame : ∀ x,
      (x < base + 16 + 8 * inst.n + 1 ∨
        base + 16 + 8 * inst.n + 1 + rmqNumBlocks inst.eulerLen ≤ x) →
      (x < s_lg.frontier ∨ s_lg.frontier + rmqNumBlocks inst.eulerLen ≤ x) →
      s_blk.mem x = s_micro.mem x)
    (hblk_masks : ∀ p < rmqNumBlocks inst.eulerLen,
      s_blk.mem (base + 16 + 8 * inst.n + 1 + p) = rmqBlockMask inst.edepth p)
    (hsp_frame : ∀ x, x < s_lg.frontier ∨
      s_lg.frontier +
        rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1) ≤ x →
      s_sp.mem x = s_blk.mem x)
    (hsp_rows : ∀ j ≤ Nat.log 2 (rmqNumBlocks inst.eulerLen),
      ∀ i, i + 2 ^ j ≤ rmqNumBlocks inst.eulerLen →
        ∃ hc : s_sp.mem (s_lg.frontier + j * rmqNumBlocks inst.eulerLen + i) < inst.eulerLen,
          i * rmqBlockSize inst.eulerLen ≤
            s_sp.mem (s_lg.frontier + j * rmqNumBlocks inst.eulerLen + i) ∧
          s_sp.mem (s_lg.frontier + j * rmqNumBlocks inst.eulerLen + i) <
            (i + 2 ^ j) * rmqBlockSize inst.eulerLen ∧
          ∀ t : Fin inst.eulerLen,
            i * rmqBlockSize inst.eulerLen ≤ t.val →
            t.val < (i + 2 ^ j) * rmqBlockSize inst.eulerLen →
            inst.edepth ⟨s_sp.mem (s_lg.frontier + j * rmqNumBlocks inst.eulerLen + i), hc⟩ ≤
              inst.edepth t)
    (heuler_lg : ∀ k : Fin inst.eulerLen, s_lg.mem (base + 16 + k.val) = (inst.euler k).val)
    (hed_lg : ∀ k : Fin inst.eulerLen,
      s_lg.mem (base + 16 + 2 * inst.n + k.val) = inst.edepth k)
    (hfirst_lg : ∀ v : Fin inst.n, s_lg.mem (base + 16 + 4 * inst.n + v.val) = inst.firstIdx v)
    (hdep_lg : ∀ v : Fin inst.n,
      s_lg.mem (base + 16 + 5 * inst.n + v.val) = inst.T.vertexLength inst.s v)
    (hlg_lg : ∀ k, 1 ≤ k → k ≤ inst.eulerLen →
      s_lg.mem (base + 16 + 6 * inst.n + k) = Nat.log 2 k) :
    let E := inst.eulerLen
    let b := rmqBlockSize E
    let B := rmqNumBlocks E
    let bSparse := s_lg.frontier
    let bMicro := bSparse + B * (Nat.log 2 B + 1)
    let bScratch := bMicro + 2 ^ (b - 1) * (b * b)
    let wsEnd := bScratch + 11 * inst.n + 2
    let hArgs : HeaderWriteArgs :=
      ⟨base, inst.n, inst.s.val, E, b, B, b * b, bSparse, bMicro, bScratch, wsEnd⟩
    PreprocessedTree inst w base ⟨headerWriteMem s_sp.mem hArgs, wsEnd⟩ := by
  dsimp only
  have hn := inst.hn
  have hE_pos : 1 ≤ inst.eulerLen := inst.eulerLen_pos
  have hE_val : inst.eulerLen = 2 * inst.n - 1 := rfl
  have hB_le : rmqNumBlocks inst.eulerLen ≤ inst.eulerLen := rmqNumBlocks_le _ hE_pos
  have hB_le_sp : rmqNumBlocks inst.eulerLen ≤
      rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  let hArgs : HeaderWriteArgs :=
    ⟨base, inst.n, inst.s.val, inst.eulerLen, rmqBlockSize inst.eulerLen,
      rmqNumBlocks inst.eulerLen, rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen,
      s_lg.frontier,
      s_lg.frontier + rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1),
      s_lg.frontier + rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1) +
        2 ^ (rmqBlockSize inst.eulerLen - 1) *
          (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen),
      s_lg.frontier + rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1) +
        2 ^ (rmqBlockSize inst.eulerLen - 1) *
          (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) + 11 * inst.n + 2⟩
  have hr := headerWriteMem_reads (m := s_sp.mem) (a := hArgs)
  dsimp only [hArgs] at hr
  have hhdr_above : ∀ x, base + 16 ≤ x → headerWriteMem s_sp.mem hArgs x = s_sp.mem x :=
    fun x hx ↦ headerWriteMem_other (Or.inr hx)
  have hread_below_mask : ∀ x, base + 16 ≤ x → x < base + 16 + 8 * inst.n + 1 →
      headerWriteMem s_sp.mem hArgs x = s_lg.mem x := by
    intro x hx1 hx2
    rw [hhdr_above x hx1, hsp_frame x (Or.inl (by omega)),
      hblk_frame x (Or.inl (by omega)) (Or.inl (by omega)), hm_below x (by omega),
      halloc2_below x (by omega)]
  refine
    { wsEnd_le_frontier := by dsimp only; rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      fit_frontier := by simpa only [Nat.add_assoc] using hfit_ws
      fit_17 := hfit17
      hdr_n := hr.1
      hdr_s := hr.2.1
      hdr_E := hr.2.2.1
      hdr_b := hr.2.2.2.1
      hdr_B := hr.2.2.2.2.1
      hdr_bSq := hr.2.2.2.2.2.1
      hdr_euler := hr.2.2.2.2.2.2.2.2.2.1
      hdr_edepth := hr.2.2.2.2.2.2.2.2.2.2.1
      hdr_first := hr.2.2.2.2.2.2.2.2.2.2.2.1
      hdr_depth := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
      hdr_lg := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hdr_mask := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      bSparse_ge := by dsimp only; rw [hr.2.2.2.2.2.2.1]; omega
      bMicro_eq := by dsimp only; rw [hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.1]
      bScratch_eq := by dsimp only; rw [hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]
      wsEnd_eq := by dsimp only; rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hr.2.2.2.2.2.2.2.2.1]
      euler_mem := fun k ↦ by
        dsimp only; rw [hread_below_mask _ (by omega) (by have := k.isLt; omega)]; exact heuler_lg k
      edepth_mem := fun k ↦ by
        dsimp only; rw [hread_below_mask _ (by omega) (by have := k.isLt; omega)]; exact hed_lg k
      first_mem := fun v ↦ by
        dsimp only; rw [hread_below_mask _ (by omega) (by have := v.isLt; omega)]; exact hfirst_lg v
      depth_mem := fun v ↦ by
        dsimp only; rw [hread_below_mask _ (by omega) (by have := v.isLt; omega)]; exact hdep_lg v
      lg_mem := fun k hk1 hk2 ↦ by
        dsimp only; rw [hread_below_mask _ (by omega) (by omega)]; exact hlg_lg k hk1 hk2
      mask_mem := fun q hq ↦ by
        dsimp only; rw [hhdr_above _ (by omega), hsp_frame _ (Or.inl (by omega))]
        exact hblk_masks q hq
      micro_mem := fun m hm r hr_lt c hc hrc ↦ by
        dsimp only
        rw [hr.2.2.2.2.2.2.2.1, hhdr_above _ (by omega),
          hsp_frame _ (Or.inr (by omega)),
          hblk_frame _ (Or.inr (by omega)) (Or.inr (by omega))]
        exact hm_vals m hm r hr_lt c hc hrc
      sparse_mem := fun j hj i hi ↦ by
        dsimp only; rw [hr.2.2.2.2.2.2.1, hhdr_above _ (by omega)]; exact hsp_rows j hj i hi
      scratch_zero := fun i hi ↦ by
        dsimp only
        rw [hr.2.2.2.2.2.2.2.2.1, hhdr_above _ (by omega),
          hsp_frame _ (Or.inr (by omega)),
          hblk_frame _ (Or.inr (by omega)) (Or.inr (by omega)),
          hm_above _ (by omega), halloc2_zero _ (by omega) (by omega)] }

private theorem rmqBuildProg_spec (inst : TreeInstance) {w base : ℕ} (s_lg : Memory.State)
    (hfit17 : Fits w 17) (hfit_fr1 : Fits w (base + (14 * inst.n + 17)))
    (hfit_fr2 : Fits w (base + (14 * inst.n + 17) +
      (rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1) +
        2 ^ (rmqBlockSize inst.eulerLen - 1) *
          (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) +
        11 * inst.n + 2)))
    (hfr_lg : s_lg.frontier = base + (14 * inst.n + 17))
    (heuler_lg : ∀ k : Fin inst.eulerLen, s_lg.mem (base + 16 + k.val) = (inst.euler k).val)
    (hed_lg : ∀ k : Fin inst.eulerLen,
      s_lg.mem (base + 16 + 2 * inst.n + k.val) = inst.edepth k)
    (hfirst_lg : ∀ v : Fin inst.n, s_lg.mem (base + 16 + 4 * inst.n + v.val) = inst.firstIdx v)
    (hdep_lg : ∀ v : Fin inst.n,
      s_lg.mem (base + 16 + 5 * inst.n + v.val) = inst.T.vertexLength inst.s v)
    (hlg_lg : ∀ k, 1 ≤ k → k ≤ inst.eulerLen →
      s_lg.mem (base + 16 + 6 * inst.n + k) = Nat.log 2 k) :
    let E := inst.eulerLen
    let b := rmqBlockSize E
    let B := rmqNumBlocks E
    let maxLog := Nat.log 2 B
    let ra : RmqBuildArgs := ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩
    RmqBuildSafe w ra s_lg ∧
    (Memory.spec w).ValidHistory s_lg ((Memory.spec w).clientHistory s_lg (rmqBuildProg ra)) ∧
    memoryCost (rmqBuildProg ra) s_lg + RmqBuildWork ra s_lg ≤ 180 * inst.n + 30 ∧
    (Memory.spec 0).clientResult s_lg (rmqBuildProg ra) = base ∧
    ((Memory.spec 0).clientState s_lg (rmqBuildProg ra)).frontier =
      base + (14 * inst.n + 17) + (B * (maxLog + 1) + 2 ^ (b - 1) * (b * b) + 11 * inst.n + 2) ∧
    PreprocessedTree inst w base ((Memory.spec 0).clientState s_lg (rmqBuildProg ra)) := by
  dsimp only
  have hn := inst.hn
  have hs_lt := inst.s.isLt
  have hE_pos : 1 ≤ inst.eulerLen := inst.eulerLen_pos
  set E := inst.eulerLen with hE_def
  have hE_val : E = 2 * inst.n - 1 := rfl
  set b := rmqBlockSize E
  set B := rmqNumBlocks E
  set maxLog := Nat.log 2 B
  set numMasks := 2 ^ (b - 1)
  set bSq := b * b
  set sparseSize := B * (maxLog + 1)
  set microSize := numMasks * bSq
  have hB_orig : rmqNumBlocks inst.eulerLen = B := rfl
  have hb_orig : rmqBlockSize inst.eulerLen = b := rfl
  have hmaxLog_orig : Nat.log 2 (rmqNumBlocks inst.eulerLen) = maxLog := rfl
  have hmicro_orig : 2 ^ (b - 1) * (b * b) = microSize := rfl
  have hmicro_orig2 : 2 ^ (rmqBlockSize inst.eulerLen - 1) *
      (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) = microSize := rfl
  have hmicro_orig3 : numMasks * (b * b) = microSize := rfl
  have hsparse_orig : rmqNumBlocks inst.eulerLen * (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1) =
      sparseSize := rfl
  have hsparse_orig2 : B * (Nat.log 2 B + 1) = sparseSize := rfl
  have hb_pos : 1 ≤ b := rmqBlockSize_pos E
  have hB_pos : 1 ≤ B := rmqNumBlocks_pos E hE_pos
  have hb_le_E : b ≤ E := rmqBlockSize_le E hE_pos
  have hB_le_E : B ≤ E := rmqNumBlocks_le E hE_pos
  have hsp_le : sparseSize ≤ 8 * E := rmqSparseTable_size_le E hE_pos
  have hmi_le : microSize ≤ E := rmqMicroTable_size_le E hE_pos
  have hbSq_pos : 0 < bSq := Nat.mul_pos (by omega) (by omega)
  have hnm_le : numMasks ≤ microSize := Nat.le_mul_of_pos_right _ hbSq_pos
  have hbSq_le : bSq ≤ microSize := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  -- Alloc 2
  set bSparse := s_lg.frontier with hbSparse_def
  have hbSparse_eq : bSparse = base + (14 * inst.n + 17) := hfr_lg
  let s_alloc2 : Memory.State :=
    ⟨clear s_lg.mem bSparse (sparseSize + microSize + 11 * inst.n + 2),
      bSparse + (sparseSize + microSize + 11 * inst.n + 2)⟩
  set bMicro := bSparse + sparseSize with hbMicro_def
  set bScratch := bMicro + microSize with hbScratch_def
  set wsEnd := bScratch + 11 * inst.n + 2 with hwsEnd_def
  have hwsEnd_eq : wsEnd = s_alloc2.frontier := by dsimp only [s_alloc2]; omega
  have hfit_ws : Fits w wsEnd := by
    have : wsEnd = base + (14 * inst.n + 17) + (sparseSize + microSize + 11 * inst.n + 2) := by
      omega
    rw [this]; exact hfit_fr2
  have halloc2_below : ∀ x < bSparse, s_alloc2.mem x = s_lg.mem x := fun x hx ↦
    clear_of_not_owns (by simp only [Block.Owns]; omega)
  have halloc2_zero : ∀ x, bSparse ≤ x → x < wsEnd → s_alloc2.mem x = 0 := fun x hx1 hx2 ↦
    clear_of_owns (by simp only [Block.Owns]; omega)
  -- Phase 3: Micro-block table
  have hnumMasks_shift : 1 <<< (b - 1) = numMasks := by simp [numMasks, Nat.shiftLeft_eq]
  obtain ⟨hm_safe, hm_vh, hm_mc, hm_wk, hm_fr, hm_frame, hm_vals⟩ :=
    microMask_loop_spec (w := w) (b := b) (bMicro := bMicro) hb_pos
      (hfit_ws.of_le (by omega)) (hfit_ws.of_le (by omega)) (hfit_ws.of_le (by omega))
      numMasks 0 s_alloc2 (by omega) (by dsimp only [s_alloc2]; omega) (fun _ hm ↦ by omega)
  obtain ⟨s_micro, hs_micro⟩ : ∃ s, s = (Memory.spec 0).clientState s_alloc2
      (iterate microMaskStep ⟨b, bSq, bMicro⟩ numMasks 0) := ⟨_, rfl⟩
  rw [← hs_micro] at hm_fr hm_frame hm_vals
  have hm_below : ∀ x < bMicro, s_micro.mem x = s_alloc2.mem x := fun x hx ↦
    hm_frame x (Or.inl (by omega))
  have hm_above : ∀ x, bScratch ≤ x → s_micro.mem x = s_alloc2.mem x := fun x hx ↦
    hm_frame x (Or.inr (by omega))
  -- Phase 4: Block masks & row 0
  have hdisj_ms : base + 16 + 8 * inst.n + 1 + B ≤ bSparse := by omega
  have hdisj_sm : bSparse + B ≤ bMicro := by
    have : B ≤ B * (maxLog + 1) := Nat.le_mul_of_pos_right B (by omega)
    omega
  have hdisj_em : base + 16 + 2 * inst.n + E ≤ base + 16 + 8 * inst.n + 1 := by omega
  obtain ⟨hblk_safe, hblk_vh, hblk_mc, hblk_wk, hblk_fr, hblk_frame, hblk_masks, hblk_row0⟩ :=
    blockInit_loop_spec inst hdisj_ms hdisj_sm hdisj_em
      (hfit_ws.of_le (by omega)) (hfit_ws.of_le (by omega))
      B 0 s_micro (by omega)
      (by rw [hm_fr]; dsimp only [s_alloc2]; omega)
      (fun k ↦ by
        rw [hm_below _ (by have := k.isLt; omega), halloc2_below _ (by have := k.isLt; omega)]
        exact hed_lg k)
      hm_vals (fun _ hq ↦ by omega) (fun _ hq ↦ by omega)
  obtain ⟨s_blk, hs_blk⟩ : ∃ s, s = (Memory.spec 0).clientState s_micro
      (iterate blockInitStep ⟨E, b, bSq, base + 16 + 2 * inst.n, base + 16 + 8 * inst.n + 1,
        bMicro, bSparse⟩ B 0) := ⟨_, rfl⟩
  rw [← hs_blk] at hblk_fr hblk_frame hblk_masks hblk_row0
  -- Phase 5: Sparse table rows 1..maxLog
  obtain ⟨hsp_safe, hsp_vh, hsp_mc, hsp_wk, hsp_fr, hsp_frame, hsp_rows⟩ :=
    sparseRow_loop_spec inst (bSparse := bSparse) (bEdepth := base + 16 + 2 * inst.n)
      (by omega) (hfit_ws.of_le (by omega)) (hfit_ws.of_le (by omega))
      maxLog 0 s_blk (by omega)
      (by rw [hblk_fr, hm_fr]; dsimp only [s_alloc2]; omega)
      (fun k ↦ by
        have := k.isLt
        rw [hblk_frame _ (Or.inl (by omega)) (Or.inl (by omega)),
          hm_below _ (by omega), halloc2_below _ (by omega)]
        exact hed_lg k)
      (fun r hr ↦ by
        obtain rfl : r = 0 := Nat.le_zero.mp hr
        intro i hi
        simpa only [Nat.zero_mul, Nat.add_zero, pow_zero] using hblk_row0 i (by omega))
  obtain ⟨s_sp, hs_sp⟩ : ∃ s, s = (Memory.spec 0).clientState s_blk
      (iterate sparseRowStep ⟨B, bSparse, base + 16 + 2 * inst.n⟩ maxLog 0) := ⟨_, rfl⟩
  rw [← hs_sp] at hsp_fr hsp_frame hsp_rows
  have hs_sp_fr : s_sp.frontier = wsEnd := by rw [hsp_fr, hblk_fr, hm_fr, hwsEnd_eq]
  -- Header write
  let hArgs : HeaderWriteArgs :=
    ⟨base, inst.n, inst.s.val, E, b, B, bSq, bSparse, bMicro, bScratch, wsEnd⟩
  obtain ⟨hhdr_vh, hhdr_mc, hhdr_res, hhdr_st⟩ :=
    headerWriteProg_spec (w := w) hArgs s_sp (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by rw [hs_sp_fr]; exact hfit_ws)
      (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by dsimp only [hArgs]; rw [hs_sp_fr]; omega)
      (by dsimp only [hArgs]; rw [hs_sp_fr])
  have hrmq_safe : RmqBuildSafe w ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩ s_lg :=
    rmqBuildSafe_mk (a := ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩) hnumMasks_shift
      hs_micro hs_blk hb_pos hB_pos (hfit17.of_le (by omega))
      (hfit_ws.of_le (by dsimp only; omega))
      (hfit_fr1.of_le (by dsimp only; omega)) (hfit_ws.of_le (by dsimp only; omega))
      (hfit_ws.of_le (by omega)) (hfit_ws.of_le (by dsimp only; omega)) hm_safe hblk_safe hsp_safe
  obtain ⟨hrmq_vh, hrmq_st0, hrmq_res0, hrmq_mc0⟩ :=
    rmqBuildProg_exec (w := w) (a := ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩)
      hnumMasks_shift hs_micro hs_blk hs_sp (hfit_ws.of_le (by dsimp only; omega))
      hm_vh hblk_vh hsp_vh hhdr_vh
  have hrmq_st : (Memory.spec 0).clientState s_lg
      (rmqBuildProg ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩) =
      ⟨headerWriteMem s_sp.mem hArgs, wsEnd⟩ := by
    rw [hrmq_st0, hhdr_st, hs_sp_fr]
  have hrmq_res : (Memory.spec 0).clientResult s_lg
      (rmqBuildProg ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩) = base :=
    hrmq_res0.trans hhdr_res
  have hrmq_mc : memoryCost (rmqBuildProg ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩) s_lg +
      RmqBuildWork ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩ s_lg ≤ 180 * inst.n + 30 := by
    have hmc_eq : memoryCost (rmqBuildProg ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩) s_lg =
        (sparseSize + microSize + 11 * inst.n + 2 + 1) +
        memoryCost (iterate microMaskStep ⟨b, bSq, bMicro⟩ numMasks 0) s_alloc2 +
        memoryCost (iterate blockInitStep ⟨E, b, bSq, base + 16 + 2 * inst.n,
          base + 16 + 8 * inst.n + 1, bMicro, bSparse⟩ B 0) s_micro +
        memoryCost (iterate sparseRowStep ⟨B, bSparse, base + 16 + 2 * inst.n⟩ maxLog 0) s_blk +
        16 := by
      rw [hrmq_mc0, hhdr_mc]
    have hwk_eq : RmqBuildWork ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩ s_lg =
        iterationWork microMaskStep MicroMaskStepWork ⟨b, bSq, bMicro⟩ numMasks 0 s_alloc2 +
        iterationWork blockInitStep BlockInitStepWork ⟨E, b, bSq, base + 16 + 2 * inst.n,
          base + 16 + 8 * inst.n + 1, bMicro, bSparse⟩ B 0 s_micro +
        iterationWork sparseRowStep SparseRowStepWork
          ⟨B, bSparse, base + 16 + 2 * inst.n⟩ maxLog 0 s_blk :=
      rmqBuildWork_eq (a := ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩)
        hnumMasks_shift hs_micro hs_blk
    have hBb_le : B * b ≤ 2 * E := by
      have h1 : B * b ≤ E + b - 1 := Nat.div_mul_le_self (E + b - 1) b
      omega
    have hsp_ml : maxLog * B ≤ sparseSize := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left B (Nat.le_succ maxLog)
    have hsp_ml1 : maxLog * (B + 1) ≤ 2 * sparseSize := by
      have h1 : maxLog ≤ maxLog * B := Nat.le_mul_of_pos_right maxLog hB_pos
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hm_wk' : numMasks * (bSq + 1) ≤ 2 * microSize := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hblk_mc' : B * (2 * b + 1) ≤ 3 * (B * b) := by
      have h1 : B ≤ B * b := Nat.le_mul_of_pos_right B hb_pos
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
      omega
    have hm_mc1 : memoryCost (iterate microMaskStep ⟨b, bSq, bMicro⟩ numMasks 0) s_alloc2 ≤
        microSize := hm_mc
    have hm_wk1 : iterationWork microMaskStep MicroMaskStepWork ⟨b, bSq, bMicro⟩ numMasks 0
        s_alloc2 ≤ 2 * microSize := by
      have hle : iterationWork microMaskStep MicroMaskStepWork ⟨b, bSq, bMicro⟩ numMasks 0
          s_alloc2 ≤ numMasks * (bSq + 1) := hm_wk
      omega
    have hblk_mc1 : memoryCost (iterate blockInitStep ⟨E, b, bSq, base + 16 + 2 * inst.n,
        base + 16 + 8 * inst.n + 1, bMicro, bSparse⟩ B 0) s_micro ≤ 3 * (B * b) := by
      have hle : memoryCost (iterate blockInitStep ⟨E, b, bSq, base + 16 + 2 * inst.n,
          base + 16 + 8 * inst.n + 1, bMicro, bSparse⟩ B 0) s_micro ≤ B * (2 * b + 1) := hblk_mc
      omega
    have hblk_wk1 : iterationWork blockInitStep BlockInitStepWork ⟨E, b, bSq,
        base + 16 + 2 * inst.n, base + 16 + 8 * inst.n + 1, bMicro, bSparse⟩ B 0 s_micro ≤
        B * b := hblk_wk
    have hsp_mc1 : memoryCost (iterate sparseRowStep ⟨B, bSparse, base + 16 + 2 * inst.n⟩
        maxLog 0) s_blk ≤ 5 * sparseSize := by
      have hle : memoryCost (iterate sparseRowStep ⟨B, bSparse, base + 16 + 2 * inst.n⟩
          maxLog 0) s_blk ≤ 5 * (maxLog * B) := hsp_mc
      omega
    have hsp_wk1 : iterationWork sparseRowStep SparseRowStepWork
        ⟨B, bSparse, base + 16 + 2 * inst.n⟩ maxLog 0 s_blk ≤ 2 * sparseSize := by
      have hle : iterationWork sparseRowStep SparseRowStepWork
          ⟨B, bSparse, base + 16 + 2 * inst.n⟩ maxLog 0 s_blk ≤ maxLog * (B + 1) := hsp_wk
      omega
    rw [hmc_eq, hwk_eq]
    omega
  refine ⟨hrmq_safe, hrmq_vh, hrmq_mc, hrmq_res, by rw [hrmq_st]; dsimp only [wsEnd]; omega, ?_⟩
  rw [hrmq_st]
  exact rmqBuildProg_pre_of_states inst hfit17 hbSparse_eq
    (by simpa only [← Nat.add_assoc] using hfit_ws)
    halloc2_below (fun x h1 h2 ↦ halloc2_zero x h1 (by omega)) hm_below hm_above hm_vals
    hblk_frame hblk_masks (fun x hx ↦ hsp_frame x (hx.imp (fun h ↦ by omega) id))
    hsp_rows heuler_lg hed_lg hfirst_lg hdep_lg hlg_lg

theorem lcaPreprocessProg_spec (inst : TreeInstance) {w : ℕ} (hw : Fits w inst.wordBound) :
    let s₀ := Memory.State.init inst.encode
    let a : PreArgs := ⟨inst.n, inst.s.val⟩
    let p := lcaPreprocessProg a
    LcaPreSafe w a s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
    memoryCost p s₀ + LcaPreWork a s₀ ≤ 260 * inst.n + 80 ∧
    (Memory.spec 0).clientResult s₀ p = s₀.frontier ∧
    ((Memory.spec 0).clientState s₀ p).frontier ≤ inst.wordBound ∧
    PreprocessedTree inst w s₀.frontier ((Memory.spec 0).clientState s₀ p) := by
  dsimp only
  set s₀ := Memory.State.init inst.encode
  set a : PreArgs := ⟨inst.n, inst.s.val⟩
  have hn := inst.hn
  have hs_lt := inst.s.isLt
  have hE_pos : 1 ≤ inst.eulerLen := inst.eulerLen_pos
  have hE_eq : 2 * inst.n - 1 = inst.eulerLen := rfl
  obtain ⟨hfr0, _, _, hoff0, hedge0⟩ := tree_init_mem_read inst
  have hbase_eq : s₀.frontier = 3 * inst.n + 2 := by rw [hfr0, inst.encode_length]; omega
  set base := s₀.frontier with hbase_def
  set E := inst.eulerLen with hE_def
  have hE_val : E = 2 * inst.n - 1 := rfl
  set b := rmqBlockSize E
  set B := rmqNumBlocks E
  set maxLog := Nat.log 2 B
  have hb_pos : 1 ≤ b := rmqBlockSize_pos E
  have hB_pos : 1 ≤ B := rmqNumBlocks_pos E hE_pos
  have hb_le_E : b ≤ E := rmqBlockSize_le E hE_pos
  have hB_le_E : B ≤ E := rmqNumBlocks_le E hE_pos
  have hsp_le : B * (maxLog + 1) ≤ 8 * E := rmqSparseTable_size_le E hE_pos
  have hmi_le : 2 ^ (b - 1) * (b * b) ≤ E := rmqMicroTable_size_le E hE_pos
  have hfr1_le_wb : base + (14 * inst.n + 17) ≤ inst.wordBound := by
    rw [inst.wordBound_eq]; omega
  have hfr2_le_wb : base + (14 * inst.n + 17) +
      (B * (maxLog + 1) + 2 ^ (b - 1) * (b * b) + 11 * inst.n + 2) ≤ inst.wordBound := by
    rw [inst.wordBound_eq]; omega
  have hfit17 : Fits w 17 := hw.of_le (by rw [inst.wordBound_eq]; omega)
  have hfit_fr1 : Fits w (base + (14 * inst.n + 17)) := hw.of_le hfr1_le_wb
  have hfit_fr2 : Fits w (base + (14 * inst.n + 17) +
      (B * (maxLog + 1) + 2 ^ (b - 1) * (b * b) + 11 * inst.n + 2)) := hw.of_le hfr2_le_wb
  let s_alloc1 : Memory.State := ⟨clear s₀.mem base (14 * inst.n + 17), base + (14 * inst.n + 17)⟩
  have hoff1 : ∀ i ≤ inst.n, s_alloc1.mem (3 + i) = TreeInstance.csrOffset inst.adj i := by
    intro i hi; dsimp only [s_alloc1]
    rw [clear_of_not_owns (by simp only [Block.Owns]; omega)]
    exact hoff0 i hi
  have hedge1 : ∀ (u : Fin inst.n) (j : ℕ) (hj : j < (inst.adj u).length),
      s_alloc1.mem (inst.n + 4 + (TreeInstance.csrOffset inst.adj u.val + j)) =
        ((inst.adj u)[j]'hj).val := by
    intro u j hj; dsimp only [s_alloc1]
    have hlt_tot : TreeInstance.csrOffset inst.adj u.val + j < 2 * (inst.n - 1) := by
      have h1 := TreeInstance.csrOffset_mono inst.adj u.isLt
      rw [TreeInstance.csrOffset_succ inst.adj u.isLt] at h1
      have htot := inst.csrOffset_total
      have : (⟨u.val, u.isLt⟩ : Fin inst.n) = u := rfl
      rw [this] at h1; omega
    rw [clear_of_not_owns (by simp only [Block.Owns]; omega)]
    exact hedge0 u j hj
  have hzero1 : s_alloc1.mem (3 * inst.n + 2) = 0 := by
    dsimp only [s_alloc1]
    exact clear_of_owns (by simp only [Block.Owns]; omega)
  obtain ⟨hdfs_safe, hdfs_vh, hdfs_mc, hdfs_res, hdfs_fr, _,
      heuler_lg, hed_lg, hfirst_lg, hdep_lg, hlg_lg⟩ :=
    dfsAndLgProg_spec inst s_alloc1 (by omega) hfit17 hfit_fr1 rfl hoff1 hedge1 hzero1
  obtain ⟨s_lg, hs_lg⟩ : ∃ s, s = (Memory.spec 0).clientState s_alloc1
      (dfsAndLgProg (a, base)) := ⟨_, rfl⟩
  rw [← hs_lg] at hdfs_fr heuler_lg hed_lg hfirst_lg hdep_lg hlg_lg
  have hb_def : (if 1 < Nat.log 2 E / 2 then Nat.log 2 E / 2 else 1) = b := by
    rw [show b = rmqBlockSize E from rfl, rmqBlockSize_eq]
    split_ifs with h
    · exact (max_eq_right (by omega)).symm
    · exact (max_eq_left (by omega)).symm
  have hB_def : (E + b - 1) / b = B := rfl
  have hmaxLog_read : s_lg.mem (base + 16 + 6 * inst.n + B) = maxLog :=
    hlg_lg B hB_pos hB_le_E
  obtain ⟨hrmq_safe, hrmq_vh, hrmq_mc, hrmq_res, hrmq_fr, hrmq_pre⟩ :=
    rmqBuildProg_spec inst s_lg hfit17 hfit_fr1 hfit_fr2 hdfs_fr heuler_lg hed_lg hfirst_lg
      hdep_lg hlg_lg
  have hall_safe : LcaPreSafe w a s₀ :=
    lcaPreSafe_mk (a := a) hE_eq hs_lg hdfs_res hb_def hB_def hmaxLog_read
      hn hfit17 hfit_fr1 (hfit_fr1.of_le (by omega))
      (hfit_fr1.of_le (by dsimp only [a]; rw [← hbase_def]; omega))
      hdfs_safe hrmq_safe
  obtain ⟨hall_vh, hall_st, hall_res0, hmc_all⟩ :=
    lcaPreprocessProg_exec (w := w) (a := a) hE_eq hs_lg hdfs_res hb_def hB_def hmaxLog_read
      hfit_fr1 hdfs_vh (by dsimp only [a]; rw [← hbase_def]; omega) hrmq_vh
  have hall_res : (Memory.spec 0).clientResult s₀ (lcaPreprocessProg a) = base :=
    hall_res0.trans hrmq_res
  have hall_cost : memoryCost (lcaPreprocessProg a) s₀ + LcaPreWork a s₀ ≤ 260 * inst.n + 80 := by
    have hwk_all : LcaPreWork a s₀ =
        DfsAndLgWork (a, base) s_alloc1 +
        RmqBuildWork ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩ s_lg :=
      lcaPreWork_eq (a := a) hE_eq hs_lg hdfs_res hb_def hB_def hmaxLog_read
    have hdfs_wk : DfsAndLgWork (a, base) s_alloc1 ≤ 5 * inst.n := by
      rw [dfsAndLgWork_eq]; dsimp only [a]; omega
    have hdfs_mc1 : memoryCost (dfsAndLgProg (a, base)) s_alloc1 ≤ 55 * inst.n + 12 := hdfs_mc
    have hrmq_mc1 : memoryCost (rmqBuildProg ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩) s_lg +
        RmqBuildWork ⟨inst.n, inst.s.val, base, E, b, B, maxLog⟩ s_lg ≤ 180 * inst.n + 30 :=
      hrmq_mc
    rw [hmc_all, hwk_all]
    dsimp only [a, s_alloc1] at hdfs_mc1 hrmq_mc1 hdfs_wk ⊢
    simp only [← hbase_def]; omega
  refine ⟨hall_safe, hall_vh, hall_cost, hall_res, by rw [hall_st, hrmq_fr]; exact hfr2_le_wb, ?_⟩
  rw [hall_st]
  exact hrmq_pre

private lemma lcaTables_micro_entry {inst : TreeInstance} {w handle : ℕ} {s : Memory.State}
    (hpre : LcaTables inst w handle s) (p i j : ℕ) (hi : i < rmqBlockSize inst.eulerLen)
    (hj : j < rmqBlockSize inst.eulerLen) (hij : i ≤ j)
    (hpj : p * rmqBlockSize inst.eulerLen + j < inst.eulerLen) :
    let b := rmqBlockSize inst.eulerLen
    let m := rmqBlockMask inst.edepth p
    let off := s.mem (s.mem (handle + 7) + m * (b * b) + i * b + j)
    ∃ hoE : p * b + off < inst.eulerLen, i ≤ off ∧ off ≤ j ∧
    ∀ t : Fin inst.eulerLen, p * b + i ≤ t.val → t.val ≤ p * b + j →
      inst.edepth ⟨p * b + off, hoE⟩ ≤ inst.edepth t := by
  dsimp only
  have hm_lt : rmqBlockMask inst.edepth p < 2 ^ (rmqBlockSize inst.eulerLen - 1) :=
    rmqBlockMask_lt inst.edepth p
  have hoff : s.mem (s.mem (handle + 7) +
      rmqBlockMask inst.edepth p * (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) +
      i * rmqBlockSize inst.eulerLen + j) =
      rmqMicroArgmin (rmqBlockSize inst.eulerLen) (rmqBlockMask inst.edepth p) i (j - i) :=
    hpre.micro_mem _ hm_lt i hi j hj hij
  have hbnd := rmqMicroArgmin_bounds (rmqBlockSize inst.eulerLen) (rmqBlockMask inst.edepth p) i
    (j - i)
  have h1 : i ≤ s.mem (s.mem (handle + 7) +
      rmqBlockMask inst.edepth p * (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) +
      i * rmqBlockSize inst.eulerLen + j) := by rw [hoff]; exact hbnd.1
  have h2 : s.mem (s.mem (handle + 7) +
      rmqBlockMask inst.edepth p * (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) +
      i * rmqBlockSize inst.eulerLen + j) ≤ j := by rw [hoff]; omega
  refine ⟨by omega, h1, h2, fun t ht1 ht2 ↦ ?_⟩
  have hdt_lt : t.val - p * rmqBlockSize inst.eulerLen < rmqBlockSize inst.eulerLen := by omega
  have hteq : t = ⟨p * rmqBlockSize inst.eulerLen + (t.val - p * rmqBlockSize inst.eulerLen),
      by omega⟩ := Fin.ext (by dsimp only; omega)
  have hle_arr := (array_le_iff_maskHeight_le inst.isPmOneArray_edepth p
    (i := rmqMicroArgmin (rmqBlockSize inst.eulerLen) (rmqBlockMask inst.edepth p) i (j - i))
    (j := t.val - p * rmqBlockSize inst.eulerLen)
    (by omega) hdt_lt (by omega) (by omega)).mpr
    (rmqMicroArgmin_isMin (rmqBlockSize inst.eulerLen) (rmqBlockMask inst.edepth p) i (j - i)
      (t.val - p * rmqBlockSize inst.eulerLen) (by omega) (by omega))
  have hfin : (⟨p * rmqBlockSize inst.eulerLen + s.mem (s.mem (handle + 7) +
      rmqBlockMask inst.edepth p * (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) +
      i * rmqBlockSize inst.eulerLen + j), by omega⟩ : Fin inst.eulerLen) =
      ⟨p * rmqBlockSize inst.eulerLen +
        rmqMicroArgmin (rmqBlockSize inst.eulerLen) (rmqBlockMask inst.edepth p) i (j - i),
        by omega⟩ := Fin.ext (by dsimp only; rw [hoff])
  rw [hteq, hfin]
  exact hle_arr

private lemma lcaTables_micro_addr_lt {inst : TreeInstance} {w handle : ℕ} {s : Memory.State}
    (hpre : LcaTables inst w handle s) {m i j : ℕ}
    (hm : m < 2 ^ (rmqBlockSize inst.eulerLen - 1))
    (hi : i < rmqBlockSize inst.eulerLen) (hj : j < rmqBlockSize inst.eulerLen) :
    let b := rmqBlockSize inst.eulerLen
    s.mem (handle + 7) + m * (b * b) + i * b + j < s.mem (handle + 8) := by
  dsimp only
  have hsc := hpre.bScratch_eq
  have h1 : (m + 1) * (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) ≤
      2 ^ (rmqBlockSize inst.eulerLen - 1) *
        (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (i + 1) * rmqBlockSize inst.eulerLen ≤
      rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1 h2
  omega

private lemma rmq_div_lt_numBlocks {E r : ℕ} (hE : 1 ≤ E) (hr : r < E) :
    r / rmqBlockSize E < rmqNumBlocks E := by
  have hb := rmqBlockSize_pos E
  have hBE := rmqNumBlocks_mul_blockSize_ge E hE
  have hr_eq : (r / rmqBlockSize E) * rmqBlockSize E + r % rmqBlockSize E = r := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod r (rmqBlockSize E)
  by_contra hge; push Not at hge
  have : rmqNumBlocks E * rmqBlockSize E ≤ (r / rmqBlockSize E) * rmqBlockSize E :=
    Nat.mul_le_mul_right _ hge
  omega

private lemma lcaTables_rmq_bounds {inst : TreeInstance} {w handle l r : ℕ} {s : Memory.State}
    (hpre : LcaTables inst w handle s) (hl_le_r : l ≤ r) (hr_lt_E : r < inst.eulerLen) :
    let E := inst.eulerLen
    let b := rmqBlockSize E
    let B := rmqNumBlocks E
    1 ≤ b ∧ 1 ≤ B ∧ b ≤ E ∧ B ≤ E ∧
    s.mem (handle + 15) ≤ s.frontier ∧
    handle + 14 * inst.n + 17 ≤ s.mem (handle + 6) ∧
    s.mem (handle + 7) = s.mem (handle + 6) + B * (Nat.log 2 B + 1) ∧
    s.mem (handle + 8) = s.mem (handle + 7) + 2 ^ (b - 1) * (b * b) ∧
    s.mem (handle + 15) = s.mem (handle + 8) + 11 * inst.n + 2 ∧
    (l / b) * b + l % b = l ∧ (r / b) * b + r % b = r ∧
    l % b < b ∧ r % b < b ∧ r / b < B ∧ l / b < B ∧
    s.mem (handle + 16 + 8 * inst.n + 1 + l / b) = rmqBlockMask inst.edepth (l / b) ∧
    s.mem (handle + 16 + 8 * inst.n + 1 + r / b) = rmqBlockMask inst.edepth (r / b) ∧
    rmqBlockMask inst.edepth (l / b) < 2 ^ (b - 1) ∧
    rmqBlockMask inst.edepth (r / b) < 2 ^ (b - 1) := by
  have hE : 1 ≤ inst.eulerLen := inst.eulerLen_pos
  have hb := rmqBlockSize_pos inst.eulerLen
  have hbr : r / rmqBlockSize inst.eulerLen < rmqNumBlocks inst.eulerLen :=
    rmq_div_lt_numBlocks hE hr_lt_E
  have hbl : l / rmqBlockSize inst.eulerLen < rmqNumBlocks inst.eulerLen :=
    lt_of_le_of_lt (Nat.div_le_div_right hl_le_r) hbr
  exact ⟨hb, rmqNumBlocks_pos _ hE, rmqBlockSize_le _ hE, rmqNumBlocks_le _ hE,
    hpre.wsEnd_le_frontier, hpre.bSparse_ge, hpre.bMicro_eq, hpre.bScratch_eq, hpre.wsEnd_eq,
    by rw [Nat.mul_comm]; exact Nat.div_add_mod l _,
    by rw [Nat.mul_comm]; exact Nat.div_add_mod r _,
    Nat.mod_lt l (by omega), Nat.mod_lt r (by omega), hbr, hbl,
    hpre.mask_mem _ hbl, hpre.mask_mem _ hbr, rmqBlockMask_lt _ _, rmqBlockMask_lt _ _⟩

private abbrev RmqRangePost (inst : TreeInstance) (w handle : ℕ) (s : Memory.State)
    (l r : ℕ) : Prop :=
  let E := inst.eulerLen
  let b := rmqBlockSize E
  let B := rmqNumBlocks E
  let ra : RmqRangeArgs :=
    ⟨b, B, b * b, s.mem (handle + 6), s.mem (handle + 7), handle + 16,
      handle + 16 + 2 * inst.n, handle + 16 + 6 * inst.n, handle + 16 + 8 * inst.n + 1, l, r⟩
  RmqRangeSafe w ra s ∧
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (rmqRangeProg ra)) ∧
  memoryCost (rmqRangeProg ra) s ≤ 12 ∧
  (Memory.spec 0).clientState s (rmqRangeProg ra) = s ∧
  ∃ q : Fin E, l ≤ q.val ∧ q.val ≤ r ∧
    (∀ k : Fin E, l ≤ k.val → k.val ≤ r → inst.edepth q ≤ inst.edepth k) ∧
    (Memory.spec 0).clientResult s (rmqRangeProg ra) = (inst.euler q).val

private theorem rmqRangeProg_spec_same {inst : TreeInstance} {w handle : ℕ} {s : Memory.State}
    (hpre : LcaTables inst w handle s) {l r : ℕ} (hl_le_r : l ≤ r) (hr_lt_E : r < inst.eulerLen)
    (hsame : l / rmqBlockSize inst.eulerLen = r / rmqBlockSize inst.eulerLen) :
    RmqRangePost inst w handle s l r := by
  dsimp only [RmqRangePost]
  have hn := inst.hn; have hE_val : inst.eulerLen = 2 * inst.n - 1 := rfl
  let b := rmqBlockSize inst.eulerLen; let B := rmqNumBlocks inst.eulerLen
  let bSparse := s.mem (handle + 6); let bMicro := s.mem (handle + 7)
  let bScratch := s.mem (handle + 8); let wsEnd := s.mem (handle + 15)
  obtain ⟨hb, hB, hb_le, hB_le, hws_le, hsp_ge, hmi_eq, hsc_eq, hws_eq,
    hl_eq, hr_eq, hil_lt, hir_lt, hbr_lt_B, hbl_lt_B, hmaskL, hmaskR, hmL_lt, _⟩ :=
    lcaTables_rmq_bounds hpre hl_le_r hr_lt_E
  set bl := l / rmqBlockSize inst.eulerLen with hbl_def
  set br := r / rmqBlockSize inst.eulerLen with hbr_def
  set il := l % rmqBlockSize inst.eulerLen with hil_def
  set ir := r % rmqBlockSize inst.eulerLen with hir_def
  have hbl_mul_eq : bl * rmqBlockSize inst.eulerLen = br * rmqBlockSize inst.eulerLen :=
    congrArg (· * rmqBlockSize inst.eulerLen) hsame
  have hfit_fr := hpre.fit_frontier; have hfit17 := hpre.fit_17
  have hbl_b : bl * rmqBlockSize inst.eulerLen = bl * b := rfl
  have hil_le_ir : il ≤ ir := by omega
  obtain ⟨hoE, ho1, ho2, homin⟩ :=
    lcaTables_micro_entry hpre bl il ir hil_lt hir_lt hil_le_ir (by omega)
  set off := s.mem (bMicro + rmqBlockMask inst.edepth bl * (b * b) + il * b + ir)
  have hm_lt_sc : bMicro + rmqBlockMask inst.edepth bl * (b * b) + il * b + ir < bScratch :=
    lcaTables_micro_addr_lt hpre hmL_lt hil_lt hir_lt
  let ra : RmqRangeArgs :=
    ⟨b, B, b * b, bSparse, bMicro, handle + 16, handle + 16 + 2 * inst.n,
      handle + 16 + 6 * inst.n, handle + 16 + 8 * inst.n + 1, l, r⟩
  have hsafe_ra : RmqRangeSafe w ra s :=
    rmqRangeSafe_mk (a := ra) (mL := rmqBlockMask inst.edepth bl)
      (mR := rmqBlockMask inst.edepth br) (k := s.mem (ra.bLg + (br - bl - 1)))
      hmaskL hmaskR (fun _ ↦ rfl) hb (hfit17.of_le (by omega))
      (hfit_fr.of_le (by dsimp only [ra, b]; omega))
      (hfit_fr.of_le (by dsimp only [ra]; omega))
      (hfit_fr.of_le (by dsimp only [ra]; omega))
      (hfit_fr.of_le (by dsimp only [ra, b]; simp only [← hbl_def]; omega))
      (hfit_fr.of_le (by dsimp only [ra, b]; simp only [← hbl_def]; omega))
      (hfit_fr.of_le (by dsimp only [ra, b]; simp only [← hbr_def]; omega))
      (fun _ ↦ ⟨hfit_fr.of_le (by
          dsimp only [ra, b, bMicro, bScratch] at hm_lt_sc ⊢
          simp only [← hil_def, ← hir_def]; omega),
        hfit_fr.of_le (by
          dsimp only [ra, b, bMicro, off] at hoE ⊢
          simp only [← hbl_def, ← hil_def, ← hir_def]; omega)⟩)
      (fun hne ↦ (hne hsame).elim)
      (fun hlt ↦ by dsimp only [ra, b] at hlt; simp only [← hbl_def, ← hbr_def] at hlt; omega)
  obtain ⟨hvh_ra, hst_ra, hres_raw⟩ :=
    rmqRangeProg_same_exec (w := w) (a := ra) (m := rmqBlockMask inst.edepth bl) (off := off)
      hsame hmaskL rfl (by dsimp only [ra, b]; simp only [← hbl_def]; omega)
      (by dsimp only [ra, b, bMicro, bScratch] at hm_lt_sc ⊢
          simp only [← hil_def, ← hir_def]; omega)
      (by dsimp only [ra, b]; simp only [← hbl_def]; omega)
  have hres_ra : (Memory.spec 0).clientResult s (rmqRangeProg ra) =
      (inst.euler ⟨bl * b + off, hoE⟩).val :=
    hres_raw.trans (hpre.euler_mem ⟨bl * b + off, hoE⟩)
  exact ⟨hsafe_ra, hvh_ra, rmqRangeProg_cost_le ra s, hst_ra, ⟨bl * b + off, hoE⟩,
    by dsimp only [b]; omega, by dsimp only [b]; omega,
    fun k hk1 hk2 ↦ homin k (by omega) (by omega), hres_ra⟩

private theorem rmqRangeProg_spec_mid {inst : TreeInstance} {w handle : ℕ} {s : Memory.State}
    (hpre : LcaTables inst w handle s) {l r : ℕ} (hl_le_r : l ≤ r) (hr_lt_E : r < inst.eulerLen)
    (hmid : l / rmqBlockSize inst.eulerLen + 1 < r / rmqBlockSize inst.eulerLen) :
    RmqRangePost inst w handle s l r := by
  dsimp only [RmqRangePost]
  have hn := inst.hn; have hE_val : inst.eulerLen = 2 * inst.n - 1 := rfl
  let b := rmqBlockSize inst.eulerLen; let B := rmqNumBlocks inst.eulerLen
  let maxLog := Nat.log 2 B; let bSparse := s.mem (handle + 6)
  let bMicro := s.mem (handle + 7); let bScratch := s.mem (handle + 8)
  let wsEnd := s.mem (handle + 15)
  obtain ⟨hb, hB, hb_le, hB_le, hws_le, hsp_ge, hmi_eq, hsc_eq, hws_eq,
    hl_eq, hr_eq, hil_lt, hir_lt, hbr_lt_B, hbl_lt_B, hmaskL, hmaskR, hmL_lt, hmR_lt⟩ :=
    lcaTables_rmq_bounds hpre hl_le_r hr_lt_E
  have hfit_fr := hpre.fit_frontier; have hfit17 := hpre.fit_17
  set bl := l / rmqBlockSize inst.eulerLen with hbl_def
  set br := r / rmqBlockSize inst.eulerLen with hbr_def
  set il := l % rmqBlockSize inst.eulerLen with hil_def
  set ir := r % rmqBlockSize inst.eulerLen with hir_def
  have hsame : bl ≠ br := by omega
  have hbl1_le_br : (bl + 1) * b ≤ br * b := Nat.mul_le_mul_right b (by omega)
  have hbl1_eq : (bl + 1) * b = bl * b + b := by rw [Nat.add_mul, Nat.one_mul]
  have hbl_b : bl * rmqBlockSize inst.eulerLen = bl * b := rfl
  have hbr_b : br * rmqBlockSize inst.eulerLen = br * b := rfl
  obtain ⟨hLE, hLo1, hLo2, hLmin⟩ :=
    lcaTables_micro_entry hpre bl il (b - 1) hil_lt (by omega) (by omega) (by rw [hbl_b]; omega)
  obtain ⟨hRE, hRo1, hRo2, hRmin⟩ :=
    lcaTables_micro_entry hpre br 0 ir (by omega) hir_lt (Nat.zero_le _) (by rw [hbr_b]; omega)
  set offL := s.mem (bMicro + rmqBlockMask inst.edepth bl * (b * b) + il * b + (b - 1))
  set offR := s.mem (bMicro + rmqBlockMask inst.edepth br * (b * b) + 0 * b + ir)
  have hoffR_addr : bMicro + rmqBlockMask inst.edepth br * (b * b) + ir =
      bMicro + rmqBlockMask inst.edepth br * (b * b) + 0 * b + ir := by omega
  have hmL_sc : bMicro + rmqBlockMask inst.edepth bl * (b * b) + il * b + (b - 1) < bScratch :=
    lcaTables_micro_addr_lt hpre hmL_lt hil_lt (by omega)
  have hmR_sc : bMicro + rmqBlockMask inst.edepth br * (b * b) + 0 * b + ir < bScratch :=
    lcaTables_micro_addr_lt hpre hmR_lt (by omega) hir_lt
  set candL := bl * b + offL; set candR := br * b + offR
  set dL := inst.edepth ⟨candL, hLE⟩; set dR := inst.edepth ⟨candR, hRE⟩
  set best := if dL ≤ dR then candL else candR
  set bestD := if dL ≤ dR then dL else dR
  have hbest_lt : best < inst.eulerLen := by dsimp only [best]; split_ifs <;> assumption
  have hbest_bounds : l ≤ best ∧ best ≤ r := by dsimp only [best]; split_ifs <;> omega
  have hbestD_eq : bestD = inst.edepth ⟨best, hbest_lt⟩ := by
    dsimp only [bestD, best, dL, dR]; split_ifs <;> rfl
  have hbest_ends : ∀ k : Fin inst.eulerLen, (l ≤ k.val ∧ k.val < (bl + 1) * b) ∨
      (br * b ≤ k.val ∧ k.val ≤ r) → inst.edepth ⟨best, hbest_lt⟩ ≤ inst.edepth k := by
    intro k hk; rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hLmin k (by rw [hbl_b]; omega) (by rw [hbl_b]; omega)
      dsimp only [best, dL, dR] at *; split_ifs <;> omega
    · have := hRmin k (by rw [hbr_b]; omega) (by rw [hbr_b]; omega)
      dsimp only [best, dL, dR] at *; split_ifs <;> omega
  have hread_dL : s.mem (handle + 16 + 2 * inst.n + candL) = dL := hpre.edepth_mem ⟨candL, hLE⟩
  have hread_dR : s.mem (handle + 16 + 2 * inst.n + candR) = dR := hpre.edepth_mem ⟨candR, hRE⟩
  set len := br - bl - 1
  have hlen_pos : 1 ≤ len := by dsimp only [len]; omega
  have hlen_le_B : len ≤ B :=
    le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (le_of_lt hbr_lt_B))
  have hlen_le_E : len ≤ inst.eulerLen := le_trans hlen_le_B hB_le
  have hread_k : s.mem (handle + 16 + 6 * inst.n + len) = Nat.log 2 len :=
    hpre.lg_mem len hlen_pos hlen_le_E
  set k := Nat.log 2 len
  have hk_le_ml : k ≤ maxLog := Nat.log_mono_right hlen_le_B
  have hpow_eq : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le_len : 2 ^ k ≤ len := Nat.pow_log_le_self 2 (by omega)
  have hlen_lt_2pow : len < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) len
  have hpow_succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have hmid_le : bl + 1 + 2 ^ k ≤ br := by dsimp only [len] at hpow_le_len; omega
  have hpow_le_br : 2 ^ k ≤ br := le_trans (Nat.le_add_left _ _) hmid_le
  have hlen_lt2 : br - bl - 1 < 2 ^ k + 2 ^ k := hpow_succ ▸ hlen_lt_2pow
  have hsub_le : br - 2 ^ k ≤ bl + 1 + 2 ^ k := by omega
  have hsub_add : br - 2 ^ k + 2 ^ k = br := Nat.sub_add_cancel hpow_le_br
  have hsub_ge : bl + 1 ≤ br - 2 ^ k := by omega
  obtain ⟨hc1₀, hc1_lo₀, hc1_hi₀, hc1_min₀⟩ := hpre.sparse_mem k hk_le_ml (bl + 1) (by omega)
  obtain ⟨hc2₀, hc2_lo₀, hc2_hi₀, hc2_min₀⟩ := hpre.sparse_mem k hk_le_ml (br - 2 ^ k) (by omega)
  set cand1 := s.mem (bSparse + k * B + (bl + 1))
  set cand2 := s.mem (bSparse + k * B + (br - 2 ^ k))
  have hc1 : cand1 < inst.eulerLen := hc1₀; have hc1_lo : (bl + 1) * b ≤ cand1 := hc1_lo₀
  have hc1_hi : cand1 < (bl + 1 + 2 ^ k) * b := hc1_hi₀
  have hc1_min : ∀ t : Fin inst.eulerLen, (bl + 1) * b ≤ t.val → t.val < (bl + 1 + 2 ^ k) * b →
      inst.edepth ⟨cand1, hc1⟩ ≤ inst.edepth t := hc1_min₀
  have hc2 : cand2 < inst.eulerLen := hc2₀; have hc2_lo : (br - 2 ^ k) * b ≤ cand2 := hc2_lo₀
  have hc2_hi : cand2 < (br - 2 ^ k + 2 ^ k) * b := hc2_hi₀
  have hc2_min : ∀ t : Fin inst.eulerLen, (br - 2 ^ k) * b ≤ t.val →
      t.val < (br - 2 ^ k + 2 ^ k) * b → inst.edepth ⟨cand2, hc2⟩ ≤ inst.edepth t := hc2_min₀
  set d1 := inst.edepth ⟨cand1, hc1⟩; set d2 := inst.edepth ⟨cand2, hc2⟩
  set mid := if d1 ≤ d2 then cand1 else cand2
  set midD := if d1 ≤ d2 then d1 else d2
  set ansIdx := if bestD ≤ midD then best else mid
  have hmid_lt : mid < inst.eulerLen := by dsimp only [mid]; split_ifs <;> assumption
  have hans_lt : ansIdx < inst.eulerLen := by dsimp only [ansIdx]; split_ifs <;> assumption
  have hmidD_eq : midD = inst.edepth ⟨mid, hmid_lt⟩ := by
    dsimp only [midD, mid, d1, d2]; split_ifs <;> rfl
  have hans_bounds : l ≤ ansIdx ∧ ansIdx ≤ r := by
    have h1 : l ≤ cand1 ∧ cand1 ≤ r := by
      have hb' : (bl + 1 + 2 ^ k) * b ≤ br * b := Nat.mul_le_mul_right b (by omega); omega
    have h2 : l ≤ cand2 ∧ cand2 ≤ r := by
      have ha : (bl + 1) * b ≤ (br - 2 ^ k) * b := Nat.mul_le_mul_right b (by omega)
      have hb' : (br - 2 ^ k + 2 ^ k) * b = br * b := congrArg (· * b) hsub_add; omega
    dsimp only [ansIdx, mid]; split_ifs <;> omega
  have hans_min : ∀ t : Fin inst.eulerLen, l ≤ t.val → t.val ≤ r →
      inst.edepth ⟨ansIdx, hans_lt⟩ ≤ inst.edepth t := by
    intro t ht1 ht2
    by_cases ht_ends : (l ≤ t.val ∧ t.val < (bl + 1) * b) ∨ (br * b ≤ t.val ∧ t.val ≤ r)
    · have hbe := hbest_ends t ht_ends; dsimp only [ansIdx]; split_ifs with hbm
      · exact hbe
      · rw [← hmidD_eq]; rw [hbestD_eq] at hbm; omega
    · push Not at ht_ends
      have ht_mid1 : (bl + 1) * b ≤ t.val := by omega
      have ht_mid2 : t.val < br * b := by omega
      have hmid_le_t : midD ≤ inst.edepth t := by
        by_cases hcov : t.val < (bl + 1 + 2 ^ k) * b
        · have := hc1_min t ht_mid1 hcov; dsimp only [midD, d1, d2]; split_ifs <;> omega
        · have hge : (br - 2 ^ k) * b ≤ t.val := by
            have := Nat.mul_le_mul_right b hsub_le; omega
          have := hc2_min t hge (by rw [hsub_add]; exact ht_mid2)
          dsimp only [midD, d1, d2]; split_ifs <;> omega
      dsimp only [ansIdx]; split_ifs with hbm
      · rw [← hbestD_eq]; omega
      · rw [← hmidD_eq]; exact hmid_le_t
  have hsp_k1 : (k + 1) * B ≤ B * (maxLog + 1) := by
    rw [Nat.mul_comm B (maxLog + 1)]; exact Nat.mul_le_mul_right B (by omega)
  have hsp_k1_eq : (k + 1) * B = k * B + B := by rw [Nat.add_mul, Nat.one_mul]
  have hsp_addr1 : bSparse + k * B + (bl + 1) < bMicro := by
    dsimp only [bSparse, bMicro, maxLog, B] at hsp_k1 hsp_k1_eq ⊢; omega
  have hsp_addr2 : bSparse + k * B + (br - 2 ^ k) < bMicro := by
    dsimp only [bSparse, bMicro, maxLog, B] at hsp_k1 hsp_k1_eq ⊢; omega
  let ra : RmqRangeArgs :=
    ⟨b, B, b * b, bSparse, bMicro, handle + 16, handle + 16 + 2 * inst.n,
      handle + 16 + 6 * inst.n, handle + 16 + 8 * inst.n + 1, l, r⟩
  have h_bl_m : handle + 16 + 8 * inst.n + 1 + bl < s.frontier := by omega
  have h_br_m : handle + 16 + 8 * inst.n + 1 + br < s.frontier := by omega
  have h_edL : handle + 16 + 2 * inst.n + candL < s.frontier := by omega
  have h_edR : handle + 16 + 2 * inst.n + candR < s.frontier := by omega
  have h_lg : handle + 16 + 6 * inst.n + len < s.frontier := by omega
  have h_ed1 : handle + 16 + 2 * inst.n + cand1 < s.frontier := by omega
  have h_ed2 : handle + 16 + 2 * inst.n + cand2 < s.frontier := by omega
  have h_eul : handle + 16 + ansIdx < s.frontier := by omega
  have h_mL : bMicro + rmqBlockMask inst.edepth bl * (b * b) + il * b + (b - 1) < s.frontier := by
    dsimp only [bMicro, bScratch] at hmL_sc ⊢; omega
  have h_mR : bMicro + rmqBlockMask inst.edepth br * (b * b) + 0 * b + ir < s.frontier := by
    dsimp only [bMicro, bScratch] at hmR_sc ⊢; omega
  have h_sp1 : bSparse + k * B + (bl + 1) < s.frontier := by
    dsimp only [bSparse, bMicro] at hsp_addr1 ⊢; omega
  have h_sp2 : bSparse + k * B + (br - 2 ^ k) < s.frontier := by
    dsimp only [bSparse, bMicro] at hsp_addr2 ⊢; omega
  have hsafe_ra : RmqRangeSafe w ra s :=
    rmqRangeSafe_mk (a := ra) (mL := rmqBlockMask inst.edepth bl)
      (mR := rmqBlockMask inst.edepth br) (k := k)
      hmaskL hmaskR (fun _ ↦ hread_k) hb (hfit17.of_le (by omega))
      (hfit_fr.of_le (by dsimp only [ra, b]; omega))
      (hfit_fr.of_le (by dsimp only [ra]; omega))
      (hfit_fr.of_le (by dsimp only [ra]; omega))
      (hfit_fr.of_le (by dsimp only [ra, b]; simp only [← hbl_def]; omega))
      (hfit_fr.of_le (le_of_lt h_bl_m)) (hfit_fr.of_le (le_of_lt h_br_m))
      (fun heq ↦ (hsame heq).elim)
      (fun _ ↦ by
        dsimp only [ra, b]; simp only [← hbl_def, ← hbr_def, ← hil_def, ← hir_def]; rw [hoffR_addr]
        exact ⟨hfit_fr.of_le (le_of_lt h_mL), hfit_fr.of_le (le_of_lt h_mR),
          hfit_fr.of_le (le_of_lt h_edL), hfit_fr.of_le (le_of_lt h_edR),
          hfit_fr.of_le (by dsimp only [b, candL, offL, bMicro] at hLE ⊢; omega),
          hfit_fr.of_le (by dsimp only [b, candR, offR, bMicro] at hRE ⊢; omega)⟩)
      (fun _ ↦ by
        dsimp only [ra, b]; simp only [← hbl_def, ← hbr_def]; rw [hpow_eq]
        exact ⟨by omega, hfit_fr.of_le (le_of_lt h_lg), hfit_fr.of_le (by omega),
          hfit_fr.of_le (le_of_lt h_sp1), hfit_fr.of_le (le_of_lt h_sp2),
          hfit_fr.of_le (le_of_lt h_ed1), hfit_fr.of_le (le_of_lt h_ed2),
          hfit_fr.of_le (le_trans (Nat.add_le_add_right (by omega) _) (le_of_lt h_ed1)),
          hfit_fr.of_le (le_trans (Nat.add_le_add_right (by omega) _) (le_of_lt h_ed2))⟩)
  obtain ⟨hvh_ra, hst_ra, hres_raw⟩ :=
    rmqRangeProg_mid_exec (w := w) (a := ra) (mL := rmqBlockMask inst.edepth bl) (offL := offL)
      (mR := rmqBlockMask inst.edepth br) (offR := offR) (dL := dL) (dR := dR) (k := k)
      (cand1 := cand1) (cand2 := cand2) (d1 := d1) (d2 := d2)
      hsame hmid hmaskL rfl hmaskR (by dsimp only [ra]; rw [hoffR_addr])
      hread_dL hread_dR hread_k rfl (by dsimp only [ra]; rw [hpow_eq])
      (hpre.edepth_mem ⟨cand1, hc1⟩) (hpre.edepth_mem ⟨cand2, hc2⟩)
      h_bl_m h_mL h_br_m (by dsimp only [ra]; rw [hoffR_addr]; exact h_mR)
      h_edL h_edR h_lg h_sp1 (by dsimp only [ra]; rw [hpow_eq]; exact h_sp2)
      h_ed1 h_ed2 h_eul
  have hres_ra : (Memory.spec 0).clientResult s (rmqRangeProg ra) =
      (inst.euler ⟨ansIdx, hans_lt⟩).val :=
    hres_raw.trans (hpre.euler_mem ⟨ansIdx, hans_lt⟩)
  exact ⟨hsafe_ra, hvh_ra, rmqRangeProg_cost_le ra s, hst_ra, ⟨ansIdx, hans_lt⟩,
    hans_bounds.1, hans_bounds.2, hans_min, hres_ra⟩

private theorem rmqRangeProg_spec_adj {inst : TreeInstance} {w handle : ℕ} {s : Memory.State}
    (hpre : LcaTables inst w handle s) {l r : ℕ} (hl_le_r : l ≤ r) (hr_lt_E : r < inst.eulerLen)
    (hadj : r / rmqBlockSize inst.eulerLen = l / rmqBlockSize inst.eulerLen + 1) :
    RmqRangePost inst w handle s l r := by
  dsimp only [RmqRangePost]
  have hn := inst.hn; have hE_val : inst.eulerLen = 2 * inst.n - 1 := rfl
  let b := rmqBlockSize inst.eulerLen; let B := rmqNumBlocks inst.eulerLen
  let bSparse := s.mem (handle + 6); let bMicro := s.mem (handle + 7)
  let bScratch := s.mem (handle + 8); let wsEnd := s.mem (handle + 15)
  obtain ⟨hb, hB, hb_le, hB_le, hws_le, hsp_ge, hmi_eq, hsc_eq, hws_eq,
    hl_eq, hr_eq, hil_lt, hir_lt, hbr_lt_B, hbl_lt_B, hmaskL, hmaskR, hmL_lt, hmR_lt⟩ :=
    lcaTables_rmq_bounds hpre hl_le_r hr_lt_E
  have hfit_fr := hpre.fit_frontier; have hfit17 := hpre.fit_17
  set bl := l / rmqBlockSize inst.eulerLen with hbl_def
  set br := r / rmqBlockSize inst.eulerLen with hbr_def
  set il := l % rmqBlockSize inst.eulerLen with hil_def
  set ir := r % rmqBlockSize inst.eulerLen with hir_def
  have hsame : bl ≠ br := by omega
  have hmid : ¬ bl + 1 < br := by omega
  have hbl1_eq : (bl + 1) * b = bl * b + b := by rw [Nat.add_mul, Nat.one_mul]
  have hbr_mul_eq : br * b = (bl + 1) * b := congrArg (· * b) hadj
  have hbl_b : bl * rmqBlockSize inst.eulerLen = bl * b := rfl
  have hbr_b : br * rmqBlockSize inst.eulerLen = br * b := rfl
  obtain ⟨hLE, hLo1, hLo2, hLmin⟩ :=
    lcaTables_micro_entry hpre bl il (b - 1) hil_lt (by omega) (by omega) (by rw [hbl_b]; omega)
  obtain ⟨hRE, hRo1, hRo2, hRmin⟩ :=
    lcaTables_micro_entry hpre br 0 ir (by omega) hir_lt (Nat.zero_le _) (by rw [hbr_b]; omega)
  set offL := s.mem (bMicro + rmqBlockMask inst.edepth bl * (b * b) + il * b + (b - 1))
  set offR := s.mem (bMicro + rmqBlockMask inst.edepth br * (b * b) + 0 * b + ir)
  have hoffR_addr : bMicro + rmqBlockMask inst.edepth br * (b * b) + ir =
      bMicro + rmqBlockMask inst.edepth br * (b * b) + 0 * b + ir := by omega
  have hmL_sc : bMicro + rmqBlockMask inst.edepth bl * (b * b) + il * b + (b - 1) < bScratch :=
    lcaTables_micro_addr_lt hpre hmL_lt hil_lt (by omega)
  have hmR_sc : bMicro + rmqBlockMask inst.edepth br * (b * b) + 0 * b + ir < bScratch :=
    lcaTables_micro_addr_lt hpre hmR_lt (by omega) hir_lt
  set candL := bl * b + offL; set candR := br * b + offR
  set dL := inst.edepth ⟨candL, hLE⟩; set dR := inst.edepth ⟨candR, hRE⟩
  set best := if dL ≤ dR then candL else candR
  have hbest_lt : best < inst.eulerLen := by dsimp only [best]; split_ifs <;> assumption
  have hbest_bounds : l ≤ best ∧ best ≤ r := by dsimp only [best]; split_ifs <;> omega
  have hbest_all : ∀ t : Fin inst.eulerLen, l ≤ t.val → t.val ≤ r →
      inst.edepth ⟨best, hbest_lt⟩ ≤ inst.edepth t := by
    intro t ht1 ht2
    by_cases hlt : t.val < (bl + 1) * b
    · have := hLmin t (by rw [hbl_b]; omega) (by rw [hbl_b]; omega)
      dsimp only [best, dL, dR]; split_ifs <;> omega
    · have := hRmin t (by rw [hbr_b]; omega) (by rw [hbr_b]; omega)
      dsimp only [best, dL, dR]; split_ifs <;> omega
  have hread_dL : s.mem (handle + 16 + 2 * inst.n + candL) = dL := hpre.edepth_mem ⟨candL, hLE⟩
  have hread_dR : s.mem (handle + 16 + 2 * inst.n + candR) = dR := hpre.edepth_mem ⟨candR, hRE⟩
  let ra : RmqRangeArgs :=
    ⟨b, B, b * b, bSparse, bMicro, handle + 16, handle + 16 + 2 * inst.n,
      handle + 16 + 6 * inst.n, handle + 16 + 8 * inst.n + 1, l, r⟩
  have hsafe_ra : RmqRangeSafe w ra s :=
    rmqRangeSafe_mk (a := ra) (mL := rmqBlockMask inst.edepth bl)
      (mR := rmqBlockMask inst.edepth br) (k := s.mem (ra.bLg + (br - bl - 1)))
      hmaskL hmaskR (fun _ ↦ rfl) hb (hfit17.of_le (by omega))
      (hfit_fr.of_le (by dsimp only [ra, b]; omega))
      (hfit_fr.of_le (by dsimp only [ra]; omega))
      (hfit_fr.of_le (by dsimp only [ra]; omega))
      (hfit_fr.of_le (by dsimp only [ra, b]; simp only [← hbl_def]; omega))
      (hfit_fr.of_le (by dsimp only [ra, b]; simp only [← hbl_def]; omega))
      (hfit_fr.of_le (by dsimp only [ra, b]; simp only [← hbr_def]; omega))
      (fun heq ↦ (hsame heq).elim)
      (fun _ ↦ by
        dsimp only [ra, b]
        simp only [← hbl_def, ← hbr_def, ← hil_def, ← hir_def]; rw [hoffR_addr]
        dsimp only [b, bMicro, bScratch, candL, candR, offL, offR] at hmL_sc hmR_sc hLE hRE ⊢
        exact ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
          hfit_fr.of_le (by omega), hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩)
      (fun hlt ↦ (hmid hlt).elim)
  obtain ⟨hvh_ra, hst_ra, hres_raw⟩ :=
    rmqRangeProg_adj_exec (w := w) (a := ra) (mL := rmqBlockMask inst.edepth bl) (offL := offL)
      (mR := rmqBlockMask inst.edepth br) (offR := offR) (dL := dL) (dR := dR)
      hsame hmid hmaskL rfl hmaskR (by dsimp only [ra]; rw [hoffR_addr])
      hread_dL hread_dR (by dsimp only [ra, b]; simp only [← hbl_def]; omega)
      (by dsimp only [ra, b, bMicro, bScratch] at hmL_sc ⊢; simp only [← hil_def]; omega)
      (by dsimp only [ra, b]; simp only [← hbr_def]; omega)
      (by dsimp only [ra, b]; simp only [← hir_def]; rw [hoffR_addr]
          dsimp only [b, bMicro, bScratch] at hmR_sc ⊢; omega)
      (by dsimp only [ra, b]; simp only [← hbl_def]; omega)
      (by dsimp only [ra, b]; simp only [← hbr_def]; omega)
      (by dsimp only [ra]; change handle + 16 + best < s.frontier; omega)
  have hres_ra : (Memory.spec 0).clientResult s (rmqRangeProg ra) =
      (inst.euler ⟨best, hbest_lt⟩).val :=
    hres_raw.trans (hpre.euler_mem ⟨best, hbest_lt⟩)
  exact ⟨hsafe_ra, hvh_ra, rmqRangeProg_cost_le ra s, hst_ra, ⟨best, hbest_lt⟩,
    hbest_bounds.1, hbest_bounds.2, hbest_all, hres_ra⟩

private theorem rmqRangeProg_spec {inst : TreeInstance} {w handle : ℕ} {s : Memory.State}
    (hpre : LcaTables inst w handle s) {l r : ℕ} (hl_le_r : l ≤ r) (hr_lt_E : r < inst.eulerLen) :
    RmqRangePost inst w handle s l r := by
  have hle : l / rmqBlockSize inst.eulerLen ≤ r / rmqBlockSize inst.eulerLen :=
    Nat.div_le_div_right hl_le_r
  by_cases hsame : l / rmqBlockSize inst.eulerLen = r / rmqBlockSize inst.eulerLen
  · exact rmqRangeProg_spec_same hpre hl_le_r hr_lt_E hsame
  · by_cases hmid : l / rmqBlockSize inst.eulerLen + 1 < r / rmqBlockSize inst.eulerLen
    · exact rmqRangeProg_spec_mid hpre hl_le_r hr_lt_E hmid
    · exact rmqRangeProg_spec_adj hpre hl_le_r hr_lt_E (by omega)

theorem lcaQueryProg_spec {inst : TreeInstance} {w handle : ℕ} {s : Memory.State}
    (hpre : LcaTables inst w handle s) (u v : Fin inst.n) :
    let a : LcaQueryArgs := ⟨handle, u.val, v.val⟩
    LcaQuerySafe w a s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (lcaQueryProg a)) ∧
    memoryCost (lcaQueryProg a) s ≤ 24 ∧
    (Memory.spec 0).clientState s (lcaQueryProg a) = s ∧
    (Memory.spec 0).clientResult s (lcaQueryProg a) = (lca₂ inst.hT inst.s u v).val := by
  dsimp only
  have hn := inst.hn
  have hws_le := hpre.wsEnd_le_frontier
  have hsp_ge := hpre.bSparse_ge
  have hmi_eq := hpre.bMicro_eq
  have hsc_eq := hpre.bScratch_eq
  have hws_eq := hpre.wsEnd_eq
  have hfit_fr := hpre.fit_frontier
  have hfit17 := hpre.fit_17
  have hfu_lt : inst.firstIdx u < inst.eulerLen := inst.firstIdx_lt u
  have hfv_lt : inst.firstIdx v < inst.eulerLen := inst.firstIdx_lt v
  set l := if inst.firstIdx u ≤ inst.firstIdx v then inst.firstIdx u else inst.firstIdx v
  set r := if inst.firstIdx u ≤ inst.firstIdx v then inst.firstIdx v else inst.firstIdx u
  have hl_le_r : l ≤ r := by dsimp only [l, r]; split_ifs <;> omega
  have hr_lt_E : r < inst.eulerLen := by dsimp only [r]; split_ifs <;> assumption
  obtain ⟨hra_safe, hra_vh, hra_mc, hra_st, q, hql, hqr, hqmin, hqres⟩ :=
    rmqRangeProg_spec hpre hl_le_r hr_lt_E
  have hlca_eq : inst.euler q = lca₂ inst.hT inst.s u v := by
    refine inst.euler_eq_lca₂_of_isMinDepth u v q ?_ ?_ ?_
    · dsimp only [l] at hql; split_ifs at hql <;> omega
    · dsimp only [r] at hqr; split_ifs at hqr <;> omega
    · intro k hk1 hk2
      exact hqmin k (by dsimp only [l]; split_ifs <;> omega)
        (by dsimp only [r]; split_ifs <;> omega)
  have hsafe_q : LcaQuerySafe w ⟨handle, u.val, v.val⟩ s :=
    lcaQuerySafe_mk (a := ⟨handle, u.val, v.val⟩) hpre.hdr_b hpre.hdr_B hpre.hdr_bSq
      hpre.hdr_euler hpre.hdr_edepth hpre.hdr_first hpre.hdr_lg hpre.hdr_mask
      (hpre.first_mem u) (hpre.first_mem v) (hfit17.of_le (by omega))
      (hfit_fr.of_le (by dsimp only; omega))
      (hfit_fr.of_le (by dsimp only; have := u.isLt; omega))
      (hfit_fr.of_le (by dsimp only; have := v.isLt; omega)) hra_safe
  obtain ⟨hvh_q, hst_q0, hres_q0, hmc_q0⟩ :=
    lcaQueryProg_exec (w := w) (a := ⟨handle, u.val, v.val⟩) hpre.hdr_b hpre.hdr_B hpre.hdr_bSq
      hpre.hdr_euler hpre.hdr_edepth hpre.hdr_first hpre.hdr_lg hpre.hdr_mask
      (hpre.first_mem u) (hpre.first_mem v) (by dsimp only; omega)
      (by dsimp only; have := u.isLt; omega) (by dsimp only; have := v.isLt; omega) hra_vh
  have hmc_q : memoryCost (lcaQueryProg ⟨handle, u.val, v.val⟩) s ≤ 24 := by
    rw [hmc_q0]; dsimp only [l, r] at hra_mc ⊢; omega
  have hst_q : (Memory.spec 0).clientState s (lcaQueryProg ⟨handle, u.val, v.val⟩) = s :=
    hst_q0.trans hra_st
  have hres_q : (Memory.spec 0).clientResult s (lcaQueryProg ⟨handle, u.val, v.val⟩) =
      (lca₂ inst.hT inst.s u v).val := by
    rw [hres_q0, hqres, hlca_eq]
  exact ⟨hsafe_q, hvh_q, hmc_q, hst_q, hres_q⟩

/-- Generic compiler from any `Realizes .exact` query program to a deterministic width-blind
`Program .standard r` executed from any bounded machine state `x` holding encoded inputs in `src`
and memory state `memoryState frontier x`, also preserving `Data.Bounded w`. -/
theorem exists_standard_basis_from_state {k l : ℕ} {δ α : Type} {p : δ → Memory.Prog α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop} {work : δ → Memory.State → ℕ}
    (h : Realizes .exact p input output safe work) (i : Fin l) :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬ prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r, ∃ src : Fin k → Fin r,
        Function.Injective src ∧ (∀ j : Fin k, src j ≠ frontier) ∧
        ∀ w d (x : Data r), x.Bounded w →
          (∀ j : Fin k, x.regs (src j) = input d j) →
          safe w d (memoryState frontier x) →
          (Memory.spec w).ValidHistory (memoryState frontier x)
            ((Memory.spec w).clientHistory (memoryState frontier x) (p d)) →
          ∃ (y : Data r) (m : ℕ),
            Runs w prog ⟨0, x⟩ ⟨pc, y⟩ m ∧
            y.Bounded w ∧
            step w prog ⟨pc, y⟩ =
              .halt (output ((Memory.spec 0).clientResult (memoryState frontier x) (p d)) i) ∧
            memoryState frontier y =
              (Memory.spec 0).clientState (memoryState frontier x) (p d) ∧
            m + 1 ≤ C * (memoryCost (p d) (memoryState frontier x) +
              work d (memoryState frontier x) + 1) + 1 := by
  obtain ⟨n, C, emit, he⟩ := h
  let r := 1 + (k + (l + n + 1))
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin k → Fin r := fun j ↦ ⟨1 + j.val, by have := j.isLt; omega⟩
  let tmp : Fin (l + n + 1) → Fin r := fun j ↦ ⟨1 + k + j.val, by have := j.isLt; omega⟩
  have htmp : Function.Injective tmp := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp only [tmp] at this; omega)
  have hd : ∀ a b, src a ≠ tmp b := fun a b hab ↦ by
    have := congrArg Fin.val hab; dsimp only [src, tmp] at this; have := a.isLt; omega
  have hf : ∀ j, tmp j ≠ frontier := fun j hj ↦ by
    have := congrArg Fin.val hj; dsimp only [tmp, frontier] at this; omega
  have hs : ∀ j, src j ≠ frontier := fun j hj ↦ by
    have := congrArg Fin.val hj; dsimp only [src, frontier] at this; omega
  let codeStd := (emit frontier src tmp).mapSimulates .exactStandard
  let prog₀ := codeStd.program (tmp (Fin.castAdd (n + 1) i))
  let prog := stripRand prog₀
  have hnw_exact : ¬ (emit frontier src tmp).ReadsWidth := (he frontier src tmp htmp hd hf hs).1
  have hnw_std : ¬ prog₀.ReadsWidth :=
    Code.not_readsWidth_program
      (fun h' ↦ hnw_exact (Code.readsWidth_of_mapSimulates .exactStandard h')) _
  have hsrc_inj : Function.Injective src := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp only [src] at this; omega)
  refine ⟨r, C, codeStd.size, prog, not_readsWidth_stripRand hnw_std, isRandFree_stripRand prog₀,
    frontier, src, hsrc_inj, hs, ?_⟩
  intro w d x hx harg hsafe hvh
  have harg' : x.regs ∘ src = input d := funext harg
  obtain ⟨y, ey, hmem, hout, _⟩ := (he frontier src tmp htmp hd hf hs).2 w d x hx harg' hsafe hvh
  obtain ⟨steps, hsteps, erun⟩ := ey
  have erunStd := erun.mapSimulates .exactStandard
  have hr := erunStd.runs (pc := 0) (p := prog₀) (Program.Contains.self _).append_left
  have hr' : Runs w prog ⟨0, x⟩ ⟨codeStd.size, y⟩ steps := by
    simpa only [Nat.zero_add] using runs_stripRand hr
  rw [clientState_width w] at hmem
  rw [clientResult_width w] at hout
  refine ⟨y, steps, hr', hr'.bounded hx, ?_, hmem, Nat.add_le_add_right hsteps 1⟩
  rw [← hout i]
  exact step_stripRand_of_halt (step_halt (by simp [prog₀, Code.program]))

end

end BfcInternal

/-! ### Headline `O(n)` / `O(1)` Bender–Farach-Colton Word-RAM Theorem -/

public section

/-- Bender–Farach-Colton (2000) `O(n)`-preprocessing, `O(1)`-query pairwise LCA on the
deterministic width-blind standard-basis Word RAM (`main.tex:392–399`):
* `progPre` preprocesses any CSR-encoded rooted tree `inst` in `≤ KPre * (inst.n + 1)`
  instructions, halting with a handle satisfying `PreprocessedTree`.
* `progQ` answers any pairwise LCA query `(u, v)` from any bounded machine state satisfying
  `PreprocessedTree` in `≤ KQ` instructions (`O(1)`, independent of `n` and `w`) without
  mutating memory. -/
theorem exists_bfc_lca_wordRAM :
    ∃ (rPre rQ KPre KQ : ℕ), 0 < KPre ∧ 0 < KQ ∧
    ∃ (progPre : Program .standard rPre) (progQ : Program .standard rQ)
      (frPre : Fin rPre) (frQ : Fin rQ) (srcQ : Fin 3 → Fin rQ),
      ¬ progPre.ReadsWidth ∧ progPre.IsRandFree ∧
      ¬ progQ.ReadsWidth ∧ progQ.IsRandFree ∧
      (∀ {w : ℕ} (inst : TreeInstance), Fits w inst.wordBound →
        ∃ (pcPre : ℕ) (yPre : Data rPre) (stepsPre handle : ℕ),
          Runs w progPre (.init inst.encode) ⟨pcPre, yPre⟩ stepsPre ∧
          yPre.Bounded w ∧
          step w progPre ⟨pcPre, yPre⟩ = .halt handle ∧
          stepsPre + 1 ≤ KPre * (inst.n + 1) ∧
          (memoryState frPre yPre).frontier ≤ inst.wordBound ∧
          PreprocessedTree inst w handle (memoryState frPre yPre)) ∧
      (∀ {w handle : ℕ} (inst : TreeInstance) (xQ : Data rQ) (u v : Fin inst.n),
        xQ.Bounded w →
        PreprocessedTree inst w handle (memoryState frQ xQ) →
        xQ.regs (srcQ 0) = handle →
        xQ.regs (srcQ 1) = u.val →
        xQ.regs (srcQ 2) = v.val →
        ∃ (pcQ : ℕ) (yQ : Data rQ) (stepsQ : ℕ),
          Runs w progQ ⟨0, xQ⟩ ⟨pcQ, yQ⟩ stepsQ ∧
          step w progQ ⟨pcQ, yQ⟩ = .halt (lca₂ inst.hT inst.s u v).val ∧
          stepsQ + 1 ≤ KQ ∧
          memoryState frQ yQ = memoryState frQ xQ) := by
  obtain ⟨rPre, CPre, pcPre, progPre₀, hnwPre, frPre, _, hePre⟩ :=
    lcaPreprocessProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  obtain ⟨rQ, CQ, pcQ, progQ, hnwQ, hrfQ, frQ, srcQ, _, _, heQ⟩ :=
    exists_standard_basis_from_state lcaQueryProg_realizes (0 : Fin 1)
  let progPre := stripRand progPre₀
  refine ⟨rPre, rQ, 260 * CPre + 81 * CPre + 2, 25 * CQ + 2, by omega, by omega,
    progPre, progQ, frPre, frQ, srcQ,
    not_readsWidth_stripRand hnwPre, isRandFree_stripRand progPre₀, hnwQ, hrfQ, ?_, ?_⟩
  · intro w inst hw
    set a : PreArgs := ⟨inst.n, inst.s.val⟩
    have hin := inst.inputFits_encode hw
    have hfit_len : Fits w (inst.encode.length + 1) :=
      hw.of_le (by rw [inst.encode_length, inst.wordBound_eq]; omega)
    have hlayout : ∀ j : Fin 2, inst.encode.getD j.val 0 = encPreArgs a j := by
      rintro ⟨_ | _ | _, hj⟩ <;> first | rfl | omega
    have hk : 2 ≤ inst.encode.length := by rw [inst.encode_length]; have := inst.hn; omega
    obtain ⟨hsafe, hvh, hcost, hres, hfr_wb, hpre⟩ := lcaPreprocessProg_spec inst hw
    obtain ⟨y, m, hruns₀, hhalt₀, hmem, _, hsteps⟩ :=
      hePre w a inst.encode hlayout hk hfit_len hin hsafe hvh
    rw [clientState_width w] at hmem
    rw [clientResult_width w] at hhalt₀
    dsimp only [wordWords] at hhalt₀
    rw [hres] at hhalt₀
    refine ⟨pcPre, y, m, (Memory.State.init inst.encode).frontier,
      runs_stripRand hruns₀, hruns₀.bounded (Data.Bounded.init hin),
      step_stripRand_of_halt hhalt₀, ?_, hmem.symm ▸ hfr_wb, hmem.symm ▸ hpre⟩
    have hcost' : memoryCost (lcaPreprocessProg a) (Memory.State.init inst.encode) +
        LcaPreWork a (Memory.State.init inst.encode) + 1 ≤ 260 * inst.n + 81 := by
      change memoryCost (lcaPreprocessProg ⟨inst.n, inst.s.val⟩) _ +
        LcaPreWork ⟨inst.n, inst.s.val⟩ _ + 1 ≤ _
      omega
    have hmul : CPre * (memoryCost (lcaPreprocessProg a) (Memory.State.init inst.encode) +
        LcaPreWork a (Memory.State.init inst.encode) + 1) ≤ CPre * (260 * inst.n + 81) :=
      Nat.mul_le_mul_left CPre hcost'
    have hexp : CPre * (260 * inst.n + 81) + 1 ≤ (260 * CPre + 81 * CPre + 2) * (inst.n + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
      have hcomm : CPre * (260 * inst.n) = 260 * CPre * inst.n := by
        rw [← Nat.mul_assoc, Nat.mul_comm CPre 260]
      have hcomm2 : CPre * 81 = 81 * CPre := Nat.mul_comm CPre 81
      omega
    omega
  · intro w handle inst xQ u v hxB hpre h0 h1 h2
    set qa : LcaQueryArgs := ⟨handle, u.val, v.val⟩
    have harg : ∀ j : Fin 3, xQ.regs (srcQ j) = encLcaQueryArgs qa j := by
      rintro ⟨_ | _ | _ | _, hj⟩
      · exact h0
      · exact h1
      · exact h2
      · omega
    obtain ⟨hsafe, hvh, hmc, hst, hres⟩ := lcaQueryProg_spec hpre.toLcaTables u v
    obtain ⟨y, m, hruns, _, hhalt, hmem, hsteps⟩ := heQ w qa xQ hxB harg hsafe hvh
    dsimp only [wordWords] at hhalt
    rw [hres] at hhalt
    rw [hst] at hmem
    refine ⟨pcQ, y, m, hruns, hhalt, ?_, hmem⟩
    have hcost' : memoryCost (lcaQueryProg qa) (memoryState frQ xQ) + 0 + 1 ≤ 25 := by
      change memoryCost (lcaQueryProg ⟨handle, u.val, v.val⟩) (memoryState frQ xQ) + 0 + 1 ≤ 25
      omega
    have hmul := Nat.mul_le_mul_left CQ hcost'
    rw [Nat.mul_comm CQ 25] at hmul
    omega

end

end Papers.arxiv_2411_11049
