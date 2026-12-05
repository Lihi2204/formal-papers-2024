module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.GreedyOptimality
public import Papers.arxiv_2406_03632.Geometry
public import Papers.arxiv_2406_03632.WordRAMPrep
public import Papers.arxiv_2406_03632.WordRAMDFS
public import Papers.arxiv_2406_03632.WordRAMGreedyLoop
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# End-to-End Word-RAM Maximum Matching Algorithm (Theorems 3 and 4)

This module assembles the complete Word-RAM matching algorithm of Biedl and Gokhale
(`main.tex:380-412, 517-525`) from the verified subroutines in `WordRAMPrep`, `WordRAMDFS`,
`SegTree`, and `WordRAMGreedyLoop`, and compiles it via `Cslib.WordRAM.Realization` into a single
width-blind standard-basis Word-RAM program (`Program .standard r`, `¬prog.ReadsWidth`).

## Main definitions

- `Papers.arxiv_2406_03632.rdvMatchingProg`: complete `Memory.Prog ℕ` matching algorithm taking a
  CSR-encoded `BoundedLeafInstance` in initial memory, writing the matched vertex pairs into
  `outPairsBase m n L` and the count into `outCountAddr m n L`, and returning the matching size.
- `Papers.arxiv_2406_03632.readMatchingEdgeSet`: edge set decoded directly from Word-RAM memory
  at `outCountAddr` and `outPairsBase`.

## Main results

- `Papers.arxiv_2406_03632.rdvMatchingProg_spec`: exact functional specification of the complete
  pipeline against `greedyMatching inst.G σ` for a bottom-up enumeration `σ`.
- `Papers.arxiv_2406_03632.rdvMatchingProg_realizes`: `Basis.exact` realization with zero extra
  work.
- `Papers.arxiv_2406_03632.exists_boundedLeaf_greedy_wordRAM_program` (**Theorem 4**,
  `main.tex:517-520`): single fixed width-blind standard Word-RAM program computing the bottom-up
  greedy matching in `O(|T| + Δ n log n)` steps on any rooted clique-tree with `≤ Δ` leaves per
  subtree.
- `Papers.arxiv_2406_03632.exists_rdv_maxMatching_wordRAM_program` (**Theorem 3**,
  `thm:RDVmain`, `main.tex:393-396`): the same fixed width-blind standard Word-RAM program computes
  a genuine maximum matching (`IsMaximumMatching`) in `O(|T| + n log n)` steps on any RDV
  representation.
- `Papers.arxiv_2406_03632.exists_rdv_maxMatching_wordRAM_nlogn` (**Linear-size RDV corollary**,
  `main.tex:131-134, 407-410`): combined with `IsRDVGraph.exists_linear_rdvRep`, every finite RDV
  graph on `n` vertices admits a representation on which the same program finds a maximum matching
  in `O(n log n)` steps.
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write runClient_allocDirty
  StateTransitionSpec.clientState_map

/-! ## Output decoding and top-level `Memory.Prog` -/

/-- Edge set decoded from raw Word-RAM memory `mem` at `outCountAddr m n L` and
`outPairsBase m n L`. -/
@[expose] def readMatchingEdgeSet (m n L : ℕ) (mem : ℕ → ℕ) : Set (Sym2 (Fin n)) :=
  { e | ∃ (j : ℕ) (hu : mem (outPairsBase m n L + 2 * j) < n)
      (hv : mem (outPairsBase m n L + (2 * j + 1)) < n),
      j < mem (outCountAddr m n L) ∧
      e = s(⟨mem (outPairsBase m n L + 2 * j), hu⟩,
            ⟨mem (outPairsBase m n L + (2 * j + 1)), hv⟩) }

/-- Complete Word-RAM matching algorithm: allocates static workspace, marks top nodes, computes the
compressed Euler tour via iterative DFS, bucket-sorts vertices in bottom-up order, initializes the
active FIFO queues and 1-indexed segment tree, executes the delayed-greedy phase, writes the edge
count to `outCountAt base m n`, and returns it. -/
@[expose] def rdvMatchingProg (_ : Unit) : Memory.Prog ℕ := do
  let m ← Memory.read inMAddr
  let root ← Memory.read inRootAddr
  let n ← Memory.read inNAddr
  let base ← Memory.allocDirty (scratchSize m n)
  markTopProg ((base, m), n)
  let twoK ← dfsProg ((base, m), (root, n))
  let Ph ← computePow2Prog twoK
  bucketSortProg ((base, m), n)
  fillRangeProg ((activeHeadBase base m, n), m)
  fillRangeProg ((activeTailBase base m, n), m)
  segInitProg ((segSumBase base m n, segMaxBase base m n), Ph.1)
  let outCnt ← greedyPhaseProg (((base, m), n), Ph)
  Memory.write (outCountAt base m n) outCnt
  pure outCnt

/-! ## Helper arithmetic and edge-set decoding lemmas -/

private theorem clog_two_mul_le (k n : ℕ) (hk : k ≤ n) :
    Nat.clog 2 (2 * k) ≤ Nat.clog 2 (n + 1) + 1 := by
  refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
  rw [pow_succ']
  have hle : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
  omega

private theorem readMatchingEdgeSet_eq_greedyMatching {inst : BoundedLeafInstance}
    {σ : Fin inst.n ≃ Fin inst.n} {mem : ℕ → ℕ} {outCnt : ℕ}
    (hcnt : mem (outCountAddr inst.m inst.n inst.L) = outCnt)
    (pairs : List (Fin inst.n × Fin inst.n)) (hlen : pairs.length = outCnt)
    (hfin : pairs.toFinset = delayedGreedyPairsOn (inst.G.comap σ) (List.finRange inst.n))
    (hmem : ∀ (k : ℕ) (hk : k < outCnt),
      mem (outPairsBase inst.m inst.n inst.L + 2 * k) = (σ (pairs[k]'(hlen.symm ▸ hk)).1).1 ∧
      mem (outPairsBase inst.m inst.n inst.L + (2 * k + 1)) = (σ (pairs[k]'(hlen.symm ▸ hk)).2).1) :
    readMatchingEdgeSet inst.m inst.n inst.L mem = (greedyMatching inst.G σ).edgeSet := by
  rw [← delayedGreedyMatching_eq_greedyMatching]
  set P := delayedGreedyPairsOn (inst.G.comap σ) (List.finRange inst.n)
  ext e
  constructor
  · rintro ⟨j, hu, hv, hj_lt, rfl⟩
    rw [hcnt] at hj_lt
    obtain ⟨h1, h2⟩ := hmem j hj_lt
    set pr := pairs[j]'(hlen.symm ▸ hj_lt)
    have hpr_mem : pr ∈ P := hfin ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    have hu_eq : (⟨mem (outPairsBase inst.m inst.n inst.L + 2 * j), hu⟩ : Fin inst.n) = σ pr.1 :=
      Fin.ext h1
    have hv_eq : (⟨mem (outPairsBase inst.m inst.n inst.L + (2 * j + 1)), hv⟩ : Fin inst.n) =
        σ pr.2 := Fin.ext h2
    rw [hu_eq, hv_eq, Subgraph.mem_edgeSet]
    exact (adj_delayedGreedyMatching inst.G σ).mpr ⟨pr, hpr_mem, Or.inl ⟨rfl, rfl⟩⟩
  · intro he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Subgraph.mem_edgeSet] at he
      obtain ⟨pr, hpr_P, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := (adj_delayedGreedyMatching inst.G σ).mp he
      · have hpr_list : pr ∈ pairs := List.mem_toFinset.mp (hfin.symm ▸ hpr_P)
        obtain ⟨j, hj_len, hget⟩ := List.getElem_of_mem hpr_list
        have hj_lt : j < outCnt := hlen ▸ hj_len
        obtain ⟨h1, h2⟩ := hmem j hj_lt
        have hu : mem (outPairsBase inst.m inst.n inst.L + 2 * j) < inst.n := by
          rw [h1]; exact (σ (pairs[j]'hj_len).1).2
        have hv : mem (outPairsBase inst.m inst.n inst.L + (2 * j + 1)) < inst.n := by
          rw [h2]; exact (σ (pairs[j]'hj_len).2).2
        refine ⟨j, hu, hv, hcnt.symm ▸ hj_lt, ?_⟩
        have h1' : (⟨mem (outPairsBase inst.m inst.n inst.L + 2 * j), hu⟩ : Fin inst.n) = a :=
          Fin.ext (by dsimp only; rw [h1, hget, ha])
        have h2' : (⟨mem (outPairsBase inst.m inst.n inst.L + (2 * j + 1)), hv⟩ : Fin inst.n) = b :=
          Fin.ext (by dsimp only; rw [h2, hget, hb])
        rw [h1', h2']
      · have hpr_list : pr ∈ pairs := List.mem_toFinset.mp (hfin.symm ▸ hpr_P)
        obtain ⟨j, hj_len, hget⟩ := List.getElem_of_mem hpr_list
        have hj_lt : j < outCnt := hlen ▸ hj_len
        obtain ⟨h1, h2⟩ := hmem j hj_lt
        have hu : mem (outPairsBase inst.m inst.n inst.L + 2 * j) < inst.n := by
          rw [h1]; exact (σ (pairs[j]'hj_len).1).2
        have hv : mem (outPairsBase inst.m inst.n inst.L + (2 * j + 1)) < inst.n := by
          rw [h2]; exact (σ (pairs[j]'hj_len).2).2
        refine ⟨j, hu, hv, hcnt.symm ▸ hj_lt, ?_⟩
        have h1' : (⟨mem (outPairsBase inst.m inst.n inst.L + 2 * j), hu⟩ : Fin inst.n) = b :=
          Fin.ext (by dsimp only; rw [h1, hget, hb])
        have h2' : (⟨mem (outPairsBase inst.m inst.n inst.L + (2 * j + 1)), hv⟩ : Fin inst.n) = a :=
          Fin.ext (by dsimp only; rw [h2, hget, ha])
        rw [h1', h2', Sym2.eq_swap]

/-! ## Modular pipeline stages (`pipeS0`..`pipeS9`) and shared invariant bundle -/

@[irreducible] private noncomputable def pipeS0 (inst : BoundedLeafInstance) : Memory.State :=
  Memory.State.init (encodeBoundedLeafInput inst)

@[irreducible] private noncomputable def pipeS1 (inst : BoundedLeafInstance) : Memory.State :=
  ⟨(pipeS0 inst).mem, scratchBase inst.m inst.n inst.L + scratchSize inst.m inst.n⟩

@[irreducible] private noncomputable def pipeS2 (inst : BoundedLeafInstance) : Memory.State :=
  (Memory.spec 0).clientState (pipeS1 inst)
    (markTopProg ((scratchBase inst.m inst.n inst.L, inst.m), inst.n))

@[irreducible] private noncomputable def pipeTwoK (inst : BoundedLeafInstance) : ℕ :=
  (Memory.spec 0).clientResult (pipeS2 inst)
    (dfsProg ((scratchBase inst.m inst.n inst.L, inst.m), (inst.root.1, inst.n)))

@[irreducible] private noncomputable def pipeS3 (inst : BoundedLeafInstance) : Memory.State :=
  (Memory.spec 0).clientState (pipeS2 inst)
    (dfsProg ((scratchBase inst.m inst.n inst.L, inst.m), (inst.root.1, inst.n)))

@[irreducible] private noncomputable def pipePh (inst : BoundedLeafInstance) : ℕ × ℕ :=
  (Memory.spec 0).clientResult (pipeS3 inst) (computePow2Prog (pipeTwoK inst))

@[irreducible] private noncomputable def pipeS4 (inst : BoundedLeafInstance) : Memory.State :=
  (Memory.spec 0).clientState (pipeS3 inst) (computePow2Prog (pipeTwoK inst))

@[irreducible] private noncomputable def pipeS5 (inst : BoundedLeafInstance) : Memory.State :=
  (Memory.spec 0).clientState (pipeS4 inst)
    (bucketSortProg ((scratchBase inst.m inst.n inst.L, inst.m), inst.n))

@[irreducible] private noncomputable def pipeS6 (inst : BoundedLeafInstance) : Memory.State :=
  (Memory.spec 0).clientState (pipeS5 inst)
    (fillRangeProg ((activeHeadBase (scratchBase inst.m inst.n inst.L) inst.m, inst.n), inst.m))

@[irreducible] private noncomputable def pipeS7 (inst : BoundedLeafInstance) : Memory.State :=
  (Memory.spec 0).clientState (pipeS6 inst)
    (fillRangeProg ((activeTailBase (scratchBase inst.m inst.n inst.L) inst.m, inst.n), inst.m))

@[irreducible] private noncomputable def pipeS8 (inst : BoundedLeafInstance) : Memory.State :=
  (Memory.spec 0).clientState (pipeS7 inst)
    (segInitProg ((segSumBase (scratchBase inst.m inst.n inst.L) inst.m inst.n,
      segMaxBase (scratchBase inst.m inst.n inst.L) inst.m inst.n), (pipePh inst).1))

@[irreducible] private noncomputable def pipeOutCnt (inst : BoundedLeafInstance) : ℕ :=
  (Memory.spec 0).clientResult (pipeS8 inst)
    (greedyPhaseProg (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), pipePh inst))

@[irreducible] private noncomputable def pipeS9 (inst : BoundedLeafInstance) : Memory.State :=
  (Memory.spec 0).clientState (pipeS8 inst)
    (greedyPhaseProg (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), pipePh inst))

private theorem pipeS0_eq (inst : BoundedLeafInstance) :
    pipeS0 inst = Memory.State.init (encodeBoundedLeafInput inst) := by unfold pipeS0; rfl
private theorem pipeS1_eq (inst : BoundedLeafInstance) :
    pipeS1 inst = ⟨(pipeS0 inst).mem,
      scratchBase inst.m inst.n inst.L + scratchSize inst.m inst.n⟩ := by unfold pipeS1; rfl
private theorem pipeS2_eq (inst : BoundedLeafInstance) :
    pipeS2 inst = (Memory.spec 0).clientState (pipeS1 inst)
      (markTopProg ((scratchBase inst.m inst.n inst.L, inst.m), inst.n)) := by unfold pipeS2; rfl
private theorem pipeTwoK_eq (inst : BoundedLeafInstance) :
    pipeTwoK inst = (Memory.spec 0).clientResult (pipeS2 inst)
      (dfsProg ((scratchBase inst.m inst.n inst.L, inst.m), (inst.root.1, inst.n))) := by
  unfold pipeTwoK; rfl
private theorem pipeS3_eq (inst : BoundedLeafInstance) :
    pipeS3 inst = (Memory.spec 0).clientState (pipeS2 inst)
      (dfsProg ((scratchBase inst.m inst.n inst.L, inst.m), (inst.root.1, inst.n))) := by
  unfold pipeS3; rfl
private theorem pipePh_eq (inst : BoundedLeafInstance) :
    pipePh inst =
      (Memory.spec 0).clientResult (pipeS3 inst) (computePow2Prog (pipeTwoK inst)) := by
  unfold pipePh; rfl
private theorem pipeS4_eq (inst : BoundedLeafInstance) :
    pipeS4 inst = (Memory.spec 0).clientState (pipeS3 inst) (computePow2Prog (pipeTwoK inst)) := by
  unfold pipeS4; rfl
private theorem pipeS5_eq (inst : BoundedLeafInstance) :
    pipeS5 inst = (Memory.spec 0).clientState (pipeS4 inst)
      (bucketSortProg ((scratchBase inst.m inst.n inst.L, inst.m), inst.n)) := by
  unfold pipeS5; rfl
private theorem pipeS6_eq (inst : BoundedLeafInstance) :
    pipeS6 inst = (Memory.spec 0).clientState (pipeS5 inst)
      (fillRangeProg ((activeHeadBase (scratchBase inst.m inst.n inst.L) inst.m,
        inst.n), inst.m)) := by unfold pipeS6; rfl
private theorem pipeS7_eq (inst : BoundedLeafInstance) :
    pipeS7 inst = (Memory.spec 0).clientState (pipeS6 inst)
      (fillRangeProg ((activeTailBase (scratchBase inst.m inst.n inst.L) inst.m,
        inst.n), inst.m)) := by unfold pipeS7; rfl
private theorem pipeS8_eq (inst : BoundedLeafInstance) :
    pipeS8 inst = (Memory.spec 0).clientState (pipeS7 inst)
      (segInitProg ((segSumBase (scratchBase inst.m inst.n inst.L) inst.m inst.n,
        segMaxBase (scratchBase inst.m inst.n inst.L) inst.m inst.n), (pipePh inst).1)) := by
  unfold pipeS8; rfl
private theorem pipeOutCnt_eq (inst : BoundedLeafInstance) :
    pipeOutCnt inst = (Memory.spec 0).clientResult (pipeS8 inst)
      (greedyPhaseProg (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), pipePh inst)) := by
  unfold pipeOutCnt; rfl
private theorem pipeS9_eq (inst : BoundedLeafInstance) :
    pipeS9 inst = (Memory.spec 0).clientState (pipeS8 inst)
      (greedyPhaseProg (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), pipePh inst)) := by
  unfold pipeS9; rfl

private structure RdvPipelineFacts (inst : BoundedLeafInstance) : Prop where
  hfr0 : (pipeS0 inst).frontier = scratchBase inst.m inst.n inst.L
  hL0 : InputLoaded inst (pipeS0 inst)
  hfr1 : (pipeS1 inst).frontier = rdvWorkspace inst.m inst.n inst.L
  hL1 : InputLoaded inst (pipeS1 inst)
  hfr2 : (pipeS2 inst).frontier = (pipeS1 inst).frontier
  hL2 : InputLoaded inst (pipeS2 inst)
  hisTop2 : ∀ u : Fin inst.m,
    (pipeS2 inst).mem (isTopBase (scratchBase inst.m inst.n inst.L) + u.1) =
    if inst.isTopBool u then 1 else 0
  hfr3 : (pipeS3 inst).frontier = (pipeS2 inst).frontier
  htwoK : pipeTwoK inst = 2 * inst.toCompressedEulerTour.K
  hs4_eq : pipeS4 inst = pipeS3 inst
  hP_pow : (pipePh inst).1 = 2 ^ (pipePh inst).2
  hP_le_4n : 2 ^ (pipePh inst).2 ≤ 4 * inst.n + 1
  h2K_le : 2 * inst.toCompressedEulerTour.K ≤ 2 ^ (pipePh inst).2
  hh_le : (pipePh inst).2 ≤ Nat.clog 2 (inst.n + 1) + 1
  hL4 : InputLoaded inst (pipeS4 inst)
  hdep4 : ∀ u : Fin inst.m,
    (pipeS4 inst).mem (depthBase (scratchBase inst.m inst.n inst.L) inst.m + u.1) =
      inst.T.dist inst.root u
  hfr5 : (pipeS5 inst).frontier = (pipeS4 inst).frontier
  hfr6 : (pipeS6 inst).frontier = (pipeS5 inst).frontier
  hfr7 : (pipeS7 inst).frontier = (pipeS6 inst).frontier
  hfr8 : (pipeS8 inst).frontier = (pipeS7 inst).frontier
  hsigma : ∃ σ : Fin inst.n ≃ Fin inst.n,
    inst.rep.IsBottomUpOrder σ ∧ GreedyPreState inst σ (pipePh inst).2 (pipeS8 inst)

private theorem rdvPipelineFacts (inst : BoundedLeafInstance) : RdvPipelineFacts inst := by
  classical
  have hm := inst.hm
  set b := scratchBase inst.m inst.n inst.L
  set E := inst.toCompressedEulerTour
  have hfr0 : (pipeS0 inst).frontier = b := by
    rw [pipeS0_eq]
    dsimp only [Memory.State.init, b]
    rw [length_encodeBoundedLeafInput, inputLen_eq, scratchBase_eq]; omega
  have hL0 : InputLoaded inst (pipeS0 inst) := by rw [pipeS0_eq]; exact inputLoaded_init inst
  have hfr1 : (pipeS1 inst).frontier = rdvWorkspace inst.m inst.n inst.L := by
    rw [pipeS1_eq]; exact scratchBase_add_scratchSize inst.m inst.n inst.L
  have hL1 : InputLoaded inst (pipeS1 inst) := by rw [pipeS1_eq]; exact hL0
  have hmt := markTopProg_spec inst hL1
  dsimp only at hmt; rw [← pipeS2_eq] at hmt
  obtain ⟨hfr2, hisTop2, hout2⟩ := hmt
  have hL2 : InputLoaded inst (pipeS2 inst) := inputLoaded_of_mem_eq hL1 fun a ha ↦
    hout2 a (Or.inl ha)
  have hdfs := dfsProg_spec inst hL2 hisTop2
  dsimp only at hdfs; rw [← pipeTwoK_eq, ← pipeS3_eq] at hdfs
  obtain ⟨htwoK, hfr3, hout3, hdep3, htin3, htout3, hqPos3, hinvTin3⟩ := hdfs
  have hK_le : E.K ≤ inst.n := inst.markedCount_root_le_n
  have hL3 : InputLoaded inst (pipeS3 inst) := inputLoaded_of_mem_eq hL2 fun a ha ↦
    hout3 a ⟨Or.inl (by rw [depthBase_eq]; omega), Or.inl (by rw [invTinBase_eq]; omega)⟩
  have hpow := computePow2Prog_spec (pipeTwoK inst) (pipeS3 inst)
  dsimp only at hpow; rw [← pipePh_eq, ← pipeS4_eq] at hpow
  obtain ⟨hs4_eq, hP_pow, hP_ge, hP_le, hclog⟩ := hpow
  have hP_le_4n : 2 ^ (pipePh inst).2 ≤ 4 * inst.n + 1 := by
    dsimp only [E] at hK_le; omega
  have h2K_le : 2 * E.K ≤ 2 ^ (pipePh inst).2 := by
    dsimp only [E] at hK_le ⊢; omega
  have hh_le : (pipePh inst).2 ≤ Nat.clog 2 (inst.n + 1) + 1 := by
    rw [hclog, htwoK]; exact clog_two_mul_le inst.toCompressedEulerTour.K inst.n hK_le
  have hL4 : InputLoaded inst (pipeS4 inst) := hs4_eq.symm ▸ hL3
  have hdep4 : ∀ u : Fin inst.m, (pipeS4 inst).mem (depthBase b inst.m + u.1) =
      inst.T.dist inst.root u :=
    fun u ↦ by rw [hs4_eq]; exact hdep3 u
  have hbs := bucketSortProg_spec inst hL4 hdep4
  dsimp only at hbs; rw [← pipeS5_eq] at hbs
  obtain ⟨hfr5, hout5, σ, hbu, hord5⟩ := hbs
  have hL5 : InputLoaded inst (pipeS5 inst) := inputLoaded_of_mem_eq hL4 fun a ha ↦
    hout5 a ⟨Or.inl (by rw [bucketHeadBase_eq]; omega), Or.inl (by rw [bucketNextBase_eq]; omega)⟩
  have htin5 : ∀ u : Fin inst.m, inst.isTopBool u = true →
      (pipeS5 inst).mem (tinBase b inst.m + u.1) = E.tin u :=
    fun u hu ↦ by
      rw [hout5 _ ⟨Or.inl (by rw [tinBase_eq, bucketHeadBase_eq]; omega),
        Or.inl (by rw [tinBase_eq, bucketNextBase_eq]; omega)⟩, hs4_eq]
      exact htin3 u hu
  have htout5 : ∀ u : Fin inst.m, inst.isTopBool u = true →
      (pipeS5 inst).mem (toutBase b inst.m + u.1) = E.tout u :=
    fun u hu ↦ by
      rw [hout5 _ ⟨Or.inl (by rw [toutBase_eq, bucketHeadBase_eq]; omega),
        Or.inl (by rw [toutBase_eq, bucketNextBase_eq]; omega)⟩, hs4_eq]
      exact htout3 u hu
  have hqPos5 : ∀ u : Fin inst.m, (pipeS5 inst).mem (qPosBase b inst.m + u.1) = E.qPos u :=
    fun u ↦ by
      rw [hout5 _ ⟨Or.inl (by rw [qPosBase_eq, bucketHeadBase_eq]; omega),
        Or.inl (by rw [qPosBase_eq, bucketNextBase_eq]; omega)⟩, hs4_eq]
      exact hqPos3 u
  have hinvTin5 : ∀ u : Fin inst.m, inst.isTopBool u = true →
      (pipeS5 inst).mem (invTinBase b inst.m inst.n + E.tin u) = u.1 := fun u hu ↦ by
    rw [hout5 _ ⟨Or.inr (by rw [invTinBase_eq, bucketHeadBase_eq]; omega),
      Or.inr (by rw [invTinBase_eq, ordBase_eq]; omega)⟩, hs4_eq]
    exact hinvTin3 u hu
  have hf6 := fillRangeProg_mem_eq (base := activeHeadBase b inst.m) (val := inst.n) (len := inst.m)
    (pipeS5 inst)
  dsimp only at hf6; rw [← pipeS6_eq] at hf6
  obtain ⟨hfr6, hset6, hout6⟩ := hf6
  have hf7 := fillRangeProg_mem_eq (base := activeTailBase b inst.m) (val := inst.n) (len := inst.m)
    (pipeS6 inst)
  dsimp only at hf7; rw [← pipeS7_eq] at hf7
  obtain ⟨hfr7, hset7, hout7⟩ := hf7
  have h75 : ∀ a, (a < activeHeadBase b inst.m ∨ activeTailBase b inst.m + inst.m ≤ a) →
      (pipeS7 inst).mem a = (pipeS5 inst).mem a := fun a ha ↦ by
    rw [activeHeadBase_eq, activeTailBase_eq] at ha
    rw [hout7 a (by rw [activeTailBase_eq]; omega), hout6 a (by rw [activeHeadBase_eq]; omega)]
  have hseg_disj : segSumBase b inst.m inst.n + 2 * 2 ^ (pipePh inst).2 ≤
        segMaxBase b inst.m inst.n ∨
      segMaxBase b inst.m inst.n + 2 * 2 ^ (pipePh inst).2 ≤ segSumBase b inst.m inst.n :=
    Or.inl (by rw [segSumBase_eq, segMaxBase_eq]; omega)
  have hseg_spec := segInitProg_spec (sumBase := segSumBase b inst.m inst.n)
    (maxBase := segMaxBase b inst.m inst.n) (h := (pipePh inst).2) hseg_disj (pipeS7 inst)
  dsimp only at hseg_spec
  rw [← hP_pow, ← pipeS8_eq] at hseg_spec
  obtain ⟨hfr8, hseg8, hout8⟩ := hseg_spec
  have h87 : ∀ a < segSumBase b inst.m inst.n, (pipeS8 inst).mem a = (pipeS7 inst).mem a :=
    fun a ha ↦ hout8 a (Or.inl ha) (Or.inl (by rw [segSumBase_eq] at ha; rw [segMaxBase_eq]; omega))
  refine ⟨hfr0, hL0, hfr1, hL1, hfr2, hL2, hisTop2, hfr3, htwoK, hs4_eq, hP_pow, hP_le_4n,
    h2K_le, hh_le, hL4, hdep4, hfr5, hfr6, hfr7, hfr8, ⟨σ, hbu, ?_⟩⟩
  refine ⟨hbu, h2K_le, hP_le_4n,
    inputLoaded_of_mem_eq hL5 fun a ha ↦
      (h87 a (by rw [segSumBase_eq]; omega)).trans
        (h75 a (Or.inl (by rw [activeHeadBase_eq]; omega))),
    fun i ↦ (h87 _ (by rw [ordBase_eq, segSumBase_eq]; omega)).trans
      ((h75 _ (Or.inr (by rw [activeTailBase_eq, ordBase_eq]; omega))).trans (hord5 i)),
    fun u hu ↦ (h87 _ (by rw [tinBase_eq, segSumBase_eq]; omega)).trans
      ((h75 _ (Or.inl (by rw [tinBase_eq, activeHeadBase_eq]; omega))).trans (htin5 u hu)),
    fun u hu ↦ (h87 _ (by rw [toutBase_eq, segSumBase_eq]; omega)).trans
      ((h75 _ (Or.inl (by rw [toutBase_eq, activeHeadBase_eq]; omega))).trans (htout5 u hu)),
    fun u ↦ (h87 _ (by rw [qPosBase_eq, segSumBase_eq]; omega)).trans
      ((h75 _ (Or.inl (by rw [qPosBase_eq, activeHeadBase_eq]; omega))).trans (hqPos5 u)),
    fun u hu ↦ by
      have htu : E.tin u < 2 * inst.n := by
        have := E.tin_lt_tout u hu; have := E.tout_lt u hu; omega
      dsimp only [E] at htu
      exact (h87 _ (by rw [invTinBase_eq, segSumBase_eq]; omega)).trans
        ((h75 _ (Or.inr (by rw [activeTailBase_eq, invTinBase_eq]; omega))).trans (hinvTin5 u hu)),
    fun u ↦ (h87 _ (by rw [activeHeadBase_eq, segSumBase_eq]; omega)).trans
      ((hout7 _ (Or.inl (by rw [activeHeadBase_eq, activeTailBase_eq]; omega))).trans
        (hset6 u.1 u.2)),
    fun u ↦ (h87 _ (by rw [activeTailBase_eq, segSumBase_eq]; omega)).trans (hset7 u.1 u.2),
    hseg8⟩

private theorem rdvMatchingProg_eval (inst : BoundedLeafInstance) :
    (Memory.spec 0).clientResult (pipeS0 inst) (rdvMatchingProg ()) = pipeOutCnt inst ∧
    (Memory.spec 0).clientState (pipeS0 inst) (rdvMatchingProg ()) =
      ⟨Function.update (pipeS9 inst).mem
        (outCountAt (scratchBase inst.m inst.n inst.L) inst.m inst.n) (pipeOutCnt inst),
        (pipeS9 inst).frontier⟩ := by
  have pf := rdvPipelineFacts inst
  unfold rdvMatchingProg
  rw [clientResult_bind_read, pf.hL0.1, clientResult_bind_read, pf.hL0.2.1,
    clientResult_bind_read, pf.hL0.2.2.1,
    clientState_bind_read, pf.hL0.1, clientState_bind_read, pf.hL0.2.1,
    clientState_bind_read, pf.hL0.2.2.1,
    clientResult_bind, clientState_bind, clientResult_allocDirty, clientState_allocDirty,
    pf.hfr0, ← pipeS1_eq,
    clientResult_bind, clientState_bind, ← pipeS2_eq,
    clientResult_bind, clientState_bind, ← pipeTwoK_eq, ← pipeS3_eq,
    clientResult_bind, clientState_bind, ← pipePh_eq, ← pipeS4_eq,
    clientResult_bind, clientState_bind, ← pipeS5_eq,
    clientResult_bind, clientState_bind, ← pipeS6_eq,
    clientResult_bind, clientState_bind, ← pipeS7_eq,
    clientResult_bind, clientState_bind, ← pipeS8_eq,
    clientResult_bind, clientState_bind, ← pipeOutCnt_eq, ← pipeS9_eq,
    clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
  exact ⟨rfl, rfl⟩

/-! ## Top-level public certificates (`rdvMatchingProg_spec`, `_realizes`, `_validHistory`,
  `_cost`) -/

theorem rdvMatchingProg_spec (inst : BoundedLeafInstance) :
    let s₀ := Memory.State.init (encodeBoundedLeafInput inst)
    let res := (Memory.spec 0).clientResult s₀ (rdvMatchingProg ())
    let sEnd := (Memory.spec 0).clientState s₀ (rdvMatchingProg ())
    ∃ σ : Fin inst.n ≃ Fin inst.n,
      inst.rep.IsBottomUpOrder σ ∧
      res = (greedyMatching inst.G σ).edgeSet.ncard ∧
      sEnd.mem (outCountAddr inst.m inst.n inst.L) = res ∧
      readMatchingEdgeSet inst.m inst.n inst.L sEnd.mem = (greedyMatching inst.G σ).edgeSet := by
  dsimp only; rw [← pipeS0_eq]
  have pf := rdvPipelineFacts inst
  obtain ⟨σ, hbu, hpre⟩ := pf.hsigma
  have hPh_pair : pipePh inst = (2 ^ (pipePh inst).2, (pipePh inst).2) :=
    Prod.ext pf.hP_pow rfl
  have hg_spec := greedyPhaseProg_spec inst hpre
  dsimp only at hg_spec
  rw [← hPh_pair, ← pipeOutCnt_eq, ← pipeS9_eq] at hg_spec
  obtain ⟨houtCnt_eq, _, _, pairs, hp_len, _, hp_fin, hp_mem⟩ := hg_spec
  obtain ⟨hres_eq, hst_eq⟩ := rdvMatchingProg_eval inst
  have houtCnt_card : pipeOutCnt inst = (greedyMatching inst.G σ).edgeSet.ncard := by
    rw [houtCnt_eq, ncard_edgeSet_greedyMatching,
      delayedGreedyPairsOn_eq_greedyPairsOn _ _ (List.pairwise_lt_finRange inst.n)]
  refine ⟨σ, hbu, hres_eq.trans houtCnt_card, ?_, ?_⟩
  · rw [hres_eq, hst_eq]; exact Function.update_self _ _ _
  · rw [hst_eq]
    refine readMatchingEdgeSet_eq_greedyMatching (Function.update_self _ _ _) pairs hp_len hp_fin
      fun k hk ↦ ?_
    have hne1 : outPairsBase inst.m inst.n inst.L + 2 * k ≠
        outCountAt (scratchBase inst.m inst.n inst.L) inst.m inst.n := by
      rw [outPairsBase_eq, outCountAt_eq]; omega
    have hne2 : outPairsBase inst.m inst.n inst.L + (2 * k + 1) ≠
        outCountAt (scratchBase inst.m inst.n inst.L) inst.m inst.n := by
      rw [outPairsBase_eq, outCountAt_eq]; omega
    exact ⟨(Function.update_of_ne hne1 _ _).trans (hp_mem k hk).1,
      (Function.update_of_ne hne2 _ _).trans (hp_mem k hk).2⟩

private theorem validHistory_rdvMatchingProg_tail (inst : BoundedLeafInstance) {w : ℕ}
    (hw : Fits w (rdvWorkspace inst.m inst.n inst.L)) (pf : RdvPipelineFacts inst)
    (hwf5 : Memory.WellFormed w (pipeS5 inst))
    (hfr5' : rdvWorkspace inst.m inst.n inst.L ≤ (pipeS5 inst).frontier) :
    let base := scratchBase inst.m inst.n inst.L
    (Memory.spec w).ValidHistory (pipeS5 inst)
      ((Memory.spec w).clientHistory (pipeS5 inst) (do
        fillRangeProg ((activeHeadBase base inst.m, inst.n), inst.m)
        fillRangeProg ((activeTailBase base inst.m, inst.n), inst.m)
        segInitProg ((segSumBase base inst.m inst.n, segMaxBase base inst.m inst.n),
          (pipePh inst).1)
        let outCnt ← greedyPhaseProg (((base, inst.m), inst.n), pipePh inst)
        Memory.write (outCountAt base inst.m inst.n) outCnt
        pure outCnt)) := by
  dsimp only
  set b := scratchBase inst.m inst.n inst.L
  obtain ⟨σ, _, hpre⟩ := pf.hsigma
  have hPh_pair : pipePh inst = (2 ^ (pipePh inst).2, (pipePh inst).2) :=
    Prod.ext pf.hP_pow rfl
  have hg_spec := greedyPhaseProg_spec inst hpre
  rw [← hPh_pair] at hg_spec
  have hfr9 : (pipeS9 inst).frontier = (pipeS8 inst).frontier := by
    rw [pipeS9_eq]; exact hg_spec.2.1
  have hv5 := validHistory_fillRangeProg (F := rdvWorkspace inst.m inst.n inst.L) ⟨hwf5, hfr5'⟩
    (base := activeHeadBase b inst.m) (val := inst.n) (len := inst.m)
    (by dsimp only [b]; rw [activeHeadBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
    (hw.of_le (by rw [rdvWorkspace_eq]; omega))
  have hwf6 : Memory.WellFormed w (pipeS6 inst) := by
    have h := wellFormed_clientState hwf5 hv5
    rwa [clientState_width, ← pipeS6_eq] at h
  have hfr6' : rdvWorkspace inst.m inst.n inst.L ≤ (pipeS6 inst).frontier := by
    rw [pf.hfr6]; exact hfr5'
  refine validHistory_bind_step hv5 ?_
  rw [clientState_width, ← pipeS6_eq]
  have hv6 := validHistory_fillRangeProg (F := rdvWorkspace inst.m inst.n inst.L) ⟨hwf6, hfr6'⟩
    (base := activeTailBase b inst.m) (val := inst.n) (len := inst.m)
    (by dsimp only [b]; rw [activeTailBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
    (hw.of_le (by rw [rdvWorkspace_eq]; omega))
  have hwf7 : Memory.WellFormed w (pipeS7 inst) := by
    have h := wellFormed_clientState hwf6 hv6
    rwa [clientState_width, ← pipeS7_eq] at h
  have hfr7' : rdvWorkspace inst.m inst.n inst.L ≤ (pipeS7 inst).frontier := by
    rw [pf.hfr7]; exact hfr6'
  refine validHistory_bind_step hv6 ?_
  rw [clientState_width, ← pipeS7_eq]
  have hv7 : (Memory.spec w).ValidHistory (pipeS7 inst)
      ((Memory.spec w).clientHistory (pipeS7 inst)
        (segInitProg ((segSumBase b inst.m inst.n, segMaxBase b inst.m inst.n),
          (pipePh inst).1))) := by
    rw [pf.hP_pow]
    have hP4 := pf.hP_le_4n
    exact validHistory_segInitProg (F := rdvWorkspace inst.m inst.n inst.L)
      (sumBase := segSumBase b inst.m inst.n) (maxBase := segMaxBase b inst.m inst.n)
      (h := (pipePh inst).2) ⟨hwf7, hfr7'⟩
      (by dsimp only [b]; rw [segSumBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
      (by dsimp only [b]; rw [segMaxBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega)
  have hwf8 : Memory.WellFormed w (pipeS8 inst) := by
    have h := wellFormed_clientState hwf7 hv7
    rwa [clientState_width, ← pipeS8_eq] at h
  have hfr8' : rdvWorkspace inst.m inst.n inst.L ≤ (pipeS8 inst).frontier := by
    rw [pf.hfr8]; exact hfr7'
  refine validHistory_bind_step hv7 ?_
  rw [clientState_width, ← pipeS8_eq]
  have hv8 : (Memory.spec w).ValidHistory (pipeS8 inst)
      ((Memory.spec w).clientHistory (pipeS8 inst)
        (greedyPhaseProg (((b, inst.m), inst.n), pipePh inst))) := by
    rw [hPh_pair]
    exact validHistory_greedyPhaseProg inst ⟨hwf8, hfr8'⟩ hpre
  have hfr9' : rdvWorkspace inst.m inst.n inst.L ≤ (pipeS9 inst).frontier := by
    rw [hfr9]; exact hfr8'
  refine validHistory_bind_step hv8 ?_
  rw [clientResult_width, clientState_width, ← pipeOutCnt_eq, ← pipeS9_eq]
  have hcnt_le : pipeOutCnt inst ≤ inst.n := by
    classical
    rw [pipeOutCnt_eq, hg_spec.1, delayedGreedyPairsOn_eq_fold_fst]
    have hfold : ∀ (acc : Finset (Fin inst.n × Fin inst.n) × Finset (Fin inst.n))
        (l : List (Fin inst.n)),
        (delayedGreedyFold (inst.G.comap σ) acc l).1.card ≤ acc.1.card + l.length := by
      intro acc l
      induction l generalizing acc with
      | nil => simp [delayedGreedyFold_nil]
      | cons v rest ih =>
        rw [delayedGreedyFold_cons]
        refine le_trans (ih _) ?_
        set s := acc.2.filter (fun u ↦ (inst.G.comap σ).Adj u v)
        by_cases hne : s.Nonempty
        · rw [delayedGreedyStep_of_nonempty (fun _ ↦ Finset.mem_filter) hne]
          have := Finset.card_insert_le (s.min' hne, v) acc.1
          dsimp only [s] at this
          simp only [List.length_cons]; omega
        · rw [delayedGreedyStep_of_empty fun u hu hadj ↦
            hne ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩]
          simp only [List.length_cons]; omega
    have := hfold (∅, ∅) (List.finRange inst.n)
    simp only [Finset.card_empty, List.length_finRange, Nat.zero_add] at this
    exact this
  exact validHistory_write_bind
    (by dsimp only [b]; rw [outCountAt_eq, scratchBase_eq]; rw [rdvWorkspace_eq] at hfr9'; omega)
    (hw.of_le (by rw [rdvWorkspace_eq]; omega)) (validHistory_pure _ _ _)

theorem validHistory_rdvMatchingProg (inst : BoundedLeafInstance) {w : ℕ}
    (hw : Fits w (rdvWorkspace inst.m inst.n inst.L)) :
    let s₀ := Memory.State.init (encodeBoundedLeafInput inst)
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (rdvMatchingProg ())) := by
  dsimp only; rw [← pipeS0_eq]
  have pf := rdvPipelineFacts inst
  have hwf0 : Memory.WellFormed w (pipeS0 inst) := by
    rw [pipeS0_eq]
    exact Memory.wellFormed_init (inputFits_encodeBoundedLeafInput inst hw)
      (hw.of_le (by rw [length_encodeBoundedLeafInput, inputLen_eq, rdvWorkspace_eq]; omega))
  unfold rdvMatchingProg
  refine validHistory_read_bind (by rw [pf.hfr0, inMAddr_eq, scratchBase_eq]; omega) ?_
  rw [pf.hL0.1]
  refine validHistory_read_bind (by rw [pf.hfr0, inRootAddr_eq, scratchBase_eq]; omega) ?_
  rw [pf.hL0.2.1]
  refine validHistory_read_bind (by rw [pf.hfr0, inNAddr_eq, scratchBase_eq]; omega) ?_
  rw [pf.hL0.2.2.1]
  refine validHistory_allocDirty_bind (by rw [pf.hfr0, scratchBase_add_scratchSize]; exact hw) ?_
  rw [pf.hfr0, ← pipeS1_eq]
  have hwf1 : Memory.WellFormed w (pipeS1 inst) :=
    ⟨pf.hfr1.symm ▸ hw, by rw [pipeS1_eq]; exact hwf0.mem_fits⟩
  have hv1 := validHistory_markTopProg inst ⟨hwf1, pf.hfr1.ge⟩ pf.hL1
  have hwf2 : Memory.WellFormed w (pipeS2 inst) := by
    have h := wellFormed_clientState hwf1 hv1
    rwa [clientState_width, ← pipeS2_eq] at h
  have hfr2' : rdvWorkspace inst.m inst.n inst.L ≤ (pipeS2 inst).frontier := by
    rw [pf.hfr2, pf.hfr1]
  refine validHistory_bind_step hv1 ?_
  rw [clientState_width, ← pipeS2_eq]
  have hv2 := validHistory_dfsProg inst ⟨hwf2, hfr2'⟩ pf.hL2 pf.hisTop2
  have hwf3 : Memory.WellFormed w (pipeS3 inst) := by
    have h := wellFormed_clientState hwf2 hv2
    rwa [clientState_width, ← pipeS3_eq] at h
  have hfr3' : rdvWorkspace inst.m inst.n inst.L ≤ (pipeS3 inst).frontier := by
    rw [pf.hfr3]; exact hfr2'
  refine validHistory_bind_step hv2 ?_
  rw [clientResult_width, clientState_width, ← pipeTwoK_eq, ← pipeS3_eq]
  have hv3 : (Memory.spec w).ValidHistory (pipeS3 inst)
      ((Memory.spec w).clientHistory (pipeS3 inst) (computePow2Prog (pipeTwoK inst))) :=
    validHistory_computePow2Prog (by rw [rdvWorkspace_eq] at hfr3'; omega)
  have hwf4 : Memory.WellFormed w (pipeS4 inst) := pf.hs4_eq.symm ▸ hwf3
  have hfr4' : rdvWorkspace inst.m inst.n inst.L ≤ (pipeS4 inst).frontier := pf.hs4_eq.symm ▸ hfr3'
  refine validHistory_bind_step hv3 ?_
  rw [clientResult_width, clientState_width, ← pipePh_eq, ← pipeS4_eq]
  have hv4 := validHistory_bucketSortProg inst ⟨hwf4, hfr4'⟩ pf.hL4 pf.hdep4
  have hwf5 : Memory.WellFormed w (pipeS5 inst) := by
    have h := wellFormed_clientState hwf4 hv4
    rwa [clientState_width, ← pipeS5_eq] at h
  have hfr5' : rdvWorkspace inst.m inst.n inst.L ≤ (pipeS5 inst).frontier := by
    rw [pf.hfr5]; exact hfr4'
  refine validHistory_bind_step hv4 ?_
  rw [clientState_width, ← pipeS5_eq]
  exact validHistory_rdvMatchingProg_tail inst hw pf hwf5 hfr5'

theorem memoryCost_rdvMatchingProg_le (inst : BoundedLeafInstance) :
    memoryCost (rdvMatchingProg ()) (Memory.State.init (encodeBoundedLeafInput inst)) ≤
      57 * (inst.m + (inst.Δ + 1) * inst.n * (Nat.clog 2 (inst.n + 1) + 1) + 1) := by
  rw [← pipeS0_eq]
  have hm := inst.hm
  have pf := rdvPipelineFacts inst
  obtain ⟨σ, _, hpre⟩ := pf.hsigma
  have hPh_pair : pipePh inst = (2 ^ (pipePh inst).2, (pipePh inst).2) :=
    Prod.ext pf.hP_pow rfl
  have hraw : memoryCost (rdvMatchingProg ()) (pipeS0 inst) ≤
      37 * inst.m + 45 * inst.n + 17 +
        (6 * inst.L + 12 * inst.n) * (Nat.clog 2 (inst.n + 1) + 1) + 6 * inst.L := by
    unfold rdvMatchingProg
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, pf.hL0.1,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, pf.hL0.2.1,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, pf.hL0.2.2.1,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty,
      pf.hfr0, ← pipeS1_eq,
      memoryCost_bind', ← pipeS2_eq,
      memoryCost_bind', ← pipeTwoK_eq, ← pipeS3_eq,
      memoryCost_bind', ← pipePh_eq, ← pipeS4_eq,
      memoryCost_bind', ← pipeS5_eq,
      memoryCost_bind', ← pipeS6_eq,
      memoryCost_bind', ← pipeS7_eq,
      memoryCost_bind', ← pipeS8_eq,
      memoryCost_bind', ← pipeOutCnt_eq, ← pipeS9_eq,
      memoryCost_bind', memoryCost_write, memoryCost_pure]
    have hc1 := memoryCost_markTopProg_le (scratchBase inst.m inst.n inst.L) inst.m inst.n
      (pipeS1 inst)
    have hc2 := memoryCost_dfsProg_le
      ((scratchBase inst.m inst.n inst.L, inst.m), (inst.root.1, inst.n)) (pipeS2 inst)
    dsimp only at hc2
    have hc3 := memoryCost_computePow2Prog_le (pipeTwoK inst) (pipeS3 inst)
    have h2k : pipeTwoK inst ≤ 2 * inst.n := by
      rw [pf.htwoK]; have hK : inst.toCompressedEulerTour.K ≤ inst.n := inst.markedCount_root_le_n
      omega
    have hc4 := memoryCost_bucketSortProg_le (scratchBase inst.m inst.n inst.L) inst.m inst.n
      (pipeS4 inst)
    have hc5 := memoryCost_fillRangeProg_le
      ((activeHeadBase (scratchBase inst.m inst.n inst.L) inst.m, inst.n), inst.m) (pipeS5 inst)
    have hc6 := memoryCost_fillRangeProg_le
      ((activeTailBase (scratchBase inst.m inst.n inst.L) inst.m, inst.n), inst.m) (pipeS6 inst)
    have hc7 := memoryCost_segInitProg_le
      (segSumBase (scratchBase inst.m inst.n inst.L) inst.m inst.n)
      (segMaxBase (scratchBase inst.m inst.n inst.L) inst.m inst.n)
      (pipePh inst).1 (pipeS7 inst)
    have hc8 : memoryCost
        (greedyPhaseProg (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), pipePh inst))
        (pipeS8 inst) ≤ inst.L * (6 * (pipePh inst).2 + 6) + inst.n * (12 * (pipePh inst).2 + 17)
      := by
      rw [hPh_pair]; exact memoryCost_greedyPhaseProg_le inst hpre
    have hP4 := pf.hP_le_4n; have hPpow := pf.hP_pow
    have hc7' : memoryCost (segInitProg
        ((segSumBase (scratchBase inst.m inst.n inst.L) inst.m inst.n,
          segMaxBase (scratchBase inst.m inst.n inst.L) inst.m inst.n), (pipePh inst).1))
        (pipeS7 inst) ≤ 16 * inst.n + 4 := by omega
    have hmul : (6 * inst.L + 12 * inst.n) * (pipePh inst).2 ≤
        (6 * inst.L + 12 * inst.n) * (Nat.clog 2 (inst.n + 1) + 1) :=
      Nat.mul_le_mul_left _ pf.hh_le
    have hc8' : inst.L * (6 * (pipePh inst).2 + 6) + inst.n * (12 * (pipePh inst).2 + 17) =
        (6 * inst.L + 12 * inst.n) * (pipePh inst).2 + 6 * inst.L + 17 * inst.n := by ring
    omega
  have hL := inst.hL_le
  have hclog : 1 ≤ Nat.clog 2 (inst.n + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hLlog : inst.L * (Nat.clog 2 (inst.n + 1) + 1) ≤
      inst.Δ * inst.n * (Nat.clog 2 (inst.n + 1) + 1) := Nat.mul_le_mul_right _ hL
  have hL_le_Llog : inst.L ≤ inst.Δ * inst.n * (Nat.clog 2 (inst.n + 1) + 1) :=
    le_trans hL (Nat.le_mul_of_pos_right _ (by omega))
  have hn_le_nlog : inst.n ≤ inst.n * (Nat.clog 2 (inst.n + 1) + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hexp : (inst.Δ + 1) * inst.n * (Nat.clog 2 (inst.n + 1) + 1) =
      inst.Δ * inst.n * (Nat.clog 2 (inst.n + 1) + 1) +
        inst.n * (Nat.clog 2 (inst.n + 1) + 1) := by ring
  have hexp2 : (6 * inst.L + 12 * inst.n) * (Nat.clog 2 (inst.n + 1) + 1) =
      6 * (inst.L * (Nat.clog 2 (inst.n + 1) + 1)) +
        12 * (inst.n * (Nat.clog 2 (inst.n + 1) + 1)) := by ring
  omega

/-- Uniform `Basis.exact` realization of `rdvMatchingProg` with zero extra work. -/
theorem rdvMatchingProg_realizes :
    Realizes .exact rdvMatchingProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s ↦
        ∃ inst : BoundedLeafInstance,
          s = Memory.State.init (encodeBoundedLeafInput inst) ∧
          Fits w (rdvWorkspace inst.m inst.n inst.L))
      (fun _ _ ↦ 0) := by
  unfold rdvMatchingProg
  realize [markTopProg_realizes, dfsProg_realizes, computePow2Prog_realizes,
    bucketSortProg_realizes, fillRangeProg_realizes, segInitProg_realizes, greedyPhaseProg_realizes]
  all_goals
    obtain ⟨inst, rfl, hw⟩ := h
    have hm := inst.hm
    have pf := rdvPipelineFacts inst
    rw [← pipeS0_eq] at *
    try rw [pf.hL0.1] at *
    try rw [pf.hL0.2.1] at *
    try rw [pf.hL0.2.2.1] at *
    try rw [pf.hfr0] at *
    try rw [← pipeS1_eq] at *
    try rw [← pipeS2_eq] at *
    try rw [← pipeTwoK_eq] at *
    try rw [← pipeS3_eq] at *
    try rw [← pipePh_eq] at *
    try rw [← pipeS4_eq] at *
    try rw [← pipeS5_eq] at *
    try rw [← pipeS6_eq] at *
    try rw [← pipeS7_eq] at *
    try rw [← pipeS8_eq] at *
    first
    | omega
    | (rw [inTopBase_eq, scratchBase_eq]; omega)
    | (intro v hv; rw [pf.hL0.2.2.2.2.2.2.1 ⟨v, hv⟩]; exact (inst.rep.top ⟨v, hv⟩).2)
    | (rw [pf.hP_pow]; exact Nat.one_le_pow _ 2 (by decide))
    | (refine hw.of_le ?_
       rw [rdvWorkspace_eq]
       (try rw [pf.htwoK]); (try rw [pf.hP_pow])
       (try rw [inMAddr_eq]); (try rw [inRootAddr_eq]); (try rw [inNAddr_eq])
       (try rw [activeHeadBase_eq]); (try rw [activeTailBase_eq])
       (try rw [segSumBase_eq]); (try rw [segMaxBase_eq]); (try rw [scratchBase_eq])
       have hK : inst.toCompressedEulerTour.K ≤ inst.n := inst.markedCount_root_le_n
       have hP4 := pf.hP_le_4n
       omega)
    | exact ⟨inst, rfl, hw.of_le (by rw [invTinBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega),
        pf.hL2, pf.hisTop2⟩
    | exact ⟨inst, rfl, hw.of_le (by rw [ordBase_eq, scratchBase_eq, rdvWorkspace_eq]; omega),
        pf.hL4, pf.hdep4⟩
    | (obtain ⟨σ, _, hpre⟩ := pf.hsigma
       exact ⟨inst, σ, (pipePh inst).2, Prod.ext rfl (Prod.ext pf.hP_pow rfl),
         hw.of_le (by rw [outPairsAt_eq, scratchBase_eq, rdvWorkspace_eq]; omega), hpre⟩)

/-! ## Headline Machine-Level Theorems (Theorems 4 and 3, and `O(n log n)` RDV Corollary) -/

/-- **Theorem 4 (`main.tex:517-520`)**: There exists a single fixed, width-blind standard-basis
Word-RAM program `prog : Program .standard r` (`¬prog.ReadsWidth`) and universal constant `C` such
that for every `BoundedLeafInstance` `inst` (a rooted clique-tree `T` of size `m = |T|` where every
vertex subtree has at most `Δ` leaves) and every word width `w` accommodating the linear workspace
`rdvWorkspace m n L`, executing `prog` from `State.init (encodeBoundedLeafInput inst)` halts in
`O(|T| + Δ n log n)` steps and outputs the exact edge set and cardinality of `greedyMatching
  inst.G σ`
for a bottom-up enumeration `σ`. -/
theorem exists_boundedLeaf_greedy_wordRAM_program :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ (inst : BoundedLeafInstance) (w : ℕ),
        Fits w (rdvWorkspace inst.m inst.n inst.L) →
        ∃ (y : Data r) (steps : ℕ) (σ : Fin inst.n ≃ Fin inst.n),
          inst.rep.IsBottomUpOrder σ ∧
          Runs w prog (State.init (encodeBoundedLeafInput inst)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt (greedyMatching inst.G σ).edgeSet.ncard ∧
          y.mem (outCountAddr inst.m inst.n inst.L) = (greedyMatching inst.G σ).edgeSet.ncard ∧
          readMatchingEdgeSet inst.m inst.n inst.L y.mem = (greedyMatching inst.G σ).edgeSet ∧
          steps + 1 ≤
            C * (inst.m + (inst.Δ + 1) * inst.n * (Nat.clog 2 (inst.n + 1) + 1) + 1) := by
  obtain ⟨r, C₀, pc, prog, hnw, frontier, _, hrun⟩ :=
    Realizes.exists_standard_basis_init_program_state_from_words rdvMatchingProg_realizes (0 : Fin
      1)
  refine ⟨r, 58 * C₀ + 1, pc, prog, hnw, fun inst w hw ↦ ?_⟩
  set words := encodeBoundedLeafInput inst
  have hlen : words.length = inputLen inst.m inst.n inst.L := length_encodeBoundedLeafInput inst
  have hfit_len : Fits w (words.length + 1) :=
    hw.of_le (by rw [hlen, inputLen_eq, rdvWorkspace_eq]; omega)
  have hinfits : InputFits w words := inputFits_encodeBoundedLeafInput inst hw
  have hvh := validHistory_rdvMatchingProg inst hw
  obtain ⟨y, steps, hruns, hhalt, hmem_eq, _, hsteps⟩ :=
    hrun w () words (fun j ↦ Fin.elim0 j) (Nat.zero_le _) hfit_len hinfits ⟨inst, rfl, hw⟩ hvh
  obtain ⟨σ, hbu, hres_eq, hcnt_eq, hedge_eq⟩ := rdvMatchingProg_spec inst
  have hcost := memoryCost_rdvMatchingProg_le inst
  have hmem_raw : y.mem = ((Memory.spec 0).clientState (Memory.State.init words)
      (rdvMatchingProg ())).mem := by
    have h1 := congrArg Memory.State.mem hmem_eq
    rwa [clientState_width] at h1
  refine ⟨y, steps, σ, hbu, hruns, ?_, ?_, ?_, ?_⟩
  · have hval : WordEncoding.encode
        ((Memory.spec w).clientResult (Memory.State.init words) (rdvMatchingProg ())) 0 =
        (greedyMatching inst.G σ).edgeSet.ncard := by
      rw [clientResult_width, hres_eq]; rfl
    rwa [hval] at hhalt
  · rw [hmem_raw, hcnt_eq, hres_eq]
  · rw [hmem_raw]; exact hedge_eq
  · have hpos : 1 ≤ inst.m + (inst.Δ + 1) * inst.n * (Nat.clog 2 (inst.n + 1) + 1) + 1 :=
      Nat.succ_le_succ (Nat.zero_le _)
    have hbound : memoryCost (rdvMatchingProg ()) (Memory.State.init words) + 0 + 1 ≤
        58 * (inst.m + (inst.Δ + 1) * inst.n * (Nat.clog 2 (inst.n + 1) + 1) + 1) := by
      dsimp only [words]; omega
    have hmul : C₀ * (memoryCost (rdvMatchingProg ()) (Memory.State.init words) + 0 + 1) ≤
        C₀ * (58 * (inst.m + (inst.Δ + 1) * inst.n * (Nat.clog 2 (inst.n + 1) + 1) + 1)) :=
      Nat.mul_le_mul_left C₀ hbound
    nlinarith

/-- **Theorem 3 (`thm:RDVmain`, `main.tex:393-396`)**: There exists a single fixed, width-blind
standard-basis Word-RAM program `prog : Program .standard r` (`¬prog.ReadsWidth`) and universal
constant `C` such that for every graph `G` on `Fin n` with an RDV representation `R` on a rooted
tree `T` of size `m = |T| ≥ 1`, there is a linear-size CSR encoding `inst` of `R` (`inst.L ≤ n`) on
which executing `prog` at any word width `w` with `Fits w (rdvWorkspace m n inst.L)` halts in
`O(|T| + n log n)` steps and outputs the exact edge set and cardinality of a genuine maximum
matching (`M.IsMaximumMatching`) of `G`. -/
theorem exists_rdv_maxMatching_wordRAM_program :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ {n m : ℕ} (_ : 1 ≤ m) {G : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)} {root : Fin m}
        (R : RDVRep G T root),
        ∃ inst : BoundedLeafInstance,
          inst.m = m ∧ inst.n = n ∧ inst.Δ = 1 ∧ inst.L ≤ n ∧
          HEq inst.G G ∧ HEq inst.rep R.toBoundedLeaf ∧
          ∀ w : ℕ, Fits w (rdvWorkspace inst.m inst.n inst.L) →
            ∃ (y : Data r) (steps : ℕ) (M : inst.G.Subgraph),
              M.IsMaximumMatching ∧
              Runs w prog (State.init (encodeBoundedLeafInput inst)) ⟨pc, y⟩ steps ∧
              step w prog ⟨pc, y⟩ = .halt M.edgeSet.ncard ∧
              y.mem (outCountAddr inst.m inst.n inst.L) = M.edgeSet.ncard ∧
              readMatchingEdgeSet inst.m inst.n inst.L y.mem = M.edgeSet ∧
              steps + 1 ≤ C * (m + n * (Nat.clog 2 (n + 1) + 1) + 1) := by
  obtain ⟨r, C, pc, prog, hnw, hrun⟩ := exists_boundedLeaf_greedy_wordRAM_program
  refine ⟨r, 2 * C, pc, prog, hnw, fun {n m} hm {G T root} R ↦ ?_⟩
  obtain ⟨inst, hm', hn', hΔ', hL', hT', hroot', hG', hrep'⟩ := exists_rdvInstance_of_rep hm R
  refine ⟨inst, hm', hn', hΔ', hL', hG', hrep', fun w hw ↦ ?_⟩
  obtain ⟨y, steps, σ, hbu, hruns, hhalt, hcnt, hedge, hsteps⟩ := hrun inst w hw
  have hmax : (greedyMatching inst.G σ).IsMaximumMatching := by
    cases inst with
    | mk m₀ hm₀ T₀ root₀ n₀ G₀ Δ₀ rep₀ cS cS0 cSm cSl cL cLn mcS L₀ hL₀ lS lS0 lSm lSl lL mlS =>
      dsimp only at hm' hn' hΔ' hT' hroot' hG' hrep'
      subst hm' hn' hΔ'
      cases hT'; cases hroot'; cases hG'; cases hrep'
      rw [R.toBoundedLeaf_toRootedCliqueTreeRep] at hbu
      exact rdv_greedyMatching_isMaximumMatching R σ hbu
  refine ⟨y, steps, greedyMatching inst.G σ, hmax, hruns, hhalt, hcnt, hedge, ?_⟩
  rw [hm', hn', hΔ'] at hsteps
  nlinarith

/-- **Linear-size RDV Corollary (`main.tex:131-134, 407-410`)**: Combining Theorem 3 with the
linear-size RDV representation theorem (`IsRDVGraph.exists_linear_rdvRep`), the same fixed
width-blind standard-basis Word-RAM program computes a maximum matching of any finite RDV graph `G`
on `n` vertices in `O(n log n)` steps (sublinear in `|E(G)|` whenever `|E(G)| = ω(n log n)`). -/
theorem exists_rdv_maxMatching_wordRAM_nlogn :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, IsRDVGraph G →
        ∃ inst : BoundedLeafInstance,
          inst.n = n ∧ inst.m ≤ n + 1 ∧ inst.Δ = 1 ∧ inst.L ≤ n ∧ HEq inst.G G ∧
          ∀ w : ℕ, Fits w (rdvWorkspace inst.m inst.n inst.L) →
            ∃ (y : Data r) (steps : ℕ) (M : inst.G.Subgraph),
              M.IsMaximumMatching ∧
              Runs w prog (State.init (encodeBoundedLeafInput inst)) ⟨pc, y⟩ steps ∧
              step w prog ⟨pc, y⟩ = .halt M.edgeSet.ncard ∧
              y.mem (outCountAddr inst.m inst.n inst.L) = M.edgeSet.ncard ∧
              readMatchingEdgeSet inst.m inst.n inst.L y.mem = M.edgeSet ∧
              steps + 1 ≤ C * (n * (Nat.clog 2 (n + 1) + 1) + 1) := by
  obtain ⟨r, C, pc, prog, hnw, hrun⟩ := exists_rdv_maxMatching_wordRAM_program
  refine ⟨r, 3 * C, pc, prog, hnw, fun {n G} hG ↦ ?_⟩
  obtain ⟨m, T, root, hm1, hm_le, ⟨R⟩⟩ := hG.exists_linear_rdvRep
  simp only [Fintype.card_fin] at hm_le
  obtain ⟨inst, hm', hn', hΔ', hL', hG', _, hexec⟩ := hrun hm1 R
  refine ⟨inst, hn', hm' ▸ hm_le, hΔ', hL', hG', fun w hw ↦ ?_⟩
  obtain ⟨y, steps, M, hmax, hruns, hhalt, hcnt, hedge, hsteps⟩ := hexec w hw
  refine ⟨y, steps, M, hmax, hruns, hhalt, hcnt, hedge, ?_⟩
  have hclog : 1 ≤ Nat.clog 2 (n + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hsum : m + n * (Nat.clog 2 (n + 1) + 1) + 1 ≤
      3 * (n * (Nat.clog 2 (n + 1) + 1) + 1) := by nlinarith
  have hmul := Nat.mul_le_mul_left C hsum
  linarith

end Papers.arxiv_2406_03632

end
