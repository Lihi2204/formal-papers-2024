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
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Virtual-Tree `O(|M|)` Query Word-RAM Programs and Realization

Modular `Memory.Prog` programs and `Realizes .exact` compilation certificates for answering
`FLCA(M, f)` queries in `O(|M|)` Word-RAM instructions (uniform in `f ≥ 1` and `n`) on a
Bender–Farach-Colton preprocessed rooted tree (`PreprocessedTree`), given `M` in strictly
increasing DFS-preorder (`firstIdx`) order (`main.tex:390–419`).

All six query phases (`vtMarkStep`, `vtBuildStep`, `vtFlushStep`, `vtBottomUpStep`,
`vtTopDownStep`, `vtCleanStep`) operate strictly inside the pre-zeroed `11 * n + 2`-word scratch
region `[bScratch, wsEnd)`, and Phase 6 restores all `3 * n` indicator/counter/budget slots back
to `0` in `O(|M|)` time so `PreprocessedTree` is preserved across arbitrarily many queries.
-/

namespace Papers.arxiv_2411_11049.VtInternal

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec
open BfcInternal

public section

/-! ### Encoded Argument and Loop-State Structures -/

/-- Input arguments for the full `O(|M|)` virtual-tree FLCA query program. -/
structure VtQueryArgs where
  /-- Handle (header base address) of the preprocessed tree. -/
  handle : ℕ
  /-- Fault tolerance parameter `f ≥ 1`. -/
  f : ℕ
  /-- Base address of the sorted query vertex array `M`. -/
  qBase : ℕ
  /-- Number of query vertices `m = |M|`. -/
  m : ℕ

/-- Word-RAM encoding of `VtQueryArgs`. -/
word_enc_structure encVtQueryArgs : VtQueryArgs where
  handle : wordWords, f : wordWords, qBase : wordWords, m : wordWords

private local instance instWordEncodingVtQueryArgs : WordEncoding VtQueryArgs :=
  ⟨4, encVtQueryArgs⟩

/-- Arguments for Phase 1 marking query vertices in `bVtInM`. -/
structure VtMarkArgs where
  /-- Base address of the sorted query vertex array `M`. -/
  qBase : ℕ
  /-- Base address of the `bVtInM` indicator array. -/
  bVtInM : ℕ

/-- Word-RAM encoding of `VtMarkArgs`. -/
word_enc_structure encVtMarkArgs : VtMarkArgs where
  qBase : wordWords, bVtInM : wordWords

private local instance instWordEncodingVtMarkArgs : WordEncoding VtMarkArgs :=
  ⟨2, encVtMarkArgs⟩

/-- Arguments for the Phase 2 monotone-stack virtual-tree builder. -/
structure VtBuildArgs where
  /-- Handle of the preprocessed tree for `O(1)` LCA queries. -/
  handle : ℕ
  /-- Base address of the sorted query vertex array `M`. -/
  qBase : ℕ
  /-- Number of query vertices `m = |M|`. -/
  m : ℕ
  /-- Base address of the precomputed vertex-depth array. -/
  bDepth : ℕ
  /-- Base address of the virtual-tree parent array. -/
  bVtPar : ℕ
  /-- Base address of the virtual-tree monotone stack array. -/
  bVtStk : ℕ
  /-- Base address of the virtual-tree postorder array. -/
  bVtPost : ℕ

/-- Word-RAM encoding of `VtBuildArgs`. -/
word_enc_structure encVtBuildArgs : VtBuildArgs where
  handle : wordWords, qBase : wordWords, m : wordWords, bDepth : wordWords,
  bVtPar : wordWords, bVtStk : wordWords, bVtPost : wordWords

private local instance instWordEncodingVtBuildArgs : WordEncoding VtBuildArgs :=
  ⟨7, encVtBuildArgs⟩

/-- Loop state carried across uniform monotone-stack build steps. -/
structure VtBuildState where
  /-- Index of the next query vertex to insert into the virtual tree. -/
  idx : ℕ
  /-- Current stack height (number of vertices on the right spine). -/
  top : ℕ
  /-- Number of virtual vertices emitted to `bVtPost` so far. -/
  pLen : ℕ
  /-- Phase flag (`0`: compute LCA with stack top; `1`: pop/finish). -/
  popping : ℕ
  /-- Cached LCA `w = lca(top, v)` for the current insertion. -/
  wv : ℕ
  /-- Cached depth of `wv`. -/
  dw : ℕ

/-- Word-RAM encoding of `VtBuildState`. -/
word_enc_structure encVtBuildState : VtBuildState where
  idx : wordWords, top : wordWords, pLen : wordWords,
  popping : wordWords, wv : wordWords, dw : wordWords

private local instance instWordEncodingVtBuildState : WordEncoding VtBuildState :=
  ⟨6, encVtBuildState⟩

/-- Arguments for Phase 3 flushing the remaining right spine onto `bVtPost`. -/
structure VtFlushArgs where
  /-- Base address of the virtual-tree parent array. -/
  bVtPar : ℕ
  /-- Base address of the virtual-tree monotone stack array. -/
  bVtStk : ℕ
  /-- Base address of the virtual-tree postorder array. -/
  bVtPost : ℕ

/-- Word-RAM encoding of `VtFlushArgs`. -/
word_enc_structure encVtFlushArgs : VtFlushArgs where
  bVtPar : wordWords, bVtStk : wordWords, bVtPost : wordWords

private local instance instWordEncodingVtFlushArgs : WordEncoding VtFlushArgs :=
  ⟨3, encVtFlushArgs⟩

/-- Arguments for Phase 4 bottom-up active virtual-child counting. -/
structure VtBottomUpArgs where
  /-- Base address of the virtual-tree parent array. -/
  bVtPar : ℕ
  /-- Base address of the virtual-tree postorder array. -/
  bVtPost : ℕ
  /-- Base address of the active-child count array. -/
  bVtActive : ℕ

/-- Word-RAM encoding of `VtBottomUpArgs`. -/
word_enc_structure encVtBottomUpArgs : VtBottomUpArgs where
  bVtPar : wordWords, bVtPost : wordWords, bVtActive : wordWords

private local instance instWordEncodingVtBottomUpArgs : WordEncoding VtBottomUpArgs :=
  ⟨3, encVtBottomUpArgs⟩

/-- Arguments for Phase 5 top-down budget propagation and output emission. -/
structure VtTopDownArgs where
  /-- Fault tolerance parameter `f ≥ 1`. -/
  f : ℕ
  /-- Total number of vertices in the virtual tree (`|V_M|`). -/
  totalV : ℕ
  /-- Base address of the `bVtInM` indicator array. -/
  bVtInM : ℕ
  /-- Base address of the active-child count array. -/
  bVtActive : ℕ
  /-- Base address of the propagated budget array. -/
  bVtPass : ℕ
  /-- Base address of the virtual-tree parent array. -/
  bVtPar : ℕ
  /-- Base address of the virtual-tree postorder array. -/
  bVtPost : ℕ
  /-- Base address of the length-prefixed output array. -/
  bVtOut : ℕ

/-- Word-RAM encoding of `VtTopDownArgs`. -/
word_enc_structure encVtTopDownArgs : VtTopDownArgs where
  f : wordWords, totalV : wordWords, bVtInM : wordWords, bVtActive : wordWords,
  bVtPass : wordWords, bVtPar : wordWords, bVtPost : wordWords, bVtOut : wordWords

private local instance instWordEncodingVtTopDownArgs : WordEncoding VtTopDownArgs :=
  ⟨8, encVtTopDownArgs⟩

/-- Arguments for Phase 6 resetting touched scratch slots back to `0`. -/
structure VtCleanArgs where
  /-- Base address of the `bVtInM` indicator array. -/
  bVtInM : ℕ
  /-- Base address of the active-child count array. -/
  bVtActive : ℕ
  /-- Base address of the propagated budget array. -/
  bVtPass : ℕ
  /-- Base address of the virtual-tree postorder array. -/
  bVtPost : ℕ

/-- Word-RAM encoding of `VtCleanArgs`. -/
word_enc_structure encVtCleanArgs : VtCleanArgs where
  bVtInM : wordWords, bVtActive : wordWords, bVtPass : wordWords, bVtPost : wordWords

private local instance instWordEncodingVtCleanArgs : WordEncoding VtCleanArgs :=
  ⟨4, encVtCleanArgs⟩

/-- Arguments for the combined mark, virtual-tree build, and stack-flush driver. -/
structure VtBuildDriverArgs where
  /-- Handle of the preprocessed tree. -/
  handle : ℕ
  /-- Base address of the sorted query vertex array `M`. -/
  qBase : ℕ
  /-- Number of query vertices `m = |M|`. -/
  m : ℕ
  /-- Base address of the precomputed vertex-depth array. -/
  bDepth : ℕ
  /-- Base address of the `bVtInM` indicator array. -/
  bVtInM : ℕ
  /-- Base address of the virtual-tree parent array. -/
  bVtPar : ℕ
  /-- Base address of the virtual-tree monotone stack array. -/
  bVtStk : ℕ
  /-- Base address of the virtual-tree postorder array. -/
  bVtPost : ℕ

/-- Word-RAM encoding of `VtBuildDriverArgs`. -/
word_enc_structure encVtBuildDriverArgs : VtBuildDriverArgs where
  handle : wordWords, qBase : wordWords, m : wordWords, bDepth : wordWords,
  bVtInM : wordWords, bVtPar : wordWords, bVtStk : wordWords, bVtPost : wordWords

private local instance instWordEncodingVtBuildDriverArgs : WordEncoding VtBuildDriverArgs :=
  ⟨8, encVtBuildDriverArgs⟩

private local instance instWordEncodingNatPair : WordEncoding (ℕ × ℕ) :=
  ⟨2, NatPairEnc⟩

private local instance instWordEncodingLcaQueryArgs : WordEncoding LcaQueryArgs :=
  ⟨3, encLcaQueryArgs⟩

private lemma memoryCost_bind_eq {α β : Type} (p : Memory.Prog α) (f : α → Memory.Prog β)
    (s : Memory.State) :
    memoryCost (p >>= f) s = memoryCost p s +
      memoryCost (f ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p) :=
  memoryCost_bind p f s

private lemma clientState_bind_read {β : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog β) :
    (Memory.spec 0).clientState s (Memory.read addr >>= f) =
      (Memory.spec 0).clientState s (f (s.mem addr)) := by
  rw [clientState_bind (D := Memory.spec 0), clientState_read, clientResult_read]

private lemma clientState_bind_write {β : Type} (s : Memory.State) (addr val : ℕ)
    (f : Unit → Memory.Prog β) :
    (Memory.spec 0).clientState s (Memory.write addr val >>= f) =
      (Memory.spec 0).clientState ⟨Function.update s.mem addr val, s.frontier⟩ (f ()) := by
  rw [clientState_bind (D := Memory.spec 0), clientState_write]

private lemma clientResult_bind_read {β : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog β) :
    (Memory.spec 0).clientResult s (Memory.read addr >>= f) =
      (Memory.spec 0).clientResult s (f (s.mem addr)) := by
  rw [clientResult_bind (D := Memory.spec 0), clientState_read, clientResult_read]

private lemma clientResult_bind_write {β : Type} (s : Memory.State) (addr val : ℕ)
    (f : Unit → Memory.Prog β) :
    (Memory.spec 0).clientResult s (Memory.write addr val >>= f) =
      (Memory.spec 0).clientResult ⟨Function.update s.mem addr val, s.frontier⟩ (f ()) := by
  rw [clientResult_bind (D := Memory.spec 0), clientState_write]

private lemma validHistory_read_bind {β : Type} {w : ℕ} {s : Memory.State} {addr : ℕ}
    {f : ℕ → Memory.Prog β} (hfr : addr < s.frontier)
    (hf : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (f (s.mem addr)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.read addr >>= f)) := by
  rw [clientHistory_bind, validHistory_append]; refine ⟨⟨hfr, trivial⟩, ?_⟩
  rw [clientState_read, clientResult_read]; exact hf

private lemma validHistory_write_bind {β : Type} {w : ℕ} {s : Memory.State} {addr val : ℕ}
    {f : Unit → Memory.Prog β} (hfr : addr < s.frontier) (hval : Fits w val)
    (hf : (Memory.spec w).ValidHistory ⟨Function.update s.mem addr val, s.frontier⟩
      ((Memory.spec w).clientHistory ⟨Function.update s.mem addr val, s.frontier⟩ (f ()))) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.write addr val >>= f)) := by
  rw [clientHistory_bind, validHistory_append]; refine ⟨⟨⟨hfr, hval⟩, trivial⟩, ?_⟩
  rw [clientState_write]; exact hf

private lemma validHistory_bind_step {α β : Type} {w : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {f : α → Memory.Prog β}
    (hp : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hf : (Memory.spec w).ValidHistory ((Memory.spec 0).clientState s p)
      ((Memory.spec w).clientHistory ((Memory.spec 0).clientState s p)
        (f ((Memory.spec 0).clientResult s p)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p >>= f)) := by
  refine (validHistory_bind w p f s).mpr ⟨hp, ?_⟩
  rw [clientState_width w, clientResult_width w]; exact hf

private lemma memCost_read_bind {β : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog β) :
    memoryCost (Memory.read addr >>= f) s = 1 + memoryCost (f (s.mem addr)) s := by
  rw [memoryCost_bind_eq, memoryCost_read, clientResult_read, clientState_read]

private lemma memCost_write_bind {β : Type} (s : Memory.State) (addr val : ℕ)
    (f : Unit → Memory.Prog β) :
    memoryCost (Memory.write addr val >>= f) s =
      1 + memoryCost (f ()) ⟨Function.update s.mem addr val, s.frontier⟩ := by
  rw [memoryCost_bind_eq, memoryCost_write, clientState_write]

private lemma memoryCost_read_bind_le {β : Type} {addr k : ℕ} {f : ℕ → Memory.Prog β}
    {s : Memory.State} (h : ∀ v s', memoryCost (f v) s' ≤ k) :
    memoryCost (Memory.read addr >>= f) s ≤ k + 1 := by
  rw [memCost_read_bind]; have := h (s.mem addr) s; omega

private lemma memoryCost_ite_le {α : Type} {P : Prop} [Decidable P] {p q : Memory.Prog α}
    {s : Memory.State} {k : ℕ} (hp : memoryCost p s ≤ k) (hq : memoryCost q s ≤ k) :
    memoryCost (if P then p else q) s ≤ k := by split_ifs <;> assumption

/-! ### Phase 1: Mark Query Vertices in `bVtInM` -/

/-- One Phase 1 marking step recording `M[x.2]` in the `bVtInM` indicator array. -/
@[expose] def vtMarkStep (x : VtMarkArgs × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (x.1.qBase + x.2)
  Memory.write (x.1.bVtInM + v) 1
  pure (x.2 + 1)

/-- Word-width safety predicate for `vtMarkStep`. -/
abbrev VtMarkStepSafe (w : ℕ) (x : VtMarkArgs × ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧ Fits w (x.1.qBase + x.2) ∧ Fits w (x.1.bVtInM + s.mem (x.1.qBase + x.2)) ∧
    Fits w (x.2 + 1)

theorem vtMarkStepSafe_mk {w : ℕ} {a : VtMarkArgs} {i v : ℕ} {s : Memory.State}
    (hv : s.mem (a.qBase + i) = v) (h1 : Fits w 1) (hq : Fits w (a.qBase + i))
    (hm : Fits w (a.bVtInM + v)) (hi : Fits w (i + 1)) : VtMarkStepSafe w (a, i) s := by
  dsimp only [VtMarkStepSafe]; rw [hv]; exact ⟨h1, hq, hm, hi⟩

theorem vtMarkStep_exec {w : ℕ} {a : VtMarkArgs} {i v : ℕ} {s : Memory.State}
    (hv : s.mem (a.qBase + i) = v) (hq_fr : a.qBase + i < s.frontier)
    (hm_fr : a.bVtInM + v < s.frontier) (h1 : Fits w 1) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtMarkStep (a, i))) ∧
    (Memory.spec 0).clientState s (vtMarkStep (a, i)) =
      ⟨Function.update s.mem (a.bVtInM + v) 1, s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (vtMarkStep (a, i)) = i + 1 ∧
    memoryCost (vtMarkStep (a, i)) s = 2 := by
  dsimp only [vtMarkStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hq_fr ?_; rw [hv]
    exact validHistory_write_bind hm_fr h1 (validHistory_pure w _ _)
  · rw [clientState_bind_read, hv, clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hv, clientResult_bind_write, clientResult_pure]
  · rw [memCost_read_bind, hv, memCost_write_bind, memoryCost_pure]

theorem vtMarkStep_realizes :
    Realizes .exact vtMarkStep (appendWords encVtMarkArgs wordWords) wordWords
      VtMarkStepSafe (fun _ _ ↦ 0) := by
  unfold vtMarkStep
  realize
  all_goals
    rcases h with ⟨h1, hq, hm, hi⟩
    assumption

/-! ### Phase 2: Monotone-Stack Virtual-Tree Builder (`3 * (m - 1)` Uniform Steps) -/

/-- Monotone-stack finish step: link top-of-stack to `wv` if distinct and push `v`. -/
@[expose] def vtFinishStep (x : VtBuildArgs × VtBuildState) : Memory.Prog VtBuildState := do
  let a := x.1
  let st := x.2
  let u ← Memory.read (a.bVtStk + (st.top - 1))
  let v ← Memory.read (a.qBase + st.idx)
  if u ≠ st.wv then
    Memory.write (a.bVtPar + u) st.wv
    Memory.write (a.bVtPost + st.pLen) u
    Memory.write (a.bVtStk + (st.top - 1)) st.wv
    Memory.write (a.bVtStk + st.top) v
    pure ⟨st.idx + 1, st.top + 1, st.pLen + 1, 0, 0, 0⟩
  else
    Memory.write (a.bVtStk + st.top) v
    pure ⟨st.idx + 1, st.top + 1, st.pLen, 0, 0, 0⟩

/-- Word-width safety predicate for `vtFinishStep`. -/
abbrev VtFinishStepSafe (w : ℕ) (x : VtBuildArgs × VtBuildState) (s : Memory.State) : Prop :=
  let a := x.1
  let st := x.2
  let u := s.mem (a.bVtStk + (st.top - 1))
  1 ≤ st.top ∧ Fits w 1 ∧ Fits w (a.bVtStk + st.top) ∧ Fits w (a.qBase + st.idx) ∧
    Fits w (a.bVtPar + u) ∧ Fits w (a.bVtPost + st.pLen) ∧
    Fits w (st.idx + 1) ∧ Fits w (st.top + 1) ∧ Fits w (st.pLen + 1)

theorem vtFinishStepSafe_mk {w : ℕ} {a : VtBuildArgs} {st : VtBuildState} {u : ℕ}
    {s : Memory.State} (hu : s.mem (a.bVtStk + (st.top - 1)) = u)
    (htop : 1 ≤ st.top) (h1 : Fits w 1) (hstk : Fits w (a.bVtStk + st.top))
    (hq : Fits w (a.qBase + st.idx)) (hpar : Fits w (a.bVtPar + u))
    (hpost : Fits w (a.bVtPost + st.pLen)) (hidx : Fits w (st.idx + 1))
    (htop1 : Fits w (st.top + 1)) (hpl : Fits w (st.pLen + 1)) :
    VtFinishStepSafe w (a, st) s := by
  dsimp only [VtFinishStepSafe]; rw [hu]
  exact ⟨htop, h1, hstk, hq, hpar, hpost, hidx, htop1, hpl⟩

theorem vtFinishStep_ne_exec {w : ℕ} {a : VtBuildArgs} {st : VtBuildState} {u v : ℕ}
    {s : Memory.State} (hu : s.mem (a.bVtStk + (st.top - 1)) = u)
    (hv : s.mem (a.qBase + st.idx) = v) (hne : u ≠ st.wv)
    (hstk1_fr : a.bVtStk + (st.top - 1) < s.frontier) (hq_fr : a.qBase + st.idx < s.frontier)
    (hpar_fr : a.bVtPar + u < s.frontier) (hpost_fr : a.bVtPost + st.pLen < s.frontier)
    (hstk2_fr : a.bVtStk + st.top < s.frontier)
    (hwv_fit : Fits w st.wv) (hu_fit : Fits w u) (hv_fit : Fits w v) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtFinishStep (a, st))) ∧
    (Memory.spec 0).clientState s (vtFinishStep (a, st)) =
      ⟨Function.update (Function.update (Function.update (Function.update s.mem
        (a.bVtPar + u) st.wv) (a.bVtPost + st.pLen) u) (a.bVtStk + (st.top - 1)) st.wv)
        (a.bVtStk + st.top) v, s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (vtFinishStep (a, st)) =
      ⟨st.idx + 1, st.top + 1, st.pLen + 1, 0, 0, 0⟩ ∧
    memoryCost (vtFinishStep (a, st)) s ≤ 6 := by
  dsimp only [vtFinishStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hstk1_fr ?_; rw [hu]
    refine validHistory_read_bind hq_fr ?_; rw [hv]; split_ifs
    refine validHistory_write_bind hpar_fr hwv_fit ?_
    refine validHistory_write_bind hpost_fr hu_fit ?_
    refine validHistory_write_bind hstk1_fr hwv_fit ?_
    exact validHistory_write_bind hstk2_fr hv_fit (validHistory_pure w _ _)
  · rw [clientState_bind_read, hu, clientState_bind_read, hv]; split_ifs
    rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hu, clientResult_bind_read, hv]; split_ifs
    rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_pure]
  · rw [memCost_read_bind, hu, memCost_read_bind, hv]; split_ifs
    rw [memCost_write_bind, memCost_write_bind, memCost_write_bind, memCost_write_bind,
      memoryCost_pure]

theorem vtFinishStep_eq_exec {w : ℕ} {a : VtBuildArgs} {st : VtBuildState} {u v : ℕ}
    {s : Memory.State} (hu : s.mem (a.bVtStk + (st.top - 1)) = u)
    (hv : s.mem (a.qBase + st.idx) = v) (heq : u = st.wv)
    (hstk1_fr : a.bVtStk + (st.top - 1) < s.frontier) (hq_fr : a.qBase + st.idx < s.frontier)
    (hstk2_fr : a.bVtStk + st.top < s.frontier) (hv_fit : Fits w v) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtFinishStep (a, st))) ∧
    (Memory.spec 0).clientState s (vtFinishStep (a, st)) =
      ⟨Function.update s.mem (a.bVtStk + st.top) v, s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (vtFinishStep (a, st)) =
      ⟨st.idx + 1, st.top + 1, st.pLen, 0, 0, 0⟩ ∧
    memoryCost (vtFinishStep (a, st)) s ≤ 6 := by
  dsimp only [vtFinishStep]
  have hnot : ¬ u ≠ st.wv := not_not.mpr heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hstk1_fr ?_; rw [hu]
    refine validHistory_read_bind hq_fr ?_; rw [hv]; simp only [hnot, ↓reduceIte]
    exact validHistory_write_bind hstk2_fr hv_fit (validHistory_pure w _ _)
  · rw [clientState_bind_read, hu, clientState_bind_read, hv]
    simp only [hnot, ↓reduceIte]; rw [clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hu, clientResult_bind_read, hv]
    simp only [hnot, ↓reduceIte]; rw [clientResult_bind_write, clientResult_pure]
  · rw [memCost_read_bind, hu, memCost_read_bind, hv]
    simp only [hnot, ↓reduceIte]; rw [memCost_write_bind, memoryCost_pure]; omega

theorem vtFinishStep_realizes :
    Realizes .exact vtFinishStep (appendWords encVtBuildArgs encVtBuildState) encVtBuildState
      VtFinishStepSafe (fun _ _ ↦ 0) := by
  unfold vtFinishStep
  realize
  all_goals
    rcases h with ⟨htop, h1, hstk, hq, hpar, hpost, hidx, htop1, hpl⟩
    first | assumption | exact hstk.of_le (by omega)

/-- One uniform step of the Phase 2 monotone-stack virtual-tree construction loop. -/
@[expose] def vtBuildStep (x : VtBuildArgs × VtBuildState) : Memory.Prog VtBuildState := do
  let a := x.1
  let st := x.2
  if st.idx < a.m then
    if st.popping = 0 then
      let v ← Memory.read (a.qBase + st.idx)
      let topV ← Memory.read (a.bVtStk + (st.top - 1))
      let wv ← lcaQueryProg ⟨a.handle, topV, v⟩
      let dw ← Memory.read (a.bDepth + wv)
      pure ⟨st.idx, st.top, st.pLen, 1, wv, dw⟩
    else
      if 2 ≤ st.top then
        let p ← Memory.read (a.bVtStk + (st.top - 2))
        let dp ← Memory.read (a.bDepth + p)
        if st.dw ≤ dp then
          let u ← Memory.read (a.bVtStk + (st.top - 1))
          Memory.write (a.bVtPar + u) p
          Memory.write (a.bVtPost + st.pLen) u
          pure ⟨st.idx, st.top - 1, st.pLen + 1, 1, st.wv, st.dw⟩
        else
          vtFinishStep (a, st)
      else
        vtFinishStep (a, st)
  else
    pure st

/-- Word-width safety predicate for `vtBuildStep`. -/
abbrev VtBuildStepSafe (w : ℕ) (x : VtBuildArgs × VtBuildState) (s : Memory.State) : Prop :=
  let a := x.1
  let st := x.2
  st.idx < a.m →
    (st.popping = 0 →
      let v := s.mem (a.qBase + st.idx)
      let topV := s.mem (a.bVtStk + (st.top - 1))
      let wv := (Memory.spec 0).clientResult s (lcaQueryProg ⟨a.handle, topV, v⟩)
      1 ≤ st.top ∧ Fits w 1 ∧ Fits w (a.qBase + st.idx) ∧ Fits w (a.bVtStk + (st.top - 1)) ∧
        LcaQuerySafe w ⟨a.handle, topV, v⟩ s ∧
        (Memory.spec 0).clientState s (lcaQueryProg ⟨a.handle, topV, v⟩) = s ∧
        Fits w (a.bDepth + wv)) ∧
    (st.popping ≠ 0 →
      Fits w 2 ∧
      (2 ≤ st.top →
        let p := s.mem (a.bVtStk + (st.top - 2))
        let dp := s.mem (a.bDepth + p)
        let u := s.mem (a.bVtStk + (st.top - 1))
        Fits w (a.bVtStk + (st.top - 1)) ∧ Fits w (a.bDepth + p) ∧
          (st.dw ≤ dp →
            Fits w (a.bVtPar + u) ∧ Fits w (a.bVtPost + st.pLen) ∧ Fits w (st.pLen + 1)) ∧
          (¬ st.dw ≤ dp → VtFinishStepSafe w (a, st) s)) ∧
      (¬ 2 ≤ st.top → VtFinishStepSafe w (a, st) s))

theorem vtBuildStep_lca_exec {w : ℕ} {a : VtBuildArgs} {st : VtBuildState}
    {v topV wv dw : ℕ} {s : Memory.State}
    (hlt : st.idx < a.m) (hp0 : st.popping = 0)
    (hv : s.mem (a.qBase + st.idx) = v) (htop : s.mem (a.bVtStk + (st.top - 1)) = topV)
    (hlca_vh : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (lcaQueryProg ⟨a.handle, topV, v⟩)))
    (hlca_st : (Memory.spec 0).clientState s (lcaQueryProg ⟨a.handle, topV, v⟩) = s)
    (hlca_res : (Memory.spec 0).clientResult s (lcaQueryProg ⟨a.handle, topV, v⟩) = wv)
    (hdw : s.mem (a.bDepth + wv) = dw)
    (hq_fr : a.qBase + st.idx < s.frontier) (hstk_fr : a.bVtStk + (st.top - 1) < s.frontier)
    (hdep_fr : a.bDepth + wv < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtBuildStep (a, st))) ∧
    (Memory.spec 0).clientState s (vtBuildStep (a, st)) = s ∧
    (Memory.spec 0).clientResult s (vtBuildStep (a, st)) = ⟨st.idx, st.top, st.pLen, 1, wv, dw⟩ ∧
    memoryCost (vtBuildStep (a, st)) s = 3 + memoryCost (lcaQueryProg ⟨a.handle, topV, v⟩) s := by
  dsimp only [vtBuildStep]; simp only [hlt, hp0, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hq_fr ?_; rw [hv]
    refine validHistory_read_bind hstk_fr ?_; rw [htop]
    refine validHistory_bind_step hlca_vh ?_; rw [hlca_st, hlca_res]
    exact validHistory_read_bind hdep_fr (validHistory_pure w _ _)
  · rw [clientState_bind_read, hv, clientState_bind_read, htop,
      clientState_bind (D := Memory.spec 0), hlca_st, hlca_res, clientState_bind_read,
      clientState_pure]
  · rw [clientResult_bind_read, hv, clientResult_bind_read, htop,
      clientResult_bind (D := Memory.spec 0), hlca_st, hlca_res, clientResult_bind_read, hdw,
      clientResult_pure]
  · rw [memCost_read_bind, hv, memCost_read_bind, htop, memoryCost_bind_eq, hlca_st, hlca_res,
      memCost_read_bind, memoryCost_pure]; omega

theorem vtBuildStep_pop_exec {w : ℕ} {a : VtBuildArgs} {st : VtBuildState}
    {u p dp : ℕ} {s : Memory.State}
    (hlt : st.idx < a.m) (hp0 : st.popping ≠ 0) (htop2 : 2 ≤ st.top)
    (hp : s.mem (a.bVtStk + (st.top - 2)) = p) (hdp : s.mem (a.bDepth + p) = dp)
    (hdw : st.dw ≤ dp) (hu : s.mem (a.bVtStk + (st.top - 1)) = u)
    (hp_fr : a.bVtStk + (st.top - 2) < s.frontier) (hdp_fr : a.bDepth + p < s.frontier)
    (hu_fr : a.bVtStk + (st.top - 1) < s.frontier) (hpar_fr : a.bVtPar + u < s.frontier)
    (hpost_fr : a.bVtPost + st.pLen < s.frontier) (hp_fit : Fits w p) (hu_fit : Fits w u) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtBuildStep (a, st))) ∧
    (Memory.spec 0).clientState s (vtBuildStep (a, st)) =
      ⟨Function.update (Function.update s.mem (a.bVtPar + u) p) (a.bVtPost + st.pLen) u,
        s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (vtBuildStep (a, st)) =
      ⟨st.idx, st.top - 1, st.pLen + 1, 1, st.wv, st.dw⟩ ∧
    memoryCost (vtBuildStep (a, st)) s ≤ 5 := by
  dsimp only [vtBuildStep]; simp only [hlt, hp0, htop2, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hp_fr ?_; rw [hp]
    refine validHistory_read_bind hdp_fr ?_; rw [hdp]; simp only [hdw, ↓reduceIte]
    refine validHistory_read_bind hu_fr ?_; rw [hu]
    refine validHistory_write_bind hpar_fr hp_fit ?_
    exact validHistory_write_bind hpost_fr hu_fit (validHistory_pure w _ _)
  · rw [clientState_bind_read, hp, clientState_bind_read, hdp]
    simp only [hdw, ↓reduceIte]
    rw [clientState_bind_read, hu, clientState_bind_write, clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hp, clientResult_bind_read, hdp]
    simp only [hdw, ↓reduceIte]
    rw [clientResult_bind_read, hu, clientResult_bind_write, clientResult_bind_write,
      clientResult_pure]
  · rw [memCost_read_bind, hp, memCost_read_bind, hdp]
    simp only [hdw, ↓reduceIte]
    rw [memCost_read_bind, hu, memCost_write_bind, memCost_write_bind, memoryCost_pure]

theorem vtBuildStep_finish_ge2_exec {w : ℕ} {a : VtBuildArgs} {st : VtBuildState}
    {p dp : ℕ} {s : Memory.State}
    (hlt : st.idx < a.m) (hp0 : st.popping ≠ 0) (htop2 : 2 ≤ st.top)
    (hp : s.mem (a.bVtStk + (st.top - 2)) = p) (hdp : s.mem (a.bDepth + p) = dp)
    (hdw : ¬ st.dw ≤ dp) (hp_fr : a.bVtStk + (st.top - 2) < s.frontier)
    (hdp_fr : a.bDepth + p < s.frontier)
    (hfin_vh : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (vtFinishStep (a, st)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtBuildStep (a, st))) ∧
    (Memory.spec 0).clientState s (vtBuildStep (a, st)) =
      (Memory.spec 0).clientState s (vtFinishStep (a, st)) ∧
    (Memory.spec 0).clientResult s (vtBuildStep (a, st)) =
      (Memory.spec 0).clientResult s (vtFinishStep (a, st)) ∧
    memoryCost (vtBuildStep (a, st)) s = 2 + memoryCost (vtFinishStep (a, st)) s := by
  dsimp only [vtBuildStep]; simp only [hlt, hp0, htop2, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hp_fr ?_; rw [hp]
    refine validHistory_read_bind hdp_fr ?_; rw [hdp]; simp only [hdw, ↓reduceIte]; exact hfin_vh
  · rw [clientState_bind_read, hp, clientState_bind_read, hdp]; simp only [hdw, ↓reduceIte]
  · rw [clientResult_bind_read, hp, clientResult_bind_read, hdp]; simp only [hdw, ↓reduceIte]
  · rw [memCost_read_bind, hp, memCost_read_bind, hdp]; simp only [hdw, ↓reduceIte]; omega

theorem vtBuildStep_finish_lt2_exec {w : ℕ} {a : VtBuildArgs} {st : VtBuildState}
    {s : Memory.State} (hlt : st.idx < a.m) (hp0 : st.popping ≠ 0) (htop2 : ¬ 2 ≤ st.top)
    (hfin_vh : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (vtFinishStep (a, st)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtBuildStep (a, st))) ∧
    (Memory.spec 0).clientState s (vtBuildStep (a, st)) =
      (Memory.spec 0).clientState s (vtFinishStep (a, st)) ∧
    (Memory.spec 0).clientResult s (vtBuildStep (a, st)) =
      (Memory.spec 0).clientResult s (vtFinishStep (a, st)) ∧
    memoryCost (vtBuildStep (a, st)) s = memoryCost (vtFinishStep (a, st)) s := by
  dsimp only [vtBuildStep]; simp only [hlt, hp0, htop2, ↓reduceIte, hfin_vh, and_self]

theorem vtBuildStep_idle_exec {w : ℕ} {a : VtBuildArgs} {st : VtBuildState} {s : Memory.State}
    (hlt : ¬ st.idx < a.m) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtBuildStep (a, st))) ∧
    (Memory.spec 0).clientState s (vtBuildStep (a, st)) = s ∧
    (Memory.spec 0).clientResult s (vtBuildStep (a, st)) = st ∧
    memoryCost (vtBuildStep (a, st)) s = 0 := by
  dsimp only [vtBuildStep]; simp only [hlt, ↓reduceIte]
  exact ⟨validHistory_pure w s st, clientState_pure .., clientResult_pure .., memoryCost_pure ..⟩

theorem vtBuildStep_realizes :
    Realizes .exact vtBuildStep (appendWords encVtBuildArgs encVtBuildState) encVtBuildState
      VtBuildStepSafe (fun _ _ ↦ 0) := by
  unfold vtBuildStep
  realize [lcaQueryProg_realizes, vtFinishStep_realizes]
  all_goals
    by_cases hlt : d.2.idx < d.1.m
    · obtain ⟨h0, h1⟩ := h hlt
      by_cases hp : d.2.popping = 0
      · obtain ⟨htop, hw1, hq, hstk, hlca, hst, hdep⟩ := h0 hp
        first | assumption | omega
      · obtain ⟨hw2, hge, hlt2⟩ := h1 hp
        by_cases h2 : 2 ≤ d.2.top
        · obtain ⟨hstk, hdep, hpop, hfin⟩ := hge h2
          by_cases hdw : d.2.dw ≤ s.mem (d.1.bDepth + s.mem (d.1.bVtStk + (d.2.top - 2)))
          · obtain ⟨hpar, hpost, hpl⟩ := hpop hdw
            first | assumption | exact hw2.of_le (by omega) | exact hstk.of_le (by omega) | omega
          · have hf := hfin hdw
            first | assumption | exact hw2.of_le (by omega) | exact hstk.of_le (by omega) | omega
        · have hf := hlt2 h2
          first | assumption | exact hw2.of_le (by omega) | omega
    · omega

/-! ### Phase 3: Flush Remaining Right Spine onto `post` -/

/-- One Phase 3 step popping the top vertex from the right spine onto `bVtPost`. -/
@[expose] def vtFlushStep (x : VtFlushArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := x.1
  let top := x.2.1
  let pLen := x.2.2
  let u ← Memory.read (a.bVtStk + (top - 1))
  let p ← Memory.read (a.bVtStk + (top - 2))
  Memory.write (a.bVtPar + u) p
  Memory.write (a.bVtPost + pLen) u
  pure (top - 1, pLen + 1)

/-- Word-width safety predicate for `vtFlushStep`. -/
abbrev VtFlushStepSafe (w : ℕ) (x : VtFlushArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let a := x.1
  let top := x.2.1
  let pLen := x.2.2
  let u := s.mem (a.bVtStk + (top - 1))
  2 ≤ top ∧ Fits w 2 ∧ Fits w (a.bVtStk + (top - 1)) ∧ Fits w (a.bVtPar + u) ∧
    Fits w (a.bVtPost + pLen) ∧ Fits w (pLen + 1)

theorem vtFlushStepSafe_mk {w : ℕ} {a : VtFlushArgs} {top pLen u : ℕ} {s : Memory.State}
    (hu : s.mem (a.bVtStk + (top - 1)) = u) (htop : 2 ≤ top) (h2 : Fits w 2)
    (hstk : Fits w (a.bVtStk + (top - 1))) (hpar : Fits w (a.bVtPar + u))
    (hpost : Fits w (a.bVtPost + pLen)) (hpl : Fits w (pLen + 1)) :
    VtFlushStepSafe w (a, (top, pLen)) s := by
  dsimp only [VtFlushStepSafe]; rw [hu]; exact ⟨htop, h2, hstk, hpar, hpost, hpl⟩

theorem vtFlushStep_exec {w : ℕ} {a : VtFlushArgs} {top pLen u p : ℕ} {s : Memory.State}
    (hu : s.mem (a.bVtStk + (top - 1)) = u) (hp : s.mem (a.bVtStk + (top - 2)) = p)
    (hu_fr : a.bVtStk + (top - 1) < s.frontier) (hp_fr : a.bVtStk + (top - 2) < s.frontier)
    (hpar_fr : a.bVtPar + u < s.frontier) (hpost_fr : a.bVtPost + pLen < s.frontier)
    (hp_fit : Fits w p) (hu_fit : Fits w u) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (vtFlushStep (a, (top, pLen)))) ∧
    (Memory.spec 0).clientState s (vtFlushStep (a, (top, pLen))) =
      ⟨Function.update (Function.update s.mem (a.bVtPar + u) p) (a.bVtPost + pLen) u,
        s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (vtFlushStep (a, (top, pLen))) = (top - 1, pLen + 1) ∧
    memoryCost (vtFlushStep (a, (top, pLen))) s = 4 := by
  dsimp only [vtFlushStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hu_fr ?_; rw [hu]
    refine validHistory_read_bind hp_fr ?_; rw [hp]
    refine validHistory_write_bind hpar_fr hp_fit ?_
    exact validHistory_write_bind hpost_fr hu_fit (validHistory_pure w _ _)
  · rw [clientState_bind_read, hu, clientState_bind_read, hp,
      clientState_bind_write, clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hu, clientResult_bind_read, hp,
      clientResult_bind_write, clientResult_bind_write, clientResult_pure]
  · rw [memCost_read_bind, hu, memCost_read_bind, hp,
      memCost_write_bind, memCost_write_bind, memoryCost_pure]

theorem vtFlushStep_realizes :
    Realizes .exact vtFlushStep (appendWords encVtFlushArgs NatPairEnc) NatPairEnc
      VtFlushStepSafe (fun _ _ ↦ 0) := by
  unfold vtFlushStep
  realize
  all_goals
    rcases h with ⟨htop, h2, hstk, hpar, hpost, hpl⟩
    first | assumption | exact hstk.of_le (by omega) | omega

/-! ### Phase 4: Bottom-Up Active Virtual-Child Counting -/

/-- One Phase 4 step incrementing the virtual parent's active-child counter. -/
@[expose] def vtBottomUpStep (x : VtBottomUpArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let i := x.2
  let v ← Memory.read (a.bVtPost + i)
  let p ← Memory.read (a.bVtPar + v)
  let c ← Memory.read (a.bVtActive + p)
  Memory.write (a.bVtActive + p) (c + 1)
  pure (i + 1)

/-- Word-width safety predicate for `vtBottomUpStep`. -/
abbrev VtBottomUpStepSafe (w : ℕ) (x : VtBottomUpArgs × ℕ) (s : Memory.State) : Prop :=
  let a := x.1
  let i := x.2
  let v := s.mem (a.bVtPost + i)
  let p := s.mem (a.bVtPar + v)
  let c := s.mem (a.bVtActive + p)
  Fits w 1 ∧ Fits w (a.bVtPost + i) ∧ Fits w (a.bVtPar + v) ∧ Fits w (a.bVtActive + p) ∧
    Fits w (c + 1) ∧ Fits w (i + 1)

theorem vtBottomUpStepSafe_mk {w : ℕ} {a : VtBottomUpArgs} {i v p : ℕ} {s : Memory.State}
    (hv : s.mem (a.bVtPost + i) = v) (hp : s.mem (a.bVtPar + v) = p)
    (h1 : Fits w 1) (hpost : Fits w (a.bVtPost + i)) (hpar : Fits w (a.bVtPar + v))
    (hact : Fits w (a.bVtActive + p)) (hc : Fits w (s.mem (a.bVtActive + p) + 1))
    (hi : Fits w (i + 1)) : VtBottomUpStepSafe w (a, i) s := by
  dsimp only [VtBottomUpStepSafe]; rw [hv, hp]; exact ⟨h1, hpost, hpar, hact, hc, hi⟩

theorem vtBottomUpStep_exec {w : ℕ} {a : VtBottomUpArgs} {i v p : ℕ} {s : Memory.State}
    (hv : s.mem (a.bVtPost + i) = v) (hp : s.mem (a.bVtPar + v) = p)
    (hpost_fr : a.bVtPost + i < s.frontier) (hpar_fr : a.bVtPar + v < s.frontier)
    (hact_fr : a.bVtActive + p < s.frontier) (hc_fit : Fits w (s.mem (a.bVtActive + p) + 1)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtBottomUpStep (a, i))) ∧
    (Memory.spec 0).clientState s (vtBottomUpStep (a, i)) =
      ⟨Function.update s.mem (a.bVtActive + p) (s.mem (a.bVtActive + p) + 1), s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (vtBottomUpStep (a, i)) = i + 1 ∧
    memoryCost (vtBottomUpStep (a, i)) s = 4 := by
  dsimp only [vtBottomUpStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hpost_fr ?_; rw [hv]
    refine validHistory_read_bind hpar_fr ?_; rw [hp]
    refine validHistory_read_bind hact_fr ?_
    exact validHistory_write_bind hact_fr hc_fit (validHistory_pure w _ _)
  · rw [clientState_bind_read, hv, clientState_bind_read, hp, clientState_bind_read,
      clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hv, clientResult_bind_read, hp, clientResult_bind_read,
      clientResult_bind_write, clientResult_pure]
  · rw [memCost_read_bind, hv, memCost_read_bind, hp, memCost_read_bind,
      memCost_write_bind, memoryCost_pure]

theorem vtBottomUpStep_realizes :
    Realizes .exact vtBottomUpStep (appendWords encVtBottomUpArgs wordWords) wordWords
      VtBottomUpStepSafe (fun _ _ ↦ 0) := by
  unfold vtBottomUpStep
  realize
  all_goals
    rcases h with ⟨h1, hpost, hpar, hact, hc, hi⟩
    assumption

/-! ### Phase 5: Top-Down Budget Propagation and Output Emission -/

/-- One Phase 5 step propagating the fault budget top-down and emitting FLCA vertices. -/
@[expose] def vtTopDownStep (x : VtTopDownArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := x.1
  let k := x.2.1
  let outLen := x.2.2
  let idx := a.totalV - 1 - k
  let v ← Memory.read (a.bVtPost + idx)
  let b ←
    if k = 0 then
      pure a.f
    else do
      let p ← Memory.read (a.bVtPar + v)
      Memory.read (a.bVtPass + p)
  if 0 < b then
    let im ← Memory.read (a.bVtInM + v)
    let ac ← Memory.read (a.bVtActive + v)
    if im = 1 then
      Memory.write (a.bVtOut + 1 + outLen) v
      pure (k + 1, outLen + 1)
    else if b < ac then
      Memory.write (a.bVtOut + 1 + outLen) v
      pure (k + 1, outLen + 1)
    else
      Memory.write (a.bVtPass + v) (b - (ac - 1))
      pure (k + 1, outLen)
  else
    pure (k + 1, outLen)

/-- Word-width safety predicate for `vtTopDownStep`. -/
abbrev VtTopDownStepSafe (w : ℕ) (x : VtTopDownArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let a := x.1
  let k := x.2.1
  let outLen := x.2.2
  let idx := a.totalV - 1 - k
  let v := s.mem (a.bVtPost + idx)
  let p := s.mem (a.bVtPar + v)
  let b := if k = 0 then a.f else s.mem (a.bVtPass + p)
  let im := s.mem (a.bVtInM + v)
  let ac := s.mem (a.bVtActive + v)
  k < a.totalV ∧ Fits w 1 ∧ Fits w (a.bVtPost + idx) ∧
    (k ≠ 0 → Fits w (a.bVtPar + v) ∧ Fits w (a.bVtPass + p)) ∧
    Fits w (a.bVtInM + v) ∧ Fits w (a.bVtActive + v) ∧
    Fits w (a.bVtPass + v) ∧ Fits w (a.bVtOut + 1 + outLen) ∧
    Fits w (k + 1) ∧ Fits w (outLen + 1) ∧
    (0 < b → im ≠ 1 → ¬ b < ac → 1 ≤ ac ∧ ac - 1 ≤ b)

theorem vtTopDownStep_cost_le (a : VtTopDownArgs) (x : ℕ × ℕ) (s : Memory.State) :
    memoryCost (vtTopDownStep (a, x)) s ≤ 6 := by
  dsimp only [vtTopDownStep]
  refine memoryCost_read_bind_le (k := 5) fun v s0 ↦ ?_
  have hcont : ∀ b s1, memoryCost (if 0 < b then do
      let im ← Memory.read (a.bVtInM + v)
      let ac ← Memory.read (a.bVtActive + v)
      if im = 1 then do Memory.write (a.bVtOut + 1 + x.2) v; pure (x.1 + 1, x.2 + 1)
      else if b < ac then do Memory.write (a.bVtOut + 1 + x.2) v; pure (x.1 + 1, x.2 + 1)
      else do Memory.write (a.bVtPass + v) (b - (ac - 1)); pure (x.1 + 1, x.2)
    else pure (x.1 + 1, x.2)) s1 ≤ 3 := fun b s1 ↦
    memoryCost_ite_le
      (memoryCost_read_bind_le (k := 2) fun _ _ ↦ memoryCost_read_bind_le (k := 1) fun _ _ ↦
        memoryCost_ite_le (by rw [memCost_write_bind, memoryCost_pure])
          (memoryCost_ite_le (by rw [memCost_write_bind, memoryCost_pure])
            (by rw [memCost_write_bind, memoryCost_pure])))
      (by rw [memoryCost_pure]; omega)
  by_cases hx0 : x.1 = 0
  · simp only [hx0, ↓reduceIte, pure_bind]; rw [hx0] at hcont
    exact Nat.le_trans (hcont a.f s0) (by decide)
  · simp only [hx0, ↓reduceIte]
    exact memoryCost_read_bind_le (k := 4) fun _ _ ↦
      memoryCost_read_bind_le (k := 3) fun b s1 ↦ hcont b s1

theorem vtTopDownStepSafe_mk {w : ℕ} {a : VtTopDownArgs} {k outLen v im ac : ℕ}
    {s : Memory.State}
    (hv : s.mem (a.bVtPost + (a.totalV - 1 - k)) = v)
    (him : s.mem (a.bVtInM + v) = im) (hac : s.mem (a.bVtActive + v) = ac)
    (hk : k < a.totalV) (h1 : Fits w 1) (hpost : Fits w (a.bVtPost + (a.totalV - 1 - k)))
    (hpar : k ≠ 0 → Fits w (a.bVtPar + v) ∧ Fits w (a.bVtPass + s.mem (a.bVtPar + v)))
    (hinM : Fits w (a.bVtInM + v)) (hact : Fits w (a.bVtActive + v))
    (hpass : Fits w (a.bVtPass + v)) (hout : Fits w (a.bVtOut + 1 + outLen))
    (hk1 : Fits w (k + 1)) (ho1 : Fits w (outLen + 1))
    (hsub : 0 < (if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v))) →
      im ≠ 1 → ¬ (if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v))) < ac →
      1 ≤ ac ∧ ac - 1 ≤ (if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v)))) :
    VtTopDownStepSafe w (a, (k, outLen)) s := by
  dsimp only [VtTopDownStepSafe]; rw [hv, him, hac]
  exact ⟨hk, h1, hpost, hpar, hinM, hact, hpass, hout, hk1, ho1, hsub⟩

private lemma vtTopDown_readB_vh {w : ℕ} {a : VtTopDownArgs} {k v : ℕ} {s : Memory.State}
    (hpar_fr : k ≠ 0 → a.bVtPar + v < s.frontier ∧
      a.bVtPass + s.mem (a.bVtPar + v) < s.frontier)
    (f_cont : ℕ → Memory.Prog (ℕ × ℕ))
    (hf : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (f_cont (if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v)))))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (if k = 0 then pure a.f >>= f_cont else do
        let p ← Memory.read (a.bVtPar + v)
        let b ← Memory.read (a.bVtPass + p)
        f_cont b)) := by
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, pure_bind] at hf ⊢; exact hf
  · simp only [hk0, ↓reduceIte] at hf ⊢
    obtain ⟨h1, h2⟩ := hpar_fr hk0
    exact validHistory_read_bind h1 (validHistory_read_bind h2 hf)

private lemma vtTopDown_readB_st {a : VtTopDownArgs} {k v : ℕ} {s : Memory.State}
    (f_cont : ℕ → Memory.Prog (ℕ × ℕ)) :
    (Memory.spec 0).clientState s
      (if k = 0 then pure a.f >>= f_cont else do
        let p ← Memory.read (a.bVtPar + v)
        let b ← Memory.read (a.bVtPass + p)
        f_cont b) =
      (Memory.spec 0).clientState s
        (f_cont (if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v)))) := by
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, pure_bind]
  · simp only [hk0, ↓reduceIte]; rw [clientState_bind_read, clientState_bind_read]

private lemma vtTopDown_readB_res {a : VtTopDownArgs} {k v : ℕ} {s : Memory.State}
    (f_cont : ℕ → Memory.Prog (ℕ × ℕ)) :
    (Memory.spec 0).clientResult s
      (if k = 0 then pure a.f >>= f_cont else do
        let p ← Memory.read (a.bVtPar + v)
        let b ← Memory.read (a.bVtPass + p)
        f_cont b) =
      (Memory.spec 0).clientResult s
        (f_cont (if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v)))) := by
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, pure_bind]
  · simp only [hk0, ↓reduceIte]; rw [clientResult_bind_read, clientResult_bind_read]

theorem vtTopDownStep_emit_inM_exec {w : ℕ} {a : VtTopDownArgs} {k outLen v : ℕ}
    {s : Memory.State}
    (hv : s.mem (a.bVtPost + (a.totalV - 1 - k)) = v)
    (hb : 0 < if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v)))
    (him : s.mem (a.bVtInM + v) = 1)
    (hpost_fr : a.bVtPost + (a.totalV - 1 - k) < s.frontier)
    (hpar_fr : k ≠ 0 → a.bVtPar + v < s.frontier ∧
      a.bVtPass + s.mem (a.bVtPar + v) < s.frontier)
    (hinM_fr : a.bVtInM + v < s.frontier) (hact_fr : a.bVtActive + v < s.frontier)
    (hout_fr : a.bVtOut + 1 + outLen < s.frontier) (hv_fit : Fits w v) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (vtTopDownStep (a, (k, outLen)))) ∧
    (Memory.spec 0).clientState s (vtTopDownStep (a, (k, outLen))) =
      ⟨Function.update s.mem (a.bVtOut + 1 + outLen) v, s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (vtTopDownStep (a, (k, outLen))) = (k + 1, outLen + 1) := by
  dsimp only [vtTopDownStep]
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hpost_fr ?_; rw [hv]
    refine vtTopDown_readB_vh hpar_fr _ ?_; simp only [hb, ↓reduceIte]
    refine validHistory_read_bind hinM_fr ?_; rw [him]
    refine validHistory_read_bind hact_fr ?_; simp only [↓reduceIte]
    exact validHistory_write_bind hout_fr hv_fit (validHistory_pure w _ _)
  · rw [clientState_bind_read, hv, vtTopDown_readB_st]; simp only [hb, ↓reduceIte]
    rw [clientState_bind_read, him, clientState_bind_read]; simp only [↓reduceIte]
    rw [clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hv, vtTopDown_readB_res]; simp only [hb, ↓reduceIte]
    rw [clientResult_bind_read, him, clientResult_bind_read]; simp only [↓reduceIte]
    rw [clientResult_bind_write, clientResult_pure]

theorem vtTopDownStep_emit_branch_exec {w : ℕ} {a : VtTopDownArgs} {k outLen v ac : ℕ}
    {s : Memory.State}
    (hv : s.mem (a.bVtPost + (a.totalV - 1 - k)) = v)
    (hb : 0 < if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v)))
    (him : s.mem (a.bVtInM + v) ≠ 1) (hac : s.mem (a.bVtActive + v) = ac)
    (hlt : (if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v))) < ac)
    (hpost_fr : a.bVtPost + (a.totalV - 1 - k) < s.frontier)
    (hpar_fr : k ≠ 0 → a.bVtPar + v < s.frontier ∧
      a.bVtPass + s.mem (a.bVtPar + v) < s.frontier)
    (hinM_fr : a.bVtInM + v < s.frontier) (hact_fr : a.bVtActive + v < s.frontier)
    (hout_fr : a.bVtOut + 1 + outLen < s.frontier) (hv_fit : Fits w v) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (vtTopDownStep (a, (k, outLen)))) ∧
    (Memory.spec 0).clientState s (vtTopDownStep (a, (k, outLen))) =
      ⟨Function.update s.mem (a.bVtOut + 1 + outLen) v, s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (vtTopDownStep (a, (k, outLen))) = (k + 1, outLen + 1) := by
  dsimp only [vtTopDownStep]
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hpost_fr ?_; rw [hv]
    refine vtTopDown_readB_vh hpar_fr _ ?_; simp only [hb, ↓reduceIte]
    refine validHistory_read_bind hinM_fr ?_
    refine validHistory_read_bind hact_fr ?_; rw [hac]; simp only [him, hlt, ↓reduceIte]
    exact validHistory_write_bind hout_fr hv_fit (validHistory_pure w _ _)
  · rw [clientState_bind_read, hv, vtTopDown_readB_st]; simp only [hb, ↓reduceIte]
    rw [clientState_bind_read, clientState_bind_read, hac]; simp only [him, hlt, ↓reduceIte]
    rw [clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hv, vtTopDown_readB_res]; simp only [hb, ↓reduceIte]
    rw [clientResult_bind_read, clientResult_bind_read, hac]; simp only [him, hlt, ↓reduceIte]
    rw [clientResult_bind_write, clientResult_pure]

theorem vtTopDownStep_pass_exec {w : ℕ} {a : VtTopDownArgs} {k outLen v ac : ℕ}
    {s : Memory.State}
    (hv : s.mem (a.bVtPost + (a.totalV - 1 - k)) = v)
    (hb : 0 < if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v)))
    (him : s.mem (a.bVtInM + v) ≠ 1) (hac : s.mem (a.bVtActive + v) = ac)
    (hge : ¬ (if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v))) < ac)
    (hpost_fr : a.bVtPost + (a.totalV - 1 - k) < s.frontier)
    (hpar_fr : k ≠ 0 → a.bVtPar + v < s.frontier ∧
      a.bVtPass + s.mem (a.bVtPar + v) < s.frontier)
    (hinM_fr : a.bVtInM + v < s.frontier) (hact_fr : a.bVtActive + v < s.frontier)
    (hpass_fr : a.bVtPass + v < s.frontier)
    (hpass_fit : Fits w ((if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v))) -
      (ac - 1))) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (vtTopDownStep (a, (k, outLen)))) ∧
    (Memory.spec 0).clientState s (vtTopDownStep (a, (k, outLen))) =
      ⟨Function.update s.mem (a.bVtPass + v)
        ((if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v))) - (ac - 1)),
        s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (vtTopDownStep (a, (k, outLen))) = (k + 1, outLen) := by
  dsimp only [vtTopDownStep]
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hpost_fr ?_; rw [hv]
    refine vtTopDown_readB_vh hpar_fr _ ?_; simp only [hb, ↓reduceIte]
    refine validHistory_read_bind hinM_fr ?_
    refine validHistory_read_bind hact_fr ?_; rw [hac]; simp only [him, hge, ↓reduceIte]
    exact validHistory_write_bind hpass_fr hpass_fit (validHistory_pure w _ _)
  · rw [clientState_bind_read, hv, vtTopDown_readB_st]; simp only [hb, ↓reduceIte]
    rw [clientState_bind_read, clientState_bind_read, hac]; simp only [him, hge, ↓reduceIte]
    rw [clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hv, vtTopDown_readB_res]; simp only [hb, ↓reduceIte]
    rw [clientResult_bind_read, clientResult_bind_read, hac]; simp only [him, hge, ↓reduceIte]
    rw [clientResult_bind_write, clientResult_pure]

theorem vtTopDownStep_zero_exec {w : ℕ} {a : VtTopDownArgs} {k outLen v : ℕ}
    {s : Memory.State}
    (hv : s.mem (a.bVtPost + (a.totalV - 1 - k)) = v)
    (hb : ¬ 0 < if k = 0 then a.f else s.mem (a.bVtPass + s.mem (a.bVtPar + v)))
    (hpost_fr : a.bVtPost + (a.totalV - 1 - k) < s.frontier)
    (hpar_fr : k ≠ 0 → a.bVtPar + v < s.frontier ∧
      a.bVtPass + s.mem (a.bVtPar + v) < s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (vtTopDownStep (a, (k, outLen)))) ∧
    (Memory.spec 0).clientState s (vtTopDownStep (a, (k, outLen))) = s ∧
    (Memory.spec 0).clientResult s (vtTopDownStep (a, (k, outLen))) = (k + 1, outLen) := by
  dsimp only [vtTopDownStep]
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hpost_fr ?_; rw [hv]
    refine vtTopDown_readB_vh hpar_fr _ ?_; simp only [hb, ↓reduceIte]
    exact validHistory_pure w _ _
  · rw [clientState_bind_read, hv, vtTopDown_readB_st]; simp only [hb, ↓reduceIte]
    rw [clientState_pure]
  · rw [clientResult_bind_read, hv, vtTopDown_readB_res]; simp only [hb, ↓reduceIte]
    rw [clientResult_pure]

theorem vtTopDownStep_realizes :
    Realizes .exact vtTopDownStep (appendWords encVtTopDownArgs NatPairEnc) NatPairEnc
      VtTopDownStepSafe (fun _ _ ↦ 0) := by
  unfold vtTopDownStep
  realize
  all_goals
    rcases h with ⟨hk, h1, hpost, hpar, him, hac, hpass, hout, hk1, ho1, hsub⟩
    first
      | assumption
      | omega
      | exact (hpar ‹_›).1
      | exact (hpar ‹_›).2
      | (split_ifs at hsub; exact (hsub ‹_› ‹_› ‹_›).1)

/-! ### Phase 6: Reset Scratch Indicators/Counters/Budgets to `0` in `O(|M|)` Time -/

/-- One Phase 6 step zeroing `bVtInM`, `bVtActive`, and `bVtPass` at `bVtPost[i]`. -/
@[expose] def vtCleanStep (x : VtCleanArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let i := x.2
  let v ← Memory.read (a.bVtPost + i)
  Memory.write (a.bVtInM + v) 0
  Memory.write (a.bVtActive + v) 0
  Memory.write (a.bVtPass + v) 0
  pure (i + 1)

/-- Word-width safety predicate for `vtCleanStep`. -/
abbrev VtCleanStepSafe (w : ℕ) (x : VtCleanArgs × ℕ) (s : Memory.State) : Prop :=
  let a := x.1
  let i := x.2
  let v := s.mem (a.bVtPost + i)
  Fits w 1 ∧ Fits w (a.bVtPost + i) ∧ Fits w (a.bVtInM + v) ∧
    Fits w (a.bVtActive + v) ∧ Fits w (a.bVtPass + v) ∧ Fits w (i + 1)

theorem vtCleanStepSafe_mk {w : ℕ} {a : VtCleanArgs} {i v : ℕ} {s : Memory.State}
    (hv : s.mem (a.bVtPost + i) = v) (h1 : Fits w 1) (hpost : Fits w (a.bVtPost + i))
    (hinM : Fits w (a.bVtInM + v)) (hact : Fits w (a.bVtActive + v))
    (hpass : Fits w (a.bVtPass + v)) (hi : Fits w (i + 1)) :
    VtCleanStepSafe w (a, i) s := by
  dsimp only [VtCleanStepSafe]; rw [hv]; exact ⟨h1, hpost, hinM, hact, hpass, hi⟩

theorem vtCleanStep_exec {w : ℕ} {a : VtCleanArgs} {i v : ℕ} {s : Memory.State}
    (hv : s.mem (a.bVtPost + i) = v) (hpost_fr : a.bVtPost + i < s.frontier)
    (hinM_fr : a.bVtInM + v < s.frontier) (hact_fr : a.bVtActive + v < s.frontier)
    (hpass_fr : a.bVtPass + v < s.frontier) (h0 : Fits w 0) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtCleanStep (a, i))) ∧
    (Memory.spec 0).clientState s (vtCleanStep (a, i)) =
      ⟨Function.update (Function.update (Function.update s.mem (a.bVtInM + v) 0)
        (a.bVtActive + v) 0) (a.bVtPass + v) 0, s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (vtCleanStep (a, i)) = i + 1 ∧
    memoryCost (vtCleanStep (a, i)) s = 4 := by
  dsimp only [vtCleanStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hpost_fr ?_; rw [hv]
    refine validHistory_write_bind hinM_fr h0 ?_
    refine validHistory_write_bind hact_fr h0 ?_
    exact validHistory_write_bind hpass_fr h0 (validHistory_pure w _ _)
  · rw [clientState_bind_read, hv, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hv, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_pure]
  · rw [memCost_read_bind, hv, memCost_write_bind, memCost_write_bind, memCost_write_bind,
      memoryCost_pure]

theorem vtCleanStep_realizes :
    Realizes .exact vtCleanStep (appendWords encVtCleanArgs wordWords) wordWords
      VtCleanStepSafe (fun _ _ ↦ 0) := by
  unfold vtCleanStep
  realize
  all_goals
    rcases h with ⟨h1, hpost, him, hac, hp, hi⟩
    assumption

/-! ### Modular Drivers and Full `O(|M|)` Query Program -/

private lemma iterationSafe_map {δ₁ δ₂ σ : Type} {body₁ : δ₁ × σ → Memory.Prog σ}
    {body₂ : δ₂ × σ → Memory.Prog σ} {safe₁ : ℕ → δ₁ × σ → Memory.State → Prop}
    {safe₂ : ℕ → δ₂ × σ → Memory.State → Prop} {w : ℕ} {d₁ : δ₁} {d₂ : δ₂} :
    ∀ {n : ℕ} {a : σ} {s : Memory.State},
      iterationSafe body₁ safe₁ w d₁ n a s →
      (∀ x, body₁ (d₁, x) = body₂ (d₂, x)) →
      (∀ x t, safe₁ w (d₁, x) t → safe₂ w (d₂, x) t) →
      iterationSafe body₂ safe₂ w d₂ n a s
  | 0, _, _, _, _, _ => trivial
  | n + 1, a, s, ⟨h1, h2⟩, hbody, hsafe =>
    ⟨hsafe a s h1, by rw [← hbody a]; exact iterationSafe_map h2 hbody hsafe⟩

private lemma iterationWork_zero_const {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    iterationWork body (fun _ _ ↦ 0) d n a s = n := by
  induction n generalizing a s with
  | zero => rfl
  | succ m ih => simp only [iterationWork, ih]; omega

/-- Combined driver executing Phases 1–3 (mark, build, flush) and returning `|V_M|`. -/
@[expose] def vtBuildAndFlushProg (a : VtBuildDriverArgs) : Memory.Prog ℕ := do
  let _ ← iterate vtMarkStep ⟨a.qBase, a.bVtInM⟩ a.m 0
  let v0 ← Memory.read a.qBase
  Memory.write a.bVtStk v0
  let st ← iterate vtBuildStep
    ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
    (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩
  let fl ← iterate vtFlushStep ⟨a.bVtPar, a.bVtStk, a.bVtPost⟩ (st.top - 1) (st.top, st.pLen)
  let root ← Memory.read a.bVtStk
  Memory.write (a.bVtPost + fl.2) root
  pure (fl.2 + 1)

/-- Loop-iteration work function for `vtBuildAndFlushProg`. -/
abbrev VtBuildAndFlushWork (a : VtBuildDriverArgs) (s₀ : Memory.State) : ℕ :=
  let s1 := (Memory.spec 0).clientState s₀ (iterate vtMarkStep ⟨a.qBase, a.bVtInM⟩ a.m 0)
  let v0 := s1.mem a.qBase
  let s2 : Memory.State := ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩
  let st := (Memory.spec 0).clientResult s2 (iterate vtBuildStep
    ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
    (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩)
  a.m + 3 * (a.m - 1) + (st.top - 1)

/-- Word-width safety predicate for `vtBuildAndFlushProg`. -/
abbrev VtBuildAndFlushSafe (w : ℕ) (a : VtBuildDriverArgs) (s₀ : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s₀ (iterate vtMarkStep ⟨a.qBase, a.bVtInM⟩ a.m 0)
  let v0 := s1.mem a.qBase
  let s2 : Memory.State := ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩
  let buildProg := iterate vtBuildStep
    ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
    (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩
  let st := (Memory.spec 0).clientResult s2 buildProg
  let s3 := (Memory.spec 0).clientState s2 buildProg
  let flushProg := iterate vtFlushStep
    ⟨a.bVtPar, a.bVtStk, a.bVtPost⟩ (st.top - 1) (st.top, st.pLen)
  let fl := (Memory.spec 0).clientResult s3 flushProg
  1 ≤ a.m ∧ 1 ≤ st.top ∧ Fits w 3 ∧ Fits w (3 * (a.m - 1)) ∧
    Fits w (a.bVtPost + fl.2) ∧ Fits w (fl.2 + 1) ∧
    iterationSafe vtMarkStep VtMarkStepSafe w ⟨a.qBase, a.bVtInM⟩ a.m 0 s₀ ∧
    iterationSafe vtBuildStep VtBuildStepSafe w
      ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
      (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩ s2 ∧
    iterationSafe vtFlushStep VtFlushStepSafe w
      ⟨a.bVtPar, a.bVtStk, a.bVtPost⟩ (st.top - 1) (st.top, st.pLen) s3

theorem vtBuildAndFlushWork_eq {a : VtBuildDriverArgs} {s₀ s1 : Memory.State} {v0 : ℕ}
    {bsF : VtBuildState}
    (hs1 : s1 = (Memory.spec 0).clientState s₀ (iterate vtMarkStep ⟨a.qBase, a.bVtInM⟩ a.m 0))
    (hv0 : s1.mem a.qBase = v0)
    (hbsF : bsF = (Memory.spec 0).clientResult ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩
      (iterate vtBuildStep ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
        (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩)) :
    VtBuildAndFlushWork a s₀ = a.m + 3 * (a.m - 1) + (bsF.top - 1) := by
  dsimp only [VtBuildAndFlushWork]; rw [← hs1, hv0, ← hbsF]

theorem vtBuildAndFlushSafe_mk {w : ℕ} {a : VtBuildDriverArgs} {s₀ s1 s3 : Memory.State}
    {v0 : ℕ} {bsF : VtBuildState} {fl : ℕ × ℕ}
    (hs1 : s1 = (Memory.spec 0).clientState s₀ (iterate vtMarkStep ⟨a.qBase, a.bVtInM⟩ a.m 0))
    (hv0 : s1.mem a.qBase = v0)
    (hbsF : bsF = (Memory.spec 0).clientResult ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩
      (iterate vtBuildStep ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
        (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩))
    (hs3 : s3 = (Memory.spec 0).clientState ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩
      (iterate vtBuildStep ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
        (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩))
    (hfl : fl = (Memory.spec 0).clientResult s3
      (iterate vtFlushStep ⟨a.bVtPar, a.bVtStk, a.bVtPost⟩ (bsF.top - 1) (bsF.top, bsF.pLen)))
    (hm : 1 ≤ a.m) (htop : 1 ≤ bsF.top) (h3 : Fits w 3) (h3m : Fits w (3 * (a.m - 1)))
    (hpost : Fits w (a.bVtPost + fl.2)) (hfl1 : Fits w (fl.2 + 1))
    (hmk : iterationSafe vtMarkStep VtMarkStepSafe w ⟨a.qBase, a.bVtInM⟩ a.m 0 s₀)
    (hbd : iterationSafe vtBuildStep VtBuildStepSafe w
      ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
      (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩ ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩)
    (hfl_s : iterationSafe vtFlushStep VtFlushStepSafe w
      ⟨a.bVtPar, a.bVtStk, a.bVtPost⟩ (bsF.top - 1) (bsF.top, bsF.pLen) s3) :
    VtBuildAndFlushSafe w a s₀ := by
  dsimp only [VtBuildAndFlushSafe]; rw [← hs1, hv0, ← hbsF, ← hs3, ← hfl]
  exact ⟨hm, htop, h3, h3m, hpost, hfl1, hmk, hbd, hfl_s⟩

theorem vtBuildAndFlushProg_exec {w : ℕ} {a : VtBuildDriverArgs} {s₀ s1 s3 s4 : Memory.State}
    {v0 root : ℕ} {bsF : VtBuildState} {fl : ℕ × ℕ}
    (hs1 : s1 = (Memory.spec 0).clientState s₀ (iterate vtMarkStep ⟨a.qBase, a.bVtInM⟩ a.m 0))
    (hv0 : s1.mem a.qBase = v0)
    (hbsF : bsF = (Memory.spec 0).clientResult ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩
      (iterate vtBuildStep ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
        (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩))
    (hs3 : s3 = (Memory.spec 0).clientState ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩
      (iterate vtBuildStep ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
        (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩))
    (hfl : fl = (Memory.spec 0).clientResult s3
      (iterate vtFlushStep ⟨a.bVtPar, a.bVtStk, a.bVtPost⟩ (bsF.top - 1) (bsF.top, bsF.pLen)))
    (hs4 : s4 = (Memory.spec 0).clientState s3
      (iterate vtFlushStep ⟨a.bVtPar, a.bVtStk, a.bVtPost⟩ (bsF.top - 1) (bsF.top, bsF.pLen)))
    (hroot : s4.mem a.bVtStk = root)
    (hmk_vh : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (iterate vtMarkStep ⟨a.qBase, a.bVtInM⟩ a.m 0)))
    (hq_fr : a.qBase < s1.frontier) (hstk_fr : a.bVtStk < s1.frontier) (hv0_fit : Fits w v0)
    (hbd_vh : (Memory.spec w).ValidHistory ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩
      ((Memory.spec w).clientHistory ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩
        (iterate vtBuildStep ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
          (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩)))
    (hfl_vh : (Memory.spec w).ValidHistory s3
      ((Memory.spec w).clientHistory s3
        (iterate vtFlushStep ⟨a.bVtPar, a.bVtStk, a.bVtPost⟩ (bsF.top - 1) (bsF.top, bsF.pLen))))
    (hstk4_fr : a.bVtStk < s4.frontier) (hpost4_fr : a.bVtPost + fl.2 < s4.frontier)
    (hroot_fit : Fits w root) :
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (vtBuildAndFlushProg a)) ∧
    (Memory.spec 0).clientState s₀ (vtBuildAndFlushProg a) =
      ⟨Function.update s4.mem (a.bVtPost + fl.2) root, s4.frontier⟩ ∧
    (Memory.spec 0).clientResult s₀ (vtBuildAndFlushProg a) = fl.2 + 1 ∧
    memoryCost (vtBuildAndFlushProg a) s₀ =
      memoryCost (iterate vtMarkStep ⟨a.qBase, a.bVtInM⟩ a.m 0) s₀ + 2 +
      memoryCost (iterate vtBuildStep
        ⟨a.handle, a.qBase, a.m, a.bDepth, a.bVtPar, a.bVtStk, a.bVtPost⟩
        (3 * (a.m - 1)) ⟨1, 1, 0, 0, 0, 0⟩) ⟨Function.update s1.mem a.bVtStk v0, s1.frontier⟩ +
      memoryCost (iterate vtFlushStep ⟨a.bVtPar, a.bVtStk, a.bVtPost⟩
        (bsF.top - 1) (bsF.top, bsF.pLen)) s3 + 2 := by
  dsimp only [vtBuildAndFlushProg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_bind_step hmk_vh ?_; rw [← hs1]
    refine validHistory_read_bind hq_fr ?_; rw [hv0]
    refine validHistory_write_bind hstk_fr hv0_fit ?_
    refine validHistory_bind_step hbd_vh ?_; rw [← hbsF, ← hs3]
    refine validHistory_bind_step hfl_vh ?_; rw [← hfl, ← hs4]
    refine validHistory_read_bind hstk4_fr ?_; rw [hroot]
    exact validHistory_write_bind hpost4_fr hroot_fit (validHistory_pure w _ _)
  · rw [clientState_bind (D := Memory.spec 0), ← hs1, clientState_bind_read, hv0,
      clientState_bind_write, clientState_bind (D := Memory.spec 0), ← hbsF, ← hs3,
      clientState_bind (D := Memory.spec 0), ← hfl, ← hs4, clientState_bind_read, hroot,
      clientState_bind_write, clientState_pure]
  · rw [clientResult_bind (D := Memory.spec 0), ← hs1, clientResult_bind_read, hv0,
      clientResult_bind_write, clientResult_bind (D := Memory.spec 0), ← hbsF, ← hs3,
      clientResult_bind (D := Memory.spec 0), ← hfl, ← hs4, clientResult_bind_read, hroot,
      clientResult_bind_write, clientResult_pure]
  · rw [memoryCost_bind_eq, ← hs1, memCost_read_bind, hv0, memCost_write_bind,
      memoryCost_bind_eq, ← hbsF, ← hs3, memoryCost_bind_eq, ← hfl, ← hs4,
      memCost_read_bind, hroot, memCost_write_bind, memoryCost_pure]; omega

theorem vtBuildAndFlushProg_realizes :
    Realizes .exact vtBuildAndFlushProg encVtBuildDriverArgs wordWords
      VtBuildAndFlushSafe VtBuildAndFlushWork := by
  unfold vtBuildAndFlushProg
  realize [vtMarkStep_realizes, vtBuildStep_realizes, vtFlushStep_realizes]
  all_goals
    rcases h with ⟨hm, htop, h3, h3m, hpost, hfl1, hmark, hbuild, hflush⟩
    first
      | assumption
      | exact h3.of_le (by omega)
      | (refine iterationSafe_map hmark (fun _ ↦ rfl) fun _ _ h' ↦ ?_; exact h')
      | (refine iterationSafe_map hbuild (fun _ ↦ rfl) fun _ _ h' ↦ ?_; exact h')
      | (refine iterationSafe_map hflush (fun _ ↦ rfl) fun _ _ h' ↦ ?_; exact h')
      | (dsimp only [VtBuildAndFlushWork];
          simp only [iterationWork_zero_const]; omega)

/-- Combined driver executing Phases 4–6 (bottom-up DP, top-down emission, cleanup). -/
@[expose] def vtDpAndCleanProg (a : VtTopDownArgs) : Memory.Prog ℕ := do
  let _ ← iterate vtBottomUpStep ⟨a.bVtPar, a.bVtPost, a.bVtActive⟩ (a.totalV - 1) 0
  let td ← iterate vtTopDownStep a a.totalV (0, 0)
  Memory.write a.bVtOut td.2
  let _ ← iterate vtCleanStep ⟨a.bVtInM, a.bVtActive, a.bVtPass, a.bVtPost⟩ a.totalV 0
  pure a.bVtOut

/-- Loop-iteration work function for `vtDpAndCleanProg`. -/
abbrev VtDpAndCleanWork (a : VtTopDownArgs) (_ : Memory.State) : ℕ :=
  (a.totalV - 1) + a.totalV + a.totalV

/-- Word-width safety predicate for `vtDpAndCleanProg`. -/
abbrev VtDpAndCleanSafe (w : ℕ) (a : VtTopDownArgs) (s₀ : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s₀
    (iterate vtBottomUpStep ⟨a.bVtPar, a.bVtPost, a.bVtActive⟩ (a.totalV - 1) 0)
  let tdProg := iterate vtTopDownStep a a.totalV (0, 0)
  let td := (Memory.spec 0).clientResult s1 tdProg
  let s2 := (Memory.spec 0).clientState s1 tdProg
  let s3 : Memory.State := ⟨Function.update s2.mem a.bVtOut td.2, s2.frontier⟩
  1 ≤ a.totalV ∧ Fits w 1 ∧
    iterationSafe vtBottomUpStep VtBottomUpStepSafe w
      ⟨a.bVtPar, a.bVtPost, a.bVtActive⟩ (a.totalV - 1) 0 s₀ ∧
    iterationSafe vtTopDownStep VtTopDownStepSafe w a a.totalV (0, 0) s1 ∧
    iterationSafe vtCleanStep VtCleanStepSafe w
      ⟨a.bVtInM, a.bVtActive, a.bVtPass, a.bVtPost⟩ a.totalV 0 s3

theorem vtDpAndCleanSafe_mk {w : ℕ} {a : VtTopDownArgs} {s₀ s1 s2 : Memory.State} {td : ℕ × ℕ}
    (hs1 : s1 = (Memory.spec 0).clientState s₀
      (iterate vtBottomUpStep ⟨a.bVtPar, a.bVtPost, a.bVtActive⟩ (a.totalV - 1) 0))
    (htd : (Memory.spec 0).clientResult s1 (iterate vtTopDownStep a a.totalV (0, 0)) = td)
    (hs2 : s2 = (Memory.spec 0).clientState s1 (iterate vtTopDownStep a a.totalV (0, 0)))
    (htot : 1 ≤ a.totalV) (h1 : Fits w 1)
    (hbu : iterationSafe vtBottomUpStep VtBottomUpStepSafe w
      ⟨a.bVtPar, a.bVtPost, a.bVtActive⟩ (a.totalV - 1) 0 s₀)
    (htd_s : iterationSafe vtTopDownStep VtTopDownStepSafe w a a.totalV (0, 0) s1)
    (hcl : iterationSafe vtCleanStep VtCleanStepSafe w
      ⟨a.bVtInM, a.bVtActive, a.bVtPass, a.bVtPost⟩ a.totalV 0
      ⟨Function.update s2.mem a.bVtOut td.2, s2.frontier⟩) :
    VtDpAndCleanSafe w a s₀ := by
  dsimp only [VtDpAndCleanSafe]; rw [← hs1, htd, ← hs2]
  exact ⟨htot, h1, hbu, htd_s, hcl⟩

theorem vtDpAndCleanProg_exec {w : ℕ} {a : VtTopDownArgs} {s₀ s1 s2 s3 : Memory.State}
    {td : ℕ × ℕ}
    (hs1 : s1 = (Memory.spec 0).clientState s₀
      (iterate vtBottomUpStep ⟨a.bVtPar, a.bVtPost, a.bVtActive⟩ (a.totalV - 1) 0))
    (htd : (Memory.spec 0).clientResult s1 (iterate vtTopDownStep a a.totalV (0, 0)) = td)
    (hs2 : s2 = (Memory.spec 0).clientState s1 (iterate vtTopDownStep a a.totalV (0, 0)))
    (hs3 : s3 = (Memory.spec 0).clientState ⟨Function.update s2.mem a.bVtOut td.2, s2.frontier⟩
      (iterate vtCleanStep ⟨a.bVtInM, a.bVtActive, a.bVtPass, a.bVtPost⟩ a.totalV 0))
    (hbu_vh : (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀
      (iterate vtBottomUpStep ⟨a.bVtPar, a.bVtPost, a.bVtActive⟩ (a.totalV - 1) 0)))
    (htd_vh : (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
      (iterate vtTopDownStep a a.totalV (0, 0))))
    (hout_fr : a.bVtOut < s2.frontier) (htd_fit : Fits w td.2)
    (hcl_vh : (Memory.spec w).ValidHistory ⟨Function.update s2.mem a.bVtOut td.2, s2.frontier⟩
      ((Memory.spec w).clientHistory ⟨Function.update s2.mem a.bVtOut td.2, s2.frontier⟩
        (iterate vtCleanStep ⟨a.bVtInM, a.bVtActive, a.bVtPass, a.bVtPost⟩ a.totalV 0))) :
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (vtDpAndCleanProg a)) ∧
    (Memory.spec 0).clientState s₀ (vtDpAndCleanProg a) = s3 ∧
    (Memory.spec 0).clientResult s₀ (vtDpAndCleanProg a) = a.bVtOut ∧
    memoryCost (vtDpAndCleanProg a) s₀ =
      memoryCost (iterate vtBottomUpStep ⟨a.bVtPar, a.bVtPost, a.bVtActive⟩ (a.totalV - 1) 0) s₀ +
      memoryCost (iterate vtTopDownStep a a.totalV (0, 0)) s1 + 1 +
      memoryCost (iterate vtCleanStep ⟨a.bVtInM, a.bVtActive, a.bVtPass, a.bVtPost⟩ a.totalV 0)
        ⟨Function.update s2.mem a.bVtOut td.2, s2.frontier⟩ := by
  dsimp only [vtDpAndCleanProg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_bind_step hbu_vh ?_; rw [← hs1]
    refine validHistory_bind_step htd_vh ?_; rw [htd, ← hs2]
    refine validHistory_write_bind hout_fr htd_fit ?_
    exact validHistory_bind_step hcl_vh (validHistory_pure w _ _)
  · rw [clientState_bind (D := Memory.spec 0), ← hs1, clientState_bind (D := Memory.spec 0),
      htd, ← hs2, clientState_bind_write, clientState_bind (D := Memory.spec 0), ← hs3,
      clientState_pure]
  · rw [clientResult_bind (D := Memory.spec 0), ← hs1, clientResult_bind (D := Memory.spec 0),
      htd, ← hs2, clientResult_bind_write, clientResult_bind (D := Memory.spec 0), ← hs3,
      clientResult_pure]
  · rw [memoryCost_bind_eq, ← hs1, memoryCost_bind_eq, htd, ← hs2, memCost_write_bind,
      memoryCost_bind_eq, ← hs3, memoryCost_pure]; omega

theorem vtDpAndCleanProg_realizes :
    Realizes .exact vtDpAndCleanProg encVtTopDownArgs wordWords
      VtDpAndCleanSafe VtDpAndCleanWork := by
  unfold vtDpAndCleanProg
  realize [vtBottomUpStep_realizes, vtTopDownStep_realizes, vtCleanStep_realizes]
  all_goals
    rcases h with ⟨htot, h1, hbu, htd, hcl⟩
    first
      | assumption
      | (refine iterationSafe_map hbu (fun _ ↦ rfl) fun _ _ h' ↦ ?_; exact h')
      | (refine iterationSafe_map htd (fun _ ↦ rfl) fun _ _ h' ↦ ?_; exact h')
      | (refine iterationSafe_map hcl (fun _ ↦ rfl) fun _ _ h' ↦ ?_; exact h')

/-- Full `O(|M|)` virtual-tree FLCA query program on a preprocessed tree at `a.handle`,
fault parameter `a.f ≥ 1`, and strictly `firstIdx`-sorted query list of length `a.m ≥ 1`
at `[a.qBase, a.qBase + a.m)`. Returns the output-array base `bVtOut`. -/
@[expose] def vtQueryProg (a : VtQueryArgs) : Memory.Prog ℕ := do
  let n ← Memory.read a.handle
  let bScratch ← Memory.read (a.handle + 8)
  let bDepth ← Memory.read (a.handle + 12)
  let bVtInM := bScratch
  let bVtActive := bScratch + n
  let bVtPass := bScratch + 2 * n
  let bVtPar := bScratch + 3 * n
  let bVtStk := bScratch + 4 * n
  let bVtPost := bScratch + 6 * n
  let bVtOut := bScratch + 8 * n
  let totalV ← vtBuildAndFlushProg ⟨a.handle, a.qBase, a.m, bDepth, bVtInM, bVtPar, bVtStk, bVtPost⟩
  vtDpAndCleanProg ⟨a.f, totalV, bVtInM, bVtActive, bVtPass, bVtPar, bVtPost, bVtOut⟩

/-- Loop-iteration work function for `vtQueryProg`. -/
abbrev VtQueryWork (a : VtQueryArgs) (s₀ : Memory.State) : ℕ :=
  let n := s₀.mem a.handle
  let bScratch := s₀.mem (a.handle + 8)
  let bDepth := s₀.mem (a.handle + 12)
  let bdArgs : VtBuildDriverArgs :=
    ⟨a.handle, a.qBase, a.m, bDepth, bScratch, bScratch + 3 * n, bScratch + 4 * n, bScratch + 6 * n⟩
  let totalV := (Memory.spec 0).clientResult s₀ (vtBuildAndFlushProg bdArgs)
  let s1 := (Memory.spec 0).clientState s₀ (vtBuildAndFlushProg bdArgs)
  VtBuildAndFlushWork bdArgs s₀ +
    VtDpAndCleanWork ⟨a.f, totalV, bScratch, bScratch + n, bScratch + 2 * n, bScratch + 3 * n,
      bScratch + 6 * n, bScratch + 8 * n⟩ s1

/-- Word-width safety predicate for `vtQueryProg`. -/
abbrev VtQuerySafe (w : ℕ) (a : VtQueryArgs) (s₀ : Memory.State) : Prop :=
  let n := s₀.mem a.handle
  let bScratch := s₀.mem (a.handle + 8)
  let bDepth := s₀.mem (a.handle + 12)
  let bdArgs : VtBuildDriverArgs :=
    ⟨a.handle, a.qBase, a.m, bDepth, bScratch, bScratch + 3 * n, bScratch + 4 * n, bScratch + 6 * n⟩
  let totalV := (Memory.spec 0).clientResult s₀ (vtBuildAndFlushProg bdArgs)
  let s1 := (Memory.spec 0).clientState s₀ (vtBuildAndFlushProg bdArgs)
  Fits w 12 ∧ Fits w (a.handle + 12) ∧ Fits w (bScratch + 8 * n) ∧
    VtBuildAndFlushSafe w bdArgs s₀ ∧
    VtDpAndCleanSafe w ⟨a.f, totalV, bScratch, bScratch + n, bScratch + 2 * n, bScratch + 3 * n,
      bScratch + 6 * n, bScratch + 8 * n⟩ s1

theorem vtQueryWork_eq {a : VtQueryArgs} {s₀ s1 : Memory.State} {n bSc bDep totalV : ℕ}
    (hn : s₀.mem a.handle = n) (hbSc : s₀.mem (a.handle + 8) = bSc)
    (hbDep : s₀.mem (a.handle + 12) = bDep)
    (htot : (Memory.spec 0).clientResult s₀ (vtBuildAndFlushProg
      ⟨a.handle, a.qBase, a.m, bDep, bSc, bSc + 3 * n, bSc + 4 * n, bSc + 6 * n⟩) = totalV)
    (hs1 : s1 = (Memory.spec 0).clientState s₀ (vtBuildAndFlushProg
      ⟨a.handle, a.qBase, a.m, bDep, bSc, bSc + 3 * n, bSc + 4 * n, bSc + 6 * n⟩)) :
    VtQueryWork a s₀ =
      VtBuildAndFlushWork ⟨a.handle, a.qBase, a.m, bDep, bSc, bSc + 3 * n, bSc + 4 * n,
        bSc + 6 * n⟩ s₀ +
      VtDpAndCleanWork ⟨a.f, totalV, bSc, bSc + n, bSc + 2 * n, bSc + 3 * n,
        bSc + 6 * n, bSc + 8 * n⟩ s1 := by
  dsimp only [VtQueryWork]; rw [hn, hbSc, hbDep, htot, ← hs1]

theorem vtQuerySafe_mk {w : ℕ} {a : VtQueryArgs} {s₀ s1 : Memory.State} {n bSc bDep totalV : ℕ}
    (hn : s₀.mem a.handle = n) (hbSc : s₀.mem (a.handle + 8) = bSc)
    (hbDep : s₀.mem (a.handle + 12) = bDep)
    (htot : (Memory.spec 0).clientResult s₀ (vtBuildAndFlushProg
      ⟨a.handle, a.qBase, a.m, bDep, bSc, bSc + 3 * n, bSc + 4 * n, bSc + 6 * n⟩) = totalV)
    (hs1 : s1 = (Memory.spec 0).clientState s₀ (vtBuildAndFlushProg
      ⟨a.handle, a.qBase, a.m, bDep, bSc, bSc + 3 * n, bSc + 4 * n, bSc + 6 * n⟩))
    (h12 : Fits w 12) (hh12 : Fits w (a.handle + 12)) (hsc : Fits w (bSc + 8 * n))
    (hbd : VtBuildAndFlushSafe w ⟨a.handle, a.qBase, a.m, bDep, bSc, bSc + 3 * n, bSc + 4 * n,
      bSc + 6 * n⟩ s₀)
    (hdp : VtDpAndCleanSafe w ⟨a.f, totalV, bSc, bSc + n, bSc + 2 * n, bSc + 3 * n,
      bSc + 6 * n, bSc + 8 * n⟩ s1) :
    VtQuerySafe w a s₀ := by
  dsimp only [VtQuerySafe]; rw [hn, hbSc, hbDep, htot, ← hs1]; exact ⟨h12, hh12, hsc, hbd, hdp⟩

theorem vtQueryProg_exec {w : ℕ} {a : VtQueryArgs} {s₀ s1 : Memory.State} {n bSc bDep totalV : ℕ}
    (hn : s₀.mem a.handle = n) (hbSc : s₀.mem (a.handle + 8) = bSc)
    (hbDep : s₀.mem (a.handle + 12) = bDep)
    (h0_fr : a.handle < s₀.frontier) (h8_fr : a.handle + 8 < s₀.frontier)
    (h12_fr : a.handle + 12 < s₀.frontier)
    (htot : (Memory.spec 0).clientResult s₀ (vtBuildAndFlushProg
      ⟨a.handle, a.qBase, a.m, bDep, bSc, bSc + 3 * n, bSc + 4 * n, bSc + 6 * n⟩) = totalV)
    (hs1 : s1 = (Memory.spec 0).clientState s₀ (vtBuildAndFlushProg
      ⟨a.handle, a.qBase, a.m, bDep, bSc, bSc + 3 * n, bSc + 4 * n, bSc + 6 * n⟩))
    (hbd_vh : (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀
      (vtBuildAndFlushProg ⟨a.handle, a.qBase, a.m, bDep, bSc, bSc + 3 * n, bSc + 4 * n,
        bSc + 6 * n⟩)))
    (hdp_vh : (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
      (vtDpAndCleanProg ⟨a.f, totalV, bSc, bSc + n, bSc + 2 * n, bSc + 3 * n,
        bSc + 6 * n, bSc + 8 * n⟩))) :
    let bdArgs : VtBuildDriverArgs :=
      ⟨a.handle, a.qBase, a.m, bDep, bSc, bSc + 3 * n, bSc + 4 * n, bSc + 6 * n⟩
    let tdArgs : VtTopDownArgs :=
      ⟨a.f, totalV, bSc, bSc + n, bSc + 2 * n, bSc + 3 * n, bSc + 6 * n, bSc + 8 * n⟩
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (vtQueryProg a)) ∧
    (Memory.spec 0).clientState s₀ (vtQueryProg a) =
      (Memory.spec 0).clientState s1 (vtDpAndCleanProg tdArgs) ∧
    (Memory.spec 0).clientResult s₀ (vtQueryProg a) =
      (Memory.spec 0).clientResult s1 (vtDpAndCleanProg tdArgs) ∧
    memoryCost (vtQueryProg a) s₀ =
      3 + memoryCost (vtBuildAndFlushProg bdArgs) s₀ +
        memoryCost (vtDpAndCleanProg tdArgs) s1 := by
  dsimp only [vtQueryProg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind h0_fr ?_; rw [hn]
    refine validHistory_read_bind h8_fr ?_; rw [hbSc]
    refine validHistory_read_bind h12_fr ?_; rw [hbDep]
    refine validHistory_bind_step hbd_vh ?_; rw [htot, ← hs1]; exact hdp_vh
  · rw [clientState_bind_read, hn, clientState_bind_read, hbSc, clientState_bind_read, hbDep,
      clientState_bind (D := Memory.spec 0), htot, ← hs1]
  · rw [clientResult_bind_read, hn, clientResult_bind_read, hbSc, clientResult_bind_read, hbDep,
      clientResult_bind (D := Memory.spec 0), htot, ← hs1]
  · rw [memCost_read_bind, hn, memCost_read_bind, hbSc, memCost_read_bind, hbDep,
      memoryCost_bind_eq, htot, ← hs1]; omega

theorem vtQueryProg_realizes :
    Realizes .exact vtQueryProg encVtQueryArgs wordWords VtQuerySafe VtQueryWork := by
  unfold vtQueryProg
  realize [vtBuildAndFlushProg_realizes, vtDpAndCleanProg_realizes]
  all_goals
    rcases h with ⟨h12, hh12, hsc, hbd, hdp⟩
    first
      | assumption
      | exact h12.of_le (by omega)
      | exact hh12.of_le (by omega)
      | exact hsc.of_le (by omega)

end

end Papers.arxiv_2411_11049.VtInternal
