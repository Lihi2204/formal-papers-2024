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

public import Papers.arxiv_2411_11049.FourRussiansRMQ
public import CslibFrontier.Computability.WordRAM.Realization.Loop
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Bender–Farach-Colton Phase 1–2 Word-RAM Programs: DFS Euler Tour and Floor-Log Table

Memory-client programs (`Memory.Prog`), `Realizes .exact` compilation certificates, and semantic
operational specifications for Phases 1–2 (iterative DFS Euler tour and floor-log table
construction) of the Bender–Farach-Colton (2000) `O(n)` LCA preprocessing (`main.tex:392–399`).

## Main definitions

* `Papers.arxiv_2411_11049.TreeInstance.wordBound`: linear word-width envelope `60 * n + 40`.
* `Papers.arxiv_2411_11049.BfcInternal.dfsStep`, `lgStep`, `dfsAndLgProg`: Phase 1–2 Word-RAM
  programs and their safety/work predicates.

## Main results

* `Papers.arxiv_2411_11049.TreeInstance.inputFits_encode`: CSR tree input fits in `wordBound`.
* `Papers.arxiv_2411_11049.BfcInternal.dfsAndLgProg_realizes`: exact Word-RAM realization.
* `Papers.arxiv_2411_11049.BfcInternal.tree_init_mem_read`: initial memory layout of a CSR tree.
-/

namespace Papers.arxiv_2411_11049

open SimpleGraph
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec

public section

/-- Word-width envelope sufficient to encode a CSR tree instance and run `O(n)` BFC00
preprocessing (including pre-zeroed `O(n)` scratch arrays for virtual-tree FLCA queries). -/
@[expose] def TreeInstance.wordBound (inst : TreeInstance) : ℕ :=
  60 * inst.n + 40

theorem TreeInstance.wordBound_eq (inst : TreeInstance) :
    inst.wordBound = 60 * inst.n + 40 := rfl

theorem TreeInstance.inputFits_encode (inst : TreeInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) : InputFits w inst.encode := by
  have hn := inst.hn
  refine ⟨hw.of_le (by rw [inst.encode_length, inst.wordBound_eq]; omega), fun x hmem ↦ ?_⟩
  have hle := inst.mem_encode_le hmem
  exact hw.of_le (by rw [inst.wordBound_eq]; omega)

namespace BfcInternal

/-- Public word encoding for pairs of natural numbers. -/
@[expose] def natPairEnc : (ℕ × ℕ) ↪ (Fin 2 → ℕ) :=
  { toFun := fun p j ↦ match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
    inj' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      have h0 := congrFun h ⟨0, by decide⟩
      have h1 := congrFun h ⟨1, by decide⟩
      exact Prod.ext h0 h1 }

private local instance instWordEncodingNatPair : WordEncoding (ℕ × ℕ) := ⟨2, natPairEnc⟩

/-- Alias for `natPairEnc`, the 2-word encoding of `ℕ × ℕ`. -/
abbrev NatPairEnc : (ℕ × ℕ) ↪ (Fin 2 → ℕ) := natPairEnc

/-! ### Phase 1–2 Encoded Argument Structures -/

/-- Base addresses of the CSR tree arrays and Phase 1 iterative DFS workspace. -/
structure DfsArgs where
  /-- Base address of CSR vertex offset array. -/
  offBase : ℕ
  /-- Base address of CSR adjacency edge array. -/
  edgeBase : ℕ
  /-- Base address of the Euler-tour vertex array. -/
  bEuler : ℕ
  /-- Base address of the Euler-tour depth array. -/
  bEdepth : ℕ
  /-- Base address of the first-visit index array. -/
  bFirst : ℕ
  /-- Base address of the vertex-depth array. -/
  bDepth : ℕ
  /-- Base address of the DFS parent array. -/
  bPar : ℕ
  /-- Base address of the DFS vertex stack array. -/
  bStkV : ℕ
  /-- Base address of the DFS edge-cursor stack array. -/
  bStkP : ℕ
  /-- Base address of the last-visit index array. -/
  bLast : ℕ

/-- Word-RAM encoding of `DfsArgs`. -/
word_enc_structure encDfsArgs : DfsArgs where
  offBase : wordWords, edgeBase : wordWords, bEuler : wordWords, bEdepth : wordWords,
  bFirst : wordWords, bDepth : wordWords, bPar : wordWords, bStkV : wordWords,
  bStkP : wordWords, bLast : wordWords

private local instance instWordEncodingDfsArgs : WordEncoding DfsArgs := ⟨10, encDfsArgs⟩

/-- Top-level preprocessing input `(n, s)` for a rooted tree on `Fin n`. -/
structure PreArgs where
  /-- Number of tree vertices `n`. -/
  n : ℕ
  /-- Root vertex index `s < n`. -/
  s : ℕ

/-- Word-RAM encoding of `PreArgs`. -/
word_enc_structure encPreArgs : PreArgs where
  n : wordWords, s : wordWords

private local instance instWordEncodingPreArgs : WordEncoding PreArgs := ⟨2, encPreArgs⟩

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

private lemma memoryCost_write_bind_le {β : Type} {addr val k : ℕ} {f : Unit → Memory.Prog β}
    {s : Memory.State} (h : ∀ u s', memoryCost (f u) s' ≤ k) :
    memoryCost (Memory.write addr val >>= f) s ≤ k + 1 := by
  rw [memCost_write_bind]; have := h () ⟨Function.update s.mem addr val, s.frontier⟩; omega

private lemma memoryCost_ite_le {α : Type} {P : Prop} [Decidable P] {p q : Memory.Prog α}
    {s : Memory.State} {k : ℕ} (hp : memoryCost p s ≤ k) (hq : memoryCost q s ≤ k) :
    memoryCost (if P then p else q) s ≤ k := by split_ifs <;> assumption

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

/-! ### Phase 1: Iterative DFS Euler Tour -/

/-- One uniform step of the Phase 1 iterative DFS Euler-tour builder. -/
@[expose] def dfsStep (x : DfsArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := x.1
  let top := x.2.1
  let eLen := x.2.2
  let top1 := top - 1
  let u ← Memory.read (a.bStkV + top1)
  let ptr ← Memory.read (a.bStkP + top1)
  let endP ← Memory.read (a.offBase + u + 1)
  if ptr < endP then
    Memory.write (a.bStkP + top1) (ptr + 1)
    let w ← Memory.read (a.edgeBase + ptr)
    let pu ← Memory.read (a.bPar + u)
    if w ≠ pu then
      let du ← Memory.read (a.bDepth + u)
      Memory.write (a.bPar + w) u
      Memory.write (a.bDepth + w) (du + 1)
      Memory.write (a.bFirst + w) eLen
      Memory.write (a.bLast + w) eLen
      Memory.write (a.bEuler + eLen) w
      Memory.write (a.bEdepth + eLen) (du + 1)
      let wStart ← Memory.read (a.offBase + w)
      Memory.write (a.bStkV + top) w
      Memory.write (a.bStkP + top) wStart
      pure (top + 1, eLen + 1)
    else
      pure (top, eLen)
  else
    if 0 < top1 then
      let p ← Memory.read (a.bStkV + (top1 - 1))
      let dp ← Memory.read (a.bDepth + p)
      Memory.write (a.bEuler + eLen) p
      Memory.write (a.bEdepth + eLen) dp
      Memory.write (a.bLast + p) eLen
      pure (top1, eLen + 1)
    else
      pure (0, eLen)

/-- Word-width safety predicate for `dfsStep`. -/
abbrev DfsStepSafe (w : ℕ) (x : DfsArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let a := x.1
  let top := x.2.1
  let eLen := x.2.2
  let top1 := top - 1
  let u := s.mem (a.bStkV + top1)
  let ptr := s.mem (a.bStkP + top1)
  let nb := s.mem (a.edgeBase + ptr)
  let du := s.mem (a.bDepth + u)
  let p := s.mem (a.bStkV + (top1 - 1))
  1 ≤ top ∧ Fits w 1 ∧
    Fits w (a.bStkV + top1) ∧ Fits w (a.bStkP + top1) ∧ Fits w (a.offBase + u + 1) ∧
    Fits w (ptr + 1) ∧ Fits w (a.edgeBase + ptr) ∧ Fits w (a.bPar + u) ∧
    Fits w (a.bDepth + u) ∧ Fits w (a.bPar + nb) ∧ Fits w (a.bDepth + nb) ∧
    Fits w (du + 1) ∧ Fits w (a.bFirst + nb) ∧ Fits w (a.bLast + nb) ∧
    Fits w (a.bEuler + eLen) ∧ Fits w (a.bEdepth + eLen) ∧ Fits w (a.offBase + nb) ∧
    Fits w (a.bStkV + top) ∧ Fits w (a.bStkP + top) ∧
    Fits w (top + 1) ∧ Fits w (eLen + 1) ∧
    Fits w (a.bStkV + (top1 - 1)) ∧ Fits w (a.bDepth + p) ∧ Fits w (a.bLast + p) ∧
    a.bStkP + top1 ≠ a.edgeBase + ptr ∧ a.bStkP + top1 ≠ a.bDepth + u

theorem dfsStepSafe_mk {w : ℕ} {a : DfsArgs} {top eLen u ptr du : ℕ} {s : Memory.State}
    (hu : s.mem (a.bStkV + (top - 1)) = u) (hptr : s.mem (a.bStkP + (top - 1)) = ptr)
    (hdu : s.mem (a.bDepth + u) = du)
    (htop : 1 ≤ top) (h1 : Fits w 1)
    (h2 : Fits w (a.bStkV + (top - 1))) (h3 : Fits w (a.bStkP + (top - 1)))
    (h4 : Fits w (a.offBase + u + 1)) (h5 : Fits w (ptr + 1))
    (h6 : Fits w (a.edgeBase + ptr)) (h7 : Fits w (a.bPar + u)) (h8 : Fits w (a.bDepth + u))
    (h9 : Fits w (a.bPar + s.mem (a.edgeBase + ptr)))
    (h10 : Fits w (a.bDepth + s.mem (a.edgeBase + ptr))) (h11 : Fits w (du + 1))
    (h12 : Fits w (a.bFirst + s.mem (a.edgeBase + ptr)))
    (h13 : Fits w (a.bLast + s.mem (a.edgeBase + ptr)))
    (h14 : Fits w (a.bEuler + eLen)) (h15 : Fits w (a.bEdepth + eLen))
    (h16 : Fits w (a.offBase + s.mem (a.edgeBase + ptr)))
    (h17 : Fits w (a.bStkV + top)) (h18 : Fits w (a.bStkP + top))
    (h19 : Fits w (top + 1)) (h20 : Fits w (eLen + 1))
    (h21 : Fits w (a.bStkV + (top - 1 - 1)))
    (h22 : Fits w (a.bDepth + s.mem (a.bStkV + (top - 1 - 1))))
    (h23 : Fits w (a.bLast + s.mem (a.bStkV + (top - 1 - 1))))
    (hne1 : a.bStkP + (top - 1) ≠ a.edgeBase + ptr)
    (hne2 : a.bStkP + (top - 1) ≠ a.bDepth + u) :
    DfsStepSafe w (a, (top, eLen)) s := by
  dsimp only [DfsStepSafe]; rw [hu, hptr, hdu]
  exact ⟨htop, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, hne1, hne2⟩

theorem dfsStep_cost_le (a : DfsArgs) (top eLen : ℕ) (s : Memory.State) :
    memoryCost (dfsStep (a, (top, eLen))) s ≤ 17 := by
  dsimp only [dfsStep]
  refine memoryCost_read_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
    memoryCost_read_bind_le fun _ _ ↦ memoryCost_ite_le (k := 14) ?_ ?_
  · exact memoryCost_write_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
      memoryCost_read_bind_le fun _ _ ↦ memoryCost_ite_le (k := 11)
        (memoryCost_read_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
          memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
            memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
              memoryCost_write_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
                memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
                  by rw [memoryCost_pure]; omega)
        (by rw [memoryCost_pure]; omega)
  · exact memoryCost_ite_le (k := 14)
      (memoryCost_read_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
        memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
          memoryCost_write_bind_le fun _ _ ↦ by rw [memoryCost_pure]; omega)
      (by rw [memoryCost_pure]; omega)

theorem dfsStep_push_exec {w : ℕ} {a : DfsArgs} {top eLen u ptr endP wn pu du wStart : ℕ}
    {s : Memory.State}
    (hu : s.mem (a.bStkV + (top - 1)) = u) (hptr : s.mem (a.bStkP + (top - 1)) = ptr)
    (hend : s.mem (a.offBase + u + 1) = endP) (hcond : ptr < endP)
    (hw : (Function.update s.mem (a.bStkP + (top - 1)) (ptr + 1)) (a.edgeBase + ptr) = wn)
    (hpu : (Function.update s.mem (a.bStkP + (top - 1)) (ptr + 1)) (a.bPar + u) = pu)
    (hne : wn ≠ pu)
    (hdu : (Function.update s.mem (a.bStkP + (top - 1)) (ptr + 1)) (a.bDepth + u) = du)
    (hws : (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.mem (a.bStkP + (top - 1)) (ptr + 1))
        (a.bPar + wn) u) (a.bDepth + wn) (du + 1)) (a.bFirst + wn) eLen)
        (a.bLast + wn) eLen) (a.bEuler + eLen) wn) (a.bEdepth + eLen) (du + 1))
        (a.offBase + wn) = wStart)
    (hfr1 : a.bStkV + (top - 1) < s.frontier) (hfr2 : a.bStkP + (top - 1) < s.frontier)
    (hfr3 : a.offBase + u + 1 < s.frontier) (hfr4 : a.edgeBase + ptr < s.frontier)
    (hfr5 : a.bPar + u < s.frontier) (hfr6 : a.bDepth + u < s.frontier)
    (hfr7 : a.bPar + wn < s.frontier) (hfr8 : a.bDepth + wn < s.frontier)
    (hfr9 : a.bFirst + wn < s.frontier) (hfr10 : a.bLast + wn < s.frontier)
    (hfr11 : a.bEuler + eLen < s.frontier) (hfr12 : a.bEdepth + eLen < s.frontier)
    (hfr13 : a.offBase + wn < s.frontier) (hfr14 : a.bStkV + top < s.frontier)
    (hfr15 : a.bStkP + top < s.frontier)
    (hfit_p1 : Fits w (ptr + 1)) (hfit_u : Fits w u) (hfit_du1 : Fits w (du + 1))
    (hfit_el : Fits w eLen) (hfit_wn : Fits w wn) (hfit_ws : Fits w wStart) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dfsStep (a, (top, eLen)))) ∧
    (Memory.spec 0).clientResult s (dfsStep (a, (top, eLen))) = (top + 1, eLen + 1) ∧
    (Memory.spec 0).clientState s (dfsStep (a, (top, eLen))) =
      ⟨Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update s.mem
          (a.bStkP + (top - 1)) (ptr + 1)) (a.bPar + wn) u) (a.bDepth + wn) (du + 1))
          (a.bFirst + wn) eLen) (a.bLast + wn) eLen) (a.bEuler + eLen) wn)
          (a.bEdepth + eLen) (du + 1)) (a.bStkV + top) wn) (a.bStkP + top) wStart,
       s.frontier⟩ := by
  dsimp only [dfsStep]
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hfr1 ?_; rw [hu]
    refine validHistory_read_bind hfr2 ?_; rw [hptr]
    refine validHistory_read_bind hfr3 ?_; rw [hend]; simp only [hcond, ↓reduceIte]
    refine validHistory_write_bind hfr2 hfit_p1 ?_
    refine validHistory_read_bind hfr4 ?_; dsimp only; rw [hw]
    refine validHistory_read_bind hfr5 ?_; dsimp only; rw [hpu]; split_ifs
    refine validHistory_read_bind hfr6 ?_; dsimp only; rw [hdu]
    refine validHistory_write_bind hfr7 hfit_u ?_
    refine validHistory_write_bind hfr8 hfit_du1 ?_
    refine validHistory_write_bind hfr9 hfit_el ?_
    refine validHistory_write_bind hfr10 hfit_el ?_
    refine validHistory_write_bind hfr11 hfit_wn ?_
    refine validHistory_write_bind hfr12 hfit_du1 ?_
    refine validHistory_read_bind hfr13 ?_; dsimp only; rw [hws]
    refine validHistory_write_bind hfr14 hfit_wn ?_
    exact validHistory_write_bind hfr15 hfit_ws (validHistory_pure w _ _)
  · rw [clientResult_bind_read, hu, clientResult_bind_read, hptr, clientResult_bind_read, hend]
    simp only [hcond, ↓reduceIte]
    rw [clientResult_bind_write, clientResult_bind_read]; dsimp only; simp only [hw]
    rw [clientResult_bind_read]; dsimp only; simp only [hpu]; split_ifs
    rw [clientResult_bind_read]; dsimp only; simp only [hdu]
    rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_read]; dsimp only; simp only [hws]
    rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
  · rw [clientState_bind_read, hu, clientState_bind_read, hptr, clientState_bind_read, hend]
    simp only [hcond, ↓reduceIte]
    rw [clientState_bind_write, clientState_bind_read]; dsimp only; simp only [hw]
    rw [clientState_bind_read]; dsimp only; simp only [hpu]; split_ifs
    rw [clientState_bind_read]; dsimp only; simp only [hdu]
    rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_read]; dsimp only; simp only [hws]
    rw [clientState_bind_write, clientState_bind_write, clientState_pure]

theorem dfsStep_skip_exec {w : ℕ} {a : DfsArgs} {top eLen u ptr endP wn pu : ℕ}
    {s : Memory.State}
    (hu : s.mem (a.bStkV + (top - 1)) = u) (hptr : s.mem (a.bStkP + (top - 1)) = ptr)
    (hend : s.mem (a.offBase + u + 1) = endP) (hcond : ptr < endP)
    (hw : (Function.update s.mem (a.bStkP + (top - 1)) (ptr + 1)) (a.edgeBase + ptr) = wn)
    (hpu : (Function.update s.mem (a.bStkP + (top - 1)) (ptr + 1)) (a.bPar + u) = pu)
    (heq : wn = pu)
    (hfr1 : a.bStkV + (top - 1) < s.frontier) (hfr2 : a.bStkP + (top - 1) < s.frontier)
    (hfr3 : a.offBase + u + 1 < s.frontier) (hfr4 : a.edgeBase + ptr < s.frontier)
    (hfr5 : a.bPar + u < s.frontier) (hfit_p1 : Fits w (ptr + 1)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dfsStep (a, (top, eLen)))) ∧
    (Memory.spec 0).clientResult s (dfsStep (a, (top, eLen))) = (top, eLen) ∧
    (Memory.spec 0).clientState s (dfsStep (a, (top, eLen))) =
      ⟨Function.update s.mem (a.bStkP + (top - 1)) (ptr + 1), s.frontier⟩ := by
  dsimp only [dfsStep]
  have hnot : ¬ wn ≠ pu := not_not.mpr heq
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hfr1 ?_; rw [hu]
    refine validHistory_read_bind hfr2 ?_; rw [hptr]
    refine validHistory_read_bind hfr3 ?_; rw [hend]; simp only [hcond, ↓reduceIte]
    refine validHistory_write_bind hfr2 hfit_p1 ?_
    refine validHistory_read_bind hfr4 ?_; dsimp only; rw [hw]
    refine validHistory_read_bind hfr5 ?_; dsimp only; rw [hpu]; simp only [hnot, ↓reduceIte]
    exact validHistory_pure w _ _
  · rw [clientResult_bind_read, hu, clientResult_bind_read, hptr, clientResult_bind_read, hend]
    simp only [hcond, ↓reduceIte]
    rw [clientResult_bind_write, clientResult_bind_read]; dsimp only; simp only [hw]
    rw [clientResult_bind_read]; dsimp only; simp only [hpu]; simp only [hnot, ↓reduceIte]
    rw [clientResult_pure]
  · rw [clientState_bind_read, hu, clientState_bind_read, hptr, clientState_bind_read, hend]
    simp only [hcond, ↓reduceIte]
    rw [clientState_bind_write, clientState_bind_read]; dsimp only; simp only [hw]
    rw [clientState_bind_read]; dsimp only; simp only [hpu]; simp only [hnot, ↓reduceIte]
    rw [clientState_pure]

theorem dfsStep_finish_exec {w : ℕ} {a : DfsArgs} {top eLen u ptr endP : ℕ} {s : Memory.State}
    (hu : s.mem (a.bStkV + (top - 1)) = u) (hptr : s.mem (a.bStkP + (top - 1)) = ptr)
    (hend : s.mem (a.offBase + u + 1) = endP) (hcond : ¬ ptr < endP) (htop0 : ¬ 0 < top - 1)
    (hfr1 : a.bStkV + (top - 1) < s.frontier) (hfr2 : a.bStkP + (top - 1) < s.frontier)
    (hfr3 : a.offBase + u + 1 < s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dfsStep (a, (top, eLen)))) ∧
    (Memory.spec 0).clientResult s (dfsStep (a, (top, eLen))) = (0, eLen) ∧
    (Memory.spec 0).clientState s (dfsStep (a, (top, eLen))) = s := by
  dsimp only [dfsStep]
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hfr1 ?_; rw [hu]
    refine validHistory_read_bind hfr2 ?_; rw [hptr]
    refine validHistory_read_bind hfr3 ?_; rw [hend]; simp only [hcond, htop0, ↓reduceIte]
    exact validHistory_pure w _ _
  · rw [clientResult_bind_read, hu, clientResult_bind_read, hptr, clientResult_bind_read, hend]
    simp only [hcond, htop0, ↓reduceIte]; rw [clientResult_pure]
  · rw [clientState_bind_read, hu, clientState_bind_read, hptr, clientState_bind_read, hend]
    simp only [hcond, htop0, ↓reduceIte]; rw [clientState_pure]

theorem dfsStep_pop_exec {w : ℕ} {a : DfsArgs} {top eLen u ptr endP p dp : ℕ} {s : Memory.State}
    (hu : s.mem (a.bStkV + (top - 1)) = u) (hptr : s.mem (a.bStkP + (top - 1)) = ptr)
    (hend : s.mem (a.offBase + u + 1) = endP) (hcond : ¬ ptr < endP) (htoppos : 0 < top - 1)
    (hp : s.mem (a.bStkV + (top - 1 - 1)) = p) (hdp : s.mem (a.bDepth + p) = dp)
    (hfr1 : a.bStkV + (top - 1) < s.frontier) (hfr2 : a.bStkP + (top - 1) < s.frontier)
    (hfr3 : a.offBase + u + 1 < s.frontier) (hfr4 : a.bStkV + (top - 1 - 1) < s.frontier)
    (hfr5 : a.bDepth + p < s.frontier) (hfr6 : a.bEuler + eLen < s.frontier)
    (hfr7 : a.bEdepth + eLen < s.frontier) (hfr8 : a.bLast + p < s.frontier)
    (hfit_p : Fits w p) (hfit_dp : Fits w dp) (hfit_el : Fits w eLen) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dfsStep (a, (top, eLen)))) ∧
    (Memory.spec 0).clientResult s (dfsStep (a, (top, eLen))) = (top - 1, eLen + 1) ∧
    (Memory.spec 0).clientState s (dfsStep (a, (top, eLen))) =
      ⟨Function.update (Function.update (Function.update s.mem
        (a.bEuler + eLen) p) (a.bEdepth + eLen) dp) (a.bLast + p) eLen, s.frontier⟩ := by
  dsimp only [dfsStep]
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hfr1 ?_; rw [hu]
    refine validHistory_read_bind hfr2 ?_; rw [hptr]
    refine validHistory_read_bind hfr3 ?_; rw [hend]; simp only [hcond, htoppos, ↓reduceIte]
    refine validHistory_read_bind hfr4 ?_; rw [hp]
    refine validHistory_read_bind hfr5 ?_; rw [hdp]
    refine validHistory_write_bind hfr6 hfit_p ?_
    refine validHistory_write_bind hfr7 hfit_dp ?_
    exact validHistory_write_bind hfr8 hfit_el (validHistory_pure w _ _)
  · rw [clientResult_bind_read, hu, clientResult_bind_read, hptr, clientResult_bind_read, hend]
    simp only [hcond, htoppos, ↓reduceIte]
    rw [clientResult_bind_read, hp, clientResult_bind_read, hdp,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write, clientResult_pure]
  · rw [clientState_bind_read, hu, clientState_bind_read, hptr, clientState_bind_read, hend]
    simp only [hcond, htoppos, ↓reduceIte]
    rw [clientState_bind_read, hp, clientState_bind_read, hdp,
      clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_pure]

theorem dfsStep_realizes :
    Realizes .exact dfsStep (appendWords encDfsArgs NatPairEnc) NatPairEnc
      DfsStepSafe (fun _ _ ↦ 0) := by
  unfold dfsStep
  realize
  all_goals
    rcases h with ⟨htop, h1, hsv, hsp, hoffu, hp1, hedge, hparu, hdu, hparw, hdw, hdu1,
      hfw, hlw, heu, hed, hoffw, hsvt, hspt, ht1, he1, hsvp, hdp, hlp, hne1, hne3⟩
    first
      | assumption
      | rwa [Function.update_of_ne hne1.symm]
      | rwa [Function.update_of_ne hne3.symm]

/-! ### Phase 2: Floor-Log Table -/

/-- One Phase 2 step computing `lg[i] = lg[i / 2] + 1`. -/
@[expose] def lgStep (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let bLg := x.1
  let i := x.2
  let prev ← Memory.read (bLg + i / 2)
  Memory.write (bLg + i) (prev + 1)
  pure (i + 1)

/-- Word-width safety predicate for `lgStep`. -/
abbrev LgStepSafe (w : ℕ) (x : ℕ × ℕ) (s : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (x.1 + x.2 / 2) ∧ Fits w (x.1 + x.2) ∧
    Fits w (s.mem (x.1 + x.2 / 2) + 1) ∧ Fits w (x.2 + 1)

theorem lgStepSafe_mk {w bLg i v : ℕ} {s : Memory.State}
    (hv : s.mem (bLg + i / 2) = v) (h2 : Fits w 2) (h1 : Fits w (bLg + i / 2))
    (h3 : Fits w (bLg + i)) (h4 : Fits w (v + 1)) (h5 : Fits w (i + 1)) :
    LgStepSafe w (bLg, i) s := by
  dsimp only [LgStepSafe]; rw [hv]; exact ⟨h2, h1, h3, h4, h5⟩

theorem lgStep_exec {w bLg i v : ℕ} {s : Memory.State}
    (hv : s.mem (bLg + i / 2) = v) (h1_fr : bLg + i / 2 < s.frontier)
    (h2_fr : bLg + i < s.frontier) (hv1_fit : Fits w (v + 1)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (lgStep (bLg, i))) ∧
    (Memory.spec 0).clientState s (lgStep (bLg, i)) =
      ⟨Function.update s.mem (bLg + i) (v + 1), s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (lgStep (bLg, i)) = i + 1 ∧
    memoryCost (lgStep (bLg, i)) s = 2 := by
  dsimp only [lgStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind h1_fr ?_; rw [hv]
    exact validHistory_write_bind h2_fr hv1_fit (validHistory_pure w _ _)
  · rw [clientState_bind_read, hv, clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hv, clientResult_bind_write, clientResult_pure]
  · rw [memCost_read_bind, hv, memCost_write_bind, memoryCost_pure]

theorem lgStep_realizes :
    Realizes .exact lgStep (appendWords wordWords wordWords) wordWords
      LgStepSafe (fun _ _ ↦ 0) := by
  unfold lgStep
  realize
  all_goals
    rcases h with ⟨h2, h1, h3, h4, h5⟩
    first | assumption | omega

/-! ### Combined Phase 1+2 Driver (`dfsAndLgProg`) -/

/-- Phase 1+2 driver: runs iterative DFS Euler tour and computes the floor-log table `lg[1..E]`. -/
@[expose] def dfsAndLgProg (a : PreArgs × ℕ) : Memory.Prog ℕ := do
  let n := a.1.n
  let s := a.1.s
  let base := a.2
  let offBase := 3
  let edgeBase := n + 4
  let E := 2 * n - 1
  let bEuler := base + 16
  let bEdepth := base + 16 + 2 * n
  let bFirst := base + 16 + 4 * n
  let bDepth := base + 16 + 5 * n
  let bLg := base + 16 + 6 * n
  let bPar := base + 16 + 10 * n + 1
  let bStkV := base + 16 + 11 * n + 1
  let bStkP := base + 16 + 12 * n + 1
  let bLast := base + 16 + 13 * n + 1
  let sStart ← Memory.read (offBase + s)
  Memory.write bEuler s
  Memory.write bEdepth 0
  Memory.write (bFirst + s) 0
  Memory.write (bLast + s) 0
  Memory.write (bDepth + s) 0
  Memory.write (bPar + s) s
  Memory.write bStkV s
  Memory.write bStkP sStart
  let _ ← iterate dfsStep
    ⟨offBase, edgeBase, bEuler, bEdepth, bFirst, bDepth, bPar, bStkV, bStkP, bLast⟩
    (3 * n - 2) (1, 1)
  Memory.write (bLg + 1) 0
  let _ ← iterate lgStep bLg (E - 1) 2
  Memory.read (bLg + E)

/-- Loop-iteration work function for `dfsAndLgProg`. -/
abbrev DfsAndLgWork (a : PreArgs × ℕ) (_ : Memory.State) : ℕ :=
  (3 * a.1.n - 2) + (2 * a.1.n - 1 - 1)

theorem dfsAndLgWork_eq (a : PreArgs) (base : ℕ) (s : Memory.State) :
    DfsAndLgWork (a, base) s = (3 * a.n - 2) + (2 * a.n - 1 - 1) := rfl

/-- Word-width safety predicate for `dfsAndLgProg`. -/
abbrev DfsAndLgSafe (w : ℕ) (a : PreArgs × ℕ) (s_alloc1 : Memory.State) : Prop :=
  let n := a.1.n
  let s := a.1.s
  let base := a.2
  let E := 2 * n - 1
  let bEuler := base + 16
  let bEdepth := base + 16 + 2 * n
  let bFirst := base + 16 + 4 * n
  let bDepth := base + 16 + 5 * n
  let bLg := base + 16 + 6 * n
  let bPar := base + 16 + 10 * n + 1
  let bStkV := base + 16 + 11 * n + 1
  let bStkP := base + 16 + 12 * n + 1
  let bLast := base + 16 + 13 * n + 1
  let sStart := s_alloc1.mem (3 + s)
  let m1 := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update s_alloc1.mem
      bEuler s) bEdepth 0) (bFirst + s) 0) (bLast + s) 0)
      (bDepth + s) 0) (bPar + s) s) bStkV s) bStkP sStart
  let s_init : Memory.State := ⟨m1, s_alloc1.frontier⟩
  let s_dfs := (Memory.spec 0).clientState s_init (iterate dfsStep
    ⟨3, n + 4, bEuler, bEdepth, bFirst, bDepth, bPar, bStkV, bStkP, bLast⟩ (3 * n - 2) (1, 1))
  let s_lg0 : Memory.State := ⟨Function.update s_dfs.mem (bLg + 1) 0, s_dfs.frontier⟩
  1 ≤ n ∧ s < n ∧ Fits w 17 ∧ Fits w (base + (14 * n + 17)) ∧
    iterationSafe dfsStep DfsStepSafe w
      ⟨3, n + 4, bEuler, bEdepth, bFirst, bDepth, bPar, bStkV, bStkP, bLast⟩
      (3 * n - 2) (1, 1) s_init ∧
    iterationSafe lgStep LgStepSafe w bLg (E - 1) 2 s_lg0

theorem dfsAndLgProg_exec {w n s base : ℕ} {s_alloc1 : Memory.State}
    (h17 : Fits w 17) (hfr_fit : Fits w (base + (14 * n + 17)))
    (hfr_eq : s_alloc1.frontier = base + (14 * n + 17))
    (hn : 1 ≤ n) (hs : s < n) (_hbase : 3 * n + 2 ≤ base)
    (hss_fit : Fits w (s_alloc1.mem (3 + s)))
    (hdfs_vh :
      let s_init : Memory.State :=
        ⟨Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update s_alloc1.mem
            (base + 16) s) (base + 16 + 2 * n) 0) (base + 16 + 4 * n + s) 0)
            (base + 16 + 13 * n + 1 + s) 0) (base + 16 + 5 * n + s) 0)
            (base + 16 + 10 * n + 1 + s) s) (base + 16 + 11 * n + 1) s)
            (base + 16 + 12 * n + 1) (s_alloc1.mem (3 + s)), s_alloc1.frontier⟩
      (Memory.spec w).ValidHistory s_init ((Memory.spec w).clientHistory s_init
        (iterate dfsStep ⟨3, n + 4, base + 16, base + 16 + 2 * n, base + 16 + 4 * n,
          base + 16 + 5 * n, base + 16 + 10 * n + 1, base + 16 + 11 * n + 1,
          base + 16 + 12 * n + 1, base + 16 + 13 * n + 1⟩ (3 * n - 2) (1, 1))))
    (hdfs_fr :
      let s_init : Memory.State :=
        ⟨Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update s_alloc1.mem
            (base + 16) s) (base + 16 + 2 * n) 0) (base + 16 + 4 * n + s) 0)
            (base + 16 + 13 * n + 1 + s) 0) (base + 16 + 5 * n + s) 0)
            (base + 16 + 10 * n + 1 + s) s) (base + 16 + 11 * n + 1) s)
            (base + 16 + 12 * n + 1) (s_alloc1.mem (3 + s)), s_alloc1.frontier⟩
      ((Memory.spec 0).clientState s_init
        (iterate dfsStep ⟨3, n + 4, base + 16, base + 16 + 2 * n, base + 16 + 4 * n,
          base + 16 + 5 * n, base + 16 + 10 * n + 1, base + 16 + 11 * n + 1,
          base + 16 + 12 * n + 1, base + 16 + 13 * n + 1⟩ (3 * n - 2) (1, 1))).frontier =
        base + (14 * n + 17))
    (hlg_vh :
      let s_init : Memory.State :=
        ⟨Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update s_alloc1.mem
            (base + 16) s) (base + 16 + 2 * n) 0) (base + 16 + 4 * n + s) 0)
            (base + 16 + 13 * n + 1 + s) 0) (base + 16 + 5 * n + s) 0)
            (base + 16 + 10 * n + 1 + s) s) (base + 16 + 11 * n + 1) s)
            (base + 16 + 12 * n + 1) (s_alloc1.mem (3 + s)), s_alloc1.frontier⟩
      let s_dfs := (Memory.spec 0).clientState s_init
        (iterate dfsStep ⟨3, n + 4, base + 16, base + 16 + 2 * n, base + 16 + 4 * n,
          base + 16 + 5 * n, base + 16 + 10 * n + 1, base + 16 + 11 * n + 1,
          base + 16 + 12 * n + 1, base + 16 + 13 * n + 1⟩ (3 * n - 2) (1, 1))
      let s_lg0 : Memory.State :=
        ⟨Function.update s_dfs.mem (base + 16 + 6 * n + 1) 0, s_dfs.frontier⟩
      (Memory.spec w).ValidHistory s_lg0 ((Memory.spec w).clientHistory s_lg0
        (iterate lgStep (base + 16 + 6 * n) (2 * n - 1 - 1) 2)))
    (hlg_fr :
      let s_init : Memory.State :=
        ⟨Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update s_alloc1.mem
            (base + 16) s) (base + 16 + 2 * n) 0) (base + 16 + 4 * n + s) 0)
            (base + 16 + 13 * n + 1 + s) 0) (base + 16 + 5 * n + s) 0)
            (base + 16 + 10 * n + 1 + s) s) (base + 16 + 11 * n + 1) s)
            (base + 16 + 12 * n + 1) (s_alloc1.mem (3 + s)), s_alloc1.frontier⟩
      let s_dfs := (Memory.spec 0).clientState s_init
        (iterate dfsStep ⟨3, n + 4, base + 16, base + 16 + 2 * n, base + 16 + 4 * n,
          base + 16 + 5 * n, base + 16 + 10 * n + 1, base + 16 + 11 * n + 1,
          base + 16 + 12 * n + 1, base + 16 + 13 * n + 1⟩ (3 * n - 2) (1, 1))
      let s_lg0 : Memory.State :=
        ⟨Function.update s_dfs.mem (base + 16 + 6 * n + 1) 0, s_dfs.frontier⟩
      ((Memory.spec 0).clientState s_lg0
        (iterate lgStep (base + 16 + 6 * n) (2 * n - 1 - 1) 2)).frontier = s_lg0.frontier) :
    let s_init : Memory.State :=
      ⟨Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update s_alloc1.mem
          (base + 16) s) (base + 16 + 2 * n) 0) (base + 16 + 4 * n + s) 0)
          (base + 16 + 13 * n + 1 + s) 0) (base + 16 + 5 * n + s) 0)
          (base + 16 + 10 * n + 1 + s) s) (base + 16 + 11 * n + 1) s)
          (base + 16 + 12 * n + 1) (s_alloc1.mem (3 + s)), s_alloc1.frontier⟩
    let dfsProg := iterate dfsStep ⟨3, n + 4, base + 16, base + 16 + 2 * n, base + 16 + 4 * n,
      base + 16 + 5 * n, base + 16 + 10 * n + 1, base + 16 + 11 * n + 1,
      base + 16 + 12 * n + 1, base + 16 + 13 * n + 1⟩ (3 * n - 2) (1, 1)
    let s_dfs := (Memory.spec 0).clientState s_init dfsProg
    let s_lg0 : Memory.State :=
      ⟨Function.update s_dfs.mem (base + 16 + 6 * n + 1) 0, s_dfs.frontier⟩
    let lgProg := iterate lgStep (base + 16 + 6 * n) (2 * n - 1 - 1) 2
    let s_lg := (Memory.spec 0).clientState s_lg0 lgProg
    (Memory.spec w).ValidHistory s_alloc1
      ((Memory.spec w).clientHistory s_alloc1 (dfsAndLgProg (⟨n, s⟩, base))) ∧
    (Memory.spec 0).clientState s_alloc1 (dfsAndLgProg (⟨n, s⟩, base)) = s_lg ∧
    (Memory.spec 0).clientResult s_alloc1 (dfsAndLgProg (⟨n, s⟩, base)) =
      s_lg.mem (base + 16 + 6 * n + (2 * n - 1)) ∧
    memoryCost (dfsAndLgProg (⟨n, s⟩, base)) s_alloc1 =
      11 + memoryCost dfsProg s_init + memoryCost lgProg s_lg0 := by
  dsimp only [dfsAndLgProg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind (by rw [hfr_eq]; omega) ?_
    refine validHistory_write_bind (by rw [hfr_eq]; omega) (hfr_fit.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr_eq]; omega) (h17.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr_eq]; omega) (h17.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr_eq]; omega) (h17.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr_eq]; omega) (h17.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr_eq]; omega)
      (hfr_fit.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr_eq]; omega)
      (hfr_fit.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr_eq]; omega) hss_fit ?_
    refine validHistory_bind_step hdfs_vh ?_
    refine validHistory_write_bind (by rw [hdfs_fr]; omega) (h17.of_le (by omega)) ?_
    refine validHistory_bind_step hlg_vh ?_
    refine ⟨?_, trivial⟩
    change base + 16 + 6 * n + (2 * n - 1) < _
    rw [hlg_fr]; dsimp only; rw [hdfs_fr]; omega
  · rw [clientState_bind_read, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind (D := Memory.spec 0), clientState_bind_write,
      clientState_bind (D := Memory.spec 0), clientState_read]
  · rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind (D := Memory.spec 0), clientResult_bind_write,
      clientResult_bind (D := Memory.spec 0), clientResult_read]
  · rw [memCost_read_bind, memCost_write_bind, memCost_write_bind, memCost_write_bind,
      memCost_write_bind, memCost_write_bind, memCost_write_bind, memCost_write_bind,
      memCost_write_bind, memoryCost_bind_eq, memCost_write_bind, memoryCost_bind_eq,
      memoryCost_read]
    dsimp only; omega

theorem dfsAndLgProg_realizes :
    Realizes .exact dfsAndLgProg (appendWords encPreArgs wordWords) wordWords
      DfsAndLgSafe DfsAndLgWork := by
  unfold dfsAndLgProg
  realize [dfsStep_realizes, lgStep_realizes]
  all_goals
    rcases h with ⟨hn, hs, h17, hfr1, hdfs, hlg⟩
    first
      | exact h17.of_le (by omega)
      | exact hfr1.of_le (by omega)
      | (refine iterationSafe_map hdfs (fun _ ↦ rfl) fun _ _ h' ↦ ?_;
          dsimp only;
          repeat' (first | exact h' | exact h17.of_le (by omega) | exact hfr1.of_le (by omega) |
            constructor))
      | (refine iterationSafe_map hlg (fun _ ↦ rfl) fun _ _ h' ↦ ?_;
          dsimp only;
          repeat' (first | exact h' | exact h17.of_le (by omega) | exact hfr1.of_le (by omega) |
            constructor))
      | omega

/-! ### Initial Memory Helper for `TreeInstance` -/

theorem tree_init_mem_read (inst : TreeInstance) :
    let s₀ := Memory.State.init inst.encode
    s₀.frontier = inst.encode.length + 1 ∧
    s₀.mem 1 = inst.n ∧ s₀.mem 2 = inst.s.val ∧
    (∀ i ≤ inst.n, s₀.mem (3 + i) = TreeInstance.csrOffset inst.adj i) ∧
    (∀ (u : Fin inst.n) (j : ℕ) (hj : j < (inst.adj u).length),
      s₀.mem (inst.n + 4 + (TreeInstance.csrOffset inst.adj u.val + j)) =
        ((inst.adj u)[j]'hj).val) := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [Memory.State.init]
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [inst.encode_length]; have := inst.hn; omega),
      Option.getD_some]
    exact inst.encode_getElem_zero
  · dsimp only [Memory.State.init]
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [inst.encode_length]; have := inst.hn; omega),
      Option.getD_some]
    exact inst.encode_getElem_one
  · intro i hi
    rw [show 3 + i = (2 + i) + 1 by omega]
    dsimp only [Memory.State.init]
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [inst.encode_length]; have := inst.hn; omega),
      Option.getD_some]
    exact inst.encode_getElem_offset hi
  · intro u j hj
    rw [show inst.n + 4 + (TreeInstance.csrOffset inst.adj u.val + j) =
        (inst.n + 3 + (TreeInstance.csrOffset inst.adj u.val + j)) + 1 by omega]
    dsimp only [Memory.State.init]
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
    obtain ⟨hidx, hget⟩ := inst.encode_getElem_edge u j hj
    rw [List.getElem?_eq_getElem hidx, Option.getD_some]; exact hget

end BfcInternal

end

end Papers.arxiv_2411_11049
