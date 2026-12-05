module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.PopularMaxWeight
public import Papers.arxiv_2409_16173.PolyTimeSRTI
public import Papers.arxiv_2409_16173.PolyTimePopular
public import Papers.arxiv_2409_16173.PolyTimeHungarian
public import Papers.arxiv_2409_16173.PolyTimeHungarianComp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Polynomial-Time Algorithm for Corollary 1 (`MaxW-fPRI`) and Unified Polytime API

Implements and certifies the executable polynomial-time algorithm `algMaxWeightPRI` for
**Corollary 1 (`MaxW-fPRI`, `main.tex:668-670`)** of Gergely Csáji, *Extending Stable and Popular
Matching Algorithms from Bipartite to Arbitrary Instances* (`arXiv:2409.16173`), combining:

1. `hungarianDualList` (`PolyTimeHungarian`, `PolyTimeHungarianComp`) on the symmetric integer
   bipartite cost matrix `symCostList` to obtain an optimal half-integral LP dual `y*`.
2. Exact integer extraction of the critical vertex set `C = {v | y*_v > 0}` and tight edge
   subgraph `E' = {e | y*_u + y*_v = ω(e)}`.
3. `algCritPRIProj` (`PolyTimePopular`) on `(E', C)` followed by zero-extension back to `E`.

Also re-exports the polynomial-time algorithms for Theorems 1–4 (`PolyTimeSRTI`, `PolyTimePopular`).
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics Cslib.Algorithms.Lean.MaxFlow Turing.MultiTapeTM

section AlgMaxWeightPRI

private lemma getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma sum_map_range_eq_finset {n : ℕ} (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem pt_fst {γ α β : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f eI (encPair eA eB)) :
    ComputableInPolyTime (fun x => (f x).1) eI eA :=
  (ComputableInPolyTime.fst eA eB).comp hf

private theorem pt_snd {γ α β : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f eI (encPair eA eB)) :
    ComputableInPolyTime (fun x => (f x).2) eI eB :=
  (ComputableInPolyTime.snd eA eB).comp hf

private theorem pt_range {γ : Type} {eI : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) eI (encList encUnary) :=
  ComputableInPolyTime.range.comp hf

private theorem pt_len {γ α : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {f : γ → List α} (hf : ComputableInPolyTime f eI (encList eA)) :
    ComputableInPolyTime (fun x => (f x).length) eI encUnary :=
  (ComputableInPolyTime.length (enc := eA)).comp hf

private theorem pt_ite {γ β : Type} {eI : γ ↪ List Bool} {eB : β ↪ List Bool}
    {c : γ → Bool} {t f : γ → β}
    (hc : ComputableInPolyTime c eI encBool)
    (ht : ComputableInPolyTime t eI eB)
    (hf : ComputableInPolyTime f eI eB) :
    ComputableInPolyTime (fun x => if c x then t x else f x) eI eB :=
  ComputableInPolyTime.ite (encC := encBool) hc ht hf

private theorem pt_getD {γ α : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {l : γ → List α} {idx : γ → ℕ} (d : α)
    (hl : ComputableInPolyTime l eI (encList eA))
    (hi : ComputableInPolyTime idx eI encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) d) eI eA :=
  ComputableInPolyTime.listGetDWithInput hl hi d

private theorem pt_and {γ : Type} {eI : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f eI encBool) (hg : ComputableInPolyTime g eI encBool) :
    ComputableInPolyTime (fun x => f x && g x) eI encBool :=
  ComputableInPolyTime.bool_and.comp (hf.prod hg)

private theorem pt_or {γ : Type} {eI : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f eI encBool) (hg : ComputableInPolyTime g eI encBool) :
    ComputableInPolyTime (fun x => f x || g x) eI encBool :=
  ComputableInPolyTime.bool_or.comp (hf.prod hg)

private theorem pt_intAdd {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) (hg : ComputableInPolyTime g eI encIntBin) :
    ComputableInPolyTime (fun x => f x + g x) eI encIntBin :=
  ComputableInPolyTime.intBin_add.comp (hf.prod hg)

private theorem pt_intSub {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) (hg : ComputableInPolyTime g eI encIntBin) :
    ComputableInPolyTime (fun x => f x - g x) eI encIntBin :=
  ComputableInPolyTime.intBin_sub.comp (hf.prod hg)

private theorem pt_intNeg {γ : Type} {eI : γ ↪ List Bool} {f : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) :
    ComputableInPolyTime (fun x => -f x) eI encIntBin :=
  ComputableInPolyTime.intBin_neg.comp hf

private theorem pt_intMul {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) (hg : ComputableInPolyTime g eI encIntBin) :
    ComputableInPolyTime (fun x => f x * g x) eI encIntBin :=
  ComputableInPolyTime.intBin_mul.comp (hf.prod hg)

private theorem pt_intLt {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) (hg : ComputableInPolyTime g eI encIntBin) :
    ComputableInPolyTime (fun x => decide (f x < g x)) eI encBool :=
  ComputableInPolyTime.intBin_lt.comp (hf.prod hg)

/-- Encoded `MaxW-fPRI` instance `(inst, weights)` pairing a strict roommates instance with binary
integer edge weights `ω : List ℤ`. -/
abbrev WeightedStrictEnc := StrictEnc × List ℤ

/-- Bit-string encoding for a `MaxW-fPRI` instance. -/
abbrev encWeightedStrictEnc : WeightedStrictEnc ↪ List Bool :=
  encPair encStrictEnc (encList encIntBin)

/-- Decoded integer edge weight function `Fin m → ℤ`. -/
@[expose] def WeightedStrictEnc.toWeight (winst : WeightedStrictEnc)
    (i : Fin winst.1.2.length) : ℤ :=
  winst.2.getD i.val 0

/-- Decoded real edge weight function `Fin m → ℝ`. -/
@[expose] def WeightedStrictEnc.toWeightR (winst : WeightedStrictEnc)
    (i : Fin winst.1.2.length) : ℝ :=
  (winst.toWeight i : ℝ)

/-- Decides whether encoded edge `e` links vertices `u` and `v`. -/
@[expose] def edgeLinks (e : EncEdge) (u v : ℕ) : Bool :=
  ((e.1.1 == u) && (e.1.2 == v)) || ((e.1.1 == v) && (e.1.2 == u))

/-- Maximum of `0` and all entries in an integer list `l`. -/
@[expose] def intListMax0 (l : List ℤ) : ℤ :=
  l.foldl (fun acc z => if decide (acc < z) then z else acc) 0

private lemma intListMax0_spec (l : List ℤ) :
    0 ≤ intListMax0 l ∧ (∀ z ∈ l, z ≤ intListMax0 l) ∧
      (intListMax0 l = 0 ∨ intListMax0 l ∈ l) := by
  have hgen : ∀ (l : List ℤ) (acc : ℤ),
      acc ≤ l.foldl (fun a z => if decide (a < z) then z else a) acc ∧
      (∀ z ∈ l, z ≤ l.foldl (fun a z => if decide (a < z) then z else a) acc) ∧
      (l.foldl (fun a z => if decide (a < z) then z else a) acc = acc ∨
        l.foldl (fun a z => if decide (a < z) then z else a) acc ∈ l) := by
    intro l; induction l with
    | nil => intro acc; exact ⟨le_refl _, fun _ h => by simp at h, Or.inl rfl⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      set acc' := if decide (acc < x) then x else acc
      obtain ⟨h1, h2, h3⟩ := ih acc'
      have hacc_le : acc ≤ acc' := by
        dsimp only [acc']; split_ifs with h
        · simp only [decide_eq_true_eq] at h; omega
        · exact le_refl _
      have hx_le : x ≤ acc' := by
        dsimp only [acc']; split_ifs with h
        · exact le_refl _
        · simp only [decide_eq_true_eq] at h; omega
      refine ⟨hacc_le.trans h1, fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hxs
        · exact hx_le.trans h1
        · exact h2 z hxs
      · rcases h3 with heq | hmem
        · by_cases hlt : acc < x
          · have hax : acc' = x := by simp [acc', hlt]
            exact Or.inr (by rw [heq, hax]; exact List.mem_cons_self ..)
          · have hax : acc' = acc := by simp [acc', hlt]
            exact Or.inl (by rw [heq, hax])
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
  exact hgen l 0

private theorem intListMax0_polyTime :
    ComputableInPolyTime intListMax0 (encList encIntBin) encIntBin := by
  let encS := encPair (encPair encUnary encIntBin) encIntBin
  have hIdS : ComputableInPolyTime (fun q : (ℕ × ℤ) × ℤ => q) encS encS := .id'
  have hAcc := pt_snd (pt_fst hIdS)
  have hZ := pt_snd hIdS
  have hStep : ComputableInPolyTime
      (fun q : (ℕ × ℤ) × ℤ => if decide (q.1.2 < q.2) then q.2 else q.1.2) encS encIntBin :=
    pt_ite (pt_intLt hAcc hZ) hZ hAcc
  refine (ComputableInPolyTime.foldlWith (encA := encIntBin) (encL := encList encIntBin)
    (encB := encIntBin) (encP := encUnary)
    (par := fun _ : List ℤ => 0) (list := fun l => l) (init := fun _ => 0)
    (step := fun _ acc z => if decide (acc < z) then z else acc)
    (.const 0) .id' (.const 0) hStep
    (B := fun l => (encList encIntBin l).length + (encIntBin 0).length)
    (PolyBounded.self.add (.const _)) ?_).of_enc_eq fun _ => rfl
  intro l i _
  rcases (intListMax0_spec (l.take i)).2.2 with h0 | hmem
  · unfold intListMax0 at h0; rw [h0]; omega
  · have hm := List.mem_of_mem_take hmem
    have hle := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin)
      l _ hm
    unfold intListMax0 at hle; omega

/-- Entry `(u, v)` of the symmetric integer bipartite cost matrix `-maxWeightBetween`. -/
@[expose] def symCostEntry (winst : WeightedStrictEnc) (u v : ℕ) : ℤ :=
  -intListMax0 ((List.range winst.1.2.length).map fun i =>
    if edgeLinks (winst.1.2.getD i defaultEncEdge) u v then winst.2.getD i 0 else 0)

/-- Flat row-major `n × n` symmetric integer cost matrix for the Hungarian LP dual solver. -/
@[expose] def symCostList (winst : WeightedStrictEnc) : List ℤ :=
  (List.range winst.1.1).flatMap fun u =>
    (List.range winst.1.1).map fun v => symCostEntry winst u v

/-- Hungarian dual pair `(y_H, z_H)` on `symCostList winst`. -/
@[expose] def mwDual (winst : WeightedStrictEnc) : List ℤ × List ℤ :=
  hungarianDualList winst.1.1 (symCostList winst)

/-- Critical vertex indicator list `y_H[v] + z_H[v] < 0` (`y*_v > 0`). -/
@[expose] def mwIsCrit (n : ℕ) (dual : List ℤ × List ℤ) : List Bool :=
  (List.range n).map fun v => decide (dual.1.getD v 0 + dual.2.getD v 0 < 0)

/-- Exact integer tightness test `-(y_H[u] + z_H[u]) - (y_H[v] + z_H[v]) - 2 * ω_i = 0`. -/
@[expose] def mwIsTight (winst : WeightedStrictEnc) (dual : List ℤ × List ℤ) (i : ℕ) : Bool :=
  let e := winst.1.2.getD i defaultEncEdge
  decide (-(dual.1.getD e.1.1 0 + dual.2.getD e.1.1 0) -
    (dual.1.getD e.1.2 0 + dual.2.getD e.1.2 0) - 2 * winst.2.getD i 0 = 0)

/-- Duplicate-free list of tight edge indices. -/
@[expose] def mwTightIdxs (winst : WeightedStrictEnc) (dual : List ℤ × List ℤ) : List ℕ :=
  (List.range winst.1.2.length).filter fun i => mwIsTight winst dual i

/-- Encoded strict roommates instance restricted to the tight edge subgraph. -/
@[expose] def mwTightEnc (winst : WeightedStrictEnc) (dual : List ℤ × List ℤ) : StrictEnc :=
  (winst.1.1, (mwTightIdxs winst dual).map fun i => winst.1.2.getD i defaultEncEdge)

/-- Zero-extension of doubled tight-edge weights back to all `m` original edges. -/
@[expose] def mwExtend (m : ℕ) (tIdxs projTight : List ℕ) : List ℕ :=
  (List.range m).map fun i =>
    unaryListSum ((List.range tIdxs.length).map fun t =>
      if tIdxs.getD t 0 == i then projTight.getD t 0 else 0)

/-- **Executable polynomial-time algorithm for `MaxW-fPRI` (Corollary 1, `main.tex:668-670`)**:
solves the maximum-weight fractional-matching LP dual via `hungarianDualList`, extracts critical
vertices and tight edges using exact integer arithmetic, runs `algCritPRIProj` on the tight
subgraph, and extends the resulting half-matching by `0` outside the tight subgraph. -/
@[expose] def algMaxWeightPRI (winst : WeightedStrictEnc) : List ℕ :=
  let dual := mwDual winst
  mwExtend winst.1.2.length (mwTightIdxs winst dual)
    (algCritPRIProj (mwTightEnc winst dual, mwIsCrit winst.1.1 dual))

private theorem symCostEntry_polyTime :
    ComputableInPolyTime (fun q : (WeightedStrictEnc × ℕ) × ℕ => symCostEntry q.1.1 q.1.2 q.2)
      (encPair (encPair encWeightedStrictEnc encUnary) encUnary) encIntBin := by
  let encQ := encPair (encPair encWeightedStrictEnc encUnary) encUnary
  have hIdQ : ComputableInPolyTime (fun q : (WeightedStrictEnc × ℕ) × ℕ => q) encQ encQ := .id'
  have hIdI : ComputableInPolyTime (fun r : ((WeightedStrictEnc × ℕ) × ℕ) × ℕ => r)
      (encPair encQ encUnary) (encPair encQ encUnary) := .id'
  have hEsQ := pt_snd (pt_fst (pt_fst (pt_fst hIdQ)))
  have hRQ := pt_fst hIdI
  have hI := pt_snd hIdI
  have hWinst := pt_fst (pt_fst hRQ)
  have hU := pt_snd (pt_fst hRQ)
  have hV := pt_snd hRQ
  have hE := pt_getD defaultEncEdge (pt_snd (pt_fst hWinst)) hI
  have hE1 := pt_fst (pt_fst hE)
  have hE2 := pt_snd (pt_fst hE)
  have hLinks := pt_or
    (pt_and (ComputableInPolyTime.unary_beq hE1 hU) (ComputableInPolyTime.unary_beq hE2 hV))
    (pt_and (ComputableInPolyTime.unary_beq hE1 hV) (ComputableInPolyTime.unary_beq hE2 hU))
  have hWt := pt_getD (0 : ℤ) (pt_snd hWinst) hI
  have hVals := ComputableInPolyTime.mapWithInput
    (f := fun (q : (WeightedStrictEnc × ℕ) × ℕ) (i : ℕ) =>
      if edgeLinks (q.1.1.1.2.getD i defaultEncEdge) q.1.2 q.2 then q.1.1.2.getD i 0 else 0)
    (pt_range (pt_len hEsQ)) (pt_ite hLinks hWt (.const 0))
  exact (pt_intNeg (intListMax0_polyTime.comp hVals)).of_enc_eq fun _ => rfl

private theorem symCostList_polyTime :
    ComputableInPolyTime symCostList encWeightedStrictEnc (encList encIntBin) := by
  have hId : ComputableInPolyTime (fun w : WeightedStrictEnc => w)
      encWeightedStrictEnc encWeightedStrictEnc := .id'
  have hIdU : ComputableInPolyTime (fun q : WeightedStrictEnc × ℕ => q)
      (encPair encWeightedStrictEnc encUnary) (encPair encWeightedStrictEnc encUnary) := .id'
  have hRow : ComputableInPolyTime
      (fun q : WeightedStrictEnc × ℕ =>
        (List.range q.1.1.1).map fun v => symCostEntry q.1 q.2 v)
      (encPair encWeightedStrictEnc encUnary) (encList encIntBin) :=
    (ComputableInPolyTime.mapWithInput (pt_range (pt_fst (pt_fst (pt_fst hIdU))))
      symCostEntry_polyTime).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.flatMapWithInput (pt_range (pt_fst (pt_fst hId))) hRow).of_enc_eq
    fun _ => rfl

private theorem mwDual_polyTime :
    ComputableInPolyTime mwDual encWeightedStrictEnc
      (encPair (encList encIntBin) (encList encIntBin)) := by
  have hId : ComputableInPolyTime (fun w : WeightedStrictEnc => w)
      encWeightedStrictEnc encWeightedStrictEnc := .id'
  exact (hungarianDualList_polyTime.comp
    ((pt_fst (pt_fst hId)).prod symCostList_polyTime)).of_enc_eq fun _ => rfl

private theorem mwIsCrit_polyTime :
    ComputableInPolyTime (fun p : ℕ × (List ℤ × List ℤ) => mwIsCrit p.1 p.2)
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) (encList encBool) := by
  let encP := encPair encUnary (encPair (encList encIntBin) (encList encIntBin))
  have hIdP : ComputableInPolyTime (fun p : ℕ × (List ℤ × List ℤ) => p) encP encP := .id'
  have hIdV : ComputableInPolyTime (fun q : (ℕ × (List ℤ × List ℤ)) × ℕ => q)
      (encPair encP encUnary) (encPair encP encUnary) := .id'
  have hD := pt_snd (pt_fst hIdV)
  have hV := pt_snd hIdV
  have hSum := pt_intAdd (pt_getD (0 : ℤ) (pt_fst hD) hV) (pt_getD (0 : ℤ) (pt_snd hD) hV)
  exact (ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × (List ℤ × List ℤ)) (v : ℕ) =>
      decide (p.2.1.getD v 0 + p.2.2.getD v 0 < 0))
    (pt_range (pt_fst hIdP)) (pt_intLt hSum (.const 0))).of_enc_eq fun _ => rfl

private theorem mwTightIdxs_polyTime :
    ComputableInPolyTime (fun p : WeightedStrictEnc × (List ℤ × List ℤ) => mwTightIdxs p.1 p.2)
      (encPair encWeightedStrictEnc (encPair (encList encIntBin) (encList encIntBin)))
      (encList encUnary) := by
  let encP := encPair encWeightedStrictEnc (encPair (encList encIntBin) (encList encIntBin))
  have hIdP : ComputableInPolyTime (fun p : WeightedStrictEnc × (List ℤ × List ℤ) => p)
      encP encP := .id'
  have hIdI : ComputableInPolyTime (fun q : (WeightedStrictEnc × (List ℤ × List ℤ)) × ℕ => q)
      (encPair encP encUnary) (encPair encP encUnary) := .id'
  have hWinst := pt_fst (pt_fst hIdI)
  have hDual := pt_snd (pt_fst hIdI)
  have hI := pt_snd hIdI
  have hY := pt_fst hDual
  have hZ := pt_snd hDual
  have hE := pt_getD defaultEncEdge (pt_snd (pt_fst hWinst)) hI
  have hU := pt_fst (pt_fst hE)
  have hV := pt_snd (pt_fst hE)
  have hSumU := pt_intAdd (pt_getD (0 : ℤ) hY hU) (pt_getD (0 : ℤ) hZ hU)
  have hSumV := pt_intAdd (pt_getD (0 : ℤ) hY hV) (pt_getD (0 : ℤ) hZ hV)
  have hW := pt_getD (0 : ℤ) (pt_snd hWinst) hI
  have hExpr := pt_intSub (pt_intSub (pt_intNeg hSumU) hSumV) (pt_intMul (.const 2) hW)
  have hPred : ComputableInPolyTime
      (fun q : (WeightedStrictEnc × (List ℤ × List ℤ)) × ℕ => mwIsTight q.1.1 q.1.2 q.2)
      (encPair encP encUnary) encBool :=
    (ComputableInPolyTime.intBin_isZero.comp hExpr).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.filterWithInput (pt_range (pt_len (pt_snd (pt_fst (pt_fst hIdP)))))
    hPred).of_enc_eq fun _ => rfl

private theorem mwTightEnc_polyTime :
    ComputableInPolyTime (fun p : WeightedStrictEnc × (List ℤ × List ℤ) => mwTightEnc p.1 p.2)
      (encPair encWeightedStrictEnc (encPair (encList encIntBin) (encList encIntBin)))
      encStrictEnc := by
  let encP := encPair encWeightedStrictEnc (encPair (encList encIntBin) (encList encIntBin))
  have hIdP : ComputableInPolyTime (fun p : WeightedStrictEnc × (List ℤ × List ℤ) => p)
      encP encP := .id'
  have hIdI : ComputableInPolyTime (fun q : (WeightedStrictEnc × (List ℤ × List ℤ)) × ℕ => q)
      (encPair encP encUnary) (encPair encP encUnary) := .id'
  have hEdges := ComputableInPolyTime.mapWithInput
    (f := fun (p : WeightedStrictEnc × (List ℤ × List ℤ)) (i : ℕ) =>
      p.1.1.2.getD i defaultEncEdge)
    mwTightIdxs_polyTime
    (pt_getD defaultEncEdge (pt_snd (pt_fst (pt_fst (pt_fst hIdI)))) (pt_snd hIdI))
  exact ((pt_fst (pt_fst (pt_fst hIdP))).prod hEdges).of_enc_eq fun _ => rfl

private theorem mwExtend_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => mwExtend p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) (encList encUnary) := by
  let encP := encPair (encPair encUnary (encList encUnary)) (encList encUnary)
  let encPI := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p) encP encP := .id'
  have hIdI : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q) encPI encPI := .id'
  have hIdT : ComputableInPolyTime (fun r : (((ℕ × List ℕ) × List ℕ) × ℕ) × ℕ => r)
      (encPair encPI encUnary) (encPair encPI encUnary) := .id'
  have hIdxsI := pt_snd (pt_fst (pt_fst hIdI))
  have hRQ := pt_fst hIdT
  have hT := pt_snd hIdT
  have hIdxsT := pt_snd (pt_fst (pt_fst hRQ))
  have hProjT := pt_snd (pt_fst hRQ)
  have hIT := pt_snd hRQ
  have hTerm := pt_ite (ComputableInPolyTime.unary_beq (pt_getD 0 hIdxsT hT) hIT)
    (pt_getD 0 hProjT hT) (.const 0)
  have hInner : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
        (List.range q.1.1.2.length).map fun t =>
          if q.1.1.2.getD t 0 == q.2 then q.1.2.getD t 0 else 0)
      (encPair encP encUnary) (encList encUnary) :=
    (ComputableInPolyTime.mapWithInput (pt_range (pt_len hIdxsI)) hTerm).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.mapWithInput (pt_range (pt_fst (pt_fst hIdP)))
    (unaryListSum_polyTime.comp hInner)).of_enc_eq fun _ => rfl

/-- **Polynomial-time certificate for `algMaxWeightPRI` (Corollary 1)**. -/
theorem algMaxWeightPRI_polyTime :
    ComputableInPolyTime algMaxWeightPRI encWeightedStrictEnc (encList encUnary) := by
  have hId : ComputableInPolyTime (fun w : WeightedStrictEnc => w)
      encWeightedStrictEnc encWeightedStrictEnc := .id'
  have hWD := hId.prod mwDual_polyTime
  have hMlen := pt_len (pt_snd (pt_fst hId))
  have hTIdxs := mwTightIdxs_polyTime.comp hWD
  have hTEnc := mwTightEnc_polyTime.comp hWD
  have hCrit := mwIsCrit_polyTime.comp ((pt_fst (pt_fst hId)).prod mwDual_polyTime)
  have hProj := algCritPRIProj_polyTime.comp (hTEnc.prod hCrit)
  exact (mwExtend_polyTime.comp ((hMlen.prod hTIdxs).prod hProj)).of_enc_eq fun _ => rfl

private lemma edgeLinks_iff_isLink (inst : StrictEnc) (hv : inst.Valid)
    (i : Fin inst.2.length) (u v : Fin inst.1) :
    edgeLinks inst.2[i] u.val v.val = true ↔ (inst.toInstance hv).graph.IsLink i u v := by
  have hl := inst.toInstance_isLink hv i
  rw [Multigraph.isLink_iff] at hl ⊢
  rw [hl, Sym2.eq_iff]
  unfold edgeLinks
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff]

private lemma symCostList_decode (winst : WeightedStrictEnc) (hv : winst.1.Valid) :
    decodeCostMatrix winst.1.1 (symCostList winst) =
      symCostMatrix (winst.1.toInstance hv).graph winst.toWeight := by
  funext ⟨u, v⟩
  let n := winst.1.1
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := u.isLt; omega)
  have hlen : (symCostList winst).length = n * n := by
    unfold symCostList
    rw [length_flatMap_const _ _ n (fun _ _ => by simp [n]), List.length_range]
  have hidx : u.val * n + v.val < (symCostList winst).length := by
    rw [hlen]; nlinarith [u.isLt, v.isLt]
  rw [decodeCostMatrix_eq, getD_of_lt _ _ hidx]
  have hdiv : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hmod : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  have hget : (symCostList winst)[u.val * n + v.val]'hidx = symCostEntry winst u.val v.val := by
    have hlt : u.val * n + v.val < ((List.range n).flatMap fun a =>
        (List.range n).map fun b => symCostEntry winst a b).length := hidx
    trans ((List.range n).flatMap fun a =>
        (List.range n).map fun b => symCostEntry winst a b)[u.val * n + v.val]'hlt
    · rfl
    · rw [getElem_flatMap_const _ _ n hn (fun _ _ => by simp) (u.val * n + v.val) hlt
        (by rw [List.length_range, hdiv]; exact u.isLt)]
      simp only [List.getElem_map, List.getElem_range, hdiv, hmod]
  rw [hget, symCostMatrix_eq]
  unfold symCostEntry
  congr 1
  symm
  set vals := (List.range winst.1.2.length).map fun i =>
    if edgeLinks (winst.1.2.getD i defaultEncEdge) u.val v.val then winst.2.getD i 0 else 0
  obtain ⟨h0, hge, hmem⟩ := intListMax0_spec vals
  refine maxWeightBetween_eq_of_bounds (winst.1.toInstance hv).graph winst.toWeight u v h0 ?_ ?_
  · intro i hlink
    have hln := (edgeLinks_iff_isLink winst.1 hv i u v).mpr hlink
    dsimp only [Fin.getElem_fin] at hln
    have hin : winst.toWeight i ∈ vals := by
      refine List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
      rw [getD_of_lt _ _ i.isLt]; simp only [hln, ↓reduceIte]; rfl
    exact hge _ hin
  · rcases hmem with hzero | hin
    · exact Or.inl hzero
    · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hin
      have hilt : i < winst.1.2.length := List.mem_range.mp hi
      rw [getD_of_lt _ _ hilt] at heq
      by_cases hln : edgeLinks (winst.1.2[i]'hilt) u.val v.val = true
      · simp only [hln, ↓reduceIte] at heq
        exact Or.inr ⟨⟨i, hilt⟩, (edgeLinks_iff_isLink winst.1 hv ⟨i, hilt⟩ u v).mp hln, heq.symm⟩
      · have hf : edgeLinks (winst.1.2[i]'hilt) u.val v.val = false := Bool.eq_false_iff.mpr hln
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at heq
        exact Or.inl heq.symm

/-- **Semantic soundness of `algMaxWeightPRI` (Corollary 1, `MaxW-fPRI`, `main.tex:668-670`)**:
for every valid encoded strict roommates instance with integer edge weights, decoding
`algMaxWeightPRI winst` yields a half-integral extra-popular (hence popular) maximum-weight
fractional-matching. -/
theorem algMaxWeightPRI_sound (winst : WeightedStrictEnc) (hv : winst.1.Valid) :
    let I := winst.1.toInstance hv
    let ω := winst.toWeightR
    let M := decodeHalfMatching winst.1.2.length (algMaxWeightPRI winst)
    IsHalfMatching I.graph M ∧
    I.IsExtraPopularMaxWeight ω M ∧
    I.IsPopularMaxWeight ω M := by
  classical
  let I := winst.1.toInstance hv
  let ωZ := winst.toWeight
  let ω := winst.toWeightR
  let y := hungarianHalfDual I.graph ωZ
  have hy_opt : IsOptimalDual I.graph ω y := hungarianHalfDual_isOptimalDual I.loopless ωZ
  let dual := mwDual winst
  have hdual := hungarianDualList_eq_hungarian winst.1.1 (symCostList winst)
  have hcost := symCostList_decode winst hv
  have hy_val : ∀ u : Fin winst.1.1,
      y u = -((dual.1.getD u.val 0 + dual.2.getD u.val 0 : ℤ) : ℝ) / 2 := by
    intro u
    dsimp only [y]
    rw [hungarianHalfDual_eq]
    have h1 := hdual.2.2.1 u
    have h2 := hdual.2.2.2 u
    rw [hcost] at h1 h2
    change _ = -(((hungarianDualList winst.1.1 (symCostList winst)).1.getD u.val 0 +
      (hungarianDualList winst.1.1 (symCostList winst)).2.getD u.val 0 : ℤ) : ℝ) / 2
    rw [h1, h2]
  -- Exact agreement between `mwIsCrit` and `critVertices y`.
  let isCrit := mwIsCrit winst.1.1 dual
  let tIdxs := mwTightIdxs winst dual
  let tEnc := mwTightEnc winst dual
  let CT : Finset (Fin winst.1.1) := CritEnc.toCritSet (tEnc, isCrit)
  have hCrit_eq : CT = critVertices y := by
    ext v
    have hv_mem : v ∈ CT ↔ isCrit.getD v.val false = true := by
      change v ∈ Finset.univ.filter (fun x : Fin winst.1.1 =>
        isCrit.getD x.val false = true) ↔ _
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩⟩
    rw [hv_mem, mem_critVertices, hy_val v]
    have hget : isCrit.getD v.val false =
        decide (dual.1.getD v.val 0 + dual.2.getD v.val 0 < 0) := by
      unfold isCrit mwIsCrit
      rw [getD_of_lt _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    rw [hget, decide_eq_true_eq]
    have hlt_iff : ((dual.1.getD v.val 0 + dual.2.getD v.val 0 : ℤ) : ℝ) < 0 ↔
        dual.1.getD v.val 0 + dual.2.getD v.val 0 < 0 := by exact_mod_cast Iff.rfl
    constructor
    · intro h; have : ((dual.1.getD v.val 0 + dual.2.getD v.val 0 : ℤ) : ℝ) < 0 := hlt_iff.mpr h
      linarith
    · intro h; exact hlt_iff.mp (by linarith)
  -- Exact agreement between `mwIsTight` and `isTightEdge I.graph ω y`.
  have hTight_iff : ∀ i : Fin winst.1.2.length,
      mwIsTight winst dual i.val = true ↔ isTightEdge I.graph ω y i := by
    intro i
    have hl := winst.1.toInstance_isLink hv i
    have hdu := hy_val ⟨(winst.1.2[i]).1.1, (hv.endpoints_lt i).1⟩
    have hdv := hy_val ⟨(winst.1.2[i]).1.2, (hv.endpoints_lt i).2⟩
    have hω : ω i = (winst.2.getD i.val 0 : ℝ) := rfl
    unfold mwIsTight
    rw [isTightEdge_iff, getD_of_lt _ _ i.isLt, decide_eq_true_eq]
    set su : ℤ := dual.1.getD (winst.1.2[i.val]'i.isLt).1.1 0 +
      dual.2.getD (winst.1.2[i.val]'i.isLt).1.1 0
    set sv : ℤ := dual.1.getD (winst.1.2[i.val]'i.isLt).1.2 0 +
      dual.2.getD (winst.1.2[i.val]'i.isLt).1.2 0
    change y ⟨(winst.1.2[i]).1.1, (hv.endpoints_lt i).1⟩ = -(su : ℝ) / 2 at hdu
    change y ⟨(winst.1.2[i]).1.2, (hv.endpoints_lt i).2⟩ = -(sv : ℝ) / 2 at hdv
    constructor
    · intro heq u w hlink
      have hsame := Sym2.eq_iff.mp (hl.ends_eq.symm.trans hlink.ends_eq)
      have hreal : ((-(su : ℝ) / 2) + (-(sv : ℝ) / 2)) = (winst.2.getD i.val 0 : ℝ) := by
        have hZ : -su - sv = 2 * winst.2.getD i.val 0 := by omega
        have hR : ((-su - sv : ℤ) : ℝ) = ((2 * winst.2.getD i.val 0 : ℤ) : ℝ) := by
          exact_mod_cast hZ
        push_cast at hR
        linarith
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hdu, hdv, hω]; exact hreal
      · rw [hdu, hdv, hω]; linarith
    · intro ht
      have h1 := ht _ _ hl
      rw [hdu, hdv, hω] at h1
      have hR : (((-su - sv - 2 * winst.2.getD i.val 0 : ℤ)) : ℝ) = 0 := by
        push_cast; linarith
      have hZ : -su - sv - 2 * winst.2.getD i.val 0 = 0 := by exact_mod_cast hR
      exact hZ
  have htIdxs_nodup : tIdxs.Nodup := List.Nodup.filter _ List.nodup_range
  have htIdxs_mem : ∀ k : ℕ, k ∈ tIdxs ↔
      ∃ h : k < winst.1.2.length, isTightEdge I.graph ω y ⟨k, h⟩ := by
    intro k
    unfold tIdxs mwTightIdxs
    simp only [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hk, ht⟩; exact ⟨hk, (hTight_iff ⟨k, hk⟩).mp ht⟩
    · rintro ⟨hk, ht⟩; exact ⟨hk, (hTight_iff ⟨k, hk⟩).mpr ht⟩
  have htIdxs_lt : ∀ t : Fin tIdxs.length, tIdxs[t] < winst.1.2.length := fun t =>
    ((htIdxs_mem tIdxs[t]).mp (List.getElem_mem t.isLt)).1
  have htEnc_len : tEnc.2.length = tIdxs.length := by simp [tEnc, mwTightEnc, tIdxs]
  have htEnc_get : ∀ t : Fin tEnc.2.length,
      tEnc.2[t] = winst.1.2[tIdxs[t.val]'(by omega)]'(htIdxs_lt ⟨t.val, by omega⟩) := by
    intro t
    have hstep : tEnc.2[t] = winst.1.2.getD (tIdxs[t.val]'(by omega)) defaultEncEdge := by
      change (mwTightEnc winst dual).2[t.val]'t.isLt = _
      simp only [mwTightEnc, List.getElem_map]; rfl
    rw [hstep]
    exact getD_of_lt _ _ (htIdxs_lt ⟨t.val, by omega⟩)
  have hTv : tEnc.Valid := by
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun w t₁ t₂ hi₁ hi₂ hne => ?_⟩
    · rw [htEnc_get t]
      exact hv.endpoints_lt ⟨tIdxs[t.val]'(by omega), htIdxs_lt ⟨t.val, by omega⟩⟩
    · rw [htEnc_get t]
      exact hv.loopless ⟨tIdxs[t.val]'(by omega), htIdxs_lt ⟨t.val, by omega⟩⟩
    · rw [htEnc_get t]
      exact hv.pref_pos ⟨tIdxs[t.val]'(by omega), htIdxs_lt ⟨t.val, by omega⟩⟩
    · rw [htEnc_get t₁] at hi₁ ⊢; rw [htEnc_get t₂] at hi₂ ⊢
      have hne_idx : (⟨tIdxs[t₁.val]'(by omega), htIdxs_lt ⟨t₁.val, by omega⟩⟩ :
          Fin winst.1.2.length) ≠
          ⟨tIdxs[t₂.val]'(by omega), htIdxs_lt ⟨t₂.val, by omega⟩⟩ := by
        intro heq
        have hv' : tIdxs[t₁.val]'(by omega) = tIdxs[t₂.val]'(by omega) := congrArg Fin.val heq
        exact hne (Fin.ext ((List.Nodup.getElem_inj_iff htIdxs_nodup).mp hv'))
      exact hv.pref_strict w _ _ hi₁ hi₂ hne_idx
  -- Bijection between `Fin tEnc.2.length` and `TightEdge I.graph ω y`.
  let toTight : Fin tEnc.2.length → TightEdge I.graph ω y := fun t =>
    let ht := (htIdxs_mem (tIdxs[t.val]'(by omega))).mp (List.getElem_mem (by omega))
    ⟨⟨tIdxs[t.val]'(by omega), ht.1⟩, ht.2⟩
  have htoTight_bij : Function.Bijective toTight := by
    constructor
    · intro t₁ t₂ h
      have hv' : tIdxs[t₁.val]'(by omega) = tIdxs[t₂.val]'(by omega) :=
        congrArg (fun x => x.1.val) h
      exact Fin.ext ((List.Nodup.getElem_inj_iff htIdxs_nodup).mp hv')
    · rintro ⟨i, hi⟩
      have hmem : i.val ∈ tIdxs := (htIdxs_mem i.val).mpr ⟨i.isLt, hi⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨j, by omega⟩, Subtype.ext (Fin.ext hjeq)⟩
  let eTightIso : Fin tEnc.2.length ≃ TightEdge I.graph ω y :=
    Equiv.ofBijective toTight htoTight_bij
  -- Transport `algCritPRIProj_exists_stable` from `tEnc` to `tightInstance I ω y`.
  obtain ⟨M'T, hM'T_half, hM'T_stab, hprojT⟩ :=
    algCritPRIProj_exists_stable (tEnc, isCrit) hTv
  let IT : StrictRoommatesInstance (Fin winst.1.1) (Fin tEnc.2.length) := tEnc.toInstance hTv
  let orientT : Fin tEnc.2.length → Fin winst.1.1 := strictEncOrient tEnc hTv
  let ITight := tightInstance I ω y
  let orientTight : TightEdge I.graph ω y → Fin winst.1.1 :=
    fun e => ⟨(winst.1.2[e.1]).1.1, (hv.endpoints_lt e.1).1⟩
  have horientTight : ∀ e, ITight.graph.Inc e (orientTight e) := fun e => by
    have hl := winst.1.toInstance_isLink hv e.1
    exact inc_left_of_isLink ((tightInstance_isLink I ω y).mpr hl)
  have horient_eq : ∀ t : Fin tEnc.2.length, orientT t = orientTight (eTightIso t) := fun t => by
    apply Fin.ext; change (tEnc.2[t]).1.1 = (winst.1.2[(eTightIso t).1]).1.1
    rw [htEnc_get t]; rfl
  have hlinkT : ∀ (t : Fin tEnc.2.length) (u v : Fin winst.1.1),
      IT.graph.IsLink t u v ↔ ITight.graph.IsLink (eTightIso t) u v := fun t u v => by
    rw [tightInstance_isLink, Multigraph.isLink_iff, Multigraph.isLink_iff]
    have hl1 := tEnc.toInstance_isLink hTv t
    have hl2 := winst.1.toInstance_isLink hv (eTightIso t).1
    rw [Multigraph.isLink_iff] at hl1 hl2
    have hgt := htEnc_get t
    have hu : (tEnc.2[t]).1.1 = (winst.1.2[(eTightIso t).1]).1.1 := by rw [hgt]; rfl
    have hv' : (tEnc.2[t]).1.2 = (winst.1.2[(eTightIso t).1]).1.2 := by rw [hgt]; rfl
    change (tEnc.toInstance hTv).graph.ends t = s(u, v) ↔
      (winst.1.toInstance hv).graph.ends (eTightIso t).1 = s(u, v)
    rw [hl1, hl2]; simp only [hu, hv']; exact Iff.rfl
  have hprefT : ∀ (w : Fin winst.1.1) (t : Fin tEnc.2.length),
      IT.graph.Inc t w → IT.pref w t = ITight.pref w (eTightIso t) := fun w t hinc => by
    have hinc1 := (tEnc.toInstance_inc_iff hTv t w).mp hinc
    have hinc2 : edgeInc (winst.1.2[(eTightIso t).1]) w.val = true := by
      rw [htEnc_get t] at hinc1; exact hinc1
    rw [tightInstance_pref_eq, tEnc.toInstance_pref_of_inc hTv hinc1,
      winst.1.toInstance_pref_of_inc hv hinc2, htEnc_get t]
    rfl
  -- Transport `CritCopy` along `(eTightIso, hCrit_eq)`.
  have hCcard : CT.card = (critVertices y).card := congrArg Finset.card hCrit_eq
  let cIso : CritCopy IT.graph CT orientT ≃
      CritCopy ITight.graph (critVertices y) orientTight :=
    { toFun := fun c =>
        ⟨(eTightIso c.1.1, ⟨c.1.2.val, by omega⟩), by
          have hval := c.2
          rw [validCritCopy_iff] at hval ⊢
          simp only [critShift_eq] at hval ⊢
          have hoth1 : otherEnd IT.graph c.1.1 (orientT c.1.1) =
              otherEnd ITight.graph (eTightIso c.1.1) (orientTight (eTightIso c.1.1)) := by
            have hl1 : IT.graph.IsLink c.1.1 (orientT c.1.1)
                (otherEnd IT.graph c.1.1 (orientT c.1.1)) :=
              isLink_otherEnd (inc_left_of_isLink (tEnc.toInstance_isLink hTv c.1.1))
            have hl2 := (hlinkT c.1.1 _ _).mp hl1
            set oe := otherEnd IT.graph c.1.1 (orientT c.1.1)
            rw [horient_eq c.1.1] at hl2
            exact (otherEnd_eq_of_isLink hl2).symm
          rcases hval with h0 | ⟨hlt, hu⟩ | ⟨hgt, hv'⟩
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl ⟨by omega, by rw [← horient_eq c.1.1, ← hCrit_eq]; exact hu⟩)
          · exact Or.inr (Or.inr ⟨by omega, by rw [← hoth1, ← hCrit_eq]; exact hv'⟩)⟩
      invFun := fun c =>
        ⟨(eTightIso.symm c.1.1, ⟨c.1.2.val, by omega⟩), by
          have hval := c.2
          rw [validCritCopy_iff] at hval ⊢
          simp only [critShift_eq] at hval ⊢
          have hoth2 : otherEnd IT.graph (eTightIso.symm c.1.1)
              (orientT (eTightIso.symm c.1.1)) =
              otherEnd ITight.graph c.1.1 (orientTight c.1.1) := by
            have hl1 : IT.graph.IsLink (eTightIso.symm c.1.1)
                (orientT (eTightIso.symm c.1.1))
                (otherEnd IT.graph (eTightIso.symm c.1.1)
                  (orientT (eTightIso.symm c.1.1))) :=
              isLink_otherEnd (inc_left_of_isLink (tEnc.toInstance_isLink hTv _))
            have hl2 := (hlinkT (eTightIso.symm c.1.1) _ _).mp hl1
            set oe := otherEnd IT.graph (eTightIso.symm c.1.1) (orientT (eTightIso.symm c.1.1))
            rw [horient_eq, eTightIso.apply_symm_apply] at hl2
            exact (otherEnd_eq_of_isLink hl2).symm
          have hor := horient_eq (eTightIso.symm c.1.1)
          rw [eTightIso.apply_symm_apply] at hor
          rcases hval with h0 | ⟨hlt, hu⟩ | ⟨hgt, hv'⟩
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl ⟨by omega, by rw [hor, hCrit_eq]; exact hu⟩)
          · exact Or.inr (Or.inr ⟨by omega, by rw [hoth2, hCrit_eq]; exact hv'⟩)⟩
      left_inv := fun c => Subtype.ext (Prod.ext (eTightIso.symm_apply_apply _) (Fin.ext rfl))
      right_inv := fun c => Subtype.ext (Prod.ext (eTightIso.apply_symm_apply _) (Fin.ext rfl)) }
  have hcLevel : ∀ (w : Fin winst.1.1) (c : CritCopy IT.graph CT orientT),
      critLevel orientT w c = critLevel orientTight w (cIso c) := fun w c => by
    by_cases hw : w = orientT c.1.1
    · have hw' : w = orientTight (eTightIso c.1.1) := by rwa [← horient_eq]
      rw [critLevel_of_eq orientT hw, critLevel_of_eq orientTight hw']
      simp only [critShift_eq, cIso, Equiv.coe_fn_mk]; omega
    · have hw' : w ≠ orientTight (eTightIso c.1.1) := by rwa [← horient_eq]
      rw [critLevel_of_ne orientT hw, critLevel_of_ne orientTight hw']
      simp only [critShift_eq, cIso, Equiv.coe_fn_mk]; omega
  have hclink : ∀ (c : CritCopy IT.graph CT orientT) (u v : Fin winst.1.1),
      (critCopyInstance IT CT orientT).graph.IsLink c u v ↔
        (critCopyInstance ITight (critVertices y) orientTight).graph.IsLink (cIso c) u v := by
    intro c u v
    rw [critCopyInstance_isLink, critCopyInstance_isLink]
    exact hlinkT c.1.1 u v
  have hcord : ∀ (w : Fin winst.1.1) (c₁ c₂ : CritCopy IT.graph CT orientT),
      (critCopyInstance IT CT orientT).graph.Inc c₁ w →
      (critCopyInstance IT CT orientT).graph.Inc c₂ w →
      ((critCopyInstance IT CT orientT).pref w c₁ < (critCopyInstance IT CT orientT).pref w c₂ ↔
        (critCopyInstance ITight (critVertices y) orientTight).pref w (cIso c₁) <
          (critCopyInstance ITight (critVertices y) orientTight).pref w (cIso c₂)) := by
    intro w c₁ c₂ h1 h2
    have h1' : IT.graph.Inc c₁.1.1 w := (critCopyInstance_inc ..).mp h1
    have h2' : IT.graph.Inc c₂.1.1 w := (critCopyInstance_inc ..).mp h2
    have hp1 := hprefT w c₁.1.1 h1'
    have hp2 := hprefT w c₂.1.1 h2'
    have hl1 := hcLevel w c₁
    have hl2 := hcLevel w c₂
    constructor
    · intro hlt
      have hle := critCopyInstance_level_le_of_pref_le IT CT orientT (le_of_lt hlt)
      rcases lt_or_eq_of_le hle with hl | hl
      · exact critCopyInstance_pref_lt_of_level_lt ITight (critVertices y) orientTight
          (by rw [← hl1, ← hl2]; exact hl)
      · have hle_p := critCopyInstance_pref_le_of_same_level IT CT orientT hl.symm (le_of_lt hlt)
        have hne_e : c₁.1.1 ≠ c₂.1.1 := fun he =>
          lt_irrefl _ ((critCopy_eq_of_edge_level he hl) ▸ hlt)
        have hlt_p : IT.pref w c₁.1.1 < IT.pref w c₂.1.1 :=
          lt_of_le_of_ne hle_p (IT.pref_strict w c₁.1.1 c₂.1.1 h1' h2' hne_e)
        by_contra hge
        have hle' := critCopyInstance_pref_le_of_same_level ITight (critVertices y) orientTight
          (by rw [← hl1, ← hl2, hl]) (not_lt.mp hge)
        change ITight.pref w (eTightIso c₂.1.1) ≤ ITight.pref w (eTightIso c₁.1.1) at hle'
        linarith
    · intro hlt
      have hle := critCopyInstance_level_le_of_pref_le ITight (critVertices y) orientTight
        (le_of_lt hlt)
      rcases lt_or_eq_of_le hle with hl | hl
      · exact critCopyInstance_pref_lt_of_level_lt IT CT orientT
          (by rw [hl1, hl2]; exact hl)
      · have hle_p := critCopyInstance_pref_le_of_same_level ITight (critVertices y) orientTight
          hl.symm (le_of_lt hlt)
        have hne_e : (cIso c₁).1.1 ≠ (cIso c₂).1.1 := fun he =>
          lt_irrefl _ ((critCopy_eq_of_edge_level he hl) ▸ hlt)
        have hne_e' : c₁.1.1 ≠ c₂.1.1 := fun he => hne_e (by simp [cIso, he])
        have hlt_p : IT.pref w c₁.1.1 < IT.pref w c₂.1.1 := by
          change ITight.pref w (eTightIso c₁.1.1) ≤ ITight.pref w (eTightIso c₂.1.1) at hle_p
          exact lt_of_le_of_ne (by linarith) (IT.pref_strict w c₁.1.1 c₂.1.1 h1' h2' hne_e')
        by_contra hge
        have hle' := critCopyInstance_pref_le_of_same_level IT CT orientT
          (by rw [hl1, hl2, hl]) (not_lt.mp hge)
        linarith
  obtain ⟨hM''_half, hM''_stab⟩ :=
    StrictRoommatesInstance.isWeaklyStable_of_orderIso cIso hclink hcord hM'T_half hM'T_stab
  let M'' : CritCopy ITight.graph (critVertices y) orientTight → ℝ := fun c => M'T (cIso.symm c)
  have hproj_eq : decodeHalfMatching winst.1.2.length (algMaxWeightPRI winst) =
      extendTight I.graph ω y (metaProjection critCopyProj M'') := by
    funext i
    rw [decodeHalfMatching_eq]
    unfold algMaxWeightPRI mwExtend
    dsimp only
    rw [getD_of_lt _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range,
      unaryListSum_eq_sum, sum_map_range_eq_finset, Nat.cast_sum, Finset.sum_div]
    by_cases ht : isTightEdge I.graph ω y i
    · rw [extendTight_of_tight _ ht]
      have hmem : i.val ∈ tIdxs := (htIdxs_mem i.val).mpr ⟨i.isLt, ht⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      have hsum_s : ∑ t : Fin tIdxs.length,
          ((if tIdxs.getD t.val 0 == i.val then
              (algCritPRIProj (tEnc, isCrit)).getD t.val 0 else 0 : ℕ) : ℝ) / 2 =
          decodeHalfMatching tEnc.2.length (algCritPRIProj (tEnc, isCrit)) ⟨j, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · rw [getD_of_lt _ _ hj, hjeq]; simp [decodeHalfMatching_eq]
        · intro t _ hne
          rw [getD_of_lt _ _ t.isLt]
          have hne_v : tIdxs[t.val]'t.isLt ≠ i.val := by
            rw [← hjeq]; intro h
            exact hne (Fin.ext ((List.Nodup.getElem_inj_iff htIdxs_nodup).mp h))
          have hbf : ((tIdxs[t.val]'t.isLt) == i.val) = false := beq_false_of_ne hne_v
          simp [hbf]
        · intro h; exact absurd (Finset.mem_univ _) h
      change ∑ t : Fin tIdxs.length,
          ((if tIdxs.getD t.val 0 == i.val then
              (algCritPRIProj (tEnc, isCrit)).getD t.val 0 else 0 : ℕ) : ℝ) / 2 = _
      rw [hsum_s, hprojT, metaProjection_eq, metaProjection_eq]
      have heq_t : eTightIso ⟨j, by omega⟩ = ⟨i, ht⟩ := Subtype.ext (Fin.ext hjeq)
      refine Finset.sum_bij (fun c _ => cIso c)
        (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 : c.1.1 = ⟨j, by dsimp only; omega⟩ := (Finset.mem_filter.mp hc).2
          change eTightIso c.1.1 = ⟨i, ht⟩
          rw [h1, heq_t]⟩)
        (fun _ _ _ _ h => cIso.injective h)
        (fun c hc => ⟨cIso.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 : c.1.1 = ⟨i, ht⟩ := (Finset.mem_filter.mp hc).2
          change eTightIso.symm c.1.1 = ⟨j, by omega⟩
          rw [h1, ← heq_t, eTightIso.symm_apply_apply]⟩, cIso.apply_symm_apply c⟩)
        (fun c _ => congrArg M'T (cIso.symm_apply_apply c).symm)
    · rw [extendTight_of_not_tight _ ht]
      change ∑ t : Fin tIdxs.length,
          ((if tIdxs.getD t.val 0 == i.val then
              (algCritPRIProj (tEnc, isCrit)).getD t.val 0 else 0 : ℕ) : ℝ) / 2 = 0
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [getD_of_lt _ _ t.isLt]
      have hne_v : tIdxs[t.val]'t.isLt ≠ i.val := by
        intro h
        have hmem : i.val ∈ tIdxs := h ▸ List.getElem_mem t.isLt
        exact ht ((htIdxs_mem i.val).mp hmem).2
      have hbf : ((tIdxs[t.val]'t.isLt) == i.val) = false := beq_false_of_ne hne_v
      simp [hbf]
  rw [hproj_eq]
  exact corollary1_maxWeight_of_dual_and_stable I ω hy_opt horientTight hM''_half hM''_stab

end AlgMaxWeightPRI

end Papers.arxiv_2409_16173
