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

public import Papers.arxiv_2409_16173.Defs
public import Papers.arxiv_2409_16173.TanAlgorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Executable List-Encoded Tan's Algorithm and Polynomial-Time Certificate (`tanList`)

Implements a fully executable, list-encoded version of Tan's (1991) / Cechlárová–Fleiner's (2005)
two-phase stable half-matching algorithm (`tanList`) on multigraphs with strict binary-encoded
integer preferences (`encIntBin`) and unary vertex indices (`encUnary`), and proves:

- `tanList_polyTime`: `Turing.MultiTapeTM.ComputableInPolyTime tanList encStrictEnc
  (encList encUnary)`.

Semantic soundness (`tanList_sound`) is proved in `PolyTimeTanSound.lean`.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics Turing.MultiTapeTM

/-! ### Encoded Strict Roommates Instances -/

section StrictEncoding

/-- Encoded edge `((u, v), (p_u, p_v))` with vertex indices `u, v : ℕ` and strict endpoint
preference valuations `p_u, p_v : ℤ`. -/
abbrev EncEdge := (ℕ × ℕ) × (ℤ × ℤ)

/-- Encoded strict roommates instance `(n, edges)` on vertex set `Fin n` and edge set
`Fin edges.length`. -/
abbrev StrictEnc := ℕ × List EncEdge

/-- Bit-string encoding for an encoded edge: unary endpoints and binary integer preferences. -/
abbrev encStrictEdge : EncEdge ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encIntBin encIntBin)

/-- Bit-string encoding for a strict roommates instance `(n, edges)`. -/
abbrev encStrictEnc : StrictEnc ↪ List Bool :=
  encPair encUnary (encList encStrictEdge)

/-- Fallback edge value used for totalized `List.getD` indexing. -/
@[expose] def defaultEncEdge : EncEdge := ((0, 0), (0, 0))

/-- Decides whether encoded edge `e` is incident to vertex `w`. -/
@[expose] def edgeInc (e : EncEdge) (w : ℕ) : Bool :=
  (e.1.1 == w) || (e.1.2 == w)

/-- Returns the opposite endpoint of encoded edge `e` from vertex `w`. -/
@[expose] def edgeOther (e : EncEdge) (w : ℕ) : ℕ :=
  if e.1.1 == w then e.1.2 else e.1.1

/-- Returns vertex `w`'s integer preference valuation for encoded edge `e`. -/
@[expose] def edgePref (e : EncEdge) (w : ℕ) : ℤ :=
  if e.1.1 == w then e.2.1 else e.2.2

/-- Validity predicate for an encoded strict roommates instance `inst = (n, edges)`: loopless
multigraph on `Fin n`, positive endpoint preferences, and strict ordering at every vertex. -/
structure StrictEnc.Valid (inst : StrictEnc) : Prop where
  /-- Both endpoints of every edge lie in `Fin inst.1`. -/
  endpoints_lt : ∀ i : Fin inst.2.length, (inst.2[i]).1.1 < inst.1 ∧ (inst.2[i]).1.2 < inst.1
  /-- Every edge has distinct endpoints (loopless multigraph). -/
  loopless : ∀ i : Fin inst.2.length, (inst.2[i]).1.1 ≠ (inst.2[i]).1.2
  /-- Every edge has strictly positive preference at both endpoints (preferred to `∅`). -/
  pref_pos : ∀ i : Fin inst.2.length, 0 < (inst.2[i]).2.1 ∧ 0 < (inst.2[i]).2.2
  /-- Distinct edges incident to a vertex have distinct integer preferences. -/
  pref_strict : ∀ (w : Fin inst.1) (i j : Fin inst.2.length),
    edgeInc inst.2[i] w.val = true → edgeInc inst.2[j] w.val = true → i ≠ j →
    edgePref inst.2[i] w.val ≠ edgePref inst.2[j] w.val

/-- Decoded `StrictRoommatesInstance` associated with a valid `StrictEnc`. -/
def StrictEnc.toInstance (inst : StrictEnc) (hv : inst.Valid) :
    StrictRoommatesInstance (Fin inst.1) (Fin inst.2.length) where
  graph := {
    ends := fun i =>
      s(⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩, ⟨(inst.2[i]).1.2, (hv.endpoints_lt i).2⟩)
  }
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro i
    simp only [Sym2.mk_isDiag_iff, Fin.ext_iff]
    exact hv.loopless i
  pref := fun w i =>
    if edgeInc inst.2[i] w.val then (edgePref inst.2[i] w.val : ℝ) else 0
  pref_nonneg := fun w i _ => by
    have hpos := hv.pref_pos i
    unfold edgePref
    split_ifs
    · exact_mod_cast le_of_lt hpos.1
    · exact_mod_cast le_of_lt hpos.2
    · exact le_refl 0
  prefEmpty := fun _ => 0
  prefEmpty_nonpos := fun _ => le_refl 0
  pref_strict := fun w i j hi hj hne => by
    have hii : edgeInc inst.2[i] w.val = true := by
      have hm := (Multigraph.inc_iff _).mp hi
      simp only [Sym2.mem_iff, Fin.ext_iff] at hm
      simp only [edgeInc, Bool.or_eq_true, beq_iff_eq]
      rcases hm with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have hjj : edgeInc inst.2[j] w.val = true := by
      have hm := (Multigraph.inc_iff _).mp hj
      simp only [Sym2.mem_iff, Fin.ext_iff] at hm
      simp only [edgeInc, Bool.or_eq_true, beq_iff_eq]
      rcases hm with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    simp only [hii, hjj, ↓reduceIte]
    exact_mod_cast hv.pref_strict w i j hii hjj hne
  prefEmpty_lt_pref := fun w i hi => by
    have hii : edgeInc inst.2[i] w.val = true := by
      have hm := (Multigraph.inc_iff _).mp hi
      simp only [Sym2.mem_iff, Fin.ext_iff] at hm
      simp only [edgeInc, Bool.or_eq_true, beq_iff_eq]
      rcases hm with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have hpos := hv.pref_pos i
    simp only [hii, ↓reduceIte, edgePref]
    split_ifs
    · exact_mod_cast hpos.1
    · exact_mod_cast hpos.2

/-- Decodes a list of doubled half-matching weights `w[i] ∈ {0, 1, 2}` to `Fin m → ℝ` via
`i ↦ (w.getD i 0 : ℝ) / 2`. -/
noncomputable def decodeHalfMatching (m : ℕ) (w : List ℕ) (i : Fin m) : ℝ :=
  (w.getD i.val 0 : ℝ) / 2

theorem decodeHalfMatching_eq (m : ℕ) (w : List ℕ) (i : Fin m) :
    decodeHalfMatching m w i = (w.getD i.val 0 : ℝ) / 2 := by rfl

theorem StrictEnc.toInstance_isLink (inst : StrictEnc) (hv : inst.Valid) (i : Fin inst.2.length) :
    (inst.toInstance hv).graph.IsLink i
      ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩ ⟨(inst.2[i]).1.2, (hv.endpoints_lt i).2⟩ := by
  rw [Multigraph.isLink_iff]
  rfl

theorem StrictEnc.toInstance_inc_iff (inst : StrictEnc) (hv : inst.Valid)
    (i : Fin inst.2.length) (w : Fin inst.1) :
    (inst.toInstance hv).graph.Inc i w ↔ edgeInc inst.2[i] w.val = true := by
  rw [Multigraph.inc_iff]
  change w ∈ s(⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩,
    ⟨(inst.2[i]).1.2, (hv.endpoints_lt i).2⟩) ↔ _
  simp only [Sym2.mem_iff, Fin.ext_iff, edgeInc, Bool.or_eq_true, beq_iff_eq]
  exact ⟨fun h => h.elim (fun a => Or.inl a.symm) (fun a => Or.inr a.symm),
    fun h => h.elim (fun a => Or.inl a.symm) (fun a => Or.inr a.symm)⟩

theorem StrictEnc.toInstance_pref_of_inc (inst : StrictEnc) (hv : inst.Valid)
    {i : Fin inst.2.length} {w : Fin inst.1} (hinc : edgeInc inst.2[i] w.val = true) :
    (inst.toInstance hv).pref w i = (edgePref inst.2[i] w.val : ℝ) := by
  change (if edgeInc inst.2[i] w.val = true then (edgePref inst.2[i] w.val : ℝ) else 0) = _
  simp only [hinc, ↓reduceIte]

end StrictEncoding

/-! ### Executable List-Encoded Tan's Algorithm -/

section TanExecutable

/-- List of indices of surviving edges incident to vertex `w` under edge bitmask `mask`. -/
@[expose] def survIdxs (inst : StrictEnc) (mask : List Bool) (w : ℕ) : List ℕ :=
  (List.range inst.2.length).filter fun i =>
    mask.getD i false && edgeInc (inst.2.getD i defaultEncEdge) w

/-- Single fold step choosing the maximum (`maximize = true`) or minimum (`maximize = false`)
preferred edge index at vertex `w`. -/
@[expose] def bestIdxStep (maximize : Bool) (inst : StrictEnc) (w : ℕ)
    (acc : Option ℕ) (i : ℕ) : Option ℕ :=
  acc.elim (some i) fun j =>
    let pi := edgePref (inst.2.getD i defaultEncEdge) w
    let pj := edgePref (inst.2.getD j defaultEncEdge) w
    if (if maximize then decide (pj < pi) else decide (pi < pj)) then some i else some j

/-- Best (`maximize = true`) or worst (`maximize = false`) edge index in `idxs` at vertex `w`. -/
@[expose] def bestIdx (maximize : Bool) (inst : StrictEnc) (w : ℕ) (idxs : List ℕ) : Option ℕ :=
  idxs.foldl (bestIdxStep maximize inst w) none

/-- Most preferred surviving edge index of vertex `w`. -/
@[expose] def firstIdx (inst : StrictEnc) (mask : List Bool) (w : ℕ) : Option ℕ :=
  bestIdx true inst w (survIdxs inst mask w)

/-- Least preferred surviving edge index of vertex `w`. -/
@[expose] def lastIdx (inst : StrictEnc) (mask : List Bool) (w : ℕ) : Option ℕ :=
  bestIdx false inst w (survIdxs inst mask w)

/-- Second most preferred surviving edge index of vertex `w`. -/
@[expose] def secondIdx (inst : StrictEnc) (mask : List Bool) (w : ℕ) : Option ℕ :=
  (firstIdx inst mask w).elim none fun f =>
    bestIdx true inst w ((survIdxs inst mask w).filter (· != f))

/-- Tests whether surviving edge `i` is strictly dominated at some endpoint `w` by another vertex
`x`'s first surviving edge. -/
@[expose] def isDominatedByFirst (inst : StrictEnc) (mask : List Bool) (i : ℕ) : Bool :=
  mask.getD i false &&
    (List.range inst.1).any fun x =>
      (firstIdx inst mask x).elim false fun f =>
        let ef := inst.2.getD f defaultEncEdge
        let ei := inst.2.getD i defaultEncEdge
        let w := edgeOther ef x
        edgeInc ei w && decide (edgePref ei w < edgePref ef w)

/-- One Phase-1 reduction step: deletes the first edge dominated by a neighbor's first choice, or
leaves `mask` unchanged if `FirstLast` already holds. -/
@[expose] def phase1Step (inst : StrictEnc) (mask : List Bool) : List Bool :=
  ((List.range inst.2.length).find? (isDominatedByFirst inst mask)).elim mask fun i₀ =>
    (List.range inst.2.length).map fun i => mask.getD i false && (i != i₀)

/-- Phase 1 of Tan's algorithm: iterates `phase1Step` `|E|` times from the all-`true` mask. -/
@[expose] def tanPhase1 (inst : StrictEnc) : List Bool :=
  (phase1Step inst)^[inst.2.length] (List.replicate inst.2.length true)

/-- Deterministic pointer step `x ↦ otherEnd (last (otherEnd (second x) x))` along a Phase-2
rotation walk. -/
@[expose] def rotNextV (inst : StrictEnc) (mask : List Bool) (x : ℕ) : ℕ :=
  (secondIdx inst mask x).elim x fun b =>
    let y := edgeOther (inst.2.getD b defaultEncEdge) x
    (lastIdx inst mask y).elim x fun a =>
      edgeOther (inst.2.getD a defaultEncEdge) y

/-- Single step prepending the next vertex along a rotation walk (stored in reverse order). -/
@[expose] def rotWalkStep (inst : StrictEnc) (mask : List Bool) (revSeq : List ℕ) : List ℕ :=
  rotNextV inst mask (revSeq.headD 0) :: revSeq

/-- Forward rotation walk of length `inst.1 + 1` starting at vertex `u₀`. -/
@[expose] def rotWalk (inst : StrictEnc) (mask : List Bool) (u₀ : ℕ) : List ℕ :=
  ((rotWalkStep inst mask)^[inst.1] [u₀]).reverse

/-- Extracts the minimal repeating cycle `[seq[p], ..., seq[q - 1]]` from a vertex sequence. -/
@[expose] def extractCycle (seq : List ℕ) : List ℕ :=
  let qOpt := (List.range seq.length).find? fun q =>
    (List.range q).any fun p => seq.getD p 0 == seq.getD q 0
  qOpt.elim [] fun q =>
    let pOpt := (List.range q).find? fun p => seq.getD p 0 == seq.getD q 0
    pOpt.elim [] fun p => (seq.drop p).take (q - p)

/-- Eliminates all edges dominated by the rotation cycle `cycle` at the partner vertices
`y(x) = otherEnd (second x) x`. -/
@[expose] def elimCycle (inst : StrictEnc) (mask : List Bool) (cycle : List ℕ) : List Bool :=
  (List.range inst.2.length).map fun i =>
    mask.getD i false &&
      !(cycle.any fun x =>
        (secondIdx inst mask x).elim false fun b =>
          let eb := inst.2.getD b defaultEncEdge
          let y := edgeOther eb x
          let ei := inst.2.getD i defaultEncEdge
          edgeInc ei y && decide (edgePref ei y < edgePref eb y))

/-- One Phase-2 reduction step: if some vertex has surviving degree `≥ 3`, extracts and eliminates
the non-singular rotation reachable from the first such vertex; otherwise leaves `mask` fixed. -/
@[expose] def phase2Step (inst : StrictEnc) (mask : List Bool) : List Bool :=
  let uOpt := (List.range inst.1).find? fun u => decide (3 ≤ (survIdxs inst mask u).length)
  uOpt.elim mask fun u₀ => elimCycle inst mask (extractCycle (rotWalk inst mask u₀))

/-- Phase 2 of Tan's algorithm: iterates `phase2Step` `|E|` times from `mask₀`. -/
@[expose] def tanPhase2 (inst : StrictEnc) (mask₀ : List Bool) : List Bool :=
  (phase2Step inst)^[inst.2.length] mask₀

/-- Extracts doubled half-matching weights (`0`, `1` for `1/2`, or `2` for `1`) from the final
surviving edge mask. -/
@[expose] def extractHalfMatching (inst : StrictEnc) (mask : List Bool) : List ℕ :=
  (List.range inst.2.length).map fun i =>
    if !mask.getD i false then 0
    else if (survIdxs inst mask (inst.2.getD i defaultEncEdge).1.1).length == 1 then 2
    else 1

/-- Complete executable Tan's algorithm returning doubled half-matching weights `∈ {0, 1, 2}` for
each edge of `inst`. -/
@[expose] def tanList (inst : StrictEnc) : List ℕ :=
  extractHalfMatching inst (tanPhase2 inst (tanPhase1 inst))

/-- Characterization equation for `edgeInc`. -/
theorem edgeInc_eq (e : EncEdge) (w : ℕ) :
    edgeInc e w = ((e.1.1 == w) || (e.1.2 == w)) := by rfl

/-- Characterization equation for `edgeOther`. -/
theorem edgeOther_eq (e : EncEdge) (w : ℕ) :
    edgeOther e w = (if e.1.1 == w then e.1.2 else e.1.1) := by rfl

/-- Characterization equation for `edgePref`. -/
theorem edgePref_eq (e : EncEdge) (w : ℕ) :
    edgePref e w = (if e.1.1 == w then e.2.1 else e.2.2) := by rfl

/-- Characterization equation for `survIdxs`. -/
theorem survIdxs_eq (inst : StrictEnc) (mask : List Bool) (w : ℕ) :
    survIdxs inst mask w =
      (List.range inst.2.length).filter fun i =>
        mask.getD i false && edgeInc (inst.2.getD i defaultEncEdge) w := by rfl

/-- Characterization equation for `bestIdxStep`. -/
theorem bestIdxStep_eq (maximize : Bool) (inst : StrictEnc) (w : ℕ)
    (acc : Option ℕ) (i : ℕ) :
    bestIdxStep maximize inst w acc i =
      acc.elim (some i) fun j =>
        let pi := edgePref (inst.2.getD i defaultEncEdge) w
        let pj := edgePref (inst.2.getD j defaultEncEdge) w
        if (if maximize then decide (pj < pi) else decide (pi < pj)) then some i else some j := by
  rfl

/-- Characterization equation for `bestIdx`. -/
theorem bestIdx_eq (maximize : Bool) (inst : StrictEnc) (w : ℕ) (idxs : List ℕ) :
    bestIdx maximize inst w idxs = idxs.foldl (bestIdxStep maximize inst w) none := by rfl

/-- Characterization equation for `firstIdx`. -/
theorem firstIdx_eq (inst : StrictEnc) (mask : List Bool) (w : ℕ) :
    firstIdx inst mask w = bestIdx true inst w (survIdxs inst mask w) := by rfl

/-- Characterization equation for `lastIdx`. -/
theorem lastIdx_eq (inst : StrictEnc) (mask : List Bool) (w : ℕ) :
    lastIdx inst mask w = bestIdx false inst w (survIdxs inst mask w) := by rfl

/-- Characterization equation for `secondIdx`. -/
theorem secondIdx_eq (inst : StrictEnc) (mask : List Bool) (w : ℕ) :
    secondIdx inst mask w =
      (firstIdx inst mask w).elim none fun f =>
        bestIdx true inst w ((survIdxs inst mask w).filter (· != f)) := by rfl

/-- Characterization equation for `isDominatedByFirst`. -/
theorem isDominatedByFirst_eq (inst : StrictEnc) (mask : List Bool) (i : ℕ) :
    isDominatedByFirst inst mask i =
      (mask.getD i false &&
        (List.range inst.1).any fun x =>
          (firstIdx inst mask x).elim false fun f =>
            let ef := inst.2.getD f defaultEncEdge
            let ei := inst.2.getD i defaultEncEdge
            let w := edgeOther ef x
            edgeInc ei w && decide (edgePref ei w < edgePref ef w)) := by rfl

/-- Characterization equation for `phase1Step`. -/
theorem phase1Step_eq (inst : StrictEnc) (mask : List Bool) :
    phase1Step inst mask =
      ((List.range inst.2.length).find? (isDominatedByFirst inst mask)).elim mask fun i₀ =>
        (List.range inst.2.length).map fun i => mask.getD i false && (i != i₀) := by rfl

/-- Characterization equation for `rotNextV`. -/
theorem rotNextV_eq (inst : StrictEnc) (mask : List Bool) (x : ℕ) :
    rotNextV inst mask x =
      (secondIdx inst mask x).elim x fun b =>
        let y := edgeOther (inst.2.getD b defaultEncEdge) x
        (lastIdx inst mask y).elim x fun a =>
          edgeOther (inst.2.getD a defaultEncEdge) y := by rfl

/-- Characterization equation for `rotWalkStep`. -/
theorem rotWalkStep_eq (inst : StrictEnc) (mask : List Bool) (revSeq : List ℕ) :
    rotWalkStep inst mask revSeq = rotNextV inst mask (revSeq.headD 0) :: revSeq := by rfl

/-- Characterization equation for `extractCycle`. -/
theorem extractCycle_eq (seq : List ℕ) :
    extractCycle seq =
      let qOpt := (List.range seq.length).find? fun q =>
        (List.range q).any fun p => seq.getD p 0 == seq.getD q 0
      qOpt.elim [] fun q =>
        let pOpt := (List.range q).find? fun p => seq.getD p 0 == seq.getD q 0
        pOpt.elim [] fun p => (seq.drop p).take (q - p) := by rfl

/-- Characterization equation for `elimCycle`. -/
theorem elimCycle_eq (inst : StrictEnc) (mask : List Bool) (cycle : List ℕ) :
    elimCycle inst mask cycle =
      (List.range inst.2.length).map fun i =>
        mask.getD i false &&
          !(cycle.any fun x =>
            (secondIdx inst mask x).elim false fun b =>
              let eb := inst.2.getD b defaultEncEdge
              let y := edgeOther eb x
              let ei := inst.2.getD i defaultEncEdge
              edgeInc ei y && decide (edgePref ei y < edgePref eb y)) := by rfl

/-- Characterization equation for `phase2Step`. -/
theorem phase2Step_eq (inst : StrictEnc) (mask : List Bool) :
    phase2Step inst mask =
      let uOpt := (List.range inst.1).find? fun u => decide (3 ≤ (survIdxs inst mask u).length)
      uOpt.elim mask fun u₀ => elimCycle inst mask (extractCycle (rotWalk inst mask u₀)) := by rfl

/-- Characterization equation for `extractHalfMatching`. -/
theorem extractHalfMatching_eq (inst : StrictEnc) (mask : List Bool) :
    extractHalfMatching inst mask =
      (List.range inst.2.length).map fun i =>
        if !mask.getD i false then 0
        else if (survIdxs inst mask (inst.2.getD i defaultEncEdge).1.1).length == 1 then 2
        else 1 := by rfl

/-- Characterization equation for `tanList`. -/
theorem tanList_eq (inst : StrictEnc) :
    tanList inst = extractHalfMatching inst (tanPhase2 inst (tanPhase1 inst)) := by rfl

end TanExecutable

/-! ### Polynomial-Time Computability (`Turing.MultiTapeTM.ComputableInPolyTime`) -/

section PolyTimeProofs

private lemma getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma getD_of_ge {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem encList_bool_length_le (l : List Bool) :
    (encList encBool l).length ≤ 3 * l.length := by
  have h := length_encList_le encBool l (b := 1) (fun _ _ => le_refl 1)
  omega

private theorem edgeInc_polyTime :
    ComputableInPolyTime (fun p : EncEdge × ℕ => edgeInc p.1 p.2)
      (encPair encStrictEdge encUnary) encBool := by
  polytime [edgeInc]

private theorem edgeOther_polyTime :
    ComputableInPolyTime (fun p : EncEdge × ℕ => edgeOther p.1 p.2)
      (encPair encStrictEdge encUnary) encUnary := by
  polytime [edgeOther]

private theorem edgePref_polyTime :
    ComputableInPolyTime (fun p : EncEdge × ℕ => edgePref p.1 p.2)
      (encPair encStrictEdge encUnary) encIntBin := by
  polytime [edgePref]

private theorem survIdxs_polyTime :
    ComputableInPolyTime (fun p : (StrictEnc × List Bool) × ℕ => survIdxs p.1.1 p.1.2 p.2)
      (encPair (encPair encStrictEnc (encList encBool)) encUnary) (encList encUnary) := by
  have h1 := edgeInc_polyTime
  polytime [survIdxs]

private theorem pt_and {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  ComputableInPolyTime.bool_and.comp (hf.prod hg)

private theorem pt_intLt {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => decide (f x < g x)) encIn encBool :=
  ComputableInPolyTime.intBin_lt.comp (hf.prod hg)

private theorem pt_ite {γ β : Type} {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}
    {c : γ → Bool} {t f : γ → β}
    (hc : ComputableInPolyTime c encIn encBool)
    (ht : ComputableInPolyTime t encIn encB)
    (hf : ComputableInPolyTime f encIn encB) :
    ComputableInPolyTime (fun x => if c x then t x else f x) encIn encB :=
  ComputableInPolyTime.ite (encC := encBool) hc ht hf

private theorem pt_edgeGet {γ : Type} {encIn : γ ↪ List Bool}
    {es : γ → List EncEdge} {idx : γ → ℕ}
    (hes : ComputableInPolyTime es encIn (encList encStrictEdge))
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => (es x).getD (idx x) defaultEncEdge) encIn encStrictEdge :=
  ComputableInPolyTime.listGetDWithInput hes hidx defaultEncEdge

private theorem pt_edgeOther {γ : Type} {encIn : γ ↪ List Bool}
    {e : γ → EncEdge} {w : γ → ℕ}
    (he : ComputableInPolyTime e encIn encStrictEdge)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => edgeOther (e x) (w x)) encIn encUnary :=
  edgeOther_polyTime.comp (he.prod hw)

private theorem pt_edgeInc {γ : Type} {encIn : γ ↪ List Bool}
    {e : γ → EncEdge} {w : γ → ℕ}
    (he : ComputableInPolyTime e encIn encStrictEdge)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => edgeInc (e x) (w x)) encIn encBool :=
  edgeInc_polyTime.comp (he.prod hw)

private theorem pt_edgePref {γ : Type} {encIn : γ ↪ List Bool}
    {e : γ → EncEdge} {w : γ → ℕ}
    (he : ComputableInPolyTime e encIn encStrictEdge)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => edgePref (e x) (w x)) encIn encIntBin :=
  edgePref_polyTime.comp (he.prod hw)

private theorem bestIdxStep_polyTime (maximize : Bool) :
    ComputableInPolyTime
      (fun p : ((StrictEnc × ℕ) × Option ℕ) × ℕ => bestIdxStep maximize p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encStrictEnc encUnary) (encOption encUnary)) encUnary)
      (encOption encUnary) := by
  unfold bestIdxStep
  refine ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime) ?_
  cases maximize
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine pt_ite (pt_intLt ?_ ?_) (by polytime) (by polytime)
    · exact pt_edgePref (pt_edgeGet (by polytime) (by polytime)) (by polytime)
    · exact pt_edgePref (pt_edgeGet (by polytime) (by polytime)) (by polytime)
  · simp only [↓reduceIte]
    refine pt_ite (pt_intLt ?_ ?_) (by polytime) (by polytime)
    · exact pt_edgePref (pt_edgeGet (by polytime) (by polytime)) (by polytime)
    · exact pt_edgePref (pt_edgeGet (by polytime) (by polytime)) (by polytime)

private theorem bestIdx_polyTime_of {γ : Type} {encIn : γ ↪ List Bool} (maximize : Bool)
    {inst : γ → StrictEnc} {w : γ → ℕ} {idxs : γ → List ℕ}
    (hinst : ComputableInPolyTime inst encIn encStrictEnc)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hidxs : ComputableInPolyTime idxs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => bestIdx maximize (inst x) (w x) (idxs x))
      encIn (encOption encUnary) := by
  unfold bestIdx
  have hmem_fold : ∀ (x : γ) (l : List ℕ) (acc : Option ℕ),
      (∀ j, acc = some j → j ∈ idxs x) → (∀ i ∈ l, i ∈ idxs x) →
      ∀ j, l.foldl (bestIdxStep maximize (inst x) (w x)) acc = some j → j ∈ idxs x := by
    intro x l
    induction l with
    | nil => intro acc hacc _ j hj; exact hacc j hj
    | cons a l ih =>
      intro acc hacc hl j hj
      apply ih (bestIdxStep maximize (inst x) (w x) acc a) _
        (fun i hi => hl i (List.mem_cons_of_mem _ hi)) j hj
      intro k hk
      unfold bestIdxStep at hk
      cases acc with
      | none =>
        simp only [Option.elim_none, Option.some.injEq] at hk
        subst hk; exact hl a (List.mem_cons_self ..)
      | some m =>
        simp only [Option.elim_some] at hk
        by_cases hc : (if maximize then
            decide (edgePref ((inst x).2.getD m defaultEncEdge) (w x) <
              edgePref ((inst x).2.getD a defaultEncEdge) (w x))
          else
            decide (edgePref ((inst x).2.getD a defaultEncEdge) (w x) <
              edgePref ((inst x).2.getD m defaultEncEdge) (w x))) = true
        · simp only [hc] at hk
          injection hk with hk; subst hk; exact hl a (List.mem_cons_self ..)
        · simp only [hc] at hk
          injection hk with hk; subst hk; exact hacc m rfl
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encOption encUnary)
    (encL := encList encUnary) (encP := encPair encStrictEnc encUnary)
    (par := fun x => (inst x, w x)) (list := idxs) (init := fun _ => none)
    (step := fun p acc i => bestIdxStep maximize p.1 p.2 acc i)
    (hinst.prod hw) hidxs (.const none) (bestIdxStep_polyTime maximize)
    (B := fun x => (encList encUnary (idxs x)).length + 1)
    (hidxs.polyBounded_length.add (.const 1)) ?_
  intro x i _
  cases h : ((idxs x).take i).foldl (bestIdxStep maximize (inst x) (w x)) none with
  | none => simp [encOption_none]
  | some j =>
    have hj_mem : j ∈ idxs x :=
      hmem_fold x ((idxs x).take i) none (fun _ hc => nomatch hc)
        (fun k hk => List.mem_of_mem_take hk) j h
    have hle := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      (idxs x) j hj_mem
    simp only [encOption_some, List.length_cons]
    omega

private theorem firstIdx_polyTime :
    ComputableInPolyTime (fun p : (StrictEnc × List Bool) × ℕ => firstIdx p.1.1 p.1.2 p.2)
      (encPair (encPair encStrictEnc (encList encBool)) encUnary) (encOption encUnary) := by
  unfold firstIdx
  have hs := survIdxs_polyTime
  exact bestIdx_polyTime_of true (by polytime) (by polytime) hs

private theorem lastIdx_polyTime :
    ComputableInPolyTime (fun p : (StrictEnc × List Bool) × ℕ => lastIdx p.1.1 p.1.2 p.2)
      (encPair (encPair encStrictEnc (encList encBool)) encUnary) (encOption encUnary) := by
  unfold lastIdx
  have hs := survIdxs_polyTime
  exact bestIdx_polyTime_of false (by polytime) (by polytime) hs

private theorem secondIdx_polyTime :
    ComputableInPolyTime (fun p : (StrictEnc × List Bool) × ℕ => secondIdx p.1.1 p.1.2 p.2)
      (encPair (encPair encStrictEnc (encList encBool)) encUnary) (encOption encUnary) := by
  unfold secondIdx
  have hf := firstIdx_polyTime
  have hs := survIdxs_polyTime
  refine ComputableInPolyTime.optionElimWithInput hf (.const none) ?_
  refine bestIdx_polyTime_of true (by polytime) (by polytime) ?_
  exact ComputableInPolyTime.filterWithInput (by polytime)
    (ComputableInPolyTime.bne (encB := encUnary) (by polytime) (by polytime))

private theorem isDominatedByFirst_polyTime :
    ComputableInPolyTime
      (fun p : (StrictEnc × List Bool) × ℕ => isDominatedByFirst p.1.1 p.1.2 p.2)
      (encPair (encPair encStrictEnc (encList encBool)) encUnary) encBool := by
  have hf := firstIdx_polyTime
  unfold isDominatedByFirst
  refine pt_and (by polytime) ?_
  refine ComputableInPolyTime.anyWithInput (by polytime) ?_
  refine ComputableInPolyTime.optionElimWithInput (by polytime) (.const false) ?_
  refine pt_and ?_ (pt_intLt ?_ ?_)
  · exact pt_edgeInc (pt_edgeGet (by polytime) (by polytime))
      (pt_edgeOther (pt_edgeGet (by polytime) (by polytime)) (by polytime))
  · exact pt_edgePref (pt_edgeGet (by polytime) (by polytime))
      (pt_edgeOther (pt_edgeGet (by polytime) (by polytime)) (by polytime))
  · exact pt_edgePref (pt_edgeGet (by polytime) (by polytime))
      (pt_edgeOther (pt_edgeGet (by polytime) (by polytime)) (by polytime))

private theorem phase1Step_polyTime :
    ComputableInPolyTime (fun p : StrictEnc × List Bool => phase1Step p.1 p.2)
      (encPair encStrictEnc (encList encBool)) (encList encBool) := by
  have hd := isDominatedByFirst_polyTime
  polytime [phase1Step]

private theorem phase1Step_length (inst : StrictEnc) (mask : List Bool)
    (hlen : mask.length = inst.2.length) :
    (phase1Step inst mask).length = inst.2.length := by
  unfold phase1Step
  cases (List.range inst.2.length).find? (isDominatedByFirst inst mask) <;> simp [hlen]

private theorem tanPhase1_polyTime :
    ComputableInPolyTime tanPhase1 encStrictEnc (encList encBool) := by
  unfold tanPhase1
  have hstep := phase1Step_polyTime
  have hlen_iter : ∀ (inst : StrictEnc) (k : ℕ),
      ((phase1Step inst)^[k] (List.replicate inst.2.length true)).length = inst.2.length := by
    intro inst k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact phase1Step_length inst _ ih
  refine ComputableInPolyTime.iterateWith (encIn := encStrictEnc) (encState := encList encBool)
    (encPar := encStrictEnc) (par := fun inst => inst) (count := fun inst => inst.2.length)
    (init := fun inst => List.replicate inst.2.length true) (step := phase1Step)
    .id' (by polytime) (by polytime) hstep
    (bound := fun inst => 3 * (encStrictEnc inst).length)
    ((PolyBounded.const 3).mul .self) ?_
  intro inst k _
  have h1 := encList_bool_length_le ((phase1Step inst)^[k] (List.replicate inst.2.length true))
  rw [hlen_iter inst k] at h1
  have h2 : inst.2.length ≤ (encList encStrictEdge inst.2).length :=
    SizedListEncoding.length_le (encA := encStrictEdge) (encL := encList encStrictEdge) inst.2
  have h3 : (encList encStrictEdge inst.2).length ≤ (encStrictEnc inst).length :=
    length_le_encPair_right encUnary (encList encStrictEdge) inst
  omega

private theorem rotNextV_polyTime :
    ComputableInPolyTime (fun p : (StrictEnc × List Bool) × ℕ => rotNextV p.1.1 p.1.2 p.2)
      (encPair (encPair encStrictEnc (encList encBool)) encUnary) encUnary := by
  have hs := secondIdx_polyTime
  have hl := lastIdx_polyTime
  have ho := edgeOther_polyTime
  unfold rotNextV
  refine ComputableInPolyTime.optionElimWithInput hs (by polytime) ?_
  refine ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime) ?_
  exact pt_edgeOther (pt_edgeGet (by polytime) (by polytime))
    (pt_edgeOther (pt_edgeGet (by polytime) (by polytime)) (by polytime))

private theorem edgeEndpoints_le_encLen (inst : StrictEnc) (i : ℕ) :
    (inst.2.getD i defaultEncEdge).1.1 ≤ (encStrictEnc inst).length ∧
    (inst.2.getD i defaultEncEdge).1.2 ≤ (encStrictEnc inst).length := by
  by_cases hi : i < inst.2.length
  · rw [getD_of_lt _ _ hi]
    have hmem : inst.2[i] ∈ inst.2 := List.getElem_mem hi
    have he := SizedListEncoding.length_elem_le (encA := encStrictEdge)
      (encL := encList encStrictEdge) inst.2 inst.2[i] hmem
    have hR := length_le_encPair_right encUnary (encList encStrictEdge) inst
    have h1 := length_le_encPair_left (encPair encUnary encUnary)
      (encPair encIntBin encIntBin) inst.2[i]
    have hu := length_le_encPair_left encUnary encUnary inst.2[i].1
    have hv := length_le_encPair_right encUnary encUnary inst.2[i].1
    simp only [encUnary_apply, List.length_replicate] at hu hv
    change _ ≤ (encPair encUnary (encList encStrictEdge) inst).length ∧
      _ ≤ (encPair encUnary (encList encStrictEdge) inst).length
    change (encPair (encPair encUnary encUnary) (encPair encIntBin encIntBin) inst.2[i]).length ≤ _
      at he
    omega
  · rw [getD_of_ge _ _ (not_lt.mp hi)]; simp [defaultEncEdge]

private theorem rotNextV_le_max (inst : StrictEnc) (mask : List Bool) (x : ℕ) :
    rotNextV inst mask x ≤ max x (encStrictEnc inst).length := by
  unfold rotNextV
  cases h1 : secondIdx inst mask x with
  | none => exact le_max_left _ _
  | some b =>
    simp only [Option.elim_some]
    cases h2 : lastIdx inst mask (edgeOther (inst.2.getD b defaultEncEdge) x) with
    | none => exact le_max_left _ _
    | some a =>
      simp only [Option.elim_some, edgeOther]
      have ⟨ha1, ha2⟩ := edgeEndpoints_le_encLen inst a
      split_ifs <;> omega

private theorem rotWalk_polyTime :
    ComputableInPolyTime (fun p : (StrictEnc × List Bool) × ℕ => rotWalk p.1.1 p.1.2 p.2)
      (encPair (encPair encStrictEnc (encList encBool)) encUnary) (encList encUnary) := by
  unfold rotWalk
  have hstep : ComputableInPolyTime
      (fun p : (StrictEnc × List Bool) × List ℕ => rotWalkStep p.1.1 p.1.2 p.2)
      (encPair (encPair encStrictEnc (encList encBool)) (encList encUnary)) (encList encUnary) := by
    have hr := rotNextV_polyTime
    polytime [rotWalkStep]
  have hinv : ∀ (p : (StrictEnc × List Bool) × ℕ) (k : ℕ),
      let seq := (rotWalkStep p.1.1 p.1.2)^[k] [p.2]
      seq.length = k + 1 ∧
      ∀ v ∈ seq, v ≤ max p.2 (encStrictEnc p.1.1).length := by
    intro p k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hlen, hmem⟩ := ih
      refine ⟨by simp [rotWalkStep, hlen], fun v hv => ?_⟩
      simp only [rotWalkStep, List.mem_cons] at hv
      rcases hv with rfl | htail
      · have hhd : ((rotWalkStep p.1.1 p.1.2)^[k] [p.2]).headD 0 ≤
            max p.2 (encStrictEnc p.1.1).length := by
          cases hq : (rotWalkStep p.1.1 p.1.2)^[k] [p.2] with
          | nil => simp
          | cons a l => exact hmem a (by rw [hq]; exact List.mem_cons_self ..)
        have hle := rotNextV_le_max p.1.1 p.1.2 (((rotWalkStep p.1.1 p.1.2)^[k] [p.2]).headD 0)
        omega
      · exact hmem v htail
  have hiter : ComputableInPolyTime
      (fun p : (StrictEnc × List Bool) × ℕ => (rotWalkStep p.1.1 p.1.2)^[p.1.1.1] [p.2])
      (encPair (encPair encStrictEnc (encList encBool)) encUnary) (encList encUnary) := by
    let encIn := encPair (encPair encStrictEnc (encList encBool)) encUnary
    refine ComputableInPolyTime.iterateWith (encIn := encIn) (encState := encList encUnary)
      (encPar := encPair encStrictEnc (encList encBool))
      (par := fun p => p.1) (count := fun p => p.1.1.1) (init := fun p => [p.2])
      (step := fun q s => rotWalkStep q.1 q.2 s)
      (by polytime) (by polytime) (by polytime) hstep
      (bound := fun p => ((encIn p).length + 1) * (2 * (encIn p).length + 1))
      ((PolyBounded.self.add (.const 1)).mul (((PolyBounded.const 2).mul .self).add (.const 1))) ?_
    intro p k hk
    obtain ⟨hlen, hmem⟩ := hinv p k
    have hn_le : p.1.1.1 ≤ (encIn p).length := by
      have h1 : p.1.1.1 ≤ (encStrictEnc p.1.1).length := by
        have := length_le_encPair_left encUnary (encList encStrictEdge) p.1.1
        simpa [encUnary_apply] using this
      have h2 := length_le_encPair_left encStrictEnc (encList encBool) p.1
      have h3 := length_le_encPair_left (encPair encStrictEnc (encList encBool)) encUnary p
      exact (h1.trans h2).trans h3
    have hu_le : p.2 ≤ (encIn p).length := by
      have h := length_le_encPair_right (encPair encStrictEnc (encList encBool)) encUnary p
      rw [encUnary_apply, List.length_replicate] at h
      exact h
    have hinst_le : (encStrictEnc p.1.1).length ≤ (encIn p).length :=
      (length_le_encPair_left encStrictEnc (encList encBool) p.1).trans
        (length_le_encPair_left (encPair encStrictEnc (encList encBool)) encUnary p)
    have hmax_le : max p.2 (encStrictEnc p.1.1).length ≤ (encIn p).length := max_le hu_le hinst_le
    have hlist_le := length_encList_le encUnary ((rotWalkStep p.1.1 p.1.2)^[k] [p.2])
      (b := (encIn p).length) (fun v hv => by
        simp only [encUnary_apply, List.length_replicate]
        exact (hmem v hv).trans hmax_le)
    rw [hlen] at hlist_le
    exact hlist_le.trans (Nat.mul_le_mul_right _ (by omega))
  exact (ComputableInPolyTime.listReverse encUnary).comp hiter

private theorem extractCycle_polyTime :
    ComputableInPolyTime extractCycle (encList encUnary) (encList encUnary) := by
  polytime [extractCycle]

private theorem elimCycle_polyTime :
    ComputableInPolyTime
      (fun p : (StrictEnc × List Bool) × List ℕ => elimCycle p.1.1 p.1.2 p.2)
      (encPair (encPair encStrictEnc (encList encBool)) (encList encUnary)) (encList encBool) := by
  have hs := secondIdx_polyTime
  unfold elimCycle
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  refine pt_and (by polytime) ?_
  refine ComputableInPolyTime.bool_not.comp ?_
  refine ComputableInPolyTime.anyWithInput (by polytime) ?_
  refine ComputableInPolyTime.optionElimWithInput (by polytime) (.const false) ?_
  refine pt_and ?_ (pt_intLt ?_ ?_)
  · exact pt_edgeInc (pt_edgeGet (by polytime) (by polytime))
      (pt_edgeOther (pt_edgeGet (by polytime) (by polytime)) (by polytime))
  · exact pt_edgePref (pt_edgeGet (by polytime) (by polytime))
      (pt_edgeOther (pt_edgeGet (by polytime) (by polytime)) (by polytime))
  · exact pt_edgePref (pt_edgeGet (by polytime) (by polytime))
      (pt_edgeOther (pt_edgeGet (by polytime) (by polytime)) (by polytime))

private theorem phase2Step_polyTime :
    ComputableInPolyTime (fun p : StrictEnc × List Bool => phase2Step p.1 p.2)
      (encPair encStrictEnc (encList encBool)) (encList encBool) := by
  have hs := survIdxs_polyTime
  have hw := rotWalk_polyTime
  have hc := extractCycle_polyTime
  have he := elimCycle_polyTime
  unfold phase2Step
  refine ComputableInPolyTime.optionElimWithInput ?_ (by polytime) (by polytime)
  refine ComputableInPolyTime.findWithInput (by polytime) ?_
  exact ComputableInPolyTime.unary_le.comp
    (ComputableInPolyTime.prod (.const 3) ((ComputableInPolyTime.length_list encUnary).comp hs))

private theorem tanPhase2_polyTime :
    ComputableInPolyTime (fun p : StrictEnc × List Bool => tanPhase2 p.1 p.2)
      (encPair encStrictEnc (encList encBool)) (encList encBool) := by
  unfold tanPhase2
  have hstep := phase2Step_polyTime
  have hlen_iter : ∀ (inst : StrictEnc) (mask₀ : List Bool) (k : ℕ),
      ((phase2Step inst)^[k] mask₀).length ≤ max mask₀.length inst.2.length := by
    intro inst mask₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      unfold phase2Step elimCycle
      cases (List.range inst.1).find? _
      · exact ih
      · simp
  let encIn := encPair encStrictEnc (encList encBool)
  refine ComputableInPolyTime.iterateWith (encIn := encIn) (encState := encList encBool)
    (encPar := encStrictEnc) (par := fun p => p.1) (count := fun p => p.1.2.length)
    (init := fun p => p.2) (step := phase2Step)
    (by polytime) (by polytime) (by polytime) hstep
    (bound := fun p => 3 * (encIn p).length)
    ((PolyBounded.const 3).mul .self) ?_
  intro p k _
  have h1 := encList_bool_length_le ((phase2Step p.1)^[k] p.2)
  have h2 := hlen_iter p.1 p.2 k
  have hm_le : p.1.2.length ≤ (encIn p).length :=
    (SizedListEncoding.length_le (encA := encStrictEdge) (encL := encList encStrictEdge)
      p.1.2).trans
      ((length_le_encPair_right encUnary (encList encStrictEdge) p.1).trans
        (length_le_encPair_left encStrictEnc (encList encBool) p))
  have hmask_le : p.2.length ≤ (encIn p).length :=
    (SizedListEncoding.length_le (encA := encBool) (encL := encList encBool) p.2).trans
      (length_le_encPair_right encStrictEnc (encList encBool) p)
  have hmax : max p.2.length p.1.2.length ≤ (encIn p).length := max_le hmask_le hm_le
  omega

private theorem extractHalfMatching_polyTime :
    ComputableInPolyTime (fun p : StrictEnc × List Bool => extractHalfMatching p.1 p.2)
      (encPair encStrictEnc (encList encBool)) (encList encUnary) := by
  have hs := survIdxs_polyTime
  unfold extractHalfMatching
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  refine pt_ite (by polytime) (.const 0) ?_
  refine pt_ite ?_ (.const 2) (.const 1)
  refine ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encUnary).comp ?_)
    (.const 1)
  have harg : ComputableInPolyTime
      (fun p : (StrictEnc × List Bool) × ℕ => (p.1.1.2.getD p.2 defaultEncEdge).1.1)
      (encPair (encPair encStrictEnc (encList encBool)) encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encIntBin encIntBin)).comp
        (pt_edgeGet (encIn := encPair (encPair encStrictEnc (encList encBool)) encUnary)
          (by polytime) (by polytime)))
  exact (hs.comp ((ComputableInPolyTime.fst (encPair encStrictEnc (encList encBool)) encUnary).prod
    harg)).of_enc_eq fun _ => rfl

/-- **Polynomial-time computability of Tan's algorithm (`tanList`)** on `StrictEnc`. -/
theorem tanList_polyTime :
    ComputableInPolyTime tanList encStrictEnc (encList encUnary) := by
  have h1 := tanPhase1_polyTime
  have h2 := tanPhase2_polyTime
  have h3 := extractHalfMatching_polyTime
  polytime [tanList]

end PolyTimeProofs

end Papers.arxiv_2409_16173
