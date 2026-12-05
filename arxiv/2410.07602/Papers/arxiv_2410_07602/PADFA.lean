module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Masakazu Ishihata, Shunsuke
   Inenaga, "Packed Acyclic Deterministic Finite Automata", arXiv:2410.07602,
   https://arxiv.org/abs/2410.07602. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Papers.arxiv_2410_07602.BiasedBST
public import Papers.arxiv_2410_07602.SymCPD
import Mathlib.Tactic.Linarith

/-!
# Packed Acyclic Deterministic Finite Automata (PADFA)

Constructive formalization of Section 3.1 (`main.tex:540-630`) of Shibata, Ishihata, and Inenaga,
*Packed Acyclic Deterministic Finite Automata* (`arXiv:2410.07602`):

* `PackedString` and constructive word-block `packedLCP`, proved equivalent to
  `CslibFrontier`'s `List.lcpLen` with exact word-comparison cost `1 + l / α_pack`.
* The `PADFA` quadruple `(T, B_ary, D, fid)` built from any finite acyclic ADFA with unique source
  via `SymCPD.heavyOrdering`, `FID.build`, and `SuccinctBiasedBST.build` with out-path weights
  `w_v(c) = π(u, W)`.
* **Algorithm 2** (`alg:PADFA-search`, `main.tex:610-630`), formalized as `PADFA.search`, together
  with exact correctness for:
  1. Prefix-match / state-reachability queries (`search_build_matched_iff`),
  2. `$`-terminated dictionary queries (`search_build_endSym_accepts_iff`), and
  3. Arbitrary dictionary queries via the sink check `T[v] = # ∧ B[v] = 0`
     (`search_build_exact_accepts_iff`).
* Exact bit-space accounting `PADFA.totalBits` including variable-length offset directories for
  `bsts` and `dests`.

## Main definitions

* `Papers.arxiv_2410_07602.PackedString`, `packedLCP`: packed string representation and
  word-parallel longest common prefix.
* `Papers.arxiv_2410_07602.PADFA`, `PADFA.build`, `PADFA.totalBits`: the PADFA quadruple and its
  bit-size accounting.
* `Papers.arxiv_2410_07602.PADFA.SearchResult`, `PADFA.search`, `PADFA.searchExact`:
  Algorithm 2 (`alg:PADFA-search`) with execution cost trace.

## Main results

* `Papers.arxiv_2410_07602.packedLCP_fst`, `packedLCP_snd`: exact correctness and
  `1 + lcpLen / α_pack` word-operation count of `packedLCP`.
* `Papers.arxiv_2410_07602.PADFA.search_build_matched_iff`: exact reachability semantics of
  Algorithm 2 (`matched = true ↔ ∃ w, A.evalFrom A.start P = some w`).
* `Papers.arxiv_2410_07602.PADFA.search_build_endSym_accepts_iff`: exact dictionary membership for
  `$`-terminated queries.
* `Papers.arxiv_2410_07602.PADFA.search_build_exact_accepts_iff`: exact dictionary membership for
  arbitrary queries via the sink check.
-/

public section

namespace Papers.arxiv_2410_07602

/-! ## Packed Strings and Word-Parallel LCP -/

/-- A string stored in packed form (`⌈log₂ σ⌉` bits per character, `α_pack = ⌊ω / ⌈log₂ σ⌉⌋`
characters per machine word). -/
@[ext]
structure PackedString (α : Type*) where
  /-- Underlying character sequence. -/
  chars : List α

namespace PackedString

/-- Character length of a packed string. -/
def length {α : Type*} (S : PackedString α) : ℕ :=
  S.chars.length

/-- Bit length of `S` over an alphabet of size `σ`: `|S| · ⌈log₂ σ⌉` bits. -/
def bitSize {α : Type*} (S : PackedString α) (σ : ℕ) : ℕ :=
  S.chars.length * Nat.clog 2 σ

theorem bitSize_eq {α : Type*} (S : PackedString α) (σ : ℕ) :
    S.bitSize σ = S.chars.length * Nat.clog 2 σ := by
  rw [bitSize]

end PackedString

/-- Word-parallel LCP loop comparing blocks of `α_pack` characters at a time (`1` Word-RAM word
comparison per block, plus `1` word XOR/ctz on the mismatching block). -/
private def packedLCPAux {α : Type*} [DecidableEq α] (α_pack : ℕ) :
    ℕ → List α → List α → ℕ × ℕ
  | 0, u, v => (List.lcpLen u v, 1)
  | fuel + 1, u, v =>
    if α_pack ≤ u.length ∧ α_pack ≤ v.length ∧ u.take α_pack = v.take α_pack then
      let res := packedLCPAux α_pack fuel (u.drop α_pack) (v.drop α_pack)
      (α_pack + res.1, 1 + res.2)
    else
      (List.lcpLen (u.take α_pack) (v.take α_pack), 1)

/-- Constructive word-parallel longest common prefix `packedLCP α_pack u v`, returning
`(lcpLen u v, wordOps)` using packing factor `α_pack` characters per machine word. -/
def packedLCP {α : Type*} [DecidableEq α] (α_pack : ℕ) (u v : List α) : ℕ × ℕ :=
  if α_pack = 0 then (List.lcpLen u v, List.lcpLen u v + 1)
  else packedLCPAux α_pack u.length u v

private theorem lcpLen_take_eq_of_lt {α : Type*} [DecidableEq α] {u v : List α} {b : ℕ}
    (hlt : List.lcpLen u v < b) :
    List.lcpLen (u.take b) (v.take b) = List.lcpLen u v := by
  apply Nat.le_antisymm
  · rw [List.le_lcpLen_iff]
    have hk := List.le_lcpLen_iff.mp (le_refl (List.lcpLen (u.take b) (v.take b)))
    have hle_b : List.lcpLen (u.take b) (v.take b) ≤ b :=
      hk.1.trans (List.length_take_le b u)
    refine ⟨hk.1.trans (List.length_take_le' b u), hk.2.1.trans (List.length_take_le' b v), ?_⟩
    have h1 := hk.2.2
    rwa [List.take_take, List.take_take, Nat.min_eq_left hle_b] at h1
  · rw [List.le_lcpLen_iff]
    have hk := List.le_lcpLen_iff.mp (le_refl (List.lcpLen u v))
    have hle_b : List.lcpLen u v ≤ b := Nat.le_of_lt hlt
    refine ⟨by rw [List.length_take]; omega, by rw [List.length_take]; omega, ?_⟩
    rw [List.take_take, List.take_take, Nat.min_eq_left hle_b]
    exact hk.2.2

private theorem packedLCPAux_spec {α : Type*} [DecidableEq α] {α_pack : ℕ} (hα : 1 ≤ α_pack) :
    ∀ (fuel : ℕ) (u v : List α), u.length ≤ fuel →
      (packedLCPAux α_pack fuel u v).1 = List.lcpLen u v ∧
      (packedLCPAux α_pack fuel u v).2 = 1 + List.lcpLen u v / α_pack := by
  intro fuel
  induction fuel with
  | zero =>
    intro u v hu
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    simp [packedLCPAux, List.lcpLen_nil_left]
  | succ fuel ih =>
    intro u v hu
    unfold packedLCPAux
    split_ifs with hblock
    · obtain ⟨hu_ge, hv_ge, htake⟩ := hblock
      have hle_lcp : α_pack ≤ List.lcpLen u v :=
        List.le_lcpLen_iff.mpr ⟨hu_ge, hv_ge, htake⟩
      have hdrop_len : (u.drop α_pack).length ≤ fuel := by
        rw [List.length_drop]; omega
      obtain ⟨h1, h2⟩ := ih (u.drop α_pack) (v.drop α_pack) hdrop_len
      have hsplit := List.lcpLen_eq_add_lcpLen_drop hle_lcp
      refine ⟨?_, ?_⟩
      · dsimp only; rw [h1, ← hsplit]
      · dsimp only
        rw [h2, hsplit, Nat.add_div_left _ (by omega : 0 < α_pack)]
        omega
    · have hlt : List.lcpLen u v < α_pack := by
        by_contra hge
        push Not at hge
        exact hblock (List.le_lcpLen_iff.mp hge)
      refine ⟨lcpLen_take_eq_of_lt hlt, ?_⟩
      rw [Nat.div_eq_of_lt hlt]

theorem packedLCP_fst {α : Type*} [DecidableEq α] (α_pack : ℕ) (u v : List α) :
    (packedLCP α_pack u v).1 = List.lcpLen u v := by
  unfold packedLCP
  split_ifs with h0
  · rfl
  · exact (packedLCPAux_spec (by omega) u.length u v (le_refl _)).1

theorem packedLCP_snd {α : Type*} [DecidableEq α] {α_pack : ℕ} (hα : 1 ≤ α_pack) (u v : List α) :
    (packedLCP α_pack u v).2 = 1 + List.lcpLen u v / α_pack := by
  unfold packedLCP
  have hne : α_pack ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact (packedLCPAux_spec hα u.length u v (le_refl _)).2

/-! ## PADFA Data Structure and Construction -/

/-- Packed Acyclic Deterministic Finite Automaton (`main.tex:593`): the quadruple `(T, B_ary, D,
fid)` storing SymCPD heavy edges in packed string `T`, light-edge presence flags in `FID` `fid`,
per-vertex succinct biased BSTs `bsts`, and parallel destination lists `dests`. -/
structure PADFA (α : Type*) where
  /-- Number of states `n = |V|`. -/
  numStates : ℕ
  /-- Packed string `T` of length `n` storing heavy-edge labels (`padSym` where none). -/
  heavyString : PackedString α
  /-- Padding character `#` marking the absence of an outgoing heavy edge in `T`. -/
  padSym : α
  /-- `FID` over bitvector `B` of length `n` (`B[v] = true ↔ L_v ≠ ∅`). -/
  lightBitFID : FID
  /-- Array of `n_L` succinct biased BSTs `{ B_v | B[v] = 1 }`, indexed by `rank₁(B, v)`. -/
  bsts : List (SuccinctBiasedBST α)
  /-- Array of `n_L` destination lists `{ D_v | B[v] = 1 }`, parallel to `bsts[j].keys`. -/
  dests : List (List ℕ)

namespace PADFA

/-- Light-edge weight function `w_v(c) = π(u, W)` if `(v, u, c) ∈ L_v` and `0` otherwise
(`main.tex:587`). -/
noncomputable def lightWeight {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (A : ADFA V α) (v : V) (c : α) : ℕ :=
  if c ∈ A.lightEdgesFrom v then
    match A.step v c with
    | some u => A.outPathCount u
    | none => 0
  else 0

theorem lightWeight_of_mem {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (A : ADFA V α) {v u : V} {c : α} (hc : c ∈ A.lightEdgesFrom v) (hstep : A.step v c = some u) :
    lightWeight A v c = A.outPathCount u := by
  unfold lightWeight
  simp [hc, hstep]

private theorem mem_lightEdgesFrom_spec {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    [DecidableEq α] (A : ADFA V α) (u : V) (c : α) :
    c ∈ A.lightEdgesFrom u ↔ ∃ v, A.step u c = some v ∧ A.symLabel u ≠ A.symLabel v := by
  rw [ADFA.mem_lightEdgesFrom_iff, ADFA.mem_lightEdges_iff]

theorem lightWeight_pos_of_mem {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {A : ADFA V α} (hacyc : A.IsAcyclic) {v : V} {c : α} (hc : c ∈ A.lightEdgesFrom v) :
    0 < lightWeight A v c := by
  obtain ⟨u, hstep, _⟩ := (mem_lightEdgesFrom_spec A v c).mp hc
  rw [lightWeight_of_mem A hc hstep]
  exact ADFA.outPathCount_pos hacyc u

theorem sum_lightWeight_le_outPathCount {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    [DecidableEq α] {A : ADFA V α} (hacyc : A.IsAcyclic) (v : V) :
    ∑ c ∈ A.lightEdgesFrom v, lightWeight A v c ≤ A.outPathCount v := by
  by_cases hsink : v ∈ A.sinks
  · have hemp : A.lightEdgesFrom v = ∅ := by
      ext c
      simp only [Finset.notMem_empty, iff_false]
      intro hc
      obtain ⟨u, hstep, _⟩ := (mem_lightEdgesFrom_spec A v c).mp hc
      have hnone := (ADFA.mem_sinks_iff A v).mp hsink c
      simp [hnone] at hstep
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _
  · rw [ADFA.outPathCount_rec hacyc hsink]
    calc ∑ c ∈ A.lightEdgesFrom v, lightWeight A v c
        = ∑ c ∈ A.lightEdgesFrom v,
            match A.step v c with | none => 0 | some u => A.outPathCount u := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          obtain ⟨u, hstep, _⟩ := (mem_lightEdgesFrom_spec A v c).mp hc
          rw [lightWeight_of_mem A hc hstep, hstep]
      _ ≤ ∑ c : α, match A.step v c with | none => 0 | some u => A.outPathCount u :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

/-- Construct the concrete `PADFA` quadruple for an acyclic ADFA with unique source
(`main.tex:570-594`). -/
noncomputable def build {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [LinearOrder α]
    (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) : PADFA α :=
  let n := Fintype.card V
  let ord := A.heavyOrdering hacyc hsrc
  let heavyChars : List α := (List.range n).map fun i ↦
    if hi : i < n then
      match A.heavyOut (ord.symm ⟨i, hi⟩) with
      | some (c, _) => c
      | none => padSym
    else padSym
  let lightBits : List Bool := (List.range n).map fun i ↦
    if hi : i < n then decide (A.lightEdgesFrom (ord.symm ⟨i, hi⟩)).Nonempty
    else false
  let bstsList : List (SuccinctBiasedBST α) := (onesPositions lightBits).map fun i ↦
    if hi : i < n then
      let u := ord.symm ⟨i, hi⟩
      SuccinctBiasedBST.build (A.lightEdgesFrom u) (lightWeight A u)
    else
      SuccinctBiasedBST.build ∅ (fun _ ↦ 0)
  let destsList : List (List ℕ) := (onesPositions lightBits).map fun i ↦
    if hi : i < n then
      let u := ord.symm ⟨i, hi⟩
      let bst := SuccinctBiasedBST.build (A.lightEdgesFrom u) (lightWeight A u)
      bst.keys.map fun c ↦
        match A.step u c with
        | some w => (ord w).val
        | none => 0
    else []
  { numStates := n
    heavyString := ⟨heavyChars⟩
    padSym := padSym
    lightBitFID := FID.build lightBits
    bsts := bstsList
    dests := destsList }

/-- Total bit consumption of a `PADFA` over alphabet size `σ`, accounting for:
1. Packed heavy-edge string `T` (`|T| · ⌈log₂ σ⌉` bits),
2. `FID` over `B` (`lightBitFID.totalBits` bits),
3. Concatenated succinct biased BSTs (`∑_j bsts[j].totalBits σ`) plus their `n_L` offset pointers,
4. Concatenated destination lists (`(∑_j |dests[j]|) · ⌈log₂(n + 1)⌉`) plus their `n_L` offset
   pointers. -/
def totalBits {α : Type*} (P : PADFA α) (σ : ℕ) : ℕ :=
  let tBits := P.heavyString.bitSize σ
  let fidBits := P.lightBitFID.totalBits
  let bstDataBits := (P.bsts.map fun b ↦ b.totalBits σ).sum
  let bstOffsetBits := P.bsts.length * Nat.clog 2 (bstDataBits + 1)
  let destCount := (P.dests.map List.length).sum
  let destDataBits := destCount * Nat.clog 2 (P.numStates + 1)
  let destOffsetBits := P.dests.length * Nat.clog 2 (destCount + 1)
  tBits + fidBits + bstDataBits + bstOffsetBits + destDataBits + destOffsetBits

/-! ## Algorithm 2 (`alg:PADFA-search`, `main.tex:610-630`) -/

/-- Output and exact Word-RAM operation trace of Algorithm 2 (`alg:PADFA-search`). -/
@[ext]
structure SearchResult where
  /-- Whether all characters of the query pattern were matched (Algorithm 2 return value). -/
  matched : Bool
  /-- Final 0-indexed state position `v` reached in the heavy-path ordering. -/
  finalPos : ℕ
  /-- Number of loop iterations `I` executed (`lem:PADFA:iterations`). -/
  iterations : ℕ
  /-- Total Word-RAM operations spent traversing heavy edges (`lem:PADFA:traversing_heavy`). -/
  heavySteps : ℕ
  /-- Total Word-RAM operations spent traversing light edges (`lem:PADFA:traversing_light`). -/
  lightSteps : ℕ

/-- Total Word-RAM operation count of a `SearchResult`: `heavySteps + lightSteps + 1`. -/
def SearchResult.totalSteps (r : SearchResult) : ℕ :=
  r.heavySteps + r.lightSteps + 1

/-- Recursive implementation of the while-loop of **Algorithm 2 (`alg:PADFA-search`,
`main.tex:610-630`)** with explicit operation-count tracing. -/
private def searchAux {α : Type*} [LinearOrder α] (D : PADFA α) (P : List α) (α_pack : ℕ) :
    ℕ → ℕ → ℕ → SearchResult
  | 0, v, _ => ⟨false, v, 0, 0, 0⟩
  | fuel + 1, v, ℓ =>
    if ℓ ≥ P.length then
      ⟨true, v, 0, 0, 0⟩
    else if ℓ + (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).1 ≥ P.length then
      ⟨true, v + (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).1, 1,
        (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).2 + 1, 0⟩
    else if !D.lightBitFID.access
        (v + (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).1) then
      ⟨false, v + (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).1, 1,
        (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).2 + 1, 1⟩
    else
      match D.bsts[D.lightBitFID.rank
          (v + (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).1)]?,
          P[ℓ + (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).1]? with
      | some bst, some c =>
        match bst.access c with
        | none =>
          ⟨false, v + (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).1, 1,
            (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).2 + 1,
            1 + D.lightBitFID.rankSteps + bst.accessSteps c⟩
        | some p =>
          let next := searchAux D P α_pack fuel
            ((D.dests.getD (D.lightBitFID.rank
              (v + (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).1)) []).getD p 0)
            (ℓ + (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).1 + 1)
          ⟨next.matched, next.finalPos, 1 + next.iterations,
            (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).2 + 1 + next.heavySteps,
            1 + D.lightBitFID.rankSteps + bst.accessSteps c + 1 + next.lightSteps⟩
      | _, _ =>
        ⟨false, v + (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).1, 1,
          (packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ)).2 + 1,
          1 + D.lightBitFID.rankSteps⟩

/-- **Algorithm 2 (`alg:PADFA-search`, `main.tex:610-630`)**: search query pattern `P` in PADFA `D`
using packing factor `α_pack`, returning `SearchResult` (with `matched` equal to the Boolean return
value of Algorithm 2, plus the reached state and exact heavy/light step counts). -/
def search {α : Type*} [LinearOrder α] (D : PADFA α) (P : List α) (α_pack : ℕ) : SearchResult :=
  searchAux D P α_pack (P.length + 1) 0 0

/-- Exact membership check for arbitrary (not necessarily `$`-terminated) queries, appending the
sink test `(T[v] = #) ∧ (B[v] = 0)` (`main.tex:627-628`). -/
def searchExact {α : Type*} [LinearOrder α] (D : PADFA α) (P : List α) (α_pack : ℕ) : Bool :=
  let r := D.search P α_pack
  r.matched && decide (D.heavyString.chars.getD r.finalPos D.padSym = D.padSym) &&
    !D.lightBitFID.access r.finalPos

/-! ## Structural Lemmas for `PADFA.build` -/

section BuildProperties

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [LinearOrder α]

theorem numStates_build (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) :
    (build A padSym hacyc hsrc).numStates = Fintype.card V := by
  unfold build; rfl

theorem heavyString_length_build (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) :
    (build A padSym hacyc hsrc).heavyString.chars.length = Fintype.card V := by
  unfold build; simp

theorem lightBitFID_length_build (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) :
    (build A padSym hacyc hsrc).lightBitFID.bits.length = Fintype.card V := by
  unfold build; simp [FID.bits_build]

theorem heavyString_getElem_build (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) {i : ℕ} (hi : i < Fintype.card V) :
    (build A padSym hacyc hsrc).heavyString.chars[i]'(by rw [heavyString_length_build]; exact hi) =
      match A.heavyOut ((A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩) with
      | some (c, _) => c
      | none => padSym := by
  simp only [build, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
  rfl

theorem lightBitFID_access_build (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) {i : ℕ} (hi : i < Fintype.card V) :
    (build A padSym hacyc hsrc).lightBitFID.access i =
      decide (A.lightEdgesFrom ((A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩)).Nonempty := by
  unfold build
  dsimp only
  rw [FID.access_build, bitAccess_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, hi, ↓reduceDIte]

private theorem onesPositions_getElem_bitRank (B : List Bool) {i : ℕ} (hi : i < B.length)
    (hbit : B.getD i false = true) :
    ∃ hrank : bitRank B i < (onesPositions B).length,
      (onesPositions B)[bitRank B i]'hrank = i := by
  have hmem : i ∈ onesPositions B := (onesPositions_mem_iff B i).mpr ⟨hi, hbit⟩
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨j, hj, hget⟩ := hmem
  have hr : bitRank B i = j := by rw [← hget]; exact bitRank_onesPositions B hj
  refine ⟨by rw [hr]; exact hj, ?_⟩
  simp only [hr, hget]

theorem bsts_getElem_of_lightBit (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) {i : ℕ} (hi : i < Fintype.card V)
    (hne : (A.lightEdgesFrom ((A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩)).Nonempty) :
    let D := build A padSym hacyc hsrc
    let u := (A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩
    let j := D.lightBitFID.rank i
    D.bsts[j]? = some (SuccinctBiasedBST.build (A.lightEdgesFrom u) (lightWeight A u)) ∧
    D.dests.getD j [] =
      (SuccinctBiasedBST.build (A.lightEdgesFrom u) (lightWeight A u)).keys.map fun c ↦
        match A.step u c with | some w => (A.heavyOrdering hacyc hsrc w).val | none => 0 := by
  set D := build A padSym hacyc hsrc
  set B := D.lightBitFID.bits
  have hB_len : B.length = Fintype.card V := lightBitFID_length_build A padSym hacyc hsrc
  have hrank_eq : D.lightBitFID.rank i = bitRank B i := by
    have hD_fid : D.lightBitFID = FID.build B := by
      simp only [D, B, build, FID.bits_build]
    rw [hD_fid]
    exact FID.rank_build B (by omega)
  have hbit : B.getD i false = true := by
    have h1 := lightBitFID_access_build A padSym hacyc hsrc hi
    have h2 : D.lightBitFID.access i = B.getD i false := by
      simp only [D, B, build, FID.access_build, FID.bits_build, bitAccess_eq]
    rw [← h2, h1]
    exact decide_eq_true hne
  obtain ⟨hr_lt, hones_get⟩ := onesPositions_getElem_bitRank B (by omega) hbit
  have hbsts_def : D.bsts = (onesPositions B).map fun idx ↦
      if hidx : idx < Fintype.card V then
        let u := (A.heavyOrdering hacyc hsrc).symm ⟨idx, hidx⟩
        SuccinctBiasedBST.build (A.lightEdgesFrom u) (lightWeight A u)
      else SuccinctBiasedBST.build ∅ (fun _ ↦ 0) := by
    simp only [D, B, build, FID.bits_build]
  have hdests_def : D.dests = (onesPositions B).map fun idx ↦
      if hidx : idx < Fintype.card V then
        let u := (A.heavyOrdering hacyc hsrc).symm ⟨idx, hidx⟩
        let bst := SuccinctBiasedBST.build (A.lightEdgesFrom u) (lightWeight A u)
        bst.keys.map fun c ↦
          match A.step u c with
          | some w => (A.heavyOrdering hacyc hsrc w).val
          | none => 0
      else [] := by
    simp only [D, B, build, FID.bits_build]
  dsimp only
  rw [hrank_eq]
  constructor
  · rw [hbsts_def, List.getElem?_map, List.getElem?_eq_getElem hr_lt, hones_get]
    simp only [Option.map_some, hi, ↓reduceDIte]
  · rw [hdests_def, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hr_lt, hones_get]
    simp only [Option.map_some, Option.getD_some, hi, ↓reduceDIte]
    rfl

/-- Equivalence between sink vertices and `(T[v] = #) ∧ (B[v] = 0)` (`main.tex:627-628`). -/
theorem sink_iff_padSym_and_no_light {A : ADFA V α} {padSym : α} (hwf : A.IsWellFormed)
    (hnp : A.NoPadSym padSym) {i : ℕ} (hi : i < Fintype.card V) :
    let D := build A padSym hwf.acyclic hwf.uniqueSource
    let u := (A.heavyOrdering hwf.acyclic hwf.uniqueSource).symm ⟨i, hi⟩
    u ∈ A.sinks ↔ D.heavyString.chars.getD i padSym = padSym ∧ D.lightBitFID.access i = false := by
  set D := build A padSym hwf.acyclic hwf.uniqueSource
  set u := (A.heavyOrdering hwf.acyclic hwf.uniqueSource).symm ⟨i, hi⟩
  have hT_get : D.heavyString.chars.getD i padSym =
      match A.heavyOut u with | some (c, _) => c | none => padSym := by
    have hlt : i < D.heavyString.chars.length := by
      rw [heavyString_length_build]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact heavyString_getElem_build A padSym hwf.acyclic hwf.uniqueSource hi
  have hB_get := lightBitFID_access_build A padSym hwf.acyclic hwf.uniqueSource hi
  dsimp only
  rw [hT_get, hB_get]
  constructor
  · intro hsink
    have hno_step : ∀ c, A.step u c = none := (ADFA.mem_sinks_iff A u).mp hsink
    have hno_heavy : A.heavyOut u = none := by
      rw [ADFA.heavyOut_eq_none_iff hwf.acyclic]
      intro c v hs _
      simp [hno_step c] at hs
    have hno_light : ¬ (A.lightEdgesFrom u).Nonempty := by
      rintro ⟨c, hc⟩
      obtain ⟨v, hs, _⟩ := (mem_lightEdgesFrom_spec A u c).mp hc
      simp [hno_step c] at hs
    exact ⟨by simp [hno_heavy], decide_eq_false hno_light⟩
  · rintro ⟨hT, hB⟩
    rw [ADFA.mem_sinks_iff]
    intro c
    cases hs : A.step u c with
    | none => rfl
    | some v =>
      exfalso
      by_cases hl : A.symLabel u = A.symLabel v
      · have hho : A.heavyOut u = some (c, v) :=
          (ADFA.heavyOut_eq_some_iff hwf.acyclic u c v).mpr ⟨hs, hl⟩
        rw [hho] at hT
        exact ADFA.step_ne_padSym hwf hnp hs hT
      · have hmem : c ∈ A.lightEdgesFrom u :=
          (mem_lightEdgesFrom_spec A u c).mpr ⟨v, hs, hl⟩
        have hne : (A.lightEdgesFrom u).Nonempty := ⟨c, hmem⟩
        rw [decide_eq_true hne] at hB
        simp at hB

/-! ## Heavy-Path LCP Simulation & Unified Algorithm 2 Invariant -/

/-- Matching `l` characters between `T.drop v` and `P.drop ℓ` (with `padSym ∉ P`) corresponds to
traversing `l` consecutive SymCPD heavy edges from `ord.symm v` to `ord.symm (v + l)`. -/
private theorem heavy_lcp_traversal {A : ADFA V α} {padSym : α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) {P : List α} (hP : padSym ∉ P) :
    ∀ {l v ℓ : ℕ} (hv : v < Fintype.card V),
      l ≤ List.lcpLen ((build A padSym hacyc hsrc).heavyString.chars.drop v) (P.drop ℓ) →
      ∃ hvl : v + l < Fintype.card V,
        A.evalFrom ((A.heavyOrdering hacyc hsrc).symm ⟨v, hv⟩) ((P.drop ℓ).take l) =
          some ((A.heavyOrdering hacyc hsrc).symm ⟨v + l, hvl⟩) ∧
        A.symLabel ((A.heavyOrdering hacyc hsrc).symm ⟨v, hv⟩) =
          A.symLabel ((A.heavyOrdering hacyc hsrc).symm ⟨v + l, hvl⟩) := by
  intro l
  induction l with
  | zero =>
    intro v ℓ hv _
    exact ⟨hv, by simp, rfl⟩
  | succ l ih =>
    intro v ℓ hv hl
    have hl_le :
        l ≤ List.lcpLen ((build A padSym hacyc hsrc).heavyString.chars.drop v) (P.drop ℓ) :=
      Nat.le_of_succ_le hl
    obtain ⟨hvl, heval, hsym⟩ := ih hv hl_le
    set D := build A padSym hacyc hsrc
    set ord := A.heavyOrdering hacyc hsrc
    have htake := (List.le_lcpLen_iff.mp hl).2.2
    have hlenT := (List.le_lcpLen_iff.mp hl).1
    have hlenP := (List.le_lcpLen_iff.mp hl).2.1
    rw [List.length_drop, heavyString_length_build] at hlenT
    rw [List.length_drop] at hlenP
    have hget_eq := congrArg (fun L ↦ L[l]?) htake
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self l),
      List.getElem?_take_of_lt (Nat.lt_succ_self l), List.getElem?_drop, List.getElem?_drop]
      at hget_eq
    have hvl_T : v + l < D.heavyString.chars.length := by rw [heavyString_length_build]; omega
    have hℓl_P : ℓ + l < P.length := by omega
    rw [List.getElem?_eq_getElem hvl_T, List.getElem?_eq_getElem hℓl_P] at hget_eq
    have hchar_eq : D.heavyString.chars[v + l]'hvl_T = P[ℓ + l]'hℓl_P := Option.some.inj hget_eq
    have hne_pad : P[ℓ + l]'hℓl_P ≠ padSym := fun heq ↦
      hP (heq ▸ List.getElem_mem hℓl_P)
    rw [heavyString_getElem_build A padSym hacyc hsrc hvl] at hchar_eq
    cases hho : A.heavyOut (ord.symm ⟨v + l, hvl⟩) with
    | none =>
      rw [hho] at hchar_eq
      exact absurd hchar_eq.symm hne_pad
    | some cv =>
      rcases cv with ⟨c, w⟩
      rw [hho] at hchar_eq
      obtain ⟨hstep, hlab⟩ := (ADFA.heavyOut_eq_some_iff hacyc _ c w).mp hho
      have hsucc := ADFA.heavyOrdering_heavy_succ hacyc hsrc hstep hlab
      rw [Equiv.apply_symm_apply] at hsucc
      have hw_idx : (ord w).val = v + (l + 1) := by omega
      have hvl1 : v + (l + 1) < Fintype.card V := by rw [← hw_idx]; exact (ord w).isLt
      have hw_eq : w = ord.symm ⟨v + (l + 1), hvl1⟩ := by
        apply ord.injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext hw_idx
      refine ⟨hvl1, ?_, ?_⟩
      · rw [List.take_add_one, ADFA.evalFrom_append, heval, Option.bind_some, List.getElem?_drop,
          List.getElem?_eq_getElem hℓl_P]
        simp only [Option.toList_some, ADFA.evalFrom_cons, ADFA.evalFrom_nil]
        rw [← hchar_eq, hstep, Option.bind_some, hw_eq]
      · exact hsym.trans (hw_eq ▸ hlab)

/-- If the LCP stops strictly before the end of `P.drop ℓ`, the next transition out of `v + l` on
character `P[ℓ + l]` cannot be a SymCPD heavy edge. -/
private theorem heavy_lcp_maximal {A : ADFA V α} {padSym : α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) {P : List α} {v ℓ : ℕ}
    (hvl : v + List.lcpLen ((build A padSym hacyc hsrc).heavyString.chars.drop v) (P.drop ℓ) <
      Fintype.card V)
    (hℓl : ℓ + List.lcpLen ((build A padSym hacyc hsrc).heavyString.chars.drop v) (P.drop ℓ) <
      P.length) :
    let l := List.lcpLen ((build A padSym hacyc hsrc).heavyString.chars.drop v) (P.drop ℓ)
    A.isHeavyEdge ((A.heavyOrdering hacyc hsrc).symm ⟨v + l, hvl⟩) (P[ℓ + l]'hℓl) = false := by
  set D := build A padSym hacyc hsrc
  set l := List.lcpLen (D.heavyString.chars.drop v) (P.drop ℓ)
  set ord := A.heavyOrdering hacyc hsrc
  dsimp only
  change A.isHeavyEdge (ord.symm ⟨v + l, hvl⟩) (P[ℓ + l]'hℓl) = false
  by_contra hne
  have htrue : A.isHeavyEdge (ord.symm ⟨v + l, hvl⟩) (P[ℓ + l]'hℓl) = true := by
    cases h : A.isHeavyEdge (ord.symm ⟨v + l, hvl⟩) (P[ℓ + l]'hℓl) <;> simp_all
  obtain ⟨w, hstep, hlab⟩ := (ADFA.isHeavyEdge_eq_true_iff A _ _).mp htrue
  have hho : A.heavyOut (ord.symm ⟨v + l, hvl⟩) = some (P[ℓ + l]'hℓl, w) :=
    (ADFA.heavyOut_eq_some_iff hacyc _ _ _).mpr ⟨hstep, hlab⟩
  have hT_eq : D.heavyString.chars[v + l]'(by rw [heavyString_length_build]; exact hvl) =
      P[ℓ + l]'hℓl := by
    rw [heavyString_getElem_build A padSym hacyc hsrc hvl, hho]
  have hl_succ : l + 1 ≤ l := by
    rw [List.le_lcpLen_iff]
    have hcur := List.le_lcpLen_iff.mp (le_refl l)
    refine ⟨by rw [List.length_drop, heavyString_length_build]; omega,
      by rw [List.length_drop]; omega, ?_⟩
    rw [List.take_add_one, List.take_add_one, hcur.2.2]
    congr 1
    rw [List.getElem?_drop, List.getElem?_drop,
      List.getElem?_eq_getElem (by rw [heavyString_length_build]; exact hvl),
      List.getElem?_eq_getElem hℓl, hT_eq]
  omega

/-- SymCPD vertex potential `Φ(u) = ⌊log₂ π(r, u)⌋ + (⌊log₂ π(r, W)⌋ - ⌊log₂ π(u, W)⌋)`.
It lies in `[0, 2 ⌊log₂ π(r, W)⌋]`, is invariant along heavy edges, and strictly increases along
every light edge. -/
private noncomputable def symPotential (A : ADFA V α) (u : V) : ℕ :=
  (A.symLabel u).1 + (Nat.log 2 (A.outPathCount A.start) - (A.symLabel u).2)

private theorem symPotential_le {A : ADFA V α} (hacyc : A.IsAcyclic) (u : V) :
    symPotential A u ≤ 2 * Nat.log 2 (A.outPathCount A.start) := by
  unfold symPotential
  have h1 : (A.symLabel u).1 ≤ Nat.log 2 (A.outPathCount A.start) := by
    rw [ADFA.symLabel_fst]
    exact Nat.log_mono_right (ADFA.inPathCount_le_outPathCount_start hacyc u)
  omega

private theorem symPotential_eq_of_symLabel {A : ADFA V α} {u v : V}
    (h : A.symLabel u = A.symLabel v) : symPotential A u = symPotential A v := by
  unfold symPotential
  rw [h]

private theorem symPotential_lt_of_lightEdge {A : ADFA V α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) {u v : V} {c : α} (hstep : A.step u c = some v)
    (hne : A.symLabel u ≠ A.symLabel v) :
    symPotential A u + 1 ≤ symPotential A v := by
  unfold symPotential
  have h1 : (A.symLabel u).1 ≤ (A.symLabel v).1 := by
    rw [ADFA.symLabel_fst, ADFA.symLabel_fst]
    exact Nat.log_mono_right (ADFA.inPathCount_step_le hacyc hstep)
  have h2 : (A.symLabel v).2 ≤ (A.symLabel u).2 := by
    rw [ADFA.symLabel_snd, ADFA.symLabel_snd]
    exact Nat.log_mono_right (ADFA.outPathCount_step_le hacyc hstep)
  have h3 : (A.symLabel u).2 ≤ Nat.log 2 (A.outPathCount A.start) := by
    rw [ADFA.symLabel_snd]
    exact Nat.log_mono_right (ADFA.outPathCount_le_outPathCount_start hacyc hsrc u)
  have hdiff : (A.symLabel u).1 ≠ (A.symLabel v).1 ∨ (A.symLabel u).2 ≠ (A.symLabel v).2 := by
    by_contra hall
    push Not at hall
    exact hne (Prod.ext hall.1 hall.2)
  omega

/-- Unified functional correctness and complexity invariant for `searchAux` on `PADFA.build`.
Proves simultaneously:
1. Exact prefix-match and final-state equivalence (`matched = true ↔ ∃ w, evalFrom u ... = some w`),
2. Potential-bounded iteration count (`iterations + Φ(u) ≤ 1 + 2 ⌊log₂ π(r, W)⌋`),
3. Packed heavy-edge step bound (`α_pack · heavySteps ≤ (P.drop ℓ).length + 2 α_pack · iterations`),
4. Telescoping light-edge step bound (`lightSteps ≤ 37 · iterations + 18 log₂ π(u, W)`). -/
private theorem searchAux_build_spec {A : ADFA V α} {padSym : α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) {P : List α} (hP : padSym ∉ P) {α_pack : ℕ} (hα : 1 ≤ α_pack) :
    ∀ (fuel v ℓ : ℕ) (hv : v < Fintype.card V),
      ℓ ≤ P.length →
      P.length - ℓ < fuel →
      let D := build A padSym hacyc hsrc
      let ord := A.heavyOrdering hacyc hsrc
      let u := ord.symm ⟨v, hv⟩
      let res := searchAux D P α_pack fuel v ℓ
      ((res.matched = true →
          ∃ hfin : res.finalPos < Fintype.card V,
            A.evalFrom u (P.drop ℓ) = some (ord.symm ⟨res.finalPos, hfin⟩)) ∧
       (res.matched = false → A.evalFrom u (P.drop ℓ) = none)) ∧
      res.iterations + symPotential A u ≤ 1 + 2 * Nat.log 2 (A.outPathCount A.start) ∧
      α_pack * res.heavySteps ≤ (P.drop ℓ).length + 2 * α_pack * res.iterations ∧
      (res.lightSteps : ℝ) ≤
        37 * (res.iterations : ℝ) + 18 * Real.logb 2 (A.outPathCount u : ℝ) := by
  intro fuel
  induction fuel with
  | zero => intro v ℓ hv _ hlt; omega
  | succ fuel ih =>
    intro v ℓ hv hℓ_le hfuel
    dsimp only
    set D := build A padSym hacyc hsrc
    set ord := A.heavyOrdering hacyc hsrc
    set u := ord.symm ⟨v, hv⟩
    have hpot_u := symPotential_le hacyc u
    have hout_u_pos : 1 ≤ A.outPathCount u := ADFA.outPathCount_pos hacyc u
    have hlog_u_nonneg : 0 ≤ Real.logb 2 (A.outPathCount u : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hout_u_pos)
    by_cases hdone : ℓ ≥ P.length
    · have hres : searchAux D P α_pack (fuel + 1) v ℓ = ⟨true, v, 0, 0, 0⟩ := by
        unfold searchAux; simp only [hdone, ↓reduceIte]
      rw [hres]; dsimp only
      have hdrop_nil : P.drop ℓ = [] := List.drop_eq_nil_iff.mpr hdone
      have hev0 : A.evalFrom u (P.drop ℓ) = some u := by rw [hdrop_nil, ADFA.evalFrom_nil]
      refine ⟨⟨fun _ ↦ ⟨hv, hev0⟩, fun h ↦ by simp at h⟩,
        by omega, by simp, ?_⟩
      simp only [Nat.cast_zero, mul_zero, zero_add]
      linarith
    · set lcpRes := packedLCP α_pack (D.heavyString.chars.drop v) (P.drop ℓ) with hlcp_def
      set l := lcpRes.1 with hl_def
      have hl_eq : l = List.lcpLen (D.heavyString.chars.drop v) (P.drop ℓ) :=
        packedLCP_fst α_pack _ _
      have hlcp_steps : lcpRes.2 = 1 + l / α_pack := by
        rw [hl_eq]
        exact packedLCP_snd hα _ _
      have hl_le_rem : l ≤ P.length - ℓ := by
        rw [hl_eq]
        have h1 := List.lcpLen_le_length_right (D.heavyString.chars.drop v) (P.drop ℓ)
        rwa [List.length_drop] at h1
      obtain ⟨hvl, heval_heavy, hsym_heavy⟩ :=
        heavy_lcp_traversal hacyc hsrc hP hv (le_of_eq hl_eq)
      set v' := ord.symm ⟨v + l, hvl⟩
      have hpot_v' : symPotential A u = symPotential A v' := symPotential_eq_of_symLabel hsym_heavy
      have hout_v'_le : A.outPathCount v' ≤ A.outPathCount u :=
        ADFA.outPathCount_anti hacyc (ADFA.evalFrom_imp_reflTransGen heval_heavy)
      have hdiv_mul : α_pack * (l / α_pack) ≤ l := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self l α_pack
      by_cases hbreak : ℓ + l ≥ P.length
      · have hres : searchAux D P α_pack (fuel + 1) v ℓ =
            ⟨true, v + l, 1, lcpRes.2 + 1, 0⟩ := by
          unfold searchAux; simp only [← hlcp_def, ← hl_def, hdone, ↓reduceIte, hbreak]
        rw [hres]; dsimp only
        have htake_all : (P.drop ℓ).take l = P.drop ℓ := by
          rw [List.take_of_length_le]; rw [List.length_drop]; omega
        rw [htake_all] at heval_heavy
        refine ⟨⟨fun _ ↦ ⟨hvl, heval_heavy⟩, fun h ↦ by simp at h⟩, by omega, ?_, ?_⟩
        · simp only [hlcp_steps, List.length_drop, mul_one]
          have : α_pack * (1 + l / α_pack + 1) = α_pack * (l / α_pack) + 2 * α_pack := by ring
          omega
        · simp only [Nat.cast_zero, Nat.cast_one, mul_one]
          linarith
      · have hℓl_lt : ℓ + l < P.length := by omega
        have hnot_heavy : A.isHeavyEdge v' (P[ℓ + l]'hℓl_lt) = false := by
          have h1 := heavy_lcp_maximal hacyc hsrc
            (show v + List.lcpLen (D.heavyString.chars.drop v) (P.drop ℓ) < Fintype.card V by
              rw [← hl_eq]; exact hvl)
            (show ℓ + List.lcpLen (D.heavyString.chars.drop v) (P.drop ℓ) < P.length by
              rw [← hl_eq]; exact hℓl_lt)
          have h1' : A.isHeavyEdge
              (ord.symm ⟨v + List.lcpLen (D.heavyString.chars.drop v) (P.drop ℓ),
                by rw [← hl_eq]; exact hvl⟩)
              (P[ℓ + List.lcpLen (D.heavyString.chars.drop v) (P.drop ℓ)]'(by
                rw [← hl_eq]; exact hℓl_lt)) = false := h1
          simpa only [← hl_eq] using h1'
        have hsplit_P : P.drop ℓ = (P.drop ℓ).take l ++ P[ℓ + l]'hℓl_lt :: P.drop (ℓ + l + 1) := by
          have h1 := (List.take_append_drop l (P.drop ℓ)).symm
          rw [List.drop_drop] at h1
          have h2 : P.drop (ℓ + l) = P[ℓ + l]'hℓl_lt :: P.drop (ℓ + l + 1) :=
            List.drop_eq_getElem_cons hℓl_lt
          rwa [h2] at h1
        have hstep_only_light : ∀ w, A.step v' (P[ℓ + l]'hℓl_lt) = some w →
            P[ℓ + l]'hℓl_lt ∈ A.lightEdgesFrom v' := by
          intro w hs
          rw [mem_lightEdgesFrom_spec]
          refine ⟨w, hs, fun hlab ↦ ?_⟩
          have ht : A.isHeavyEdge v' (P[ℓ + l]'hℓl_lt) = true :=
            (ADFA.isHeavyEdge_eq_true_iff A v' _).mpr ⟨w, hs, hlab⟩
          rw [hnot_heavy] at ht; simp at ht
        have hB_acc : D.lightBitFID.access (v + l) = decide (A.lightEdgesFrom v').Nonempty :=
          lightBitFID_access_build A padSym hacyc hsrc hvl
        by_cases hlight : (A.lightEdgesFrom v').Nonempty
        · have hB_true : D.lightBitFID.access (v + l) = true := by
            rw [hB_acc]; exact decide_eq_true hlight
          obtain ⟨hbst_get0, hdests_get0⟩ := bsts_getElem_of_lightBit A padSym hacyc hsrc hvl hlight
          have hbst_get : D.bsts[D.lightBitFID.rank (v + l)]? =
              some (SuccinctBiasedBST.build (A.lightEdgesFrom v') (lightWeight A v')) := hbst_get0
          have hdests_get : D.dests.getD (D.lightBitFID.rank (v + l)) [] =
              (SuccinctBiasedBST.build (A.lightEdgesFrom v') (lightWeight A v')).keys.map fun c ↦
                match A.step v' c with | some w => (ord w).val | none => 0 := hdests_get0
          have hP_get : P[ℓ + l]? = some (P[ℓ + l]'hℓl_lt) := List.getElem?_eq_getElem hℓl_lt
          set c := P[ℓ + l]'hℓl_lt
          set bst := SuccinctBiasedBST.build (A.lightEdgesFrom v') (lightWeight A v')
          have hrk_steps : D.lightBitFID.rankSteps ≤ 16 := FID.rankSteps_le _
          have hw_pos : ∀ y ∈ A.lightEdgesFrom v', 0 < lightWeight A v' y :=
            fun y hy ↦ lightWeight_pos_of_mem hacyc hy
          have hsum_le_v' : ∑ x ∈ A.lightEdgesFrom v', lightWeight A v' x ≤ A.outPathCount v' :=
            sum_lightWeight_le_outPathCount hacyc v'
          cases hacc : bst.access c with
          | none =>
            have hres : searchAux D P α_pack (fuel + 1) v ℓ =
                ⟨false, v + l, 1, lcpRes.2 + 1,
                  1 + D.lightBitFID.rankSteps + bst.accessSteps c⟩ := by
              unfold searchAux
              simp only [← hlcp_def, ← hl_def, hdone, ↓reduceIte, hbreak, hB_true, Bool.not_true,
                Bool.false_eq_true, hbst_get, hP_get, hacc]
            rw [hres]; dsimp only
            have hc_not_light : c ∉ A.lightEdgesFrom v' :=
              (SuccinctBiasedBST.access_build_none_iff _ _ _).mp hacc
            have hstep_none : A.step v' c = none := by
              cases hs : A.step v' c with
              | none => rfl
              | some w => exact absurd (hstep_only_light w hs) hc_not_light
            have heval_none : A.evalFrom u (P.drop ℓ) = none := by
              rw [hsplit_P, ADFA.evalFrom_append, heval_heavy, Option.bind_some,
                ADFA.evalFrom_cons, hstep_none, Option.bind_none]
            have hbst_t := property4_bst_time_notMem_real hlight hw_pos c
            have hsum_pos : (0 : ℝ) < (∑ x ∈ A.lightEdgesFrom v', lightWeight A v' x : ℕ) := by
              obtain ⟨y, hy⟩ := hlight
              have h1 := (hw_pos y hy).trans_le
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hy)
              exact_mod_cast h1
            have hlog_le : Real.logb 2 (∑ x ∈ A.lightEdgesFrom v', lightWeight A v' x : ℕ) ≤
                Real.logb 2 (A.outPathCount u : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) hsum_pos
                (by exact_mod_cast hsum_le_v'.trans hout_v'_le)
            refine ⟨⟨fun h ↦ by simp at h, fun _ ↦ heval_none⟩, by omega, ?_, ?_⟩
            · simp only [hlcp_steps, List.length_drop, mul_one]
              have : α_pack * (1 + l / α_pack + 1) = α_pack * (l / α_pack) + 2 * α_pack := by ring
              omega
            · push_cast
              have hrk_r : (D.lightBitFID.rankSteps : ℝ) ≤ 16 := by exact_mod_cast hrk_steps
              linarith
          | some p =>
            obtain ⟨hp_lt, hp_key⟩ := (SuccinctBiasedBST.access_build_some_iff _ _ _ _).mp hacc
            have hc_light : c ∈ A.lightEdgesFrom v' :=
              (SuccinctBiasedBST.mem_keys_build_iff _ _ _).mp (hp_key ▸ List.getElem_mem hp_lt)
            obtain ⟨w, hstep_w, hne_lab⟩ := (mem_lightEdgesFrom_spec A v' c).mp hc_light
            have hdest_eq : (D.dests.getD (D.lightBitFID.rank (v + l)) []).getD p 0 =
                (ord w).val := by
              rw [hdests_get, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hp_lt, hp_key, Option.map_some, hstep_w]
              rfl
            have hres : searchAux D P α_pack (fuel + 1) v ℓ =
                let next := searchAux D P α_pack fuel (ord w).val (ℓ + l + 1)
                ⟨next.matched, next.finalPos, 1 + next.iterations,
                  lcpRes.2 + 1 + next.heavySteps,
                  1 + D.lightBitFID.rankSteps + bst.accessSteps c + 1 + next.lightSteps⟩ := by
              conv_lhs => unfold searchAux
              simp only [← hlcp_def, ← hl_def, hdone, ↓reduceIte, hbreak, hB_true, Bool.not_true,
                Bool.false_eq_true, hbst_get, hP_get, hacc, hdest_eq]
            rw [hres]; dsimp only
            have hw_lt : (ord w).val < Fintype.card V := (ord w).isLt
            have hw_symm : ord.symm ⟨(ord w).val, hw_lt⟩ = w := ord.symm_apply_apply w
            have hih := ih (ord w).val (ℓ + l + 1) hw_lt (by omega) (by omega)
            dsimp only at hih
            rw [hw_symm] at hih
            obtain ⟨⟨hih_t, hih_f⟩, hih_iter, hih_heavy, hih_light⟩ := hih
            have heval_step : A.evalFrom u (P.drop ℓ) = A.evalFrom w (P.drop (ℓ + l + 1)) := by
              rw [hsplit_P, ADFA.evalFrom_append, heval_heavy, Option.bind_some,
                ADFA.evalFrom_cons, hstep_w, Option.bind_some]
            have hpot_inc : symPotential A v' + 1 ≤ symPotential A w :=
              symPotential_lt_of_lightEdge hacyc hsrc hstep_w hne_lab
            have hbst_t := property4_bst_time_mem_real hw_pos hc_light
            rw [lightWeight_of_mem A hc_light hstep_w] at hbst_t
            have hout_w_pos : (0 : ℝ) < (A.outPathCount w : ℝ) :=
              by exact_mod_cast ADFA.outPathCount_pos hacyc w
            have hsum_pos : (0 : ℝ) < (∑ x ∈ A.lightEdgesFrom v', lightWeight A v' x : ℕ) := by
              have h1 : lightWeight A v' c ≤ ∑ x ∈ A.lightEdgesFrom v', lightWeight A v' x :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc_light
              have h2 := (hw_pos c hc_light).trans_le h1
              exact_mod_cast h2
            have hratio_le :
                ((∑ x ∈ A.lightEdgesFrom v', lightWeight A v' x : ℕ) : ℝ) /
                  (A.outPathCount w : ℝ) ≤
                (A.outPathCount u : ℝ) / (A.outPathCount w : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hsum_le_v'.trans hout_v'_le)
                (le_of_lt hout_w_pos)
            have hlog_div :
                Real.logb 2 (((∑ x ∈ A.lightEdgesFrom v', lightWeight A v' x : ℕ) : ℝ) /
                  (A.outPathCount w : ℝ)) ≤
                Real.logb 2 (A.outPathCount u : ℝ) - Real.logb 2 (A.outPathCount w : ℝ) := by
              calc Real.logb 2 (((∑ x ∈ A.lightEdgesFrom v', lightWeight A v' x : ℕ) : ℝ) /
                    (A.outPathCount w : ℝ))
                  ≤ Real.logb 2 ((A.outPathCount u : ℝ) / (A.outPathCount w : ℝ)) :=
                    Real.logb_le_logb_of_le (by norm_num) (div_pos hsum_pos hout_w_pos) hratio_le
                _ = Real.logb 2 (A.outPathCount u : ℝ) - Real.logb 2 (A.outPathCount w : ℝ) :=
                    Real.logb_div (by positivity) (by positivity)
            refine ⟨⟨fun hm ↦ ?_, fun hm ↦ ?_⟩, by omega, ?_, ?_⟩
            · obtain ⟨hfin, hev⟩ := hih_t hm
              exact ⟨hfin, heval_step.trans hev⟩
            · exact heval_step.trans (hih_f hm)
            · simp only [hlcp_steps, List.length_drop] at hih_heavy ⊢
              have h1 : α_pack * (1 + l / α_pack + 1 +
                    (searchAux D P α_pack fuel (ord w).val (ℓ + l + 1)).heavySteps) =
                  α_pack * (l / α_pack) + 2 * α_pack +
                  α_pack * (searchAux D P α_pack fuel (ord w).val (ℓ + l + 1)).heavySteps := by ring
              have h2 : 2 * α_pack * (1 + (searchAux D P α_pack fuel (ord w).val
                    (ℓ + l + 1)).iterations) =
                  2 * α_pack + 2 * α_pack * (searchAux D P α_pack fuel (ord w).val
                    (ℓ + l + 1)).iterations := by ring
              omega
            · push_cast
              have hrk_r : (D.lightBitFID.rankSteps : ℝ) ≤ 16 := by exact_mod_cast hrk_steps
              linarith
        · have hB_false : D.lightBitFID.access (v + l) = false := by
            rw [hB_acc]; exact decide_eq_false hlight
          have hres : searchAux D P α_pack (fuel + 1) v ℓ =
              ⟨false, v + l, 1, lcpRes.2 + 1, 1⟩ := by
            unfold searchAux
            simp only [← hlcp_def, ← hl_def, hdone, ↓reduceIte, hbreak, hB_false, Bool.not_false]
          rw [hres]; dsimp only
          have hstep_none : A.step v' (P[ℓ + l]'hℓl_lt) = none := by
            cases hs : A.step v' (P[ℓ + l]'hℓl_lt) with
            | none => rfl
            | some w => exact absurd ⟨_, hstep_only_light w hs⟩ hlight
          have heval_none : A.evalFrom u (P.drop ℓ) = none := by
            rw [hsplit_P, ADFA.evalFrom_append, heval_heavy, Option.bind_some,
              ADFA.evalFrom_cons, hstep_none, Option.bind_none]
          refine ⟨⟨fun h ↦ by simp at h, fun _ ↦ heval_none⟩, by omega, ?_, ?_⟩
          · simp only [hlcp_steps, List.length_drop, mul_one]
            have : α_pack * (1 + l / α_pack + 1) = α_pack * (l / α_pack) + 2 * α_pack := by ring
            omega
          · simp only [Nat.cast_one, mul_one]
            linarith

/-- Master specification of **Algorithm 2 (`alg:PADFA-search`, `main.tex:610-630`)** on
`PADFA.build A padSym hacyc hsrc` for any pattern `P` avoiding `padSym` and packing factor
`α_pack ≥ 1`. -/
theorem search_build_spec {A : ADFA V α} {padSym : α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource)
    {P : List α} (hP : padSym ∉ P) {α_pack : ℕ} (hα : 1 ≤ α_pack) :
    let D := build A padSym hacyc hsrc
    let ord := A.heavyOrdering hacyc hsrc
    let res := D.search P α_pack
    ((res.matched = true →
        ∃ hfin : res.finalPos < Fintype.card V,
          A.evalFrom A.start P = some (ord.symm ⟨res.finalPos, hfin⟩)) ∧
     (res.matched = false → A.evalFrom A.start P = none)) ∧
    res.iterations ≤ 1 + 2 * Nat.log 2 (A.outPathCount A.start) ∧
    α_pack * res.heavySteps ≤ P.length + 2 * α_pack * res.iterations ∧
    (res.lightSteps : ℝ) ≤
      37 * (res.iterations : ℝ) + 18 * Real.logb 2 (A.outPathCount A.start : ℝ) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hstart : (A.heavyOrdering hacyc hsrc).symm ⟨0, hpos⟩ = A.start := by
    apply (A.heavyOrdering hacyc hsrc).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (ADFA.heavyOrdering_start hacyc hsrc).symm
  have h := searchAux_build_spec hacyc hsrc hP hα (P.length + 1) 0 0 hpos (Nat.zero_le _) (by omega)
  simp only [hstart, List.drop_zero] at h
  unfold search
  exact ⟨h.1, by omega, h.2.2.1, h.2.2.2⟩

/-- Exact reachability / prefix-matching correctness of **Algorithm 2 (`alg:PADFA-search`)**:
`(PADFA.build ...).search P α_pack` returns `matched = true` iff `A.evalFrom A.start P` reaches a
valid state (and `finalPos` is that state's index in `heavyOrdering`). -/
theorem search_build_matched_iff {A : ADFA V α} {padSym : α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) {P : List α} (hP : padSym ∉ P) {α_pack : ℕ} (hα : 1 ≤ α_pack) :
    ((build A padSym hacyc hsrc).search P α_pack).matched = true ↔
      ∃ w : V, A.evalFrom A.start P = some w := by
  have h := (search_build_spec hacyc hsrc hP hα).1
  constructor
  · intro hm
    obtain ⟨hfin, hev⟩ := h.1 hm
    exact ⟨_, hev⟩
  · rintro ⟨w, hw⟩
    cases hm : ((build A padSym hacyc hsrc).search P α_pack).matched with
    | true => rfl
    | false =>
      have hnone := h.2 hm
      rw [hw] at hnone
      simp at hnone

/-- Exact dictionary membership correctness of **Algorithm 2 (`alg:PADFA-search`,
`main.tex:610-630`)** for `$`-terminated query strings (`P.getLast? = some endSym`, `padSym ∉ P`)
on any well-formed `$`-terminated ADFA. -/
theorem search_build_endSym_accepts_iff {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) {P : List α} (hP : padSym ∉ P)
    (hlast : P.getLast? = some endSym) {α_pack : ℕ} (hα : 1 ≤ α_pack) :
    ((build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).matched = true ↔
      P ∈ A.toDFA.accepts := by
  rw [search_build_matched_iff hwf.acyclic hwf.uniqueSource hP hα, ADFA.mem_toDFA_accepts_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_, hw⟩
    have hP_ne : P ≠ [] := by
      intro hemp; rw [hemp] at hlast; simp at hlast
    have hdecomp : P = P.dropLast ++ [endSym] := by
      have h1 := List.dropLast_append_getLast hP_ne
      have h2 : P.getLast hP_ne = endSym := by
        rw [List.getLast?_eq_some_getLast hP_ne] at hlast
        exact Option.some.inj hlast
      rw [h2] at h1
      exact h1.symm
    rw [hdecomp, ADFA.evalFrom_append_singleton] at hw
    cases h0 : A.evalFrom A.start P.dropLast with
    | none => simp [h0] at hw
    | some u =>
      simp only [h0, Option.bind_some] at hw
      have hsink : w ∈ A.sinks := ADFA.step_endSym_mem_sinks hwf hend hw
      rwa [ADFA.accept_eq_sinks hwf hend]
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩

/-- Exact dictionary membership correctness for arbitrary (not necessarily `$`-terminated) query
strings `P` (`padSym ∉ P`) via `searchExact` (`main.tex:627-628`). -/
theorem searchExact_build_accepts_iff {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) (hnp : A.NoPadSym padSym) {P : List α} (hP : padSym ∉ P)
    {α_pack : ℕ} (hα : 1 ≤ α_pack) :
    (build A padSym hwf.acyclic hwf.uniqueSource).searchExact P α_pack = true ↔
      P ∈ A.toDFA.accepts := by
  unfold searchExact
  set D := build A padSym hwf.acyclic hwf.uniqueSource
  set r := D.search P α_pack
  have hspec := (search_build_spec hwf.acyclic hwf.uniqueSource hP hα).1
  rw [ADFA.mem_toDFA_accepts_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hm, hT⟩, hB⟩
    obtain ⟨hfin, hev⟩ := hspec.1 hm
    refine ⟨_, ?_, hev⟩
    rw [ADFA.accept_eq_sinks hwf hend]
    exact (sink_iff_padSym_and_no_light hwf hnp hfin).mpr ⟨hT, hB⟩
  · rintro ⟨w, hacc, hw⟩
    have hm : r.matched = true :=
      (search_build_matched_iff hwf.acyclic hwf.uniqueSource hP hα).mpr ⟨w, hw⟩
    obtain ⟨hfin, hev⟩ := hspec.1 hm
    have hw_eq : (A.heavyOrdering hwf.acyclic hwf.uniqueSource).symm ⟨r.finalPos, hfin⟩ = w :=
      Option.some.inj (hev.symm.trans hw)
    have hsink :
        (A.heavyOrdering hwf.acyclic hwf.uniqueSource).symm ⟨r.finalPos, hfin⟩ ∈ A.sinks := by
      rw [hw_eq, ← ADFA.accept_eq_sinks hwf hend]
      exact hacc
    obtain ⟨hT, hB⟩ := (sink_iff_padSym_and_no_light hwf hnp hfin).mp hsink
    exact ⟨⟨hm, hT⟩, hB⟩

theorem lightBitFID_totalBits_build_le (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) :
    (build A padSym hacyc hsrc).lightBitFID.totalBits ≤
      Fintype.card V + fidOverheadBound (Fintype.card V) := by
  unfold build
  dsimp only
  have h := FID.totalBits_build_le ((List.range (Fintype.card V)).map fun i ↦
    if hi : i < Fintype.card V then
      decide (A.lightEdgesFrom ((A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩)).Nonempty
    else false)
  simpa only [List.length_map, List.length_range] using h

omit [DecidableEq V] in
private theorem sum_onesPositions_map_le {B : List Bool} {n : ℕ} (hB : B.length = n)
    (ord : V ≃ Fin n) (f : V → ℕ) :
    ((onesPositions B).map fun i ↦
      if hi : i < n then f (ord.symm ⟨i, hi⟩) else 0).sum ≤ ∑ v : V, f v := by
  have hnd : (onesPositions B).Nodup :=
    (onesPositions_pairwise_lt B).imp fun h ↦ Nat.ne_of_lt h
  have hsum : ((onesPositions B).map fun i ↦
      if hi : i < n then f (ord.symm ⟨i, hi⟩) else 0).sum =
      ∑ i ∈ (onesPositions B).toFinset, if hi : i < n then f (ord.symm ⟨i, hi⟩) else 0 :=
    (List.sum_toFinset _ hnd).symm
  rw [hsum]
  let S : Finset (Fin n) := (onesPositions B).toFinset.attach.image fun x ↦
    ⟨x.val, by
      have hm := List.mem_toFinset.mp x.property
      have hlt := ((onesPositions_mem_iff B x.val).mp hm).1
      omega⟩
  have hS_eq : (∑ i ∈ (onesPositions B).toFinset,
      if hi : i < n then f (ord.symm ⟨i, hi⟩) else 0) =
      ∑ j ∈ S, f (ord.symm j) := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach (onesPositions B).toFinset]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hlt : x.val < n := by
        have hm := List.mem_toFinset.mp x.property
        have hlt0 := ((onesPositions_mem_iff B x.val).mp hm).1
        omega
      simp only [hlt, ↓reduceDIte]
    · intro x _ y _ hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  rw [hS_eq]
  calc ∑ j ∈ S, f (ord.symm j)
      ≤ ∑ j : Fin n, f (ord.symm j) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    _ = ∑ v : V, f v := Fintype.sum_equiv ord.symm _ _ (fun _ ↦ rfl)

theorem bsts_length_build_le (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) :
    (build A padSym hacyc hsrc).bsts.length ≤ A.lightEdges.card := by
  let lightBits : List Bool := (List.range (Fintype.card V)).map fun i ↦
    if hi : i < Fintype.card V then
      decide (A.lightEdgesFrom ((A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩)).Nonempty
    else false
  have hB_len : lightBits.length = Fintype.card V := by simp [lightBits]
  have hlen : (build A padSym hacyc hsrc).bsts.length = (onesPositions lightBits).length := by
    unfold build; dsimp only; simp [lightBits]
  rw [hlen, ← ADFA.sum_card_lightEdgesFrom A]
  have hle_sum : (onesPositions lightBits).length ≤
      ((onesPositions lightBits).map fun i ↦
        if hi : i < Fintype.card V then
          (A.lightEdgesFrom ((A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩)).card
        else 0).sum := by
    have h1 : ∀ i ∈ onesPositions lightBits,
        1 ≤ if hi : i < Fintype.card V then
          (A.lightEdgesFrom ((A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩)).card
        else 0 := by
      intro i hi_mem
      obtain ⟨hlt, hbit⟩ := (onesPositions_mem_iff lightBits i).mp hi_mem
      rw [hB_len] at hlt
      simp only [hlt, ↓reduceDIte]
      have hget : lightBits.getD i false =
          decide (A.lightEdgesFrom ((A.heavyOrdering hacyc hsrc).symm ⟨i, hlt⟩)).Nonempty := by
        simp [lightBits, List.getD_eq_getElem?_getD, hlt]
      rw [hget] at hbit
      exact Finset.card_pos.mpr (of_decide_eq_true hbit)
    have haux : ∀ (l : List ℕ) (g : ℕ → ℕ), (∀ x ∈ l, 1 ≤ g x) → l.length ≤ (l.map g).sum := by
      intro l g hg
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have ha := hg a List.mem_cons_self
        have has := ih (fun x hx ↦ hg x (List.mem_cons_of_mem a hx))
        omega
    exact haux _ _ h1
  exact hle_sum.trans
    (sum_onesPositions_map_le hB_len (A.heavyOrdering hacyc hsrc) fun v ↦ (A.lightEdgesFrom v).card)

theorem dests_length_build_eq (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) :
    (build A padSym hacyc hsrc).dests.length = (build A padSym hacyc hsrc).bsts.length := by
  unfold build; dsimp only; simp

theorem sum_dests_length_build_le (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) :
    ((build A padSym hacyc hsrc).dests.map List.length).sum ≤ A.lightEdges.card := by
  let lightBits : List Bool := (List.range (Fintype.card V)).map fun i ↦
    if hi : i < Fintype.card V then
      decide (A.lightEdgesFrom ((A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩)).Nonempty
    else false
  have hB_len : lightBits.length = Fintype.card V := by simp [lightBits]
  have heq : ((build A padSym hacyc hsrc).dests.map List.length).sum =
      ((onesPositions lightBits).map fun i ↦
        if hi : i < Fintype.card V then
          (A.lightEdgesFrom ((A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩)).card
        else 0).sum := by
    unfold build; dsimp only
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    split_ifs with hi
    · simp only [List.length_map, SuccinctBiasedBST.keys_length_build]
    · simp
  rw [heq, ← ADFA.sum_card_lightEdgesFrom A]
  exact sum_onesPositions_map_le hB_len (A.heavyOrdering hacyc hsrc) fun v ↦
    (A.lightEdgesFrom v).card

theorem sum_bsts_totalBits_build_le (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) (σ : ℕ) :
    ((build A padSym hacyc hsrc).bsts.map fun b ↦ b.totalBits σ).sum ≤
      ∑ v : V, ((2 + Nat.clog 2 σ) * (A.lightEdgesFrom v).card +
        fidOverheadBound (2 * (A.lightEdgesFrom v).card)) := by
  let lightBits : List Bool := (List.range (Fintype.card V)).map fun i ↦
    if hi : i < Fintype.card V then
      decide (A.lightEdgesFrom ((A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩)).Nonempty
    else false
  have hB_len : lightBits.length = Fintype.card V := by simp [lightBits]
  have hstep : ((build A padSym hacyc hsrc).bsts.map fun b ↦ b.totalBits σ).sum ≤
      ((onesPositions lightBits).map fun i ↦
        if hi : i < Fintype.card V then
          let u := (A.heavyOrdering hacyc hsrc).symm ⟨i, hi⟩
          (2 + Nat.clog 2 σ) * (A.lightEdgesFrom u).card +
            fidOverheadBound (2 * (A.lightEdgesFrom u).card)
        else 0).sum := by
    unfold build; dsimp only
    rw [List.map_map]
    have hpw : ∀ (l : List ℕ) (f₁ f₂ : ℕ → ℕ), (∀ x ∈ l, f₁ x ≤ f₂ x) →
        (l.map f₁).sum ≤ (l.map f₂).sum := by
      intro l f₁ f₂ hle
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hle a List.mem_cons_self)
          (ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx))
    refine hpw (onesPositions lightBits) _ _ fun i hi_mem ↦ ?_
    simp only [Function.comp_def]
    split_ifs with hi
    · exact property3_bst_space_bound _ _ σ
    · exfalso
      have hlt := ((onesPositions_mem_iff lightBits i).mp hi_mem).1
      rw [hB_len] at hlt
      exact hi hlt
  exact hstep.trans (sum_onesPositions_map_le hB_len (A.heavyOrdering hacyc hsrc) fun v ↦
    (2 + Nat.clog 2 σ) * (A.lightEdgesFrom v).card +
      fidOverheadBound (2 * (A.lightEdgesFrom v).card))

end BuildProperties

theorem SearchResult.totalSteps_eq (r : SearchResult) :
    r.totalSteps = r.heavySteps + r.lightSteps + 1 := by
  rw [SearchResult.totalSteps]

theorem totalBits_eq {α : Type*} (P : PADFA α) (σ : ℕ) :
    P.totalBits σ =
      P.heavyString.bitSize σ + P.lightBitFID.totalBits +
      (P.bsts.map fun b ↦ b.totalBits σ).sum +
      P.bsts.length * Nat.clog 2 ((P.bsts.map fun b ↦ b.totalBits σ).sum + 1) +
      (P.dests.map List.length).sum * Nat.clog 2 (P.numStates + 1) +
      P.dests.length * Nat.clog 2 ((P.dests.map List.length).sum + 1) := by
  rw [totalBits]

end PADFA

end Papers.arxiv_2410_07602
