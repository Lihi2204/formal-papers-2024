module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, "Binary weights spanning
   trees and the $k$-red spanning tree problem in linear time", arXiv:2401.07341,
   https://arxiv.org/abs/2401.07341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import Papers.arxiv_2401_07341.ComponentCriteria
public import Papers.arxiv_2401_07341.LinearTimeBFSSpec
public import Papers.arxiv_2401_07341.LinearTimeCSR
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Algorithms for Binary-Weight MST, MaxST, and $k$-Red Decision

This module defines the CSR Word-RAM input model `BinaryGraphCSR` for binary-weight (red/blue)
undirected graphs, establishes the shared edge-array graph helpers, and builds and verifies three
end-to-end `O(n + m)` deterministic, `rand`-free, width-blind Word-RAM `Program .standard r`
machines:

* `binaryMST_wordRAM_linear_time`: computes a minimum-weight spanning tree $T_{\min}$ (maximizing
  red edges) in `O(n + m)` Word-RAM steps (Section 2, `main.tex:72-86`).
* `binaryMaxST_wordRAM_linear_time`: computes a maximum-weight spanning tree $T_{\max}$ (maximizing
  blue edges) in `O(n + m)` Word-RAM steps (Section 2, `main.tex:88-92`).
* `kRedDecide_wordRAM_linear_time`: decides `ExistsKRedSpanningTree G E_r k` in `O(n + m)` Word-RAM
  steps using the sharp repaired forest-size criterion (Sections 2–3, `main.tex:90-112`).

The repaired 5-step `O(n + m)` constructive `k`-red spanning tree algorithm is formalized in
`Papers.arxiv_2401_07341.LinearTimeKRed`.

## Main definitions

* `BinaryGraphCSR`, `BinaryGraphCSR.mR`, `BinaryGraphCSR.mB`, `BinaryGraphCSR.m`,
  `BinaryGraphCSR.IsValid`, `BinaryGraphCSR.redSimpleGraph`, `BinaryGraphCSR.blueSimpleGraph`,
  `BinaryGraphCSR.toSimpleGraph`, `BinaryGraphCSR.redEdgeSet`.
* `BinaryGraphCSR.encode`, `BinaryGraphCSR.encodeK`, `BinaryGraphCSR.wordBound`,
  `BinaryGraphCSR.wordBoundK`.
* `TwoPassCtx`, `twoPassSpanningTreeProg`, `binaryMSTProg`, `binaryMaxSTProg`, `kRedDecideProg`.

## Main results

* `binaryMST_wordRAM_linear_time`: `O(n + m)` Word-RAM binary-weight MST algorithm.
* `binaryMaxST_wordRAM_linear_time`: `O(n + m)` Word-RAM binary-weight MaxST algorithm.
* `kRedDecide_wordRAM_linear_time`: `O(n + m)` Word-RAM decision algorithm for
  `ExistsKRedSpanningTree`.
-/

public section

namespace Papers.arxiv_2401_07341

open Cslib.Algorithms.WordRAM.DFS (CSRAt csrOffset csrOffset_mono csrOffset_succ)
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization SimpleGraph
open StateTransitionSpec (clientResult_bind clientResult_pure clientState_bind clientState_pure)

/-! ### CSR input model for binary-weight (red/blue) undirected graphs -/

/-- A binary-weight undirected graph on `Fin n` presented via separate red and blue adjacency lists
for compressed-sparse-row (CSR) Word-RAM input encoding. -/
structure BinaryGraphCSR where
  /-- Number of vertices. -/
  n : ℕ
  /-- Red-edge adjacency lists (0-weight edges). -/
  adjR : Fin n → List (Fin n)
  /-- Blue-edge adjacency lists (1-weight edges). -/
  adjB : Fin n → List (Fin n)

namespace BinaryGraphCSR

/-- Number of directed red arcs `∑ u, (g.adjR u).length`. -/
@[expose] def mR (g : BinaryGraphCSR) : ℕ := csrOffset g.adjR g.n

/-- Number of directed blue arcs `∑ u, (g.adjB u).length`. -/
@[expose] def mB (g : BinaryGraphCSR) : ℕ := csrOffset g.adjB g.n

/-- Total number of directed arcs `g.mR + g.mB`. -/
@[expose] def m (g : BinaryGraphCSR) : ℕ := g.mR + g.mB

/-- Validity of a binary-weight CSR graph: both red and blue adjacency lists are loopless and
symmetric, and the red and blue edge sets are disjoint. -/
structure IsValid (g : BinaryGraphCSR) : Prop where
  /-- Red adjacency lists contain no self-loops. -/
  irreflR : ∀ u : Fin g.n, u ∉ g.adjR u
  /-- Red adjacency lists are symmetric. -/
  symmR : ∀ u v : Fin g.n, v ∈ g.adjR u ↔ u ∈ g.adjR v
  /-- Blue adjacency lists contain no self-loops. -/
  irreflB : ∀ u : Fin g.n, u ∉ g.adjB u
  /-- Blue adjacency lists are symmetric. -/
  symmB : ∀ u v : Fin g.n, v ∈ g.adjB u ↔ u ∈ g.adjB v
  /-- No edge appears in both the red and blue adjacency lists. -/
  disjRB : ∀ u v : Fin g.n, v ∈ g.adjR u → v ∉ g.adjB u

/-- Red subgraph `G_r` of a valid `BinaryGraphCSR`. -/
@[expose] def redSimpleGraph (g : BinaryGraphCSR) (hv : g.IsValid) : SimpleGraph (Fin g.n) where
  Adj u v := v ∈ g.adjR u
  symm := ⟨fun u v h ↦ (hv.symmR u v).mp h⟩
  loopless := ⟨hv.irreflR⟩

/-- Blue subgraph `G_b` of a valid `BinaryGraphCSR`. -/
@[expose] def blueSimpleGraph (g : BinaryGraphCSR) (hv : g.IsValid) : SimpleGraph (Fin g.n) where
  Adj u v := v ∈ g.adjB u
  symm := ⟨fun u v h ↦ (hv.symmB u v).mp h⟩
  loopless := ⟨hv.irreflB⟩

/-- Underlying undirected graph `G = G_r ⊔ G_b` of a valid `BinaryGraphCSR`. -/
@[expose] def toSimpleGraph (g : BinaryGraphCSR) (hv : g.IsValid) : SimpleGraph (Fin g.n) :=
  g.redSimpleGraph hv ⊔ g.blueSimpleGraph hv

/-- Set `E_r` of red edges of a valid `BinaryGraphCSR`. -/
@[expose] def redEdgeSet (g : BinaryGraphCSR) (hv : g.IsValid) : Set (Sym2 (Fin g.n)) :=
  (g.redSimpleGraph hv).edgeSet

/-- Adjacency characterization of `redSimpleGraph`. -/
theorem redSimpleGraph_adj {g : BinaryGraphCSR} (hv : g.IsValid) (u v : Fin g.n) :
    (g.redSimpleGraph hv).Adj u v ↔ v ∈ g.adjR u := Iff.rfl

/-- Adjacency characterization of `blueSimpleGraph`. -/
theorem blueSimpleGraph_adj {g : BinaryGraphCSR} (hv : g.IsValid) (u v : Fin g.n) :
    (g.blueSimpleGraph hv).Adj u v ↔ v ∈ g.adjB u := Iff.rfl

/-- Adjacency characterization of `toSimpleGraph`. -/
theorem toSimpleGraph_adj {g : BinaryGraphCSR} (hv : g.IsValid) (u v : Fin g.n) :
    (g.toSimpleGraph hv).Adj u v ↔ v ∈ g.adjR u ∨ v ∈ g.adjB u := Iff.rfl

/-- `redGraph` of `g.toSimpleGraph hv` recovers `g.redSimpleGraph hv`. -/
theorem redGraph_toSimpleGraph (g : BinaryGraphCSR) (hv : g.IsValid) :
    redGraph (g.toSimpleGraph hv) (g.redEdgeSet hv) = g.redSimpleGraph hv := by
  ext u v
  simp only [redGraph_adj, toSimpleGraph_adj, redEdgeSet, mem_edgeSet, redSimpleGraph_adj]
  tauto

/-- `blueGraph` of `g.toSimpleGraph hv` recovers `g.blueSimpleGraph hv`. -/
theorem blueGraph_toSimpleGraph (g : BinaryGraphCSR) (hv : g.IsValid) :
    blueGraph (g.toSimpleGraph hv) (g.redEdgeSet hv) = g.blueSimpleGraph hv := by
  ext u v
  simp only [blueGraph_adj, toSimpleGraph_adj, redEdgeSet, mem_edgeSet, redSimpleGraph_adj,
    blueSimpleGraph_adj]
  constructor
  · rintro ⟨hR | hB, hnotR⟩
    · exact (hnotR hR).elim
    · exact hB
  · intro hB
    exact ⟨Or.inr hB, fun hR ↦ hv.disjRB u v hR hB⟩

/-- The red and blue edge sets of a valid `BinaryGraphCSR` are disjoint. -/
theorem disjoint_red_blue_edgeSet (g : BinaryGraphCSR) (hv : g.IsValid) :
    Disjoint (g.redSimpleGraph hv).edgeSet (g.blueSimpleGraph hv).edgeSet := by
  rw [Set.disjoint_left]
  intro e heR heB
  induction e using Sym2.ind with
  | _ u v => exact hv.disjRB u v heR heB

/-- CSR word block (`n + 1` offsets followed by `csrOffset adj n` neighbor indices). -/
@[expose] def csrWords (n : ℕ) (adj : Fin n → List (Fin n)) : List ℕ :=
  (List.range (n + 1)).map (csrOffset adj) ++
    (List.finRange n).flatMap fun u ↦ (adj u).map Fin.val

/-- Word-RAM CSR input encoding `[n, mR, mB] ++ csrWords(adjR) ++ csrWords(adjB)`. -/
@[expose] def encode (g : BinaryGraphCSR) : List ℕ :=
  g.n :: g.mR :: g.mB :: (csrWords g.n g.adjR ++ csrWords g.n g.adjB)

/-- Word-RAM CSR input encoding `[n, mR, mB, k] ++ csrWords(adjR) ++ csrWords(adjB)`. -/
@[expose] def encodeK (g : BinaryGraphCSR) (k : ℕ) : List ℕ :=
  g.n :: g.mR :: g.mB :: k :: (csrWords g.n g.adjR ++ csrWords g.n g.adjB)

/-- Linear word-size bound for binary-weight MST / MaxST algorithms. -/
@[expose] def wordBound (g : BinaryGraphCSR) : ℕ := 100 * (g.n + g.m + 1)

/-- Linear word-size bound for $k$-red decision and construction algorithms. -/
@[expose] def wordBoundK (g : BinaryGraphCSR) (k : ℕ) : ℕ := 150 * (g.n + g.m + 1) + k

/-- Semantic characterization of `BinaryGraphCSR.mR` as `csrOffset g.adjR g.n`. -/
theorem mR_eq_csrOffset (g : BinaryGraphCSR) : g.mR = csrOffset g.adjR g.n := rfl

/-- Semantic characterization of `BinaryGraphCSR.mB` as `csrOffset g.adjB g.n`. -/
theorem mB_eq_csrOffset (g : BinaryGraphCSR) : g.mB = csrOffset g.adjB g.n := rfl

/-- Semantic characterization of `BinaryGraphCSR.m` as `g.mR + g.mB`. -/
theorem m_eq_add (g : BinaryGraphCSR) : g.m = g.mR + g.mB := rfl

/-- Semantic formula for `BinaryGraphCSR.wordBound`. -/
theorem wordBound_eq_mul (g : BinaryGraphCSR) : g.wordBound = 100 * (g.n + g.m + 1) := rfl

/-- Semantic formula for `BinaryGraphCSR.wordBoundK`. -/
theorem wordBoundK_eq_add (g : BinaryGraphCSR) (k : ℕ) :
    g.wordBoundK k = 150 * (g.n + g.m + 1) + k := rfl

private theorem length_flatMap_take {N : ℕ} (adj : Fin N → List (Fin N)) (u : ℕ) :
    (((List.finRange N).take u).flatMap fun v ↦ (adj v).map Fin.val).length =
      csrOffset adj u := by
  simp [csrOffset, List.length_flatMap]

private theorem length_arcs {N : ℕ} (adj : Fin N → List (Fin N)) :
    ((List.finRange N).flatMap fun v ↦ (adj v).map Fin.val).length = csrOffset adj N := by
  have h := length_flatMap_take adj N
  rwa [List.take_of_length_le (by simp)] at h

private theorem length_csrWords (n : ℕ) (adj : Fin n → List (Fin n)) :
    (csrWords n adj).length = n + 1 + csrOffset adj n := by
  rw [csrWords, List.length_append, List.length_map, List.length_range, length_arcs]

/-- Length of `g.encode` is `2 * g.n + g.m + 5`. -/
theorem length_encode (g : BinaryGraphCSR) : g.encode.length = 2 * g.n + g.m + 5 := by
  simp only [encode, List.length_cons, List.length_append, length_csrWords, m, mR, mB]
  omega

/-- Length of `g.encodeK k` is `2 * g.n + g.m + 6`. -/
theorem length_encodeK (g : BinaryGraphCSR) (k : ℕ) :
    (g.encodeK k).length = 2 * g.n + g.m + 6 := by
  simp only [encodeK, List.length_cons, List.length_append, length_csrWords, m, mR, mB]
  omega

private theorem getElem?_arcs {N : ℕ} (adj : Fin N → List (Fin N)) (u : Fin N) (k : ℕ)
    (hk : k < (adj u).length) :
    ((List.finRange N).flatMap fun v ↦ (adj v).map Fin.val)[csrOffset adj u.val + k]? =
      some ((adj u)[k]).val := by
  have hsplit : List.finRange N =
      (List.finRange N).take u.val ++ u :: (List.finRange N).drop (u.val + 1) := by
    conv_lhs => rw [← List.take_append_drop u.val (List.finRange N)]
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons,
    List.getElem?_append_right (by rw [length_flatMap_take]; omega), length_flatMap_take,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hk)]
  simp [hk]

private theorem csrAt_of_encode_slice {n : ℕ} (adj : Fin n → List (Fin n)) (pre post : List ℕ) :
    CSRAt adj (pre.length + 1) (pre.length + 1 + (n + 1))
      (Memory.State.init (pre ++ csrWords n adj ++ post)).mem := by
  have hoffs : ((List.range (n + 1)).map (csrOffset adj)).length = n + 1 := by simp
  have hmem : ∀ j, (Memory.State.init (pre ++ csrWords n adj ++ post)).mem (pre.length + 1 + j) =
      (csrWords n adj ++ post).getD j 0 := fun j ↦ by
    rw [List.append_assoc]
    exact Data.init_mem_append (r := 0) pre (csrWords n adj ++ post) j
  refine ⟨fun u hu ↦ ?_, fun u k hk ↦ ?_⟩
  · rw [hmem u, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [length_csrWords]; omega),
      csrWords, List.getElem?_append_left (by rw [hoffs]; omega)]
    simp [Nat.lt_succ_of_le hu]
  · have hstep : csrOffset adj u.val + k < csrOffset adj n := by
      have h1 := csrOffset_succ adj u.isLt
      simp only [Fin.eta] at h1
      have h2 := csrOffset_mono adj (by omega : u.val + 1 ≤ n)
      omega
    have hadr : pre.length + 1 + (n + 1) + csrOffset adj u.val + k =
        pre.length + 1 + (n + 1 + (csrOffset adj u.val + k)) := by omega
    rw [hadr, hmem, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [length_csrWords]; omega),
      csrWords, List.getElem?_append_right (by rw [hoffs]; omega), hoffs, Nat.add_sub_cancel_left,
      getElem?_arcs adj u k hk]
    rfl

/-- Every word of `csrWords n adj` is bounded by `max n (csrOffset adj n)`. -/
private theorem mem_csrWords_le {n : ℕ} {adj : Fin n → List (Fin n)} {v : ℕ}
    (hv : v ∈ csrWords n adj) : v ≤ n + csrOffset adj n := by
  simp only [csrWords, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hv
  rcases hv with ⟨a, ha, rfl⟩ | ⟨u, -, e, -, rfl⟩
  · have := csrOffset_mono adj (by omega : a ≤ n); omega
  · have := e.isLt; omega

/-- Every word of `g.encode`, and its length, fits any word width admitting `g.wordBound`. -/
theorem inputFits_encode (g : BinaryGraphCSR) {w : ℕ} (hfit : Fits w g.wordBound) :
    InputFits w g.encode := by
  refine ⟨hfit.of_le (by rw [length_encode]; unfold wordBound; omega), fun v hv ↦ hfit.of_le ?_⟩
  simp only [encode, List.mem_cons, List.mem_append] at hv
  rcases hv with rfl | rfl | rfl | hvR | hvB
  · unfold wordBound; omega
  · unfold wordBound m; omega
  · unfold wordBound m; omega
  · have := mem_csrWords_le hvR; unfold wordBound m mR; omega
  · have := mem_csrWords_le hvB; unfold wordBound m mB; omega

/-- Every word of `g.encodeK k`, and its length, fits any word width admitting `g.wordBoundK k`. -/
theorem inputFits_encodeK (g : BinaryGraphCSR) (k : ℕ) {w : ℕ} (hfit : Fits w (g.wordBoundK k)) :
    InputFits w (g.encodeK k) := by
  refine ⟨hfit.of_le (by rw [length_encodeK]; unfold wordBoundK; omega), fun v hv ↦ hfit.of_le ?_⟩
  simp only [encodeK, List.mem_cons, List.mem_append] at hv
  rcases hv with rfl | rfl | rfl | rfl | hvR | hvB
  · unfold wordBoundK; omega
  · unfold wordBoundK m; omega
  · unfold wordBoundK m; omega
  · unfold wordBoundK; omega
  · have := mem_csrWords_le hvR; unfold wordBoundK m mR; omega
  · have := mem_csrWords_le hvB; unfold wordBoundK m mB; omega

/-- `g.encode` installs the red graph as a `SymCSRAt` at `(4, 5 + g.n)`. -/
theorem symCSRAt_red_encode (g : BinaryGraphCSR) (hv : g.IsValid) :
    SymCSRAt g.n g.mR (g.redSimpleGraph hv) 4 (5 + g.n) (Memory.State.init g.encode).mem := by
  have hcsr : CSRAt g.adjR 4 (5 + g.n) (Memory.State.init g.encode).mem := by
    have h := csrAt_of_encode_slice g.adjR [g.n, g.mR, g.mB] (csrWords g.n g.adjB)
    simpa only [encode, List.length_cons, List.length_nil, List.cons_append, List.nil_append,
      Nat.reduceAdd, show 4 + (g.n + 1) = 5 + g.n by omega] using h
  exact symCSRAt_of_csrAt (fun _ _ ↦ Iff.rfl) hcsr

/-- `g.encode` installs the blue graph as a `SymCSRAt` at `(5 + g.n + g.mR, 6 + 2 * g.n + g.mR)`. -/
theorem symCSRAt_blue_encode (g : BinaryGraphCSR) (hv : g.IsValid) :
    SymCSRAt g.n g.mB (g.blueSimpleGraph hv) (5 + g.n + g.mR) (6 + 2 * g.n + g.mR)
      (Memory.State.init g.encode).mem := by
  have hcsr : CSRAt g.adjB (5 + g.n + g.mR) (6 + 2 * g.n + g.mR)
      (Memory.State.init g.encode).mem := by
    have h := csrAt_of_encode_slice g.adjB ([g.n, g.mR, g.mB] ++ csrWords g.n g.adjR) []
    have hpre : ([g.n, g.mR, g.mB] ++ csrWords g.n g.adjR).length = 4 + g.n + g.mR := by
      simp only [List.length_append, List.length_cons, List.length_nil, length_csrWords, mR]; omega
    have hlst : ([g.n, g.mR, g.mB] ++ csrWords g.n g.adjR) ++ csrWords g.n g.adjB ++ [] =
        g.encode := by simp [encode]
    rw [hpre, hlst, show 4 + g.n + g.mR + 1 = 5 + g.n + g.mR by omega,
      show 5 + g.n + g.mR + (g.n + 1) = 6 + 2 * g.n + g.mR by omega] at h
    exact h
  exact symCSRAt_of_csrAt (fun _ _ ↦ Iff.rfl) hcsr

/-- `g.encodeK k` installs the red graph as a `SymCSRAt` at `(5, 6 + g.n)`. -/
theorem symCSRAt_red_encodeK (g : BinaryGraphCSR) (hv : g.IsValid) (k : ℕ) :
    SymCSRAt g.n g.mR (g.redSimpleGraph hv) 5 (6 + g.n) (Memory.State.init (g.encodeK k)).mem := by
  have hcsr : CSRAt g.adjR 5 (6 + g.n) (Memory.State.init (g.encodeK k)).mem := by
    have h := csrAt_of_encode_slice g.adjR [g.n, g.mR, g.mB, k] (csrWords g.n g.adjB)
    simpa only [encodeK, List.length_cons, List.length_nil, List.cons_append, List.nil_append,
      Nat.reduceAdd, show 5 + (g.n + 1) = 6 + g.n by omega] using h
  exact symCSRAt_of_csrAt (fun _ _ ↦ Iff.rfl) hcsr

/-- `g.encodeK k` installs the blue graph as a `SymCSRAt` at
`(6 + g.n + g.mR, 7 + 2 * g.n + g.mR)`. -/
theorem symCSRAt_blue_encodeK (g : BinaryGraphCSR) (hv : g.IsValid) (k : ℕ) :
    SymCSRAt g.n g.mB (g.blueSimpleGraph hv) (6 + g.n + g.mR) (7 + 2 * g.n + g.mR)
      (Memory.State.init (g.encodeK k)).mem := by
  have hcsr : CSRAt g.adjB (6 + g.n + g.mR) (7 + 2 * g.n + g.mR)
      (Memory.State.init (g.encodeK k)).mem := by
    have h := csrAt_of_encode_slice g.adjB ([g.n, g.mR, g.mB, k] ++ csrWords g.n g.adjR) []
    have hpre : ([g.n, g.mR, g.mB, k] ++ csrWords g.n g.adjR).length = 5 + g.n + g.mR := by
      simp only [List.length_append, List.length_cons, List.length_nil, length_csrWords, mR]; omega
    have hlst : ([g.n, g.mR, g.mB, k] ++ csrWords g.n g.adjR) ++ csrWords g.n g.adjB ++ [] =
        g.encodeK k := by simp [encodeK]
    rw [hpre, hlst, show 5 + g.n + g.mR + 1 = 6 + g.n + g.mR by omega,
      show 6 + g.n + g.mR + (g.n + 1) = 7 + 2 * g.n + g.mR by omega] at h
    exact h
  exact symCSRAt_of_csrAt (fun _ _ ↦ Iff.rfl) hcsr

end BinaryGraphCSR

/-! ### Shared edge-array graph helpers -/

/-- Concatenating two edge arrays in memory yields the supremum of their `edgeArrayGraph`s. -/
theorem edgeArrayGraph_append {n e₁ e₂ outU outV u₁ v₁ u₂ v₂ : ℕ} {mem mem₁ mem₂ : ℕ → ℕ}
    (h1 : ∀ i < e₁, mem (outU + i) = mem₁ (u₁ + i) ∧ mem (outV + i) = mem₁ (v₁ + i))
    (h2 : ∀ i < e₂, mem (outU + (e₁ + i)) = mem₂ (u₂ + i) ∧ mem (outV + (e₁ + i)) = mem₂ (v₂ + i)) :
    edgeArrayGraph n (e₁ + e₂) outU outV mem =
      edgeArrayGraph n e₁ u₁ v₁ mem₁ ⊔ edgeArrayGraph n e₂ u₂ v₂ mem₂ := by
  ext a b
  simp only [edgeArrayGraph_adj_iff, sup_adj]
  constructor
  · rintro ⟨hne, i, hi, hdir⟩
    by_cases hlt : i < e₁
    · left
      obtain ⟨hu, hv⟩ := h1 i hlt
      exact ⟨hne, i, hlt, by rwa [← hu, ← hv]⟩
    · right
      have hj : i - e₁ < e₂ := by omega
      obtain ⟨hu, hv⟩ := h2 (i - e₁) hj
      rw [show e₁ + (i - e₁) = i by omega] at hu hv
      exact ⟨hne, i - e₁, hj, by rwa [← hu, ← hv]⟩
  · rintro (⟨hne, i, hi, hdir⟩ | ⟨hne, i, hi, hdir⟩)
    · obtain ⟨hu, hv⟩ := h1 i hi
      exact ⟨hne, i, by omega, by rwa [hu, hv]⟩
    · obtain ⟨hu, hv⟩ := h2 i hi
      exact ⟨hne, e₁ + i, by omega, by rwa [hu, hv]⟩

/-- An `edgeArrayGraph` of length `L` has at most `L` undirected edges. -/
theorem ncard_edgeSet_edgeArrayGraph_le (n L uBase vBase : ℕ) (mem : ℕ → ℕ) :
    (edgeArrayGraph n L uBase vBase mem).edgeSet.ncard ≤ L := by
  induction L with
  | zero =>
    have hbot : edgeArrayGraph n 0 uBase vBase mem = ⊥ := by
      ext a b; simp [edgeArrayGraph_adj_iff]
    rw [hbot, edgeSet_bot, Set.ncard_empty]
  | succ L ih =>
    by_cases hvalid : mem (uBase + L) < n ∧ mem (vBase + L) < n ∧ mem (uBase + L) ≠ mem (vBase + L)
    · let u : Fin n := ⟨mem (uBase + L), hvalid.1⟩
      let v : Fin n := ⟨mem (vBase + L), hvalid.2.1⟩
      have hsub : (edgeArrayGraph n (L + 1) uBase vBase mem).edgeSet ⊆
          insert s(u, v) (edgeArrayGraph n L uBase vBase mem).edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeSet, edgeArrayGraph_adj_iff] at he
          obtain ⟨hne, i, hi, hdir⟩ := he
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact Set.mem_insert_of_mem _ ((edgeArrayGraph_adj_iff ..).mpr ⟨hne, i, hlt, hdir⟩)
          · left
            rw [Sym2.eq_iff]
            rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
            · exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
      calc (edgeArrayGraph n (L + 1) uBase vBase mem).edgeSet.ncard
          ≤ (insert s(u, v) (edgeArrayGraph n L uBase vBase mem).edgeSet).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (edgeArrayGraph n L uBase vBase mem).edgeSet.ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ L + 1 := Nat.add_le_add_right ih 1
    · have heq : edgeArrayGraph n (L + 1) uBase vBase mem = edgeArrayGraph n L uBase vBase mem := by
        ext a b
        simp only [edgeArrayGraph_adj_iff]
        refine ⟨?_, fun ⟨hne, i, hi, hdir⟩ ↦ ⟨hne, i, Nat.lt_succ_of_lt hi, hdir⟩⟩
        rintro ⟨hne, i, hi, hdir⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact ⟨hne, i, hlt, hdir⟩
        · exfalso
          rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hvalid ⟨h1 ▸ a.2, h2 ▸ b.2, by rw [h1, h2]; exact Fin.val_ne_of_ne hne⟩
          · exact hvalid ⟨h1 ▸ b.2, h2 ▸ a.2, by rw [h1, h2]; exact Fin.val_ne_of_ne hne.symm⟩
      rw [heq]; omega

/-- Any prefix of length `d ≤ L` of an edge array whose full graph has `L` edges has exactly `d`
edges. -/
theorem ncard_edgeSet_edgeArrayGraph_prefix {n L d uBase vBase : ℕ} {mem : ℕ → ℕ} (hd : d ≤ L)
    (hfull : (edgeArrayGraph n L uBase vBase mem).edgeSet.ncard = L) :
    (edgeArrayGraph n d uBase vBase mem).edgeSet.ncard = d := by
  have hsplit : edgeArrayGraph n L uBase vBase mem =
      edgeArrayGraph n d uBase vBase mem ⊔
        edgeArrayGraph n (L - d) (uBase + d) (vBase + d) mem := by
    have h := edgeArrayGraph_append (n := n) (e₁ := d) (e₂ := L - d)
      (outU := uBase) (outV := vBase) (u₁ := uBase) (v₁ := vBase)
      (u₂ := uBase + d) (v₂ := vBase + d) (mem := mem) (mem₁ := mem) (mem₂ := mem)
      (fun _ _ ↦ ⟨rfl, rfl⟩)
      (fun i _ ↦ ⟨by rw [Nat.add_assoc], by rw [Nat.add_assoc]⟩)
    rwa [Nat.add_sub_of_le hd] at h
  have h1 := ncard_edgeSet_edgeArrayGraph_le n d uBase vBase mem
  have h2 := ncard_edgeSet_edgeArrayGraph_le n (L - d) (uBase + d) (vBase + d) mem
  have hunion := Set.ncard_union_le
    (edgeArrayGraph n d uBase vBase mem).edgeSet
    (edgeArrayGraph n (L - d) (uBase + d) (vBase + d) mem).edgeSet
  rw [← edgeSet_sup, ← hsplit, hfull] at hunion
  omega

/-- An acyclic subgraph `T ≤ G` with `T.Reachable = G.Reachable` on a connected graph `G` is a
spanning tree of `G`. -/
theorem isSpanningTree_of_acyclic_reach_connected {V : Type*} {G T : SimpleGraph V}
    (hconn : G.Connected) (hle : T ≤ G) (hacyc : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) : G.IsSpanningTree T := by
  refine ⟨hle, ?_, hacyc⟩
  have : Nonempty V := hconn.nonempty
  refine ⟨fun u v ↦ ?_⟩
  rw [hreach]
  exact hconn u v

/-- A `SymCSRAt` layout is preserved when memory agrees on `[offBase, offBase + n + 1)` and
`[edgeBase, edgeBase + m)`. -/
theorem symCSRAt_congr {n m offBase edgeBase : ℕ} {H : SimpleGraph (Fin n)} {mem₁ mem₂ : ℕ → ℕ}
    (h : SymCSRAt n m H offBase edgeBase mem₁)
    (hoff : ∀ u ≤ n, mem₂ (offBase + u) = mem₁ (offBase + u))
    (hedge : ∀ e < m, mem₂ (edgeBase + e) = mem₁ (edgeBase + e)) :
    SymCSRAt n m H offBase edgeBase mem₂ where
  off_zero := by simpa only [Nat.add_zero] using (hoff 0 (Nat.zero_le _)).trans h.off_zero
  off_mono := fun u hu ↦ by
    rw [hoff u (Nat.le_of_lt hu), Nat.add_assoc, hoff (u + 1) hu, ← Nat.add_assoc]
    exact h.off_mono u hu
  off_end := by rw [hoff n le_rfl]; exact h.off_end
  mem_adj := fun u e he1 he2 ↦ by
    rw [hoff u.1 (Nat.le_of_lt u.2)] at he1
    rw [Nat.add_assoc, hoff (u.1 + 1) u.2, ← Nat.add_assoc] at he2
    have hem : e < m := lt_of_lt_of_le he2 (by rw [Nat.add_assoc]; exact h.off_le (u.1 + 1) u.2)
    rw [hedge e hem]
    exact h.mem_adj u e he1 he2
  adj_mem := fun u v huv ↦ by
    obtain ⟨e, he1, he2, he3⟩ := h.adj_mem u v huv
    have hem : e < m := lt_of_lt_of_le he2 (by rw [Nat.add_assoc]; exact h.off_le (u.1 + 1) u.2)
    refine ⟨e, ?_, ?_, (hedge e hem).trans he3⟩
    · rwa [hoff u.1 (Nat.le_of_lt u.2)]
    · rwa [Nat.add_assoc, hoff (u.1 + 1) u.2, ← Nat.add_assoc]

/-- A `PartitionAt` layout is preserved when memory agrees on `[partBase, partBase + 4 * n)`. -/
theorem partitionAt_congr {n partBase : ℕ} {rootOf : Fin n → Fin n} {mem₁ mem₂ : ℕ → ℕ}
    (h : PartitionAt n partBase rootOf mem₁)
    (hmem : ∀ k < 4 * n, mem₂ (partBase + k) = mem₁ (partBase + k)) :
    PartitionAt n partBase rootOf mem₂ := by
  have hmem2 : ∀ a b, a + b < 4 * n → mem₂ (partBase + a + b) = mem₁ (partBase + a + b) :=
    fun a b hab ↦ by rw [Nat.add_assoc]; exact hmem (a + b) hab
  exact
    { root_idem := h.root_idem
      root_eq := fun v ↦ (hmem v.1 (by omega)).trans (h.root_eq v)
      verts_lt := fun i hi ↦ by rw [hmem2 n i (by omega)]; exact h.verts_lt i hi
      verts_inj := fun i₁ hi₁ i₂ hi₂ heq ↦ by
        rw [hmem2 n i₁ (by omega), hmem2 n i₂ (by omega)] at heq
        exact h.verts_inj i₁ hi₁ i₂ hi₂ heq
      start_le_end := fun r ↦ by
        rw [hmem2 (2 * n) r.1 (by omega), hmem2 (3 * n) r.1 (by omega)]
        exact h.start_le_end r
      end_le_n := fun r ↦ by rw [hmem2 (3 * n) r.1 (by omega)]; exact h.end_le_n r
      slice_iff := fun r hr i hi ↦ by
        have hv : mem₂ (partBase + n + i) = mem₁ (partBase + n + i) := hmem2 n i (by omega)
        have hfin : (⟨mem₂ (partBase + n + i), by rw [hv]; exact h.verts_lt i hi⟩ : Fin n) =
            ⟨mem₁ (partBase + n + i), h.verts_lt i hi⟩ := Fin.ext hv
        rw [hmem2 (2 * n) r.1 (by omega), hmem2 (3 * n) r.1 (by omega), hfin]
        exact h.slice_iff r hr i hi }

/-- The `Fin n` discrete-partition `PartitionAt` corresponds to `⊥ : SimpleGraph (Fin n)`. -/
theorem bot_reachable_iff_id {n : ℕ} (u v : Fin n) :
    (⊥ : SimpleGraph (Fin n)).Reachable u v ↔ id u = id v := by
  constructor
  · intro hr
    obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | cons h _ => exact h.elim
  · intro heq; dsimp only [id] at heq; rw [heq]

/-! ### Unified two-pass linear-time binary-weight spanning tree program -/

/-- Context `((n, (m1, m2)), ((off1, edge1), (off2, edge2)))` for `twoPassSpanningTreeProg`. -/
abbrev TwoPassCtx : Type := (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))

/-- Unified two-pass `O(n + m)` spanning tree program: runs BFS1 on graph 1 over the discrete
partition to build a maximal forest `F1` and its component partition `P1`, runs BFS2 on graph 2
over `P1` to add cross edges `F2`, and copies `F1` and `F2` into `(outBase, outBase + n)`,
returning `outBase`. -/
def twoPassSpanningTreeProg (d : TwoPassCtx) : Memory.Prog ℕ := do
  let n := d.1.1
  let m1 := d.1.2.1
  let m2 := d.1.2.2
  let off1 := d.2.1.1
  let edge1 := d.2.1.2
  let off2 := d.2.2.1
  let edge2 := d.2.2.2
  let outBase ← Memory.allocDirty (2 * n)
  let p0 ← Memory.allocDirty (4 * n)
  let bfs1 ← Memory.allocDirty (5 * n + 10)
  let p1 ← Memory.allocDirty (4 * n)
  let aux1 ← Memory.allocDirty (2 * n)
  let bfs2 ← Memory.allocDirty (5 * n + 10)
  initDiscretePart (n, p0)
  let e1 ← shrunkBfsProg (((n, m1), (off1, edge1)), (p0, bfs1))
  copyRange ((bfs1, p1), n)
  buildPartitionProg ((n, p1), aux1)
  let e2 ← shrunkBfsProg (((n, m2), (off2, edge2)), (p1, bfs2))
  if e1 ≤ n then
    if e2 ≤ n then
      if e1 + e2 ≤ n then
        copyRange ((bfs1 + 3 * n, outBase), e1)
        copyRange ((bfs1 + 4 * n, outBase + n), e1)
        copyRange ((bfs2 + 3 * n, outBase + e1), e2)
        copyRange ((bfs2 + 4 * n, outBase + n + e1), e2)
        pure outBase
      else pure outBase
    else pure outBase
  else pure outBase

private theorem twoPassSpanningTreeProg_realizes :
    Realizes .exact twoPassSpanningTreeProg (WordEncoding.encode (α := TwoPassCtx))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        Fits w (s.frontier + 22 * d.1.1 + 20) ∧
        Fits w (d.2.1.1 + d.1.1 + 1) ∧ Fits w (d.2.1.2 + d.1.2.1) ∧
        Fits w (d.2.2.1 + d.1.1 + 1) ∧ Fits w (d.2.2.2 + d.1.2.2) ∧
        Fits w (3 * d.1.1 + d.1.2.1) ∧ Fits w (3 * d.1.1 + d.1.2.2))
      (fun _ _ ↦ 0) := by
  unfold twoPassSpanningTreeProg
  realize [initDiscretePart_realizes, shrunkBfsProg_realizes, copyRange_realizes,
    buildPartitionProg_realizes]
  all_goals
    rcases d with ⟨⟨n, ⟨m1, m2⟩⟩, ⟨⟨off1, edge1⟩, ⟨off2, edge2⟩⟩⟩
    dsimp only at *
    first
      | exact h.1.of_le (by omega)
      | exact h.2.1.of_le (by omega)
      | exact h.2.2.1.of_le (by omega)
      | exact h.2.2.2.1.of_le (by omega)
      | exact h.2.2.2.2.1.of_le (by omega)
      | exact h.2.2.2.2.2.1.of_le (by omega)
      | exact h.2.2.2.2.2.2.of_le (by omega)

private theorem memoryCost_twoPassSpanningTreeProg_le (d : TwoPassCtx) (s : Memory.State) :
    memoryCost (twoPassSpanningTreeProg d) s ≤ 126 * d.1.1 + 16 * d.1.2.1 + 16 * d.1.2.2 + 28 := by
  rcases d with ⟨⟨n, ⟨m1, m2⟩⟩, ⟨⟨off1, edge1⟩, ⟨off2, edge2⟩⟩⟩
  unfold twoPassSpanningTreeProg; dsimp only
  repeat rw [memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty,
    clientResult_allocDirty]
  dsimp only
  simp only [memoryCost_bind']
  set s0 : Memory.State := ⟨s.mem, s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n +
    (5 * n + 10)⟩
  have c1 := memoryCost_initDiscretePart_le n (s.frontier + 2 * n) s0
  set s1 := (Memory.spec 0).clientState s0 (initDiscretePart (n, s.frontier + 2 * n))
  have c2 := memoryCost_shrunkBfsProg_le n m1 off1 edge1 (s.frontier + 2 * n)
    (s.frontier + 2 * n + 4 * n) s1
  set s2 := (Memory.spec 0).clientState s1
    (shrunkBfsProg (((n, m1), (off1, edge1)), (s.frontier + 2 * n, s.frontier + 2 * n + 4 * n)))
  have c3 := memoryCost_copyRange_le (s.frontier + 2 * n + 4 * n)
    (s.frontier + 2 * n + 4 * n + (5 * n + 10)) n s2
  set s3 := (Memory.spec 0).clientState s2
    (copyRange (((s.frontier + 2 * n + 4 * n), s.frontier + 2 * n + 4 * n + (5 * n + 10)), n))
  have c4 := memoryCost_buildPartitionProg_le n
    (s.frontier + 2 * n + 4 * n + (5 * n + 10))
    (s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n) s3
  set s4 := (Memory.spec 0).clientState s3
    (buildPartitionProg ((n, s.frontier + 2 * n + 4 * n + (5 * n + 10)),
      s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n))
  have c5 := memoryCost_shrunkBfsProg_le n m2 off2 edge2
    (s.frontier + 2 * n + 4 * n + (5 * n + 10))
    (s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n) s4
  set s5 := (Memory.spec 0).clientState s4
    (shrunkBfsProg (((n, m2), (off2, edge2)),
      (s.frontier + 2 * n + 4 * n + (5 * n + 10),
        s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n)))
  set e1 := (Memory.spec 0).clientResult s1
    (shrunkBfsProg (((n, m1), (off1, edge1)), (s.frontier + 2 * n, s.frontier + 2 * n + 4 * n)))
  set e2 := (Memory.spec 0).clientResult s4
    (shrunkBfsProg (((n, m2), (off2, edge2)),
      (s.frontier + 2 * n + 4 * n + (5 * n + 10),
        s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n)))
  have c6 : memoryCost (if e1 ≤ n then if e2 ≤ n then if e1 + e2 ≤ n then
      copyRange ((s.frontier + 2 * n + 4 * n + 3 * n, s.frontier), e1) >>= fun _ ↦
      copyRange ((s.frontier + 2 * n + 4 * n + 4 * n, s.frontier + n), e1) >>= fun _ ↦
      copyRange ((s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n + 3 * n,
        s.frontier + e1), e2) >>= fun _ ↦
      copyRange ((s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n + 4 * n,
        s.frontier + n + e1), e2) >>= fun _ ↦ pure s.frontier
      else pure s.frontier else pure s.frontier else pure s.frontier) s5 ≤ 4 * n := by
    split_ifs with h1 h2 h12
    · simp only [memoryCost_bind', memoryCost_pure, add_zero]
      have k1 := memoryCost_copyRange_le (s.frontier + 2 * n + 4 * n + 3 * n) s.frontier e1 s5
      set t6 := (Memory.spec 0).clientState s5
        (copyRange ((s.frontier + 2 * n + 4 * n + 3 * n, s.frontier), e1))
      have k2 := memoryCost_copyRange_le (s.frontier + 2 * n + 4 * n + 4 * n) (s.frontier + n) e1 t6
      set t7 := (Memory.spec 0).clientState t6
        (copyRange ((s.frontier + 2 * n + 4 * n + 4 * n, s.frontier + n), e1))
      have k3 := memoryCost_copyRange_le
        (s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n + 3 * n) (s.frontier + e1) e2 t7
      set t8 := (Memory.spec 0).clientState t7
        (copyRange ((s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n + 3 * n,
          s.frontier + e1), e2))
      have k4 := memoryCost_copyRange_le
        (s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n + 4 * n)
        (s.frontier + n + e1) e2 t8
      omega
    · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  omega

private theorem validHistory_twoPassSpanningTreeProg {w : ℕ} {d : TwoPassCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hfr1 : d.2.1.1 + d.1.1 + 1 ≤ s.frontier) (hfr2 : d.2.1.2 + d.1.2.1 ≤ s.frontier)
    (hfr3 : d.2.2.1 + d.1.1 + 1 ≤ s.frontier) (hfr4 : d.2.2.2 + d.1.2.2 ≤ s.frontier)
    (hfit : Fits w (s.frontier + 22 * d.1.1 + 20))
    (hfitE1 : Fits w (d.2.1.2 + d.1.2.1)) (hfitE2 : Fits w (d.2.2.2 + d.1.2.2)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (twoPassSpanningTreeProg d)) := by
  rcases d with ⟨⟨n, ⟨m1, m2⟩⟩, ⟨⟨off1, edge1⟩, ⟨off2, edge2⟩⟩⟩
  dsimp only at *
  unfold twoPassSpanningTreeProg; dsimp only
  refine validHistory_allocDirty_bind (hfit.of_le (by omega))
    (validHistory_allocDirty_bind (hfit.of_le (by dsimp only; omega))
      (validHistory_allocDirty_bind (hfit.of_le (by dsimp only; omega))
        (validHistory_allocDirty_bind (hfit.of_le (by dsimp only; omega))
          (validHistory_allocDirty_bind (hfit.of_le (by dsimp only; omega))
            (validHistory_allocDirty_bind (hfit.of_le (by dsimp only; omega)) ?_)))))
  set s0 : Memory.State := ⟨s.mem, s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n +
    (5 * n + 10)⟩
  have hwf0 : Memory.WellFormed w s0 := ⟨hfit.of_le (by dsimp only [s0]; omega), hwf.2⟩
  have hv1 := validHistory_initDiscretePart (w := w) (n := n) (partBase := s.frontier + 2 * n)
    (s := s0) (by dsimp only [s0]; omega) (hfit.of_le (by omega))
  refine validHistory_bind_step hv1 ?_
  have hwf1 := wellFormed_clientState hwf0 hv1
  have hfr_s1 :=
    Memory.frontier_le_clientState (w := 0) s0 (initDiscretePart (n, s.frontier + 2 * n))
  set s1 := (Memory.spec 0).clientState s0 (initDiscretePart (n, s.frontier + 2 * n))
  have hv2 := validHistory_shrunkBfsProg (w := w) (n := n) (m := m1) (offBase := off1)
    (edgeBase := edge1) (inPartBase := s.frontier + 2 * n) (outBase := s.frontier + 2 * n + 4 * n)
    (s := s1) (by dsimp only [s0] at hfr_s1; omega) (by dsimp only [s0] at hfr_s1; omega)
    (by dsimp only [s0] at hfr_s1; omega) (by dsimp only [s0] at hfr_s1; omega)
    hfitE1 (hfit.of_le (by omega))
  refine validHistory_bind_step hv2 ?_
  have hwf2 := wellFormed_clientState hwf1 hv2
  have hfr_s2 := hfr_s1.trans (Memory.frontier_le_clientState (w := 0) s1
    (shrunkBfsProg (((n, m1), (off1, edge1)), (s.frontier + 2 * n, s.frontier + 2 * n + 4 * n))))
  set s2 := (Memory.spec 0).clientState s1
    (shrunkBfsProg (((n, m1), (off1, edge1)), (s.frontier + 2 * n, s.frontier + 2 * n + 4 * n)))
  have hv3 := validHistory_copyRange (w := w) (src := s.frontier + 2 * n + 4 * n)
    (dst := s.frontier + 2 * n + 4 * n + (5 * n + 10)) (len := n) (s := s2) hwf2
    (by dsimp only [s0] at hfr_s2; omega) (by dsimp only [s0] at hfr_s2; omega)
  refine validHistory_bind_step hv3 ?_
  have hwf3 := wellFormed_clientState hwf2 hv3
  have hfr_s3 := hfr_s2.trans (Memory.frontier_le_clientState (w := 0) s2
    (copyRange (((s.frontier + 2 * n + 4 * n), s.frontier + 2 * n + 4 * n + (5 * n + 10)), n)))
  set s3 := (Memory.spec 0).clientState s2
    (copyRange (((s.frontier + 2 * n + 4 * n), s.frontier + 2 * n + 4 * n + (5 * n + 10)), n))
  have hv4 := validHistory_buildPartitionProg (w := w) (n := n)
    (partBase := s.frontier + 2 * n + 4 * n + (5 * n + 10))
    (auxBase := s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n) (s := s3)
    (by dsimp only [s0] at hfr_s3; omega) (by dsimp only [s0] at hfr_s3; omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  refine validHistory_bind_step hv4 ?_
  have hwf4 := wellFormed_clientState hwf3 hv4
  have hfr_s4 := hfr_s3.trans (Memory.frontier_le_clientState (w := 0) s3
    (buildPartitionProg ((n, s.frontier + 2 * n + 4 * n + (5 * n + 10)),
      s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n)))
  set s4 := (Memory.spec 0).clientState s3
    (buildPartitionProg ((n, s.frontier + 2 * n + 4 * n + (5 * n + 10)),
      s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n))
  have hv5 := validHistory_shrunkBfsProg (w := w) (n := n) (m := m2) (offBase := off2)
    (edgeBase := edge2) (inPartBase := s.frontier + 2 * n + 4 * n + (5 * n + 10))
    (outBase := s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n) (s := s4)
    (by dsimp only [s0] at hfr_s4; omega) (by dsimp only [s0] at hfr_s4; omega)
    (by dsimp only [s0] at hfr_s4; omega) (by dsimp only [s0] at hfr_s4; omega)
    hfitE2 (hfit.of_le (by omega))
  refine validHistory_bind_step hv5 ?_
  have hwf5 := wellFormed_clientState hwf4 hv5
  have hfr_s5 := hfr_s4.trans (Memory.frontier_le_clientState (w := 0) s4
    (shrunkBfsProg (((n, m2), (off2, edge2)),
      (s.frontier + 2 * n + 4 * n + (5 * n + 10),
        s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n))))
  set s5 := (Memory.spec 0).clientState s4
    (shrunkBfsProg (((n, m2), (off2, edge2)),
      (s.frontier + 2 * n + 4 * n + (5 * n + 10),
        s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n)))
  set e1 := (Memory.spec 0).clientResult s1
    (shrunkBfsProg (((n, m1), (off1, edge1)), (s.frontier + 2 * n, s.frontier + 2 * n + 4 * n)))
  set e2 := (Memory.spec 0).clientResult s4
    (shrunkBfsProg (((n, m2), (off2, edge2)),
      (s.frontier + 2 * n + 4 * n + (5 * n + 10),
        s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n)))
  refine validHistory_ite (fun h1 ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  refine validHistory_ite (fun h2 ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  refine validHistory_ite (fun h12 ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  have hc1 := validHistory_copyRange (w := w) (src := s.frontier + 2 * n + 4 * n + 3 * n)
    (dst := s.frontier) (len := e1) (s := s5) hwf5
    (by dsimp only [s0] at hfr_s5; omega) (by dsimp only [s0] at hfr_s5; omega)
  refine validHistory_bind_step hc1 ?_
  have hwf6 := wellFormed_clientState hwf5 hc1
  have hfr_s6 := hfr_s5.trans (Memory.frontier_le_clientState (w := 0) s5
    (copyRange ((s.frontier + 2 * n + 4 * n + 3 * n, s.frontier), e1)))
  set s6 := (Memory.spec 0).clientState s5
    (copyRange ((s.frontier + 2 * n + 4 * n + 3 * n, s.frontier), e1))
  have hc2 := validHistory_copyRange (w := w) (src := s.frontier + 2 * n + 4 * n + 4 * n)
    (dst := s.frontier + n) (len := e1) (s := s6) hwf6
    (by dsimp only [s0] at hfr_s6; omega) (by dsimp only [s0] at hfr_s6; omega)
  refine validHistory_bind_step hc2 ?_
  have hwf7 := wellFormed_clientState hwf6 hc2
  have hfr_s7 := hfr_s6.trans (Memory.frontier_le_clientState (w := 0) s6
    (copyRange ((s.frontier + 2 * n + 4 * n + 4 * n, s.frontier + n), e1)))
  set s7 := (Memory.spec 0).clientState s6
    (copyRange ((s.frontier + 2 * n + 4 * n + 4 * n, s.frontier + n), e1))
  have hc3 := validHistory_copyRange (w := w)
    (src := s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n + 3 * n)
    (dst := s.frontier + e1) (len := e2) (s := s7) hwf7
    (by dsimp only [s0] at hfr_s7; omega) (by dsimp only [s0] at hfr_s7; omega)
  refine validHistory_bind_step hc3 ?_
  have hwf8 := wellFormed_clientState hwf7 hc3
  have hfr_s8 := hfr_s7.trans (Memory.frontier_le_clientState (w := 0) s7
    (copyRange ((s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n + 3 * n,
      s.frontier + e1), e2)))
  set s8 := (Memory.spec 0).clientState s7
    (copyRange ((s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n + 3 * n,
      s.frontier + e1), e2))
  have hc4 := validHistory_copyRange (w := w)
    (src := s.frontier + 2 * n + 4 * n + (5 * n + 10) + 4 * n + 2 * n + 4 * n)
    (dst := s.frontier + n + e1) (len := e2) (s := s8) hwf8
    (by dsimp only [s0] at hfr_s8; omega) (by dsimp only [s0] at hfr_s8; omega)
  exact validHistory_bind_step hc4 (validHistory_pure w _ _)

/-- Functional specification of `twoPassSpanningTreeProg`: given disjoint `H₁, H₂` with
`(H₁ ⊔ H₂).Connected` stored below `s.frontier`, `twoPassSpanningTreeProg` returns `outBase =
s.frontier` and writes `n - 1` edges at `(outBase, outBase + n)` forming a spanning tree
`T = F₁ ⊔ F₂` of `H₁ ⊔ H₂` where `F₁ ≤ H₁` has `n - Nat.card H₁.ConnectedComponent` edges and
`F₂ ≤ H₂`. -/
private theorem twoPassSpanningTreeProg_spec {n m1 m2 off1 edge1 off2 edge2 : ℕ}
    {H₁ H₂ : SimpleGraph (Fin n)} (hconn : (H₁ ⊔ H₂).Connected)
    (hdisj_edge : Disjoint H₁.edgeSet H₂.edgeSet)
    {s : Memory.State}
    (hfr1 : off1 + n + 1 ≤ s.frontier) (hfr2 : edge1 + m1 ≤ s.frontier)
    (hfr3 : off2 + n + 1 ≤ s.frontier) (hfr4 : edge2 + m2 ≤ s.frontier)
    (hcsr1 : SymCSRAt n m1 H₁ off1 edge1 s.mem)
    (hcsr2 : SymCSRAt n m2 H₂ off2 edge2 s.mem) :
    let d : TwoPassCtx := ((n, (m1, m2)), ((off1, edge1), (off2, edge2)))
    let outBase := (Memory.spec 0).clientResult s (twoPassSpanningTreeProg d)
    let t := (Memory.spec 0).clientState s (twoPassSpanningTreeProg d)
    let T := edgeArrayGraph n (n - 1) outBase (outBase + n) t.mem
    outBase = s.frontier ∧
      (H₁ ⊔ H₂).IsSpanningTree T ∧
      (T.edgeSet ∩ H₁.edgeSet).ncard + Nat.card H₁.ConnectedComponent = n := by
  let d : TwoPassCtx := ((n, (m1, m2)), ((off1, edge1), (off2, edge2)))
  set ob := s.frontier
  set p0 := ob + 2 * n
  set bfs1 := p0 + 4 * n
  set p1 := bfs1 + (5 * n + 10)
  set aux1 := p1 + 4 * n
  set bfs2 := aux1 + 2 * n
  set s0 : Memory.State := ⟨s.mem, bfs2 + (5 * n + 10)⟩
  set s1 := (Memory.spec 0).clientState s0 (initDiscretePart (n, p0))
  set e1 := (Memory.spec 0).clientResult s1 (shrunkBfsProg (((n, m1), (off1, edge1)), (p0, bfs1)))
  set s2 := (Memory.spec 0).clientState s1 (shrunkBfsProg (((n, m1), (off1, edge1)), (p0, bfs1)))
  set s3 := (Memory.spec 0).clientState s2 (copyRange ((bfs1, p1), n))
  set s4 := (Memory.spec 0).clientState s3 (buildPartitionProg ((n, p1), aux1))
  set e2 := (Memory.spec 0).clientResult s4 (shrunkBfsProg (((n, m2), (off2, edge2)), (p1, bfs2)))
  set s5 := (Memory.spec 0).clientState s4 (shrunkBfsProg (((n, m2), (off2, edge2)), (p1, bfs2)))
  -- Stage 1: discrete partition at `p0`.
  obtain ⟨_, hpart0, hpres1⟩ := initDiscretePart_spec n p0 s0
  have hcsr1_1 : SymCSRAt n m1 H₁ off1 edge1 s1.mem :=
    symCSRAt_congr hcsr1 (fun u hu ↦ hpres1 _ (Or.inl (by omega)))
      (fun e he ↦ hpres1 _ (Or.inl (by omega)))
  -- Stage 2: BFS1 on `H₁` over `⊥` / `p0`.
  have hbfs1 := shrunkBfsProg_spec (outBase := bfs1) (F_in := (⊥ : SimpleGraph (Fin n)))
    (rootIn := id) isAcyclic_bot bot_reachable_iff_id (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) hcsr1_1 hpart0
  obtain ⟨_, he1_le, _, hF1_le, _, hF1_card, hF1_acyc, hF1_reach,
    ⟨root1, hroot1_idem, hroot1_mem, hroot1_reach⟩, hpres2⟩ := hbfs1
  simp only [bot_sup_eq] at hF1_acyc hF1_reach hroot1_reach
  set F₁ := edgeArrayGraph n e1 (bfs1 + 3 * n) (bfs1 + 4 * n) s2.mem
  change F₁.Reachable = H₁.Reachable at hF1_reach
  -- Stage 3 & 4: copy `root1` to `p1` and build bucketed partition `P1`.
  obtain ⟨_, hcopy3, hpres3⟩ := copyRange_spec bfs1 p1 n (Or.inr (by omega)) s2
  have hroot1_s3 : ∀ v : Fin n, s3.mem (p1 + v.1) = (root1 v).1 := fun v ↦
    (hcopy3 v.1 v.2).trans (hroot1_mem v)
  obtain ⟨_, hpart1, hpres4⟩ := buildPartitionProg_spec (auxBase := aux1) root1 hroot1_idem
    (Or.inl (by omega)) hroot1_s3
  have hcsr2_4 : SymCSRAt n m2 H₂ off2 edge2 s4.mem :=
    symCSRAt_congr hcsr2
      (fun u hu ↦ (hpres4 _ (Or.inl (by omega)) (Or.inl (by omega))).trans
        ((hpres3 _ (Or.inl (by omega))).trans
          ((hpres2 _ (Or.inl (by omega))).trans (hpres1 _ (Or.inl (by omega))))))
      (fun e he ↦ (hpres4 _ (Or.inl (by omega)) (Or.inl (by omega))).trans
        ((hpres3 _ (Or.inl (by omega))).trans
          ((hpres2 _ (Or.inl (by omega))).trans (hpres1 _ (Or.inl (by omega))))))
  -- Stage 5: BFS2 on `H₂` over `F₁` / `p1`.
  have hF1_root_reach : ∀ u v : Fin n, F₁.Reachable u v ↔ root1 u = root1 v := fun u v ↦ by
    rw [hroot1_reach u v, hF1_reach]
  have hbfs2 := shrunkBfsProg_spec (outBase := bfs2) (F_in := F₁) (rootIn := root1) hF1_acyc
    hF1_root_reach (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hcsr2_4 hpart1
  obtain ⟨_, he2_le, _, hF2_le, hF12_disj, hF2_card, hT_acyc, hT_reach, _, hpres5⟩ := hbfs2
  set F₂ := edgeArrayGraph n e2 (bfs2 + 3 * n) (bfs2 + 4 * n) s5.mem
  -- Combine `F₁ ⊔ F₂`: spanning tree of `H₁ ⊔ H₂`.
  have hreach_T_G : (F₁ ⊔ F₂).Reachable = (H₁ ⊔ H₂).Reachable := by
    rw [hT_reach]
    ext u v
    constructor
    · exact fun hr ↦ hr.mono (sup_le_sup_right hF1_le H₂)
    · intro hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b c hab _ ih =>
        refine Reachable.trans ?_ ih
        rw [sup_adj] at hab
        rcases hab with h1 | h2
        · have hF1 : F₁.Reachable a b := hF1_reach.symm ▸ h1.reachable
          exact hF1.mono le_sup_left
        · exact h2.reachable.mono le_sup_right
  have hT_st : (H₁ ⊔ H₂).IsSpanningTree (F₁ ⊔ F₂) :=
    isSpanningTree_of_acyclic_reach_connected hconn (sup_le_sup hF1_le hF2_le) hT_acyc hreach_T_G
  have hT_card : (F₁ ⊔ F₂).edgeSet.ncard = n - 1 := by
    have h := hT_st.2.ncard_edgeSet_add_one
    rw [Nat.card_fin] at h
    omega
  have he12_sum : e1 + e2 = n - 1 := by
    have hu := Set.ncard_union_eq hF12_disj (Set.toFinite _) (Set.toFinite _)
    rw [← edgeSet_sup, hT_card, hF1_card, hF2_card] at hu
    omega
  have he1_le' : e1 ≤ n := he1_le
  have he2_le' : e2 ≤ n := he2_le
  have he12_le : e1 + e2 ≤ n := by omega
  -- Unfold final copy stage since `e1 ≤ n`, `e2 ≤ n`, `e1 + e2 ≤ n`.
  have hres_eq : (Memory.spec 0).clientResult s (twoPassSpanningTreeProg d) = ob := by
    unfold twoPassSpanningTreeProg; dsimp only [d]
    simp only [clientResult_bind, clientResult_allocDirty]
    change (Memory.spec 0).clientResult s5 (if e1 ≤ n then if e2 ≤ n then if e1 + e2 ≤ n then
      copyRange ((bfs1 + 3 * n, ob), e1) >>= fun _ ↦
      copyRange ((bfs1 + 4 * n, ob + n), e1) >>= fun _ ↦
      copyRange ((bfs2 + 3 * n, ob + e1), e2) >>= fun _ ↦
      copyRange ((bfs2 + 4 * n, ob + n + e1), e2) >>= fun _ ↦ pure ob
      else pure ob else pure ob else pure ob) = ob
    simp only [he1_le', he2_le', he12_le, ↓reduceIte, clientResult_bind, clientResult_pure]
  set s6 := (Memory.spec 0).clientState s5 (copyRange ((bfs1 + 3 * n, ob), e1))
  set s7 := (Memory.spec 0).clientState s6 (copyRange ((bfs1 + 4 * n, ob + n), e1))
  set s8 := (Memory.spec 0).clientState s7 (copyRange ((bfs2 + 3 * n, ob + e1), e2))
  set s9 := (Memory.spec 0).clientState s8 (copyRange ((bfs2 + 4 * n, ob + n + e1), e2))
  have hst_eq : (Memory.spec 0).clientState s (twoPassSpanningTreeProg d) = s9 := by
    unfold twoPassSpanningTreeProg; dsimp only [d]
    repeat rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty]
    dsimp only
    repeat rw [clientState_bind]
    change (Memory.spec 0).clientState s5 (if e1 ≤ n then if e2 ≤ n then if e1 + e2 ≤ n then
      copyRange ((bfs1 + 3 * n, ob), e1) >>= fun _ ↦
      copyRange ((bfs1 + 4 * n, ob + n), e1) >>= fun _ ↦
      copyRange ((bfs2 + 3 * n, ob + e1), e2) >>= fun _ ↦
      copyRange ((bfs2 + 4 * n, ob + n + e1), e2) >>= fun _ ↦ pure ob
      else pure ob else pure ob else pure ob) = s9
    simp only [he1_le', he2_le', he12_le, ↓reduceIte]
    repeat rw [clientState_bind]
    rw [clientState_pure]
  obtain ⟨_, hcp6, hpr6⟩ := copyRange_spec (bfs1 + 3 * n) ob e1 (Or.inl (by omega)) s5
  obtain ⟨_, hcp7, hpr7⟩ := copyRange_spec (bfs1 + 4 * n) (ob + n) e1 (Or.inl (by omega)) s6
  obtain ⟨_, hcp8, hpr8⟩ := copyRange_spec (bfs2 + 3 * n) (ob + e1) e2 (Or.inl (by omega)) s7
  obtain ⟨_, hcp9, hpr9⟩ := copyRange_spec (bfs2 + 4 * n) (ob + n + e1) e2 (Or.inl (by omega)) s8
  have hF1_s5 : ∀ i < e1,
      s5.mem (bfs1 + 3 * n + i) = s2.mem (bfs1 + 3 * n + i) ∧
      s5.mem (bfs1 + 4 * n + i) = s2.mem (bfs1 + 4 * n + i) := fun i hi ↦
    ⟨(hpres5 _ (Or.inl (by omega))).trans
        ((hpres4 _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hpres3 _ (Or.inl (by omega)))),
     (hpres5 _ (Or.inl (by omega))).trans
        ((hpres4 _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hpres3 _ (Or.inl (by omega))))⟩
  have hgraph_eq : edgeArrayGraph n (n - 1) ob (ob + n) s9.mem = F₁ ⊔ F₂ := by
    rw [← he12_sum]
    refine edgeArrayGraph_append (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · refine ⟨?_, ?_⟩
      · rw [hpr9 _ (Or.inl (by omega)), hpr8 _ (Or.inl (by omega)), hpr7 _ (Or.inl (by omega)),
          hcp6 i hi, (hF1_s5 i hi).1]
      · rw [hpr9 _ (Or.inl (by omega)), hpr8 _ (Or.inr (by omega)), hcp7 i hi,
          hpr6 _ (Or.inr (by omega)), (hF1_s5 i hi).2]
    · refine ⟨?_, ?_⟩
      · rw [hpr9 _ (Or.inl (by omega)), ← Nat.add_assoc, hcp8 i hi,
          hpr7 _ (Or.inr (by omega)), hpr6 _ (Or.inr (by omega))]
      · rw [← Nat.add_assoc, hcp9 i hi, hpr8 _ (Or.inr (by omega)),
          hpr7 _ (Or.inr (by omega)), hpr6 _ (Or.inr (by omega))]
  have hF1_ncard : ((F₁ ⊔ F₂).edgeSet ∩ H₁.edgeSet).ncard + Nat.card H₁.ConnectedComponent = n := by
    have hinter : (F₁ ⊔ F₂).edgeSet ∩ H₁.edgeSet = F₁.edgeSet := by
      ext e
      simp only [edgeSet_sup, Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨h1 | h2, hH1⟩
        · exact h1
        · exact (Set.disjoint_left.mp hdisj_edge hH1 (edgeSet_mono hF2_le h2)).elim
      · intro h1; exact ⟨Or.inl h1, edgeSet_mono hF1_le h1⟩
    rw [hinter]
    have hc := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hF1_acyc hF1_reach
    rwa [Nat.card_fin] at hc
  dsimp only [d]
  rw [hres_eq, hst_eq, hgraph_eq]
  exact ⟨rfl, hT_st, hF1_ncard⟩

/-! ### Linear-time binary-weight MST and MaxST algorithms (Section 2) -/

/-- `O(n + m)` Word-RAM `Memory.Prog` computing a binary-weight minimum spanning tree $T_{\min}$
(preferring red weight-0 edges over blue weight-1 edges). -/
def binaryMSTProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  let n := d.1.1
  let mR := d.1.2
  let mB := d.2
  twoPassSpanningTreeProg ((n, (mR, mB)), ((4, 5 + n), (5 + n + mR, 6 + 2 * n + mR)))

/-- `O(n + m)` Word-RAM `Memory.Prog` computing a binary-weight maximum spanning tree $T_{\max}$
(preferring blue weight-1 edges over red weight-0 edges). -/
def binaryMaxSTProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  let n := d.1.1
  let mR := d.1.2
  let mB := d.2
  twoPassSpanningTreeProg ((n, (mB, mR)), ((5 + n + mR, 6 + 2 * n + mR), (4, 5 + n)))

private theorem binaryMSTProg_realizes :
    Realizes .exact binaryMSTProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦ Fits w (s.frontier + 22 * d.1.1 + 20) ∧
        Fits w (6 + 2 * d.1.1 + d.1.2 + d.2) ∧
        Fits w (3 * d.1.1 + d.1.2) ∧ Fits w (3 * d.1.1 + d.2))
      (fun _ _ ↦ 0) := by
  unfold binaryMSTProg
  realize [twoPassSpanningTreeProg_realizes]
  all_goals
    rcases d with ⟨⟨n, mR⟩, mB⟩
    dsimp only at *
    first
      | exact h.1.of_le (by omega)
      | exact h.2.1.of_le (by omega)
      | exact h.2.2.1.of_le (by omega)
      | exact h.2.2.2.of_le (by omega)

private theorem binaryMaxSTProg_realizes :
    Realizes .exact binaryMaxSTProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦ Fits w (s.frontier + 22 * d.1.1 + 20) ∧
        Fits w (6 + 2 * d.1.1 + d.1.2 + d.2) ∧
        Fits w (3 * d.1.1 + d.1.2) ∧ Fits w (3 * d.1.1 + d.2))
      (fun _ _ ↦ 0) := by
  unfold binaryMaxSTProg
  realize [twoPassSpanningTreeProg_realizes]
  all_goals
    rcases d with ⟨⟨n, mR⟩, mB⟩
    dsimp only at *
    first
      | exact h.1.of_le (by omega)
      | exact h.2.1.of_le (by omega)
      | exact h.2.2.1.of_le (by omega)
      | exact h.2.2.2.of_le (by omega)

/-- **Linear-time binary-weight MST on the Word RAM** (Section 2, `main.tex:72-86`):
there exists a deterministic, `rand`-free, width-blind standard-basis Word-RAM program running in
`≤ C * (g.n + g.m + 1)` steps on every connected valid binary-weight CSR graph `g` whose encoding
fits the word width (`Fits w g.wordBound`), halting with output buffer address `outBase =
g.encode.length + 1` such that the `g.n - 1` edges written at `(outBase, outBase + g.n)` form a
binary-weight minimum spanning tree $T_{\min}$ of `g`. -/
theorem binaryMST_wordRAM_linear_time :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, prog.IsRandFree ∧ ¬prog.ReadsWidth ∧
      ∀ (g : BinaryGraphCSR) (hv : g.IsValid),
        (g.toSimpleGraph hv).Connected →
        ∀ w, Fits w g.wordBound →
        ∃ y steps,
          Runs w prog (State.init g.encode) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt (g.encode.length + 1) ∧
          (g.toSimpleGraph hv).IsMST (binaryWeight (g.redEdgeSet hv))
            (edgeArrayGraph g.n (g.n - 1) (g.encode.length + 1)
              (g.encode.length + 1 + g.n) y.mem) ∧
          steps + 1 ≤ C * (g.n + g.m + 1) := by
  obtain ⟨r, C₀, pc, prog₀, hnw, frontier, out, hex⟩ :=
    binaryMSTProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C₀ * 128 + 1, pc, stripRand prog₀, isRandFree_stripRand prog₀,
    not_readsWidth_stripRand hnw, ?_⟩
  intro g hv hconn w hfit
  have hlen := g.length_encode
  have hfr_init : (Memory.State.init g.encode).frontier = 2 * g.n + g.m + 6 := by
    change g.encode.length + 1 = _; omega
  have hlayout : ∀ j : Fin 3, g.encode.getD j.val 0 =
      WordEncoding.encode (α := (ℕ × ℕ) × ℕ) ((g.n, g.mR), g.mB) j := by
    intro j; fin_cases j <;> rfl
  have hin := g.inputFits_encode hfit
  have hwf := Memory.wellFormed_init hin (hfit.of_le (by unfold BinaryGraphCSR.wordBound; omega))
  have hsafe : Fits w ((Memory.State.init g.encode).frontier + 22 * g.n + 20) ∧
      Fits w (6 + 2 * g.n + g.mR + g.mB) ∧ Fits w (3 * g.n + g.mR) ∧ Fits w (3 * g.n + g.mB) := by
    rw [hfr_init]
    exact ⟨hfit.of_le (by unfold BinaryGraphCSR.wordBound BinaryGraphCSR.m; omega),
      hfit.of_le (by unfold BinaryGraphCSR.wordBound BinaryGraphCSR.m; omega),
      hfit.of_le (by unfold BinaryGraphCSR.wordBound BinaryGraphCSR.m; omega),
      hfit.of_le (by unfold BinaryGraphCSR.wordBound BinaryGraphCSR.m; omega)⟩
  have hvh : (Memory.spec w).ValidHistory (Memory.State.init g.encode)
      ((Memory.spec w).clientHistory (Memory.State.init g.encode)
        (binaryMSTProg ((g.n, g.mR), g.mB))) := by
    unfold binaryMSTProg
    exact validHistory_twoPassSpanningTreeProg hwf
      (by dsimp only; rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
      (by dsimp only; rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
      (by dsimp only; rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
      (by dsimp only; rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
      hsafe.1 (hsafe.2.1.of_le (by dsimp only; omega)) (hsafe.2.1.of_le (by dsimp only; omega))
  obtain ⟨y, steps, hrun, hhalt, hmem, _, hsteps⟩ :=
    hex w ((g.n, g.mR), g.mB) g.encode hlayout (by change 3 ≤ g.encode.length; omega)
      (hfit.of_le (by unfold BinaryGraphCSR.wordBound; omega)) hin hsafe hvh
  have hspec := twoPassSpanningTreeProg_spec (H₁ := g.redSimpleGraph hv)
    (H₂ := g.blueSimpleGraph hv) hconn (g.disjoint_red_blue_edgeSet hv)
    (s := Memory.State.init g.encode)
    (by rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
    (by rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
    (by rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
    (by rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
    (g.symCSRAt_red_encode hv) (g.symCSRAt_blue_encode hv)
  obtain ⟨hout_eq, hT_st, hT_red⟩ := hspec
  have hout_eq' : (Memory.spec 0).clientResult (Memory.State.init g.encode)
      (binaryMSTProg ((g.n, g.mR), g.mB)) = g.encode.length + 1 := hout_eq
  have hres_w : (Memory.spec w).clientResult (Memory.State.init g.encode)
      (binaryMSTProg ((g.n, g.mR), g.mB)) = g.encode.length + 1 := by
    change ((Memory.spec w).runClient _ _).1 = _
    rw [runClient_width]; exact hout_eq'
  have hmem_eq : y.mem = ((Memory.spec 0).clientState (Memory.State.init g.encode)
      (binaryMSTProg ((g.n, g.mR), g.mB))).mem := by
    have hm := congrArg Memory.State.mem hmem
    change y.mem = ((Memory.spec w).runClient _ _).2.1.mem at hm
    rwa [runClient_width] at hm
  have hT_st' : (g.toSimpleGraph hv).IsSpanningTree
      (edgeArrayGraph g.n (g.n - 1) (g.encode.length + 1) (g.encode.length + 1 + g.n)
        ((Memory.spec 0).clientState (Memory.State.init g.encode)
          (binaryMSTProg ((g.n, g.mR), g.mB))).mem) := by
    change (g.redSimpleGraph hv ⊔ g.blueSimpleGraph hv).IsSpanningTree
      (edgeArrayGraph g.n (g.n - 1) (Memory.State.init g.encode).frontier
        ((Memory.State.init g.encode).frontier + g.n)
        ((Memory.spec 0).clientState (Memory.State.init g.encode)
          (twoPassSpanningTreeProg _)).mem)
    rwa [← hout_eq]
  have hT_red' : ((edgeArrayGraph g.n (g.n - 1) (g.encode.length + 1) (g.encode.length + 1 + g.n)
        ((Memory.spec 0).clientState (Memory.State.init g.encode)
          (binaryMSTProg ((g.n, g.mR), g.mB))).mem).edgeSet ∩
      (g.redSimpleGraph hv).edgeSet).ncard +
      Nat.card (g.redSimpleGraph hv).ConnectedComponent = g.n := by
    change ((edgeArrayGraph g.n (g.n - 1) (Memory.State.init g.encode).frontier
        ((Memory.State.init g.encode).frontier + g.n)
        ((Memory.spec 0).clientState (Memory.State.init g.encode)
          (twoPassSpanningTreeProg _)).mem).edgeSet ∩ _).ncard + _ = g.n
    rwa [← hout_eq]
  have hT_mst : (g.toSimpleGraph hv).IsMST (binaryWeight (g.redEdgeSet hv))
      (edgeArrayGraph g.n (g.n - 1) (g.encode.length + 1)
        (g.encode.length + 1 + g.n) y.mem) := by
    rw [hmem_eq, isMST_binaryWeight_iff_redEdgeCount_eq]
    refine ⟨hT_st', ?_⟩
    rw [redEdgeCount_eq_ncard_inter, redForestSize_eq, Nat.card_fin, redComponentCount_eq,
      g.redGraph_toSimpleGraph hv]
    change ((edgeArrayGraph g.n (g.n - 1) (g.encode.length + 1)
      (g.encode.length + 1 + g.n) _).edgeSet ∩ (g.redSimpleGraph hv).edgeSet).ncard = _
    omega
  have hcost : memoryCost (binaryMSTProg ((g.n, g.mR), g.mB)) (Memory.State.init g.encode) ≤
      126 * g.n + 16 * g.m + 28 := by
    unfold binaryMSTProg
    have hc := memoryCost_twoPassSpanningTreeProg_le
      ((g.n, (g.mR, g.mB)), ((4, 5 + g.n), (5 + g.n + g.mR, 6 + 2 * g.n + g.mR)))
      (Memory.State.init g.encode)
    dsimp only at hc
    exact hc.trans (by unfold BinaryGraphCSR.m; omega)
  refine ⟨y, steps, runs_stripRand hrun, ?_, hT_mst, ?_⟩
  · have hh := step_stripRand_of_halt hhalt
    rw [hres_w] at hh
    exact hh
  · have hbound : memoryCost (binaryMSTProg ((g.n, g.mR), g.mB)) (Memory.State.init g.encode) + 0
        + 1 ≤ 128 * (g.n + g.m + 1) := by omega
    have hmul := Nat.mul_le_mul_left C₀ hbound
    have h1 : 1 ≤ g.n + g.m + 1 := by omega
    nlinarith

/-- **Linear-time binary-weight MaxST on the Word RAM** (Section 2, `main.tex:88-92`):
there exists a deterministic, `rand`-free, width-blind standard-basis Word-RAM program running in
`≤ C * (g.n + g.m + 1)` steps on every connected valid binary-weight CSR graph `g` whose encoding
fits the word width (`Fits w g.wordBound`), halting with output buffer address `outBase =
g.encode.length + 1` such that the `g.n - 1` edges written at `(outBase, outBase + g.n)` form a
binary-weight maximum spanning tree $T_{\max}$ of `g`. -/
theorem binaryMaxST_wordRAM_linear_time :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, prog.IsRandFree ∧ ¬prog.ReadsWidth ∧
      ∀ (g : BinaryGraphCSR) (hv : g.IsValid),
        (g.toSimpleGraph hv).Connected →
        ∀ w, Fits w g.wordBound →
        ∃ y steps,
          Runs w prog (State.init g.encode) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt (g.encode.length + 1) ∧
          IsMaxST (g.toSimpleGraph hv) (binaryWeight (g.redEdgeSet hv))
            (edgeArrayGraph g.n (g.n - 1) (g.encode.length + 1)
              (g.encode.length + 1 + g.n) y.mem) ∧
          steps + 1 ≤ C * (g.n + g.m + 1) := by
  obtain ⟨r, C₀, pc, prog₀, hnw, frontier, out, hex⟩ :=
    binaryMaxSTProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C₀ * 128 + 1, pc, stripRand prog₀, isRandFree_stripRand prog₀,
    not_readsWidth_stripRand hnw, ?_⟩
  intro g hv hconn w hfit
  have hlen := g.length_encode
  have hfr_init : (Memory.State.init g.encode).frontier = 2 * g.n + g.m + 6 := by
    change g.encode.length + 1 = _; omega
  have hlayout : ∀ j : Fin 3, g.encode.getD j.val 0 =
      WordEncoding.encode (α := (ℕ × ℕ) × ℕ) ((g.n, g.mR), g.mB) j := by
    intro j; fin_cases j <;> rfl
  have hin := g.inputFits_encode hfit
  have hwf := Memory.wellFormed_init hin (hfit.of_le (by unfold BinaryGraphCSR.wordBound; omega))
  have hsafe : Fits w ((Memory.State.init g.encode).frontier + 22 * g.n + 20) ∧
      Fits w (6 + 2 * g.n + g.mR + g.mB) ∧ Fits w (3 * g.n + g.mR) ∧ Fits w (3 * g.n + g.mB) := by
    rw [hfr_init]
    exact ⟨hfit.of_le (by unfold BinaryGraphCSR.wordBound BinaryGraphCSR.m; omega),
      hfit.of_le (by unfold BinaryGraphCSR.wordBound BinaryGraphCSR.m; omega),
      hfit.of_le (by unfold BinaryGraphCSR.wordBound BinaryGraphCSR.m; omega),
      hfit.of_le (by unfold BinaryGraphCSR.wordBound BinaryGraphCSR.m; omega)⟩
  have hvh : (Memory.spec w).ValidHistory (Memory.State.init g.encode)
      ((Memory.spec w).clientHistory (Memory.State.init g.encode)
        (binaryMaxSTProg ((g.n, g.mR), g.mB))) := by
    unfold binaryMaxSTProg
    exact validHistory_twoPassSpanningTreeProg hwf
      (by dsimp only; rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
      (by dsimp only; rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
      (by dsimp only; rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
      (by dsimp only; rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
      hsafe.1 (hsafe.2.1.of_le (by dsimp only; omega)) (hsafe.2.1.of_le (by dsimp only; omega))
  obtain ⟨y, steps, hrun, hhalt, hmem, _, hsteps⟩ :=
    hex w ((g.n, g.mR), g.mB) g.encode hlayout (by change 3 ≤ g.encode.length; omega)
      (hfit.of_le (by unfold BinaryGraphCSR.wordBound; omega)) hin hsafe hvh
  have hconn_comm : (g.blueSimpleGraph hv ⊔ g.redSimpleGraph hv).Connected := by
    rwa [sup_comm]
  have hspec := twoPassSpanningTreeProg_spec (H₁ := g.blueSimpleGraph hv)
    (H₂ := g.redSimpleGraph hv) hconn_comm (g.disjoint_red_blue_edgeSet hv).symm
    (s := Memory.State.init g.encode)
    (by rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
    (by rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
    (by rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
    (by rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
    (g.symCSRAt_blue_encode hv) (g.symCSRAt_red_encode hv)
  obtain ⟨hout_eq, hT_st, hT_blue⟩ := hspec
  have hout_eq' : (Memory.spec 0).clientResult (Memory.State.init g.encode)
      (binaryMaxSTProg ((g.n, g.mR), g.mB)) = g.encode.length + 1 := hout_eq
  have hres_w : (Memory.spec w).clientResult (Memory.State.init g.encode)
      (binaryMaxSTProg ((g.n, g.mR), g.mB)) = g.encode.length + 1 := by
    change ((Memory.spec w).runClient _ _).1 = _
    rw [runClient_width]; exact hout_eq'
  have hmem_eq : y.mem = ((Memory.spec 0).clientState (Memory.State.init g.encode)
      (binaryMaxSTProg ((g.n, g.mR), g.mB))).mem := by
    have hm := congrArg Memory.State.mem hmem
    change y.mem = ((Memory.spec w).runClient _ _).2.1.mem at hm
    rwa [runClient_width] at hm
  have hT_st' : (g.toSimpleGraph hv).IsSpanningTree
      (edgeArrayGraph g.n (g.n - 1) (g.encode.length + 1) (g.encode.length + 1 + g.n)
        ((Memory.spec 0).clientState (Memory.State.init g.encode)
          (binaryMaxSTProg ((g.n, g.mR), g.mB))).mem) := by
    unfold BinaryGraphCSR.toSimpleGraph
    rw [sup_comm]
    change (g.blueSimpleGraph hv ⊔ g.redSimpleGraph hv).IsSpanningTree
      (edgeArrayGraph g.n (g.n - 1) (Memory.State.init g.encode).frontier
        ((Memory.State.init g.encode).frontier + g.n)
        ((Memory.spec 0).clientState (Memory.State.init g.encode)
          (twoPassSpanningTreeProg _)).mem)
    rwa [← hout_eq]
  have hT_blue' : ((edgeArrayGraph g.n (g.n - 1) (g.encode.length + 1) (g.encode.length + 1 + g.n)
        ((Memory.spec 0).clientState (Memory.State.init g.encode)
          (binaryMaxSTProg ((g.n, g.mR), g.mB))).mem).edgeSet ∩
      (g.blueSimpleGraph hv).edgeSet).ncard +
      Nat.card (g.blueSimpleGraph hv).ConnectedComponent = g.n := by
    change ((edgeArrayGraph g.n (g.n - 1) (Memory.State.init g.encode).frontier
        ((Memory.State.init g.encode).frontier + g.n)
        ((Memory.spec 0).clientState (Memory.State.init g.encode)
          (twoPassSpanningTreeProg _)).mem).edgeSet ∩ _).ncard + _ = g.n
    rwa [← hout_eq]
  have hT_maxst : IsMaxST (g.toSimpleGraph hv) (binaryWeight (g.redEdgeSet hv))
      (edgeArrayGraph g.n (g.n - 1) (g.encode.length + 1)
        (g.encode.length + 1 + g.n) y.mem) := by
    rw [hmem_eq, isMaxST_binaryWeight_iff_blueEdgeCount_eq]
    refine ⟨hT_st', ?_⟩
    have hunion : g.redEdgeSet hv ∪ (g.blueSimpleGraph hv).edgeSet =
        (g.toSimpleGraph hv).edgeSet := by
      unfold BinaryGraphCSR.toSimpleGraph BinaryGraphCSR.redEdgeSet; rw [edgeSet_sup]
    rw [blueEdgeCount_eq_ncard_inter_of_partition hT_st'.1 hunion (g.disjoint_red_blue_edgeSet hv),
      blueForestSize_eq, Nat.card_fin, blueComponentCount_eq, g.blueGraph_toSimpleGraph hv]
    omega
  have hcost : memoryCost (binaryMaxSTProg ((g.n, g.mR), g.mB)) (Memory.State.init g.encode) ≤
      126 * g.n + 16 * g.m + 28 := by
    unfold binaryMaxSTProg
    have hc := memoryCost_twoPassSpanningTreeProg_le
      ((g.n, (g.mB, g.mR)), ((5 + g.n + g.mR, 6 + 2 * g.n + g.mR), (4, 5 + g.n)))
      (Memory.State.init g.encode)
    dsimp only at hc
    exact hc.trans (by unfold BinaryGraphCSR.m; omega)
  refine ⟨y, steps, runs_stripRand hrun, ?_, hT_maxst, ?_⟩
  · have hh := step_stripRand_of_halt hhalt
    rw [hres_w] at hh
    exact hh
  · have hbound : memoryCost (binaryMaxSTProg ((g.n, g.mR), g.mB)) (Memory.State.init g.encode) + 0
        + 1 ≤ 128 * (g.n + g.m + 1) := by omega
    have hmul := Nat.mul_le_mul_left C₀ hbound
    have h1 : 1 ≤ g.n + g.m + 1 := by omega
    nlinarith

/-! ### Linear-time $k$-red spanning tree decision algorithm -/

/-- `O(n + m)` Word-RAM `Memory.Prog` deciding `ExistsKRedSpanningTree G E_r k`: computes the red
and blue spanning-forest sizes `q_r`, `q_b` via two independent `shrunkBfsProg` passes over the
discrete partition and returns `1` iff `k ≤ q_r ∧ n - 1 ≤ q_b + k` (with `1 ≤ n`), else `0`. -/
def kRedDecideProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let n := d.1.1
  let mR := d.1.2
  let mB := d.2.1
  let k := d.2.2
  let offR := 5
  let edgeR := 6 + n
  let offB := 6 + n + mR
  let edgeB := 7 + 2 * n + mR
  let p0 ← Memory.allocDirty (4 * n)
  let bfsR ← Memory.allocDirty (5 * n + 10)
  let bfsB ← Memory.allocDirty (5 * n + 10)
  initDiscretePart (n, p0)
  let qR ← shrunkBfsProg (((n, mR), (offR, edgeR)), (p0, bfsR))
  let qB ← shrunkBfsProg (((n, mB), (offB, edgeB)), (p0, bfsB))
  if qR ≤ n then
    if qB ≤ n then
      if k ≤ qR then
        if 1 ≤ n then
          if n - 1 ≤ qB + k then pure 1 else pure 0
        else pure 0
      else pure 0
    else pure 0
  else pure 0

private theorem kRedDecideProg_realizes :
    Realizes .exact kRedDecideProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦ Fits w (s.frontier + 14 * d.1.1 + 20) ∧
        Fits w (7 + 2 * d.1.1 + d.1.2 + d.2.1) ∧
        Fits w (3 * d.1.1 + d.1.2) ∧ Fits w (3 * d.1.1 + d.2.1))
      (fun _ _ ↦ 0) := by
  unfold kRedDecideProg
  realize [initDiscretePart_realizes, shrunkBfsProg_realizes]
  all_goals
    rcases d with ⟨⟨n, mR⟩, ⟨mB, k⟩⟩
    dsimp only at *
    first
      | omega
      | exact h.1.of_le (by omega)
      | exact h.2.1.of_le (by omega)
      | exact h.2.2.1.of_le (by omega)
      | exact h.2.2.2.of_le (by omega)

private theorem memoryCost_kRedDecideProg_le (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (kRedDecideProg d) s ≤ 108 * d.1.1 + 16 * d.1.2 + 16 * d.2.1 + 25 := by
  rcases d with ⟨⟨n, mR⟩, ⟨mB, k⟩⟩
  unfold kRedDecideProg; dsimp only
  repeat rw [memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty,
    clientResult_allocDirty]
  dsimp only
  simp only [memoryCost_bind']
  set s0 : Memory.State := ⟨s.mem, s.frontier + 4 * n + (5 * n + 10) + (5 * n + 10)⟩
  have c1 := memoryCost_initDiscretePart_le n s.frontier s0
  set s1 := (Memory.spec 0).clientState s0 (initDiscretePart (n, s.frontier))
  have c2 := memoryCost_shrunkBfsProg_le n mR 5 (6 + n) s.frontier (s.frontier + 4 * n) s1
  set s2 := (Memory.spec 0).clientState s1
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (s.frontier, s.frontier + 4 * n)))
  have c3 := memoryCost_shrunkBfsProg_le n mB (6 + n + mR) (7 + 2 * n + mR) s.frontier
    (s.frontier + 4 * n + (5 * n + 10)) s2
  have c4 : ∀ (qR qB : ℕ) (t : Memory.State),
      memoryCost (if qR ≤ n then if qB ≤ n then if k ≤ qR then if 1 ≤ n then
        if n - 1 ≤ qB + k then pure 1 else pure 0 else pure 0 else pure 0 else pure 0 else pure 0)
        t ≤ 0 := fun _ _ _ ↦ by split_ifs <;> rw [memoryCost_pure]
  have hc4 := c4
    ((Memory.spec 0).clientResult s1
      (shrunkBfsProg (((n, mR), (5, 6 + n)), (s.frontier, s.frontier + 4 * n))))
    ((Memory.spec 0).clientResult s2
      (shrunkBfsProg (((n, mB), (6 + n + mR, 7 + 2 * n + mR)),
        (s.frontier, s.frontier + 4 * n + (5 * n + 10)))))
    ((Memory.spec 0).clientState s2
      (shrunkBfsProg (((n, mB), (6 + n + mR, 7 + 2 * n + mR)),
        (s.frontier, s.frontier + 4 * n + (5 * n + 10)))))
  omega

private theorem validHistory_kRedDecideProg {w n mR mB k : ℕ} {s : Memory.State}
    (hfr : 7 + 2 * n + mR + mB ≤ s.frontier)
    (hfit : Fits w (s.frontier + 14 * n + 20)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (kRedDecideProg ((n, mR), (mB, k)))) := by
  unfold kRedDecideProg; dsimp only
  refine validHistory_allocDirty_bind (hfit.of_le (by omega))
    (validHistory_allocDirty_bind (hfit.of_le (by dsimp only; omega))
      (validHistory_allocDirty_bind (hfit.of_le (by dsimp only; omega)) ?_))
  set s0 : Memory.State := ⟨s.mem, s.frontier + 4 * n + (5 * n + 10) + (5 * n + 10)⟩
  have hv1 := validHistory_initDiscretePart (w := w) (n := n) (partBase := s.frontier)
    (s := s0) (by dsimp only [s0]; omega) (hfit.of_le (by omega))
  refine validHistory_bind_step hv1 ?_
  have hfr_s1 := Memory.frontier_le_clientState (w := 0) s0 (initDiscretePart (n, s.frontier))
  set s1 := (Memory.spec 0).clientState s0 (initDiscretePart (n, s.frontier))
  have hv2 := validHistory_shrunkBfsProg (w := w) (n := n) (m := mR) (offBase := 5)
    (edgeBase := 6 + n) (inPartBase := s.frontier) (outBase := s.frontier + 4 * n) (s := s1)
    (by dsimp only [s0] at hfr_s1; omega) (by dsimp only [s0] at hfr_s1; omega)
    (by dsimp only [s0] at hfr_s1; omega) (by dsimp only [s0] at hfr_s1; omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  refine validHistory_bind_step hv2 ?_
  have hfr_s2 := hfr_s1.trans (Memory.frontier_le_clientState (w := 0) s1
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (s.frontier, s.frontier + 4 * n))))
  set s2 := (Memory.spec 0).clientState s1
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (s.frontier, s.frontier + 4 * n)))
  have hv3 := validHistory_shrunkBfsProg (w := w) (n := n) (m := mB) (offBase := 6 + n + mR)
    (edgeBase := 7 + 2 * n + mR) (inPartBase := s.frontier)
    (outBase := s.frontier + 4 * n + (5 * n + 10)) (s := s2)
    (by dsimp only [s0] at hfr_s2; omega) (by dsimp only [s0] at hfr_s2; omega)
    (by dsimp only [s0] at hfr_s2; omega) (by dsimp only [s0] at hfr_s2; omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  refine validHistory_bind_step hv3 ?_
  repeat' refine validHistory_ite (fun _ ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  exact validHistory_pure w _ _

/-- **Linear-time $k$-red spanning tree decision on the Word RAM** (Sections 2–3):
there exists a deterministic, `rand`-free, width-blind standard-basis Word-RAM program running in
`≤ C * (g.n + g.m + 1)` steps on every connected valid binary-weight CSR graph `g` and every
`k : ℕ` whose encoding fits the word width (`Fits w (g.wordBoundK k)`), halting with `1` if and
only if `ExistsKRedSpanningTree (g.toSimpleGraph hv) (g.redEdgeSet hv) k`, and `0` otherwise. -/
theorem kRedDecide_wordRAM_linear_time :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, prog.IsRandFree ∧ ¬prog.ReadsWidth ∧
      ∀ (g : BinaryGraphCSR) (hv : g.IsValid),
        (g.toSimpleGraph hv).Connected →
        ∀ (k w : ℕ), Fits w (g.wordBoundK k) →
        ∃ y steps outVal,
          Runs w prog (State.init (g.encodeK k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt outVal ∧
          (outVal = 0 ∨ outVal = 1) ∧
          (outVal = 1 ↔ ExistsKRedSpanningTree (g.toSimpleGraph hv) (g.redEdgeSet hv) k) ∧
          steps + 1 ≤ C * (g.n + g.m + 1) := by
  obtain ⟨r, C₀, pc, prog₀, hnw, frontier, out, hex⟩ :=
    kRedDecideProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C₀ * 110 + 1, pc, stripRand prog₀, isRandFree_stripRand prog₀,
    not_readsWidth_stripRand hnw, ?_⟩
  intro g hv hconn k w hfit
  have hlen := g.length_encodeK k
  have hfr_init : (Memory.State.init (g.encodeK k)).frontier = 2 * g.n + g.m + 7 := by
    change (g.encodeK k).length + 1 = _; omega
  have hlayout : ∀ j : Fin 4, (g.encodeK k).getD j.val 0 =
      WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)) ((g.n, g.mR), (g.mB, k)) j := by
    intro j; fin_cases j <;> rfl
  have hin := g.inputFits_encodeK k hfit
  have hsafe : Fits w ((Memory.State.init (g.encodeK k)).frontier + 14 * g.n + 20) ∧
      Fits w (7 + 2 * g.n + g.mR + g.mB) ∧ Fits w (3 * g.n + g.mR) ∧ Fits w (3 * g.n + g.mB) := by
    rw [hfr_init]
    exact ⟨hfit.of_le (by unfold BinaryGraphCSR.wordBoundK BinaryGraphCSR.m; omega),
      hfit.of_le (by unfold BinaryGraphCSR.wordBoundK BinaryGraphCSR.m; omega),
      hfit.of_le (by unfold BinaryGraphCSR.wordBoundK BinaryGraphCSR.m; omega),
      hfit.of_le (by unfold BinaryGraphCSR.wordBoundK BinaryGraphCSR.m; omega)⟩
  have hvh := validHistory_kRedDecideProg (w := w) (n := g.n) (mR := g.mR) (mB := g.mB) (k := k)
    (s := Memory.State.init (g.encodeK k)) (by rw [hfr_init]; unfold BinaryGraphCSR.m; omega)
    hsafe.1
  obtain ⟨y, steps, hrun, hhalt, _, _, hsteps⟩ :=
    hex w ((g.n, g.mR), (g.mB, k)) (g.encodeK k) hlayout
      (by change 4 ≤ (g.encodeK k).length; omega)
      (hfit.of_le (by unfold BinaryGraphCSR.wordBoundK; omega)) hin hsafe hvh
  -- Functional spec of `kRedDecideProg`.
  set s := Memory.State.init (g.encodeK k)
  set p0 := s.frontier
  set bfsR := p0 + 4 * g.n
  set bfsB := bfsR + (5 * g.n + 10)
  set s0 : Memory.State := ⟨s.mem, bfsB + (5 * g.n + 10)⟩
  set s1 := (Memory.spec 0).clientState s0 (initDiscretePart (g.n, p0))
  set qR := (Memory.spec 0).clientResult s1
    (shrunkBfsProg (((g.n, g.mR), (5, 6 + g.n)), (p0, bfsR)))
  set s2 := (Memory.spec 0).clientState s1
    (shrunkBfsProg (((g.n, g.mR), (5, 6 + g.n)), (p0, bfsR)))
  set qB := (Memory.spec 0).clientResult s2
    (shrunkBfsProg (((g.n, g.mB), (6 + g.n + g.mR, 7 + 2 * g.n + g.mR)), (p0, bfsB)))
  obtain ⟨_, hpart0, hpres1⟩ := initDiscretePart_spec g.n p0 s0
  have hcsrR_1 : SymCSRAt g.n g.mR (g.redSimpleGraph hv) 5 (6 + g.n) s1.mem :=
    symCSRAt_congr (g.symCSRAt_red_encodeK hv k)
      (fun u hu ↦ hpres1 _ (Or.inl (by unfold BinaryGraphCSR.m at hfr_init; omega)))
      (fun e he ↦ hpres1 _ (Or.inl (by unfold BinaryGraphCSR.m at hfr_init; omega)))
  have hbfsR := shrunkBfsProg_spec (outBase := bfsR) (F_in := (⊥ : SimpleGraph (Fin g.n)))
    (rootIn := id) isAcyclic_bot bot_reachable_iff_id
    (Or.inl (by unfold BinaryGraphCSR.m at hfr_init; omega))
    (Or.inl (by unfold BinaryGraphCSR.m at hfr_init; omega))
    (Or.inl (by omega)) hcsrR_1 hpart0
  obtain ⟨_, hqR_le, _, _, _, hFR_card, hFR_acyc, hFR_reach, _, hpres2⟩ := hbfsR
  simp only [bot_sup_eq] at hFR_acyc hFR_reach
  have hqR_le' : qR ≤ g.n := hqR_le
  have hpart0_2 : PartitionAt g.n p0 id s2.mem :=
    partitionAt_congr hpart0 (fun j hj ↦ hpres2 _ (Or.inl (by omega)))
  have hcsrB_2 : SymCSRAt g.n g.mB (g.blueSimpleGraph hv) (6 + g.n + g.mR)
      (7 + 2 * g.n + g.mR) s2.mem :=
    symCSRAt_congr (g.symCSRAt_blue_encodeK hv k)
      (fun u hu ↦ (hpres2 _ (Or.inl (by unfold BinaryGraphCSR.m at hfr_init; omega))).trans
        (hpres1 _ (Or.inl (by unfold BinaryGraphCSR.m at hfr_init; omega))))
      (fun e he ↦ (hpres2 _ (Or.inl (by unfold BinaryGraphCSR.m at hfr_init; omega))).trans
        (hpres1 _ (Or.inl (by unfold BinaryGraphCSR.m at hfr_init; omega))))
  have hbfsB := shrunkBfsProg_spec (outBase := bfsB) (F_in := (⊥ : SimpleGraph (Fin g.n)))
    (rootIn := id) isAcyclic_bot bot_reachable_iff_id
    (Or.inl (by unfold BinaryGraphCSR.m at hfr_init; omega))
    (Or.inl (by unfold BinaryGraphCSR.m at hfr_init; omega))
    (Or.inl (by omega)) hcsrB_2 hpart0_2
  obtain ⟨_, hqB_le, _, _, _, hFB_card, hFB_acyc, hFB_reach, _, _⟩ := hbfsB
  simp only [bot_sup_eq] at hFB_acyc hFB_reach
  have hqB_le' : qB ≤ g.n := hqB_le
  have hqR_eq : qR = redForestSize (g.toSimpleGraph hv) (g.redEdgeSet hv) := by
    have hc := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hFR_acyc hFR_reach
    rw [hFR_card, Nat.card_fin] at hc
    change qR + _ = g.n at hc
    rw [redForestSize_eq, Nat.card_fin, redComponentCount_eq, g.redGraph_toSimpleGraph hv]
    omega
  have hqB_eq : qB = blueForestSize (g.toSimpleGraph hv) (g.redEdgeSet hv) := by
    have hc := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hFB_acyc hFB_reach
    rw [hFB_card, Nat.card_fin] at hc
    change qB + _ = g.n at hc
    rw [blueForestSize_eq, Nat.card_fin, blueComponentCount_eq, g.blueGraph_toSimpleGraph hv]
    omega
  have hn_pos : 1 ≤ g.n := by
    have h0 := Fintype.card_pos_iff.mpr hconn.nonempty
    rw [Fintype.card_fin] at h0; omega
  set outVal := (Memory.spec 0).clientResult s (kRedDecideProg ((g.n, g.mR), (g.mB, k)))
  have hout_def : outVal = if k ≤ qR ∧ g.n - 1 ≤ qB + k then 1 else 0 := by
    change (Memory.spec 0).clientResult s (kRedDecideProg ((g.n, g.mR), (g.mB, k))) = _
    unfold kRedDecideProg; dsimp only
    simp only [clientResult_bind, clientResult_allocDirty]
    change (Memory.spec 0).clientResult _
      (if qR ≤ g.n then if qB ≤ g.n then if k ≤ qR then if 1 ≤ g.n then
        if g.n - 1 ≤ qB + k then pure 1 else pure 0 else pure 0 else pure 0 else pure 0
        else pure 0) = _
    simp only [hqR_le', hqB_le', hn_pos, ↓reduceIte]
    by_cases h1 : k ≤ qR
    · by_cases h2 : g.n - 1 ≤ qB + k <;> simp [h1, h2, clientResult_pure]
    · simp [h1, clientResult_pure]
  have hres_w : (Memory.spec w).clientResult s (kRedDecideProg ((g.n, g.mR), (g.mB, k))) =
      outVal := by
    change ((Memory.spec w).runClient _ _).1 = _; rw [runClient_width]
  have hcost : memoryCost (kRedDecideProg ((g.n, g.mR), (g.mB, k))) s ≤
      108 * g.n + 16 * g.m + 25 := by
    have hc := memoryCost_kRedDecideProg_le ((g.n, g.mR), (g.mB, k)) s
    dsimp only at hc; unfold BinaryGraphCSR.m at *; omega
  refine ⟨y, steps, outVal, runs_stripRand hrun, ?_, ?_, ?_, ?_⟩
  · have hh := step_stripRand_of_halt hhalt
    rw [hres_w] at hh
    exact hh
  · rw [hout_def]; split_ifs <;> simp
  · rw [hout_def, existsKRedSpanningTree_iff_repaired hconn, condition1_iff_le_redForestSize,
      repairedCondition2_iff, Nat.card_fin, ← hqR_eq, ← hqB_eq]
    split_ifs with h
    · exact ⟨fun _ ↦ ⟨h.1, Nat.sub_le_iff_le_add.mpr h.2⟩, fun _ ↦ rfl⟩
    · exact ⟨fun h0 ↦ absurd h0 (by decide),
        fun ⟨h1, h2⟩ ↦ (h ⟨h1, Nat.sub_le_iff_le_add.mp h2⟩).elim⟩
  · have hbound : memoryCost (kRedDecideProg ((g.n, g.mR), (g.mB, k))) s + 0 + 1 ≤
        110 * (g.n + g.m + 1) := by omega
    have hmul := Nat.mul_le_mul_left C₀ hbound
    have h1 : 1 ≤ g.n + g.m + 1 := by omega
    nlinarith

end Papers.arxiv_2401_07341

end
