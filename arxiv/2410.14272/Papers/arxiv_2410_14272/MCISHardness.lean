module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
public import Papers.arxiv_2410_14272.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# NP-Hardness of Regular Multicolored Independent Set (`RegularMCIS 8`)

This module defines the `d`-regular Multicolored Independent Set decision problem (`RegularMCIS d`)
and proves `RegularMCIS 8` is NP-hard via a polynomial-time reduction from
`Cslib.Complexity.PositiveOneInExactThreeSATThree`.

## Main definitions

* `Papers.arxiv_2410_14272.MCISInstance`, `Papers.arxiv_2410_14272.encMCISInstance`
* `Papers.arxiv_2410_14272.RegularMCIS`
* `Papers.arxiv_2410_14272.mcisReduce`

## Main results

* `Papers.arxiv_2410_14272.computableInPolyTime_mcisReduce`
* `Papers.arxiv_2410_14272.mcisReduce_mem_iff`
* `Papers.arxiv_2410_14272.regularMCIS8_npHard`
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib.Complexity Cslib.Logic.PL Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### Multicolored Independent Set instances -/

/-- Encoded instance of Multicolored Independent Set: vertex count `numVerts`, undirected edge
list `edges`, and partition of vertices into color classes `classes`. -/
structure MCISInstance where
  /-- Number of vertices `0, …, numVerts - 1`. -/
  numVerts : ℕ
  /-- Undirected edges as pairs of vertex indices. -/
  edges : List (ℕ × ℕ)
  /-- Color classes partitioning `{0, …, numVerts - 1}`. -/
  classes : List (List ℕ)
  deriving DecidableEq, Repr

/-- Encoding of `MCISInstance` with unary vertex count and binary vertex labels. -/
enc_structure encMCISInstance : MCISInstance where
  numVerts : encUnary,
  edges : (encList (encPair encNat encNat)),
  classes : (encList (encList encNat))

namespace MCISInstance

/-- Simple graph on `Fin M.numVerts` induced by `M.edges`. -/
def toSimpleGraph (M : MCISInstance) : SimpleGraph (Fin M.numVerts) where
  Adj u v := u ≠ v ∧ ∃ e ∈ M.edges, s(e.1, e.2) = s(u.val, v.val)
  symm := ⟨fun _ _ ⟨hne, e, he, hs⟩ => ⟨hne.symm, e, he, hs.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem toSimpleGraph_adj_iff (M : MCISInstance) (u v : Fin M.numVerts) :
    M.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ e ∈ M.edges, s(e.1, e.2) = s(u.val, v.val) := by
  rfl

/-- Well-formedness of an `MCISInstance`: valid duplicate-free simple edges and a partition of
`{0, …, numVerts - 1}` into nonempty duplicate-free color classes. -/
structure WellFormed (M : MCISInstance) : Prop where
  edges_valid : ∀ e ∈ M.edges, e.1 < M.numVerts ∧ e.2 < M.numVerts ∧ e.1 ≠ e.2
  edges_nodup : (M.edges.map fun e => s(e.1, e.2)).Nodup
  classes_nonempty : ∀ c ∈ M.classes, c ≠ []
  classes_valid : ∀ c ∈ M.classes, ∀ v ∈ c, v < M.numVerts
  classes_nodup : ∀ c ∈ M.classes, c.Nodup
  classes_disjoint : M.classes.Pairwise fun c₁ c₂ => ∀ v ∈ c₁, v ∉ c₂
  classes_cover : ∀ v < M.numVerts, ∃ c ∈ M.classes, v ∈ c

/-- Every vertex of `M.toSimpleGraph` has exact degree `d`. -/
def IsRegular (M : MCISInstance) (d : ℕ) : Prop := by
  classical
  exact ∀ v : Fin M.numVerts, (Finset.univ.filter (M.toSimpleGraph.Adj v)).card = d

theorem isRegular_iff (M : MCISInstance) (d : ℕ) :
    M.IsRegular d ↔
      ∀ v : Fin M.numVerts, ∀ [DecidablePred (M.toSimpleGraph.Adj v)],
        (Finset.univ.filter (M.toSimpleGraph.Adj v)).card = d := by
  classical
  constructor
  · intro h v inst; convert h v
  · intro h v; exact h v

/-- `M` admits a multicolored independent set: one vertex per color class with no edges between
distinct chosen vertices. -/
def HasMCIS (M : MCISInstance) : Prop :=
  ∃ pick : Fin M.classes.length → Fin M.numVerts,
    (∀ i : Fin M.classes.length, (pick i).val ∈ M.classes[i.val]) ∧
    ∀ i j : Fin M.classes.length, i ≠ j → ¬M.toSimpleGraph.Adj (pick i) (pick j)

theorem hasMCIS_iff (M : MCISInstance) :
    M.HasMCIS ↔
      ∃ pick : Fin M.classes.length → Fin M.numVerts,
        (∀ i : Fin M.classes.length, (pick i).val ∈ M.classes[i.val]) ∧
        ∀ i j : Fin M.classes.length, i ≠ j → ¬M.toSimpleGraph.Adj (pick i) (pick j) :=
  Iff.rfl

end MCISInstance

/-- Language of well-formed `d`-regular `MCISInstance`s admitting a multicolored independent set. -/
def RegularMCIS (d : ℕ) : Set MCISInstance :=
  {M | M.WellFormed ∧ M.IsRegular d ∧ M.HasMCIS}

theorem mem_RegularMCIS_iff {d : ℕ} {M : MCISInstance} :
    M ∈ RegularMCIS d ↔ M.WellFormed ∧ M.IsRegular d ∧ M.HasMCIS := by
  rfl

/-! ### Executable reduction from `PositiveOneInExactThreeSATThree` to `RegularMCIS 8` -/

/-- Variable index at position `r` of clause `i` in `φ` (`0` if out of bounds). -/
def clauseVar (φ : CNF ℕ) (i r : ℕ) : ℕ :=
  ((φ.getD i []).getD r (0, true)).1

/-- Conflict adjacency between literal vertices `v = 3*i + r` and `w = 3*j + s` in `G₀`. -/
def conflictBool (φ : CNF ℕ) (v w : ℕ) : Bool :=
  let i := v / 3
  let r := v % 3
  let j := w / 3
  let s := w % 3
  decide (i ≠ j) &&
    (decide (clauseVar φ i r = clauseVar φ j ((s + 1) % 3)) ||
     decide (clauseVar φ i r = clauseVar φ j ((s + 2) % 3)) ||
     decide (clauseVar φ j s = clauseVar φ i ((r + 1) % 3)) ||
     decide (clauseVar φ j s = clauseVar φ i ((r + 2) % 3)))

/-- Degree of vertex `v` in the conflict graph `G₀` on `3 * φ.length` vertices. -/
def deg0 (φ : CNF ℕ) (v : ℕ) : ℕ :=
  (List.range (3 * φ.length)).countP (conflictBool φ v)

/-- Symmetric, irreflexive adjacency predicate for the `8`-regular padded double-copy graph on
`222 * φ.length` vertices. -/
def mcisAdjBool (φ : CNF ℕ) (x y : ℕ) : Bool :=
  let N₀ := 3 * φ.length
  let N₁ := 6 * φ.length
  if decide (x < N₀) && decide (y < N₀) then
    conflictBool φ x y
  else if decide (N₀ ≤ x) && decide (x < N₁) && decide (N₀ ≤ y) && decide (y < N₁) then
    conflictBool φ (x - N₀) (y - N₀)
  else if decide (x < N₀) && decide (N₁ ≤ y) then
    let q := (y - N₁) / 9
    let a := (y - N₁) % 9
    decide (q / 8 = x) && decide (a = 0) && decide (q % 8 + deg0 φ x < 8)
  else if decide (N₁ ≤ x) && decide (y < N₀) then
    let q := (x - N₁) / 9
    let a := (x - N₁) % 9
    decide (q / 8 = y) && decide (a = 0) && decide (q % 8 + deg0 φ y < 8)
  else if decide (N₀ ≤ x) && decide (x < N₁) && decide (N₁ ≤ y) then
    let q := (y - N₁) / 9
    let a := (y - N₁) % 9
    decide (q / 8 = x - N₀) && decide (a = 1) && decide (q % 8 + deg0 φ (x - N₀) < 8)
  else if decide (N₁ ≤ x) && decide (N₀ ≤ y) && decide (y < N₁) then
    let q := (x - N₁) / 9
    let a := (x - N₁) % 9
    decide (q / 8 = y - N₀) && decide (a = 1) && decide (q % 8 + deg0 φ (y - N₀) < 8)
  else if decide (N₁ ≤ x) && decide (N₁ ≤ y) then
    let qx := (x - N₁) / 9
    let ax := (x - N₁) % 9
    let qy := (y - N₁) / 9
    let ay := (y - N₁) % 9
    decide (qx = qy) && decide (ax ≠ ay) &&
      !(decide (qx % 8 + deg0 φ (qx / 8) < 8) &&
        ((decide (ax = 0) && decide (ay = 1)) || (decide (ax = 1) && decide (ay = 0))))
  else false

/-- Canonical edge list of pairs `(x, y)` with `x < y < N` satisfying `adj x y = true`. -/
def mcisEdgesOfAdj (N : ℕ) (adj : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun x =>
    ((List.range N).filter fun y => decide (x < y) && adj x y).map (x, ·)

/-- Fixed `8`-regular YES instance: `K_9` with a single color class. -/
def mcisYes8 : MCISInstance :=
  ⟨9, mcisEdgesOfAdj 9 (fun x y => decide (x ≠ y)), [List.range 9]⟩

/-- Fixed `8`-regular NO instance: `K_9` split into two color classes `{0}` and `{1..8}`. -/
def mcisNo8 : MCISInstance :=
  ⟨9, mcisEdgesOfAdj 9 (fun x y => decide (x ≠ y)), [[0], (List.range 8).map (· + 1)]⟩

/-- Color classes of the `8`-regular reduction for a nonempty `m`-clause formula. -/
def mcisClasses (m : ℕ) : List (List ℕ) :=
  ((List.range m).map fun i => [3 * i, 3 * i + 1, 3 * i + 2]) ++
    ((List.range m).map fun i => [3 * m + 3 * i, 3 * m + 3 * i + 1, 3 * m + 3 * i + 2]) ++
    ((List.range (24 * m)).map fun q => (List.range 9).map fun a => 6 * m + 9 * q + a)

/-- Polynomial-time reduction from `PositiveOneInExactThreeSATThree` to `RegularMCIS 8`. -/
def mcisReduce (φ : CNF ℕ) : MCISInstance :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    if decide (φ.length = 0) then mcisYes8
    else
      ⟨222 * φ.length, mcisEdgesOfAdj (222 * φ.length) (mcisAdjBool φ), mcisClasses φ.length⟩
  else mcisNo8

/-! ### Basic properties of `mcisEdgesOfAdj`, `conflictBool`, and `mcisAdjBool` -/

private theorem mem_mcisEdgesOfAdj {N : ℕ} {adj : ℕ → ℕ → Bool} {e : ℕ × ℕ} :
    e ∈ mcisEdgesOfAdj N adj ↔ e.1 < N ∧ e.2 < N ∧ e.1 < e.2 ∧ adj e.1 e.2 = true := by
  simp only [mcisEdgesOfAdj, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, y, ⟨hy, hlt, hadj⟩, rfl⟩
    exact ⟨hx, hy, hlt, hadj⟩
  · rintro ⟨hx, hy, hlt, hadj⟩
    exact ⟨e.1, hx, e.2, ⟨hy, hlt, hadj⟩, rfl⟩

private theorem mcisEdgesOfAdj_nodup (N : ℕ) (adj : ℕ → ℕ → Bool) :
    ((mcisEdgesOfAdj N adj).map fun e => s(e.1, e.2)).Nodup := by
  have hnd : (mcisEdgesOfAdj N adj).Nodup := by
    unfold mcisEdgesOfAdj
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => ((List.nodup_range).filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
    exact List.nodup_range.imp_of_mem fun _ _ hne _ h₁ h₂ => by
      simp only [List.mem_map] at h₁ h₂
      obtain ⟨_, _, rfl⟩ := h₁
      obtain ⟨_, _, hEq⟩ := h₂
      exact hne (Prod.mk.inj hEq).1.symm
  rw [List.nodup_map_iff_inj_on hnd]
  intro e₁ he₁ e₂ he₂ hsym
  obtain ⟨_, _, hlt₁, _⟩ := mem_mcisEdgesOfAdj.1 he₁
  obtain ⟨_, _, hlt₂, _⟩ := mem_mcisEdgesOfAdj.1 he₂
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · omega

private theorem toSimpleGraph_adj_of_mcisEdgesOfAdj {N : ℕ} {adj : ℕ → ℕ → Bool}
    {cs : List (List ℕ)} (hsym : ∀ x y, adj x y = adj y x) (hirr : ∀ x, adj x x = false)
    (u v : Fin N) :
    ({ numVerts := N, edges := mcisEdgesOfAdj N adj, classes := cs } :
      MCISInstance).toSimpleGraph.Adj u v ↔ adj u.val v.val = true := by
  rw [MCISInstance.toSimpleGraph_adj_iff]
  constructor
  · rintro ⟨_, e, he, hEq⟩
    obtain ⟨_, _, _, hadj⟩ := mem_mcisEdgesOfAdj.1 he
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [← h1, ← h2]
    · rw [hsym, ← h1, ← h2]; exact hadj
  · intro hadj
    have hne : u ≠ v := by intro h; subst h; rw [hirr] at hadj; cases hadj
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨(u.val, v.val), mem_mcisEdgesOfAdj.2 ⟨u.isLt, v.isLt, hlt, hadj⟩, rfl⟩
    · exact ⟨(v.val, u.val), mem_mcisEdgesOfAdj.2 ⟨v.isLt, u.isLt, hgt, hsym u.val v.val ▸ hadj⟩,
        Sym2.eq_swap⟩

private theorem conflictBool_symm (φ : CNF ℕ) (v w : ℕ) :
    conflictBool φ v w = conflictBool φ w v := by
  unfold conflictBool
  by_cases h : v / 3 = w / 3
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_and]
  · have h' : w / 3 ≠ v / 3 := Ne.symm h
    simp only [decide_eq_true h, decide_eq_true h', Bool.true_and]
    cases decide (clauseVar φ (v / 3) (v % 3) = clauseVar φ (w / 3) ((w % 3 + 1) % 3)) <;>
    cases decide (clauseVar φ (v / 3) (v % 3) = clauseVar φ (w / 3) ((w % 3 + 2) % 3)) <;>
    cases decide (clauseVar φ (w / 3) (w % 3) = clauseVar φ (v / 3) ((v % 3 + 1) % 3)) <;>
    cases decide (clauseVar φ (w / 3) (w % 3) = clauseVar φ (v / 3) ((v % 3 + 2) % 3)) <;>
    rfl

private theorem conflictBool_irrefl (φ : CNF ℕ) (v : ℕ) : conflictBool φ v v = false := by
  simp [conflictBool]

/-! ### Clean branch equations for `mcisAdjBool` -/

private theorem mcisAdjBool_c1_c1 {φ : CNF ℕ} {x y : ℕ}
    (hx : x < 3 * φ.length) (hy : y < 3 * φ.length) :
    mcisAdjBool φ x y = conflictBool φ x y := by
  unfold mcisAdjBool
  simp only [decide_eq_true hx, decide_eq_true hy, Bool.and_self, ↓reduceIte]

private theorem mcisAdjBool_c2_c2 {φ : CNF ℕ} {x y : ℕ}
    (hx0 : 3 * φ.length ≤ x) (hx1 : x < 6 * φ.length)
    (hy0 : 3 * φ.length ≤ y) (hy1 : y < 6 * φ.length) :
    mcisAdjBool φ x y = conflictBool φ (x - 3 * φ.length) (y - 3 * φ.length) := by
  unfold mcisAdjBool
  simp only [decide_eq_false (show ¬x < 3 * φ.length by omega), decide_eq_true hx0,
    decide_eq_true hx1, decide_eq_true hy0, decide_eq_true hy1, Bool.false_and, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]

private theorem mcisAdjBool_c1_c2 {φ : CNF ℕ} {x y : ℕ}
    (hx : x < 3 * φ.length) (hy0 : 3 * φ.length ≤ y) (hy1 : y < 6 * φ.length) :
    mcisAdjBool φ x y = false := by
  unfold mcisAdjBool
  simp only [decide_eq_true hx, decide_eq_false (show ¬y < 3 * φ.length by omega),
    decide_eq_false (show ¬3 * φ.length ≤ x by omega),
    decide_eq_false (show ¬6 * φ.length ≤ y by omega),
    decide_eq_false (show ¬6 * φ.length ≤ x by omega),
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem mcisAdjBool_c2_c1 {φ : CNF ℕ} {x y : ℕ}
    (hx0 : 3 * φ.length ≤ x) (hx1 : x < 6 * φ.length) (hy : y < 3 * φ.length) :
    mcisAdjBool φ x y = false := by
  unfold mcisAdjBool
  simp only [decide_eq_true hy, decide_eq_false (show ¬x < 3 * φ.length by omega),
    decide_eq_false (show ¬3 * φ.length ≤ y by omega),
    decide_eq_false (show ¬6 * φ.length ≤ x by omega),
    decide_eq_false (show ¬6 * φ.length ≤ y by omega),
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem mcisAdjBool_c1_g {φ : CNF ℕ} {x y : ℕ}
    (hx : x < 3 * φ.length) (hy : 6 * φ.length ≤ y) :
    mcisAdjBool φ x y =
      (decide (((y - 6 * φ.length) / 9) / 8 = x) && decide ((y - 6 * φ.length) % 9 = 0) &&
        decide (((y - 6 * φ.length) / 9) % 8 + deg0 φ x < 8)) := by
  unfold mcisAdjBool
  simp only [decide_eq_true hx, decide_eq_true hy,
    decide_eq_false (show ¬y < 3 * φ.length by omega),
    decide_eq_false (show ¬3 * φ.length ≤ x by omega),
    Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem mcisAdjBool_g_c1 {φ : CNF ℕ} {x y : ℕ}
    (hx : 6 * φ.length ≤ x) (hy : y < 3 * φ.length) :
    mcisAdjBool φ x y =
      (decide (((x - 6 * φ.length) / 9) / 8 = y) && decide ((x - 6 * φ.length) % 9 = 0) &&
        decide (((x - 6 * φ.length) / 9) % 8 + deg0 φ y < 8)) := by
  unfold mcisAdjBool
  simp only [decide_eq_true hx, decide_eq_true hy,
    decide_eq_false (show ¬x < 3 * φ.length by omega),
    decide_eq_false (show ¬x < 6 * φ.length by omega),
    Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem mcisAdjBool_c2_g {φ : CNF ℕ} {x y : ℕ}
    (hx0 : 3 * φ.length ≤ x) (hx1 : x < 6 * φ.length) (hy : 6 * φ.length ≤ y) :
    mcisAdjBool φ x y =
      (decide (((y - 6 * φ.length) / 9) / 8 = x - 3 * φ.length) &&
        decide ((y - 6 * φ.length) % 9 = 1) &&
        decide (((y - 6 * φ.length) / 9) % 8 + deg0 φ (x - 3 * φ.length) < 8)) := by
  unfold mcisAdjBool
  simp only [decide_eq_true hx0, decide_eq_true hx1, decide_eq_true hy,
    decide_eq_false (show ¬x < 3 * φ.length by omega),
    decide_eq_false (show ¬y < 6 * φ.length by omega),
    decide_eq_false (show ¬6 * φ.length ≤ x by omega),
    Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem mcisAdjBool_g_c2 {φ : CNF ℕ} {x y : ℕ}
    (hx : 6 * φ.length ≤ x) (hy0 : 3 * φ.length ≤ y) (hy1 : y < 6 * φ.length) :
    mcisAdjBool φ x y =
      (decide (((x - 6 * φ.length) / 9) / 8 = y - 3 * φ.length) &&
        decide ((x - 6 * φ.length) % 9 = 1) &&
        decide (((x - 6 * φ.length) / 9) % 8 + deg0 φ (y - 3 * φ.length) < 8)) := by
  unfold mcisAdjBool
  simp only [decide_eq_true hx, decide_eq_true hy0, decide_eq_true hy1,
    decide_eq_false (show ¬x < 3 * φ.length by omega),
    decide_eq_false (show ¬x < 6 * φ.length by omega),
    decide_eq_false (show ¬y < 3 * φ.length by omega),
    Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem mcisAdjBool_g_g {φ : CNF ℕ} {x y : ℕ}
    (hx : 6 * φ.length ≤ x) (hy : 6 * φ.length ≤ y) :
    mcisAdjBool φ x y =
      let qx := (x - 6 * φ.length) / 9
      let ax := (x - 6 * φ.length) % 9
      let qy := (y - 6 * φ.length) / 9
      let ay := (y - 6 * φ.length) % 9
      decide (qx = qy) && decide (ax ≠ ay) &&
        !(decide (qx % 8 + deg0 φ (qx / 8) < 8) &&
          ((decide (ax = 0) && decide (ay = 1)) || (decide (ax = 1) && decide (ay = 0)))) := by
  unfold mcisAdjBool
  simp only [decide_eq_true hx, decide_eq_true hy,
    decide_eq_false (show ¬x < 3 * φ.length by omega),
    decide_eq_false (show ¬x < 6 * φ.length by omega),
    decide_eq_false (show ¬y < 3 * φ.length by omega),
    decide_eq_false (show ¬y < 6 * φ.length by omega),
    Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem mcisAdjBool_symm (φ : CNF ℕ) (x y : ℕ) :
    mcisAdjBool φ x y = mcisAdjBool φ y x := by
  by_cases hx0 : x < 3 * φ.length <;> by_cases hy0 : y < 3 * φ.length
  · rw [mcisAdjBool_c1_c1 hx0 hy0, mcisAdjBool_c1_c1 hy0 hx0, conflictBool_symm]
  · by_cases hy1 : y < 6 * φ.length
    · rw [mcisAdjBool_c1_c2 hx0 (by omega) hy1, mcisAdjBool_c2_c1 (by omega) hy1 hx0]
    · rw [mcisAdjBool_c1_g hx0 (by omega), mcisAdjBool_g_c1 (by omega) hx0]
  · by_cases hx1 : x < 6 * φ.length
    · rw [mcisAdjBool_c2_c1 (by omega) hx1 hy0, mcisAdjBool_c1_c2 hy0 (by omega) hx1]
    · rw [mcisAdjBool_g_c1 (by omega) hy0, mcisAdjBool_c1_g hy0 (by omega)]
  · by_cases hx1 : x < 6 * φ.length <;> by_cases hy1 : y < 6 * φ.length
    · rw [mcisAdjBool_c2_c2 (by omega) hx1 (by omega) hy1,
        mcisAdjBool_c2_c2 (by omega) hy1 (by omega) hx1, conflictBool_symm]
    · rw [mcisAdjBool_c2_g (by omega) hx1 (by omega), mcisAdjBool_g_c2 (by omega) (by omega) hx1]
    · rw [mcisAdjBool_g_c2 (by omega) (by omega) hy1, mcisAdjBool_c2_g (by omega) hy1 (by omega)]
    · rw [mcisAdjBool_g_g (by omega) (by omega), mcisAdjBool_g_g (by omega) (by omega)]
      dsimp only
      by_cases hq : (x - 6 * φ.length) / 9 = (y - 6 * φ.length) / 9
      · rw [hq]
        have hne : decide ((x - 6 * φ.length) % 9 ≠ (y - 6 * φ.length) % 9) =
            decide ((y - 6 * φ.length) % 9 ≠ (x - 6 * φ.length) % 9) := by
          by_cases h : (x - 6 * φ.length) % 9 = (y - 6 * φ.length) % 9 <;> simp [h, Ne.symm]
        rw [hne]
        cases decide ((y - 6 * φ.length) % 9 ≠ (x - 6 * φ.length) % 9) <;>
        cases decide (((y - 6 * φ.length) / 9) % 8 + deg0 φ (((y - 6 * φ.length) / 9) / 8) < 8) <;>
        cases decide ((x - 6 * φ.length) % 9 = 0) <;> cases decide ((y - 6 * φ.length) % 9 = 1) <;>
        cases decide ((x - 6 * φ.length) % 9 = 1) <;> cases decide ((y - 6 * φ.length) % 9 = 0) <;>
        rfl
      · simp [hq, Ne.symm hq]

private theorem mcisAdjBool_irrefl (φ : CNF ℕ) (x : ℕ) : mcisAdjBool φ x x = false := by
  by_cases hx0 : x < 3 * φ.length
  · rw [mcisAdjBool_c1_c1 hx0 hx0, conflictBool_irrefl]
  · by_cases hx1 : x < 6 * φ.length
    · rw [mcisAdjBool_c2_c2 (by omega) hx1 (by omega) hx1, conflictBool_irrefl]
    · rw [mcisAdjBool_g_g (by omega) (by omega)]; simp

/-! ### Degree bound `deg0 φ v ≤ 8` -/

private theorem vars_eq_map_clauseVar {φ : CNF ℕ}
    (hlen : ∀ c ∈ φ, c.length = 3) :
    φ.vars = (List.range (3 * φ.length)).map fun w => clauseVar φ (w / 3) (w % 3) := by
  have hL : φ.vars.length = 3 * φ.length := by
    rw [CNF.length_vars]
    have hmap : φ.map List.length = List.replicate φ.length 3 := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi' : i < φ.length := by simpa using hi
      simp [hlen φ[i] (List.getElem_mem hi')]
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  apply List.ext_getElem (by simpa using hL)
  intro w hw₁ hw₂
  have hw3 : w < 3 * φ.length := by simpa using hw₂
  simp only [List.getElem_map, List.getElem_range]
  induction φ generalizing w with
  | nil => simp at hw3
  | cons c cs ih =>
    have hc3 : c.length = 3 := hlen c (by simp)
    have hcs3 : ∀ c' ∈ cs, c'.length = 3 := fun c' hc' => hlen c' (by simp [hc'])
    have hvars_cons : CNF.vars (c :: cs) = c.map Prod.fst ++ CNF.vars cs := by
      simp [CNF.vars]
    have hclen : (c.map Prod.fst).length = 3 := by simp [hc3]
    by_cases hw_lt : w < 3
    · have h1 : (CNF.vars (c :: cs))[w]'hw₁ = (c.map Prod.fst)[w]'(by omega) := by
        simp only [hvars_cons]
        exact List.getElem_append_left (by omega)
      rw [h1, List.getElem_map]
      have hdiv : w / 3 = 0 := Nat.div_eq_of_lt hw_lt
      have hmod : w % 3 = w := Nat.mod_eq_of_lt hw_lt
      simp only [clauseVar, hdiv, hmod, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    · have h1 : (CNF.vars (c :: cs))[w]'hw₁ =
          (CNF.vars cs)[w - 3]'(by simp [hvars_cons, hclen] at hw₁ ⊢; omega) := by
        simp only [hvars_cons]
        rw [List.getElem_append_right (by omega)]
        simp [hclen]
      rw [h1]
      have hw'_lt : w - 3 < 3 * cs.length := by simp at hw3; omega
      have hlen_cs : (CNF.vars cs).length = 3 * cs.length := by
        rw [CNF.length_vars]
        have hm : cs.map List.length = List.replicate cs.length 3 := by
          apply List.ext_getElem (by simp)
          intro i hi _
          have hi' : i < cs.length := by simpa using hi
          simp [hcs3 cs[i] (List.getElem_mem hi')]
        rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
      have hrec := ih hcs3 hlen_cs (w - 3) (by omega) (by simpa using hw'_lt) hw'_lt
      rw [hrec]
      have hdiv : w / 3 = (w - 3) / 3 + 1 := by omega
      have hmod : w % 3 = (w - 3) % 3 := by omega
      simp only [clauseVar, hdiv, hmod, List.getD_cons_succ]

private theorem count_clauseVar_eq_le_three {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) (x : ℕ) :
    ((Finset.range (3 * φ.length)).filter fun w => clauseVar φ (w / 3) (w % 3) = x).card ≤ 3 := by
  obtain ⟨hc, _, hcnt⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).1 hs
  have hvars := vars_eq_map_clauseVar (fun c h => (hc c h).1)
  have hcount : ((List.range (3 * φ.length)).countP fun w =>
      decide (clauseVar φ (w / 3) (w % 3) = x)) = φ.vars.count x := by
    rw [hvars, List.count_eq_countP, List.countP_map]
    refine List.countP_congr fun w _ => ?_
    simp [beq_iff_eq]
  have hcard : ((Finset.range (3 * φ.length)).filter fun w =>
      clauseVar φ (w / 3) (w % 3) = x).card =
      (List.range (3 * φ.length)).countP fun w => decide (clauseVar φ (w / 3) (w % 3) = x) := by
    rw [List.countP_eq_length_filter]
    have hnd := (List.nodup_range (n := 3 * φ.length)).filter
      (fun w => decide (clauseVar φ (w / 3) (w % 3) = x))
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext w; simp
  rw [hcard, hcount]
  exact hcnt x

private theorem count_clauseVar_ne_clause_le_two {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {i r : ℕ} (hi : i < φ.length) (hr : r < 3) :
    ((Finset.range (3 * φ.length)).filter fun w =>
      w / 3 ≠ i ∧ clauseVar φ (w / 3) (w % 3) = clauseVar φ i r).card ≤ 2 := by
  set x := clauseVar φ i r
  set S := (Finset.range (3 * φ.length)).filter fun w => clauseVar φ (w / 3) (w % 3) = x
  set T := (Finset.range (3 * φ.length)).filter fun w =>
    w / 3 ≠ i ∧ clauseVar φ (w / 3) (w % 3) = x
  have hsub : T ⊆ S.erase (3 * i + r) := by
    intro w hw
    simp only [T, Finset.mem_filter, Finset.mem_range] at hw
    rw [Finset.mem_erase]
    exact ⟨by omega, Finset.mem_filter.2 ⟨Finset.mem_range.2 hw.1, hw.2.2⟩⟩
  have hmem : 3 * i + r ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have h1 : (3 * i + r) / 3 = i := by omega
    have h2 : (3 * i + r) % 3 = r := by omega
    rw [h1, h2]
  have hS3 : S.card ≤ 3 := count_clauseVar_eq_le_three hs x
  have herase : (S.erase (3 * i + r)).card = S.card - 1 := Finset.card_erase_of_mem hmem
  have hle := Finset.card_le_card hsub
  omega

private theorem deg0_le_eight {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) {v : ℕ} (hv : v < 3 * φ.length) :
    deg0 φ v ≤ 8 := by
  set i := v / 3
  set r := v % 3
  have hi : i < φ.length := by omega
  have hr : r < 3 := Nat.mod_lt v (by decide)
  have hdeg_card : deg0 φ v =
      ((Finset.range (3 * φ.length)).filter fun w => conflictBool φ v w = true).card := by
    unfold deg0
    rw [List.countP_eq_length_filter]
    have hnd := (List.nodup_range (n := 3 * φ.length)).filter (conflictBool φ v)
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext w; simp
  rw [hdeg_card]
  set A1 := (Finset.range (3 * φ.length)).filter fun w =>
    w / 3 ≠ i ∧ clauseVar φ (w / 3) ((w % 3 + 1) % 3) = clauseVar φ i r
  set A2 := (Finset.range (3 * φ.length)).filter fun w =>
    w / 3 ≠ i ∧ clauseVar φ (w / 3) ((w % 3 + 2) % 3) = clauseVar φ i r
  set B1 := (Finset.range (3 * φ.length)).filter fun w =>
    w / 3 ≠ i ∧ clauseVar φ (w / 3) (w % 3) = clauseVar φ i ((r + 1) % 3)
  set B2 := (Finset.range (3 * φ.length)).filter fun w =>
    w / 3 ≠ i ∧ clauseVar φ (w / 3) (w % 3) = clauseVar φ i ((r + 2) % 3)
  have hsub : ((Finset.range (3 * φ.length)).filter fun w => conflictBool φ v w = true) ⊆
      A1 ∪ A2 ∪ B1 ∪ B2 := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_range, conflictBool, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hw
    obtain ⟨hwlt, hne, hdisj⟩ := hw
    have hne' : w / 3 ≠ i := Ne.symm hne
    rcases hdisj with ((h1 | h2) | h3) | h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hwlt, hne', h1.symm⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hwlt, hne', h2.symm⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hwlt, hne', h3⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hwlt, hne', h4⟩)
  have hshift : ∀ k : ℕ, ((Finset.range (3 * φ.length)).filter fun w =>
      w / 3 ≠ i ∧ clauseVar φ (w / 3) ((w % 3 + k) % 3) = clauseVar φ i r).card ≤ 2 := by
    intro k
    have hinj : ((Finset.range (3 * φ.length)).filter fun w =>
        w / 3 ≠ i ∧ clauseVar φ (w / 3) ((w % 3 + k) % 3) = clauseVar φ i r).card ≤
        ((Finset.range (3 * φ.length)).filter fun u =>
          u / 3 ≠ i ∧ clauseVar φ (u / 3) (u % 3) = clauseVar φ i r).card := by
      refine Finset.card_le_card_of_injOn (fun w => 3 * (w / 3) + (w % 3 + k) % 3) ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hw ⊢
        have hdiv : (3 * (w / 3) + (w % 3 + k) % 3) / 3 = w / 3 := by omega
        have hmod : (3 * (w / 3) + (w % 3 + k) % 3) % 3 = (w % 3 + k) % 3 := by omega
        rw [hdiv, hmod]
        exact ⟨by omega, hw.2.1, hw.2.2⟩
      · intro w₁ _ w₂ _ hEq
        dsimp only at hEq
        omega
    exact hinj.trans (count_clauseVar_ne_clause_le_two hs hi hr)
  have hA1 : A1.card ≤ 2 := hshift 1
  have hA2 : A2.card ≤ 2 := hshift 2
  have hB1 : B1.card ≤ 2 := count_clauseVar_ne_clause_le_two hs hi (Nat.mod_lt _ (by decide))
  have hB2 : B2.card ≤ 2 := count_clauseVar_ne_clause_le_two hs hi (Nat.mod_lt _ (by decide))
  calc ((Finset.range (3 * φ.length)).filter fun w => conflictBool φ v w = true).card
      ≤ (A1 ∪ A2 ∪ B1 ∪ B2).card := Finset.card_le_card hsub
    _ ≤ (A1 ∪ A2 ∪ B1).card + B2.card := Finset.card_union_le _ _
    _ ≤ (A1 ∪ A2).card + B1.card + B2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ A1.card + A2.card + B1.card + B2.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ 8 := by omega

/-! ### Well-formedness and 8-regularity -/

private theorem mcisYes8_mem : mcisYes8 ∈ RegularMCIS 8 := by
  unfold mcisYes8
  refine ⟨⟨?_, mcisEdgesOfAdj_nodup 9 (fun x y => decide (x ≠ y)), ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he; obtain ⟨h1, h2, hlt, _⟩ := mem_mcisEdgesOfAdj.1 he; exact ⟨h1, h2, Nat.ne_of_lt hlt⟩
  · intro c hc; rw [List.mem_singleton.1 hc]; decide
  · intro c hc v hv; rw [List.mem_singleton.1 hc] at hv; simpa using hv
  · intro c hc; rw [List.mem_singleton.1 hc]; exact List.nodup_range
  · simp
  · intro v hv; exact ⟨List.range 9, by simp, List.mem_range.2 hv⟩
  · rw [MCISInstance.isRegular_iff]
    intro v inst
    have hfilt : (Finset.univ.filter
        (({ numVerts := 9, edges := mcisEdgesOfAdj 9 (fun x y => decide (x ≠ y)),
            classes := [List.range 9] } : MCISInstance).toSimpleGraph.Adj v)) =
        Finset.univ.erase v := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      rw [toSimpleGraph_adj_of_mcisEdgesOfAdj
        (fun x y => by by_cases h : x = y <;> simp [h, Ne.symm]) (fun x => by simp)]
      simp [Fin.ext_iff, ne_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    rfl
  · refine ⟨fun _ => ⟨0, by decide⟩, fun i => by fin_cases i; simp,
      fun i j hne => by fin_cases i; fin_cases j; exact absurd rfl hne⟩

private theorem mcisNo8_not_mem : mcisNo8 ∉ RegularMCIS 8 := by
  unfold mcisNo8
  rintro ⟨_, _, pick, hpick, hind⟩
  have h0 : (pick ⟨0, by decide⟩).val = 0 := by simpa using hpick ⟨0, by decide⟩
  have h1 : (pick ⟨1, by decide⟩).val ≠ 0 := by
    have hp := hpick ⟨1, by decide⟩
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.mem_map, List.mem_range] at hp
    obtain ⟨k, _, hk⟩ := hp; omega
  have hadj : (MCISInstance.mk 9 (mcisEdgesOfAdj 9 (fun x y => decide (x ≠ y)))
      [[0], (List.range 8).map (· + 1)]).toSimpleGraph.Adj
      (pick ⟨0, by decide⟩) (pick ⟨1, by decide⟩) := by
    rw [toSimpleGraph_adj_of_mcisEdgesOfAdj
      (fun x y => by by_cases h : x = y <;> simp [h, Ne.symm]) (fun x => by simp)]
    rw [h0]; exact decide_eq_true (Ne.symm h1)
  exact hind ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) hadj

private theorem mcisClasses_getElem_lt {m k : ℕ} (hk : k < (mcisClasses m).length) (h1 : k < m) :
    (mcisClasses m)[k]'hk = [3 * k, 3 * k + 1, 3 * k + 2] := by
  simp only [mcisClasses]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp

private theorem mcisClasses_getElem_mid {m k : ℕ} (hk : k < (mcisClasses m).length)
    (h1 : ¬k < m) (h2 : k < 2 * m) :
    (mcisClasses m)[k]'hk =
      [3 * m + 3 * (k - m), 3 * m + 3 * (k - m) + 1, 3 * m + 3 * (k - m) + 2] := by
  simp only [mcisClasses]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]; simp

private theorem mcisClasses_getElem_hi {m k : ℕ} (hk : k < (mcisClasses m).length)
    (h2 : ¬k < 2 * m) :
    (mcisClasses m)[k]'hk = (List.range 9).map fun t => 6 * m + 9 * (k - 2 * m) + t := by
  simp only [mcisClasses]
  rw [List.getElem_append_right (by simp; omega)]; simp [show m + m = 2 * m by omega]

private theorem mcisReduce_wellFormed_of_pos {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) (hm : 0 < φ.length) :
    (mcisReduce φ).WellFormed := by
  have hm0 : φ.length ≠ 0 := Nat.ne_of_gt hm
  have hred : mcisReduce φ =
      ⟨222 * φ.length, mcisEdgesOfAdj (222 * φ.length) (mcisAdjBool φ),
        mcisClasses φ.length⟩ := by simp [mcisReduce, hs, hm0]
  rw [hred]
  set m := φ.length
  refine ⟨?_, mcisEdgesOfAdj_nodup (222 * m) (mcisAdjBool φ), ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨h1, h2, hlt, _⟩ := mem_mcisEdgesOfAdj.1 he; exact ⟨h1, h2, Nat.ne_of_lt hlt⟩
  · intro c hc
    simp only [mcisClasses, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    · simp
    · simp
    · intro hnil; have := congrArg List.length hnil; simp at this
  · intro c hc v hv
    dsimp only
    simp only [mcisClasses, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨q, hq, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega
    · simp only [List.mem_map, List.mem_range] at hv; obtain ⟨a, ha, rfl⟩ := hv; omega
  · intro c hc
    simp only [mcisClasses, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    · simp [List.nodup_cons]
    · simp [List.nodup_cons]
    · exact List.nodup_range.map fun a b h => by omega
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab v hva hvb
    have hget : ∀ (k : ℕ) (hk : k < (mcisClasses m).length),
        (k < m ∧ ∀ w ∈ (mcisClasses m)[k]'hk, w / 3 = k ∧ w < 3 * m) ∨
        (m ≤ k ∧ k < 2 * m ∧ ∀ w ∈ (mcisClasses m)[k]'hk,
          3 * m ≤ w ∧ w < 6 * m ∧ (w - 3 * m) / 3 = k - m) ∨
        (2 * m ≤ k ∧ ∀ w ∈ (mcisClasses m)[k]'hk,
          6 * m ≤ w ∧ (w - 6 * m) / 9 = k - 2 * m) := by
      intro k hk
      by_cases h1 : k < m
      · left; refine ⟨h1, fun w hw => ?_⟩
        rw [mcisClasses_getElem_lt hk h1] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega
      · by_cases h2 : k < 2 * m
        · right; left; refine ⟨by omega, h2, fun w hw => ?_⟩
          rw [mcisClasses_getElem_mid hk h1 h2] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega
        · right; right; refine ⟨by omega, fun w hw => ?_⟩
          rw [mcisClasses_getElem_hi hk h2, List.mem_map] at hw
          obtain ⟨t, ht, rfl⟩ := hw; rw [List.mem_range] at ht; omega
    rcases hget a ha with ⟨ha1, hwa⟩ | ⟨ha1, ha2, hwa⟩ | ⟨ha1, hwa⟩ <;>
    rcases hget b hb with ⟨hb1, hwb⟩ | ⟨hb1, hb2, hwb⟩ | ⟨hb1, hwb⟩ <;>
    · have := hwa v hva; have := hwb v hvb; omega
  · intro v hv
    dsimp only at hv ⊢
    by_cases h1 : v < 3 * m
    · refine ⟨[3 * (v / 3), 3 * (v / 3) + 1, 3 * (v / 3) + 2],
        by simp only [mcisClasses, List.mem_append, List.mem_map, List.mem_range]
           exact Or.inl (Or.inl ⟨v / 3, by omega, rfl⟩),
        by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega⟩
    · by_cases h2 : v < 6 * m
      · set u := v - 3 * m
        refine ⟨[3 * m + 3 * (u / 3), 3 * m + 3 * (u / 3) + 1, 3 * m + 3 * (u / 3) + 2],
          by simp only [mcisClasses, List.mem_append, List.mem_map, List.mem_range]
             exact Or.inl (Or.inr ⟨u / 3, by omega, rfl⟩),
          by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega⟩
      · refine ⟨(List.range 9).map fun t => 6 * m + 9 * ((v - 6 * m) / 9) + t,
          by simp only [mcisClasses, List.mem_append, List.mem_map, List.mem_range]
             exact Or.inr ⟨(v - 6 * m) / 9, by omega, rfl⟩,
          by simp only [List.mem_map, List.mem_range]; exact ⟨(v - 6 * m) % 9, by omega, by omega⟩⟩

private theorem mcisReduce_isRegular_of_pos {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) (hm : 0 < φ.length) :
    (mcisReduce φ).IsRegular 8 := by
  have hm0 : φ.length ≠ 0 := Nat.ne_of_gt hm
  have hred : mcisReduce φ =
      ⟨222 * φ.length, mcisEdgesOfAdj (222 * φ.length) (mcisAdjBool φ),
        mcisClasses φ.length⟩ := by simp [mcisReduce, hs, hm0]
  rw [hred, MCISInstance.isRegular_iff]
  set m := φ.length
  set N₀ := 3 * m
  set N₁ := 6 * m
  intro x inst
  have hcard_eq : (Finset.univ.filter
      (({ numVerts := 222 * m, edges := mcisEdgesOfAdj (222 * m) (mcisAdjBool φ),
          classes := mcisClasses m } : MCISInstance).toSimpleGraph.Adj x)).card =
      ((Finset.range (222 * m)).filter fun y => mcisAdjBool φ x.val y = true).card := by
    refine Finset.card_bij (fun (y : Fin (222 * m)) _ => y.val) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [toSimpleGraph_adj_of_mcisEdgesOfAdj (mcisAdjBool_symm φ) (mcisAdjBool_irrefl φ)] at hy
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 y.isLt, hy⟩
    · intro y₁ _ y₂ _ hEq; exact Fin.ext hEq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy
      refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [toSimpleGraph_adj_of_mcisEdgesOfAdj (mcisAdjBool_symm φ) (mcisAdjBool_irrefl φ)]
      exact hy.2
  rw [hcard_eq]
  have hdeg0_card : ∀ u < N₀,
      ((Finset.range N₀).filter fun y => conflictBool φ u y = true).card = deg0 φ u := by
    intro u _
    unfold deg0
    rw [List.countP_eq_length_filter]
    have hnd := (List.nodup_range (n := N₀)).filter (conflictBool φ u)
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext y; simp
  by_cases hx0 : x.val < N₀
  · have hd8 : deg0 φ x.val ≤ 8 := deg0_le_eight hs hx0
    set S₁ := (Finset.range N₀).filter fun y => conflictBool φ x.val y = true
    set S₂ := (Finset.range (8 - deg0 φ x.val)).image fun t => N₁ + 9 * (8 * x.val + t)
    have hEq : ((Finset.range (222 * m)).filter fun y => mcisAdjBool φ x.val y = true) =
        S₁ ∪ S₂ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, S₁, S₂, Finset.mem_image]
      constructor
      · rintro ⟨hy, hadj⟩
        by_cases hy0 : y < N₀
        · left; rw [mcisAdjBool_c1_c1 hx0 hy0] at hadj; exact ⟨hy0, hadj⟩
        · by_cases hy1 : y < N₁
          · rw [mcisAdjBool_c1_c2 hx0 (by omega) hy1] at hadj; cases hadj
          · right
            rw [mcisAdjBool_c1_g hx0 (by omega)] at hadj
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
            exact ⟨((y - N₁) / 9) % 8, by omega, by omega⟩
      · rintro (⟨hy0, hc⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨by omega, (mcisAdjBool_c1_c1 hx0 hy0).trans hc⟩
        · refine ⟨by omega, ?_⟩
          rw [mcisAdjBool_c1_g hx0 (by omega)]
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [hEq, Finset.card_union_of_disjoint]
    · rw [hdeg0_card x.val hx0, Finset.card_image_of_injective _ (fun a b h => by omega),
        Finset.card_range]
      omega
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hy1 hy2
      obtain ⟨t, _, rfl⟩ := hy2; omega
  · by_cases hx1 : x.val < N₁
    · set v := x.val - N₀
      have hv0 : v < N₀ := by omega
      have hd8 : deg0 φ v ≤ 8 := deg0_le_eight hs hv0
      set S₁ := ((Finset.range N₀).filter fun w => conflictBool φ v w = true).image (· + N₀)
      set S₂ := (Finset.range (8 - deg0 φ v)).image fun t => N₁ + 9 * (8 * v + t) + 1
      have hEq : ((Finset.range (222 * m)).filter fun y => mcisAdjBool φ x.val y = true) =
          S₁ ∪ S₂ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, S₁, S₂, Finset.mem_image]
        constructor
        · rintro ⟨hy, hadj⟩
          by_cases hy0 : y < N₀
          · rw [mcisAdjBool_c2_c1 (by omega) hx1 hy0] at hadj; cases hadj
          · by_cases hy1 : y < N₁
            · left
              rw [mcisAdjBool_c2_c2 (by omega) hx1 (by omega) hy1] at hadj
              exact ⟨y - N₀, ⟨by omega, hadj⟩, by omega⟩
            · right
              rw [mcisAdjBool_c2_g (by omega) hx1 (by omega)] at hadj
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
              have hv_eq : x.val - 3 * φ.length = v := rfl
              rw [hv_eq] at hadj
              exact ⟨((y - N₁) / 9) % 8, by omega, by omega⟩
        · rintro (⟨w, ⟨hw, hc⟩, rfl⟩ | ⟨t, ht, rfl⟩)
          · refine ⟨by omega, ?_⟩
            rw [mcisAdjBool_c2_c2 (by omega) hx1 (by omega) (by omega)]
            have hw' : w + N₀ - 3 * φ.length = w := by omega
            have hv' : x.val - 3 * φ.length = v := rfl
            rw [hw', hv']; exact hc
          · refine ⟨by omega, ?_⟩
            rw [mcisAdjBool_c2_g (by omega) hx1 (by omega)]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            have hv' : x.val - 3 * φ.length = v := rfl
            rw [hv']; omega
      rw [hEq, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (fun a b h => by omega), hdeg0_card v hv0,
          Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
        omega
      · rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy1 hy2
        obtain ⟨w, ⟨hw, _⟩, rfl⟩ := hy1
        obtain ⟨t, _, hEq'⟩ := hy2; omega
    · have hxge1 : N₁ ≤ x.val := Nat.le_of_not_lt hx1
      set q := (x.val - N₁) / 9
      set a := (x.val - N₁) % 9
      set v := q / 8
      set t := q % 8
      have hq_lt : q < 24 * m := by have hxlt : x.val < 222 * m := x.isLt; omega
      have ha_lt : a < 9 := Nat.mod_lt _ (by decide)
      have hv_lt : v < N₀ := by omega
      have ht_lt : t < 8 := Nat.mod_lt _ (by decide)
      by_cases hpad : t + deg0 φ v < 8
      · by_cases ha0 : a = 0
        · set S := insert v (((Finset.range 9).erase 0 |>.erase 1).image fun b => N₁ + 9 * q + b)
          have hEq : ((Finset.range (222 * m)).filter fun y => mcisAdjBool φ x.val y = true) =
              S := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_range, S, Finset.mem_insert, Finset.mem_image,
              Finset.mem_erase]
            constructor
            · rintro ⟨hy, hadj⟩
              by_cases hy0 : y < N₀
              · left
                rw [mcisAdjBool_g_c1 hxge1 hy0] at hadj
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
                exact hadj.1.1.symm
              · by_cases hy1 : y < N₁
                · rw [mcisAdjBool_g_c2 hxge1 (by omega) hy1] at hadj
                  simp [show (x.val - 6 * φ.length) % 9 = 0 from ha0] at hadj
                · right
                  rw [mcisAdjBool_g_g hxge1 (by omega)] at hadj
                  have ha0' : (x.val - 6 * φ.length) % 9 = 0 := ha0
                  have hpad' : ((x.val - 6 * φ.length) / 9) % 8 +
                      deg0 φ (((x.val - 6 * φ.length) / 9) / 8) < 8 := hpad
                  dsimp only at hadj
                  rw [ha0'] at hadj
                  simp only [hpad', decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
                    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_true_eq,
                    decide_eq_false_iff_not] at hadj
                  refine ⟨(y - N₁) % 9, ⟨hadj.2.1, Ne.symm hadj.1.2, Nat.mod_lt _ (by decide)⟩,
                    by omega⟩
            · rintro (rfl | ⟨b, ⟨hb1, hb0, hb9⟩, rfl⟩)
              · refine ⟨by omega, ?_⟩
                rw [mcisAdjBool_g_c1 hxge1 hv_lt]
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨rfl, ha0⟩, hpad⟩
              · refine ⟨by omega, ?_⟩
                rw [mcisAdjBool_g_g hxge1 (by omega)]
                dsimp only
                have hdiv : (N₁ + 9 * q + b - N₁) / 9 = q := by omega
                have hmod : (N₁ + 9 * q + b - N₁) % 9 = b := by omega
                change decide (q = (N₁ + 9 * q + b - N₁) / 9) &&
                    decide (a ≠ (N₁ + 9 * q + b - N₁) % 9) &&
                    !(decide (t + deg0 φ v < 8) &&
                      ((decide (a = 0) && decide ((N₁ + 9 * q + b - N₁) % 9 = 1)) ||
                        (decide (a = 1) && decide ((N₁ + 9 * q + b - N₁) % 9 = 0)))) = true
                rw [hdiv, hmod, ha0]
                simp [hb1, Ne.symm hb0]
          rw [hEq, Finset.card_insert_of_notMem]
          · rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => by omega),
              Finset.card_erase_of_mem (by decide), Finset.card_erase_of_mem (by decide),
              Finset.card_range]
          · simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range]
            rintro ⟨b, _, hEq'⟩; omega
        · by_cases ha1 : a = 1
          · set S := insert (N₀ + v)
              (((Finset.range 9).erase 0 |>.erase 1).image fun b => N₁ + 9 * q + b)
            have hEq : ((Finset.range (222 * m)).filter fun y => mcisAdjBool φ x.val y = true) =
                S := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_range, S, Finset.mem_insert,
                Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨hy, hadj⟩
                by_cases hy0 : y < N₀
                · rw [mcisAdjBool_g_c1 hxge1 hy0] at hadj
                  simp [show (x.val - 6 * φ.length) % 9 = 1 from ha1] at hadj
                · by_cases hy1 : y < N₁
                  · left
                    rw [mcisAdjBool_g_c2 hxge1 (by omega) hy1] at hadj
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj; omega
                  · right
                    rw [mcisAdjBool_g_g hxge1 (by omega)] at hadj
                    have ha1' : (x.val - 6 * φ.length) % 9 = 1 := ha1
                    have hpad' : ((x.val - 6 * φ.length) / 9) % 8 +
                        deg0 φ (((x.val - 6 * φ.length) / 9) / 8) < 8 := hpad
                    dsimp only at hadj
                    rw [ha1'] at hadj
                    simp only [hpad', decide_true, Bool.true_and, Bool.and_eq_true,
                      Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                      decide_eq_true_eq, decide_eq_false_iff_not] at hadj
                    refine ⟨(y - N₁) % 9, ⟨Ne.symm hadj.1.2, hadj.2.2, Nat.mod_lt _ (by decide)⟩,
                      by omega⟩
              · rintro (rfl | ⟨b, ⟨hb1, hb0, hb9⟩, rfl⟩)
                · refine ⟨by omega, ?_⟩
                  rw [mcisAdjBool_g_c2 hxge1 (by omega) (by omega)]
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  have hsub : N₀ + v - 3 * φ.length = v := by omega
                  rw [hsub]
                  exact ⟨⟨rfl, ha1⟩, hpad⟩
                · refine ⟨by omega, ?_⟩
                  rw [mcisAdjBool_g_g hxge1 (by omega)]
                  dsimp only
                  have hdiv : (N₁ + 9 * q + b - N₁) / 9 = q := by omega
                  have hmod : (N₁ + 9 * q + b - N₁) % 9 = b := by omega
                  change decide (q = (N₁ + 9 * q + b - N₁) / 9) &&
                      decide (a ≠ (N₁ + 9 * q + b - N₁) % 9) &&
                      !(decide (t + deg0 φ v < 8) &&
                        ((decide (a = 0) && decide ((N₁ + 9 * q + b - N₁) % 9 = 1)) ||
                          (decide (a = 1) && decide ((N₁ + 9 * q + b - N₁) % 9 = 0)))) = true
                  rw [hdiv, hmod, ha1]
                  simp [hb0, Ne.symm hb1]
            rw [hEq, Finset.card_insert_of_notMem]
            · rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => by omega),
                Finset.card_erase_of_mem (by decide), Finset.card_erase_of_mem (by decide),
                Finset.card_range]
            · simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range]
              rintro ⟨b, _, hEq'⟩; omega
          · set S := ((Finset.range 9).erase a).image fun b => N₁ + 9 * q + b
            have hEq : ((Finset.range (222 * m)).filter fun y => mcisAdjBool φ x.val y = true) =
                S := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_range, S, Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨hy, hadj⟩
                by_cases hy0 : y < N₀
                · rw [mcisAdjBool_g_c1 hxge1 hy0] at hadj
                  simp [show (x.val - 6 * φ.length) % 9 ≠ 0 from ha0] at hadj
                · by_cases hy1 : y < N₁
                  · rw [mcisAdjBool_g_c2 hxge1 (by omega) hy1] at hadj
                    simp [show (x.val - 6 * φ.length) % 9 ≠ 1 from ha1] at hadj
                  · rw [mcisAdjBool_g_g hxge1 (by omega)] at hadj
                    dsimp only at hadj
                    have ha0' : (x.val - 6 * φ.length) % 9 ≠ 0 := ha0
                    have ha1' : (x.val - 6 * φ.length) % 9 ≠ 1 := ha1
                    simp only [ha0', ha1', decide_false, Bool.false_and, Bool.or_self,
                      Bool.and_false, Bool.not_false, Bool.and_true, Bool.and_eq_true,
                      decide_eq_true_eq] at hadj
                    exact ⟨(y - N₁) % 9, ⟨Ne.symm hadj.2, Nat.mod_lt _ (by decide)⟩, by omega⟩
              · rintro ⟨b, ⟨hba, hb9⟩, rfl⟩
                refine ⟨by omega, ?_⟩
                rw [mcisAdjBool_g_g hxge1 (by omega)]
                dsimp only
                have hdiv : (N₁ + 9 * q + b - N₁) / 9 = q := by omega
                have hmod : (N₁ + 9 * q + b - N₁) % 9 = b := by omega
                change decide (q = (N₁ + 9 * q + b - N₁) / 9) &&
                    decide (a ≠ (N₁ + 9 * q + b - N₁) % 9) &&
                    !(decide (t + deg0 φ v < 8) &&
                      ((decide (a = 0) && decide ((N₁ + 9 * q + b - N₁) % 9 = 1)) ||
                        (decide (a = 1) && decide ((N₁ + 9 * q + b - N₁) % 9 = 0)))) = true
                rw [hdiv, hmod]
                simp [ha0, ha1, Ne.symm hba]
            rw [hEq, Finset.card_image_of_injective _ (fun b₁ b₂ h => by omega),
              Finset.card_erase_of_mem (Finset.mem_range.2 ha_lt), Finset.card_range]
      · set S := ((Finset.range 9).erase a).image fun b => N₁ + 9 * q + b
        have hEq : ((Finset.range (222 * m)).filter fun y => mcisAdjBool φ x.val y = true) =
            S := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_range, S, Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨hy, hadj⟩
            by_cases hy0 : y < N₀
            · rw [mcisAdjBool_g_c1 hxge1 hy0] at hadj
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
              rw [← hadj.1.1] at hadj; exact absurd hadj.2 hpad
            · by_cases hy1 : y < N₁
              · rw [mcisAdjBool_g_c2 hxge1 (by omega) hy1] at hadj
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
                rw [← hadj.1.1] at hadj; exact absurd hadj.2 hpad
              · rw [mcisAdjBool_g_g hxge1 (by omega)] at hadj
                dsimp only at hadj
                have hpad' : ¬(((x.val - 6 * φ.length) / 9) % 8 +
                    deg0 φ (((x.val - 6 * φ.length) / 9) / 8) < 8) := hpad
                simp only [hpad', decide_false, Bool.false_and, Bool.not_false, Bool.and_true,
                  Bool.and_eq_true, decide_eq_true_eq] at hadj
                exact ⟨(y - N₁) % 9, ⟨Ne.symm hadj.2, Nat.mod_lt _ (by decide)⟩, by omega⟩
          · rintro ⟨b, ⟨hba, hb9⟩, rfl⟩
            refine ⟨by omega, ?_⟩
            rw [mcisAdjBool_g_g hxge1 (by omega)]
            dsimp only
            have hdiv : (N₁ + 9 * q + b - N₁) / 9 = q := by omega
            have hmod : (N₁ + 9 * q + b - N₁) % 9 = b := by omega
            change decide (q = (N₁ + 9 * q + b - N₁) / 9) &&
                decide (a ≠ (N₁ + 9 * q + b - N₁) % 9) &&
                !(decide (t + deg0 φ v < 8) &&
                  ((decide (a = 0) && decide ((N₁ + 9 * q + b - N₁) % 9 = 1)) ||
                    (decide (a = 1) && decide ((N₁ + 9 * q + b - N₁) % 9 = 0)))) = true
            rw [hdiv, hmod]
            simp [hpad, Ne.symm hba]
        rw [hEq, Finset.card_image_of_injective _ (fun b₁ b₂ h => by omega),
          Finset.card_erase_of_mem (Finset.mem_range.2 ha_lt), Finset.card_range]

/-! ### Correctness of `mcisReduce` -/

private theorem clauseVar_eq_getElem {φ : CNF ℕ}
    (hlen : ∀ c ∈ φ, c.length = 3) {i r : ℕ} (hi : i < φ.length) (hr : r < 3) :
    clauseVar φ i r = (φ[i][r]'(by have := hlen φ[i] (List.getElem_mem hi); omega)).1 := by
  have hc3 : φ[i].length = 3 := hlen φ[i] (List.getElem_mem hi)
  have h1 : φ.getD i [] = φ[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have h2 : φ[i].getD r (0, true) = φ[i][r]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  simp only [clauseVar, h1, h2]

/-- Exact correctness of `mcisReduce`: `φ ∈ PositiveOneInExactThreeSATThree` iff
`mcisReduce φ ∈ RegularMCIS 8`. -/
theorem mcisReduce_mem_iff (φ : CNF ℕ) :
    φ ∈ PositiveOneInExactThreeSATThree ↔ mcisReduce φ ∈ RegularMCIS 8 := by
  rw [PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  by_cases hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · simp only [hs, true_and]
    rcases Nat.eq_zero_or_pos φ.length with hm0 | hm
    · have hnil : φ = [] := List.eq_nil_of_length_eq_zero hm0
      subst hnil
      simp only [mcisReduce, hs, List.length_nil, decide_true, ↓reduceIte]
      exact ⟨fun _ => mcisYes8_mem, fun _ => ⟨fun _ => false, rfl⟩⟩
    · have hmne : φ.length ≠ 0 := Nat.ne_of_gt hm
      have hwf := mcisReduce_wellFormed_of_pos hs hm
      have hreg := mcisReduce_isRegular_of_pos hs hm
      rw [mem_RegularMCIS_iff]
      simp only [hwf, hreg, true_and]
      have hred : mcisReduce φ =
          ⟨222 * φ.length, mcisEdgesOfAdj (222 * φ.length) (mcisAdjBool φ),
            mcisClasses φ.length⟩ := by simp [mcisReduce, hs, hmne]
      rw [hred, MCISInstance.hasMCIS_iff]
      obtain ⟨hclauses, hposLit, _⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).1 hs
      have hpos_all := (OneSAT.positiveCheck_iff φ).1 hposLit
      set m := φ.length
      have hlenC : (mcisClasses m).length = 26 * m := by simp [mcisClasses]; omega
      constructor
      · rintro ⟨σ, hσ⟩
        have hclause_one : ∀ i : Fin m,
            ∃ r : Fin 3, σ (clauseVar φ i.val r.val) = true ∧
              ∀ s : Fin 3, σ (clauseVar φ i.val s.val) = true → s = r := by
          intro i
          have hc_eval : φ[i.val].evalOne σ = true :=
            (List.all_eq_true.1 hσ) φ[i.val] (List.getElem_mem i.isLt)
          have hc3 : φ[i.val].length = 3 := (hclauses φ[i.val] (List.getElem_mem i.isLt)).1
          rcases hlist : φ[i.val] with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
          · simp [hlist] at hc3
          · simp [hlist] at hc3
          · simp [hlist] at hc3
          · have hp0 : l0.2 = true := hpos_all _ (List.getElem_mem i.isLt) l0 (by simp [hlist])
            have hp1 : l1.2 = true := hpos_all _ (List.getElem_mem i.isLt) l1 (by simp [hlist])
            have hp2 : l2.2 = true := hpos_all _ (List.getElem_mem i.isLt) l2 (by simp [hlist])
            have hcv0 : clauseVar φ i.val 0 = l0.1 := by
              rw [clauseVar_eq_getElem (fun c hc => (hclauses c hc).1) i.isLt (by decide)]
              simp [hlist]
            have hcv1 : clauseVar φ i.val 1 = l1.1 := by
              rw [clauseVar_eq_getElem (fun c hc => (hclauses c hc).1) i.isLt (by decide)]
              simp [hlist]
            have hcv2 : clauseVar φ i.val 2 = l2.1 := by
              rw [clauseVar_eq_getElem (fun c hc => (hclauses c hc).1) i.isLt (by decide)]
              simp [hlist]
            simp only [Clause.evalOne, hlist, List.countP_cons, List.countP_nil,
              Literal.eval, hp0, hp1, hp2, beq_true, beq_iff_eq] at hc_eval
            cases h0 : σ l0.1 <;> cases h1 : σ l1.1 <;> cases h2 : σ l2.1 <;>
              simp [h0, h1, h2] at hc_eval
            · exact ⟨⟨2, by decide⟩, by rw [hcv2]; exact h2,
                fun s hs => by fin_cases s <;> simp [hcv0, hcv1, hcv2, h0, h1] at hs ⊢⟩
            · exact ⟨⟨1, by decide⟩, by rw [hcv1]; exact h1,
                fun s hs => by fin_cases s <;> simp [hcv0, hcv1, hcv2, h0, h2] at hs ⊢⟩
            · exact ⟨⟨0, by decide⟩, by rw [hcv0]; exact h0,
                fun s hs => by fin_cases s <;> simp [hcv0, hcv1, hcv2, h1, h2] at hs ⊢⟩
          · simp [hlist] at hc3
        choose rOf hr_true hr_uniq using hclause_one
        let pick : Fin (mcisClasses m).length → Fin (222 * m) := fun k =>
          if h1 : k.val < m then
            ⟨3 * k.val + (rOf ⟨k.val, h1⟩).val, by have := (rOf ⟨k.val, h1⟩).isLt; omega⟩
          else if h2 : k.val < 2 * m then
            ⟨3 * m + 3 * (k.val - m) + (rOf ⟨k.val - m, by omega⟩).val,
              by have := (rOf ⟨k.val - m, by omega⟩).isLt; omega⟩
          else
            ⟨6 * m + 9 * (k.val - 2 * m) + 2, by have := k.isLt; omega⟩
        refine ⟨pick, ?_, ?_⟩
        · intro k
          dsimp only [pick]
          split_ifs with h1 h2
          · rw [mcisClasses_getElem_lt k.isLt h1]; have hr := (rOf ⟨k.val, h1⟩).isLt
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          · rw [mcisClasses_getElem_mid k.isLt h1 h2]; have hr := (rOf ⟨k.val - m, by omega⟩).isLt
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          · rw [mcisClasses_getElem_hi k.isLt h2, List.mem_map]; exact ⟨2, by simp, rfl⟩
        · intro k₁ k₂ hne hadj
          rw [toSimpleGraph_adj_of_mcisEdgesOfAdj (mcisAdjBool_symm φ)
            (mcisAdjBool_irrefl φ)] at hadj
          have hno_conf : ∀ (i j : Fin m), i ≠ j →
              conflictBool φ (3 * i.val + (rOf i).val) (3 * j.val + (rOf j).val) = false := by
            intro i j hij
            have hri := (rOf i).isLt; have hrj := (rOf j).isLt
            have hdiv_i : (3 * i.val + (rOf i).val) / 3 = i.val := by omega
            have hmod_i : (3 * i.val + (rOf i).val) % 3 = (rOf i).val := by omega
            have hdiv_j : (3 * j.val + (rOf j).val) / 3 = j.val := by omega
            have hmod_j : (3 * j.val + (rOf j).val) % 3 = (rOf j).val := by omega
            simp only [conflictBool, hdiv_i, hmod_i, hdiv_j, hmod_j, Bool.and_eq_false_iff,
              Bool.or_eq_false_iff, decide_eq_false_iff_not]
            right
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · intro hEq
              have hsEq := hr_uniq j ⟨((rOf j).val + 1) % 3, Nat.mod_lt _ (by decide)⟩
                (hEq ▸ hr_true i)
              have hval : ((rOf j).val + 1) % 3 = (rOf j).val := congrArg Fin.val hsEq; omega
            · intro hEq
              have hsEq := hr_uniq j ⟨((rOf j).val + 2) % 3, Nat.mod_lt _ (by decide)⟩
                (hEq ▸ hr_true i)
              have hval : ((rOf j).val + 2) % 3 = (rOf j).val := congrArg Fin.val hsEq; omega
            · intro hEq
              have hsEq := hr_uniq i ⟨((rOf i).val + 1) % 3, Nat.mod_lt _ (by decide)⟩
                (hEq ▸ hr_true j)
              have hval : ((rOf i).val + 1) % 3 = (rOf i).val := congrArg Fin.val hsEq; omega
            · intro hEq
              have hsEq := hr_uniq i ⟨((rOf i).val + 2) % 3, Nat.mod_lt _ (by decide)⟩
                (hEq ▸ hr_true j)
              have hval : ((rOf i).val + 2) % 3 = (rOf i).val := congrArg Fin.val hsEq; omega
          have hpick_val : ∀ k : Fin (mcisClasses m).length,
              (∃ h1 : k.val < m, (pick k).val = 3 * k.val + (rOf ⟨k.val, h1⟩).val ∧
                  (pick k).val < 3 * m) ∨
              (∃ (h1 : m ≤ k.val) (h2 : k.val < 2 * m),
                  (pick k).val = 3 * m + 3 * (k.val - m) + (rOf ⟨k.val - m, by omega⟩).val ∧
                  3 * m ≤ (pick k).val ∧ (pick k).val < 6 * m) ∨
              (2 * m ≤ k.val ∧ (pick k).val = 6 * m + 9 * (k.val - 2 * m) + 2 ∧
                  6 * m ≤ (pick k).val) := by
            intro k
            by_cases h1 : k.val < m
            · left; have hp : (pick k).val = 3 * k.val + (rOf ⟨k.val, h1⟩).val := by simp [pick, h1]
              have := (rOf ⟨k.val, h1⟩).isLt; exact ⟨h1, hp, by omega⟩
            · by_cases h2 : k.val < 2 * m
              · right; left
                have hp : (pick k).val =
                    3 * m + 3 * (k.val - m) + (rOf ⟨k.val - m, by omega⟩).val := by
                  simp [pick, h1, h2]
                have := (rOf ⟨k.val - m, by omega⟩).isLt
                exact ⟨by omega, h2, hp, by omega, by omega⟩
              · right; right
                have hp : (pick k).val = 6 * m + 9 * (k.val - 2 * m) + 2 := by simp [pick, h1, h2]
                exact ⟨by omega, hp, by omega⟩
          rcases hpick_val k₁ with
            ⟨h1a, hp1, hlt1⟩ | ⟨h1m, h1b, hp1, hge1, hlt1⟩ | ⟨h1g, hp1, hge1⟩ <;>
          rcases hpick_val k₂ with
            ⟨h2a, hp2, hlt2⟩ | ⟨h2m, h2b, hp2, hge2, hlt2⟩ | ⟨h2g, hp2, hge2⟩
          · have hne1 : (⟨k₁.val, h1a⟩ : Fin m) ≠ ⟨k₂.val, h2a⟩ :=
              fun h => hne (Fin.ext (congrArg (Fin.val (n := m)) h))
            rw [mcisAdjBool_c1_c1 hlt1 hlt2, hp1, hp2, hno_conf _ _ hne1] at hadj; cases hadj
          · rw [mcisAdjBool_c1_c2 hlt1 hge2 hlt2] at hadj; cases hadj
          · rw [mcisAdjBool_c1_g hlt1 hge2, hp2] at hadj
            simp [show (6 * m + 9 * (k₂.val - 2 * m) + 2 - 6 * φ.length) % 9 = 2 by omega] at hadj
          · rw [mcisAdjBool_c2_c1 hge1 hlt1 hlt2] at hadj; cases hadj
          · rw [mcisAdjBool_c2_c2 hge1 hlt1 hge2 hlt2, hp1, hp2] at hadj
            have hs1 : 3 * m + 3 * (k₁.val - m) + (rOf ⟨k₁.val - m, by omega⟩).val - 3 * φ.length =
                3 * (k₁.val - m) + (rOf ⟨k₁.val - m, by omega⟩).val := by omega
            have hs2 : 3 * m + 3 * (k₂.val - m) + (rOf ⟨k₂.val - m, by omega⟩).val - 3 * φ.length =
                3 * (k₂.val - m) + (rOf ⟨k₂.val - m, by omega⟩).val := by omega
            have hne2 : (⟨k₁.val - m, by omega⟩ : Fin m) ≠ ⟨k₂.val - m, by omega⟩ := fun h =>
              hne (Fin.ext (by have := congrArg (Fin.val (n := m)) h; dsimp at this; omega))
            rw [hs1, hs2, hno_conf _ _ hne2] at hadj; cases hadj
          · rw [mcisAdjBool_c2_g hge1 hlt1 hge2, hp2] at hadj
            simp [show (6 * m + 9 * (k₂.val - 2 * m) + 2 - 6 * φ.length) % 9 = 2 by omega] at hadj
          · rw [mcisAdjBool_g_c1 hge1 hlt2, hp1] at hadj
            simp [show (6 * m + 9 * (k₁.val - 2 * m) + 2 - 6 * φ.length) % 9 = 2 by omega] at hadj
          · rw [mcisAdjBool_g_c2 hge1 hge2 hlt2, hp1] at hadj
            simp [show (6 * m + 9 * (k₁.val - 2 * m) + 2 - 6 * φ.length) % 9 = 2 by omega] at hadj
          · rw [mcisAdjBool_g_g hge1 hge2, hp1, hp2] at hadj; dsimp only at hadj
            have hqne : k₁.val - 2 * m ≠ k₂.val - 2 * m := fun h => hne (Fin.ext (by omega))
            rw [show (6 * m + 9 * (k₁.val - 2 * m) + 2 - 6 * φ.length) / 9 = k₁.val - 2 * m
                by omega,
              show (6 * m + 9 * (k₂.val - 2 * m) + 2 - 6 * φ.length) / 9 = k₂.val - 2 * m
                by omega,
              decide_eq_false hqne] at hadj; simp at hadj
      · rintro ⟨pick, hpick, hind⟩
        have hp_copy1 : ∀ i : Fin m,
            (pick ⟨i.val, by change i.val < (mcisClasses m).length; omega⟩).val / 3 = i.val ∧
            (pick ⟨i.val, by change i.val < (mcisClasses m).length; omega⟩).val < 3 * m := by
          intro i
          have hmem := hpick ⟨i.val, by change i.val < (mcisClasses m).length; omega⟩
          rw [mcisClasses_getElem_lt (by omega) i.isLt] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
        let rOf : Fin m → Fin 3 := fun i =>
          ⟨(pick ⟨i.val, by change i.val < (mcisClasses m).length; omega⟩).val % 3,
            Nat.mod_lt _ (by decide)⟩
        classical
        let σ : ℕ → Bool := fun x => decide (∃ i : Fin m, clauseVar φ i.val (rOf i).val = x)
        refine ⟨σ, List.all_eq_true.2 fun c hc => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have hc3 : φ[i].length = 3 := (hclauses φ[i] (List.getElem_mem hi)).1
        have hnd : (φ[i].map Prod.fst).Nodup := (hclauses φ[i] (List.getElem_mem hi)).2
        have htr : ∀ r : Fin 3, σ (clauseVar φ i r.val) = true ↔ r = rOf ⟨i, hi⟩ := by
          intro r
          constructor
          · intro hσr
            simp only [σ, decide_eq_true_eq] at hσr
            obtain ⟨j, hj⟩ := hσr
            by_cases hji : j.val = i
            · have hjeq : j = ⟨i, hi⟩ := Fin.ext hji
              subst hjeq
              rw [clauseVar_eq_getElem (fun c hc => (hclauses c hc).1) hi (rOf ⟨i, hi⟩).isLt,
                clauseVar_eq_getElem (fun c hc => (hclauses c hc).1) hi r.isLt] at hj
              have hnd_inj := List.nodup_iff_injective_getElem.1 hnd
              have hfin : (⟨(rOf ⟨i, hi⟩).val, by simp [hc3]⟩ :
                  Fin (φ[i].map Prod.fst).length) =
                  ⟨r.val, by simp [hc3]⟩ := hnd_inj (by simpa using hj)
              exact Fin.ext (by simpa using (congrArg Fin.val hfin).symm)
            · by_cases hrr : r = rOf ⟨i, hi⟩
              · exact hrr
              · exfalso
                have hiC : i < (mcisClasses m).length := by omega
                have hjC : j.val < (mcisClasses m).length := by omega
                have hki_ne : (⟨i, hiC⟩ : Fin (mcisClasses m).length) ≠ ⟨j.val, hjC⟩ :=
                  fun h => hji (congrArg Fin.val h).symm
                have hnotadj := hind ⟨i, hiC⟩ ⟨j.val, hjC⟩ hki_ne
                rw [toSimpleGraph_adj_of_mcisEdgesOfAdj (mcisAdjBool_symm φ)
                  (mcisAdjBool_irrefl φ)] at hnotadj
                have hpi := hp_copy1 ⟨i, hi⟩
                have hpj := hp_copy1 j
                rw [mcisAdjBool_c1_c1 hpi.2 hpj.2] at hnotadj
                have hconf : conflictBool φ (pick ⟨i, hiC⟩).val (pick ⟨j.val, hjC⟩).val = true := by
                  simp only [conflictBool, hpi.1, hpj.1, Bool.and_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq]
                  refine ⟨Ne.symm hji, ?_⟩
                  have hr_lt := r.isLt; have hri_lt := (rOf ⟨i, hi⟩).isLt
                  have hr_ne : r.val ≠ (rOf ⟨i, hi⟩).val := fun h => hrr (Fin.ext h)
                  have hcases : r.val = ((rOf ⟨i, hi⟩).val + 1) % 3 ∨
                      r.val = ((rOf ⟨i, hi⟩).val + 2) % 3 := by omega
                  rcases hcases with h1 | h2
                  · exact Or.inl (Or.inr (by rw [← h1]; exact hj))
                  · exact Or.inr (by rw [← h2]; exact hj)
                exact hnotadj hconf
          · rintro rfl; simp only [σ, decide_eq_true_eq]; exact ⟨⟨i, hi⟩, rfl⟩
        rcases hlist : φ[i] with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
        · simp [hlist] at hc3
        · simp [hlist] at hc3
        · simp [hlist] at hc3
        · have hp0 : l0.2 = true := hpos_all _ (List.getElem_mem hi) l0 (by simp [hlist])
          have hp1 : l1.2 = true := hpos_all _ (List.getElem_mem hi) l1 (by simp [hlist])
          have hp2 : l2.2 = true := hpos_all _ (List.getElem_mem hi) l2 (by simp [hlist])
          have hcv0 : clauseVar φ i 0 = l0.1 := by
            rw [clauseVar_eq_getElem (fun c hc => (hclauses c hc).1) hi (by decide)]; simp [hlist]
          have hcv1 : clauseVar φ i 1 = l1.1 := by
            rw [clauseVar_eq_getElem (fun c hc => (hclauses c hc).1) hi (by decide)]; simp [hlist]
          have hcv2 : clauseVar φ i 2 = l2.1 := by
            rw [clauseVar_eq_getElem (fun c hc => (hclauses c hc).1) hi (by decide)]; simp [hlist]
          have hσ_eq : ∀ r : Fin 3,
              σ (clauseVar φ i r.val) = decide (r = rOf ⟨i, hi⟩) := fun r => by
            by_cases h : σ (clauseVar φ i r.val) = true
            · rw [h, decide_eq_true ((htr r).1 h)]
            · rw [Bool.eq_false_iff.2 h, decide_eq_false (mt (htr r).2 h)]
          have h0 : σ l0.1 = decide ((⟨0, by decide⟩ : Fin 3) = rOf ⟨i, hi⟩) := by
            rw [← hcv0]; exact hσ_eq ⟨0, by decide⟩
          have h1 : σ l1.1 = decide ((⟨1, by decide⟩ : Fin 3) = rOf ⟨i, hi⟩) := by
            rw [← hcv1]; exact hσ_eq ⟨1, by decide⟩
          have h2 : σ l2.1 = decide ((⟨2, by decide⟩ : Fin 3) = rOf ⟨i, hi⟩) := by
            rw [← hcv2]; exact hσ_eq ⟨2, by decide⟩
          simp only [Clause.evalOne, List.countP_cons, List.countP_nil, Literal.eval,
            hp0, hp1, hp2, beq_true, h0, h1, h2, Fin.ext_iff]
          rcases rOf ⟨i, hi⟩ with ⟨v, hv⟩
          rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;> simp
        · simp [hlist] at hc3
  · have hfalse : PositiveOneInExactThreeSATThree.syntaxCheck φ = false :=
      Bool.eq_false_iff.2 hs
    simp only [hfalse, Bool.false_eq_true, false_and, mcisReduce, ↓reduceIte]
    exact ⟨False.elim, fun h => absurd h mcisNo8_not_mem⟩

/-! ### Polynomial-time computability of `mcisReduce` and NP-hardness of `RegularMCIS 8` -/

private theorem computableInPolyTime_clauseVar :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => clauseVar p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encUnary) encUnary) encNat := by
  unfold clauseVar
  let encA := encPair (encPair encCNF encUnary) encUnary
  have hcl : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1.getD p.1.2 [])
      encA (encList (encPair encNat encBool)) :=
    listGetDWithInput (encA := encList (encPair encNat encBool))
      ((fst encCNF encUnary).comp' (fst _ _))
      ((snd encCNF encUnary).comp' (fst _ _)) []
  have hlit : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ => (p.1.1.getD p.1.2 []).getD p.2 (0, true))
      encA (encPair encNat encBool) :=
    listGetDWithInput (encA := encPair encNat encBool) hcl (snd _ _) (0, true)
  exact (fst encNat encBool).comp' hlit

private theorem computableInPolyTime_conflictBool :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => conflictBool p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encUnary) encUnary) encBool := by
  unfold conflictBool
  let encA := encPair (encPair encCNF encUnary) encUnary
  have hφ : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1) encA encCNF :=
    (fst encCNF encUnary).comp' (fst _ _)
  have hv : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.2) encA encUnary :=
    (snd encCNF encUnary).comp' (fst _ _)
  have hw : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.2) encA encUnary :=
    snd _ _
  have hi := unary_div' hv (const 3)
  have hr := unary_mod' hv (const 3)
  have hj := unary_div' hw (const 3)
  have hs := unary_mod' hw (const 3)
  have hne : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => decide (p.1.2 / 3 ≠ p.2 / 3))
      encA encBool :=
    (bool_not.comp' (hi.decide_eq' hj)).of_enc_eq fun p => by
      by_cases h : p.1.2 / 3 = p.2 / 3 <;> simp [h]
  have hcv_ir := computableInPolyTime_clauseVar.comp' ((hφ.prod hi).prod hr)
  have hcv_js := computableInPolyTime_clauseVar.comp' ((hφ.prod hj).prod hs)
  have hcv_js1 := computableInPolyTime_clauseVar.comp'
    ((hφ.prod hj).prod (unary_mod' (unary_add' hs (const 1)) (const 3)))
  have hcv_js2 := computableInPolyTime_clauseVar.comp'
    ((hφ.prod hj).prod (unary_mod' (unary_add' hs (const 2)) (const 3)))
  have hcv_ir1 := computableInPolyTime_clauseVar.comp'
    ((hφ.prod hi).prod (unary_mod' (unary_add' hr (const 1)) (const 3)))
  have hcv_ir2 := computableInPolyTime_clauseVar.comp'
    ((hφ.prod hi).prod (unary_mod' (unary_add' hr (const 2)) (const 3)))
  exact bool_and' hne (bool_or' (bool_or' (bool_or'
    (hcv_ir.decide_eq' hcv_js1) (hcv_ir.decide_eq' hcv_js2))
    (hcv_js.decide_eq' hcv_ir1)) (hcv_js.decide_eq' hcv_ir2))

private theorem computableInPolyTime_deg0 :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => deg0 p.1 p.2)
      (encPair encCNF encUnary) encUnary := by
  unfold deg0
  have hlen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 3 * p.1.length)
      (encPair encCNF encUnary) encUnary :=
    unary_mul' (const 3) ((length_list (encClause encNat)).comp' (fst encCNF encUnary))
  exact countPWithInput (unary_range' hlen) computableInPolyTime_conflictBool

private theorem computableInPolyTime_mcisAdjBool :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => mcisAdjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encUnary) encUnary) encBool := by
  unfold mcisAdjBool
  let encA := encPair (encPair encCNF encUnary) encUnary
  have hφ : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1) encA encCNF :=
    (fst encCNF encUnary).comp' (fst _ _)
  have hx : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.2) encA encUnary :=
    (snd encCNF encUnary).comp' (fst _ _)
  have hy : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.2) encA encUnary :=
    snd _ _
  have hm := (length_list (encClause encNat)).comp' hφ
  have hN0 := unary_mul' (const 3) hm
  have hN1 := unary_mul' (const 6) hm
  have hle : ∀ {f g : ((CNF ℕ × ℕ) × ℕ) → ℕ},
      ComputableInPolyTime f encA encUnary → ComputableInPolyTime g encA encUnary →
      ComputableInPolyTime (fun p => decide (f p ≤ g p)) encA encBool := by
    intro f g hf hg
    exact (bool_not.comp' (unary_lt' hg hf)).of_enc_eq fun p => by
      by_cases h : f p ≤ g p <;> simp [h, Nat.not_lt_of_ge, Nat.lt_of_not_ge]
  have hne : ∀ {f g : ((CNF ℕ × ℕ) × ℕ) → ℕ},
      ComputableInPolyTime f encA encUnary → ComputableInPolyTime g encA encUnary →
      ComputableInPolyTime (fun p => decide (f p ≠ g p)) encA encBool := by
    intro f g hf hg
    exact (bool_not.comp' (hf.decide_eq' hg)).of_enc_eq fun p => by
      by_cases h : f p = g p <;> simp [h]
  have hc1 := bool_and' (unary_lt' hx hN0) (unary_lt' hy hN0)
  have hc2 := bool_and' (bool_and' (bool_and' (hle hN0 hx) (unary_lt' hx hN1)) (hle hN0 hy))
    (unary_lt' hy hN1)
  have hc3 := bool_and' (unary_lt' hx hN0) (hle hN1 hy)
  have hc4 := bool_and' (hle hN1 hx) (unary_lt' hy hN0)
  have hc5 := bool_and' (bool_and' (hle hN0 hx) (unary_lt' hx hN1)) (hle hN1 hy)
  have hc6 := bool_and' (bool_and' (hle hN1 hx) (hle hN0 hy)) (unary_lt' hy hN1)
  have hc7 := bool_and' (hle hN1 hx) (hle hN1 hy)
  have hb2 := computableInPolyTime_conflictBool.comp'
    ((hφ.prod (unary_sub' hx hN0)).prod (unary_sub' hy hN0))
  have hqy := unary_div' (unary_sub' hy hN1) (const 9)
  have hay := unary_mod' (unary_sub' hy hN1) (const 9)
  have hqx := unary_div' (unary_sub' hx hN1) (const 9)
  have hax := unary_mod' (unary_sub' hx hN1) (const 9)
  have hb3 := bool_and'
    (bool_and' ((unary_div' hqy (const 8)).decide_eq' hx) (hay.decide_eq' (const 0)))
    (unary_lt' (unary_add' (unary_mod' hqy (const 8))
      (computableInPolyTime_deg0.comp' (hφ.prod hx))) (const 8))
  have hb4 := bool_and'
    (bool_and' ((unary_div' hqx (const 8)).decide_eq' hy) (hax.decide_eq' (const 0)))
    (unary_lt' (unary_add' (unary_mod' hqx (const 8))
      (computableInPolyTime_deg0.comp' (hφ.prod hy))) (const 8))
  have hb5 := bool_and'
    (bool_and' ((unary_div' hqy (const 8)).decide_eq' (unary_sub' hx hN0))
      (hay.decide_eq' (const 1)))
    (unary_lt' (unary_add' (unary_mod' hqy (const 8))
      (computableInPolyTime_deg0.comp' (hφ.prod (unary_sub' hx hN0)))) (const 8))
  have hb6 := bool_and'
    (bool_and' ((unary_div' hqx (const 8)).decide_eq' (unary_sub' hy hN0))
      (hax.decide_eq' (const 1)))
    (unary_lt' (unary_add' (unary_mod' hqx (const 8))
      (computableInPolyTime_deg0.comp' (hφ.prod (unary_sub' hy hN0)))) (const 8))
  have hb7 := bool_and' (bool_and' (hqx.decide_eq' hqy) (hne hax hay))
    (bool_not.comp' (bool_and'
      (unary_lt' (unary_add' (unary_mod' hqx (const 8))
        (computableInPolyTime_deg0.comp' (hφ.prod (unary_div' hqx (const 8))))) (const 8))
      (bool_or' (bool_and' (hax.decide_eq' (const 0)) (hay.decide_eq' (const 1)))
        (bool_and' (hax.decide_eq' (const 1)) (hay.decide_eq' (const 0))))))
  exact hc1.ite computableInPolyTime_conflictBool
    (hc2.ite hb2 (hc3.ite hb3 (hc4.ite hb4
      (hc5.ite hb5 (hc6.ite hb6 (hc7.ite hb7 (const false)))))))

private theorem computableInPolyTime_mcisClasses :
    ComputableInPolyTime mcisClasses encUnary (encList (encList encNat)) := by
  unfold mcisClasses
  have htriple : ComputableInPolyTime (fun b : ℕ => [b, b + 1, b + 2]) encUnary (encList encNat) :=
    cons' unary_to_binary
      (cons' (unary_to_binary.comp' (unary_add' id' (const 1)))
        (cons' (unary_to_binary.comp' (unary_add' id' (const 2))) (const [])))
  have hc1 : ComputableInPolyTime
      (fun m : ℕ => (List.range m).map fun i => [3 * i, 3 * i + 1, 3 * i + 2])
      encUnary (encList (encList encNat)) :=
    mapWithInput (unary_range' id') (htriple.comp' (unary_mul' (const 3) (snd encUnary encUnary)))
  have hc2 : ComputableInPolyTime
      (fun m : ℕ => (List.range m).map fun i =>
        [3 * m + 3 * i, 3 * m + 3 * i + 1, 3 * m + 3 * i + 2])
      encUnary (encList (encList encNat)) :=
    mapWithInput (unary_range' id')
      (htriple.comp' (unary_add' (unary_mul' (const 3) (fst encUnary encUnary))
        (unary_mul' (const 3) (snd encUnary encUnary))))
  have hc3 : ComputableInPolyTime
      (fun m : ℕ => (List.range (24 * m)).map fun q =>
        (List.range 9).map fun a => 6 * m + 9 * q + a)
      encUnary (encList (encList encNat)) := by
    refine mapWithInput (unary_range' (unary_mul' (const 24) id')) ?_
    refine mapWithInput (unary_range' (const 9)) ?_
    exact unary_to_binary.comp' (unary_add'
      (unary_add' (unary_mul' (const 6) ((fst encUnary encUnary).comp' (fst _ _)))
        (unary_mul' (const 9) ((snd encUnary encUnary).comp' (fst _ _)))) (snd _ _))
  exact listAppend' (listAppend' hc1 hc2) hc3

/-- `mcisReduce` runs in polynomial time on multi-tape Turing machines. -/
theorem computableInPolyTime_mcisReduce :
    ComputableInPolyTime mcisReduce encCNF encMCISInstance := by
  unfold mcisReduce
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    length_list (encClause encNat)
  have hN := unary_mul' (const 222) hm
  have hedges : ComputableInPolyTime
      (fun φ : CNF ℕ => mcisEdgesOfAdj (222 * φ.length) (mcisAdjBool φ))
      encCNF (encList (encPair encNat encNat)) := by
    unfold mcisEdgesOfAdj
    refine flatMapWithInput (unary_range' hN) ?_
    have hfilt : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ =>
          (List.range (222 * p.1.length)).filter fun y =>
            decide (p.2 < y) && mcisAdjBool p.1 p.2 y)
        (encPair encCNF encUnary) (encList encUnary) := by
      refine filterWithInput (unary_range' (hN.comp' (fst encCNF encUnary))) ?_
      exact bool_and'
        (unary_lt' ((snd encCNF encUnary).comp' (fst _ _)) (snd _ _))
        computableInPolyTime_mcisAdjBool
    refine mapWithInput hfilt ?_
    exact (unary_to_binary.comp' ((snd encCNF encUnary).comp' (fst _ _))).prod
      (unary_to_binary.comp' (snd _ _))
  have hcls := computableInPolyTime_mcisClasses.comp' hm
  have hbody : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (⟨222 * φ.length, mcisEdgesOfAdj (222 * φ.length) (mcisAdjBool φ),
          mcisClasses φ.length⟩ : MCISInstance))
      encCNF encMCISInstance :=
    encMCISInstance_mk_polyTime hN hedges hcls
  exact PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck.ite
    ((hm.decide_eq' (const 0)).ite (const mcisYes8) hbody) (const mcisNo8)

/-- `RegularMCIS 8` is NP-hard under polynomial-time many-one reductions. -/
theorem regularMCIS8_npHard : NPHard encMCISInstance (RegularMCIS 8) :=
  PositiveOneInExactThreeSATThree_npHard.trans
    ⟨mcisReduce, computableInPolyTime_mcisReduce, mcisReduce_mem_iff⟩

end Papers.arxiv_2410_14272
