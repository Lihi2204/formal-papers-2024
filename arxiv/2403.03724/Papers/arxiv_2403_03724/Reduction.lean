module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Buzdalov, Pavel Martynov, Sergey
   Pankratov, Vitaly Aksenov, Stefan Schmid, "In the Search of Optimal Tree Networks: Hardness
   and Heuristics", arXiv:2403.03724, https://arxiv.org/abs/2403.03724. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2403_03724.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_03724.NP
import Papers.arxiv_2403_03724.OLAHardness
import Papers.arxiv_2403_03724.TreeDistance

/-!
# NP-Completeness of the Optimal Binary Tree Problem (`arXiv:2403.03724`, Theorem 1)

This module formalizes Section 3 (`main.tex:335-516`) of Buzdalov, Martynov, Pankratov, Aksenov,
and Schmid, *In the Search of Optimal Tree Networks: Hardness and Heuristics* (`arXiv:2403.03724`):

- The polynomial-time reduction `olaToOBT : OLAInstance → OBTInstance` (`main.tex:401-438`),
  using the spine `H = {h_1, ..., h_{n+2}}` of size `n + 2` (total `2n + 2` vertices) and
  attachments `I = V × {h_2, h_{n+1}}` (with weights summed at `h_2 = h_{n+1}` when `n = 1`),
  matching Figure 1(b) (`main.tex:371-383`), Equation (3) (`main.tex:436`), and all five steps of
  the proof (`main.tex:441-513`).
- Correctness (`olaToOBT_mem_iff`), polynomial-time computability (`computableInPolyTime_olaToOBT`),
  `polyTimeReducible_OLA_OBT`, `OBT_npHard`, and **Theorem 1** (`OBT_npComplete`).
- **Formalization Note 1** (`literalReduction`, `literalReduction_not_mem_OBT`,
  `counterexample_literal_n_add_three`): a compiling counterexample showing that the literal
  off-by-one phrasing `|H| = n + 3` (`main.tex:411, 421, 423`) paired with Equation (3)'s bound
  `C` makes every reduced instance unsatisfiable.
- Concrete intended-domain non-vacuity witnesses reproducing the Figure 1 parameters
  (`n = 5, m = 5, X = 7, d₁ = 18, d₂ = 558, C = 3905`; `main.tex:371-383`).

All declarations live in `namespace Papers.arxiv_2403_03724` and rely only on standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2403_03724

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reduction Construction (`OLA → OBT`) -/

/-- The number of simple undirected edges `m = |E|` of `G.induced`. -/
@[expose] def simpleEdgeCount (G : Graph) : ℕ :=
  let V := G.distinctVertices
  ((List.range V.length).flatMap fun i =>
    (List.range i).filter fun j => G.adjBool (V.getD i 0) (V.getD j 0)).length

/-- Demand weight `d₁ = X + 2m + 1` on `I`-edges (Equation (2), `main.tex:428`). -/
@[expose] def reductionD1 (x : OLAInstance) : ℕ :=
  x.bound + 2 * simpleEdgeCount x.graph + 1

/-- Demand weight `d₂ = (n^2 + n + 1) · d₁` on `L`-edges (Equation (2), `main.tex:429`). -/
@[expose] def reductionD2 (x : OLAInstance) : ℕ :=
  let n := x.graph.distinctVertices.length
  (n * n + n + 1) * reductionD1 x

/-- Target cost `C = (n + 1) · d₂ + n · (n + 1) · d₁ + X + 2m` (Equation (3), `main.tex:436`). -/
@[expose] def reductionBound (x : OLAInstance) : ℕ :=
  let n := x.graph.distinctVertices.length
  let m := simpleEdgeCount x.graph
  (n + 1) * reductionD2 x + n * (n + 1) * reductionD1 x + x.bound + 2 * m

/-- Entry `(i, j)` of the `(2n + 2) × (2n + 2)` symmetric demand matrix `W` in the `OLA → OBT`
reduction (`main.tex:425-432`). Vertices `0 .. n - 1` represent `V` and vertices `n .. 2n + 1`
represent `H = {h_1, ..., h_{n+2}}`, with `h_2 = n + 1` and `h_{n+1} = 2n`. Adding the two
`I`-terms handles `n = 1` (where `h_2 = h_{n+1}`) uniformly. -/
@[expose] def reductionEntry (G : Graph) (V : List ℕ) (n d₁ d₂ i j : ℕ) : ℕ :=
  (if decide (i < n) && decide (j < n) && G.adjBool (V.getD i 0) (V.getD j 0) then 1 else 0) +
  (if (decide (i < n) && decide (j = n + 1)) || (decide (j < n) && decide (i = n + 1))
    then d₁ else 0) +
  (if (decide (i < n) && decide (j = 2 * n)) || (decide (j < n) && decide (i = 2 * n))
    then d₁ else 0) +
  (if decide (n ≤ i) && decide (n ≤ j) && (decide (i = j + 1) || decide (j = i + 1))
    then d₂ else 0)

/-- **Polynomial-time reduction from `OLA` to `OBT`** (`main.tex:401-438`). -/
@[expose] def olaToOBT (x : OLAInstance) : OBTInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  let d₁ := reductionD1 x
  let d₂ := reductionD2 x
  let N := 2 * n + 2
  ⟨(List.range N).map fun i => (List.range N).map fun j => reductionEntry x.graph V n d₁ d₂ i j,
    reductionBound x⟩

/-- `simpleEdgeCount G` equals the number of edges of `G.induced`. -/
private theorem simpleEdgeCount_eq_sum_lt (G : Graph)
    [DecidableRel (G.induced.comap G.vertexEquiv).Adj] :
    simpleEdgeCount G =
      ∑ i : Fin G.distinctVertices.length, ∑ j ∈ Finset.univ.filter (· < i),
        if (G.induced.comap G.vertexEquiv).Adj i j then 1 else 0 := by
  let n := G.distinctVertices.length
  let Gfin : SimpleGraph (Fin n) := G.induced.comap G.vertexEquiv
  have hlen_flat : ∀ (l : List ℕ) (g : ℕ → List ℕ),
      (l.flatMap g).length = (l.map fun i => (g i).length).sum := by
    intro l g
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, List.length_append, ih]
  have hlen_filt : ∀ (l : List ℕ) (p : ℕ → Bool),
      (l.filter p).length = (l.map fun j => if p j then 1 else 0).sum := by
    intro l p
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases hp : p a = true
      · simp [hp, ih, Nat.add_comm]
      · have hpf : p a = false := Bool.eq_false_iff.mpr hp
        simp [hpf, ih]
  have hsum_flat : ∀ (l : List ℕ) (g : ℕ → List ℕ),
      (l.flatMap g).sum = (l.map fun i => (g i).sum).sum := by
    intro l g
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
  have h1 : simpleEdgeCount G =
      ((List.range n).flatMap fun i =>
        (List.range i).map fun j =>
          if G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)
            then 1 else 0).sum := by
    unfold simpleEdgeCount
    rw [hlen_flat, hsum_flat]
    congr 1
    exact List.map_congr_left fun i _ => hlen_filt (List.range i) _
  rw [h1, sum_range_flatMap_range]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : (G.vertexEquiv i : ℕ) = G.distinctVertices.getD i.val 0 := G.vertexEquiv_apply i
  have hj : (G.vertexEquiv j : ℕ) = G.distinctVertices.getD j.val 0 := G.vertexEquiv_apply j
  have hadj : G.adjBool (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0) = true ↔
      Gfin.Adj i j := by
    rw [← hi, ← hj, Graph.adjBool_eq_true_iff]
    rfl
  by_cases h : Gfin.Adj i j
  · rw [ite_eq_left (hadj.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hadj.mp h), ite_eq_right h]

/-- `reductionEntry` is symmetric in `i` and `j`. -/
private theorem reductionEntry_comm (G : Graph) (V : List ℕ) (n d₁ d₂ i j : ℕ) :
    reductionEntry G V n d₁ d₂ i j = reductionEntry G V n d₁ d₂ j i := by
  have hadj_comm : G.adjBool (V.getD i 0) (V.getD j 0) = G.adjBool (V.getD j 0) (V.getD i 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Graph.adjBool_eq_true_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  unfold reductionEntry
  rw [Bool.and_comm (decide (i < n)), hadj_comm,
    Bool.or_comm (decide (i < n) && decide (j = n + 1)),
    Bool.or_comm (decide (i < n) && decide (j = 2 * n)),
    Bool.and_comm (decide (n ≤ i)), Bool.or_comm (decide (i = j + 1))]

/-- The reduced OBT instance has size `2n + 2`. -/
theorem olaToOBT_size (x : OLAInstance) :
    (olaToOBT x).size = 2 * x.graph.distinctVertices.length + 2 := by
  rw [OBTInstance.size_eq]
  simp [olaToOBT]

/-- Entry evaluation of `(olaToOBT x).weightMatrix`. -/
private theorem olaToOBT_weightMatrix (x : OLAInstance) (i j : Fin (olaToOBT x).size) :
    (olaToOBT x).weightMatrix i j =
      reductionEntry x.graph x.graph.distinctVertices x.graph.distinctVertices.length
        (reductionD1 x) (reductionD2 x) i.val j.val := by
  have hi : i.val < 2 * x.graph.distinctVertices.length + 2 := by
    simpa [olaToOBT_size] using i.isLt
  have hj : j.val < 2 * x.graph.distinctVertices.length + 2 := by
    simpa [olaToOBT_size] using j.isLt
  rw [OBTInstance.weightMatrix_apply, OBTInstance.entry_eq]
  simp only [olaToOBT, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

/-- The reduced OBT instance has a square symmetric demand matrix. -/
theorem olaToOBT_isSymmetricMatrix (x : OLAInstance) : (olaToOBT x).IsSymmetricMatrix := by
  refine ⟨?_, fun i j => ?_⟩
  · intro row hrow
    simp only [olaToOBT, List.mem_map, List.mem_range] at hrow
    obtain ⟨_, _, rfl⟩ := hrow
    simp [olaToOBT_size]
  · rw [olaToOBT_weightMatrix, olaToOBT_weightMatrix, reductionEntry_comm]

/-- **Exact additive decomposition of `obtCost` on `olaToOBT x`** into the `E`-edge sum, the
`I`-edge sum, and the `L`-edge sum. -/
private theorem obtCost_olaToOBT_eq (x : OLAInstance)
    (B : SimpleGraph (Fin (2 * x.graph.distinctVertices.length + 2)))
    [DecidableRel (x.graph.induced.comap x.graph.vertexEquiv).Adj] :
    obtCost
      (fun i j =>
        reductionEntry x.graph x.graph.distinctVertices x.graph.distinctVertices.length
          (reductionD1 x) (reductionD2 x) i.val j.val) B =
      (∑ i : Fin x.graph.distinctVertices.length, ∑ j ∈ Finset.univ.filter (· < i),
        if (x.graph.induced.comap x.graph.vertexEquiv).Adj i j then
          B.dist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ else 0) +
      reductionD1 x * (∑ i : Fin x.graph.distinctVertices.length,
        (B.dist ⟨i.val, by omega⟩ ⟨x.graph.distinctVertices.length + 1, by omega⟩ +
          B.dist ⟨i.val, by omega⟩ ⟨2 * x.graph.distinctVertices.length, by omega⟩)) +
      reductionD2 x * (∑ k : Fin (x.graph.distinctVertices.length + 1),
        B.dist ⟨x.graph.distinctVertices.length + k.val, by omega⟩
          ⟨x.graph.distinctVertices.length + k.val + 1, by omega⟩) := by
  let n := x.graph.distinctVertices.length
  let V := x.graph.distinctVertices
  let Gfin : SimpleGraph (Fin n) := x.graph.induced.comap x.graph.vertexEquiv
  let N := 2 * n + 2
  let d₁ := reductionD1 x
  let d₂ := reductionD2 x
  rw [obtCost_eq_sum]
  unfold reductionEntry
  have hadd : ∀ (f₁ f₂ f₃ f₄ : Fin N → Fin N → ℕ),
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i),
        (f₁ i j + f₂ i j + f₃ i j + f₄ i j) * B.dist i j) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), f₁ i j * B.dist i j) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), f₂ i j * B.dist i j) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), f₃ i j * B.dist i j) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), f₄ i j * B.dist i j) := by
    intro f₁ f₂ f₃ f₄
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hadd]
  -- Term 1: `E`-edges (`j < i < n`).
  have hE :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i),
        (if decide (i.val < n) && decide (j.val < n) &&
            x.graph.adjBool (V.getD i.val 0) (V.getD j.val 0) then 1 else 0) * B.dist i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
        if Gfin.Adj i j then B.dist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N)) (fun i => i.val < n)]
    have hzero :
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬i.val < n),
          ∑ j ∈ Finset.univ.filter (· < i),
            (if decide (i.val < n) && decide (j.val < n) &&
                x.graph.adjBool (V.getD i.val 0) (V.getD j.val 0) then 1 else 0) *
              B.dist i j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_nbij (fun i : Fin n => (⟨i.val, by omega⟩ : Fin N))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ => ?_
    refine Finset.sum_nbij (fun j : Fin n => (⟨j.val, by omega⟩ : Fin N))
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
        have hjlt : j.val < n := lt_trans hj i.isLt
        exact ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext rfl⟩)
      fun j _ => ?_
    have hiV : (x.graph.vertexEquiv i : ℕ) = V.getD i.val 0 := x.graph.vertexEquiv_apply i
    have hjV : (x.graph.vertexEquiv j : ℕ) = V.getD j.val 0 := x.graph.vertexEquiv_apply j
    have hadj : x.graph.adjBool (V.getD i.val 0) (V.getD j.val 0) = true ↔ Gfin.Adj i j := by
      rw [← hiV, ← hjV, Graph.adjBool_eq_true_iff]
      rfl
    simp only [i.isLt, j.isLt, decide_true, Bool.true_and]
    by_cases h : Gfin.Adj i j
    · rw [ite_eq_left (hadj.mpr h), ite_eq_left h, one_mul]
    · rw [ite_eq_right (mt hadj.mp h), ite_eq_right h, zero_mul]
  -- Terms 2 & 3: `I`-edges connecting `V` to `t ∈ {h_2, h_{n+1}}`.
  have hI_gen : ∀ (t : Fin N), n ≤ t.val →
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i),
        (if (decide (i.val < n) && decide (j.val = t.val)) ||
            (decide (j.val < n) && decide (i.val = t.val)) then d₁ else 0) * B.dist i j) =
      d₁ * ∑ j : Fin n, B.dist ⟨j.val, by omega⟩ t := by
    intro t ht
    rw [Finset.sum_eq_single t]
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· < t)) (fun j => j.val < n)]
      have hzero :
          (∑ j ∈ (Finset.univ.filter (· < t)).filter (fun j => ¬j.val < n),
            (if (decide (t.val < n) && decide (j.val = t.val)) ||
                (decide (j.val < n) && decide (t.val = t.val)) then d₁ else 0) *
              B.dist t j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have htnot : ¬t.val < n := by omega
        simp [htnot, hj.2]
      rw [hzero, add_zero, Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun j : Fin n => (⟨j.val, by omega⟩ : Fin N))
        (fun j _ => Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j.val < t.val; omega⟩, j.isLt⟩)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
          exact ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun j _ => ?_
      have hjlt : j.val < n := j.isLt
      simp only [hjlt, decide_true, Bool.true_and, Bool.or_true, ↓reduceIte]
      rw [B.dist_comm]
    · intro i _ hit
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : i.val ≠ t.val := fun h => hit (Fin.ext h)
      have hjne : j.val ≠ t.val ∨ ¬i.val < n := by
        by_cases hi : i.val < n
        · left; change j.val < i.val at hj; omega
        · right; exact hi
      rcases hjne with hjne | hi
      · simp [hne, hjne]
      · simp [hne, hi]
    · intro h; exact absurd (Finset.mem_univ t) h
  -- Term 4: `L`-edges `(n + k, n + k + 1)` for `k = 0 .. n`.
  have hL :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i),
        (if decide (n ≤ i.val) && decide (n ≤ j.val) &&
            (decide (i.val = j.val + 1) || decide (j.val = i.val + 1)) then d₂ else 0) *
          B.dist i j) =
      d₂ * ∑ k : Fin (n + 1), B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun i => n + 1 ≤ i.val)]
    have hzero :
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬n + 1 ≤ i.val),
          ∑ j ∈ Finset.univ.filter (· < i),
            (if decide (n ≤ i.val) && decide (n ≤ j.val) &&
                (decide (i.val = j.val + 1) || decide (j.val = i.val + 1)) then d₂ else 0) *
              B.dist i j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      change j.val < i.val at hj
      have hnot : ¬n ≤ j.val := by omega
      simp [hnot]
    rw [hzero, add_zero, Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun k : Fin (n + 1) => (⟨n + k.val + 1, by omega⟩ : Fin N))
      (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun i hi => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        exact ⟨⟨i.val - (n + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
      fun k _ => ?_
    let j0 : Fin N := ⟨n + k.val, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have h1 : n ≤ n + k.val + 1 := by omega
      have h2 : n ≤ n + k.val := by omega
      simp only [j0, h1, h2, decide_true, Bool.true_and, Bool.true_or, ↓reduceIte]
      rw [B.dist_comm]
    · intro j hj hjne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      change j.val < n + k.val + 1 at hj
      have hval_ne : j.val ≠ n + k.val := fun h => hjne (Fin.ext h)
      have hnot1 : ¬(n + k.val = j.val) := hval_ne.symm
      have hnot2 : ¬(j.val = n + k.val + 1 + 1) := by omega
      simp [hnot1, hnot2]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by change n + k.val < n + k.val + 1; omega⟩) hnot
  have hI1 := hI_gen ⟨n + 1, by omega⟩ (by dsimp only; omega)
  have hI2 := hI_gen ⟨2 * n, by omega⟩ (by dsimp only; omega)
  rw [hE, hI1, hI2, hL]
  rw [add_assoc (∑ i : Fin n, _), ← mul_add, ← Finset.sum_add_distrib]

/-! ### Forward Comb Tree Construction (`OLA ⇒ OBT`) -/

/-- The comb binary tree constructed in the `OLA ⇒ OBT` direction (`main.tex:443-448`):
spine vertices `h_1 - h_2 - ... - h_{n+2}` (`n .. 2n + 1`) form a path, and each vertex
`v_i` (`i < n`) is attached as a leaf to `h_{1 + φ(i)}` (`n + 1 + (φ i).val`). -/
private def combTree {n : ℕ} (φ : Fin n ≃ Fin n) : SimpleGraph (Fin (2 * n + 2)) where
  Adj u v :=
    (n ≤ u.val ∧ n ≤ v.val ∧ (u.val = v.val + 1 ∨ v.val = u.val + 1)) ∨
    (∃ hu : u.val < n, v.val = n + 1 + (φ ⟨u.val, hu⟩).val) ∨
    (∃ hv : v.val < n, u.val = n + 1 + (φ ⟨v.val, hv⟩).val)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr ⟨hu, hv⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, h1 | h2⟩ | ⟨hu, h2⟩ | ⟨hu, h2⟩ <;> omega⟩

/-- The comb tree `combTree φ` is a binary tree graph (`IsTree` and maximum degree `≤ 3`). -/
private theorem isBinaryTree_combTree {n : ℕ} (φ : Fin n ≃ Fin n) :
    IsBinaryTree (combTree φ) := by
  classical
  let N := 2 * n + 2
  let B : SimpleGraph (Fin N) := combTree φ
  have hspine : ∀ k : ℕ, (hk : k + 1 < n + 2) →
      B.Adj ⟨n + k, by omega⟩ ⟨n + k + 1, by omega⟩ := fun k _ =>
    Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr rfl⟩
  have hreach_spine : ∀ k (hk : k < n + 2), B.Reachable ⟨n, by omega⟩ ⟨n + k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hspine k hk).reachable
  have hconn : B.Connected := by
    have : Nonempty (Fin N) := ⟨⟨n, by omega⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreach_from_n : ∀ z : Fin N, B.Reachable ⟨n, by omega⟩ z := by
      intro z
      by_cases hz : z.val < n
      · let t : Fin N := ⟨n + 1 + (φ ⟨z.val, hz⟩).val, by have := (φ ⟨z.val, hz⟩).isLt; omega⟩
        have hadj : B.Adj t z := Or.inr (Or.inr ⟨hz, rfl⟩)
        have hrt : B.Reachable ⟨n, by omega⟩ t := by
          have := hreach_spine (1 + (φ ⟨z.val, hz⟩).val) (by have := (φ ⟨z.val, hz⟩).isLt; omega)
          convert this using 1
          ext; dsimp [t]; omega
        exact hrt.trans hadj.reachable
      · have := hreach_spine (z.val - n) (by omega)
        convert this using 1
        ext; dsimp; omega
    exact (hreach_from_n u).symm.trans (hreach_from_n v)
  -- Count edges: `n + 1` spine edges + `n` pendant edges = `2n + 1 = N - 1`.
  have htree : B.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hcard_e : Nat.card B.edgeSet = B.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    rw [hcard_e, Nat.card_eq_fintype_card, Fintype.card_fin]
    let E1 : Finset (Sym2 (Fin N)) :=
      Finset.univ.image fun k : Fin (n + 1) =>
        s((⟨n + k.val, by omega⟩ : Fin N), (⟨n + k.val + 1, by omega⟩ : Fin N))
    let E2 : Finset (Sym2 (Fin N)) :=
      Finset.univ.image fun i : Fin n =>
        s((⟨i.val, by omega⟩ : Fin N),
          (⟨n + 1 + (φ i).val, by have := (φ i).isLt; omega⟩ : Fin N))
    have hE1_card : E1.card = n + 1 := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro a b h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := congrArg Fin.val h1; dsimp at this; exact Fin.ext (by omega)
      · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
        dsimp at h1' h2'; omega
    have hE2_card : E2.card = n := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro a b h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h1; dsimp at this; exact Fin.ext this
      · have := congrArg Fin.val h1; dsimp at this; omega
    have hdisj : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he2
      rw [Sym2.eq_iff] at hi
      have hi_lt := i.isLt
      rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hval := congrArg Fin.val h1; dsimp only at hval; omega
      · have hval := congrArg Fin.val h1; dsimp only at hval; omega
    have hunion : B.edgeFinset = E1 ∪ E2 := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [B.mem_edgeFinset, Finset.mem_union, E1, E2, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · intro hadj
          change (combTree φ).Adj u v at hadj
          rcases hadj with ⟨hu, hv, h1 | h2⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
          · left
            refine ⟨⟨v.val - n, by omega⟩, ?_⟩
            rw [Sym2.eq_iff]
            right
            exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
          · left
            refine ⟨⟨u.val - n, by omega⟩, ?_⟩
            rw [Sym2.eq_iff]
            left
            exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
          · right
            refine ⟨⟨u.val, hu⟩, ?_⟩
            rw [Sym2.eq_iff]
            left
            exact ⟨Fin.ext rfl, Fin.ext (by dsimp; omega)⟩
          · right
            refine ⟨⟨v.val, hv⟩, ?_⟩
            rw [Sym2.eq_iff]
            right
            exact ⟨Fin.ext rfl, Fin.ext (by dsimp; omega)⟩
        · rintro (⟨k, hk⟩ | ⟨i, hi⟩)
          · change (combTree φ).Adj u v
            rw [Sym2.eq_iff] at hk
            rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
              simp only at h1' h2'
              exact Or.inl ⟨by omega, by omega, by omega⟩
          · change (combTree φ).Adj u v
            rw [Sym2.eq_iff] at hi
            rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
              simp only at h1' h2'
              have hi_lt := i.isLt
              have hu : u.val < n := by omega
              have hfin : (⟨u.val, hu⟩ : Fin n) = i := Fin.ext h1'.symm
              exact Or.inr (Or.inl ⟨hu, by rw [hfin]; omega⟩)
            · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
              simp only at h1' h2'
              have hi_lt := i.isLt
              have hv : v.val < n := by omega
              have hfin : (⟨v.val, hv⟩ : Fin n) = i := Fin.ext h1'.symm
              exact Or.inr (Or.inr ⟨hv, by rw [hfin]; omega⟩)
    rw [hunion, Finset.card_union_of_disjoint hdisj, hE1_card, hE2_card]
    omega
  -- Check vertex degrees `≤ 3`.
  rw [isBinaryTree_iff_degree_le_three]
  refine ⟨htree, fun u => ?_⟩
  rw [← B.card_neighborFinset_eq_degree]
  by_cases hu : u.val < n
  · -- Pendant vertex `u < n` has at most 1 neighbor (`n + 1 + φ u`).
    let t : Fin N := ⟨n + 1 + (φ ⟨u.val, hu⟩).val, by have := (φ ⟨u.val, hu⟩).isLt; omega⟩
    have hsub : B.neighborFinset u ⊆ {t} := by
      intro v hv
      rw [B.mem_neighborFinset] at hv
      rw [Finset.mem_singleton]
      rcases hv with ⟨h1, _, _⟩ | ⟨hu', h2⟩ | ⟨_, h2⟩
      · omega
      · exact Fin.ext (by dsimp [t]; exact h2)
      · omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · -- Spine vertex `n ≤ u` has at most 3 neighbors: `u - 1`, `u + 1`, and `φ⁻¹(u - n - 1)`.
    let cand : Finset (Fin N) :=
      {⟨u.val - 1, by omega⟩, ⟨min (u.val + 1) (N - 1), by omega⟩,
        if hr : u.val - (n + 1) < n then ⟨(φ.symm ⟨u.val - (n + 1), hr⟩).val, by omega⟩
        else ⟨0, by omega⟩}
    have hsub : B.neighborFinset u ⊆ cand := by
      intro v hv
      rw [B.mem_neighborFinset] at hv
      simp only [cand, Finset.mem_insert, Finset.mem_singleton]
      rcases hv with ⟨_, hv, h1 | h2⟩ | ⟨hu', _⟩ | ⟨hv, hu_eq⟩
      · left; exact Fin.ext (by dsimp; omega)
      · right; left; exact Fin.ext (by dsimp; omega)
      · omega
      · right; right
        have hr : u.val - (n + 1) < n := by
          have := (φ ⟨v.val, hv⟩).isLt; omega
        rw [dite_eq_left hr]
        have hφ_eq : φ ⟨v.val, hv⟩ = ⟨u.val - (n + 1), hr⟩ := Fin.ext (by dsimp; omega)
        have hsymm := congrArg φ.symm hφ_eq
        rw [Equiv.symm_apply_apply] at hsymm
        exact Fin.ext (by simpa using congrArg Fin.val hsymm)
    calc (B.neighborFinset u).card ≤ cand.card := Finset.card_le_card hsub
      _ ≤ 3 := by
        calc cand.card ≤ ({⟨min (u.val + 1) (N - 1), by omega⟩,
            if hr : u.val - (n + 1) < n then ⟨(φ.symm ⟨u.val - (n + 1), hr⟩).val, by omega⟩
            else ⟨0, by omega⟩} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by
            have hle2 : ({⟨min (u.val + 1) (N - 1), by omega⟩,
                if hr : u.val - (n + 1) < n then ⟨(φ.symm ⟨u.val - (n + 1), hr⟩).val, by omega⟩
                else ⟨0, by omega⟩} : Finset (Fin N)).card ≤ 2 :=
              (Finset.card_insert_le _ _).trans (by simp)
            exact Nat.add_le_add_right hle2 1
          _ = 3 := rfl

/-! ### Correctness of the `OLA → OBT` Reduction (Theorem 1 Core) -/

/-- **Correctness of `olaToOBT`** (`main.tex:439-514`): `olaToOBT x ∈ OBT ↔ x ∈ OLA`. -/
theorem olaToOBT_mem_iff (x : OLAInstance) : olaToOBT x ∈ OBT ↔ x ∈ OLA := by
  set V := x.graph.distinctVertices
  set n := V.length
  set m := simpleEdgeCount x.graph
  set d₁ := reductionD1 x
  set d₂ := reductionD2 x
  set C := reductionBound x
  set N := 2 * n + 2
  let Gfin : SimpleGraph (Fin n) := x.graph.induced.comap x.graph.vertexEquiv
  have hdecGfin : DecidableRel Gfin.Adj := fun i j =>
    inferInstanceAs
      (Decidable (x.graph.induced.Adj (x.graph.vertexEquiv i) (x.graph.vertexEquiv j)))
  have hm_eq : m = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), if Gfin.Adj i j then 1 else 0 :=
    simpleEdgeCount_eq_sum_lt x.graph
  -- Bridge `x ∈ OLA` to `∃ φ : Fin n ≃ Fin (Fintype.card (Fin n)), olaCost Gfin φ ≤ x.bound`.
  have hola_iff :
      x ∈ OLA ↔ ∃ φ : Fin n ≃ Fin (Fintype.card (Fin n)), olaCost Gfin φ ≤ x.bound := by
    let isoG : Gfin ≃g x.graph.induced :=
      { toEquiv := x.graph.vertexEquiv
        map_rel_iff' := Iff.rfl }
    constructor
    · rintro ⟨ψ, hψ⟩
      refine ⟨(isoG.symm.toEquiv.symm.trans ψ).trans
        (finCongr (Fintype.card_congr isoG.symm.toEquiv)), ?_⟩
      rw [olaCost_iso isoG.symm ψ]
      exact hψ
    · rintro ⟨φ, hφ⟩
      refine ⟨(isoG.toEquiv.symm.trans φ).trans (finCongr (Fintype.card_congr isoG.toEquiv)), ?_⟩
      rw [olaCost_iso isoG φ]
      exact hφ
  -- Bridge `olaToOBT x ∈ OBT` to `Fin N`.
  have hobt_iff : olaToOBT x ∈ OBT ↔
      ∃ B : SimpleGraph (Fin N), IsBinaryTree B ∧
        obtCost (fun i j => reductionEntry x.graph V n d₁ d₂ i.val j.val) B ≤ C := by
    have hsz : (olaToOBT x).size = N := olaToOBT_size x
    constructor
    · rintro ⟨_, B, hB, hcost⟩
      let e : Fin N ≃ Fin (olaToOBT x).size := finCongr hsz.symm
      let B' : SimpleGraph (Fin N) := B.comap e
      let isoB : B ≃g B' :=
        { toEquiv := e.symm
          map_rel_iff' := by
            intro a b
            simp [B', e] }
      refine ⟨B', hB.iso isoB, ?_⟩
      have hcost_eq :
          obtCost (fun i j => reductionEntry x.graph V n d₁ d₂ i.val j.val) B' =
          obtCost (olaToOBT x).weightMatrix B := by
        rw [obtCost_eq_sum, obtCost_eq_sum]
        refine Finset.sum_nbij e (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => e.injective h)
          (fun i _ => ⟨e.symm i, Finset.mem_univ _, e.apply_symm_apply i⟩)
          fun i _ => ?_
        refine Finset.sum_nbij e
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj)
          (fun _ _ _ _ h => e.injective h)
          (fun j hj => by
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
            exact ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change (e.symm j).val < i.val; exact hj⟩, e.apply_symm_apply j⟩)
          fun j _ => ?_
        have hw : (olaToOBT x).weightMatrix (e i) (e j) =
            reductionEntry x.graph V n d₁ d₂ i.val j.val := by
          rw [olaToOBT_weightMatrix]
          rfl
        have hd : B'.dist i j = B.dist (e i) (e j) := by
          have := isoB.symm.dist_eq i j
          exact this.symm
        rw [hw, hd]
      rw [hcost_eq]
      exact hcost
    · rintro ⟨B, hB, hcost⟩
      refine ⟨olaToOBT_isSymmetricMatrix x, ?_⟩
      let e : Fin (olaToOBT x).size ≃ Fin N := finCongr hsz
      let B' : SimpleGraph (Fin (olaToOBT x).size) := B.comap e
      let isoB : B ≃g B' :=
        { toEquiv := e.symm
          map_rel_iff' := by
            intro a b
            simp [B', e] }
      refine ⟨B', hB.iso isoB, ?_⟩
      have hcost_eq :
          obtCost (olaToOBT x).weightMatrix B' =
          obtCost (fun i j => reductionEntry x.graph V n d₁ d₂ i.val j.val) B := by
        rw [obtCost_eq_sum, obtCost_eq_sum]
        refine Finset.sum_nbij e (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => e.injective h)
          (fun i _ => ⟨e.symm i, Finset.mem_univ _, e.apply_symm_apply i⟩)
          fun i _ => ?_
        refine Finset.sum_nbij e
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj)
          (fun _ _ _ _ h => e.injective h)
          (fun j hj => by
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
            exact ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change (e.symm j).val < i.val; exact hj⟩, e.apply_symm_apply j⟩)
          fun j _ => ?_
        have hw : (olaToOBT x).weightMatrix i j =
            reductionEntry x.graph V n d₁ d₂ (e i).val (e j).val := by
          rw [olaToOBT_weightMatrix]
          rfl
        have hd : B'.dist i j = B.dist (e i) (e j) := (isoB.symm.dist_eq i j).symm
        rw [hw, hd]
      rw [hcost_eq]
      exact hcost
  rw [hobt_iff, hola_iff]
  let h : Fin (n + 2) → Fin N := fun k => ⟨n + k.val, by omega⟩
  have h_inj : Function.Injective h := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp [h] at this; omega)
  have h_not_range : ∀ i : Fin n, (⟨i.val, by omega⟩ : Fin N) ∉ Set.range h := by
    rintro i ⟨k, hk⟩
    have := congrArg Fin.val hk
    dsimp [h] at this
    omega
  constructor
  · -- Backward direction: `OBT ⇒ OLA` (Steps 1–5, `main.tex:457-513`).
    rintro ⟨B, hB, hcost⟩
    by_cases hn0 : n = 0
    · refine ⟨Fintype.equivFin (Fin n), ?_⟩
      rw [olaCost_eq_sum_lt]
      have hemp : (Finset.univ : Finset (Fin n)) = ∅ := by
        ext i; exact absurd i.isLt (by omega)
      simp [hemp]
    have hn_pos : 1 ≤ n := by omega
    rw [obtCost_olaToOBT_eq x B] at hcost
    change
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
        if Gfin.Adj i j then B.dist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ else 0) +
      d₁ * (∑ i : Fin n,
        (B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
          B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩)) +
      d₂ * (∑ k : Fin (n + 1),
        B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩) ≤ C at hcost
    -- Step 1 (`main.tex:460-466`): Every spine edge `(h k, h (k + 1))` has distance 1 in `B`.
    have hL_ge_one : ∀ k : Fin (n + 1),
        1 ≤ B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩ := by
      intro k
      have hne : (⟨n + k.val, by omega⟩ : Fin N) ≠ ⟨n + k.val + 1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have h0 : B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩ ≠ 0 := by
        rw [ne_eq, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
        push Not
        exact ⟨hne, hB.1.connected _ _⟩
      omega
    have hL_eq_one : ∀ k : Fin (n + 1),
        B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩ = 1 := by
      intro k0
      by_contra hne1
      have hge2 : 2 ≤ B.dist ⟨n + k0.val, by omega⟩ ⟨n + k0.val + 1, by omega⟩ := by
        have := hL_ge_one k0; omega
      have hL_sum_ge : n + 2 ≤
          ∑ k : Fin (n + 1), B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩ := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1)))
          (fun k => B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩) (Finset.mem_univ k0)
        have hrest : n ≤ ∑ k ∈ Finset.univ.erase k0,
            B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩ := by
          calc n = (Finset.univ.erase k0).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ,
                  Fintype.card_fin]; omega
            _ = ∑ _k ∈ Finset.univ.erase k0, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun k _ => hL_ge_one k
        omega
      have hC_plus_one : (n + 2) * d₂ = C + 1 := by
        dsimp only [C, d₂, d₁, reductionBound, reductionD2, reductionD1, m, n, V]
        ring
      have hL_cost : (n + 2) * d₂ ≤ d₂ *
          ∑ k : Fin (n + 1), B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩ := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left d₂ hL_sum_ge
      omega
    have hspine : ∀ i : ℕ, (hi : i + 1 < n + 2) →
        B.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩) := by
      intro i hi
      rw [← SimpleGraph.dist_eq_one_iff_adj]
      exact hL_eq_one ⟨i, by omega⟩
    have hL_sum : (∑ k : Fin (n + 1),
        B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩) = n + 1 := by
      calc (∑ k : Fin (n + 1), B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩)
          = ∑ _k : Fin (n + 1), 1 := Finset.sum_congr rfl fun k _ => hL_eq_one k
        _ = n + 1 := by simp
    -- Step 2 (`main.tex:468-472`): Each internal spine vertex has at most 1 neighbor in `V`.
    classical
    have hdeg_le : ∀ v : Fin N, B.degree v ≤ 3 :=
      (isBinaryTree_iff_degree_le_three B).mp hB |>.2
    have hstep2 : ∀ (j : Fin n) (i₁ i₂ : Fin n),
        B.Adj ⟨i₁.val, by omega⟩ (h ⟨j.val + 1, by omega⟩) →
        B.Adj ⟨i₂.val, by omega⟩ (h ⟨j.val + 1, by omega⟩) →
        i₁ = i₂ := by
      intro j i₁ i₂ h1 h2
      by_contra hne
      let w : Fin N := h ⟨j.val + 1, by omega⟩
      let a : Fin N := h ⟨j.val, by omega⟩
      let b : Fin N := h ⟨j.val + 2, by omega⟩
      let v₁ : Fin N := ⟨i₁.val, by omega⟩
      let v₂ : Fin N := ⟨i₂.val, by omega⟩
      have ha : B.Adj w a := (hspine j.val (by omega)).symm
      have hb : B.Adj w b := hspine (j.val + 1) (by omega)
      have hS_sub : ({a, b, v₁, v₂} : Finset (Fin N)) ⊆ B.neighborFinset w := by
        intro z hz
        rw [B.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact h1.symm
        · exact h2.symm
      have hcard4 : ({a, b, v₁, v₂} : Finset (Fin N)).card = 4 := by
        have hab : a ≠ b := fun heq => by
          have := congrArg Fin.val heq; dsimp [a, b, h] at this; omega
        have hav1 : a ≠ v₁ := fun heq => by
          have := congrArg Fin.val heq; dsimp [a, v₁, h] at this; omega
        have hav2 : a ≠ v₂ := fun heq => by
          have := congrArg Fin.val heq; dsimp [a, v₂, h] at this; omega
        have hbv1 : b ≠ v₁ := fun heq => by
          have := congrArg Fin.val heq; dsimp [b, v₁, h] at this; omega
        have hbv2 : b ≠ v₂ := fun heq => by
          have := congrArg Fin.val heq; dsimp [b, v₂, h] at this; omega
        have hv12 : v₁ ≠ v₂ := fun heq => hne (Fin.ext (congrArg (Fin.val (n := N)) heq))
        simp [hab, hav1, hav2, hbv1, hbv2, hv12]
      have hle := Finset.card_le_card hS_sub
      rw [hcard4, B.card_neighborFinset_eq_degree] at hle
      have := hdeg_le w
      omega
    -- Step 3 (`main.tex:474-479`): For every `v_i`, `D_B(v_i, h_2) + D_B(v_i, h_{n+1}) ≥ n + 1`,
    -- with equality iff `v_i` is adjacent to some `h_{j+1}` (`0 ≤ j < n`).
    have hstep3 : ∀ i : Fin n,
        let xi := B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
          B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩
        n + 1 ≤ xi ∧
        (xi = n + 1 → ∃ j : Fin n, B.Adj ⟨i.val, by omega⟩ (h ⟨j.val + 1, by omega⟩)) := by
      intro i
      obtain ⟨r, hr⟩ := exists_spine_projection hB.1 (by omega) h_inj hspine ⟨i.val, by omega⟩
      have hd_pos : 1 ≤ B.dist ⟨i.val, by omega⟩ (h r) := by
        have hne : (⟨i.val, by omega⟩ : Fin N) ≠ h r := fun heq =>
          h_not_range i ⟨r, heq.symm⟩
        have h0 : B.dist ⟨i.val, by omega⟩ (h r) ≠ 0 := by
          rw [ne_eq, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
          push Not
          exact ⟨hne, hB.1.connected _ _⟩
        omega
      have h1 : B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ =
          B.dist ⟨i.val, by omega⟩ (h r) + Nat.dist r.val 1 := by
        simpa [h] using hr ⟨1, by omega⟩
      have h2 : B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩ =
          B.dist ⟨i.val, by omega⟩ (h r) + Nat.dist r.val n := by
        have hfin : h ⟨n, by omega⟩ = ⟨2 * n, by omega⟩ := Fin.ext (by dsimp [h]; omega)
        simpa [hfin] using hr ⟨n, by omega⟩
      have htri : n - 1 ≤ Nat.dist r.val 1 + Nat.dist r.val n := by
        unfold Nat.dist; omega
      refine ⟨by omega, fun heq => ?_⟩
      have hd1 : B.dist ⟨i.val, by omega⟩ (h r) = 1 := by omega
      have hr_lo : 1 ≤ r.val := by unfold Nat.dist at h1 h2; omega
      have hr_hi : r.val ≤ n := by unfold Nat.dist at h1 h2; omega
      refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
      have hreq : h ⟨(r.val - 1) + 1, by omega⟩ = h r := by
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [hreq, ← SimpleGraph.dist_eq_one_iff_adj]
      exact hd1
    -- Step 4 (`main.tex:481-491`): Every `v_i` has `xi = n + 1`, hence is adjacent to `h (j + 1)`.
    have hstep4_eq : ∀ i : Fin n,
        B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
          B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩ = n + 1 := by
      intro i0
      by_contra hne
      have hge : n + 2 ≤ B.dist ⟨i0.val, by omega⟩ ⟨n + 1, by omega⟩ +
          B.dist ⟨i0.val, by omega⟩ ⟨2 * n, by omega⟩ := by
        have := (hstep3 i0).1; omega
      have hI_sum_ge : n * (n + 1) + 1 ≤
          ∑ i : Fin n, (B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
            B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩) := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (fun i => B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
            B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩) (Finset.mem_univ i0)
        have hrest : (n - 1) * (n + 1) ≤ ∑ i ∈ Finset.univ.erase i0,
            (B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
              B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩) := by
          calc (n - 1) * (n + 1)
              = (Finset.univ.erase i0).card * (n + 1) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
                  Fintype.card_fin]
            _ = ∑ _i ∈ Finset.univ.erase i0, (n + 1) := by simp
            _ ≤ _ := Finset.sum_le_sum fun i _ => (hstep3 i).1
        have hmul : (n - 1) * (n + 1) + (n + 1) = n * (n + 1) := by
          have hsub : n - 1 + 1 = n := by omega
          rw [← add_one_mul, hsub]
        omega
      have hC_plus_one : (n + 1) * d₂ + (n * (n + 1) + 1) * d₁ = C + 1 := by
        dsimp only [C, d₁, reductionBound, reductionD1, m, n, V]
        ring
      have hI_cost : (n * (n + 1) + 1) * d₁ ≤ d₁ *
          ∑ i : Fin n, (B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
            B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left d₁ hI_sum_ge
      rw [hL_sum] at hcost
      have hL_eq : d₂ * (n + 1) = (n + 1) * d₂ := mul_comm _ _
      omega
    have hstep4 : ∀ i : Fin n, ∃ j : Fin n, B.Adj ⟨i.val, by omega⟩ (h ⟨j.val + 1, by omega⟩) :=
      fun i => (hstep3 i).2 (hstep4_eq i)
    choose φFun hφ_adj using hstep4
    have hφ_inj : Function.Injective φFun := fun i₁ i₂ heq =>
      hstep2 (φFun i₁) i₁ i₂ (hφ_adj i₁) (heq ▸ hφ_adj i₂)
    let φ0 : Fin n ≃ Fin n := Equiv.ofBijective φFun (Finite.injective_iff_bijective.mp hφ_inj)
    let φ : Fin n ≃ Fin (Fintype.card (Fin n)) := φ0.trans (finCongr (Fintype.card_fin n).symm)
    -- Step 5 (`main.tex:493-513`): Compute `olaCost Gfin φ` from the `E`-edge sum.
    refine ⟨φ, ?_⟩
    have hI_sum : (∑ i : Fin n, (B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
        B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩)) = n * (n + 1) := by
      calc (∑ i : Fin n, (B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
            B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩))
          = ∑ _i : Fin n, (n + 1) := Finset.sum_congr rfl fun i _ => hstep4_eq i
        _ = n * (n + 1) := by simp
    have hE_eq :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          if Gfin.Adj i j then B.dist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ else 0) =
        olaCost Gfin φ + 2 * m := by
      rw [olaCost_eq_sum_lt, hm_eq, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : Gfin.Adj i j
      · rw [ite_eq_left hadj, ite_eq_left hadj, ite_eq_left hadj, mul_one]
        have hij : i ≠ j := hadj.ne
        have hφne : (⟨(φFun i).val + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨(φFun j).val + 1, by omega⟩ :=
          fun heq => hij (hφ_inj (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)))
        have hdist := dist_of_adj_spine hB.1 h_inj hspine (h_not_range i) (h_not_range j)
          (hφ_adj i) (hφ_adj j) hφne
        rw [hdist]
        simp only [φ, φ0, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
          Equiv.ofBijective_apply, Nat.dist_add_add_right]
      · rw [ite_eq_right hadj, ite_eq_right hadj, ite_eq_right hadj, mul_zero, add_zero]
    rw [hE_eq, hI_sum, hL_sum] at hcost
    have hC_eq : C = d₂ * (n + 1) + d₁ * (n * (n + 1)) + x.bound + 2 * m := by
      dsimp only [C, reductionBound, m, n, V, d₁, d₂]
      ring
    omega
  · -- Forward direction: `OLA ⇒ OBT` (`main.tex:441-455`).
    rintro ⟨φ, hφ⟩
    let φ0 : Fin n ≃ Fin n := φ.trans (finCongr (Fintype.card_fin n))
    let B := combTree φ0
    have hB : IsBinaryTree B := isBinaryTree_combTree φ0
    refine ⟨B, hB, ?_⟩
    rw [obtCost_olaToOBT_eq x B]
    change
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
        if Gfin.Adj i j then B.dist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ else 0) +
      d₁ * (∑ i : Fin n,
        (B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
          B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩)) +
      d₂ * (∑ k : Fin (n + 1),
        B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩) ≤ C
    have hspine : ∀ i : ℕ, (hi : i + 1 < n + 2) →
        B.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩) := fun i _ =>
      Or.inl ⟨by dsimp [h]; omega, by dsimp [h]; omega, Or.inr rfl⟩
    have hpendant : ∀ i : Fin n, B.Adj ⟨i.val, by omega⟩ (h ⟨(φ0 i).val + 1, by omega⟩) := by
      intro i
      refine Or.inr (Or.inl ⟨i.isLt, ?_⟩)
      dsimp [h]
      omega
    have hL_sum : (∑ k : Fin (n + 1),
        B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩) = n + 1 := by
      calc (∑ k : Fin (n + 1), B.dist ⟨n + k.val, by omega⟩ ⟨n + k.val + 1, by omega⟩)
          = ∑ _k : Fin (n + 1), 1 := Finset.sum_congr rfl fun k _ =>
              (SimpleGraph.dist_eq_one_iff_adj).mpr (hspine k.val (by omega))
        _ = n + 1 := by simp
    have hI_sum : (∑ i : Fin n, (B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
        B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩)) = n * (n + 1) := by
      have hterm : ∀ i : Fin n,
          B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
            B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩ = n + 1 := by
        intro i
        obtain ⟨r, hr⟩ := exists_spine_projection hB.1 (by omega) h_inj hspine ⟨i.val, by omega⟩
        have hpos : 1 ≤ B.dist ⟨i.val, by omega⟩ (h r) := by
          have hne : (⟨i.val, by omega⟩ : Fin N) ≠ h r := fun heq => h_not_range i ⟨r, heq.symm⟩
          have h0 : B.dist ⟨i.val, by omega⟩ (h r) ≠ 0 := by
            rw [ne_eq, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
            push Not
            exact ⟨hne, hB.1.connected _ _⟩
          omega
        have h1eq : B.dist ⟨i.val, by omega⟩ (h ⟨(φ0 i).val + 1, by omega⟩) = 1 :=
          (SimpleGraph.dist_eq_one_iff_adj).mpr (hpendant i)
        have hr_eq : r.val = (φ0 i).val + 1 := by
          have hsp := hr ⟨(φ0 i).val + 1, by omega⟩
          dsimp only at hsp
          have hdist0 : Nat.dist r.val ((φ0 i).val + 1) = 0 := by omega
          unfold Nat.dist at hdist0; omega
        have hd1 : B.dist ⟨i.val, by omega⟩ (h r) = 1 := by
          have hsp := hr ⟨(φ0 i).val + 1, by omega⟩
          dsimp only at hsp
          omega
        have h_h2 : B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ = 1 + Nat.dist r.val 1 := by
          simpa [h, hd1] using hr ⟨1, by omega⟩
        have h_hn1 : B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩ = 1 + Nat.dist r.val n := by
          have hfin : h ⟨n, by omega⟩ = ⟨2 * n, by omega⟩ := Fin.ext (by dsimp [h]; omega)
          simpa [hfin, hd1] using hr ⟨n, by omega⟩
        have hφ_lt := (φ0 i).isLt
        rw [h_h2, h_hn1, hr_eq]
        unfold Nat.dist
        omega
      calc (∑ i : Fin n, (B.dist ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ +
            B.dist ⟨i.val, by omega⟩ ⟨2 * n, by omega⟩))
          = ∑ _i : Fin n, (n + 1) := Finset.sum_congr rfl fun i _ => hterm i
        _ = n * (n + 1) := by simp
    have hE_eq :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          if Gfin.Adj i j then B.dist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ else 0) =
        olaCost Gfin φ + 2 * m := by
      rw [olaCost_eq_sum_lt, hm_eq, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : Gfin.Adj i j
      · rw [ite_eq_left hadj, ite_eq_left hadj, ite_eq_left hadj, mul_one]
        have hij : i ≠ j := hadj.ne
        have hφne : (⟨(φ0 i).val + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨(φ0 j).val + 1, by omega⟩ :=
          fun heq => hij (φ0.injective (Fin.ext (by
            have := congrArg Fin.val heq; dsimp at this; omega)))
        have hdist := dist_of_adj_spine hB.1 h_inj hspine (h_not_range i) (h_not_range j)
          (hpendant i) (hpendant j) hφne
        rw [hdist, Nat.dist_add_add_right]
        rfl
      · rw [ite_eq_right hadj, ite_eq_right hadj, ite_eq_right hadj, mul_zero, add_zero]
    rw [hE_eq, hI_sum, hL_sum]
    have hC_eq : C = d₂ * (n + 1) + d₁ * (n * (n + 1)) + x.bound + 2 * m := by
      dsimp only [C, reductionBound, m, n, V, d₁, d₂]
      ring
    omega

/-! ### Polynomial-Time Computability and Main Theorem 1 -/

/-- `simpleEdgeCount` is computable in polynomial time (into `encUnary`). -/
private theorem computableInPolyTime_simpleEdgeCount :
    ComputableInPolyTime simpleEdgeCount encGraph encUnary := by
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  have hlist : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          (List.range i).filter fun j =>
            G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0))
      encGraph (encList encUnary) := by
    refine flatMapWithInput (range.comp hn) ?_
    refine filterWithInput (range.comp (snd _ _)) ?_
    have hG2 : ComputableInPolyTime (fun s : (Graph × ℕ) × ℕ => s.1.1)
        (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
    have hV2 : ComputableInPolyTime (fun s : (Graph × ℕ) × ℕ => s.1.1.distinctVertices)
        (encPair (encPair encGraph encUnary) encUnary) (encList encNat) := hV.comp hG2
    have hVi : ComputableInPolyTime
        (fun s : (Graph × ℕ) × ℕ => s.1.1.distinctVertices.getD s.1.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      (listGetD 0).comp (hV2.prod ((snd _ _).comp (fst _ _)))
    have hVj : ComputableInPolyTime
        (fun s : (Graph × ℕ) × ℕ => s.1.1.distinctVertices.getD s.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      (listGetD 0).comp (hV2.prod (snd _ _))
    exact Graph.computableInPolyTime_adjBool_comp hG2 hVi hVj
  unfold simpleEdgeCount
  exact (length_list encUnary).comp hlist

/-- `reductionD1` is computable in polynomial time. -/
private theorem computableInPolyTime_reductionD1 :
    ComputableInPolyTime reductionD1 encOLA encNat := by
  have hG : ComputableInPolyTime (fun x : OLAInstance => x.graph) encOLA encGraph := by fun_prop
  have hm_bin : ComputableInPolyTime (fun x : OLAInstance => simpleEdgeCount x.graph)
      encOLA encNat := unary_to_binary.comp (computableInPolyTime_simpleEdgeCount.comp hG)
  have hb : ComputableInPolyTime (fun x : OLAInstance => x.bound) encOLA encNat := by fun_prop
  unfold reductionD1
  exact binary_add' (binary_add' hb (binary_mul.comp ((const 2).prod hm_bin))) (const 1)

/-- `reductionD2` is computable in polynomial time. -/
private theorem computableInPolyTime_reductionD2 :
    ComputableInPolyTime reductionD2 encOLA encNat := by
  have hV : ComputableInPolyTime (fun x : OLAInstance => x.graph.distinctVertices)
      encOLA (encList encNat) := by fun_prop
  have hn_bin : ComputableInPolyTime (fun x : OLAInstance => x.graph.distinctVertices.length)
      encOLA encNat := unary_to_binary.comp ((length_list encNat).comp hV)
  have hfac : ComputableInPolyTime
      (fun x : OLAInstance =>
        x.graph.distinctVertices.length * x.graph.distinctVertices.length +
          x.graph.distinctVertices.length + 1)
      encOLA encNat :=
    binary_add' (binary_add' (binary_mul.comp (hn_bin.prod hn_bin)) hn_bin) (const 1)
  unfold reductionD2
  exact binary_mul.comp (hfac.prod computableInPolyTime_reductionD1)

/-- `reductionBound` is computable in polynomial time. -/
private theorem computableInPolyTime_reductionBound :
    ComputableInPolyTime reductionBound encOLA encNat := by
  have hG : ComputableInPolyTime (fun x : OLAInstance => x.graph) encOLA encGraph := by fun_prop
  have hV : ComputableInPolyTime (fun x : OLAInstance => x.graph.distinctVertices)
      encOLA (encList encNat) := by fun_prop
  have hn_bin : ComputableInPolyTime (fun x : OLAInstance => x.graph.distinctVertices.length)
      encOLA encNat := unary_to_binary.comp ((length_list encNat).comp hV)
  have hm_bin : ComputableInPolyTime (fun x : OLAInstance => simpleEdgeCount x.graph)
      encOLA encNat := unary_to_binary.comp (computableInPolyTime_simpleEdgeCount.comp hG)
  have hb : ComputableInPolyTime (fun x : OLAInstance => x.bound) encOLA encNat := by fun_prop
  have hn1 := binary_add' hn_bin (const 1)
  have ht1 := binary_mul.comp (hn1.prod computableInPolyTime_reductionD2)
  have ht2 := binary_mul.comp
    ((binary_mul.comp (hn_bin.prod hn1)).prod computableInPolyTime_reductionD1)
  have ht4 := binary_mul.comp ((const 2).prod hm_bin)
  unfold reductionBound
  exact binary_add' (binary_add' (binary_add' ht1 ht2) hb) ht4

/-- Single matrix entry `reductionEntry` is computable in polynomial time. -/
private theorem computableInPolyTime_reductionEntry :
    ComputableInPolyTime
      (fun s : (OLAInstance × ℕ) × ℕ =>
        reductionEntry s.1.1.graph s.1.1.graph.distinctVertices
          s.1.1.graph.distinctVertices.length (reductionD1 s.1.1) (reductionD2 s.1.1) s.1.2 s.2)
      (encPair (encPair encOLA encUnary) encUnary) encNat := by
  let enc2 := encPair (encPair encOLA encUnary) encUnary
  have hx2 : ComputableInPolyTime (fun s : (OLAInstance × ℕ) × ℕ => s.1.1) enc2 encOLA :=
    (fst encOLA encUnary).comp (fst (encPair encOLA encUnary) encUnary)
  have hi2 : ComputableInPolyTime (fun s : (OLAInstance × ℕ) × ℕ => s.1.2) enc2 encUnary :=
    (snd encOLA encUnary).comp (fst (encPair encOLA encUnary) encUnary)
  have hj2 : ComputableInPolyTime (fun s : (OLAInstance × ℕ) × ℕ => s.2) enc2 encUnary :=
    snd (encPair encOLA encUnary) encUnary
  have hG : ComputableInPolyTime (fun x : OLAInstance => x.graph) encOLA encGraph := by fun_prop
  have hV : ComputableInPolyTime (fun x : OLAInstance => x.graph.distinctVertices)
      encOLA (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : OLAInstance => x.graph.distinctVertices.length)
      encOLA encUnary := (length_list encNat).comp hV
  have hn2 := hn.comp hx2
  have hG2 := hG.comp hx2
  have hV2 := hV.comp hx2
  have hd₁2 := computableInPolyTime_reductionD1.comp hx2
  have hd₂2 := computableInPolyTime_reductionD2.comp hx2
  have hVi : ComputableInPolyTime
      (fun s : (OLAInstance × ℕ) × ℕ => s.1.1.graph.distinctVertices.getD s.1.2 0) enc2 encNat :=
    (listGetD 0).comp (hV2.prod hi2)
  have hVj : ComputableInPolyTime
      (fun s : (OLAInstance × ℕ) × ℕ => s.1.1.graph.distinctVertices.getD s.2 0) enc2 encNat :=
    (listGetD 0).comp (hV2.prod hj2)
  have hadj := Graph.computableInPolyTime_adjBool_comp hG2 hVi hVj
  have hc1 :=
    bool_and' (bool_and' (unary_lt.comp (hi2.prod hn2)) (unary_lt.comp (hj2.prod hn2))) hadj
  have hn1 := unary_add.comp (hn2.prod (const 1))
  have hc2 :=
    bool_or' (bool_and' (unary_lt.comp (hi2.prod hn2)) (decide_eq' hj2 hn1))
      (bool_and' (unary_lt.comp (hj2.prod hn2)) (decide_eq' hi2 hn1))
  have h2n := unary_mul.comp ((const 2).prod hn2)
  have hc3 :=
    bool_or' (bool_and' (unary_lt.comp (hi2.prod hn2)) (decide_eq' hj2 h2n))
      (bool_and' (unary_lt.comp (hj2.prod hn2)) (decide_eq' hi2 h2n))
  have hc4 :=
    bool_and' (bool_and' (unary_le.comp (hn2.prod hi2)) (unary_le.comp (hn2.prod hj2)))
      (bool_or' (decide_eq' hi2 (unary_add.comp (hj2.prod (const 1))))
        (decide_eq' hj2 (unary_add.comp (hi2.prod (const 1)))))
  have ht1 := ComputableInPolyTime.ite hc1 (const (encOut := encNat) 1) (const (encOut := encNat) 0)
  have ht2 := ComputableInPolyTime.ite hc2 hd₁2 (const (encOut := encNat) 0)
  have ht3 := ComputableInPolyTime.ite hc3 hd₁2 (const (encOut := encNat) 0)
  have ht4 := ComputableInPolyTime.ite hc4 hd₂2 (const (encOut := encNat) 0)
  unfold reductionEntry
  exact binary_add' (binary_add' (binary_add' ht1 ht2) ht3) ht4

/-- `olaToOBT` is computable in polynomial time. -/
theorem computableInPolyTime_olaToOBT :
    ComputableInPolyTime olaToOBT encOLA encOBT := by
  have hV : ComputableInPolyTime (fun x : OLAInstance => x.graph.distinctVertices)
      encOLA (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : OLAInstance => x.graph.distinctVertices.length)
      encOLA encUnary := (length_list encNat).comp hV
  have hN : ComputableInPolyTime
      (fun x : OLAInstance => 2 * x.graph.distinctVertices.length + 2) encOLA encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod hn)).prod (const 2))
  have hmat : ComputableInPolyTime
      (fun x : OLAInstance =>
        (List.range (2 * x.graph.distinctVertices.length + 2)).map fun i =>
          (List.range (2 * x.graph.distinctVertices.length + 2)).map fun j =>
            reductionEntry x.graph x.graph.distinctVertices x.graph.distinctVertices.length
              (reductionD1 x) (reductionD2 x) i j)
      encOLA (encList (encList encNat)) := by
    refine mapWithInput (range.comp hN) ?_
    refine mapWithInput (range.comp (hN.comp (fst encOLA encUnary))) ?_
    exact computableInPolyTime_reductionEntry
  unfold olaToOBT
  exact encOBT_mk_polyTime hmat computableInPolyTime_reductionBound

/-- `OLA` reduces to `OBT` in polynomial time. -/
theorem polyTimeReducible_OLA_OBT :
    PolyTimeReducible encOLA encOBT OLA OBT :=
  ⟨olaToOBT, computableInPolyTime_olaToOBT, fun x => (olaToOBT_mem_iff x).symm⟩

/-- **OBT is NP-hard** (`arXiv:2403.03724`, Section 3). -/
theorem OBT_npHard : NPHard encOBT OBT :=
  OLA_npHard.trans polyTimeReducible_OLA_OBT

/-- **Theorem 1 (`arXiv:2403.03724`, `main.tex:393-516`)**: The Optimal Binary Tree Problem (`OBT`)
is **NP-complete** (proved unconditionally under standard Lean axioms). -/
theorem OBT_npComplete : NPComplete encOBT OBT :=
  ⟨OBT_mem_NP, OBT_npHard⟩

/-! ### Formalization Note 1: Counterexample for the Literal `|H| = n + 3` Typo -/

/-- Entry `(i, j)` of the literal `(2n + 3) × (2n + 3)` construction written in
`main.tex:411, 421, 423`, where `|H| = n + 3` (`L` has `n + 2` edges) while using Equation (3)'s
bound `C = (n + 1) d₂ + n (n + 1) d₁ + X + 2m`. -/
@[expose] def literalReductionEntry (G : Graph) (V : List ℕ) (n d₁ d₂ i j : ℕ) : ℕ :=
  (if decide (i < n) && decide (j < n) && G.adjBool (V.getD i 0) (V.getD j 0) then 1 else 0) +
  (if (decide (i < n) && decide (j = n + 1)) || (decide (j < n) && decide (i = n + 1))
    then d₁ else 0) +
  (if (decide (i < n) && decide (j = 2 * n + 1)) || (decide (j < n) && decide (i = 2 * n + 1))
    then d₁ else 0) +
  (if decide (n ≤ i) && decide (n ≤ j) && (decide (i = j + 1) || decide (j = i + 1))
    then d₂ else 0)

/-- The literal `|H| = n + 3` (`2n + 3` vertices) OBT instance from `main.tex:411, 421, 423` with
Equation (3)'s bound `C`. -/
@[expose] def literalReduction (x : OLAInstance) : OBTInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  let d₁ := reductionD1 x
  let d₂ := reductionD2 x
  let N := 2 * n + 3
  ⟨(List.range N).map fun i =>
      (List.range N).map fun j => literalReductionEntry x.graph V n d₁ d₂ i j,
    reductionBound x⟩

/-- Under the literal `|H| = n + 3` construction (`main.tex:411, 421, 423`), the `n + 2` edges of
`L` alone force every tree to have cost at least `(n + 2) · d₂ = C + 1 > C`, so NO instance is
ever in `OBT`. -/
theorem literalReduction_not_mem_OBT (x : OLAInstance) : literalReduction x ∉ OBT := by
  rintro ⟨_, B, hB, hcost⟩
  set V := x.graph.distinctVertices
  set n := V.length
  set d₁ := reductionD1 x
  set d₂ := reductionD2 x
  set C := reductionBound x
  have hsz : (literalReduction x).size = 2 * n + 3 := by
    rw [OBTInstance.size_eq]
    simp [literalReduction, n, V]
  -- Extract the `n + 2` distinct pairs `(n + k + 1, n + k)` in the `obtCost` sum.
  let f : Fin (n + 2) → Fin (literalReduction x).size := fun k => ⟨n + k.val + 1, by omega⟩
  let g : Fin (n + 2) → Fin (literalReduction x).size := fun k => ⟨n + k.val, by omega⟩
  have hterm : ∀ k : Fin (n + 2),
      d₂ ≤ (literalReduction x).weightMatrix (f k) (g k) * B.dist (f k) (g k) := by
    intro k
    have hw_ge : d₂ ≤ (literalReduction x).weightMatrix (f k) (g k) := by
      have hf : (f k).val < 2 * x.graph.distinctVertices.length + 3 := by dsimp [f, n, V]; omega
      have hg : (g k).val < 2 * x.graph.distinctVertices.length + 3 := by dsimp [g, n, V]; omega
      rw [OBTInstance.weightMatrix_apply, OBTInstance.entry_eq]
      simp only [literalReduction, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hf, List.getElem?_range hg, Option.map_some, Option.getD_some,
        literalReductionEntry]
      have h2 : x.graph.distinctVertices.length ≤ (g k).val := by dsimp [g, n, V]; omega
      have h3 : (f k).val = (g k).val + 1 := by dsimp [f, g]
      have h1' : x.graph.distinctVertices.length ≤ (g k).val + 1 := by omega
      simp only [h3, h2, h1', decide_true, Bool.true_and, Bool.true_or, ↓reduceIte]
      omega
    have hd_ge : 1 ≤ B.dist (f k) (g k) := by
      have hne : f k ≠ g k := fun heq => by
        have := congrArg Fin.val heq; dsimp [f, g] at this; omega
      have h0 : B.dist (f k) (g k) ≠ 0 := by
        rw [ne_eq, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
        push Not
        exact ⟨hne, hB.1.connected _ _⟩
      omega
    calc d₂ = d₂ * 1 := (mul_one d₂).symm
      _ ≤ (literalReduction x).weightMatrix (f k) (g k) * B.dist (f k) (g k) :=
        Nat.mul_le_mul hw_ge hd_ge
  have hlb : (n + 2) * d₂ ≤ obtCost (literalReduction x).weightMatrix B := by
    rw [obtCost_eq_sum]
    let F : Fin (literalReduction x).size → ℕ := fun i =>
      ∑ j ∈ Finset.univ.filter (· < i), (literalReduction x).weightMatrix i j * B.dist i j
    calc (n + 2) * d₂
        = ∑ _k : Fin (n + 2), d₂ := by simp
      _ ≤ ∑ k : Fin (n + 2),
            (literalReduction x).weightMatrix (f k) (g k) * B.dist (f k) (g k) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ ≤ ∑ k : Fin (n + 2), F (f k) :=
          Finset.sum_le_sum fun k _ =>
            Finset.single_le_sum
              (f := fun j => (literalReduction x).weightMatrix (f k) j * B.dist (f k) j)
              (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ (g k), by
                change (g k).val < (f k).val; dsimp [f, g]; omega⟩)
      _ = ∑ i ∈ Finset.univ.image f, F i := by
          have hinj : Function.Injective f := fun a b hab =>
            Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
          exact (Finset.sum_image fun _ _ _ _ h => hinj h).symm
      _ ≤ ∑ i : Fin (literalReduction x).size, F i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hC_plus_one : (n + 2) * d₂ = C + 1 := by
    dsimp only [C, d₂, d₁, reductionBound, reductionD2, reductionD1, n, V]
    ring
  have hbd : (literalReduction x).bound = C := rfl
  omega

/-- Concrete counterexample showing the literal `|H| = n + 3` construction fails equivalence on
`K_2` with target cost `X = 1`. -/
theorem counterexample_literal_n_add_three :
    let k2 : OLAInstance := ⟨⟨[0, 1], [(0, 1)]⟩, 1⟩
    k2 ∈ OLA ∧ literalReduction k2 ∉ OBT := by
  intro k2
  refine ⟨?_, literalReduction_not_mem_OBT k2⟩
  let e : {v // v ∈ k2.graph.vertices} ≃ Fin (Fintype.card {v // v ∈ k2.graph.vertices}) :=
    Fintype.equivFin _
  refine ⟨e, ?_⟩
  have hcard : Fintype.card {v // v ∈ k2.graph.vertices} = 2 := by
    rw [Graph.card_vertexSubtype]; decide
  have h2 := two_mul_olaCost k2.graph.induced e
  have hsum : (∑ u : {v // v ∈ k2.graph.vertices}, ∑ v : {v // v ∈ k2.graph.vertices},
      if k2.graph.induced.Adj u v then Nat.dist (e u).val (e v).val else 0) ≤ 2 := by
    have hbound : ∀ u v : {v // v ∈ k2.graph.vertices},
        (if k2.graph.induced.Adj u v then Nat.dist (e u).val (e v).val else 0) ≤
        if u ≠ v then 1 else 0 := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp
      · rw [ite_eq_left huv]
        by_cases hadj : k2.graph.induced.Adj u v
        · rw [ite_eq_left hadj]
          have h1 : (e u).val < 2 := hcard ▸ (e u).isLt
          have h2 : (e v).val < 2 := hcard ▸ (e v).isLt
          unfold Nat.dist; omega
        · rw [ite_eq_right hadj]; omega
    calc _ ≤ ∑ u : {v // v ∈ k2.graph.vertices}, ∑ v : {v // v ∈ k2.graph.vertices},
              if u ≠ v then 1 else 0 :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hbound u v
      _ = ∑ u : {v // v ∈ k2.graph.vertices}, (Finset.univ.erase u).card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext v
          simp [ne_comm]
      _ = 2 := by
          simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
          simp [hcard]
  change olaCost k2.graph.induced e ≤ 1
  omega

/-! ### Non-Vacuity & Figure 1 Intended-Domain Witnesses (`main.tex:371-383`) -/

/-- Concrete 5-vertex, 5-edge OLA instance with target cost `X = 7` reproducing the exact
reduction parameters of Figure 1 (`main.tex:371-383`): `n = 5`, `m = 5`, `X = 7`, `d₁ = 18`,
`d₂ = 558`, `C = 3905`. -/
@[expose] def fig1OLA : OLAInstance :=
  ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (2, 3), (3, 4), (0, 3)]⟩, 7⟩

/-- Figure 1's OLA instance is a YES-instance, and `olaToOBT fig1OLA` reproduces the exact
parameters `(size = 12, d₁ = 18, d₂ = 558, C = 3905)` of Figure 1(b) (`main.tex:374-382`) and
belongs to `OBT`. -/
theorem fig1_nonvacuity_witness :
    fig1OLA ∈ OLA ∧
    olaToOBT fig1OLA ∈ OBT ∧
    (olaToOBT fig1OLA).size = 12 ∧
    reductionD1 fig1OLA = 18 ∧
    reductionD2 fig1OLA = 558 ∧
    (olaToOBT fig1OLA).bound = 3905 := by
  have hparams : (olaToOBT fig1OLA).size = 12 ∧ reductionD1 fig1OLA = 18 ∧
      reductionD2 fig1OLA = 558 ∧ (olaToOBT fig1OLA).bound = 3905 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  have hola : fig1OLA ∈ OLA := by
    let e : {v // v ∈ fig1OLA.graph.vertices} ≃ Fin 5 :=
      { toFun := fun v => ⟨v.val, by
          have hv := v.property
          simp only [fig1OLA, List.mem_cons, List.not_mem_nil, or_false] at hv
          omega⟩
        invFun := fun i => ⟨i.val, by
          have hi := i.isLt
          simp only [fig1OLA, List.mem_cons, List.not_mem_nil, or_false]
          omega⟩
        left_inv := fun v => Subtype.ext rfl
        right_inv := fun i => Fin.ext rfl }
    have hcard : Fintype.card {v // v ∈ fig1OLA.graph.vertices} = 5 := by
      rw [Graph.card_vertexSubtype]; decide
    let φ : {v // v ∈ fig1OLA.graph.vertices} ≃
        Fin (Fintype.card {v // v ∈ fig1OLA.graph.vertices}) :=
      e.trans (finCongr hcard.symm)
    refine ⟨φ, ?_⟩
    have h2 := two_mul_olaCost fig1OLA.graph.induced φ
    have hsum_eq :
        (∑ u : {v // v ∈ fig1OLA.graph.vertices}, ∑ v : {v // v ∈ fig1OLA.graph.vertices},
          if fig1OLA.graph.induced.Adj u v then Nat.dist (φ u).val (φ v).val else 0) =
        ∑ i : Fin 5, ∑ j : Fin 5,
          if fig1OLA.graph.adjBool i.val j.val then Nat.dist i.val j.val else 0 := by
      refine Fintype.sum_equiv e _ _ fun u => ?_
      refine Fintype.sum_equiv e _ _ fun v => ?_
      have hadj : fig1OLA.graph.induced.Adj u v ↔
          fig1OLA.graph.adjBool (e u).val (e v).val = true := by
        rw [Graph.adjBool_eq_true_iff]
        rfl
      by_cases h : fig1OLA.graph.adjBool (e u).val (e v).val = true
      · rw [ite_eq_left (hadj.mpr h), ite_eq_left h]; rfl
      · rw [ite_eq_right (mt hadj.mp h), ite_eq_right h]
    have hval : (∑ i : Fin 5, ∑ j : Fin 5,
        if fig1OLA.graph.adjBool i.val j.val then Nat.dist i.val j.val else 0) = 14 := by
      decide
    change olaCost fig1OLA.graph.induced φ ≤ 7
    omega
  exact ⟨hola, (olaToOBT_mem_iff fig1OLA).mpr hola, hparams.1, hparams.2.1, hparams.2.2.1,
    hparams.2.2.2⟩

/-- Concrete NO-instance non-vacuity witness showing neither `OLA` nor `OBT` is `Set.univ`. -/
theorem obt_no_instance_witness :
    let k2Zero : OLAInstance := ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩
    k2Zero ∉ OLA ∧ olaToOBT k2Zero ∉ OBT := by
  intro k2Zero
  have hnot : k2Zero ∉ OLA := by
    let G : Graph := ⟨[0, 1], [(0, 1)]⟩
    rintro ⟨φ, hφ⟩
    change olaCost G.induced φ ≤ 0 at hφ
    have h2 := two_mul_olaCost G.induced φ
    let v0 : {v // v ∈ G.vertices} := ⟨0, by simp [G]⟩
    let v1 : {v // v ∈ G.vertices} := ⟨1, by simp [G]⟩
    have hadj : G.induced.Adj v0 v1 := by
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
      exact ⟨by decide, Or.inl (by simp [G, v0, v1])⟩
    have hne : φ v0 ≠ φ v1 := fun h => (by decide : v0 ≠ v1) (φ.injective h)
    have hdist : 1 ≤ Nat.dist (φ v0).val (φ v1).val := by
      have hval : (φ v0).val ≠ (φ v1).val := fun h => hne (Fin.ext h)
      unfold Nat.dist; omega
    have hle : (if G.induced.Adj v0 v1 then Nat.dist (φ v0).val (φ v1).val else 0) ≤
        ∑ u : {v // v ∈ G.vertices}, ∑ v : {v // v ∈ G.vertices},
          if G.induced.Adj u v then Nat.dist (φ u).val (φ v).val else 0 := by
      calc _ ≤ ∑ v : {v // v ∈ G.vertices},
              if G.induced.Adj v0 v then Nat.dist (φ v0).val (φ v).val else 0 :=
            Finset.single_le_sum
              (f := fun v : {v // v ∈ G.vertices} =>
                if G.induced.Adj v0 v then Nat.dist (φ v0).val (φ v).val else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ v1)
        _ ≤ _ := Finset.single_le_sum
            (f := fun u : {v // v ∈ G.vertices} =>
              ∑ v : {v // v ∈ G.vertices},
                if G.induced.Adj u v then Nat.dist (φ u).val (φ v).val else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ v0)
    rw [ite_eq_left hadj] at hle
    omega
  exact ⟨hnot, fun h => hnot ((olaToOBT_mem_iff k2Zero).mp h)⟩

end Papers.arxiv_2403_03724
