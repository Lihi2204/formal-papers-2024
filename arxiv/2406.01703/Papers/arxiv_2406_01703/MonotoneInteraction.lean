module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_01703.DigraphDepth
public import Papers.arxiv_2406_01703.EnsembleAlg
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Monotone Interaction Estimates on Strongly Connected Digraphs

This module formalizes the neighbor interaction extrema, reachable extremal indices
$\bar{k}_n$ and $\underline{k}_n$, and the monotone interaction estimates (Section 2,
Lemma 2.1, `\label{Min_index}`) for the time-delayed Kuramoto model on strongly connected
digraphs (Carty, Choi, Cicolani, and Pignotti, `arXiv:2406.01703v1`).

## Main declarations

* `Papers.«arxiv-2406.01703».lowerNeighborSin`, `upperNeighborSin`: minimum of
  $\sin(\theta_j - \theta_i)$ over influencing neighbors $j \le i$ and maximum over influencing
  neighbors $j \ge i$ (defaulting to $0$ when the filtered neighborhood is empty).
* `Papers.«arxiv-2406.01703».barK`, `underK`: minimum reachable influencing neighbor $\bar{k}_n$
  of $\{i \mid n \le i\}$ and maximum reachable influencing neighbor $\underline{k}_n$ of
  $\{i \mid i \le n\}$, with monotonicity, strict progress, and adjacency properties under
  `G.IsStronglyConnected`.
* `Papers.«arxiv-2406.01703».sum_lowerNeighborSin_le_of_lt`, `min_index_upper`: upper bound
  $\sum_{i=n}^{N-1} \eta^{i-n} \min_{j \in \mathcal{N}_i,\, j \le i} \sin(\theta_j - \theta_i)
  \le \sin(\theta_{\bar{k}_n} - \theta_{N-1})$ for ordered phases on strongly connected
  digraphs.
* `Papers.«arxiv-2406.01703».le_sum_upperNeighborSin_of_lt`, `min_index_lower`: symmetric lower
  bound $\sin(\theta_{\underline{k}_n} - \theta_0) \le \sum_{i=0}^n \eta^{n-i}
  \max_{j \in \mathcal{N}_i,\, j \ge i} \sin(\theta_j - \theta_i)$ derived by order-reversal
  duality via `G.mapEquiv Fin.revPerm`.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{Min_index}`): `lowerNeighborSin`, `upperNeighborSin`, `barK`,
  `underK`, `sum_lowerNeighborSin_le_of_lt`, `min_index_upper`,
  `le_sum_upperNeighborSin_of_lt`, `min_index_lower`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Finset

section NeighborExtremaAndReachableIndices

/-- Minimum of `Real.sin (θ j - θ i)` over influencing neighbors `j` of `i` with `j ≤ i` (and `0`
if no such neighbor exists). -/
noncomputable def lowerNeighborSin {N : ℕ} (G : Digraph (Fin N)) (θ : Fin N → ℝ) (i : Fin N) :
    ℝ :=
  let S : Finset (Fin N) := (influenceNeighbors G i).filter (· ≤ i)
  if h : S.Nonempty then S.inf' h (fun j => Real.sin (θ j - θ i)) else 0

/-- Definitional unfolding lemma for `lowerNeighborSin`. -/
theorem lowerNeighborSin_def {N : ℕ} (G : Digraph (Fin N)) (θ : Fin N → ℝ) (i : Fin N) :
    lowerNeighborSin G θ i =
      let S : Finset (Fin N) := (influenceNeighbors G i).filter (· ≤ i)
      if h : S.Nonempty then S.inf' h (fun j => Real.sin (θ j - θ i)) else 0 :=
  rfl

/-- For monotone phases with `vecDiam θ < Real.pi`, `lowerNeighborSin G θ i ≤ 0`. -/
theorem lowerNeighborSin_nonpos {N : ℕ} (G : Digraph (Fin N)) {θ : Fin N → ℝ}
    (hθ : Monotone θ) (hd : vecDiam θ < Real.pi) (i : Fin N) :
    lowerNeighborSin G θ i ≤ 0 := by
  rw [lowerNeighborSin_def]
  dsimp only
  split_ifs with h
  · have ⟨j, hj⟩ := h
    have hj_mem : j ∈ (influenceNeighbors G i).filter (· ≤ i) := hj
    have hji : j ≤ i := (Finset.mem_filter.mp hj_mem).2
    have hinf :
        ((influenceNeighbors G i).filter (· ≤ i)).inf' h (fun k => Real.sin (θ k - θ i)) ≤
          Real.sin (θ j - θ i) :=
      Finset.inf'_le (fun k => Real.sin (θ k - θ i)) hj_mem
    have hnonneg : 0 ≤ θ i - θ j := sub_nonneg.mpr (hθ hji)
    have hle_pi : θ i - θ j ≤ Real.pi := by
      have habs : |θ i - θ j| ≤ vecDiam θ := abs_sub_le_vecDiam θ i j
      linarith [le_abs_self (θ i - θ j)]
    have hsin : Real.sin (θ j - θ i) ≤ 0 := by
      have hpos : 0 ≤ Real.sin (θ i - θ j) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hle_pi
      have hneg : θ j - θ i = -(θ i - θ j) := by ring
      rw [hneg, Real.sin_neg]
      linarith
    exact hinf.trans hsin
  · exact le_rfl

/-- If `G.Adj i j` and `j ≤ i`, then `lowerNeighborSin G θ i ≤ Real.sin (θ j - θ i)`. -/
theorem lowerNeighborSin_le_of_adj {N : ℕ} {G : Digraph (Fin N)} (θ : Fin N → ℝ)
    {i j : Fin N} (hadj : G.Adj i j) (hji : j ≤ i) :
    lowerNeighborSin G θ i ≤ Real.sin (θ j - θ i) := by
  rw [lowerNeighborSin_def]
  dsimp only
  have hj : j ∈ (influenceNeighbors G i).filter (· ≤ i) :=
    Finset.mem_filter.mpr ⟨(mem_influenceNeighbors G i j).mpr hadj, hji⟩
  have hne : ((influenceNeighbors G i).filter (· ≤ i)).Nonempty := ⟨j, hj⟩
  rw [dite_eq_left hne]
  exact Finset.inf'_le (fun k => Real.sin (θ k - θ i)) hj

/-- Maximum of `Real.sin (θ j - θ i)` over influencing neighbors `j` of `i` with `i ≤ j` (and `0`
if no such neighbor exists). -/
noncomputable def upperNeighborSin {N : ℕ} (G : Digraph (Fin N)) (θ : Fin N → ℝ) (i : Fin N) :
    ℝ :=
  let S : Finset (Fin N) := (influenceNeighbors G i).filter (i ≤ ·)
  if h : S.Nonempty then S.sup' h (fun j => Real.sin (θ j - θ i)) else 0

/-- Definitional unfolding lemma for `upperNeighborSin`. -/
theorem upperNeighborSin_def {N : ℕ} (G : Digraph (Fin N)) (θ : Fin N → ℝ) (i : Fin N) :
    upperNeighborSin G θ i =
      let S : Finset (Fin N) := (influenceNeighbors G i).filter (i ≤ ·)
      if h : S.Nonempty then S.sup' h (fun j => Real.sin (θ j - θ i)) else 0 :=
  rfl

/-- Minimum influencing neighbor index `\bar{k}_n` among all vertices `i` with `n ≤ i` (and `n` if
that union is empty). -/
noncomputable def barK {N : ℕ} (G : Digraph (Fin N)) (n : Fin N) : Fin N :=
  let U : Finset (Fin N) :=
    Finset.univ.biUnion (fun i : Fin N => if n ≤ i then influenceNeighbors G i else ∅)
  if h : U.Nonempty then U.min' h else n

/-- Definitional unfolding lemma for `barK`. -/
theorem barK_def {N : ℕ} (G : Digraph (Fin N)) (n : Fin N) :
    barK G n =
      let U : Finset (Fin N) :=
        Finset.univ.biUnion (fun i : Fin N => if n ≤ i then influenceNeighbors G i else ∅)
      if h : U.Nonempty then U.min' h else n :=
  rfl

/-- If `n ≤ i` and `G.Adj i j`, then `barK G n ≤ j`. -/
theorem barK_le_of_adj {N : ℕ} (G : Digraph (Fin N)) (n : Fin N) {i j : Fin N}
    (hni : n ≤ i) (hadj : G.Adj i j) :
    barK G n ≤ j := by
  rw [barK_def]
  dsimp only
  let U : Finset (Fin N) :=
    Finset.univ.biUnion (fun k : Fin N => if n ≤ k then influenceNeighbors G k else ∅)
  have hj : j ∈ U := by
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rw [ite_eq_left hni]
    exact (mem_influenceNeighbors G i j).mpr hadj
  have hU : U.Nonempty := ⟨j, hj⟩
  change (if h : U.Nonempty then U.min' h else n) ≤ j
  rw [dite_eq_left hU]
  exact Finset.min'_le U j hj

/-- In a strongly connected digraph with `2 ≤ N`, `barK G n` is an influencing neighbor of some
vertex `i` with `n ≤ i`. -/
theorem exists_adj_barK {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    (hN : 2 ≤ N) (n : Fin N) :
    ∃ i : Fin N, n ≤ i ∧ G.Adj i (barK G n) := by
  rw [barK_def]
  dsimp only
  let U : Finset (Fin N) :=
    Finset.univ.biUnion (fun k : Fin N => if n ≤ k then influenceNeighbors G k else ∅)
  obtain ⟨j₀, hj₀⟩ := influenceNeighbors_nonempty_of_isStronglyConnected hG hN n
  have hj₀U : j₀ ∈ U := by
    refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_univ n, ?_⟩
    rw [ite_eq_left (le_rfl : n ≤ n)]
    exact hj₀
  have hU : U.Nonempty := ⟨j₀, hj₀U⟩
  have hmem : U.min' hU ∈ U := Finset.min'_mem U hU
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
  by_cases hni : n ≤ i
  · rw [ite_eq_left hni] at hi
    change ∃ i : Fin N, n ≤ i ∧ G.Adj i (if h : U.Nonempty then U.min' h else n)
    rw [dite_eq_left hU]
    exact ⟨i, hni, (mem_influenceNeighbors G i (U.min' hU)).mp hi⟩
  · rw [ite_eq_right hni] at hi
    exact absurd hi (Finset.notMem_empty _)

/-- In a strongly connected digraph, `barK G n < n` whenever `0 < n.val`. -/
theorem barK_lt {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    {n : Fin N} (hn : 0 < n.val) :
    barK G n < n := by
  have hnot := not_isGeneralRoot_Ici_of_isStronglyConnected hG hn
  rw [isGeneralRoot_def] at hnot
  push Not at hnot
  obtain ⟨i, hni, _, j, hj_not, hadj⟩ := hnot
  have hjn : j < n := lt_of_not_ge fun hnj =>
    not_lt.mpr (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)) (hj_not hnj)
  exact lt_of_le_of_lt (barK_le_of_adj G n hni hadj) hjn

/-- In a strongly connected digraph with `2 ≤ N`, `barK G n ≤ n` for every `n : Fin N`. -/
theorem barK_le {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    (hN : 2 ≤ N) (n : Fin N) :
    barK G n ≤ n := by
  by_cases hn : 0 < n.val
  · exact (barK_lt hG hn).le
  · have hn0 : n.val = 0 := by omega
    obtain ⟨i, _, hadj⟩ := exists_inEdge_of_isStronglyConnected hG hN n
    have hni : n ≤ i := Fin.le_def.mpr (by omega)
    exact barK_le_of_adj G n hni hadj

/-- In a strongly connected digraph with `2 ≤ N`, `barK G 0 = 0`. -/
theorem barK_zero {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    (hN : 2 ≤ N) :
    barK G ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
  le_antisymm (barK_le hG hN ⟨0, by omega⟩) (Fin.le_def.mpr (Nat.zero_le _))

/-- Maximum influencing neighbor index `\underline{k}_n` among all vertices `i` with `i ≤ n` (and
`n` if that union is empty). -/
noncomputable def underK {N : ℕ} (G : Digraph (Fin N)) (n : Fin N) : Fin N :=
  let U : Finset (Fin N) :=
    Finset.univ.biUnion (fun i : Fin N => if i ≤ n then influenceNeighbors G i else ∅)
  if h : U.Nonempty then U.max' h else n

/-- Definitional unfolding lemma for `underK`. -/
theorem underK_def {N : ℕ} (G : Digraph (Fin N)) (n : Fin N) :
    underK G n =
      let U : Finset (Fin N) :=
        Finset.univ.biUnion (fun i : Fin N => if i ≤ n then influenceNeighbors G i else ∅)
      if h : U.Nonempty then U.max' h else n :=
  rfl

private lemma monotone_revPhase {N : ℕ} {θ : Fin N → ℝ} (hθ : Monotone θ) :
    Monotone (fun i : Fin N => -θ (Fin.rev i)) := by
  intro i j hij
  exact neg_le_neg (hθ (Fin.rev_le_rev.mpr hij))

private lemma vecDiam_revPhase {N : ℕ} (θ : Fin N → ℝ) :
    vecDiam (fun i : Fin N => -θ (Fin.rev i)) = vecDiam θ := by
  have hneg : ∀ x : Fin N → ℝ, vecDiam (fun i => -x i) = vecDiam x := by
    intro x
    by_cases hN : 0 < N
    · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      rw [vecDiam_def, vecDiam_def]
      apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ => ?_
        have hsub : |-x p.1 - -x p.2| = |x p.2 - x p.1| := by
          have heq : -x p.1 - -x p.2 = x p.2 - x p.1 := by ring
          rw [heq]
        rw [hsub]
        have hle := abs_sub_le_vecDiam x p.2 p.1
        rwa [vecDiam_def] at hle
      · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ => ?_
        have hsub : |x p.1 - x p.2| = |-x p.2 - -x p.1| := by
          have heq : -x p.2 - -x p.1 = x p.1 - x p.2 := by ring
          rw [heq]
        rw [hsub]
        have hle := abs_sub_le_vecDiam (fun i => -x i) p.2 p.1
        rwa [vecDiam_def] at hle
    · have hN0 : N = 0 := by omega
      subst hN0
      exact congrArg vecDiam (funext fun i => Fin.elim0 i)
  rw [hneg (fun i => θ (Fin.rev i))]
  exact vecDiam_comp_perm θ Fin.revPerm

private lemma lowerNeighborSin_mapEquiv_revPerm {N : ℕ} (G : Digraph (Fin N)) (θ : Fin N → ℝ)
    (i : Fin N) :
    lowerNeighborSin (G.mapEquiv Fin.revPerm) (fun k => -θ (Fin.rev k)) i =
      -upperNeighborSin G θ (Fin.rev i) := by
  rw [lowerNeighborSin_def, upperNeighborSin_def]
  dsimp only
  let S' : Finset (Fin N) := (influenceNeighbors (G.mapEquiv Fin.revPerm) i).filter (· ≤ i)
  let S : Finset (Fin N) := (influenceNeighbors G (Fin.rev i)).filter (Fin.rev i ≤ ·)
  have hmem : ∀ j : Fin N, j ∈ S' ↔ Fin.rev j ∈ S := by
    intro j
    simp [S', S, Fin.rev_le_rev]
  by_cases hS : S.Nonempty
  · have ⟨x, hx⟩ := hS
    have hx' : Fin.rev x ∈ S' := (hmem (Fin.rev x)).mpr (by simpa [Fin.rev_rev] using hx)
    have hS' : S'.Nonempty := ⟨Fin.rev x, hx'⟩
    change (if h : S'.Nonempty then S'.inf' h _ else 0) =
      -(if h : S.Nonempty then S.sup' h _ else 0)
    rw [dite_eq_left hS', dite_eq_left hS]
    apply le_antisymm
    · rw [le_neg]
      refine Finset.sup'_le hS _ fun k hk => ?_
      have hk' : Fin.rev k ∈ S' := (hmem (Fin.rev k)).mpr (by simpa [Fin.rev_rev] using hk)
      have hle := Finset.inf'_le
        (fun j : Fin N => Real.sin (-θ (Fin.rev j) - -θ (Fin.rev i))) hk'
      have heq : -θ (Fin.rev (Fin.rev k)) - -θ (Fin.rev i) = -(θ k - θ (Fin.rev i)) := by
        rw [Fin.rev_rev]
        ring
      rw [heq, Real.sin_neg] at hle
      linarith
    · refine Finset.le_inf' hS' _ fun j hj => ?_
      have hj' : Fin.rev j ∈ S := (hmem j).mp hj
      have hle := Finset.le_sup' (fun k : Fin N => Real.sin (θ k - θ (Fin.rev i))) hj'
      have heq : -θ (Fin.rev j) - -θ (Fin.rev i) = -(θ (Fin.rev j) - θ (Fin.rev i)) := by ring
      rw [heq, Real.sin_neg]
      linarith
  · have hS' : ¬ S'.Nonempty := fun ⟨j, hj⟩ => hS ⟨Fin.rev j, (hmem j).mp hj⟩
    change (if h : S'.Nonempty then S'.inf' h _ else 0) =
      -(if h : S.Nonempty then S.sup' h _ else 0)
    rw [dite_eq_right hS', dite_eq_right hS, neg_zero]

private lemma barK_mapEquiv_revPerm {N : ℕ} (G : Digraph (Fin N)) (n : Fin N) :
    barK (G.mapEquiv Fin.revPerm) (Fin.rev n) = Fin.rev (underK G n) := by
  rw [barK_def, underK_def]
  dsimp only
  let U' : Finset (Fin N) :=
    Finset.univ.biUnion
      (fun i : Fin N =>
        if Fin.rev n ≤ i then influenceNeighbors (G.mapEquiv Fin.revPerm) i else ∅)
  let U : Finset (Fin N) :=
    Finset.univ.biUnion (fun i : Fin N => if i ≤ n then influenceNeighbors G i else ∅)
  have hmem : ∀ j : Fin N, j ∈ U' ↔ Fin.rev j ∈ U := by
    intro j
    simp only [U', U, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hni : Fin.rev n ≤ i
      · rw [ite_eq_left hni, mem_influenceNeighbors] at hi
        refine ⟨Fin.rev i, ?_⟩
        rw [ite_eq_left (Fin.rev_le_rev.mp (by simpa [Fin.rev_rev] using hni)),
          mem_influenceNeighbors]
        simpa using hi
      · rw [ite_eq_right hni] at hi
        exact absurd hi (Finset.notMem_empty _)
    · rintro ⟨i, hi⟩
      by_cases hin : i ≤ n
      · rw [ite_eq_left hin, mem_influenceNeighbors] at hi
        refine ⟨Fin.rev i, ?_⟩
        rw [ite_eq_left (Fin.rev_le_rev.mpr hin), mem_influenceNeighbors]
        simpa [Fin.rev_rev] using hi
      · rw [ite_eq_right hin] at hi
        exact absurd hi (Finset.notMem_empty _)
  by_cases hU : U.Nonempty
  · have ⟨x, hx⟩ := hU
    have hx' : Fin.rev x ∈ U' := (hmem (Fin.rev x)).mpr (by simpa [Fin.rev_rev] using hx)
    have hU' : U'.Nonempty := ⟨Fin.rev x, hx'⟩
    change (if h : U'.Nonempty then U'.min' h else Fin.rev n) =
      Fin.rev (if h : U.Nonempty then U.max' h else n)
    rw [dite_eq_left hU', dite_eq_left hU]
    apply le_antisymm
    · refine Finset.min'_le U' (Fin.rev (U.max' hU)) ?_
      rw [hmem, Fin.rev_rev]
      exact Finset.max'_mem U hU
    · rw [← Fin.rev_le_rev, Fin.rev_rev]
      refine Finset.le_max' U (Fin.rev (U'.min' hU')) ?_
      rw [← hmem]
      exact Finset.min'_mem U' hU'
  · have hU' : ¬ U'.Nonempty := fun ⟨j, hj⟩ => hU ⟨Fin.rev j, (hmem j).mp hj⟩
    change (if h : U'.Nonempty then U'.min' h else Fin.rev n) =
      Fin.rev (if h : U.Nonempty then U.max' h else n)
    rw [dite_eq_right hU', dite_eq_right hU]

/-- For monotone phases with `vecDiam θ < Real.pi`, `0 ≤ upperNeighborSin G θ i`. -/
theorem upperNeighborSin_nonneg {N : ℕ} (G : Digraph (Fin N)) {θ : Fin N → ℝ}
    (hθ : Monotone θ) (hd : vecDiam θ < Real.pi) (i : Fin N) :
    0 ≤ upperNeighborSin G θ i := by
  have hle := lowerNeighborSin_nonpos (G.mapEquiv Fin.revPerm) (monotone_revPhase hθ)
    ((vecDiam_revPhase θ).symm ▸ hd) (Fin.rev i)
  rw [lowerNeighborSin_mapEquiv_revPerm, Fin.rev_rev] at hle
  linarith

/-- If `G.Adj i j` and `i ≤ j`, then `Real.sin (θ j - θ i) ≤ upperNeighborSin G θ i`. -/
theorem le_upperNeighborSin_of_adj {N : ℕ} {G : Digraph (Fin N)} (θ : Fin N → ℝ)
    {i j : Fin N} (hadj : G.Adj i j) (hij : i ≤ j) :
    Real.sin (θ j - θ i) ≤ upperNeighborSin G θ i := by
  have hadj' : (G.mapEquiv Fin.revPerm).Adj (Fin.rev i) (Fin.rev j) := by
    simpa [Fin.rev_rev] using hadj
  have hle := lowerNeighborSin_le_of_adj (fun k => -θ (Fin.rev k)) hadj' (Fin.rev_le_rev.mpr hij)
  rw [lowerNeighborSin_mapEquiv_revPerm, Fin.rev_rev, Fin.rev_rev] at hle
  have heq : -θ j - -θ i = -(θ j - θ i) := by ring
  rw [heq, Real.sin_neg] at hle
  linarith

/-- If `i ≤ n` and `G.Adj i j`, then `j ≤ underK G n`. -/
theorem le_underK_of_adj {N : ℕ} (G : Digraph (Fin N)) (n : Fin N) {i j : Fin N}
    (hin : i ≤ n) (hadj : G.Adj i j) :
    j ≤ underK G n := by
  have hadj' : (G.mapEquiv Fin.revPerm).Adj (Fin.rev i) (Fin.rev j) := by
    simpa [Fin.rev_rev] using hadj
  have hle := barK_le_of_adj (G.mapEquiv Fin.revPerm) (Fin.rev n) (Fin.rev_le_rev.mpr hin) hadj'
  rw [barK_mapEquiv_revPerm, Fin.rev_le_rev] at hle
  exact hle

/-- In a strongly connected digraph with `2 ≤ N`, `underK G n` is an influencing neighbor of some
vertex `i` with `i ≤ n`. -/
theorem exists_adj_underK {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    (hN : 2 ≤ N) (n : Fin N) :
    ∃ i : Fin N, i ≤ n ∧ G.Adj i (underK G n) := by
  have hG' : (G.mapEquiv Fin.revPerm).IsStronglyConnected :=
    Digraph.isStronglyConnected_mapEquiv_iff.mpr hG
  obtain ⟨i, hni, hadj⟩ := exists_adj_barK hG' hN (Fin.rev n)
  rw [barK_mapEquiv_revPerm] at hadj
  have hadj0 : G.Adj (Fin.rev i) (underK G n) := by
    simpa [Fin.rev_rev] using hadj
  exact ⟨Fin.rev i, Fin.rev_le_rev.mp (by simpa [Fin.rev_rev] using hni), hadj0⟩

/-- In a strongly connected digraph, `n < underK G n` whenever `n.val + 1 < N`. -/
theorem lt_underK {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    {n : Fin N} (hn : n.val + 1 < N) :
    n < underK G n := by
  have hrev_pos : 0 < (Fin.rev n).val := by
    rw [Fin.val_rev]
    omega
  have hG' : (G.mapEquiv Fin.revPerm).IsStronglyConnected :=
    Digraph.isStronglyConnected_mapEquiv_iff.mpr hG
  have hlt := barK_lt hG' hrev_pos
  rw [barK_mapEquiv_revPerm, Fin.rev_lt_rev] at hlt
  exact hlt

/-- In a strongly connected digraph with `2 ≤ N`, `n ≤ underK G n` for every `n : Fin N`. -/
theorem le_underK {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    (hN : 2 ≤ N) (n : Fin N) :
    n ≤ underK G n := by
  have hG' : (G.mapEquiv Fin.revPerm).IsStronglyConnected :=
    Digraph.isStronglyConnected_mapEquiv_iff.mpr hG
  have hle := barK_le hG' hN (Fin.rev n)
  rw [barK_mapEquiv_revPerm, Fin.rev_le_rev] at hle
  exact hle

/-- In a strongly connected digraph with `2 ≤ N`, `underK G (N - 1) = N - 1`. -/
theorem underK_last {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    (hN : 2 ≤ N) :
    underK G ⟨N - 1, by omega⟩ = ⟨N - 1, by omega⟩ :=
  le_antisymm (Fin.le_def.mpr (Nat.le_sub_one_of_lt (underK G ⟨N - 1, by omega⟩).isLt))
    (le_underK hG hN ⟨N - 1, by omega⟩)

end NeighborExtremaAndReachableIndices

section MonotoneInteractionEstimates

private lemma le_mul_sin_of_nonneg_of_le {ζ ξ η y : ℝ}
    (hζ_pos : 0 < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi) (hη : 2 / (1 - ζ / ξ) < η)
    (hy0 : 0 ≤ y) (hyζ : y ≤ ζ) :
    y ≤ η * Real.sin y := by
  have hξ_pos : 0 < ξ := lt_trans hζ_pos hζξ
  have h1sub_pos : 0 < 1 - ζ / ξ := by
    rw [sub_pos, div_lt_one hξ_pos]
    exact hζξ
  have h1sub_lt : 1 - ζ / ξ < 1 := by
    linarith [div_pos hζ_pos hξ_pos]
  have h2_lt_η : 2 < η := by
    have h2_lt : 2 < 2 / (1 - ζ / ξ) := by
      rw [lt_div_iff₀ h1sub_pos]
      linarith
    exact lt_trans h2_lt hη
  have hη_pos : 0 < η := by linarith
  have hζ_lt_ηsin : ζ < η * Real.sin ζ := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    by_cases hhalf : ζ ≤ Real.pi / 2
    · have hjordan : (2 / Real.pi) * ζ ≤ Real.sin ζ := Real.mul_le_sin hζ_pos.le hhalf
      have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ_pos (by linarith)
      have h4pi : 1 < 4 / Real.pi := by
        rw [one_lt_div hpi_pos]
        exact hpi4
      calc
        ζ = 1 * ζ := (one_mul ζ).symm
        _ < (4 / Real.pi) * ζ := mul_lt_mul_of_pos_right h4pi hζ_pos
        _ = 2 * ((2 / Real.pi) * ζ) := by ring
        _ ≤ 2 * Real.sin ζ := mul_le_mul_of_nonneg_left hjordan (by norm_num)
        _ < η * Real.sin ζ := mul_lt_mul_of_pos_right h2_lt_η hsin_pos
    · have hpi_sub_nonneg : 0 ≤ Real.pi - ζ := by linarith
      have hpi_sub_le : Real.pi - ζ ≤ Real.pi / 2 := by linarith
      have hjordan : (2 / Real.pi) * (Real.pi - ζ) ≤ Real.sin (Real.pi - ζ) :=
        Real.mul_le_sin hpi_sub_nonneg hpi_sub_le
      have hsin_eq : Real.sin (Real.pi - ζ) = Real.sin ζ := Real.sin_pi_sub ζ
      have hξ_sub_pos : 0 < ξ - ζ := sub_pos.mpr hζξ
      have hsin_gt : (2 / Real.pi) * (ξ - ζ) < Real.sin ζ := by
        have hlt : (2 / Real.pi) * (ξ - ζ) < (2 / Real.pi) * (Real.pi - ζ) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos (by norm_num) hpi_pos)
        linarith
      have hη_mul : 2 * ξ < η * (ξ - ζ) := by
        have hη' : 2 * ξ / (ξ - ζ) < η := by
          have heq : 2 / (1 - ζ / ξ) = 2 * ξ / (ξ - ζ) := by
            field_simp
          rwa [heq] at hη
        rwa [div_lt_iff₀ hξ_sub_pos] at hη'
      have h4pi : 1 < 4 / Real.pi := by
        rw [one_lt_div hpi_pos]
        exact hpi4
      calc
        ζ < ξ := hζξ
        _ = 1 * ξ := (one_mul ξ).symm
        _ < (4 / Real.pi) * ξ := mul_lt_mul_of_pos_right h4pi hξ_pos
        _ = (2 * ξ) * (2 / Real.pi) := by ring
        _ < (η * (ξ - ζ)) * (2 / Real.pi) :=
            mul_lt_mul_of_pos_right hη_mul (div_pos (by norm_num) hpi_pos)
        _ = η * ((2 / Real.pi) * (ξ - ζ)) := by ring
        _ < η * Real.sin ζ := mul_lt_mul_of_pos_left hsin_gt hη_pos
  rcases eq_or_lt_of_le hy0 with rfl | _
  · simp
  · have hconc : ConcaveOn ℝ (Set.Icc 0 Real.pi) Real.sin :=
      strictConcaveOn_sin_Icc.concaveOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hζ_mem : ζ ∈ Set.Icc 0 Real.pi := ⟨hζ_pos.le, (lt_trans hζξ hξ).le⟩
    have ha_nonneg : 0 ≤ 1 - y / ζ := by
      rw [sub_nonneg, div_le_one hζ_pos]
      exact hyζ
    have hb_nonneg : 0 ≤ y / ζ := div_nonneg hy0 hζ_pos.le
    have hab : (1 - y / ζ) + y / ζ = 1 := by ring
    have hcomb : (1 - y / ζ) • (0 : ℝ) + (y / ζ) • ζ = y := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ y hζ_pos.ne'
    have hineq := hconc.2 h0_mem hζ_mem ha_nonneg hb_nonneg hab
    rw [hcomb, smul_eq_mul, smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at hineq
    calc
      y = (y / ζ) * ζ := (div_mul_cancel₀ y hζ_pos.ne').symm
      _ ≤ (y / ζ) * (η * Real.sin ζ) := mul_le_mul_of_nonneg_left hζ_lt_ηsin.le hb_nonneg
      _ = η * ((y / ζ) * Real.sin ζ) := by ring
      _ ≤ η * Real.sin y := mul_le_mul_of_nonneg_left hineq hη_pos.le

private lemma sub_le_sum_lowerNeighborSin_filter {N : ℕ} (hN : 2 ≤ N)
    {G : Digraph (Fin N)} (hG : G.IsStronglyConnected) {θ : Fin N → ℝ} (hθ : Monotone θ)
    {ζ ξ η : ℝ} (hd : vecDiam θ < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hη : 2 / (1 - ζ / ξ) < η) (n : Fin N) :
    ∀ d : ℕ, ∀ k : Fin N, (N - 1) - k.val = d → n ≤ k →
      θ ⟨N - 1, by omega⟩ - θ k ≤
        ∑ x ∈ (Finset.univ.filter (n ≤ ·)).filter (k < ·),
          η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) := by
  have hζ_pos : 0 < ζ := lt_of_le_of_lt (vecDiam_nonneg θ) hd
  have hη_gt_one : 1 < η := by
    have hξ_pos : 0 < ξ := lt_trans hζ_pos hζξ
    have h1sub_pos : 0 < 1 - ζ / ξ := by
      rw [sub_pos, div_lt_one hξ_pos]
      exact hζξ
    have h1sub_lt : 1 - ζ / ξ < 1 := by linarith [div_pos hζ_pos hξ_pos]
    have h1_lt : 1 < 2 / (1 - ζ / ξ) := by
      rw [one_lt_div h1sub_pos]
      linarith
    exact lt_trans h1_lt hη
  have hterm_nonneg : ∀ x : Fin N, 0 ≤ η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) := by
    intro x
    have hnonpos := lowerNeighborSin_nonpos G hθ (lt_trans hd (lt_trans hζξ hξ)) x
    exact mul_nonneg (pow_nonneg (by linarith) _) (neg_nonneg.mpr hnonpos)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hd_eq hnk
    by_cases hlast : k.val = N - 1
    · have hk_eq : k = ⟨N - 1, by omega⟩ := Fin.ext hlast
      rw [hk_eq, sub_self]
      exact Finset.sum_nonneg fun x _ => hterm_nonneg x
    · have hk_lt : k.val + 1 < N := by omega
      let k' : Fin N := ⟨k.val + 1, hk_lt⟩
      have hk'_pos : 0 < k'.val := by simp [k']
      have hnot := not_isGeneralRoot_Ici_of_isStronglyConnected hG hk'_pos
      rw [isGeneralRoot_def] at hnot
      push Not at hnot
      obtain ⟨i, hk'i, _, m, hm_not, hadj⟩ := hnot
      have hki : k < i := by
        change k.val < i.val
        have : k'.val ≤ i.val := hk'i
        simp only [k'] at this
        omega
      have hmk : m ≤ k := by
        change m.val ≤ k.val
        by_contra hlt
        have hmk' : k' ≤ m := by
          simp only [k', Fin.le_def]
          omega
        exact not_lt.mpr (Fin.le_def.mpr (Nat.le_sub_one_of_lt m.isLt)) (hm_not hmk')
      have hmi : m ≤ i := le_trans hmk hki.le
      have hni : n ≤ i := le_trans hnk hki.le
      have hd_i : (N - 1) - i.val < d := by
        have hik : k.val < i.val := hki
        omega
      have hih := ih ((N - 1) - i.val) hd_i i rfl hni
      have hstep : θ i - θ k ≤ η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) := by
        have hθmk : θ m ≤ θ k := hθ hmk
        have him_nonneg : 0 ≤ θ i - θ m := sub_nonneg.mpr (hθ hmi)
        have him_le : θ i - θ m ≤ ζ := by
          have habs : |θ i - θ m| ≤ vecDiam θ := abs_sub_le_vecDiam θ i m
          linarith [le_abs_self (θ i - θ m)]
        have hlin : θ i - θ m ≤ η * Real.sin (θ i - θ m) :=
          le_mul_sin_of_nonneg_of_le hζ_pos hζξ hξ hη him_nonneg him_le
        have hsin_le : Real.sin (θ i - θ m) ≤ -lowerNeighborSin G θ i := by
          have hadj_le := lowerNeighborSin_le_of_adj θ hadj hmi
          have hneg : θ i - θ m = -(θ m - θ i) := by ring
          rw [hneg, Real.sin_neg]
          linarith
        have hpow : η ≤ η ^ (i.val - n.val) := by
          have hin_pos : 1 ≤ i.val - n.val := by
            have h1 : n.val ≤ k.val := hnk
            have h2 : k.val < i.val := hki
            omega
          calc
            η = η ^ 1 := (pow_one η).symm
            _ ≤ η ^ (i.val - n.val) := pow_le_pow_right₀ hη_gt_one.le hin_pos
        have hnonneg_low : 0 ≤ -lowerNeighborSin G θ i :=
          neg_nonneg.mpr (lowerNeighborSin_nonpos G hθ (lt_trans hd (lt_trans hζξ hξ)) i)
        calc
          θ i - θ k ≤ θ i - θ m := by linarith
          _ ≤ η * Real.sin (θ i - θ m) := hlin
          _ ≤ η * (-lowerNeighborSin G θ i) :=
              mul_le_mul_of_nonneg_left hsin_le (by linarith)
          _ ≤ η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) :=
              mul_le_mul_of_nonneg_right hpow hnonneg_low
      let S_k : Finset (Fin N) := (Finset.univ.filter (n ≤ ·)).filter (k < ·)
      let S_i : Finset (Fin N) := (Finset.univ.filter (n ≤ ·)).filter (i < ·)
      have hi_mem : i ∈ S_k :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩, hki⟩
      have hsub : S_i ⊆ S_k.erase i := by
        intro x hx
        rw [Finset.mem_filter, Finset.mem_filter] at hx
        refine Finset.mem_erase.mpr ⟨ne_of_gt hx.2, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.1.2⟩, lt_trans hki hx.2⟩⟩
      have hsum_le :
          η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) +
              ∑ x ∈ S_i, η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) ≤
            ∑ x ∈ S_k, η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) := by
        rw [← Finset.add_sum_erase S_k
          (fun x => η ^ (x.val - n.val) * (-lowerNeighborSin G θ x)) hi_mem]
        exact add_le_add_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hterm_nonneg x) _
      calc
        θ ⟨N - 1, by omega⟩ - θ k
            = (θ i - θ k) + (θ ⟨N - 1, by omega⟩ - θ i) := by ring
        _ ≤ η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) +
              ∑ x ∈ S_i, η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) :=
            add_le_add hstep hih
        _ ≤ ∑ x ∈ S_k, η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) := hsum_le

/-- Lower-neighbor sine sum estimate: on a strongly connected digraph `G` with `2 ≤ N` and
monotone phases `θ` satisfying `vecDiam θ < ζ < ξ < π` and `2 / (1 - ζ / ξ) < η`,
`∑_{i ≥ n} η^{i - n} lowerNeighborSin G θ i ≤ sin (θ_{barK G n} - θ_{N - 1})`. -/
theorem sum_lowerNeighborSin_le_of_lt {N : ℕ} (hN : 2 ≤ N)
    {G : Digraph (Fin N)} (hG : G.IsStronglyConnected) {θ : Fin N → ℝ} (hθ : Monotone θ)
    {ζ ξ η : ℝ} (hd : vecDiam θ < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hη : 2 / (1 - ζ / ξ) < η) (n : Fin N) :
    ∑ i ∈ Finset.univ.filter (n ≤ ·),
      η ^ (i.val - n.val) * lowerNeighborSin G θ i ≤
    Real.sin (θ (barK G n) - θ ⟨N - 1, by omega⟩) := by
  have hη_gt_one : 1 < η := by
    have hζ_pos : 0 < ζ := lt_of_le_of_lt (vecDiam_nonneg θ) hd
    have hξ_pos : 0 < ξ := lt_trans hζ_pos hζξ
    have h1sub_pos : 0 < 1 - ζ / ξ := by
      rw [sub_pos, div_lt_one hξ_pos]
      exact hζξ
    have h1sub_lt : 1 - ζ / ξ < 1 := by linarith [div_pos hζ_pos hξ_pos]
    have h1_lt : 1 < 2 / (1 - ζ / ξ) := by
      rw [one_lt_div h1sub_pos]
      linarith
    exact lt_trans h1_lt hη
  let last : Fin N := ⟨N - 1, by omega⟩
  let S : Finset (Fin N) := Finset.univ.filter (n ≤ ·)
  have hterm_nonneg : ∀ x : Fin N, 0 ≤ η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) := by
    intro x
    have hnonpos := lowerNeighborSin_nonpos G hθ (lt_trans hd (lt_trans hζξ hξ)) x
    exact mul_nonneg (pow_nonneg (by linarith) _) (neg_nonneg.mpr hnonpos)
  obtain ⟨i_r, hni_r, hadj_r⟩ := exists_adj_barK hG hN n
  have hbar_le_r : barK G n ≤ i_r := le_trans (barK_le hG hN n) hni_r
  have htail := sub_le_sum_lowerNeighborSin_filter hN hG hθ hd hζξ hξ hη n
    ((N - 1) - i_r.val) i_r rfl hni_r
  have hlip :
      Real.sin (θ last - θ (barK G n)) - Real.sin (θ i_r - θ (barK G n)) ≤
        θ last - θ i_r := by
    have habs := Real.abs_sin_sub_sin_le (θ last - θ (barK G n)) (θ i_r - θ (barK G n))
    have hdiff : (θ last - θ (barK G n)) - (θ i_r - θ (barK G n)) = θ last - θ i_r := by ring
    rw [hdiff] at habs
    have hle_last : i_r ≤ last := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i_r.isLt)
    have hθ_nonneg : 0 ≤ θ last - θ i_r := sub_nonneg.mpr (hθ hle_last)
    rw [abs_of_nonneg hθ_nonneg] at habs
    exact le_trans (le_abs_self _) habs
  have hhead :
      Real.sin (θ i_r - θ (barK G n)) ≤
        η ^ (i_r.val - n.val) * (-lowerNeighborSin G θ i_r) := by
    have hadj_le := lowerNeighborSin_le_of_adj θ hadj_r hbar_le_r
    have hneg : θ i_r - θ (barK G n) = -(θ (barK G n) - θ i_r) := by ring
    have hsin_le : Real.sin (θ i_r - θ (barK G n)) ≤ -lowerNeighborSin G θ i_r := by
      rw [hneg, Real.sin_neg]
      linarith
    have hpow : 1 ≤ η ^ (i_r.val - n.val) := one_le_pow₀ hη_gt_one.le
    have hnonneg_low : 0 ≤ -lowerNeighborSin G θ i_r :=
      neg_nonneg.mpr (lowerNeighborSin_nonpos G hθ (lt_trans hd (lt_trans hζξ hξ)) i_r)
    calc
      Real.sin (θ i_r - θ (barK G n)) ≤ -lowerNeighborSin G θ i_r := hsin_le
      _ = 1 * (-lowerNeighborSin G θ i_r) := (one_mul _).symm
      _ ≤ η ^ (i_r.val - n.val) * (-lowerNeighborSin G θ i_r) :=
          mul_le_mul_of_nonneg_right hpow hnonneg_low
  have hi_r_mem : i_r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i_r, hni_r⟩
  have hsub : S.filter (i_r < ·) ⊆ S.erase i_r := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_erase.mpr ⟨ne_of_gt hx.2, hx.1⟩
  have hsum_neg :
      Real.sin (θ last - θ (barK G n)) ≤
        ∑ i ∈ S, η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) := by
    calc
      Real.sin (θ last - θ (barK G n))
          = Real.sin (θ i_r - θ (barK G n)) +
              (Real.sin (θ last - θ (barK G n)) - Real.sin (θ i_r - θ (barK G n))) := by ring
      _ ≤ η ^ (i_r.val - n.val) * (-lowerNeighborSin G θ i_r) +
            ∑ x ∈ S.filter (i_r < ·), η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) :=
          add_le_add hhead (le_trans hlip htail)
      _ ≤ η ^ (i_r.val - n.val) * (-lowerNeighborSin G θ i_r) +
            ∑ x ∈ S.erase i_r, η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) :=
          add_le_add_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hterm_nonneg x) _
      _ = ∑ i ∈ S, η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) :=
          Finset.add_sum_erase S (fun x => η ^ (x.val - n.val) * (-lowerNeighborSin G θ x)) hi_r_mem
  have hneg_sum :
      ∑ i ∈ S, η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) =
        - ∑ i ∈ S, η ^ (i.val - n.val) * lowerNeighborSin G θ i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hneg_sin :
      Real.sin (θ last - θ (barK G n)) = -Real.sin (θ (barK G n) - θ last) := by
    have heq : θ last - θ (barK G n) = -(θ (barK G n) - θ last) := by ring
    rw [heq, Real.sin_neg]
  rw [hneg_sum, hneg_sin] at hsum_neg
  linarith

/-- Corollary for the upper monotone interaction estimate under the full three-term threshold on
`η`. -/
theorem min_index_upper {N : ℕ} (hN : 2 ≤ N)
    {G : Digraph (Fin N)} (hG : G.IsStronglyConnected) {θ : Fin N → ℝ} (hθ : Monotone θ)
    {ζ ξ Rω τ η : ℝ} (hd : vecDiam θ < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hη : max (1 / Real.sin ξ) (max (1 / Real.cos (Rω * τ)) (2 / (1 - ζ / ξ))) < η)
    (n : Fin N) :
    ∑ i ∈ Finset.univ.filter (n ≤ ·),
      η ^ (i.val - n.val) * lowerNeighborSin G θ i ≤
    Real.sin (θ (barK G n) - θ ⟨N - 1, by omega⟩) :=
  sum_lowerNeighborSin_le_of_lt hN hG hθ hd hζξ hξ
    (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hη) n

/-- Upper-neighbor sine sum estimate: on a strongly connected digraph `G` with `2 ≤ N` and
monotone phases `θ` satisfying `vecDiam θ < ζ < ξ < π` and `2 / (1 - ζ / ξ) < η`,
`sin (θ_{underK G n} - θ_0) ≤ ∑_{i ≤ n} η^{n - i} upperNeighborSin G θ i`. -/
theorem le_sum_upperNeighborSin_of_lt {N : ℕ} (hN : 2 ≤ N)
    {G : Digraph (Fin N)} (hG : G.IsStronglyConnected) {θ : Fin N → ℝ} (hθ : Monotone θ)
    {ζ ξ η : ℝ} (hd : vecDiam θ < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hη : 2 / (1 - ζ / ξ) < η) (n : Fin N) :
    Real.sin (θ (underK G n) - θ ⟨0, by omega⟩) ≤
      ∑ i ∈ Finset.univ.filter (· ≤ n),
        η ^ (n.val - i.val) * upperNeighborSin G θ i := by
  let G' : Digraph (Fin N) := G.mapEquiv Fin.revPerm
  let θ' : Fin N → ℝ := fun i => -θ (Fin.rev i)
  have hG' : G'.IsStronglyConnected := Digraph.isStronglyConnected_mapEquiv_iff.mpr hG
  have hdual := sum_lowerNeighborSin_le_of_lt hN hG'
    (monotone_revPhase hθ) ((vecDiam_revPhase θ).symm ▸ hd) hζξ hξ hη (Fin.rev n)
  have hsum_eq :
      (∑ i ∈ Finset.univ.filter (Fin.rev n ≤ ·),
        η ^ (i.val - (Fin.rev n).val) * lowerNeighborSin G' θ' i) =
      - ∑ j ∈ Finset.univ.filter (· ≤ n),
        η ^ (n.val - j.val) * upperNeighborSin G θ j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => Fin.rev i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, Fin.rev_le_rev.mp (by simpa [Fin.rev_rev] using hi.2)⟩
    · intro i₁ _ i₂ _ h
      exact Fin.rev_injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_le_rev.mpr hj.2⟩,
        Fin.rev_rev j⟩
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hni : Fin.rev n ≤ i := hi.2
      have hexp : i.val - (Fin.rev n).val = n.val - (Fin.rev i).val := by
        have h1 : (Fin.rev n).val = N - (n.val + 1) := Fin.val_rev n
        have h2 : (Fin.rev i).val = N - (i.val + 1) := Fin.val_rev i
        have hle : (Fin.rev n).val ≤ i.val := hni
        omega
      rw [hexp, lowerNeighborSin_mapEquiv_revPerm]
      ring
  have hrev_last : Fin.rev (⟨N - 1, by omega⟩ : Fin N) = ⟨0, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  have hsin_eq :
      Real.sin (θ' (barK G' (Fin.rev n)) - θ' ⟨N - 1, by omega⟩) =
        -Real.sin (θ (underK G n) - θ ⟨0, by omega⟩) := by
    dsimp only [θ']
    have heq : -θ (underK G n) - -θ ⟨0, by omega⟩ = -(θ (underK G n) - θ ⟨0, by omega⟩) := by ring
    rw [barK_mapEquiv_revPerm, Fin.rev_rev, hrev_last, heq, Real.sin_neg]
  rw [hsum_eq, hsin_eq] at hdual
  linarith

/-- Corollary for the lower monotone interaction estimate under the full three-term threshold on
`η`. -/
theorem min_index_lower {N : ℕ} (hN : 2 ≤ N)
    {G : Digraph (Fin N)} (hG : G.IsStronglyConnected) {θ : Fin N → ℝ} (hθ : Monotone θ)
    {ζ ξ Rω τ η : ℝ} (hd : vecDiam θ < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hη : max (1 / Real.sin ξ) (max (1 / Real.cos (Rω * τ)) (2 / (1 - ζ / ξ))) < η)
    (n : Fin N) :
    Real.sin (θ (underK G n) - θ ⟨0, by omega⟩) ≤
      ∑ i ∈ Finset.univ.filter (· ≤ n),
        η ^ (n.val - i.val) * upperNeighborSin G θ i :=
  le_sum_upperNeighborSin_of_lt hN hG hθ hd hζξ hξ
    (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hη) n

end MonotoneInteractionEstimates

end Papers.arxiv_2406_01703
