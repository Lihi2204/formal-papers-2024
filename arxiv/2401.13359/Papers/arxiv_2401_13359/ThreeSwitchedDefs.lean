module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.NP
public import PaperLib.Computability.Complexity.RestrictedExactCover
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of 3-Switched RRP on Any Polynomial Family (Theorem 10)

This module formalizes **Theorem 10** (`thm:3switchedRRP`) and **Claim 1** (`clm:3switched1`) of
Kutner and Stewart, *Reconfigurable routing in data center networks* (`arXiv:2401.13359`,
`IAIN-SAND-Jan-18.tex`): for every polynomial family of networks `ℋ` and every segregation
parameter `σ : WithTop ℕ`, the restricted 3-switched problem `RRP3Switched H σ Cμ` with
`μ ∈ Θ(1 / log n)` is `NP`-complete (under standard Lean axioms).

## Main definitions

* `Papers.arxiv_2401_13359.threeSwitchedReduction`: polynomial-time reduction from
  `PaperLib.Complexity.RXC3Scaled 1 1024` to `RRP3Switched H σ Cμ`.

## Main results

* `Papers.arxiv_2401_13359.claim_3switched1`: every directed edge in `E''` is necessarily a
  dynamic link in any witnessing configuration (`clm:3switched1`).
* `Papers.arxiv_2401_13359.theorem_3switchedRRP`: `NP`-completeness of `RRP(Δ_S = 3, σ)`
  restricted to any polynomial family `ℋ` with `μ ∈ Θ(1 / log n)` (`thm:3switchedRRP`).
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-- Membership in `List.eraseDupsBy` implies membership in the original list. -/
theorem ths_mem_of_mem_eraseDupsBy {α : Type*} {r : α → α → Bool} {l : List α} {a : α}
    (h : a ∈ l.eraseDupsBy r) : a ∈ l :=
  (List.eraseDupsBy_sublist l).subset h

/-- An in-bounds `List.getD` element belongs to the list. -/
theorem ths_getD_mem_of_lt {α : Type*} {l : List α} {i : ℕ} {d : α} (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- Mapping `List.getD` over `List.range l.length` recovers `l`. -/
theorem ths_map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem l d hi2

/-- For positive `n`, `n.size = Nat.log2 n + 1`. -/
theorem ths_size_eq_log2 {n : ℕ} (hn : 0 < n) : n.size = Nat.log2 n + 1 := by
  have h1 := Nat.log2_eq_size_sub_one n
  have h2 : 0 < n.size := Nat.size_pos.mpr hn
  omega

/-! ### Node layout and edge construction of `D'` (Figures `fig:gadget` and `fig:Dprime`) -/

/-- Block 0 (`tree`): 1-indexed binary tree node `t ∈ {1, …, 2^(d+1) - 1}` stored at `t - 1`. -/
@[expose]
def tsTreeNode (t : ℕ) : ℕ := t - 1

/-- Leaf `l_i` (`0 ≤ i < 2^d`) of the complete binary tree of depth `d`. -/
@[expose]
def tsLeafNode (d i : ℕ) : ℕ := tsTreeNode (2 ^ d + i)

/-- Block 1 (`elements`): element node `x_i` (`0 ≤ i < 3n`). -/
@[expose]
def tsElemNode (d i : ℕ) : ℕ := (2 * 2 ^ d - 1) + i

/-- Block 2 (`clauses`): `u_j`, `v_j`, `w_j` (`0 ≤ j < 3n`, `t ∈ {0, 1, 2}`). -/
@[expose]
def tsClauseNode (d n j t : ℕ) : ℕ := (2 * 2 ^ d - 1) + 3 * n + 3 * j + t

/-- The `(4n + 1)` grey nodes: `0` = root, `1..n` = grey leaves `l_0..l_{n-1}`,
`n+1..4n` = clause nodes `u_0..u_{3n-1}`. -/
@[expose]
def tsGreyTarget (d n g : ℕ) : ℕ :=
  if g == 0 then 0
  else if g ≤ n then tsLeafNode d (g - 1)
  else tsClauseNode d n (g - n - 1) 0

/-- Block 3 (`grey gadgets`): 5 nodes `(z, a, b, c, d)` for each grey node `0 ≤ g < 4n + 1`. -/
@[expose]
def tsGreyGad (d n g t : ℕ) : ℕ := (2 * 2 ^ d - 1) + 12 * n + 5 * g + t

/-- Block 4 (`white gadgets`): 4 nodes `(a, b, c, d)` for each white leaf `0 ≤ w < 2^d - n`. -/
@[expose]
def tsWhiteGad (d n w t : ℕ) : ℕ := (2 * 2 ^ d - 1) + 32 * n + 5 + 4 * w + t

/-- Total node count `N = 6 * 2^d + 28 * n + 4` of `D'`. -/
@[expose]
def tsNodeCount (d n : ℕ) : ℕ := 6 * 2 ^ d + 28 * n + 4

/-- Undirected edge list `E''` of `D''` (every edge stored as a pair `(u, v)`). -/
@[expose]
def tsEdgesDoublePrime (x : RXC3Instance) (d : ℕ) : List (ℕ × ℕ) :=
  let n := x.n
  let treeE := (List.range (2 ^ d - 1)).flatMap fun k =>
    let t := k + 1
    [(tsTreeNode t, tsTreeNode (2 * t)), (tsTreeNode t, tsTreeNode (2 * t + 1))]
  let clausePathE := (List.range (3 * n)).flatMap fun j =>
    [(tsClauseNode d n j 0, tsClauseNode d n j 1),
     (tsClauseNode d n j 1, tsClauseNode d n j 2)]
  let elemClauseE := (List.range (3 * n)).flatMap fun j =>
    let c := x.clauses.getD j []
    [(tsClauseNode d n j 0, tsElemNode d (c.getD 0 0)),
     (tsClauseNode d n j 2, tsElemNode d (c.getD 1 0)),
     (tsClauseNode d n j 2, tsElemNode d (c.getD 2 0))]
  let greyE := (List.range (4 * n + 1)).flatMap fun g =>
    let gn := tsGreyTarget d n g
    let gz := tsGreyGad d n g 0
    let ga := tsGreyGad d n g 1
    let gb := tsGreyGad d n g 2
    let gc := tsGreyGad d n g 3
    let gd := tsGreyGad d n g 4
    [(gn, gz), (gz, ga), (gz, gd), (ga, gb), (ga, gc), (gd, gb), (gd, gc), (gb, gc)]
  let whiteE := (List.range (2 ^ d - n)).flatMap fun w =>
    let wn := tsLeafNode d (n + w)
    let wa := tsWhiteGad d n w 0
    let wb := tsWhiteGad d n w 1
    let wc := tsWhiteGad d n w 2
    let wd := tsWhiteGad d n w 3
    [(wn, wa), (wn, wd), (wa, wb), (wa, wc), (wd, wb), (wd, wc), (wb, wc)]
  treeE ++ clausePathE ++ elemClauseE ++ greyE ++ whiteE

/-- Fixed NO-instance of `RRP3Switched H σ Cμ`. -/
@[expose]
def threeSwitchedNo (H : PolyGraphFamily) : RRPInstance :=
  let G0 := H.firstGraphGe 4
  let nH := G0.vertices.length
  let c := (nH - 1).bits.length
  ⟨singleSwitchHybrid G0 3, 1 / (2 * (c : ℚ)), [⟨0, 1, 1⟩], 0⟩

/-- Polynomial-time reduction from `RXC3Scaled 1 1024` to `RRP3Switched H σ Cμ`
  (`thm:3switchedRRP`). -/
@[expose]
def threeSwitchedReduction (H : PolyGraphFamily) (x : RXC3Instance) : RRPInstance :=
  if !(RXC3.wellFormedBool x && decide (1024 ≤ x.n)) then
    threeSwitchedNo H
  else
    let n := x.n
    let d := (n - 1).bits.length
    let reqN := tsNodeCount d n
    let GH := H.firstGraphGe reqN
    let E'' := tsEdgesDoublePrime x d
    let α : ℚ := (4 * n * d : ℚ)
    let μ : ℚ := 1 / (2 * (d : ℚ))
    let demandsE'' : List Demand := E''.map fun e => ⟨e.1, e.2, α⟩
    let demandsRoot : List Demand := (List.range (3 * n)).map fun i => ⟨0, tsElemNode d i, 1⟩
    let κ : ℚ := μ * α * (E''.length : ℚ) + 3 * μ * (n : ℚ) * ((d : ℚ) + 3)
    ⟨singleSwitchHybrid GH 3, μ, demandsE'' ++ demandsRoot, κ⟩

theorem tsTreeNode_eq (t : ℕ) : tsTreeNode t = t - 1 := rfl
theorem tsLeafNode_eq (d i : ℕ) : tsLeafNode d i = tsTreeNode (2 ^ d + i) := rfl
theorem tsElemNode_eq (d i : ℕ) : tsElemNode d i = (2 * 2 ^ d - 1) + i := rfl
theorem tsClauseNode_eq (d n j t : ℕ) :
    tsClauseNode d n j t = (2 * 2 ^ d - 1) + 3 * n + 3 * j + t := rfl
theorem tsGreyTarget_eq (d n g : ℕ) :
    tsGreyTarget d n g =
      if g == 0 then 0 else if g ≤ n then tsLeafNode d (g - 1)
      else tsClauseNode d n (g - n - 1) 0 := rfl
theorem tsGreyGad_eq (d n g t : ℕ) :
    tsGreyGad d n g t = (2 * 2 ^ d - 1) + 12 * n + 5 * g + t := rfl
theorem tsWhiteGad_eq (d n w t : ℕ) :
    tsWhiteGad d n w t = (2 * 2 ^ d - 1) + 32 * n + 5 + 4 * w + t := rfl
theorem tsNodeCount_eq (d n : ℕ) : tsNodeCount d n = 6 * 2 ^ d + 28 * n + 4 := rfl

theorem tsEdgesDoublePrime_eq (x : RXC3Instance) (d : ℕ) :
    tsEdgesDoublePrime x d =
      let n := x.n
      ((List.range (2 ^ d - 1)).flatMap fun k =>
        [(tsTreeNode (k + 1), tsTreeNode (2 * (k + 1))),
         (tsTreeNode (k + 1), tsTreeNode (2 * (k + 1) + 1))]) ++
      ((List.range (3 * n)).flatMap fun j =>
        [(tsClauseNode d n j 0, tsClauseNode d n j 1),
         (tsClauseNode d n j 1, tsClauseNode d n j 2)]) ++
      ((List.range (3 * n)).flatMap fun j =>
        let c := x.clauses.getD j []
        [(tsClauseNode d n j 0, tsElemNode d (c.getD 0 0)),
         (tsClauseNode d n j 2, tsElemNode d (c.getD 1 0)),
         (tsClauseNode d n j 2, tsElemNode d (c.getD 2 0))]) ++
      ((List.range (4 * n + 1)).flatMap fun g =>
        let gn := tsGreyTarget d n g
        [(gn, tsGreyGad d n g 0), (tsGreyGad d n g 0, tsGreyGad d n g 1),
         (tsGreyGad d n g 0, tsGreyGad d n g 4), (tsGreyGad d n g 1, tsGreyGad d n g 2),
         (tsGreyGad d n g 1, tsGreyGad d n g 3), (tsGreyGad d n g 4, tsGreyGad d n g 2),
         (tsGreyGad d n g 4, tsGreyGad d n g 3), (tsGreyGad d n g 2, tsGreyGad d n g 3)]) ++
      ((List.range (2 ^ d - n)).flatMap fun w =>
        let wn := tsLeafNode d (n + w)
        [(wn, tsWhiteGad d n w 0), (wn, tsWhiteGad d n w 3),
         (tsWhiteGad d n w 0, tsWhiteGad d n w 1), (tsWhiteGad d n w 0, tsWhiteGad d n w 2),
         (tsWhiteGad d n w 3, tsWhiteGad d n w 1), (tsWhiteGad d n w 3, tsWhiteGad d n w 2),
         (tsWhiteGad d n w 1, tsWhiteGad d n w 2)]) := rfl

theorem threeSwitchedNo_eq (H : PolyGraphFamily) :
    threeSwitchedNo H =
      let G0 := H.firstGraphGe 4
      ⟨singleSwitchHybrid G0 3, 1 / (2 * ((G0.vertices.length - 1).bits.length : ℚ)),
        [⟨0, 1, 1⟩], 0⟩ := rfl

theorem threeSwitchedReduction_eq (H : PolyGraphFamily) (x : RXC3Instance) :
    threeSwitchedReduction H x =
      if !(RXC3.wellFormedBool x && decide (1024 ≤ x.n)) then threeSwitchedNo H
      else
        let n := x.n; let d := (n - 1).bits.length
        let GH := H.firstGraphGe (tsNodeCount d n)
        let E'' := tsEdgesDoublePrime x d
        let α : ℚ := (4 * n * d : ℚ); let μ : ℚ := 1 / (2 * (d : ℚ))
        ⟨singleSwitchHybrid GH 3, μ,
          (E''.map fun e => ⟨e.1, e.2, α⟩) ++ (List.range (3 * n)).map fun i => ⟨0, tsElemNode d i,
            1⟩,
          μ * α * (E''.length : ℚ) + 3 * μ * (n : ℚ) * ((d : ℚ) + 3)⟩ := rfl

/-! ### Helper lemmas: edge count, vertex degrees, potential function `ρ`, and `E''` uniqueness -/

theorem clog2_eq_bits_len (n : ℕ) : (n - 1).bits.length = Nat.clog 2 n := by
  cases n with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.size_eq_bits_len]
      have h1 : Nat.clog 2 (m + 2) ≤ (m + 1).size :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
          (by have := Nat.lt_size_self (m + 1); omega)
      have h2 : (m + 1).size ≤ Nat.clog 2 (m + 2) :=
        Nat.size_le.mpr (by have := Nat.le_pow_clog (by omega : 1 < 2) (m + 2); omega)
      exact le_antisymm h2 h1

theorem two_pow_clog2_bounds {n : ℕ} (hn : 2 ≤ n) :
    n ≤ 2 ^ (n - 1).bits.length ∧ 2 ^ (n - 1).bits.length < 2 * n := by
  rw [Nat.size_eq_bits_len]
  have h1 : n - 1 < 2 ^ (n - 1).size := Nat.lt_size_self (n - 1)
  have hsz : (n - 1).size = Nat.log 2 (n - 1) + 1 := Nat.size_eq_log_two_add_one (by omega)
  have hlog : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ (n - 1).size = 2 * 2 ^ Nat.log 2 (n - 1) := by
    rw [hsz, Nat.pow_succ, mul_comm]
  omega

theorem singleSwitchHybrid_config_of_deg_le_three {G : Graph} {n : ℕ}
    (hn : G.vertices.length = n) (E : List (ℕ × ℕ))
    (hE_lt : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (_hE_nodup : E.Nodup)
    (hdeg : ∀ v < n, (E.filter fun e => decide (e.1 = v ∨ e.2 = v)).length ≤ 3) :
    ∃ N : Finset (ℕ × ℕ), (singleSwitchHybrid G 3).IsConfiguration N ∧
      ∀ e ∈ E, (singleSwitchHybrid G 3).HasDynamicLink N e.1 e.2 := by
  classical
  let sw := (singleSwitchHybrid G 3).switchLinks
  have hsw_eq : sw = (List.range (3 * n)).map fun i => (i / 3, 0) := by
    have haux : ∀ k, (List.range k).flatMap (fun v => (List.range 3).map fun _ => (v, 0)) =
        (List.range (3 * k)).map fun i => (i / 3, 0) := by
      intro k; induction k with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ (n := m), List.flatMap_append, ih]
        have hr : List.range (3 * (m + 1)) =
            List.range (3 * m) ++ [3 * m, 3 * m + 1, 3 * m + 2] := by
          rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega,
            List.range_succ, List.range_succ, List.range_succ]
          simp [List.append_assoc]
        rw [hr, List.map_append]
        simp [show (3 * m) / 3 = m by omega, show (3 * m + 1) / 3 = m by omega,
          show (3 * m + 2) / 3 = m by omega]
    simp only [sw, singleSwitchHybrid_eq]
    rw [hn]
    exact haux n
  have hsw_len : sw.length = 3 * n := by simp [hsw_eq]
  have hsw_get : ∀ v < n, ∀ j < 3, sw.getD (3 * v + j) (0, 0) = (v, 0) := by
    intro v hv j hj
    rw [List.getD_eq_getElem _ _ (by omega : 3 * v + j < sw.length)]
    simp only [hsw_eq, List.getElem_map, List.getElem_range]
    exact Prod.ext (by omega) rfl
  let incList (v : ℕ) : List (ℕ × ℕ) := E.filter fun e => decide (e.1 = v ∨ e.2 = v)
  let portOf (v : ℕ) (e : ℕ × ℕ) : ℕ := 3 * v + (incList v).idxOf e
  let N : Finset (ℕ × ℕ) := E.toFinset.image fun e =>
    (min (portOf e.1 e) (portOf e.2 e), max (portOf e.1 e) (portOf e.2 e))
  have hport_idx : ∀ v < n, ∀ e ∈ E, e.1 = v ∨ e.2 = v → (incList v).idxOf e < 3 :=
    fun v hv e he hinc =>
    lt_of_lt_of_le (List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨he,
      decide_eq_true hinc⟩)) (hdeg v hv)
  refine ⟨N, ⟨fun q hq => ?_, fun q1 hq1 q2 hq2 hne => ?_⟩, fun e he => ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    rw [List.mem_toFinset] at he
    have he_lt := hE_lt e he
    have hi1 := hport_idx e.1 he_lt.1 e he (Or.inl rfl)
    have hi2 := hport_idx e.2 he_lt.2.1 e he (Or.inr rfl)
    have hpne : portOf e.1 e ≠ portOf e.2 e := by dsimp [portOf]; omega
    have hg1 : (singleSwitchHybrid G 3).switchLinks.getD (portOf e.1 e) (0, 0) = (e.1, 0) :=
      hsw_get e.1 he_lt.1 _ hi1
    have hg2 : (singleSwitchHybrid G 3).switchLinks.getD (portOf e.2 e) (0, 0) = (e.2, 0) :=
      hsw_get e.2 he_lt.2.1 _ hi2
    have hlen' : (singleSwitchHybrid G 3).switchLinks.length = 3 * n := hsw_len
    refine ⟨by omega, by rw [hlen']; dsimp only [portOf]; omega, ?_⟩
    rcases le_total (portOf e.1 e) (portOf e.2 e) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, hg1, hg2]
    · rw [min_eq_right hle, max_eq_left hle, hg1, hg2]
  · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.mp hq2
    rw [List.mem_toFinset] at he1 he2
    have he12 : e1 ≠ e2 := fun h => hne (by rw [h])
    have hlt1 := hE_lt e1 he1; have hlt2 := hE_lt e2 he2
    have hdisj : ∀ a b, (a = e1.1 ∨ a = e1.2) → (b = e2.1 ∨ b = e2.2) →
        portOf a e1 ≠ portOf b e2 := by
      intro a b ha hb hpeq
      have hi1 := hport_idx a (by rcases ha with rfl | rfl <;> omega) e1 he1
        (by rcases ha with rfl | rfl <;> simp)
      have hi2 := hport_idx b (by rcases hb with rfl | rfl <;> omega) e2 he2
        (by rcases hb with rfl | rfl <;> simp)
      have hab : a = b := by dsimp [portOf] at hpeq; omega
      subst hab
      have hidx : (incList a).idxOf e1 = (incList a).idxOf e2 := by dsimp [portOf] at hpeq; omega
      exact he12 ((List.idxOf_inj (List.mem_filter.mpr ⟨he1,
        decide_eq_true (by rcases ha with rfl | rfl <;> simp)⟩)).mp hidx)
    have h11 := hdisj e1.1 e2.1 (Or.inl rfl) (Or.inl rfl)
    have h12 := hdisj e1.1 e2.2 (Or.inl rfl) (Or.inr rfl)
    have h21 := hdisj e1.2 e2.1 (Or.inr rfl) (Or.inl rfl)
    have h22 := hdisj e1.2 e2.2 (Or.inr rfl) (Or.inr rfl)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  · have he_lt := hE_lt e he
    have hi1 := hport_idx e.1 he_lt.1 e he (Or.inl rfl)
    have hi2 := hport_idx e.2 he_lt.2.1 e he (Or.inr rfl)
    refine ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he), ?_⟩
    have hg1 : (singleSwitchHybrid G 3).switchLinks.getD (portOf e.1 e) (0, 0) = (e.1, 0) :=
      hsw_get e.1 he_lt.1 _ hi1
    have hg2 : (singleSwitchHybrid G 3).switchLinks.getD (portOf e.2 e) (0, 0) = (e.2, 0) :=
      hsw_get e.2 he_lt.2.1 _ hi2
    rcases le_total (portOf e.1 e) (portOf e.2 e) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, hg1, hg2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [min_eq_right hle, max_eq_left hle, hg1, hg2]; exact Or.inr ⟨rfl, rfl⟩

/-- Potential function `ρ` on vertices of `H(N)` proving `dist_N(r, x_i) ≥ d + 3` in 15 lines! -/
@[expose]
def tsPotential (d n v : ℕ) : ℕ :=
  if v < 2 * 2 ^ d - 1 then
    (v + 1).bits.length - 1
  else if v < (2 * 2 ^ d - 1) + 3 * n then
    d + 3
  else if v < (2 * 2 ^ d - 1) + 12 * n then
    let offset := v - ((2 * 2 ^ d - 1) + 3 * n)
    if offset % 3 == 1 then d + 1 else d + 2
  else if v < (2 * 2 ^ d - 1) + 32 * n + 5 then
    let g := (v - ((2 * 2 ^ d - 1) + 12 * n)) / 5
    if g == 0 then 0
    else if g ≤ n then d
    else d + 2
  else if v < tsNodeCount d n then
    d
  else
    d + 1

theorem tsPotential_eq (d n v : ℕ) :
    tsPotential d n v =
      if v < 2 * 2 ^ d - 1 then (v + 1).bits.length - 1
      else if v < (2 * 2 ^ d - 1) + 3 * n then d + 3
      else if v < (2 * 2 ^ d - 1) + 12 * n then
        if (v - ((2 * 2 ^ d - 1) + 3 * n)) % 3 == 1 then d + 1 else d + 2
      else if v < (2 * 2 ^ d - 1) + 32 * n + 5 then
        let g := (v - ((2 * 2 ^ d - 1) + 12 * n)) / 5
        if g == 0 then 0 else if g ≤ n then d else d + 2
      else if v < tsNodeCount d n then d
      else d + 1 := rfl

theorem tsPotential_root (d n : ℕ) (hd : 1 ≤ d) : tsPotential d n 0 = 0 := by
  have h1 : 0 < 2 * 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  simp [tsPotential, h1]

theorem tsPotential_elem (d n i : ℕ) (hi : i < 3 * n) :
    tsPotential d n (tsElemNode d i) = d + 3 := by
  unfold tsPotential tsElemNode
  have h1 : ¬ (2 * 2 ^ d - 1 + i < 2 * 2 ^ d - 1) := by omega
  have h2 : 2 * 2 ^ d - 1 + i < 2 * 2 ^ d - 1 + 3 * n := by omega
  simp [h1, h2]

theorem tsPotential_leaf (d n i : ℕ) (hd : 1 ≤ d) (hi : i < 2 ^ d) :
    tsPotential d n (tsLeafNode d i) = d := by
  unfold tsPotential tsLeafNode tsTreeNode
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hlt : 2 ^ d + i - 1 < 2 * 2 ^ d - 1 := by omega
  simp only [hlt, ↓reduceIte]
  have hadd : 2 ^ d + i - 1 + 1 = 2 ^ d + i := by omega
  rw [hadd, Nat.size_eq_bits_len]
  have hsz : (2 ^ d + i).size = d + 1 := by
    rw [ths_size_eq_log2 (by omega), Nat.log2_eq_log_two]
    have hlog : Nat.log 2 (2 ^ d + i) = d := by
      have hlt2 : 2 ^ d + i < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hlt2))
        (Nat.le_log_of_pow_le (by omega) (by omega))
    omega
  omega

theorem tsPotential_tree (d n t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < 2 * 2 ^ d) :
    tsPotential d n (tsTreeNode t) = t.bits.length - 1 := by
  unfold tsPotential tsTreeNode
  have hlt : t - 1 < 2 * 2 ^ d - 1 := by omega
  simp only [hlt, ↓reduceIte, show t - 1 + 1 = t by omega]

theorem tsPotential_clause (d n j t : ℕ) (hj : j < 3 * n) (ht : t < 3) :
    tsPotential d n (tsClauseNode d n j t) = if t = 1 then d + 1 else d + 2 := by
  unfold tsPotential tsClauseNode
  have h1 : ¬ (2 * 2 ^ d - 1 + 3 * n + 3 * j + t < 2 * 2 ^ d - 1) := by omega
  have h2 : ¬ (2 * 2 ^ d - 1 + 3 * n + 3 * j + t < 2 * 2 ^ d - 1 + 3 * n) := by omega
  have h3 : 2 * 2 ^ d - 1 + 3 * n + 3 * j + t < 2 * 2 ^ d - 1 + 12 * n := by omega
  have hmod : (2 * 2 ^ d - 1 + 3 * n + 3 * j + t - (2 * 2 ^ d - 1 + 3 * n)) % 3 = t := by omega
  simp only [h1, h2, h3, ↓reduceIte, hmod, beq_iff_eq]

theorem tsPotential_greyGad (d n g t : ℕ) (hg : g < 4 * n + 1) (ht : t < 5) :
    tsPotential d n (tsGreyGad d n g t) =
      if g == 0 then 0 else if g ≤ n then d else d + 2 := by
  unfold tsPotential tsGreyGad
  have h1 : ¬ (2 * 2 ^ d - 1 + 12 * n + 5 * g + t < 2 * 2 ^ d - 1) := by omega
  have h2 : ¬ (2 * 2 ^ d - 1 + 12 * n + 5 * g + t < 2 * 2 ^ d - 1 + 3 * n) := by omega
  have h3 : ¬ (2 * 2 ^ d - 1 + 12 * n + 5 * g + t < 2 * 2 ^ d - 1 + 12 * n) := by omega
  have h4 : 2 * 2 ^ d - 1 + 12 * n + 5 * g + t < 2 * 2 ^ d - 1 + 32 * n + 5 := by omega
  have hdiv : (2 * 2 ^ d - 1 + 12 * n + 5 * g + t - (2 * 2 ^ d - 1 + 12 * n)) / 5 = g := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte, hdiv]

theorem tsPotential_whiteGad (d n w t : ℕ) (hn : n ≤ 2 ^ d) (hw : w < 2 ^ d - n)
    (ht : t < 4) : tsPotential d n (tsWhiteGad d n w t) = d := by
  unfold tsPotential tsWhiteGad tsNodeCount
  have h1 : ¬ (2 * 2 ^ d - 1 + 32 * n + 5 + 4 * w + t < 2 * 2 ^ d - 1) := by omega
  have h2 : ¬ (2 * 2 ^ d - 1 + 32 * n + 5 + 4 * w + t < 2 * 2 ^ d - 1 + 3 * n) := by omega
  have h3 : ¬ (2 * 2 ^ d - 1 + 32 * n + 5 + 4 * w + t < 2 * 2 ^ d - 1 + 12 * n) := by omega
  have h4 : ¬ (2 * 2 ^ d - 1 + 32 * n + 5 + 4 * w + t < 2 * 2 ^ d - 1 + 32 * n + 5) := by omega
  have h5 : 2 * 2 ^ d - 1 + 32 * n + 5 + 4 * w + t < 6 * 2 ^ d + 28 * n + 4 := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]

/-- **Claim 1** (`clm:3switched1`): Every edge of `E''` is necessarily a dynamic link in any
witnessing configuration `N` for `threeSwitchedReduction H x` when `x` is well-formed with
`n ≥ 1024`. -/
theorem claim_3switched1 {H : PolyGraphFamily} {σ : WithTop ℕ} {x : RXC3Instance}
    (hWF : x.IsWellFormed) (hn1024 : 1024 ≤ x.n)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (_hN : (threeSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (threeSwitchedReduction H x).demands,
      FlowPath.IsValid (threeSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (threeSwitchedReduction H x) φ ≤
      (threeSwitchedReduction H x).kappa) :
    ∀ e ∈ tsEdgesDoublePrime x (x.n - 1).bits.length,
      (threeSwitchedReduction H x).network.HasDynamicLink N e.1 e.2 := by
  have hok : (RXC3.wellFormedBool x && decide (1024 ≤ x.n)) = true := by
    simp [(RXC3.wellFormedBool_eq_true_iff x).mpr hWF, hn1024]
  set n := x.n
  set d := (n - 1).bits.length
  have hred : threeSwitchedReduction H x =
      ⟨singleSwitchHybrid (H.firstGraphGe (tsNodeCount d n)) 3,
       1 / (2 * (d : ℚ)),
       (tsEdgesDoublePrime x d).map (fun e => ⟨e.1, e.2, (4 * n * d : ℚ)⟩) ++
         (List.range (3 * n)).map (fun i => ⟨0, tsElemNode d i, 1⟩),
       1 / (2 * (d : ℚ)) * (4 * n * d : ℚ) * ((tsEdgesDoublePrime x d).length : ℚ) +
         3 * (1 / (2 * (d : ℚ))) * (n : ℚ) * ((d : ℚ) + 3)⟩ := by
    unfold threeSwitchedReduction
    rw [hok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, n, d]
  rw [hred] at hφ hcost ⊢
  set G := singleSwitchHybrid (H.firstGraphGe (tsNodeCount d n)) 3
  set μ : ℚ := 1 / (2 * (d : ℚ))
  set α : ℚ := (4 * n * d : ℚ)
  have hd10 : 10 ≤ d := by
    have hpow : 1024 ≤ 2 ^ d := hn1024.trans (two_pow_clog2_bounds (by omega)).1
    by_contra hlt; push Not at hlt
    have : 2 ^ d ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hμ_pos : 0 < μ := by positivity
  have h2μ_lt1 : 2 * μ < 1 := by
    dsimp [μ]
    rw [show 2 * (1 / (2 * (d : ℚ))) = 1 / (d : ℚ) by field_simp]
    exact (div_lt_one hd_pos).mpr (by exact_mod_cast (show 1 < d by omega))
  -- Every edge in `E''` has distinct endpoints
  have hE''_ne : ∀ e ∈ tsEdgesDoublePrime x d, e.1 ≠ e.2 := by
    intro e he
    have hpow_ge : n ≤ 2 ^ d := (two_pow_clog2_bounds (by omega)).1
    simp only [tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (((⟨k, hk, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩) | ⟨j, hj, rfl | rfl | rfl⟩) |
        ⟨g, hg, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩) |
        ⟨w, hw, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
    all_goals
      dsimp only [tsTreeNode, tsLeafNode, tsElemNode, tsClauseNode, tsGreyTarget, tsGreyGad,
        tsWhiteGad]
      first
      | omega
      | (have hc := hWF.2.2.2.1 (x.clauses.getD j [])
          (ths_getD_mem_of_lt (by rw [hWF.2.1]; omega));
         have hlen_c := hc.1
         have h0 := hc.2.2 _
           (ths_getD_mem_of_lt (d := 0) (by omega : 0 < (x.clauses.getD j []).length));
         have h1 := hc.2.2 _
           (ths_getD_mem_of_lt (d := 0) (by omega : 1 < (x.clauses.getD j []).length));
         have h2 := hc.2.2 _
           (ths_getD_mem_of_lt (d := 0) (by omega : 2 < (x.clauses.getD j []).length));
         omega)
      | (split_ifs <;> omega)
  -- Helper: any valid path between distinct nodes has weight `≥ μ`, and `≥ 2μ` if no dynamic link!
  have hstep_ge : ∀ a b p, FlowPath.IsValid G N a b p → a ≠ b →
      μ ≤ FlowPath.weight G μ a p ∧ (¬ G.HasDynamicLink N a b →
        2 * μ ≤ FlowPath.weight G μ a p) := by
    intro a b p hp hne
    have hstat1 : ∀ e ∈ G.staticLinks, e.weight = 1 := fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (ths_mem_of_mem_eraseDupsBy he); rfl
    have hsw1 : ∀ u v, (∃ w, G.HasStaticLink u v w) → (G.staticLinkWeight? u v).getD 0 = 1 := by
      rintro u v ⟨_, e, he, hab, rfl⟩
      simp only [HybridNetwork.staticLinkWeight?_eq]
      have hsome : (G.staticLinks.find? fun e =>
          (e.u == u && e.v == v) || (e.u == v && e.v == u)).isSome = true :=
        List.find?_isSome.mpr ⟨e, he, by rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]⟩
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
      rw [he', Option.map_some, hstat1 e' (List.mem_of_find?_eq_some he')]; rfl
    have hnn : ∀ cur q, FlowPath.IsValid G N cur b q → 0 ≤ FlowPath.weight G μ cur q := by
      intro cur q hq
      induction q generalizing cur with
      | nil => simp
      | cons s rest ih =>
        cases hs : s.isDynamic <;> simp only [FlowPath.isValid_cons,
          FlowPath.weight_cons, hs,
          Bool.false_eq_true, ↓reduceIte] at hq ⊢
        · rw [hsw1 cur s.next hq.1]; exact add_nonneg zero_le_one (ih s.next hq.2)
        · exact add_nonneg (le_of_lt hμ_pos) (ih s.next hq.2)
    cases p with
    | nil => exact absurd hp hne
    | cons s0 rest =>
      cases hs0 : s0.isDynamic <;> simp only [FlowPath.isValid_cons,
        FlowPath.weight_cons, hs0,
        Bool.false_eq_true, ↓reduceIte] at hp ⊢
      · rw [hsw1 a s0.next hp.1]; have := hnn s0.next rest hp.2
        exact ⟨by linarith, fun _ => by linarith⟩
      · obtain ⟨hd0, hr⟩ := hp
        have := hnn s0.next rest hr
        refine ⟨by linarith, fun hnod => ?_⟩
        have hsne : s0.next ≠ b := fun h => hnod (h ▸ hd0)
        cases rest with
        | nil => exact absurd hr hsne
        | cons s1 rest' =>
          cases hs1 : s1.isDynamic <;> simp only [FlowPath.isValid_cons,
            FlowPath.weight_cons, hs1,
            Bool.false_eq_true, ↓reduceIte] at hr ⊢
          · rw [hsw1 s0.next s1.next hr.1]; have := hnn s1.next rest' hr.2; linarith
          · have := hnn s1.next rest' hr.2; linarith
  -- Suppose some `e0 ∈ E''` is NOT a dynamic link → contradiction with `hcost`!
  intro e0 he0
  by_contra hnod
  obtain ⟨L1, L2, hL_eq⟩ := List.append_of_mem he0
  have hsum_const : ∀ (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℚ) (c : ℚ), (∀ e ∈ L, c ≤ f e) →
      (L.length : ℚ) * c ≤ (L.map f).sum := by
    intro L f c h
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have := h a List.mem_cons_self; have :=
        ih fun e he => h e (List.mem_cons_of_mem _ he); linarith
  have hE''_lb : μ * α * ((tsEdgesDoublePrime x d).length : ℚ) + μ * α ≤
      (((tsEdgesDoublePrime x d).map fun e => (⟨e.1, e.2, α⟩ : Demand)).map fun dm =>
        dm.amount * FlowPath.weight G μ dm.u (φ dm.u dm.v)).sum := by
    rw [hL_eq, List.map_append, List.map_append, List.sum_append, List.map_cons, List.map_cons,
      List.sum_cons, List.map_map, List.map_map]
    have h1 := hsum_const L1 (fun e => α * FlowPath.weight G μ e.1 (φ e.1 e.2))
      (μ * α) fun e he => by
      have hem := hL_eq ▸ List.mem_append_left _ he
      have hdm : (⟨e.1, e.2, α⟩ : Demand) ∈
          (tsEdgesDoublePrime x d).map (fun e => (⟨e.1, e.2, α⟩ : Demand)) ++
          (List.range (3 * n)).map (fun i => (⟨0, tsElemNode d i, 1⟩ : Demand)) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨e, hem, rfl⟩)
      have hge := (hstep_ge e.1 e.2 _ (hφ _ hdm).1 (hE''_ne e hem)).1
      have hα_nn : 0 ≤ α := by positivity
      nlinarith only [hge, hα_nn]
    have h2 := hsum_const L2 (fun e => α * FlowPath.weight G μ e.1 (φ e.1 e.2))
      (μ * α) fun e he => by
      have hem := hL_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ he)
      have hdm : (⟨e.1, e.2, α⟩ : Demand) ∈
          (tsEdgesDoublePrime x d).map (fun e => (⟨e.1, e.2, α⟩ : Demand)) ++
          (List.range (3 * n)).map (fun i => (⟨0, tsElemNode d i, 1⟩ : Demand)) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨e, hem, rfl⟩)
      have hge := (hstep_ge e.1 e.2 _ (hφ _ hdm).1 (hE''_ne e hem)).1
      have hα_nn : 0 ≤ α := by positivity
      nlinarith only [hge, hα_nn]
    have h0 : 2 * μ * α ≤ α * FlowPath.weight G μ e0.1 (φ e0.1 e0.2) := by
      have hdm : (⟨e0.1, e0.2, α⟩ : Demand) ∈
          (tsEdgesDoublePrime x d).map (fun e => (⟨e.1, e.2, α⟩ : Demand)) ++
          (List.range (3 * n)).map (fun i => (⟨0, tsElemNode d i, 1⟩ : Demand)) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨e0, he0, rfl⟩)
      have hge := (hstep_ge e0.1 e0.2 _ (hφ _ hdm).1 (hE''_ne e0 he0)).2 hnod
      have hα_nn : 0 ≤ α := by positivity
      nlinarith only [hge, hα_nn]
    have hlen : L1.length + L2.length + 1 = (tsEdgesDoublePrime x d).length := by
      have := congrArg List.length hL_eq; simp only [List.length_append,
        List.length_cons] at this; omega
    have hcast : (L1.length : ℚ) + (L2.length : ℚ) + 1 = ((tsEdgesDoublePrime x d).length : ℚ) := by
      exact_mod_cast hlen
    dsimp only [Function.comp_def] at h1 h2 ⊢
    have hmul : μ * α * ((L1 ++ e0 :: L2).length : ℚ) =
        (L1.length : ℚ) * (μ * α) + (L2.length : ℚ) * (μ * α) + μ * α := by
      rw [← hL_eq, ← hcast]; ring
    linarith only [h1, h2, h0, hmul]
  have hroot_nn : 0 ≤
    (((List.range (3 * n)).map fun i => (⟨0, tsElemNode d i, 1⟩ : Demand)).map fun dm =>
      dm.amount * FlowPath.weight G μ dm.u (φ dm.u dm.v)).sum := by
    refine List.sum_nonneg fun q hq => ?_
    obtain ⟨dm, hdm, rfl⟩ := List.mem_map.mp hq
    have hmem : dm ∈
        (tsEdgesDoublePrime x d).map (fun e => (⟨e.1, e.2, α⟩ : Demand)) ++
        (List.range (3 * n)).map (fun i => (⟨0, tsElemNode d i, 1⟩ : Demand)) :=
      List.mem_append_right _ hdm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hdm
    have hne : (0 : ℕ) ≠ tsElemNode d i := by
      unfold tsElemNode
      have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega
    have hge := (hstep_ge 0 _ _ (hφ _ hmem).1 hne).1
    dsimp only; rw [one_mul]; linarith
  simp only [totalWorkloadCost_eq] at hcost
  rw [List.map_append, List.sum_append] at hcost
  -- Contradiction: `μ * α = 2 n > 3 n (d + 3) / (2 d)` since `d ≥ 10`!
  have hcontra : 3 * μ * (n : ℚ) * ((d : ℚ) + 3) < μ * α := by
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    have hd_ge10 : (10 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd10
    dsimp [μ, α]
    have h1 : 3 * (1 / (2 * (d : ℚ))) * (n : ℚ) * ((d : ℚ) + 3) =
        (n : ℚ) * (3 * ((d : ℚ) + 3)) / (2 * (d : ℚ)) := by ring
    have h2 : 1 / (2 * (d : ℚ)) * (4 * (n : ℚ) * (d : ℚ)) = 2 * (n : ℚ) := by field_simp; ring
    rw [h1, h2]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Tree walk from root `0 = tsTreeNode 1` down to `tsTreeNode t` (`1 ≤ t < 2^(d+1)`) of length
`t.bits.length - 1` using only tree edges of `E''`. -/
theorem tsTree_walk {x : RXC3Instance} {d : ℕ} {G : HybridNetwork} {N : Finset (ℕ × ℕ)}
    (hdyn : ∀ e ∈ tsEdgesDoublePrime x d, G.HasDynamicLink N e.1 e.2)
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < 2 * 2 ^ d) :
    ∃ p : List AugmentedStep,
      FlowPath.IsValid G N 0 (tsTreeNode t) p ∧
      (∀ s ∈ p, s.isDynamic = true) ∧
      FlowPath.alternations p = 0 ∧
      p.length = t.bits.length - 1 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht_eq : t = 1
    · subst ht_eq
      exact ⟨[], rfl, (fun _ h => by cases h), rfl, by decide⟩
    · have hhalf1 : 1 ≤ t / 2 := by omega
      have hhalf2 : t / 2 < 2 * 2 ^ d := by omega
      have hhalf_lt : t / 2 < t := by omega
      obtain ⟨p, hv, hall, halt, hlen⟩ := ih (t / 2) hhalf_lt hhalf1 hhalf2
      have hedge : (tsTreeNode (t / 2), tsTreeNode t) ∈ tsEdgesDoublePrime x d := by
        simp only [tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; left; left; left
        refine ⟨t / 2 - 1, by omega, ?_⟩
        by_cases hpar : t % 2 = 0
        · left; simp [show t / 2 - 1 + 1 = t / 2 by omega, show 2 * (t / 2) = t by omega]
        · right; simp [show t / 2 - 1 + 1 = t / 2 by omega, show 2 * (t / 2) + 1 = t by omega]
      have hstep : G.HasDynamicLink N (tsTreeNode (t / 2)) (tsTreeNode t) := hdyn _ hedge
      have hval_app : ∀ a b c w1 w2, FlowPath.IsValid G N a b w1 → FlowPath.IsValid G N b c w2 →
          FlowPath.IsValid G N a c (w1 ++ w2) := by
        intro a b c w1 w2 h1 h2
        induction w1 generalizing a with
        | nil => simp only [FlowPath.isValid_nil] at h1; subst h1; exact h2
        | cons s rs ihr => exact ⟨h1.1, ihr s.next h1.2⟩
      refine ⟨p ++ [⟨tsTreeNode t, true⟩], hval_app _ _ _ p [⟨tsTreeNode t, true⟩] hv ⟨hstep, rfl⟩,
        fun s hs => by
          rcases List.mem_append.mp hs with h | h
          · exact hall s h
          · simp only [List.mem_singleton] at h; subst h; rfl,
        ?_, ?_⟩
      · clear hv hstep hval_app hlen ih hedge
        induction p with
        | nil => rfl
        | cons s1 rs ihp =>
          cases rs with
          | nil =>
            have hs1 := hall s1 List.mem_cons_self
            simp [ hs1]
          | cons s2 rs' =>
            have hs1 := hall s1 List.mem_cons_self
            have hs2 := hall s2 (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [List.cons_append, FlowPath.alternations_cons_cons, hs1, hs2,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add] at halt ⊢
            exact ihp (fun z hz => hall z (List.mem_cons_of_mem _ hz)) halt
      · rw [List.length_append, List.length_singleton, hlen]
        have hbits : t.bits.length = (t / 2).bits.length + 1 := by
          rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len, ths_size_eq_log2 (by omega),
            ths_size_eq_log2 (by omega), Nat.log2_eq_log_two, Nat.log2_eq_log_two]
          have := Nat.log_div_base (b := 2) (n := t)
          have hlog : 1 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by omega) (by omega)
          omega
        have hpos : 1 ≤ (t / 2).bits.length := by
          rw [Nat.size_eq_bits_len, ths_size_eq_log2 (by omega)]; omega
        omega

private theorem ts_pow2_polyTime :
    ComputableInPolyTime (fun n : ℕ => 2 ^ (n - 1).bits.length) encUnary encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => if p.1 ≤ p.2 then p.2 else 2 * p.2)
      (encPair encUnary encUnary) encUnary := by
    convert ComputableInPolyTime.ite (unary_le' (fst' id') (snd' id')) (snd' id')
      (unary_mul' (const 2) (snd' id')) using 1
    funext p; simp
  have hiter := ComputableInPolyTime.iterateWith (par := id) (count := id)
    (init := fun _ => 1) (step := fun n acc => if n ≤ acc then acc else 2 * acc)
    id' id' (const 1) hstep (bound := fun n => 2 * n + 2)
    (by simpa [encUnary_apply] using ((PolyBounded.const 2).mul PolyBounded.self).add (.const 2))
    (fun n i hi => by
      have hbound : ∀ k, ((fun acc => if n ≤ acc then acc else 2 * acc)^[k] 1) ≤
          2 * n + 2 := by
        intro k; induction k with
        | zero => simp
        | succ k ihk => rw [Function.iterate_succ_apply']; split_ifs with h <;> omega
      simpa [encUnary_apply] using hbound i)
  convert hiter using 1
  funext n; dsimp only [id]
  have hspec : ∀ k, (fun acc => if n ≤ acc then acc else 2 * acc)^[k] 1 =
      2 ^ min k ((n - 1).bits.length) := by
    intro k; induction k with
    | zero => simp
    | succ k ihk =>
      rw [Function.iterate_succ_apply', ihk]
      by_cases hlt : k < (n - 1).bits.length
      · have h2lt : 2 ^ k < n := by
          by_cases hn2 : 2 ≤ n
          · rw [Nat.size_eq_bits_len] at hlt
            have hsz := Nat.size_eq_log_two_add_one (by omega : n - 1 ≠ 0)
            have hlog := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0)
            have h2 : 2 ^ k ≤ 2 ^ Nat.log 2 (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · simp [show n - 1 = 0 by omega] at hlt
        rw [Nat.min_eq_left (le_of_lt hlt)]
        simp [show ¬ n ≤ 2 ^ k by omega, Nat.min_eq_left (Nat.succ_le_of_lt hlt),
          Nat.pow_succ, mul_comm]
      · have hge : (n - 1).bits.length ≤ k := by omega
        rw [Nat.min_eq_right hge, Nat.min_eq_right (by omega)]
        have hnle : n ≤ 2 ^ (n - 1).bits.length := by
          cases n with
          | zero => simp
          | succ m =>
            cases m with
            | zero => simp
            | succ r => exact (two_pow_clog2_bounds (by omega)).1
        simp [hnle]
  rw [hspec n, Nat.min_eq_right]
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le_self _).trans (Nat.sub_le n 1)

private theorem ts_div3_polyTime :
    ComputableInPolyTime (fun m : ℕ => m / 3) encUnary encUnary := by
  have hf : ComputableInPolyTime
      (fun m : ℕ => ((List.range m).filter fun i => decide (3 * i + 3 ≤ m)).length)
      encUnary encUnary :=
    (length_list encUnary).comp'
      (filterWithInput (range.comp' id')
        (unary_le' (unary_add' (unary_mul' (const 3) (snd' id')) (const 3)) (fst' id')))
  have heq : (fun m : ℕ => ((List.range m).filter fun i => decide (3 * i + 3 ≤ m)).length) =
      (fun m : ℕ => m / 3) := funext fun m => by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hfs : ((List.range m).filter fun i => decide (3 * i + 3 ≤ m)).toFinset =
        Finset.range (m / 3) := by
      ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq, Finset.mem_range]; omega
    rw [hfs, Finset.card_range]
  exact heq ▸ hf

private def tsNUn (x : RXC3Instance) : ℕ :=
  if RXC3.wellFormedBool x then x.clauses.length / 3 else 0

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat in
private theorem tsNUn_polyTime : ComputableInPolyTime tsNUn encRXC3 encUnary :=
  ComputableInPolyTime.ite RXC3.computableInPolyTime_wellFormedBool
    (ts_div3_polyTime.comp' ((length_list (encList encNat)).comp' (encRXC3_clauses_polyTime id')))
    (const 0)

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat in
private theorem ts_clauseNode_pt {α : Type} {enc : α ↪ List Bool} {d n j : α → ℕ}
    (hp2 : ComputableInPolyTime (fun x => 2 ^ d x) enc encNat)
    (hn : ComputableInPolyTime n enc encNat) (hj : ComputableInPolyTime j enc encNat) (t : ℕ) :
    ComputableInPolyTime (fun x => tsClauseNode (d x) (n x) (j x) t) enc encNat :=
  binary_add' (binary_add' (binary_add' (binary_sub' (binary_mul' (const 2) hp2) (const 1))
    (binary_mul' (const 3) hn)) (binary_mul' (const 3) hj)) (const t)

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat in
private theorem ts_greyGad_pt {α : Type} {enc : α ↪ List Bool} {d n g : α → ℕ}
    (hp2 : ComputableInPolyTime (fun x => 2 ^ d x) enc encNat)
    (hn : ComputableInPolyTime n enc encNat) (hg : ComputableInPolyTime g enc encNat) (t : ℕ) :
    ComputableInPolyTime (fun x => tsGreyGad (d x) (n x) (g x) t) enc encNat :=
  binary_add' (binary_add' (binary_add' (binary_sub' (binary_mul' (const 2) hp2) (const 1))
    (binary_mul' (const 12) hn)) (binary_mul' (const 5) hg)) (const t)

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat in
private theorem ts_whiteGad_pt {α : Type} {enc : α ↪ List Bool} {d n w : α → ℕ}
    (hp2 : ComputableInPolyTime (fun x => 2 ^ d x) enc encNat)
    (hn : ComputableInPolyTime n enc encNat) (hw : ComputableInPolyTime w enc encNat) (t : ℕ) :
    ComputableInPolyTime (fun x => tsWhiteGad (d x) (n x) (w x) t) enc encNat :=
  binary_add' (binary_add' (binary_add' (binary_add'
    (binary_sub' (binary_mul' (const 2) hp2) (const 1)) (binary_mul' (const 32) hn))
    (const 5)) (binary_mul' (const 4) hw)) (const t)

private lemma ts_n_pow2_polyTime :
    ComputableInPolyTime tsNUn encRXC3 encUnary ∧
    ComputableInPolyTime tsNUn encRXC3 encNat ∧
    ComputableInPolyTime (fun x => 2 ^ (tsNUn x - 1).bits.length) encRXC3 encUnary ∧
    ComputableInPolyTime (fun x => 2 ^ (tsNUn x - 1).bits.length) encRXC3 encNat := by
  have hn_un := tsNUn_polyTime
  have hpow_u := ts_pow2_polyTime.comp' hn_un
  exact ⟨hn_un, unary_to_binary.comp' hn_un, hpow_u, unary_to_binary.comp' hpow_u⟩

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem ts_treeClause_polyTime :
    ComputableInPolyTime (fun x : RXC3Instance =>
      let n := tsNUn x; let d := (n - 1).bits.length
      ((List.range (2 ^ d - 1)).flatMap fun k =>
        let t := k + 1
        [(tsTreeNode t, tsTreeNode (2 * t)), (tsTreeNode t, tsTreeNode (2 * t + 1))]) ++
      ((List.range (3 * n)).flatMap fun j =>
        [(tsClauseNode d n j 0, tsClauseNode d n j 1),
         (tsClauseNode d n j 1, tsClauseNode d n j 2)]) ++
      ((List.range (3 * n)).flatMap fun j =>
        let c := x.clauses.getD j []
        [(tsClauseNode d n j 0, tsElemNode d (c.getD 0 0)),
         (tsClauseNode d n j 2, tsElemNode d (c.getD 1 0)),
         (tsClauseNode d n j 2, tsElemNode d (c.getD 2 0))]))
      encRXC3 (encList (encPair encNat encNat)) := by
  have hcl := encRXC3_clauses_polyTime (id' (encIn := encRXC3))
  obtain ⟨hn_un, hn_b, hpow_u, hpow_b⟩ := ts_n_pow2_polyTime
  let encE := encPair encNat encNat; let encIn := encPair encRXC3 encUnary
  have htreeE : ComputableInPolyTime (fun x : RXC3Instance =>
      (List.range (2 ^ (tsNUn x - 1).bits.length - 1)).flatMap fun k =>
        let t := k + 1
        [(tsTreeNode t, tsTreeNode (2 * t)), (tsTreeNode t, tsTreeNode (2 * t + 1))])
      encRXC3 (encList encE) := by
    refine flatMapWithInput (range.comp' (unary_sub' hpow_u (const 1))) ?_
    have ht : ComputableInPolyTime (fun p : RXC3Instance × ℕ => p.2 + 1) encIn encNat :=
      binary_add' (unary_to_binary.comp' (snd' id')) (const 1)
    have h0 : ComputableInPolyTime (fun p : RXC3Instance × ℕ => tsTreeNode (p.2 + 1))
        encIn encNat := binary_sub' ht (const 1)
    have h1 : ComputableInPolyTime (fun p : RXC3Instance × ℕ => tsTreeNode (2 * (p.2 + 1)))
        encIn encNat := binary_sub' (binary_mul' (const 2) ht) (const 1)
    have h2 : ComputableInPolyTime (fun p : RXC3Instance × ℕ => tsTreeNode (2 * (p.2 + 1) + 1))
        encIn encNat := binary_sub' (binary_add' (binary_mul' (const 2) ht) (const 1)) (const 1)
    exact cons' (h0.prod h1) (cons' (h0.prod h2) (const []))
  have hclausePathE : ComputableInPolyTime (fun x : RXC3Instance =>
      let n := tsNUn x; let d := (n - 1).bits.length
      (List.range (3 * n)).flatMap fun j =>
        [(tsClauseNode d n j 0, tsClauseNode d n j 1),
         (tsClauseNode d n j 1, tsClauseNode d n j 2)]) encRXC3 (encList encE) := by
    refine flatMapWithInput (range.comp' (unary_mul' (const 3) hn_un)) ?_
    have hn1 := hn_b.comp' (fst' (id' (encIn := encIn)))
    have hp1 := hpow_b.comp' (fst' (id' (encIn := encIn)))
    have hj1 := unary_to_binary.comp' (snd' (id' (encIn := encIn)))
    have hc0 := ts_clauseNode_pt hp1 hn1 hj1 0; have hc1 := ts_clauseNode_pt hp1 hn1 hj1 1
    have hc2 := ts_clauseNode_pt hp1 hn1 hj1 2
    exact cons' (hc0.prod hc1) (cons' (hc1.prod hc2) (const []))
  have helemClauseE : ComputableInPolyTime (fun x : RXC3Instance =>
      let n := tsNUn x; let d := (n - 1).bits.length
      (List.range (3 * n)).flatMap fun j =>
        let c := x.clauses.getD j []
        [(tsClauseNode d n j 0, tsElemNode d (c.getD 0 0)),
         (tsClauseNode d n j 2, tsElemNode d (c.getD 1 0)),
         (tsClauseNode d n j 2, tsElemNode d (c.getD 2 0))]) encRXC3 (encList encE) := by
    refine flatMapWithInput (range.comp' (unary_mul' (const 3) hn_un)) ?_
    have hn1 := hn_b.comp' (fst' (id' (encIn := encIn)))
    have hp1 := hpow_b.comp' (fst' (id' (encIn := encIn)))
    have hj1 := unary_to_binary.comp' (snd' (id' (encIn := encIn)))
    have hc0 := ts_clauseNode_pt hp1 hn1 hj1 0; have hc2 := ts_clauseNode_pt hp1 hn1 hj1 2
    have hcj : ComputableInPolyTime (fun p : RXC3Instance × ℕ => p.1.clauses.getD p.2 [])
        encIn (encList encNat) := listGetDWithInput (hcl.comp' (fst' id')) (snd' id') []
    have h2m1 := binary_sub' (binary_mul' (const 2) hp1) (const 1)
    have he0 : ComputableInPolyTime
        (fun p : RXC3Instance × ℕ => tsElemNode (tsNUn p.1 - 1).bits.length
          ((p.1.clauses.getD p.2 []).getD 0 0)) encIn encNat :=
      binary_add' h2m1 (listGetDWithInput hcj (const 0) 0)
    have he1 : ComputableInPolyTime
        (fun p : RXC3Instance × ℕ => tsElemNode (tsNUn p.1 - 1).bits.length
          ((p.1.clauses.getD p.2 []).getD 1 0)) encIn encNat :=
      binary_add' h2m1 (listGetDWithInput hcj (const 1) 0)
    have he2 : ComputableInPolyTime
        (fun p : RXC3Instance × ℕ => tsElemNode (tsNUn p.1 - 1).bits.length
          ((p.1.clauses.getD p.2 []).getD 2 0)) encIn encNat :=
      binary_add' h2m1 (listGetDWithInput hcj (const 2) 0)
    exact cons' (hc0.prod he0) (cons' (hc2.prod he1) (cons' (hc2.prod he2) (const [])))
  exact listAppend' (listAppend' htreeE hclausePathE) helemClauseE

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem ts_greyE_polyTime :
    ComputableInPolyTime (fun x : RXC3Instance =>
      let n := tsNUn x; let d := (n - 1).bits.length
      (List.range (4 * n + 1)).flatMap fun g =>
        let gn := tsGreyTarget d n g
        let gz := tsGreyGad d n g 0; let ga := tsGreyGad d n g 1
        let gb := tsGreyGad d n g 2; let gc := tsGreyGad d n g 3
        let gd := tsGreyGad d n g 4
        [(gn, gz), (gz, ga), (gz, gd), (ga, gb), (ga, gc), (gd, gb), (gd, gc), (gb, gc)])
      encRXC3 (encList (encPair encNat encNat)) := by
  have hn_un := tsNUn_polyTime
  have hn_b : ComputableInPolyTime tsNUn encRXC3 encNat := unary_to_binary.comp' hn_un
  have hpow_b : ComputableInPolyTime (fun x => 2 ^ (tsNUn x - 1).bits.length) encRXC3 encNat :=
    unary_to_binary.comp' (ts_pow2_polyTime.comp' hn_un)
  let encE := encPair encNat encNat; let encIn := encPair encRXC3 encUnary
  refine flatMapWithInput (range.comp' (unary_add' (unary_mul' (const 4) hn_un) (const 1))) ?_
  have hn1_u := hn_un.comp' (fst' (id' (encIn := encIn)))
  have hn1 := hn_b.comp' (fst' (id' (encIn := encIn)))
  have hp1 := hpow_b.comp' (fst' (id' (encIn := encIn)))
  have hg1 := unary_to_binary.comp' (snd' (id' (encIn := encIn)))
  have hleaf : ComputableInPolyTime
      (fun p : RXC3Instance × ℕ => tsLeafNode (tsNUn p.1 - 1).bits.length (p.2 - 1))
      encIn encNat := binary_sub' (binary_add' hp1 (binary_sub' hg1 (const 1))) (const 1)
  have hcl0 := ts_clauseNode_pt hp1 hn1 (binary_sub' (binary_sub' hg1 hn1) (const 1)) 0
  have hgn : ComputableInPolyTime
      (fun p : RXC3Instance × ℕ => tsGreyTarget (tsNUn p.1 - 1).bits.length (tsNUn p.1) p.2)
      encIn encNat := by
    have h1 := ComputableInPolyTime.ite (unary_beq (snd' id') (const 0)) (const 0)
      (ComputableInPolyTime.ite (unary_le' (snd' id') hn1_u) hleaf hcl0)
    convert h1 using 1; funext p; simp [tsGreyTarget]
  have hgz := ts_greyGad_pt hp1 hn1 hg1 0; have hga := ts_greyGad_pt hp1 hn1 hg1 1
  have hgb := ts_greyGad_pt hp1 hn1 hg1 2; have hgc := ts_greyGad_pt hp1 hn1 hg1 3
  have hgd := ts_greyGad_pt hp1 hn1 hg1 4
  exact cons' (hgn.prod hgz) (cons' (hgz.prod hga) (cons' (hgz.prod hgd)
    (cons' (hga.prod hgb) (cons' (hga.prod hgc) (cons' (hgd.prod hgb)
      (cons' (hgd.prod hgc) (cons' (hgb.prod hgc) (const []))))))))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem ts_whiteE_polyTime :
    ComputableInPolyTime (fun x : RXC3Instance =>
      let n := tsNUn x; let d := (n - 1).bits.length
      (List.range (2 ^ d - n)).flatMap fun w =>
        let wn := tsLeafNode d (n + w)
        let wa := tsWhiteGad d n w 0; let wb := tsWhiteGad d n w 1
        let wc := tsWhiteGad d n w 2; let wd := tsWhiteGad d n w 3
        [(wn, wa), (wn, wd), (wa, wb), (wa, wc), (wd, wb), (wd, wc), (wb, wc)])
      encRXC3 (encList (encPair encNat encNat)) := by
  obtain ⟨hn_un, hn_b, hpow_u, hpow_b⟩ := ts_n_pow2_polyTime
  let encE := encPair encNat encNat; let encIn := encPair encRXC3 encUnary
  refine flatMapWithInput (range.comp' (unary_sub' hpow_u hn_un)) ?_
  have hn1 := hn_b.comp' (fst' (id' (encIn := encIn)))
  have hp1 := hpow_b.comp' (fst' (id' (encIn := encIn)))
  have hw1 := unary_to_binary.comp' (snd' (id' (encIn := encIn)))
  have hwn : ComputableInPolyTime
      (fun p : RXC3Instance × ℕ => tsLeafNode (tsNUn p.1 - 1).bits.length (tsNUn p.1 + p.2))
      encIn encNat := binary_sub' (binary_add' hp1 (binary_add' hn1 hw1)) (const 1)
  have hwa := ts_whiteGad_pt hp1 hn1 hw1 0; have hwb := ts_whiteGad_pt hp1 hn1 hw1 1
  have hwc := ts_whiteGad_pt hp1 hn1 hw1 2; have hwd := ts_whiteGad_pt hp1 hn1 hw1 3
  exact cons' (hwn.prod hwa) (cons' (hwn.prod hwd) (cons' (hwa.prod hwb)
    (cons' (hwa.prod hwc) (cons' (hwd.prod hwb) (cons' (hwd.prod hwc)
      (cons' (hwb.prod hwc) (const [])))))))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem ts_edgesDoublePrime_polyTime :
    ComputableInPolyTime (fun x : RXC3Instance =>
      tsEdgesDoublePrime ⟨tsNUn x, x.clauses⟩ (tsNUn x - 1).bits.length)
      encRXC3 (encList (encPair encNat encNat)) :=
  listAppend' (listAppend' ts_treeClause_polyTime ts_greyE_polyTime) ts_whiteE_polyTime

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat in
/-- Polynomial-time computability of `threeSwitchedReduction H`. -/
theorem computableInPolyTime_threeSwitchedReduction (H : PolyGraphFamily) :
    ComputableInPolyTime (threeSwitchedReduction H) encRXC3 encRRPInstance := by
  have hfirst := H.computableInPolyTime_firstGraphGe
  have hssh := computableInPolyTime_singleSwitchHybrid 3
  have hwf := RXC3.computableInPolyTime_wellFormedBool
  obtain ⟨hn_un, hn_b, hpow_u, hpow_b⟩ := ts_n_pow2_polyTime
  have hreq : ComputableInPolyTime (fun x : RXC3Instance =>
      tsNodeCount (tsNUn x - 1).bits.length (tsNUn x)) encRXC3 encUnary :=
    unary_add' (unary_add' (unary_mul' (const 6) hpow_u) (unary_mul' (const 28) hn_un)) (const 4)
  have hd_u : ComputableInPolyTime (fun x : RXC3Instance => (tsNUn x - 1).bits.length)
      encRXC3 encUnary := (length_bits.comp' natBits).comp' (binary_sub' hn_b (const 1))
  have hd_b : ComputableInPolyTime (fun x : RXC3Instance => (tsNUn x - 1).bits.length)
      encRXC3 encNat := unary_to_binary.comp' hd_u
  have hE''_pt := ts_edgesDoublePrime_polyTime
  have hcond : ComputableInPolyTime
      (fun x : RXC3Instance => !(RXC3.wellFormedBool x && decide (1024 ≤ x.n)))
      encRXC3 encBool :=
    bool_not.comp' (bool_and' hwf (binary_le' (const 1024) (encRXC3_n_polyTime id')))
  have hnet : ComputableInPolyTime (fun x : RXC3Instance =>
      singleSwitchHybrid (H.firstGraphGe (tsNodeCount (tsNUn x - 1).bits.length (tsNUn x))) 3)
      encRXC3 encHybridNetwork := hssh.comp' (hfirst.comp' hreq)
  have hnq : ComputableInPolyTime (fun x : RXC3Instance => (tsNUn x : ℚ)) encRXC3 encRat :=
    rat_natCast.comp' hn_b
  have hdq : ComputableInPolyTime (fun x : RXC3Instance => ((tsNUn x - 1).bits.length : ℚ))
      encRXC3 encRat := rat_natCast.comp' hd_b
  have hα : ComputableInPolyTime (fun x : RXC3Instance =>
      4 * (tsNUn x : ℚ) * ((tsNUn x - 1).bits.length : ℚ)) encRXC3 encRat :=
    rat_mul' (rat_mul' (const 4) hnq) hdq
  have hμ : ComputableInPolyTime (fun x : RXC3Instance =>
      1 / (2 * ((tsNUn x - 1).bits.length : ℚ))) encRXC3 encRat :=
    rat_div' (const 1) (rat_mul' (const 2) hdq)
  have hdemE'' : ComputableInPolyTime (fun x : RXC3Instance =>
      (tsEdgesDoublePrime ⟨tsNUn x, x.clauses⟩ (tsNUn x - 1).bits.length).map fun e =>
        (⟨e.1, e.2, 4 * (tsNUn x : ℚ) * ((tsNUn x - 1).bits.length : ℚ)⟩ : Demand))
      encRXC3 (encList encDemand) :=
    mapWithInput hE''_pt (encDemand_mk_polyTime (fst' (snd' id')) (snd' (snd' id'))
      (hα.comp' (fst' id')))
  have hdemRoot : ComputableInPolyTime (fun x : RXC3Instance =>
      (List.range (3 * tsNUn x)).map fun i =>
        (⟨0, tsElemNode (tsNUn x - 1).bits.length i, 1⟩ : Demand))
      encRXC3 (encList encDemand) :=
    mapWithInput (range.comp' (unary_mul' (const 3) hn_un))
      (encDemand_mk_polyTime (const 0)
        (binary_add' (binary_sub' (binary_mul' (const 2) (hpow_b.comp' (fst' id'))) (const 1))
          (unary_to_binary.comp' (snd' id'))) (const 1))
  have hdem := (listAppend encDemand).comp' (hdemE''.prod hdemRoot)
  have hE''_len_q : ComputableInPolyTime (fun x : RXC3Instance =>
      ((tsEdgesDoublePrime ⟨tsNUn x, x.clauses⟩ (tsNUn x - 1).bits.length).length : ℚ))
      encRXC3 encRat :=
    rat_natCast.comp' (unary_to_binary.comp' ((length_list (encPair encNat encNat)).comp' hE''_pt))
  have hκ := rat_add' (rat_mul' (rat_mul' hμ hα) hE''_len_q)
    (rat_mul' (rat_mul' (rat_mul' (const 3) hμ) hnq) (rat_add' hdq (const 3)))
  have hcomb := ComputableInPolyTime.ite hcond (const (threeSwitchedNo H))
    (encRRPInstance_mk_polyTime hnet hμ hdem hκ)
  have heq : (fun x : RXC3Instance =>
      if (!(RXC3.wellFormedBool x && decide (1024 ≤ x.n))) = true then threeSwitchedNo H
      else
        let n := tsNUn x; let d := (n - 1).bits.length
        let GH := H.firstGraphGe (tsNodeCount d n)
        let E'' := tsEdgesDoublePrime ⟨n, x.clauses⟩ d
        let μ : ℚ := 1 / (2 * (d : ℚ))
        let α : ℚ := 4 * (n : ℚ) * (d : ℚ)
        ⟨singleSwitchHybrid GH 3, μ,
         (E''.map fun e => ⟨e.1, e.2, α⟩) ++
           (List.range (3 * n)).map fun i => ⟨0, tsElemNode d i, 1⟩,
         μ * α * (E''.length : ℚ) + 3 * μ * (n : ℚ) * ((d : ℚ) + 3)⟩) =
      threeSwitchedReduction H := by
    funext x
    unfold threeSwitchedReduction tsNUn
    by_cases h : RXC3.wellFormedBool x && decide (1024 ≤ x.n)
    · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hwf' : RXC3.wellFormedBool x = true := (Bool.and_eq_true _ _).mp h |>.1
      have hlen_eq : x.clauses.length / 3 = x.n := by
        have := ((RXC3.wellFormedBool_eq_true_iff x).mp hwf').2.1; omega
      simp only [hwf', ↓reduceIte, hlen_eq]
    · simp only [h, Bool.not_false, ↓reduceIte]
  exact heq ▸ hcomb

/-- Degree-3 saturation of element nodes `tsElemNode` and `ρ = d + 1 → d + 2` dynamic steps in
`threeSwitchedReduction H x`. -/
theorem ts_deg3_and_sat {H : PolyGraphFamily} {x : RXC3Instance}
    (hWF : x.IsWellFormed) (hn1024 : 1024 ≤ x.n)
    {N : Finset (ℕ × ℕ)}
    (hN : (singleSwitchHybrid (H.firstGraphGe (tsNodeCount (x.n -
      1).bits.length x.n)) 3).IsConfiguration N)
    (hE''_dyn : ∀ e ∈ tsEdgesDoublePrime x (x.n - 1).bits.length,
      (singleSwitchHybrid (H.firstGraphGe (tsNodeCount (x.n -
        1).bits.length x.n)) 3).HasDynamicLink N e.1 e.2) :
    let n := x.n
    let d := (n - 1).bits.length
    let reqN := tsNodeCount d n
    let nH := (H.firstGraphGe reqN).vertices.length
    let G := singleSwitchHybrid (H.firstGraphGe reqN) 3
    (∀ v < nH, ∀ a1 a2 a3 a4,
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      G.HasDynamicLink N v a1 → G.HasDynamicLink N v a2 →
      G.HasDynamicLink N v a3 → G.HasDynamicLink N v a4 → False) ∧
    (∀ i < 3 * n, ∀ b, G.HasDynamicLink N (tsElemNode d i) b →
      ∃ j < 3 * n, i ∈ x.clauses.getD j [] ∧
        (b = tsClauseNode d n j 0 ∨ b = tsClauseNode d n j 2)) ∧
    (∀ a b, tsPotential d n a = d + 1 → tsPotential d n b = d + 2 →
      G.HasDynamicLink N a b →
      ∃ j < 3 * n, a = tsClauseNode d n j 1 ∧
        (b = tsClauseNode d n j 0 ∨ b = tsClauseNode d n j 2)) := by
  dsimp only
  set n := x.n
  set d := (n - 1).bits.length
  set reqN := tsNodeCount d n
  set GH := H.firstGraphGe reqN
  set nH := GH.vertices.length
  set E'' := tsEdgesDoublePrime x d
  set G := singleSwitchHybrid GH 3
  have hpow_bds : n ≤ 2 ^ d ∧ 2 ^ d < 2 * n := two_pow_clog2_bounds (by omega : 2 ≤ n)
  have hd10 : 10 ≤ d := by
    by_contra hlt; push Not at hlt
    have : 2 ^ d ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hnH_ge : reqN ≤ nH := by
    simp only [nH, GH, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
    exact (H.firstIndexGe_spec reqN).1
  have hdeg3 : ∀ v < nH, ∀ a1 a2 a3 a4,
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      G.HasDynamicLink N v a1 → G.HasDynamicLink N v a2 → G.HasDynamicLink N v a3 →
      G.HasDynamicLink N v a4 → False := by
    intro v hv a1 a2 a3 a4 h12 h13 h14 h23 h24 h34 ⟨q1, hq1, hc1⟩ ⟨q2, hq2, hc2⟩
      ⟨q3, hq3, hc3⟩ ⟨q4, hq4, hc4⟩
    have hcard := G.card_incident_dynamic_le hN v
    have hdeg_eq : G.extPortDegree v = 3 := by
      simp only [G, singleSwitchHybrid_eq, HybridNetwork.extPortDegree_eq]
      simp only [List.filter_flatMap, List.length_flatMap]
      have hmap : ((List.range nH).map fun u =>
          (((List.range 3).map fun _ => (u, 0)).filter fun p => p.1 == v).length) =
          (List.range nH).map fun u => if u = v then 3 else 0 := by
        refine List.map_congr_left fun u _ => ?_
        by_cases huv : u = v
        · subst huv; rw [List.filter_eq_self.mpr (by simp)]; simp
        · rw [List.filter_eq_nil_iff.mpr (by simp [huv])]; simp [huv]
      rw [hmap, ← sum_range_eq_list_sum]
      simp [Finset.sum_ite_eq', Finset.mem_range.mpr hv]
    rw [hdeg_eq] at hcard
    have hqne : ∀ (qA qB : ℕ × ℕ) (xA xB : ℕ), xA ≠ xB →
        (((G.switchLinks.getD qA.1 (0, 0)).1 = v ∧ (G.switchLinks.getD qA.2 (0, 0)).1 = xA) ∨
         ((G.switchLinks.getD qA.1 (0, 0)).1 = xA ∧ (G.switchLinks.getD qA.2 (0, 0)).1 = v)) →
        (((G.switchLinks.getD qB.1 (0, 0)).1 = v ∧ (G.switchLinks.getD qB.2 (0, 0)).1 = xB) ∨
         ((G.switchLinks.getD qB.1 (0, 0)).1 = xB ∧ (G.switchLinks.getD qB.2 (0, 0)).1 = v)) →
        qA ≠ qB := by
      intro qA qB xA xB hne hA hB hEq; subst hEq
      rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    have hsub : ({q1, q2, q3, q4} : Finset (ℕ × ℕ)) ⊆
        N.filter (fun p => (G.switchLinks.getD p.1 (0, 0)).1 = v ∨
          (G.switchLinks.getD p.2 (0, 0)).1 = v) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [Finset.mem_filter]
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨hq1, hc1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
      · exact ⟨hq2, hc2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
      · exact ⟨hq3, hc3.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
      · exact ⟨hq4, hc4.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hqne q1 q2 _ _ h12 hc1 hc2,
      hqne q1 q3 _ _ h13 hc1 hc3, hqne q1 q4 _ _ h14 hc1 hc4]),
        Finset.card_insert_of_notMem (by simp [hqne q2 q3 _ _ h23 hc2 hc3,
          hqne q2 q4 _ _ h24 hc2 hc4]),
        Finset.card_insert_of_notMem (by simp [hqne q3 q4 _ _ h34 hc3 hc4]),
        Finset.card_singleton] at this
    omega
  -- Saturated element nodes `x_i` (`ρ = d + 3`): all 3 dynamic neighbors lie in `E''`.
  have hsat_elem : ∀ i < 3 * n, ∀ b, G.HasDynamicLink N (tsElemNode d i) b →
      ∃ j < 3 * n, i ∈ x.clauses.getD j [] ∧
        (b = tsClauseNode d n j 0 ∨ b = tsClauseNode d n j 2) := by
    intro i hi b hb
    -- `i` occurs in 3 distinct clauses `j1 < j2 < j3 < 3 * n`
    have hcnt : ((List.range (3 * n)).filter fun j => decide (i ∈ x.clauses.getD j [])).length =
      3 := by
      have := hWF.2.2.2.2 i hi
      rw [← hWF.2.1] at *
      conv_rhs => rw [← this, ← ths_map_getD_range x.clauses [], List.filter_map,
        List.length_map]
      rfl
    -- Extract 3 distinct indices `j1, j2, j3` from the length-3 filtered list
    set Lc := (List.range (3 * n)).filter fun j => decide (i ∈ x.clauses.getD j [])
    have hLc_nd : Lc.Nodup := List.nodup_range.filter _
    rcases hLc_eq : Lc with _ | ⟨j1, _ | ⟨j2, _ | ⟨j3, _ | ⟨j4, t⟩⟩⟩⟩ <;>
      simp only [hLc_eq, List.length_nil, List.length_cons] at hcnt <;> try omega
    have hj_spec : ∀ j ∈ [j1, j2, j3], j < 3 * n ∧ i ∈ x.clauses.getD j [] := by
      intro j hj
      have hmem : j ∈ Lc := by rw [hLc_eq]; exact hj
      simp only [Lc, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem; exact hmem
    have hnd3 : j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 := by
      rw [hLc_eq] at hLc_nd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hLc_nd
      exact ⟨hLc_nd.1.1, hLc_nd.1.2, hLc_nd.2.1⟩
    -- For each `j ∈ {j1, j2, j3}`, `tsElemNode d i` has a dynamic link in `E''` to `u_j` or
    -- `w_j`!
    have hnbr_of_j : ∀ j, j < 3 * n → i ∈ x.clauses.getD j [] →
        ∃ a, (a = tsClauseNode d n j 0 ∨ a = tsClauseNode d n j 2) ∧
          G.HasDynamicLink N (tsElemNode d i) a := by
      intro j hj hij
      have hc := hWF.2.2.2.1 (x.clauses.getD j [])
        (ths_getD_mem_of_lt (by rw [hWF.2.1]; exact hj))
      rcases hc_eq : x.clauses.getD j [] with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, t⟩⟩⟩⟩ <;>
        simp only [hc_eq, List.length_nil, List.length_cons] at hc <;> try omega
      rw [hc_eq] at hij
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hij
      have hsymm : ∀ u v, G.HasDynamicLink N u v → G.HasDynamicLink N v u :=
        fun u v ⟨q, hq, h⟩ => h.elim (fun h1 => ⟨q, hq, Or.inr h1⟩) (fun h2 => ⟨q, hq, Or.inl h2⟩)
      rcases hij with rfl | rfl | rfl
      · refine ⟨tsClauseNode d n j 0, Or.inl rfl,
          hsymm _ _ (hE''_dyn (tsClauseNode d n j 0, tsElemNode d i) ?_)⟩
        simp only [E'', tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; left; right; exact ⟨j, hj, Or.inl (by rw [hc_eq]; rfl)⟩
      · refine ⟨tsClauseNode d n j 2, Or.inr rfl,
          hsymm _ _ (hE''_dyn (tsClauseNode d n j 2, tsElemNode d i) ?_)⟩
        simp only [E'', tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; left; right; exact ⟨j, hj, Or.inr (Or.inl (by rw [hc_eq]; rfl))⟩
      · refine ⟨tsClauseNode d n j 2, Or.inr rfl,
          hsymm _ _ (hE''_dyn (tsClauseNode d n j 2, tsElemNode d i) ?_)⟩
        simp only [E'', tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; left; right; exact ⟨j, hj, Or.inr (Or.inr (by rw [hc_eq]; rfl))⟩
    obtain ⟨a1, ha1, hda1⟩ := hnbr_of_j j1 (hj_spec j1 (by simp)).1 (hj_spec j1 (by simp)).2
    obtain ⟨a2, ha2, hda2⟩ := hnbr_of_j j2 (hj_spec j2 (by simp)).1 (hj_spec j2 (by simp)).2
    obtain ⟨a3, ha3, hda3⟩ := hnbr_of_j j3 (hj_spec j3 (by simp)).1 (hj_spec j3 (by simp)).2
    have hne12 : a1 ≠ a2 := by
      rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;> unfold tsClauseNode <;> omega
    have hne13 : a1 ≠ a3 := by
      rcases ha1 with rfl | rfl <;> rcases ha3 with rfl | rfl <;> unfold tsClauseNode <;> omega
    have hne23 : a2 ≠ a3 := by
      rcases ha2 with rfl | rfl <;> rcases ha3 with rfl | rfl <;> unfold tsClauseNode <;> omega
    by_contra hnone; push Not at hnone
    have hbn : ∀ j a, j ∈ ([j1, j2, j3] : List ℕ) →
        (a = tsClauseNode d n j 0 ∨ a = tsClauseNode d n j 2) → b ≠ a := fun j a hj ha h =>
      let ⟨h1, h2⟩ := hnone j (hj_spec j hj).1 (hj_spec j hj).2
      ha.elim (fun h' => h1 (h.trans h')) (fun h' => h2 (h.trans h'))
    exact hdeg3 (tsElemNode d i) (by unfold tsElemNode reqN tsNodeCount at *; omega)
      a1 a2 a3 b hne12 hne13 (hbn j1 a1 (by simp) ha1).symm hne23
      (hbn j2 a2 (by simp) ha2).symm (hbn j3 a3 (by simp) ha3).symm hda1 hda2 hda3 hb
  -- Saturated `ρ = d + 2`: any dynamic link from `u_j` or `w_j` goes ONLY to `v_j`, `x_i`, or
  -- grey gadget of `u_j`!
  -- In particular, if `tsPotential d n a = d + 1` and `tsPotential d n b = d + 2` and
  -- `HasDynamicLink N a b`,
  -- then `a = tsClauseNode d n j 1` (`v_j`) for some `j < 3 * n` and `b ∈ {u_j, w_j}`!
  have hstep_d1_d2 : ∀ a b, tsPotential d n a = d + 1 → tsPotential d n b = d + 2 →
      G.HasDynamicLink N a b →
      ∃ j < 3 * n, a = tsClauseNode d n j 1 ∧
        (b = tsClauseNode d n j 0 ∨ b = tsClauseNode d n j 2) := by
    intro a b hpa hpb hab
    have hsymm : ∀ u v, G.HasDynamicLink N u v → G.HasDynamicLink N v u := fun u v h => by
      obtain ⟨q, hq, h1 | h2⟩ := h
      · exact ⟨q, hq, Or.inr h1⟩
      · exact ⟨q, hq, Or.inl h2⟩
    -- `b` has `tsPotential d n b = d + 2`, so `b` is `u_j`, `w_j`, or `tsGreyGad d n g t` (`g
    -- > n`)!
    have hb_cases : (∃ j < 3 * n, b = tsClauseNode d n j 0) ∨
        (∃ j < 3 * n, b = tsClauseNode d n j 2) ∨
        (∃ g, n < g ∧ g < 4 * n + 1 ∧ ∃ t < 5, b = tsGreyGad d n g t) := by
      unfold tsPotential at hpb
      by_cases h1 : b < 2 * 2 ^ d - 1
      · simp only [h1, ↓reduceIte] at hpb
        have hlt : (b + 1).bits.length - 1 ≤ d := by
          rw [Nat.size_eq_bits_len, ths_size_eq_log2 (by omega), Nat.log2_eq_log_two]
          have := Nat.log_lt_of_lt_pow (by omega : b + 1 ≠
            0) (by rw [Nat.pow_succ]; omega : b + 1 < 2 ^ (d + 1))
          omega
        omega
      · by_cases h2 : b < 2 * 2 ^ d - 1 + 3 * n
        · simp [h1, h2] at hpb
        · by_cases h3 : b < 2 * 2 ^ d - 1 + 12 * n
          · simp only [h1, h2, h3, ↓reduceIte] at hpb
            set off := b - (2 * 2 ^ d - 1 + 3 * n)
            have hoff : off < 9 * n := by omega
            have hne1 : off % 3 ≠ 1 := by intro hc; simp [hc] at hpb
            by_cases h0 : off % 3 = 0
            · left; exact ⟨off / 3, by omega, by unfold tsClauseNode; omega⟩
            · right; left; exact ⟨off / 3, by omega, by unfold tsClauseNode; omega⟩
          · by_cases h4 : b < 2 * 2 ^ d - 1 + 32 * n + 5
            · simp only [h1, h2, h3, h4, ↓reduceIte] at hpb
              set g := (b - (2 * 2 ^ d - 1 + 12 * n)) / 5
              have hg_lt : g < 4 * n + 1 := by omega
              have hg_gt : n < g := by
                by_contra hle; push Not at hle
                by_cases hg0 : g = 0 <;> simp [hg0, hle] at hpb
              right; right; exact ⟨g, hg_gt, hg_lt, (b - (2 * 2 ^ d - 1 +
                12 * n)) % 5, by omega,
                by unfold tsGreyGad; omega⟩
            · by_cases h5 : b < tsNodeCount d n <;> simp [h1, h2, h3, h4, h5] at hpb
    rcases hb_cases with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨g, hgn, hglt, t, ht, rfl⟩
    · -- `b = u_j`: its 3 `E''`-neighbors are `v_j`, `elem(c_j[0])`, and `tsGreyGad (n + 1 + j) 0`!
      have hd1 : G.HasDynamicLink N (tsClauseNode d n j 0) (tsClauseNode d n j 1) :=
        hE''_dyn _ (by
        simp only [E'', tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; left; left; right; exact ⟨j, hj, Or.inl rfl⟩)
      have hd2 : G.HasDynamicLink N (tsClauseNode d n j 0)
        (tsElemNode d ((x.clauses.getD j []).getD 0 0)) := hE''_dyn _ (by
        simp only [E'', tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; left; right; exact ⟨j, hj, Or.inl rfl⟩)
      have hd3 : G.HasDynamicLink N (tsClauseNode d n j 0) (tsGreyGad d n (n + 1 + j) 0) :=
        hE''_dyn (tsClauseNode d n j 0, tsGreyGad d n (n + 1 + j) 0) (by
        simp only [E'', tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false, show x.n = n from rfl]
        left; right; refine ⟨n + 1 + j, by omega, Or.inl ?_⟩
        simp only [tsGreyTarget, show (n + 1 + j == 0) = false by simp, Bool.false_eq_true,
          show ¬ (n + 1 + j ≤ n) by omega, show n + 1 + j - n - 1 = j by omega, ↓reduceIte])
      have hc := hWF.2.2.2.1 (x.clauses.getD j [])
        (ths_getD_mem_of_lt (by rw [hWF.2.1]; exact hj))
      have h0 := hc.2.2 _
        (ths_getD_mem_of_lt (d := 0) (by have := hc.1; omega : 0 < (x.clauses.getD j []).length))
      have ha_eq : a = tsClauseNode d n j 1 ∨
        a = tsElemNode d ((x.clauses.getD j []).getD 0 0) ∨
          a = tsGreyGad d n (n + 1 + j) 0 := by
        by_contra hnone; push Not at hnone
        exact hdeg3 (tsClauseNode d n j 0)
          (by unfold tsClauseNode reqN tsNodeCount at *; omega)
          _ _ _ a (by unfold tsClauseNode tsElemNode; omega)
          (by unfold tsClauseNode tsGreyGad; omega) hnone.1.symm
          (by unfold tsElemNode tsGreyGad; omega) hnone.2.1.symm hnone.2.2.symm
          hd1 hd2 hd3 (hsymm _ _ hab)
      rcases ha_eq with rfl | rfl | rfl
      · exact ⟨j, hj, rfl, Or.inl rfl⟩
      · rw [tsPotential_elem d n _ h0] at hpa; omega
      · rw [tsPotential_greyGad d n (n + 1 + j) 0 (by omega) (by omega)] at hpa
        simp [show ¬ (n + 1 + j ≤ n) by omega] at hpa
    · -- `b = w_j`: its 3 `E''`-neighbors are `v_j`, `elem(c_j[1])`, `elem(c_j[2])`!
      have hd1 : G.HasDynamicLink N (tsClauseNode d n j 2) (tsClauseNode d n j 1) :=
        hsymm _ _ (hE''_dyn _ (by
        simp only [E'', tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; left; left; right; exact ⟨j, hj, Or.inr rfl⟩))
      have hd2 : G.HasDynamicLink N (tsClauseNode d n j 2)
        (tsElemNode d ((x.clauses.getD j []).getD 1 0)) := hE''_dyn _ (by
        simp only [E'', tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; left; right; exact ⟨j, hj, Or.inr (Or.inl rfl)⟩)
      have hd3 : G.HasDynamicLink N (tsClauseNode d n j 2)
        (tsElemNode d ((x.clauses.getD j []).getD 2 0)) := hE''_dyn _ (by
        simp only [E'', tsEdgesDoublePrime, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; left; right; exact ⟨j, hj, Or.inr (Or.inr rfl)⟩)
      have hc := hWF.2.2.2.1 (x.clauses.getD j [])
        (ths_getD_mem_of_lt (by rw [hWF.2.1]; exact hj))
      have h1 := hc.2.2 _
        (ths_getD_mem_of_lt (d := 0) (by have := hc.1; omega : 1 < (x.clauses.getD j []).length))
      have h2 := hc.2.2 _
        (ths_getD_mem_of_lt (d := 0) (by have := hc.1; omega : 2 < (x.clauses.getD j []).length))
      have h12ne : (x.clauses.getD j []).getD 1 0 ≠ (x.clauses.getD j []).getD 2 0 := by
        have hlen_c := hc.1
        have h1' : 1 < (x.clauses.getD j []).length := by omega
        have h2' : 2 < (x.clauses.getD j []).length := by omega
        intro heq
        rw [List.getD_eq_getElem _ _ h1', List.getD_eq_getElem _ _ h2'] at heq
        have h12 : (1 : ℕ) = 2 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hc.2.1)
          (a₁ := ⟨1, h1'⟩) (a₂ := ⟨2, h2'⟩) heq)
        omega
      have ha_eq : a = tsClauseNode d n j 1 ∨
        a = tsElemNode d ((x.clauses.getD j []).getD 1 0) ∨
          a = tsElemNode d ((x.clauses.getD j []).getD 2 0) := by
        by_contra hnone; push Not at hnone
        exact hdeg3 (tsClauseNode d n j 2)
          (by unfold tsClauseNode reqN tsNodeCount at *; omega)
          _ _ _ a (by unfold tsClauseNode tsElemNode; omega)
          (by unfold tsClauseNode tsElemNode; omega) hnone.1.symm
          (by unfold tsElemNode; omega) hnone.2.1.symm hnone.2.2.symm
          hd1 hd2 hd3 (hsymm _ _ hab)
      rcases ha_eq with rfl | rfl | rfl
      · exact ⟨j, hj, rfl, Or.inr rfl⟩
      · rw [tsPotential_elem d n _ h1] at hpa; omega
      · rw [tsPotential_elem d n _ h2] at hpa; omega
    · -- `b = tsGreyGad d n g t` (`n < g`): ALL 3 of its `E''`-neighbors have `tsPotential = d +
      -- 2`, contradicting `hpa = d + 1`!
      exfalso
      -- For each `t ∈ {0, 1, 2, 3, 4}`, list its 3 `E''`-neighbors (all with `tsPotential = d
      -- + 2`)!
      have hg_nbrs : ∃ n1 n2 n3, n1 ≠ n2 ∧ n1 ≠ n3 ∧ n2 ≠ n3 ∧
          tsPotential d n n1 = d + 2 ∧ tsPotential d n n2 = d + 2 ∧
            tsPotential d n n3 = d + 2 ∧
          G.HasDynamicLink N (tsGreyGad d n g t) n1 ∧
          G.HasDynamicLink N (tsGreyGad d n g t) n2 ∧
          G.HasDynamicLink N (tsGreyGad d n g t) n3 := by
        have hgp : ∀ t' < 5, tsPotential d n (tsGreyGad d n g t') = d + 2 := fun t' ht' => by
          rw [tsPotential_greyGad d n g t' hglt ht']
          simp [show g ≠ 0 by omega, show ¬ (g ≤ n) by omega]
        have hge : ∀ a' b', (a', b') ∈ ([(tsGreyTarget d n g, tsGreyGad d n g 0),
            (tsGreyGad d n g 0, tsGreyGad d n g 1), (tsGreyGad d n g 0, tsGreyGad d n g 4),
            (tsGreyGad d n g 1, tsGreyGad d n g 2), (tsGreyGad d n g 1, tsGreyGad d n g 3),
            (tsGreyGad d n g 4, tsGreyGad d n g 2), (tsGreyGad d n g 4, tsGreyGad d n g 3),
            (tsGreyGad d n g 2, tsGreyGad d n g 3)] : List (ℕ × ℕ)) →
            G.HasDynamicLink N a' b' := fun a' b' hmem => hE''_dyn _ (by
          simp only [E'', tsEdgesDoublePrime, List.mem_append, List.mem_flatMap,
            List.mem_range]
          left; right; exact ⟨g, hglt, hmem⟩)
        have htarget_p : tsPotential d n (tsGreyTarget d n g) = d + 2 := by
          unfold tsGreyTarget
          simp only [show (g == 0) = false by simp; omega, Bool.false_eq_true,
            show ¬ (g ≤ n) by omega, ↓reduceIte]
          rw [tsPotential_clause d n (g - n - 1) 0 (by omega) (by omega)]; simp
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨
          t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
        · exact ⟨tsGreyTarget d n g, tsGreyGad d n g 1, tsGreyGad d n g 4,
            by unfold tsGreyTarget tsGreyGad tsClauseNode; simp [show g ≠
              0 by omega, show ¬ (g ≤ n) by omega]; omega,
            by unfold tsGreyTarget tsGreyGad tsClauseNode; simp [show g ≠
              0 by omega, show ¬ (g ≤ n) by omega]; omega,
            by unfold tsGreyGad; omega, htarget_p, hgp 1 (by omega), hgp 4 (by omega),
            hsymm _ _ (hge _ _ (by simp)), hge _ _ (by simp), hge _ _ (by simp)⟩
        · exact ⟨tsGreyGad d n g 0, tsGreyGad d n g 2, tsGreyGad d n g 3,
            by unfold tsGreyGad; omega, by unfold tsGreyGad; omega,
              by unfold tsGreyGad; omega,
            hgp 0 (by omega), hgp 2 (by omega), hgp 3 (by omega),
            hsymm _ _ (hge _ _ (by simp)), hge _ _ (by simp), hge _ _ (by simp)⟩
        · exact ⟨tsGreyGad d n g 1, tsGreyGad d n g 4, tsGreyGad d n g 3,
            by unfold tsGreyGad; omega, by unfold tsGreyGad; omega,
              by unfold tsGreyGad; omega,
            hgp 1 (by omega), hgp 4 (by omega), hgp 3 (by omega),
            hsymm _ _ (hge _ _ (by simp)), hsymm _ _ (hge _ _ (by simp)), hge _ _ (by simp)⟩
        · exact ⟨tsGreyGad d n g 1, tsGreyGad d n g 4, tsGreyGad d n g 2,
            by unfold tsGreyGad; omega, by unfold tsGreyGad; omega,
              by unfold tsGreyGad; omega,
            hgp 1 (by omega), hgp 4 (by omega), hgp 2 (by omega),
            hsymm _ _ (hge _ _ (by simp)), hsymm _ _ (hge _ _ (by simp)),
              hsymm _ _ (hge _ _ (by simp))⟩
        · exact ⟨tsGreyGad d n g 0, tsGreyGad d n g 2, tsGreyGad d n g 3,
            by unfold tsGreyGad; omega, by unfold tsGreyGad; omega,
              by unfold tsGreyGad; omega,
            hgp 0 (by omega), hgp 2 (by omega), hgp 3 (by omega),
            hsymm _ _ (hge _ _ (by simp)), hge _ _ (by simp), hge _ _ (by simp)⟩
      obtain ⟨n1, n2, n3, h12, h13, h23, hp1, hp2, hp3, hd1, hd2, hd3⟩ := hg_nbrs
      exact hdeg3 (tsGreyGad d n g t) (by unfold tsGreyGad reqN tsNodeCount at *; omega)
        n1 n2 n3 a h12 h13 (by intro h; subst h; omega) h23 (by intro h; subst h; omega)
          (by intro h; subst h; omega)
        hd1 hd2 hd3 (hsymm _ _ hab)
  exact ⟨hdeg3, hsat_elem, hstep_d1_d2⟩

end Papers.arxiv_2401_13359
