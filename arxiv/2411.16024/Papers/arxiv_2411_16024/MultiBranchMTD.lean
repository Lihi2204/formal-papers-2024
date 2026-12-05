/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Sun, Iñaki Esnaola, H. Vincent Poor,
   "Stealth Attacks Against Moving Target Defense for Smart Grid", arXiv:2411.16024 (v1),
   https://arxiv.org/abs/2411.16024. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16024.SingleBranchMTD

import Mathlib.Tactic.FinCases

/-!
# Multiple-Branch Moving Target Defense, Spanning-Tree Countermeasure, and IEEE 14-Bus Witness

Formalization of Section IV, Section V (Fig. 3 and Table 1), and Appendices E–G of Ke Sun,
Iñaki Esnaola, and H. Vincent Poor, *"Stealth Attacks Against Moving Target Defense for Smart Grid"*
(`arXiv:2411.16024v1`):

- **Theorem 3 (`Theorem:3`)**: `multiBranchMTD_stealthAttack_of_forall_ne_ref`,
  `multiBranchMTD_stealthAttack_case2`, and `multiBranchMTD_stealthAttack` prove that when
  `E_MTD = protectedBranches` is protected with unknown admittance changes `Δb`, any
  `c ∈ ℝ^n \ {0}` whose zero-padded lift `padBus c` agrees on both endpoints of every branch in
  `E_MTD` yields an MTD-resilient stealth attack `a = H *ᵥ c` independent of `Δb`.
- **Lemma 4 (`lemma3`)**: `multiBranchMTD_flow_injection_eq_zero` proves that any attack
  constructed via Theorem 3 injects `0` into both directional active power flow measurements
  `a_{n+1+b(e)}` and `a_{n+1+l+b(e)}` for every protected branch `e ∈ E_MTD` (Eq. (32)).
- **Lemma 5 (`lemma4`) and MST minimality**: `no_multiBranchMTD_attack_of_isSpanningTree`,
  `exists_spanningTree_countermeasure`, `card_eq_of_isSpanningTree_countermeasure`, and
  `min_card_of_connected_countermeasure` prove that if the protected branches form a spanning
  tree, no nonzero Theorem 3 stealth attack exists, any connected `(n + 1)`-bus grid admits a
  spanning tree, and every spanning-tree countermeasure has minimum cardinality `n`.
- **IEEE 14-bus test system witness (`Fig:14_MST`, `Tab:MST`)**:
  `ieee14_mst_countermeasure_witness` and `ieee14_partial_mtd_attack_witness` verify the 13-branch
  spanning tree (`B1, B2, B3, B4, B8, B9, B10, B11, B12, B13, B14, B16, B17`) out of 20 branches
  (`65%`) from Fig. 3 / Table 1 and construct an explicit MTD-resilient stealth attack when one
  bridge branch (`B14`) is omitted.
-/

@[expose] public section

open ElectricalNetwork Finset Matrix
open scoped Graph

namespace Papers.arxiv_2411_16024

section MultiBranchStealth

variable {n l : ℕ}

/-- Multi-Branch MTD stealth attack condition on `c ∈ ℝ^n` over FACTS-protected branch subset
`protectedBranches : Finset (Fin l)` (Eqs. (23) and (26a)–(26c)). -/
def MultiBranchStealthCond (fromBus toBus : Fin l → Fin (n + 1))
    (protectedBranches : Finset (Fin l)) (c : Fin n → ℝ) : Prop :=
  ∀ e ∈ protectedBranches, padBus c (fromBus e) = padBus c (toBus e)

theorem multiBranchStealthCond_iff (fromBus toBus : Fin l → Fin (n + 1))
    (protectedBranches : Finset (Fin l)) (c : Fin n → ℝ) :
    MultiBranchStealthCond fromBus toBus protectedBranches c ↔
      ∀ e ∈ protectedBranches,
        (∀ (hfrom : fromBus e ≠ 0) (hto : toBus e ≠ 0),
          c ((fromBus e).pred hfrom) = c ((toBus e).pred hto)) ∧
        (fromBus e = 0 → ∀ hto : toBus e ≠ 0, c ((toBus e).pred hto) = 0) ∧
        (toBus e = 0 → ∀ hfrom : fromBus e ≠ 0, c ((fromBus e).pred hfrom) = 0) :=
  ⟨fun h e he ↦ (padBus_branch_eq_iff fromBus toBus e c).mp (h e he),
   fun h e he ↦ (padBus_branch_eq_iff fromBus toBus e c).mpr (h e he)⟩

/-- Under Multi-Branch MTD on `protectedBranches`, `H' *ᵥ c = H *ᵥ c` for any admittance changes
`Δb` whenever `MultiBranchStealthCond fromBus toBus protectedBranches c` holds (Eq. (34)). -/
theorem mtdJacobian_subset_mulVec_eq (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (protectedBranches : Finset (Fin l)) (Δb : Fin l → ℝ) {c : Fin n → ℝ}
    (hc : MultiBranchStealthCond fromBus toBus protectedBranches c) :
    mtdJacobian fromBus toBus b protectedBranches Δb *ᵥ c =
      systemJacobian fromBus toBus b *ᵥ c := by
  rw [mtdJacobian_eq_add_sum, Matrix.add_mulVec, Matrix.sum_mulVec]
  have hzero :
      ∑ e ∈ protectedBranches,
        (Δb e • (branchUnitJacobian fromBus toBus e).submatrix id Fin.succ) *ᵥ c = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Matrix.smul_mulVec,
      branchUnitJacobian_submatrix_mulVec_eq_zero_of_cons_eq fromBus toBus e (hc e he), smul_zero]
  rw [hzero, add_zero]

/-- **Theorem 3 (`Theorem:3`, Case 1 — no protected branch connects the reference bus)**:
Assume `∀ e ∈ E_MTD, f(e) ≠ 1 ∧ t(e) ≠ 1` (Eq. (22)). For all `c ∈ ℝ^n \ {0}` such that
`∀ e ∈ E_MTD, c_{f(e)-1} = c_{t(e)-1}` (Eq. (23)), `a = H *ᵥ c` is an MTD-resilient stealth
attack independent of `Δb`. -/
theorem multiBranchMTD_stealthAttack_of_forall_ne_ref
    (fromBus toBus : Fin l → Fin (n + 1)) (b Δb : Fin l → ℝ)
    (W : Matrix (Fin (n + 1) ⊕ Fin l ⊕ Fin l) (Fin (n + 1) ⊕ Fin l ⊕ Fin l) ℝ)
    (protectedBranches : Finset (Fin l))
    (hnoRef : ∀ e ∈ protectedBranches, fromBus e ≠ 0 ∧ toBus e ≠ 0)
    (hdet : IsUnit ((mtdJacobian fromBus toBus b protectedBranches Δb)ᵀ * W *
      mtdJacobian fromBus toBus b protectedBranches Δb).det)
    {c : Fin n → ℝ} (hc0 : c ≠ 0)
    (hc : ∀ (e : Fin l) (he : e ∈ protectedBranches),
      c ((fromBus e).pred (hnoRef e he).1) = c ((toBus e).pred (hnoRef e he).2))
    (y : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) :
    IsMtdStealthAttack (mtdJacobian fromBus toBus b protectedBranches Δb) W y
      (systemJacobian fromBus toBus b *ᵥ c) := by
  have hcond : MultiBranchStealthCond fromBus toBus protectedBranches c := by
    intro e he
    simp [(hnoRef e he).1, (hnoRef e he).2, hc e he]
  rw [← mtdJacobian_subset_mulVec_eq fromBus toBus b protectedBranches Δb hcond]
  exact (stealthAttack_of_mem_range hdet hc0 y).2

/-- **Theorem 3 (`Theorem:3`, Case 2 — reference-incident branch conditions)**: For all
`c ∈ ℝ^n \ {0}` satisfying Eqs. (26a)–(26c) on every `e ∈ E_MTD`, `a = H *ᵥ c` is an
MTD-resilient stealth attack independent of `Δb`. -/
theorem multiBranchMTD_stealthAttack_case2
    (fromBus toBus : Fin l → Fin (n + 1)) (b Δb : Fin l → ℝ)
    (W : Matrix (Fin (n + 1) ⊕ Fin l ⊕ Fin l) (Fin (n + 1) ⊕ Fin l ⊕ Fin l) ℝ)
    (protectedBranches : Finset (Fin l))
    (hdet : IsUnit ((mtdJacobian fromBus toBus b protectedBranches Δb)ᵀ * W *
      mtdJacobian fromBus toBus b protectedBranches Δb).det)
    {c : Fin n → ℝ} (hc0 : c ≠ 0)
    (hcTo : ∀ e ∈ protectedBranches, fromBus e = 0 → ∀ hto : toBus e ≠ 0,
      c ((toBus e).pred hto) = 0)
    (hcFrom : ∀ e ∈ protectedBranches, toBus e = 0 → ∀ hfrom : fromBus e ≠ 0,
      c ((fromBus e).pred hfrom) = 0)
    (hcBoth : ∀ e ∈ protectedBranches, ∀ (hfrom : fromBus e ≠ 0) (hto : toBus e ≠ 0),
      c ((fromBus e).pred hfrom) = c ((toBus e).pred hto))
    (y : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) :
    IsMtdStealthAttack (mtdJacobian fromBus toBus b protectedBranches Δb) W y
      (systemJacobian fromBus toBus b *ᵥ c) := by
  have hcond : MultiBranchStealthCond fromBus toBus protectedBranches c :=
    (multiBranchStealthCond_iff fromBus toBus protectedBranches c).mpr
      fun e he ↦ ⟨hcBoth e he, hcTo e he, hcFrom e he⟩
  rw [← mtdJacobian_subset_mulVec_eq fromBus toBus b protectedBranches Δb hcond]
  exact (stealthAttack_of_mem_range hdet hc0 y).2

/-- Unified Multi-Branch MTD Theorem 3 (`Theorem:3`) discharging WLS normal-matrix nonsingularity
from grid connectivity, nonzero post-MTD admittances, and positive diagonal WLS weights. -/
theorem multiBranchMTD_stealthAttack
    (fromBus toBus : Fin l → Fin (n + 1)) (b Δb : Fin l → ℝ)
    (protectedBranches : Finset (Fin l))
    (hconn : (gridMultigraph fromBus toBus).Connected)
    (hb' : ∀ i : Fin l, mtdAdmittance b protectedBranches Δb i ≠ 0)
    (w : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) (hw : ∀ i, 0 < w i)
    {c : Fin n → ℝ} (hc0 : c ≠ 0)
    (hc : MultiBranchStealthCond fromBus toBus protectedBranches c)
    (y : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) :
    IsMtdStealthAttack (mtdJacobian fromBus toBus b protectedBranches Δb) (Matrix.diagonal w) y
      (systemJacobian fromBus toBus b *ᵥ c) := by
  have hdet :=
    isUnit_det_normal_mtdJacobian fromBus toBus b protectedBranches Δb hconn hb' w hw
  rw [← mtdJacobian_subset_mulVec_eq fromBus toBus b protectedBranches Δb hc]
  exact (stealthAttack_of_mem_range hdet hc0 y).2

/-- **Lemma 4 (`lemma3`, block-indexed form)**: Any attack vector `a = H *ᵥ c` constructed via
Theorem 3 injects `0` into both directional active power flow measurements on every branch
`e ∈ E_MTD` (Eq. (32)). -/
theorem multiBranchMTD_flow_injection_eq_zero_blocks
    (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (protectedBranches : Finset (Fin l)) {c : Fin n → ℝ}
    (hc : MultiBranchStealthCond fromBus toBus protectedBranches c)
    {e : Fin l} (he : e ∈ protectedBranches) :
    (systemJacobian fromBus toBus b *ᵥ c) (Sum.inr (Sum.inl e)) = 0 ∧
      (systemJacobian fromBus toBus b *ᵥ c) (Sum.inr (Sum.inr e)) = 0 :=
  singleBranchMTD_flow_injection_eq_zero_blocks fromBus toBus b e (hc e he)

/-- **Lemma 4 (`lemma3`, flat 1D measurement indexing — Eq. (32))**: Under measurement ordering
Eq. (8), `∀ e ∈ E_MTD, a_{n+1+b(e)} = 0 ∧ a_{n+1+l+b(e)} = 0`. -/
theorem multiBranchMTD_flow_injection_eq_zero
    (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (protectedBranches : Finset (Fin l)) {c : Fin n → ℝ}
    (hc : MultiBranchStealthCond fromBus toBus protectedBranches c) :
    let aFlat : Fin (n + 1 + l + l) → ℝ :=
      (systemJacobian fromBus toBus b *ᵥ c) ∘ (measurementIndexEquiv n l).symm
    ∀ e ∈ protectedBranches,
      aFlat ⟨n + 1 + e.1, by omega⟩ = 0 ∧ aFlat ⟨n + 1 + l + e.1, by omega⟩ = 0 := by
  intro aFlat e he
  exact singleBranchMTD_flow_injection_eq_zero fromBus toBus b e (hc e he)

end MultiBranchStealth

/-! ### Lemma 5: Spanning-Tree Countermeasure and Minimum Branch Cardinality -/

section SpanningTreeCountermeasure

variable {n l : ℕ}

private lemma toMultigraph_subtype_connected_of_restrict
    (fromBus toBus : Fin l → Fin (n + 1)) (S : Set (Fin l))
    (hconn : ((gridMultigraph fromBus toBus).restrict S).Connected) :
    (toMultigraph (fun e : S ↦ fromBus e.1) (fun e : S ↦ toBus e.1)).Connected := by
  refine Graph.connected_iff_forall_reachable.mpr ⟨⟨0, by simp⟩, fun u v _ _ ↦ ?_⟩
  have hreach : ((gridMultigraph fromBus toBus).restrict S).Reachable u v :=
    hconn.reachable (by simp) (by simp)
  obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hreach
  clear hreach
  induction w with
  | nil => exact Graph.Reachable.refl (by simp)
  | @cons y x z e hlink _ ih =>
    have hstep : (toMultigraph (fun e : S ↦ fromBus e.1) (fun e : S ↦ toBus e.1)).Reachable
        y x := by
      rcases hlink.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Graph.IsLink.reachable (x := y) (y := x) (e := ⟨e, hlink.1⟩) (Or.inl ⟨h1, h2⟩)
      · exact Graph.IsLink.reachable (x := y) (y := x) (e := ⟨e, hlink.1⟩) (Or.inr ⟨h1, h2⟩)
    exact hstep.trans (ih (by simp) (by simp) (by simp))

/-- **Lemma 5 (`lemma4`, Case 1 exclusion)**: If the MTD-protected subgraph forms a spanning tree
and `n ≥ 1` (at least two buses), at least one protected branch is incident to the reference bus,
ruling out Eq. (22). -/
theorem not_forall_ne_ref_of_isSpanningTree
    (fromBus toBus : Fin l → Fin (n + 1)) (protectedBranches : Finset (Fin l))
    (hn : 1 ≤ n)
    (hST : ((gridMultigraph fromBus toBus).restrict
      (protectedBranches : Set (Fin l))).IsSpanningTree (gridMultigraph fromBus toBus)) :
    ¬ (∀ e ∈ protectedBranches, fromBus e ≠ 0 ∧ toBus e ≠ 0) := by
  intro hnoRef
  have hcard : 2 ≤ Fintype.card (Fin (n + 1)) := by simp; omega
  obtain ⟨e, he, hinc⟩ :=
    exists_inc_of_isSpanningTree (G := gridMultigraph fromBus toBus) rfl hcard hST 0
  rw [toMultigraph_inc_iff] at hinc
  rcases hinc with h0 | h0
  · exact (hnoRef e he).1 h0
  · exact (hnoRef e he).2 h0

/-- **Lemma 5 (`lemma4`)**: If the subgraph `G'(V, E_MTD)` induced by `protectedBranches` is a
spanning tree of the power grid `G(V, E)`, then no nonzero vector `c ∈ ℝ^n \ {0}` satisfies the
Multi-Branch MTD stealth attack condition (Eq. (23) or Eqs. (26a)–(26c)). -/
theorem no_multiBranchMTD_attack_of_isSpanningTree
    (fromBus toBus : Fin l → Fin (n + 1)) (protectedBranches : Finset (Fin l))
    (hST : ((gridMultigraph fromBus toBus).restrict
      (protectedBranches : Set (Fin l))).IsSpanningTree (gridMultigraph fromBus toBus)) :
    ¬ ∃ c : Fin n → ℝ, c ≠ 0 ∧ MultiBranchStealthCond fromBus toBus protectedBranches c := by
  rintro ⟨c, hc0, hc⟩
  have hconnSub := toMultigraph_subtype_connected_of_restrict fromBus toBus
    (protectedBranches : Set (Fin l)) hST.isTree.connected
  have hconst := eq_const_of_connected_toMultigraph hconnSub (θ := padBus c)
    fun ⟨e, he⟩ ↦ hc e he
  have hczero : c = 0 := by
    ext j
    have hj := hconst j.succ 0
    simpa using hj
  exact hc0 hczero

/-- Explicit Case-2 form of Lemma 5 (`lemma4`): when `G'(V, E_MTD)` is a spanning tree, no
nonzero `c ∈ ℝ^n \ {0}` satisfies Eqs. (26a)–(26c). -/
theorem no_multiBranchMTD_attack_of_isSpanningTree_case2
    (fromBus toBus : Fin l → Fin (n + 1)) (protectedBranches : Finset (Fin l))
    (hST : ((gridMultigraph fromBus toBus).restrict
      (protectedBranches : Set (Fin l))).IsSpanningTree (gridMultigraph fromBus toBus))
    (c : Fin n → ℝ)
    (hcTo : ∀ e ∈ protectedBranches, fromBus e = 0 → ∀ hto : toBus e ≠ 0,
      c ((toBus e).pred hto) = 0)
    (hcFrom : ∀ e ∈ protectedBranches, toBus e = 0 → ∀ hfrom : fromBus e ≠ 0,
      c ((fromBus e).pred hfrom) = 0)
    (hcBoth : ∀ e ∈ protectedBranches, ∀ (hfrom : fromBus e ≠ 0) (hto : toBus e ≠ 0),
      c ((fromBus e).pred hfrom) = c ((toBus e).pred hto)) :
    c = 0 := by
  by_contra hc0
  have hcond : MultiBranchStealthCond fromBus toBus protectedBranches c :=
    (multiBranchStealthCond_iff fromBus toBus protectedBranches c).mpr
      fun e he ↦ ⟨hcBoth e he, hcTo e he, hcFrom e he⟩
  exact no_multiBranchMTD_attack_of_isSpanningTree
    fromBus toBus protectedBranches hST ⟨c, hc0, hcond⟩

/-- Existence of a spanning-tree MTD countermeasure (Section IV.B): on any connected `(n + 1)`-bus
power system, there exists a subset of branches `protectedBranches` forming a spanning tree (and
hence eliminating all Theorem 3 stealth attacks). -/
theorem exists_spanningTree_countermeasure
    (fromBus toBus : Fin l → Fin (n + 1))
    (hconn : (gridMultigraph fromBus toBus).Connected) :
    ∃ protectedBranches : Finset (Fin l),
      ((gridMultigraph fromBus toBus).restrict
        (protectedBranches : Set (Fin l))).IsSpanningTree (gridMultigraph fromBus toBus) ∧
      ¬ ∃ c : Fin n → ℝ, c ≠ 0 ∧ MultiBranchStealthCond fromBus toBus protectedBranches c := by
  classical
  obtain ⟨T, hT⟩ := hconn.exists_isSpanningTree
  let S : Finset (Fin l) := Finset.univ.filter (fun e : Fin l ↦ e ∈ E(T))
  have hSset : (S : Set (Fin l)) = E(T) := by
    ext e
    simp [S]
  have hrestrict : (gridMultigraph fromBus toBus).restrict (S : Set (Fin l)) = T := by
    refine Graph.ext (by simp [hT.vertexSet_eq]) fun e x y ↦ ?_
    simp [hSset, hT.le.isLink_iff', and_comm]
  have hST : ((gridMultigraph fromBus toBus).restrict (S : Set (Fin l))).IsSpanningTree
      (gridMultigraph fromBus toBus) := by
    rw [hrestrict]
    exact hT
  exact ⟨S, hST, no_multiBranchMTD_attack_of_isSpanningTree fromBus toBus S hST⟩

/-- Any spanning-tree MTD countermeasure on an `(n + 1)`-bus power system protects exactly `n`
branches (corresponding to the Minimum Spanning Tree branch count `n` in Tables 1–2). -/
theorem card_eq_of_isSpanningTree_countermeasure
    (fromBus toBus : Fin l → Fin (n + 1)) (protectedBranches : Finset (Fin l))
    (hST : ((gridMultigraph fromBus toBus).restrict
      (protectedBranches : Set (Fin l))).IsSpanningTree (gridMultigraph fromBus toBus)) :
    protectedBranches.card = n := by
  have hcard := card_eq_card_sub_one_of_isSpanningTree
    (G := gridMultigraph fromBus toBus) rfl rfl hST
  simpa using hcard

/-- Minimum branch cardinality (Section IV.B): any connected spanning protection set of branches
on an `(n + 1)`-bus power system contains at least `n` branches, so spanning trees achieve the
minimum edge cardinality `n`. -/
theorem min_card_of_connected_countermeasure
    (fromBus toBus : Fin l → Fin (n + 1)) (protectedBranches : Finset (Fin l))
    (hconn : ((gridMultigraph fromBus toBus).restrict
      (protectedBranches : Set (Fin l))).Connected) :
    n ≤ protectedBranches.card := by
  have hle := card_sub_one_le_ncard_of_connected
    (G := gridMultigraph fromBus toBus) rfl hconn
  rw [Set.ncard_coe_finset] at hle
  simpa using hle

end SpanningTreeCountermeasure

/-! ### Section V Witness: IEEE 14-Bus Test System (Fig. 3 and Table 1) -/

section Ieee14Witness

/-- Starting bus `f(e_k)` (0-based `Fin 14` corresponding to buses `1..14`) for the 20 branches
`B1..B20` of the IEEE 14-bus test system shown in Fig. 3 (`result_figure/14_MST.jpeg`). -/
def ieee14FromBus : Fin 20 → Fin 14 :=
  ![0, 0, 1, 1, 1, 2, 3, 3, 3, 4, 5, 5, 5, 6, 6, 8, 8, 9, 11, 12]

/-- Ending bus `t(e_k)` (0-based `Fin 14` corresponding to buses `1..14`) for the 20 branches
`B1..B20` of the IEEE 14-bus test system shown in Fig. 3 (`result_figure/14_MST.jpeg`). -/
def ieee14ToBus : Fin 20 → Fin 14 :=
  ![1, 4, 2, 3, 4, 3, 4, 6, 8, 5, 10, 11, 12, 7, 8, 9, 13, 10, 12, 13]

/-- The 13 branches `{B1, B2, B3, B4, B8, B9, B10, B11, B12, B13, B14, B16, B17}` (0-based indices
`{0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 15, 16}`) highlighted in red in Fig. 3
(`result_figure/14_MST.jpeg`) and reported in Table 1 (`13` branches, `65%`). -/
def ieee14MstBranches : Finset (Fin 20) :=
  {0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 15, 16}

private lemma ieee14_reachable_from_zero (y : Fin 14) :
    ((gridMultigraph ieee14FromBus ieee14ToBus).restrict
      (ieee14MstBranches : Set (Fin 20))).Reachable 0 y := by
  have hedge : ∀ (e : Fin 20) (u v : Fin 14),
      e ∈ ieee14MstBranches → ieee14FromBus e = u → ieee14ToBus e = v →
      ((gridMultigraph ieee14FromBus ieee14ToBus).restrict
        (ieee14MstBranches : Set (Fin 20))).Reachable u v := by
    intro e u v he hu hv
    exact Graph.IsLink.reachable (e := e) ⟨he, Or.inl ⟨hu, hv⟩⟩
  have h01 := hedge 0 0 1 (by decide) rfl rfl
  have h04 := hedge 1 0 4 (by decide) rfl rfl
  have h12 := hedge 2 1 2 (by decide) rfl rfl
  have h13 := hedge 3 1 3 (by decide) rfl rfl
  have h36 := hedge 7 3 6 (by decide) rfl rfl
  have h38 := hedge 8 3 8 (by decide) rfl rfl
  have h45 := hedge 9 4 5 (by decide) rfl rfl
  have h5_10 := hedge 10 5 10 (by decide) rfl rfl
  have h5_11 := hedge 11 5 11 (by decide) rfl rfl
  have h5_12 := hedge 12 5 12 (by decide) rfl rfl
  have h67 := hedge 13 6 7 (by decide) rfl rfl
  have h89 := hedge 15 8 9 (by decide) rfl rfl
  have h8_13 := hedge 16 8 13 (by decide) rfl rfl
  fin_cases y
  · exact Graph.Reachable.refl (by simp)
  · exact h01
  · exact h01.trans h12
  · exact h01.trans h13
  · exact h04
  · exact h04.trans h45
  · exact (h01.trans h13).trans h36
  · exact ((h01.trans h13).trans h36).trans h67
  · exact (h01.trans h13).trans h38
  · exact ((h01.trans h13).trans h38).trans h89
  · exact (h04.trans h45).trans h5_10
  · exact (h04.trans h45).trans h5_11
  · exact (h04.trans h45).trans h5_12
  · exact ((h01.trans h13).trans h38).trans h8_13

/-- Verification of Fig. 3 and Table 1: the IEEE 14-bus grid is connected, `ieee14MstBranches`
forms a spanning tree of cardinality `13` (`n = 13` out of `l = 20` branches), and Lemma 5 rules
out any nonzero Multi-Branch MTD stealth attack under this protection set. -/
theorem ieee14_mst_countermeasure_witness :
    (gridMultigraph ieee14FromBus ieee14ToBus).Connected ∧
      ((gridMultigraph ieee14FromBus ieee14ToBus).restrict
        (ieee14MstBranches : Set (Fin 20))).IsSpanningTree
        (gridMultigraph ieee14FromBus ieee14ToBus) ∧
      ieee14MstBranches.card = 13 ∧
      ¬ ∃ c : Fin 13 → ℝ, c ≠ 0 ∧
        MultiBranchStealthCond ieee14FromBus ieee14ToBus ieee14MstBranches c := by
  have hconnSub : ((gridMultigraph ieee14FromBus ieee14ToBus).restrict
      (ieee14MstBranches : Set (Fin 20))).Connected :=
    Graph.connected_iff_forall_reachable.mpr
      ⟨⟨0, by simp⟩, fun u v _ _ ↦
        (ieee14_reachable_from_zero u).symm.trans (ieee14_reachable_from_zero v)⟩
  have hconn : (gridMultigraph ieee14FromBus ieee14ToBus).Connected :=
    Graph.connected_iff_forall_reachable.mpr
      ⟨⟨0, by simp⟩, fun u v _ _ ↦
        (hconnSub.reachable (by simp) (by simp)).mono Graph.restrict_le⟩
  have hcard : ieee14MstBranches.card = 13 := by decide
  have hncard : (ieee14MstBranches : Set (Fin 20)).ncard = Fintype.card (Fin 14) - 1 := by
    rw [Set.ncard_coe_finset, hcard]
    simp
  have hST : ((gridMultigraph ieee14FromBus ieee14ToBus).restrict
      (ieee14MstBranches : Set (Fin 20))).IsSpanningTree
      (gridMultigraph ieee14FromBus ieee14ToBus) :=
    (isSpanningTree_iff_connected_and_ncard_eq rfl rfl).mpr ⟨hconnSub, hncard⟩
  exact ⟨hconn, hST, hcard,
    no_multiBranchMTD_attack_of_isSpanningTree ieee14FromBus ieee14ToBus ieee14MstBranches hST⟩

/-- Non-vacuity witness on the IEEE 14-bus test system: if the operator protects the 12 branches
`ieee14MstBranches.erase 13` (omitting bridge branch `B14` between bus 7 and bus 8), then the unit
state injection `c = Pi.single 6 1` on bus 8 yields an MTD-resilient stealth attack `a = H *ᵥ c`
for any nonzero branch admittances `b`, any admittance perturbation `Δb` keeping post-MTD
admittances nonzero, any positive diagonal weights `w`, and any measurement vector `y`, with zero
attack injection on all 12 protected branches. -/
theorem ieee14_partial_mtd_attack_witness
    (b Δb : Fin 20 → ℝ)
    (S : Finset (Fin 20)) (hS : S = ieee14MstBranches.erase 13)
    (hb' : ∀ i : Fin 20, mtdAdmittance b S Δb i ≠ 0)
    (w : Fin 14 ⊕ Fin 20 ⊕ Fin 20 → ℝ) (hw : ∀ i, 0 < w i)
    (y : Fin 14 ⊕ Fin 20 ⊕ Fin 20 → ℝ) :
    let c : Fin 13 → ℝ := Pi.single (6 : Fin 13) (1 : ℝ)
    c ≠ 0 ∧
      IsMtdStealthAttack (mtdJacobian ieee14FromBus ieee14ToBus b S Δb) (Matrix.diagonal w) y
        (systemJacobian ieee14FromBus ieee14ToBus b *ᵥ c) ∧
      ∀ e ∈ S,
        (systemJacobian ieee14FromBus ieee14ToBus b *ᵥ c) (Sum.inr (Sum.inl e)) = 0 ∧
        (systemJacobian ieee14FromBus ieee14ToBus b *ᵥ c) (Sum.inr (Sum.inr e)) = 0 := by
  intro c
  have hc0 : c ≠ 0 := by
    intro h
    have h6 : c (6 : Fin 13) = 0 := congrFun h (6 : Fin 13)
    simp [c] at h6
  have hcBus : ∀ u : Fin 14, padBus c u = if u = (7 : Fin 14) then 1 else 0 := by
    intro u
    fin_cases u <;> simp [c]
  have hcond : MultiBranchStealthCond ieee14FromBus ieee14ToBus S c := by
    intro e he
    rw [hcBus (ieee14FromBus e), hcBus (ieee14ToBus e)]
    rw [hS] at he
    fin_cases e <;> simp [ieee14MstBranches] at he <;>
      simp [ieee14FromBus, ieee14ToBus]
  refine ⟨hc0, ?_, fun e he ↦
    multiBranchMTD_flow_injection_eq_zero_blocks ieee14FromBus ieee14ToBus b S hcond he⟩
  exact multiBranchMTD_stealthAttack ieee14FromBus ieee14ToBus b Δb S
    ieee14_mst_countermeasure_witness.1 hb' w hw hc0 hcond y

end Ieee14Witness

end Papers.arxiv_2411_16024
