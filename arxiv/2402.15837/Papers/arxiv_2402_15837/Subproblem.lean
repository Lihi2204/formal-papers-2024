module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_15837.Defs
public import Papers.arxiv_2402_15837.FixedDimILP
public import Papers.arxiv_2402_15837.LocalPartition
public import Papers.arxiv_2402_15837.PairReconstruct
public import Papers.arxiv_2402_15837.SortedSubset
public import Papers.arxiv_2402_15837.SubproblemGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solving Well-Structured Subproblems (Section 3.3, Lemma 12)

This module completes Section 3.3 (`main.tex:523-710`), proving **Lemma 12 (`lem-restricted`,
`main.tex:526-528`)**: `subproblemAlgo` formulates the constant-size bounded ILP minimizing
`repairedRoundedCost`, solves it via `solveBoundedILP` (`FixedDimILP.lean`), and reconstructs a
duplicate-free edge list via `reconstructFromValidPair` (`PairReconstruct.lean`), yielding a
`(1 + ε/5)`-approximation for `Prob(Q)` in `O_{d,ε}(|Q|)` time for any `δ`-approximate penalty
with `0 ≤ δ ≤ ε / 44` and any `L_p`-norm (`1 ≤ p ≤ ∞`).

## Main definitions

- `subproblemConst`, `subproblemAlgo`: explicit `O_{d,ε}(1)` time constant and `O_{d,ε}(|Q|)`
  algorithm for Lemma 12.

## Main results

- `subproblemAlgo_spec` (**Lemma 12**).
-/

public section

namespace Papers.arxiv_2402_15837

open Cslib.Algorithms.Lean
open scoped ENNReal BigOperators

section SubproblemAlgorithm

variable {d n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- Explicit `O_{d,ε}(1)` time constant for Lemma 12 (`lem-restricted`, `main.tex:526-528`). -/
public noncomputable def subproblemConst (d : ℕ) (ε : ℝ) : ℕ :=
  let R := (subprobGridSteps d ε) ^ d
  (d + 5) + 4 * R + 4 * R ^ 2 + R * (R + R ^ 2) + ilpTimeConst R (R + R ^ 2)

/-- **Algorithm for Lemma 12 (`lem-restricted`, `main.tex:526-528`)**:
Solves `Prob(Q)` to within `(1 + ε/5)` in `O_{d,ε}(|Q|)` time by formulating the constant-size
bounded ILP for `repairedRoundedCost`, solving it via `solveBoundedILP`, and reconstructing a
duplicate-free edge list via `reconstructFromValidPair`. -/
public noncomputable def subproblemAlgo (I : IndexedPointSet d p C) (hn : I.size = n)
    (pen : LpPoint d p → ℝ) (ε : ℝ) (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size) :
    TimeM ℕ (List (Fin sub.size × Fin sub.size)) := do
  if h0 : sub.size = 0 then
    pure []
  else if d = 0 then
    pure []
  else
    let hm : 0 < sub.size := Nat.pos_of_ne_zero h0
    let Q := sub.toFinset I hn
    let w := subprobBoxWidth d ε (minPen Q pen)
    let r := subprobGridSteps d ε
    let hr := subprobGridSteps_pos d ε
    let eqv := cellEquiv d r
    -- Find bounding box & scatter points into `r^d` grid cells.
    TimeM.tick ((d + 2) * sub.size)
    let cellArr ← scatterList (fun u : Fin sub.size =>
      eqv (subprobCellIdx Q w r hr (localPt I hn sub hsz u))) id (List.finRange sub.size)
    TimeM.tick (r ^ d)
    let active : List (Fin (r ^ d)) :=
      (List.finRange (r ^ d)).filter fun idx => !(cellArr.getD idx.1 []).isEmpty
    let K := active.length
    let ptsOf (a : Fin K) : List (Fin sub.size) := cellArr.getD (active[a.1]'a.2).1 []
    let repOf (a : Fin K) : Fin sub.size := (ptsOf a).headD ⟨0, hm⟩
    let cellOf (a : Fin K) : Fin d → Fin r := eqv.symm (active[a.1]'a.2)
    let colOf (a : Fin K) : C := I.cl (localPt I hn sub hsz (repOf a))
    let pairs := distinctColorPairs colOf
    let P := pairs.length
    TimeM.tick (K * K + K * (K + P))
    -- Construct bounded ILP `A *ᵥ z ≥ b`, `0 ≤ z ≤ u`, minimizing `c_obj ⬝ᵥ z`.
    let A : Matrix (Fin K) (Fin (K + P)) ℤ := fun a v =>
      Fin.addCases (fun i => if a = i then 1 else 0)
        (fun idx =>
          let ab := pairs[idx.1]'idx.2
          if a = ab.1 ∨ a = ab.2 then 1 else 0) v
    let b : Fin K → ℤ := fun a => ((ptsOf a).length : ℤ)
    let u : Fin (K + P) → ℕ :=
      Fin.addCases (fun i => (ptsOf i).length)
        (fun idx =>
          let ab := pairs[idx.1]'idx.2
          (ptsOf ab.1).length * (ptsOf ab.2).length)
    let δc := w / (r : ℝ)
    let c_obj : Fin (K + P) → ℤ :=
      Fin.addCases (fun i => roundedCoeff ε δc (cellPen Q pen w r hr (cellOf i)))
        (fun idx =>
          let ab := pairs[idx.1]'idx.2
          roundedCoeff ε δc
            (dist (subprobCellCenter Q w r (cellOf ab.1))
              (subprobCellCenter Q w r (cellOf ab.2))))
    let z ← solveBoundedILP A b u c_obj
    -- Decode `z` into a symmetric signature `fStar` and reconstruct edges in `O_{d,ε}(|Q|)`.
    let fStar (c₁ c₂ : Fin d → Fin r) : ℕ :=
      (List.finRange P).foldl (fun acc idx =>
        let ab := pairs[idx.1]'idx.2
        if (cellOf ab.1 = c₁ ∧ cellOf ab.2 = c₂) ∨ (cellOf ab.1 = c₂ ∧ cellOf ab.2 = c₁)
        then z (Fin.natAdd K idx) else acc) 0
    reconstructFromValidPair I hn pen ε sub hsz hm fStar

/-- Helper: folding a `Nodup` list of distinct cell pairs recovers `z (Fin.natAdd K idx)`. -/
private theorem foldl_decode_pair {K P : ℕ} {α : Type*} [DecidableEq α]
    (cellOf : Fin K → α) (hcell_inj : Function.Injective cellOf)
    (pairs : List (Fin K × Fin K)) (hP : pairs.length = P)
    (hnd : pairs.Nodup) (hlt : ∀ ab ∈ pairs, ab.1.1 < ab.2.1)
    (val : Fin P → ℕ) (c₁ c₂ : α) :
    let decode (L : List (Fin P)) (init : ℕ) : ℕ :=
      L.foldl (fun acc idx =>
        let ab := pairs[idx.1]'(by omega)
        if (cellOf ab.1 = c₁ ∧ cellOf ab.2 = c₂) ∨ (cellOf ab.1 = c₂ ∧ cellOf ab.2 = c₁)
        then val idx else acc) init
    (∀ idx : Fin P,
      let ab := pairs[idx.1]'(by omega)
      ((cellOf ab.1 = c₁ ∧ cellOf ab.2 = c₂) ∨ (cellOf ab.1 = c₂ ∧ cellOf ab.2 = c₁)) →
      decode (List.finRange P) 0 = val idx) ∧
    ((∀ idx : Fin P,
      let ab := pairs[idx.1]'(by omega)
      ¬((cellOf ab.1 = c₁ ∧ cellOf ab.2 = c₂) ∨ (cellOf ab.1 = c₂ ∧ cellOf ab.2 = c₁))) →
      decode (List.finRange P) 0 = 0) := by
  let matchP (idx : Fin P) : Prop :=
    let ab := pairs[idx.1]'(by omega)
    (cellOf ab.1 = c₁ ∧ cellOf ab.2 = c₂) ∨ (cellOf ab.1 = c₂ ∧ cellOf ab.2 = c₁)
  have huniq : ∀ idx₁ idx₂ : Fin P, matchP idx₁ → matchP idx₂ → idx₁ = idx₂ := by
    intro idx₁ idx₂ h₁ h₂
    let ab₁ := pairs[idx₁.1]'(by omega)
    let ab₂ := pairs[idx₂.1]'(by omega)
    have hlt₁ : ab₁.1.1 < ab₁.2.1 := hlt ab₁ (List.getElem_mem (by omega))
    have hlt₂ : ab₂.1.1 < ab₂.2.1 := hlt ab₂ (List.getElem_mem (by omega))
    have hab_eq : ab₁ = ab₂ := by
      rcases h₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Prod.ext (hcell_inj (h1a.trans h2a.symm)) (hcell_inj (h1b.trans h2b.symm))
      · have e1 : ab₁.1 = ab₂.2 := hcell_inj (h1a.trans h2b.symm)
        have e2 : ab₁.2 = ab₂.1 := hcell_inj (h1b.trans h2a.symm)
        rw [e1, e2] at hlt₁; omega
      · have e1 : ab₁.1 = ab₂.2 := hcell_inj (h1a.trans h2b.symm)
        have e2 : ab₁.2 = ab₂.1 := hcell_inj (h1b.trans h2a.symm)
        rw [e1, e2] at hlt₁; omega
      · exact Prod.ext (hcell_inj (h1a.trans h2a.symm)) (hcell_inj (h1b.trans h2b.symm))
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab_eq)
  have hfold_not : ∀ (L : List (Fin P)) (init : ℕ),
      (∀ idx ∈ L, ¬matchP idx) →
      L.foldl (fun acc idx => if matchP idx then val idx else acc) init = init := by
    intro L init hno
    induction L generalizing init with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.foldl_cons, ite_eq_right (hno x (List.mem_cons_self ..))]
      exact ih init (fun y hy => hno y (List.mem_cons_of_mem _ hy))
  have hfold_mem : ∀ (L : List (Fin P)) (init : ℕ) (idx : Fin P),
      idx ∈ L → matchP idx →
      L.foldl (fun acc i => if matchP i then val i else acc) init = val idx := by
    intro L init idx hmem hmatch
    induction L generalizing init with
    | nil => cases hmem
    | cons x rest ih =>
      simp only [List.foldl_cons]
      by_cases hx : matchP x
      · have hxeq : x = idx := huniq x idx hx hmatch
        subst hxeq
        simp only [ite_eq_left hx]
        by_cases hxr : x ∈ rest
        · exact ih (val x) hxr
        · exact hfold_not rest (val x) fun y hy hmy => hxr ((huniq y x hmy hx) ▸ hy)
      · simp only [ite_eq_right hx]
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · exact absurd hmatch hx
        · exact ih init hrest
  exact ⟨fun idx hm => hfold_mem (List.finRange P) 0 idx (List.mem_finRange idx) hm,
    fun hno => hfold_not (List.finRange P) 0 fun idx _ => hno idx⟩

/-- **Lemma 12 (`lem-restricted`, `main.tex:526-528`)**:
For every valid nonempty `SortedSubset` `sub` representing `Q ⊆ S` with
`W_Q ≤ 2 ⌈4d/ε⌉ (3/ε)^{⌈3/ε⌉} · min_{p ∈ Q} pen(p)`, `subproblemAlgo` computes in
`≤ subproblemConst d ε * |Q|` ticks a duplicate-free list of at most `|Q|` edges forming a
`(1 + ε/5)`-approximation solution for `Prob(Q)`. Holds for any `δ`-approximate penalty with
`0 ≤ δ ≤ ε / 44` and any `L_p`-norm (`1 ≤ p ≤ ∞`). -/
theorem subproblemAlgo_spec (I : IndexedPointSet d p C) (hn : I.size = n)
    {δ ε : ℝ} {pen : LpPoint d p → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfn : HasForeignNeighbor I.toFinset I.cl)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / 44)
    (hpen : IsApproxPenalty I.toFinset I.cl δ pen)
    (sub : SortedSubset d n) (hsub : IsValidSortedSubset I hn pen sub)
    (hm : 0 < sub.size)
    (hbox : boxSide (sub.toFinset I hn) ≤
      2 * (secondGridSteps d ε : ℝ) * (3 / ε) ^ firstGridWidth ε *
        minPen (sub.toFinset I hn) pen) :
    let Q := sub.toFinset I hn
    let res := subproblemAlgo I hn pen ε sub hsub.size_eq
    res.time ≤ subproblemConst d ε * sub.size ∧
    res.ret.length ≤ sub.size ∧
    IsNodupLocalEdges res.ret ∧
    edgesOfLocalList I hn sub hsub.size_eq res.ret ⊆ edgeSet Q I.cl ∧
    penCost Q pen (edgesOfLocalList I hn sub hsub.size_eq res.ret) ≤
      (1 + ε / 5) * penOpt Q I.cl pen := by
  classical
  let Q := sub.toFinset I hn
  have h0 : sub.size ≠ 0 := by omega
  have hQS : Q ⊆ I.toFinset := sub.toFinset_subset I hn
  have hpen_nn : ∀ x ∈ Q, 0 ≤ pen x := fun x hx => (hpen.pos hfn hδ0 (hQS hx)).le
  by_cases hd0 : d = 0
  · subst hd0
    have hres0 : subproblemAlgo I hn pen ε sub hsub.size_eq = pure [] := by
      unfold subproblemAlgo
      rw [dite_eq_right h0, ite_eq_left rfl]
    rw [hres0]
    refine ⟨by simp, by simp, by simp [isNodupLocalEdges_iff],
      by simp [TimeM.ret_pure, edgesOfLocalList_nil], ?_⟩
    rw [TimeM.ret_pure, edgesOfLocalList_nil]
    have hedge_empty : edgeSet Q I.cl = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet_iff]
        rintro ⟨_, _, hne⟩
        have hxy : x = y := by apply PiLp.ext; intro i; exact Fin.elim0 i
        exact hne (congrArg I.cl hxy)
    obtain ⟨Estar, hEopt⟩ := exists_isOptimalPen Q I.cl pen
    obtain ⟨hEsub, hEeq⟩ := isOptimalPen_iff.mp hEopt
    rw [hedge_empty, Finset.subset_empty] at hEsub
    rw [← hEeq, hEsub]
    have hnn : 0 ≤ penCost Q pen ∅ := by
      rw [penCost_eq_edgeCost_add_sum, edgeCost_empty, zero_add]
      exact Finset.sum_nonneg fun x hx => hpen_nn x (Finset.mem_sdiff.mp hx).1
    nlinarith
  · have hd : 1 ≤ d := by omega
    have hQne : Q.Nonempty := ⟨localPt I hn sub hsub.size_eq ⟨0, hm⟩, localPt_mem_toFinset hsub _⟩
    have hbox' : boxSide Q ≤ subprobBoxWidth d ε (minPen Q pen) := hbox
    let w := subprobBoxWidth d ε (minPen Q pen)
    let r := subprobGridSteps d ε
    have hr : 0 < r := subprobGridSteps_pos d ε
    let eqv := cellEquiv d r
    let cellIdxOf (u : Fin sub.size) : Fin (r ^ d) :=
      eqv (subprobCellIdx Q w r hr (localPt I hn sub hsub.size_eq u))
    let scatRes := scatterList cellIdxOf id (List.finRange sub.size)
    have hscat_sz : scatRes.ret.size = r ^ d := (scatterList_spec cellIdxOf id _).1
    have hscat_eq : ∀ idx : Fin (r ^ d),
        scatRes.ret[idx.1]'(by omega) =
          (List.finRange sub.size).filter fun u => cellIdxOf u == idx := fun idx => by
      have h := (scatterList_spec cellIdxOf id (List.finRange sub.size)).2 idx
      rw [h, List.map_id]
    have hscat_getD : ∀ idx : Fin (r ^ d),
        scatRes.ret.getD idx.1 [] = scatRes.ret[idx.1]'(by omega) := fun idx => by
      simp [Array.getD, hscat_sz]
    let active : List (Fin (r ^ d)) :=
      (List.finRange (r ^ d)).filter fun idx => !(scatRes.ret.getD idx.1 []).isEmpty
    have hact_nd : active.Nodup := (List.nodup_finRange (r ^ d)).filter _
    let K := active.length
    have hK_le : K ≤ r ^ d := (List.length_filter_le _ _).trans (by simp)
    let ptsOf (a : Fin K) : List (Fin sub.size) := scatRes.ret.getD (active[a.1]'a.2).1 []
    let repOf (a : Fin K) : Fin sub.size := (ptsOf a).headD ⟨0, hm⟩
    let cellOf (a : Fin K) : Fin d → Fin r := eqv.symm (active[a.1]'a.2)
    let colOf (a : Fin K) : C := I.cl (localPt I hn sub hsub.size_eq (repOf a))
    let pairs := distinctColorPairs colOf
    let P := pairs.length
    have hP_le : P ≤ (r ^ d) ^ 2 :=
      (distinctColorPairs_length_le colOf).trans (by rw [sq]; exact Nat.mul_le_mul hK_le hK_le)
    have hpts_mem : ∀ (a : Fin K) (u : Fin sub.size),
        u ∈ ptsOf a ↔ subprobCellIdx Q w r hr (localPt I hn sub hsub.size_eq u) = cellOf a := by
      intro a u
      simp only [ptsOf, hscat_getD, hscat_eq, List.mem_filter, List.mem_finRange, true_and,
        beq_iff_eq, cellIdxOf, cellOf]
      exact eqv.eq_symm_apply.symm
    have hpts_nd : ∀ a : Fin K, (ptsOf a).Nodup := fun a => by
      simp only [ptsOf, hscat_getD, hscat_eq]
      exact (List.nodup_finRange sub.size).filter _
    have hpts_ne : ∀ a : Fin K, ptsOf a ≠ [] := fun a => by
      have hmem : active[a.1]'a.2 ∈ active := List.getElem_mem a.2
      simp only [active, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hmem
      exact hmem
    have hrep_mem : ∀ a : Fin K, repOf a ∈ ptsOf a := fun a => by
      cases h : ptsOf a with
      | nil => exact absurd h (hpts_ne a)
      | cons x xs => simp [repOf, h]
    have hcell_inj : Function.Injective cellOf := fun a₁ a₂ h => by
      have h1 : active[a₁.1]'a₁.2 = active[a₂.1]'a₂.2 := eqv.symm.injective h
      exact Fin.ext ((List.Nodup.getElem_inj_iff hact_nd).mp h1)
    have hcell_mem_ne : ∀ a : Fin K, cellOf a ∈ nonemptyCells Q w r hr := fun a => by
      rw [mem_nonemptyCells_iff]
      refine ⟨localPt I hn sub hsub.size_eq (repOf a), (mem_cellPoints_iff hr).mpr
        ⟨localPt_mem_toFinset hsub _, (hpts_mem a (repOf a)).mp (hrep_mem a)⟩⟩
    have hcell_surj : ∀ c ∈ nonemptyCells Q w r hr, ∃ a : Fin K, cellOf a = c := by
      intro c hc
      obtain ⟨x, hx⟩ := (mem_nonemptyCells_iff hr).mp hc
      rw [mem_cellPoints_iff] at hx
      obtain ⟨u, hu_eq⟩ := (hsub.mem_toFinset_iff x).mp hx.1
      have hu_pt : localPt I hn sub hsub.size_eq u = x := by rw [localPt_eq]; exact hu_eq
      have hidx_ne : scatRes.ret.getD (eqv c).1 [] ≠ [] := by
        have hu_in : u ∈ scatRes.ret.getD (eqv c).1 [] := by
          rw [hscat_getD, hscat_eq, List.mem_filter]
          refine ⟨List.mem_finRange u, beq_iff_eq.mpr ?_⟩
          simp only [cellIdxOf, hu_pt, hx.2]
        intro h; rw [h] at hu_in; cases hu_in
      have hmem_act : eqv c ∈ active := by
        simp only [active, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
          List.isEmpty_eq_false_iff]
        exact hidx_ne
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem_act
      exact ⟨⟨i, hi⟩, by simp only [cellOf, hget, Equiv.symm_apply_apply]⟩
    have hcol_eq : ∀ a : Fin K,
        colOf a = cellColor Q I.cl w r hr (cellOf a) (hcell_mem_ne a) := fun a => by
      have hmem : localPt I hn sub hsub.size_eq (repOf a) ∈ cellPoints Q w r hr (cellOf a) :=
        (mem_cellPoints_iff hr).mpr ⟨localPt_mem_toFinset hsub _,
          (hpts_mem a (repOf a)).mp (hrep_mem a)⟩
      exact cl_eq_cellColor hd hε hε1 hfn hδ0 hpen hQS hQne hbox' (hcell_mem_ne a) hmem
    have hpts_card : ∀ a : Fin K, (ptsOf a).length = (cellPoints Q w r hr (cellOf a)).card := by
      intro a
      have himg : (ptsOf a).toFinset.image (localPt I hn sub hsub.size_eq) =
          cellPoints Q w r hr (cellOf a) := by
        ext x
        simp only [Finset.mem_image, List.mem_toFinset, hpts_mem, mem_cellPoints_iff]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨localPt_mem_toFinset hsub u, hu⟩
        · rintro ⟨hxQ, hxidx⟩
          obtain ⟨u, hu_eq⟩ := (hsub.mem_toFinset_iff x).mp hxQ
          have hu_pt : localPt I hn sub hsub.size_eq u = x := by rw [localPt_eq]; exact hu_eq
          exact ⟨u, by rwa [hu_pt], hu_pt⟩
      rw [← himg, Finset.card_image_of_injective _ (localPt_injective hsub),
        List.toFinset_card_of_nodup (hpts_nd a)]
    let A : Matrix (Fin K) (Fin (K + P)) ℤ := fun a v =>
      Fin.addCases (fun i => if a = i then 1 else 0)
        (fun idx =>
          let ab := pairs[idx.1]'idx.2
          if a = ab.1 ∨ a = ab.2 then 1 else 0) v
    let b : Fin K → ℤ := fun a => ((ptsOf a).length : ℤ)
    let u : Fin (K + P) → ℕ :=
      Fin.addCases (fun i => (ptsOf i).length)
        (fun idx =>
          let ab := pairs[idx.1]'idx.2
          (ptsOf ab.1).length * (ptsOf ab.2).length)
    let δc := w / (r : ℝ)
    let c_obj : Fin (K + P) → ℤ :=
      Fin.addCases (fun i => roundedCoeff ε δc (cellPen Q pen w r hr (cellOf i)))
        (fun idx =>
          let ab := pairs[idx.1]'idx.2
          roundedCoeff ε δc
            (dist (subprobCellCenter Q w r (cellOf ab.1))
              (subprobCellCenter Q w r (cellOf ab.2))))
    have hA_le1 : ∀ a v, |A a v| ≤ 1 := fun a v => by
      refine Fin.addCases (fun i => ?_) (fun idx => ?_) v <;>
        simp only [A, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;> norm_num
    have hu_feas : ∀ a : Fin K, b a ≤ ∑ v : Fin (K + P), A a v * (u v : ℤ) := fun a => by
      rw [Fin.sum_univ_add]
      have hleft : ∑ i : Fin K, A a (Fin.castAdd P i) * (u (Fin.castAdd P i) : ℤ) = b a := by
        simp only [A, u, Fin.addCases_left, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, b]
      have hright_nn : 0 ≤ ∑ idx : Fin P, A a (Fin.natAdd K idx) * (u (Fin.natAdd K idx) : ℤ) := by
        refine Finset.sum_nonneg fun idx _ => ?_
        simp only [A, Fin.addCases_right]
        split_ifs
        · simp
        · simp
      linarith
    have hilp := solveBoundedILP_spec A hA_le1 b u c_obj hu_feas
    let z := (solveBoundedILP A b u c_obj).ret
    let fStar (c₁ c₂ : Fin d → Fin r) : ℕ :=
      (List.finRange P).foldl (fun acc idx =>
        let ab := pairs[idx.1]'idx.2
        if (cellOf ab.1 = c₁ ∧ cellOf ab.2 = c₂) ∨ (cellOf ab.1 = c₂ ∧ cellOf ab.2 = c₁)
        then z (Fin.natAdd K idx) else acc) 0
    let gStar (c : Fin d → Fin r) : ℕ :=
      if hc : c ∈ nonemptyCells Q w r hr then z (Fin.castAdd P (hcell_surj c hc).choose) else 0
    have hdec := fun c₁ c₂ => foldl_decode_pair cellOf hcell_inj pairs rfl
      (distinctColorPairs_nodup colOf)
      (fun ab hab => ((mem_distinctColorPairs_iff colOf ab.1 ab.2).mp hab).1)
      (fun idx => z (Fin.natAdd K idx)) c₁ c₂
    have hfStar_pair : ∀ idx : Fin P,
        fStar (cellOf (pairs[idx.1]'idx.2).1) (cellOf (pairs[idx.1]'idx.2).2) =
          z (Fin.natAdd K idx) := fun idx =>
      (hdec _ _).1 idx (Or.inl ⟨rfl, rfl⟩)
    have hp_mem : ∀ idx : Fin P,
        (pairs[idx.1]'idx.2).1.1 < (pairs[idx.1]'idx.2).2.1 ∧
        colOf (pairs[idx.1]'idx.2).1 ≠ colOf (pairs[idx.1]'idx.2).2 := fun idx =>
      (mem_distinctColorPairs_iff colOf (pairs[idx.1]'idx.2).1 (pairs[idx.1]'idx.2).2).mp
        (List.getElem_mem idx.2)
    have hfStar_symm : ∀ c₁ c₂, fStar c₁ c₂ = fStar c₂ c₁ := fun c₁ c₂ => by
      by_cases hex : ∃ idx : Fin P,
          (cellOf (pairs[idx.1]'idx.2).1 = c₁ ∧ cellOf (pairs[idx.1]'idx.2).2 = c₂) ∨
          (cellOf (pairs[idx.1]'idx.2).1 = c₂ ∧ cellOf (pairs[idx.1]'idx.2).2 = c₁)
      · obtain ⟨idx, hidx⟩ := hex
        exact ((hdec c₁ c₂).1 idx hidx).trans ((hdec c₂ c₁).1 idx hidx.symm).symm
      · have hex' : ∀ idx : Fin P,
            ¬((cellOf (pairs[idx.1]'idx.2).1 = c₁ ∧ cellOf (pairs[idx.1]'idx.2).2 = c₂) ∨
              (cellOf (pairs[idx.1]'idx.2).1 = c₂ ∧ cellOf (pairs[idx.1]'idx.2).2 = c₁)) :=
          fun idx h => hex ⟨idx, h⟩
        exact ((hdec c₁ c₂).2 hex').trans ((hdec c₂ c₁).2 fun idx h => hex' idx h.symm).symm
    have hgStar_cell : ∀ a : Fin K, gStar (cellOf a) = z (Fin.castAdd P a) := fun a => by
      simp only [gStar, dite_eq_left (hcell_mem_ne a)]
      congr 1; congr 1
      exact hcell_inj (hcell_surj (cellOf a) (hcell_mem_ne a)).choose_spec
    -- Helper relating `∑ c' ∈ nonemptyCells, f (cellOf a) c'` to ILP row `a` for any symmetric
    -- valid-like `f`.
    have hrow_sum : ∀ (f' : (Fin d → Fin r) → (Fin d → Fin r) → ℕ)
        (hfs : ∀ c₁ ∈ nonemptyCells Q w r hr, ∀ c₂ ∈ nonemptyCells Q w r hr, f' c₁ c₂ = f' c₂ c₁)
        (hf0 : ∀ c₁ (h₁ : c₁ ∈ nonemptyCells Q w r hr) c₂ (h₂ : c₂ ∈ nonemptyCells Q w r hr),
          cellColor Q I.cl w r hr c₁ h₁ = cellColor Q I.cl w r hr c₂ h₂ → f' c₁ c₂ = 0)
        (a : Fin K),
        ∑ idx : Fin P,
          (if a = (pairs[idx.1]'idx.2).1 ∨ a = (pairs[idx.1]'idx.2).2
           then f' (cellOf (pairs[idx.1]'idx.2).1) (cellOf (pairs[idx.1]'idx.2).2) else 0) =
        ∑ c' ∈ nonemptyCells Q w r hr, f' (cellOf a) c' := by
      intro f' hfs hf0 a
      have hbi : (∑ c' ∈ nonemptyCells Q w r hr, f' (cellOf a) c') =
          ∑ i : Fin K, f' (cellOf a) (cellOf i) := by
        symm
        refine Finset.sum_bij (fun i _ => cellOf i) (fun i _ => hcell_mem_ne i)
          (fun i₁ _ i₂ _ h => hcell_inj h)
          (fun c' hc' => by obtain ⟨i, rfl⟩ := hcell_surj c' hc'; exact ⟨i, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hbi]
      let activeB := (Finset.univ : Finset (Fin K)).filter fun i => colOf a ≠ colOf i
      have hsum_actB : ∑ i : Fin K, f' (cellOf a) (cellOf i) =
          ∑ i ∈ activeB, f' (cellOf a) (cellOf i) := by
        rw [← Finset.sum_subset (Finset.subset_univ activeB)]
        intro i _ hi
        simp only [activeB, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hf0 (cellOf a) (hcell_mem_ne a) (cellOf i) (hcell_mem_ne i)
          (by rw [← hcol_eq a, ← hcol_eq i, hi])
      rw [hsum_actB, ← Finset.sum_filter]
      refine Finset.sum_bij (fun idx _ =>
          if a = (pairs[idx.1]'idx.2).1 then (pairs[idx.1]'idx.2).2 else (pairs[idx.1]'idx.2).1)
        (fun idx hidx => by
          have hor := (Finset.mem_filter.mp hidx).2
          have hmem := hp_mem idx
          simp only [activeB, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hor with h1 | h2
          · rw [ite_eq_left h1, h1]; exact hmem.2
          · have hne : a ≠ (pairs[idx.1]'idx.2).1 := fun h => by rw [← h, h2] at hmem; omega
            rw [ite_eq_right hne, h2]; exact Ne.symm hmem.2)
        (fun idx₁ h₁ idx₂ h₂ heq => by
          have hor₁ := (Finset.mem_filter.mp h₁).2
          have hor₂ := (Finset.mem_filter.mp h₂).2
          have hm₁ := (hp_mem idx₁).1
          have hm₂ := (hp_mem idx₂).1
          have hpair_eq : pairs[idx₁.1]'idx₁.2 = pairs[idx₂.1]'idx₂.2 := by
            rcases hor₁ with h₁a | h₁b <;> rcases hor₂ with h₂a | h₂b
            · rw [ite_eq_left h₁a, ite_eq_left h₂a] at heq
              exact Prod.ext (h₁a.symm.trans h₂a) heq
            · have hne₂ : a ≠ (pairs[idx₂.1]'idx₂.2).1 := fun h => by rw [← h, h₂b] at hm₂; omega
              rw [ite_eq_left h₁a, ite_eq_right hne₂] at heq
              rw [← h₁a] at hm₁; rw [← h₂b, ← heq] at hm₂; omega
            · have hne₁ : a ≠ (pairs[idx₁.1]'idx₁.2).1 := fun h => by rw [← h, h₁b] at hm₁; omega
              rw [ite_eq_right hne₁, ite_eq_left h₂a] at heq
              rw [← h₁b] at hm₁; rw [← h₂a, ← heq] at hm₂; omega
            · have hne₁ : a ≠ (pairs[idx₁.1]'idx₁.2).1 := fun h => by rw [← h, h₁b] at hm₁; omega
              have hne₂ : a ≠ (pairs[idx₂.1]'idx₂.2).1 := fun h => by rw [← h, h₂b] at hm₂; omega
              rw [ite_eq_right hne₁, ite_eq_right hne₂] at heq
              exact Prod.ext heq (h₁b.symm.trans h₂b)
          exact Fin.ext ((List.Nodup.getElem_inj_iff (distinctColorPairs_nodup colOf)).mp hpair_eq))
        (fun i hi => by
          have hcol : colOf a ≠ colOf i := (Finset.mem_filter.mp hi).2
          rcases lt_trichotomy a.1 i.1 with hlt | heq | hgt
          · have hmem : (a, i) ∈ pairs := (mem_distinctColorPairs_iff colOf a i).mpr ⟨hlt, hcol⟩
            obtain ⟨idx, hlt_p, hget⟩ := List.mem_iff_getElem.mp hmem
            refine ⟨⟨idx, hlt_p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inl (by simp [hget])⟩,
              by simp [hget]⟩
          · exact absurd (congrArg colOf (Fin.ext heq)) hcol
          · have hmem : (i, a) ∈ pairs :=
              (mem_distinctColorPairs_iff colOf i a).mpr ⟨hgt, Ne.symm hcol⟩
            obtain ⟨idx, hlt_p, hget⟩ := List.mem_iff_getElem.mp hmem
            have hne : a ≠ i := fun h => by subst h; omega
            refine ⟨⟨idx, hlt_p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr (by simp [hget])⟩,
              by simp [hget, hne]⟩)
        (fun idx hidx => by
          have hor := (Finset.mem_filter.mp hidx).2
          have hm := (hp_mem idx).1
          rcases hor with h1 | h2
          · rw [ite_eq_left h1, ← h1]
          · have hne : a ≠ (pairs[idx.1]'idx.2).1 := fun h => by rw [← h, h2] at hm; omega
            rw [ite_eq_right hne, h2]
            exact hfs _ (hcell_mem_ne _) _ (hcell_mem_ne _))
    -- Verify `IsValidPair Q I.cl w r hr fStar gStar`.
    have hfStar_zero_same : ∀ c₁ (h₁ : c₁ ∈ nonemptyCells Q w r hr)
        c₂ (h₂ : c₂ ∈ nonemptyCells Q w r hr),
        cellColor Q I.cl w r hr c₁ h₁ = cellColor Q I.cl w r hr c₂ h₂ → fStar c₁ c₂ = 0 := by
      intro c₁ h₁ c₂ h₂ hcol
      refine (hdec c₁ c₂).2 fun idx hmatch => ?_
      have hne := (hp_mem idx).2
      rw [hcol_eq, hcol_eq] at hne
      rcases hmatch with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hne (by simpa only [e1, e2] using hcol)
      · exact hne (by simpa only [e1, e2] using hcol.symm)
    have hval_star : IsValidPair Q I.cl w r hr fStar gStar := by
      refine ⟨fun c₁ h₁ c₂ h₂ => ⟨hfStar_symm c₁ c₂, hfStar_zero_same c₁ h₁ c₂ h₂, ?_⟩, ?_⟩
      · intro hne_col
        obtain ⟨a, rfl⟩ := hcell_surj c₁ h₁
        obtain ⟨b, rfl⟩ := hcell_surj c₂ h₂
        have hcol_ab : colOf a ≠ colOf b := by rw [hcol_eq a, hcol_eq b]; exact hne_col
        rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · have hmem : (a, b) ∈ pairs := (mem_distinctColorPairs_iff colOf a b).mpr ⟨hlt, hcol_ab⟩
          obtain ⟨idx, hlt_p, hget⟩ := List.mem_iff_getElem.mp hmem
          have h1 : fStar (cellOf a) (cellOf b) = z (Fin.natAdd K ⟨idx, hlt_p⟩) := by
            have := hfStar_pair ⟨idx, hlt_p⟩; rwa [hget] at this
          rw [h1, ← hpts_card a, ← hpts_card b]
          have hle : z (Fin.natAdd K ⟨idx, hlt_p⟩) ≤ u (Fin.natAdd K ⟨idx, hlt_p⟩) :=
            hilp.2.1 (Fin.natAdd K ⟨idx, hlt_p⟩)
          simp only [u, Fin.addCases_right, hget] at hle
          exact hle
        · exact absurd (congrArg colOf (Fin.ext heq)) hcol_ab
        · have hmem : (b, a) ∈ pairs :=
            (mem_distinctColorPairs_iff colOf b a).mpr ⟨hgt, Ne.symm hcol_ab⟩
          obtain ⟨idx, hlt_p, hget⟩ := List.mem_iff_getElem.mp hmem
          have h1 : fStar (cellOf a) (cellOf b) = z (Fin.natAdd K ⟨idx, hlt_p⟩) := by
            rw [hfStar_symm]; have := hfStar_pair ⟨idx, hlt_p⟩; rwa [hget] at this
          rw [h1, ← hpts_card a, ← hpts_card b, Nat.mul_comm]
          have hle : z (Fin.natAdd K ⟨idx, hlt_p⟩) ≤ u (Fin.natAdd K ⟨idx, hlt_p⟩) :=
            hilp.2.1 (Fin.natAdd K ⟨idx, hlt_p⟩)
          simp only [u, Fin.addCases_right, hget] at hle
          exact hle
      · intro c hc
        obtain ⟨a, rfl⟩ := hcell_surj c hc
        have hrow := hilp.2.2.1 a
        rw [Fin.sum_univ_add] at hrow
        have hleft : ∑ i : Fin K, A a (Fin.castAdd P i) * (z (Fin.castAdd P i) : ℤ) =
            (gStar (cellOf a) : ℤ) := by
          simp only [A, Fin.addCases_left, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true, hgStar_cell a]
        have hright : ∑ idx : Fin P, A a (Fin.natAdd K idx) * (z (Fin.natAdd K idx) : ℤ) =
            ((∑ c' ∈ nonemptyCells Q w r hr, fStar (cellOf a) c' : ℕ) : ℤ) := by
          rw [← hrow_sum fStar (fun c₁ _ c₂ _ => hfStar_symm c₁ c₂) hfStar_zero_same a,
            Nat.cast_sum]
          refine Finset.sum_congr rfl fun idx _ => ?_
          simp only [A, Fin.addCases_right, hfStar_pair idx]
          split_ifs <;> simp
        rw [hleft, hright, ← Nat.cast_add, show b a = ((cellPoints Q w r hr (cellOf a)).card : ℤ)
          by simp [b, hpts_card a]] at hrow
        exact_mod_cast hrow
    -- Objective identity: `repairedRoundedCost f' g' = 2 * ∑ v, c_obj v * z' v`.
    have hobj_eq : ∀ (f' : (Fin d → Fin r) → (Fin d → Fin r) → ℕ) (g' : (Fin d → Fin r) → ℕ)
        (z' : Fin (K + P) → ℕ),
        IsValidPair Q I.cl w r hr f' g' →
        (∀ a : Fin K, z' (Fin.castAdd P a) = g' (cellOf a)) →
        (∀ idx : Fin P, z' (Fin.natAdd K idx) =
          f' (cellOf (pairs[idx.1]'idx.2).1) (cellOf (pairs[idx.1]'idx.2).2)) →
        repairedRoundedCost Q pen ε w r hr f' g' = 2 * ∑ v : Fin (K + P), c_obj v * (z' v : ℤ) := by
      intro f' g' z' hvf' hzg hzf
      rw [repairedRoundedCost_eq_sum_add_two_mul_sum, Fin.sum_univ_add, mul_add]
      have hbi_g : ∑ c ∈ nonemptyCells Q w r hr,
          (g' c : ℤ) * roundedCoeff ε δc (cellPen Q pen w r hr c) =
          ∑ i : Fin K, c_obj (Fin.castAdd P i) * (z' (Fin.castAdd P i) : ℤ) := by
        symm
        refine Finset.sum_bij (fun i _ => cellOf i) (fun i _ => hcell_mem_ne i)
          (fun i₁ _ i₂ _ h => hcell_inj h)
          (fun c hc => by obtain ⟨i, rfl⟩ := hcell_surj c hc; exact ⟨i, Finset.mem_univ _, rfl⟩)
          (fun i _ => by simp only [c_obj, Fin.addCases_left, hzg i]; ring)
      have hbi_f : (∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
          (f' c c' : ℤ) * roundedCoeff ε δc
            (dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c'))) =
          2 * ∑ idx : Fin P, c_obj (Fin.natAdd K idx) * (z' (Fin.natAdd K idx) : ℤ) := by
        have h1 : (∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
            (f' c c' : ℤ) * roundedCoeff ε δc
              (dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c'))) =
            ∑ a : Fin K, ∑ b : Fin K,
              (f' (cellOf a) (cellOf b) : ℤ) * roundedCoeff ε δc
                (dist (subprobCellCenter Q w r (cellOf a)) (subprobCellCenter Q w r (cellOf b)))
                  := by
          symm
          refine Finset.sum_bij (fun a _ => cellOf a) (fun a _ => hcell_mem_ne a)
            (fun a₁ _ a₂ _ h => hcell_inj h)
            (fun c hc => by obtain ⟨a, rfl⟩ := hcell_surj c hc; exact ⟨a, Finset.mem_univ _, rfl⟩)
            (fun a _ => ?_)
          refine Finset.sum_bij (fun b _ => cellOf b) (fun b _ => hcell_mem_ne b)
            (fun b₁ _ b₂ _ h => hcell_inj h)
            (fun c' hc' => by
              obtain ⟨b, rfl⟩ := hcell_surj c' hc'
              exact ⟨b, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [h1]
        let F (a b : Fin K) : ℤ :=
          (f' (cellOf a) (cellOf b) : ℤ) * roundedCoeff ε δc
            (dist (subprobCellCenter Q w r (cellOf a)) (subprobCellCenter Q w r (cellOf b)))
        have hF_symm : ∀ a b, F a b = F b a := fun a b => by
          simp only [F, (hvf'.1 (cellOf a) (hcell_mem_ne a) (cellOf b) (hcell_mem_ne b)).1,
            dist_comm (subprobCellCenter Q w r (cellOf a))]
        have hF_zero : ∀ a b, colOf a = colOf b → F a b = 0 := fun a b hcol => by
          have hf0 := (hvf'.1 (cellOf a) (hcell_mem_ne a) (cellOf b) (hcell_mem_ne b)).2.1
            (by rw [← hcol_eq a, ← hcol_eq b, hcol])
          simp [F, hf0]
        -- Partition `Fin K × Fin K` into `a < b` (`col a ≠ col b`), `b < a` (`col a ≠ col b`), and
        -- `col a = col b`.
        have hsplit_ab : ∑ a : Fin K, ∑ b : Fin K, F a b =
            (∑ a : Fin K, ∑ b : Fin K, if a.1 < b.1 ∧ colOf a ≠ colOf b then F a b else 0) +
            (∑ a : Fin K, ∑ b : Fin K, if b.1 < a.1 ∧ colOf a ≠ colOf b then F a b else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hcol : colOf a = colOf b
          · simp [hcol, hF_zero a b hcol]
          · rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
            · simp [hlt, hcol, Nat.not_lt.mpr hlt.le]
            · exact absurd (congrArg colOf (Fin.ext heq)) hcol
            · simp [hgt, hcol, Nat.not_lt.mpr hgt.le]
        have hswap_eq :
            (∑ a : Fin K, ∑ b : Fin K, if b.1 < a.1 ∧ colOf a ≠ colOf b then F a b else 0) =
            (∑ a : Fin K, ∑ b : Fin K, if a.1 < b.1 ∧ colOf a ≠ colOf b then F a b else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hF_symm b a]
          by_cases h : a.1 < b.1 ∧ colOf a ≠ colOf b
          · have h' : a.1 < b.1 ∧ colOf b ≠ colOf a := ⟨h.1, Ne.symm h.2⟩
            rw [ite_eq_left h', ite_eq_left h]
          · have h' : ¬(a.1 < b.1 ∧ colOf b ≠ colOf a) := fun ⟨h1, h2⟩ => h ⟨h1, Ne.symm h2⟩
            rw [ite_eq_right h', ite_eq_right h]
        have hlt_eq :
            (∑ a : Fin K, ∑ b : Fin K, if a.1 < b.1 ∧ colOf a ≠ colOf b then F a b else 0) =
            ∑ idx : Fin P, c_obj (Fin.natAdd K idx) * (z' (Fin.natAdd K idx) : ℤ) := by
          rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun idx _ => pairs[idx.1]'idx.2)
            (fun idx _ => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _,
                (mem_distinctColorPairs_iff colOf _ _).mp (List.getElem_mem idx.2)⟩)
            (fun idx₁ _ idx₂ _ heq =>
              Fin.ext ((List.Nodup.getElem_inj_iff (distinctColorPairs_nodup colOf)).mp heq))
            (fun ab hab => by
              have hmem : ab ∈ pairs :=
                (mem_distinctColorPairs_iff colOf ab.1 ab.2).mpr (Finset.mem_filter.mp hab).2
              obtain ⟨idx, hlt_p, hget⟩ := List.mem_iff_getElem.mp hmem
              exact ⟨⟨idx, hlt_p⟩, Finset.mem_univ _, hget⟩)
            (fun idx _ => by
              simp only [c_obj, Fin.addCases_right, hzf idx, F]; ring)
        change ∑ a : Fin K, ∑ b : Fin K, F a b = _
        rw [hsplit_ab, hswap_eq, hlt_eq]
        ring
      rw [hbi_f, hbi_g]; ring
    -- Compare against optimal `E*` of `Prob(Q)`.
    obtain ⟨Estar, hEopt_all⟩ := exists_isOptimalPen Q I.cl pen
    obtain ⟨hEsub, hEopt⟩ := isOptimalPen_iff.mp hEopt_all
    have hval_opt := isValidPair_of_edges hd hε hε1 hfn hδ0 hpen hQS hQne hbox' hEsub
    let zOpt : Fin (K + P) → ℕ :=
      Fin.addCases (fun i => unmatchedInCell Q w r hr Estar (cellOf i))
        (fun idx =>
          let ab := pairs[idx.1]'idx.2
          edgeCountBetween Q w r hr Estar (cellOf ab.1) (cellOf ab.2))
    have hzOpt_u : ∀ v : Fin (K + P), zOpt v ≤ u v := fun v => by
      refine Fin.addCases (fun i => ?_) (fun idx => ?_) v
      · simp only [zOpt, u, Fin.addCases_left, hpts_card i]
        exact unmatchedInCell_le_of_subset hr Finset.sdiff_subset
      · simp only [zOpt, u, Fin.addCases_right, hpts_card]
        have hne := ((mem_distinctColorPairs_iff colOf _ _).mp (List.getElem_mem idx.2)).2
        rw [hcol_eq, hcol_eq] at hne
        exact (hval_opt.1 _ (hcell_mem_ne _) _ (hcell_mem_ne _)).2.2 hne
    have hzOpt_row : ∀ a : Fin K, b a ≤ ∑ v : Fin (K + P), A a v * (zOpt v : ℤ) := fun a => by
      rw [Fin.sum_univ_add]
      have hleft : ∑ i : Fin K, A a (Fin.castAdd P i) * (zOpt (Fin.castAdd P i) : ℤ) =
          (unmatchedInCell Q w r hr Estar (cellOf a) : ℤ) := by
        simp only [A, zOpt, Fin.addCases_left, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      have hright : ∑ idx : Fin P, A a (Fin.natAdd K idx) * (zOpt (Fin.natAdd K idx) : ℤ) =
          ((∑ c' ∈ nonemptyCells Q w r hr,
            edgeCountBetween Q w r hr Estar (cellOf a) c' : ℕ) : ℤ) := by
        rw [← hrow_sum (edgeCountBetween Q w r hr Estar)
          (fun c₁ _ c₂ _ => edgeCountBetween_symm Q w r hr Estar c₁ c₂)
          (fun c₁ h₁ c₂ h₂ hc => (hval_opt.1 c₁ h₁ c₂ h₂).2.1 hc) a, Nat.cast_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp only [A, zOpt, Fin.addCases_right]
        split_ifs <;> simp
      rw [hleft, hright, ← Nat.cast_add, show b a = ((cellPoints Q w r hr (cellOf a)).card : ℤ)
        by simp [b, hpts_card a]]
      exact_mod_cast hval_opt.2 (cellOf a) (hcell_mem_ne a)
    have hmin_obj : repairedRoundedCost Q pen ε w r hr fStar gStar ≤
        repairedRoundedCost Q pen ε w r hr
          (edgeCountBetween Q w r hr Estar) (unmatchedInCell Q w r hr Estar) := by
      rw [hobj_eq fStar gStar z hval_star (fun a => (hgStar_cell a).symm)
          (fun idx => (hfStar_pair idx).symm),
        hobj_eq (edgeCountBetween Q w r hr Estar) (unmatchedInCell Q w r hr Estar) zOpt
          hval_opt (fun _ => by simp [zOpt]) (fun _ => by simp [zOpt])]
      have hle := hilp.2.2.2 zOpt hzOpt_u hzOpt_row
      linarith
    have hcost_star_le : pairCost Q pen w r hr fStar gStar ≤
        (1 + ε / 11) * pairCost Q pen w r hr
          (edgeCountBetween Q w r hr Estar) (unmatchedInCell Q w r hr Estar) :=
      repairedRoundedCost_approx hd hε hε1 hfn hδ0 hpen hQS hQne hval_star hmin_obj
    have hrec := reconstructFromValidPair_spec I hn hd hε hε1 hfn hδ0 hpen sub hsub hm hbox'
      fStar gStar hval_star
    have halgo_eq : subproblemAlgo I hn pen ε sub hsub.size_eq =
        (do
          TimeM.tick ((d + 2) * sub.size)
          let _ ← scatRes
          TimeM.tick (r ^ d)
          TimeM.tick (K * K + K * (K + P))
          let _ ← solveBoundedILP A b u c_obj
          reconstructFromValidPair I hn pen ε sub hsub.size_eq hm fStar) := by
      unfold subproblemAlgo
      rw [dite_eq_right h0, ite_eq_right hd0]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [halgo_eq]
      simp only [TimeM.time_bind, TimeM.time_tick]
      have h1 : scatRes.time = r ^ d + sub.size := by simp [scatRes, scatterList_time]
      have h2 : (solveBoundedILP A b u c_obj).time = ilpTimeConst K (K + P) := hilp.1
      have h2' : ilpTimeConst K (K + P) ≤ ilpTimeConst (r ^ d) (r ^ d + (r ^ d) ^ 2) :=
        ilpTimeConst_mono hK_le (Nat.add_le_add hK_le hP_le)
      have h3 : (reconstructFromValidPair I hn pen ε sub hsub.size_eq hm fStar).time ≤
          2 * r ^ d + 2 * (r ^ d) ^ 2 + 2 * sub.size := hrec.1
      have hKK : K * K ≤ (r ^ d) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hK_le hK_le
      have hKP : K * (K + P) ≤ r ^ d * (r ^ d + (r ^ d) ^ 2) :=
        Nat.mul_le_mul hK_le (Nat.add_le_add hK_le hP_le)
      have hconst_ge : (d + 5) * sub.size +
          (4 * r ^ d + 4 * (r ^ d) ^ 2 + r ^ d * (r ^ d + (r ^ d) ^ 2) +
            ilpTimeConst (r ^ d) (r ^ d + (r ^ d) ^ 2)) ≤
          subproblemConst d ε * sub.size := by
        unfold subproblemConst
        dsimp only
        set R := r ^ d
        set C0 := 4 * R + 4 * R ^ 2 + R * (R + R ^ 2) + ilpTimeConst R (R + R ^ 2)
        have h1 : C0 ≤ C0 * sub.size := Nat.le_mul_of_pos_right C0 hm
        have h2 : ((d + 5) + C0) * sub.size = (d + 5) * sub.size + C0 * sub.size := by ring
        have h3 : (d + 5) + 4 * R + 4 * R ^ 2 + R * (R + R ^ 2) + ilpTimeConst R (R + R ^ 2) =
            (d + 5) + C0 := by omega
        rw [h3, h2]
        omega
      have hd2 : (d + 2) * sub.size + sub.size + 2 * sub.size = (d + 5) * sub.size := by ring
      omega
    · rw [halgo_eq]; simp only [TimeM.ret_bind]; exact hrec.2.1
    · rw [halgo_eq]; simp only [TimeM.ret_bind]; exact hrec.2.2.1
    · rw [halgo_eq]; simp only [TimeM.ret_bind]; exact hrec.2.2.2.1
    · rw [halgo_eq]; simp only [TimeM.ret_bind]
      let E := edgesOfLocalList I hn sub hsub.size_eq
        (reconstructFromValidPair I hn pen ε sub hsub.size_eq hm fStar).ret
      have hmono_pc : pairCost Q pen w r hr (edgeCountBetween Q w r hr E)
          (unmatchedInCell Q w r hr E) ≤ pairCost Q pen w r hr fStar gStar :=
        pairCost_mono hr hpen_nn hrec.2.2.2.2.1 hrec.2.2.2.2.2
      have hpc_le := hmono_pc.trans hcost_star_le
      have hobs15 := penCost_le_of_pairCost_le hd hε hε1 (by positivity : (0 : ℝ) ≤ 1 + ε / 11)
        hfn hδ0 hδ hpen hQS hQne hbox' hrec.2.2.2.1 hEsub hpc_le
      have hmul : (1 + ε / 10) * (1 + ε / 11) ≤ 1 + ε / 5 := by nlinarith
      have hopt_nn : 0 ≤ penOpt Q I.cl pen := penOpt_nonneg hpen_nn
      rw [hEopt] at hobs15
      calc penCost Q pen E ≤ (1 + ε / 10) * (1 + ε / 11) * penOpt Q I.cl pen := hobs15
        _ ≤ (1 + ε / 5) * penOpt Q I.cl pen := mul_le_mul_of_nonneg_right hmul hopt_nn

end SubproblemAlgorithm

end Papers.arxiv_2402_15837
