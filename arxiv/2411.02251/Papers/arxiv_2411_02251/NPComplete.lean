module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2411_02251.ReductionPolyTime
public import Papers.arxiv_2411_02251.ReductionSoundness

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# NP-Completeness of $(c, r)$-Tree Parks and Contiguous $(c, r)$-Tree Parks

Proves soundness of `reduceExactThreeSAT c r` and combines it with `Reduction`,
`ReductionContiguity`, `ReductionCompleteness`, `ReductionSoundness`, `InNP`, and
`ExactThreeSAT_npHard` to establish NP-completeness of $(c, r)$-tree Parks (both general and
grid-contiguous) for every pair of positive integers `(c, r)` (Sections 5–6 of
`arXiv:2411.02251`).

## Main results

- `Papers.arxiv_2411_02251.reduceExactThreeSAT_sound`: if `reduceExactThreeSAT c r φ` is
  solvable, then `φ ∈ ExactThreeSAT`.
- `Papers.arxiv_2411_02251.polyTimeReducible_ExactThreeSAT_parks`,
  `Papers.arxiv_2411_02251.polyTimeReducible_ExactThreeSAT_contiguousParks`: polynomial-time
  Karp reductions from `ExactThreeSAT`.
- `Papers.arxiv_2411_02251.parks_npComplete`,
  `Papers.arxiv_2411_02251.contiguousParks_npComplete`: NP-completeness of $(c, r)$-tree
  Parks and contiguous $(c, r)$-tree Parks for all `0 < c, 0 < r`.
- `Papers.arxiv_2411_02251.contiguousParks_reduction_nonvacuous`: joint non-vacuity witness
  on a concrete satisfiable 3-CNF.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Soundness of the Reduction -/

/-- Soundness: if `reduceExactThreeSAT c r φ ∈ parksLanguage c r`, then
`φ ∈ ExactThreeSAT`. -/
theorem reduceExactThreeSAT_sound {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h : reduceExactThreeSAT c r φ ∈ parksLanguage c r) :
    φ ∈ ExactThreeSAT := by
  by_cases hsyn : exact3SyntaxCheck φ = true
  · have h3 : ∀ cl ∈ φ, cl.length = 3 := by
      simpa [exact3SyntaxCheck_eq, List.all_eq_true] using hsyn
    cases hφ_eq : φ with
    | nil =>
      refine ⟨by simp, fun _ ↦ false, by simp [CNF.eval]⟩
    | cons cl0 rest =>
      rw [← hφ_eq]
      have hN : 0 < φ.length := by rw [hφ_eq]; exact Nat.succ_pos _
      have hemp : φ.isEmpty = false := by rw [hφ_eq]; rfl
      have hred : reduceExactThreeSAT c r φ = buildNonemptyReduced c r φ := by
        simp [reduceExactThreeSAT_eq, hsyn, hemp]
      rw [hred] at h
      obtain ⟨hwf, hsol⟩ := h
      obtain ⟨T0, hT0⟩ := ParksPuzzle.hasSolution_iff.mp hsol
      set N := φ.length; set M := (varList φ).length
      set cIFF := 2 * r * (3 * N + 2 * M); set c0 := cIFF + 6 * r * N
      set R := 4 * c * (3 * N + M + 1); set C := 4 * r * (3 * N + M + 1)
      let π := (buildNonemptyReduced c r φ).toPuzzle c r hwf
      let T : Finset (Square R C) := T0
      have hT : π.IsValidSolution T := hT0
      let parkOf : Square R C → Fin R := π.parkOf
      have hparkCount : ∀ k : Fin R, (T.filter fun p ↦ parkOf p = k).card = r := hT.parkCount
      have hrowCount : ∀ i : Fin R, (T.filter fun p ↦ p.1 = i).card = r := hT.rowCount
      have hj_lt : ∀ j : Fin C, j.val < 4 * r * (3 * φ.length + (varList φ).length + 1) :=
        fun j ↦ j.isLt
      have hR_ge : 4 * c + 9 * N ≤ R := by
        have h1 : 4 * c * (3 * N + M + 1) = 4 * c + 12 * c * N + 4 * c * M := by ring
        have h2 : 9 * N ≤ 12 * c * N := Nat.mul_le_mul_right N (by omega)
        dsimp only [R]; omega
      have hpark_eq : ∀ (p : Square R C), (parkOf p).val =
          ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0 := fun p ↦
        buildNonemptyReduced_parkAt hc hr h3 hN p.1.val p.2.val p.1.isLt p.2.isLt
      -- Define `σ` from the IFF gates and verify EVERY clause `q < N` is satisfied!
      let σ : ℕ → Bool := fun v ↦
        if h : v ∈ varList φ then
          let vi := (varList φ).idxOf v
          let hvi : vi < M := List.idxOf_lt_length_iff.mpr h
          decide ((⟨iffBaseRow c φ vi, iffBaseRow_lt hc h3 hvi⟩,
            ⟨2 * r * gateBlockStart φ vi + (2 * r - 1),
              gateBlockStart_last_lt hr h3 hvi⟩) ∈ T)
        else false
      refine ⟨h3, σ, ?_⟩
      rw [CNF.eval, List.all_eq_true]
      intro cl hcl
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hcl
      set k_red : Fin R := ⟨4 * c + 9 * q + 2, by omega⟩
      set k_g7 : Fin R := ⟨4 * c + 9 * q + 7, by omega⟩
      have hg7_row : ∀ p : Square R C, parkOf p = k_g7 →
          p.1 = ⟨4 * c + 9 * q + 7, by omega⟩ := by
        intro p hp
        have hb' := reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt
          (hpark_eq p).symm (by rw [congrArg Fin.val hp]; dsimp [k_g7]; omega)
        have hpr := hb'.2.1 q hq (by rw [congrArg Fin.val hp]; dsimp [k_g7]; omega)
          (by rw [congrArg Fin.val hp]; dsimp [k_g7]; omega)
        set sp := p.1.val - (4 * c + 9 * q)
        have hsp : sp < 9 := by omega
        have hpv := hpark_eq p
        rw [show p.1.val = 4 * c + 9 * q + sp by omega,
          reducedRows_band1 φ hq hsp, congrArg Fin.val hp] at hpv
        have hsp7 : sp = 7 := by
          have hsp9 : sp = 0 ∨ sp = 1 ∨ sp = 2 ∨ sp = 3 ∨ sp = 4 ∨ sp = 5 ∨
              sp = 6 ∨ sp = 7 ∨ sp = 8 := by omega
          rcases hsp9 with hsp' | hsp' | hsp' | hsp' | hsp' | hsp' | hsp' | hsp' | hsp'
          · simp only [hsp', buildORGateRows_eq, getD_zero, getD_map_range _ (hj_lt p.2),
              decide_eq_true_eq, k_g7] at hpv
            split_ifs at hpv; omega
          · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
              decide_eq_true_eq, k_g7] at hpv
            split_ifs at hpv <;> omega
          · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
              decide_eq_true_eq, k_g7] at hpv
            split_ifs at hpv; omega
          · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
              decide_eq_true_eq, k_g7] at hpv
            split_ifs at hpv; omega
          · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
              decide_eq_true_eq, k_g7] at hpv
            split_ifs at hpv <;> omega
          · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
              decide_eq_true_eq, k_g7] at hpv
            split_ifs at hpv; omega
          · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
              decide_eq_true_eq, k_g7] at hpv
            split_ifs at hpv; omega
          · exact hsp'
          · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
              decide_eq_true_eq, k_g7] at hpv
            split_ifs at hpv; omega
        exact Fin.ext (by dsimp only; omega)
      have hrow7_g7 : T.filter (fun p ↦ parkOf p = k_g7) =
          T.filter (fun p ↦ p.1 = ⟨4 * c + 9 * q + 7, by omega⟩) :=
        Finset.eq_of_subset_of_card_le
          (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
            hg7_row p (Finset.mem_filter.mp hp).2⟩)
          (by rw [hparkCount, hrowCount])
      have hred_ne : (T.filter fun p ↦ parkOf p = k_red).Nonempty := by
        rw [← Finset.card_pos, hparkCount]; exact hr
      obtain ⟨p, hp⟩ := hred_ne
      obtain ⟨hpT, hpk_red⟩ := Finset.mem_filter.mp hp
      have hpr := (reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt
        (hpark_eq p).symm (by rw [congrArg Fin.val hpk_red]; dsimp [k_red]; omega)).2.1 q hq
        (by rw [congrArg Fin.val hpk_red]; dsimp [k_red]; omega)
        (by rw [congrArg Fin.val hpk_red]; dsimp [k_red]; omega)
      set sp := p.1.val - (4 * c + 9 * q)
      have hsp : sp < 9 := by omega
      have hpv := hpark_eq p
      rw [show p.1.val = 4 * c + 9 * q + sp by omega,
        reducedRows_band1 φ hq hsp, congrArg Fin.val hpk_red] at hpv
      have hsp6 : sp = 6 := by
        have hnot7 : sp ≠ 7 := by
          intro h7
          have hmem7 : p ∈ T.filter (fun p ↦ p.1 = ⟨4 * c + 9 * q + 7, by omega⟩) :=
            Finset.mem_filter.mpr ⟨hpT, Fin.ext (by dsimp; omega)⟩
          rw [← hrow7_g7] at hmem7
          have := (Finset.mem_filter.mp hmem7).2.symm.trans hpk_red
          have := congrArg Fin.val this; dsimp [k_g7, k_red] at this; omega
        have hsp9 : sp = 0 ∨ sp = 1 ∨ sp = 2 ∨ sp = 3 ∨ sp = 4 ∨ sp = 5 ∨
            sp = 6 ∨ sp = 7 ∨ sp = 8 := by omega
        rcases hsp9 with hsp' | hsp' | hsp' | hsp' | hsp' | hsp' | hsp' | hsp' | hsp'
        · simp only [hsp', buildORGateRows_eq, getD_zero, getD_map_range _ (hj_lt p.2),
            decide_eq_true_eq, k_red] at hpv
          split_ifs at hpv; omega
        · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
            decide_eq_true_eq, k_red] at hpv
          split_ifs at hpv <;> omega
        · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
            decide_eq_true_eq, k_red] at hpv
          split_ifs at hpv; omega
        · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
            decide_eq_true_eq, k_red] at hpv
          split_ifs at hpv; omega
        · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
            decide_eq_true_eq, k_red] at hpv
          split_ifs at hpv <;> omega
        · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
            decide_eq_true_eq, k_red] at hpv
          split_ifs at hpv; omega
        · exact hsp'
        · exact absurd hsp' hnot7
        · simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ (hj_lt p.2),
            decide_eq_true_eq, k_red] at hpv
          split_ifs at hpv; omega
      simp only [hsp6, buildORGateRows_eq, getD_succ, getD_zero,
        getD_map_range _ (hj_lt p.2), decide_eq_true_eq] at hpv
      have htooth_hit : inTooth r (clauseSpec φ q).1.1 (clauseSpec φ q).1.2 p.2.val = true ∨
          inTooth r (clauseSpec φ q).2.1.1 (clauseSpec φ q).2.1.2 p.2.val = true ∨
          inTooth r (clauseSpec φ q).2.2.1 (clauseSpec φ q).2.2.2 p.2.val = true := by
        split_ifs at hpv with hc'
        rcases Bool.or_eq_true _ _ |>.mp hc' with h01 | h2
        · rcases Bool.or_eq_true _ _ |>.mp h01 with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      have hocc_hit : ∃ t_l < 3,
          inTooth r (occBlock φ q t_l) ((φ[q].getD t_l (0, false)).2) p.2.val = true := by
        rcases htooth_hit with h0 | h1 | h2
        · have := (clauseSpec_mem_iff (φ := φ) (q := q) (clauseSpec φ q).1).mp (Or.inl rfl)
          rcases this with hm | hm | hm <;>
            (rw [List.getD_eq_getElem _ _ hq] at hm
             have h1' := congrArg Prod.fst hm; have h2' := congrArg Prod.snd hm
             rw [h1', h2'] at h0)
          · exact ⟨0, by omega, h0⟩
          · exact ⟨1, by omega, h0⟩
          · exact ⟨2, by omega, h0⟩
        · have := (clauseSpec_mem_iff (φ := φ) (q := q) (clauseSpec φ q).2.1).mp
            (Or.inr (Or.inl rfl))
          rcases this with hm | hm | hm <;>
            (rw [List.getD_eq_getElem _ _ hq] at hm
             have h1' := congrArg Prod.fst hm; have h2' := congrArg Prod.snd hm
             rw [h1', h2'] at h1)
          · exact ⟨0, by omega, h1⟩
          · exact ⟨1, by omega, h1⟩
          · exact ⟨2, by omega, h1⟩
        · have := (clauseSpec_mem_iff (φ := φ) (q := q) (clauseSpec φ q).2.2).mp
            (Or.inr (Or.inr rfl))
          rcases this with hm | hm | hm <;>
            (rw [List.getD_eq_getElem _ _ hq] at hm
             have h1' := congrArg Prod.fst hm; have h2' := congrArg Prod.snd hm
             rw [h1', h2'] at h2)
          · exact ⟨0, by omega, h2⟩
          · exact ⟨1, by omega, h2⟩
          · exact ⟨2, by omega, h2⟩
      obtain ⟨t_l, ht_l, htooth⟩ := hocc_hit
      have hlen_q : φ[q].length = 3 := h3 φ[q] (List.getElem_mem hq)
      simp only [Clause.eval, List.any_eq_true]
      refine ⟨φ[q][t_l]'(by omega), List.getElem_mem _, ?_⟩
      set l := φ[q][t_l]'(by omega)
      have hidx_v : 3 * q + t_l < φ.vars.length := by rw [length_vars_of_exact3 h3]; omega
      have hv_eq : φ.vars[3 * q + t_l] = l.1 := by
        have := vars_getElem_of_exact3 h3 hq ht_l
        rw [List.getD_eq_getElem _ _ (by omega)] at this; exact this
      have hv_mem : l.1 ∈ varList φ := mem_firstVars_iff.mpr (hv_eq ▸ List.getElem_mem hidx_v)
      set vi := (varList φ).idxOf l.1
      have hvi : vi < M := List.idxOf_lt_length_iff.mpr hv_mem
      have hget_vi : (varList φ)[vi]'hvi = l.1 := List.getElem_idxOf hvi
      have hk_lt : (φ.vars.take (3 * q + t_l)).count l.1 < varCount φ ((varList φ)[vi]) := by
        rw [hget_vi]; rw [varCount_eq]
        conv_rhs => rw [← List.take_append_drop (3 * q + t_l) φ.vars, List.count_append]
        have hpos : 0 < (φ.vars.drop (3 * q + t_l)).count l.1 := by
          rw [List.count_pos_iff, List.mem_iff_getElem]
          exact ⟨0, by simp [hidx_v], by simp [hv_eq]⟩
        omega
      have hocc_eq : occBlock φ q t_l =
          gateBlockStart φ vi + 1 + (φ.vars.take (3 * q + t_l)).count l.1 := by
        rw [occBlock_eq]
        rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ (by omega)]
      simp only [inTooth_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq] at htooth
      rcases htooth with ⟨u, hu, hju⟩
      rw [hocc_eq] at hju
      have hforb := iffGate_var_forced hc hr h3 hN hwf hT vi hvi
        ((φ.vars.take (3 * q + t_l)).count l.1) hk_lt p.2
        (by
          have hmul_o : 2 * r * (gateBlockStart φ vi + (φ.vars.take (3 * q + t_l)).count l.1 + 1)
              = 2 * r * (gateBlockStart φ vi + 1 + (φ.vars.take (3 * q + t_l)).count l.1) := by
            ring
          split_ifs at hju <;> omega)
        (by
          have hmul_o : 2 * r * (gateBlockStart φ vi + (φ.vars.take (3 * q + t_l)).count l.1 + 2)
              = 2 * r * (gateBlockStart φ vi + 1 + (φ.vars.take (3 * q + t_l)).count l.1) +
                2 * r := by
            ring
          split_ifs at hju <;> omega)
      have hpar_eq : decide (p.2.val % 2 = 1) = l.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)] at hju
        have h2_ev : (2 * r * (gateBlockStart φ vi + 1 +
            (φ.vars.take (3 * q + t_l)).count l.1)) % 2 = 0 := by
          have : 2 * r * (gateBlockStart φ vi + 1 + (φ.vars.take (3 * q + t_l)).count l.1) =
              2 * (r * (gateBlockStart φ vi + 1 + (φ.vars.take (3 * q + t_l)).count l.1)) := by
            ring
          omega
        change p.2.val = _ + (if l.2 = true then 1 else 0) at hju
        cases hl2 : l.2
        · simp only [hl2, Bool.false_eq_true, ↓reduceIte, add_zero] at hju
          simp [show p.2.val % 2 ≠ 1 by omega]
        · simp only [hl2, ↓reduceIte] at hju
          simp [show p.2.val % 2 = 1 by omega]
      have hσ_val : σ l.1 = l.2 := by
        set bval := decide ((⟨iffBaseRow c φ vi, iffBaseRow_lt hc h3 hvi⟩,
          ⟨2 * r * gateBlockStart φ vi + (2 * r - 1), gateBlockStart_last_lt hr h3 hvi⟩) ∈ T)
        have hσ_eq : σ l.1 = bval := by
          dsimp only [σ, bval]; simp only [hv_mem, ↓reduceDIte]; rfl
        rw [hσ_eq]
        by_contra hne
        have hopp : decide (p.2.val % 2 = 1) = !bval := by
          rw [hpar_eq]
          cases hl2' : l.2 <;> cases hbval : bval <;> simp_all
        exact hforb hopp p.1 (by omega) hpT
      simpa [Literal.eval] using hσ_val
  · rw [show reduceExactThreeSAT c r φ =
        unsatParksInstance by simp [reduceExactThreeSAT_eq, hsyn]] at h
    exact absurd h (unsatParksInstance_not_solvable hc hr)

/-! ### Polynomial-Time Reductions and NP-Completeness Theorems -/

/-- `ExactThreeSAT` reduces in polynomial time to `(c, r)`-tree Parks for all `0 < c, 0 < r`. -/
theorem polyTimeReducible_ExactThreeSAT_parks {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    PolyTimeReducible encCNF encParksInstance ExactThreeSAT (parksLanguage c r) :=
  ⟨reduceExactThreeSAT c r, computableInPolyTime_reduceExactThreeSAT c r, fun _ ↦
    ⟨fun h ↦
      let hc' := reduceExactThreeSAT_complete hc hr h
      ⟨hc'.1, hc'.2.2⟩,
     fun h ↦ reduceExactThreeSAT_sound hc hr h⟩⟩

/-- `ExactThreeSAT` reduces in polynomial time to contiguous `(c, r)`-tree Parks for all
`0 < c, 0 < r`. -/
theorem polyTimeReducible_ExactThreeSAT_contiguousParks {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    PolyTimeReducible encCNF encParksInstance ExactThreeSAT (contiguousParksLanguage c r) :=
  ⟨reduceExactThreeSAT c r, computableInPolyTime_reduceExactThreeSAT c r, fun _ ↦
    ⟨fun h ↦ reduceExactThreeSAT_complete hc hr h,
     fun h ↦ reduceExactThreeSAT_sound hc hr ⟨h.1, h.2.2⟩⟩⟩

/-- **Main Theorem (Sections 5–6 of `arXiv:2411.02251`)**: for every pair of positive integers
`(c, r)`, the family of $(c, r)$-tree Parks puzzles is NP-complete. -/
theorem parks_npComplete {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    NPComplete encParksInstance (parksLanguage c r) :=
  ⟨parksLanguage_mem_NP c r,
   ExactThreeSAT_npHard.trans (polyTimeReducible_ExactThreeSAT_parks hc hr)⟩

/-- **Main Theorem (contiguous version, Sections 5–6 of `arXiv:2411.02251`)**: for every pair of
positive integers `(c, r)`, the family of grid-contiguous $(c, r)$-tree Parks puzzles is
NP-complete. -/
theorem contiguousParks_npComplete {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    NPComplete encParksInstance (contiguousParksLanguage c r) :=
  ⟨contiguousParksLanguage_mem_NP c r,
   ExactThreeSAT_npHard.trans (polyTimeReducible_ExactThreeSAT_contiguousParks hc hr)⟩

/-- Joint non-vacuity witness: the satisfiable 3-CNF `(x₀ ∨ x₁ ∨ x₂)` reduces to a genuine
contiguous $(c, r)$-tree Parks puzzle in `contiguousParksLanguage c r` for every `0 < c, 0 < r`. -/
theorem contiguousParks_reduction_nonvacuous {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    reduceExactThreeSAT c r [[(0, true), (1, true), (2, true)]] ∈ contiguousParksLanguage c r :=
  reduceExactThreeSAT_complete hc hr
    ⟨fun cl hcl ↦ by simp only [List.mem_singleton] at hcl; subst hcl; rfl,
     fun _ ↦ true, by simp [CNF.eval, Clause.eval, Literal.eval]⟩

end Papers.arxiv_2411_02251
