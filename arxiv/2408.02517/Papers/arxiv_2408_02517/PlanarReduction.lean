module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.CobordismGluing

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Reduction via Orientable Rhombus Equivalence

This module formalizes Section 2's rhombus-flip cobordism construction and the planar reduction
theorem of Robert Miranda's *Cobordism of Domes Over Curves* (arXiv:2408.02517), building on the
gluing and transitivity results exported by `Papers.arxiv_2408_02517.CobordismGluing`.

## Main declarations

* Single rhombus flip: `IntegralCurve.setVertex`, `flipRhombus`,
  `rhombusFlip_isOrientablyRhombusEquiv`.
* Height reduction and planar reduction: `signedHeight`, `planeHeight`,
  `exists_rhombusFlip_height_step`, `exists_planar_isOrientablyRhombusEquiv`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 1 (`lines 96–97`): rhombus flip `[u v w v']`.
* Section 2 (`lines 108–144`): single-flip cobordism, height-reduction
  step on `B_1(v_{i-1}) ∩ B_1(v_{i+1})`, and reduction of any integral curve of length `n ≥ 2` to
  a planar integral curve using at most `Nat.choose n 2` rhombi.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace

/-! ### 1. Single Rhombus Flip -/

section SingleRhombusFlip

private theorem prevIdx_revIdx_bijective (n : ℕ) :
    Function.Bijective (fun j : Fin n ↦ prevIdx (revIdx j)) :=
  (prevIdx_bijective n).comp (revIdx_bijective n)

/-- Replace vertex `i₀` of an integral curve `γ` by `v'` at unit distance from both neighbors. -/
def IntegralCurve.setVertex {n : ℕ} (γ : IntegralCurve n) (i₀ : Fin n) (v' : E3)
    (hprev : dist (γ.vertex (prevIdx i₀)) v' = 1)
    (hnext : dist v' (γ.vertex (nextIdx i₀)) = 1) : IntegralCurve n where
  vertex j := if j = i₀ then v' else γ.vertex j
  unit_edge j := by
    by_cases hj : j = i₀
    · simp only [hj, ↓reduceIte]
      by_cases hnj : nextIdx i₀ = i₀
      · have h0 := γ.unit_edge i₀; rw [hnj, dist_self] at h0; exact absurd h0 zero_ne_one
      · simp only [hnj, ↓reduceIte]; exact hnext
    · simp only [hj, ↓reduceIte]
      by_cases hnj : nextIdx j = i₀
      · have hjprev : j = prevIdx i₀ := (prevIdx_nextIdx j).symm.trans (congrArg prevIdx hnj)
        rw [hjprev, nextIdx_prevIdx, ite_eq_left rfl]; exact hprev
      · simp only [hnj, ↓reduceIte]; exact γ.unit_edge j

/-- The unit rhombus `[v_{i₀-1}, v_{i₀}, v_{i₀+1}, v']` attached during a rhombus flip at `i₀`. -/
def flipRhombus {n : ℕ} (γ : IntegralCurve n) (i₀ : Fin n) (v' : E3)
    (hprev : dist (γ.vertex (prevIdx i₀)) v' = 1)
    (hnext : dist v' (γ.vertex (nextIdx i₀)) = 1) : UnitRhombus where
  vertex k := match k with
    | ⟨0, _⟩ => γ.vertex (prevIdx i₀) | ⟨1, _⟩ => γ.vertex i₀
    | ⟨2, _⟩ => γ.vertex (nextIdx i₀) | ⟨3, _⟩ => v'
  unit_edge k := by
    fin_cases k
    · change dist (γ.vertex (prevIdx i₀)) (γ.vertex i₀) = 1
      simpa [nextIdx_prevIdx] using γ.unit_edge (prevIdx i₀)
    · exact γ.unit_edge i₀
    · rw [dist_comm]; exact hnext
    · rw [dist_comm]; exact hprev

private theorem prevIdx_ne_self {n : ℕ} (hn : 3 ≤ n) (i₀ : Fin n) : prevIdx i₀ ≠ i₀ := by
  intro h; have h1 := congrArg nextIdx h; rw [nextIdx_prevIdx] at h1
  have hv := congrArg Fin.val h1; simp only [nextIdx_val] at hv; have hi := i₀.2
  by_cases hlast : i₀.1 + 1 = n
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : i₀.1 + 1 < n)] at hv; omega

private theorem prevIdx_ne_nextIdx {n : ℕ} (hn : 3 ≤ n) (i₀ : Fin n) :
    prevIdx i₀ ≠ nextIdx i₀ := by
  intro h; have h1 := congrArg nextIdx h; rw [nextIdx_prevIdx] at h1
  have hv := congrArg Fin.val h1; simp only [nextIdx_val] at hv
  have hi := i₀.2
  have hmod : ((i₀.1 + 1) % n + 1) % n = (i₀.1 + 2) % n := by
    rw [Nat.add_mod ((i₀.1 + 1) % n) 1 n, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  rw [hmod] at hv
  by_cases hlt : i₀.1 + 2 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i₀.1 + 2 = (i₀.1 + 2 - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hv; omega

private def flipRev (n : ℕ) (e : Fin ((n + 2) + (n + 2))) : Fin ((n + 2) + (n + 2)) :=
  if h : e.1 < n + 2 then ⟨e.1 + (n + 2), by omega⟩ else ⟨e.1 - (n + 2), by omega⟩

private def flipFwdSrc {n : ℕ} (i₀ : Fin n) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.1 < n then ⟨k.1, by omega⟩
  else if k.1 = n then ⟨(prevIdx i₀).1, by omega⟩ else ⟨n, by omega⟩

private def flipFwdDst {n : ℕ} (i₀ : Fin n) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.1 < n then ⟨(nextIdx ⟨k.1, h⟩).1, by omega⟩ else if k.1 = n then ⟨n, by omega⟩
  else ⟨(nextIdx i₀).1, by omega⟩

private def flipSrc {n : ℕ} (i₀ : Fin n) (e : Fin ((n + 2) + (n + 2))) : Fin (n + 1) :=
  if h : e.1 < n + 2 then flipFwdSrc i₀ ⟨e.1, h⟩ else flipFwdDst i₀ ⟨e.1 - (n + 2), by omega⟩

private def flipDst {n : ℕ} (i₀ : Fin n) (e : Fin ((n + 2) + (n + 2))) : Fin (n + 1) :=
  if h : e.1 < n + 2 then flipFwdDst i₀ ⟨e.1, h⟩ else flipFwdSrc i₀ ⟨e.1 - (n + 2), by omega⟩

private def flipBackEdge {n : ℕ} (i₀ k : Fin n) : Fin ((n + 2) + (n + 2)) :=
  ⟨(if k = prevIdx i₀ then n else if k = i₀ then n + 1 else k.1) + (n + 2),
    by have := k.isLt; split_ifs <;> omega⟩

private theorem flipDst_flipBackEdge {n : ℕ} (i₀ k : Fin n) :
    flipDst i₀ (flipBackEdge i₀ k) =
      if k = prevIdx i₀ then ⟨(prevIdx i₀).1, by have := (prevIdx i₀).isLt; omega⟩
      else if k = i₀ then ⟨n, by omega⟩
      else ⟨k.1, by have := k.isLt; omega⟩ := by
  have hk := k.isLt; have hp := (prevIdx i₀).isLt
  unfold flipDst flipBackEdge flipFwdSrc
  rw [dite_eq_right (by dsimp; split_ifs <;> omega)]
  by_cases h1 : k = prevIdx i₀
  · simp only [h1, ↓reduceIte]
    rw [dite_eq_right (by omega), ite_eq_left (by omega)]
  · by_cases h2 : k = i₀
    · have h1' : i₀ ≠ prevIdx i₀ := h2 ▸ h1
      simp only [h2, h1', ↓reduceIte]
      rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [h1, h2, ↓reduceIte]
      rw [dite_eq_left (by omega)]
      ext; dsimp; omega

private theorem flipSrc_flipBackEdge {n : ℕ} (i₀ k : Fin n) :
    flipSrc i₀ (flipBackEdge i₀ k) =
      if k = prevIdx i₀ then ⟨n, by omega⟩
      else if k = i₀ then ⟨(nextIdx i₀).1, by have := (nextIdx i₀).isLt; omega⟩
      else ⟨(nextIdx k).1, by have := (nextIdx k).isLt; omega⟩ := by
  have hk := k.isLt; have hni := (nextIdx i₀).isLt; have hnk := (nextIdx k).isLt
  unfold flipSrc flipBackEdge flipFwdDst
  rw [dite_eq_right (by dsimp; split_ifs <;> omega)]
  by_cases h1 : k = prevIdx i₀
  · simp only [h1, ↓reduceIte]
    rw [dite_eq_right (by omega), ite_eq_left (by omega)]
  · by_cases h2 : k = i₀
    · have h1' : i₀ ≠ prevIdx i₀ := h2 ▸ h1
      simp only [h2, h1', ↓reduceIte]
      rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [h1, h2, ↓reduceIte]
      rw [dite_eq_left (by omega)]
      ext; dsimp; simp [nextIdx_val]

private theorem flipSrc_lt {n : ℕ} (i₀ : Fin n) {m : ℕ} (hm : m < n)
    (hm2 : m < (n + 2) + (n + 2)) :
    flipSrc i₀ ⟨m, hm2⟩ = ⟨m, by omega⟩ := by
  unfold flipSrc flipFwdSrc
  rw [dite_eq_left (by dsimp; omega), dite_eq_left (by dsimp; omega)]

private theorem flipDst_lt {n : ℕ} (i₀ : Fin n) {m : ℕ} (hm : m < n)
    (hm2 : m < (n + 2) + (n + 2)) :
    flipDst i₀ ⟨m, hm2⟩ =
      ⟨(nextIdx ⟨m, hm⟩).1, by have := (nextIdx ⟨m, hm⟩).isLt; omega⟩ := by
  unfold flipDst flipFwdDst
  rw [dite_eq_left (by dsimp; omega), dite_eq_left (by dsimp; omega)]

private theorem flipSrc_add_lt {n : ℕ} (i₀ : Fin n) {m : ℕ} (hm : m < n)
    (hm2 : m + (n + 2) < (n + 2) + (n + 2)) :
    flipSrc i₀ ⟨m + (n + 2), hm2⟩ =
      ⟨(nextIdx ⟨m, hm⟩).1, by have := (nextIdx ⟨m, hm⟩).isLt; omega⟩ := by
  unfold flipSrc flipFwdDst
  rw [dite_eq_right (by dsimp; omega)]
  have hsub : (⟨m + (n + 2), hm2⟩ : Fin ((n + 2) + (n + 2))).1 - (n + 2) < n := by
    dsimp; omega
  rw [dite_eq_left hsub]
  ext; dsimp; simp [nextIdx_val]

private theorem flipDst_add_lt {n : ℕ} (i₀ : Fin n) {m : ℕ} (hm : m < n)
    (hm2 : m + (n + 2) < (n + 2) + (n + 2)) :
    flipDst i₀ ⟨m + (n + 2), hm2⟩ = ⟨m, by omega⟩ := by
  unfold flipDst flipFwdSrc
  rw [dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]
  ext; dsimp; omega

private theorem flipSrc_plain_n {n : ℕ} (i₀ : Fin n) :
    flipSrc i₀ ⟨n, by omega⟩ =
      ⟨(prevIdx i₀).1, by have := (prevIdx i₀).isLt; omega⟩ := by
  unfold flipSrc flipFwdSrc
  rw [dite_eq_left (by dsimp; omega), dite_eq_right (by dsimp; omega), ite_eq_left rfl]

private theorem flipDst_plain_n {n : ℕ} (i₀ : Fin n) :
    flipDst i₀ ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
  unfold flipDst flipFwdDst
  rw [dite_eq_left (by dsimp; omega), dite_eq_right (by dsimp; omega), ite_eq_left rfl]

private theorem flipSrc_plain_n1 {n : ℕ} (i₀ : Fin n) :
    flipSrc i₀ ⟨n + 1, by omega⟩ = ⟨n, by omega⟩ := by
  unfold flipSrc flipFwdSrc
  rw [dite_eq_left (by dsimp; omega), dite_eq_right (by dsimp; omega),
    ite_eq_right (by dsimp; omega)]

private theorem flipDst_plain_n1 {n : ℕ} (i₀ : Fin n) :
    flipDst i₀ ⟨n + 1, by omega⟩ =
      ⟨(nextIdx i₀).1, by have := (nextIdx i₀).isLt; omega⟩ := by
  unfold flipDst flipFwdDst
  rw [dite_eq_left (by dsimp; omega), dite_eq_right (by dsimp; omega),
    ite_eq_right (by dsimp; omega)]

private def rhombusFlipSurface (n : ℕ) (hn : 3 ≤ n) (i₀ : Fin n) : OrientedGraphSurface 3 where
  numVerts := n + 1; numEdges := (n + 2) + (n + 2); rev := flipRev n
  rev_rev e := by
    have he_lt := e.isLt
    by_cases he : e.1 < n + 2
    · have h1 : flipRev n e = ⟨e.1 + (n + 2), by omega⟩ := dite_eq_left he
      rw [h1, flipRev, dite_eq_right (by dsimp; omega)]; ext; dsimp; omega
    · have h1 : flipRev n e = ⟨e.1 - (n + 2), by omega⟩ := dite_eq_right he
      rw [h1, flipRev, dite_eq_left (by dsimp; omega)]; ext; dsimp; omega
  rev_ne e h := by
    have he_lt := e.isLt
    have hv := congrArg Fin.val h; unfold flipRev at hv
    split_ifs at hv <;> dsimp at hv <;> omega
  src := flipSrc i₀; dst := flipDst i₀
  src_rev e := by
    have he_lt := e.isLt
    by_cases he : e.1 < n + 2
    · have h1 : flipRev n e = ⟨e.1 + (n + 2), by omega⟩ := dite_eq_left he
      rw [h1, flipSrc, dite_eq_right (by dsimp; omega), flipDst, dite_eq_left he]
      congr 1; ext; dsimp; omega
    · have h1 : flipRev n e = ⟨e.1 - (n + 2), by omega⟩ := dite_eq_right he
      rw [h1, flipSrc, dite_eq_left (by dsimp; omega), flipDst, dite_eq_right he]
  numTris := 0; tri t _ := t.elim0; tri_closed t _ := t.elim0
  bdry c := match c with
    | ⟨0, _⟩ => List.ofFn (fun j : Fin n ↦ (⟨j.1, by omega⟩ : Fin ((n + 2) + (n + 2))))
    | ⟨1, _⟩ => List.ofFn (fun j : Fin n ↦ flipBackEdge i₀ (prevIdx (revIdx j)))
    | ⟨2, _⟩ =>
      [⟨n, by omega⟩, ⟨n + 1, by omega⟩,
       ⟨i₀.1 + (n + 2), by omega⟩, ⟨(prevIdx i₀).1 + (n + 2), by omega⟩]
  bdry_nonempty c := by
    fin_cases c
    · intro h; have := congrArg List.length h; simp at this; omega
    · intro h; have := congrArg List.length h; simp at this; omega
    · simp
  bdry_closed c j := by
    fin_cases c
    · have hj : j.1 < n := by simpa using j.2
      have hnj : (nextIdx j).1 = (nextIdx ⟨j.1, hj⟩).1 := by simp [nextIdx_val]
      have hnl : (nextIdx ⟨j.1, hj⟩).1 < n := (nextIdx ⟨j.1, hj⟩).isLt
      simp only [Fin.getElem_fin, List.getElem_ofFn]
      change flipDst i₀ ⟨j.1, _⟩ = flipSrc i₀ ⟨(nextIdx j).1, _⟩
      rw [flipDst_lt i₀ hj, flipSrc_lt i₀ (hnj ▸ hnl)]
      ext; exact hnj.symm
    · have hj : j.1 < n := by simpa using j.2
      have hnj : (nextIdx j).1 = (nextIdx ⟨j.1, hj⟩).1 := by simp [nextIdx_val]
      simp only [Fin.getElem_fin, List.getElem_ofFn]
      set k := prevIdx (revIdx ⟨j.1, hj⟩)
      have hk_next : prevIdx (revIdx ⟨(nextIdx j).1, by omega⟩) = prevIdx k := by
        rw [show (⟨(nextIdx j).1, by omega⟩ : Fin n) = nextIdx ⟨j.1, hj⟩ from Fin.ext hnj,
          revIdx_nextIdx]
      change flipDst i₀ (flipBackEdge i₀ k) =
        flipSrc i₀ (flipBackEdge i₀ (prevIdx (revIdx ⟨(nextIdx j).1, by omega⟩)))
      rw [hk_next, flipDst_flipBackEdge, flipSrc_flipBackEdge]
      have hne_prev : prevIdx i₀ ≠ i₀ := prevIdx_ne_self hn i₀
      have hne_pn : prevIdx i₀ ≠ nextIdx i₀ := prevIdx_ne_nextIdx hn i₀
      by_cases hk1 : k = prevIdx i₀
      · have hpk1 : prevIdx (prevIdx i₀) ≠ prevIdx i₀ := prevIdx_ne_self hn (prevIdx i₀)
        have hpk2 : prevIdx (prevIdx i₀) ≠ i₀ := fun h ↦ hne_pn (by
          have := congrArg nextIdx h; rw [nextIdx_prevIdx] at this; exact this)
        rw [ite_eq_left hk1, hk1, ite_eq_right hpk1, ite_eq_right hpk2]
        ext; dsimp; simp [nextIdx_prevIdx]
      · by_cases hk2 : k = i₀
        · have hpk1 : prevIdx i₀ = prevIdx i₀ := rfl
          rw [ite_eq_right hk1, ite_eq_left hk2, hk2, ite_eq_left hpk1]
        · have hpk1 : prevIdx k ≠ prevIdx i₀ := fun h ↦ hk2 ((prevIdx_bijective n).1 h)
          rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hpk1]
          by_cases hpk2 : prevIdx k = i₀
          · have hki : k = nextIdx i₀ := by rw [← hpk2, nextIdx_prevIdx]
            rw [ite_eq_left hpk2, hki]
          · rw [ite_eq_right hpk2]
            congr 1; simp [nextIdx_prevIdx]
    · have hprev_lt : (prevIdx i₀).1 < n := (prevIdx i₀).isLt
      have hi₀_lt : i₀.1 < n := i₀.isLt
      dsimp only
      fin_cases j
      · change flipDst i₀ ⟨n, _⟩ = flipSrc i₀ ⟨n + 1, _⟩
        rw [flipDst_plain_n, flipSrc_plain_n1]
      · change flipDst i₀ ⟨n + 1, _⟩ = flipSrc i₀ ⟨i₀.1 + (n + 2), _⟩
        rw [flipDst_plain_n1, flipSrc_add_lt i₀ hi₀_lt]
      · change flipDst i₀ ⟨i₀.1 + (n + 2), _⟩ = flipSrc i₀ ⟨(prevIdx i₀).1 + (n + 2), _⟩
        rw [flipDst_add_lt i₀ hi₀_lt, flipSrc_add_lt i₀ hprev_lt]
        ext; simp [nextIdx_prevIdx]
      · simp only [Fin.getElem_fin, nextIdx_val, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.mod_self, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [flipDst_add_lt i₀ hprev_lt, flipSrc_plain_n]
  oriented_edge_count e := by
    simp only [Fin.sum_univ_three, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    have hne_prev : prevIdx i₀ ≠ i₀ := prevIdx_ne_self hn i₀
    have he_lt := e.isLt; have hprev_lt := (prevIdx i₀).isLt; have hi₀_lt := i₀.isLt
    have hr_n : flipRev n ⟨n, by omega⟩ = ⟨n + (n + 2), by omega⟩ := by
      unfold flipRev; rw [dite_eq_left (by dsimp; omega)]
    have hr_n1 : flipRev n ⟨n + 1, by omega⟩ = ⟨(n + 1) + (n + 2), by omega⟩ := by
      unfold flipRev; rw [dite_eq_left (by dsimp; omega)]
    have hr_i0 : flipRev n ⟨i₀.1 + (n + 2), by omega⟩ = ⟨i₀.1, by omega⟩ := by
      unfold flipRev; rw [dite_eq_right (by dsimp; omega)]; ext; dsimp; omega
    have hr_p0 : flipRev n ⟨(prevIdx i₀).1 + (n + 2), by omega⟩ =
        ⟨(prevIdx i₀).1, by omega⟩ := by
      unfold flipRev; rw [dite_eq_right (by dsimp; omega)]; ext; dsimp; omega
    have hrev_back : ∀ k : Fin n, flipRev n (flipBackEdge i₀ k) =
        ⟨if k = prevIdx i₀ then n else if k = i₀ then n + 1 else k.1,
          by have := k.isLt; split_ifs <;> omega⟩ := fun k ↦ by
      have := k.isLt
      unfold flipRev flipBackEdge; rw [dite_eq_right (by dsimp; split_ifs <;> omega)]
      ext; dsimp; split_ifs <;> omega
    by_cases he : e.1 < n + 2
    · have hb0 : ((List.ofFn (fun j : Fin n ↦ (⟨j.1, by omega⟩ : Fin ((n + 2) + (n + 2))))).map
          (flipRev n)).count e = 0 := by
        rw [List.count_eq_zero, List.mem_map]; rintro ⟨x, hx, hEq⟩
        rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
        unfold flipRev at hEq; rw [dite_eq_left (by dsimp; omega)] at hEq
        have hv := congrArg Fin.val hEq; dsimp at hv; omega
      have hb2_iff : (([⟨n, by omega⟩, ⟨n + 1, by omega⟩,
          ⟨i₀.1 + (n + 2), by omega⟩, ⟨(prevIdx i₀).1 + (n + 2), by omega⟩] :
          List (Fin ((n + 2) + (n + 2)))).map (flipRev n)).count e =
          if e.1 = (prevIdx i₀).1 ∨ e.1 = i₀.1 then 1 else 0 := by
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
          hr_n, hr_n1, hr_i0, hr_p0]
        simp only [List.count_cons, List.count_nil, beq_iff_eq, Fin.ext_iff]
        have hne0 : (⟨n + (n + 2), by omega⟩ : Fin ((n + 2) + (n + 2))).1 ≠ e.1 := by
          dsimp; omega
        have hne1 : (⟨(n + 1) + (n + 2), by omega⟩ : Fin ((n + 2) + (n + 2))).1 ≠ e.1 := by
          dsimp; omega
        dsimp only at hne0 hne1 ⊢
        simp only [hne0, hne1, ↓reduceIte]
        by_cases hp : (prevIdx i₀).1 = e.1
        · have hi : i₀.1 ≠ e.1 := fun h ↦ hne_prev (Fin.ext (hp.trans h.symm))
          simp [hp, hi]
        · by_cases hi : i₀.1 = e.1
          · simp [hp, hi]
          · have hp' : e.1 ≠ (prevIdx i₀).1 := fun h ↦ hp h.symm
            have hi' : e.1 ≠ i₀.1 := fun h ↦ hi h.symm
            simp [hp, hi, hp', hi']
      have hb1_iff : ((List.ofFn (fun j : Fin n ↦ flipBackEdge i₀ (prevIdx (revIdx j)))).map
          (flipRev n)).count e =
          if e.1 = (prevIdx i₀).1 ∨ e.1 = i₀.1 then 0 else 1 := by
        rw [List.map_ofFn, List.count_ofFn]
        have hbij := prevIdx_revIdx_bijective n
        simp_rw [Function.comp_def, hrev_back]
        split_ifs with hspecial
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _ hEq
          have hv := congrArg Fin.val hEq; dsimp at hv
          by_cases hk1 : prevIdx (revIdx j) = prevIdx i₀
          · rw [ite_eq_left hk1] at hv; rcases hspecial with h | h <;> omega
          · by_cases hk2 : prevIdx (revIdx j) = i₀
            · rw [ite_eq_right hk1, ite_eq_left hk2] at hv
              rcases hspecial with h | h <;> omega
            · rw [ite_eq_right hk1, ite_eq_right hk2] at hv
              rcases hspecial with h | h
              · exact hk1 (Fin.ext (hv.trans h))
              · exact hk2 (Fin.ext (hv.trans h))
        · push Not at hspecial; rcases hspecial with ⟨hp, hi⟩
          let k₀ : Fin n :=
            if h : e.1 < n then ⟨e.1, h⟩ else if e.1 = n then prevIdx i₀ else i₀
          have hk₀_eval :
              (⟨if k₀ = prevIdx i₀ then n else if k₀ = i₀ then n + 1 else k₀.1,
                by have := k₀.isLt; split_ifs <;> omega⟩ : Fin ((n + 2) + (n + 2))) = e := by
            ext; dsimp
            by_cases hlt : e.1 < n
            · have hk₀ : k₀ = ⟨e.1, hlt⟩ := dite_eq_left hlt
              have hk1 : k₀ ≠ prevIdx i₀ := fun h ↦ hp (by rw [hk₀] at h; exact congrArg Fin.val h)
              have hk2 : k₀ ≠ i₀ := fun h ↦ hi (by rw [hk₀] at h; exact congrArg Fin.val h)
              rw [ite_eq_right hk1, ite_eq_right hk2, hk₀]
            · by_cases hn0 : e.1 = n
              · have hk₀ : k₀ = prevIdx i₀ := by
                  dsimp only [k₀]; rw [dite_eq_right hlt, ite_eq_left hn0]
                rw [ite_eq_left hk₀, hn0]
              · have hn1 : e.1 = n + 1 := by omega
                have hk₀ : k₀ = i₀ := by
                  dsimp only [k₀]; rw [dite_eq_right hlt, ite_eq_right hn0]
                rw [ite_eq_right (hk₀ ▸ hne_prev.symm), ite_eq_left hk₀, hn1]
          obtain ⟨j₀, hj₀⟩ := hbij.2 k₀
          dsimp only at hj₀
          rw [Finset.card_eq_one]; refine ⟨j₀, ?_⟩; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
          · have hv := congrArg Fin.val hEq; dsimp at hv
            have hk_eq : prevIdx (revIdx j) = k₀ := by
              by_cases hk1 : prevIdx (revIdx j) = prevIdx i₀
              · rw [ite_eq_left hk1] at hv
                have hlt : ¬ e.1 < n := by omega
                have hn0 : e.1 = n := hv.symm
                have hk₀ : k₀ = prevIdx i₀ := by
                  dsimp only [k₀]; rw [dite_eq_right hlt, ite_eq_left hn0]
                exact hk1.trans hk₀.symm
              · by_cases hk2 : prevIdx (revIdx j) = i₀
                · rw [ite_eq_right hk1, ite_eq_left hk2] at hv
                  have hlt : ¬ e.1 < n := by omega
                  have hn0 : e.1 ≠ n := by omega
                  have hk₀ : k₀ = i₀ := by
                    dsimp only [k₀]; rw [dite_eq_right hlt, ite_eq_right hn0]
                  exact hk2.trans hk₀.symm
                · rw [ite_eq_right hk1, ite_eq_right hk2] at hv
                  have hlt : e.1 < n := by rw [← hv]; exact (prevIdx (revIdx j)).isLt
                  have hk₀ : k₀ = ⟨e.1, hlt⟩ := dite_eq_left hlt
                  rw [hk₀]; exact Fin.ext hv
            exact hbij.1 (hk_eq.trans hj₀.symm)
          · subst hEq; rw [hj₀]; exact hk₀_eval
      rw [hb0, hb1_iff, hb2_iff]; split_ifs <;> omega
    · have hb1 : ((List.ofFn (fun j : Fin n ↦ flipBackEdge i₀ (prevIdx (revIdx j)))).map
          (flipRev n)).count e = 0 := by
        rw [List.count_eq_zero, List.mem_map]; rintro ⟨x, hx, hEq⟩
        rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
        rw [hrev_back] at hEq
        have hv := congrArg Fin.val hEq; dsimp at hv
        have := (prevIdx (revIdx j)).isLt; split_ifs at hv <;> omega
      have hb0 : ((List.ofFn (fun j : Fin n ↦ (⟨j.1, by omega⟩ : Fin ((n + 2) + (n + 2))))).map
          (flipRev n)).count e = if e.1 < n + (n + 2) then 1 else 0 := by
        rw [List.map_ofFn, List.count_ofFn]
        split_ifs with hlt
        · rw [Finset.card_eq_one]; refine ⟨⟨e.1 - (n + 2), by omega⟩, ?_⟩; ext j
          simp only [Function.comp_def, flipRev, show j.1 < n + 2 by omega, ↓reduceDIte,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hEq ↦ by ext; have hv := congrArg Fin.val hEq; dsimp at hv ⊢; omega,
            fun hEq ↦ by subst hEq; ext; dsimp; omega⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _ hEq
          dsimp only [Function.comp_def] at hEq
          unfold flipRev at hEq; rw [dite_eq_left (by dsimp; omega)] at hEq
          have hv := congrArg Fin.val hEq; dsimp at hv; omega
      have hb2 : (([⟨n, by omega⟩, ⟨n + 1, by omega⟩,
          ⟨i₀.1 + (n + 2), by omega⟩, ⟨(prevIdx i₀).1 + (n + 2), by omega⟩] :
          List (Fin ((n + 2) + (n + 2)))).map (flipRev n)).count e =
          if e.1 < n + (n + 2) then 0 else 1 := by
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
          hr_n, hr_n1, hr_i0, hr_p0]
        simp only [List.count_cons, List.count_nil, beq_iff_eq, Fin.ext_iff]
        have hne2 : (⟨i₀.1, by omega⟩ : Fin ((n + 2) + (n + 2))).1 ≠ e.1 := by dsimp; omega
        have hne3 : (⟨(prevIdx i₀).1, by omega⟩ : Fin ((n + 2) + (n + 2))).1 ≠ e.1 := by
          dsimp; omega
        dsimp only at hne2 hne3 ⊢
        simp only [hne2, hne3, ↓reduceIte]
        by_cases hlt : e.1 < n + (n + 2)
        · have hn0 : n + (n + 2) ≠ e.1 := by omega
          have hn1 : (n + 1) + (n + 2) ≠ e.1 := by omega
          simp [hlt, hn0, hn1]
        · have hcases : e.1 = n + (n + 2) ∨ e.1 = (n + 1) + (n + 2) := by omega
          rcases hcases with heq | heq
          · simp [heq]
          · simp [heq]
      rw [hb0, hb1, hb2]; split_ifs <;> omega

private theorem val_eq_rec {a b : ℕ} (h : a = b) (j : Fin a) : (h ▸ j : Fin b).1 = j.1 := by
  subst h; rfl

private theorem list_ofFn_getElem_cast {α : Type*} {n : ℕ} (f : Fin n → α)
    (hlen : (List.ofFn f).length = n) (j : Fin n) :
    (List.ofFn f)[hlen.symm ▸ j] = f j := by
  simp only [Fin.getElem_fin, List.getElem_ofFn]
  exact congrArg f (Fin.ext (val_eq_rec hlen.symm j))

/-- Performing a single rhombus flip at vertex `i₀` yields an orientable rhombus equivalence
using `1` unit rhombus. -/
theorem rhombusFlip_isOrientablyRhombusEquiv {n : ℕ} (hn : 3 ≤ n) (γ : IntegralCurve n)
    (i₀ : Fin n) (v' : E3) (hprev : dist (γ.vertex (prevIdx i₀)) v' = 1)
    (hnext : dist v' (γ.vertex (nextIdx i₀)) = 1) :
    IsOrientablyRhombusEquiv 1 γ (IntegralCurve.setVertex γ i₀ v' hprev hnext) := by
  let ρ₀ := flipRhombus γ i₀ v' hprev hnext
  let γ' := IntegralCurve.setVertex γ i₀ v' hprev hnext
  let v : Fin (n + 1) → E3 := fun x ↦ if h : x.1 < n then γ.vertex ⟨x.1, h⟩ else v'
  refine ⟨fun _ ↦ ρ₀, rhombusFlipSurface n hn i₀, v, fun e ↦ ?_, fun c ↦ ?_⟩
  · have hstep : ∀ k : Fin (n + 2), dist (v (flipFwdSrc i₀ k)) (v (flipFwdDst i₀ k)) = 1 :=
    fun k ↦ by
      unfold flipFwdSrc flipFwdDst; by_cases hk : k.1 < n
      · simp only [hk, ↓reduceDIte, v, (nextIdx ⟨k.1, hk⟩).2]; exact γ.unit_edge ⟨k.1, hk⟩
      · by_cases hkn : k.1 = n
        · simpa [hkn, v] using hprev
        · simpa [hk, hkn, v] using hnext
    change dist (v (flipSrc i₀ e)) (v (flipDst i₀ e)) = 1
    unfold flipSrc flipDst; split_ifs with he
    · exact hstep ⟨e.1, he⟩
    · rw [dist_comm]; exact hstep ⟨e.1 - (n + 2), by omega⟩
  · fin_cases c
    · have hlen : ((rhombusFlipSurface n hn i₀).bdry 0).length = n := by
        dsimp only [rhombusFlipSurface]; simp
      refine ⟨hlen, false, ?_⟩
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      intro j
      dsimp only [rhombusFlipSurface] at hlen ⊢
      change v (flipSrc i₀
        ((List.ofFn (fun k : Fin n ↦ (⟨k.1, by omega⟩ : Fin ((n + 2) + (n + 2)))))[
          hlen.symm ▸ j])) = γ.vertex j
      rw [list_ofFn_getElem_cast _ hlen j, flipSrc_lt i₀ j.2]
      simp only [v, j.2, ↓reduceDIte]
    · have hlen : ((rhombusFlipSurface n hn i₀).bdry 1).length = n := by
        dsimp only [rhombusFlipSurface]; simp
      refine ⟨hlen, true, ?_⟩
      dsimp only [↓reduceIte]
      intro j
      dsimp only [rhombusFlipSurface] at hlen ⊢
      change v (flipSrc i₀
        ((List.ofFn (fun k : Fin n ↦ flipBackEdge i₀ (prevIdx (revIdx k))))[
          hlen.symm ▸ j])) = γ'.vertex (revIdx j)
      rw [list_ofFn_getElem_cast _ hlen j, flipSrc_flipBackEdge]
      set k := prevIdx (revIdx j)
      by_cases hk1 : k = prevIdx i₀
      · rw [ite_eq_left hk1]
        simp only [v, lt_self_iff_false, ↓reduceDIte]
        have hrev_eq : revIdx j = i₀ := by
          have := congrArg nextIdx hk1
          dsimp only [k] at this
          rw [nextIdx_prevIdx, nextIdx_prevIdx] at this
          exact this
        simp [γ', IntegralCurve.setVertex, hrev_eq]
      · by_cases hk2 : k = i₀
        · rw [ite_eq_right hk1, ite_eq_left hk2]
          simp only [v, (nextIdx i₀).2, ↓reduceDIte]
          have hrev_eq : revIdx j = nextIdx i₀ := by
            have := congrArg nextIdx hk2
            dsimp only [k] at this
            rw [nextIdx_prevIdx] at this
            exact this
          have hne : nextIdx i₀ ≠ i₀ := fun h ↦
            prevIdx_ne_self hn i₀ (by simpa [prevIdx_nextIdx] using congrArg prevIdx h.symm)
          simp [γ', IntegralCurve.setVertex, hrev_eq, hne]
        · rw [ite_eq_right hk1, ite_eq_right hk2]
          simp only [v, (nextIdx k).2, ↓reduceDIte]
          have hrev_eq : revIdx j = nextIdx k := by dsimp only [k]; rw [nextIdx_prevIdx]
          have hne : nextIdx k ≠ i₀ := fun h ↦ hk1 (by rw [← h, prevIdx_nextIdx])
          simp [γ', IntegralCurve.setVertex, hrev_eq, hne]
    · refine ⟨rfl, true, ?_⟩
      dsimp only [rhombusFlipSurface, ↓reduceIte]
      intro j
      have h0 := (prevIdx i₀).isLt; have h1 := i₀.isLt; have h2 := (nextIdx i₀).isLt
      fin_cases j
      · dsimp only [Fin.getElem_fin, List.getElem_cons_zero]
        change v (flipSrc i₀ ⟨n, _⟩) = ρ₀.vertex (revIdx 0)
        rw [show (revIdx 0 : Fin 4) = 0 from Fin.ext (by simp [revIdx_val])]
        rw [flipSrc_plain_n]; simp [v, h0, ρ₀, flipRhombus]
      · dsimp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
        change v (flipSrc i₀ ⟨n + 1, _⟩) = ρ₀.vertex (revIdx 1)
        rw [show (revIdx 1 : Fin 4) = 3 from Fin.ext (by simp [revIdx_val])]
        rw [flipSrc_plain_n1]; simp [v, ρ₀, flipRhombus]
      · dsimp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
        change v (flipSrc i₀ ⟨i₀.1 + (n + 2), _⟩) = ρ₀.vertex (revIdx 2)
        rw [show (revIdx 2 : Fin 4) = 2 from Fin.ext (by simp [revIdx_val])]
        rw [flipSrc_add_lt i₀ h1]; simp [v, h2, ρ₀, flipRhombus]
      · dsimp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
        change v (flipSrc i₀ ⟨(prevIdx i₀).1 + (n + 2), _⟩) = ρ₀.vertex (revIdx 3)
        rw [show (revIdx 3 : Fin 4) = 1 from Fin.ext (by simp [revIdx_val])]
        rw [flipSrc_add_lt i₀ h0]; simp [v, h1, ρ₀, flipRhombus, nextIdx_prevIdx]

end SingleRhombusFlip

/-! ### 2. Height Reduction and Planar Reduction -/

section PlanarReductionProof

/-- Signed height `⟪x - p₀, u⟫_ℝ` of `x ∈ E3` relative to the plane through `p₀` with normal `u`. -/
noncomputable def signedHeight (p₀ u x : E3) : ℝ := ⟪x - p₀, u⟫_ℝ

/-- Unsigned height `|⟪x - p₀, u⟫_ℝ|` of `x ∈ E3` relative to the plane through `p₀` with
normal `u`. -/
noncomputable def planeHeight (p₀ u x : E3) : ℝ := |signedHeight p₀ u x|

private theorem inner_add_half_sq (q w : E3) :
    ⟪q + (1 / 2 : ℝ) • w, q + (1 / 2 : ℝ) • w⟫_ℝ =
      ⟪q, q⟫_ℝ + ⟪q, w⟫_ℝ + (1 / 4 : ℝ) * ⟪w, w⟫_ℝ := by
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, real_inner_comm w q]
  simp; ring

private theorem inner_sub_half_sq (q w : E3) :
    ⟪q - (1 / 2 : ℝ) • w, q - (1 / 2 : ℝ) • w⟫_ℝ =
      ⟪q, q⟫_ℝ - ⟪q, w⟫_ℝ + (1 / 4 : ℝ) * ⟪w, w⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, real_inner_comm w q]
  simp; ring

/-- Single-step height reduction on `B_1(a) ∩ B_1(c)`: if `a, b, c` have consecutive unit distances
and `planeHeight p₀ u a < planeHeight p₀ u b` with `planeHeight p₀ u c ≤ planeHeight p₀ u b`, there
exists `b'` at distance `1` from `a` and `c` whose height is either `0` or `planeHeight p₀ u a`. -/
theorem exists_rhombusFlip_height_step (p₀ u a b c : E3)
    (hab : dist a b = 1) (hbc : dist b c = 1)
    (ha_lt : planeHeight p₀ u a < planeHeight p₀ u b)
    (hc_le : planeHeight p₀ u c ≤ planeHeight p₀ u b) :
    ∃ b' : E3, dist a b' = 1 ∧ dist b' c = 1 ∧
      (planeHeight p₀ u b' = 0 ∨ planeHeight p₀ u b' = planeHeight p₀ u a) := by
  let m : E3 := (1 / 2 : ℝ) • (a + c); let r₀ : E3 := b - m; let w : E3 := c - a
  have hba : b - a = r₀ + (1 / 2 : ℝ) • w := by simp only [r₀, m, w]; module
  have hbc_vec : b - c = r₀ - (1 / 2 : ℝ) • w := by simp only [r₀, m, w]; module
  have hba_sq : ⟪r₀ + (1 / 2 : ℝ) • w, r₀ + (1 / 2 : ℝ) • w⟫_ℝ = 1 := by
    rw [← hba, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm, hab, one_pow]
  have hbc_sq : ⟪r₀ - (1 / 2 : ℝ) • w, r₀ - (1 / 2 : ℝ) • w⟫_ℝ = 1 := by
    rw [← hbc_vec, real_inner_self_eq_norm_sq, ← dist_eq_norm, hbc, one_pow]
  have hexp1 := inner_add_half_sq r₀ w; have hexp2 := inner_sub_half_sq r₀ w
  have hrw : ⟪r₀, w⟫_ℝ = 0 := by linarith
  have hrad : ⟪r₀, r₀⟫_ℝ + (1 / 4 : ℝ) * ⟪w, w⟫_ℝ = 1 := by linarith
  let V : Submodule ℝ E3 := Submodule.span ℝ ({w, r₀} : Set E3)
  have hV_le : Module.finrank ℝ V ≤ 2 :=
    (finrank_span_le_card ({w, r₀} : Set E3)).trans (by simpa using Finset.card_insert_le w {r₀})
  have horth_dim : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = 3 := by
    rw [Submodule.finrank_add_finrank_orthogonal]; simp
  obtain ⟨⟨e₀, he₀⟩, he₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega :
    0 < Module.finrank ℝ Vᗮ)
  have he₀_ne' : e₀ ≠ 0 := fun h ↦ he₀_ne (Subtype.ext h)
  let e : E3 := ‖e₀‖⁻¹ • e₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀_ne')]
  have he_inner_self : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hew : ⟪e, w⟫_ℝ = 0 := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm,
      he₀ w (Submodule.subset_span (by simp)), mul_zero]
  have her₀ : ⟪e, r₀⟫_ℝ = 0 := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm,
      he₀ r₀ (Submodule.subset_span (by simp)), mul_zero]
  let arc : ℝ → E3 := fun t ↦ m + Real.cos t • r₀ + (Real.sin t * ‖r₀‖) • e
  have harc_dist : ∀ t : ℝ, dist a (arc t) = 1 ∧ dist (arc t) c = 1 := fun t ↦ by
    let q : E3 := Real.cos t • r₀ + (Real.sin t * ‖r₀‖) • e
    have hq_eq : arc t - m = q := by simp only [arc, q]; module
    have hqw : ⟪q, w⟫_ℝ = 0 := by simp only [q, inner_add_left, inner_smul_left, hrw, hew]; ring
    have hqq : ⟪q, q⟫_ℝ = ⟪r₀, r₀⟫_ℝ := by
      have hre : ⟪r₀, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact her₀
      simp only [q, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hre, her₀, he_inner_self, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
      have htrig := Real.cos_sq_add_sin_sq t
      calc Real.cos t * (Real.cos t * ‖r₀‖ ^ 2 + Real.sin t * ‖r₀‖ * 0) +
            Real.sin t * ‖r₀‖ * (Real.cos t * 0 + Real.sin t * ‖r₀‖ * 1)
          = (Real.cos t ^ 2 + Real.sin t ^ 2) * ‖r₀‖ ^ 2 := by ring
        _ = ‖r₀‖ ^ 2 := by rw [htrig, one_mul]
    have ha_arc : arc t - a = q + (1 / 2 : ℝ) • w := by
      have : arc t - a = (arc t - m) + (b - a - r₀) := by module
      rw [this, hq_eq, hba]; module
    have hc_arc : arc t - c = q - (1 / 2 : ℝ) • w := by
      have : arc t - c = (arc t - m) + (b - c - r₀) := by module
      rw [this, hq_eq, hbc_vec]; module
    have h1 : ‖arc t - a‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ha_arc, inner_add_half_sq, hqw, hqq]; linarith
    have h2 : ‖arc t - c‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hc_arc, inner_sub_half_sq, hqw, hqq]; linarith
    refine ⟨?_, ?_⟩
    · rw [dist_comm, dist_eq_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h1)
    · rw [dist_eq_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h2)
  have harc_zero : arc 0 = b := by
    simp only [arc, Real.cos_zero, one_smul, Real.sin_zero, zero_mul, zero_smul, add_zero, r₀];
      module
  have harc_pi : arc Real.pi = a + c - b := by
    simp only [arc, Real.cos_pi, Real.sin_pi, zero_mul, zero_smul, add_zero, r₀, m]; module
  let f : ℝ → ℝ := fun t ↦ signedHeight p₀ u (arc t)
  have hf_cont : Continuous f :=
    (((continuous_const.add (Real.continuous_cos.smul continuous_const)).add
      ((Real.continuous_sin.mul continuous_const).smul continuous_const)).sub
        continuous_const).inner continuous_const
  have hf0 : f 0 = signedHeight p₀ u b := by simp [f, harc_zero]
  have hfpi : f Real.pi = signedHeight p₀ u a + signedHeight p₀ u c - signedHeight p₀ u b := by
    simp only [f, harc_pi, signedHeight]
    rw [show (a + c - b) - p₀ = (a - p₀) + (c - p₀) - (b - p₀) by module, inner_sub_left,
      inner_add_left]
  have ha_abs : planeHeight p₀ u a = |signedHeight p₀ u a| := rfl
  have hb_abs : planeHeight p₀ u b = |signedHeight p₀ u b| := rfl
  have hc_abs : planeHeight p₀ u c = |signedHeight p₀ u c| := rfl
  have hsb_ne : signedHeight p₀ u b ≠ 0 := fun h0 ↦ by
    have : |signedHeight p₀ u b| = 0 := by simp [h0]
    linarith [abs_nonneg (signedHeight p₀ u a)]
  rcases lt_or_gt_of_ne hsb_ne with hsb_neg | hsb_pos
  · have hsb_abs : |signedHeight p₀ u b| = -signedHeight p₀ u b := abs_of_neg hsb_neg
    have hsa_gt : signedHeight p₀ u b < signedHeight p₀ u a :=
      by linarith [neg_le_abs (signedHeight p₀ u a)]
    have hsc_ge : signedHeight p₀ u b ≤ signedHeight p₀ u c :=
      by linarith [neg_le_abs (signedHeight p₀ u c)]
    by_cases hfpi_nonneg : 0 ≤ f Real.pi
    · obtain ⟨t, _, ht⟩ := intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn
        (⟨by linarith, hfpi_nonneg⟩ : (0 : ℝ) ∈ Set.Icc (f 0) (f Real.pi))
      exact ⟨arc t, (harc_dist t).1, (harc_dist t).2, Or.inl (by simpa [planeHeight, f] using ht)⟩
    · push Not at hfpi_nonneg
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn
        (⟨by linarith, by linarith⟩ : signedHeight p₀ u a ∈ Set.Icc (f 0) (f Real.pi))
      exact ⟨arc t, (harc_dist t).1, (harc_dist t).2, Or.inr (by simp [planeHeight, f, ht])⟩
  · have hsb_abs : |signedHeight p₀ u b| = signedHeight p₀ u b := abs_of_pos hsb_pos
    have hsa_lt : signedHeight p₀ u a < signedHeight p₀ u b :=
      by linarith [le_abs_self (signedHeight p₀ u a)]
    have hsc_le : signedHeight p₀ u c ≤ signedHeight p₀ u b :=
      by linarith [le_abs_self (signedHeight p₀ u c)]
    by_cases hfpi_nonpos : f Real.pi ≤ 0
    · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn
        (⟨hfpi_nonpos, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (f Real.pi) (f 0))
      exact ⟨arc t, (harc_dist t).1, (harc_dist t).2, Or.inl (by simpa [planeHeight, f] using ht)⟩
    · push Not at hfpi_nonpos
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn
        (⟨by linarith, by linarith⟩ : signedHeight p₀ u a ∈ Set.Icc (f Real.pi) (f 0))
      exact ⟨arc t, (harc_dist t).1, (harc_dist t).2, Or.inr (by simp [planeHeight, f, ht])⟩

private theorem sum_range_add_one_eq_choose_two (r : ℕ) :
    ∑ a ∈ Finset.range (r - 1), (a + 1) = Nat.choose r 2 := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]; induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have hch := Nat.choose_succ_succ (r + 1) 1; simp only [Nat.choose_one_right] at hch; linarith

private noncomputable def heightRankSet (p₀ u : E3) {r : ℕ} (w : Fin (r + 1) → E3) : Finset ℝ :=
  Finset.univ.image (fun j : Fin (r + 1) ↦ planeHeight p₀ u (w j))

private noncomputable def heightPotential (p₀ u : E3) {r : ℕ} (w : Fin (r + 1) → E3) : ℕ :=
  ∑ k : Fin (r - 1),
    ((heightRankSet p₀ u w).filter (fun y ↦ y < planeHeight p₀ u (w ⟨k.1 + 1, by omega⟩))).card

private theorem heightPotential_le_choose (p₀ u : E3) {r : ℕ} (w : Fin (r + 1) → E3)
    (hw0 : planeHeight p₀ u (w ⟨0, by omega⟩) = 0)
    (hwr : planeHeight p₀ u (w ⟨r, by omega⟩) = 0) :
    heightPotential p₀ u w ≤ Nat.choose r 2 := by
  classical
  let hInt : Fin (r - 1) → ℝ := fun k ↦ planeHeight p₀ u (w ⟨k.1 + 1, by omega⟩)
  let σ : Equiv.Perm (Fin (r - 1)) := Tuple.sort hInt
  have hmono : Monotone (hInt ∘ σ) := Tuple.monotone_sort hInt
  have hreidx : heightPotential p₀ u w =
      ∑ m : Fin (r - 1), ((heightRankSet p₀ u w).filter (fun y ↦ y < hInt (σ m))).card :=
    (Equiv.sum_comp σ (fun k : Fin (r - 1) ↦
      ((heightRankSet p₀ u w).filter (fun y ↦ y < hInt k)).card)).symm
  rw [hreidx]
  have hterm : ∀ m : Fin (r - 1),
      ((heightRankSet p₀ u w).filter (fun y ↦ y < hInt (σ m))).card ≤ m.1 + 1 := fun m ↦ by
    let Sprev : Finset ℝ := insert (0 : ℝ)
      ((Finset.univ.filter (fun p : Fin (r - 1) ↦ p.1 < m.1)).image (fun p ↦ hInt (σ p)))
    have hsub : (heightRankSet p₀ u w).filter (fun y ↦ y < hInt (σ m)) ⊆ Sprev := by
      intro y hy
      simp only [Finset.mem_filter, heightRankSet, Finset.mem_image, Finset.mem_univ,
        true_and] at hy
      rcases hy with ⟨⟨j, rfl⟩, hlt⟩
      by_cases hj0 : j.1 = 0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hw0]; exact Finset.mem_insert_self _ _
      · by_cases hjr : j.1 = r
        · rw [show j = ⟨r, by omega⟩ from Fin.ext hjr, hwr]; exact Finset.mem_insert_self _ _
        · let k : Fin (r - 1) := ⟨j.1 - 1, by omega⟩
          have hj_eq : j = ⟨k.1 + 1, by omega⟩ := by ext; dsimp [k]; omega
          have hk_lt : (σ.symm k).1 < m.1 := by
            by_contra hge
            have hval := hmono (Fin.le_def.mpr (by omega) : m ≤ σ.symm k)
            simp only [Function.comp_apply, Equiv.apply_symm_apply] at hval
            change hInt (σ m) ≤ planeHeight p₀ u (w ⟨k.1 + 1, by omega⟩) at hval
            rw [← hj_eq] at hval; linarith
          apply Finset.mem_insert_of_mem
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨σ.symm k, hk_lt, by simp only [Equiv.apply_symm_apply, hInt, ← hj_eq]⟩
    have hcard_le : Sprev.card ≤ m.1 + 1 := by
      dsimp only [Sprev]
      have h1 := Finset.card_insert_le (0 : ℝ)
        ((Finset.univ.filter (fun p : Fin (r - 1) ↦ p.1 < m.1)).image (fun p ↦ hInt (σ p)))
      have h2 := Finset.card_image_le (s := Finset.univ.filter (fun p : Fin (r - 1) ↦ p.1 < m.1))
        (f := fun p ↦ hInt (σ p))
      have h3 : (Finset.univ.filter (fun p : Fin (r - 1) ↦ p.1 < m.1)).card = m.1 :=
        (Finset.card_bij (t := Finset.range m.1) (fun p _ ↦ p.1)
          (fun _ hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Finset.mem_range.mp ha, rfl⟩)).trans (Finset.card_range m.1)
      omega
    exact (Finset.card_le_card hsub).trans hcard_le
  calc ∑ m : Fin (r - 1), ((heightRankSet p₀ u w).filter (fun y ↦ y < hInt (σ m))).card
      ≤ ∑ m : Fin (r - 1), (m.1 + 1) := Finset.sum_le_sum fun m _ ↦ hterm m
    _ = ∑ a ∈ Finset.range (r - 1), (a + 1) :=
        Finset.sum_bij (fun m _ ↦ m.1) (fun m _ ↦ Finset.mem_range.mpr m.2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ⟨⟨a, Finset.mem_range.mp ha⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    _ = Nat.choose r 2 := sum_range_add_one_eq_choose_two r

private theorem path_height_reduction {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (p₀ u : E3)
    (idx : Fin (r + 1) → Fin n) (hinj : Function.Injective idx)
    (hadj : ∀ j : Fin r, nextIdx (idx j.castSucc) = idx j.succ) :
    ∀ (pot : ℕ) (γ : IntegralCurve n),
      heightPotential p₀ u (fun j ↦ γ.vertex (idx j)) ≤ pot →
      planeHeight p₀ u (γ.vertex (idx ⟨0, by omega⟩)) = 0 →
      planeHeight p₀ u (γ.vertex (idx ⟨r, by omega⟩)) = 0 →
      ∃ (k : ℕ) (η : IntegralCurve n),
        k ≤ pot ∧ IsOrientablyRhombusEquiv k γ η ∧
        (∀ j : Fin (r + 1), planeHeight p₀ u (η.vertex (idx j)) = 0) ∧
        (∀ x : Fin n, x ∉ Set.range idx → η.vertex x = γ.vertex x) := by
  intro pot; induction pot with
  | zero =>
    intro γ hpot hw0 hwr
    refine ⟨0, γ, le_rfl, isOrientablyRhombusEquiv_refl (by omega) γ, fun j ↦ ?_, fun _ _ ↦ rfl⟩
    by_cases hj0 : j.1 = 0
    · exact (Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ hw0
    · by_cases hjr : j.1 = r
      · exact (Fin.ext hjr : j = ⟨r, by omega⟩) ▸ hwr
      · by_contra hne
        have hpos : 0 < planeHeight p₀ u (γ.vertex (idx j)) :=
          lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        let k : Fin (r - 1) := ⟨j.1 - 1, by omega⟩
        have hj_eq : j = ⟨k.1 + 1, by omega⟩ := by ext; dsimp [k]; omega
        have hmem0 : (0 : ℝ) ∈ (heightRankSet p₀ u (fun j ↦ γ.vertex (idx j))).filter
            (fun y ↦ y < planeHeight p₀ u (γ.vertex (idx ⟨k.1 + 1, by omega⟩))) := by
          simp only [Finset.mem_filter, heightRankSet, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨⟨0, by omega⟩, hw0⟩, by rw [← hj_eq]; exact hpos⟩
        have hsum_pos : 1 ≤ heightPotential p₀ u (fun j ↦ γ.vertex (idx j)) :=
          le_trans (Finset.card_pos.mpr ⟨0, hmem0⟩) (Finset.single_le_sum
            (f := fun k' : Fin (r - 1) ↦ ((heightRankSet p₀ u (fun j ↦ γ.vertex (idx j))).filter
              (fun y ↦ y < planeHeight p₀ u (γ.vertex (idx ⟨k'.1 + 1, by omega⟩)))).card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
        omega
  | succ pot ih =>
    intro γ hpot hw0 hwr
    let w : Fin (r + 1) → E3 := fun j ↦ γ.vertex (idx j)
    let h : Fin (r + 1) → ℝ := fun j ↦ planeHeight p₀ u (w j)
    by_cases hall : ∀ j : Fin (r + 1), h j = 0
    · exact ⟨0, γ, Nat.zero_le _, isOrientablyRhombusEquiv_refl (by omega) γ, hall, fun _ _ ↦ rfl⟩
    · push Not at hall
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty h
      have hM_pos : 0 < M := by
        obtain ⟨j, hj⟩ := hall
        exact lt_of_lt_of_le (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hj)) (Finset.le_sup' h
          (Finset.mem_univ j))
      have hexM : ∃ j : Fin (r + 1), h j = M := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h; exact ⟨j, hj.symm⟩
      let j₀ : Fin (r + 1) := (Finset.univ.filter (fun j ↦ h j = M)).min'
        (by obtain ⟨j, hj⟩ := hexM; exact ⟨j, by simp [hj]⟩)
      have hj₀_spec : h j₀ = M :=
        (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j ↦ h j = M)) _)).2
      have hj₀_min : ∀ j : Fin (r + 1), h j = M → j₀ ≤ j :=
        fun j hj ↦ Finset.min'_le _ j (by simp [hj])
      have hj₀_ne0 : j₀.1 ≠ 0 := fun h0 ↦ by
        rw [show j₀ = ⟨0, by omega⟩ from Fin.ext h0] at hj₀_spec
        change planeHeight p₀ u (w ⟨0, by omega⟩) = M at hj₀_spec; linarith [hw0]
      have hj₀_ner : j₀.1 ≠ r := fun hr0 ↦ by
        rw [show j₀ = ⟨r, by omega⟩ from Fin.ext hr0] at hj₀_spec
        change planeHeight p₀ u (w ⟨r, by omega⟩) = M at hj₀_spec; linarith [hwr]
      let jPrev : Fin (r + 1) := ⟨j₀.1 - 1, by omega⟩;
        let jNext : Fin (r + 1) := ⟨j₀.1 + 1, by omega⟩
      have hjPrev_lt : h jPrev < h j₀ := by
        rcases lt_or_eq_of_le (Finset.le_sup' h (Finset.mem_univ jPrev) : h jPrev ≤ M) with hlt |
          heq
        · linarith [hj₀_spec]
        · exfalso; have hle' : j₀.1 ≤ jPrev.1 := hj₀_min jPrev heq; dsimp [jPrev] at hle'; omega
      have hjNext_le : h jNext ≤ h j₀ := by
        linarith [hj₀_spec, (Finset.le_sup' h (Finset.mem_univ jNext) : h jNext ≤ M)]
      have hidx_prev : prevIdx (idx j₀) = idx jPrev := by
        have h1 := hadj ⟨j₀.1 - 1, by omega⟩
        rw [show (⟨j₀.1 - 1, by omega⟩ : Fin r).castSucc = jPrev by ext; rfl,
          show (⟨j₀.1 - 1, by omega⟩ : Fin r).succ = j₀ by ext; dsimp; omega] at h1
        rw [← h1, prevIdx_nextIdx]
      have hidx_next : nextIdx (idx j₀) = idx jNext := by
        have h1 := hadj ⟨j₀.1, by omega⟩
        rw [show (⟨j₀.1, by omega⟩ : Fin r).castSucc = j₀ by ext; rfl,
          show (⟨j₀.1, by omega⟩ : Fin r).succ = jNext by ext; rfl] at h1; exact h1
      have hdist_prev : dist (γ.vertex (prevIdx (idx j₀))) (γ.vertex (idx j₀)) = 1 := by
        have hunit := γ.unit_edge (prevIdx (idx j₀)); rwa [nextIdx_prevIdx] at hunit
      obtain ⟨b', hb'_prev, hb'_next, hb'_h⟩ := exists_rhombusFlip_height_step p₀ u
        (γ.vertex (prevIdx (idx j₀))) (γ.vertex (idx j₀)) (γ.vertex (nextIdx (idx j₀)))
        hdist_prev (γ.unit_edge (idx j₀))
        (by simpa [hidx_prev] using hjPrev_lt) (by simpa [hidx_next] using hjNext_le)
      let γ' := IntegralCurve.setVertex γ (idx j₀) b' hb'_prev hb'_next
      have hstep_equiv : IsOrientablyRhombusEquiv 1 γ γ' :=
        rhombusFlip_isOrientablyRhombusEquiv hn γ (idx j₀) b' hb'_prev hb'_next
      let w' : Fin (r + 1) → E3 := fun j ↦ γ'.vertex (idx j)
      have hw'_eq : ∀ j : Fin (r + 1), w' j = if j = j₀ then b' else w j := fun j ↦ by
        simp only [w', w, γ', IntegralCurve.setVertex, hinj.eq_iff]
      have hlt_j₀ : planeHeight p₀ u (w' j₀) < planeHeight p₀ u (w j₀) := by
        rw [hw'_eq j₀, ite_eq_left rfl]; rcases hb'_h with hb0 | hba
        · rw [hb0]; exact hM_pos.trans_eq hj₀_spec.symm
        · rw [hba, hidx_prev]; exact hjPrev_lt
      have hS_sub : heightRankSet p₀ u w' ⊆ heightRankSet p₀ u w := by
        intro y hy; simp only [heightRankSet, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
        rcases hy with ⟨j, rfl⟩; rw [hw'_eq j]; split_ifs with hj
        · rcases hb'_h with hb0 | hba
          · exact ⟨⟨0, by omega⟩, by rw [hb0, hw0]⟩
          · exact ⟨jPrev, by rw [hba, hidx_prev]⟩
        · exact ⟨j, rfl⟩
      have hpot_lt : heightPotential p₀ u w' < heightPotential p₀ u w := by
        unfold heightPotential
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨⟨j₀.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        · let j : Fin (r + 1) := ⟨k.1 + 1, by omega⟩
          change ((heightRankSet p₀ u w').filter (fun y ↦ y < planeHeight p₀ u (w' j))).card ≤
            ((heightRankSet p₀ u w).filter (fun y ↦ y < planeHeight p₀ u (w j))).card
          by_cases hj : j = j₀
          · exact Finset.card_le_card fun y hy ↦ by
              simp only [Finset.mem_filter] at hy ⊢; exact ⟨hS_sub hy.1, hy.2.trans (hj ▸ hlt_j₀)⟩
          · have heq_val : planeHeight p₀ u (w' j) = planeHeight p₀ u (w j) := by
              rw [hw'_eq j, ite_eq_right hj]
            exact Finset.card_le_card fun y hy ↦ by
              simp only [Finset.mem_filter] at hy ⊢
              exact ⟨hS_sub hy.1, by rw [← heq_val]; exact hy.2⟩
        · rw [show (⟨(⟨j₀.1 - 1, by omega⟩ : Fin (r - 1)).1 + 1, by omega⟩ : Fin (r + 1)) = j₀ by
            ext; dsimp; omega]
          refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub' ↦ ?_⟩
          · simp only [Finset.mem_filter] at hy ⊢; exact ⟨hS_sub hy.1, hy.2.trans hlt_j₀⟩
          · have hmem_lhs := hsub' (by simp only [Finset.mem_filter]; exact
              ⟨hS_sub (Finset.mem_image_of_mem _ (Finset.mem_univ j₀)), hlt_j₀⟩)
            simp only [Finset.mem_filter, lt_self_iff_false, and_false] at hmem_lhs
      have hw'0 : planeHeight p₀ u (w' ⟨0, by omega⟩) = 0 := by
        rw [hw'_eq, ite_eq_right (fun h ↦ hj₀_ne0 (congrArg Fin.val h.symm))]; exact hw0
      have hw'r : planeHeight p₀ u (w' ⟨r, by omega⟩) = 0 := by
        rw [hw'_eq, ite_eq_right (fun h ↦ hj₀_ner (congrArg Fin.val h.symm))]; exact hwr
      have hpot' : heightPotential p₀ u w' ≤ pot := Nat.le_of_lt_succ (hpot_lt.trans_le hpot)
      obtain ⟨k', η, hk', hequiv', hη_zero, hη_outside⟩ := ih γ' hpot' hw'0 hw'r
      refine ⟨1 + k', η, by omega, IsOrientablyRhombusEquiv.trans (by omega) hstep_equiv hequiv',
        hη_zero, fun x hx ↦ ?_⟩
      rw [hη_outside x hx]
      simp [γ', IntegralCurve.setVertex, show x ≠ idx j₀ from fun h ↦ hx ⟨j₀, h.symm⟩]

private theorem choose_two_add_choose_two_le (m n : ℕ) (hm : m ≤ n) :
    Nat.choose m 2 + Nat.choose (n - m) 2 ≤ Nat.choose n 2 := by
  have h1 := Nat.choose_two_right m; have h2 := Nat.choose_two_right (n - m)
  have h3 := Nat.choose_two_right n
  have hmul : m * (m - 1) + (n - m) * (n - m - 1) ≤ n * (n - 1) := by
    calc m * (m - 1) + (n - m) * (n - m - 1)
        ≤ m * (n - 1) + (n - m) * (n - 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left m (by omega)) (Nat.mul_le_mul_left (n - m) (by omega))
      _ = (m + (n - m)) * (n - 1) := (Nat.add_mul m (n - m) (n - 1)).symm
      _ = n * (n - 1) := by rw [Nat.add_sub_of_le hm]
  omega

/-- Any integral curve of length `n ≥ 2` is orientably rhombus equivalent to a planar integral
curve using at most `Nat.choose n 2` rhombi, and in particular using exactly `Nat.choose n 2`
rhombi. -/
theorem exists_planar_isOrientablyRhombusEquiv {n : ℕ} (hn : 2 ≤ n) (γ : IntegralCurve n) :
    ∃ η : IntegralCurve n,
      η.IsPlanar ∧ (∃ k ≤ Nat.choose n 2, IsOrientablyRhombusEquiv k γ η) ∧
      IsOrientablyRhombusEquiv (Nat.choose n 2) γ η := by
  by_cases hn2 : n = 2
  · subst hn2
    have hplanar : γ.IsPlanar := by
      rw [IntegralCurve.isPlanar_iff_exists_normal]
      let p₀ := γ.vertex ⟨0, by omega⟩; let d := γ.vertex ⟨1, by omega⟩ - p₀
      let V : Submodule ℝ E3 := Submodule.span ℝ ({d} : Set E3)
      have hV_le : Module.finrank ℝ V ≤ 1 := (finrank_span_le_card ({d} : Set E3)).trans (by simp)
      have horth : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = 3 := by
        rw [Submodule.finrank_add_finrank_orthogonal]; simp
      obtain ⟨⟨u, hu⟩, hu_ne⟩ :=
        Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℝ Vᗮ)
      refine ⟨p₀, u, fun h ↦ hu_ne (Subtype.ext h), fun i ↦ ?_⟩
      fin_cases i
      · simp [p₀]
      · exact hu d (Submodule.subset_span (Set.mem_singleton d))
    have hrefl := isOrientablyRhombusEquiv_refl (by omega : 1 ≤ 2) γ
    exact ⟨γ, hplanar, ⟨0, Nat.zero_le _, hrefl⟩, IsOrientablyRhombusEquiv.add_one hrefl⟩
  · have hn3 : 3 ≤ n := by omega
    let m : ℕ := n / 2
    have hm_pos : 1 ≤ m := by omega
    have hnm_pos : 1 ≤ n - m := by omega
    have hm_le : m ≤ n := by omega
    let p₀ : E3 := γ.vertex ⟨0, by omega⟩; let pm : E3 := γ.vertex ⟨m, by omega⟩
    let V : Submodule ℝ E3 := Submodule.span ℝ ({pm - p₀} : Set E3)
    have hV_le : Module.finrank ℝ V ≤ 1 :=
      (finrank_span_le_card ({pm - p₀} : Set E3)).trans (by simp)
    have horth : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = 3 := by
      rw [Submodule.finrank_add_finrank_orthogonal]; simp
    obtain ⟨⟨u, hu⟩, hu_ne⟩ :=
      Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℝ Vᗮ)
    have hu_ne' : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
    have hp₀_h : planeHeight p₀ u p₀ = 0 := by simp [planeHeight, signedHeight]
    have hpm_h : planeHeight p₀ u pm = 0 := by
      simp only [planeHeight, signedHeight, abs_eq_zero]
      exact hu (pm - p₀) (Submodule.subset_span (Set.mem_singleton _))
    let idx₁ : Fin (m + 1) → Fin n := fun j ↦ ⟨j.1, by omega⟩
    have hinj₁ : Function.Injective idx₁ :=
      fun j₁ j₂ h ↦ Fin.ext (by simpa [idx₁] using congrArg Fin.val h)
    have hadj₁ : ∀ j : Fin m, nextIdx (idx₁ j.castSucc) = idx₁ j.succ := fun j ↦ by
      ext; simp [idx₁, nextIdx_val, Nat.mod_eq_of_lt (by omega : j.1 + 1 < n)]
    obtain ⟨k₁, γ₁, hk₁, hequiv₁, hγ₁_zero, hγ₁_out⟩ :=
      path_height_reduction hn3 hm_pos p₀ u idx₁ hinj₁ hadj₁
        (heightPotential p₀ u (fun j ↦ γ.vertex (idx₁ j))) γ le_rfl hp₀_h hpm_h
    have hk₁_le : k₁ ≤ Nat.choose m 2 :=
      hk₁.trans (heightPotential_le_choose p₀ u (fun j ↦ γ.vertex (idx₁ j)) hp₀_h hpm_h)
    let idx₂ : Fin ((n - m) + 1) → Fin n := fun j ↦ ⟨(m + j.1) % n, Nat.mod_lt _ (by omega)⟩
    have hinj₂ : Function.Injective idx₂ := by
      intro j₁ j₂ h; have hv := congrArg Fin.val h; simp only [idx₂] at hv
      by_cases hj₁ : j₁.1 = n - m <;> by_cases hj₂ : j₂.1 = n - m
      · ext; omega
      · have h₁ : (m + j₁.1) % n = 0 := by rw [show m + j₁.1 = n by omega, Nat.mod_self]
        have h₂ : (m + j₂.1) % n = m + j₂.1 := Nat.mod_eq_of_lt (by omega)
        omega
      · have h₁ : (m + j₁.1) % n = m + j₁.1 := Nat.mod_eq_of_lt (by omega)
        have h₂ : (m + j₂.1) % n = 0 := by rw [show m + j₂.1 = n by omega, Nat.mod_self]
        omega
      · have h₁ : (m + j₁.1) % n = m + j₁.1 := Nat.mod_eq_of_lt (by omega)
        have h₂ : (m + j₂.1) % n = m + j₂.1 := Nat.mod_eq_of_lt (by omega)
        ext; omega
    have hadj₂ : ∀ j : Fin (n - m), nextIdx (idx₂ j.castSucc) = idx₂ j.succ := fun j ↦ by
      ext; simp only [idx₂, nextIdx_val, Fin.val_castSucc, Fin.val_succ]
      rw [Nat.mod_eq_of_lt (by omega : m + j.1 < n)]; rfl
    have hγ₁_m : planeHeight p₀ u (γ₁.vertex (idx₂ ⟨0, by omega⟩)) = 0 := by
      rw [show idx₂ ⟨0, by omega⟩ = idx₁ ⟨m, by omega⟩ by
        ext; simp [idx₂, idx₁, Nat.mod_eq_of_lt (by omega : m < n)]]; exact hγ₁_zero ⟨m, by omega⟩
    have hγ₁_0 : planeHeight p₀ u (γ₁.vertex (idx₂ ⟨n - m, by omega⟩)) = 0 := by
      rw [show idx₂ ⟨n - m, by omega⟩ = idx₁ ⟨0, by omega⟩ by
        ext; simp [idx₂, idx₁, show m + (n - m) = n by omega]]; exact hγ₁_zero ⟨0, by omega⟩
    obtain ⟨k₂, η, hk₂, hequiv₂, hη_zero₂, hη_out⟩ :=
      path_height_reduction hn3 hnm_pos p₀ u idx₂ hinj₂ hadj₂
        (heightPotential p₀ u (fun j ↦ γ₁.vertex (idx₂ j))) γ₁ le_rfl hγ₁_m hγ₁_0
    have hk₂_le : k₂ ≤ Nat.choose (n - m) 2 :=
      hk₂.trans (heightPotential_le_choose p₀ u (fun j ↦ γ₁.vertex (idx₂ j)) hγ₁_m hγ₁_0)
    have hη_planar : η.IsPlanar := by
      rw [IntegralCurve.isPlanar_iff_exists_normal]; refine ⟨p₀, u, hu_ne', fun x ↦ ?_⟩
      have hzero : planeHeight p₀ u (η.vertex x) = 0 := by
        by_cases hxm : x.1 ≤ m
        · let j₁ : Fin (m + 1) := ⟨x.1, by omega⟩; have hx_eq : x = idx₁ j₁ := by ext; rfl
          by_cases hx0 : x.1 = 0
          · rw [show x = idx₂ ⟨n - m, by omega⟩ by
              ext; simp [idx₂, hx0, show m + (n - m) = n by omega]]; exact hη_zero₂ ⟨n - m, by
              omega⟩
          · by_cases hxm' : x.1 = m
            · rw [show x = idx₂ ⟨0, by omega⟩ by
                ext; simp [idx₂, hxm', Nat.mod_eq_of_lt (by omega : m < n)]]; exact hη_zero₂ ⟨0, by
                omega⟩
            · have hnot : x ∉ Set.range idx₂ := by
                rintro ⟨j₂, hj₂⟩; have hv := congrArg Fin.val hj₂; simp only [idx₂] at hv
                by_cases hj2_end : j₂.1 = n - m
                · rw [show m + j₂.1 = n by omega, Nat.mod_self] at hv; omega
                · rw [Nat.mod_eq_of_lt (by omega : m + j₂.1 < n)] at hv; omega
              rw [hη_out x hnot, hx_eq]; exact hγ₁_zero j₁
        · let j₂ : Fin ((n - m) + 1) := ⟨x.1 - m, by omega⟩
          rw [show x = idx₂ j₂ by
            ext; simp [idx₂, j₂, show m + (x.1 - m) = x.1 by omega, Nat.mod_eq_of_lt x.2]]
          exact hη_zero₂ j₂
      simpa [planeHeight, signedHeight] using hzero
    have htot_le : k₁ + k₂ ≤ Nat.choose n 2 :=
      (Nat.add_le_add hk₁_le hk₂_le).trans (choose_two_add_choose_two_le m n hm_le)
    have hequiv_tot : IsOrientablyRhombusEquiv (k₁ + k₂) γ η :=
      IsOrientablyRhombusEquiv.trans (by omega) hequiv₁ hequiv₂
    exact ⟨η, hη_planar, ⟨k₁ + k₂, htot_le, hequiv_tot⟩,
      IsOrientablyRhombusEquiv.add_le htot_le hequiv_tot⟩

end PlanarReductionProof

end Papers.arxiv_2408_02517
