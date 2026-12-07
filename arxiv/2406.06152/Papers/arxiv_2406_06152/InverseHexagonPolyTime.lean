module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel
   Mendoza-Cadena, "On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation
   Problems", arXiv:2406.06152, https://arxiv.org/abs/2406.06152. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06152.LPPolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Solvers for `Inverse-Hexagon` (Theorem 4.2, `arXiv:2406.06152`)

Provides unconditional multi-tape Turing machine polynomial-time solvers via Khachiyan's ellipsoid
LP engine (`PaperLib.Optimization.EllipsoidLP.lpMinimize` and
`computableInPolyTime_lpMinimize`) for Theorem 4.2 (`Inverse-Hexagon`) on rational-valued tables
$g : T_\Phi \to \mathbb{Q}$ and feasible hexagonalizations $\mathcal{H}$ under both the $\ell_1$-
and $\ell_\infty$-norms (`solveInverseHexL1`, `solveInverseHexLinf`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2406_06152

open Cslib.Complexity PaperLib.Optimization.EllipsoidLP
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Hexagonalization List Carrier and LP Systems -/

/-- Decode a list-represented hexagonalization `HList : List (List (ℕ × ℕ))` into a family
`Fin HList.length → Finset (ℤ × ℤ)`. -/
def listToHexFamily (HList : List (List (ℕ × ℕ))) : Fin HList.length → Finset (ℤ × ℤ) :=
  fun i ↦ (HList[i.1].map fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))).toFinset

lemma mem_listToHexFamily_iff {HList : List (List (ℕ × ℕ))} {i : Fin HList.length}
    {x : ℤ × ℤ} :
    x ∈ listToHexFamily HList i ↔
      ∃ p ∈ HList.getD i.1 [], ((p.1 : ℤ), (p.2 : ℤ)) = x := by
  simp only [listToHexFamily, List.mem_toFinset, List.mem_map]
  rw [List.getD_eq_getElem _ _ i.2]

/-- Exact integer LP system for `Inverse-Hexagon` under the $\ell_1$-norm. -/
def inverseHexL1System (Φ : ℕ) (gTable : List ℚ)
    (HList : List (List (ℕ × ℕ))) : List LinearInequality :=
  let N := triGridSize Φ
  let q := HList.length
  let n := 2 * N + 3 * q
  let normZeroRows := [twoTermRow n 0 0 1 0 0, twoTermRow n 0 0 (-1) 0 0]
  let eqRows := (List.range q).flatMap fun i ↦
    (HList.getD i []).flatMap fun x ↦
      let x1 := min Φ x.1
      let x2 := min (Φ - x1) x.2
      let iF := triIdx x1 x2
      [hexRow n iF (N + i) (N + q + i) (N + 2 * q + i) 1 (x1 : ℤ) (x2 : ℤ),
       hexRow n iF (N + i) (N + q + i) (N + 2 * q + i) (-1) (x1 : ℤ) (x2 : ℤ)]
  let maxRows := (List.range q).flatMap fun i ↦
    (gridPairs Φ).map fun x ↦
      hexRow n (triIdx x.1 x.2) (N + i) (N + q + i) (N + 2 * q + i) 1 (x.1 : ℤ) (x.2 : ℤ)
  let l1Rows := (gridPairs Φ).flatMap fun x ↦
    let idx := triIdx x.1 x.2
    let g := gTable.getD idx 0
    let d : ℤ := (g.den : ℤ)
    let a : ℤ := g.num
    [twoTermRow n idx (N + 3 * q + idx) d (-d) a,
     twoTermRow n idx (N + 3 * q + idx) (-d) (-d) (-a)]
  mnLocalRows Φ n ++ normZeroRows ++ eqRows ++ maxRows ++ l1Rows

/-- Objective vector for `Inverse-Hexagon` under the $\ell_1$-norm. -/
def inverseHexL1ObjVec (Φ q : ℕ) : List ℤ :=
  let N := triGridSize Φ
  List.replicate (N + 3 * q) 0 ++ List.replicate N 1

/-- Core polynomial-time $\ell_1$-norm solver for `Inverse-Hexagon`. -/
def solveInverseHexL1Core (Φ : ℕ) (gTable : List ℚ)
    (HList : List (List (ℕ × ℕ))) : Option (List ℚ) :=
  (lpMinimize (2 * triGridSize Φ + 3 * HList.length)
    (inverseHexL1System Φ gTable HList) (inverseHexL1ObjVec Φ HList.length)).map
    (List.take (triGridSize Φ))

/-- Binary-safe polynomial-time $\ell_1$-norm solver for `Inverse-Hexagon` (clamping `Φ` by
`gTable.length`, which is a no-op whenever `gTable.length = triGridSize Φ`). -/
def solveInverseHexL1 (Φ : ℕ) (gTable : List ℚ)
    (HList : List (List (ℕ × ℕ))) : Option (List ℚ) :=
  solveInverseHexL1Core (min Φ gTable.length) gTable HList

/-- Exact integer LP system for `Inverse-Hexagon` under the $\ell_\infty$-norm. -/
def inverseHexLinfSystem (Φ : ℕ) (gTable : List ℚ)
    (HList : List (List (ℕ × ℕ))) : List LinearInequality :=
  let N := triGridSize Φ
  let q := HList.length
  let n := N + 3 * q + 1
  let normZeroRows := [twoTermRow n 0 0 1 0 0, twoTermRow n 0 0 (-1) 0 0]
  let eqRows := (List.range q).flatMap fun i ↦
    (HList.getD i []).flatMap fun x ↦
      let x1 := min Φ x.1
      let x2 := min (Φ - x1) x.2
      let iF := triIdx x1 x2
      [hexRow n iF (N + i) (N + q + i) (N + 2 * q + i) 1 (x1 : ℤ) (x2 : ℤ),
       hexRow n iF (N + i) (N + q + i) (N + 2 * q + i) (-1) (x1 : ℤ) (x2 : ℤ)]
  let maxRows := (List.range q).flatMap fun i ↦
    (gridPairs Φ).map fun x ↦
      hexRow n (triIdx x.1 x.2) (N + i) (N + q + i) (N + 2 * q + i) 1 (x.1 : ℤ) (x.2 : ℤ)
  let linfRows := (gridPairs Φ).flatMap fun x ↦
    let idx := triIdx x.1 x.2
    let g := gTable.getD idx 0
    let d : ℤ := (g.den : ℤ)
    let a : ℤ := g.num
    [twoTermRow n idx (N + 3 * q) d (-d) a,
     twoTermRow n idx (N + 3 * q) (-d) (-d) (-a)]
  mnLocalRows Φ n ++ normZeroRows ++ eqRows ++ maxRows ++ linfRows

/-- Objective vector for `Inverse-Hexagon` under the $\ell_\infty$-norm. -/
def inverseHexLinfObjVec (Φ q : ℕ) : List ℤ :=
  List.replicate (triGridSize Φ + 3 * q) 0 ++ [1]

/-- Core polynomial-time $\ell_\infty$-norm solver for `Inverse-Hexagon`. -/
def solveInverseHexLinfCore (Φ : ℕ) (gTable : List ℚ)
    (HList : List (List (ℕ × ℕ))) : Option (List ℚ) :=
  (lpMinimize (triGridSize Φ + 3 * HList.length + 1)
    (inverseHexLinfSystem Φ gTable HList) (inverseHexLinfObjVec Φ HList.length)).map
    (List.take (triGridSize Φ))

/-- Binary-safe polynomial-time $\ell_\infty$-norm solver for `Inverse-Hexagon`. -/
def solveInverseHexLinf (Φ : ℕ) (gTable : List ℚ)
    (HList : List (List (ℕ × ℕ))) : Option (List ℚ) :=
  solveInverseHexLinfCore (min Φ gTable.length) gTable HList

/-! ### Part 2: Shared Base-Constraint Characterization for `Inverse-Hexagon` -/

private lemma sat_hexBase_iff {Φ n : ℕ} {HList : List (List (ℕ × ℕ))}
    (hHsub : ∀ i : Fin HList.length, listToHexFamily HList i ⊆ triangleGrid (Φ : ℤ))
    (hN : triGridSize Φ + 3 * HList.length ≤ n)
    (v : Fin n → ℝ) (f : ℤ × ℤ → ℝ) (d : Fin HList.length → ℝ) (p : Fin HList.length → ℝ × ℝ)
    (hf : ∀ k h : ℕ, (hk : k + h ≤ Φ) →
      f ((k : ℤ), (h : ℤ)) = v ⟨triIdx k h, by have := triIdx_lt_triGridSize hk; omega⟩)
    (hd : ∀ i : Fin HList.length, d i = v ⟨triGridSize Φ + i.1, by omega⟩)
    (hp1 : ∀ i : Fin HList.length, (p i).1 = v ⟨triGridSize Φ + HList.length + i.1, by omega⟩)
    (hp2 : ∀ i : Fin HList.length, (p i).2 = v ⟨triGridSize Φ + 2 * HList.length + i.1, by omega⟩) :
    (∀ c ∈ mnLocalRows Φ n ++
        [twoTermRow n 0 0 1 0 0, twoTermRow n 0 0 (-1) 0 0] ++
        ((List.range HList.length).flatMap fun i ↦
          (HList.getD i []).flatMap fun x ↦
            let x1 := min Φ x.1
            let x2 := min (Φ - x1) x.2
            [hexRow n (triIdx x1 x2) (triGridSize Φ + i) (triGridSize Φ + HList.length + i)
              (triGridSize Φ + 2 * HList.length + i) 1 (x1 : ℤ) (x2 : ℤ),
             hexRow n (triIdx x1 x2) (triGridSize Φ + i) (triGridSize Φ + HList.length + i)
              (triGridSize Φ + 2 * HList.length + i) (-1) (x1 : ℤ) (x2 : ℤ)]) ++
        ((List.range HList.length).flatMap fun i ↦
          (gridPairs Φ).map fun x ↦
            hexRow n (triIdx x.1 x.2) (triGridSize Φ + i) (triGridSize Φ + HList.length + i)
              (triGridSize Φ + 2 * HList.length + i) 1 (x.1 : ℤ) (x.2 : ℤ)),
      (∑ j : Fin n, (c.coeffs.getD j.1 0 : ℝ) * v j) ≤ (c.bound : ℝ)) ↔
    (SatisfiesLocalMNaturalIneq (Φ : ℤ) f ∧
      (∀ i : Fin HList.length, ∀ x ∈ listToHexFamily HList i, tiltedVal f (p i) x = d i) ∧
      (∀ i : Fin HList.length, ∀ x ∈ triangleGrid (Φ : ℤ), tiltedVal f (p i) x ≤ d i) ∧
      f (0, 0) = 0) := by
  let N := triGridSize Φ
  let q := HList.length
  have h00 : 0 + 0 ≤ Φ := by omega
  have hi0 : triIdx 0 0 < n := by have := triIdx_lt_triGridSize h00; omega
  have htri0 : triIdx 0 0 = 0 := by rw [triIdx_def]
  have hf0 : f (0, 0) = v ⟨0, by rw [← htri0]; exact hi0⟩ := by
    have h0' := hf 0 0 h00
    simpa [htri0] using h0'
  have hzero_iff :
      (∀ c ∈ [twoTermRow n 0 0 1 0 0, twoTermRow n 0 0 (-1) 0 0],
        (∑ j : Fin n, (c.coeffs.getD j.1 0 : ℝ) * v j) ≤ (c.bound : ℝ)) ↔ f (0, 0) = 0 := by
    have h0n : 0 < n := by rw [← htri0]; exact hi0
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have h1 := eval_twoTermRow_le_iff h0n h0n 1 0 0 v
    have h2 := eval_twoTermRow_le_iff h0n h0n (-1) 0 0 v
    have hb1 : (twoTermRow n 0 0 1 0 0).bound = 0 := by simp [twoTermRow_def]
    have hb2 : (twoTermRow n 0 0 (-1) 0 0).bound = 0 := by simp [twoTermRow_def]
    rw [hb1, hb2, h1, h2, hf0]
    norm_num
    refine ⟨fun ⟨ha, hb⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have heq_iff :
      (∀ c ∈ ((List.range q).flatMap fun i ↦
        (HList.getD i []).flatMap fun x ↦
          let x1 := min Φ x.1
          let x2 := min (Φ - x1) x.2
          [hexRow n (triIdx x1 x2) (N + i) (N + q + i) (N + 2 * q + i) 1 (x1 : ℤ) (x2 : ℤ),
           hexRow n (triIdx x1 x2) (N + i) (N + q + i) (N + 2 * q + i) (-1) (x1 : ℤ) (x2 : ℤ)]),
        (∑ j : Fin n, (c.coeffs.getD j.1 0 : ℝ) * v j) ≤ (c.bound : ℝ)) ↔
      (∀ i : Fin q, ∀ x ∈ listToHexFamily HList i, tiltedVal f (p i) x = d i) := by
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · intro hsat i x hx
      rw [mem_listToHexFamily_iff] at hx
      rcases hx with ⟨⟨x1, x2⟩, hxmem, rfl⟩
      have htri : ((x1 : ℤ), (x2 : ℤ)) ∈ triangleGrid (Φ : ℤ) :=
        hHsub i (mem_listToHexFamily_iff.mpr ⟨(x1, x2), hxmem, rfl⟩)
      rw [mem_triangleGrid_iff] at htri
      have hx12 : x1 + x2 ≤ Φ := by omega
      have hm1 : min Φ x1 = x1 := min_eq_right (by omega)
      have hm2 : min (Φ - x1) x2 = x2 := min_eq_right (by omega)
      have hF : triIdx x1 x2 < n := by have := triIdx_lt_triGridSize hx12; omega
      have hD : N + i.1 < n := by omega
      have hP1 : N + q + i.1 < n := by omega
      have hP2 : N + 2 * q + i.1 < n := by omega
      have hr1 := hsat _ ⟨i.1, i.2, ⟨(x1, x2), hxmem, List.mem_cons_self⟩⟩
      have hr2 := hsat _ ⟨i.1, i.2,
        ⟨(x1, x2), hxmem, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
      dsimp only at hr1 hr2
      rw [hm1] at hr1 hr2
      rw [hm2] at hr1 hr2
      rw [eval_hexRow_le_iff hF hD hP1 hP2] at hr1 hr2
      rw [← hf _ _ hx12, ← hd i, ← hp1 i, ← hp2 i] at hr1 hr2
      rw [tiltedVal_def, slopePair_def]
      norm_num at hr1 hr2
      push_cast
      linarith
    · intro hheq c ⟨i, hi, x, hxmem, hc⟩
      have htri : ((x.1 : ℤ), (x.2 : ℤ)) ∈ triangleGrid (Φ : ℤ) :=
        hHsub ⟨i, hi⟩ (mem_listToHexFamily_iff.mpr ⟨x, hxmem, rfl⟩)
      rw [mem_triangleGrid_iff] at htri
      have hx12 : x.1 + x.2 ≤ Φ := by omega
      have hm1 : min Φ x.1 = x.1 := min_eq_right (by omega)
      have hm2 : min (Φ - x.1) x.2 = x.2 := min_eq_right (by omega)
      have hF : triIdx x.1 x.2 < n := by have := triIdx_lt_triGridSize hx12; omega
      have hD : N + i < n := by omega
      have hP1 : N + q + i < n := by omega
      have hP2 : N + 2 * q + i < n := by omega
      have heqv := hheq ⟨i, hi⟩ ((x.1 : ℤ), (x.2 : ℤ))
        (mem_listToHexFamily_iff.mpr ⟨x, hxmem, rfl⟩)
      rw [tiltedVal_def, slopePair_def] at heqv
      rw [hm1] at hc
      rw [hm2] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [eval_hexRow_le_iff hF hD hP1 hP2]
        rw [← hf _ _ hx12, ← hd ⟨i, hi⟩, ← hp1 ⟨i, hi⟩, ← hp2 ⟨i, hi⟩]
        norm_num; push_cast at heqv; linarith
      · rw [eval_hexRow_le_iff hF hD hP1 hP2]
        rw [← hf _ _ hx12, ← hd ⟨i, hi⟩, ← hp1 ⟨i, hi⟩, ← hp2 ⟨i, hi⟩]
        norm_num; push_cast at heqv; linarith
  have hmax_iff :
      (∀ c ∈ ((List.range q).flatMap fun i ↦
        (gridPairs Φ).map fun x ↦
          hexRow n (triIdx x.1 x.2) (N + i) (N + q + i) (N + 2 * q + i) 1 (x.1 : ℤ) (x.2 : ℤ)),
        (∑ j : Fin n, (c.coeffs.getD j.1 0 : ℝ) * v j) ≤ (c.bound : ℝ)) ↔
      (∀ i : Fin q, ∀ x ∈ triangleGrid (Φ : ℤ), tiltedVal f (p i) x ≤ d i) := by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · intro hsat i ⟨a, b⟩ hxmem
      rw [mem_triangleGrid_iff] at hxmem
      have hkh : a.toNat + b.toNat ≤ Φ := by omega
      have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hxmem.1
      have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hxmem.2.1
      have hF : triIdx a.toNat b.toNat < n := by have := triIdx_lt_triGridSize hkh; omega
      have hD : N + i.1 < n := by omega
      have hP1 : N + q + i.1 < n := by omega
      have hP2 : N + 2 * q + i.1 < n := by omega
      have hr := hsat _ ⟨i.1, i.2, ⟨(a.toNat, b.toNat), mem_gridPairs_iff.mpr hkh, rfl⟩⟩
      rw [eval_hexRow_le_iff hF hD hP1 hP2, ← hf _ _ hkh, ← hd i, ← hp1 i, ← hp2 i] at hr
      rw [ha', hb'] at hr
      rw [tiltedVal_def, slopePair_def]
      simp only [Int.cast_one, one_mul] at hr
      dsimp only
      linarith
    · intro hmax c ⟨i, hi, x, hxp, hc⟩
      rw [← hc]
      have hkh : x.1 + x.2 ≤ Φ := mem_gridPairs_iff.mp hxp
      have hF : triIdx x.1 x.2 < n := by have := triIdx_lt_triGridSize hkh; omega
      have hD : N + i < n := by omega
      have hP1 : N + q + i < n := by omega
      have hP2 : N + 2 * q + i < n := by omega
      have hxmem : ((x.1 : ℤ), (x.2 : ℤ)) ∈ triangleGrid (Φ : ℤ) := by
        rw [mem_triangleGrid_iff]
        exact ⟨Int.natCast_nonneg x.1, Int.natCast_nonneg x.2, by dsimp only; exact_mod_cast hkh⟩
      have hm := hmax ⟨i, hi⟩ ((x.1 : ℤ), (x.2 : ℤ)) hxmem
      rw [tiltedVal_def, slopePair_def] at hm
      rw [eval_hexRow_le_iff hF hD hP1 hP2, ← hf _ _ hkh, ← hd ⟨i, hi⟩, ← hp1 ⟨i, hi⟩,
        ← hp2 ⟨i, hi⟩]
      simp only [Int.cast_one, one_mul]; dsimp only at hm; linarith
  simp only [List.mem_append]
  constructor
  · intro hsat
    refine ⟨(sat_mnLocalRows_iff (by omega) v f hf).mp fun c hc ↦ hsat c (.inl (.inl (.inl hc))),
      heq_iff.mp fun c hc ↦ hsat c (.inl (.inr hc)),
      hmax_iff.mp fun c hc ↦ hsat c (.inr hc),
      hzero_iff.mp fun c hc ↦ hsat c (.inl (.inl (.inr hc)))⟩
  · rintro ⟨hloc, heq, hmax, hz⟩ c hc
    rcases hc with ((hc | hc) | hc) | hc
    · exact (sat_mnLocalRows_iff (by omega) v f hf).mpr hloc c hc
    · exact hzero_iff.mpr hz c hc
    · exact heq_iff.mpr heq c hc
    · exact hmax_iff.mpr hmax c hc

/-! ### Part 3: Optimality Proofs for Theorem 4.2 (`Inverse-Hexagon`) -/

/-- **Theorem 4.2 ($\ell_1$-norm, Turing-machine polynomial-time optimality)**: for any $\Phi > 0$,
rational table `gTable` of length $|T_\Phi|$, and feasible hexagonalization `HList` of $T_\Phi$,
`solveInverseHexL1 Φ gTable HList` returns a rational table `fTable` of length $|T_\Phi|$ whose
decoded function `triTableFn Φ fTable` solves `Inverse-Hexagon` under the $\ell_1$-norm. -/
theorem solveInverseHexL1_spec {Φ : ℕ} (hΦ : 0 < Φ) {gTable : List ℚ}
    (hlen : gTable.length = triGridSize Φ) {HList : List (List (ℕ × ℕ))}
    (hH : IsFeasibleHexagonalization (Φ : ℤ) (listToHexFamily HList)) :
    ∃ fTable : List ℚ,
      solveInverseHexL1 Φ gTable HList = some fTable ∧
      fTable.length = triGridSize Φ ∧
      IsInverseHexagonOptimalL1 (Φ : ℤ) (listToHexFamily HList)
        (triTableFn Φ gTable) (triTableFn Φ fTable) := by
  have hmin : min Φ gTable.length = Φ := min_eq_left ((lt_triGridSize Φ).le.trans_eq hlen.symm)
  rw [solveInverseHexL1, hmin, solveInverseHexL1Core]
  let N := triGridSize Φ
  let q := HList.length
  let n := 2 * N + 3 * q
  let C := inverseHexL1System Φ gTable HList
  let obj := inverseHexL1ObjVec Φ q
  have hHsub : ∀ i : Fin q, listToHexFamily HList i ⊆ triangleGrid (Φ : ℤ) :=
    fun i ↦ (((isHexagonalization_def _ _).mp ((isFeasibleHexagonalization_def _ _).mp hH).1).1 i).1
  have hΦZ : (0 : ℤ) < (Φ : ℤ) := by exact_mod_cast hΦ
  have hfeas : ∃ v : Fin n → ℝ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
        fun i ↦ (LPFeasibility.rhs C i : ℝ) := by
    let v : Fin n → ℝ := fun j ↦
      if j.1 < N + 3 * q then 0 else |(gTable.getD (j.1 - (N + 3 * q)) 0 : ℝ)|
    refine ⟨v, (sat_system_iff_forall_mem n C v).mpr fun c hc ↦ ?_⟩
    simp only [C, inverseHexL1System, List.mem_append] at hc
    rcases hc with hc | hc
    · refine ((sat_hexBase_iff hHsub (by omega) v (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ (0, 0))
        (fun k h hk ↦ by
          have hlt : triIdx k h < N + 3 * q := by have := triIdx_lt_triGridSize hk; omega
          simp [v, hlt])
        (fun i ↦ by dsimp only [v, N, q]; split_ifs <;> [rfl; omega])
        (fun i ↦ by dsimp only [v, N, q]; split_ifs <;> [rfl; omega])
        (fun i ↦ by dsimp only [v, N, q]; split_ifs <;> [rfl; omega])).mpr ?_) c ?_
      · refine ⟨?_, fun _ _ _ ↦ by rw [tiltedVal_def, slopePair_def]; simp,
          fun _ _ _ ↦ by rw [tiltedVal_def, slopePair_def]; simp, rfl⟩
        rw [satisfiesLocalMNaturalIneq_def]
        intro k h hk hh hkh; norm_num
      · simpa only [List.mem_append] using hc
    · simp only [List.mem_flatMap] at hc
      rcases hc with ⟨⟨x1, x2⟩, hxp, hc⟩
      have hkh : x1 + x2 ≤ Φ := mem_gridPairs_iff.mp hxp
      have hi1 : triIdx x1 x2 < n := by have := triIdx_lt_triGridSize hkh; omega
      have hi2 : N + 3 * q + triIdx x1 x2 < n := by have := triIdx_lt_triGridSize hkh; omega
      have hlt1 : triIdx x1 x2 < N + 3 * q := by have := triIdx_lt_triGridSize hkh; omega
      have hv1 : v ⟨triIdx x1 x2, hi1⟩ = 0 := by simp [v, hlt1]
      have hv2 : v ⟨N + 3 * q + triIdx x1 x2, hi2⟩ = |(gTable.getD (triIdx x1 x2) 0 : ℝ)| := by
        simp [v]
      have hpair := (sat_norm_pair_iff (gTable.getD (triIdx x1 x2) 0)
        (v ⟨triIdx x1 x2, hi1⟩) (v ⟨N + 3 * q + triIdx x1 x2, hi2⟩)).mpr
        (by rw [hv1, hv2, zero_sub, abs_neg])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [twoTermRow_def, N, q, n] using
          (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mpr hpair.1
      · simpa only [twoTermRow_def, N, q, n] using
          (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mpr hpair.2
  have hobj_formula : ∀ w : Fin n → ℝ,
      (∑ j : Fin n, (obj.getD j.1 0 : ℝ) * w j) =
        ∑ idx : Fin N, w ⟨N + 3 * q + idx.1, by omega⟩ := fun w ↦ by
    have hn_eq : n = (N + 3 * q) + N := by omega
    have heq : (∑ j : Fin n, (obj.getD j.1 0 : ℝ) * w j) =
        ∑ j : Fin ((N + 3 * q) + N), (obj.getD j.1 0 : ℝ) * w ⟨j.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr hn_eq) _ _ fun _ ↦ rfl
    rw [heq, Fin.sum_univ_add]
    have h1 : (∑ j : Fin (N + 3 * q), (obj.getD (Fin.castAdd N j).1 0 : ℝ) *
        w ⟨(Fin.castAdd N j).1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j.1 < (List.replicate (N + 3 * q) (0 : ℤ)).length := by simp [j.2]
      have hget : obj.getD j.1 0 = 0 := by
        simp only [obj, inverseHexL1ObjVec]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj,
          List.getElem_replicate]
      change (obj.getD j.1 0 : ℝ) * w ⟨(Fin.castAdd N j).1, by omega⟩ = 0
      rw [hget]; simp
    have h2 : (∑ j : Fin N, (obj.getD (Fin.natAdd (N + 3 * q) j).1 0 : ℝ) *
        w ⟨(Fin.natAdd (N + 3 * q) j).1, by omega⟩) =
        ∑ idx : Fin N, w ⟨N + 3 * q + idx.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hge : (List.replicate (N + 3 * q) (0 : ℤ)).length ≤ N + 3 * q + j.1 := by simp
      have hlt : N + 3 * q + j.1 <
          (List.replicate (N + 3 * q) (0 : ℤ) ++ List.replicate N (1 : ℤ)).length := by
        simp
      have hget : obj.getD (N + 3 * q + j.1) 0 = 1 := by
        simp only [obj, inverseHexL1ObjVec]
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hge, List.getElem_replicate]
      change (obj.getD (N + 3 * q + j.1) 0 : ℝ) * w ⟨N + 3 * q + j.1, by omega⟩ =
        w ⟨N + 3 * q + j.1, by omega⟩
      rw [hget]; simp
    rw [h1, zero_add, h2]
  have hbdd : BddBelow ((fun v : Fin n → ℝ ↦
      ∑ j : Fin n, (obj.getD j.1 0 : ℝ) * v j) ''
      {v : Fin n → ℝ | (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
        fun i ↦ (LPFeasibility.rhs C i : ℝ)}) := by
    refine ⟨0, fun r ⟨v, hv, hr⟩ ↦ ?_⟩
    dsimp only at hr
    rw [← hr, hobj_formula v]
    rw [Set.mem_ofPred_eq, sat_system_iff_forall_mem] at hv
    refine Finset.sum_nonneg fun idx _ ↦ ?_
    rcases exists_gridPair_triIdx_eq idx with ⟨⟨x1, x2⟩, hxp, hidx⟩
    have hkh : x1 + x2 ≤ Φ := mem_gridPairs_iff.mp hxp
    have hi1 : triIdx x1 x2 < n := by have := triIdx_lt_triGridSize hkh; omega
    have hi2 : N + 3 * q + triIdx x1 x2 < n := by have := triIdx_lt_triGridSize hkh; omega
    have hr1 := hv _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x1, x2), hxp,
      List.mem_cons_self⟩))
    have hr2 := hv _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x1, x2), hxp,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hr1' : (((gTable.getD (triIdx x1 x2) 0).den : ℤ) : ℝ) * v ⟨triIdx x1 x2, hi1⟩ +
        ((-(gTable.getD (triIdx x1 x2) 0).den : ℤ) : ℝ) * v ⟨N + 3 * q + triIdx x1 x2, hi2⟩ ≤
          (((gTable.getD (triIdx x1 x2) 0).num : ℤ) : ℝ) := by
      have hr1s : (∑ j : Fin n, ((twoTermRow n (triIdx x1 x2) (N + 3 * q + triIdx x1 x2)
          ((gTable.getD (triIdx x1 x2) 0).den : ℤ) (-(gTable.getD (triIdx x1 x2) 0).den : ℤ)
          (gTable.getD (triIdx x1 x2) 0).num).coeffs.getD j.1 0 : ℝ) * v j) ≤
          (((gTable.getD (triIdx x1 x2) 0).num : ℤ) : ℝ) := by
        simpa only [twoTermRow_def, N, q, n] using hr1
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr1s
    have hr2' : (((-(gTable.getD (triIdx x1 x2) 0).den : ℤ) : ℝ) * v ⟨triIdx x1 x2, hi1⟩ +
        ((-(gTable.getD (triIdx x1 x2) 0).den : ℤ) : ℝ) * v ⟨N + 3 * q + triIdx x1 x2, hi2⟩ ≤
          ((-(gTable.getD (triIdx x1 x2) 0).num : ℤ) : ℝ)) := by
      have hr2s : (∑ j : Fin n, ((twoTermRow n (triIdx x1 x2) (N + 3 * q + triIdx x1 x2)
          (-(gTable.getD (triIdx x1 x2) 0).den : ℤ) (-(gTable.getD (triIdx x1 x2) 0).den : ℤ)
          (-(gTable.getD (triIdx x1 x2) 0).num)).coeffs.getD j.1 0 : ℝ) * v j) ≤
          ((-(gTable.getD (triIdx x1 x2) 0).num : ℤ) : ℝ) := by
        simpa only [twoTermRow_def, N, q, n] using hr2
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr2s
    have hle := (sat_norm_pair_iff (gTable.getD (triIdx x1 x2) 0)
      (v ⟨triIdx x1 x2, hi1⟩) (v ⟨N + 3 * q + triIdx x1 x2, hi2⟩)).mp ⟨hr1', hr2'⟩
    have hz := (abs_nonneg _).trans hle
    simpa [hidx] using hz
  obtain ⟨sol, hsol_eq, hsol_len, hsol_feas, hsol_opt⟩ := lpMinimize_spec n C obj hfeas hbdd
  refine ⟨sol.take N, by dsimp only [n, N, q, C, obj] at hsol_eq; rw [hsol_eq]; rfl,
    by rw [List.length_take, hsol_len]; exact min_eq_left (by omega), ?_⟩
  let v : Fin n → ℝ := fun j ↦ (sol.getD j.1 0 : ℝ)
  have hv_sat : ∀ c ∈ C, (∑ j : Fin n, (c.coeffs.getD j.1 0 : ℝ) * v j) ≤ (c.bound : ℝ) := by
    rw [← sat_system_iff_forall_mem]
    intro i
    have hi : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ
        (fun j : Fin n ↦ sol.getD j.1 0)) i ≤ (LPFeasibility.rhs C i : ℚ) := hsol_feas i
    have hq : (((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ
        (fun j : Fin n ↦ sol.getD j.1 0)) i : ℝ) ≤ (LPFeasibility.rhs C i : ℝ) := by
      exact_mod_cast hi
    simpa [LPFeasibility.matrix, LPFeasibility.rhs, Matrix.mulVec, dotProduct, v] using hq
  have hf_eq : ∀ k h : ℕ, (hk : k + h ≤ Φ) →
      triTableFn Φ (sol.take N) ((k : ℤ), (h : ℤ)) =
        v ⟨triIdx k h, by have := triIdx_lt_triGridSize hk; omega⟩ := by
    intro k h hk
    rw [triTableFn_nat Φ (sol.take N) hk]
    have hidx : triIdx k h < N := triIdx_lt_triGridSize hk
    have htake : triIdx k h < (sol.take N).length := by
      rw [List.length_take, hsol_len]; exact lt_min hidx (by omega)
    rw [List.getD_eq_getElem _ _ htake, List.getElem_take]
    simp only [v]
    rw [List.getD_eq_getElem _ _ (by rw [hsol_len]; omega)]
  let dSol : Fin q → ℝ := fun i ↦ v ⟨N + i.1, by omega⟩
  let pSol : Fin q → ℝ × ℝ := fun i ↦ (v ⟨N + q + i.1, by omega⟩, v ⟨N + 2 * q + i.1, by omega⟩)
  have hbase := (sat_hexBase_iff (HList := HList) hHsub (by omega) v (triTableFn Φ (sol.take N))
    dSol pSol hf_eq (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).mp fun c hc ↦
    hv_sat c (List.mem_append_left _ (by simpa only [List.mem_append] using hc))
  have hfeasSol : IsInverseHexagonFeasible (Φ : ℤ) (listToHexFamily HList)
      (triTableFn Φ (sol.take N)) :=
    (isInverseHexagonFeasible_iff_exists_dp hΦZ hH _).mpr ⟨dSol, pSol, hbase⟩
  rw [isInverseHexagonOptimalL1_def]
  refine ⟨hfeasSol, fun f' hf' ↦ ?_⟩
  have hnorm_le : l1Dist (Φ : ℤ) (triTableFn Φ (sol.take N)) (triTableFn Φ gTable) ≤
      ∑ j : Fin n, (obj.getD j.1 0 : ℝ) * v j := by
    rw [l1Dist_def, sum_triangleGrid_eq_sum_gridPairs, hobj_formula v,
      sum_fin_triGridSize_eq_sum_gridPairs]
    refine list_sum_map_le (gridPairs Φ) _ _ fun p hp ↦ ?_
    have hkh : p.1 + p.2 ≤ Φ := mem_gridPairs_iff.mp hp
    simp only [hkh, ↓reduceDIte]
    rw [hf_eq p.1 p.2 hkh, triTableFn_nat Φ gTable hkh]
    have hi1 : triIdx p.1 p.2 < n := by have := triIdx_lt_triGridSize hkh; omega
    have hi2 : N + 3 * q + triIdx p.1 p.2 < n := by have := triIdx_lt_triGridSize hkh; omega
    have hr1 := hv_sat _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp,
      List.mem_cons_self⟩))
    have hr2 := hv_sat _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hr1' : (((gTable.getD (triIdx p.1 p.2) 0).den : ℤ) : ℝ) * v ⟨triIdx p.1 p.2, hi1⟩ +
        ((-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ) : ℝ) * v ⟨N + 3 * q + triIdx p.1 p.2, hi2⟩ ≤
          (((gTable.getD (triIdx p.1 p.2) 0).num : ℤ) : ℝ) := by
      have hr1s : (∑ j : Fin n, ((twoTermRow n (triIdx p.1 p.2) (N + 3 * q + triIdx p.1 p.2)
          ((gTable.getD (triIdx p.1 p.2) 0).den : ℤ) (-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ)
          (gTable.getD (triIdx p.1 p.2) 0).num).coeffs.getD j.1 0 : ℝ) * v j) ≤
          (((gTable.getD (triIdx p.1 p.2) 0).num : ℤ) : ℝ) := by
        simpa only [twoTermRow_def, N, q, n] using hr1
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr1s
    have hr2' : (((-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ) : ℝ) * v ⟨triIdx p.1 p.2, hi1⟩ +
        ((-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ) : ℝ) * v ⟨N + 3 * q + triIdx p.1 p.2, hi2⟩ ≤
          ((-(gTable.getD (triIdx p.1 p.2) 0).num : ℤ) : ℝ)) := by
      have hr2s : (∑ j : Fin n, ((twoTermRow n (triIdx p.1 p.2) (N + 3 * q + triIdx p.1 p.2)
          (-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ) (-(gTable.getD (triIdx p.1 p.2) 0).den : ℤ)
          (-(gTable.getD (triIdx p.1 p.2) 0).num)).coeffs.getD j.1 0 : ℝ) * v j) ≤
          ((-(gTable.getD (triIdx p.1 p.2) 0).num : ℤ) : ℝ) := by
        simpa only [twoTermRow_def, N, q, n] using hr2
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr2s
    exact (sat_norm_pair_iff (gTable.getD (triIdx p.1 p.2) 0)
      (v ⟨triIdx p.1 p.2, hi1⟩) (v ⟨N + 3 * q + triIdx p.1 p.2, hi2⟩)).mp ⟨hr1', hr2'⟩
  obtain ⟨d', p', hbase'⟩ := (isInverseHexagonFeasible_iff_exists_dp hΦZ hH f').mp hf'
  let v' : Fin n → ℝ := fun j ↦
    if hj : j.1 < N then
      let kh := triCoord j.1
      f' ((kh.1 : ℤ), (kh.2 : ℤ))
    else if hq1 : j.1 < N + q then
      d' ⟨j.1 - N, by omega⟩
    else if hq2 : j.1 < N + 2 * q then
      (p' ⟨j.1 - (N + q), by omega⟩).1
    else if hq3 : j.1 < N + 3 * q then
      (p' ⟨j.1 - (N + 2 * q), by omega⟩).2
    else
      let kh := triCoord (j.1 - (N + 3 * q))
      |f' ((kh.1 : ℤ), (kh.2 : ℤ)) - (gTable.getD (j.1 - (N + 3 * q)) 0 : ℝ)|
  have hv'_f : ∀ k h : ℕ, (hk : k + h ≤ Φ) →
      f' ((k : ℤ), (h : ℤ)) = v' ⟨triIdx k h, by have := triIdx_lt_triGridSize hk; omega⟩ := by
    intro k h hk
    have hlt : triIdx k h < N := triIdx_lt_triGridSize hk
    simp [v', hlt, triCoord_triIdx]
  have hv'_d : ∀ i : Fin q, d' i = v' ⟨N + i.1, by omega⟩ := fun i ↦ by
    have h1 : ¬ (N + i.1 < N) := by omega
    have h2 : N + i.1 < N + q := by omega
    simp [v', h1, h2]
  have hv'_p1 : ∀ i : Fin q, (p' i).1 = v' ⟨N + q + i.1, by omega⟩ := fun i ↦ by
    have h1 : ¬ (N + q + i.1 < N) := by omega
    have h2 : ¬ (N + q + i.1 < N + q) := by omega
    have h3 : N + q + i.1 < N + 2 * q := by omega
    simp [v', h1, h2, h3]
  have hv'_p2 : ∀ i : Fin q, (p' i).2 = v' ⟨N + 2 * q + i.1, by omega⟩ := fun i ↦ by
    have h1 : ¬ (N + 2 * q + i.1 < N) := by omega
    have h2 : ¬ (N + 2 * q + i.1 < N + q) := by omega
    have h3 : ¬ (N + 2 * q + i.1 < N + 2 * q) := by omega
    have h4 : N + 2 * q + i.1 < N + 3 * q := by omega
    simp [v', h1, h2, h3, h4]
  have hv'_feas : (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ v' ≤
      fun i ↦ (LPFeasibility.rhs C i : ℝ) := by
    rw [sat_system_iff_forall_mem]
    intro c hc
    simp only [C, inverseHexL1System, List.mem_append] at hc
    rcases hc with hc | hc
    · exact (sat_hexBase_iff hHsub (by omega) v' f' d' p' hv'_f hv'_d hv'_p1 hv'_p2).mpr hbase' c
        (by simpa only [List.mem_append] using hc)
    · simp only [List.mem_flatMap] at hc
      rcases hc with ⟨⟨x1, x2⟩, hxp, hc⟩
      have hkh : x1 + x2 ≤ Φ := mem_gridPairs_iff.mp hxp
      have hi1 : triIdx x1 x2 < n := by have := triIdx_lt_triGridSize hkh; omega
      have hi2 : N + 3 * q + triIdx x1 x2 < n := by have := triIdx_lt_triGridSize hkh; omega
      have hlt1 : triIdx x1 x2 < N := triIdx_lt_triGridSize hkh
      have hv1 : v' ⟨triIdx x1 x2, hi1⟩ = f' ((x1 : ℤ), (x2 : ℤ)) := by
        simp [v', hlt1, triCoord_triIdx]
      have hv2 : v' ⟨N + 3 * q + triIdx x1 x2, hi2⟩ =
          |f' ((x1 : ℤ), (x2 : ℤ)) - (gTable.getD (triIdx x1 x2) 0 : ℝ)| := by
        have ha : ¬ (N + 3 * q + triIdx x1 x2 < N) := by omega
        have hb : ¬ (N + 3 * q + triIdx x1 x2 < N + q) := by omega
        have hc' : ¬ (N + 3 * q + triIdx x1 x2 < N + 2 * q) := by omega
        have hd : ¬ (N + 3 * q + triIdx x1 x2 < N + 3 * q) := by omega
        simp [v', ha, hb, hc', hd, triCoord_triIdx]
      have hpair := (sat_norm_pair_iff (gTable.getD (triIdx x1 x2) 0)
        (v' ⟨triIdx x1 x2, hi1⟩) (v' ⟨N + 3 * q + triIdx x1 x2, hi2⟩)).mpr (by rw [hv1, hv2])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [twoTermRow_def, N, q, n] using
          (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v').mpr hpair.1
      · simpa only [twoTermRow_def, N, q, n] using
          (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v').mpr hpair.2
  have hopt_le := hsol_opt v' hv'_feas
  have hobj'_eq : (∑ j : Fin n, (obj.getD j.1 0 : ℝ) * v' j) =
      l1Dist (Φ : ℤ) f' (triTableFn Φ gTable) := by
    rw [hobj_formula v', sum_fin_triGridSize_eq_sum_gridPairs, l1Dist_def,
      sum_triangleGrid_eq_sum_gridPairs]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    have hkh : p.1 + p.2 ≤ Φ := mem_gridPairs_iff.mp hp
    have ha : ¬ (N + 3 * q + triIdx p.1 p.2 < N) := by omega
    have hb : ¬ (N + 3 * q + triIdx p.1 p.2 < N + q) := by omega
    have hc' : ¬ (N + 3 * q + triIdx p.1 p.2 < N + 2 * q) := by omega
    have hd : ¬ (N + 3 * q + triIdx p.1 p.2 < N + 3 * q) := by omega
    simp [v', hkh, ha, hb, hc', hd, triCoord_triIdx, triTableFn_nat Φ gTable hkh]
  exact hnorm_le.trans (hopt_le.trans_eq hobj'_eq)

/-- **Theorem 4.2 ($\ell_\infty$-norm, Turing-machine polynomial-time optimality)**: for any
$\Phi > 0$, rational table `gTable` of length $|T_\Phi|$, and feasible hexagonalization `HList` of
$T_\Phi$, `solveInverseHexLinf Φ gTable HList` returns a rational table `fTable` of length
$|T_\Phi|$ whose decoded function `triTableFn Φ fTable` solves `Inverse-Hexagon` under the
$\ell_\infty$-norm. -/
theorem solveInverseHexLinf_spec {Φ : ℕ} (hΦ : 0 < Φ) {gTable : List ℚ}
    (hlen : gTable.length = triGridSize Φ) {HList : List (List (ℕ × ℕ))}
    (hH : IsFeasibleHexagonalization (Φ : ℤ) (listToHexFamily HList)) :
    ∃ fTable : List ℚ,
      solveInverseHexLinf Φ gTable HList = some fTable ∧
      fTable.length = triGridSize Φ ∧
      IsInverseHexagonOptimalLinf (Φ : ℤ) (listToHexFamily HList)
        (triTableFn Φ gTable) (triTableFn Φ fTable) := by
  have hmin : min Φ gTable.length = Φ := min_eq_left ((lt_triGridSize Φ).le.trans_eq hlen.symm)
  rw [solveInverseHexLinf, hmin, solveInverseHexLinfCore]
  let N := triGridSize Φ
  let q := HList.length
  let n := N + 3 * q + 1
  let C := inverseHexLinfSystem Φ gTable HList
  let obj := inverseHexLinfObjVec Φ q
  have hHsub : ∀ i : Fin q, listToHexFamily HList i ⊆ triangleGrid (Φ : ℤ) :=
    fun i ↦ (((isHexagonalization_def _ _).mp ((isFeasibleHexagonalization_def _ _).mp hH).1).1 i).1
  have hΦZ : (0 : ℤ) < (Φ : ℤ) := by exact_mod_cast hΦ
  have hfeas : ∃ v : Fin n → ℝ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
        fun i ↦ (LPFeasibility.rhs C i : ℝ) := by
    let t0 := linfDist (Φ : ℤ) (fun _ ↦ 0) (triTableFn Φ gTable)
    let v : Fin n → ℝ := fun j ↦ if j.1 < N + 3 * q then 0 else t0
    refine ⟨v, (sat_system_iff_forall_mem n C v).mpr fun c hc ↦ ?_⟩
    simp only [C, inverseHexLinfSystem, List.mem_append] at hc
    rcases hc with hc | hc
    · refine ((sat_hexBase_iff hHsub (by omega) v (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ (0, 0))
        (fun k h hk ↦ by
          have hlt : triIdx k h < N + 3 * q := by have := triIdx_lt_triGridSize hk; omega
          simp [v, hlt])
        (fun i ↦ by dsimp only [v, N, q]; split_ifs <;> [rfl; omega])
        (fun i ↦ by dsimp only [v, N, q]; split_ifs <;> [rfl; omega])
        (fun i ↦ by dsimp only [v, N, q]; split_ifs <;> [rfl; omega])).mpr ?_) c ?_
      · refine ⟨?_, fun _ _ _ ↦ by rw [tiltedVal_def, slopePair_def]; simp,
          fun _ _ _ ↦ by rw [tiltedVal_def, slopePair_def]; simp, rfl⟩
        rw [satisfiesLocalMNaturalIneq_def]
        intro k h hk hh hkh; norm_num
      · simpa only [List.mem_append] using hc
    · simp only [List.mem_flatMap] at hc
      rcases hc with ⟨⟨x1, x2⟩, hxp, hc⟩
      have hkh : x1 + x2 ≤ Φ := mem_gridPairs_iff.mp hxp
      have hi1 : triIdx x1 x2 < n := by have := triIdx_lt_triGridSize hkh; omega
      have hi2 : N + 3 * q < n := by omega
      have hlt1 : triIdx x1 x2 < N + 3 * q := by have := triIdx_lt_triGridSize hkh; omega
      have hv1 : v ⟨triIdx x1 x2, hi1⟩ = 0 := by simp [v, hlt1]
      have hv2 : v ⟨N + 3 * q, hi2⟩ = t0 := by simp [v]
      have hxmem : ((x1 : ℤ), (x2 : ℤ)) ∈ triangleGrid (Φ : ℤ) := by
        rw [mem_triangleGrid_iff]
        exact ⟨Int.natCast_nonneg x1, Int.natCast_nonneg x2, by dsimp only; exact_mod_cast hkh⟩
      have hle : |v ⟨triIdx x1 x2, hi1⟩ - (gTable.getD (triIdx x1 x2) 0 : ℝ)| ≤
          v ⟨N + 3 * q, hi2⟩ := by
        rw [hv1, hv2, ← triTableFn_nat Φ gTable hkh]
        exact abs_sub_le_linfDist (f := fun _ ↦ (0 : ℝ)) (g := triTableFn Φ gTable) hxmem
      have hpair := (sat_norm_pair_iff (gTable.getD (triIdx x1 x2) 0)
        (v ⟨triIdx x1 x2, hi1⟩) (v ⟨N + 3 * q, hi2⟩)).mpr hle
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [twoTermRow_def, N, q, n] using
          (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mpr hpair.1
      · simpa only [twoTermRow_def, N, q, n] using
          (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mpr hpair.2
  have hobj_formula : ∀ w : Fin n → ℝ,
      (∑ j : Fin n, (obj.getD j.1 0 : ℝ) * w j) = w ⟨N + 3 * q, by omega⟩ := fun w ↦ by
    have hn_eq : n = (N + 3 * q) + 1 := by omega
    have heq : (∑ j : Fin n, (obj.getD j.1 0 : ℝ) * w j) =
        ∑ j : Fin ((N + 3 * q) + 1), (obj.getD j.1 0 : ℝ) * w ⟨j.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr hn_eq) _ _ fun _ ↦ rfl
    rw [heq, Fin.sum_univ_castSucc]
    have h1 : (∑ j : Fin (N + 3 * q), (obj.getD j.castSucc.1 0 : ℝ) *
        w ⟨j.castSucc.1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j.1 < (List.replicate (N + 3 * q) (0 : ℤ)).length := by simp [j.2]
      have hget : obj.getD j.1 0 = 0 := by
        simp only [obj, inverseHexLinfObjVec]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj,
          List.getElem_replicate]
      change (obj.getD j.1 0 : ℝ) * w ⟨j.castSucc.1, by omega⟩ = 0
      rw [hget]; simp
    have hge : (List.replicate (N + 3 * q) (0 : ℤ)).length ≤ N + 3 * q := by simp
    have hlt : N + 3 * q < (List.replicate (N + 3 * q) (0 : ℤ) ++ [1]).length := by simp
    have hlast : obj.getD (Fin.last (N + 3 * q)).1 0 = 1 := by
      simp only [obj, inverseHexLinfObjVec, Fin.val_last]
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hge]
      simp
    rw [h1, zero_add, hlast, Int.cast_one, one_mul]
    rfl
  have hbdd : BddBelow ((fun v : Fin n → ℝ ↦
      ∑ j : Fin n, (obj.getD j.1 0 : ℝ) * v j) ''
      {v : Fin n → ℝ | (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
        fun i ↦ (LPFeasibility.rhs C i : ℝ)}) := by
    refine ⟨0, fun r ⟨v, hv, hr⟩ ↦ ?_⟩
    dsimp only at hr
    rw [← hr, hobj_formula v]
    rw [Set.mem_ofPred_eq, sat_system_iff_forall_mem] at hv
    have h00 : (0, 0) ∈ gridPairs Φ := mem_gridPairs_iff.mpr (by omega)
    have hi1 : triIdx 0 0 < n := by
      have := triIdx_lt_triGridSize (mem_gridPairs_iff.mp h00); omega
    have hi2 : N + 3 * q < n := by omega
    have hr1 := hv _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(0, 0), h00,
      List.mem_cons_self⟩))
    have hr2 := hv _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(0, 0), h00,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hr1' : (((gTable.getD (triIdx 0 0) 0).den : ℤ) : ℝ) * v ⟨triIdx 0 0, hi1⟩ +
        ((-(gTable.getD (triIdx 0 0) 0).den : ℤ) : ℝ) * v ⟨N + 3 * q, hi2⟩ ≤
          (((gTable.getD (triIdx 0 0) 0).num : ℤ) : ℝ) := by
      have hr1s : (∑ j : Fin n, ((twoTermRow n (triIdx 0 0) (N + 3 * q)
          ((gTable.getD (triIdx 0 0) 0).den : ℤ) (-(gTable.getD (triIdx 0 0) 0).den : ℤ)
          (gTable.getD (triIdx 0 0) 0).num).coeffs.getD j.1 0 : ℝ) * v j) ≤
          (((gTable.getD (triIdx 0 0) 0).num : ℤ) : ℝ) := by
        simpa only [twoTermRow_def, N, q, n] using hr1
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr1s
    have hr2' : (((-(gTable.getD (triIdx 0 0) 0).den : ℤ) : ℝ) * v ⟨triIdx 0 0, hi1⟩ +
        ((-(gTable.getD (triIdx 0 0) 0).den : ℤ) : ℝ) * v ⟨N + 3 * q, hi2⟩ ≤
          ((-(gTable.getD (triIdx 0 0) 0).num : ℤ) : ℝ)) := by
      have hr2s : (∑ j : Fin n, ((twoTermRow n (triIdx 0 0) (N + 3 * q)
          (-(gTable.getD (triIdx 0 0) 0).den : ℤ) (-(gTable.getD (triIdx 0 0) 0).den : ℤ)
          (-(gTable.getD (triIdx 0 0) 0).num)).coeffs.getD j.1 0 : ℝ) * v j) ≤
          ((-(gTable.getD (triIdx 0 0) 0).num : ℤ) : ℝ) := by
        simpa only [twoTermRow_def, N, q, n] using hr2
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr2s
    have hle := (sat_norm_pair_iff (gTable.getD (triIdx 0 0) 0)
      (v ⟨triIdx 0 0, hi1⟩) (v ⟨N + 3 * q, hi2⟩)).mp ⟨hr1', hr2'⟩
    exact (abs_nonneg _).trans hle
  obtain ⟨sol, hsol_eq, hsol_len, hsol_feas, hsol_opt⟩ := lpMinimize_spec n C obj hfeas hbdd
  refine ⟨sol.take N, by dsimp only [n, N, q, C, obj] at hsol_eq; rw [hsol_eq]; rfl,
    by rw [List.length_take, hsol_len]; exact min_eq_left (by omega), ?_⟩
  let v : Fin n → ℝ := fun j ↦ (sol.getD j.1 0 : ℝ)
  have hv_sat : ∀ c ∈ C, (∑ j : Fin n, (c.coeffs.getD j.1 0 : ℝ) * v j) ≤ (c.bound : ℝ) := by
    rw [← sat_system_iff_forall_mem]
    intro i
    have hi : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ
        (fun j : Fin n ↦ sol.getD j.1 0)) i ≤ (LPFeasibility.rhs C i : ℚ) := hsol_feas i
    have hq : (((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ
        (fun j : Fin n ↦ sol.getD j.1 0)) i : ℝ) ≤ (LPFeasibility.rhs C i : ℝ) := by
      exact_mod_cast hi
    simpa [LPFeasibility.matrix, LPFeasibility.rhs, Matrix.mulVec, dotProduct, v] using hq
  have hf_eq : ∀ k h : ℕ, (hk : k + h ≤ Φ) →
      triTableFn Φ (sol.take N) ((k : ℤ), (h : ℤ)) =
        v ⟨triIdx k h, by have := triIdx_lt_triGridSize hk; omega⟩ := by
    intro k h hk
    rw [triTableFn_nat Φ (sol.take N) hk]
    have hidx : triIdx k h < N := triIdx_lt_triGridSize hk
    have htake : triIdx k h < (sol.take N).length := by
      rw [List.length_take, hsol_len]; exact lt_min hidx (by omega)
    rw [List.getD_eq_getElem _ _ htake, List.getElem_take]
    simp only [v]
    rw [List.getD_eq_getElem _ _ (by rw [hsol_len]; omega)]
  let dSol : Fin q → ℝ := fun i ↦ v ⟨N + i.1, by omega⟩
  let pSol : Fin q → ℝ × ℝ := fun i ↦ (v ⟨N + q + i.1, by omega⟩, v ⟨N + 2 * q + i.1, by omega⟩)
  have hbase := (sat_hexBase_iff (HList := HList) hHsub (by omega) v (triTableFn Φ (sol.take N))
    dSol pSol hf_eq (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).mp fun c hc ↦
    hv_sat c (List.mem_append_left _ (by simpa only [List.mem_append] using hc))
  have hfeasSol : IsInverseHexagonFeasible (Φ : ℤ) (listToHexFamily HList)
      (triTableFn Φ (sol.take N)) :=
    (isInverseHexagonFeasible_iff_exists_dp hΦZ hH _).mpr ⟨dSol, pSol, hbase⟩
  rw [isInverseHexagonOptimalLinf_def]
  refine ⟨hfeasSol, fun f' hf' ↦ ?_⟩
  have hnorm_le : linfDist (Φ : ℤ) (triTableFn Φ (sol.take N)) (triTableFn Φ gTable) ≤
      ∑ j : Fin n, (obj.getD j.1 0 : ℝ) * v j := by
    rw [hobj_formula v, linfDist_le_iff (Int.natCast_nonneg Φ)]
    intro ⟨a, b⟩ hx
    rw [mem_triangleGrid_iff] at hx
    have hkh : a.toNat + b.toNat ≤ Φ := by omega
    have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hx.1
    have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hx.2.1
    rw [← ha', ← hb', hf_eq a.toNat b.toNat hkh, triTableFn_nat Φ gTable hkh]
    have hi1 : triIdx a.toNat b.toNat < n := by have := triIdx_lt_triGridSize hkh; omega
    have hi2 : N + 3 * q < n := by omega
    have hr1 := hv_sat _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(a.toNat, b.toNat), mem_gridPairs_iff.mpr hkh, List.mem_cons_self⟩))
    have hr2 := hv_sat _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(a.toNat, b.toNat), mem_gridPairs_iff.mpr hkh,
        List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hr1' : (((gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ) : ℝ) *
          v ⟨triIdx a.toNat b.toNat, hi1⟩ +
        ((-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ) : ℝ) * v ⟨N + 3 * q, hi2⟩ ≤
          (((gTable.getD (triIdx a.toNat b.toNat) 0).num : ℤ) : ℝ) := by
      have hr1s : (∑ j : Fin n, ((twoTermRow n (triIdx a.toNat b.toNat) (N + 3 * q)
          ((gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ)
          (-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ)
          (gTable.getD (triIdx a.toNat b.toNat) 0).num).coeffs.getD j.1 0 : ℝ) * v j) ≤
          (((gTable.getD (triIdx a.toNat b.toNat) 0).num : ℤ) : ℝ) := by
        simpa only [twoTermRow_def, N, q, n] using hr1
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr1s
    have hr2' : (((-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ) : ℝ) *
          v ⟨triIdx a.toNat b.toNat, hi1⟩ +
        ((-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ) : ℝ) * v ⟨N + 3 * q, hi2⟩ ≤
          ((-(gTable.getD (triIdx a.toNat b.toNat) 0).num : ℤ) : ℝ)) := by
      have hr2s : (∑ j : Fin n, ((twoTermRow n (triIdx a.toNat b.toNat) (N + 3 * q)
          (-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ)
          (-(gTable.getD (triIdx a.toNat b.toNat) 0).den : ℤ)
          (-(gTable.getD (triIdx a.toNat b.toNat) 0).num)).coeffs.getD j.1 0 : ℝ) * v j) ≤
          ((-(gTable.getD (triIdx a.toNat b.toNat) 0).num : ℤ) : ℝ) := by
        simpa only [twoTermRow_def, N, q, n] using hr2
      exact (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v).mp hr2s
    exact (sat_norm_pair_iff (gTable.getD (triIdx a.toNat b.toNat) 0)
      (v ⟨triIdx a.toNat b.toNat, hi1⟩) (v ⟨N + 3 * q, hi2⟩)).mp ⟨hr1', hr2'⟩
  obtain ⟨d', p', hbase'⟩ := (isInverseHexagonFeasible_iff_exists_dp hΦZ hH f').mp hf'
  let t' := linfDist (Φ : ℤ) f' (triTableFn Φ gTable)
  let v' : Fin n → ℝ := fun j ↦
    if hj : j.1 < N then
      let kh := triCoord j.1
      f' ((kh.1 : ℤ), (kh.2 : ℤ))
    else if hq1 : j.1 < N + q then
      d' ⟨j.1 - N, by omega⟩
    else if hq2 : j.1 < N + 2 * q then
      (p' ⟨j.1 - (N + q), by omega⟩).1
    else if hq3 : j.1 < N + 3 * q then
      (p' ⟨j.1 - (N + 2 * q), by omega⟩).2
    else t'
  have hv'_f : ∀ k h : ℕ, (hk : k + h ≤ Φ) →
      f' ((k : ℤ), (h : ℤ)) = v' ⟨triIdx k h, by have := triIdx_lt_triGridSize hk; omega⟩ := by
    intro k h hk
    have hlt : triIdx k h < N := triIdx_lt_triGridSize hk
    simp [v', hlt, triCoord_triIdx]
  have hv'_d : ∀ i : Fin q, d' i = v' ⟨N + i.1, by omega⟩ := fun i ↦ by
    have h1 : ¬ (N + i.1 < N) := by omega
    have h2 : N + i.1 < N + q := by omega
    simp [v', h1, h2]
  have hv'_p1 : ∀ i : Fin q, (p' i).1 = v' ⟨N + q + i.1, by omega⟩ := fun i ↦ by
    have h1 : ¬ (N + q + i.1 < N) := by omega
    have h2 : ¬ (N + q + i.1 < N + q) := by omega
    have h3 : N + q + i.1 < N + 2 * q := by omega
    simp [v', h1, h2, h3]
  have hv'_p2 : ∀ i : Fin q, (p' i).2 = v' ⟨N + 2 * q + i.1, by omega⟩ := fun i ↦ by
    have h1 : ¬ (N + 2 * q + i.1 < N) := by omega
    have h2 : ¬ (N + 2 * q + i.1 < N + q) := by omega
    have h3 : ¬ (N + 2 * q + i.1 < N + 2 * q) := by omega
    have h4 : N + 2 * q + i.1 < N + 3 * q := by omega
    simp [v', h1, h2, h3, h4]
  have hv'_feas : (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ v' ≤
      fun i ↦ (LPFeasibility.rhs C i : ℝ) := by
    rw [sat_system_iff_forall_mem]
    intro c hc
    simp only [C, inverseHexLinfSystem, List.mem_append] at hc
    rcases hc with hc | hc
    · exact (sat_hexBase_iff hHsub (by omega) v' f' d' p' hv'_f hv'_d hv'_p1 hv'_p2).mpr hbase' c
        (by simpa only [List.mem_append] using hc)
    · simp only [List.mem_flatMap] at hc
      rcases hc with ⟨⟨x1, x2⟩, hxp, hc⟩
      have hkh : x1 + x2 ≤ Φ := mem_gridPairs_iff.mp hxp
      have hi1 : triIdx x1 x2 < n := by have := triIdx_lt_triGridSize hkh; omega
      have hi2 : N + 3 * q < n := by omega
      have hlt1 : triIdx x1 x2 < N := triIdx_lt_triGridSize hkh
      have hv1 : v' ⟨triIdx x1 x2, hi1⟩ = f' ((x1 : ℤ), (x2 : ℤ)) := by
        simp [v', hlt1, triCoord_triIdx]
      have hv2 : v' ⟨N + 3 * q, hi2⟩ = t' := by
        have ha : ¬ (N + 3 * q < N) := by omega
        have hb : ¬ (N + 3 * q < N + q) := by omega
        have hc' : ¬ (N + 3 * q < N + 2 * q) := by omega
        simp [v', ha, hb, hc']
      have hxmem : ((x1 : ℤ), (x2 : ℤ)) ∈ triangleGrid (Φ : ℤ) := by
        rw [mem_triangleGrid_iff]
        exact ⟨Int.natCast_nonneg x1, Int.natCast_nonneg x2, by dsimp only; exact_mod_cast hkh⟩
      have hle : |v' ⟨triIdx x1 x2, hi1⟩ - (gTable.getD (triIdx x1 x2) 0 : ℝ)| ≤
          v' ⟨N + 3 * q, hi2⟩ := by
        rw [hv1, hv2, ← triTableFn_nat Φ gTable hkh]
        exact abs_sub_le_linfDist hxmem
      have hpair := (sat_norm_pair_iff (gTable.getD (triIdx x1 x2) 0)
        (v' ⟨triIdx x1 x2, hi1⟩) (v' ⟨N + 3 * q, hi2⟩)).mpr hle
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [twoTermRow_def, N, q, n] using
          (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v').mpr hpair.1
      · simpa only [twoTermRow_def, N, q, n] using
          (eval_twoTermRow_le_iff hi1 hi2 _ _ _ v').mpr hpair.2
  have hopt_le := hsol_opt v' hv'_feas
  have hobj'_eq : (∑ j : Fin n, (obj.getD j.1 0 : ℝ) * v' j) = t' := by
    rw [hobj_formula v']
    have ha : ¬ (N + 3 * q < N) := by omega
    have hb : ¬ (N + 3 * q < N + q) := by omega
    have hc' : ¬ (N + 3 * q < N + 2 * q) := by omega
    simp [v', ha, hb, hc']
  exact hnorm_le.trans (hopt_le.trans_eq hobj'_eq)

/-! ### Part 4: Polynomial-Time Certificates for Theorem 4.2 -/

attribute [local fun_prop] poly_triGridSize poly_triIdx poly_gridPairs poly_mnRow4
  poly_twoTermRow poly_hexRow poly_mnLocalRows poly_lpMinimize'

private lemma poly_hexEqRows {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {HList : α → List (List (ℕ × ℕ))}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hH : ComputableInPolyTime HList encIn (encList (encList (encPair encNat encNat)))) :
    ComputableInPolyTime (fun x ↦
      (List.range (HList x).length).flatMap fun i ↦
        ((HList x).getD i []).flatMap fun p ↦
          [hexRow (n x) (triIdx (min (m x) p.1) (min (m x - min (m x) p.1) p.2))
            (triGridSize (m x) + i) (triGridSize (m x) + (HList x).length + i)
            (triGridSize (m x) + 2 * (HList x).length + i) 1
            ((min (m x) p.1 : ℕ) : ℤ) ((min (m x - min (m x) p.1) p.2 : ℕ) : ℤ),
           hexRow (n x) (triIdx (min (m x) p.1) (min (m x - min (m x) p.1) p.2))
            (triGridSize (m x) + i) (triGridSize (m x) + (HList x).length + i)
            (triGridSize (m x) + 2 * (HList x).length + i) (-1)
            ((min (m x) p.1 : ℕ) : ℤ) ((min (m x - min (m x) p.1) p.2 : ℕ) : ℤ)])
      encIn Cslib.Complexity.LPFeasibility.encSystem := by
  have hinner : ComputableInPolyTime (fun z : (α × ℕ) × (ℕ × ℕ) ↦
      [hexRow (n z.1.1)
        (triIdx (min (m z.1.1) z.2.1) (min (m z.1.1 - min (m z.1.1) z.2.1) z.2.2))
        (triGridSize (m z.1.1) + z.1.2)
        (triGridSize (m z.1.1) + (HList z.1.1).length + z.1.2)
        (triGridSize (m z.1.1) + 2 * (HList z.1.1).length + z.1.2) 1
        ((min (m z.1.1) z.2.1 : ℕ) : ℤ)
        ((min (m z.1.1 - min (m z.1.1) z.2.1) z.2.2 : ℕ) : ℤ),
       hexRow (n z.1.1)
        (triIdx (min (m z.1.1) z.2.1) (min (m z.1.1 - min (m z.1.1) z.2.1) z.2.2))
        (triGridSize (m z.1.1) + z.1.2)
        (triGridSize (m z.1.1) + (HList z.1.1).length + z.1.2)
        (triGridSize (m z.1.1) + 2 * (HList z.1.1).length + z.1.2) (-1)
        ((min (m z.1.1) z.2.1 : ℕ) : ℤ)
        ((min (m z.1.1 - min (m z.1.1) z.2.1) z.2.2 : ℕ) : ℤ)])
      (encPair (encPair encIn encUnary) (encPair encNat encNat))
      Cslib.Complexity.LPFeasibility.encSystem := by
    have hx1 : ComputableInPolyTime (fun z : (α × ℕ) × (ℕ × ℕ) ↦ min (m z.1.1) z.2.1)
        (encPair (encPair encIn encUnary) (encPair encNat encNat)) encUnary :=
      binary_min_unary' (by fun_prop) (by fun_prop)
    have hx2 : ComputableInPolyTime
        (fun z : (α × ℕ) × (ℕ × ℕ) ↦ min (m z.1.1 - min (m z.1.1) z.2.1) z.2.2)
        (encPair (encPair encIn encUnary) (encPair encNat encNat)) encUnary :=
      binary_min_unary' (by fun_prop) (by fun_prop)
    have hr1 : ComputableInPolyTime (fun z : (α × ℕ) × (ℕ × ℕ) ↦
        hexRow (n z.1.1)
          (triIdx (min (m z.1.1) z.2.1) (min (m z.1.1 - min (m z.1.1) z.2.1) z.2.2))
          (triGridSize (m z.1.1) + z.1.2)
          (triGridSize (m z.1.1) + (HList z.1.1).length + z.1.2)
          (triGridSize (m z.1.1) + 2 * (HList z.1.1).length + z.1.2) 1
          ((min (m z.1.1) z.2.1 : ℕ) : ℤ)
          ((min (m z.1.1 - min (m z.1.1) z.2.1) z.2.2 : ℕ) : ℤ))
        (encPair (encPair encIn encUnary) (encPair encNat encNat)) encLinearInequality :=
      poly_hexRow (by fun_prop) (poly_triIdx hx1 hx2) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (intBin_natCast_unary.comp hx1) (intBin_natCast_unary.comp hx2)
    have hr2 : ComputableInPolyTime (fun z : (α × ℕ) × (ℕ × ℕ) ↦
        hexRow (n z.1.1)
          (triIdx (min (m z.1.1) z.2.1) (min (m z.1.1 - min (m z.1.1) z.2.1) z.2.2))
          (triGridSize (m z.1.1) + z.1.2)
          (triGridSize (m z.1.1) + (HList z.1.1).length + z.1.2)
          (triGridSize (m z.1.1) + 2 * (HList z.1.1).length + z.1.2) (-1)
          ((min (m z.1.1) z.2.1 : ℕ) : ℤ)
          ((min (m z.1.1 - min (m z.1.1) z.2.1) z.2.2 : ℕ) : ℤ))
        (encPair (encPair encIn encUnary) (encPair encNat encNat)) encLinearInequality :=
      poly_hexRow (by fun_prop) (poly_triIdx hx1 hx2) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (intBin_natCast_unary.comp hx1) (intBin_natCast_unary.comp hx2)
    fun_prop
  have hmid : ComputableInPolyTime (fun z : α × ℕ ↦
      ((HList z.1).getD z.2 []).flatMap fun p ↦
        [hexRow (n z.1) (triIdx (min (m z.1) p.1) (min (m z.1 - min (m z.1) p.1) p.2))
          (triGridSize (m z.1) + z.2) (triGridSize (m z.1) + (HList z.1).length + z.2)
          (triGridSize (m z.1) + 2 * (HList z.1).length + z.2) 1
          ((min (m z.1) p.1 : ℕ) : ℤ) ((min (m z.1 - min (m z.1) p.1) p.2 : ℕ) : ℤ),
         hexRow (n z.1) (triIdx (min (m z.1) p.1) (min (m z.1 - min (m z.1) p.1) p.2))
          (triGridSize (m z.1) + z.2) (triGridSize (m z.1) + (HList z.1).length + z.2)
          (triGridSize (m z.1) + 2 * (HList z.1).length + z.2) (-1)
          ((min (m z.1) p.1 : ℕ) : ℤ) ((min (m z.1 - min (m z.1) p.1) p.2 : ℕ) : ℤ)])
      (encPair encIn encUnary) Cslib.Complexity.LPFeasibility.encSystem :=
    flatMapWithInput (listGetDWithInput (by fun_prop) (by fun_prop) []) hinner
  exact flatMapWithInput (by fun_prop) hmid

private lemma poly_hexMaxRows {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {q : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun x ↦
      (List.range (q x)).flatMap fun i ↦
        (gridPairs (m x)).map fun p ↦
          hexRow (n x) (triIdx p.1 p.2) (triGridSize (m x) + i)
            (triGridSize (m x) + q x + i) (triGridSize (m x) + 2 * q x + i) 1
            (p.1 : ℤ) (p.2 : ℤ))
      encIn Cslib.Complexity.LPFeasibility.encSystem := by
  have hinner : ComputableInPolyTime (fun z : (α × ℕ) × (ℕ × ℕ) ↦
      hexRow (n z.1.1) (triIdx z.2.1 z.2.2) (triGridSize (m z.1.1) + z.1.2)
        (triGridSize (m z.1.1) + q z.1.1 + z.1.2)
        (triGridSize (m z.1.1) + 2 * q z.1.1 + z.1.2) 1 (z.2.1 : ℤ) (z.2.2 : ℤ))
      (encPair (encPair encIn encUnary) (encPair encUnary encUnary)) encLinearInequality := by
    fun_prop
  have hmid : ComputableInPolyTime (fun z : α × ℕ ↦
      (gridPairs (m z.1)).map fun p ↦
        hexRow (n z.1) (triIdx p.1 p.2) (triGridSize (m z.1) + z.2)
          (triGridSize (m z.1) + q z.1 + z.2) (triGridSize (m z.1) + 2 * q z.1 + z.2) 1
          (p.1 : ℤ) (p.2 : ℤ))
      (encPair encIn encUnary) Cslib.Complexity.LPFeasibility.encSystem :=
    mapWithInput (by fun_prop) hinner
  exact flatMapWithInput (by fun_prop) hmid

@[local fun_prop]
private lemma poly_inverseHexL1Core {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {gTable : α → List ℚ} {HList : α → List (List (ℕ × ℕ))}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hg : ComputableInPolyTime gTable encIn (encList encRat))
    (hH : ComputableInPolyTime HList encIn (encList (encList (encPair encNat encNat)))) :
    ComputableInPolyTime (fun x ↦ solveInverseHexL1Core (m x) (gTable x) (HList x)) encIn
      (encOption (encList encRat)) := by
  have hq : ComputableInPolyTime (fun x ↦ (HList x).length) encIn encUnary :=
    (length_list (encList (encPair encNat encNat))).comp hH
  have hn : ComputableInPolyTime (fun x ↦ 2 * triGridSize (m x) + 3 * (HList x).length)
      encIn encUnary := by fun_prop
  have hsys : ComputableInPolyTime (fun x ↦ inverseHexL1System (m x) (gTable x) (HList x)) encIn
      Cslib.Complexity.LPFeasibility.encSystem := by
    have heq : (fun x ↦ inverseHexL1System (m x) (gTable x) (HList x)) = fun x ↦
        mnLocalRows (m x) (2 * triGridSize (m x) + 3 * (HList x).length) ++
        [twoTermRow (2 * triGridSize (m x) + 3 * (HList x).length) 0 0 1 0 0,
         twoTermRow (2 * triGridSize (m x) + 3 * (HList x).length) 0 0 (-1) 0 0] ++
        ((List.range (HList x).length).flatMap fun i ↦
          ((HList x).getD i []).flatMap fun p ↦
            [hexRow (2 * triGridSize (m x) + 3 * (HList x).length)
              (triIdx (min (m x) p.1) (min (m x - min (m x) p.1) p.2))
              (triGridSize (m x) + i) (triGridSize (m x) + (HList x).length + i)
              (triGridSize (m x) + 2 * (HList x).length + i) 1
              ((min (m x) p.1 : ℕ) : ℤ) ((min (m x - min (m x) p.1) p.2 : ℕ) : ℤ),
             hexRow (2 * triGridSize (m x) + 3 * (HList x).length)
              (triIdx (min (m x) p.1) (min (m x - min (m x) p.1) p.2))
              (triGridSize (m x) + i) (triGridSize (m x) + (HList x).length + i)
              (triGridSize (m x) + 2 * (HList x).length + i) (-1)
              ((min (m x) p.1 : ℕ) : ℤ) ((min (m x - min (m x) p.1) p.2 : ℕ) : ℤ)]) ++
        ((List.range (HList x).length).flatMap fun i ↦
          (gridPairs (m x)).map fun p ↦
            hexRow (2 * triGridSize (m x) + 3 * (HList x).length) (triIdx p.1 p.2)
              (triGridSize (m x) + i) (triGridSize (m x) + (HList x).length + i)
              (triGridSize (m x) + 2 * (HList x).length + i) 1 (p.1 : ℤ) (p.2 : ℤ)) ++
        ((gridPairs (m x)).flatMap fun p ↦
          [twoTermRow (2 * triGridSize (m x) + 3 * (HList x).length) (triIdx p.1 p.2)
            (triGridSize (m x) + 3 * (HList x).length + triIdx p.1 p.2)
            (((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ)
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            ((gTable x).getD (triIdx p.1 p.2) 0).num,
           twoTermRow (2 * triGridSize (m x) + 3 * (HList x).length) (triIdx p.1 p.2)
            (triGridSize (m x) + 3 * (HList x).length + triIdx p.1 p.2)
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            (-((gTable x).getD (triIdx p.1 p.2) 0).num)]) := by
      funext x; rfl
    rw [heq]
    have hmn : ComputableInPolyTime
        (fun x ↦ mnLocalRows (m x) (2 * triGridSize (m x) + 3 * (HList x).length))
        encIn Cslib.Complexity.LPFeasibility.encSystem := poly_mnLocalRows hm hn
    have hnz : ComputableInPolyTime
        (fun x ↦ [twoTermRow (2 * triGridSize (m x) + 3 * (HList x).length) 0 0 1 0 0,
          twoTermRow (2 * triGridSize (m x) + 3 * (HList x).length) 0 0 (-1) 0 0])
        encIn Cslib.Complexity.LPFeasibility.encSystem := by fun_prop
    have heqr := poly_hexEqRows hm hn hH
    have hmaxr := poly_hexMaxRows hm hn hq
    have hl1r : ComputableInPolyTime (fun x ↦
        (gridPairs (m x)).flatMap fun p ↦
          [twoTermRow (2 * triGridSize (m x) + 3 * (HList x).length) (triIdx p.1 p.2)
            (triGridSize (m x) + 3 * (HList x).length + triIdx p.1 p.2)
            (((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ)
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            ((gTable x).getD (triIdx p.1 p.2) 0).num,
           twoTermRow (2 * triGridSize (m x) + 3 * (HList x).length) (triIdx p.1 p.2)
            (triGridSize (m x) + 3 * (HList x).length + triIdx p.1 p.2)
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            (-((gTable x).getD (triIdx p.1 p.2) 0).num)])
        encIn Cslib.Complexity.LPFeasibility.encSystem := by
      have hbody : ComputableInPolyTime (fun z : α × (ℕ × ℕ) ↦
          [twoTermRow (2 * triGridSize (m z.1) + 3 * (HList z.1).length) (triIdx z.2.1 z.2.2)
            (triGridSize (m z.1) + 3 * (HList z.1).length + triIdx z.2.1 z.2.2)
            (((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).den : ℤ)
            (-(((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).den : ℤ))
            ((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).num,
           twoTermRow (2 * triGridSize (m z.1) + 3 * (HList z.1).length) (triIdx z.2.1 z.2.2)
            (triGridSize (m z.1) + 3 * (HList z.1).length + triIdx z.2.1 z.2.2)
            (-(((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).den : ℤ))
            (-(((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).den : ℤ))
            (-((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).num)])
          (encPair encIn (encPair encUnary encUnary))
          Cslib.Complexity.LPFeasibility.encSystem := by fun_prop
      exact flatMapWithInput (by fun_prop) hbody
    have happ := listAppend encLinearInequality
    exact happ.comp ((happ.comp ((happ.comp ((happ.comp (hmn.prod hnz)).prod heqr)).prod
      hmaxr)).prod hl1r)
  unfold solveInverseHexL1Core inverseHexL1ObjVec
  fun_prop

@[local fun_prop]
private lemma poly_inverseHexLinfCore {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {gTable : α → List ℚ} {HList : α → List (List (ℕ × ℕ))}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hg : ComputableInPolyTime gTable encIn (encList encRat))
    (hH : ComputableInPolyTime HList encIn (encList (encList (encPair encNat encNat)))) :
    ComputableInPolyTime (fun x ↦ solveInverseHexLinfCore (m x) (gTable x) (HList x)) encIn
      (encOption (encList encRat)) := by
  have hq : ComputableInPolyTime (fun x ↦ (HList x).length) encIn encUnary :=
    (length_list (encList (encPair encNat encNat))).comp hH
  have hn : ComputableInPolyTime (fun x ↦ triGridSize (m x) + 3 * (HList x).length + 1)
      encIn encUnary := by fun_prop
  have hsys : ComputableInPolyTime (fun x ↦ inverseHexLinfSystem (m x) (gTable x) (HList x)) encIn
      Cslib.Complexity.LPFeasibility.encSystem := by
    have heq : (fun x ↦ inverseHexLinfSystem (m x) (gTable x) (HList x)) = fun x ↦
        mnLocalRows (m x) (triGridSize (m x) + 3 * (HList x).length + 1) ++
        [twoTermRow (triGridSize (m x) + 3 * (HList x).length + 1) 0 0 1 0 0,
         twoTermRow (triGridSize (m x) + 3 * (HList x).length + 1) 0 0 (-1) 0 0] ++
        ((List.range (HList x).length).flatMap fun i ↦
          ((HList x).getD i []).flatMap fun p ↦
            [hexRow (triGridSize (m x) + 3 * (HList x).length + 1)
              (triIdx (min (m x) p.1) (min (m x - min (m x) p.1) p.2))
              (triGridSize (m x) + i) (triGridSize (m x) + (HList x).length + i)
              (triGridSize (m x) + 2 * (HList x).length + i) 1
              ((min (m x) p.1 : ℕ) : ℤ) ((min (m x - min (m x) p.1) p.2 : ℕ) : ℤ),
             hexRow (triGridSize (m x) + 3 * (HList x).length + 1)
              (triIdx (min (m x) p.1) (min (m x - min (m x) p.1) p.2))
              (triGridSize (m x) + i) (triGridSize (m x) + (HList x).length + i)
              (triGridSize (m x) + 2 * (HList x).length + i) (-1)
              ((min (m x) p.1 : ℕ) : ℤ) ((min (m x - min (m x) p.1) p.2 : ℕ) : ℤ)]) ++
        ((List.range (HList x).length).flatMap fun i ↦
          (gridPairs (m x)).map fun p ↦
            hexRow (triGridSize (m x) + 3 * (HList x).length + 1) (triIdx p.1 p.2)
              (triGridSize (m x) + i) (triGridSize (m x) + (HList x).length + i)
              (triGridSize (m x) + 2 * (HList x).length + i) 1 (p.1 : ℤ) (p.2 : ℤ)) ++
        ((gridPairs (m x)).flatMap fun p ↦
          [twoTermRow (triGridSize (m x) + 3 * (HList x).length + 1) (triIdx p.1 p.2)
            (triGridSize (m x) + 3 * (HList x).length)
            (((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ)
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            ((gTable x).getD (triIdx p.1 p.2) 0).num,
           twoTermRow (triGridSize (m x) + 3 * (HList x).length + 1) (triIdx p.1 p.2)
            (triGridSize (m x) + 3 * (HList x).length)
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            (-((gTable x).getD (triIdx p.1 p.2) 0).num)]) := by
      funext x; rfl
    rw [heq]
    have hmn : ComputableInPolyTime
        (fun x ↦ mnLocalRows (m x) (triGridSize (m x) + 3 * (HList x).length + 1))
        encIn Cslib.Complexity.LPFeasibility.encSystem := poly_mnLocalRows hm hn
    have hnz : ComputableInPolyTime
        (fun x ↦ [twoTermRow (triGridSize (m x) + 3 * (HList x).length + 1) 0 0 1 0 0,
          twoTermRow (triGridSize (m x) + 3 * (HList x).length + 1) 0 0 (-1) 0 0])
        encIn Cslib.Complexity.LPFeasibility.encSystem := by fun_prop
    have heqr := poly_hexEqRows hm hn hH
    have hmaxr := poly_hexMaxRows hm hn hq
    have hlinfr : ComputableInPolyTime (fun x ↦
        (gridPairs (m x)).flatMap fun p ↦
          [twoTermRow (triGridSize (m x) + 3 * (HList x).length + 1) (triIdx p.1 p.2)
            (triGridSize (m x) + 3 * (HList x).length)
            (((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ)
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            ((gTable x).getD (triIdx p.1 p.2) 0).num,
           twoTermRow (triGridSize (m x) + 3 * (HList x).length + 1) (triIdx p.1 p.2)
            (triGridSize (m x) + 3 * (HList x).length)
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            (-(((gTable x).getD (triIdx p.1 p.2) 0).den : ℤ))
            (-((gTable x).getD (triIdx p.1 p.2) 0).num)])
        encIn Cslib.Complexity.LPFeasibility.encSystem := by
      have hbody : ComputableInPolyTime (fun z : α × (ℕ × ℕ) ↦
          [twoTermRow (triGridSize (m z.1) + 3 * (HList z.1).length + 1) (triIdx z.2.1 z.2.2)
            (triGridSize (m z.1) + 3 * (HList z.1).length)
            (((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).den : ℤ)
            (-(((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).den : ℤ))
            ((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).num,
           twoTermRow (triGridSize (m z.1) + 3 * (HList z.1).length + 1) (triIdx z.2.1 z.2.2)
            (triGridSize (m z.1) + 3 * (HList z.1).length)
            (-(((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).den : ℤ))
            (-(((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).den : ℤ))
            (-((gTable z.1).getD (triIdx z.2.1 z.2.2) 0).num)])
          (encPair encIn (encPair encUnary encUnary))
          Cslib.Complexity.LPFeasibility.encSystem := by fun_prop
      exact flatMapWithInput (by fun_prop) hbody
    have happ := listAppend encLinearInequality
    exact happ.comp ((happ.comp ((happ.comp ((happ.comp (hmn.prod hnz)).prod heqr)).prod
      hmaxr)).prod hlinfr)
  unfold solveInverseHexLinfCore inverseHexLinfObjVec
  fun_prop

/-- **Theorem 4.2 ($\ell_1$-norm, multi-tape polynomial-time certificate)**:
`solveInverseHexL1` is computable in polynomial time on multi-tape Turing machines under binary
encoding of `Φ`, `gTable`, and `HList`. -/
theorem computableInPolyTime_solveInverseHexL1_multiTape :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List ℚ × List (List (ℕ × ℕ)) ↦ solveInverseHexL1 p.1 p.2.1 p.2.2)
      (encPair encNat (encPair (encList encRat) (encList (encList (encPair encNat encNat)))))
      (encOption (encList encRat)) := by
  have heq : (fun p : ℕ × List ℚ × List (List (ℕ × ℕ)) ↦
      solveInverseHexL1 p.1 p.2.1 p.2.2) =
      fun p ↦ solveInverseHexL1Core (min p.2.1.length p.1) p.2.1 p.2.2 := by
    funext p; simp [solveInverseHexL1, min_comm]
  rw [heq]
  fun_prop

/-- **Theorem 4.2 ($\ell_1$-norm, multi-stack polynomial-time certificate)**:
`solveInverseHexL1` is computable in polynomial time under `Computability.ComputableInPolyTime`.
-/
theorem computableInPolyTime_solveInverseHexL1 :
    _root_.Computability.ComputableInPolyTime
      (encPair encNat (encPair (encList encRat) (encList (encList (encPair encNat encNat)))))
      (encOption (encList encRat))
      (fun p : ℕ × List ℚ × List (List (ℕ × ℕ)) ↦ solveInverseHexL1 p.1 p.2.1 p.2.2) :=
  PaperLib.Computability.computableInPolyTime_of_multiTape
    computableInPolyTime_solveInverseHexL1_multiTape

/-- **Theorem 4.2 ($\ell_\infty$-norm, multi-tape polynomial-time certificate)**:
`solveInverseHexLinf` is computable in polynomial time on multi-tape Turing machines under binary
encoding of `Φ`, `gTable`, and `HList`. -/
theorem computableInPolyTime_solveInverseHexLinf_multiTape :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List ℚ × List (List (ℕ × ℕ)) ↦ solveInverseHexLinf p.1 p.2.1 p.2.2)
      (encPair encNat (encPair (encList encRat) (encList (encList (encPair encNat encNat)))))
      (encOption (encList encRat)) := by
  have heq : (fun p : ℕ × List ℚ × List (List (ℕ × ℕ)) ↦
      solveInverseHexLinf p.1 p.2.1 p.2.2) =
      fun p ↦ solveInverseHexLinfCore (min p.2.1.length p.1) p.2.1 p.2.2 := by
    funext p; simp [solveInverseHexLinf, min_comm]
  rw [heq]
  fun_prop

/-- **Theorem 4.2 ($\ell_\infty$-norm, multi-stack polynomial-time certificate)**:
`solveInverseHexLinf` is computable in polynomial time under `Computability.ComputableInPolyTime`.
-/
theorem computableInPolyTime_solveInverseHexLinf :
    _root_.Computability.ComputableInPolyTime
      (encPair encNat (encPair (encList encRat) (encList (encList (encPair encNat encNat)))))
      (encOption (encList encRat))
      (fun p : ℕ × List ℚ × List (List (ℕ × ℕ)) ↦ solveInverseHexLinf p.1 p.2.1 p.2.2) :=
  PaperLib.Computability.computableInPolyTime_of_multiTape
    computableInPolyTime_solveInverseHexLinf_multiTape

end Papers.arxiv_2406_06152
