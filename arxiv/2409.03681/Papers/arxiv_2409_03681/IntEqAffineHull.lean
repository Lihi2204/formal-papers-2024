module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.IntAffineHullReduce
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Integer Linear System Solver

Combines `Cslib.LinearAlgebra.rationalElim`, `Cslib.LinearAlgebra.ratSolve`, and
`solveModSystemSafe` to solve arbitrary systems of integer linear equations `E *ᵥ z = f` over
`ℤ^d` in polynomial time (`solveIntEqSystem`), returning an exact parameterization
`{ z₀ + K *ᵥ w }` valid simultaneously over `ℤ`, `ℚ`, and `ℝ` with injective `K`.

## Main definitions

* `Papers.arxiv_2409_03681.ratListSum`, `Papers.arxiv_2409_03681.listRatDenomProd`
* `Papers.arxiv_2409_03681.IntEqSol`, `Papers.arxiv_2409_03681.solveIntEqSystem`

## Main results

* `Papers.arxiv_2409_03681.ratListSum_poly`, `Papers.arxiv_2409_03681.listRatDenomProd_poly`
* `Papers.arxiv_2409_03681.solveIntEqSystem_spec`,
  `Papers.arxiv_2409_03681.solveIntEqSystem_poly`
-/

public section

namespace Papers.arxiv_2409_03681

open Matrix Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra
open scoped BigOperators IntTable RatTable RationalElimResult LinearSystemInput LinearSolveResult

private lemma getD_map_range_iea {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma length_encNat_iea (n : ℕ) : (encNat n).length = n.size := by
  have h := length_encIntBin (n : ℤ)
  rw [encIntBin_natCast, List.length_cons, Int.natAbs_natCast] at h
  rw [encNat_apply]; omega

/-! ### Rational list sums and denominator products -/

section RatListHelpers

/-- Sum of a list of rationals computed left-to-right. -/
@[expose] def ratListSum (l : List ℚ) : ℚ :=
  l.foldl (· + ·) 0

/-- `ratListSum` equals `List.sum`. -/
theorem ratListSum_eq_sum (l : List ℚ) : ratListSum l = l.sum := by
  unfold ratListSum
  suffices ∀ (acc : ℚ), l.foldl (· + ·) acc = acc + l.sum by simpa using this 0
  induction l with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; simp [ih, add_assoc]

/-- Product of all denominators in a list of rationals (always positive). -/
@[expose] def listRatDenomProd (l : List ℚ) : ℕ :=
  l.foldl (fun acc q ↦ acc * q.den) 1

/-- `listRatDenomProd l` is always strictly positive. -/
theorem listRatDenomProd_pos (l : List ℚ) : 0 < listRatDenomProd l := by
  unfold listRatDenomProd
  suffices ∀ (acc : ℕ), 0 < acc → 0 < l.foldl (fun a q ↦ a * q.den) acc from this 1 Nat.one_pos
  induction l with
  | nil => intro acc h; exact h
  | cons q qs ih => intro acc h; exact ih _ (Nat.mul_pos h q.den_pos)

/-- Every member's denominator divides `listRatDenomProd l`. -/
theorem den_dvd_listRatDenomProd {l : List ℚ} {q : ℚ} (hq : q ∈ l) :
    q.den ∣ listRatDenomProd l := by
  unfold listRatDenomProd
  suffices ∀ (xs : List ℚ) (acc : ℕ), q ∈ xs → q.den ∣ xs.foldl (fun a r ↦ a * r.den) acc from
    this l 1 hq
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro acc hmem
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hdvd_acc : ∀ (ys : List ℚ) (a : ℕ), a ∣ ys.foldl (fun s r ↦ s * r.den) a := by
        intro ys
        induction ys with
        | nil => intro a; exact dvd_refl a
        | cons y ys' ihy => intro a; exact dvd_trans (dvd_mul_right a y.den) (ihy _)
      exact dvd_trans (dvd_mul_left q.den acc) (hdvd_acc tl (acc * q.den))
    · exact ih _ htl

private lemma rat_add_size_bounds (a b : ℚ) {S L : ℕ}
    (haN : a.num.natAbs.size ≤ S) (haD : a.den.size ≤ S)
    (hbN : b.num.natAbs.size ≤ L) (hbD : b.den.size ≤ L) :
    (a + b).num.natAbs.size ≤ S + L + 1 ∧ (a + b).den.size ≤ S + L := by
  have hpos : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  have hden_ne : ((a.den * b.den : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hden_le : (a + b).den ≤ a.den * b.den := by
    rw [Rat.add_def', Rat.mkRat_eq_divInt, Rat.den_divInt]
    simp only [hden_ne, ↓reduceIte, Int.natAbs_natCast]
    exact Nat.div_le_self (a.den * b.den) _
  have hnum_le : (a + b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
    rw [Rat.add_def', Rat.mkRat_eq_divInt, Rat.natAbs_num_divInt]
    simp only [hden_ne, ↓reduceIte]
    have h1 : (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs ≤
        a.num.natAbs * b.den + b.num.natAbs * a.den := by
      calc (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs
          ≤ (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs := Int.natAbs_add_le _ _
        _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by simp [Int.natAbs_mul]
    exact le_trans (Nat.div_le_self _ _) h1
  constructor
  · refine Nat.size_le.mpr ?_
    have h1 : a.num.natAbs < 2 ^ S := Nat.size_le.mp haN
    have h2 : b.den < 2 ^ L := Nat.size_le.mp hbD
    have h3 : b.num.natAbs < 2 ^ L := Nat.size_le.mp hbN
    have h4 : a.den < 2 ^ S := Nat.size_le.mp haD
    have hm1 : a.num.natAbs * b.den < 2 ^ (S + L) := by rw [pow_add]; exact Nat.mul_lt_mul'' h1 h2
    have hm2 : b.num.natAbs * a.den < 2 ^ (S + L) := by
      rw [pow_add, mul_comm (2 ^ S)]; exact Nat.mul_lt_mul'' h3 h4
    rw [pow_succ]; omega
  · refine Nat.size_le.mpr ?_
    have h2 : b.den < 2 ^ L := Nat.size_le.mp hbD
    have h4 : a.den < 2 ^ S := Nat.size_le.mp haD
    rw [pow_add]
    exact lt_of_le_of_lt hden_le (Nat.mul_lt_mul'' h4 h2)

/-- `ratListSum` is computable in polynomial time under `encList encRat` and `encRat`. -/
@[fun_prop]
theorem ratListSum_poly : ComputableInPolyTime ratListSum (encList encRat) encRat := by
  unfold ratListSum
  let inv : List ℚ → List ℚ → ℚ → Prop := fun l consumed acc ↦
    let L := (encList encRat l).length
    acc.num.natAbs.size ≤ consumed.length * (L + 1) + 1 ∧
      acc.den.size ≤ consumed.length * (L + 1) + 1
  have hspec := foldl_spec (encIn := encList encRat) (encA := encRat) (encL := encList encRat)
    (encB := encRat) id' (const (0 : ℚ)) rat_add inv
    (fun l ↦ by simp [inv])
    (fun l consumed acc q hpref ⟨hN, hD⟩ ↦ by
      have hqlen : (encRat q).length ≤ (encList encRat l).length :=
        length_le_encList_of_mem encRat (hpref.subset (by simp))
      have hqN : q.num.natAbs.size ≤ (encList encRat l).length := by
        have h1 := (length_le_encPair_left encIntBin encNat (q.num, q.den)).trans
          (by simpa only [encRat_apply] using hqlen)
        dsimp only at h1
        rw [length_encIntBin] at h1; omega
      have hqD : q.den.size ≤ (encList encRat l).length := by
        have h1 := (length_le_encPair_right encIntBin encNat (q.num, q.den)).trans
          (by simpa only [encRat_apply] using hqlen)
        simpa only [length_encNat_iea] using h1
      obtain ⟨hN', hD'⟩ := rat_add_size_bounds acc q hN hD hqN hqD
      simp only [inv, List.length_append, List.length_singleton]
      exact ⟨by nlinarith, by nlinarith⟩)
    (size := fun l ↦
      let L := (encList encRat l).length
      2 * (L * (L + 1) + 2) + 1 + (L * (L + 1) + 1))
    (by growth_poly)
    (fun l consumed acc hpref ⟨hN, hD⟩ ↦ by
      dsimp only
      set L := (encList encRat l).length
      have hclen : consumed.length ≤ L :=
        le_trans hpref.length_le (length_le_length_encList encRat l)
      have hN' : acc.num.natAbs.size ≤ L * (L + 1) + 1 := le_trans hN (by nlinarith)
      have hD' : acc.den.size ≤ L * (L + 1) + 1 := le_trans hD (by nlinarith)
      rw [encRat_apply, encRatData, length_encPair, length_encIntBin, length_encNat_iea]
      dsimp only; omega)
  exact hspec.1

/-- `listRatDenomProd` is computable in polynomial time under `encList encRat` and `encNat`. -/
@[fun_prop]
theorem listRatDenomProd_poly : ComputableInPolyTime listRatDenomProd (encList encRat) encNat := by
  unfold listRatDenomProd
  have hstep : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℚ ↦ p.1.2 * p.2.den)
      (encPair (encPair (encList encRat) encNat) encRat) encNat :=
    binary_mul' (fst (encPair (encList encRat) encNat) encRat).snd' (rat_den.comp (snd _ _))
  exact foldlWith_of_bounded_growth (encIn := encList encRat) (encP := encList encRat)
    (encA := encRat) (encL := encList encRat) (encB := encNat)
    id' id' (const 1) hstep (growth := fun l ↦ (encList encRat l).length) .self
    fun l acc q hq ↦ by
      have hqlen : (encRat q).length ≤ (encList encRat l).length :=
        length_le_encList_of_mem encRat hq
      have hqD : q.den.size ≤ (encList encRat l).length := by
        have h1 := (length_le_encPair_right encIntBin encNat (q.num, q.den)).trans
          (by simpa only [encRat_apply] using hqlen)
        simpa only [length_encNat_iea] using h1
      have hmul : (acc * q.den).size ≤ acc.size + q.den.size := Nat.size_mul_le acc q.den
      simp only [length_encNat_iea]; omega

end RatListHelpers

/-! ### Exact integer linear system solver `solveIntEqSystem` -/

section SolveIntEqSystem

/-- Parameterized integer solution set `{ z₀ + K *ᵥ w : w ∈ ℤ^dim }` of `E *ᵥ z = f`. -/
structure IntEqSol where
  /-- Dimension `d'` of the solution affine sublattice (`d' ≤ E.numCols`). -/
  dim : ℕ
  /-- Particular integer solution `z₀ ∈ ℤ^d`. -/
  origin : List ℤ
  /-- Full-column-rank integer basis matrix `K ∈ ℤ^{d × d'}` stored row-major. -/
  basis : List (List ℤ)
  deriving DecidableEq, Repr

namespace IntEqSol

/-- Canonical binary encoding of `IntEqSol` with unary dimension `dim`. -/
enc_structure enc : IntEqSol where
  dim : encUnary,
  origin : (encList encIntBin),
  basis : (encList (encList encIntBin))

end IntEqSol

open scoped IntEqSol

/-- Cast an `IntTable` entrywise to a `RatTable`. -/
abbrev intTableToRatTable (E : IntTable) : RatTable :=
  ⟨E.numRows, E.numCols, E.rows.map (List.map fun z : ℤ ↦ (z : ℚ))⟩

/-- Exact polynomial-time solver for integer linear systems `E *ᵥ z = f` over `ℤ^d`.
Returns `some ⟨d', z₀, K⟩` parametrizing all integer (and real) solutions as `z₀ + K *ᵥ w` with
injective `K`, or `none` iff no integer solution exists. -/
@[expose] def solveIntEqSystem (E : IntTable) (f : List ℤ) : Option IntEqSol :=
  let M := intTableToRatTable E
  let fQ := f.map fun z : ℤ ↦ (z : ℚ)
  Option.elim (ratSolve ⟨M, fQ⟩).solution none fun zRat ↦
    let eRes := rationalElim M
    let d := E.numCols
    let k := eRes.kernelBasis.length
    let np := eRes.nonPivotCols
    let vs := eRes.kernelBasis
    let Δ := listRatDenomProd (zRat :: vs).flatten
    let Δ2 := Δ * Δ
    let p0 : List ℤ := (List.range d).map fun i ↦
      let q := zRat.getD i 0
      q.num * ((Δ / q.den : ℕ) : ℤ)
    let u : List (List ℤ) := (List.range k).map fun t ↦
      (List.range d).map fun i ↦
        let q := (vs.getD t []).getD i 0
        q.num * ((Δ / q.den : ℕ) : ℤ)
    let p : List ℤ := (List.range d).map fun i ↦
      (Δ : ℤ) * p0.getD i 0 -
        ((List.range k).map fun t ↦ p0.getD (np.getD t 0) 0 * (u.getD t []).getD i 0).sum
    let u2 : List (List ℤ) := (List.range k).map fun t ↦
      (List.range d).map fun i ↦ (Δ : ℤ) * (u.getD t []).getD i 0
    let eqs : List (List ℤ × ℤ) := (List.range d).map fun i ↦
      ((List.range k).map fun t ↦ (u2.getD t []).getD i 0, -(p.getD i 0))
    Option.elim (solveModSystemSafe Δ2 k eqs) none fun wg ↦
      let z0 : List ℤ := (List.range d).map fun i ↦
        Int.ediv (p.getD i 0 +
          ((List.range k).map fun t ↦ (u2.getD t []).getD i 0 * (wg.1.getD t 0 : ℤ)).sum) (Δ2 : ℤ)
      let K : List (List ℤ) := (List.range d).map fun i ↦
        (List.range k).map fun j ↦
          Int.ediv (((List.range k).map fun t ↦
            (u2.getD t []).getD i 0 * (wg.2.getD t []).getD j 0).sum) (Δ2 : ℤ)
      some ⟨k, z0, K⟩

/-- Casting an `IntTable` entrywise to a `RatTable` agrees with `Matrix.map Int.cast`. -/
theorem intTableToRatTable_toMatrix (E : IntTable) :
    (intTableToRatTable E).toMatrix = E.toMatrix.map (Int.cast : ℤ → ℚ) := by
  ext i j
  change (intTableToRatTable E).entry i.val j.val = (E.entry i.val j.val : ℚ)
  simp only [intTableToRatTable, Cslib.RowTable.entry]
  by_cases hi : i.val < E.rows.length
  · have hrow : (E.rows.map (List.map (Int.cast : ℤ → ℚ))).getD i.val [] =
        (E.rows.getD i.val []).map (Int.cast : ℤ → ℚ) := by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
    rw [hrow]
    by_cases hj : j.val < (E.rows.getD i.val []).length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj]
    · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega),
        List.getD_eq_default _ _ (by omega)]; simp
  · have h1 : (E.rows.map (List.map (Int.cast : ℤ → ℚ))).getD i.val [] = [] :=
      List.getD_eq_default _ _ (by simp; omega)
    have h2 : E.rows.getD i.val [] = [] := List.getD_eq_default _ _ (by omega)
    rw [h1, h2]; simp

private lemma rat_mul_denom_div {q : ℚ} {Δ : ℕ} (hdvd : q.den ∣ Δ) :
    ((q.num * ((Δ / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (Δ : ℚ) * q := by
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden0, mul_div_left_comm, Rat.num_div_den]

private lemma rationalElim_kernelBasis_nonPivot (M : RatTable) :
    let eRes := rationalElim M
    eRes.nonPivotCols.Nodup ∧
    eRes.kernelBasis.length = eRes.nonPivotCols.length ∧
    (∀ s : Fin eRes.nonPivotCols.length, eRes.nonPivotCols[s.val] < M.numCols) ∧
    (∀ s t : Fin eRes.kernelBasis.length,
      (eRes.kernelBasis.getD t.val []).getD (eRes.nonPivotCols.getD s.val 0) 0 =
        if s = t then 1 else 0) := by
  intro eRes
  set st := bareissElim (clearDenoms M)
  have hinv := bareissElim_inv (clearDenoms_wellFormed M)
  have hnp_nodup : eRes.nonPivotCols.Nodup := List.nodup_range.filter _
  have hlen : eRes.kernelBasis.length = eRes.nonPivotCols.length := List.length_map _
  have hlt : ∀ s : Fin eRes.nonPivotCols.length, eRes.nonPivotCols[s.val] < M.numCols := by
    intro s
    have hmem : eRes.nonPivotCols[s.val] ∈ computeNonPivotCols M.numCols st.pivotCols :=
      List.getElem_mem s.isLt
    simp only [computeNonPivotCols, List.mem_filter, List.mem_range] at hmem
    exact hmem.1
  refine ⟨hnp_nodup, hlen, hlt, fun s t ↦ ?_⟩
  have hs_lt : s.val < eRes.nonPivotCols.length := hlen ▸ s.isLt
  have ht_lt : t.val < eRes.nonPivotCols.length := hlen ▸ t.isLt
  set cs := eRes.nonPivotCols[s.val]
  set ct := eRes.nonPivotCols[t.val]
  have hget_s : eRes.nonPivotCols.getD s.val 0 = cs := List.getD_eq_getElem _ _ hs_lt
  have hget_t : eRes.kernelBasis.getD t.val [] = buildKernelVec st ct := by
    rw [List.getD_eq_getElem _ _ t.isLt]
    exact List.getElem_map _
  rw [hget_s, hget_t]
  unfold buildKernelVec
  have hcs_lt : cs < st.table.numCols := by
    have h1 : cs < M.numCols := hlt ⟨s.val, hs_lt⟩
    have h2 : st.table.numCols = M.numCols := hinv.dims.2
    omega
  rw [getD_map_range_iea _ _ _ 0 hcs_lt]
  have hcs_not_piv : cs ∉ st.pivotCols := by
    have hmem : cs ∈ computeNonPivotCols M.numCols st.pivotCols := List.getElem_mem hs_lt
    simp only [computeNonPivotCols, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hmem
    intro h
    have hct : st.pivotCols.contains cs = true :=
      List.contains_iff_exists_mem_beq.mpr ⟨cs, h, beq_self_eq_true cs⟩
    rw [hct] at hmem
    cases hmem.2
  have hfind : (st.pivotRows.zip st.pivotCols).find? (fun pc ↦ pc.2 == cs) = none := by
    rw [List.find?_eq_none]
    intro pc hpc
    have h2 : pc.2 ∈ st.pivotCols := (List.of_mem_zip hpc).2
    simp only [beq_iff_eq]
    intro heq
    exact hcs_not_piv (heq ▸ h2)
  rw [hfind]
  dsimp only
  by_cases hst : s = t
  · subst hst; simp [cs, ct]
  · have hne : cs ≠ ct := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnp_nodup).mp heq
      exact hst (Fin.ext this)
    simp [hst, hne]

private lemma upperTri_pos_inv_field {F : Type*} [Field F] [CharZero F]
    {k : ℕ} {G : Matrix (Fin k) (Fin k) ℤ}
    (htri : ∀ i j : Fin k, i.val > j.val → G i j = 0)
    (hpos : ∀ i : Fin k, 0 < G i i) :
    (∀ w : Fin k → F, G.map (Int.cast : ℤ → F) *ᵥ w = 0 → w = 0) ∧
    (∀ b : Fin k → F, ∃ w : Fin k → F, G.map (Int.cast : ℤ → F) *ᵥ w = b) := by
  have hinj : ∀ w : Fin k → F, G.map (Int.cast : ℤ → F) *ᵥ w = 0 → w = 0 := by
    intro w hw
    suffices ∀ d : ℕ, ∀ s : Fin k, k - s.val ≤ d → w s = 0 from funext fun s ↦ this k s (by omega)
    intro d
    induction d with
    | zero => intro s hs; omega
    | succ d ih =>
      intro s hs
      have hrow := congrFun hw s
      have hsum : (G.map (Int.cast : ℤ → F) *ᵥ w) s = (G s s : F) * w s := by
        simp only [mulVec, dotProduct, Matrix.map_apply]
        rw [Finset.sum_eq_single s]
        · intro j _ hjs
          by_cases hsj : s.val > j.val
          · rw [htri s j hsj]; simp
          · have hlt : s.val < j.val := by
              have : j.val ≠ s.val := fun h ↦ hjs (Fin.ext h); omega
            rw [ih j (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [hsum] at hrow
      have hne : (G s s : F) ≠ 0 := by exact_mod_cast (hpos s).ne'
      exact (mul_eq_zero.mp hrow).resolve_left hne
  refine ⟨hinj, fun b ↦ ?_⟩
  have hker : LinearMap.ker (G.map (Int.cast : ℤ → F)).mulVecLin = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun w hw ↦ hinj w hw
  have hsurj : Function.Surjective (G.map (Int.cast : ℤ → F)).mulVecLin :=
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
  exact hsurj b

/-- Exact soundness, completeness, and `ℤ`/`ℚ`/`ℝ` bijectivity of `solveIntEqSystem`. -/
theorem solveIntEqSystem_spec (E : IntTable) (f : List ℤ) :
    let fZ : Fin E.numRows → ℤ := fun i ↦ f.getD i.val 0
    let fQ : Fin E.numRows → ℚ := fun i ↦ (f.getD i.val 0 : ℚ)
    let fR : Fin E.numRows → ℝ := fun i ↦ (f.getD i.val 0 : ℝ)
    (∀ sol, solveIntEqSystem E f = some sol →
      sol.dim ≤ E.numCols ∧
      sol.origin.length = E.numCols ∧
      sol.basis.length = E.numCols ∧ (∀ r ∈ sol.basis, r.length = sol.dim) ∧
      let K := listToIntMat E.numCols sol.dim sol.basis
      let z0Z := listToIntVec E.numCols sol.origin
      let z0Q : Fin E.numCols → ℚ := fun i ↦ (sol.origin.getD i.val 0 : ℚ)
      let z0R : Fin E.numCols → ℝ := fun i ↦ (sol.origin.getD i.val 0 : ℝ)
      (∀ w : Fin sol.dim → ℝ, K.map (Int.cast : ℤ → ℝ) *ᵥ w = 0 → w = 0) ∧
      (∀ z : Fin E.numCols → ℤ,
        E.toMatrix *ᵥ z = fZ ↔ ∃ w : Fin sol.dim → ℤ, z = z0Z + K *ᵥ w) ∧
      (∀ x : Fin E.numCols → ℚ,
        E.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x = fQ ↔
        ∃ w : Fin sol.dim → ℚ, x = z0Q + K.map (Int.cast : ℤ → ℚ) *ᵥ w) ∧
      (∀ x : Fin E.numCols → ℝ,
        E.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x = fR ↔
        ∃ w : Fin sol.dim → ℝ, x = z0R + K.map (Int.cast : ℤ → ℝ) *ᵥ w)) ∧
    (solveIntEqSystem E f = none ↔ ¬ ∃ z : Fin E.numCols → ℤ, E.toMatrix *ᵥ z = fZ) := by
  intro fZ fQVec fR
  let M : RatTable := intTableToRatTable E
  set fQ := f.map fun z : ℤ ↦ (z : ℚ)
  have hM_eq : M.toMatrix = E.toMatrix.map (Int.cast : ℤ → ℚ) := intTableToRatTable_toMatrix E
  have hfQ_get : ∀ i : Fin E.numRows, fQ.getD i.val 0 = (fZ i : ℚ) := by
    intro i
    dsimp only [fQ, fZ]
    by_cases hi : i.val < f.length
    · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]; simp
  have hrat := ratSolve_spec ⟨M, fQ⟩
  rcases hsol_rat : (ratSolve ⟨M, fQ⟩).solution with _ | zRat
  · have hnoQ : ¬ ∃ x : Fin E.numCols → ℚ, M.toMatrix *ᵥ x = fun i ↦ fQ.getD i.val 0 :=
      hrat.2.mp hsol_rat
    have hnone_eq : solveIntEqSystem E f = none := by simp [solveIntEqSystem, M, fQ, hsol_rat]
    rw [hnone_eq]
    refine ⟨fun _ h ↦ (by cases h), by
      simp only [true_iff]
      rintro ⟨z, hz⟩
      apply hnoQ
      refine ⟨fun j ↦ (z j : ℚ), ?_⟩
      funext i
      rw [hM_eq, hfQ_get i]
      have hi := congrFun hz i
      simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢
      exact_mod_cast hi⟩
  · obtain ⟨hzRat_len, hzRat_eq⟩ := hrat.1 zRat hsol_rat
    set eRes := rationalElim M
    let d := E.numCols
    set k := eRes.kernelBasis.length
    set np := eRes.nonPivotCols
    set vs := eRes.kernelBasis
    obtain ⟨hnp_nodup, hker_len_np, hnp_lt, hvs_np⟩ := rationalElim_kernelBasis_nonPivot M
    have hspec_elim := rationalElim_spec M
    have hk_le : k ≤ d := by
      have h1 : k = M.numCols - eRes.rank := hspec_elim.2.2.2.2.2.2.2.2.2.2.1
      change k ≤ E.numCols; dsimp only [M, intTableToRatTable] at h1; omega
    set Δ := listRatDenomProd (zRat :: vs).flatten
    have hΔ_pos : 0 < Δ := listRatDenomProd_pos _
    set Δ2 := Δ * Δ
    have hΔ2_pos : 0 < Δ2 := Nat.mul_pos hΔ_pos hΔ_pos
    have hΔ2_neZ : (Δ2 : ℤ) ≠ 0 := by exact_mod_cast hΔ2_pos.ne'
    have hΔ2_neQ : (Δ2 : ℚ) ≠ 0 := by exact_mod_cast hΔ2_pos.ne'
    let vVec : Fin k → Fin d → ℚ := fun t i ↦ (vs.getD t.val []).getD i.val 0
    have hvVec_ker : ∀ t : Fin k, M.toMatrix *ᵥ vVec t = 0 := by
      intro t
      have hmem : (fun j : Fin M.numCols ↦ vs[t.val].getD j.val 0) ∈
          LinearMap.ker M.toMatrix.mulVecLin := by
        rw [← hspec_elim.2.2.2.2.2.2.2.2.2.2.2.2]
        exact Submodule.subset_span ⟨t, rfl⟩
      have heq : vVec t = fun j : Fin M.numCols ↦ vs[t.val].getD j.val 0 := by
        funext j; dsimp only [vVec]; rw [List.getD_eq_getElem _ _ t.isLt]
      rw [heq]; exact hmem
    let npFin : Fin k → Fin d := fun s ↦ ⟨np.getD s.val 0, by
      have hs : s.val < np.length := hker_len_np ▸ s.isLt
      rw [List.getD_eq_getElem _ _ hs]; exact hnp_lt ⟨s.val, hs⟩⟩
    have hker_span : ∀ x : Fin d → ℚ, M.toMatrix *ᵥ x = 0 →
        x = ∑ t : Fin k, x (npFin t) • vVec t := by
      intro x hx
      have hmem : x ∈ Submodule.span ℚ (Set.range fun idx : Fin k ↦
          fun j : Fin M.numCols ↦ vs[idx.val].getD j.val 0) := by
        rw [hspec_elim.2.2.2.2.2.2.2.2.2.2.2.2]; exact hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc' : ∑ t : Fin k, c t • vVec t = x := by
        convert hc using 2 with t; ext j; dsimp only [vVec]; rw [List.getD_eq_getElem _ _ t.isLt]
      have hcoeff : ∀ s : Fin k, c s = x (npFin s) := by
        intro s
        have h := congrFun hc' (npFin s)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
        have hterm : ∀ t : Fin k, vVec t (npFin s) = if s = t then 1 else 0 := fun t ↦ hvs_np s t
        simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte] at h
        exact h
      conv_lhs => rw [← hc']
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hcoeff t]
    -- Kernel characterization over any characteristic-zero field via left inverse of `[M; e_{np}]`.
    have hker_field : ∀ {F : Type} [Field F] [CharZero F] (y : Fin d → F),
        E.toMatrix.map (Int.cast : ℤ → F) *ᵥ y = 0 →
        y = ∑ t : Fin k, y (npFin t) • (fun i ↦ (vVec t i : F)) := by
      intro F _ _ y hy
      let B : Matrix (Fin E.numRows ⊕ Fin k) (Fin d) ℚ :=
        Matrix.of fun r j ↦ match r with
          | Sum.inl i => M.toMatrix i j
          | Sum.inr s => if j = npFin s then 1 else 0
      have hB_ker : LinearMap.ker B.mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        have hMv : M.toMatrix *ᵥ v = 0 := funext fun i ↦ congrFun hv (Sum.inl i)
        have hv_np : ∀ s : Fin k, v (npFin s) = 0 := fun s ↦ by
          have hs := congrFun hv (Sum.inr s)
          simpa [B, mulVec, dotProduct] using hs
        rw [hker_span v hMv]
        exact Finset.sum_eq_zero fun t _ ↦ by rw [hv_np t, zero_smul]
      obtain ⟨g, hg⟩ := B.mulVecLin.exists_leftInverse_of_injective hB_ker
      let L : Matrix (Fin d) (Fin E.numRows ⊕ Fin k) ℚ := LinearMap.toMatrix' g
      have hLB : L * B = 1 := by
        ext i j
        have hv : (L * B) *ᵥ Pi.single j (1 : ℚ) = Pi.single j 1 := by
          rw [← mulVec_mulVec]
          change Matrix.toLin' L (B.mulVecLin (Pi.single j 1)) = Pi.single j 1
          rw [Matrix.toLin'_toMatrix']
          exact LinearMap.congr_fun hg (Pi.single j 1)
        have hi := congrFun hv i
        simpa [mulVec_single, Pi.single_apply, Matrix.one_apply] using hi
      have hLB_F : L.map (Rat.cast : ℚ → F) * B.map (Rat.cast : ℚ → F) = 1 := by
        ext i j
        have hij := congrFun (congrFun hLB i) j
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hij ⊢
        by_cases h : i = j
        · subst h; simp only [↓reduceIte] at hij ⊢; exact_mod_cast hij
        · simp only [h, ↓reduceIte] at hij ⊢; exact_mod_cast hij
      let y' : Fin d → F := y - ∑ t : Fin k, y (npFin t) • (fun i ↦ (vVec t i : F))
      have hBy' : B.map (Rat.cast : ℚ → F) *ᵥ y' = 0 := by
        funext r
        cases r with
        | inl i =>
          have h1 : (B.map (Rat.cast : ℚ → F) *ᵥ y') (Sum.inl i) =
              (E.toMatrix.map (Int.cast : ℤ → F) *ᵥ y') i := by
            simp only [mulVec, dotProduct, Matrix.map_apply, B, hM_eq]
            refine Finset.sum_congr rfl fun j _ ↦ by simp
          rw [h1, mulVec_sub, Pi.sub_apply, hy, Pi.zero_apply, Pi.zero_apply, zero_sub, neg_eq_zero]
          have hsum_v : (E.toMatrix.map (Int.cast : ℤ → F) *ᵥ
              ∑ t : Fin k, y (npFin t) • (fun j ↦ (vVec t j : F))) i = 0 := by
            rw [mulVec_sum, Finset.sum_apply]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
            have h0 : (E.toMatrix.map (Int.cast : ℤ → F) *ᵥ (fun j ↦ (vVec t j : F))) i = 0 := by
              have hq := congrFun (hvVec_ker t) i
              rw [hM_eq] at hq
              simp only [mulVec, dotProduct, Matrix.map_apply] at hq ⊢
              exact_mod_cast hq
            rw [h0, mul_zero]
          exact hsum_v
        | inr s =>
          have h1 : (B.map (Rat.cast : ℚ → F) *ᵥ y') (Sum.inr s) = y' (npFin s) := by
            simp [B, mulVec, dotProduct, apply_ite]
          rw [h1]
          dsimp only [y']
          simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hterm : ∀ t : Fin k, (vVec t (npFin s) : F) = if s = t then 1 else 0 := fun t ↦ by
            have := hvs_np s t
            dsimp only [vVec, npFin]; rw [this]; split_ifs <;> simp
          simp [hterm]
      have hy'0 : y' = 0 := by
        calc y' = (1 : Matrix (Fin d) (Fin d) F) *ᵥ y' := (one_mulVec y').symm
          _ = (L.map (Rat.cast : ℚ → F) * B.map (Rat.cast : ℚ → F)) *ᵥ y' := by rw [hLB_F]
          _ = L.map (Rat.cast : ℚ → F) *ᵥ (B.map (Rat.cast : ℚ → F) *ᵥ y') :=
              (mulVec_mulVec ..).symm
          _ = 0 := by rw [hBy', mulVec_zero]
      exact sub_eq_zero.mp hy'0
    -- Define the scaled integer tables matching `solveIntEqSystem`.
    set p0 : List ℤ := (List.range d).map fun i ↦
      let q := zRat.getD i 0
      q.num * ((Δ / q.den : ℕ) : ℤ)
    set u : List (List ℤ) := (List.range k).map fun t ↦
      (List.range d).map fun i ↦
        let q := (vs.getD t []).getD i 0
        q.num * ((Δ / q.den : ℕ) : ℤ)
    set p : List ℤ := (List.range d).map fun i ↦
      (Δ : ℤ) * p0.getD i 0 -
        ((List.range k).map fun t ↦ p0.getD (np.getD t 0) 0 * (u.getD t []).getD i 0).sum
    set u2 : List (List ℤ) := (List.range k).map fun t ↦
      (List.range d).map fun i ↦ (Δ : ℤ) * (u.getD t []).getD i 0
    set eqs : List (List ℤ × ℤ) := (List.range d).map fun i ↦
      ((List.range k).map fun t ↦ (u2.getD t []).getD i 0, -(p.getD i 0))
    -- Rational identities for `p0`, `u`, `p`, `u2`.
    have hp0_Q : ∀ i : Fin d, (p0.getD i.val 0 : ℚ) = (Δ : ℚ) * zRat.getD i.val 0 := by
      intro i
      have hget : p0.getD i.val 0 =
          (zRat.getD i.val 0).num * ((Δ / (zRat.getD i.val 0).den : ℕ) : ℤ) :=
        getD_map_range_iea _ _ _ 0 i.isLt
      rw [hget]
      apply rat_mul_denom_div
      by_cases hi : i.val < zRat.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact den_dvd_listRatDenomProd (by simp [List.mem_flatten])
      · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp
    have hu_Q : ∀ (t : Fin k) (i : Fin d),
        ((u.getD t.val []).getD i.val 0 : ℚ) = (Δ : ℚ) * vVec t i := by
      intro t i
      have hget : (u.getD t.val []).getD i.val 0 =
          (vVec t i).num * ((Δ / (vVec t i).den : ℕ) : ℤ) := by
        dsimp only [u, vVec]
        rw [getD_map_range_iea _ _ _ [] t.isLt, getD_map_range_iea _ _ _ 0 i.isLt]
      rw [hget]
      apply rat_mul_denom_div
      have ht_mem : vs.getD t.val [] ∈ vs := by
        rw [List.getD_eq_getElem _ _ t.isLt]; exact List.getElem_mem t.isLt
      by_cases hi : i.val < (vs.getD t.val []).length
      · dsimp only [vVec]; rw [List.getD_eq_getElem _ _ hi]
        exact den_dvd_listRatDenomProd (by
          simp only [List.flatten_cons, List.mem_append, List.mem_flatten]
          exact Or.inr ⟨vs.getD t.val [], ht_mem, List.getElem_mem hi⟩)
      · dsimp only [vVec]; rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp
    let zRat' : Fin d → ℚ := fun i ↦
      zRat.getD i.val 0 - ∑ t : Fin k, zRat.getD (npFin t).val 0 * vVec t i
    have hzRat'_eq : M.toMatrix *ᵥ zRat' = fun i ↦ fQ.getD i.val 0 := by
      have h1 : zRat' = (fun i : Fin d ↦ zRat.getD i.val 0) -
          ∑ t : Fin k, zRat.getD (npFin t).val 0 • vVec t := by
        funext i; simp [zRat']
      rw [h1, mulVec_sub, hzRat_eq, mulVec_sum]
      have h0 : ∑ t : Fin k, M.toMatrix *ᵥ (zRat.getD (npFin t).val 0 • vVec t) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by rw [mulVec_smul, hvVec_ker t, smul_zero]
      rw [h0, sub_zero]
    have hzRat'_np : ∀ s : Fin k, zRat' (npFin s) = 0 := by
      intro s
      dsimp only [zRat']
      have hterm : ∀ t : Fin k, vVec t (npFin s) = if s = t then 1 else 0 := fun t ↦ hvs_np s t
      simp [hterm]
    have hp_Q : ∀ i : Fin d, (p.getD i.val 0 : ℚ) = (Δ2 : ℚ) * zRat' i := by
      intro i
      have hget : p.getD i.val 0 = (Δ : ℤ) * p0.getD i.val 0 -
          ((List.range k).map fun t ↦ p0.getD (np.getD t 0) 0 * (u.getD t []).getD i.val 0).sum :=
        getD_map_range_iea _ _ _ 0 i.isLt
      rw [hget]
      have hsum' : (((List.range k).map fun t ↦
          p0.getD (np.getD t 0) 0 * (u.getD t []).getD i.val 0).sum : ℚ) =
          ∑ t : Fin k, (p0.getD (npFin t).val 0 : ℚ) * ((u.getD t.val []).getD i.val 0 : ℚ) := by
        have h1 : ∀ (n : ℕ) (g : ℕ → ℤ), (((List.range n).map g).sum : ℚ) =
            ∑ t : Fin n, (g t.val : ℚ) := by
          intro n g
          rw [Fin.sum_univ_eq_sum_range (fun t ↦ (g t : ℚ))]
          induction n with
          | zero => simp
          | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, Int.cast_add, ih, Finset.sum_range_succ]
        simpa [npFin] using h1 k fun t ↦ p0.getD (np.getD t 0) 0 * (u.getD t []).getD i.val 0
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hp0_Q i, hsum']
      simp only [hp0_Q (npFin _), hu_Q _ i, zRat', Δ2, Nat.cast_mul, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hu2_Q : ∀ (t : Fin k) (i : Fin d),
        ((u2.getD t.val []).getD i.val 0 : ℚ) = (Δ2 : ℚ) * vVec t i := by
      intro t i
      have hget : (u2.getD t.val []).getD i.val 0 = (Δ : ℤ) * (u.getD t.val []).getD i.val 0 := by
        dsimp only [u2]
        rw [getD_map_range_iea _ _ _ [] t.isLt, getD_map_range_iea _ _ _ 0 i.isLt]
      rw [hget, Int.cast_mul, Int.cast_natCast, hu_Q t i]
      simp only [Δ2, Nat.cast_mul]; ring
    -- Equivalence between integer solutions of `E *ᵥ z = fZ` and modular solutions `w` of `eqs`.
    have heqs_iff : ∀ w : Fin k → ℤ,
        (∀ eq ∈ eqs, (Δ2 : ℤ) ∣ ((∑ t : Fin k, eq.1.getD t.val 0 * w t) - eq.2)) ↔
        ∀ i : Fin d, (Δ2 : ℤ) ∣
          (p.getD i.val 0 + ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * w t) := by
      intro w
      simp only [eqs, List.mem_map, List.mem_range]
      constructor
      · intro h i
        have hi := h _ ⟨i.val, i.isLt, rfl⟩
        have hsum_eq : (∑ t : Fin k, (((List.range k).map fun t' ↦
            (u2.getD t' []).getD i.val 0).getD t.val 0) * w t) - (-(p.getD i.val 0)) =
            p.getD i.val 0 + ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * w t := by
          have : ∀ t : Fin k, ((List.range k).map fun t' ↦
              (u2.getD t' []).getD i.val 0).getD t.val 0 = (u2.getD t.val []).getD i.val 0 :=
            fun t ↦ getD_map_range_iea _ _ _ 0 t.isLt
          simp only [this, sub_neg_eq_add]; ring
        rwa [hsum_eq] at hi
      · intro h eq ⟨i, hi, heq⟩
        subst heq
        have hsum_eq : (∑ t : Fin k, (((List.range k).map fun t' ↦
            (u2.getD t' []).getD i 0).getD t.val 0) * w t) - (-(p.getD i 0)) =
            p.getD i 0 + ∑ t : Fin k, (u2.getD t.val []).getD i 0 * w t := by
          have : ∀ t : Fin k, ((List.range k).map fun t' ↦
              (u2.getD t' []).getD i 0).getD t.val 0 = (u2.getD t.val []).getD i 0 :=
            fun t ↦ getD_map_range_iea _ _ _ 0 t.isLt
          simp only [this, sub_neg_eq_add]; ring
        rw [hsum_eq]; exact h ⟨i, hi⟩
    have hmod_eq := solveModSystemSafe_eq (k := k) hΔ2_pos eqs
    have hmod_spec := solveModSystem_spec (k := k) hΔ2_pos eqs
    rcases hmod : solveModSystemSafe Δ2 k eqs with _ | ⟨w0, G⟩
    · have hnone_mod : solveModSystem Δ2 k eqs = none := hmod_eq ▸ hmod
      have hnoW := hmod_spec.2.mp hnone_mod
      have hnone_sys : solveIntEqSystem E f = none := by
        unfold solveIntEqSystem
        change Option.elim (ratSolve ⟨M, fQ⟩).solution none _ = none
        rw [hsol_rat]
        dsimp only [Option.elim_some]
        change Option.elim (solveModSystemSafe Δ2 k eqs) none _ = none
        rw [hmod]; rfl
      rw [hnone_sys]
      refine ⟨fun _ h ↦ (by cases h), ?_⟩
      simp only [true_iff]
      rintro ⟨z, hz⟩
      apply hnoW
      refine ⟨fun t ↦ z (npFin t), (heqs_iff _).mpr fun i ↦ ?_⟩
      have hQz : M.toMatrix *ᵥ (fun j : Fin d ↦ (z j : ℚ)) = fun r ↦ fQ.getD r.val 0 := by
        funext r; rw [hM_eq, hfQ_get r]
        have hr := congrFun hz r
        simp only [mulVec, dotProduct, Matrix.map_apply] at hr ⊢; exact_mod_cast hr
      have hdiff_ker : M.toMatrix *ᵥ ((fun j : Fin d ↦ (z j : ℚ)) - zRat') = 0 := by
        rw [mulVec_sub, hQz, hzRat'_eq, sub_self]
      have hexp := hker_span _ hdiff_ker
      have hi_eq := congrFun hexp i
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzRat'_np,
        sub_zero] at hi_eq
      have hQmul : ((p.getD i.val 0 +
          ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * z (npFin t) : ℤ) : ℚ) =
          ((Δ2 : ℤ) * z i : ℤ) := by
        push_cast
        rw [hp_Q i]
        have hsum_u : ∑ t : Fin k, ((u2.getD t.val []).getD i.val 0 : ℚ) * (z (npFin t) : ℚ) =
            (Δ2 : ℚ) * ∑ t : Fin k, (z (npFin t) : ℚ) * vVec t i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by rw [hu2_Q t i]; ring
        rw [hsum_u]
        linear_combination -(Δ2 : ℚ) * hi_eq
      exact ⟨z i, by exact_mod_cast hQmul⟩
    · have hsome_mod : solveModSystem Δ2 k eqs = some (w0, G) := hmod_eq ▸ hmod
      obtain ⟨hw0len, _, hGtri, hGdiag, _, hGsol⟩ := hmod_spec.1 w0 G hsome_mod
      set z0 : List ℤ := (List.range d).map fun i ↦
        Int.ediv (p.getD i 0 +
          ((List.range k).map fun t ↦ (u2.getD t []).getD i 0 * (w0.getD t 0 : ℤ)).sum) (Δ2 : ℤ)
      set K : List (List ℤ) := (List.range d).map fun i ↦
        (List.range k).map fun j ↦
          Int.ediv (((List.range k).map fun t ↦
            (u2.getD t []).getD i 0 * (G.getD t []).getD j 0).sum) (Δ2 : ℤ)
      have hres_eq : solveIntEqSystem E f = some ⟨k, z0, K⟩ := by
        unfold solveIntEqSystem
        change Option.elim (ratSolve ⟨M, fQ⟩).solution none _ = _
        rw [hsol_rat]
        dsimp only [Option.elim_some]
        change Option.elim (solveModSystemSafe Δ2 k eqs) none _ = _
        rw [hmod]; rfl
      rw [hres_eq]
      -- Divisibility of `z0` and `K` numerators by `Δ2`.
      have hsum_list_fin : ∀ (n : ℕ) (g : ℕ → ℤ),
          ((List.range n).map g).sum = ∑ t : Fin n, g t.val := by
        intro n g
        rw [Fin.sum_univ_eq_sum_range]
        induction n with
        | zero => simp
        | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ih, Finset.sum_range_succ]
      have hz0_dvd : ∀ i : Fin d, (Δ2 : ℤ) ∣
          (p.getD i.val 0 +
            ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * (w0.getD t.val 0 : ℤ)) :=
        (heqs_iff _).mp ((hGsol _).mpr ⟨0, by simp⟩)
      have hK_dvd : ∀ (i : Fin d) (j : Fin k),
          (Δ2 : ℤ) ∣ ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * listToIntMat k k G t j := by
        intro i j
        have h1 := (heqs_iff _).mp ((hGsol _).mpr ⟨Pi.single j 1, rfl⟩) i
        have h0 := hz0_dvd i
        have hsub : (p.getD i.val 0 + ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 *
            ((w0.getD t.val 0 : ℤ) + (listToIntMat k k G *ᵥ Pi.single j 1) t)) -
            (p.getD i.val 0 +
              ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * (w0.getD t.val 0 : ℤ)) =
            ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * listToIntMat k k G t j := by
          have hcol : ∀ t : Fin k,
              (listToIntMat k k G *ᵥ Pi.single j 1) t = listToIntMat k k G t j :=
            fun t ↦ by simp [mulVec, dotProduct, Pi.single_apply]
          simp only [hcol, mul_add, Finset.sum_add_distrib]; ring
        rw [← hsub]; exact dvd_sub h1 h0
      have hz0_mul : ∀ i : Fin d,
          (Δ2 : ℤ) * listToIntVec d z0 i = p.getD i.val 0 +
            ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * (w0.getD t.val 0 : ℤ) := by
        intro i
        change (Δ2 : ℤ) * z0.getD i.val 0 = _
        dsimp only [z0]
        rw [getD_map_range_iea _ _ _ 0 i.isLt, hsum_list_fin]
        exact Int.mul_ediv_cancel' (hz0_dvd i)
      have hK_mul : ∀ (i : Fin d) (j : Fin k),
          (Δ2 : ℤ) * listToIntMat d k K i j =
            ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * listToIntMat k k G t j := by
        intro i j
        change (Δ2 : ℤ) * ((K.getD i.val []).getD j.val 0) = _
        dsimp only [K]
        rw [getD_map_range_iea _ _ _ [] i.isLt, getD_map_range_iea _ _ _ 0 j.isLt, hsum_list_fin]
        exact Int.mul_ediv_cancel' (hK_dvd i j)
      have hz0_Q : ∀ i : Fin d, (listToIntVec d z0 i : ℚ) =
          zRat' i + ∑ t : Fin k, (w0.getD t.val 0 : ℚ) * vVec t i := by
        intro i
        have h := congrArg (Int.cast : ℤ → ℚ) (hz0_mul i)
        push_cast at h
        rw [hp_Q i] at h
        have hsum : ∑ t : Fin k, ((u2.getD t.val []).getD i.val 0 : ℚ) * (w0.getD t.val 0 : ℚ) =
            (Δ2 : ℚ) * ∑ t : Fin k, (w0.getD t.val 0 : ℚ) * vVec t i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by rw [hu2_Q t i]; ring
        rw [hsum, ← mul_add] at h
        exact mul_left_cancel₀ hΔ2_neQ h
      have hK_Q : ∀ (i : Fin d) (j : Fin k), (listToIntMat d k K i j : ℚ) =
          ∑ t : Fin k, (listToIntMat k k G t j : ℚ) * vVec t i := by
        intro i j
        have h := congrArg (Int.cast : ℤ → ℚ) (hK_mul i j)
        push_cast at h
        have hsum : ∑ t : Fin k,
              ((u2.getD t.val []).getD i.val 0 : ℚ) * (listToIntMat k k G t j : ℚ) =
            (Δ2 : ℚ) * ∑ t : Fin k, (listToIntMat k k G t j : ℚ) * vVec t i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by rw [hu2_Q t i]; ring
        rw [hsum] at h
        exact mul_left_cancel₀ hΔ2_neQ h
      have hK_np : ∀ (s j : Fin k), listToIntMat d k K (npFin s) j = listToIntMat k k G s j := by
        intro s j
        have h := hK_Q (npFin s) j
        have hterm : ∀ t : Fin k, vVec t (npFin s) = if s = t then 1 else 0 := fun t ↦ hvs_np s t
        simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte] at h
        exact_mod_cast h
      have hG_invR := upperTri_pos_inv_field (F := ℝ) hGtri (fun i ↦ (hGdiag i).1)
      have hK_inj : ∀ w : Fin k → ℝ,
          (listToIntMat d k K).map (Int.cast : ℤ → ℝ) *ᵥ w = 0 → w = 0 := by
        intro w hw
        apply hG_invR.1
        funext s
        have h := congrFun hw (npFin s)
        simp only [mulVec, dotProduct, Matrix.map_apply] at h ⊢
        simpa [hK_np] using h
      have hsol_Z : ∀ z : Fin d → ℤ, E.toMatrix *ᵥ z = fZ ↔
          ∃ y : Fin k → ℤ, z = listToIntVec d z0 + listToIntMat d k K *ᵥ y := by
        intro z
        constructor
        · intro hz
          have hQz : M.toMatrix *ᵥ (fun j : Fin d ↦ (z j : ℚ)) = fun r ↦ fQ.getD r.val 0 := by
            funext r; rw [hM_eq, hfQ_get r]
            have hr := congrFun hz r
            simp only [mulVec, dotProduct, Matrix.map_apply] at hr ⊢; exact_mod_cast hr
          have hexp := hker_span ((fun j : Fin d ↦ (z j : ℚ)) - zRat')
            (by rw [mulVec_sub, hQz, hzRat'_eq, sub_self])
          have hzw : ∀ i : Fin d, (Δ2 : ℤ) * z i =
              p.getD i.val 0 + ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * z (npFin t) := by
            intro i
            have hi_eq := congrFun hexp i
            simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzRat'_np,
              sub_zero] at hi_eq
            have hQ : ((Δ2 : ℤ) * z i : ℚ) = (p.getD i.val 0 : ℚ) +
                ∑ t : Fin k, ((u2.getD t.val []).getD i.val 0 : ℚ) * (z (npFin t) : ℚ) := by
              rw [hp_Q i]
              have hsum_u : ∑ t : Fin k,
                    ((u2.getD t.val []).getD i.val 0 : ℚ) * (z (npFin t) : ℚ) =
                  (Δ2 : ℚ) * ∑ t : Fin k, (z (npFin t) : ℚ) * vVec t i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by rw [hu2_Q t i]; ring
              rw [hsum_u]; linear_combination (Δ2 : ℚ) * hi_eq
            exact_mod_cast hQ
          obtain ⟨y, hy⟩ := (hGsol (fun t ↦ z (npFin t))).mp
            ((heqs_iff _).mpr fun i ↦ ⟨z i, by rw [hzw i]⟩)
          have hyt : ∀ t : Fin k,
              z (npFin t) = (w0.getD t.val 0 : ℤ) + (listToIntMat k k G *ᵥ y) t := congrFun hy
          refine ⟨y, funext fun i ↦ ?_⟩
          apply mul_left_cancel₀ hΔ2_neZ
          rw [Pi.add_apply, mul_add, hz0_mul i, hzw i]
          simp_rw [hyt]
          have hKy : (Δ2 : ℤ) * (listToIntMat d k K *ᵥ y) i =
              ∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * (listToIntMat k k G *ᵥ y) t := by
            simp only [mulVec, dotProduct, Finset.mul_sum]
            have h1 : ∑ j : Fin k, (Δ2 : ℤ) * (listToIntMat d k K i j * y j) =
                ∑ j : Fin k,
                  (∑ t : Fin k, (u2.getD t.val []).getD i.val 0 * listToIntMat k k G t j) * y j :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hK_mul i j]
            rw [h1]
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hKy]
          simp only [mul_add, Finset.sum_add_distrib]; ring
        · rintro ⟨y, rfl⟩
          funext r
          have hQ : (M.toMatrix *ᵥ fun i : Fin d ↦
              ((listToIntVec d z0 + listToIntMat d k K *ᵥ y) i : ℚ)) r = fQ.getD r.val 0 := by
            have hvec : (fun i : Fin d ↦ ((listToIntVec d z0 + listToIntMat d k K *ᵥ y) i : ℚ)) =
                zRat' + ∑ t : Fin k,
                  (((w0.getD t.val 0 : ℤ) + (listToIntMat k k G *ᵥ y) t : ℤ) : ℚ) • vVec t := by
              funext i
              simp only [Pi.add_apply, Int.cast_add, Int.cast_natCast, hz0_Q i, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
                hK_Q i]
              have hswap : (∑ j : Fin k,
                    (∑ t : Fin k, (listToIntMat k k G t j : ℚ) * vVec t i) * (y j : ℚ)) =
                  ∑ t : Fin k,
                    (∑ j : Fin k, (listToIntMat k k G t j : ℚ) * (y j : ℚ)) * vVec t i := by
                simp only [Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
              rw [hswap]
              simp only [add_mul, Finset.sum_add_distrib]; ring
            rw [hvec, mulVec_add, hzRat'_eq, mulVec_sum]
            have h0 : (∑ t : Fin k, M.toMatrix *ᵥ
                ((((w0.getD t.val 0 : ℤ) + (listToIntMat k k G *ᵥ y) t : ℤ) : ℚ) • vVec t)) r =
                0 := by
              rw [Finset.sum_apply]
              exact Finset.sum_eq_zero fun t _ ↦ by
                rw [mulVec_smul, hvVec_ker t, smul_zero, Pi.zero_apply]
            rw [Pi.add_apply, h0, add_zero]
          rw [hM_eq, hfQ_get r] at hQ
          simp only [mulVec, dotProduct, Matrix.map_apply] at hQ ⊢
          exact_mod_cast hQ
      have hsol_field : ∀ {F : Type} [Field F] [CharZero F] (x : Fin d → F),
          E.toMatrix.map (Int.cast : ℤ → F) *ᵥ x = (fun i ↦ (f.getD i.val 0 : F)) ↔
          ∃ w : Fin k → F, x = (fun i ↦ (z0.getD i.val 0 : F)) +
            (listToIntMat d k K).map (Int.cast : ℤ → F) *ᵥ w := by
        intro F _ _
        have hG_invF := upperTri_pos_inv_field (F := F) hGtri (fun i ↦ (hGdiag i).1)
        have hz0_F : E.toMatrix.map (Int.cast : ℤ → F) *ᵥ (fun i ↦ (z0.getD i.val 0 : F)) =
            fun i ↦ (f.getD i.val 0 : F) := by
          have h0 := (hsol_Z (listToIntVec d z0)).mpr ⟨0, by simp⟩
          funext r; have hr := congrFun h0 r
          simp only [mulVec, dotProduct, Matrix.map_apply, listToIntVec_apply, fZ] at hr ⊢
          exact_mod_cast hr
        have hK_ker_F : ∀ j : Fin k,
            E.toMatrix.map (Int.cast : ℤ → F) *ᵥ (fun i ↦ (listToIntMat d k K i j : F)) = 0 := by
          intro j
          have h1 := (hsol_Z (listToIntVec d z0 + listToIntMat d k K *ᵥ Pi.single j 1)).mpr
            ⟨Pi.single j 1, rfl⟩
          have h0 := (hsol_Z (listToIntVec d z0)).mpr ⟨0, by simp⟩
          funext r
          have hr1 := congrFun h1 r; have hr0 := congrFun h0 r
          have hcol : (listToIntMat d k K *ᵥ Pi.single j 1) = fun i ↦ listToIntMat d k K i j := by
            funext i; simp [mulVec, dotProduct, Pi.single_apply]
          rw [mulVec_add, hcol, Pi.add_apply, hr0] at hr1
          have hZ : (E.toMatrix *ᵥ fun i ↦ listToIntMat d k K i j) r = 0 := by linarith
          simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hZ ⊢
          exact_mod_cast hZ
        intro x
        constructor
        · intro hx
          have hdiff :
              E.toMatrix.map (Int.cast : ℤ → F) *ᵥ (x - fun i ↦ (z0.getD i.val 0 : F)) = 0 := by
            rw [mulVec_sub, hx, hz0_F, sub_self]
          obtain ⟨w, hw⟩ := hG_invF.2 fun s ↦ x (npFin s) - (z0.getD (npFin s).val 0 : F)
          refine ⟨w, ?_⟩
          let rem : Fin d → F := (x - fun i ↦ (z0.getD i.val 0 : F)) -
            (listToIntMat d k K).map (Int.cast : ℤ → F) *ᵥ w
          have hrem_ker : E.toMatrix.map (Int.cast : ℤ → F) *ᵥ rem = 0 := by
            rw [mulVec_sub, hdiff, zero_sub, neg_eq_zero]
            have hKw : (listToIntMat d k K).map (Int.cast : ℤ → F) *ᵥ w =
                ∑ j : Fin k, w j • (fun i ↦ (listToIntMat d k K i j : F)) := by
              funext i; simp [mulVec, dotProduct, mul_comm]
            rw [hKw, mulVec_sum]
            exact Finset.sum_eq_zero fun j _ ↦ by rw [mulVec_smul, hK_ker_F j, smul_zero]
          have hrem_np : ∀ s : Fin k, rem (npFin s) = 0 := by
            intro s
            dsimp only [rem]
            simp only [Pi.sub_apply]
            have hGs := congrFun hw s
            have hKs : ((listToIntMat d k K).map (Int.cast : ℤ → F) *ᵥ w) (npFin s) =
                ((listToIntMat k k G).map (Int.cast : ℤ → F) *ᵥ w) s := by
              simp only [mulVec, dotProduct, Matrix.map_apply]
              refine Finset.sum_congr rfl fun j _ ↦ by rw [hK_np s j]
            rw [hKs, hGs, sub_self]
          have hrem0 : rem = 0 := by
            rw [hker_field rem hrem_ker]
            exact Finset.sum_eq_zero fun t _ ↦ by rw [hrem_np t, zero_smul]
          funext i
          have hi := congrFun hrem0 i
          dsimp only [rem] at hi; simp only [Pi.sub_apply, Pi.zero_apply] at hi
          simp only [Pi.add_apply]
          have hi' := sub_eq_zero.mp hi
          exact eq_add_of_sub_eq' hi'
        · rintro ⟨w, rfl⟩
          rw [mulVec_add, hz0_F]
          have hKw : (listToIntMat d k K).map (Int.cast : ℤ → F) *ᵥ w =
              ∑ j : Fin k, w j • (fun i ↦ (listToIntMat d k K i j : F)) := by
            funext i; simp [mulVec, dotProduct, mul_comm]
          rw [hKw, mulVec_sum]
          have h0 : ∑ j : Fin k, E.toMatrix.map (Int.cast : ℤ → F) *ᵥ
              (w j • fun i ↦ (listToIntMat d k K i j : F)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [mulVec_smul, hK_ker_F j, smul_zero]
          rw [h0, add_zero]
      refine ⟨fun sol hsol ↦ ?_, ?_⟩
      · cases hsol
        refine ⟨hk_le, by simp [z0, d], by simp [K, d], fun r hr ↦ ?_, hK_inj, hsol_Z,
          fun x ↦ hsol_field (F := ℚ) x, fun x ↦ hsol_field (F := ℝ) x⟩
        simp only [K, List.mem_map, List.mem_range] at hr
        obtain ⟨_, _, rfl⟩ := hr; simp
      · simp only [reduceCtorEq, false_iff, not_not]
        exact ⟨listToIntVec d z0, (hsol_Z _).mpr ⟨0, by simp⟩⟩

private lemma intTableToRatTable_poly :
    ComputableInPolyTime intTableToRatTable IntTable.enc RatTable.enc := by
  unfold intTableToRatTable
  have hrows : ComputableInPolyTime
      (fun E : IntTable ↦ E.rows.map (List.map fun z : ℤ ↦ (z : ℚ)))
      IntTable.enc (encList (encList encRat)) :=
    mapWithInput (IntTable.enc_rows_polyTime (id' (encIn := IntTable.enc)))
      (mapWithInput (snd IntTable.enc (encList encIntBin))
        (rat_intCast.comp (snd (encPair IntTable.enc (encList encIntBin)) encIntBin)))
  exact RatTable.enc_mk_polyTime
    (IntTable.enc_numRows_polyTime (id' (encIn := IntTable.enc)))
    (IntTable.enc_numCols_polyTime (id' (encIn := IntTable.enc)))
    hrows

private def intEqPrep (q : (IntTable × List ℤ) × List ℚ) :
    ((IntTable × List ℤ) × List ℚ) × (List (List ℚ) × List ℕ × ℕ × ℕ) :=
  let eRes := rationalElim (intTableToRatTable q.1.1)
  (q, (eRes.kernelBasis, (eRes.nonPivotCols,
    (eRes.kernelBasis.length, listRatDenomProd (q.2 :: eRes.kernelBasis).flatten))))

private def intEqScaleP0U
    (s : ((IntTable × List ℤ) × List ℚ) × (List (List ℚ) × List ℕ × ℕ × ℕ)) :
    (((IntTable × List ℤ) × List ℚ) × (List (List ℚ) × List ℕ × ℕ × ℕ)) ×
      (List ℤ × List (List ℤ)) :=
  let d := s.1.1.1.numCols
  let k := s.2.2.2.1
  let Δ := s.2.2.2.2
  let p0 : List ℤ := (List.range d).map fun i ↦
    let r := s.1.2.getD i 0
    r.num * ((Δ / r.den : ℕ) : ℤ)
  let u : List (List ℤ) := (List.range k).map fun t ↦
    (List.range d).map fun i ↦
      let r := (s.2.1.getD t []).getD i 0
      r.num * ((Δ / r.den : ℕ) : ℤ)
  (s, (p0, u))

private def intEqBuildModInput
    (s : (((IntTable × List ℤ) × List ℚ) × (List (List ℚ) × List ℕ × ℕ × ℕ)) ×
      (List ℤ × List (List ℤ))) :
    ((IntTable × List ℤ) × List ℚ) × (ℕ × ℕ × List ℤ × List (List ℤ)) :=
  let d := s.1.1.1.1.numCols
  let np := s.1.2.2.1
  let k := s.1.2.2.2.1
  let Δ := s.1.2.2.2.2
  let p0 := s.2.1
  let u := s.2.2
  let p : List ℤ := (List.range d).map fun i ↦
    (Δ : ℤ) * p0.getD i 0 -
      ((List.range k).map fun t ↦ p0.getD (np.getD t 0) 0 * (u.getD t []).getD i 0).sum
  let u2 : List (List ℤ) := (List.range k).map fun t ↦
    (List.range d).map fun i ↦ (Δ : ℤ) * (u.getD t []).getD i 0
  (s.1.1, (Δ * Δ, (k, (p, u2))))

private def intEqFinish
    (s : ((IntTable × List ℤ) × List ℚ) × (ℕ × ℕ × List ℤ × List (List ℤ))) :
    Option IntEqSol :=
  let d := s.1.1.1.numCols
  let Δ2 := s.2.1
  let k := s.2.2.1
  let p := s.2.2.2.1
  let u2 := s.2.2.2.2
  let eqs : List (List ℤ × ℤ) := (List.range d).map fun i ↦
    ((List.range k).map fun t ↦ (u2.getD t []).getD i 0, -(p.getD i 0))
  Option.elim (solveModSystemSafe Δ2 k eqs) none fun wg ↦
    let z0 : List ℤ := (List.range d).map fun i ↦
      Int.ediv (p.getD i 0 +
        ((List.range k).map fun t ↦ (u2.getD t []).getD i 0 * (wg.1.getD t 0 : ℤ)).sum) (Δ2 : ℤ)
    let K : List (List ℤ) := (List.range d).map fun i ↦
      (List.range k).map fun j ↦
        Int.ediv (((List.range k).map fun t ↦
          (u2.getD t []).getD i 0 * (wg.2.getD t []).getD j 0).sum) (Δ2 : ℤ)
    some ⟨k, z0, K⟩

private lemma intEqPrep_poly :
    ComputableInPolyTime intEqPrep
      (encPair (encPair IntTable.enc (encList encIntBin)) (encList encRat))
      (encPair (encPair (encPair IntTable.enc (encList encIntBin)) (encList encRat))
        (encPair (encList (encList encRat))
          (encPair (encList encUnary) (encPair encUnary encNat)))) := by
  let encIn := encPair IntTable.enc (encList encIntBin)
  let encB := encPair encIn (encList encRat)
  have hM : ComputableInPolyTime (fun p : IntTable × List ℤ ↦ intTableToRatTable p.1)
      encIn RatTable.enc := intTableToRatTable_poly.comp (fst _ _)
  have heRes : ComputableInPolyTime (fun q : (IntTable × List ℤ) × List ℚ ↦
      rationalElim (intTableToRatTable q.1.1)) encB RationalElimResult.enc :=
    rationalElim_computableInPolyTime.comp (hM.comp (fst encIn (encList encRat)))
  have hvs := RationalElimResult.enc_kernelBasis_polyTime heRes
  have hnp := RationalElimResult.enc_nonPivotCols_polyTime heRes
  have hk := (length_list (encList encRat)).comp hvs
  have hΔ := listRatDenomProd_poly.comp
    ((flatten encRat).comp ((snd encIn (encList encRat)).cons' hvs))
  exact id'.prod (hvs.prod (hnp.prod (hk.prod hΔ)))

private lemma intEqScaleP0U_poly :
    ComputableInPolyTime intEqScaleP0U
      (encPair (encPair (encPair IntTable.enc (encList encIntBin)) (encList encRat))
        (encPair (encList (encList encRat))
          (encPair (encList encUnary) (encPair encUnary encNat))))
      (encPair
        (encPair (encPair (encPair IntTable.enc (encList encIntBin)) (encList encRat))
          (encPair (encList (encList encRat))
            (encPair (encList encUnary) (encPair encUnary encNat))))
        (encPair (encList encIntBin) (encList (encList encIntBin)))) := by
  let encIn := encPair IntTable.enc (encList encIntBin)
  let encB := encPair encIn (encList encRat)
  let encD := encPair encB (encPair (encList (encList encRat))
    (encPair (encList encUnary) (encPair encUnary encNat)))
  have hD_d : ComputableInPolyTime (fun s : _ × _ ↦ s.1.1.1.numCols) encD encUnary :=
    IntTable.enc_numCols_polyTime (((fst encB _).fst').fst')
  have hD_z : ComputableInPolyTime (fun s : _ × _ ↦ s.1.2) encD (encList encRat) :=
    (fst encB _).snd'
  have hD_vs : ComputableInPolyTime (fun s : _ × _ ↦ s.2.1) encD (encList (encList encRat)) :=
    (snd encB _).fst'
  have hD_k : ComputableInPolyTime (fun s : _ × _ ↦ s.2.2.2.1) encD encUnary :=
    (((snd encB _).snd').snd').fst'
  have hD_Δ : ComputableInPolyTime (fun s : _ × _ ↦ s.2.2.2.2) encD encNat :=
    (((snd encB _).snd').snd').snd'
  have hp0 : ComputableInPolyTime
      (fun s : ((IntTable × List ℤ) × List ℚ) × (List (List ℚ) × List ℕ × ℕ × ℕ) ↦
        (List.range s.1.1.1.numCols).map fun i ↦
          let r := s.1.2.getD i 0
          r.num * ((s.2.2.2.2 / r.den : ℕ) : ℤ))
      encD (encList encIntBin) := by
    refine mapWithInput (unary_range' hD_d) ?_
    have hr := listGetDWithInput (hD_z.comp (fst encD encUnary)) (snd encD encUnary) (0 : ℚ)
    exact intBin_mul' (rat_num.comp hr)
      (intBin_natCast.comp (binary_div' (hD_Δ.comp (fst encD encUnary)) (rat_den.comp hr)))
  have hu : ComputableInPolyTime
      (fun s : ((IntTable × List ℤ) × List ℚ) × (List (List ℚ) × List ℕ × ℕ × ℕ) ↦
        (List.range s.2.2.2.1).map fun t ↦
          (List.range s.1.1.1.numCols).map fun i ↦
            let r := (s.2.1.getD t []).getD i 0
            r.num * ((s.2.2.2.2 / r.den : ℕ) : ℤ))
      encD (encList (encList encIntBin)) := by
    refine mapWithInput (unary_range' hD_k) ?_
    let encDT := encPair encD encUnary
    refine mapWithInput (unary_range' (hD_d.comp (fst encD encUnary))) ?_
    have hvt := listGetDWithInput (hD_vs.comp ((fst encDT encUnary).fst'))
      ((fst encDT encUnary).snd') ([] : List ℚ)
    have hr := listGetDWithInput hvt (snd encDT encUnary) (0 : ℚ)
    exact intBin_mul' (rat_num.comp hr)
      (intBin_natCast.comp
        (binary_div' (hD_Δ.comp ((fst encDT encUnary).fst')) (rat_den.comp hr)))
  exact id'.prod (hp0.prod hu)

private lemma intEqBuildModInput_poly :
    ComputableInPolyTime intEqBuildModInput
      (encPair
        (encPair (encPair (encPair IntTable.enc (encList encIntBin)) (encList encRat))
          (encPair (encList (encList encRat))
            (encPair (encList encUnary) (encPair encUnary encNat))))
        (encPair (encList encIntBin) (encList (encList encIntBin))))
      (encPair (encPair (encPair IntTable.enc (encList encIntBin)) (encList encRat))
        (encPair encNat (encPair encUnary
          (encPair (encList encIntBin) (encList (encList encIntBin)))))) := by
  let encIn := encPair IntTable.enc (encList encIntBin)
  let encB := encPair encIn (encList encRat)
  let encD := encPair encB (encPair (encList (encList encRat))
    (encPair (encList encUnary) (encPair encUnary encNat)))
  let encE := encPair encD (encPair (encList encIntBin) (encList (encList encIntBin)))
  have hE_B : ComputableInPolyTime (fun s : _ × _ ↦ s.1.1) encE encB :=
    (fst encB _).comp (fst encD _)
  have hE_d : ComputableInPolyTime (fun s : _ × _ ↦ s.1.1.1.1.numCols) encE encUnary :=
    IntTable.enc_numCols_polyTime ((hE_B.fst').fst')
  have hE_np : ComputableInPolyTime (fun s : _ × _ ↦ s.1.2.2.1) encE (encList encUnary) :=
    (((snd encB _).snd').fst').comp (fst encD _)
  have hE_k : ComputableInPolyTime (fun s : _ × _ ↦ s.1.2.2.2.1) encE encUnary :=
    ((((snd encB _).snd').snd').fst').comp (fst encD _)
  have hE_Δ : ComputableInPolyTime (fun s : _ × _ ↦ s.1.2.2.2.2) encE encNat :=
    ((((snd encB _).snd').snd').snd').comp (fst encD _)
  have hE_ΔZ : ComputableInPolyTime (fun s : _ × _ ↦ (s.1.2.2.2.2 : ℤ)) encE encIntBin :=
    intBin_natCast.comp hE_Δ
  have hE_p0 : ComputableInPolyTime (fun s : _ × _ ↦ s.2.1) encE (encList encIntBin) :=
    (snd encD _).fst'
  have hE_u : ComputableInPolyTime (fun s : _ × _ ↦ s.2.2) encE (encList (encList encIntBin)) :=
    (snd encD _).snd'
  have hp : ComputableInPolyTime
      (fun s : (((IntTable × List ℤ) × List ℚ) × (List (List ℚ) × List ℕ × ℕ × ℕ)) ×
          (List ℤ × List (List ℤ)) ↦
        (List.range s.1.1.1.1.numCols).map fun i ↦
          (s.1.2.2.2.2 : ℤ) * s.2.1.getD i 0 -
            ((List.range s.1.2.2.2.1).map fun t ↦
              s.2.1.getD (s.1.2.2.1.getD t 0) 0 * (s.2.2.getD t []).getD i 0).sum)
      encE (encList encIntBin) := by
    refine mapWithInput (unary_range' hE_d) ?_
    let encEI := encPair encE encUnary
    have hterm1 := intBin_mul' (hE_ΔZ.comp (fst encE encUnary))
      (listGetDWithInput (hE_p0.comp (fst encE encUnary)) (snd encE encUnary) (0 : ℤ))
    have hsum : ComputableInPolyTime
        (fun r : _ × ℕ ↦ ((List.range r.1.1.2.2.2.1).map fun t ↦
          r.1.2.1.getD (r.1.1.2.2.1.getD t 0) 0 * (r.1.2.2.getD t []).getD r.2 0).sum)
        encEI encIntBin := by
      refine intBin_sum.comp (mapWithInput (unary_range' (hE_k.comp (fst encE encUnary))) ?_)
      have hnpt := listGetDWithInput (hE_np.comp (fst encEI encUnary).fst')
        (snd encEI encUnary) (0 : ℕ)
      have hp0t := listGetDWithInput (hE_p0.comp (fst encEI encUnary).fst') hnpt (0 : ℤ)
      have hut := listGetDWithInput (hE_u.comp (fst encEI encUnary).fst')
        (snd encEI encUnary) ([] : List ℤ)
      have huti := listGetDWithInput hut (fst encEI encUnary).snd' (0 : ℤ)
      exact intBin_mul' hp0t huti
    exact intBin_sub' hterm1 hsum
  have hu2 : ComputableInPolyTime
      (fun s : (((IntTable × List ℤ) × List ℚ) × (List (List ℚ) × List ℕ × ℕ × ℕ)) ×
          (List ℤ × List (List ℤ)) ↦
        (List.range s.1.2.2.2.1).map fun t ↦
          (List.range s.1.1.1.1.numCols).map fun i ↦
            (s.1.2.2.2.2 : ℤ) * (s.2.2.getD t []).getD i 0)
      encE (encList (encList encIntBin)) := by
    refine mapWithInput (unary_range' hE_k) ?_
    let encET := encPair encE encUnary
    refine mapWithInput (unary_range' (hE_d.comp (fst encE encUnary))) ?_
    have hut := listGetDWithInput (hE_u.comp (fst encET encUnary).fst')
      (fst encET encUnary).snd' ([] : List ℤ)
    have huti := listGetDWithInput hut (snd encET encUnary) (0 : ℤ)
    exact intBin_mul' (hE_ΔZ.comp (fst encET encUnary).fst') huti
  exact hE_B.prod ((binary_mul' hE_Δ hE_Δ).prod (hE_k.prod (hp.prod hu2)))

private lemma intEqFinish_poly :
    ComputableInPolyTime intEqFinish
      (encPair (encPair (encPair IntTable.enc (encList encIntBin)) (encList encRat))
        (encPair encNat (encPair encUnary
          (encPair (encList encIntBin) (encList (encList encIntBin))))))
      (encOption IntEqSol.enc) := by
  let encIn := encPair IntTable.enc (encList encIntBin)
  let encB := encPair encIn (encList encRat)
  let encPre := encPair encB (encPair encNat (encPair encUnary
    (encPair (encList encIntBin) (encList (encList encIntBin)))))
  have hd : ComputableInPolyTime (fun s : _ × _ ↦ s.1.1.1.numCols) encPre encUnary :=
    IntTable.enc_numCols_polyTime (((fst encB _).fst').fst')
  have hΔ2 : ComputableInPolyTime (fun s : _ × _ ↦ s.2.1) encPre encNat := (snd encB _).fst'
  have hk : ComputableInPolyTime (fun s : _ × _ ↦ s.2.2.1) encPre encUnary :=
    ((snd encB _).snd').fst'
  have hp : ComputableInPolyTime (fun s : _ × _ ↦ s.2.2.2.1) encPre (encList encIntBin) :=
    (((snd encB _).snd').snd').fst'
  have hu2 : ComputableInPolyTime (fun s : _ × _ ↦ s.2.2.2.2)
      encPre (encList (encList encIntBin)) :=
    (((snd encB _).snd').snd').snd'
  have heqs : ComputableInPolyTime
      (fun s : ((IntTable × List ℤ) × List ℚ) × (ℕ × ℕ × List ℤ × List (List ℤ)) ↦
        (List.range s.1.1.1.numCols).map fun i ↦
          ((List.range s.2.2.1).map fun t ↦ (s.2.2.2.2.getD t []).getD i 0,
            -(s.2.2.2.1.getD i 0)))
      encPre (encList (encPair (encList encIntBin) encIntBin)) := by
    refine mapWithInput (unary_range' hd) ?_
    let encPI := encPair encPre encUnary
    have hrow : ComputableInPolyTime
        (fun r : _ × ℕ ↦ (List.range r.1.2.2.1).map fun t ↦ (r.1.2.2.2.2.getD t []).getD r.2 0)
        encPI (encList encIntBin) := by
      refine mapWithInput (unary_range' (hk.comp (fst encPre encUnary))) ?_
      have hut := listGetDWithInput (hu2.comp (fst encPI encUnary).fst')
        (snd encPI encUnary) ([] : List ℤ)
      exact listGetDWithInput hut (fst encPI encUnary).snd' (0 : ℤ)
    have hrhs := intBin_neg.comp
      (listGetDWithInput (hp.comp (fst encPre encUnary)) (snd encPre encUnary) (0 : ℤ))
    exact hrow.prod hrhs
  have hmod := solveModSystemSafe_poly.comp (hΔ2.prod (hk.prod heqs))
  let encWG := encPair (encList encNat) (encList (encList encIntBin))
  let encW := encPair encPre encWG
  have hlift : ComputableInPolyTime
      (fun r : (((IntTable × List ℤ) × List ℚ) × (ℕ × ℕ × List ℤ × List (List ℤ))) ×
          (List ℕ × List (List ℤ)) ↦
        let d := r.1.1.1.1.numCols
        let Δ2 := r.1.2.1
        let k := r.1.2.2.1
        let p := r.1.2.2.2.1
        let u2 := r.1.2.2.2.2
        let z0 : List ℤ := (List.range d).map fun i ↦
          Int.ediv (p.getD i 0 +
            ((List.range k).map fun t ↦ (u2.getD t []).getD i 0 * (r.2.1.getD t 0 : ℤ)).sum)
            (Δ2 : ℤ)
        let K : List (List ℤ) := (List.range d).map fun i ↦
          (List.range k).map fun j ↦
            Int.ediv (((List.range k).map fun t ↦
              (u2.getD t []).getD i 0 * (r.2.2.getD t []).getD j 0).sum) (Δ2 : ℤ)
        some ⟨k, z0, K⟩)
      encW (encOption IntEqSol.enc) := by
    have hw_d := hd.comp (fst encPre encWG)
    have hw_Δ2Z := intBin_natCast.comp (hΔ2.comp (fst encPre encWG))
    have hw_k := hk.comp (fst encPre encWG)
    have hw_p := hp.comp (fst encPre encWG)
    have hw_u2 := hu2.comp (fst encPre encWG)
    have hw_w0 := (snd encPre encWG).fst'
    have hw_G := (snd encPre encWG).snd'
    have hz0 : ComputableInPolyTime
        (fun r : _ × (List ℕ × List (List ℤ)) ↦
          (List.range r.1.1.1.1.numCols).map fun i ↦
            Int.ediv (r.1.2.2.2.1.getD i 0 +
              ((List.range r.1.2.2.1).map fun t ↦
                (r.1.2.2.2.2.getD t []).getD i 0 * (r.2.1.getD t 0 : ℤ)).sum) (r.1.2.1 : ℤ))
        encW (encList encIntBin) := by
      refine mapWithInput (unary_range' hw_d) ?_
      let encWI := encPair encW encUnary
      have hpi := listGetDWithInput (hw_p.comp (fst encW encUnary)) (snd encW encUnary) (0 : ℤ)
      have hsum : ComputableInPolyTime
          (fun x : _ × ℕ ↦ ((List.range x.1.1.2.2.1).map fun t ↦
            (x.1.1.2.2.2.2.getD t []).getD x.2 0 * (x.1.2.1.getD t 0 : ℤ)).sum)
          encWI encIntBin := by
        refine intBin_sum.comp (mapWithInput (unary_range' (hw_k.comp (fst encW encUnary))) ?_)
        have hut := listGetDWithInput (hw_u2.comp (fst encWI encUnary).fst')
          (snd encWI encUnary) ([] : List ℤ)
        have huti := listGetDWithInput hut (fst encWI encUnary).snd' (0 : ℤ)
        have hwt := intBin_natCast.comp
          (listGetDWithInput (hw_w0.comp (fst encWI encUnary).fst') (snd encWI encUnary) (0 : ℕ))
        exact intBin_mul' huti hwt
      exact intBin_ediv' (intBin_add' hpi hsum) (hw_Δ2Z.comp (fst encW encUnary))
    have hK : ComputableInPolyTime
        (fun r : _ × (List ℕ × List (List ℤ)) ↦
          (List.range r.1.1.1.1.numCols).map fun i ↦
            (List.range r.1.2.2.1).map fun j ↦
              Int.ediv (((List.range r.1.2.2.1).map fun t ↦
                (r.1.2.2.2.2.getD t []).getD i 0 * (r.2.2.getD t []).getD j 0).sum)
                (r.1.2.1 : ℤ))
        encW (encList (encList encIntBin)) := by
      refine mapWithInput (unary_range' hw_d) ?_
      let encWI := encPair encW encUnary
      refine mapWithInput (unary_range' (hw_k.comp (fst encW encUnary))) ?_
      let encWIJ := encPair encWI encUnary
      have hsum : ComputableInPolyTime
          (fun x : (_ × ℕ) × ℕ ↦ ((List.range x.1.1.1.2.2.1).map fun t ↦
            (x.1.1.1.2.2.2.2.getD t []).getD x.1.2 0 * (x.1.1.2.2.getD t []).getD x.2 0).sum)
          encWIJ encIntBin := by
        refine intBin_sum.comp
          (mapWithInput (unary_range' (hw_k.comp (fst encWI encUnary).fst')) ?_)
        have hut := listGetDWithInput (hw_u2.comp ((fst encWIJ encUnary).fst').fst')
          (snd encWIJ encUnary) ([] : List ℤ)
        have huti := listGetDWithInput hut ((fst encWIJ encUnary).fst').snd' (0 : ℤ)
        have hGt := listGetDWithInput (hw_G.comp ((fst encWIJ encUnary).fst').fst')
          (snd encWIJ encUnary) ([] : List ℤ)
        have hGtj := listGetDWithInput hGt (fst encWIJ encUnary).snd' (0 : ℤ)
        exact intBin_mul' huti hGtj
      exact intBin_ediv' hsum (hw_Δ2Z.comp (fst encWI encUnary).fst')
    exact (optionSome IntEqSol.enc).comp (IntEqSol.enc_mk_polyTime hw_k hz0 hK)
  exact optionElimWithInput hmod (const none) hlift

/-- `solveIntEqSystem` is computable in polynomial time on multi-tape Turing machines. -/
theorem solveIntEqSystem_poly :
    ComputableInPolyTime (fun p : IntTable × List ℤ ↦ solveIntEqSystem p.1 p.2)
      (encPair IntTable.enc (encList encIntBin)) (encOption IntEqSol.enc) := by
  let encIn := encPair IntTable.enc (encList encIntBin)
  have hM : ComputableInPolyTime (fun p : IntTable × List ℤ ↦ intTableToRatTable p.1)
      encIn RatTable.enc := intTableToRatTable_poly.comp (fst _ _)
  have hfQ : ComputableInPolyTime (fun p : IntTable × List ℤ ↦ p.2.map fun z : ℤ ↦ (z : ℚ))
      encIn (encList encRat) :=
    mapWithInput (snd _ _) (rat_intCast.comp (snd encIn encIntBin))
  have hsol : ComputableInPolyTime
      (fun p : IntTable × List ℤ ↦
        (ratSolve ⟨intTableToRatTable p.1, p.2.map (Int.cast : ℤ → ℚ)⟩).solution)
      encIn (encOption (encList encRat)) :=
    LinearSolveResult.enc_solution_polyTime
      (ratSolve_computableInPolyTime.comp (LinearSystemInput.enc_mk_polyTime hM hfQ))
  have hcomp : ComputableInPolyTime
      (fun q : (IntTable × List ℤ) × List ℚ ↦
        intEqFinish (intEqBuildModInput (intEqScaleP0U (intEqPrep q))))
      (encPair encIn (encList encRat)) (encOption IntEqSol.enc) :=
    intEqFinish_poly.comp (intEqBuildModInput_poly.comp (intEqScaleP0U_poly.comp intEqPrep_poly))
  have hfull := optionElimWithInput hsol (const none)
    (body := fun p zRat ↦ intEqFinish (intEqBuildModInput (intEqScaleP0U (intEqPrep (p, zRat)))))
    hcomp
  have hfun : (fun p : IntTable × List ℤ ↦ solveIntEqSystem p.1 p.2) =
      fun p : IntTable × List ℤ ↦
        Option.elim (ratSolve ⟨intTableToRatTable p.1, p.2.map (Int.cast : ℤ → ℚ)⟩).solution none
          fun zRat ↦ intEqFinish (intEqBuildModInput (intEqScaleP0U (intEqPrep (p, zRat)))) := by
    funext ⟨E, f⟩
    unfold solveIntEqSystem
    dsimp only
    cases h : (ratSolve ⟨intTableToRatTable E, f.map (Int.cast : ℤ → ℚ)⟩).solution with
    | none => rfl
    | some zRat =>
      simp only [Option.elim_some, intEqFinish, intEqBuildModInput, intEqScaleP0U, intEqPrep]
  rwa [hfun]

end SolveIntEqSystem

end Papers.arxiv_2409_03681
