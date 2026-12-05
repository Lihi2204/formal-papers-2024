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

public import Papers.arxiv_2410_14272.LenstraLatticeDefs
public import CslibFrontier.Algorithms.LatticeReduction.Potential
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Matrix Inversion, Gram Metric Embedding, and Gram–Schmidt Correctness

Establishes the linear-algebraic foundations for `LenstraLatticeProof.lean`:

1. Conversions between list tables/vectors and `Matrix (Fin p) (Fin p)` / `Fin p → _`.
2. `invertIntMatRat_spec`, `invertIntMatRat_entry_bounds`, and `invertIntMatRat_unimodular_int`
   via `Cslib.LinearAlgebra.ratSolve_spec` and `ratSolve_entry_bounds`.
3. `clearRatMatDenoms_spec`: exact identity `G0_real = (M_H / S) • Q⁻¹`, positive definiteness,
   coordinate lower bound `(u c)² ≤ diagAbsSum p Qint * (uᵀ G0 u)`, and bit-length bound.
4. `gramEmbedding` via `CFC.sqrt G0_real`: isometric embedding into `EuclideanSpace ℝ (Fin p)`
   with `HasIntegralGram` and `gramSchmidtG0_spec`.
-/

public section

namespace Papers.arxiv_2410_14272

open Matrix Cslib Cslib.LinearAlgebra InnerProductSpace
open Cslib.Algorithms.LatticeReduction Mathlib.Tactic.Matrix
open scoped MatrixOrder

/-! ### List-to-matrix conversions and exact arithmetic bridges -/

/-- Interpret a `p × p` integer row table as `Matrix (Fin p) (Fin p) ℤ`. -/
@[expose] def toIntMat (p : ℕ) (M : List (List ℤ)) : Matrix (Fin p) (Fin p) ℤ :=
  Matrix.of fun i j => rowEntry M i.val j.val

/-- Interpret a `p × p` rational row table as `Matrix (Fin p) (Fin p) ℚ`. -/
@[expose] def toRatMat (p : ℕ) (R : List (List ℚ)) : Matrix (Fin p) (Fin p) ℚ :=
  Matrix.of fun i j => (R.getD i.val []).getD j.val 0

/-- Interpret a length-`p` integer list as `Fin p → ℤ`. -/
@[expose] def toIntVec (p : ℕ) (v : List ℤ) : Fin p → ℤ :=
  fun i => v.getD i.val 0

/-- Interpret a length-`p` rational list as `Fin p → ℚ`. -/
@[expose] def toRatVec (p : ℕ) (v : List ℚ) : Fin p → ℚ :=
  fun i => v.getD i.val 0

/-- A `p × p` integer row table is unimodular if it has shape `p × p` and unit determinant. -/
@[expose] def IsUnimodular (p : ℕ) (U : List (List ℤ)) : Prop :=
  IsTableShape p p U ∧ IsUnit (toIntMat p U).det

theorem ratListSum_map_range (p : ℕ) (f : ℕ → ℚ) :
    ratListSum ((List.range p).map f) = ∑ i : Fin p, f i.val := by
  rw [ratListSum_eq_sum]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

theorem natListSum_map_range (p : ℕ) (f : ℕ → ℕ) :
    natListSum ((List.range p).map f) = ∑ i : Fin p, f i.val := by
  rw [natListSum_eq_sum]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

theorem ratDotProduct_eq (p : ℕ) (u v : List ℚ) :
    ratDotProduct p u v = toRatVec p u ⬝ᵥ toRatVec p v := by
  rw [ratDotProduct_eq_sum]; unfold dotProduct toRatVec
  exact ratListSum_map_range p fun i => u.getD i 0 * v.getD i 0

theorem ratMatVecInt_getD (p : ℕ) (G : List (List ℤ)) (x : List ℚ) (i : Fin p) :
    (ratMatVecInt p G x).getD i.val 0 =
      ((toIntMat p G).map (Int.cast : ℤ → ℚ) *ᵥ toRatVec p x) i := by
  rw [ratMatVecInt_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    Option.map_some, Option.getD_some, ratListSum_map_range]
  simp [mulVec, dotProduct, toIntMat, toRatVec]

theorem ratQuadFormInt_eq (p : ℕ) (G : List (List ℤ)) (x y : List ℚ) :
    ratQuadFormInt p G x y =
      toRatVec p x ⬝ᵥ ((toIntMat p G).map (Int.cast : ℤ → ℚ) *ᵥ toRatVec p y) := by
  rw [ratQuadFormInt_eq_dot]
  rw [ratDotProduct_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [toRatVec, ratMatVecInt_getD]

theorem intDotProduct_eq (p : ℕ) (u v : List ℤ) :
    ListMatrix.dotProduct p u v = toIntVec p u ⬝ᵥ toIntVec p v := by
  rw [ListMatrix.dotProduct_eq_sum_map_range, dotProduct]
  dsimp only [toIntVec]
  rw [Fin.sum_univ_eq_sum_range (fun i => u.getD i 0 * v.getD i 0)]
  induction p with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

theorem intMatVec_getD_eq (p : ℕ) (G : List (List ℤ)) (v : List ℤ) (i : Fin p) :
    (intMatVec p G v).getD i.val 0 = (toIntMat p G *ᵥ toIntVec p v) i := by
  rw [intMatVec_getD p G v i.isLt]
  rfl

theorem intQuadFormBilin_eq (p : ℕ) (G : List (List ℤ)) (u v : List ℤ) :
    intQuadFormBilin p G u v = toIntVec p u ⬝ᵥ (toIntMat p G *ᵥ toIntVec p v) := by
  rw [intQuadFormBilin_eq_dot]
  rw [intDotProduct_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [toIntVec, intMatVec_getD_eq]

theorem toIntMat_identity (p : ℕ) : toIntMat p (identityIntTable p) = 1 := by
  ext i j
  simp only [toIntMat, Matrix.of_apply, identityIntTable_eq,
    rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, Matrix.one_apply, Fin.ext_iff]

theorem isUnimodular_identity (p : ℕ) : IsUnimodular p (identityIntTable p) := by
  refine ⟨isTableShape_tabulateTable _ _ _, ?_⟩
  rw [toIntMat_identity, Matrix.det_one]
  exact isUnit_one

theorem toIntMat_subIntRow (p : ℕ) (U : List (List ℤ)) (i j : Fin p) (r : ℤ) :
    toIntMat p (subIntRow p U i.val j.val r) =
      (toIntMat p U).updateRow i (toIntMat p U i - r • toIntMat p U j) := by
  ext a b
  simp only [toIntMat, Matrix.of_apply, subIntRow_eq, rowEntry_tabulateTable_of_lt _ a.isLt b.isLt,
    Matrix.updateRow_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : a = i
  · subst h; simp
  · have hval : a.val ≠ i.val := fun hv => h (Fin.ext hv)
    simp [h, hval]

theorem isUnimodular_subIntRow {p : ℕ} {U : List (List ℤ)} (hU : IsUnimodular p U)
    {i j : Fin p} (hij : j ≠ i) (r : ℤ) : IsUnimodular p (subIntRow p U i.val j.val r) := by
  refine ⟨isTableShape_tabulateTable _ _ _, ?_⟩
  rw [toIntMat_subIntRow, sub_eq_add_neg, ← neg_smul, Matrix.det_updateRow_add_smul_self _ hij.symm]
  exact hU.2

theorem toIntMat_swapIntRows (p : ℕ) (U : List (List ℤ)) (i j : Fin p) :
    toIntMat p (swapIntRows p U i.val j.val) = (toIntMat p U).submatrix (Equiv.swap i j) id := by
  ext a b
  simp only [toIntMat, Matrix.of_apply, swapIntRows_eq,
    rowEntry_tabulateTable_of_lt _ a.isLt b.isLt,
    Matrix.submatrix_apply, id_eq, Equiv.swap_apply_def]
  by_cases ha : a = i
  · subst ha; simp
  · by_cases hb : a = j
    · subst hb
      have hji : a.val ≠ i.val := fun hv => ha (Fin.ext hv)
      simp [ha, hji]
    · have hai : a.val ≠ i.val := fun hv => ha (Fin.ext hv)
      have haj : a.val ≠ j.val := fun hv => hb (Fin.ext hv)
      simp [ha, hb, hai, haj]

theorem isUnimodular_swapIntRows {p : ℕ} {U : List (List ℤ)} (hU : IsUnimodular p U)
    (i j : Fin p) : IsUnimodular p (swapIntRows p U i.val j.val) := by
  refine ⟨isTableShape_tabulateTable _ _ _, ?_⟩
  rw [toIntMat_swapIntRows, Matrix.det_permute]
  by_cases h : i = j
  · subst h; simpa using hU.2
  · rw [Equiv.Perm.sign_swap h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
    exact hU.2.neg

/-! ### Exact rational matrix inversion via `ratSolve` -/

private theorem intMatToRatTable_entry (p : ℕ) (M : List (List ℤ)) {i j : ℕ}
    (hi : i < p) (hj : j < p) :
    (intMatToRatTable p M).entry i j = (rowEntry M i j : ℚ) := by
  simp only [Cslib.RowTable.entry, intMatToRatTable_rows, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

private theorem intMatToRatTable_toMatrix (p : ℕ) (M : List (List ℤ)) :
    (intMatToRatTable p M).toMatrix = (toIntMat p M).map (Int.cast : ℤ → ℚ) := by
  ext i j
  exact intMatToRatTable_entry p M i.isLt j.isLt

/-- `invertIntMatRat p M` computes the exact rational inverse of any invertible `p × p` integer
matrix `M`, with Bareiss–Jordan entry magnitude and denominator bounds. -/
theorem invertIntMatRat_spec (p : ℕ) (M : List (List ℤ))
    (hinv : IsUnit ((toIntMat p M).map (Int.cast : ℤ → ℚ)).det) :
    let MQ := (toIntMat p M).map (Int.cast : ℤ → ℚ)
    let R := invertIntMatRat p M
    toRatMat p R = MQ⁻¹ ∧ MQ * toRatMat p R = 1 ∧ toRatMat p R * MQ = 1 := by
  intro MQ R
  have hcol : ∀ j : Fin p,
      MQ *ᵥ (fun i : Fin p => (R.getD i.val []).getD j.val 0) = Pi.single j 1 := by
    intro j
    let rhs : List ℚ := (List.range p).map fun i => if i = j.val then (1 : ℚ) else 0
    let sys : LinearSystemInput := { matrix := intMatToRatTable p M, rhs := rhs }
    have hspec := ratSolve_spec sys
    dsimp only [sys] at hspec
    have hA_eq : (intMatToRatTable p M).toMatrix = MQ := intMatToRatTable_toMatrix p M
    have hb_eq : (fun i : Fin p => rhs.getD i.val 0) = Pi.single j 1 := by
      funext i
      simp only [rhs, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.isLt, Option.map_some, Option.getD_some, Pi.single_apply, Fin.ext_iff]
    have hex : ∃ x : Fin (intMatToRatTable p M).numCols → ℚ,
        (intMatToRatTable p M).toMatrix *ᵥ x = fun i => rhs.getD i.val 0 := by
      let x0 : Fin p → ℚ := MQ⁻¹ *ᵥ Pi.single j 1
      refine ⟨x0, ?_⟩
      change (intMatToRatTable p M).toMatrix *ᵥ x0 = fun i : Fin p => rhs.getD i.val 0
      rw [hA_eq, hb_eq]
      change MQ *ᵥ x0 = Pi.single j 1
      dsimp only [x0]
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv MQ hinv, one_mulVec]
    cases hsol : (ratSolve sys).solution with
    | none => exact absurd (hspec.2.mp hsol) (not_not.mpr hex)
    | some x =>
      have hx : (intMatToRatTable p M).toMatrix *ᵥ (fun i : Fin p => x.getD i.val 0) =
          fun i : Fin p => rhs.getD i.val 0 := (hspec.1 x hsol).2
      rw [hA_eq, hb_eq] at hx
      have hRj : (fun i : Fin p => (R.getD i.val []).getD j.val 0) =
          fun i : Fin p => x.getD i.val 0 := by
        funext i
        simp only [R, invertIntMatRat_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
        change ((ratSolve sys).solution.getD []).getD i.val 0 = x.getD i.val 0
        rw [hsol, Option.getD_some]
      rw [hRj]; exact hx
  have hmulR : MQ * toRatMat p R = 1 := by
    ext i j
    have hj := congrFun (hcol j) i
    simp only [Matrix.mul_apply, toRatMat, Matrix.of_apply, Matrix.one_apply]
    simpa [mulVec, dotProduct, Pi.single_apply, eq_comm] using hj
  have hmulL : toRatMat p R * MQ = 1 := mul_eq_one_comm.mp hmulR
  have heq : toRatMat p R = MQ⁻¹ := by
    calc toRatMat p R = toRatMat p R * 1 := (Matrix.mul_one _).symm
      _ = toRatMat p R * (MQ * MQ⁻¹) := by rw [Matrix.mul_nonsing_inv MQ hinv]
      _ = (toRatMat p R * MQ) * MQ⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * MQ⁻¹ := by rw [hmulL]
      _ = MQ⁻¹ := Matrix.one_mul _
  exact ⟨heq, hmulR, hmulL⟩

/-- Entry magnitude and denominator bounds for `invertIntMatRat p M` via `ratSolve_entry_bounds`. -/
theorem invertIntMatRat_entry_bounds (p b : ℕ) (M : List (List ℤ))
    (hinv : IsUnit ((toIntMat p M).map (Int.cast : ℤ → ℚ)).det)
    (hM : ∀ i j, i < p → j < p → (rowEntry M i j).natAbs ≤ 2 ^ b) :
    let B := stageEntryBound p (p + 1) (2 ^ ((p + 2) * b))
    ∀ i j, i < p → j < p →
      (((invertIntMatRat p M).getD i []).getD j 0).num.natAbs ≤ B ∧
      (((invertIntMatRat p M).getD i []).getD j 0).den ≤ B := by
  intro B i j hi hj
  let rhs : List ℚ := (List.range p).map fun r => if r = j then (1 : ℚ) else 0
  let sys : LinearSystemInput := { matrix := intMatToRatTable p M, rhs := rhs }
  have hspec := ratSolve_spec sys
  dsimp only [sys] at hspec
  have hA_eq : (intMatToRatTable p M).toMatrix = (toIntMat p M).map (Int.cast : ℤ → ℚ) :=
    intMatToRatTable_toMatrix p M
  have hex : ∃ x : Fin (intMatToRatTable p M).numCols → ℚ,
      (intMatToRatTable p M).toMatrix *ᵥ x = fun r => rhs.getD r.val 0 := by
    let x0 : Fin p → ℚ :=
      ((toIntMat p M).map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun r : Fin p => rhs.getD r.val 0)
    refine ⟨x0, ?_⟩
    change (intMatToRatTable p M).toMatrix *ᵥ x0 = fun r : Fin p => rhs.getD r.val 0
    rw [hA_eq]
    change ((toIntMat p M).map (Int.cast : ℤ → ℚ)) *ᵥ x0 = fun r : Fin p => rhs.getD r.val 0
    dsimp only [x0]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hinv, one_mulVec]
  cases hsol : (ratSolve sys).solution with
  | none => exact absurd (hspec.2.mp hsol) (not_not.mpr hex)
  | some x =>
    have hlen : x.length = p := (hspec.1 x hsol).1
    have hbd := ratSolve_entry_bounds sys (b := b)
      (fun r c => by
        have hrc : sys.matrix.toMatrix r c = (rowEntry M r.val c.val : ℚ) :=
          intMatToRatTable_entry p M r.isLt c.isLt
        rw [hrc, Rat.num_intCast, Rat.den_intCast]
        exact ⟨hM r.val c.val r.isLt c.isLt, Nat.one_le_two_pow⟩)
      (fun r => by
        have hr_lt : r.val < p := r.isLt
        have hr : sys.rhs.getD r.val 0 = if r.val = j then (1 : ℚ) else 0 := by
          simp only [sys, rhs, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hr_lt, Option.map_some, Option.getD_some]
        rw [hr]; split_ifs <;> simp [Nat.one_le_two_pow])
    simp only [sys, intMatToRatTable_numRows, intMatToRatTable_numCols] at hbd
    have hxi : x.getD i 0 ∈ x := by
      have hi' : i < x.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact List.getElem_mem hi'
    have hRij : ((invertIntMatRat p M).getD i []).getD j 0 = x.getD i 0 := by
      simp only [invertIntMatRat_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]
      change ((ratSolve sys).solution.getD []).getD i 0 = x.getD i 0
      rw [hsol, Option.getD_some]
    rw [hRij]
    exact hbd x hsol (x.getD i 0) hxi

/-- For any unimodular integer matrix `U`, taking numerators of `(invertIntMatRat p U)ᵀ` recovers
the exact integer dual matrix `V` with `U * Vᵀ = 1` and `Uᵀ * V = 1`. -/
theorem invertIntMatRat_unimodular_dual {p : ℕ} {U : List (List ℤ)} (hU : IsUnimodular p U) :
    let Uinv := invertIntMatRat p U
    let V := tabulateTable p p fun i j => ((Uinv.getD j []).getD i 0).num
    IsTableShape p p V ∧
    toIntMat p U * (toIntMat p V)ᵀ = 1 ∧
    (toIntMat p U)ᵀ * toIntMat p V = 1 := by
  intro Uinv V
  have hUQ_det : IsUnit ((toIntMat p U).map (Int.cast : ℤ → ℚ)).det := by
    have hdet : ((toIntMat p U).map (Int.cast : ℤ → ℚ)).det = ((toIntMat p U).det : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) (toIntMat p U)).symm
    rw [hdet]
    exact hU.2.map (Int.castRingHom ℚ)
  obtain ⟨hRinv, _, _⟩ := invertIntMatRat_spec p U hUQ_det
  set UI := (toIntMat p U)⁻¹
  have hUI_mul : toIntMat p U * UI = 1 := Matrix.mul_nonsing_inv (toIntMat p U) hU.2
  have hUI_cast : toRatMat p Uinv = UI.map (Int.cast : ℤ → ℚ) := by
    have hmul : (toIntMat p U).map (Int.cast : ℤ → ℚ) * UI.map (Int.cast : ℤ → ℚ) = 1 := by
      have h1 : ((Int.castRingHom ℚ).mapMatrix (toIntMat p U * UI)) =
          (Int.castRingHom ℚ).mapMatrix 1 := congrArg _ hUI_mul
      simpa [map_mul, map_one] using h1
    have hleft : toRatMat p Uinv * (toIntMat p U).map (Int.cast : ℤ → ℚ) = 1 :=
      (invertIntMatRat_spec p U hUQ_det).2.2
    calc toRatMat p Uinv = toRatMat p Uinv * 1 := (Matrix.mul_one _).symm
      _ = toRatMat p Uinv * ((toIntMat p U).map (Int.cast : ℤ → ℚ) *
            UI.map (Int.cast : ℤ → ℚ)) := by rw [hmul]
      _ = (toRatMat p Uinv * (toIntMat p U).map (Int.cast : ℤ → ℚ)) *
            UI.map (Int.cast : ℤ → ℚ) := (Matrix.mul_assoc _ _ _).symm
      _ = UI.map (Int.cast : ℤ → ℚ) := by rw [hleft, Matrix.one_mul]
  have hV_eq : toIntMat p V = UIᵀ := by
    ext i j
    simp only [toIntMat, Matrix.of_apply, V, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt,
      Matrix.transpose_apply]
    have hij := congrFun (congrFun hUI_cast j) i
    simp only [toRatMat, Matrix.of_apply, Matrix.map_apply] at hij
    rw [hij, Rat.num_intCast]
  refine ⟨isTableShape_tabulateTable _ _ _, ?_, ?_⟩
  · rw [hV_eq, Matrix.transpose_transpose]
    exact hUI_mul
  · rw [hV_eq, ← Matrix.transpose_mul, mul_eq_one_comm.mp hUI_mul, Matrix.transpose_one]

/-! ### Exact denominator clearing and Gram-metric embedding -/

/-- Exact specification of `clearRatMatDenoms` on `invertIntMatRat p Qint`: `M_H > 0`,
`G0_real = (M_H / S) • Q⁻¹` is positive definite, and `(u c)² ≤ diagAbsSum p Qint * (uᵀ G0 u)`. -/
theorem clearRatMatDenoms_spec {p S : ℕ} (hS : 0 < S) {Qint : List (List ℤ)}
    (hpd : (toRealMat p S Qint).PosDef) :
    let Qinv := invertIntMatRat p Qint
    let M_H := (clearRatMatDenoms p Qinv).1
    let G0 := (clearRatMatDenoms p Qinv).2
    let G0R : Matrix (Fin p) (Fin p) ℝ := (toIntMat p G0).map (Int.cast : ℤ → ℝ)
    0 < M_H ∧
    IsTableShape p p G0 ∧
    G0R = ((M_H : ℝ) / (S : ℝ)) • (toRealMat p S Qint)⁻¹ ∧
    G0R.PosDef ∧
    (∀ u : Fin p → ℝ, ∀ c : Fin p, (u c) ^ 2 ≤ (diagAbsSum p Qint : ℝ) * (u ⬝ᵥ (G0R *ᵥ u))) := by
  intro Qinv M_H G0 G0R
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hQintR : ((toIntMat p Qint).map (Int.cast : ℤ → ℝ)) = (S : ℝ) • toRealMat p S Qint := by
    ext i j
    simp only [Matrix.map_apply, toIntMat, Matrix.of_apply, Matrix.smul_apply, toRealMat_apply,
      smul_eq_mul, mul_div_cancel₀ _ hSR.ne']
  have hQintR_pd : ((toIntMat p Qint).map (Int.cast : ℤ → ℝ)).PosDef := by
    rw [hQintR]; exact hpd.smul hSR
  have hQintQ_det : IsUnit ((toIntMat p Qint).map (Int.cast : ℤ → ℚ)).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hR0 : ((toIntMat p Qint).map (Int.cast : ℤ → ℝ)).det = 0 := by
      have hmap : ((toIntMat p Qint).map (Int.cast : ℤ → ℝ)) =
          (Rat.castHom ℝ).mapMatrix ((toIntMat p Qint).map (Int.cast : ℤ → ℚ)) := by
        ext i j; simp
      rw [hmap, ← RingHom.map_det (Rat.castHom ℝ), h0, map_zero]
    exact hQintR_pd.det_pos.ne' hR0
  obtain ⟨_, hQinv_mul, _⟩ := invertIntMatRat_spec p Qint hQintQ_det
  have hMH_pos : 0 < M_H := by
    refine natListProd_pos_of_pos fun x hx => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact natListProd_pos_of_pos fun y hy => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact Rat.den_pos _
  have hdvd : ∀ i j : Fin p, ((Qinv.getD i.val []).getD j.val 0).den ∣ M_H := fun i j => by
    have hrow_dvd : ((Qinv.getD i.val []).getD j.val 0).den ∣
        natListProd ((List.range p).map fun c => ((Qinv.getD i.val []).getD c 0).den) :=
      dvd_natListProd_of_mem (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
    have hprod_dvd : natListProd ((List.range p).map fun c => ((Qinv.getD i.val []).getD c 0).den) ∣
        M_H :=
      dvd_natListProd_of_mem (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    exact dvd_trans hrow_dvd hprod_dvd
  have hG0_Q : (toIntMat p G0).map (Int.cast : ℤ → ℚ) = (M_H : ℚ) • toRatMat p Qinv := by
    ext i j
    simp only [Matrix.map_apply, toIntMat, Matrix.of_apply, G0, clearRatMatDenoms_eq,
      rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, Matrix.smul_apply, toRatMat, smul_eq_mul]
    set q := (Qinv.getD i.val []).getD j.val 0
    obtain ⟨e, he⟩ := hdvd i j
    change ((q.num * ((M_H / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (M_H : ℚ) * q
    rw [he, Nat.mul_div_cancel_left e q.den_pos]
    push_cast
    linear_combination -(e : ℚ) * Rat.mul_den_eq_num q
  have hG0R_mul : ((toIntMat p Qint).map (Int.cast : ℤ → ℝ)) * G0R = (M_H : ℝ) • 1 := by
    have hmulQ : ((toIntMat p Qint).map (Int.cast : ℤ → ℚ)) *
        ((toIntMat p G0).map (Int.cast : ℤ → ℚ)) = (M_H : ℚ) • 1 := by
      rw [hG0_Q, Matrix.mul_smul, hQinv_mul]
    have hmap := congrArg ((Rat.castHom ℝ).mapMatrix) hmulQ
    have hL : (Rat.castHom ℝ).mapMatrix (((toIntMat p Qint).map (Int.cast : ℤ → ℚ)) *
        ((toIntMat p G0).map (Int.cast : ℤ → ℚ))) =
        ((toIntMat p Qint).map (Int.cast : ℤ → ℝ)) * G0R := by
      rw [map_mul]
      congr 1
    rw [hL] at hmap
    have hR : (Rat.castHom ℝ).mapMatrix ((M_H : ℚ) • (1 : Matrix (Fin p) (Fin p) ℚ)) =
        (M_H : ℝ) • 1 := by
      ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    rw [hR] at hmap
    exact hmap
  have hG0R_eq : G0R = ((M_H : ℝ) / (S : ℝ)) • (toRealMat p S Qint)⁻¹ := by
    have hQinv_mulR : (toRealMat p S Qint)⁻¹ * (toRealMat p S Qint) = 1 :=
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hpd.isUnit)
    have hmul' : (toRealMat p S Qint) * G0R = ((M_H : ℝ) / (S : ℝ)) • 1 := by
      rw [hQintR, Matrix.smul_mul] at hG0R_mul
      have hinvS := congrArg ((S : ℝ)⁻¹ • ·) hG0R_mul
      simpa [smul_smul, inv_mul_cancel₀ hSR.ne', div_eq_inv_mul] using hinvS
    calc G0R = 1 * G0R := (Matrix.one_mul _).symm
      _ = ((toRealMat p S Qint)⁻¹ * toRealMat p S Qint) * G0R := by rw [hQinv_mulR]
      _ = (toRealMat p S Qint)⁻¹ * (toRealMat p S Qint * G0R) := Matrix.mul_assoc _ _ _
      _ = (toRealMat p S Qint)⁻¹ * (((M_H : ℝ) / (S : ℝ)) • 1) := by rw [hmul']
      _ = ((M_H : ℝ) / (S : ℝ)) • (toRealMat p S Qint)⁻¹ := by
          rw [Matrix.mul_smul, Matrix.mul_one]
  have hMHR : (0 : ℝ) < (M_H : ℝ) := Nat.cast_pos.mpr hMH_pos
  have hG0R_pd : G0R.PosDef := by
    rw [hG0R_eq]; exact hpd.inv.smul (div_pos hMHR hSR)
  have hcoord : ∀ u : Fin p → ℝ, ∀ c : Fin p,
      (u c) ^ 2 ≤ (diagAbsSum p Qint : ℝ) * (u ⬝ᵥ (G0R *ᵥ u)) := by
    intro u c
    have hd_pos : (0 : ℝ) < (diagAbsSum p Qint : ℝ) := by
      rw [diagAbsSum_eq]; positivity
    have htr_le : ((toIntMat p Qint).map (Int.cast : ℤ → ℝ)).trace ≤ (diagAbsSum p Qint : ℝ) := by
      rw [diagAbsSum_eq]
      rw [natListSum_map_range, Matrix.trace]
      push_cast
      have hsum : ∑ i : Fin p, (rowEntry Qint i.val i.val : ℝ) ≤
          ∑ i : Fin p, |(rowEntry Qint i.val i.val : ℝ)| :=
        Finset.sum_le_sum fun i _ => le_abs_self _
      simpa [toIntMat] using hsum.trans (by linarith)
    have hD_pd : ((diagAbsSum p Qint : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · ext a b; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
      · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
        exact mul_pos hd_pos (lt_of_lt_of_le (mul_self_pos.mpr hj)
          (Finset.single_le_sum (fun l _ => mul_self_nonneg (x l)) (Finset.mem_univ j)))
    have hQleD : ∀ v : Fin p → ℝ,
        v ⬝ᵥ (((toIntMat p Qint).map (Int.cast : ℤ → ℝ)) *ᵥ v) ≤
        v ⬝ᵥ (((diagAbsSum p Qint : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ v) := fun v => by
      have h1 := posDef_quadForm_le_trace hQintR_pd v
      have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun l _ => mul_self_nonneg (v l)
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using
        h1.trans (mul_le_mul_of_nonneg_right htr_le hvv)
    have hinv := posDef_inv_le_inv hQintR_pd hD_pd hQleD u
    have hDinv : ((diagAbsSum p Qint : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
        (diagAbsSum p Qint : ℝ)⁻¹ • 1 := by
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hd_pos.ne', one_smul]
    have hQint_inv : ((toIntMat p Qint).map (Int.cast : ℤ → ℝ))⁻¹ =
        (S : ℝ)⁻¹ • (toRealMat p S Qint)⁻¹ := by
      rw [hQintR]
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hSR.ne', one_smul]
      exact Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hpd.isUnit)
    rw [hDinv, hQint_inv, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      inv_mul_le_iff₀ hd_pos] at hinv
    have h1_le_MH : (1 : ℝ) ≤ (M_H : ℝ) := by exact_mod_cast hMH_pos
    have hq_nn : 0 ≤ u ⬝ᵥ ((toRealMat p S Qint)⁻¹ *ᵥ u) := by
      simpa using hpd.inv.posSemidef.dotProduct_mulVec_nonneg u
    have hG0_ge : (S : ℝ)⁻¹ * (u ⬝ᵥ ((toRealMat p S Qint)⁻¹ *ᵥ u)) ≤ u ⬝ᵥ (G0R *ᵥ u) := by
      rw [hG0R_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right h1_le_MH (mul_nonneg (inv_nonneg.mpr hSR.le) hq_nn)
      linarith
    have hc_le : (u c) ^ 2 ≤ u ⬝ᵥ u := by
      simpa [sq, dotProduct] using Finset.single_le_sum (fun l _ => mul_self_nonneg (u l))
        (Finset.mem_univ c)
    exact hc_le.trans (hinv.trans (mul_le_mul_of_nonneg_left hG0_ge hd_pos.le))
  exact ⟨hMH_pos, isTableShape_tabulateTable _ _ _, hG0R_eq, hG0R_pd, hcoord⟩

/-! ### Isometric Gram-metric embedding and `gramSchmidtG0_spec` -/

/-- Embed `v : Fin p → ℝ` into `EuclideanSpace ℝ (Fin p)` via `x ↦ S_G *ᵥ x`. -/
@[expose] noncomputable def embedG {p : ℕ} (SG : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (SG *ᵥ v)

/-- Embedded rows of an integer table `U` under the square-root Gram matrix `SG`. -/
@[expose] noncomputable def basisVec {p : ℕ} (SG : Matrix (Fin p) (Fin p) ℝ) (U : List (List ℤ)) :
    Fin p → EuclideanSpace ℝ (Fin p) :=
  fun i => embedG SG fun c => (rowEntry U i.val c.val : ℝ)

theorem embedG_add {p : ℕ} (SG : Matrix (Fin p) (Fin p) ℝ) (x y : Fin p → ℝ) :
    embedG SG (x + y) = embedG SG x + embedG SG y := by
  ext i; simp [embedG, mulVec_add]

theorem embedG_sub {p : ℕ} (SG : Matrix (Fin p) (Fin p) ℝ) (x y : Fin p → ℝ) :
    embedG SG (x - y) = embedG SG x - embedG SG y := by
  ext i; simp [embedG, mulVec_sub]

theorem embedG_smul {p : ℕ} (SG : Matrix (Fin p) (Fin p) ℝ) (r : ℝ) (x : Fin p → ℝ) :
    embedG SG (r • x) = r • embedG SG x := by
  ext i; simp [embedG, mulVec_smul]

theorem embedG_sum {p : ℕ} {ι : Type*} (SG : Matrix (Fin p) (Fin p) ℝ) (s : Finset ι)
    (f : ι → Fin p → ℝ) :
    embedG SG (∑ i ∈ s, f i) = ∑ i ∈ s, embedG SG (f i) := by
  ext k
  simp only [embedG, WithLp.ofLp_sum, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

theorem inner_embedG {p : ℕ} {G0R SG : Matrix (Fin p) (Fin p) ℝ}
    (hST : SGᵀ = SG) (hSS : SG * SG = G0R) (x y : Fin p → ℝ) :
    inner ℝ (embedG SG x) (embedG SG y) = x ⬝ᵥ (G0R *ᵥ y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [embedG, star_trivial]
  rw [dotProduct_mulVec, ← mulVec_transpose, hST, mulVec_mulVec, hSS, dotProduct_comm]

theorem norm_sq_embedG {p : ℕ} {G0R SG : Matrix (Fin p) (Fin p) ℝ}
    (hST : SGᵀ = SG) (hSS : SG * SG = G0R) (x : Fin p → ℝ) :
    ‖embedG SG x‖ ^ 2 = x ⬝ᵥ (G0R *ᵥ x) := by
  rw [← real_inner_self_eq_norm_sq, inner_embedG hST hSS]

theorem hasIntegralGram_basisVec {p : ℕ} {G0 : List (List ℤ)} {SG : Matrix (Fin p) (Fin p) ℝ}
    (hST : SGᵀ = SG) (hSS : SG * SG = (toIntMat p G0).map (Int.cast : ℤ → ℝ))
    (U : List (List ℤ)) : HasIntegralGram (basisVec SG U) := by
  intro i j
  refine ⟨(toIntMat p U i) ⬝ᵥ (toIntMat p G0 *ᵥ toIntMat p U j), ?_⟩
  rw [basisVec, basisVec, inner_embedG hST hSS]
  simp [dotProduct, mulVec, toIntMat]

theorem linearIndependent_basisVec {p : ℕ} {SG : Matrix (Fin p) (Fin p) ℝ}
    (hSG_det : SG.det ≠ 0) {U : List (List ℤ)} (hU : IsUnimodular p U) :
    LinearIndependent ℝ (basisVec SG U) := by
  have hUR_det : ((toIntMat p U).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have hdet : ((toIntMat p U).map (Int.cast : ℤ → ℝ)).det = ((toIntMat p U).det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) (toIntMat p U)).symm
    rw [hdet]
    exact (hU.2.map (Int.castRingHom ℝ)).ne_zero
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hvec : SG *ᵥ (∑ i : Fin p, g i • (fun c : Fin p => (rowEntry U i.val c.val : ℝ))) = 0 := by
    have h0 : embedG SG
        (∑ i : Fin p, g i • (fun c : Fin p => (rowEntry U i.val c.val : ℝ))) = 0 := by
      rw [embedG_sum]
      simpa [basisVec, embedG_smul] using hg
    ext c
    exact congrArg (fun w : EuclideanSpace ℝ (Fin p) => w c) h0
  have hsum0 : ∑ i : Fin p, g i • (fun c : Fin p => (rowEntry U i.val c.val : ℝ)) = 0 := by
    have hmul := congrArg (SG⁻¹ *ᵥ ·) hvec
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul SG (isUnit_iff_ne_zero.mpr hSG_det), one_mulVec,
      mulVec_zero] at hmul
  have hUT : ((toIntMat p U).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ g = 0 := by
    ext c
    have hc := congrFun hsum0 c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    simpa [mulVec, dotProduct, toIntMat, mul_comm] using hc
  have hUT_det : (((toIntMat p U).map (Int.cast : ℤ → ℝ))ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact hUR_det
  have hg0 : g = 0 := by
    have hmul := congrArg ((((toIntMat p U).map (Int.cast : ℤ → ℝ))ᵀ)⁻¹ *ᵥ ·) hUT
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hUT_det), one_mulVec,
      mulVec_zero] at hmul
  exact fun i => congrFun hg0 i

theorem basisVec_subIntRow {p : ℕ} (SG : Matrix (Fin p) (Fin p) ℝ) (U : List (List ℤ))
    (i j : Fin p) (r : ℤ) :
    basisVec SG (subIntRow p U i.val j.val r) =
      Function.update (basisVec SG U) i (basisVec SG U i - r • basisVec SG U j) := by
  funext a
  by_cases h : a = i
  · subst h
    simp only [basisVec, Function.update_self, ← Int.cast_smul_eq_zsmul ℝ, ← embedG_smul,
      ← embedG_sub]
    congr 1; funext c
    simp [subIntRow_eq, rowEntry_tabulateTable_of_lt _ a.isLt c.isLt]
  · have hval : a.val ≠ i.val := fun hv => h (Fin.ext hv)
    simp only [basisVec, Function.update_of_ne h]
    congr 1; funext c
    simp [subIntRow_eq, rowEntry_tabulateTable_of_lt _ a.isLt c.isLt, hval]

theorem basisVec_swapIntRows {p : ℕ} (SG : Matrix (Fin p) (Fin p) ℝ) (U : List (List ℤ))
    (i j : Fin p) :
    basisVec SG (swapIntRows p U i.val j.val) = basisVec SG U ∘ Equiv.swap i j := by
  funext a
  simp only [basisVec, Function.comp_apply, Equiv.swap_apply_def]
  congr 1; funext c
  rw [swapIntRows_eq, rowEntry_tabulateTable_of_lt _ a.isLt c.isLt]
  by_cases ha : a = i
  · subst ha; simp
  · by_cases hb : a = j
    · subst hb
      have hji : a.val ≠ i.val := fun hv => ha (Fin.ext hv)
      simp [ha, hji]
    · have hai : a.val ≠ i.val := fun hv => ha (Fin.ext hv)
      have haj : a.val ≠ j.val := fun hv => hb (Fin.ext hv)
      simp [ha, hb, hai, haj]

/-- Exactness of `gramSchmidtG0`: for any unimodular `U`, the rational vectors
`gramSchmidtG0 p G0 U` embed via `embedG SG` to `gramSchmidt ℝ (basisVec SG U)`. -/
theorem gramSchmidtG0_spec {p : ℕ} {G0 : List (List ℤ)} {SG : Matrix (Fin p) (Fin p) ℝ}
    (hG0_pd : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).PosDef)
    (hST : SGᵀ = SG) (hSS : SG * SG = (toIntMat p G0).map (Int.cast : ℤ → ℝ))
    {U : List (List ℤ)} (hU : IsUnimodular p U) (j : Fin p) :
    embedG SG (fun c : Fin p => (((gramSchmidtG0 p G0 U).getD j.val []).getD c.val 0 : ℝ)) =
      gramSchmidt ℝ (basisVec SG U) j := by
  set b := basisVec SG U
  have hSG_det : SG.det ≠ 0 := by
    intro h0
    have hdet : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).det = 0 := by
      rw [← hSS, Matrix.det_mul, h0, mul_zero]
    exact hG0_pd.det_pos.ne' hdet
  have hli : LinearIndependent ℝ b := linearIndependent_basisVec hSG_det hU
  have hrow_vec : ∀ r : Fin p, toIntVec p (U.getD r.val []) = toIntMat p U r := fun r => by
    funext c; rfl
  have hinner_b : ∀ m l : Fin p,
      (intQuadFormBilin p G0 (U.getD m.val []) (U.getD l.val []) : ℝ) = inner ℝ (b m) (b l) := by
    intro m l
    dsimp only [b]
    rw [intQuadFormBilin_eq, hrow_vec m, hrow_vec l, basisVec, basisVec, inner_embedG hST hSS]
    simp [dotProduct, mulVec, toIntMat]
  by_cases hj0 : j.val = 0
  · have hbot : gramSchmidt ℝ b j = b j := by
      rw [gramSchmidt_def]
      have hemp : Finset.Iio j = ∅ := by
        ext x
        simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
        omega
      simp [hemp]
    rw [hbot]
    have h0p : 0 < p := by omega
    simp only [gramSchmidtG0_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      hj0, List.getElem?_range h0p, Option.map_some, Option.getD_some, ↓reduceIte]
    congr 1; funext c
    simp only [List.getElem?_range c.isLt, Option.map_some, Option.getD_some,
      Rat.cast_intCast, hj0]
  · -- `j > 0`: `ratSolve` solves the `j × j` Gram system `Mj * cs = rhs`
    let Mj : RatTable := {
      numRows := j.val
      numCols := j.val
      rows := (List.range j.val).map fun m => (List.range j.val).map fun l =>
        (intQuadFormBilin p G0 (U.getD m []) (U.getD l []) : ℚ)
    }
    let rhs : List ℚ := (List.range j.val).map fun m =>
      (intQuadFormBilin p G0 (U.getD m []) (U.getD j.val []) : ℚ)
    let sys : LinearSystemInput := { matrix := Mj, rhs := rhs }
    have hMj_eq : Mj.toMatrix.map (Rat.cast : ℚ → ℝ) =
        Matrix.gram ℝ (b ∘ Fin.castLE j.isLt.le) := by
      ext m l
      have hm : m.val < j.val := m.isLt
      have hl : l.val < j.val := l.isLt
      change ((Mj.rows.getD m.val []).getD l.val 0 : ℝ) =
        inner ℝ (b (Fin.castLE j.isLt.le m)) (b (Fin.castLE j.isLt.le l))
      simp only [Mj, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
        List.getElem?_range hl, Option.map_some, Option.getD_some, Rat.cast_intCast]
      exact hinner_b ⟨m.val, hm.trans j.isLt⟩ ⟨l.val, hl.trans j.isLt⟩
    have hli_sub : LinearIndependent ℝ (b ∘ Fin.castLE j.isLt.le) :=
      hli.comp _ (Fin.castLE_injective j.isLt.le)
    have hMj_det : IsUnit Mj.toMatrix.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have hR0 : (Matrix.gram ℝ (b ∘ Fin.castLE j.isLt.le)).det = 0 := by
        have hdet : (Mj.toMatrix.map (Rat.cast : ℚ → ℝ)).det = (Mj.toMatrix.det : ℝ) := by
          simpa using (RingHom.map_det (Rat.castHom ℝ) Mj.toMatrix).symm
        rw [← hMj_eq, hdet, h0, Rat.cast_zero]
      exact (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mpr hli_sub hR0
    have hspec := ratSolve_spec sys
    dsimp only [sys] at hspec
    have hex : ∃ x : Fin Mj.numCols → ℚ, Mj.toMatrix *ᵥ x = fun m => rhs.getD m.val 0 := by
      refine ⟨Mj.toMatrix⁻¹ *ᵥ (fun m => rhs.getD m.val 0), ?_⟩
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv Mj.toMatrix hMj_det, one_mulVec]
    cases hsol : (ratSolve sys).solution with
    | none => exact absurd (hspec.2.mp hsol) (not_not.mpr hex)
    | some cs =>
      have hcs_eq := (hspec.1 cs hsol).2
      have hv_eq : embedG SG (fun c : Fin p =>
            (((gramSchmidtG0 p G0 U).getD j.val []).getD c.val 0 : ℝ)) =
          b j - ∑ l : Fin j.val, (cs.getD l.val 0 : ℝ) • b (Fin.castLE j.isLt.le l) := by
        have hcoord : (fun c : Fin p =>
              (((gramSchmidtG0 p G0 U).getD j.val []).getD c.val 0 : ℝ)) =
            (fun c : Fin p => (rowEntry U j.val c.val : ℝ)) -
              ∑ l : Fin j.val, (cs.getD l.val 0 : ℝ) •
                (fun c : Fin p => (rowEntry U l.val c.val : ℝ)) := by
          funext c
          simp only [gramSchmidtG0_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range j.isLt, Option.map_some, Option.getD_some, hj0, ↓reduceIte,
            List.getElem?_range c.isLt, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          change (((rowEntry U j.val c.val : ℚ) -
              ratListSum ((List.range j.val).map fun l =>
                ((ratSolve sys).solution.getD []).getD l 0 * (rowEntry U l c.val : ℚ)) : ℚ) : ℝ) = _
          rw [hsol, Option.getD_some, ratListSum_map_range]
          push_cast; rfl
        rw [hcoord, embedG_sub, embedG_sum]
        simp only [b, basisVec, embedG_smul, Fin.val_castLE]
      rw [hv_eq]
      refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
      · rw [sub_sub_cancel_left]
        refine neg_mem (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_)
        exact Submodule.subset_span ⟨Fin.castLE j.isLt.le l, Fin.lt_def.mpr l.isLt, rfl⟩
      · rw [Submodule.mem_orthogonal']
        intro u hu
        refine Submodule.span_induction ?_ (inner_zero_right _)
          (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
          (fun r x _ hx => by rw [inner_smul_right, hx, mul_zero]) hu
        rintro _ ⟨m, hm, rfl⟩
        have hm_lt : m.val < j.val := Fin.lt_def.mp hm
        have hrow := congrFun hcs_eq ⟨m.val, hm_lt⟩
        have hrowR := congrArg (Rat.cast : ℚ → ℝ) hrow
        simp only [Mj, rhs, mulVec, dotProduct, Cslib.RowTable.toMatrix_apply,
          Cslib.RowTable.entry, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hm_lt, Option.map_some, Option.getD_some, Rat.cast_sum,
          Rat.cast_mul, Rat.cast_intCast] at hrowR
        have hrowR' : ∑ l : Fin j.val,
            inner ℝ (b m) (b (Fin.castLE j.isLt.le l)) * (cs.getD l.val 0 : ℝ) =
            inner ℝ (b m) (b j) := by
          convert hrowR using 1
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [List.getElem?_range l.isLt, Option.map_some, Option.getD_some, Rat.cast_intCast]
            exact congrArg (· * _) (hinner_b m ⟨l.val, l.isLt.trans j.isLt⟩).symm
          · exact (hinner_b m j).symm
        rw [real_inner_comm, inner_sub_right, inner_sum]
        simp_rw [inner_smul_right, mul_comm (cs.getD _ 0 : ℝ)]
        linarith

/-- Helper: `gramSchmidtG0` inner products match `EuclideanSpace` inner products. -/
theorem ratQuadFormInt_gramSchmidtG0_eq {p : ℕ} {G0 : List (List ℤ)}
    {SG : Matrix (Fin p) (Fin p) ℝ}
    (hG0_pd : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).PosDef)
    (hST : SGᵀ = SG) (hSS : SG * SG = (toIntMat p G0).map (Int.cast : ℤ → ℝ))
    {U : List (List ℤ)} (hU : IsUnimodular p U) (x : List ℚ) (j : Fin p) :
    (ratQuadFormInt p G0 x ((gramSchmidtG0 p G0 U).getD j.val []) : ℝ) =
      inner ℝ (embedG SG fun c => (x.getD c.val 0 : ℝ)) (gramSchmidt ℝ (basisVec SG U) j) := by
  rw [← gramSchmidtG0_spec hG0_pd hST hSS hU j, inner_embedG hST hSS, ratQuadFormInt_eq]
  simp only [dotProduct, mulVec, Matrix.map_apply, toRatVec, toIntMat, Matrix.of_apply,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

/-- Exact Gram–Schmidt norm squared for `gramSchmidtG0`. -/
theorem ratQuadFormInt_gramSchmidtG0_self {p : ℕ} {G0 : List (List ℤ)}
    {SG : Matrix (Fin p) (Fin p) ℝ}
    (hG0_pd : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).PosDef)
    (hST : SGᵀ = SG) (hSS : SG * SG = (toIntMat p G0).map (Int.cast : ℤ → ℝ))
    {U : List (List ℤ)} (hU : IsUnimodular p U) (j : Fin p) :
    (ratQuadFormInt p G0 ((gramSchmidtG0 p G0 U).getD j.val [])
      ((gramSchmidtG0 p G0 U).getD j.val []) : ℝ) =
      ‖gramSchmidt ℝ (basisVec SG U) j‖ ^ 2 := by
  rw [ratQuadFormInt_gramSchmidtG0_eq hG0_pd hST hSS hU,
    gramSchmidtG0_spec hG0_pd hST hSS hU j, real_inner_self_eq_norm_sq]

theorem toIntMat_apply (p : ℕ) (M : List (List ℤ)) (i j : Fin p) :
    toIntMat p M i j = rowEntry M i.val j.val := rfl

theorem toIntVec_apply (p : ℕ) (v : List ℤ) (i : Fin p) :
    toIntVec p v i = v.getD i.val 0 := rfl

theorem basisVec_apply {p : ℕ} (SG : Matrix (Fin p) (Fin p) ℝ) (U : List (List ℤ)) (i : Fin p) :
    basisVec SG U i = embedG SG fun c => (rowEntry U i.val c.val : ℝ) := rfl

end Papers.arxiv_2410_14272
