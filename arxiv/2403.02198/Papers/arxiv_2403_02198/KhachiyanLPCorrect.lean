module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02198.KhachiyanLPDefs
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.DotProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Khachiyan Ellipsoid Method: Correctness & Loop Invariant

This module proves the loop invariant (`LPEllipsoidInv`), separation oracle specification
(`lpSeparate_spec`), single-step rounding and Loewner sandwich (`lpEllipsoidStep_inv`), and full
decision soundness and completeness (`lpEllipsoidDecide_eq_true_iff`) for the finite-precision
integer ellipsoid algorithm defined in `Papers/arxiv_2403_02198/KhachiyanLPDefs.lean`.
-/

namespace Papers.arxiv_2403_02198

open Finset Matrix Cslib.Complexity Mathlib.Tactic.Matrix MeasureTheory
open scoped Nat

/-! ## Real-Number Interpretation of Integer Ellipsoid States -/

/-- Real center vector `c_int / D` decoded from an integer ellipsoid state. -/
@[expose] public noncomputable def lpStateCenter (n : ℕ) (D : ℤ) (c_int : List ℤ) : Fin n → ℝ :=
  fun j => (c_int.getD j.1 0 : ℝ) / (D : ℝ)

/-- Real shape matrix `M_int / D` decoded from an integer ellipsoid state. -/
@[expose] public noncomputable def lpStateMat (n : ℕ) (D : ℤ) (M_int : List (List ℤ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((M_int.getD i.1 []).getD j.1 0 : ℝ) / (D : ℝ)

public theorem lpStateCenter_eq (n : ℕ) (D : ℤ) (c_int : List ℤ) :
    lpStateCenter n D c_int = fun j => (c_int.getD j.1 0 : ℝ) / (D : ℝ) := rfl

public theorem lpStateMat_eq (n : ℕ) (D : ℤ) (M_int : List (List ℤ)) :
    lpStateMat n D M_int =
      Matrix.of fun i j => ((M_int.getD i.1 []).getD j.1 0 : ℝ) / (D : ℝ) := rfl

/-- Loop invariant for step `k` of the fixed-precision integer ellipsoid method on `C`. -/
@[expose] public def LPEllipsoidInv (C : List LinearInequality) (k : ℕ) (st : LPState) : Prop :=
  let n := lpNumVars C
  let L := lpEncLen C
  let D : ℤ := ((lpDenom n L : ℕ) : ℤ)
  let R0 : ℝ := ((lpR0 L : ℕ) : ℝ)
  st.2.1.length = n ∧
  st.2.2.length = n ∧
  (∀ i < n, (st.2.2.getD i []).length = n) ∧
  (∀ i j : Fin n, (st.2.2.getD i.1 []).getD j.1 0 = (st.2.2.getD j.1 []).getD i.1 0) ∧
  (∀ j : Fin n, |lpStateCenter n D st.2.1 j| ≤ 2 * R0 * (2 : ℝ) ^ k) ∧
  (∀ i j : Fin n, |lpStateMat n D st.2.2 i j| ≤ R0 ^ 2 * (2 : ℝ) ^ k) ∧
  (st.1 = true → lpStateCenter n D st.2.1 ∈ lpPertPolytope C n) ∧
  (st.1 = false →
    let A := lpStateMat n D st.2.2
    let c := lpStateCenter n D st.2.1
    A.PosDef ∧
    lpPertPolytope C n ⊆ Matrix.ellipsoid A c ∧
    ((R0 ^ 2 * (2 : ℝ) ^ k) • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef ∧
    (((4 : ℝ) ^ k / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - A⁻¹).PosSemidef ∧
    Real.sqrt A.det ≤ Real.exp (-(k : ℝ) / (4 * ((n : ℝ) + 1))) * R0 ^ n)

/-! ## Helper Lemmas on Lists and Dot Products -/

private lemma listDotProduct_eq_sum_fin {n : ℕ} (a b : List ℤ) :
    ListMatrix.dotProduct n a b = ∑ j : Fin n, a.getD j.1 0 * b.getD j.1 0 := by
  rw [ListMatrix.dotProduct_eq_sum_map_range,
    Fin.sum_univ_eq_sum_range (f := fun i => a.getD i 0 * b.getD i 0)]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  have hlen : k < ((List.range n).map f).length := by simp [hk]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range]

private lemma lpZeroRowsOk_implies {C : List LinearInequality} (hok : lpZeroRowsOk C = true)
    {c : LinearInequality} (hc : c ∈ C) (hall : ∀ j < lpNumVars C, c.coeffs.getD j 0 = 0) :
    0 ≤ c.bound := by
  dsimp only [lpZeroRowsOk_eq] at hok
  have hmem := (List.all_eq_true.mp hok) c hc
  have hz : c.coeffs.all (fun z => decide (z = 0)) = true := by
    rw [List.all_eq_true]
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have hjn : j < lpNumVars C := lt_of_lt_of_le hj (lpNumVars_ge_length hc)
    have h0 := hall j hjn
    rw [List.getD_eq_getElem _ _ hj] at h0
    simp only [h0, decide_true]
  simp only [hz, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
  exact hmem

/-! ## Separation Oracle Specification -/

/-- Exact specification of `lpSeparate`: `none` iff the center belongs to `lpPertPolytope C n`,
otherwise `some a` gives a nonzero bounded integer separating vector. -/
private lemma lpSeparate_spec {C : List LinearInequality} (hok : lpZeroRowsOk C = true)
    (c_int : List ℤ) :
    let par := lpMakeParam C
    let n := lpNumVars C
    let L := lpEncLen C
    let D : ℤ := ((lpDenom n L : ℕ) : ℤ)
    let c := lpStateCenter n D c_int
    match lpSeparate par c_int with
    | none => c ∈ lpPertPolytope C n
    | some a =>
      a.length = n ∧
      (∃ j : Fin n, a.getD j.1 0 ≠ 0) ∧
      (∀ j : Fin n, |a.getD j.1 0| ≤ ((2 ^ L : ℕ) : ℤ)) ∧
      (∀ y ∈ lpPertPolytope C n,
        (fun j : Fin n => (a.getD j.1 0 : ℝ)) ⬝ᵥ y ≤
          (fun j : Fin n => (a.getD j.1 0 : ℝ)) ⬝ᵥ c) := by
  dsimp only
  set n := lpNumVars C with hn_def
  set L := lpEncLen C with hL_def
  dsimp only [lpSeparate_eq, lpMakeParam_eq]
  rw [← hn_def, ← hL_def]
  have hDpos0 : (0 : ℝ) < (((lpDenom n L : ℕ) : ℤ) : ℝ) := by dsimp only [lpDenom_eq]; positivity
  have hDposZ0 : (0 : ℤ) < ((lpDenom n L : ℕ) : ℤ) := by dsimp only [lpDenom_eq]; positivity
  have hQpos0 : (0 : ℝ) < (((lpQeps L : ℕ) : ℤ) : ℝ) := by dsimp only [lpQeps_eq]; positivity
  have hQposZ0 : (0 : ℤ) < ((lpQeps L : ℕ) : ℤ) := by dsimp only [lpQeps_eq]; positivity
  have h2L1 : (1 : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have h2L0 : (0 : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by positivity
  generalize hD_eq : ((lpDenom n L : ℕ) : ℤ) = D at hDpos0 hDposZ0 ⊢
  generalize hQ_eq : ((lpQeps L : ℕ) : ℤ) = Qeps at hQpos0 hQposZ0 ⊢
  generalize hR_eq : ((lpRbox L : ℕ) : ℤ) = Rbox
  have hDpos : (0 : ℝ) < (D : ℝ) := hDpos0
  have hQpos : (0 : ℝ) < (Qeps : ℝ) := hQpos0
  have hQR : ((lpQeps L : ℕ) : ℝ) = (Qeps : ℝ) := by
    rw [← hQ_eq, Int.cast_natCast]
  have hRR : ((lpRbox L : ℕ) : ℝ) = (Rbox : ℝ) := by
    rw [← hR_eq, Int.cast_natCast]
  cases hHi : (List.range n).find? (fun j => decide (D * Rbox < c_int.getD j 0)) with
  | some j =>
    have hmem := List.mem_of_find?_eq_some hHi
    have hlt : j < n := List.mem_range.mp hmem
    have hpred := List.find?_some hHi
    simp only [decide_eq_true_eq] at hpred
    refine ⟨by simp only [List.length_map, List.length_range],
      ⟨⟨j, hlt⟩, by rw [getD_map_range _ _ _ hlt]; simp only [↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true]⟩, fun k => ?_, ?_⟩
    · rw [getD_map_range _ _ _ k.2]
      split_ifs
      · simpa only [abs_one] using h2L1
      · simpa only [abs_zero] using h2L0
    · rintro y ⟨_, hbox⟩
      have hdot : ∀ v : Fin n → ℝ,
          (fun k : Fin n =>
            (((List.range n).map fun k => if k = j then (1 : ℤ) else 0).getD k.1 0 : ℝ))
            ⬝ᵥ v = v ⟨j, hlt⟩ := by
        intro v
        simp only [dotProduct]
        rw [Finset.sum_eq_single ⟨j, hlt⟩]
        · rw [getD_map_range _ _ _ hlt]; simp only [↓reduceIte, Int.cast_one, one_mul]
        · intro k _ hne
          rw [getD_map_range _ _ _ k.2]
          have : k.1 ≠ j := fun h => hne (Fin.ext h)
          simp only [this, ↓reduceIte, Int.cast_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdot y, hdot (lpStateCenter n D c_int)]
      have hy : y ⟨j, hlt⟩ ≤ (Rbox : ℝ) := (le_abs_self _).trans (by
        simpa only [← hL_def, hRR] using hbox ⟨j, hlt⟩)
      have hc : (Rbox : ℝ) < lpStateCenter n D c_int ⟨j, hlt⟩ := by
        unfold lpStateCenter
        rw [lt_div_iff₀ hDpos]
        have hpredR : (D : ℝ) * (Rbox : ℝ) < (c_int.getD j 0 : ℝ) := by exact_mod_cast hpred
        linarith
      linarith
  | none =>
    cases hLo : (List.range n).find? (fun j => decide (c_int.getD j 0 < -(D * Rbox))) with
    | some j =>
      have hmem := List.mem_of_find?_eq_some hLo
      have hlt : j < n := List.mem_range.mp hmem
      have hpred := List.find?_some hLo
      simp only [decide_eq_true_eq] at hpred
      refine ⟨by simp only [List.length_map, List.length_range],
        ⟨⟨j, hlt⟩, by rw [getD_map_range _ _ _ hlt]; simp only [↓reduceIte, ne_eq,
          neg_eq_zero, one_ne_zero, not_false_eq_true]⟩, fun k => ?_, ?_⟩
      · rw [getD_map_range _ _ _ k.2]
        split_ifs
        · simpa only [abs_neg, abs_one] using h2L1
        · simpa only [abs_zero] using h2L0
      · rintro y ⟨_, hbox⟩
        have hdot : ∀ v : Fin n → ℝ,
            (fun k : Fin n =>
              (((List.range n).map fun k => if k = j then (-1 : ℤ) else 0).getD k.1 0 : ℝ))
              ⬝ᵥ v = -v ⟨j, hlt⟩ := by
          intro v
          simp only [dotProduct]
          rw [Finset.sum_eq_single ⟨j, hlt⟩]
          · rw [getD_map_range _ _ _ hlt]
            simp only [↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
          · intro k _ hne
            rw [getD_map_range _ _ _ k.2]
            have : k.1 ≠ j := fun h => hne (Fin.ext h)
            simp only [this, ↓reduceIte, Int.cast_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdot y, hdot (lpStateCenter n D c_int)]
        have hy : -y ⟨j, hlt⟩ ≤ (Rbox : ℝ) := (neg_le_abs _).trans (by
          simpa only [← hL_def, hRR] using hbox ⟨j, hlt⟩)
        have hc : (Rbox : ℝ) < -lpStateCenter n D c_int ⟨j, hlt⟩ := by
          unfold lpStateCenter
          rw [lt_neg, div_lt_iff₀ hDpos]
          have hpredR : (c_int.getD j 0 : ℝ) < -(D : ℝ) * (Rbox : ℝ) := by
            have : (c_int.getD j 0 : ℝ) < -((D : ℝ) * (Rbox : ℝ)) := by exact_mod_cast hpred
            linarith
          linarith
        linarith
    | none =>
      cases hViol : C.find? (fun c =>
          decide (D * (Qeps * c.bound + 1) < Qeps * ListMatrix.dotProduct n c.coeffs c_int)) with
      | some c₀ =>
        have hmem := List.mem_of_find?_eq_some hViol
        have hpred := List.find?_some hViol
        simp only [decide_eq_true_eq] at hpred
        obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hmem
        have hnz : ∃ j : Fin n, C[i₀].coeffs.getD j.1 0 ≠ 0 := by
          by_contra hall
          push Not at hall
          have hb0 : 0 ≤ C[i₀].bound :=
            lpZeroRowsOk_implies hok (List.getElem_mem hi₀) fun j hj => hall ⟨j, hj⟩
          have hdot0 : ListMatrix.dotProduct n C[i₀].coeffs c_int = 0 := by
            rw [listDotProduct_eq_sum_fin]
            exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_mul]
          rw [hdot0, mul_zero] at hpred
          have hQb : 0 < Qeps * C[i₀].bound + 1 := by nlinarith [hQposZ0, hb0]
          nlinarith [hDposZ0, hQb]
        refine ⟨by simp only [List.length_map, List.length_range], ?_, fun k => ?_, ?_⟩
        · obtain ⟨j, hj⟩ := hnz
          exact ⟨j, by rw [getD_map_range _ _ _ j.2]; exact hj⟩
        · rw [getD_map_range _ _ _ k.2]
          simpa only [LPFeasibility.matrix, Matrix.of_apply, hL_def] using
            abs_lpMatrix_le C n ⟨i₀, hi₀⟩ k
        · rintro y ⟨hAy, _⟩
          have hrow := hAy ⟨i₀, hi₀⟩
          simp only [mulVec, dotProduct, map_apply, LPFeasibility.matrix, of_apply,
            LPFeasibility.rhs, ← hL_def, hQR] at hrow
          have ha_eq : ∀ k : Fin n,
              (((List.range n).map fun j => C[i₀].coeffs.getD j 0).getD k.1 0 : ℝ) =
                (C[i₀].coeffs.getD k.1 0 : ℝ) := fun k => by
            rw [getD_map_range _ _ _ k.2]
          have hdot_y : (fun k : Fin n =>
              (((List.range n).map fun j => C[i₀].coeffs.getD j 0).getD k.1 0 : ℝ)) ⬝ᵥ y =
              ∑ k : Fin n, (C[i₀].coeffs.getD k.1 0 : ℝ) * y k := by
            simp only [dotProduct, ha_eq]
          have hdot_c : (fun k : Fin n =>
              (((List.range n).map fun j => C[i₀].coeffs.getD j 0).getD k.1 0 : ℝ)) ⬝ᵥ
              lpStateCenter n D c_int =
              ((ListMatrix.dotProduct n C[i₀].coeffs c_int : ℤ) : ℝ) / (D : ℝ) := by
            simp only [dotProduct, ha_eq, lpStateCenter, listDotProduct_eq_sum_fin,
              Int.cast_sum, Int.cast_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hdot_y, hdot_c]
          have hpredR : (D : ℝ) * ((Qeps : ℝ) * (C[i₀].bound : ℝ) + 1) <
              (Qeps : ℝ) * ((ListMatrix.dotProduct n C[i₀].coeffs c_int : ℤ) : ℝ) := by
            exact_mod_cast hpred
          have hdiv : (C[i₀].bound : ℝ) + (Qeps : ℝ)⁻¹ <
              ((ListMatrix.dotProduct n C[i₀].coeffs c_int : ℤ) : ℝ) / (D : ℝ) := by
            rw [lt_div_iff₀ hDpos]
            have h1 : ((C[i₀].bound : ℝ) + (Qeps : ℝ)⁻¹) * (D : ℝ) * (Qeps : ℝ) =
                (D : ℝ) * ((Qeps : ℝ) * (C[i₀].bound : ℝ) + 1) := by
              field_simp [hQpos.ne']
            have h2 : ((ListMatrix.dotProduct n C[i₀].coeffs c_int : ℤ) : ℝ) * (Qeps : ℝ) =
                (Qeps : ℝ) * ((ListMatrix.dotProduct n C[i₀].coeffs c_int : ℤ) : ℝ) := by ring
            have h3 : ((C[i₀].bound : ℝ) + (Qeps : ℝ)⁻¹) * (D : ℝ) * (Qeps : ℝ) <
                ((ListMatrix.dotProduct n C[i₀].coeffs c_int : ℤ) : ℝ) * (Qeps : ℝ) := by
              linarith [hpredR, h1, h2]
            exact lt_of_mul_lt_mul_right h3 hQpos.le
          linarith
      | none =>
        constructor
        · intro i
          have hnot := List.find?_eq_none.mp hViol C[i.1] (List.getElem_mem i.2)
          simp only [decide_eq_true_eq, not_lt] at hnot
          have hnotR : (Qeps : ℝ) * ((ListMatrix.dotProduct n C[i.1].coeffs c_int : ℤ) : ℝ) ≤
              (D : ℝ) * ((Qeps : ℝ) * (C[i.1].bound : ℝ) + 1) := by exact_mod_cast hnot
          have hrow : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ
              lpStateCenter n D c_int) i =
              ((ListMatrix.dotProduct n C[i.1].coeffs c_int : ℤ) : ℝ) / (D : ℝ) := by
            simp only [mulVec, dotProduct, map_apply, LPFeasibility.matrix, of_apply,
              lpStateCenter, listDotProduct_eq_sum_fin, Int.cast_sum, Int.cast_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hrow, ← hL_def, hQR, div_le_iff₀ hDpos]
          have h1 : ((LPFeasibility.rhs C i : ℝ) + (Qeps : ℝ)⁻¹) * (D : ℝ) * (Qeps : ℝ) =
              (D : ℝ) * ((Qeps : ℝ) * (C[i.1].bound : ℝ) + 1) := by
            simp only [LPFeasibility.rhs]; field_simp [hQpos.ne']
          have h2 : ((ListMatrix.dotProduct n C[i.1].coeffs c_int : ℤ) : ℝ) * (Qeps : ℝ) =
              (Qeps : ℝ) * ((ListMatrix.dotProduct n C[i.1].coeffs c_int : ℤ) : ℝ) := by ring
          have h3 : ((ListMatrix.dotProduct n C[i.1].coeffs c_int : ℤ) : ℝ) * (Qeps : ℝ) ≤
              ((LPFeasibility.rhs C i : ℝ) + (Qeps : ℝ)⁻¹) * (D : ℝ) * (Qeps : ℝ) := by
            linarith [hnotR, h1, h2]
          exact le_of_mul_le_mul_right h3 hQpos
        · intro j
          have hnotHi := List.find?_eq_none.mp hHi j.1 (List.mem_range.mpr j.2)
          have hnotLo := List.find?_eq_none.mp hLo j.1 (List.mem_range.mpr j.2)
          simp only [decide_eq_true_eq, not_lt] at hnotHi hnotLo
          have hhiR : (c_int.getD j.1 0 : ℝ) ≤ (D : ℝ) * (Rbox : ℝ) := by exact_mod_cast hnotHi
          have hloR : -((D : ℝ) * (Rbox : ℝ)) ≤ (c_int.getD j.1 0 : ℝ) := by exact_mod_cast hnotLo
          unfold lpStateCenter
          rw [← hL_def, hRR, abs_le, div_le_iff₀ hDpos, le_div_iff₀ hDpos]
          constructor <;> linarith

/-! ## Precision & Loewner Arithmetic Helpers -/

private lemma lp_beta_eps_ineqs {n : ℕ} (hn : 1 ≤ n) :
    let nR : ℝ := (n : ℝ)
    let β : ℝ := 1 + 1 / (6 * nR * (nR + 1))
    let ε : ℝ := 1 / (32 * nR * (nR + 1))
    (1 + ε) ^ 2 ≤ β - ε ∧
    (β + ε) * (4 / 3) ≤ 2 ∧
    (β + ε) ^ n ≤ Real.exp (1 / (5 * (nR + 1))) ∧
    Real.exp (1 / (5 * (nR + 1))) * Real.exp (-1 / (2 * (nR + 1))) ≤
      Real.exp (-1 / (4 * (nR + 1))) := by
  intro nR β ε
  have hn1 : (1 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hden : (2 : ℝ) ≤ nR * (nR + 1) := by nlinarith
  have hden_pos : 0 < nR * (nR + 1) := by positivity
  have hnR_ne : nR ≠ 0 := by positivity
  have hnR1_ne : nR + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `(1 + ε)² ≤ β - ε`
    dsimp only [β, ε]
    have h1 : (1 / (32 * nR * (nR + 1))) ^ 2 ≤ 1 / (64 * nR * (nR + 1)) := by
      rw [sq, div_mul_div_comm]
      have hpos : 0 < 32 * nR * (nR + 1) * (32 * nR * (nR + 1)) := by positivity
      rw [div_le_div_iff₀ hpos (by positivity)]
      nlinarith
    have h2 : 2 * (1 / (32 * nR * (nR + 1))) + 1 / (64 * nR * (nR + 1)) +
        1 / (32 * nR * (nR + 1)) ≤ 1 / (6 * nR * (nR + 1)) := by
      have hlhs : 2 * (1 / (32 * nR * (nR + 1))) + 1 / (64 * nR * (nR + 1)) +
          1 / (32 * nR * (nR + 1)) = 7 / (64 * nR * (nR + 1)) := by
        field_simp [hnR_ne, hnR1_ne]; ring
      rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    nlinarith
  · -- `(β + ε) * (4 / 3) ≤ 2`
    dsimp only [β, ε]
    have h1 : 1 / (6 * nR * (nR + 1)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 1 / (32 * nR * (nR + 1)) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · -- `(β + ε)^n ≤ exp(1 / (5 * (n + 1)))`
    have hsum : β + ε ≤ 1 + 1 / (5 * nR * (nR + 1)) := by
      dsimp only [β, ε]
      have h1 : 1 / (6 * nR * (nR + 1)) + 1 / (32 * nR * (nR + 1)) =
          19 / (96 * nR * (nR + 1)) := by
        field_simp [hnR_ne, hnR1_ne]; ring
      have h2 : 19 / (96 * nR * (nR + 1)) ≤ 1 / (5 * nR * (nR + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hle_exp : β + ε ≤ Real.exp (1 / (5 * nR * (nR + 1))) :=
      hsum.trans (by linarith [Real.add_one_le_exp (1 / (5 * nR * (nR + 1)))])
    have hnn : 0 ≤ β + ε := by dsimp only [β, ε]; positivity
    calc (β + ε) ^ n ≤ (Real.exp (1 / (5 * nR * (nR + 1)))) ^ n :=
          pow_le_pow_left₀ hnn hle_exp n
      _ = Real.exp (nR * (1 / (5 * nR * (nR + 1)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (1 / (5 * (nR + 1))) := by congr 1; field_simp [hnR_ne, hnR1_ne]
  · -- `exp(1 / (5(n+1))) * exp(-1 / (2(n+1))) ≤ exp(-1 / (4(n+1)))`
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : 1 / (5 * (nR + 1)) + -1 / (2 * (nR + 1)) = -3 / (10 * (nR + 1)) := by
      field_simp [hnR1_ne]; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private lemma lp_denom_margins {n L k : ℕ} (hn : 1 ≤ n) (hnL : n ≤ L) (hk : k < lpNumIters n L) :
    let N := lpNumIters n L
    let D : ℝ := ((lpDenom n L : ℕ) : ℝ)
    let R0 : ℝ := ((lpR0 L : ℕ) : ℝ)
    let ε : ℝ := 1 / (32 * (n : ℝ) * ((n : ℝ) + 1))
    2 * (2 : ℝ) ^ (2 * N) ≤ D ∧
    16 * (n : ℝ) * (4 : ℝ) ^ k / (R0 ^ 2 * D ^ 2) ≤ ε ^ 2 ∧
    (n : ℝ) / D ≤ ε * (R0 ^ 2 / (4 : ℝ) ^ (k + 1)) ∧
    2 ≤ D * R0 / (2 : ℝ) ^ k := by
  intro N D R0 ε
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR0_ge1 : (1 : ℝ) ≤ R0 := by dsimp only [R0, lpR0_eq]; exact_mod_cast Nat.one_le_two_pow
  have hD_pos : 0 < D := by dsimp only [D, lpDenom_eq]; positivity
  have hn_le2L : (n : ℝ) ≤ (2 : ℝ) ^ L := by
    have : n ≤ 2 ^ L := hnL.trans Nat.lt_two_pow_self.le
    exact_mod_cast this
  have hn1_le : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by
    have : n + 1 ≤ 2 ^ (L + 1) := by
      have h1 := Nat.lt_two_pow_self (n := L)
      rw [pow_succ]; omega
    exact_mod_cast this
  have hD_eq : D = (2 : ℝ) ^ lpPrecP n L := by dsimp only [D, lpDenom_eq]; push_cast; rfl
  have h4k_le : (4 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * N) := by
    have : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [this]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h4k1_le : (4 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (2 * N) := by
    have : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * (k + 1)) := by rw [pow_mul]; norm_num
    rw [this]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `2 * 2^(2N) ≤ D`
    rw [hD_eq]
    have hpow : 2 * (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (2 * N + 1) := by rw [pow_succ]; ring
    rw [hpow]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp only [lpPrecP_eq]; omega)
  · -- `16 * n * 4^k / (R0^2 * D^2) ≤ ε^2`
    dsimp only [ε]
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 16 * (n : ℝ) * (4 : ℝ) ^ k * (32 * (n : ℝ) * ((n : ℝ) + 1)) ^ 2 ≤
        (2 : ℝ) ^ (2 * N + 5 * L + 16) := by
      have hcoeff : 16 * (n : ℝ) * (4 : ℝ) ^ k * (32 * (n : ℝ) * ((n : ℝ) + 1)) ^ 2 =
          (2 : ℝ) ^ 14 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * (4 : ℝ) ^ k := by ring
      rw [hcoeff]
      have hn3 : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * L) := by
        calc (n : ℝ) ^ 3 ≤ ((2 : ℝ) ^ L) ^ 3 := pow_le_pow_left₀ (by positivity) hn_le2L 3
          _ = (2 : ℝ) ^ (3 * L) := by rw [← pow_mul]; ring_nf
      have hn12 : ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * L + 2) := by
        calc ((n : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ (L + 1)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hn1_le 2
          _ = (2 : ℝ) ^ (2 * L + 2) := by rw [← pow_mul]; ring_nf
      calc (2 : ℝ) ^ 14 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * (4 : ℝ) ^ k
          ≤ (2 : ℝ) ^ 14 * (2 : ℝ) ^ (3 * L) * (2 : ℝ) ^ (2 * L + 2) * (2 : ℝ) ^ (2 * N) := by
            gcongr
        _ = (2 : ℝ) ^ (2 * N + 5 * L + 16) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h2 : (2 : ℝ) ^ (2 * N + 5 * L + 16) ≤ D ^ 2 := by
      rw [hD_eq, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by dsimp only [lpPrecP_eq]; omega)
    have h3 : D ^ 2 ≤ R0 ^ 2 * D ^ 2 := by
      have hRsq : 1 ≤ R0 ^ 2 := by nlinarith
      nlinarith [sq_nonneg D]
    linarith
  · -- `n / D ≤ ε * (R0^2 / 4^(k+1))`
    have hrhs : ε * (R0 ^ 2 / (4 : ℝ) ^ (k + 1)) =
        R0 ^ 2 / (32 * (n : ℝ) * ((n : ℝ) + 1) * (4 : ℝ) ^ (k + 1)) := by
      dsimp only [ε]; field_simp
    rw [hrhs, div_le_div_iff₀ hD_pos (by positivity)]
    have h1 : (n : ℝ) * (32 * (n : ℝ) * ((n : ℝ) + 1) * (4 : ℝ) ^ (k + 1)) ≤
        (2 : ℝ) ^ (2 * N + 3 * L + 6) := by
      have hcoeff : (n : ℝ) * (32 * (n : ℝ) * ((n : ℝ) + 1) * (4 : ℝ) ^ (k + 1)) =
          (2 : ℝ) ^ 5 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * (4 : ℝ) ^ (k + 1) := by ring
      rw [hcoeff]
      have hn2 : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L) := by
        calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 := pow_le_pow_left₀ (by positivity) hn_le2L 2
          _ = (2 : ℝ) ^ (2 * L) := by rw [← pow_mul]; ring_nf
      calc (2 : ℝ) ^ 5 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * (4 : ℝ) ^ (k + 1)
          ≤ (2 : ℝ) ^ 5 * (2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (L + 1) * (2 : ℝ) ^ (2 * N) := by
            gcongr
        _ = (2 : ℝ) ^ (2 * N + 3 * L + 6) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h2 : (2 : ℝ) ^ (2 * N + 3 * L + 6) ≤ D := by
      rw [hD_eq]
      exact pow_le_pow_right₀ (by norm_num) (by dsimp only [lpPrecP_eq]; omega)
    have h3 : D ≤ R0 ^ 2 * D := by
      have hRsq : 1 ≤ R0 ^ 2 := by nlinarith
      nlinarith
    linarith
  · -- `2 ≤ D * R0 / 2^k`
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring_nf; exact le_rfl
    have h2 : (2 : ℝ) ^ (k + 1) ≤ D := by
      rw [hD_eq]
      exact pow_le_pow_right₀ (by norm_num) (by dsimp only [lpPrecP_eq]; omega)
    nlinarith

/-! ## Initial Invariant -/

private lemma lpEllipsoidInit_inv {C : List LinearInequality} :
    LPEllipsoidInv C 0 (lpEllipsoidInit C) := by
  set n := lpNumVars C with hn_def
  set L := lpEncLen C with hL_def
  set D : ℤ := ((lpDenom n L : ℕ) : ℤ) with hD_def
  set R0 : ℝ := ((lpR0 L : ℕ) : ℝ) with hR0_def
  have hDpos : (0 : ℝ) < (D : ℝ) := by rw [hD_def]; dsimp only [lpDenom_eq]; positivity
  have hR0pos : 0 < R0 := by rw [hR0_def]; dsimp only [lpR0_eq]; positivity
  dsimp only [LPEllipsoidInv, lpEllipsoidInit_eq]
  rw [← hn_def, ← hL_def, ← hD_def]
  have hc0 : lpStateCenter n D (List.replicate n (0 : ℤ)) = 0 := by
    ext j
    unfold lpStateCenter
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_replicate, j.2]),
      List.getElem_replicate, Int.cast_zero, zero_div, Pi.zero_apply]
  have hA0 : lpStateMat n D ((List.range n).map fun i => (List.range n).map fun j =>
      if i = j then D * ((lpR0 L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ) else 0) =
      (R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    unfold lpStateMat
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Int.cast_mul, mul_one]
      have hcast : (((lpR0 L : ℕ) : ℤ) : ℝ) = R0 := by rw [hR0_def]; exact Int.cast_natCast _
      rw [hcast]
      field_simp [hDpos.ne']
    · have hval : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp only [hij, hval, ↓reduceIte, Int.cast_zero, zero_div, mul_zero]
  refine ⟨by simp only [List.length_replicate],
    by simp only [List.length_map, List.length_range], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [getD_map_range _ _ _ hi]
    simp only [List.length_map, List.length_range]
  · intro i j
    rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2,
      getD_map_range _ _ _ j.2, getD_map_range _ _ _ i.2]
    by_cases h : i.1 = j.1
    · simp only [h, ↓reduceIte]
    · have h' : j.1 ≠ i.1 := fun hji => h hji.symm
      simp only [h, h', ↓reduceIte]
  · intro j
    rw [hc0, Pi.zero_apply, abs_zero]
    positivity
  · intro i j
    rw [hA0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← hR0_def]
    split_ifs
    · rw [mul_one, pow_zero, mul_one, abs_of_nonneg (sq_nonneg R0)]
    · rw [mul_zero, abs_zero, pow_zero, mul_one]; positivity
  · intro h; simp only [Bool.false_eq_true] at h
  · intro _
    rw [hc0, hA0, ← hR0_def]
    have hpd : ((R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
      Matrix.PosDef.sq_smul_one hR0pos.ne'
    have hinv : ((R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        (1 / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have hmul : ((R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          ((1 / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
        rw [smul_mul_smul_comm, mul_one, mul_one_div_cancel (sq_pos_of_pos hR0pos).ne', one_smul]
      exact Matrix.inv_eq_right_inv hmul
    refine ⟨hpd, by simpa only [hR0_def, hL_def, hn_def] using
        lpPertPolytope_subset_initBall (lpNumVars_le_lpEncLen C), ?_, ?_, ?_⟩
    · simp only [pow_zero, mul_one, sub_self]
      exact Matrix.PosSemidef.zero
    · rw [hinv]
      simp only [pow_zero, sub_self]
      exact Matrix.PosSemidef.zero
    · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul,
        mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg hR0pos.le _)]
      simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, one_mul, le_refl]

/-! ## Pure Real-Matrix Perturbed Central-Cut Step -/

private lemma lpEllipsoidStep_loewner {n k : ℕ} (hn : 1 ≤ n) {R0 D : ℝ}
    (hR0pos : 0 < R0) (hDpos : 0 < D)
    {A A_new : Matrix (Fin n) (Fin n) ℝ} {c c_new a : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    (hA_pd : A.PosDef) (ha_ne : a ≠ 0) (hA_new_sym : A_new.IsHermitian)
    (hA_sub : P ⊆ Matrix.ellipsoid A c)
    (ha_cut : ∀ y ∈ P, a ⬝ᵥ y ≤ a ⬝ᵥ c)
    (hA_hi : ((R0 ^ 2 * (2 : ℝ) ^ k) • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef)
    (hA_lo : (((4 : ℝ) ^ k / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - A⁻¹).PosSemidef)
    (hA_det : Real.sqrt A.det ≤ Real.exp (-(k : ℝ) / (4 * ((n : ℝ) + 1))) * R0 ^ n)
    (hc_err : ∀ j : Fin n, |c_new j - Matrix.centralCutCenter A c a j| ≤ 2 / D)
    (hA_err : ∀ i j : Fin n,
      |A_new i j - ((1 + 1 / (6 * (n : ℝ) * ((n : ℝ) + 1))) • Matrix.centralCutShape A a) i j| ≤
        1 / D)
    (hD_margin2 : 16 * (n : ℝ) * (4 : ℝ) ^ k / (R0 ^ 2 * D ^ 2) ≤
      (1 / (32 * (n : ℝ) * ((n : ℝ) + 1))) ^ 2)
    (hD_margin3 : (n : ℝ) / D ≤
      (1 / (32 * (n : ℝ) * ((n : ℝ) + 1))) * (R0 ^ 2 / (4 : ℝ) ^ (k + 1))) :
    A_new.PosDef ∧
    P ⊆ Matrix.ellipsoid A_new c_new ∧
    ((R0 ^ 2 * (2 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) - A_new).PosSemidef ∧
    (((4 : ℝ) ^ (k + 1) / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - A_new⁻¹).PosSemidef ∧
    Real.sqrt A_new.det ≤ Real.exp (-((k + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1))) * R0 ^ n := by
  set A_ex := Matrix.centralCutShape A a
  set c_ex := Matrix.centralCutCenter A c a
  have hA_ex_pd : A_ex.PosDef := hA_pd.centralCutShape ha_ne
  set nR : ℝ := (n : ℝ)
  set β : ℝ := 1 + 1 / (6 * nR * (nR + 1))
  set ε : ℝ := 1 / (32 * nR * (nR + 1))
  have hβ_pos : 0 < β := by dsimp only [β, nR]; positivity
  have hε_pos : 0 < ε := by dsimp only [ε, nR]; positivity
  obtain ⟨hbe1, hbe2, hbe3, hbe4⟩ := lp_beta_eps_ineqs hn
  have hA_ex_inv_le : ∀ v : Fin n → ℝ,
      v ⬝ᵥ (A_ex⁻¹ *ᵥ v) ≤ ((4 : ℝ) ^ (k + 1) / R0 ^ 2) * (v ⬝ᵥ v) := by
    intro v
    have h1 : v ⬝ᵥ (A_ex⁻¹ *ᵥ v) ≤ 4 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) :=
      inv_centralCutShape_quadForm_le hA_pd ha_ne v
    have h2 : v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ ((4 : ℝ) ^ k / R0 ^ 2) * (v ⬝ᵥ v) := by
      have hnn : 0 ≤ v ⬝ᵥ ((((4 : ℝ) ^ k / R0 ^ 2) •
          (1 : Matrix (Fin n) (Fin n) ℝ) - A⁻¹) *ᵥ v) := by
        simpa using hA_lo.dotProduct_mulVec_nonneg v
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hnn
      linarith
    have hpow : 4 * ((4 : ℝ) ^ k / R0 ^ 2) = (4 : ℝ) ^ (k + 1) / R0 ^ 2 := by
      rw [pow_succ]; ring
    calc v ⬝ᵥ (A_ex⁻¹ *ᵥ v) ≤ 4 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := h1
      _ ≤ 4 * (((4 : ℝ) ^ k / R0 ^ 2) * (v ⬝ᵥ v)) := by linarith
      _ = ((4 : ℝ) ^ (k + 1) / R0 ^ 2) * (v ⬝ᵥ v) := by rw [← mul_assoc, hpow]
  have hinv_ex : (((4 : ℝ) ^ (k + 1) / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      A_ex⁻¹).PosSemidef := by
    set M : Matrix (Fin n) (Fin n) ℝ :=
      ((4 : ℝ) ^ (k + 1) / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - A_ex⁻¹
    refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub hA_ex_pd.inv.isHermitian,
      fun x => ?_⟩
    have h1 := hA_ex_inv_le (fun i => x i)
    have h2 : ∑ i, ∑ j, star (x i) * M i j * x j =
        ((4 : ℝ) ^ (k + 1) / R0 ^ 2) * ((fun i => x i) ⬝ᵥ (fun i => x i)) -
          (fun i => x i) ⬝ᵥ (A_ex⁻¹ *ᵥ (fun i => x i)) := by
      simp only [M, star_trivial, dotProduct, mulVec, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp [Finsupp.sum])]
    have hfin : (∑ i, x.sum fun j xj => star (x i) * M i j * xj) =
        ∑ i, ∑ j, star (x i) * M i j * x j :=
      Finset.sum_congr rfl fun i _ =>
        Finsupp.sum_fintype _ _ (fun _ => by simp only [mul_zero])
    rw [hfin, h2]; linarith
  have hA_ex_ge : ∀ v : Fin n → ℝ,
      (R0 ^ 2 / (4 : ℝ) ^ (k + 1)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A_ex *ᵥ v) := by
    have h1 := posDef_inv_le_inv_of_le hA_ex_pd.inv hinv_ex
    have hinv_inv : (A_ex⁻¹)⁻¹ = A_ex := Matrix.nonsing_inv_nonsing_inv A_ex
      ((isUnit_iff_isUnit_det A_ex).mp hA_ex_pd.isUnit)
    have hsmul_inv : (((4 : ℝ) ^ (k + 1) / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        (R0 ^ 2 / (4 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_one]
      have hmul : ((4 : ℝ) ^ (k + 1) / R0 ^ 2) * (R0 ^ 2 / (4 : ℝ) ^ (k + 1)) = 1 := by
        field_simp
      rw [hmul, one_smul]
    rw [hinv_inv, hsmul_inv] at h1
    intro v
    have hnn : 0 ≤ v ⬝ᵥ ((A_ex - (R0 ^ 2 / (4 : ℝ) ^ (k + 1)) •
        (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) := by
      simpa using h1.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hnn
    linarith
  have hquad_err : ∀ v : Fin n → ℝ,
      |v ⬝ᵥ ((A_new - β • A_ex) *ᵥ v)| ≤ ε * (v ⬝ᵥ (A_ex *ᵥ v)) := by
    intro v
    have h1 := abs_quadForm_le_of_entry_le (E := A_new - β • A_ex) (η := 1 / D)
      (by positivity) (fun i j => hA_err i j) v
    simp only [Fintype.card_fin] at h1
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : nR * (1 / D) * (v ⬝ᵥ v) ≤ ε * ((R0 ^ 2 / (4 : ℝ) ^ (k + 1)) * (v ⬝ᵥ v)) := by
      have : nR * (1 / D) = nR / D := by ring
      rw [this, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hD_margin3 hvv
    have h3 := mul_le_mul_of_nonneg_left (hA_ex_ge v) hε_pos.le
    linarith
  have hloewner_lo : (A_new - (β - ε) • A_ex).PosSemidef := by
    set M : Matrix (Fin n) (Fin n) ℝ := A_new - (β - ε) • A_ex
    refine ⟨hA_new_sym.sub (hA_ex_pd.isHermitian.smul (IsSelfAdjoint.all _)), fun x => ?_⟩
    set v : Fin n → ℝ := fun i => x i
    have hsum : ∑ i, ∑ j, star (x i) * M i j * x j =
        v ⬝ᵥ ((A_new - β • A_ex) *ᵥ v) + ε * (v ⬝ᵥ (A_ex *ᵥ v)) := by
      simp only [M, v, star_trivial, dotProduct, mulVec, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp [Finsupp.sum])]
    have hfin : (∑ i, x.sum fun j xj => star (x i) * M i j * xj) =
        ∑ i, ∑ j, star (x i) * M i j * x j :=
      Finset.sum_congr rfl fun i _ =>
        Finsupp.sum_fintype _ _ (fun _ => by simp only [mul_zero])
    rw [hfin, hsum]
    have := (abs_le.mp (hquad_err v)).1
    linarith
  have hloewner_hi : ((β + ε) • A_ex - A_new).PosSemidef := by
    set M : Matrix (Fin n) (Fin n) ℝ := (β + ε) • A_ex - A_new
    refine ⟨(hA_ex_pd.isHermitian.smul (IsSelfAdjoint.all _)).sub hA_new_sym, fun x => ?_⟩
    set v : Fin n → ℝ := fun i => x i
    have hsum : ∑ i, ∑ j, star (x i) * M i j * x j =
        ε * (v ⬝ᵥ (A_ex *ᵥ v)) - v ⬝ᵥ ((A_new - β • A_ex) *ᵥ v) := by
      simp only [M, v, star_trivial, dotProduct, mulVec, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp [Finsupp.sum])]
    have hfin : (∑ i, x.sum fun j xj => star (x i) * M i j * xj) =
        ∑ i, ∑ j, star (x i) * M i j * x j :=
      Finset.sum_congr rfl fun i _ =>
        Finsupp.sum_fintype _ _ (fun _ => by simp only [mul_zero])
    rw [hfin, hsum]
    have := (abs_le.mp (hquad_err v)).2
    linarith
  have hβmε_gt1 : 1 < β - ε := by
    have : 1 < (1 + ε) ^ 2 := by nlinarith
    linarith
  have hA_new_pd : A_new.PosDef :=
    posDef_of_posDef_le (hA_ex_pd.smul (by linarith)) hloewner_lo
  have hinv_le : ((β - ε)⁻¹ • A_ex⁻¹ - A_new⁻¹).PosSemidef := by
    have h1 := posDef_inv_le_inv_of_le (hA_ex_pd.smul (by linarith : 0 < β - ε)) hloewner_lo
    have hinv_smul : ((β - ε) • A_ex)⁻¹ = (β - ε)⁻¹ • A_ex⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (by linarith), one_smul,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det A_ex).mp hA_ex_pd.isUnit)]
    rwa [hinv_smul] at h1
  have hA_new_sub : P ⊆ Matrix.ellipsoid A_new c_new := by
    intro x hx
    have hx_half : x ∈ Matrix.ellipsoid A c ∩ {y | a ⬝ᵥ y ≤ a ⬝ᵥ c} :=
      ⟨hA_sub hx, ha_cut x hx⟩
    have hx_ex : x ∈ Matrix.ellipsoid A_ex c_ex :=
      Matrix.ellipsoid_inter_halfspace_subset hA_pd ha_ne c hx_half
    rw [Matrix.mem_ellipsoid] at hx_ex ⊢
    set u : Fin n → ℝ := x - c_ex
    set δ : Fin n → ℝ := c_ex - c_new
    have hx_split : x - c_new = u + δ := by ext j; simp [u, δ]
    have hδ_quad : δ ⬝ᵥ (A_ex⁻¹ *ᵥ δ) ≤ ε ^ 2 := by
      have h1 := hA_ex_inv_le δ
      have hδ_norm : δ ⬝ᵥ δ ≤ nR * (4 / D ^ 2) := by
        simp only [dotProduct]
        calc ∑ j : Fin n, δ j * δ j
            ≤ ∑ _j : Fin n, (2 / D) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hj : |δ j| ≤ 2 / D := by
                simpa [δ, abs_sub_comm] using hc_err j
              rw [← sq, ← sq_abs (δ j)]
              exact pow_le_pow_left₀ (abs_nonneg _) hj 2
          _ = nR * (4 / D ^ 2) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp only [nR]; ring
      have h2 : ((4 : ℝ) ^ (k + 1) / R0 ^ 2) * (δ ⬝ᵥ δ) ≤
          16 * nR * (4 : ℝ) ^ k / (R0 ^ 2 * D ^ 2) := by
        have hpow : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
        calc ((4 : ℝ) ^ (k + 1) / R0 ^ 2) * (δ ⬝ᵥ δ)
            ≤ ((4 : ℝ) ^ (k + 1) / R0 ^ 2) * (nR * (4 / D ^ 2)) :=
              mul_le_mul_of_nonneg_left hδ_norm (by positivity)
          _ = 16 * nR * (4 : ℝ) ^ k / (R0 ^ 2 * D ^ 2) := by rw [hpow]; ring
      linarith [h1, h2, hD_margin2]
    have hcs := hA_ex_pd.inv.star_dotProduct_mulVec_mul_le u δ
    simp only [star_trivial] at hcs
    have hδ_nn : 0 ≤ δ ⬝ᵥ (A_ex⁻¹ *ᵥ δ) := by
      simpa using hA_ex_pd.inv.posSemidef.dotProduct_mulVec_nonneg δ
    have hcross : u ⬝ᵥ (A_ex⁻¹ *ᵥ δ) ≤ ε := by
      have hsq : (u ⬝ᵥ (A_ex⁻¹ *ᵥ δ)) ^ 2 ≤ ε ^ 2 := by
        calc (u ⬝ᵥ (A_ex⁻¹ *ᵥ δ)) ^ 2 ≤ (u ⬝ᵥ (A_ex⁻¹ *ᵥ u)) * (δ ⬝ᵥ (A_ex⁻¹ *ᵥ δ)) := by
              simpa [sq] using hcs
          _ ≤ 1 * ε ^ 2 := mul_le_mul hx_ex hδ_quad hδ_nn zero_le_one
          _ = ε ^ 2 := one_mul _
      exact (le_abs_self _).trans (le_of_sq_le_sq (by rwa [sq_abs]) hε_pos.le)
    have hsym_cross : δ ⬝ᵥ (A_ex⁻¹ *ᵥ u) = u ⬝ᵥ (A_ex⁻¹ *ᵥ δ) := by
      have hT : A_ex⁻¹ᵀ = A_ex⁻¹ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_ex_pd.inv.isHermitian.eq
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
    have hsum_quad : (u + δ) ⬝ᵥ (A_ex⁻¹ *ᵥ (u + δ)) ≤ (1 + ε) ^ 2 := by
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym_cross]
      nlinarith [hx_ex, hδ_quad, hcross]
    have hnn_inv : 0 ≤ (u + δ) ⬝ᵥ (((β - ε)⁻¹ • A_ex⁻¹ - A_new⁻¹) *ᵥ (u + δ)) := by
      simpa using hinv_le.dotProduct_mulVec_nonneg (u + δ)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hnn_inv
    rw [hx_split]
    have hfinal : (β - ε)⁻¹ * ((u + δ) ⬝ᵥ (A_ex⁻¹ *ᵥ (u + δ))) ≤ 1 := by
      rw [inv_mul_le_iff₀ (by linarith)]
      linarith
    linarith
  have hA_new_hi : ((R0 ^ 2 * (2 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      A_new).PosSemidef := by
    have hcut := centralCutShape_le_four_thirds hA_pd ha_ne
    have h1 : (((β + ε) * (4 / 3)) • A - (β + ε) • A_ex).PosSemidef := by
      have : ((β + ε) * (4 / 3)) • A - (β + ε) • A_ex = (β + ε) • ((4 / 3 : ℝ) • A - A_ex) := by
        rw [smul_sub, smul_smul]
      rw [this]
      exact hcut.smul (by positivity)
    have h2 : ((2 : ℝ) • A - ((β + ε) * (4 / 3)) • A).PosSemidef := by
      rw [← sub_smul]
      exact hA_pd.posSemidef.smul (sub_nonneg.mpr hbe2)
    have h3 : ((R0 ^ 2 * (2 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        (2 : ℝ) • A).PosSemidef := by
      have : (R0 ^ 2 * (2 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • A =
          (2 : ℝ) • ((R0 ^ 2 * (2 : ℝ) ^ k) • (1 : Matrix (Fin n) (Fin n) ℝ) - A) := by
        rw [smul_sub, smul_smul, pow_succ]; ring_nf
      rw [this]
      exact hA_hi.smul (by norm_num)
    have hsum : (R0 ^ 2 * (2 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) - A_new =
        ((R0 ^ 2 * (2 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • A) +
        ((2 : ℝ) • A - ((β + ε) * (4 / 3)) • A) +
        (((β + ε) * (4 / 3)) • A - (β + ε) • A_ex) +
        ((β + ε) • A_ex - A_new) := by abel
    rw [hsum]
    exact ((h3.add h2).add h1).add hloewner_hi
  have hA_new_lo : (((4 : ℝ) ^ (k + 1) / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      A_new⁻¹).PosSemidef := by
    have hinv1 : (A_ex⁻¹ - (β - ε)⁻¹ • A_ex⁻¹).PosSemidef := by
      have : A_ex⁻¹ - (β - ε)⁻¹ • A_ex⁻¹ = (1 - (β - ε)⁻¹) • A_ex⁻¹ := by
        rw [sub_smul, one_smul]
      rw [this]
      refine hA_ex_pd.inv.posSemidef.smul (sub_nonneg.mpr ?_)
      exact inv_le_one_of_one_le₀ hβmε_gt1.le
    have hsum : ((4 : ℝ) ^ (k + 1) / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - A_new⁻¹ =
        (((4 : ℝ) ^ (k + 1) / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - A_ex⁻¹) +
        (A_ex⁻¹ - (β - ε)⁻¹ • A_ex⁻¹) +
        ((β - ε)⁻¹ • A_ex⁻¹ - A_new⁻¹) := by abel
    rw [hsum]
    exact (hinv_ex.add hinv1).add hinv_le
  have hA_new_det : Real.sqrt A_new.det ≤
      Real.exp (-((k + 1 : ℕ) : ℝ) / (4 * (nR + 1))) * R0 ^ n := by
    have hvol := Matrix.volume_ellipsoid_centralCut_lt hA_pd ha_ne c
    rw [Matrix.volume_ellipsoid hA_ex_pd, Matrix.volume_ellipsoid hA_pd, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, Fintype.card_fin] at hvol
    have hsqrt_ex : Real.sqrt A_ex.det < Real.exp (-1 / (2 * (nR + 1))) * Real.sqrt A.det := by
      have hof : ENNReal.ofReal (Real.sqrt A_ex.det) <
          ENNReal.ofReal (Real.exp (-1 / (2 * (nR + 1))) * Real.sqrt A.det) := by
        by_contra hge
        push Not at hge
        have hmul := mul_le_mul_left hge
          (volume (Matrix.ellipsoid (1 : Matrix (Fin n) (Fin n) ℝ) 0))
        exact absurd hvol (not_lt.mpr hmul)
      have hpos_rhs : 0 < Real.exp (-1 / (2 * (nR + 1))) * Real.sqrt A.det :=
        mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hA_pd.det_pos)
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mp hof
    have hdet_le := posDef_det_le_det_of_le hA_new_pd hloewner_hi
    rw [Matrix.det_smul, Fintype.card_fin] at hdet_le
    have hβpε_ge1 : 1 ≤ (β + ε) ^ n := one_le_pow₀ (by dsimp only [β, ε]; linarith [hε_pos])
    have hsqrt_pow : Real.sqrt ((β + ε) ^ n) ≤ (β + ε) ^ n := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hstep : Real.sqrt A_new.det ≤ Real.exp (-1 / (4 * (nR + 1))) * Real.sqrt A.det := by
      calc Real.sqrt A_new.det
          ≤ Real.sqrt ((β + ε) ^ n * A_ex.det) := Real.sqrt_le_sqrt hdet_le
        _ = Real.sqrt ((β + ε) ^ n) * Real.sqrt A_ex.det := Real.sqrt_mul (by positivity) _
        _ ≤ (β + ε) ^ n * Real.sqrt A_ex.det :=
            mul_le_mul_of_nonneg_right hsqrt_pow (Real.sqrt_nonneg _)
        _ ≤ Real.exp (1 / (5 * (nR + 1))) *
            (Real.exp (-1 / (2 * (nR + 1))) * Real.sqrt A.det) :=
            mul_le_mul hbe3 hsqrt_ex.le (Real.sqrt_nonneg _) (Real.exp_pos _).le
        _ = (Real.exp (1 / (5 * (nR + 1))) * Real.exp (-1 / (2 * (nR + 1)))) *
            Real.sqrt A.det := by ring
        _ ≤ Real.exp (-1 / (4 * (nR + 1))) * Real.sqrt A.det :=
            mul_le_mul_of_nonneg_right hbe4 (Real.sqrt_nonneg _)
    calc Real.sqrt A_new.det
        ≤ Real.exp (-1 / (4 * (nR + 1))) * Real.sqrt A.det := hstep
      _ ≤ Real.exp (-1 / (4 * (nR + 1))) *
          (Real.exp (-(k : ℝ) / (4 * (nR + 1))) * R0 ^ n) :=
          mul_le_mul_of_nonneg_left hA_det (Real.exp_pos _).le
      _ = (Real.exp (-1 / (4 * (nR + 1))) * Real.exp (-(k : ℝ) / (4 * (nR + 1)))) * R0 ^ n := by
          ring
      _ = Real.exp (-((k + 1 : ℕ) : ℝ) / (4 * (nR + 1))) * R0 ^ n := by
          rw [← Real.exp_add]; congr 2; push_cast; ring
  exact ⟨hA_new_pd, hA_new_sub, hA_new_hi, hA_new_lo, hA_new_det⟩

/-! ## Single-Step Preservation of the Ellipsoid Invariant -/

private lemma lpEllipsoidStep_inv {C : List LinearInequality} (hok : lpZeroRowsOk C = true)
    (hn : 1 ≤ lpNumVars C) {k : ℕ} (hk : k < lpNumIters (lpNumVars C) (lpEncLen C))
    {st : LPState} (hinv : LPEllipsoidInv C k st) :
    LPEllipsoidInv C (k + 1) (lpEllipsoidStep (lpMakeParam C) st) := by
  set n := lpNumVars C with hn_def
  set L := lpEncLen C with hL_def
  have hDpos : (0 : ℝ) < (((lpDenom n L : ℕ) : ℤ) : ℝ) := by dsimp only [lpDenom_eq]; positivity
  have hDposZ : (0 : ℤ) < ((lpDenom n L : ℕ) : ℤ) := by dsimp only [lpDenom_eq]; positivity
  have hD_ge1 : (1 : ℝ) ≤ (((lpDenom n L : ℕ) : ℤ) : ℝ) := by
    dsimp only [lpDenom_eq]; exact_mod_cast Nat.one_le_two_pow
  have hR0pos : (0 : ℝ) < ((lpR0 L : ℕ) : ℝ) := by dsimp only [lpR0_eq]; positivity
  have hR0_ge2 : (2 : ℝ) ≤ ((lpR0 L : ℕ) : ℝ) := by
    dsimp only [lpR0_eq]
    have : 2 ≤ 2 ^ (lpExpE L + L + 1) := by
      have h1 : 1 ≤ lpExpE L + L + 1 := by omega
      simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num : 0 < 2) h1
    exact_mod_cast this
  have hmargins := lp_denom_margins hn (lpNumVars_le_lpEncLen C) hk
  rw [← hL_def] at hmargins
  have hD_cast0 : ((lpDenom n L : ℕ) : ℝ) = (((lpDenom n L : ℕ) : ℤ) : ℝ) :=
    (Int.cast_natCast _).symm
  rw [hD_cast0] at hmargins
  have hsep := lpSeparate_spec hok st.2.1
  dsimp only at hsep
  rw [← hn_def, ← hL_def] at hsep
  unfold LPEllipsoidInv at hinv ⊢
  dsimp only at hinv ⊢
  rw [← hn_def, ← hL_def] at hinv ⊢
  dsimp only [lpEllipsoidStep_eq]
  by_cases hst : st.1 = true
  · simp only [hst, ↓reduceIte]
    generalize ((lpDenom n L : ℕ) : ℤ) = D at hinv ⊢
    generalize ((lpR0 L : ℕ) : ℝ) = R0 at hR0pos hinv ⊢
    rcases hinv with ⟨hlen_c, hlen_M, hlen_row, hsym_M, hc_bd, hM_bd, htrue, _⟩
    refine ⟨hlen_c, hlen_M, hlen_row, hsym_M, fun j => ?_, fun i j => ?_, fun _ => htrue hst,
      fun h => by simp only [Bool.true_eq_false] at h⟩
    · have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      exact (hc_bd j).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    · have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      exact (hM_bd i j).trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg R0))
  · have hstf : st.1 = false := Bool.eq_false_iff.mpr hst
    simp only [hstf, Bool.false_eq_true, ↓reduceIte]
    cases hsep_eq : lpSeparate (lpMakeParam C) st.2.1 with
    | none =>
      rw [hsep_eq] at hsep
      generalize ((lpDenom n L : ℕ) : ℤ) = D at hinv hsep ⊢
      generalize ((lpR0 L : ℕ) : ℝ) = R0 at hR0pos hinv ⊢
      rcases hinv with ⟨hlen_c, hlen_M, hlen_row, hsym_M, hc_bd, hM_bd, _, _⟩
      refine ⟨hlen_c, hlen_M, hlen_row, hsym_M, fun j => ?_, fun i j => ?_, fun _ => hsep,
        fun h => by simp only [Bool.true_eq_false] at h⟩
      · have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        exact (hc_bd j).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      · have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        exact (hM_bd i j).trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg R0))
    | some a_list =>
      rw [hsep_eq] at hsep
      have hparam : lpMakeParam C =
          (C, n, ((lpDenom n L : ℕ) : ℤ), ((lpQeps L : ℕ) : ℤ), ((lpRbox L : ℕ) : ℤ)) := rfl
      rw [hparam]
      dsimp only
      generalize ((lpDenom n L : ℕ) : ℤ) = D at hDpos hDposZ hD_ge1 hmargins hsep hinv ⊢
      generalize ((lpR0 L : ℕ) : ℝ) = R0 at hR0pos hR0_ge2 hmargins hinv ⊢
      clear hparam hD_cast0
      have hDnat : (D.natAbs : ℝ) = (D : ℝ) := by
        have h1 : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg hDposZ.le
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) h1
      rcases hinv with ⟨hlen_c, hlen_M, hlen_row, hsym_M, hc_bd, hM_bd, _, hfalse⟩
      obtain ⟨hA_pd, hA_sub, hA_hi, hA_lo, hA_det⟩ := hfalse hstf
      obtain ⟨ha_len, ⟨j₀, hj₀⟩, ha_bd, ha_cut⟩ := hsep
      obtain ⟨hD_margin1, hD_margin2, hD_margin3, hD_margin4⟩ := hmargins
      set c := lpStateCenter n D st.2.1
      set A := lpStateMat n D st.2.2
      set a : Fin n → ℝ := fun j => (a_list.getD j.1 0 : ℝ)
      have ha_ne : a ≠ 0 := by
        intro h
        have := congrFun h j₀
        simp only [a, Pi.zero_apply, Int.cast_eq_zero] at this
        exact hj₀ this
      have ha_norm_ge1 : 1 ≤ a ⬝ᵥ a := by
        have hj1 : (1 : ℝ) ≤ |a j₀| := by
          have : (1 : ℤ) ≤ |a_list.getD j₀.1 0| := Int.one_le_abs hj₀
          dsimp only [a]; exact_mod_cast this
        have hsq : (1 : ℝ) ≤ a j₀ * a j₀ := by nlinarith [sq_abs (a j₀)]
        have hle := Finset.single_le_sum (f := fun j : Fin n => a j * a j)
          (fun j _ => mul_self_nonneg _) (Finset.mem_univ j₀)
        exact hsq.trans hle
      set w_int : List ℤ := (List.range n).map fun i =>
        ListMatrix.dotProduct n (st.2.2.getD i []) a_list
      set q_int : ℤ := ListMatrix.dotProduct n a_list w_int
      have hw_eq : ∀ i : Fin n, (w_int.getD i.1 0 : ℝ) = (D : ℝ) * (A *ᵥ a) i := by
        intro i
        rw [getD_map_range _ _ _ i.2, listDotProduct_eq_sum_fin]
        simp only [Int.cast_sum, Int.cast_mul, mulVec, dotProduct, A, lpStateMat, Matrix.of_apply,
          a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by field_simp [hDpos.ne']
      have hq_eq : (q_int : ℝ) = (D : ℝ) * (a ⬝ᵥ (A *ᵥ a)) := by
        dsimp only [q_int]
        rw [listDotProduct_eq_sum_fin]
        simp only [Int.cast_sum, Int.cast_mul, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hw_eq i]; ring
      set lam_min : ℝ := R0 ^ 2 / (4 : ℝ) ^ k
      set lam_max : ℝ := R0 ^ 2 * (2 : ℝ) ^ k
      have hlam_min_pos : 0 < lam_min := by dsimp only [lam_min]; positivity
      have hlam_max_pos : 0 < lam_max := by dsimp only [lam_max]; positivity
      have hA_ge_min : (A - lam_min • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
        have h1 := posDef_inv_le_inv_of_le hA_pd.inv hA_lo
        have hinv_inv : (A⁻¹)⁻¹ = A := Matrix.nonsing_inv_nonsing_inv A
          ((isUnit_iff_isUnit_det A).mp hA_pd.isUnit)
        have hsmul_inv : (((4 : ℝ) ^ k / R0 ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
            lam_min • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          refine Matrix.inv_eq_right_inv ?_
          rw [smul_mul_smul_comm, mul_one]
          have hmul : ((4 : ℝ) ^ k / R0 ^ 2) * lam_min = 1 := by
            dsimp only [lam_min]; field_simp
          rw [hmul, one_smul]
        rwa [hinv_inv, hsmul_inv] at h1
      set q : ℝ := a ⬝ᵥ (A *ᵥ a)
      have hq_ge : lam_min ≤ q := by
        have hnn : 0 ≤ a ⬝ᵥ ((A - lam_min • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ a) := by
          simpa using hA_ge_min.dotProduct_mulVec_nonneg a
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul] at hnn
        nlinarith [ha_norm_ge1, hlam_min_pos]
      have hq_pos : 0 < q := hlam_min_pos.trans_le hq_ge
      have hq_int_pos : (0 : ℤ) < q_int := by
        have hqR : (0 : ℝ) < (q_int : ℝ) := by rw [hq_eq]; positivity
        exact_mod_cast hqR
      have hq_natAbs : (q_int.natAbs : ℝ) = (q_int : ℝ) := by
        have h1 : (q_int.natAbs : ℤ) = q_int := Int.natAbs_of_nonneg hq_int_pos.le
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) h1
      set A_ex := Matrix.centralCutShape A a
      set c_ex := Matrix.centralCutCenter A c a
      set nR : ℝ := (n : ℝ)
      set β : ℝ := 1 + 1 / (6 * nR * (nR + 1))
      set s_root : ℕ := Nat.sqrt (q_int.natAbs * D.natAbs * D.natAbs * D.natAbs)
      set c_den : ℕ := (n + 1) * s_root
      set c_int' : List ℤ := (List.range n).map fun j =>
        st.2.1.getD j 0 - intTruncDiv (w_int.getD j 0 * D * D) c_den
      set M_int' : List (List ℤ) :=
        if n = 1 then
          [[intTruncDiv (13 * (st.2.2.getD 0 []).getD 0 0) 48]]
        else
          let coeff : ℤ := (6 * (n : ℤ) * ((n : ℤ) + 1) + 1) * (n : ℤ)
          let m_den : ℕ := 6 * (n + 1) * (n + 1) * (n * n - 1) * q_int.natAbs
          (List.range n).map fun i =>
            (List.range n).map fun j =>
              intTruncDiv
                (coeff * (((n : ℤ) + 1) * q_int * (st.2.2.getD i []).getD j 0 -
                  2 * w_int.getD i 0 * w_int.getD j 0))
                m_den
      set c_new := lpStateCenter n D c_int'
      set A_new := lpStateMat n D M_int'
      set X_nat : ℕ := q_int.natAbs * D.natAbs * D.natAbs * D.natAbs
      have hX_eq : (X_nat : ℝ) = ((D : ℝ) ^ 2 * Real.sqrt q) ^ 2 := by
        dsimp only [X_nat]
        push_cast
        rw [hq_natAbs, hDnat, hq_eq, mul_pow, Real.sq_sqrt hq_pos.le]
        ring
      have hsqrtX_eq : Real.sqrt (X_nat : ℝ) = (D : ℝ) ^ 2 * Real.sqrt q := by
        rw [hX_eq, Real.sqrt_sq (by positivity)]
      have hs_le : (s_root : ℝ) ≤ (D : ℝ) ^ 2 * Real.sqrt q := by
        rw [← hsqrtX_eq, Real.le_sqrt (by positivity) (by positivity), sq]
        exact_mod_cast Nat.sqrt_le X_nat
      have hs_ge : (D : ℝ) ^ 2 * Real.sqrt q - 1 < (s_root : ℝ) := by
        have hlt : X_nat < (s_root + 1) ^ 2 := by
          simpa [sq] using Nat.lt_succ_sqrt X_nat
        have hltR : ((D : ℝ) ^ 2 * Real.sqrt q) ^ 2 < ((s_root : ℝ) + 1) ^ 2 := by
          rw [← hX_eq]; exact_mod_cast hlt
        have hlt2 : (D : ℝ) ^ 2 * Real.sqrt q < (s_root : ℝ) + 1 := by
          nlinarith [Real.sqrt_nonneg q, hDpos]
        linarith
      have hD2sq_ge2 : 2 ≤ (D : ℝ) ^ 2 * Real.sqrt q := by
        have hsq_ge : R0 / (2 : ℝ) ^ k ≤ Real.sqrt q := by
          rw [Real.le_sqrt (by positivity) hq_pos.le]
          have hpow : (R0 / (2 : ℝ) ^ k) ^ 2 = lam_min := by
            dsimp only [lam_min]
            rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul]
            norm_num
          rw [hpow]; exact hq_ge
        have h1 : (D : ℝ) * (R0 / (2 : ℝ) ^ k) ≤ (D : ℝ) ^ 2 * Real.sqrt q := by
          have : (D : ℝ) * (R0 / (2 : ℝ) ^ k) ≤ (D : ℝ) ^ 2 * (R0 / (2 : ℝ) ^ k) := by
            have hDle : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith [hD_ge1]
            exact mul_le_mul_of_nonneg_right hDle (by positivity)
          exact this.trans (mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg _))
        linarith [show (D : ℝ) * (R0 / (2 : ℝ) ^ k) = (D : ℝ) * R0 / (2 : ℝ) ^ k by ring]
      have hs_half : (D : ℝ) ^ 2 * Real.sqrt q / 2 ≤ (s_root : ℝ) := by linarith
      have hs_pos : 0 < s_root := by
        have : (0 : ℝ) < (s_root : ℝ) := by linarith
        exact_mod_cast this
      have hcden_pos : 0 < c_den := Nat.mul_pos (Nat.succ_pos n) hs_pos
      have hAa_bd : ∀ j : Fin n, |(A *ᵥ a) j| ≤ Real.sqrt lam_max * Real.sqrt q := by
        intro j
        let ej : Fin n → ℝ := Pi.single j 1
        have hej_dot : ej ⬝ᵥ (A *ᵥ a) = (A *ᵥ a) j := by
          simp only [ej, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hej_diag : ej ⬝ᵥ (A *ᵥ ej) = A j j := by
          simp only [ej, dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hcs := hA_pd.star_dotProduct_mulVec_mul_le ej a
        simp only [star_trivial, hej_dot, hej_diag] at hcs
        have hAjj : A j j ≤ lam_max :=
          (le_abs_self _).trans (abs_entry_le_of_le_smul_one hA_pd hA_hi j j)
        have hsq : ((A *ᵥ a) j) ^ 2 ≤ (Real.sqrt lam_max * Real.sqrt q) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hlam_max_pos.le, Real.sq_sqrt hq_pos.le]
          have h1 : ((A *ᵥ a) j) ^ 2 ≤ A j j * q := by simpa only [sq] using hcs
          exact h1.trans (mul_le_mul_of_nonneg_right hAjj hq_pos.le)
        rw [← sq_abs ((A *ᵥ a) j)] at hsq
        exact le_of_sq_le_sq hsq (by positivity)
      have hc_err : ∀ j : Fin n, |c_new j - c_ex j| ≤ 2 / (D : ℝ) := by
        intro j
        have hc_new_j : c_new j =
            c j - (intTruncDiv (w_int.getD j.1 0 * D * D) c_den : ℝ) / (D : ℝ) := by
          unfold c_new c lpStateCenter
          rw [getD_map_range _ _ _ j.2, Int.cast_sub, sub_div]
        have hc_ex_j : c_ex j = c j - (A *ᵥ a) j / ((nR + 1) * Real.sqrt q) := by
          unfold c_ex Matrix.centralCutCenter Matrix.centralCutDir
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
          have hq_ne : Real.sqrt (a ⬝ᵥ (A *ᵥ a)) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
          dsimp only [nR, q]
          have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hq_ne, hn1_ne]
        set u_j : ℤ := w_int.getD j.1 0 * D * D
        have hu_div : (u_j : ℝ) / (c_den : ℝ) / (D : ℝ) =
            (A *ᵥ a) j / (nR + 1) * ((D : ℝ) ^ 2 / (s_root : ℝ)) := by
          dsimp only [u_j, c_den, nR]
          push_cast
          rw [hw_eq j]
          have hs_ne : (s_root : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
          have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hDpos.ne', hs_ne, hn1_ne]
        have hdiff : c_new j - c_ex j =
            ((u_j : ℝ) / (c_den : ℝ) - (intTruncDiv u_j c_den : ℝ)) / (D : ℝ) +
            ((A *ᵥ a) j / (nR + 1)) * (1 / Real.sqrt q - (D : ℝ) ^ 2 / (s_root : ℝ)) := by
          rw [hc_new_j, hc_ex_j]
          have h2 : (A *ᵥ a) j / ((nR + 1) * Real.sqrt q) =
              (A *ᵥ a) j / (nR + 1) * (1 / Real.sqrt q) := by
            rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, one_div]
          linarith [hu_div,
            show ((u_j : ℝ) / (c_den : ℝ) - (intTruncDiv u_j c_den : ℝ)) / (D : ℝ) =
              (u_j : ℝ) / (c_den : ℝ) / (D : ℝ) - (intTruncDiv u_j c_den : ℝ) / (D : ℝ) by ring]
        have ht1 : |((u_j : ℝ) / (c_den : ℝ) - (intTruncDiv u_j c_den : ℝ)) / (D : ℝ)| ≤
            1 / (D : ℝ) := by
          rw [abs_div, abs_of_pos hDpos, abs_sub_comm]
          exact div_le_div_of_nonneg_right (abs_intTruncDiv_sub_div_le u_j hcden_pos) hDpos.le
        have ht2 : |((A *ᵥ a) j / (nR + 1)) * (1 / Real.sqrt q - (D : ℝ) ^ 2 / (s_root : ℝ))| ≤
            1 / (D : ℝ) := by
          have hn1_ge1 : (1 : ℝ) ≤ nR + 1 := by
            dsimp only [nR]; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hs_posR : (0 : ℝ) < (s_root : ℝ) := Nat.cast_pos.mpr hs_pos
          have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
          rw [abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < nR + 1)]
          have hsub_eq : 1 / Real.sqrt q - (D : ℝ) ^ 2 / (s_root : ℝ) =
              ((s_root : ℝ) - (D : ℝ) ^ 2 * Real.sqrt q) / (Real.sqrt q * (s_root : ℝ)) := by
            field_simp [hs_posR.ne', hsq_pos.ne']
          rw [hsub_eq, abs_div, abs_of_pos (mul_pos hsq_pos hs_posR)]
          have hs_diff : |(s_root : ℝ) - (D : ℝ) ^ 2 * Real.sqrt q| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          have hstep1 : |(A *ᵥ a) j| / (nR + 1) *
              (|(s_root : ℝ) - (D : ℝ) ^ 2 * Real.sqrt q| / (Real.sqrt q * (s_root : ℝ))) ≤
              (Real.sqrt lam_max * Real.sqrt q) / 1 * (1 / (Real.sqrt q * (s_root : ℝ))) := by
            have h1 : |(A *ᵥ a) j| / (nR + 1) ≤ (Real.sqrt lam_max * Real.sqrt q) / 1 := by
              rw [div_one]
              calc |(A *ᵥ a) j| / (nR + 1) ≤ |(A *ᵥ a) j| / 1 :=
                    div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hn1_ge1
                _ = |(A *ᵥ a) j| := div_one _
                _ ≤ Real.sqrt lam_max * Real.sqrt q := hAa_bd j
            have h2 : |(s_root : ℝ) - (D : ℝ) ^ 2 * Real.sqrt q| / (Real.sqrt q * (s_root : ℝ)) ≤
                1 / (Real.sqrt q * (s_root : ℝ)) :=
              div_le_div_of_nonneg_right hs_diff (mul_pos hsq_pos hs_posR).le
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
          have hstep2 : (Real.sqrt lam_max * Real.sqrt q) / 1 *
              (1 / (Real.sqrt q * (s_root : ℝ))) = Real.sqrt lam_max / (s_root : ℝ) := by
            field_simp [hsq_pos.ne']
          have hstep3 : Real.sqrt lam_max / (s_root : ℝ) ≤
              2 * Real.sqrt lam_max / ((D : ℝ) ^ 2 * Real.sqrt q) := by
            rw [div_le_div_iff₀ hs_posR (mul_pos (sq_pos_of_pos hDpos) hsq_pos)]
            have hhalf2 : (D : ℝ) ^ 2 * Real.sqrt q ≤ 2 * (s_root : ℝ) := by linarith
            calc Real.sqrt lam_max * ((D : ℝ) ^ 2 * Real.sqrt q)
                ≤ Real.sqrt lam_max * (2 * (s_root : ℝ)) :=
                  mul_le_mul_of_nonneg_left hhalf2 (Real.sqrt_nonneg lam_max)
              _ = 2 * Real.sqrt lam_max * (s_root : ℝ) := by ring
          have hratio : Real.sqrt lam_max / Real.sqrt q ≤ (2 : ℝ) ^ (2 * lpNumIters n L) := by
            rw [div_le_iff₀ hsq_pos]
            have hsq_le : lam_max ≤ ((2 : ℝ) ^ (2 * lpNumIters n L)) ^ 2 * q := by
              have hratio_lam : lam_max = (8 : ℝ) ^ k * lam_min := by
                dsimp only [lam_max, lam_min]
                have h8 : (8 : ℝ) ^ k / (4 : ℝ) ^ k = (2 : ℝ) ^ k := by
                  rw [← div_pow]; norm_num
                calc R0 ^ 2 * (2 : ℝ) ^ k = R0 ^ 2 * ((8 : ℝ) ^ k / (4 : ℝ) ^ k) := by rw [h8]
                  _ = (8 : ℝ) ^ k * (R0 ^ 2 / (4 : ℝ) ^ k) := by ring
              have h8le : (8 : ℝ) ^ k ≤ ((2 : ℝ) ^ (2 * lpNumIters n L)) ^ 2 := by
                have h8 : (8 : ℝ) ^ k = (2 : ℝ) ^ (3 * k) := by
                  rw [pow_mul]; norm_num
                have h2 : ((2 : ℝ) ^ (2 * lpNumIters n L)) ^ 2 =
                    (2 : ℝ) ^ (4 * lpNumIters n L) := by
                  rw [← pow_mul]; ring_nf
                rw [h8, h2]
                exact pow_le_pow_right₀ (by norm_num) (by omega)
              calc lam_max = (8 : ℝ) ^ k * lam_min := hratio_lam
                _ ≤ ((2 : ℝ) ^ (2 * lpNumIters n L)) ^ 2 * lam_min :=
                  mul_le_mul_of_nonneg_right h8le hlam_min_pos.le
                _ ≤ ((2 : ℝ) ^ (2 * lpNumIters n L)) ^ 2 * q :=
                  mul_le_mul_of_nonneg_left hq_ge (by positivity)
            calc Real.sqrt lam_max
                ≤ Real.sqrt (((2 : ℝ) ^ (2 * lpNumIters n L)) ^ 2 * q) :=
                  Real.sqrt_le_sqrt hsq_le
              _ = (2 : ℝ) ^ (2 * lpNumIters n L) * Real.sqrt q := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          have hstep4 : 2 * Real.sqrt lam_max / ((D : ℝ) ^ 2 * Real.sqrt q) ≤ 1 / (D : ℝ) := by
            have heq : 2 * Real.sqrt lam_max / ((D : ℝ) ^ 2 * Real.sqrt q) =
                (2 * (Real.sqrt lam_max / Real.sqrt q) / (D : ℝ)) * (1 / (D : ℝ)) := by
              field_simp [hDpos.ne', hsq_pos.ne']
            rw [heq]
            have hfac : 2 * (Real.sqrt lam_max / Real.sqrt q) / (D : ℝ) ≤ 1 := by
              rw [div_le_one hDpos]
              linarith [hratio, hD_margin1]
            calc (2 * (Real.sqrt lam_max / Real.sqrt q) / (D : ℝ)) * (1 / (D : ℝ))
                ≤ 1 * (1 / (D : ℝ)) := mul_le_mul_of_nonneg_right hfac (by positivity)
              _ = 1 / (D : ℝ) := one_mul _
          linarith [hstep1, hstep2, hstep3, hstep4]
        calc |c_new j - c_ex j|
            ≤ |((u_j : ℝ) / (c_den : ℝ) - (intTruncDiv u_j c_den : ℝ)) / (D : ℝ)| +
              |((A *ᵥ a) j / (nR + 1)) * (1 / Real.sqrt q - (D : ℝ) ^ 2 / (s_root : ℝ))| := by
                rw [hdiff]; exact abs_add_le _ _
          _ ≤ 1 / (D : ℝ) + 1 / (D : ℝ) := add_le_add ht1 ht2
          _ = 2 / (D : ℝ) := by ring
      have hM_len : M_int'.length = n ∧ (∀ i < n, (M_int'.getD i []).length = n) ∧
          (∀ i j : Fin n, (M_int'.getD i.1 []).getD j.1 0 = (M_int'.getD j.1 []).getD i.1 0) := by
        dsimp only [M_int']
        split_ifs with hn1
        · refine ⟨by simp only [List.length_cons, List.length_nil, hn1], fun i hi => by
            have hi0 : i = 0 := by omega
            subst hi0
            simp only [List.getD_cons_zero, List.length_cons, List.length_nil, hn1], fun i j => by
            have hi0 : i.1 = 0 := by omega
            have hj0 : j.1 = 0 := by omega
            simp only [hi0, hj0]⟩
        · refine ⟨by simp only [List.length_map, List.length_range], fun i hi => by
            rw [getD_map_range _ _ _ hi]; simp only [List.length_map, List.length_range],
            fun i j => ?_⟩
          conv_lhs => rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2]
          conv_rhs => rw [getD_map_range _ _ _ j.2, getD_map_range _ _ _ i.2]
          congr 1
          rw [hsym_M i j]
          ring
      have hA_err : ∀ i j : Fin n, |A_new i j - (β • A_ex) i j| ≤ 1 / (D : ℝ) := by
        intro i j
        by_cases hn1 : n = 1
        · have hi0 : i.1 = 0 := by omega
          have hj0 : j.1 = 0 := by omega
          have hcard : Fintype.card (Fin n) = 1 := by simp only [Fintype.card_fin, hn1]
          have hAex1 : A_ex = (1 / 4 : ℝ) • A :=
            Matrix.centralCutShape_of_card_eq_one hA_pd ha_ne hcard
          have hβ1 : β = 13 / 12 := by
            dsimp only [β, nR]; rw [hn1]; norm_num
          have hAn : A_new i j =
              (intTruncDiv (13 * (st.2.2.getD 0 []).getD 0 0) 48 : ℝ) / (D : ℝ) := by
            unfold A_new lpStateMat
            dsimp only [Matrix.of_apply, M_int']
            simp only [hn1, ↓reduceIte, hi0, hj0, List.getD_cons_zero]
          have hAx : (β • A_ex) i j =
              ((13 * (st.2.2.getD 0 []).getD 0 0 : ℤ) : ℝ) / (48 : ℝ) / (D : ℝ) := by
            rw [hAex1, hβ1, smul_smul, Matrix.smul_apply, smul_eq_mul]
            unfold A lpStateMat
            simp only [Matrix.of_apply, hi0, hj0, Int.cast_mul, Int.cast_ofNat]
            ring
          rw [hAn, hAx, ← sub_div, abs_div, abs_of_pos hDpos]
          have herr := abs_intTruncDiv_sub_div_le (13 * (st.2.2.getD 0 []).getD 0 0)
            (by norm_num : 0 < 48)
          simp only [Nat.cast_ofNat] at herr
          exact div_le_div_of_nonneg_right herr hDpos.le
        · have hn2 : 2 ≤ n := by omega
          have hcard2 : 2 ≤ Fintype.card (Fin n) := by simp only [Fintype.card_fin]; exact hn2
          have hAex2 : A_ex = (nR ^ 2 / (nR ^ 2 - 1)) • (A - (2 / (nR + 1)) •
              Matrix.vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a)) := by
            simpa only [A_ex, Fintype.card_fin, nR] using
              Matrix.centralCutShape_of_two_le_card A a hcard2
          set coeff : ℤ := (6 * (n : ℤ) * ((n : ℤ) + 1) + 1) * (n : ℤ)
          set m_den : ℕ := 6 * (n + 1) * (n + 1) * (n * n - 1) * q_int.natAbs
          set num_ij : ℤ := coeff * (((n : ℤ) + 1) * q_int * (st.2.2.getD i.1 []).getD j.1 0 -
            2 * w_int.getD i.1 0 * w_int.getD j.1 0)
          have hmden_pos : 0 < m_den := by
            dsimp only [m_den]
            have h1 : 0 < n * n - 1 := by
              have : 4 ≤ n * n := Nat.mul_le_mul hn2 hn2
              omega
            have h2 : 0 < q_int.natAbs := Int.natAbs_pos.mpr hq_int_pos.ne'
            positivity
          have hAn : A_new i j = (intTruncDiv num_ij m_den : ℝ) / (D : ℝ) := by
            unfold A_new lpStateMat
            dsimp only [Matrix.of_apply, M_int']
            simp only [hn1, ↓reduceIte]
            rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2]
          have hAx : (β • A_ex) i j = (num_ij : ℝ) / (m_den : ℝ) / (D : ℝ) := by
            rw [hAex2, smul_smul, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
              Matrix.vecMulVec_apply, smul_eq_mul, smul_eq_mul]
            have hdir : ∀ r : Fin n, Matrix.centralCutDir A a r = (A *ᵥ a) r / Real.sqrt q := by
              intro r
              unfold Matrix.centralCutDir
              simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, q]
            rw [hdir i, hdir j]
            have hAij : ((st.2.2.getD i.1 []).getD j.1 0 : ℝ) = (D : ℝ) * A i j := by
              unfold A lpStateMat; simp only [Matrix.of_apply]; field_simp [hDpos.ne']
            have hm_cast : (m_den : ℝ) =
                6 * (nR + 1) * (nR + 1) * (nR ^ 2 - 1) * ((D : ℝ) * q) := by
              dsimp only [m_den]
              have hnn1 : ((n * n - 1 : ℕ) : ℝ) = nR ^ 2 - 1 := by
                have h1 : 1 ≤ n * n := Nat.mul_le_mul hn hn
                rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one, sq]
              push_cast [hnn1]
              rw [hq_natAbs, hq_eq]
            have hnum_cast : (num_ij : ℝ) =
                (6 * nR * (nR + 1) + 1) * nR *
                  ((nR + 1) * ((D : ℝ) * q) * ((D : ℝ) * A i j) -
                    2 * ((D : ℝ) * (A *ᵥ a) i) * ((D : ℝ) * (A *ᵥ a) j)) := by
              dsimp only [num_ij, coeff, nR]
              push_cast
              rw [hq_eq, hAij, hw_eq i, hw_eq j]
            rw [hm_cast, hnum_cast]
            have hnR_ne : nR ≠ 0 := by dsimp only [nR]; positivity
            have hnR1_ne : nR + 1 ≠ 0 := by dsimp only [nR]; positivity
            have hnn_ne : nR ^ 2 - 1 ≠ 0 := by
              have h2 : (2 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn2
              have h4 : (4 : ℝ) ≤ nR ^ 2 := by
                rw [sq]
                calc (4 : ℝ) = 2 * 2 := by norm_num
                  _ ≤ nR * nR := mul_le_mul h2 h2 (by norm_num) (by linarith)
              linarith
            have hsq_sq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
            dsimp only [β]
            rw [div_mul_div_comm, hsq_sq]
            field_simp [hDpos.ne', hnR_ne, hnR1_ne, hnn_ne, hq_pos.ne']
          rw [hAn, hAx, ← sub_div, abs_div, abs_of_pos hDpos]
          exact div_le_div_of_nonneg_right (abs_intTruncDiv_sub_div_le num_ij hmden_pos) hDpos.le
      have hA_new_sym : A_new.IsHermitian := by
        ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, A_new, lpStateMat, Matrix.of_apply]
        rw [hM_len.2.2 j i]
      obtain ⟨hA_new_pd, hA_new_sub, hA_new_hi, hA_new_lo, hA_new_det⟩ :=
        lpEllipsoidStep_loewner hn hR0pos hDpos hA_pd ha_ne hA_new_sym hA_sub ha_cut
          hA_hi hA_lo hA_det hc_err hA_err hD_margin2 hD_margin3
      have hc_new_bd : ∀ j : Fin n, |c_new j| ≤ 2 * R0 * (2 : ℝ) ^ (k + 1) := by
        intro j
        have hstep_c : |c_ex j - c j| ≤ R0 * (2 : ℝ) ^ k := by
          have hn1_pos : (0 : ℝ) < nR + 1 := by dsimp only [nR]; positivity
          have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
          have heq : c_ex j - c j = -((A *ᵥ a) j / ((nR + 1) * Real.sqrt q)) := by
            unfold c_ex Matrix.centralCutCenter Matrix.centralCutDir
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
            have hsq_ne : Real.sqrt (a ⬝ᵥ (A *ᵥ a)) ≠ 0 := hsq_pos.ne'
            dsimp only [nR, q]
            have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hsq_ne, hn1_ne]
            ring
          rw [heq, abs_neg, abs_div, abs_of_pos (mul_pos hn1_pos hsq_pos)]
          have h1 : |(A *ᵥ a) j| / ((nR + 1) * Real.sqrt q) ≤ Real.sqrt lam_max := by
            rw [div_le_iff₀ (mul_pos hn1_pos hsq_pos)]
            have hn1_ge1 : (1 : ℝ) ≤ nR + 1 := by
              dsimp only [nR]; linarith [Nat.cast_nonneg (α := ℝ) n]
            calc |(A *ᵥ a) j| ≤ Real.sqrt lam_max * Real.sqrt q := hAa_bd j
              _ = Real.sqrt lam_max * (1 * Real.sqrt q) := by ring
              _ ≤ Real.sqrt lam_max * ((nR + 1) * Real.sqrt q) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hn1_ge1 hsq_pos.le) (Real.sqrt_nonneg lam_max)
          have h2 : Real.sqrt lam_max ≤ R0 * (2 : ℝ) ^ k := by
            rw [Real.sqrt_le_left (by positivity)]
            dsimp only [lam_max]
            have hpow : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ 2 := by
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              simpa only [sq] using
                le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) h1
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left hpow (sq_nonneg R0)
          exact h1.trans h2
        have h2D : 2 / (D : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hDpos]; linarith
        have htri : |c_new j| ≤ |c j| + |c_ex j - c j| + |c_new j - c_ex j| := by
          have h1 : c_new j = c j + (c_ex j - c j) + (c_new j - c_ex j) := by ring
          conv_lhs => rw [h1]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have h2le : 2 ≤ R0 * (2 : ℝ) ^ k :=
          hR0_ge2.trans (le_mul_of_one_le_right hR0pos.le (one_le_pow₀ (by norm_num)))
        have hpow : 2 * R0 * (2 : ℝ) ^ (k + 1) = 4 * R0 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
        linarith [htri, hc_bd j, hstep_c, hc_err j, h2D, h2le, hpow]
      have hA_new_bd : ∀ i j : Fin n, |A_new i j| ≤ R0 ^ 2 * (2 : ℝ) ^ (k + 1) := fun i j =>
        abs_entry_le_of_le_smul_one hA_new_pd hA_new_hi i j
      refine ⟨by simp only [c_int', List.length_map, List.length_range], hM_len.1, hM_len.2.1,
        hM_len.2.2, hc_new_bd, hA_new_bd, fun h => by simp only [Bool.false_eq_true] at h,
        fun _ => ⟨hA_new_pd, hA_new_sub, hA_new_hi, hA_new_lo, hA_new_det⟩⟩

/-- Iterating `lpEllipsoidStep` preserves `LPEllipsoidInv` for every `k ≤ lpNumIters n L`. -/
public lemma lpEllipsoidIter_inv {C : List LinearInequality} (hok : lpZeroRowsOk C = true)
    (hn : 1 ≤ lpNumVars C) :
    ∀ k ≤ lpNumIters (lpNumVars C) (lpEncLen C),
      LPEllipsoidInv C k ((lpEllipsoidStep (lpMakeParam C))^[k] (lpEllipsoidInit C)) := by
  intro k hk
  induction k with
  | zero => simpa only [Function.iterate_zero, id_eq] using lpEllipsoidInit_inv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact lpEllipsoidStep_inv hok hn (by omega) (ih (by omega))

/-! ## Decision Soundness & Completeness -/

/-- The finite-precision integer ellipsoid algorithm decides `LPFeasibility` exactly. -/
public theorem lpEllipsoidDecide_eq_true_iff (C : List LinearInequality) :
    lpEllipsoidDecide C = true ↔ C ∈ LPFeasibility := by
  dsimp only [lpEllipsoidDecide_eq]
  by_cases hemp : C.isEmpty = true
  · simp only [hemp, ↓reduceIte, true_iff]
    rw [List.isEmpty_iff] at hemp
    subst hemp
    exact ⟨fun _ => 0, fun _ hc => nomatch hc⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hok : lpZeroRowsOk C = true
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set n := lpNumVars C
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte, true_iff]
        refine ⟨fun _ => 0, fun c hc => ?_⟩
        have hlen0 : c.coeffs.length = 0 := Nat.eq_zero_of_le_zero (hn0 ▸ lpNumVars_ge_length hc)
        rw [hlen0, Finset.range_zero, Finset.sum_empty]
        have hb0 : 0 ≤ c.bound := lpZeroRowsOk_implies hok hc fun j hj => by omega
        exact_mod_cast hb0
      · simp only [hn0, ↓reduceIte]
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        set L := lpEncLen C
        set N := lpNumIters n L
        set st := (lpEllipsoidStep (lpMakeParam C))^[N] (lpEllipsoidInit C)
        have hinv := lpEllipsoidIter_inv hok hn1 N le_rfl
        rcases hinv with ⟨_, _, _, _, _, _, htrue, hfalse⟩
        constructor
        · intro hst1
          by_contra hnot
          have hmem := htrue hst1
          have hempty := lpPertPolytope_empty_of_notMem (fun _ hc => lpNumVars_ge_length hc)
            (lpNumVars_le_lpEncLen C) hnot
          rw [hempty] at hmem
          exact hmem
        · intro hmem
          by_contra hst_ne
          have hstf : st.1 = false := Bool.eq_false_iff.mpr hst_ne
          obtain ⟨hA_pd, hA_sub, _, _, hA_det⟩ := hfalse hstf
          obtain ⟨x₀, hx₀⟩ := exists_ball_subset_lpPertPolytope_of_mem
            (fun _ hc => lpNumVars_ge_length hc) (lpNumVars_le_lpEncLen C) hmem
          have hsub : Matrix.ellipsoid (((lpRin L) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x₀ ⊆
              Matrix.ellipsoid (lpStateMat n ((lpDenom n L : ℕ) : ℤ) st.2.2)
                (lpStateCenter n ((lpDenom n L : ℕ) : ℤ) st.2.1) :=
            hx₀.trans hA_sub
          have hvol_le := MeasureTheory.measure_mono (μ := volume) hsub
          have hrin_pos : 0 < lpRin L := by dsimp only [lpRin_eq]; positivity
          rw [Matrix.volume_ellipsoid_sq_smul_one hrin_pos, Matrix.volume_ellipsoid hA_pd,
            Fintype.card_fin] at hvol_le
          have hrin_le_sqrt : (lpRin L) ^ n ≤
              Real.sqrt (lpStateMat n ((lpDenom n L : ℕ) : ℤ) st.2.2).det := by
            have hv_pos := Matrix.volume_ellipsoid_one_zero_pos (ι := Fin n)
            have hv_top := Matrix.volume_ellipsoid_one_zero_lt_top (ι := Fin n)
            have hof : ENNReal.ofReal ((lpRin L) ^ n) ≤
                ENNReal.ofReal (Real.sqrt (lpStateMat n ((lpDenom n L : ℕ) : ℤ) st.2.2).det) := by
              by_contra hlt
              push Not at hlt
              have hmul := ENNReal.mul_lt_mul_left hv_pos.ne' hv_top.ne hlt
              exact absurd hvol_le (not_le.mpr hmul)
            exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hof
          set R0 : ℝ := ((lpR0 L : ℕ) : ℝ)
          have hR0_pos : 0 < R0 := by dsimp only [R0, lpR0_eq]; positivity
          have hbound : (lpRin L) ^ n ≤
              Real.exp (-(N : ℝ) / (4 * ((n : ℝ) + 1))) * R0 ^ n :=
            hrin_le_sqrt.trans hA_det
          have hratio : R0 / lpRin L = (2 : ℝ) ^ (2 * lpExpE L + 4 * L + 3) := by
            dsimp only [R0, lpR0_eq, lpRin_eq]
            rw [div_inv_eq_mul]
            push_cast
            rw [← pow_add]
            congr 1; omega
          have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
          have hstrict : Real.exp (-(N : ℝ) / (4 * ((n : ℝ) + 1))) * (R0 / lpRin L) ^ n < 1 := by
            have hpow : (R0 / lpRin L) ^ n =
                Real.exp (((n * (2 * lpExpE L + 4 * L + 3) : ℕ) : ℝ) * Real.log 2) := by
              rw [hratio, ← pow_mul, mul_comm (2 * lpExpE L + 4 * L + 3) n,
                ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
                mul_comm]
            rw [hpow, ← Real.exp_add, Real.exp_lt_one_iff]
            have hN_eq : (N : ℝ) / (4 * ((n : ℝ) + 1)) =
                ((n * (2 * lpExpE L + 4 * L + 3) : ℕ) : ℝ) + 1 / (4 * ((n : ℝ) + 1)) := by
              dsimp only [N, lpNumIters_eq]
              push_cast
              have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hn1_ne]
            have hcoeff_nn : (0 : ℝ) ≤ ((n * (2 * lpExpE L + 4 * L + 3) : ℕ) : ℝ) := by positivity
            have hmul_le : ((n * (2 * lpExpE L + 4 * L + 3) : ℕ) : ℝ) * Real.log 2 ≤
                ((n * (2 * lpExpE L + 4 * L + 3) : ℕ) : ℝ) := by
              nlinarith
            have hpos_eps : 0 < 1 / (4 * ((n : ℝ) + 1)) := by positivity
            linarith [show -(N : ℝ) / (4 * ((n : ℝ) + 1)) = -((N : ℝ) / (4 * ((n : ℝ) + 1))) by
              ring]
          have hcontra : 1 ≤ Real.exp (-(N : ℝ) / (4 * ((n : ℝ) + 1))) * (R0 / lpRin L) ^ n := by
            rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hrin_pos n), one_mul]
            exact hbound
          linarith
    · have hokf : lpZeroRowsOk C = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hmem
      dsimp only [lpZeroRowsOk_eq] at hokf
      rw [List.all_eq_false] at hokf
      obtain ⟨c, hc, hbad⟩ := hokf
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
        Bool.not_eq_false, not_le] at hbad
      obtain ⟨hzeros, hbneg⟩ := hbad
      obtain ⟨x, hx⟩ := hmem
      have hcx := hx c hc
      have hsum0 : ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : j < c.coeffs.length := Finset.mem_range.mp hj
        have hz := (List.all_eq_true.mp hzeros) c.coeffs[j] (List.getElem_mem hlt)
        simp only [decide_eq_true_eq] at hz
        rw [List.getD_eq_getElem _ _ hlt, hz, Int.cast_zero, zero_mul]
      rw [hsum0] at hcx
      have hbnegQ : (c.bound : ℚ) < 0 := by exact_mod_cast hbneg
      linarith

end Papers.arxiv_2403_02198
