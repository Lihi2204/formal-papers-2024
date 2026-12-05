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

public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Khachiyan Ellipsoid Method: Definitions, Perturbation & Matrix Helpers

This module provides the foundational definitions, polytope perturbation equivalence, Loewner-order
matrix inequalities, and concrete fixed-precision integer ellipsoid transition functions used in
`Papers/arxiv_2403_02198/KhachiyanLP.lean` to prove unconditionally that
`LPFeasibility ∈ P LPFeasibility.encSystem` (under standard Lean axioms).
-/

namespace Papers.arxiv_2403_02198

open Finset Matrix Cslib.Complexity Mathlib.Tactic.Matrix
open scoped Nat MatrixOrder

/-! ## Parameters and Bit-Size Bounds for an LP System -/

/-- Number of variables of an integer LP system `C`: maximum coefficient list length. -/
@[expose] public def lpNumVars (C : List LinearInequality) : ℕ :=
  C.foldl (fun acc c => max acc c.coeffs.length) 0

/-- Encoded bit-length `L` of an integer LP system `C`. -/
@[expose] public def lpEncLen (C : List LinearInequality) : ℕ :=
  (LPFeasibility.encSystem C).length

/-- Basic-solution / Farkas-certificate exponent `E(L) = (3L + 3) * (6L)`. -/
@[expose] public def lpExpE (L : ℕ) : ℕ :=
  (3 * L + 3) * (6 * L)

/-- Number of finite-precision ellipsoid iterations `N(n, L)`. -/
@[expose] public def lpNumIters (n L : ℕ) : ℕ :=
  4 * n * (n + 1) * (2 * lpExpE L + 4 * L + 3) + 1

/-- Binary precision exponent `P(n, L)` for the fixed denominator `D = 2 ^ P`. -/
@[expose] public def lpPrecP (n L : ℕ) : ℕ :=
  4 * lpNumIters n L + 2 * lpExpE L + 8 * L + 20

/-- Fixed integer denominator `D = 2 ^ P(n, L)`. -/
@[expose] public def lpDenom (n L : ℕ) : ℕ :=
  2 ^ lpPrecP n L

/-- Perturbation reciprocal `Q_eps = 2 ^ (E + L + 1)`. -/
@[expose] public def lpQeps (L : ℕ) : ℕ :=
  2 ^ (lpExpE L + L + 1)

/-- Bounding box half-width `R_box = 2 ^ (E + 1)`. -/
@[expose] public def lpRbox (L : ℕ) : ℕ :=
  2 ^ (lpExpE L + 1)

/-- Initial enclosing ball radius `R₀ = 2 ^ (E + L + 1)`. -/
@[expose] public def lpR0 (L : ℕ) : ℕ :=
  2 ^ (lpExpE L + L + 1)

/-- Inner ball radius `r_in = 2 ^ -(E + 3L + 2)` inside the perturbed feasible polytope. -/
@[expose] public noncomputable def lpRin (L : ℕ) : ℝ :=
  ((2 ^ (lpExpE L + 3 * L + 2) : ℕ) : ℝ)⁻¹

public lemma lpNumVars_ge_length {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C) :
    c.coeffs.length ≤ lpNumVars C := by
  unfold lpNumVars
  have hgen : ∀ (l : List LinearInequality) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a x.coeffs.length) acc ∧
      ∀ x ∈ l, x.coeffs.length ≤ l.foldl (fun a y => max a y.coeffs.length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons y ys ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc y.coeffs.length)
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  exact (hgen C 0).2 c hc

public lemma lpNumVars_le_lpEncLen (C : List LinearInequality) : lpNumVars C ≤ lpEncLen C := by
  unfold lpNumVars lpEncLen
  have hrow : ∀ c ∈ C, c.coeffs.length ≤ (LPFeasibility.encSystem C).length := fun c hc =>
    (Turing.MultiTapeTM.length_le_length_encList _ _).trans
      ((encLinearInequality_coeffs_length_le c).trans
        (Turing.MultiTapeTM.length_le_encList_of_mem _ hc))
  have hgen : ∀ (l : List LinearInequality) (acc : ℕ),
      acc ≤ (LPFeasibility.encSystem C).length →
      (∀ c ∈ l, c.coeffs.length ≤ (LPFeasibility.encSystem C).length) →
      l.foldl (fun a x => max a x.coeffs.length) acc ≤ (LPFeasibility.encSystem C).length := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons y ys ih =>
      intro acc hacc hall
      exact ih (max acc y.coeffs.length)
        (max_le hacc (hall y List.mem_cons_self))
        (fun c hc => hall c (List.mem_cons_of_mem _ hc))
  exact hgen C 0 (Nat.zero_le _) hrow

public lemma length_le_lpEncLen (C : List LinearInequality) : C.length ≤ lpEncLen C :=
  Turing.MultiTapeTM.length_le_length_encList encLinearInequality C

public lemma abs_entry_le_two_pow_lpEncLen {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) {z : ℤ} (hz : z ∈ c.coeffs ∨ z = c.bound) :
    |z| ≤ ((2 ^ lpEncLen C : ℕ) : ℤ) := by
  have hlen : (Turing.MultiTapeTM.encIntBin z).length ≤ lpEncLen C := by
    refine le_trans ?_ (Turing.MultiTapeTM.length_le_encList_of_mem _ hc)
    rcases hz with hz | rfl
    · exact (Turing.MultiTapeTM.length_le_encList_of_mem _ hz).trans
        (encLinearInequality_coeffs_length_le c)
    · exact encLinearInequality_bound_length_le c
  rw [Turing.MultiTapeTM.length_encIntBin] at hlen
  rw [Int.abs_eq_natAbs]
  have h1 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  have h2 : 2 ^ z.natAbs.size ≤ 2 ^ lpEncLen C :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast (h1.trans_le h2).le

public lemma abs_lpMatrix_le (C : List LinearInequality) (n : ℕ) (i : Fin C.length) (j : Fin n) :
    |LPFeasibility.matrix C n i j| ≤ ((2 ^ lpEncLen C : ℕ) : ℤ) := by
  simp only [LPFeasibility.matrix, Matrix.of_apply]
  by_cases hj : (j : ℕ) < C[i.1].coeffs.length
  · exact abs_entry_le_two_pow_lpEncLen (List.getElem_mem i.2)
      (Or.inl (by
        rw [List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem hj))
  · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]
    positivity

public lemma abs_lpRhs_le (C : List LinearInequality) (i : Fin C.length) :
    |LPFeasibility.rhs C i| ≤ ((2 ^ lpEncLen C : ℕ) : ℤ) :=
  abs_entry_le_two_pow_lpEncLen (List.getElem_mem i.2) (Or.inr rfl)

lemma lpFactorial_mul_pow_le {k l L B : ℕ} (hk : k ≤ 3 * L) (hl : l ≤ L + 1)
    (hB : B + 1 ≤ 2 ^ (L + 1)) :
    k ! * (l * (B + 1) ^ 2 + 1) ^ k ≤ 2 ^ lpExpE L := by
  unfold lpExpE
  set T := 2 ^ (3 * L + 3) with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hkT : k ≤ T := (by omega : k ≤ 3 * L + 3).trans Nat.lt_two_pow_self.le
  have hbase : l * (B + 1) ^ 2 + 1 ≤ T := by
    have h1 : l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := by
      have : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (L + 1) := (by omega : l + 1 ≤ L + 2).trans Nat.lt_two_pow_self
    have h3 : (B + 1) ^ 2 ≤ 2 ^ (2 * L + 2) :=
      (Nat.pow_le_pow_left hB 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := h1
      _ ≤ 2 ^ (L + 1) * 2 ^ (2 * L + 2) := Nat.mul_le_mul h2 h3
      _ = T := by rw [hT, ← pow_add]; ring_nf
  calc k ! * (l * (B + 1) ^ 2 + 1) ^ k ≤ T ^ k * T ^ k :=
        Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkT k))
          (Nat.pow_le_pow_left hbase k)
    _ = T ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ T ^ (6 * L) := Nat.pow_le_pow_right hT1 (by omega)
    _ = 2 ^ ((3 * L + 3) * (6 * L)) := by rw [hT, ← pow_mul]

/-! ## Perturbed Full-Dimensional Bounded Polytope -/

/-- The perturbed, box-bounded real polytope associated to an integer LP system `C`:
`A x ≤ b + (1 / Q_eps) · 1` and `|x_j| ≤ R_box` for all `j`. -/
@[expose] public def lpPertPolytope (C : List LinearInequality) (n : ℕ) : Set (Fin n → ℝ) :=
  {x |
    (∀ i : Fin C.length,
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
        (LPFeasibility.rhs C i : ℝ) + ((lpQeps (lpEncLen C) : ℕ) : ℝ)⁻¹) ∧
    (∀ j : Fin n, |x j| ≤ (lpRbox (lpEncLen C) : ℝ))}

/-- If `C` is infeasible, its perturbed polytope `lpPertPolytope C n` is empty. -/
public lemma lpPertPolytope_empty_of_notMem {C : List LinearInequality} {n : ℕ}
    (hn : ∀ c ∈ C, c.coeffs.length ≤ n) (hnL : n ≤ lpEncLen C)
    (hnot : C ∉ LPFeasibility) : lpPertPolytope C n = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hAx, _⟩
  have hnoQ : ¬ ∃ w : Fin n → ℚ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ w ≤
        fun i => (LPFeasibility.rhs C i : ℚ) := by
    rwa [← LPFeasibility.mem_iff_exists_mulVec_le hn]
  set L := lpEncLen C
  set B := 2 ^ L
  have hA_bd : ∀ i j, |LPFeasibility.matrix C n i j| ≤ B := abs_lpMatrix_le C n
  have hb_bd : ∀ i, |LPFeasibility.rhs C i| ≤ B := abs_lpRhs_le C
  obtain ⟨y, hy_nn, hyA, hyb, hy_bd⟩ :=
    Matrix.exists_int_farkas_certificate (K := ℚ) hA_bd hb_bd hnoQ
  have hmL : C.length ≤ L := length_le_lpEncLen C
  have hB1 : B + 1 ≤ 2 ^ (L + 1) := by
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    dsimp only [B]; rw [pow_succ]; omega
  have hfac : (Fintype.card (Fin C.length))! *
      ((Fintype.card (Fin n) + 1) * (B + 1) ^ 2 + 1) ^ Fintype.card (Fin C.length) ≤
      2 ^ lpExpE L :=
    lpFactorial_mul_pow_le (by simp; omega) (by simp; omega) hB1
  have hy_le : ∀ i, (y i : ℝ) ≤ (2 ^ lpExpE L : ℕ) := fun i => by
    have h1 : y i ≤ ((2 ^ lpExpE L : ℕ) : ℤ) :=
      (hy_bd i).trans (by exact_mod_cast hfac)
    exact_mod_cast h1
  have hy_nnR : ∀ i, (0 : ℝ) ≤ (y i : ℝ) := fun i => by exact_mod_cast hy_nn i
  have hcomb_zero : (fun i => (y i : ℝ)) ⬝ᵥ
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    have hvec : (fun i => (y i : ℝ)) ᵥ* (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) = 0 := by
      ext j
      simp only [vecMul, dotProduct, map_apply, Pi.zero_apply]
      have hj := congrFun hyA j
      simp only [vecMul, dotProduct, Pi.zero_apply] at hj
      exact_mod_cast hj
    rw [hvec, zero_dotProduct]
  have hcomb_le : (fun i => (y i : ℝ)) ⬝ᵥ
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) ≤
      ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) +
        ((lpQeps L : ℕ) : ℝ)⁻¹ * ∑ i : Fin C.length, (y i : ℝ) := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hAx i) (hy_nnR i)
    linarith
  have hyb_le : ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) ≤ -1 := by
    have : y ⬝ᵥ LPFeasibility.rhs C ≤ -1 := by omega
    exact_mod_cast this
  have hsum_y : ∑ i : Fin C.length, (y i : ℝ) ≤ (C.length : ℝ) * ((2 ^ lpExpE L : ℕ) : ℝ) := by
    calc ∑ i : Fin C.length, (y i : ℝ)
        ≤ ∑ _i : Fin C.length, ((2 ^ lpExpE L : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i _ => hy_le i
      _ = (C.length : ℝ) * ((2 ^ lpExpE L : ℕ) : ℝ) := by simp
  have hm_lt : (C.length : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
    have : C.length ≤ 2 ^ L := (length_le_lpEncLen C).trans Nat.lt_two_pow_self.le
    exact_mod_cast this
  have hQpos : (0 : ℝ) < ((lpQeps L : ℕ) : ℝ) := by
    unfold lpQeps; positivity
  have hQ_eq : ((lpQeps L : ℕ) : ℝ) = 2 * ((2 ^ L : ℕ) : ℝ) * ((2 ^ lpExpE L : ℕ) : ℝ) := by
    unfold lpQeps; push_cast; rw [pow_add, pow_add, pow_one]; ring
  have hpert_le : ((lpQeps L : ℕ) : ℝ)⁻¹ * ∑ i : Fin C.length, (y i : ℝ) ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hQpos, hQ_eq]
    have h2E : (0 : ℝ) ≤ ((2 ^ lpExpE L : ℕ) : ℝ) := by positivity
    nlinarith [hsum_y, hm_lt]
  linarith

/-- If `C` is feasible, its perturbed polytope contains a ball of radius `lpRin (lpEncLen C)`. -/
public lemma exists_ball_subset_lpPertPolytope_of_mem {C : List LinearInequality} {n : ℕ}
    (hn : ∀ c ∈ C, c.coeffs.length ≤ n) (hnL : n ≤ lpEncLen C)
    (hmem : C ∈ LPFeasibility) :
    ∃ x₀ : Fin n → ℝ,
      Matrix.ellipsoid (((lpRin (lpEncLen C)) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x₀ ⊆
        lpPertPolytope C n := by
  obtain ⟨w, hw⟩ := (LPFeasibility.mem_iff_exists_mulVec_le hn).mp hmem
  set L := lpEncLen C
  set B := 2 ^ L
  have hA_bd : ∀ i j, |LPFeasibility.matrix C n i j| ≤ B := abs_lpMatrix_le C n
  have hb_bd : ∀ i, |LPFeasibility.rhs C i| ≤ B := abs_lpRhs_le C
  obtain ⟨d, p, hd_pos, hpd_le, hd_bd, hp_bd⟩ :=
    Matrix.exists_int_mulVec_le (K := ℚ) hA_bd hb_bd hw
  have hmL : C.length ≤ L := length_le_lpEncLen C
  have hB1 : B + 1 ≤ 2 ^ (L + 1) := by
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    dsimp only [B]; rw [pow_succ]; omega
  have hfac : (2 * Fintype.card (Fin n) + Fintype.card (Fin C.length))! *
      (Fintype.card (Fin C.length) * (B + 1) ^ 2 + 1) ^
        (2 * Fintype.card (Fin n) + Fintype.card (Fin C.length)) ≤ 2 ^ lpExpE L :=
    lpFactorial_mul_pow_le (by simp; omega) (by simp; omega) hB1
  let x₀ : Fin n → ℝ := fun j => (p j : ℝ) / (d : ℝ)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    have : (1 : ℤ) ≤ d := by omega
    exact_mod_cast this
  have hx₀_feas : ∀ i : Fin C.length,
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x₀) i ≤
        (LPFeasibility.rhs C i : ℝ) := by
    intro i
    have hiZ := hpd_le i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hiZ
    have hiR : ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (p j : ℝ) ≤
        (d : ℝ) * (LPFeasibility.rhs C i : ℝ) := by
      exact_mod_cast hiZ
    simp only [mulVec, dotProduct, map_apply, x₀]
    have hmul :
        (∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * ((p j : ℝ) / (d : ℝ))) * (d : ℝ) =
        ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (p j : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, div_mul_cancel₀ _ hd_posR.ne']
    have hle : (∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * ((p j : ℝ) / (d : ℝ))) * (d : ℝ) ≤
        (LPFeasibility.rhs C i : ℝ) * (d : ℝ) := by linarith
    exact le_of_mul_le_mul_right hle hd_posR
  have hx₀_box : ∀ j : Fin n, |x₀ j| ≤ ((2 ^ lpExpE L : ℕ) : ℝ) := by
    intro j
    have hpj : |p j| ≤ ((2 ^ lpExpE L : ℕ) : ℤ) :=
      (hp_bd j).trans (by exact_mod_cast hfac)
    have hpjR : |(p j : ℝ)| ≤ ((2 ^ lpExpE L : ℕ) : ℝ) := by exact_mod_cast hpj
    calc |x₀ j| = |(p j : ℝ)| / (d : ℝ) := by rw [abs_div, abs_of_pos hd_posR]
      _ ≤ |(p j : ℝ)| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hd_ge1
      _ = |(p j : ℝ)| := div_one _
      _ ≤ ((2 ^ lpExpE L : ℕ) : ℝ) := hpjR
  have hrin_pos : 0 < lpRin L := by unfold lpRin; positivity
  refine ⟨x₀, ?_⟩
  rw [Matrix.ellipsoid_sq_smul_one hrin_pos.ne']
  intro x hx
  have hcoord : ∀ j : Fin n, |x j - x₀ j| ≤ lpRin L := by
    intro j
    have hsq : (x j - x₀ j) ^ 2 ≤ (x - x₀) ⬝ᵥ (x - x₀) := by
      simp only [dotProduct, Pi.sub_apply]
      have := Finset.single_le_sum (f := fun k : Fin n => (x k - x₀ k) * (x k - x₀ k))
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
      simpa [sq] using this
    have hle : (x j - x₀ j) ^ 2 ≤ (lpRin L) ^ 2 := hsq.trans hx
    rw [← sq_abs (x j - x₀ j)] at hle
    exact le_of_sq_le_sq hle hrin_pos.le
  constructor
  · intro i
    have hdiff : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x₀) i =
        ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (x j - x₀ j) := by
      simp only [mulVec, dotProduct, map_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    have hsum_le : ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (x j - x₀ j) ≤
        (n : ℝ) * ((2 ^ L : ℕ) : ℝ) * lpRin L := by
      calc ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (x j - x₀ j)
          ≤ ∑ j : Fin n, |(LPFeasibility.matrix C n i j : ℝ) * (x j - x₀ j)| :=
            Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ _j : Fin n, ((2 ^ L : ℕ) : ℝ) * lpRin L := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hA : |(LPFeasibility.matrix C n i j : ℝ)| ≤ ((2 ^ L : ℕ) : ℝ) := by
              exact_mod_cast abs_lpMatrix_le C n i j
            exact mul_le_mul hA (hcoord j) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * ((2 ^ L : ℕ) : ℝ) * lpRin L := by simp [mul_assoc]
    have hn_le : (n : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
      have : n ≤ 2 ^ L := hnL.trans Nat.lt_two_pow_self.le
      exact_mod_cast this
    have hpert : (n : ℝ) * ((2 ^ L : ℕ) : ℝ) * lpRin L ≤ ((lpQeps L : ℕ) : ℝ)⁻¹ := by
      unfold lpRin lpQeps
      rw [mul_inv_le_iff₀ (by positivity)]
      calc (n : ℝ) * ((2 ^ L : ℕ) : ℝ)
          ≤ ((2 ^ L : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hn_le (by positivity)
        _ ≤ ((2 ^ (lpExpE L + L + 1) : ℕ) : ℝ)⁻¹ * ((2 ^ (lpExpE L + 3 * L + 2) : ℕ) : ℝ) := by
            rw [le_inv_mul_iff₀ (by positivity)]
            push_cast
            have hpow : (2 : ℝ) ^ (lpExpE L + L + 1) * ((2 : ℝ) ^ L * (2 : ℝ) ^ L) ≤
                (2 : ℝ) ^ (lpExpE L + 3 * L + 2) := by
              rw [← pow_add, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
    linarith [hx₀_feas i, hdiff, hsum_le, hpert]
  · intro j
    have hrin_le1 : lpRin L ≤ 1 := by
      unfold lpRin
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
    have h2E1 : (1 : ℝ) ≤ ((2 ^ lpExpE L : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_two_pow
    have hbox_eq : (lpRbox L : ℝ) = 2 * ((2 ^ lpExpE L : ℕ) : ℝ) := by
      unfold lpRbox; push_cast; rw [pow_succ]; ring
    have htri : |x j| ≤ |x₀ j| + |x j - x₀ j| := by
      calc |x j| = |x₀ j + (x j - x₀ j)| := by ring_nf
        _ ≤ |x₀ j| + |x j - x₀ j| := abs_add_le _ _
    linarith [hx₀_box j, hcoord j, hrin_le1, h2E1, hbox_eq, htri]

/-- The perturbed polytope always lies inside the initial ball of radius `lpR0 (lpEncLen C)`. -/
public lemma lpPertPolytope_subset_initBall {C : List LinearInequality} {n : ℕ}
    (hnL : n ≤ lpEncLen C) :
    lpPertPolytope C n ⊆
      Matrix.ellipsoid ((((lpR0 (lpEncLen C) : ℕ) : ℝ) ^ 2) •
        (1 : Matrix (Fin n) (Fin n) ℝ)) 0 := by
  set L := lpEncLen C
  have hR0_pos : (0 : ℝ) < ((lpR0 L : ℕ) : ℝ) := by unfold lpR0; positivity
  rw [Matrix.ellipsoid_sq_smul_one hR0_pos.ne']
  rintro x ⟨_, hbox⟩
  simp only [Set.mem_ofPred_eq, sub_zero, dotProduct]
  have h1 : ∑ j : Fin n, x j * x j ≤ (n : ℝ) * ((lpRbox L : ℕ) : ℝ) ^ 2 := by
    calc ∑ j : Fin n, x j * x j
        = ∑ j : Fin n, |x j| ^ 2 := Finset.sum_congr rfl fun j _ => by rw [sq_abs, sq]
      _ ≤ ∑ _j : Fin n, ((lpRbox L : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hbox j) 2
      _ = (n : ℝ) * ((lpRbox L : ℕ) : ℝ) ^ 2 := by simp
  have hn_le : (n : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
    have : n ≤ 2 ^ L := hnL.trans Nat.lt_two_pow_self.le
    exact_mod_cast this
  have h2 : (n : ℝ) * ((lpRbox L : ℕ) : ℝ) ^ 2 ≤ ((lpR0 L : ℕ) : ℝ) ^ 2 := by
    calc (n : ℝ) * ((lpRbox L : ℕ) : ℝ) ^ 2
        ≤ ((2 ^ L : ℕ) : ℝ) * ((lpRbox L : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hn_le (sq_nonneg _)
      _ ≤ ((lpR0 L : ℕ) : ℝ) ^ 2 := by
          unfold lpRbox lpR0
          push_cast
          rw [← pow_mul, ← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact h1.trans h2

/-! ## Loewner Order & Central-Cut Matrix Inequalities -/

section MatrixHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- If `X` is positive definite and `Y - X` is positive semidefinite, then `Y` is positive
definite. -/
public lemma posDef_of_posDef_le {X Y : Matrix ι ι ℝ} (hX : X.PosDef)
    (hXY : (Y - X).PosSemidef) : Y.PosDef := by
  have hYeq : Y = X + (Y - X) := by abel
  rw [hYeq]
  exact hX.add_posSemidef hXY

/-- Monotonicity of matrix inverse in the Loewner order: `0 ≺ X ⪯ Y → Y⁻¹ ⪯ X⁻¹`. -/
public lemma posDef_inv_le_inv_of_le {X Y : Matrix ι ι ℝ} (hX : X.PosDef)
    (hXY : (Y - X).PosSemidef) : (X⁻¹ - Y⁻¹).PosSemidef := by
  set S := CFC.sqrt X
  have hSn : S.PosSemidef := (CFC.sqrt_nonneg X).posSemidef
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hSdet : S.det = √X.det := by simpa using hX.posSemidef.det_sqrt
  have hSdet0 : S.det ≠ 0 := by rw [hSdet]; exact (Real.sqrt_pos.mpr hX.det_pos).ne'
  have hSunit : IsUnit S := (isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hSdet0)
  have hSH : Sᴴ = S := hSn.isHermitian
  have hSinvH : S⁻¹ᴴ = S⁻¹ := by
    rw [conjTranspose_nonsing_inv, hSH]
  have hXinv : X⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← hSS, Matrix.mul_inv_rev]
  set Z := S⁻¹ * Y * S⁻¹
  have hZ_sub_one : (Z - 1).PosSemidef := by
    have hEq : Z - 1 = S⁻¹ᴴ * (Y - X) * S⁻¹ := by
      rw [hSinvH, Matrix.mul_sub, Matrix.sub_mul, ← hSS, ← Matrix.mul_assoc S⁻¹ S S,
        Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det S).mp hSunit), Matrix.one_mul,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hSunit)]
    rw [hEq]
    exact hXY.conjTranspose_mul_mul_same S⁻¹
  have hZ_pd : Z.PosDef := posDef_of_posDef_le Matrix.PosDef.one hZ_sub_one
  set W := CFC.sqrt Z
  have hWn : W.PosSemidef := (CFC.sqrt_nonneg Z).posSemidef
  have hWW : W * W = Z := CFC.sqrt_mul_sqrt_self Z hZ_pd.posSemidef.nonneg
  have hWdet : W.det = √Z.det := by simpa using hZ_pd.posSemidef.det_sqrt
  have hWdet0 : W.det ≠ 0 := by rw [hWdet]; exact (Real.sqrt_pos.mpr hZ_pd.det_pos).ne'
  have hWunit : IsUnit W := (isUnit_iff_isUnit_det W).mpr (isUnit_iff_ne_zero.mpr hWdet0)
  have hWinvH : W⁻¹ᴴ = W⁻¹ := by
    rw [conjTranspose_nonsing_inv, hWn.isHermitian]
  have hZinv : Z⁻¹ = W⁻¹ * W⁻¹ := by
    rw [← hWW, Matrix.mul_inv_rev]
  have hone_sub_Zinv : (1 - Z⁻¹).PosSemidef := by
    have hEq : 1 - Z⁻¹ = W⁻¹ᴴ * (Z - 1) * W⁻¹ := by
      rw [hWinvH, hZinv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hWW,
        ← Matrix.mul_assoc W⁻¹ W W,
        Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det W).mp hWunit), Matrix.one_mul,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det W).mp hWunit)]
    rw [hEq]
    exact hZ_sub_one.conjTranspose_mul_mul_same W⁻¹
  have hYinv : Y⁻¹ = S⁻¹ * Z⁻¹ * S⁻¹ := by
    have hYeq : Y = S * Z * S := by
      simp only [Z, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S⁻¹,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hSunit), Matrix.one_mul,
        Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det S).mp hSunit), Matrix.mul_one]
    conv_lhs => rw [hYeq]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hfinal : X⁻¹ - Y⁻¹ = S⁻¹ᴴ * (1 - Z⁻¹) * S⁻¹ := by
    rw [hSinvH, hXinv, hYinv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [hfinal]
  exact hone_sub_Zinv.conjTranspose_mul_mul_same S⁻¹

/-- Monotonicity of determinant in the Loewner order: `0 ≺ X ⪯ Y → det X ≤ det Y`. -/
public lemma posDef_det_le_det_of_le {X Y : Matrix ι ι ℝ} (hX : X.PosDef)
    (hXY : (Y - X).PosSemidef) : X.det ≤ Y.det := by
  set S := CFC.sqrt X
  have hSn : S.PosSemidef := (CFC.sqrt_nonneg X).posSemidef
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hSdet : S.det = √X.det := by simpa using hX.posSemidef.det_sqrt
  have hSdet0 : S.det ≠ 0 := by rw [hSdet]; exact (Real.sqrt_pos.mpr hX.det_pos).ne'
  have hSunit : IsUnit S := (isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hSdet0)
  have hSinvH : S⁻¹ᴴ = S⁻¹ := by
    rw [conjTranspose_nonsing_inv, hSn.isHermitian]
  set Z := S⁻¹ * Y * S⁻¹
  have hZ_sub_one : (Z - 1).PosSemidef := by
    have hEq : Z - 1 = S⁻¹ᴴ * (Y - X) * S⁻¹ := by
      rw [hSinvH, Matrix.mul_sub, Matrix.sub_mul, ← hSS, ← Matrix.mul_assoc S⁻¹ S S,
        Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det S).mp hSunit), Matrix.one_mul,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hSunit)]
    rw [hEq]
    exact hXY.conjTranspose_mul_mul_same S⁻¹
  have hZ_pd : Z.PosDef := posDef_of_posDef_le Matrix.PosDef.one hZ_sub_one
  have heig_ge1 : ∀ i : ι, (1 : ℝ) ≤ hZ_pd.isHermitian.eigenvalues i := by
    intro i
    set v : ι → ℝ := ⇑(hZ_pd.isHermitian.eigenvectorBasis i)
    have hnn : 0 ≤ star v ⬝ᵥ ((Z - 1) *ᵥ v) := hZ_sub_one.dotProduct_mulVec_nonneg v
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h1 := hZ_pd.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, h1]
      norm_num
    have heig : hZ_pd.isHermitian.eigenvalues i = star v ⬝ᵥ (Z *ᵥ v) := by
      simpa [v] using hZ_pd.isHermitian.eigenvalues_eq i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv_norm, ← heig] at hnn
    linarith
  have hZdet_ge1 : 1 ≤ Z.det := by
    rw [hZ_pd.isHermitian.det_eq_prod_eigenvalues]
    have hprod_ge1 : ∀ (s : Finset ι), 1 ≤ ∏ i ∈ s, hZ_pd.isHermitian.eigenvalues i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 := heig_ge1 a
        nlinarith
    exact hprod_ge1 Finset.univ
  have hZdet_eq : Z.det = Y.det / X.det := by
    have hXdet : X.det = S.det * S.det := by rw [← Matrix.det_mul, hSS]
    simp only [Z, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hXdet]
    field_simp
  rw [hZdet_eq, one_le_div hX.det_pos] at hZdet_ge1
  exact hZdet_ge1

omit [DecidableEq ι] in
/-- Entrywise bound `|E i j| ≤ η` implies `|vᵀ E v| ≤ n · η · (vᵀ v)`. -/
public lemma abs_quadForm_le_of_entry_le {E : Matrix ι ι ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hE : ∀ i j, |E i j| ≤ η) (v : ι → ℝ) :
    |v ⬝ᵥ (E *ᵥ v)| ≤ (Fintype.card ι : ℝ) * η * (v ⬝ᵥ v) := by
  have h1 : |v ⬝ᵥ (E *ᵥ v)| ≤ η * (∑ i : ι, |v i|) ^ 2 := by
    calc |v ⬝ᵥ (E *ᵥ v)|
        = |∑ i : ι, ∑ j : ι, v i * (E i j * v j)| := by
            simp only [dotProduct, mulVec, Finset.mul_sum]
      _ ≤ ∑ i : ι, |∑ j : ι, v i * (E i j * v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |v i * (E i j * v j)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, η * (|v i| * |v j|) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have hnn := mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j))
            have := mul_le_mul_of_nonneg_left (hE i j) hnn
            linarith
      _ = η * (∑ i : ι, |v i|) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Finset.mul_sum]
  have hcs : (∑ i : ι, |v i|) ^ 2 ≤ (Fintype.card ι : ℝ) * (v ⬝ᵥ v) := by
    have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (|v i| - |v j|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : ι, ∑ j : ι, (|v i| - |v j|) ^ 2 =
        2 * ((Fintype.card ι : ℝ) * (v ⬝ᵥ v) - (∑ i : ι, |v i|) ^ 2) := by
      have hterm : ∀ i j : ι,
          (|v i| - |v j|) ^ 2 = v i * v i + v j * v j - 2 * (|v i| * |v j|) := by
        intro i j; rw [sub_sq, sq_abs, sq_abs, sq, sq]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      have hvdot : ∑ i : ι, v i * v i = v ⬝ᵥ v := rfl
      rw [hvdot, sq]
      ring
    linarith
  calc |v ⬝ᵥ (E *ᵥ v)| ≤ η * (∑ i : ι, |v i|) ^ 2 := h1
    _ ≤ η * ((Fintype.card ι : ℝ) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hcs hη
    _ = (Fintype.card ι : ℝ) * η * (v ⬝ᵥ v) := by ring

omit [Fintype ι] in
/-- If `A` is positive definite and `A ⪯ lam • 1`, then every entry satisfies `|A i j| ≤ lam`. -/
public lemma abs_entry_le_of_le_smul_one {A : Matrix ι ι ℝ} {lam : ℝ} (hA : A.PosDef)
    (hlam : (lam • (1 : Matrix ι ι ℝ) - A).PosSemidef) (i j : ι) : |A i j| ≤ lam := by
  have hdiag : ∀ k : ι, A k k ≤ lam := fun k => by
    have h := hlam.2 (Finsupp.single k 1)
    simp only [star_trivial, Finsupp.sum_single_index, zero_mul, mul_zero, mul_one, one_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h
    linarith
  have hAi : 0 < A i i := hA.diag_pos
  have hAj : 0 < A j j := hA.diag_pos
  have hcs : (A i j) ^ 2 ≤ A i i * A j j := by
    by_cases hij : i = j
    · subst hij; rw [sq]
    · have h0 := hA.posSemidef.2 (Finsupp.single i (A j j) + Finsupp.single j (-A i j))
      have hsym : A j i = A i j := (hA.isHermitian.apply j i).symm
      simp [Finsupp.sum_add_index, mul_add, add_mul, hsym, -Finsupp.single_neg] at h0
      nlinarith [hAj]
  have hlam0 : 0 ≤ lam := hAi.le.trans (hdiag i)
  have hsq : (A i j) ^ 2 ≤ lam ^ 2 := by
    calc (A i j) ^ 2 ≤ A i i * A j j := hcs
      _ ≤ lam * lam := mul_le_mul (hdiag i) (hdiag j) hAj.le hlam0
      _ = lam ^ 2 := (sq lam).symm
  rw [← sq_abs (A i j)] at hsq
  exact le_of_sq_le_sq hsq hlam0

/-- Inverse quadratic-form upper bound for a central cut:
`vᵀ (centralCutShape A a)⁻¹ v ≤ 4 · (vᵀ A⁻¹ v)` for all `n ≥ 1`. -/
public lemma inv_centralCutShape_quadForm_le {A : Matrix ι ι ℝ} {a : ι → ℝ}
    (hA : A.PosDef) (ha : a ≠ 0) (v : ι → ℝ) :
    v ⬝ᵥ ((Matrix.centralCutShape A a)⁻¹ *ᵥ v) ≤ 4 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
  have hcard : 1 ≤ Fintype.card ι :=
    Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp fun _ => ha (Subsingleton.elim _ _))
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn1 : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hcard
  have hqpos : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
  have hcs : (a ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ (A⁻¹ *ᵥ v)) * (a ⬝ᵥ (A *ᵥ a)) := by
    have hAinvA : A⁻¹ *ᵥ (A *ᵥ a) = a := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit),
        Matrix.one_mulVec]
    have h1 := hA.inv.star_dotProduct_mulVec_mul_le v (A *ᵥ a)
    simp only [star_trivial, hAinvA] at h1
    rw [dotProduct_comm v a, dotProduct_comm (A *ᵥ a) a] at h1
    simpa [sq] using h1
  have hvec_q : v ⬝ᵥ (Matrix.vecMulVec a a *ᵥ v) = (a ⬝ᵥ v) ^ 2 := by
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v a, sq]
  rw [Matrix.inv_centralCutShape hA ha, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvec_q, ← hn_def]
  have hterm : 2 * (n + 1) / (n ^ 2 * (a ⬝ᵥ (A *ᵥ a))) * (a ⬝ᵥ v) ^ 2 ≤
      2 * (n + 1) / n ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
    have h1 : (a ⬝ᵥ v) ^ 2 / (a ⬝ᵥ (A *ᵥ a)) ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) :=
      (div_le_iff₀ hqpos).mpr hcs
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (n + 1) / n ^ 2 by positivity)
    convert h2 using 1
    ring
  have hcoeff : (n ^ 2 - 1) / n ^ 2 + 2 * (n + 1) / n ^ 2 ≤ 4 := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hvnn : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg v
  calc (n ^ 2 - 1) / n ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) +
        2 * (n + 1) / (n ^ 2 * (a ⬝ᵥ (A *ᵥ a))) * (a ⬝ᵥ v) ^ 2
      ≤ (n ^ 2 - 1) / n ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) +
        2 * (n + 1) / n ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by linarith
    _ = ((n ^ 2 - 1) / n ^ 2 + 2 * (n + 1) / n ^ 2) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by ring
    _ ≤ 4 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := mul_le_mul_of_nonneg_right hcoeff hvnn

omit [DecidableEq ι] in
/-- Shape upper bound for a central cut: `centralCutShape A a ⪯ (4 / 3) • A` for all `n ≥ 1`. -/
public lemma centralCutShape_le_four_thirds {A : Matrix ι ι ℝ} {a : ι → ℝ}
    (hA : A.PosDef) (ha : a ≠ 0) :
    ((4 / 3 : ℝ) • A - Matrix.centralCutShape A a).PosSemidef := by
  have hcard : 1 ≤ Fintype.card ι :=
    Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp fun _ => ha (Subsingleton.elim _ _))
  rcases hcard.eq_or_lt with h1 | h2
  · rw [Matrix.centralCutShape_of_card_eq_one hA ha h1.symm]
    have hEq : (4 / 3 : ℝ) • A - (1 / 4 : ℝ) • A = (13 / 12 : ℝ) • A := by
      rw [← sub_smul]; norm_num
    rw [hEq]
    exact hA.posSemidef.smul (by norm_num)
  · have h2' : 2 ≤ Fintype.card ι := h2
    rw [Matrix.centralCutShape_of_two_le_card A a h2']
    set n : ℝ := (Fintype.card ι : ℝ) with hn_def
    have hn2 : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast h2'
    have hnn : 0 < n ^ 2 - 1 := by nlinarith
    have hc_le : n ^ 2 / (n ^ 2 - 1) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hnn (by norm_num)]
      nlinarith
    have hEq : (4 / 3 : ℝ) • A -
        (n ^ 2 / (n ^ 2 - 1)) • (A - (2 / (n + 1)) •
          Matrix.vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a)) =
        (4 / 3 - n ^ 2 / (n ^ 2 - 1)) • A +
        (n ^ 2 / (n ^ 2 - 1) * (2 / (n + 1))) •
          Matrix.vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a) := by
      simp only [smul_sub, sub_smul, smul_smul]; abel
    rw [hEq]
    refine PosSemidef.add (hA.posSemidef.smul (sub_nonneg.mpr hc_le))
      (PosSemidef.smul ?_ (by positivity))
    simpa using posSemidef_vecMulVec_self_star (Matrix.centralCutDir A a)

end MatrixHelpers

/-! ## Concrete Fixed-Precision Integer Ellipsoid Algorithm -/

/-- Truncating integer division of `u : ℤ` by a natural divisor `v : ℕ`, with rounding error at
most `1` whenever `0 < v`. -/
@[expose] public def intTruncDiv (u : ℤ) (v : ℕ) : ℤ :=
  if u < 0 then -((u.natAbs / v : ℕ) : ℤ) else ((u.natAbs / v : ℕ) : ℤ)

public lemma abs_intTruncDiv_sub_div_le (u : ℤ) {v : ℕ} (hv : 0 < v) :
    |(intTruncDiv u v : ℝ) - (u : ℝ) / (v : ℝ)| ≤ 1 := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hmod : u.natAbs % v < v := Nat.mod_lt _ hv
  have hdiv : (u.natAbs : ℝ) = (v : ℝ) * (u.natAbs / v : ℕ) + (u.natAbs % v : ℕ) := by
    have := Nat.div_add_mod u.natAbs v
    exact_mod_cast this.symm
  have hnat_err : |(u.natAbs : ℝ) / (v : ℝ) - ((u.natAbs / v : ℕ) : ℝ)| ≤ 1 := by
    have hdiff : (u.natAbs : ℝ) / (v : ℝ) - ((u.natAbs / v : ℕ) : ℝ) =
        ((u.natAbs % v : ℕ) : ℝ) / (v : ℝ) := by
      rw [hdiv]; field_simp; ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    exact (div_le_one hvR).mpr (by exact_mod_cast hmod.le)
  unfold intTruncDiv
  split_ifs with hneg
  · have hu : (u : ℝ) = -(u.natAbs : ℝ) := by
      have : u = -(u.natAbs : ℤ) := by omega
      exact_mod_cast this
    rw [hu, Int.cast_neg, Int.cast_natCast, neg_div]
    have : -((u.natAbs / v : ℕ) : ℝ) - -((u.natAbs : ℝ) / (v : ℝ)) =
        (u.natAbs : ℝ) / (v : ℝ) - ((u.natAbs / v : ℕ) : ℝ) := by ring
    rw [this]
    exact hnat_err
  · have hu : (u : ℝ) = (u.natAbs : ℝ) := by
      have h1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg (not_lt.mp hneg)
      have h2 := congrArg (Int.cast : ℤ → ℝ) h1.symm
      simpa using h2
    rw [hu, Int.cast_natCast, abs_sub_comm]
    exact hnat_err

/-- Parameters bundled for the ellipsoid iteration: `(C, n, D, Q_eps, R_box)`. -/
public abbrev LPParam :=
  List LinearInequality × ℕ × ℤ × ℤ × ℤ

/-- State of the finite-precision ellipsoid iteration: `(found, c_int, M_int)`. -/
public abbrev LPState :=
  Bool × List ℤ × List (List ℤ)

/-- Exact integer separation oracle for `lpPertPolytope C n` evaluated at `c_int / D`.
Returns `none` iff `c_int / D ∈ lpPertPolytope C n`, else `some a` for a separating integer
normal vector `a` of length `n`. -/
@[expose] public def lpSeparate (par : LPParam) (c_int : List ℤ) : Option (List ℤ) :=
  let C := par.1
  let n := par.2.1
  let D := par.2.2.1
  let Qeps := par.2.2.2.1
  let Rbox := par.2.2.2.2
  let boundBox : ℤ := D * Rbox
  let boxHi := (List.range n).find? fun j => decide (boundBox < c_int.getD j 0)
  match boxHi with
  | some j => some ((List.range n).map fun k => if k = j then (1 : ℤ) else 0)
  | none =>
    let boxLo := (List.range n).find? fun j => decide (c_int.getD j 0 < -boundBox)
    match boxLo with
    | some j => some ((List.range n).map fun k => if k = j then (-1 : ℤ) else 0)
    | none =>
      let viol := C.find? fun c =>
        decide (D * (Qeps * c.bound + 1) < Qeps * ListMatrix.dotProduct n c.coeffs c_int)
      match viol with
      | some c => some ((List.range n).map fun j => c.coeffs.getD j 0)
      | none => none

/-- One step of the fixed-precision integer central-cut ellipsoid method with dilation factor
`β = 1 + 1 / (6 n (n + 1))`. -/
@[expose] public def lpEllipsoidStep (par : LPParam) (st : LPState) : LPState :=
  if st.1 then st
  else
    let n := par.2.1
    let D := par.2.2.1
    let c_int := st.2.1
    let M_int := st.2.2
    match lpSeparate par c_int with
    | none => (true, c_int, M_int)
    | some a =>
      let w_int : List ℤ := (List.range n).map fun i => ListMatrix.dotProduct n (M_int.getD i []) a
      let q_int : ℤ := ListMatrix.dotProduct n a w_int
      let s_root : ℕ := Nat.sqrt (q_int.natAbs * D.natAbs * D.natAbs * D.natAbs)
      let c_den : ℕ := (n + 1) * s_root
      let c_int' : List ℤ := (List.range n).map fun j =>
        c_int.getD j 0 - intTruncDiv (w_int.getD j 0 * D * D) c_den
      let M_int' : List (List ℤ) :=
        if n = 1 then
          [[intTruncDiv (13 * (M_int.getD 0 []).getD 0 0) 48]]
        else
          let coeff : ℤ := (6 * (n : ℤ) * ((n : ℤ) + 1) + 1) * (n : ℤ)
          let m_den : ℕ := 6 * (n + 1) * (n + 1) * (n * n - 1) * q_int.natAbs
          (List.range n).map fun i =>
            (List.range n).map fun j =>
              intTruncDiv
                (coeff * (((n : ℤ) + 1) * q_int * (M_int.getD i []).getD j 0 -
                  2 * w_int.getD i 0 * w_int.getD j 0))
                m_den
      (false, c_int', M_int')

/-- Initial ellipsoid state `(false, 0, D * R₀² • I_n)`. -/
@[expose] public def lpEllipsoidInit (C : List LinearInequality) : LPState :=
  let n := lpNumVars C
  let L := lpEncLen C
  let diag : ℤ := ((lpDenom n L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ)
  (false, List.replicate n (0 : ℤ),
    (List.range n).map fun i => (List.range n).map fun j => if i = j then diag else 0)

/-- Parameter tuple extracted from an integer LP system `C`. -/
@[expose] public def lpMakeParam (C : List LinearInequality) : LPParam :=
  let n := lpNumVars C
  let L := lpEncLen C
  (C, n, ((lpDenom n L : ℕ) : ℤ), ((lpQeps L : ℕ) : ℤ), ((lpRbox L : ℕ) : ℤ))

/-- Check that no all-zero constraint in `C` has a negative right-hand side. -/
@[expose] public def lpZeroRowsOk (C : List LinearInequality) : Bool :=
  C.all fun c => !(c.coeffs.all fun z => decide (z = 0)) || decide (0 ≤ c.bound)

/-- Polynomial-time decision procedure for `LPFeasibility` via the finite-precision ellipsoid
method. -/
@[expose] public def lpEllipsoidDecide (C : List LinearInequality) : Bool :=
  if C.isEmpty then true
  else if !lpZeroRowsOk C then false
  else
    let n := lpNumVars C
    if n = 0 then true
    else
      let L := lpEncLen C
      ((lpEllipsoidStep (lpMakeParam C))^[lpNumIters n L] (lpEllipsoidInit C)).1

public theorem lpExpE_eq (L : ℕ) : lpExpE L = (3 * L + 3) * (6 * L) := rfl

public theorem lpNumIters_eq (n L : ℕ) :
    lpNumIters n L = 4 * n * (n + 1) * (2 * lpExpE L + 4 * L + 3) + 1 := rfl

public theorem lpPrecP_eq (n L : ℕ) :
    lpPrecP n L = 4 * lpNumIters n L + 2 * lpExpE L + 8 * L + 20 := rfl

public theorem lpDenom_eq (n L : ℕ) : lpDenom n L = 2 ^ lpPrecP n L := rfl

public theorem lpQeps_eq (L : ℕ) : lpQeps L = 2 ^ (lpExpE L + L + 1) := rfl

public theorem lpRbox_eq (L : ℕ) : lpRbox L = 2 ^ (lpExpE L + 1) := rfl

public theorem lpR0_eq (L : ℕ) : lpR0 L = 2 ^ (lpExpE L + L + 1) := rfl

public theorem lpRin_eq (L : ℕ) : lpRin L = ((2 ^ (lpExpE L + 3 * L + 2) : ℕ) : ℝ)⁻¹ := rfl

public theorem intTruncDiv_eq (u : ℤ) (v : ℕ) :
    intTruncDiv u v =
      if u < 0 then -((u.natAbs / v : ℕ) : ℤ) else ((u.natAbs / v : ℕ) : ℤ) := rfl

public theorem lpSeparate_eq (par : LPParam) (c_int : List ℤ) :
    lpSeparate par c_int =
      let C := par.1; let n := par.2.1; let D := par.2.2.1
      let Qeps := par.2.2.2.1; let Rbox := par.2.2.2.2; let boundBox : ℤ := D * Rbox
      match (List.range n).find? fun j => decide (boundBox < c_int.getD j 0) with
      | some j => some ((List.range n).map fun k => if k = j then (1 : ℤ) else 0)
      | none =>
        match (List.range n).find? fun j => decide (c_int.getD j 0 < -boundBox) with
        | some j => some ((List.range n).map fun k => if k = j then (-1 : ℤ) else 0)
        | none =>
          match C.find? fun c =>
            decide (D * (Qeps * c.bound + 1) < Qeps * ListMatrix.dotProduct n c.coeffs c_int) with
          | some c => some ((List.range n).map fun j => c.coeffs.getD j 0)
          | none => none := rfl

public theorem lpEllipsoidStep_eq (par : LPParam) (st : LPState) :
    lpEllipsoidStep par st =
      if st.1 then st
      else
        let n := par.2.1; let D := par.2.2.1; let c_int := st.2.1; let M_int := st.2.2
        match lpSeparate par c_int with
        | none => (true, c_int, M_int)
        | some a =>
          let w_int : List ℤ := (List.range n).map fun i =>
            ListMatrix.dotProduct n (M_int.getD i []) a
          let q_int : ℤ := ListMatrix.dotProduct n a w_int
          let s_root : ℕ := Nat.sqrt (q_int.natAbs * D.natAbs * D.natAbs * D.natAbs)
          let c_den : ℕ := (n + 1) * s_root
          let c_int' : List ℤ := (List.range n).map fun j =>
            c_int.getD j 0 - intTruncDiv (w_int.getD j 0 * D * D) c_den
          let M_int' : List (List ℤ) :=
            if n = 1 then [[intTruncDiv (13 * (M_int.getD 0 []).getD 0 0) 48]]
            else
              let coeff : ℤ := (6 * (n : ℤ) * ((n : ℤ) + 1) + 1) * (n : ℤ)
              let m_den : ℕ := 6 * (n + 1) * (n + 1) * (n * n - 1) * q_int.natAbs
              (List.range n).map fun i => (List.range n).map fun j =>
                intTruncDiv
                  (coeff * (((n : ℤ) + 1) * q_int * (M_int.getD i []).getD j 0 -
                    2 * w_int.getD i 0 * w_int.getD j 0))
                  m_den
          (false, c_int', M_int') := rfl

public theorem lpEllipsoidInit_eq (C : List LinearInequality) :
    lpEllipsoidInit C =
      let n := lpNumVars C; let L := lpEncLen C
      let diag : ℤ := ((lpDenom n L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ)
      (false, List.replicate n (0 : ℤ),
        (List.range n).map fun i =>
          (List.range n).map fun j => if i = j then diag else 0) := rfl

public theorem lpMakeParam_eq (C : List LinearInequality) :
    lpMakeParam C =
      let n := lpNumVars C; let L := lpEncLen C
      (C, n, ((lpDenom n L : ℕ) : ℤ), ((lpQeps L : ℕ) : ℤ), ((lpRbox L : ℕ) : ℤ)) := rfl

public theorem lpZeroRowsOk_eq (C : List LinearInequality) :
    lpZeroRowsOk C =
      C.all fun c => !(c.coeffs.all fun z => decide (z = 0)) || decide (0 ≤ c.bound) := rfl

public theorem lpEllipsoidDecide_eq (C : List LinearInequality) :
    lpEllipsoidDecide C =
      if C.isEmpty then true
      else if !lpZeroRowsOk C then false
      else
        let n := lpNumVars C
        if n = 0 then true
        else
          let L := lpEncLen C
          ((lpEllipsoidStep (lpMakeParam C))^[lpNumIters n L] (lpEllipsoidInit C)).1 := rfl

end Papers.arxiv_2403_02198
