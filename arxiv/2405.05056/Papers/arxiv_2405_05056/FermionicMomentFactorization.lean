module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.EquilibriumDefs
public import Papers.arxiv_2405_05056.EnsemblePartition
public import Papers.arxiv_2405_05056.EquilibriumExistence
public import Papers.arxiv_2405_05056.FermionicInteraction
public import Papers.arxiv_2405_05056.TracialEstimatorConvergence

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2405_05056.LargeDeviationRestriction
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Large-`N` Polynomial Moment Factorization for the Fermionic Quartic Model

This module proves large-`N` convergence and factorization of unbounded polynomial trace moments
for the fermionic quartic `(0, 1)`-fuzzy Dirac ensemble (`fermionicInteractionAssumptions`),
matching the polynomial moment factorization equation in Section 3.1 of Khalkhali, Pagliaroli, and
Verhoeven (`arXiv:2405.05056`), under standard Lean axioms.

## Main declarations

* `fermionicInteraction_sub_uVdm_lower_bound`: simultaneous quadratic lower bound on
  `fermionicInteraction` and `fermionicInteraction - uVdm β`.
* `sum_pow_four_le_of_mem_aSet_fermionic`: uniform `O(N)` fourth-moment bound on `aSet` for
  `2 ≤ N`.
* `eventually_eigenvaluePartition_succ_ge`: recursive lower bound on `eigenvaluePartition` via
  Jensen's inequality on `[0, 1]` and large-deviation concentration on `aSet`.
* `tendsto_tail_avg_fermionic`: exponential tail decay of high-order polynomial moments under
  `eigenvalueMeasure`.
* `tendsto_normalizedTraceProd_pow_fermionic`, `tendsto_normalizedTrace_pow_fermionic`,
  `tendsto_normalizedMatrixTraceProd_of_eigenvalues`,
  `tendsto_normalizedMatrixTraceProd_diagonal_fermionic`: large-`N` convergence and factorization
  of normalized polynomial matrix trace products and single trace moments to `equilibriumMeasure`.

## Source correspondence

* Section 3.1 (`main.tex`, line 499).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## Pointwise Minorants and Recursive Weight Factorization -/

section WeightBounds

private theorem symmAvg_two_eq_double_sum (N : ℕ) (f : (Fin 2 → ℝ) → ℝ) (x : Fin N → ℝ) :
    symmAvg 2 N f x = ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, f ![x i, x j] := by
  rw [symmAvg_apply]; congr 1
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 ↦ Fin N) _
      (fun p : Fin N × Fin N ↦ f ![x p.1, x p.2])
      (fun ι ↦ by congr 1; ext a; fin_cases a <;> rfl),
    Fintype.sum_prod_type]

private theorem fermionic_quad_diff_minorant {g4 : ℝ} (_hg4 : 0 < g4) (g2 : ℝ) {β2 : ℝ}
    (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a c d : ℝ} (hc : c < 2 * g4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
      (a / 2) * x ^ 2 + (a / 2) * y ^ 2 + c * (x - y) ^ 4 + d * (x - y) ^ 2 - C ≤
        fermionicInteraction g4 g2 β2 m a ![x, y] := by
  let c_rem : ℝ := 2 * g4 - c
  have hcr : 0 < c_rem := sub_pos.mpr hc
  let B : ℝ := |4 * g4 * m ^ 2 + 2 * g2 - a / 2| + β2 / 4 + |d|
  let K : ℝ := 2 * g4 * m ^ 4 + 2 * g2 * m ^ 2 - (β2 / 4) * m ^ 2
  let C : ℝ := max 0 (B ^ 2 / (4 * c_rem) - K)
  refine ⟨C, le_max_left _ _, fun x y ↦ ?_⟩
  let r : ℝ := (x - y) ^ 2
  have hm2 : 0 < m ^ 2 + r := by linarith only [sq_pos_of_ne_zero hm, sq_nonneg (x - y)]
  have hlog : -(β2 / 4) * (m ^ 2 + r) ≤ -(β2 / 4) * Real.log (m ^ 2 + r) :=
    mul_le_mul_of_nonpos_left (by linarith only [Real.log_le_sub_one_of_pos hm2])
      (by linarith only [hβ2])
  have hB : -B * r ≤ (4 * g4 * m ^ 2 + 2 * g2 - a / 2) * r - (β2 / 4) * r - d * r := by
    have hneg : -B ≤ (4 * g4 * m ^ 2 + 2 * g2 - a / 2) - β2 / 4 - d := by
      rw [show -B = -|4 * g4 * m ^ 2 + 2 * g2 - a / 2| - β2 / 4 - |d| by dsimp [B]; ring]
      exact sub_le_sub (sub_le_sub_right (neg_abs_le _) _) (le_abs_self d)
    have hmul := mul_le_mul_of_nonneg_right hneg (sq_nonneg (x - y))
    dsimp [r] at *; linarith only [hmul]
  have hcomp : -(B ^ 2 / (4 * c_rem)) ≤ c_rem * r ^ 2 - B * r := by
    have hexp : c_rem * (r - B / (2 * c_rem)) ^ 2 =
      c_rem * r ^ 2 - B * r + B ^ 2 / (4 * c_rem) := by
      field_simp [hcr.ne']; ring
    linarith only [hexp, mul_nonneg hcr.le (sq_nonneg (r - B / (2 * c_rem)))]
  have hU : fermionicInteraction g4 g2 β2 m a ![x, y] =
      2 * g4 * m ^ 4 + 2 * g2 * m ^ 2 + (4 * g4 * m ^ 2 + 2 * g2 - a / 2) * r +
        (c + c_rem) * r ^ 2 - (β2 / 4) * Real.log (m ^ 2 + r) +
        (a / 2) * x ^ 2 + (a / 2) * y ^ 2 := by
    rw [fermionicInteraction_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [c_rem, r]; ring
  have hC : B ^ 2 / (4 * c_rem) - K ≤ C := le_max_right _ _
  change _ ≤ _; rw [hU]; dsimp [K, r] at hC hcomp hB hlog ⊢
  rw [show (x - y) ^ 4 = ((x - y) ^ 2) ^ 2 by ring]; linarith only [hlog, hB, hcomp, hC]

/-- Coercive quartic-difference pair minorant for `fermionicInteraction g4 g2 β2 m a`. -/
theorem fermionic_quartic_pair_minorant {g4 : ℝ} (hg4 : 0 < g4) (g2 : ℝ) {β2 : ℝ}
    (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (_ha : 0 < a) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x y : ℝ,
      (a / 2) * x ^ 2 + (a / 2) * y ^ 2 + g4 * (x - y) ^ 4 - C₁ ≤
        fermionicInteraction g4 g2 β2 m a ![x, y] := by
  obtain ⟨C₁, hC₁, hmin⟩ :=
    fermionic_quad_diff_minorant hg4 g2 hβ2 hm (a := a) (c := g4) (d := 0) (by linarith only [hg4])
  exact ⟨C₁, hC₁, fun x y ↦ by simpa only [zero_mul, add_zero] using hmin x y⟩

/-- Simultaneous quadratic lower bound on `fermionicInteraction` and
`fermionicInteraction - uVdm β`. -/
theorem fermionicInteraction_sub_uVdm_lower_bound {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ x y : ℝ, (a / 2) * x ^ 2 - C₀ ≤ fermionicInteraction g4 g2 β2 m a ![x, y]) ∧
      (∀ x y : ℝ, x ≠ y →
        (a / 2) * x ^ 2 - C₀ ≤
          fermionicInteraction g4 g2 β2 m a ![x, y] - uVdm β ![x, y]) := by
  obtain ⟨C₀, hC₀, hcore⟩ := fermionic_quad_diff_minorant hg4 g2 hβ2 hm (a := a) (c := 0)
    (d := β / 4) (by linarith only [hg4])
  refine ⟨C₀, hC₀, fun x y ↦ ?_, fun x y hne ↦ ?_⟩
  · have hc := hcore x y; simp only [zero_mul, add_zero] at hc
    linarith only [hc, mul_nonneg (by positivity : 0 ≤ a / 2) (sq_nonneg y),
      mul_nonneg (by positivity : 0 ≤ β / 4) (sq_nonneg (x - y))]
  · have hc := hcore x y; simp only [zero_mul, add_zero] at hc
    have hu : uVdm β ![x, y] ≤ (β / 4) * (x - y) ^ 2 := by
      rw [uVdm_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [Real.log_le_sub_one_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))])
        (by positivity)
    linarith only [hc, hu, mul_nonneg (by positivity : 0 ≤ a / 2) (sq_nonneg y)]

private theorem exp_neg_sq_symmAvg_cons (g4 g2 β2 m a : ℝ) (N : ℕ) (x₀ : ℝ) (x' : Fin N → ℝ) :
    ((N + 1 : ℝ) ^ 2) * symmAvg 2 (N + 1) (fermionicInteraction g4 g2 β2 m a)
        (Fin.cons x₀ x') =
      (N : ℝ) ^ 2 * symmAvg 2 N (fermionicInteraction g4 g2 β2 m a) x' +
        fermionicInteraction g4 g2 β2 m a ![x₀, x₀] +
        2 * ∑ k : Fin N, fermionicInteraction g4 g2 β2 m a ![x₀, x' k] := by
  let U := fermionicInteraction g4 g2 β2 m a
  have h1 : ((N + 1 : ℝ) ^ 2) * symmAvg 2 (N + 1) U (Fin.cons x₀ x' : Fin (N + 1) → ℝ) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        U ![(Fin.cons x₀ x' : Fin (N + 1) → ℝ) i, (Fin.cons x₀ x' : Fin (N + 1) → ℝ) j] := by
    rw [symmAvg_two_eq_double_sum, Nat.cast_add, Nat.cast_one, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 (by positivity)), one_mul]
  have hsum_N : (N : ℝ) ^ 2 * symmAvg 2 N U x' = ∑ k : Fin N, ∑ l : Fin N, U ![x' k, x' l] := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, Finset.univ_eq_empty, Finset.sum_empty]
    · rw [symmAvg_two_eq_double_sum, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')), one_mul]
  change ((N + 1 : ℝ) ^ 2) * symmAvg 2 (N + 1) U (Fin.cons x₀ x' : Fin (N + 1) → ℝ) = _
  rw [h1, hsum_N, Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  have hrow : ∀ i : Fin N,
      ∑ j : Fin (N + 1), U ![x' i, (Fin.cons x₀ x' : Fin (N + 1) → ℝ) j] =
      U ![x' i, x₀] + ∑ l : Fin N, U ![x' i, x' l] := fun i ↦ by
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  have hsymm : ∀ i : Fin N, U ![x' i, x₀] = U ![x₀, x' i] := fun i ↦ by
    have hperm := fermionicInteraction_perm_invariant g4 g2 β2 m a (Equiv.swap 0 1) ![x₀, x' i]
    have hcomp : (![x₀, x' i] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![x' i, x₀] := by
      ext a; fin_cases a <;> rfl
    rwa [hcomp] at hperm
  simp_rw [hrow, Finset.sum_add_distrib, hsymm]; ring

private theorem vdm_prod_cons {β : ℝ} (hβ : 0 < β) (N : ℕ) (x₀ : ℝ) (x' : Fin N → ℝ) :
    let y : Fin (N + 1) → ℝ := Fin.cons x₀ x'
    (∏ p ∈ Finset.univ.filter (fun p : Fin (N + 1) × Fin (N + 1) ↦ p.1 ≠ p.2),
        |y p.1 - y p.2| ^ (β / 2)) =
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
        |x' p.1 - x' p.2| ^ (β / 2)) * ∏ k : Fin N, |x₀ - x' k| ^ β := by
  intro y
  have hrew : ∀ (M : ℕ) (z : Fin M → ℝ),
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2), |z p.1 - z p.2| ^ (β / 2)) =
      ∏ i : Fin M, ∏ j : Fin M, if i ≠ j then |z i - z j| ^ (β / 2) else 1 := fun M z ↦ by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
  rw [hrew (N + 1) y, hrew N x', Fin.prod_univ_succ]
  simp only [y, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  have h00 : (if (0 : Fin (N + 1)) ≠ 0 then |x₀ - x₀| ^ (β / 2) else 1) = 1 :=
    ite_eq_right_iff.mpr fun h ↦ absurd rfl h
  have h0k : ∀ k : Fin N, (if (0 : Fin (N + 1)) ≠ k.succ then |x₀ - x' k| ^ (β / 2) else 1) =
      |x₀ - x' k| ^ (β / 2) := fun k ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (Fin.succ_ne_zero k).symm h
  have hk0 : ∀ i : Fin N, (if i.succ ≠ (0 : Fin (N + 1)) then
      |x' i - x₀| ^ (β / 2) else 1) = |x₀ - x' i| ^ (β / 2) := fun i ↦ by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Fin.succ_ne_zero i) h, abs_sub_comm]
  rw [h00, one_mul]; simp_rw [h0k]
  have hrow : ∀ i : Fin N,
      (∏ j : Fin (N + 1), if i.succ ≠ j then
        |x' i - (Fin.cons x₀ x' : Fin (N + 1) → ℝ) j| ^ (β / 2) else 1) =
      |x₀ - x' i| ^ (β / 2) * ∏ l : Fin N, if i ≠ l then |x' i - x' l| ^ (β / 2) else 1 :=
    fun i ↦ by
      rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hk0]
      congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
      simp only [ne_eq, (Fin.succ_injective N).ne_iff]
  simp_rw [hrow, Finset.prod_mul_distrib]
  have hsq : (∏ k : Fin N, |x₀ - x' k| ^ (β / 2)) * (∏ k : Fin N, |x₀ - x' k| ^ (β / 2)) =
      ∏ k : Fin N, |x₀ - x' k| ^ β := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : x₀ - x' k = 0
    · simp only [hk, abs_zero, Real.zero_rpow (by linarith only [hβ] : β / 2 ≠ 0),
        Real.zero_rpow hβ.ne', mul_zero]
    · rw [← Real.rpow_add (abs_pos.mpr hk)]; ring_nf
  rw [← hsq]; ring

/-- Exact single-coordinate factorization of `eigenvalueWeight` at `Fin.cons x₀ x'`. -/
theorem eigenvalueWeight_fermionic_cons {β : ℝ} (hβ : 0 < β) (g4 g2 β2 m a : ℝ) (N : ℕ)
    (x₀ : ℝ) (x' : Fin N → ℝ) :
    let U := fermionicInteraction g4 g2 β2 m a
    eigenvalueWeight β 2 U (N + 1) (Fin.cons x₀ x') =
      eigenvalueWeight β 2 U N x' *
        Real.exp (-U ![x₀, x₀] - 2 * ∑ k : Fin N, U ![x₀, x' k]) *
        ∏ k : Fin N, |x₀ - x' k| ^ β := by
  intro U
  rw [eigenvalueWeight_apply, eigenvalueWeight_apply, vdm_prod_cons hβ N x₀ x',
    show -((N + 1 : ℕ) : ℝ) ^ 2 * symmAvg 2 (N + 1) U (Fin.cons x₀ x') =
      -(((N + 1 : ℝ) ^ 2) * symmAvg 2 (N + 1) U (Fin.cons x₀ x')) by push_cast; ring,
    exp_neg_sq_symmAvg_cons]
  have hneg : -((N : ℝ) ^ 2 * symmAvg 2 N U x' + U ![x₀, x₀] + 2 * ∑ k : Fin N, U ![x₀, x' k]) =
      -(N : ℝ) ^ 2 * symmAvg 2 N U x' + (-U ![x₀, x₀] - 2 * ∑ k : Fin N, U ![x₀, x' k]) := by
    ring
  rw [hneg, Real.exp_add]; ring

/-- Upper bound on `eigenvalueWeight β 2 U (N + 1) (Fin.cons x₀ x')` separating `x₀`. -/
theorem eigenvalueWeight_succ_le_exp_mul {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    let U := fermionicInteraction g4 g2 β2 m a
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (N : ℕ) (x₀ : ℝ) (x' : Fin N → ℝ),
      eigenvalueWeight β 2 U (N + 1) (Fin.cons x₀ x') ≤
        eigenvalueWeight β 2 U N x' *
          Real.exp (-((2 * (N : ℝ) + 1) * ((a / 2) * x₀ ^ 2 - C₀))) := by
  intro U
  obtain ⟨C₀, hC₀, hU_lb, hUV_lb⟩ :=
    fermionicInteraction_sub_uVdm_lower_bound hβ hg4 g2 hβ2 hm ha
  refine ⟨C₀, hC₀, fun N x₀ x' ↦ ?_⟩
  by_cases hhit : ∃ k : Fin N, x₀ = x' k
  · rcases hhit with ⟨k, hk⟩
    have hdiag : Fin.cons x₀ x' ∈ diagonalPairSet (N + 1) :=
      mem_diagonalPairSet_iff.mpr ⟨0, k.succ, (Fin.succ_ne_zero k).symm, by
        simp only [Fin.cons_zero, Fin.cons_succ, hk]⟩
    rw [eigenvalueWeight_eq_zero_of_mem_diagonal hβ 2 U (N + 1) hdiag]
    exact mul_nonneg (eigenvalueWeight_nonneg β 2 U N x') (Real.exp_pos _).le
  · push Not at hhit
    rw [eigenvalueWeight_fermionic_cons hβ g4 g2 β2 m a N x₀ x']
    have hprod_exp : ∏ k : Fin N, |x₀ - x' k| ^ β =
        Real.exp (2 * ∑ k : Fin N, uVdm β ![x₀, x' k]) := by
      have hfac : ∀ k : Fin N, |x₀ - x' k| ^ β = Real.exp (2 * uVdm β ![x₀, x' k]) := fun k ↦ by
        have hne : (![x₀, x' k] : Fin 2 → ℝ) 0 ≠ (![x₀, x' k] : Fin 2 → ℝ) 1 := hhit k
        rw [Real.rpow_def_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hhit k))),
          uVdm_eq_half_log_abs hne]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
      simp_rw [hfac, ← Real.exp_sum, ← Finset.mul_sum]
    rw [hprod_exp, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (eigenvalueWeight_nonneg β 2 U N x')
    have hsum : (N : ℝ) * ((a / 2) * x₀ ^ 2 - C₀) ≤
        ∑ k : Fin N, (U ![x₀, x' k] - uVdm β ![x₀, x' k]) := by
      simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hUV_lb x₀ (x' k) (hhit k)
    rw [Finset.sum_sub_distrib] at hsum; linarith only [hU_lb x₀ x₀, hsum]

end WeightBounds

/-! ## Fourth-Moment Bound on `aSet` and Lower Bound on `Z_{N+1}` -/

section PartitionLowerBoundRatio

private theorem add_pow_four_le (u v : ℝ) : (u + v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
  have h1 : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith only [sq_nonneg (u - v)]
  have h2 : ((u + v) ^ 2) ^ 2 ≤ (2 * u ^ 2 + 2 * v ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith only [h2, sq_nonneg (u ^ 2 - v ^ 2)]

private theorem sq_avg_le_avg_sq {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℝ) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N, f i) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, f i ^ 2 := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  simp only [Finset.card_fin] at hsq
  rw [mul_pow, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hN_pos)]
  calc (∑ i : Fin N, f i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, f i ^ 2 := hsq
    _ = (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, f i ^ 2) := by field_simp [hN0]

private theorem log_one_add_sq_le_quad {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ t : ℝ, (β / 2) * Real.log (1 + t ^ 2) ≤ (a / 2) * t ^ 2 + C₂ := by
  let α : ℝ := a / max β 1
  have hα : 0 < α := div_pos ha (lt_of_lt_of_le zero_lt_one (le_max_right β 1))
  let C₂ : ℝ := max 0 ((β / 2) * (α - 1 - Real.log α))
  refine ⟨C₂, le_max_left _ _, fun t ↦ ?_⟩
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hlog : Real.log (1 + t ^ 2) ≤ α * (1 + t ^ 2) - 1 - Real.log α := by
    linarith only [Real.log_le_sub_one_of_pos (mul_pos hα h1t), Real.log_mul hα.ne' h1t.ne']
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ β / 2)
  have hβα : (β / 2) * α ≤ a / 2 := by
    rw [show (β / 2) * (a / max β 1) = (β / max β 1) * (a / 2) by ring]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one (lt_of_lt_of_le zero_lt_one (le_max_right β 1))).mpr (le_max_left β 1))
  linarith only [hmul, mul_le_mul_of_nonneg_right hβα (sq_nonneg t),
    le_max_right (0 : ℝ) ((β / 2) * (α - 1 - Real.log α))]

private theorem sum_sub_sq_pow_four_ge {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    let ybar : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, x i
    2 * (N : ℝ) * ∑ i : Fin N, (x i - ybar) ^ 4 ≤
      ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 4 := by
  intro ybar; let z : Fin N → ℝ := fun i ↦ x i - ybar
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_sum : ∑ i : Fin N, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ybar]
    field_simp [hN0]; ring
  have hdiff : ∀ i j : Fin N, (x i - x j) ^ 4 =
      z i ^ 4 - 4 * z i ^ 3 * z j + 6 * z i ^ 2 * z j ^ 2 - 4 * z i * z j ^ 3 + z j ^ 4 :=
    fun i j ↦ by dsimp [z]; ring
  simp only [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin N, ∑ _ : Fin N, z i ^ 4 = (N : ℝ) * ∑ i : Fin N, z i ^ 4 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hs2 : ∑ i : Fin N, ∑ j : Fin N, 4 * z i ^ 3 * z j = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum, hz_sum, mul_zero, Finset.sum_const_zero]
  have hs3 : ∑ i : Fin N, ∑ j : Fin N, 6 * z i ^ 2 * z j ^ 2 = 6 * (∑ i : Fin N, z i ^ 2) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hs4 : ∑ i : Fin N, ∑ j : Fin N, 4 * z i * z j ^ 3 = 0 := by
    rw [Finset.sum_comm]
    simp only [show ∀ j i : Fin N, 4 * z i * z j ^ 3 = (4 * z j ^ 3) * z i from fun _ _ ↦ by ring,
      ← Finset.mul_sum, hz_sum, mul_zero, Finset.sum_const_zero]
  have hs5 : ∑ _ : Fin N, ∑ j : Fin N, z j ^ 4 = (N : ℝ) * ∑ j : Fin N, z j ^ 4 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hs1, hs2, hs3, hs4, hs5]
  nlinarith only [sq_nonneg (∑ i : Fin N, z i ^ 2)]

private theorem aSet_quad_quartic_le {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    let U := fermionicInteraction g4 g2 β2 m a
    ∃ M_E : ℝ, 0 < M_E ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → ℝ},
      x ∈ aSet β 2 U (minEnergy β 2 U).toReal 1 N →
      (a / 2) * ((N : ℝ)⁻¹ * ∑ i : Fin N, x i ^ 2) +
        g4 * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 4) ≤ M_E := by
  intro U
  obtain ⟨C₁, _, hpair⟩ := fermionic_quartic_pair_minorant hg4 g2 hβ2 hm ha
  obtain ⟨C₂, _, hlog⟩ := log_one_add_sq_le_quad hβ ha
  let E : ℝ := (minEnergy β 2 U).toReal
  let M_E : ℝ := max 1 (E + 1 + C₁ + C₂)
  refine ⟨M_E, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {N} hN2 {x} hxA ↦ ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvdm : permAvg 2 N (uVdm β) x ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ((a / 2) * x i ^ 2 + C₂) :=
    (permAvg_uVdm_le_avg_log hβ.le hN2 (aSet_subset_compl_diagonalPairSet β 2 U E 1 N hxA)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlog (x i)) (by positivity))
  have hsum : (N : ℝ)⁻¹ * ∑ i : Fin N, ((a / 2) * x i ^ 2 + C₂) =
      (a / 2) * ((N : ℝ)⁻¹ * ∑ i : Fin N, x i ^ 2) + C₂ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add,
      ← Finset.mul_sum]; field_simp [hN0]
  have hsum_eval :
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        ((a / 2) * x i ^ 2 + (a / 2) * x j ^ 2 + g4 * (x i - x j) ^ 4 - C₁) =
      a * ((N : ℝ)⁻¹ * ∑ i : Fin N, x i ^ 2) +
        g4 * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 4) - C₁ := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hN0]; ring
  have hlower :
      a * ((N : ℝ)⁻¹ * ∑ i : Fin N, x i ^ 2) +
        g4 * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 4) - C₁ ≤
      symmAvg 2 N U x := by
    rw [symmAvg_two_eq_double_sum, ← hsum_eval]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair (x i) (x j)) (by positivity)
  linarith only [hvdm, hsum, (mem_aSet_iff.mp hxA).2, hlower,
    le_max_right (1 : ℝ) (E + 1 + C₁ + C₂)]

/-- Uniform `O(N)` fourth-moment bound `∑ j, x j ^ 4 ≤ C₄ * N` on `aSet β 2 U E 1 N` (`2 ≤ N`).
-/
theorem sum_pow_four_le_of_mem_aSet_fermionic {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    let U := fermionicInteraction g4 g2 β2 m a
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → ℝ},
      x ∈ aSet β 2 U (minEnergy β 2 U).toReal 1 N →
      ∑ j : Fin N, x j ^ 4 ≤ C₄ * (N : ℝ) := by
  intro U
  obtain ⟨M_E, _, hcomb⟩ := aSet_quad_quartic_le hβ hg4 g2 hβ2 hm ha
  let C₄ : ℝ := 4 * M_E / g4 + 8 * ((2 / a) * M_E) ^ 2
  refine ⟨C₄, by positivity, fun {N} hN2 {x} hxA ↦ ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S₂ : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, x i ^ 2
  let S₄diff : ℝ := ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 4
  have hS₂_nn : 0 ≤ S₂ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS₄_nn : 0 ≤ S₄diff := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hcomb' := hcomb hN2 hxA
  have hS₂_le : S₂ ≤ (2 / a) * M_E := by
    have h1 : (a / 2) * S₂ ≤ M_E := by linarith only [hcomb', mul_nonneg hg4.le hS₄_nn]
    calc S₂ = (2 / a) * ((a / 2) * S₂) := by field_simp [ha.ne']
      _ ≤ (2 / a) * M_E := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hS₄_le : S₄diff ≤ M_E / g4 :=
    (le_div_iff₀ hg4).mpr (by linarith only [hcomb', mul_nonneg (by positivity : 0 ≤ a / 2) hS₂_nn])
  let ybar : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, x i
  have hybar_4 : ybar ^ 4 ≤ ((2 / a) * M_E) ^ 2 := by
    rw [show ybar ^ 4 = (ybar ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) ((sq_avg_le_avg_sq (by omega) x).trans hS₂_le) 2
  have hdiff4 : ∑ i : Fin N, (x i - ybar) ^ 4 ≤ (M_E / (2 * g4)) * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hS₄_le (sq_nonneg (N : ℝ))
    have heq_S4 : (N : ℝ) ^ 2 * S₄diff = ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 4 := by
      dsimp [S₄diff]; field_simp [hN0]
    have hle2 : 2 * (N : ℝ) * ∑ i : Fin N, (x i - ybar) ^ 4 ≤ (N : ℝ) ^ 2 * (M_E / g4) :=
      (sum_sub_sq_pow_four_ge (by omega) x).trans (heq_S4 ▸ hmul)
    exact ((le_div_iff₀' (by positivity : 0 < 2 * (N : ℝ))).mpr hle2).trans_eq
      (by field_simp [hN0, hg4.ne'])
  have hpt : ∑ i : Fin N, x i ^ 4 ≤ 8 * ∑ i : Fin N, (x i - ybar) ^ 4 + 8 * (N : ℝ) * ybar ^ 4 := by
    refine (Finset.sum_le_sum fun i _ ↦ by
      simpa only [sub_add_cancel] using add_pow_four_le (x i - ybar) ybar).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]; ring
  calc ∑ j : Fin N, x j ^ 4
      ≤ 8 * ((M_E / (2 * g4)) * (N : ℝ)) + 8 * (N : ℝ) * ((2 / a) * M_E) ^ 2 := by
        linarith only [hpt, mul_le_mul_of_nonneg_left hdiff4 (by norm_num : (0 : ℝ) ≤ 8),
          mul_le_mul_of_nonneg_left hybar_4 (by positivity : 0 ≤ 8 * (N : ℝ))]
    _ = C₄ * (N : ℝ) := by dsimp [C₄]; ring

private theorem integrableOn_log_abs_sub_Icc (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.log |x - c|) (Set.Icc (0 : ℝ) 1) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  have h2 := (intervalIntegral.intervalIntegrable_log' (a := c - 1) (b := c)).comp_sub_left c
  simp only [sub_sub_cancel, sub_self] at h2
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (by simpa only [abs_sub_comm, Real.log_abs] using h2.symm)

private theorem integral_neg_log_abs_sub_Icc_le (c : ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, -Real.log |x - c| ≤ 2 := by
  let g : ℝ → ℝ := fun u ↦ max 0 (-Real.log |u|)
  have hg_eq_ind : g = (Set.Ioc (-1 : ℝ) 1).indicator (fun u ↦ -Real.log u) := by
    ext u; dsimp [g]; by_cases hu : u ∈ Set.Ioc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hu, max_eq_right, Real.log_abs]
      linarith only [Real.log_nonpos (abs_nonneg u) (abs_le.mpr ⟨hu.1.le, hu.2⟩)]
    · have hu_abs : 1 ≤ |u| := by
        rcases not_and_or.mp hu with h | h <;>
          [exact le_trans (by linarith only [not_lt.mp h]) (neg_le_abs u);
           exact le_trans (not_le.mp h).le (le_abs_self u)]
      rw [Set.indicator_of_notMem hu, max_eq_left]; linarith only [Real.log_nonneg hu_abs]
  have hg_int_Ioc : IntegrableOn (fun u : ℝ ↦ -Real.log u) (Set.Ioc (-1 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      intervalIntegral.intervalIntegrable_log').neg
  have hg_int : Integrable g volume := by
    rw [hg_eq_ind]; exact (integrable_indicator_iff measurableSet_Ioc).mpr hg_int_Ioc
  have hg_val : ∫ u : ℝ, g u = 2 := by
    rw [hg_eq_ind, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_neg, integral_log]
    simp only [Real.log_one, Real.log_neg_eq_log, mul_zero, zero_sub, neg_zero]; norm_num
  have hlog_sub_int : IntegrableOn (fun u : ℝ ↦ -Real.log |u|) (Set.Ioc (-c) (1 - c)) volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [])).mp
      intervalIntegral.intervalIntegrable_log').neg).congr_fun
      (fun u _ ↦ by simp only [Pi.neg_apply, Real.log_abs]) measurableSet_Ioc
  calc ∫ x in Set.Icc (0 : ℝ) 1, -Real.log |x - c|
      = ∫ x in Set.Ioc (0 : ℝ) 1, -Real.log |x - c| := integral_Icc_eq_integral_Ioc
    _ = ∫ x in (0 : ℝ)..1, -Real.log |x - c| :=
        (intervalIntegral.integral_of_le zero_le_one).symm
    _ = ∫ u in (-c)..(1 - c), -Real.log |u| := by
        rw [intervalIntegral.integral_comp_sub_right (a := 0) (b := 1) (fun u ↦ -Real.log |u|) c,
          zero_sub]
    _ = ∫ u in Set.Ioc (-c) (1 - c), -Real.log |u| :=
        intervalIntegral.integral_of_le (by linarith only [])
    _ ≤ ∫ u in Set.Ioc (-c) (1 - c), g u :=
        setIntegral_mono_on hlog_sub_int hg_int.integrableOn measurableSet_Ioc
          fun u _ ↦ le_max_right _ _
    _ ≤ ∫ u : ℝ, g u :=
      setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦ le_max_left _ _)
    _ = 2 := hg_val

private theorem fermionicInteraction_le_of_mem_Icc {g4 : ℝ} (hg4 : 0 < g4) (g2 : ℝ) {β2 : ℝ}
    (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ K_U : ℝ, 0 ≤ K_U ∧ ∀ {x₀ : ℝ}, x₀ ∈ Set.Icc (0 : ℝ) 1 → ∀ y : ℝ,
      fermionicInteraction g4 g2 β2 m a ![x₀, y] ≤ K_U * (1 + y ^ 4) := by
  let K_U : ℝ := max 0 (2 * g4 * (2 * m ^ 4 + 16) + 2 * |g2| * (m ^ 2 + 4) +
    (β2 / 4) * |Real.log (m ^ 2)| + a)
  refine ⟨K_U, le_max_left _ _, fun {x₀} hx₀ y ↦ ?_⟩
  have hx₀_abs : |x₀| ≤ 1 := abs_le.mpr ⟨by linarith only [hx₀.1], hx₀.2⟩
  have hx₀_sq : x₀ ^ 2 ≤ 1 := by nlinarith only [hx₀.1, hx₀.2]
  have hx₀_4 : x₀ ^ 4 ≤ 1 := by nlinarith only [hx₀_sq, sq_nonneg x₀]
  have hy_sq : y ^ 2 ≤ 1 + y ^ 4 := by nlinarith only [sq_nonneg (y ^ 2 - 1)]
  have hy_abs : |y| ≤ 1 + y ^ 4 := by
    nlinarith only [sq_nonneg (|y| - 1), sq_abs y, sq_nonneg (y ^ 2 - 1)]
  have hdiff2 : (x₀ - y) ^ 2 ≤ 4 * (1 + y ^ 4) := by
    linarith only [show (x₀ - y) ^ 2 ≤
      2 * x₀ ^ 2 + 2 * y ^ 2 by nlinarith only [sq_nonneg (x₀ + y)],
      hx₀_sq, hy_sq, sq_nonneg (y ^ 2)]
  have hdiff4 : (m ^ 2 + (x₀ - y) ^ 2) ^ 2 ≤ (2 * m ^ 4 + 16) * (1 + y ^ 4) := by
    have h1 : (m ^ 2 + (x₀ - y) ^ 2) ^ 2 ≤ 2 * m ^ 4 + 2 * (x₀ - y) ^ 4 := by
      nlinarith only [sq_nonneg (m ^ 2 - (x₀ - y) ^ 2)]
    have h2 : (x₀ - y) ^ 4 ≤ 8 * x₀ ^ 4 + 8 * y ^ 4 :=
      (show (x₀ - y) ^ 4 = (x₀ + -y) ^ 4 by ring) ▸ (add_pow_four_le x₀ (-y)).trans_eq (by ring)
    nlinarith only [h1, h2, hx₀_4, sq_nonneg (m ^ 2), sq_nonneg (y ^ 2)]
  have hg2_term : 2 * g2 * (m ^ 2 + (x₀ - y) ^ 2) ≤ 2 * |g2| * (m ^ 2 + 4) * (1 + y ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self g2) zero_le_two)
      (by positivity : 0 ≤ m ^ 2 + (x₀ - y) ^ 2)
    have h2 : m ^ 2 + (x₀ - y) ^ 2 ≤ (m ^ 2 + 4) * (1 + y ^ 4) := by
      nlinarith only [hdiff2, sq_nonneg (m ^ 2), sq_nonneg (y ^ 2)]
    exact h1.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * |g2|))
  have hlog_term : -(β2 / 4) * Real.log (m ^ 2 + (x₀ - y) ^ 2) ≤
      (β2 / 4) * |Real.log (m ^ 2)| * (1 + y ^ 4) := by
    have hlog := Real.log_le_log (sq_pos_of_ne_zero hm)
      (le_add_of_nonneg_right (sq_nonneg (x₀ - y)))
    have h1 : -(β2 / 4) * Real.log (m ^ 2 + (x₀ - y) ^ 2) ≤ -(β2 / 4) * Real.log (m ^ 2) :=
      mul_le_mul_of_nonpos_left hlog (by linarith only [hβ2])
    have h1' : -(β2 / 4) * Real.log (m ^ 2 + (x₀ - y) ^ 2) ≤ (β2 / 4) * |Real.log (m ^ 2)| := by
      nlinarith only [h1, neg_le_abs (Real.log (m ^ 2)), hβ2]
    nlinarith only [h1', sq_nonneg (y ^ 2),
      mul_nonneg (by linarith only [hβ2] : 0 ≤ β2 / 4) (abs_nonneg (Real.log (m ^ 2)))]
  have ha_term : a * x₀ * y ≤ a * (1 + y ^ 4) := by
    have h1 : a * x₀ * y ≤ a * |x₀| * |y| := by
      simpa only [abs_mul, abs_of_pos ha] using le_abs_self (a * x₀ * y)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₀_abs ha.le) (abs_nonneg y)
    nlinarith only [h1, h2, hy_abs, ha]
  have hK4 : (2 * g4 * (2 * m ^ 4 + 16) + 2 * |g2| * (m ^ 2 + 4) +
      (β2 / 4) * |Real.log (m ^ 2)| + a) * (1 + y ^ 4) ≤ K_U * (1 + y ^ 4) :=
    mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) _) (by positivity : 0 ≤ 1 + y ^ 4)
  have h4' := mul_le_mul_of_nonneg_left hdiff4 (by positivity : 0 ≤ 2 * g4)
  rw [fermionicInteraction_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith only [h4', hg2_term, hlog_term, ha_term, hK4]

private theorem jensen_slice_aSet_fermionic {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    let U := fermionicInteraction g4 g2 β2 m a
    ∃ C₆ : ℝ, 0 ≤ C₆ ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ {x' : Fin N → ℝ},
      x' ∈ aSet β 2 U (minEnergy β 2 U).toReal 1 N →
      Real.exp (-C₆ * ((N : ℝ) + 1)) * eigenvalueWeight β 2 U N x' ≤
        ∫ x₀ in Set.Icc (0 : ℝ) 1, eigenvalueWeight β 2 U (N + 1) (Fin.cons x₀ x') := by
  intro U
  obtain ⟨C₄, _, hmom4⟩ := sum_pow_four_le_of_mem_aSet_fermionic hβ hg4 g2 hβ2 hm ha
  obtain ⟨K_U, hKU, hU_le⟩ := fermionicInteraction_le_of_mem_Icc hg4 g2 hβ2 hm ha
  let C₆ : ℝ := 2 * K_U + 2 * K_U * (1 + C₄) + 2 * β
  refine ⟨C₆, by positivity, fun {N} hN2 {x'} hx'A ↦ ?_⟩
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ₀ :=
    ⟨by simp only [μ₀, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hUc := continuous_fermionicInteraction g4 g2 β2 hm a
  have hU0_cont : Continuous fun x₀ : ℝ ↦ U ![x₀, x₀] :=
    hUc.comp (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_id)
  have hUk_cont : Continuous fun x₀ : ℝ ↦ 2 * ∑ k : Fin N, U ![x₀, x' k] :=
    continuous_const.mul (continuous_finsetSum _ fun k _ ↦ hUc.comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_id; exact continuous_const]))
  let Φ : ℝ → ℝ := fun x₀ ↦
    -U ![x₀, x₀] - 2 * ∑ k : Fin N, U ![x₀, x' k] + β * ∑ k : Fin N, Real.log |x₀ - x' k|
  have hΦ_int : Integrable Φ μ₀ :=
    ((hU0_cont.neg.sub hUk_cont).continuousOn.integrableOn_Icc).add
      ((integrable_finsetSum _ fun k _ ↦ integrableOn_log_abs_sub_Icc (x' k)).const_mul β)
  let W₁ : ℝ → ℝ := fun x₀ ↦
    Real.exp (-U ![x₀, x₀] - 2 * ∑ k : Fin N, U ![x₀, x' k]) * ∏ k : Fin N, |x₀ - x' k| ^ β
  have hW₁_cont : Continuous W₁ :=
    (Real.continuous_exp.comp (hU0_cont.neg.sub hUk_cont)).mul
      (continuous_finsetProd _ fun k _ ↦
        (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const fun _ ↦ Or.inr hβ.le)
  have hae_off : ∀ᵐ x₀ ∂μ₀, ∀ k : Fin N, x₀ ≠ x' k := by
    have hS : μ₀ (Finset.univ.image x' : Set ℝ) = 0 :=
      Set.Finite.measure_zero (Finset.finite_toSet _) μ₀
    filter_upwards [compl_mem_ae_iff.mpr hS] with x₀ hx₀ k hxk
    exact hx₀ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hxk.symm⟩))
  have hae_exp : (fun x₀ ↦ Real.exp (Φ x₀)) =ᵐ[μ₀] W₁ := by
    filter_upwards [hae_off] with x₀ hx₀
    dsimp [Φ, W₁]; rw [Real.exp_add]; congr 1
    rw [Finset.mul_sum, Real.exp_sum]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_def_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hx₀ k))), mul_comm]
  have hjensen : Real.exp (∫ x₀, Φ x₀ ∂μ₀) ≤ ∫ x₀, W₁ x₀ ∂μ₀ :=
    (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ trivial) hΦ_int
      (hW₁_cont.continuousOn.integrableOn_Icc.congr hae_exp.symm)).trans_eq
      (integral_congr_ae hae_exp)
  have hdiag_le : ∫ x₀ in Set.Icc (0 : ℝ) 1, U ![x₀, x₀] ≤ 2 * K_U := by
    have hpt : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, U ![x₀, x₀] ≤ 2 * K_U := fun x₀ hx₀ ↦ by
      have hx4 : x₀ ^ 4 ≤ 1 := pow_le_one₀ hx₀.1 hx₀.2
      exact (hU_le hx₀ x₀).trans (by nlinarith only [hx4, hKU])
    exact (setIntegral_mono_on hU0_cont.continuousOn.integrableOn_Icc
      (integrableOn_const (by simp)) measurableSet_Icc hpt).trans_eq (by simp)
  have hsum_U_le : ∫ x₀ in Set.Icc (0 : ℝ) 1, 2 * ∑ k : Fin N, U ![x₀, x' k] ≤
      2 * K_U * (1 + C₄) * (N : ℝ) := by
    have hpt : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
        2 * ∑ k : Fin N, U ![x₀, x' k] ≤ 2 * K_U * (1 + C₄) * (N : ℝ) := fun x₀ hx₀ ↦ by
      have hs1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hU_le hx₀ (x' k)
      have hs2 : ∑ k : Fin N, K_U * (1 + x' k ^ 4) = K_U * ((N : ℝ) + ∑ k : Fin N, x' k ^ 4) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one]
      linarith only [hs1, hs2, mul_le_mul_of_nonneg_left (hmom4 hN2 hx'A) hKU]
    exact (setIntegral_mono_on hUk_cont.continuousOn.integrableOn_Icc
      (integrableOn_const (by simp)) measurableSet_Icc hpt).trans_eq (by simp)
  have hlog_le : ∫ x₀ in Set.Icc (0 : ℝ) 1, -(β * ∑ k : Fin N, Real.log |x₀ - x' k|) ≤
      2 * β * (N : ℝ) := by
    have heq : (fun x₀ : ℝ ↦ -(β * ∑ k : Fin N, Real.log |x₀ - x' k|)) =
        fun x₀ ↦ β * ∑ k : Fin N, (-Real.log |x₀ - x' k|) := by
      ext x₀; rw [Finset.sum_neg_distrib]; ring
    rw [heq, integral_const_mul, integral_finsetSum Finset.univ
      (f := fun k x₀ ↦ -Real.log |x₀ - x' k|) fun k _ ↦ (integrableOn_log_abs_sub_Icc (x' k)).neg]
    have hsum : ∑ k : Fin N, ∫ x₀ in Set.Icc (0 : ℝ) 1, -Real.log |x₀ - x' k| ≤ 2 * (N : ℝ) :=
      (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
        integral_neg_log_abs_sub_Icc_le (x' k)).trans_eq
        (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm])
    exact (mul_le_mul_of_nonneg_left hsum hβ.le).trans_eq (by ring)
  have hint_neg : ∫ x₀, (-Φ x₀) ∂μ₀ =
      (∫ x₀ in Set.Icc (0 : ℝ) 1, U ![x₀, x₀]) +
      (∫ x₀ in Set.Icc (0 : ℝ) 1, 2 * ∑ k : Fin N, U ![x₀, x' k]) +
      (∫ x₀ in Set.Icc (0 : ℝ) 1, -(β * ∑ k : Fin N, Real.log |x₀ - x' k|)) := by
    have h1 : Integrable (fun x₀ : ℝ ↦ U ![x₀, x₀]) μ₀ :=
      hU0_cont.continuousOn.integrableOn_Icc
    have h2 : Integrable (fun x₀ : ℝ ↦ 2 * ∑ k : Fin N, U ![x₀, x' k]) μ₀ :=
      hUk_cont.continuousOn.integrableOn_Icc
    have h3 : Integrable (fun x₀ : ℝ ↦ -(β * ∑ k : Fin N, Real.log |x₀ - x' k|)) μ₀ :=
      ((integrable_finsetSum _ fun k _ ↦ integrableOn_log_abs_sub_Icc (x' k)).const_mul β).neg
    have hpt : ∀ x₀ : ℝ, -Φ x₀ =
        (U ![x₀, x₀] + 2 * ∑ k : Fin N, U ![x₀, x' k]) +
          -(β * ∑ k : Fin N, Real.log |x₀ - x' k|) := fun x₀ ↦ by
      dsimp [Φ]; ring
    have h12 : Integrable (fun x₀ : ℝ ↦ U ![x₀, x₀] + 2 * ∑ k : Fin N, U ![x₀, x' k]) μ₀ :=
      h1.add h2
    simp_rw [hpt]
    rw [integral_add h12 h3, integral_add h1 h2]
  have hΦ_lb : -C₆ * ((N : ℝ) + 1) ≤ ∫ x₀, Φ x₀ ∂μ₀ := by
    rw [← neg_le_neg_iff, ← integral_neg, hint_neg]
    have hm1 := mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α := ℝ) N] :
      (1 : ℝ) ≤ (N : ℝ) + 1) (by positivity : 0 ≤ 2 * K_U)
    have hm2 := mul_le_mul_of_nonneg_left (by linarith only [] : (N : ℝ) ≤ (N : ℝ) + 1)
      (by positivity : 0 ≤ 2 * K_U * (1 + C₄))
    have hm3 := mul_le_mul_of_nonneg_left (by linarith only [] : (N : ℝ) ≤ (N : ℝ) + 1)
      (by positivity : 0 ≤ 2 * β)
    dsimp [C₆]; linarith only [hdiag_le, hsum_U_le, hlog_le, hm1, hm2, hm3]
  have hmul := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hΦ_lb).trans hjensen)
    (eigenvalueWeight_nonneg β 2 U N x')
  rw [← integral_const_mul, mul_comm (eigenvalueWeight β 2 U N x')] at hmul
  refine hmul.trans_eq (integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_))
  dsimp only [W₁, U]
  rw [← mul_assoc, ← eigenvalueWeight_fermionic_cons hβ g4 g2 β2 m a N x₀ x']

private theorem lintegral_fin_succ_eq_lintegral_cons (N : ℕ) {G : (Fin (N + 1) → ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x : Fin (N + 1) → ℝ, G x ∂volume =
      ∫⁻ x' : Fin N → ℝ, ∫⁻ x₀ : ℝ, G (Fin.cons x₀ x') ∂volume ∂volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
  have h1 : ∫⁻ x, G x ∂(volume : Measure (Fin (N + 1) → ℝ)) =
      ∫⁻ p : ℝ × (Fin N → ℝ), (G ∘ e.symm) p
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin N → ℝ))) := by
    calc ∫⁻ x, G x ∂(volume : Measure (Fin (N + 1) → ℝ))
        = ∫⁻ x, (G ∘ e.symm) (e x)
            ∂(Measure.pi fun _ : Fin (N + 1) ↦ (volume : Measure ℝ)) := by
          simp_rw [Function.comp_apply, e.symm_apply_apply]; rfl
      _ = ∫⁻ p, (G ∘ e.symm) p
            ∂((volume : Measure ℝ).prod (volume : Measure (Fin N → ℝ))) :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ (volume : Measure ℝ)) 0
            ).lintegral_comp_emb e.measurableEmbedding (G ∘ e.symm)
  rw [h1, lintegral_prod_symm _ (hG.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun x' ↦ lintegral_congr fun x₀ ↦ ?_
  simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]

/-- Recursive partition-function lower bound `Z_{N+1} ≥ (1 / 2) * exp (-C₆ * (N + 1)) * Z_N` for
all sufficiently large `N`. -/
theorem eventually_eigenvaluePartition_succ_ge {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    let U := fermionicInteraction g4 g2 β2 m a
    ∃ C₆ : ℝ, 0 ≤ C₆ ∧ ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) * Real.exp (-C₆ * ((N : ℝ) + 1)) * (eigenvaluePartition β 2 U N).toReal ≤
        (eigenvaluePartition β 2 U (N + 1)).toReal := by
  intro U
  let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
  obtain ⟨C₆, hC₆, hjensen⟩ := jensen_slice_aSet_fermionic hβ hg4 g2 hβ2 hm ha
  refine ⟨C₆, hC₆, ?_⟩
  let E : ℝ := (minEnergy β 2 U).toReal
  filter_upwards [eventually_ge_atTop 2, (tendsto_eigenvalueMeasure_compl_aSet_zero h
    zero_lt_one).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN2 hcompl
  let A : Set (Fin N → ℝ) := aSet β 2 U E 1 N
  let pN : Measure (Fin N → ℝ) :=
    (eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
      (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))
  have hA_meas : MeasurableSet A := measurableSet_aSet h.continuous_U.measurable E 1 N
  have hpA_ge : 1 / 2 ≤ pN.real A := by
    have h2 := congrArg ENNReal.toReal (by simpa using measure_add_measure_compl hA_meas (μ := pN))
    rw [ENNReal.toReal_add (measure_ne_top pN A) (measure_ne_top pN Aᶜ), ENNReal.toReal_one] at h2
    simp only [Measure.real] at hcompl ⊢
    linarith only [h2, hcompl]
  have hslice_ge : ∀ x' ∈ A,
      ENNReal.ofReal (Real.exp (-C₆ * ((N : ℝ) + 1))) *
        ENNReal.ofReal (eigenvalueWeight β 2 U N x') ≤
      ∫⁻ x₀ : ℝ, ENNReal.ofReal (eigenvalueWeight β 2 U (N + 1) (Fin.cons x₀ x')) ∂volume := by
    intro x' hx'
    have hint_Icc : IntegrableOn (fun x₀ : ℝ ↦ eigenvalueWeight β 2 U (N + 1) (Fin.cons x₀ x'))
        (Set.Icc (0 : ℝ) 1) volume :=
      ((continuous_eigenvalueWeight hβ h.continuous_U (N + 1)).comp
        (continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i)
        ).continuousOn.integrableOn_Icc
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (ENNReal.ofReal_le_ofReal (hjensen hN2 hx')).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_Icc
      (Eventually.of_forall fun _ ↦ eigenvalueWeight_nonneg β 2 U (N + 1) _)]
    exact setLIntegral_le_lintegral (Set.Icc (0 : ℝ) 1) _
  have hZ_ge : ENNReal.ofReal (Real.exp (-C₆ * ((N : ℝ) + 1))) *
      ∫⁻ x' in A, ENNReal.ofReal (eigenvalueWeight β 2 U N x') ∂volume ≤
      eigenvaluePartition β 2 U (N + 1) := by
    rw [eigenvaluePartition_apply,
      lintegral_fin_succ_eq_lintegral_cons N
        (measurable_eigenvalueWeight h.continuous_U.measurable (N + 1)).ennreal_ofReal,
      ← lintegral_const_mul _
        ((measurable_eigenvalueWeight h.continuous_U.measurable N).ennreal_ofReal)]
    exact (setLIntegral_mono' hA_meas hslice_ge).trans (setLIntegral_le_lintegral A _)
  have hA_int : (∫⁻ x' in A, ENNReal.ofReal (eigenvalueWeight β 2 U N x') ∂volume).toReal =
      pN.real A * (eigenvaluePartition β 2 U N).toReal := by
    have hp : pN A = (eigenvaluePartition β 2 U N)⁻¹ *
        ∫⁻ x' in A, ENNReal.ofReal (eigenvalueWeight β 2 U N x') ∂volume := by
      simp only [pN, eigenvalueMeasure_toMeasure, smul_apply, smul_eq_mul,
        withDensity_apply _ hA_meas]
    have hmul := congrArg (eigenvaluePartition β 2 U N * ·) hp
    rw [← mul_assoc, ENNReal.mul_inv_cancel (eigenvaluePartition_ne_zero h N)
      (eigenvaluePartition_ne_top h N), one_mul] at hmul
    have hr := congrArg ENNReal.toReal hmul.symm
    rwa [ENNReal.toReal_mul, mul_comm] at hr
  have htoReal := ENNReal.toReal_mono (eigenvaluePartition_ne_top h (N + 1)) hZ_ge
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hA_int] at htoReal
  calc (1 / 2 : ℝ) * Real.exp (-C₆ * ((N : ℝ) + 1)) * (eigenvaluePartition β 2 U N).toReal
      ≤ pN.real A * Real.exp (-C₆ * ((N : ℝ) + 1)) * (eigenvaluePartition β 2 U N).toReal :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpA_ge (Real.exp_pos _).le) ENNReal.toReal_nonneg
    _ = Real.exp (-C₆ * ((N : ℝ) + 1)) * (pN.real A * (eigenvaluePartition β 2 U N).toReal) := by
        ring
    _ ≤ (eigenvaluePartition β 2 U (N + 1)).toReal := htoReal

end PartitionLowerBoundRatio

/-! ## Exponential Tail Decay and Coordinate Permutation Symmetry -/

section TailDecay

private theorem integrable_abs_pow_mul_exp_neg_quad {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ d * Real.exp (-(c * t ^ 2))) volume := by
  let K : ℝ := 1 + (2 / c) ^ d * (d.factorial : ℝ)
  refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul K).mono'
    ((continuous_abs.pow d).mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) d) (Real.exp_pos _).le)]
  have h1 : |t| ^ d ≤ 1 + (t ^ 2) ^ d := by
    rcases le_total |t| 1 with ht | ht
    · linarith only [pow_le_one₀ (abs_nonneg t) ht (n := d), pow_nonneg (sq_nonneg t) d]
    · have htp : |t| ^ d ≤ |t| ^ (2 * d) := pow_le_pow_right₀ ht (by omega)
      rw [pow_mul, sq_abs] at htp; linarith only [htp]
  have hfac : (t ^ 2) ^ d ≤ (2 / c) ^ d * (d.factorial : ℝ) * Real.exp ((c / 2) * t ^ 2) := by
    have hd_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hmul := mul_le_mul_of_nonneg_left
      (Real.pow_div_factorial_le_exp ((c / 2) * t ^ 2) (by positivity) d)
      (pow_nonneg (by positivity : 0 ≤ 2 / c) d)
    have hlhs : (2 / c) ^ d * (((c / 2) * t ^ 2) ^ d / (d.factorial : ℝ)) =
        (t ^ 2) ^ d / (d.factorial : ℝ) := by
      rw [mul_div_assoc', ← mul_pow, show (2 / c) * ((c / 2) * t ^ 2) = t ^ 2 by
        field_simp [hc.ne']]
    rw [hlhs, div_le_iff₀ hd_pos] at hmul; linarith only [hmul]
  have hpow_le : |t| ^ d ≤ K * Real.exp ((c / 2) * t ^ 2) := by
    dsimp [K]; nlinarith only [h1, hfac, Real.one_le_exp (by positivity : 0 ≤ (c / 2) * t ^ 2)]
  calc |t| ^ d * Real.exp (-(c * t ^ 2))
      ≤ K * Real.exp ((c / 2) * t ^ 2) * Real.exp (-(c * t ^ 2)) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = K * Real.exp (-(c / 2) * t ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem integrable_abs_pow_fermionic {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) (N d : ℕ)
    (i : Fin N) :
    let U := fermionicInteraction g4 g2 β2 m a
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Integrable (fun x : Fin N → ℝ ↦ |x i| ^ d)
      (eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
        (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)) := by
  intro U h
  obtain ⟨C_u, hC_u⟩ := fermionicInteractionAssumptions_u_eq hβ hg4 g2 hβ2 hm ha
  have hu_int : Integrable (fun t : ℝ ↦ |t| ^ d * Real.exp (-h.u t)) volume := by
    refine ((integrable_abs_pow_mul_exp_neg_quad (half_pos ha) d).const_mul
      (Real.exp (-C_u))).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [h]
    rw [hC_u t, show -((a / 2) * t ^ 2 + C_u) = -C_u + -((a / 2) * t ^ 2) by ring, Real.exp_add]
    ring
  let g : (Fin 1 → ℝ) → ℝ := fun y ↦ (N : ℝ) * |y 0| ^ d
  have hg_m : Measurable g :=
    measurable_const.mul ((continuous_abs.pow d).measurable.comp (measurable_pi_apply 0))
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ mul_nonneg (Nat.cast_nonneg N) (pow_nonneg (abs_nonneg _) d)
  have hg_le : ∀ y : Fin 1 → ℝ, g y ≤ (N : ℝ) * (1 + ∑ j : Fin 1, |y j| ^ d) := fun y ↦ by
    dsimp [g]; simp only [Fin.sum_univ_one]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  refine integrable_eigenvalueMeasure_of_le_symmAvg h hg_m hg_nn
    (coincidence_integrable_of_pow_bound h hu_int hg_m hg_nn hg_le) N
    ((continuous_abs.pow d).comp (continuous_apply i)).aestronglyMeasurable fun x ↦ ?_
  rw [abs_of_nonneg (pow_nonneg (abs_nonneg (x i)) d), symmAvg_one]
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hterm : (N : ℝ) * |x i| ^ d ≤ ∑ j : Fin N, g (fun _ ↦ x j) :=
    Finset.single_le_sum (fun j _ ↦ hg_nn (fun _ ↦ x j)) (Finset.mem_univ i)
  have hmul := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hN_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul

private theorem eigenvalueWeight_comp_perm (β : ℝ) {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (N : ℕ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    eigenvalueWeight β k U N (x ∘ σ) = eigenvalueWeight β k U N x := by
  rw [eigenvalueWeight_apply, eigenvalueWeight_apply, symmAvg_comp_perm]; congr 1
  refine Finset.prod_bij (fun p _ ↦ (σ p.1, σ p.2))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      σ.injective.ne (a₁ := p.1) (a₂ := p.2) (Finset.mem_filter.mp hp).2⟩)
    (fun a _ b _ h ↦ Prod.ext (σ.injective (congrArg Prod.fst h))
      (σ.injective (congrArg Prod.snd h)))
    (fun q hq ↦ ⟨(σ.symm q.1, σ.symm q.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        σ.symm.injective.ne (a₁ := q.1) (a₂ := q.2) (Finset.mem_filter.mp hq).2⟩,
      by ext <;> simp only [Equiv.apply_symm_apply]⟩)
    fun _ _ ↦ rfl

private theorem integral_coord_eq_zero_eigenvalueMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (N : ℕ) (i : Fin (N + 1)) (φ : ℝ → ℝ) :
    let pN1 : Measure (Fin (N + 1) → ℝ) :=
      (eigenvalueMeasure β k U (N + 1) (eigenvaluePartition_ne_zero h (N + 1))
        (eigenvaluePartition_ne_top h (N + 1)) : Measure (Fin (N + 1) → ℝ))
    ∫ x : Fin (N + 1) → ℝ, φ (x i) ∂pN1 = ∫ x : Fin (N + 1) → ℝ, φ (x 0) ∂pN1 := by
  intro pN1
  rw [integral_eigenvalueMeasure h.continuous_U.measurable (N + 1),
    integral_eigenvalueMeasure h.continuous_U.measurable (N + 1)]
  congr 1
  let σ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 i
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) ↦ ℝ) σ
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin (N + 1) ↦ ℝ) σ
  have he_apply : ∀ x : Fin (N + 1) → ℝ, e x = x ∘ σ := fun x ↦ by
    ext j
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Function.comp_apply]
    conv_lhs => rw [← Equiv.swap_apply_self 0 i j]
    exact Equiv.piCongrLeft_apply_apply (P := fun _ ↦ ℝ) σ x (σ j)
  have hcomp_eq : (fun x : Fin (N + 1) → ℝ ↦ eigenvalueWeight β k U (N + 1) (e x) * φ ((e x) i)) =
      fun x : Fin (N + 1) → ℝ ↦ eigenvalueWeight β k U (N + 1) x * φ (x 0) := by
    ext x; rw [he_apply x]; simp only [Function.comp_apply, σ, Equiv.swap_apply_right]
    rw [eigenvalueWeight_comp_perm β (N + 1) (Equiv.swap 0 i) x]
  rw [← hmp.integral_comp' (g := fun y ↦ eigenvalueWeight β k U (N + 1) y * φ (y i)), hcomp_eq]

private theorem tail_coord_integral_le {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) (d : ℕ)
    {C₀ C₆ M : ℝ} (hC₆ : 0 ≤ C₆) (hM1 : 1 ≤ M) (hM_sq : C₆ + C₀ + 1 ≤ (a / 4) * M ^ 2)
    (hw_ub : ∀ (N : ℕ) (x₀ : ℝ) (x' : Fin N → ℝ),
      eigenvalueWeight β 2 (fermionicInteraction g4 g2 β2 m a) (N + 1) (Fin.cons x₀ x') ≤
        eigenvalueWeight β 2 (fermionicInteraction g4 g2 β2 m a) N x' *
          Real.exp (-((2 * (N : ℝ) + 1) * ((a / 2) * x₀ ^ 2 - C₀))))
    {N : ℕ} (hZN : (1 / 2 : ℝ) * Real.exp (-C₆ * ((N : ℝ) + 1)) *
      (eigenvaluePartition β 2 (fermionicInteraction g4 g2 β2 m a) N).toReal ≤
        (eigenvaluePartition β 2 (fermionicInteraction g4 g2 β2 m a) (N + 1)).toReal) :
    let U := fermionicInteraction g4 g2 β2 m a
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    let I_d : ℝ := ∫ t : ℝ, |t| ^ d * Real.exp (-((a / 4) * t ^ 2))
    ∫ x : Fin (N + 1) → ℝ, |x 0| ^ d * (if M < |x 0| then (1 : ℝ) else 0)
      ∂(eigenvalueMeasure β 2 U (N + 1) (eigenvaluePartition_ne_zero h (N + 1))
        (eigenvaluePartition_ne_top h (N + 1)) : Measure (Fin (N + 1) → ℝ)) ≤
      2 * I_d * Real.exp (-(2 * (N : ℝ) + 1)) := by
  intro U h I_d
  let pN1 : Measure (Fin (N + 1) → ℝ) :=
    (eigenvalueMeasure β 2 U (N + 1) (eigenvaluePartition_ne_zero h (N + 1))
      (eigenvaluePartition_ne_top h (N + 1)) : Measure (Fin (N + 1) → ℝ))
  let tail : ℝ → ℝ := fun t ↦ |t| ^ d * (if M < |t| then (1 : ℝ) else 0)
  let E_N : ℝ := (2 * (N : ℝ) + 1) * (C₀ - (a / 4) * M ^ 2)
  have htail_nn : ∀ t : ℝ, 0 ≤ tail t := fun t ↦ by dsimp [tail]; split_ifs <;> positivity
  have htail_m : Measurable tail := (continuous_abs.pow d).measurable.mul
    (Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_const measurable_const)
  have hI_d_nn : 0 ≤ I_d := integral_nonneg fun _ ↦ by positivity
  have hI_d_int := integrable_abs_pow_mul_exp_neg_quad (by positivity : 0 < a / 4) d
  have h1d_m : Measurable (fun x₀ : ℝ ↦
      ENNReal.ofReal (|x₀| ^ d * Real.exp (-((a / 4) * x₀ ^ 2)))) :=
    ((continuous_abs.pow d).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)).neg)).measurable.ennreal_ofReal
  have h1d_lint : ∫⁻ x₀ : ℝ, ENNReal.ofReal (|x₀| ^ d * Real.exp (-((a / 4) * x₀ ^ 2))) ∂volume =
      ENNReal.ofReal I_d :=
    (ofReal_integral_eq_lintegral_ofReal hI_d_int (Eventually.of_forall fun _ ↦ by positivity)).symm
  have hpt_slice : ∀ (x' : Fin N → ℝ) (x₀ : ℝ),
      ENNReal.ofReal (eigenvalueWeight β 2 U (N + 1) (Fin.cons x₀ x') * tail x₀) ≤
        ENNReal.ofReal (eigenvalueWeight β 2 U N x') * (ENNReal.ofReal (Real.exp E_N) *
          ENNReal.ofReal (|x₀| ^ d * Real.exp (-((a / 4) * x₀ ^ 2)))) := fun x' x₀ ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (eigenvalueWeight_nonneg β 2 U N x')]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hw_ub N x₀ x')
      (htail_nn x₀)).trans ?_)
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (eigenvalueWeight_nonneg β 2 U N x')
    dsimp [tail]; split_ifs with hx₀
    · rw [mul_one, ← mul_assoc, mul_comm (Real.exp _) (|x₀| ^ d),
        mul_comm (Real.exp E_N) (|x₀| ^ d), mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg _) d)
      have hx₀_sq : M ^ 2 ≤ x₀ ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (by linarith only [hM1]) hx₀.le 2
      have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
      have hsub := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx₀_sq
        (by positivity : 0 ≤ a / 4)) (by linarith only [h2N1] : (0 : ℝ) ≤ 2 * (N : ℝ) + 1)
      have hdrop : (a / 4) * x₀ ^ 2 ≤ (2 * (N : ℝ) + 1) * ((a / 4) * x₀ ^ 2) :=
        le_mul_of_one_le_left (by positivity) h2N1
      dsimp [E_N]; linarith only [hsub, hdrop]
    · simp only [mul_zero]; positivity
  have hFm : Measurable (fun x : Fin (N + 1) → ℝ ↦ ENNReal.ofReal (tail (x 0))) :=
    (htail_m.comp (measurable_pi_apply 0)).ennreal_ofReal
  have hlint_ub :
      ∫⁻ x : Fin (N + 1) → ℝ, ENNReal.ofReal (tail (x 0)) ∂pN1 ≤
        (eigenvaluePartition β 2 U (N + 1))⁻¹ *
          (eigenvaluePartition β 2 U N * ENNReal.ofReal (Real.exp E_N * I_d)) := by
    rw [lintegral_eigenvalueMeasure h.continuous_U.measurable (N + 1)
      (eigenvaluePartition_ne_zero h (N + 1)) (eigenvaluePartition_ne_top h (N + 1)) hFm]
    have hcongr_in : (fun x : Fin (N + 1) → ℝ ↦
        ENNReal.ofReal (eigenvalueWeight β 2 U (N + 1) x) * ENNReal.ofReal (tail (x 0))) =
        fun x ↦ ENNReal.ofReal (eigenvalueWeight β 2 U (N + 1) x * tail (x 0)) := by
      ext x; rw [ENNReal.ofReal_mul (eigenvalueWeight_nonneg β 2 U (N + 1) x)]
    rw [hcongr_in,
      lintegral_fin_succ_eq_lintegral_cons N
        (G := fun x : Fin (N + 1) → ℝ ↦
          ENNReal.ofReal (eigenvalueWeight β 2 U (N + 1) x * tail (x 0)))
        ((measurable_eigenvalueWeight h.continuous_U.measurable (N + 1)).mul
          (htail_m.comp (measurable_pi_apply 0))).ennreal_ofReal]
    simp only [Fin.cons_zero]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc ∫⁻ x' : Fin N → ℝ, ∫⁻ x₀ : ℝ,
          ENNReal.ofReal (eigenvalueWeight β 2 U (N + 1) (Fin.cons x₀ x') * tail x₀) ∂volume ∂volume
        ≤ ∫⁻ x' : Fin N → ℝ, ENNReal.ofReal (eigenvalueWeight β 2 U N x') *
            ENNReal.ofReal (Real.exp E_N * I_d) ∂volume := by
          refine lintegral_mono fun x' ↦ ?_
          calc ∫⁻ x₀ : ℝ, ENNReal.ofReal (eigenvalueWeight β 2 U (N + 1) (Fin.cons x₀ x') * tail x₀)
                ∂volume
              ≤ ∫⁻ x₀ : ℝ, ENNReal.ofReal (eigenvalueWeight β 2 U N x') *
                  (ENNReal.ofReal (Real.exp E_N) *
                    ENNReal.ofReal (|x₀| ^ d * Real.exp (-((a / 4) * x₀ ^ 2)))) ∂volume :=
                lintegral_mono fun x₀ ↦ hpt_slice x' x₀
            _ = ENNReal.ofReal (eigenvalueWeight β 2 U N x') * ENNReal.ofReal (Real.exp E_N * I_d)
              := by
                have hm_prod : Measurable fun x₀ : ℝ ↦
                    ENNReal.ofReal (Real.exp E_N) *
                      ENNReal.ofReal (|x₀| ^ d * Real.exp (-((a / 4) * x₀ ^ 2))) :=
                  measurable_const.mul h1d_m
                rw [lintegral_const_mul _ hm_prod, lintegral_const_mul _ h1d_m,
                  h1d_lint, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ = eigenvaluePartition β 2 U N * ENNReal.ofReal (Real.exp E_N * I_d) := by
          rw [lintegral_mul_const _
              (measurable_eigenvalueWeight h.continuous_U.measurable N).ennreal_ofReal,
            ← eigenvaluePartition_apply]
  have htail_int : Integrable (fun x : Fin (N + 1) → ℝ ↦ tail (x 0)) pN1 :=
    (integrable_abs_pow_fermionic hβ hg4 g2 hβ2 hm ha (N + 1) d 0).mono'
      (htail_m.comp (measurable_pi_apply 0)).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (htail_nn (x 0))]; dsimp [tail]; split_ifs <;> simp)
  have hreal_ub :
      ∫ x : Fin (N + 1) → ℝ, tail (x 0) ∂pN1 ≤
        (eigenvaluePartition β 2 U (N + 1)).toReal⁻¹ *
          ((eigenvaluePartition β 2 U N).toReal * (Real.exp E_N * I_d)) := by
    have hint_eq := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x : Fin (N + 1) → ℝ ↦ htail_nn (x 0)) htail_int.aestronglyMeasurable
    rw [hint_eq]
    have hrhs_ne : (eigenvaluePartition β 2 U (N + 1))⁻¹ *
        (eigenvaluePartition β 2 U N * ENNReal.ofReal (Real.exp E_N * I_d)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (eigenvaluePartition_ne_zero h (N + 1)))
        (ENNReal.mul_ne_top (eigenvaluePartition_ne_top h N) ENNReal.ofReal_ne_top)
    refine (ENNReal.toReal_mono hrhs_ne hlint_ub).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hI_d_nn)]
  have hZ_inv : (eigenvaluePartition β 2 U (N + 1)).toReal⁻¹ *
      (eigenvaluePartition β 2 U N).toReal ≤ 2 * Real.exp (C₆ * ((N : ℝ) + 1)) := by
    rw [inv_mul_le_iff₀ (eigenvaluePartition_toReal_pos h (N + 1))]
    calc (eigenvaluePartition β 2 U N).toReal
        = (2 * Real.exp (C₆ * ((N : ℝ) + 1))) *
            ((1 / 2 : ℝ) * Real.exp (-C₆ * ((N : ℝ) +
              1)) * (eigenvaluePartition β 2 U N).toReal) := by
          rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
      _ ≤ (2 * Real.exp (C₆ * ((N : ℝ) + 1))) * (eigenvaluePartition β 2 U (N + 1)).toReal :=
          mul_le_mul_of_nonneg_left hZN (by positivity)
      _ = (eigenvaluePartition β 2 U (N + 1)).toReal * (2 * Real.exp (C₆ * ((N : ℝ) + 1))) :=
          mul_comm _ _
  have hexp_comb : Real.exp (C₆ * ((N : ℝ) + 1)) * Real.exp E_N ≤
      Real.exp (-(2 * (N : ℝ) + 1)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith only [Nat.cast_nonneg (α := ℝ) N] : (N : ℝ) + 1 ≤ 2 * (N : ℝ) + 1) hC₆
    have h3 := mul_le_mul_of_nonneg_left (by linarith only [hM_sq] : C₆ + (C₀ - (a / 4) * M ^ 2) ≤
      -1)
      (by linarith only [Nat.cast_nonneg (α := ℝ) N] : (0 : ℝ) ≤ 2 * (N : ℝ) + 1)
    dsimp [E_N]; linarith only [h1, h3]
  calc ∫ x : Fin (N + 1) → ℝ, tail (x 0) ∂pN1
      ≤ (eigenvaluePartition β 2 U (N + 1)).toReal⁻¹ * (eigenvaluePartition β 2 U N).toReal *
          (Real.exp E_N * I_d) := hreal_ub.trans_eq (by ring)
    _ ≤ (2 * Real.exp (C₆ * ((N : ℝ) + 1))) * (Real.exp E_N * I_d) :=
        mul_le_mul_of_nonneg_right hZ_inv (mul_nonneg (Real.exp_pos _).le hI_d_nn)
    _ = 2 * I_d * (Real.exp (C₆ * ((N : ℝ) + 1)) * Real.exp E_N) := by ring
    _ ≤ 2 * I_d * Real.exp (-(2 * (N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)

/-- Exponential tail decay of `|x 0| ^ d * 1_{|x 0| > M}` for sufficiently large `M` under
`eigenvalueMeasure`. -/
theorem tendsto_tail_coord_fermionic {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) (d : ℕ) :
    let U := fermionicInteraction g4 g2 β2 m a
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ {M : ℝ}, M₀ ≤ M →
      Tendsto (fun N : ℕ ↦
        ∫ x : Fin (N + 1) → ℝ, |x 0| ^ d * (if M < |x 0| then (1 : ℝ) else 0)
          ∂(eigenvalueMeasure β 2 U (N + 1) (eigenvaluePartition_ne_zero h (N + 1))
            (eigenvaluePartition_ne_top h (N + 1)) : Measure (Fin (N + 1) → ℝ)))
        atTop (𝓝 0) := by
  intro U h
  obtain ⟨C₀, _, hw_ub⟩ := eigenvalueWeight_succ_le_exp_mul hβ hg4 g2 hβ2 hm ha
  obtain ⟨C₆, hC₆, hZ_ratio⟩ := eventually_eigenvaluePartition_succ_ge hβ hg4 g2 hβ2 hm ha
  let M₀ : ℝ := max 1 (Real.sqrt (4 * (C₆ + C₀ + 1) / a))
  refine ⟨M₀, le_max_left _ _, fun {M} hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM_sq : C₆ + C₀ + 1 ≤ (a / 4) * M ^ 2 := by
    have h1 : Real.sqrt (4 * (C₆ + C₀ + 1) / a) ≤ M := (le_max_right _ _).trans hM
    have h2 : 4 * (C₆ + C₀ + 1) / a ≤ M ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2; rwa [Real.sq_sqrt (by positivity)] at this
    linarith only [(div_le_iff₀ ha).mp h2]
  let I_d : ℝ := ∫ t : ℝ, |t| ^ d * Real.exp (-((a / 4) * t ^ 2))
  have hdecay : Tendsto (fun N : ℕ ↦ 2 * I_d * Real.exp (-(2 * (N : ℝ) + 1))) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ -(2 * (N : ℝ) + 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds)
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := 2 * I_d)).mul (Real.tendsto_exp_atBot.comp ht)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdecay
  filter_upwards [hZ_ratio] with N hZN
  rw [sub_zero, Real.norm_of_nonneg (integral_nonneg fun x ↦ by split_ifs <;> positivity)]
  exact tail_coord_integral_le hβ hg4 g2 hβ2 hm ha d hC₆ hM1 hM_sq hw_ub hZN

/-- Averaged tail decay `⟨N⁻¹ ∑ i, |x i| ^ d * 1_{|x i| > M}⟩_{p_N} → 0` for large `M`. -/
theorem tendsto_tail_avg_fermionic {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) (d : ℕ) :
    let U := fermionicInteraction g4 g2 β2 m a
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ {M : ℝ}, M₀ ≤ M →
      Tendsto (fun N : ℕ ↦
        ∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ i : Fin N, |x i| ^ d * (if M < |x i| then (1 : ℝ) else 0))
          ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
            (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
        atTop (𝓝 0) := by
  intro U h
  obtain ⟨M₀, hM₀, htend0⟩ := tendsto_tail_coord_fermionic hβ hg4 g2 hβ2 hm ha d
  refine ⟨M₀, hM₀, fun {M} hM ↦ ?_⟩
  let tail : ℝ → ℝ := fun t ↦ |t| ^ d * (if M < |t| then (1 : ℝ) else 0)
  have htail_m : Measurable tail := (continuous_abs.pow d).measurable.mul
    (Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_const measurable_const)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (htend0 hM).congr fun N ↦ ?_
  let pN1 : Measure (Fin (N + 1) → ℝ) :=
    (eigenvalueMeasure β 2 U (N + 1) (eigenvaluePartition_ne_zero h (N + 1))
      (eigenvaluePartition_ne_top h (N + 1)) : Measure (Fin (N + 1) → ℝ))
  have hint : ∀ i : Fin (N + 1), Integrable (fun x : Fin (N + 1) → ℝ ↦ tail (x i)) pN1 :=
    fun i ↦ (integrable_abs_pow_fermionic hβ hg4 g2 hβ2 hm ha (N + 1) d i).mono'
      (htail_m.comp (measurable_pi_apply i)).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by dsimp [tail]; split_ifs <;> positivity)]
        dsimp [tail]; split_ifs <;> simp)
  have hsum_eq :
      ∫ x : Fin (N + 1) → ℝ, ((N + 1 : ℝ)⁻¹ * ∑ i : Fin (N + 1), tail (x i)) ∂pN1 =
        ∫ x : Fin (N + 1) → ℝ, tail (x 0) ∂pN1 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
    have hcoord : ∀ i : Fin (N + 1),
        ∫ x : Fin (N + 1) → ℝ, tail (x i) ∂pN1 = ∫ x : Fin (N + 1) → ℝ, tail (x 0) ∂pN1 :=
      fun i ↦ integral_coord_eq_zero_eigenvalueMeasure h N i tail
    simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ (by positivity : (N : ℝ) + 1 ≠ 0), one_mul]
  simpa only [tail, Nat.cast_add, Nat.cast_one] using hsum_eq.symm

end TailDecay

/-! ## Large-`N` Polynomial and Matrix Trace Product Factorization -/

section MainConvergence

private theorem abs_pow_sub_cutoff_le (M : ℝ) (hM : 0 ≤ M) (k : ℕ) (t : ℝ) :
    |t ^ k - (max (-M) (min M t)) ^ k| ≤
      2 * (|t| ^ k * (if M < |t| then (1 : ℝ) else 0)) := by
  let c : ℝ := max (-M) (min M t)
  have hc_abs : |c| ≤ M :=
    abs_le.mpr ⟨le_max_left (-M) _, max_le (by linarith only [hM]) (min_le_left M t)⟩
  by_cases hlt : M < |t|
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, mul_one]
    calc |t ^ k - c ^ k| ≤ |t ^ k| + |c ^ k| := abs_sub _ _
      _ = |t| ^ k + |c| ^ k := by rw [abs_pow, abs_pow]
      _ ≤ |t| ^ k + |t| ^ k := add_le_add_right
          (pow_le_pow_left₀ (abs_nonneg c) (hc_abs.trans hlt.le) k) _
      _ = 2 * |t| ^ k := by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, mul_zero, mul_zero]
    have hle := abs_le.mp (not_lt.mp hlt)
    rw [show max (-M) (min M t) =
      t by rw [min_eq_right hle.2, max_eq_right hle.1], sub_self, abs_zero]

private theorem abs_avg_le_const {N : ℕ} (hN : 1 ≤ N) {B : ℝ} (_hB : 0 ≤ B)
    (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ B) : |(N : ℝ)⁻¹ * ∑ i : Fin N, f i| ≤ B := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, f i|
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |f i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i) (by positivity)
    _ = B := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN0]

private theorem normalizedTraceProd_cutoff_diff_le {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a)
    (p q : ℕ) {M : ℝ} (hM_pos : 0 ≤ M) (N : ℕ) :
    let U := fermionicInteraction g4 g2 β2 m a
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    let pN : Measure (Fin N → ℝ) :=
      (eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
        (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))
    let fp : ℝ → ℝ := fun t ↦ (max (-M) (min M t)) ^ p
    let fq : ℝ → ℝ := fun t ↦ (max (-M) (min M t)) ^ q
    let δ : ℕ → ℝ → ℝ := fun d t ↦ |t| ^ d * (if M < |t| then (1 : ℝ) else 0)
    |(∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q))) ∂pN) -
        (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j))))
          ∂pN)| ≤
      2 * M ^ q * (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ i : Fin N, δ p (x i)) ∂pN) +
      2 * M ^ p * (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ j : Fin N, δ q (x j)) ∂pN) +
      2 * (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ i : Fin N, δ (2 * p) (x i)) ∂pN) +
      2 * (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ j : Fin N, δ (2 * q) (x j)) ∂pN) := by
  intro U h pN fp fq δ
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [CharP.cast_eq_zero, inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, integral_zero, sub_self,
      abs_zero, add_zero, le_refl]
  have hfp_bdd : ∀ t : ℝ, |fp t| ≤ M ^ p := fun t ↦ by
    dsimp [fp]; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith only [hM_pos]) (min_le_left _ _)⟩) p
  have hfq_bdd : ∀ t : ℝ, |fq t| ≤ M ^ q := fun t ↦ by
    dsimp [fq]; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith only [hM_pos]) (min_le_left _ _)⟩) q
  have hpow_int : ∀ d : ℕ, Integrable (fun x : Fin N → ℝ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, |x i| ^ d) pN :=
    fun d ↦ (integrable_finsetSum _ fun i _ ↦
      integrable_abs_pow_fermionic hβ hg4 g2 hβ2 hm ha N d i).const_mul _
  have hF_int : Integrable (fun x : Fin N → ℝ ↦
      (N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q))) pN := by
    refine ((hpow_int (2 * p)).add (hpow_int (2 * q))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, show (N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q)) =
        ((N : ℝ)⁻¹ * ∑ i : Fin N, x i ^ p) * ((N : ℝ)⁻¹ * ∑ j : Fin N, x j ^ q) by ring, abs_mul]
    have hu : |(N : ℝ)⁻¹ * ∑ i : Fin N, x i ^ p| ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |x i| ^ p := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ abs_pow (x i) p)) (by positivity)
    have hv : |(N : ℝ)⁻¹ * ∑ j : Fin N, x j ^ q| ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, |x j| ^ q := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ abs_pow (x j) q)) (by positivity)
    have hcs : ∀ k : ℕ, ((N : ℝ)⁻¹ * ∑ i : Fin N, |x i| ^ k) ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N, |x i| ^ (2 * k) := fun k ↦ by
      simpa only [← pow_mul, mul_comm] using sq_avg_le_avg_sq hN_pos (fun i : Fin N ↦ |x i| ^ k)
    have huv : ((N : ℝ)⁻¹ * ∑ i : Fin N, |x i| ^ p) * ((N : ℝ)⁻¹ * ∑ j : Fin N, |x j| ^ q) ≤
        ((N : ℝ)⁻¹ * ∑ i : Fin N, |x i| ^ p) ^ 2 + ((N : ℝ)⁻¹ * ∑ j : Fin N, |x j| ^ q) ^ 2 := by
      nlinarith only [sq_nonneg (((N : ℝ)⁻¹ * ∑ i : Fin N, |x i| ^ p) -
        ((N : ℝ)⁻¹ * ∑ j : Fin N, |x j| ^ q))]
    exact (mul_le_mul hu hv (abs_nonneg _) (by positivity)).trans
      (huv.trans (add_le_add (hcs p) (hcs q)))
  have hF'_int : Integrable (fun x : Fin N → ℝ ↦
      (N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j)))) pN := by
    have hfp_c : Continuous fp := (continuous_const.max (continuous_const.min continuous_id)).pow p
    have hfq_c : Continuous fq := (continuous_const.max (continuous_const.min continuous_id)).pow q
    have hmeas : Continuous fun x : Fin N → ℝ ↦
        (N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j))) :=
      continuous_const.mul ((continuous_finsetSum _ fun i _ ↦ hfp_c.comp (continuous_apply i)).mul
        (continuous_finsetSum _ fun j _ ↦ hfq_c.comp (continuous_apply j)))
    refine (integrable_const (M ^ p * M ^ q)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, show (N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j))) =
        ((N : ℝ)⁻¹ * ∑ i : Fin N, fp (x i)) * ((N : ℝ)⁻¹ * ∑ j : Fin N, fq (x j)) by ring, abs_mul]
    exact mul_le_mul
      (abs_avg_le_const hN_pos (pow_nonneg hM_pos p) (fun i ↦ fp (x i)) fun i ↦ hfp_bdd (x i))
      (abs_avg_le_const hN_pos (pow_nonneg hM_pos q) (fun j ↦ fq (x j)) fun j ↦ hfq_bdd (x j))
      (abs_nonneg _) (pow_nonneg hM_pos p)
  have hδm : ∀ d : ℕ, Measurable (δ d) := fun d ↦ (continuous_abs.pow d).measurable.mul
    (Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_const measurable_const)
  have hδ_int : ∀ d : ℕ, Integrable (fun x : Fin N → ℝ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, δ d (x i)) pN :=
    fun d ↦ (hpow_int d).mono' ((Finset.measurable_sum _ fun i _ ↦
      (hδm d).comp (measurable_pi_apply i)).const_mul _).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ ↦ by dsimp [δ]; split_ifs <;> positivity))]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ by dsimp [δ]; split_ifs <;> simp) (by positivity))
  let g₁ : (Fin N → ℝ) → ℝ := fun x ↦ 2 * M ^ q * ((N : ℝ)⁻¹ * ∑ i : Fin N, δ p (x i))
  let g₂ : (Fin N → ℝ) → ℝ := fun x ↦ 2 * M ^ p * ((N : ℝ)⁻¹ * ∑ j : Fin N, δ q (x j))
  let g₃ : (Fin N → ℝ) → ℝ := fun x ↦ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, δ (2 * p) (x i))
  let g₄ : (Fin N → ℝ) → ℝ := fun x ↦ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, δ (2 * q) (x j))
  have hg₁ : Integrable g₁ pN := (hδ_int p).const_mul _
  have hg₂ : Integrable g₂ pN := (hδ_int q).const_mul _
  have hg₃ : Integrable g₃ pN := (hδ_int (2 * p)).const_mul _
  have hg₄ : Integrable g₄ pN := (hδ_int (2 * q)).const_mul _
  have hpt : ∀ x : Fin N → ℝ,
      |((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q))) -
          ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j))))| ≤
        (g₁ + g₂ + g₃ + g₄) x := fun x ↦ by
    let A : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, x i ^ p
    let B : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, x j ^ q
    let A' : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, fp (x i)
    let B' : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, fq (x j)
    rw [show ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q))) -
        ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j)))) =
        (A - A') * B' + A' * (B - B') + (A - A') * (B - B') by dsimp [A, B, A', B']; ring]
    have hA' := abs_avg_le_const hN_pos (pow_nonneg hM_pos p)
      (fun i ↦ fp (x i)) fun i ↦ hfp_bdd (x i)
    have hB' := abs_avg_le_const hN_pos (pow_nonneg hM_pos q)
      (fun j ↦ fq (x j)) fun j ↦ hfq_bdd (x j)
    let up := (N : ℝ)⁻¹ * ∑ i : Fin N, δ p (x i)
    let uq := (N : ℝ)⁻¹ * ∑ j : Fin N, δ q (x j)
    have hAA' : |A - A'| ≤ 2 * up := by
      dsimp [A, A', up]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity),
        ← mul_assoc (2 : ℝ), mul_comm 2 (N : ℝ)⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ abs_pow_sub_cutoff_le M hM_pos p (x i)
    have hBB' : |B - B'| ≤ 2 * uq := by
      dsimp [B, B', uq]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity),
        ← mul_assoc (2 : ℝ), mul_comm 2 (N : ℝ)⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ abs_pow_sub_cutoff_le M hM_pos q (x j)
    have hup_sq : up ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, δ (2 * p) (x i) :=
      (sq_avg_le_avg_sq hN_pos (fun i ↦ δ p (x i))).trans_eq (congrArg _ (Finset.sum_congr rfl
        fun i _ ↦ by dsimp [δ]; split_ifs <;> simp [← pow_mul, mul_comm]))
    have huq_sq : uq ^ 2 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, δ (2 * q) (x j) :=
      (sq_avg_le_avg_sq hN_pos (fun j ↦ δ q (x j))).trans_eq (congrArg _ (Finset.sum_congr rfl
        fun j _ ↦ by dsimp [δ]; split_ifs <;> simp [← pow_mul, mul_comm]))
    have h1 : |(A - A') * B'| ≤ 2 * M ^ q * up := by
      rw [abs_mul]; exact (mul_le_mul hAA' hB' (abs_nonneg _) (by dsimp [up]; positivity)).trans_eq
        (by ring)
    have h2 : |A' * (B - B')| ≤ 2 * M ^ p * uq := by
      rw [abs_mul]; exact (mul_le_mul hA' hBB' (abs_nonneg _) (pow_nonneg hM_pos p)).trans_eq
        (by ring)
    have h3 : |(A - A') * (B - B')| ≤ 2 * up ^ 2 + 2 * uq ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hAA' hBB' (abs_nonneg _) (by positivity)).trans
        (by nlinarith only [sq_nonneg (up - uq)])
    have htri : |(A - A') * B' + A' * (B - B') + (A - A') * (B - B')| ≤
        |(A - A') * B'| + |A' * (B - B')| + |(A - A') * (B - B')| :=
      (abs_add_le ((A - A') * B' + A' * (B - B')) ((A - A') * (B - B'))).trans
        (add_le_add (abs_add_le ((A - A') * B') (A' * (B - B'))) (le_refl _))
    dsimp only [Pi.add_apply, g₁, g₂, g₃, g₄, up, uq]
    linarith only [htri, h1, h2, h3, hup_sq, huq_sq]
  calc |(∫ x, ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q))) ∂pN) -
          (∫ x, ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j)))) ∂pN)|
      = |∫ x, (((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q))) -
          ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j))))) ∂pN| := by
        rw [integral_sub hF_int hF'_int]
    _ ≤ ∫ x, |((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q))) -
          ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j))))| ∂pN := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x : Fin N → ℝ ↦
            ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q))) -
            ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j)))))
    _ ≤ ∫ x, (g₁ + g₂ + g₃ + g₄) x ∂pN :=
        integral_mono (hF_int.sub hF'_int).norm (((hg₁.add hg₂).add hg₃).add hg₄) hpt
    _ = 2 * M ^ q * (∫ x, ((N : ℝ)⁻¹ * ∑ i : Fin N, δ p (x i)) ∂pN) +
        2 * M ^ p * (∫ x, ((N : ℝ)⁻¹ * ∑ j : Fin N, δ q (x j)) ∂pN) +
        2 * (∫ x, ((N : ℝ)⁻¹ * ∑ i : Fin N, δ (2 * p) (x i)) ∂pN) +
        2 * (∫ x, ((N : ℝ)⁻¹ * ∑ j : Fin N, δ (2 * q) (x j)) ∂pN) := by
        change (∫ x, ((g₁ + g₂ + g₃) x + g₄ x) ∂pN) = _
        rw [integral_add ((hg₁.add hg₂).add hg₃) hg₄]
        change (∫ x, ((g₁ + g₂) x + g₃ x) ∂pN) + _ = _
        rw [integral_add (hg₁.add hg₂) hg₃]
        change (∫ x, (g₁ x + g₂ x) ∂pN) + _ + _ = _
        rw [integral_add hg₁ hg₂]; simp only [g₁, g₂, g₃, g₄, integral_const_mul]

/-- Large-`N` polynomial trace-product factorization (`main.tex:499`) for the fermionic quartic
`(0, 1)`-fuzzy model under `eigenvalueMeasure`:
`⟨N⁻² (∑ i, x_i^p) (∑ j, x_j^q)⟩_{p_N} → (∫ t^p dμ_E) (∫ t^q dμ_E)`. -/
theorem tendsto_normalizedTraceProd_pow_fermionic {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) (p q : ℕ) :
    let U := fermionicInteraction g4 g2 β2 m a
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q)))
        ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop
      (𝓝 ((∫ t : ℝ, t ^ p ∂(equilibriumMeasure h : Measure ℝ)) *
        (∫ t : ℝ, t ^ q ∂(equilibriumMeasure h : Measure ℝ)))) := by
  intro U h
  obtain ⟨R_E, _, hR_E⟩ := exists_compl_Icc_eq_zero_equilibriumMeasure h
  obtain ⟨M₁, hM₁, ht_p⟩ := tendsto_tail_avg_fermionic hβ hg4 g2 hβ2 hm ha p
  obtain ⟨M₂, _, ht_q⟩ := tendsto_tail_avg_fermionic hβ hg4 g2 hβ2 hm ha q
  obtain ⟨M₃, _, ht_2p⟩ := tendsto_tail_avg_fermionic hβ hg4 g2 hβ2 hm ha (2 * p)
  obtain ⟨M₄, _, ht_2q⟩ := tendsto_tail_avg_fermionic hβ hg4 g2 hβ2 hm ha (2 * q)
  let M : ℝ := max R_E (max (max M₁ M₂) (max M₃ M₄))
  have hM_RE : R_E ≤ M := le_max_left _ _
  have hM_1 : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM_2 : M₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM_3 : M₃ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM_4 : M₄ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM_pos : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans (hM₁.trans hM_1)
  let fp : ℝ → ℝ := fun t ↦ (max (-M) (min M t)) ^ p
  let fq : ℝ → ℝ := fun t ↦ (max (-M) (min M t)) ^ q
  have hfp_cont : Continuous fp := (continuous_const.max (continuous_const.min continuous_id)).pow p
  have hfq_cont : Continuous fq := (continuous_const.max (continuous_const.min continuous_id)).pow q
  have hfp_bdd : ∀ t : ℝ, |fp t| ≤ M ^ p := fun t ↦ by
    dsimp [fp]; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith only [hM_pos]) (min_le_left _ _)⟩) p
  have hfq_bdd : ∀ t : ℝ, |fq t| ≤ M ^ q := fun t ↦ by
    dsimp [fq]; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith only [hM_pos]) (min_le_left _ _)⟩) q
  have h_cut := tendsto_normalizedTraceProd h hfp_cont ⟨M ^ p, hfp_bdd⟩ hfq_cont ⟨M ^ q, hfq_bdd⟩
  have h_ae_M : (equilibriumMeasure h : Measure ℝ) (Set.Icc (-M) M)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (Set.Icc_subset_Icc (neg_le_neg hM_RE) hM_RE)) hR_E
  have h_eq_p : ∫ t : ℝ, fp t ∂(equilibriumMeasure h : Measure ℝ) =
      ∫ t : ℝ, t ^ p ∂(equilibriumMeasure h : Measure ℝ) :=
    integral_congr_ae ((ae_iff.mpr h_ae_M).mono fun t ht ↦ by
      dsimp [fp]; rw [min_eq_right ht.2, max_eq_right ht.1])
  have h_eq_q : ∫ t : ℝ, fq t ∂(equilibriumMeasure h : Measure ℝ) =
      ∫ t : ℝ, t ^ q ∂(equilibriumMeasure h : Measure ℝ) :=
    integral_congr_ae ((ae_iff.mpr h_ae_M).mono fun t ht ↦ by
      dsimp [fq]; rw [min_eq_right ht.2, max_eq_right ht.1])
  rw [h_eq_p, h_eq_q] at h_cut
  let δ : ℕ → ℝ → ℝ := fun d t ↦ |t| ^ d * (if M < |t| then (1 : ℝ) else 0)
  have hrhs_tend :
      Tendsto (fun N : ℕ ↦
        2 * M ^ q * (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ i : Fin N, δ p (x i))
          ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
            (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))) +
        2 * M ^ p * (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ j : Fin N, δ q (x j))
          ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
            (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))) +
        2 * (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ i : Fin N, δ (2 * p) (x i))
          ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
            (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))) +
        2 * (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ j : Fin N, δ (2 * q) (x j))
          ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
            (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))))
        atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 2 * M ^ q * 0 + 2 * M ^ p * 0 + 2 * 0 + 2 * 0 by ring]
    exact (((tendsto_const_nhds.mul (ht_p hM_1)).add (tendsto_const_nhds.mul (ht_q hM_2))).add
      (tendsto_const_nhds.mul (ht_2p hM_3))).add (tendsto_const_nhds.mul (ht_2q hM_4))
  have h_err_tendsto :
      Tendsto (fun N : ℕ ↦
        (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, x i ^ p) * (∑ j : Fin N, x j ^ q)))
          ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
            (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))) -
        (∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, fp (x i)) * (∑ j : Fin N, fq (x j))))
          ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
            (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))))
        atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun N ↦ by
        simpa only [sub_zero, Real.norm_eq_abs] using
          normalizedTraceProd_cutoff_diff_le hβ hg4 g2 hβ2 hm ha p q hM_pos N)
      hrhs_tend
  have hsum := h_err_tendsto.add h_cut
  rw [zero_add] at hsum
  exact hsum.congr fun N ↦ by ring

/-- Large-`N` single-trace polynomial moment convergence `⟨N⁻¹ ∑ i, x_i^p⟩_{p_N} → ∫ t^p dμ_E`
for the fermionic quartic `(0, 1)`-fuzzy model. -/
theorem tendsto_normalizedTrace_pow_fermionic {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) (p : ℕ) :
    let U := fermionicInteraction g4 g2 β2 m a
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ i : Fin N, x i ^ p)
        ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop (𝓝 (∫ t : ℝ, t ^ p ∂(equilibriumMeasure h : Measure ℝ))) := by
  intro U h
  have h0 := tendsto_normalizedTraceProd_pow_fermionic hβ hg4 g2 hβ2 hm ha p 0
  dsimp only at h0
  have hlim : (∫ t : ℝ, t ^ p ∂(equilibriumMeasure h : Measure ℝ)) *
      (∫ t : ℝ, t ^ 0 ∂(equilibriumMeasure h : Measure ℝ)) =
      ∫ t : ℝ, t ^ p ∂(equilibriumMeasure h : Measure ℝ) := by
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [hlim] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [pow_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, sq]
  field_simp [hN0]

/-- Hermitian-matrix trace-product factorization for any selection `H N x` whose eigenvalue
multiset coincides with `x : Fin N → ℝ`. -/
theorem tendsto_normalizedMatrixTraceProd_of_eigenvalues {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) (p q : ℕ)
    (H : ∀ N : ℕ, (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ (N : ℕ) (x : Fin N → ℝ), (H N x).IsHermitian)
    (heig : ∀ (N : ℕ) (x : Fin N → ℝ),
      Multiset.map (hH N x).eigenvalues Finset.univ.val = Multiset.map x Finset.univ.val) :
    let U := fermionicInteraction g4 g2 β2 m a
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ ^ 2 * ((H N x ^ p).trace.re * (H N x ^ q).trace.re))
        ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop
      (𝓝 ((∫ t : ℝ, t ^ p ∂(equilibriumMeasure h : Measure ℝ)) *
        (∫ t : ℝ, t ^ q ∂(equilibriumMeasure h : Measure ℝ)))) := by
  intro U h
  refine (tendsto_normalizedTraceProd_pow_fermionic hβ hg4 g2 hβ2 hm ha p q).congr fun N ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hsum_k : ∀ k : ℕ, ∑ i : Fin N, (hH N x).eigenvalues i ^ k = ∑ i : Fin N, x i ^ k :=
    fun k ↦ by
      have hmap := congrArg (fun ms : Multiset ℝ ↦ (Multiset.map (· ^ k) ms).sum) (heig N x)
      simpa only [Function.comp_def, Finset.sum_eq_multiset_sum, Multiset.map_map] using hmap
  dsimp only
  rw [(normalizedTraceProd_eq_tracialObservable (hH N x) p q).2, symmAvg_two_eq_double_sum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [inv_pow, ← Finset.sum_mul_sum, hsum_k p, hsum_k q]

/-- Permutation-equivariant variant of `tendsto_normalizedMatrixTraceProd_of_eigenvalues` for
Hermitian matrix selections with `(hH N x).eigenvalues = x ∘ σ`. -/
theorem tendsto_normalizedMatrixTraceProd_of_perm_eigenvalues {β g4 : ℝ} (hβ : 0 < β)
    (hg4 : 0 < g4) (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a)
    (p q : ℕ) (H : ∀ N : ℕ, (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ (N : ℕ) (x : Fin N → ℝ), (H N x).IsHermitian)
    (heig : ∀ (N : ℕ) (x : Fin N → ℝ), ∃ σ : Equiv.Perm (Fin N), (hH N x).eigenvalues = x ∘ σ) :
    let U := fermionicInteraction g4 g2 β2 m a
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ ^ 2 * ((H N x ^ p).trace.re * (H N x ^ q).trace.re))
        ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop
      (𝓝 ((∫ t : ℝ, t ^ p ∂(equilibriumMeasure h : Measure ℝ)) *
        (∫ t : ℝ, t ^ q ∂(equilibriumMeasure h : Measure ℝ)))) := by
  refine tendsto_normalizedMatrixTraceProd_of_eigenvalues hβ hg4 g2 hβ2 hm ha p q H hH ?_
  intro N x
  obtain ⟨σ, hσ⟩ := heig N x
  rw [hσ, ← Multiset.map_map]
  congr 1
  simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
    congrArg Finset.val (Finset.map_univ_equiv σ)

/-- Concrete diagonal Hermitian matrix corollary of
`tendsto_normalizedMatrixTraceProd_of_eigenvalues`
at `H N x = Matrix.diagonal (RCLike.ofReal ∘ x)`. -/
theorem tendsto_normalizedMatrixTraceProd_diagonal_fermionic {β g4 : ℝ} (hβ : 0 < β)
    (hg4 : 0 < g4) (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a)
    (p q : ℕ) :
    let U := fermionicInteraction g4 g2 β2 m a
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ,
        ((N : ℝ)⁻¹ ^ 2 *
          (((Matrix.diagonal (RCLike.ofReal ∘ x : Fin N → ℂ) ^ p).trace.re) *
            ((Matrix.diagonal (RCLike.ofReal ∘ x : Fin N → ℂ) ^ q).trace.re)))
        ∂(eigenvalueMeasure β 2 U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop
      (𝓝 ((∫ t : ℝ, t ^ p ∂(equilibriumMeasure h : Measure ℝ)) *
        (∫ t : ℝ, t ^ q ∂(equilibriumMeasure h : Measure ℝ)))) := by
  let H : ∀ N : ℕ, (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun _ x ↦ Matrix.diagonal (RCLike.ofReal ∘ x)
  have hH : ∀ (N : ℕ) (x : Fin N → ℝ), (H N x).IsHermitian := fun N x ↦
    Matrix.isHermitian_diagonal_iff.mpr fun i ↦ by
      change starRingEnd ℂ ((x i : ℝ) : ℂ) = ((x i : ℝ) : ℂ)
      exact Complex.conj_ofReal (x i)
  refine tendsto_normalizedMatrixTraceProd_of_eigenvalues hβ hg4 g2 hβ2 hm ha p q H hH ?_
  intro N x
  have hcp : (H N x).charpoly = ∏ k : Fin N, (Polynomial.X - Polynomial.C (x k : ℂ)) := by
    dsimp [H]; rw [Matrix.charpoly_diagonal]; rfl
  have hroots := (hH N x).roots_charpoly_eq_eigenvalues
  rw [hcp] at hroots
  have hprod_eq : (∏ k : Fin N, (Polynomial.X - Polynomial.C (x k : ℂ))) =
      ((Finset.univ.val.map fun k ↦ (x k : ℂ)).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]
    exact Finset.prod_eq_multiset_prod Finset.univ
      (fun k : Fin N ↦ Polynomial.X - Polynomial.C (x k : ℂ))
  rw [hprod_eq, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  have hmap_eq : Multiset.map Complex.ofReal (Finset.univ.val.map x) =
      Multiset.map Complex.ofReal (Finset.univ.val.map (hH N x).eigenvalues) := by
    rw [Multiset.map_map, Multiset.map_map]; exact hroots
  exact ((Multiset.map_eq_map Complex.ofReal_injective).mp hmap_eq).symm

end MainConvergence

end Papers.arxiv_2405_05056
