module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Frauke Liers, "Quantum
   Subroutines in Branch-Price-and-Cut for Vehicle Routing", arXiv:2412.15665,
   https://arxiv.org/abs/2412.15665, DOI: https://doi.org/10.1109/TQE.2026.3688001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15665.BranchPriceCut
public import Papers.arxiv_2412_15665.Cvrp
public import Papers.arxiv_2412_15665.Qubo

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QUBO Model for Fractional and Rounded Capacity Cut Separation

This module formalizes the separation QUBO model, its dimension/sparsity bounds, Lemma 4.2, and
its exactness corollary from Section 4 (`sec:qvrp_qubos`, `main.tex:727-784`) of Friedrich Wagner
and Frauke Liers, *Quantum Subroutines in Branch-Price-and-Cut for Vehicle Routing*
(`arXiv:2412.15665`).

## Main definitions

* `fccSepObjective`: objective `∑_{r : r ∩ S ≠ ∅} y*_r - D(S) / K` of the fractional capacity cut
  separation problem (`eq:fcc_sep`).
* `rccC1`, `rccC2`, and `rccCost`: linear objective, quadratic feasibility penalty, and total cost
  of the separation QUBO model `C^RCC(x, w) = C^RCC_1(x, w) + P · C^RCC_2(x, w)` (`eq:rcc_qubo`).
* `rccQuboMatrix` and `rccPackVars`: explicit upper-triangular QUBO matrix of dimension
  `n + |R⁺|` realizing `rccCost`.

## Main results

* `quboEval_rccQuboMatrix`: exact equality `quboEval (rccQuboMatrix …) (rccPackVars …) = rccCost`.
* `rcc_numVars_le`, `rcc_numQuad_le`, and `rcc_density_le_one`: `#Var ≤ 2n` (`eq:nvar_rcc`),
  `#Quad ≤ n²` (`eq:nquad_rcc`), and `ρ(C^RCC) ≤ 1` (`eq:dens_rcc`) whenever `|R⁺| ≤ n`, together
  with `rcc_basic_optimal_bounds` linking to a basic optimal MP solution.
* `rcc_infeasible_not_optimal`: **Lemma 4.2** (`main.tex:770-780`): if `y*_r ≤ 1` for all
  `r ∈ R⁺`, `P > 1`, and `C^RCC_2(x, w) > 0`, then there exists `(x', w')` with strictly smaller
  cost `C^RCC(x', w') < C^RCC(x, w)`.
* `rcc_qubo_optimal_encodes_fcc_sep`: exactness corollary (`main.tex:781`): if `0 < y*_r ≤ 1` on
  `R⁺` and `P > 1`, every global minimizer of `C^RCC` is feasible and encodes an optimal solution
  `S* ⊆ V` to the FCC separation problem (`eq:fcc_sep`).
* `rcc_separation_witness`: concrete non-degenerate 3-customer fractional LP witness verifying
  joint satisfiability of Lemma 4.2 and a genuinely violated rounded capacity cut.
-/

public section

namespace Papers.arxiv_2412_15665

/-! ### FCC separation objective and RCC separation QUBO model (`eq:fcc_sep`, `eq:rcc_qubo`) -/

/-- Objective of the fractional capacity cut separation problem (`eq:fcc_sep`, `main.tex:730-732`)
restricted to the positive-support route set `Rpos = {r ∈ R | y*_r > 0}`. -/
noncomputable def fccSepObjective {n : ℕ} (inst : CvrpInstance n) (Rpos : Finset (Route n))
    (y : Route n → ℝ) (S : Finset (Fin n)) : ℝ := by
  classical
  exact (∑ r ∈ Rpos.filter (fun r ↦ ∃ i ∈ S, i ∈ r), y r) -
    inst.subsetDemand S / inst.capacity

/-- Linear cost term `C^RCC_1(x, w)` of the separation QUBO model (`eq:qubo_rcc_cost`,
`main.tex:744`). -/
noncomputable def rccC1 {n : ℕ} (inst : CvrpInstance n) (Rpos : Finset (Route n))
    (y : Route n → ℝ) (x : Fin n → Bool) (w : {r // r ∈ Rpos} → Bool) : ℝ :=
  (∑ r : {r // r ∈ Rpos}, y r.1 * bitVal (w r)) -
    (1 / inst.capacity) * ∑ i : Fin n, inst.demand i * bitVal (x i)

/-- Quadratic feasibility penalty term `C^RCC_2(x, w)` of the separation QUBO model
(`eq:qubo_rcc_feas`, `main.tex:745`). -/
def rccC2 {n : ℕ} (Rpos : Finset (Route n))
    (x : Fin n → Bool) (w : {r // r ∈ Rpos} → Bool) : ℝ := by
  classical
  exact ∑ r : {r // r ∈ Rpos}, ∑ i ∈ r.1.toFinset, (bitVal (x i) - bitVal (w r) * bitVal (x i))

/-- Full penalized QUBO cost `C^RCC(x, w) = C^RCC_1(x, w) + P · C^RCC_2(x, w)` (`eq:rcc_qubo`,
`main.tex:743`). -/
noncomputable def rccCost {n : ℕ} (inst : CvrpInstance n) (Rpos : Finset (Route n))
    (y : Route n → ℝ) (P : ℝ) (x : Fin n → Bool) (w : {r // r ∈ Rpos} → Bool) : ℝ :=
  rccC1 inst Rpos y x w + P * rccC2 Rpos x w

theorem rccC2_term_nonneg (a b : Bool) : 0 ≤ bitVal a - bitVal b * bitVal a := by
  cases a <;> cases b <;> norm_num

theorem rccC2_nonneg {n : ℕ} (Rpos : Finset (Route n))
    (x : Fin n → Bool) (w : {r // r ∈ Rpos} → Bool) :
    0 ≤ rccC2 Rpos x w := by
  classical
  unfold rccC2
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ rccC2_term_nonneg (x i) (w r)

/-- Feasibility characterization for `C^RCC_2(x, w) = 0` (`main.tex:749-750`): whenever customer
`i` is selected (`x_i = true`) and `i ∈ r`, the route indicator `w_r` must be `true`. -/
theorem rccC2_eq_zero_iff {n : ℕ} (Rpos : Finset (Route n))
    (x : Fin n → Bool) (w : {r // r ∈ Rpos} → Bool) :
    rccC2 Rpos x w = 0 ↔
      ∀ r : {r // r ∈ Rpos}, ∀ i ∈ r.1, x i = true → w r = true := by
  classical
  unfold rccC2
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦
    Finset.sum_nonneg fun i _ ↦ rccC2_term_nonneg (x i) (w r))]
  constructor
  · intro h r i hir hxi
    have hr := h r (Finset.mem_univ r)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ rccC2_term_nonneg (x j) (w r))] at hr
    have hi := hr i (List.mem_toFinset.mpr hir)
    cases hwr : w r
    · simp [hxi, hwr] at hi
    · rfl
  · intro h r _
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    cases hxi : x i
    · simp
    · have hwr := h r i (List.mem_toFinset.mp hi) hxi
      simp [hwr]

/-! ### Explicit upper-triangular QUBO matrix, dimension, and sparsity (`eq:nvar_rcc`) -/

/-- Pack binary separation variables `(x, w)` into a single vector of length `n + Rpos.card`. -/
def rccPackVars {n : ℕ} (Rpos : Finset (Route n)) (e : Fin Rpos.card ≃ {r // r ∈ Rpos})
    (x : Fin n → Bool) (w : {r // r ∈ Rpos} → Bool) : Fin (n + Rpos.card) → Bool :=
  Fin.addCases x (fun j ↦ w (e j))

/-- Explicit upper-triangular QUBO matrix of size `(n + |R⁺|) × (n + |R⁺|)` implementing
`C^RCC(x, w)` (`eq:rcc_qubo`). -/
noncomputable def rccQuboMatrix {n : ℕ} (inst : CvrpInstance n) (Rpos : Finset (Route n))
    (y : Route n → ℝ) (P : ℝ) (e : Fin Rpos.card ≃ {r // r ∈ Rpos}) :
    Matrix (Fin (n + Rpos.card)) (Fin (n + Rpos.card)) ℝ := by
  classical
  exact Matrix.of fun a b ↦
    if ha : a.val < n then
      if hb : b.val < n then
        if a = b then
          -(inst.demand ⟨a.val, ha⟩ / inst.capacity) +
            P * ((Rpos.filter fun r ↦ ⟨a.val, ha⟩ ∈ r).card : ℝ)
        else 0
      else
        if ⟨a.val, ha⟩ ∈ (e ⟨b.val - n, by omega⟩).1 then -P else 0
    else
      if a = b then y (e ⟨a.val - n, by omega⟩).1 else 0

theorem rccQuboMatrix_isUpperTriangular {n : ℕ} (inst : CvrpInstance n)
    (Rpos : Finset (Route n)) (y : Route n → ℝ) (P : ℝ)
    (e : Fin Rpos.card ≃ {r // r ∈ Rpos}) :
    IsUpperTriangular (rccQuboMatrix inst Rpos y P e) := by
  classical
  rw [isUpperTriangular_iff]
  intro a b hba
  have hne : a ≠ b := ne_of_gt hba
  unfold rccQuboMatrix
  simp only [Matrix.of_apply, hne, ite_false]
  split_ifs with ha hb
  · rfl
  · omega
  · rfl
  · rfl

/-- Exact correspondence between the upper-triangular QUBO matrix evaluation and `rccCost`
(`eq:rcc_qubo`). -/
theorem quboEval_rccQuboMatrix {n : ℕ} (inst : CvrpInstance n) (Rpos : Finset (Route n))
    (y : Route n → ℝ) (P : ℝ) (e : Fin Rpos.card ≃ {r // r ∈ Rpos})
    (x : Fin n → Bool) (w : {r // r ∈ Rpos} → Bool) :
    quboEval (rccQuboMatrix inst Rpos y P e) (rccPackVars Rpos e x w) =
      rccCost inst Rpos y P x w := by
  classical
  rw [quboEval_eq_sum]
  rw [Fin.sum_univ_add]
  have htop :
      ∑ i : Fin n, ∑ b : Fin (n + Rpos.card),
        rccQuboMatrix inst Rpos y P e (Fin.castAdd Rpos.card i) b *
          bitVal (rccPackVars Rpos e x w (Fin.castAdd Rpos.card i)) *
          bitVal (rccPackVars Rpos e x w b) =
      -(1 / inst.capacity) * (∑ i : Fin n, inst.demand i * bitVal (x i)) +
        P * ∑ i : Fin n, ((Rpos.filter fun r ↦ i ∈ r).card : ℝ) * bitVal (x i) -
        P * ∑ i : Fin n, ∑ j : Fin Rpos.card,
          (if i ∈ (e j).1 then bitVal (x i) * bitVal (w (e j)) else 0) := by
    have hinner : ∀ i : Fin n,
        ∑ b : Fin (n + Rpos.card),
          rccQuboMatrix inst Rpos y P e (Fin.castAdd Rpos.card i) b *
            bitVal (rccPackVars Rpos e x w (Fin.castAdd Rpos.card i)) *
            bitVal (rccPackVars Rpos e x w b) =
        (-(inst.demand i / inst.capacity) +
          P * ((Rpos.filter fun r ↦ i ∈ r).card : ℝ)) * bitVal (x i) -
          P * ∑ j : Fin Rpos.card,
            (if i ∈ (e j).1 then bitVal (x i) * bitVal (w (e j)) else 0) := by
      intro i
      rw [Fin.sum_univ_add]
      have hleft :
          ∑ k : Fin n,
            rccQuboMatrix inst Rpos y P e (Fin.castAdd Rpos.card i) (Fin.castAdd Rpos.card k) *
              bitVal (rccPackVars Rpos e x w (Fin.castAdd Rpos.card i)) *
              bitVal (rccPackVars Rpos e x w (Fin.castAdd Rpos.card k)) =
          (-(inst.demand i / inst.capacity) +
            P * ((Rpos.filter fun r ↦ i ∈ r).card : ℝ)) * bitVal (x i) := by
        rw [Finset.sum_eq_single i]
        · simp only [rccQuboMatrix, Matrix.of_apply, Fin.val_castAdd, i.isLt, dite_true,
            ite_true, rccPackVars, Fin.addCases_left, Fin.eta]
          rw [mul_assoc, bitVal_mul_self]
        · intro k _ hki
          have hne : Fin.castAdd Rpos.card i ≠ Fin.castAdd Rpos.card k := fun h ↦
            hki (Fin.castAdd_injective n Rpos.card h).symm
          simp [rccQuboMatrix, i.isLt, k.isLt, hne]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hright :
          ∑ j : Fin Rpos.card,
            rccQuboMatrix inst Rpos y P e (Fin.castAdd Rpos.card i) (Fin.natAdd n j) *
              bitVal (rccPackVars Rpos e x w (Fin.castAdd Rpos.card i)) *
              bitVal (rccPackVars Rpos e x w (Fin.natAdd n j)) =
          -(P * ∑ j : Fin Rpos.card,
              (if i ∈ (e j).1 then bitVal (x i) * bitVal (w (e j)) else 0)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnotlt : ¬ (Fin.natAdd n j).val < n := by simp
        have hsub : (Fin.natAdd n j).val - n = j.val := by simp
        simp only [rccQuboMatrix, Matrix.of_apply, Fin.val_castAdd, i.isLt, dite_true, hnotlt,
          dite_false, rccPackVars, Fin.addCases_left, Fin.addCases_right]
        have hidx : (⟨(Fin.natAdd n j).val - n, by omega⟩ : Fin Rpos.card) = j := by
          ext; exact hsub
        rw [hidx]
        split_ifs <;> ring
      rw [hleft, hright, sub_eq_add_neg]
    simp_rw [hinner, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  have hbot :
      ∑ j : Fin Rpos.card, ∑ b : Fin (n + Rpos.card),
        rccQuboMatrix inst Rpos y P e (Fin.natAdd n j) b *
          bitVal (rccPackVars Rpos e x w (Fin.natAdd n j)) *
          bitVal (rccPackVars Rpos e x w b) =
      ∑ r : {r // r ∈ Rpos}, y r.1 * bitVal (w r) := by
    have hinner : ∀ j : Fin Rpos.card,
        ∑ b : Fin (n + Rpos.card),
          rccQuboMatrix inst Rpos y P e (Fin.natAdd n j) b *
            bitVal (rccPackVars Rpos e x w (Fin.natAdd n j)) *
            bitVal (rccPackVars Rpos e x w b) =
        y (e j).1 * bitVal (w (e j)) := by
      intro j
      rw [Finset.sum_eq_single (Fin.natAdd n j)]
      · have hnotlt : ¬ (Fin.natAdd n j).val < n := by simp
        have hidx : (⟨(Fin.natAdd n j).val - n, by omega⟩ : Fin Rpos.card) = j := by
          ext; simp
        simp only [rccQuboMatrix, Matrix.of_apply, hnotlt, dite_false, ite_true, hidx,
          rccPackVars, Fin.addCases_right]
        rw [mul_assoc, bitVal_mul_self]
      · intro b _ hne
        simp [rccQuboMatrix, Ne.symm hne]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    simp_rw [hinner]
    exact Equiv.sum_comp e (fun r : {r // r ∈ Rpos} ↦ y r.1 * bitVal (w r))
  have hpen :
      rccC2 Rpos x w =
      ∑ i : Fin n, ((Rpos.filter fun r ↦ i ∈ r).card : ℝ) * bitVal (x i) -
        ∑ i : Fin n, ∑ j : Fin Rpos.card,
          (if i ∈ (e j).1 then bitVal (x i) * bitVal (w (e j)) else 0) := by
    unfold rccC2
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    · have h1 : ∀ r : {r // r ∈ Rpos},
          ∑ i ∈ r.1.toFinset, bitVal (x i) =
            ∑ i : Fin n, if i ∈ r.1 then bitVal (x i) else 0 := by
        intro r
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_coe_sort Rpos (fun r ↦ if i ∈ r then bitVal (x i) else 0),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · rw [Finset.sum_comm]
      rw [Equiv.sum_comp e (fun r : {r // r ∈ Rpos} ↦
        ∑ i : Fin n, if i ∈ r.1 then bitVal (x i) * bitVal (w r) else 0)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_filter]
      have hset : (Finset.univ.filter fun i : Fin n ↦ i ∈ r.1) = r.1.toFinset := by
        ext i; simp
      rw [hset]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [htop, hbot]
  unfold rccCost rccC1
  rw [hpen]
  ring

/-- Variable count bound for the separation QUBO model (`eq:nvar_rcc`, `main.tex:752-754`):
when `|R⁺| ≤ n`, the model uses at most `2n` binary variables. -/
theorem rcc_numVars_le {n : ℕ} {Rpos : Finset (Route n)} (hcard : Rpos.card ≤ n) :
    n + Rpos.card ≤ 2 * n := by
  omega

/-- Exact quadratic monomial bound for the separation QUBO matrix (`eq:nquad_rcc`,
`main.tex:755-759`): `quboNumQuad ≤ n * |R⁺|`, and hence `≤ n²` whenever `|R⁺| ≤ n`. -/
theorem rcc_numQuad_le_mul {n : ℕ} (inst : CvrpInstance n) (Rpos : Finset (Route n))
    (y : Route n → ℝ) (P : ℝ) (e : Fin Rpos.card ≃ {r // r ∈ Rpos}) :
    quboNumQuad (rccQuboMatrix inst Rpos y P e) ≤ n * Rpos.card := by
  classical
  let S : Finset (Fin (n + Rpos.card) × Fin (n + Rpos.card)) :=
    (Finset.univ : Finset (Fin n × Fin Rpos.card)).image
      fun p ↦ (Fin.castAdd Rpos.card p.1, Fin.natAdd n p.2)
  have hle := quboNumQuad_le_card (rccQuboMatrix inst Rpos y P e) S fun a b hab hne ↦ by
    unfold rccQuboMatrix at hne
    simp only [Matrix.of_apply] at hne
    by_cases ha : a.val < n
    · by_cases hb : b.val < n
      · simp only [ha, hb, dite_true, ne_of_lt hab, ite_false] at hne
        exact (hne rfl).elim
      · refine Finset.mem_image.mpr ⟨(⟨a.val, ha⟩, ⟨b.val - n, by omega⟩), Finset.mem_univ _, ?_⟩
        ext
        · simp
        · simp
          omega
    · simp only [ha, dite_false, ne_of_lt hab, ite_false] at hne
      exact (hne rfl).elim
  have hcardS : S.card ≤ n * Rpos.card := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n × Fin Rpos.card)).card := Finset.card_image_le
      _ = n * Rpos.card := by simp
  exact le_trans hle hcardS

/-- Quadratic monomial bound `quboNumQuad ≤ n²` when `|R⁺| ≤ n` (`eq:nquad_rcc`). -/
theorem rcc_numQuad_le_sq {n : ℕ} (inst : CvrpInstance n) {Rpos : Finset (Route n)}
    (hcard : Rpos.card ≤ n) (y : Route n → ℝ) (P : ℝ)
    (e : Fin Rpos.card ≃ {r // r ∈ Rpos}) :
    quboNumQuad (rccQuboMatrix inst Rpos y P e) ≤ n ^ 2 := by
  calc
    quboNumQuad (rccQuboMatrix inst Rpos y P e) ≤ n * Rpos.card :=
      rcc_numQuad_le_mul inst Rpos y P e
    _ ≤ n * n := Nat.mul_le_mul_left n hcard
    _ = n ^ 2 := (sq n).symm

/-- Density bound `ρ(C^RCC) ≤ 1` (`eq:dens_rcc`, `main.tex:761-762`). -/
theorem rcc_density_le_one {n : ℕ} (inst : CvrpInstance n) (Rpos : Finset (Route n))
    (y : Route n → ℝ) (P : ℝ) (e : Fin Rpos.card ≃ {r // r ∈ Rpos}) :
    quboDensity (rccQuboMatrix inst Rpos y P e) ≤ 1 :=
  quboDensity_le_one _

/-- Combined sparsity guarantee for a basic optimal MP solution (`main.tex:366, 751-762`):
whenever `R` covers all customers, there exists an optimal MP solution `y*` whose separation QUBO
has at most `2n` variables and at most `n²` nonzero quadratic coefficients. -/
theorem rcc_basic_optimal_bounds {n : ℕ} (inst : CvrpInstance n) {R : Finset (Route n)}
    (hcov : ∀ i : Fin n, ∃ r ∈ R, i ∈ r) (P : ℝ) :
    ∃ y : Route n → ℝ, IsMpFeasible R y ∧
      (∀ y', IsMpFeasible R y' → mpObjective inst R y ≤ mpObjective inst R y') ∧
      let Rpos := R.filter fun r ↦ 0 < y r
      n + Rpos.card ≤ 2 * n ∧
        ∀ e : Fin Rpos.card ≃ {r // r ∈ Rpos},
          quboNumQuad (rccQuboMatrix inst Rpos y P e) ≤ n ^ 2 := by
  classical
  obtain ⟨y, hy_feas, hy_opt, hcard⟩ := exists_basic_optimal_mp inst hcov
  refine ⟨y, hy_feas, hy_opt, rcc_numVars_le hcard, fun e ↦ rcc_numQuad_le_sq inst hcard y P e⟩

/-! ### Lemma 4.2 and exactness corollary (`main.tex:770-782`) -/

/-- **Lemma 4.2** (`main.tex:770-780`): let `(x, w)` be a binary vector with `C^RCC_2(x, w) > 0`.
If `y*_r ≤ 1` for all `r ∈ R⁺` and `P > 1`, then there exists a binary vector `(x', w')` such that
`C^RCC(x', w') < C^RCC(x, w)`. -/
theorem rcc_infeasible_not_optimal {n : ℕ} (inst : CvrpInstance n) {Rpos : Finset (Route n)}
    {y : Route n → ℝ} (hy_le : ∀ r ∈ Rpos, y r ≤ 1) {P : ℝ} (hP : 1 < P)
    {x : Fin n → Bool} {w : {r // r ∈ Rpos} → Bool} (hinf : 0 < rccC2 Rpos x w) :
    ∃ (x' : Fin n → Bool) (w' : {r // r ∈ Rpos} → Bool),
      rccCost inst Rpos y P x' w' < rccCost inst Rpos y P x w := by
  classical
  have hnotzero : rccC2 Rpos x w ≠ 0 := ne_of_gt hinf
  have hex : ∃ r₀ : {r // r ∈ Rpos}, ∃ i₀ ∈ r₀.1, x i₀ = true ∧ w r₀ = false := by
    by_contra hno
    push Not at hno
    apply hnotzero
    rw [rccC2_eq_zero_iff]
    intro r i hir hxi
    cases hwr : w r with
    | true => rfl
    | false => exact (hno r i hir hxi hwr).elim
  obtain ⟨r₀, i₀, hi₀r₀, hxi₀, hwr₀⟩ := hex
  let w' : {r // r ∈ Rpos} → Bool := Function.update w r₀ true
  refine ⟨x, w', ?_⟩
  have hC1_diff : rccC1 inst Rpos y x w' - rccC1 inst Rpos y x w = y r₀.1 := by
    unfold rccC1
    have hsum : ∑ r : {r // r ∈ Rpos}, y r.1 * bitVal (w' r) -
        ∑ r : {r // r ∈ Rpos}, y r.1 * bitVal (w r) = y r₀.1 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r₀]
      · simp [w', hwr₀]
      · intro r _ hne
        simp [w', hne]
      · intro h; exact (h (Finset.mem_univ r₀)).elim
    linarith
  have hC2_diff : rccC2 Rpos x w' - rccC2 Rpos x w =
      -∑ i ∈ r₀.1.toFinset, bitVal (x i) := by
    unfold rccC2
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r₀]
    · simp only [w', Function.update_self, bitVal_true, one_mul, sub_self, Finset.sum_const_zero,
        zero_sub, hwr₀, bitVal_false, zero_mul, sub_zero]
    · intro r _ hne
      simp [w', hne]
    · intro h; exact (h (Finset.mem_univ r₀)).elim
  have hsum_ge_one : 1 ≤ ∑ i ∈ r₀.1.toFinset, bitVal (x i) := by
    have hle : bitVal (x i₀) ≤ ∑ i ∈ r₀.1.toFinset, bitVal (x i) :=
      Finset.single_le_sum (fun i _ ↦ bitVal_nonneg (x i)) (List.mem_toFinset.mpr hi₀r₀)
    simpa [hxi₀] using hle
  have hyr₀ : y r₀.1 ≤ 1 := hy_le r₀.1 r₀.2
  unfold rccCost
  nlinarith

/-- Exactness corollary of Lemma 4.2 (`main.tex:781`): if `0 < y*_r ≤ 1` for all `r ∈ R⁺` and
`P > 1`, then every global minimizer `(x*, w*)` of `C^RCC` is feasible (`C^RCC_2 = 0`), satisfies
`w*_r = 1 ↔ r ∩ S* ≠ ∅`, and encodes an optimal solution `S* = {i | x*_i = 1}` to the FCC
separation problem (`eq:fcc_sep`). -/
theorem rcc_qubo_optimal_encodes_fcc_sep {n : ℕ} (inst : CvrpInstance n) {Rpos : Finset (Route n)}
    {y : Route n → ℝ} (hy_pos : ∀ r ∈ Rpos, 0 < y r) (hy_le : ∀ r ∈ Rpos, y r ≤ 1)
    {P : ℝ} (hP : 1 < P)
    {x : Fin n → Bool} {w : {r // r ∈ Rpos} → Bool}
    (hopt : ∀ x' w', rccCost inst Rpos y P x w ≤ rccCost inst Rpos y P x' w') :
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = true
    rccC2 Rpos x w = 0 ∧
      (∀ r : {r // r ∈ Rpos}, w r = true ↔ ∃ i ∈ S, i ∈ r.1) ∧
      rccCost inst Rpos y P x w = fccSepObjective inst Rpos y S ∧
      ∀ S' : Finset (Fin n),
        fccSepObjective inst Rpos y S ≤ fccSepObjective inst Rpos y S' := by
  classical
  intro S
  have hC2_zero : rccC2 Rpos x w = 0 := by
    by_contra hne
    have hpos : 0 < rccC2 Rpos x w := lt_of_le_of_ne (rccC2_nonneg Rpos x w) (Ne.symm hne)
    obtain ⟨x', w', hlt⟩ := rcc_infeasible_not_optimal inst hy_le hP hpos
    linarith [hopt x' w']
  have hfeas := (rccC2_eq_zero_iff Rpos x w).mp hC2_zero
  have hw_iff : ∀ r : {r // r ∈ Rpos}, w r = true ↔ ∃ i ∈ S, i ∈ r.1 := by
    intro r
    constructor
    · intro hwr
      by_contra hno
      push Not at hno
      let w' : {r // r ∈ Rpos} → Bool := Function.update w r false
      have hC2' : rccC2 Rpos x w' = 0 := by
        rw [rccC2_eq_zero_iff]
        intro r' i hir' hxi
        by_cases heq : r' = r
        · subst heq
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
          exact (hno i hiS hir').elim
        · simp only [w', Function.update_of_ne heq]
          exact hfeas r' i hir' hxi
      have hC1_diff : rccC1 inst Rpos y x w - rccC1 inst Rpos y x w' = y r.1 := by
        unfold rccC1
        have hsum : ∑ r' : {r // r ∈ Rpos}, y r'.1 * bitVal (w r') -
            ∑ r' : {r // r ∈ Rpos}, y r'.1 * bitVal (w' r') = y r.1 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
          · simp [w', hwr]
          · intro r' _ hne; simp [w', hne]
          · intro h; exact (h (Finset.mem_univ r)).elim
        linarith
      have hlt : rccCost inst Rpos y P x w' < rccCost inst Rpos y P x w := by
        unfold rccCost
        rw [hC2_zero, hC2']
        linarith [hy_pos r.1 r.2]
      linarith [hopt x w']
    · rintro ⟨i, hiS, hir⟩
      exact hfeas r i hir (Finset.mem_filter.mp hiS).2
  have heval : ∀ (S' : Finset (Fin n)) (x' : Fin n → Bool) (w' : {r // r ∈ Rpos} → Bool),
      (∀ i, x' i = true ↔ i ∈ S') →
      (∀ r : {r // r ∈ Rpos}, w' r = true ↔ ∃ i ∈ S', i ∈ r.1) →
      rccC2 Rpos x' w' = 0 →
      rccCost inst Rpos y P x' w' = fccSepObjective inst Rpos y S' := by
    intro S' x' w' hx' hw' hC2'
    unfold rccCost rccC1 fccSepObjective
    rw [hC2', mul_zero, add_zero, inst.subsetDemand_eq_sum]
    have h1 : ∑ r : {r // r ∈ Rpos}, y r.1 * bitVal (w' r) =
        ∑ r ∈ Rpos.filter (fun r ↦ ∃ i ∈ S', i ∈ r), y r := by
      rw [Finset.sum_filter,
        ← Finset.sum_coe_sort Rpos (fun r ↦ if ∃ i ∈ S', i ∈ r then y r else 0)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h : ∃ i ∈ S', i ∈ r.1
      · have hwr : w' r = true := (hw' r).mpr h
        simp [h, hwr]
      · have hwr : w' r = false := Bool.eq_false_iff.mpr fun ht ↦ h ((hw' r).mp ht)
        simp [h, hwr]
    have h2 : (1 / inst.capacity) * ∑ i : Fin n, inst.demand i * bitVal (x' i) =
        (∑ i ∈ S', inst.demand i) / inst.capacity := by
      have hsum : ∑ i : Fin n, inst.demand i * bitVal (x' i) = ∑ i ∈ S', inst.demand i := by
        have hstep : ∀ i : Fin n, inst.demand i * bitVal (x' i) =
            if i ∈ S' then inst.demand i else 0 := by
          intro i
          by_cases hi : i ∈ S'
          · have hxi : x' i = true := (hx' i).mpr hi
            simp [hi, hxi]
          · have hxi : x' i = false := Bool.eq_false_iff.mpr fun ht ↦ hi ((hx' i).mp ht)
            simp [hi, hxi]
        simp_rw [hstep, ← Finset.sum_filter]
        congr 1
        ext i
        simp
      rw [hsum, one_div, inv_mul_eq_div]
    rw [h1, h2]
  have hcost_eq : rccCost inst Rpos y P x w = fccSepObjective inst Rpos y S :=
    heval S x w (fun i ↦ by simp [S]) hw_iff hC2_zero
  refine ⟨hC2_zero, hw_iff, hcost_eq, fun S' ↦ ?_⟩
  let x' : Fin n → Bool := fun i ↦ decide (i ∈ S')
  let w' : {r // r ∈ Rpos} → Bool := fun r ↦ decide (∃ i ∈ S', i ∈ r.1)
  have hx' : ∀ i, x' i = true ↔ i ∈ S' := fun i ↦ by simp [x']
  have hw' : ∀ r : {r // r ∈ Rpos}, w' r = true ↔ ∃ i ∈ S', i ∈ r.1 := fun r ↦ by simp [w']
  have hC2' : rccC2 Rpos x' w' = 0 := by
    rw [rccC2_eq_zero_iff]
    intro r i hir hxi
    exact (hw' r).mpr ⟨i, (hx' i).mp hxi, hir⟩
  rw [← hcost_eq, ← heval S' x' w' hx' hw' hC2']
  exact hopt x' w'

/-! ### Non-degenerate intended-domain witness for CVRP, RCC violation, and Lemma 4.2 -/

/-- Non-degenerate 3-customer CVRP instance with uniform unit metric (`t(u, v) = 1` for `u ≠ v`),
unit demands (`dᵢ = 1`), and capacity `K = 2`. -/
def witnessCvrp3 : CvrpInstance 3 where
  dist u v := if u = v then 0 else 1
  dist_nonneg u v := by split_ifs <;> norm_num
  dist_self u := by simp
  dist_symm u v := by
    by_cases h : u = v
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle u v w := by
    by_cases h1 : u = w <;> by_cases h2 : u = v <;> by_cases h3 : v = w <;> simp_all
  eq_of_dist_eq_zero u v h := by
    by_contra hne
    simp [hne] at h
  demand _ := 1
  demand_pos _ := zero_lt_one
  capacity := 2
  capacity_pos := by norm_num

/-- Joint non-vacuity witness: on `witnessCvrp3`, the three 2-customer routes with fractional LP
values `y*_r = 1/2` form a feasible master-problem solution (`IsMpFeasible`) that genuinely
violates the rounded capacity cut (`3/2 < 2 = ⌈3/2⌉₊`) and jointly satisfies all hypotheses of
Lemma 4.2 (`rcc_infeasible_not_optimal`) at `P = 2` (`main.tex:782`). -/
theorem rcc_separation_witness :
    let r01 : Route 3 := [0, 1]
    let r02 : Route 3 := [0, 2]
    let r12 : Route 3 := [1, 2]
    let Rpos : Finset (Route 3) := {r01, r02, r12}
    let y : Route 3 → ℝ := fun r ↦ if r ∈ Rpos then (1 / 2 : ℝ) else 0
    (∀ r ∈ Rpos, witnessCvrp3.IsFeasibleRoute r) ∧
      IsMpFeasible Rpos y ∧
      (∀ r ∈ Rpos, 0 < y r ∧ y r ≤ 1) ∧
      Rpos.card ≤ 3 ∧
      (∑ r ∈ Rpos.filter (fun r ↦ ∃ i ∈ (Finset.univ : Finset (Fin 3)), i ∈ r), y r) <
        (⌈witnessCvrp3.subsetDemand Finset.univ / witnessCvrp3.capacity⌉₊ : ℝ) ∧
      ∃ (x : Fin 3 → Bool) (w : {r // r ∈ Rpos} → Bool),
        0 < rccC2 Rpos x w ∧
        ∃ x' w', rccCost witnessCvrp3 Rpos y 2 x' w' < rccCost witnessCvrp3 Rpos y 2 x w := by
  classical
  intro r01 r02 r12 Rpos y
  have hr_feas : ∀ r ∈ Rpos, witnessCvrp3.IsFeasibleRoute r := by
    intro r hr
    rw [witnessCvrp3.isFeasibleRoute_iff]
    simp only [Rpos, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [r01, r02, r12, witnessCvrp3] <;> norm_num
  have hne01_02 : r01 ≠ r02 := by decide
  have hne01_12 : r01 ≠ r12 := by decide
  have hne02_12 : r02 ≠ r12 := by decide
  have hmp : IsMpFeasible Rpos y := by
    rw [isMpFeasible_iff]
    refine ⟨fun r hr ↦ by simp [y, hr]; norm_num, fun i ↦ ?_⟩
    have hsum : ∑ r ∈ Rpos, routeCoverCoeff i r * y r =
        routeCoverCoeff i r01 * (1 / 2) + routeCoverCoeff i r02 * (1 / 2) +
          routeCoverCoeff i r12 * (1 / 2) := by
      simp only [Rpos]
      rw [Finset.sum_insert (by simp [hne01_02, hne01_12]),
        Finset.sum_insert (by simp [hne02_12]), Finset.sum_singleton]
      simp [y, Rpos, add_assoc]
    rw [hsum]
    fin_cases i <;> simp [routeCoverCoeff_eq, r01, r02, r12] <;> norm_num
  have hy_bounds : ∀ r ∈ Rpos, 0 < y r ∧ y r ≤ 1 := by
    intro r hr; simp [y, hr]; norm_num
  have hcard : Rpos.card ≤ 3 := by
    simp only [Rpos]
    rw [Finset.card_insert_of_notMem (by simp [hne01_02, hne01_12]),
      Finset.card_insert_of_notMem (by simp [hne02_12]), Finset.card_singleton]
  have hviol :
      (∑ r ∈ Rpos.filter (fun r ↦ ∃ i ∈ (Finset.univ : Finset (Fin 3)), i ∈ r), y r) <
        (⌈witnessCvrp3.subsetDemand Finset.univ / witnessCvrp3.capacity⌉₊ : ℝ) := by
    have hfilt : Rpos.filter (fun r ↦ ∃ i ∈ (Finset.univ : Finset (Fin 3)), i ∈ r) = Rpos := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hr
      simp only [Rpos, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨0, by simp [r01]⟩
      · exact ⟨0, by simp [r02]⟩
      · exact ⟨1, by simp [r12]⟩
    rw [hfilt]
    have h1 : ∑ r ∈ Rpos, y r = 3 / 2 := by
      simp only [Rpos]
      rw [Finset.sum_insert (by simp [hne01_02, hne01_12]),
        Finset.sum_insert (by simp [hne02_12]), Finset.sum_singleton]
      simp [y, Rpos]
      norm_num
    have h2 : witnessCvrp3.subsetDemand Finset.univ / witnessCvrp3.capacity = 3 / 2 := by
      rw [witnessCvrp3.subsetDemand_eq_sum]
      simp [witnessCvrp3]
    have hceil : ⌈(3 / 2 : ℝ)⌉₊ = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [h1, h2, hceil]
    norm_num
  refine ⟨hr_feas, hmp, hy_bounds, hcard, hviol, fun _ ↦ true, fun _ ↦ false, ?_, ?_⟩
  · have hpos : 0 < rccC2 Rpos (fun _ ↦ true) (fun _ ↦ false) := by
      by_contra hle
      have h0 : rccC2 Rpos (fun _ ↦ true) (fun _ ↦ false) = 0 :=
        le_antisymm (not_lt.mp hle) (rccC2_nonneg Rpos _ _)
      have hall := (rccC2_eq_zero_iff Rpos _ _).mp h0
      have hr01 : r01 ∈ Rpos := by simp [Rpos]
      have h := hall ⟨r01, hr01⟩ 0 (by simp [r01]) rfl
      simp at h
    exact hpos
  · have hpos : 0 < rccC2 Rpos (fun _ ↦ true) (fun _ ↦ false) := by
      by_contra hle
      have h0 : rccC2 Rpos (fun _ ↦ true) (fun _ ↦ false) = 0 :=
        le_antisymm (not_lt.mp hle) (rccC2_nonneg Rpos _ _)
      have hall := (rccC2_eq_zero_iff Rpos _ _).mp h0
      have hr01 : r01 ∈ Rpos := by simp [Rpos]
      have h := hall ⟨r01, hr01⟩ 0 (by simp [r01]) rfl
      simp at h
    exact rcc_infeasible_not_optimal witnessCvrp3 (fun r hr ↦ (hy_bounds r hr).2) (by norm_num) hpos

end Papers.arxiv_2412_15665
