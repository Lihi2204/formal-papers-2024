module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.Analysis.Approximation.WronskianTaylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.ZeroCount

/-!
# Wronskian Families, Polynomial Factorization, and Multiplicity Recursion on `(0, 1)`

Formalizes the analytic Wronskian reduction for real beta-monomial combinations
`F(x) = ∑ i, c_i * x ^ k_i * (1 - x) ^ l_i` on `(0, 1)` from `arXiv:2409.01651` under standard
Lean axioms.

## Main declarations and source correspondence (`trinomial_t-nomial.tex`, 228–290)

* **Beta terms & linear-independence reduction** (`\label{eq:BigF}`, 228–231): `betaTerm`,
  `betaSum`, `multiplicitySumOnIoo`, `analyticOnNhd_betaTerm`, `analyticOnNhd_betaSum`,
  `exists_linearIndependent_betaSum_eq`.
* **Wronskian families `W_j` and `R_j` & nonvanishing** (232–249): `wronskianW`, `wronskianR`,
  `wronskianW_zero`, `wronskianR_one`, `wronskianR_last`,
  `exists_smoothWronskian_ne_zero_of_linearIndependent`, `exists_wronskianW_ne_zero`,
  `exists_wronskianR_ne_zero`.
* **Polynomial factorization & `W_j` root bound** (251–267): `derivPoly`,
  `iteratedDeriv_betaTerm_eq`, `wronskianPoly`, `smoothWronskian_betaTerm_eq_wronskianPoly`,
  `finite_zeros_wronskianW`, `multiplicitySumOnIoo_wronskianW_le`.
* **Sylvester/Pólya identity & Wronskian recursion** (`\label{L:Recursion}`, 276–281):
  `smoothWronskian_sylvester`, `smoothWronskian_wronskianW_wronskianR`,
  `finsum_analyticOrderNatAt_le_smoothWronskian_two`, `finite_zeros_wronskianR`,
  `multiplicitySumOnIoo_wronskianR_le`.
* **Two-term decomposition of `R_{t-1}` & telescoping bound** (268–290):
  `wronskianR_sub_one_eq_add_smoothWronskian`, `wronskianR_sub_one_eq_two_terms`,
  `exists_wronskianR_sub_one_two_terms`, `calR_one_le_of_recursion`, `recursion_bound_eq_cubic`,
  `ncard_zeros_le_multiplicitySumOnIoo`, `multiplicitySumOnIoo_betaSum_le_of_wronskianR_sub_one_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01651

open Filter Set
open scoped ContDiff Matrix Topology

/-! ### 1. Beta-Monomial Terms, Linear Combinations, Analyticity, and Multiplicity Sums -/

/-- A single real beta-monomial term `c * x ^ k * (1 - x) ^ l`. -/
noncomputable def betaTerm (c k l x : ℝ) : ℝ := c * x ^ k * (1 - x) ^ l

theorem betaTerm_def (c k l : ℝ) : betaTerm c k l = fun x ↦ c * x ^ k * (1 - x) ^ l := rfl

@[simp, grind =] theorem betaTerm_apply (c k l x : ℝ) :
    betaTerm c k l x = c * x ^ k * (1 - x) ^ l := rfl

/-- Finite sum `∑ i : Fin t, c i * x ^ (k i) * (1 - x) ^ (l i)` of real beta-monomial terms. -/
noncomputable def betaSum {t : ℕ} (c k l : Fin t → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin t, betaTerm (c i) (k i) (l i) x

theorem betaSum_def {t : ℕ} (c k l : Fin t → ℝ) :
    betaSum c k l = fun x ↦ ∑ i : Fin t, betaTerm (c i) (k i) (l i) x := rfl

@[simp, grind =] theorem betaSum_apply {t : ℕ} (c k l : Fin t → ℝ) (x : ℝ) :
    betaSum c k l x = ∑ i : Fin t, betaTerm (c i) (k i) (l i) x := rfl

/-- Total vanishing multiplicity `∑ᶠ x ∈ Set.Ioo 0 1, analyticOrderNatAt f x` on `(0, 1)`. -/
noncomputable def multiplicitySumOnIoo (f : ℝ → ℝ) : ℕ :=
  ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt f x

@[grind =] theorem multiplicitySumOnIoo_def (f : ℝ → ℝ) :
    multiplicitySumOnIoo f = ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt f x := rfl

private lemma analyticAt_rpow_const {f : ℝ → ℝ} {x p : ℝ}
    (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) : AnalyticAt ℝ (fun y ↦ f y ^ p) x :=
  (((hf.log hpos).mul analyticAt_const).rexp).congr <|
    Filter.eventually_of_mem (hf.continuousAt.eventually (lt_mem_nhds hpos)) fun _ hy ↦
      (Real.rpow_def_of_pos hy p).symm

/-- Every `betaTerm c k l` is real-analytic at each point of `Set.Ioo 0 1`. -/
theorem analyticAt_betaTerm (c k l : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    AnalyticAt ℝ (betaTerm c k l) x := by
  rw [betaTerm_def]
  exact (analyticAt_const.fun_mul (analyticAt_rpow_const analyticAt_id hx.1)).fun_mul
    (analyticAt_rpow_const (analyticAt_const.fun_sub analyticAt_id) (sub_pos.mpr hx.2))

/-- Every `betaTerm c k l` is real-analytic on a neighborhood of `Set.Ioo 0 1`. -/
theorem analyticOnNhd_betaTerm (c k l : ℝ) : AnalyticOnNhd ℝ (betaTerm c k l) (Set.Ioo 0 1) :=
  fun _ hx ↦ analyticAt_betaTerm c k l hx

/-- Every `betaTerm c k l` is smooth of arbitrary order on `Set.Ioo 0 1`. -/
theorem contDiffOn_betaTerm (c k l : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (betaTerm c k l) (Set.Ioo 0 1) :=
  fun _ hx ↦ ((analyticAt_betaTerm c k l hx).contDiffAt.of_le le_top).contDiffWithinAt

/-- Every `betaSum c k l` is real-analytic at each point of `Set.Ioo 0 1`. -/
theorem analyticAt_betaSum {t : ℕ} (c k l : Fin t → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    AnalyticAt ℝ (betaSum c k l) x := by
  rw [betaSum_def]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ analyticAt_betaTerm (c i) (k i) (l i) hx

/-- Every `betaSum c k l` is real-analytic on a neighborhood of `Set.Ioo 0 1`. -/
theorem analyticOnNhd_betaSum {t : ℕ} (c k l : Fin t → ℝ) :
    AnalyticOnNhd ℝ (betaSum c k l) (Set.Ioo 0 1) := fun _ hx ↦ analyticAt_betaSum c k l hx

/-- Every `betaSum c k l` is smooth of arbitrary order on `Set.Ioo 0 1`. -/
theorem contDiffOn_betaSum {t : ℕ} (c k l : Fin t → ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (betaSum c k l) (Set.Ioo 0 1) :=
  fun _ hx ↦ ((analyticAt_betaSum c k l hx).contDiffAt.of_le le_top).contDiffWithinAt

/-- On `Set.Ioo 0 1`, `betaTerm c k l x` is nonzero whenever `c ≠ 0`. -/
theorem betaTerm_ne_zero_of_mem_Ioo {c : ℝ} (hc : c ≠ 0) (k l : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : betaTerm c k l x ≠ 0 :=
  mul_ne_zero (mul_ne_zero hc (Real.rpow_pos_of_pos hx.1 k).ne')
    (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) l).ne'

/-- Rewriting any `betaSum` on `Set.Ioo 0 1` as a `betaSum` over a linearly independent subfamily
of size `s ≤ t` with nonzero coefficients. -/
theorem exists_linearIndependent_betaSum_eq {t : ℕ} (c k l : Fin t → ℝ) :
    ∃ (s : ℕ) (emb : Fin s ↪ Fin t) (c' : Fin s → ℝ),
      s ≤ t ∧ (∀ j, c' j ≠ 0) ∧
      LinearIndependent ℝ
        (fun (j : Fin s) (x : Set.Ioo (0 : ℝ) 1) ↦ betaTerm (c' j) (k (emb j)) (l (emb j)) x) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        betaSum c k l x = betaSum c' (fun j ↦ k (emb j)) (fun j ↦ l (emb j)) x := by
  induction t with
  | zero =>
    exact ⟨0, Function.Embedding.refl _, Fin.elim0, le_rfl, fun j ↦ j.elim0,
      Fintype.linearIndependent_iff.mpr fun _ _ i ↦ i.elim0, fun _ _ ↦ rfl⟩
  | succ t ih =>
    by_cases hzero : ∃ i₀ : Fin (t + 1), c i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      obtain ⟨s, emb, c', hs, hc', hli', hsum'⟩ := ih (fun j ↦ c (i₀.succAbove j))
        (fun j ↦ k (i₀.succAbove j)) (fun j ↦ l (i₀.succAbove j))
      refine ⟨s, emb.trans (Fin.succAboveEmb i₀), c', hs.trans (Nat.le_succ t), hc', hli',
        fun x hx ↦ ?_⟩
      simp only [Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
      rw [← hsum' x hx, betaSum_apply, Fin.sum_univ_succAbove _ i₀, betaTerm_apply (c i₀), hi₀,
        zero_mul, zero_mul, zero_add, betaSum_apply]
    · push Not at hzero
      let fam : Fin (t + 1) → Set.Ioo (0 : ℝ) 1 → ℝ := fun i x ↦ betaTerm (c i) (k i) (l i) x
      by_cases hli : LinearIndependent ℝ fam
      · exact ⟨t + 1, Function.Embedding.refl _, c, le_rfl, hzero, hli, fun _ _ ↦ rfl⟩
      · let fam1 : Fin (t + 1) → Set.Ioo (0 : ℝ) 1 → ℝ := fun i x ↦ betaTerm 1 (k i) (l i) x
        have hdep1 : ¬ LinearIndependent ℝ fam1 := fun hli1 ↦ hli <| by
          rw [Fintype.linearIndependent_iff] at hli1 ⊢; intro g hg i
          have hg' : ∑ j, (g j * c j) • fam1 j = 0 := funext fun x ↦ by
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fam, fam1,
              betaTerm_apply, one_mul, mul_assoc] using congrFun hg x
          exact (mul_eq_zero.mp (hli1 _ hg' i)).resolve_right (hzero i)
        rw [Fintype.linearIndependent_iff] at hdep1; push Not at hdep1
        obtain ⟨w, hw_sum, i₀, hwi₀⟩ := hdep1
        obtain ⟨s, emb, c', hs, hc', hli', hsum'⟩ :=
          ih (fun j ↦ c (i₀.succAbove j) - c i₀ * w (i₀.succAbove j) / w i₀)
            (fun j ↦ k (i₀.succAbove j)) (fun j ↦ l (i₀.succAbove j))
        refine ⟨s, emb.trans (Fin.succAboveEmb i₀), c', hs.trans (Nat.le_succ t), hc', hli',
          fun x hx ↦ ?_⟩
        simp only [Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
        rw [← hsum' x hx, betaSum_apply, Fin.sum_univ_succAbove _ i₀]
        have hrel := congrFun hw_sum ⟨x, hx⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fam1,
          betaTerm_apply, one_mul, Fin.sum_univ_succAbove _ i₀] at hrel
        have hi₀_val : x ^ k i₀ * (1 - x) ^ l i₀ = -(∑ j : Fin t, w (i₀.succAbove j) *
            (x ^ k (i₀.succAbove j) * (1 - x) ^ l (i₀.succAbove j))) / w i₀ := by
          rw [eq_div_iff hwi₀]; linarith
        simp only [betaSum_apply, betaTerm_apply]
        rw [mul_assoc (c i₀), hi₀_val, mul_div_assoc', mul_neg, Finset.mul_sum,
          ← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 2. Smooth Wronskian Analyticity, Families `W_j` and `R_j`, and Nonvanishing -/

private lemma analyticAt_iterDeriv {f : ℝ → ℝ} {x : ℝ} (m : ℕ) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (iteratedDeriv m f) x := by
  rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv m

/-- Real-analyticity of `Real.smoothWronskian u` at `x` from componentwise analyticity. -/
theorem analyticAt_smoothWronskian {n : ℕ} {u : Fin n → ℝ → ℝ} {x : ℝ}
    (hu : ∀ i, AnalyticAt ℝ (u i) x) : AnalyticAt ℝ (Real.smoothWronskian u) x := by
  have hfun : Real.smoothWronskian u = fun y ↦ ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, iteratedDeriv ((σ i : Fin n) : ℕ) (u i) y := by
    ext y; rw [Real.smoothWronskian_def, Matrix.det_apply']
    exact Finset.sum_congr rfl fun σ _ ↦ by simp
  rw [hfun]; refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ analyticAt_const.fun_mul ?_
  have hprod : ∀ s : Finset (Fin n),
      AnalyticAt ℝ (fun y ↦ ∏ i ∈ s, iteratedDeriv ((σ i : Fin n) : ℕ) (u i) y) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]; exact (analyticAt_iterDeriv _ (hu a)).fun_mul ih
  exact hprod Finset.univ

/-- Real-analyticity of `Real.smoothWronskian u` on `U` from componentwise analyticity. -/
theorem analyticOnNhd_smoothWronskian {n : ℕ} {u : Fin n → ℝ → ℝ} {U : Set ℝ}
    (hu : ∀ i, AnalyticOnNhd ℝ (u i) U) : AnalyticOnNhd ℝ (Real.smoothWronskian u) U :=
  fun x hx ↦ analyticAt_smoothWronskian fun i ↦ hu i x hx

/-- The leading beta-monomial Wronskian `W_j(x) = W(f_1, ..., f_j)(x)` (`0 ≤ j ≤ t`, `W_0 = 1`). -/
noncomputable def wronskianW {t : ℕ} (c k l : Fin t → ℝ) (j : ℕ) (hj : j ≤ t) (x : ℝ) : ℝ :=
  Real.smoothWronskian (fun i : Fin j ↦ betaTerm (c ⟨i.1, lt_of_lt_of_le i.2 hj⟩)
    (k ⟨i.1, lt_of_lt_of_le i.2 hj⟩) (l ⟨i.1, lt_of_lt_of_le i.2 hj⟩)) x

theorem wronskianW_def {t : ℕ} (c k l : Fin t → ℝ) (j : ℕ) (hj : j ≤ t) :
    wronskianW c k l j hj = Real.smoothWronskian (fun i : Fin j ↦
      betaTerm (c ⟨i.1, lt_of_lt_of_le i.2 hj⟩) (k ⟨i.1, lt_of_lt_of_le i.2 hj⟩)
        (l ⟨i.1, lt_of_lt_of_le i.2 hj⟩)) := rfl

@[grind =] theorem wronskianW_apply {t : ℕ} (c k l : Fin t → ℝ) (j : ℕ) (hj : j ≤ t) (x : ℝ) :
    wronskianW c k l j hj x = Real.smoothWronskian (fun i : Fin j ↦
      betaTerm (c ⟨i.1, lt_of_lt_of_le i.2 hj⟩) (k ⟨i.1, lt_of_lt_of_le i.2 hj⟩)
        (l ⟨i.1, lt_of_lt_of_le i.2 hj⟩)) x := rfl

@[simp] theorem wronskianW_zero {t : ℕ} (c k l : Fin t → ℝ) (hj : 0 ≤ t) (x : ℝ) :
    wronskianW c k l 0 hj x = 1 := by rw [wronskianW_apply, Real.smoothWronskian_zero]

theorem wronskianW_one {t : ℕ} (c k l : Fin t → ℝ) (hj : 1 ≤ t) (x : ℝ) :
    wronskianW c k l 1 hj x = betaTerm (c ⟨0, hj⟩) (k ⟨0, hj⟩) (l ⟨0, hj⟩) x := by
  rw [wronskianW_apply, Real.smoothWronskian_one]; simp

/-- Every `wronskianW c k l j hj` is real-analytic on a neighborhood of `Set.Ioo 0 1`. -/
theorem analyticOnNhd_wronskianW {t : ℕ} (c k l : Fin t → ℝ) (j : ℕ) (hj : j ≤ t) :
    AnalyticOnNhd ℝ (wronskianW c k l j hj) (Set.Ioo 0 1) :=
  analyticOnNhd_smoothWronskian fun _ ↦ analyticOnNhd_betaTerm _ _ _

/-- The bordered Wronskian `R_j(x) = W(f_1, ..., f_{j-1}, F)(x)` for `1 ≤ j ≤ t`. -/
noncomputable def wronskianR {t : ℕ} (c k l : Fin t → ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ t)
    (x : ℝ) : ℝ :=
  Real.smoothWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ)
    (fun i : Fin (j - 1) ↦ betaTerm (c ⟨i.1, by omega⟩) (k ⟨i.1, by omega⟩) (l ⟨i.1, by omega⟩))
    (betaSum c k l) ∘ Fin.cast (Nat.sub_add_cancel hj1).symm) x

theorem wronskianR_def {t : ℕ} (c k l : Fin t → ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    wronskianR c k l j hj1 hjt = Real.smoothWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ)
      (fun i : Fin (j - 1) ↦ betaTerm (c ⟨i.1, by omega⟩) (k ⟨i.1, by omega⟩) (l ⟨i.1, by omega⟩))
      (betaSum c k l) ∘ Fin.cast (Nat.sub_add_cancel hj1).symm) := rfl

@[grind =] theorem wronskianR_apply {t : ℕ} (c k l : Fin t → ℝ) (j : ℕ) (hj1 : 1 ≤ j)
    (hjt : j ≤ t) (x : ℝ) :
    wronskianR c k l j hj1 hjt x = Real.smoothWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ)
      (fun i : Fin (j - 1) ↦ betaTerm (c ⟨i.1, by omega⟩) (k ⟨i.1, by omega⟩) (l ⟨i.1, by omega⟩))
      (betaSum c k l) ∘ Fin.cast (Nat.sub_add_cancel hj1).symm) x := rfl

private lemma wronskianR_eq_smoothWronskian_ite {t : ℕ} (c k l : Fin t → ℝ) (j : ℕ)
    (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    wronskianR c k l j hj1 hjt = Real.smoothWronskian (fun i : Fin j ↦ if i.1 < j - 1 then
      betaTerm (c ⟨i.1, lt_of_lt_of_le i.2 hjt⟩) (k ⟨i.1, lt_of_lt_of_le i.2 hjt⟩)
        (l ⟨i.1, lt_of_lt_of_le i.2 hjt⟩) else betaSum c k l) := by
  rw [wronskianR_def]; congr 1
/-- At `j = 1`, `wronskianR` equals `betaSum c k l`. -/
@[simp] theorem wronskianR_one {t : ℕ} (c k l : Fin t → ℝ) (hjt : 1 ≤ t) (x : ℝ) :
    wronskianR c k l 1 le_rfl hjt x = betaSum c k l x := by
  rw [congrFun (wronskianR_eq_smoothWronskian_ite c k l 1 le_rfl hjt) x, Real.smoothWronskian_one]
  simp

/-- At `j = t` (`1 ≤ t`), `wronskianR` agrees with `wronskianW` at every `x ∈ Set.Ioo 0 1`. -/
theorem wronskianR_last {t : ℕ} (c k l : Fin t → ℝ) (ht : 1 ≤ t) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    wronskianR c k l t ht le_rfl x = wronskianW c k l t le_rfl x := by
  let v (i : Fin t) := betaTerm (c i) (k i) (l i)
  let A := Matrix.of fun (m i : Fin t) ↦ if i.1 < t - 1 then (if m = i then (1 : ℝ) else 0) else 1
  have hcomb : (fun i : Fin t ↦ if i.1 < t - 1 then betaTerm (c ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩)
      (k ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) (l ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩)
      else betaSum c k l) = fun i y ↦ ∑ m : Fin t, A m i * v m y := by
    ext i y; by_cases hi : i.1 < t - 1 <;> simp [A, v, hi, betaSum_apply]
  have htri : A.IsUpperTriangular := fun m i hmi ↦ by
    have hlt : i.1 < m.1 := hmi; have hi : i.1 < t - 1 := by omega
    have hne : m ≠ i := fun h ↦ by subst h; omega
    simp [A, hi, hne]
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ ↦ by by_cases hi : i.1 < t - 1 <;> simp [A, hi]
  rw [congrFun (wronskianR_eq_smoothWronskian_ite c k l t ht le_rfl) x, hcomb,
    Real.smoothWronskian_linearComb v A x
      (fun i ↦ (analyticAt_betaTerm (c i) (k i) (l i) hx).contDiffAt.of_le le_top),
    hdet, mul_one, wronskianW_apply]

/-- Every `wronskianR c k l j hj1 hjt` is real-analytic on a neighborhood of `Set.Ioo 0 1`. -/
theorem analyticOnNhd_wronskianR {t : ℕ} (c k l : Fin t → ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    AnalyticOnNhd ℝ (wronskianR c k l j hj1 hjt) (Set.Ioo 0 1) := by
  rw [wronskianR_eq_smoothWronskian_ite]; refine analyticOnNhd_smoothWronskian fun i ↦ ?_
  split_ifs <;> [exact analyticOnNhd_betaTerm _ _ _; exact analyticOnNhd_betaSum c k l]

/-- If `g : Fin m → ℝ → ℝ` is real-analytic and `ℝ`-linearly independent on `Set.Ioo a b`
(`a < b`), its smooth Wronskian does not vanish identically on `Set.Ioo a b`. -/
theorem exists_smoothWronskian_ne_zero_of_linearIndependent {m : ℕ} {a b : ℝ} (hab : a < b)
    {g : Fin m → ℝ → ℝ} (hg_an : ∀ i, AnalyticOnNhd ℝ (g i) (Set.Ioo a b))
    (hlin : LinearIndependent ℝ (fun i (x : Set.Ioo a b) ↦ g i x)) :
    ∃ x ∈ Set.Ioo a b, Real.smoothWronskian g x ≠ 0 := by
  induction m generalizing a b with
  | zero =>
    exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by rw [Real.smoothWronskian_zero]; norm_num⟩
  | succ n ih =>
    have hg0_not_zero : ¬ ∀ x ∈ Set.Ioo a b, g 0 x = 0 := fun hall ↦
      hlin.ne_zero 0 (funext fun x ↦ hall x.1 x.2)
    push Not at hg0_not_zero; obtain ⟨x₀, hx₀, hg0_x₀⟩ := hg0_not_zero
    obtain ⟨a', b', hx₀_ab', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem ((hg_an 0 x₀ hx₀).continuousAt.eventually_ne hg0_x₀) (isOpen_Ioo.mem_nhds hx₀))
    have hsub_ab : Set.Ioo a' b' ⊆ Set.Ioo a b := fun _ hy ↦ (hsub hy).2
    have hg0_ne : ∀ y ∈ Set.Ioo a' b', g 0 y ≠ 0 := fun _ hy ↦ (hsub hy).1
    have hlin' : LinearIndependent ℝ (fun i (x : Set.Ioo a' b') ↦ g i x) := by
      rw [Fintype.linearIndependent_iff] at hlin ⊢; intro w hw; refine hlin w ?_
      let h (y : ℝ) := ∑ i : Fin (n + 1), w i * g i y
      have hh_an : AnalyticOnNhd ℝ h (Set.Ioo a b) := fun y hy ↦
        Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ analyticAt_const.fun_mul (hg_an i y hy)
      have h_ev : h =ᶠ[𝓝 x₀] 0 := eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_ab') fun y hy ↦ by
        simpa only [h, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun hw ⟨y, hy⟩
      have h_zero := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_Ioo hx₀ h_ev
      ext y; simpa only [h, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        h_zero y.2
    have hq_an : ∀ j : Fin n, AnalyticOnNhd ℝ (Real.quotientDerivSystem g j) (Set.Ioo a' b') :=
      fun j y hy ↦ ((hg_an j.succ y (hsub_ab hy)).div (hg_an 0 y (hsub_ab hy)) (hg0_ne y hy)).deriv
    have hq_lin : LinearIndependent ℝ
        (fun (j : Fin n) (x : Set.Ioo a' b') ↦ Real.quotientDerivSystem g j x) := by
      rw [Fintype.linearIndependent_iff]; intro d hd
      let Q (y : ℝ) := ∑ j : Fin n, d j * (g j.succ y / g 0 y)
      have hterm_diff : ∀ y ∈ Set.Ioo a' b', ∀ j : Fin n,
          DifferentiableAt ℝ (fun t ↦ g j.succ t / g 0 t) y := fun y hy j ↦
        (hg_an j.succ y (hsub_ab hy)).differentiableAt.div
          (hg_an 0 y (hsub_ab hy)).differentiableAt (hg0_ne y hy)
      have hQ_diff : ∀ y ∈ Set.Ioo a' b', DifferentiableAt ℝ Q y := fun y hy ↦
        DifferentiableAt.fun_sum fun j _ ↦ (hterm_diff y hy j).const_mul (d j)
      have hQ_deriv : ∀ y ∈ Set.Ioo a' b', deriv Q y = 0 := fun y hy ↦ by
        have hdy : deriv Q y = ∑ j : Fin n, d j * Real.quotientDerivSystem g j y := by
          change deriv (fun t ↦ ∑ j : Fin n, d j * (g j.succ t / g 0 t)) y = _
          rw [deriv_fun_sum fun j _ ↦ (hterm_diff y hy j).const_mul (d j)]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [deriv_const_mul _ (hterm_diff y hy j), Real.quotientDerivSystem_apply]
        rw [hdy]
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
          congrFun hd ⟨y, hy⟩
      have hQ_slope : ∀ {u v : ℝ}, u < v → Set.Icc u v ⊆ Set.Ioo a' b' → Q u = Q v :=
        fun huv hsub_uv ↦ by
          obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope Q huv
            (fun z hz ↦ (hQ_diff z (hsub_uv hz)).continuousAt.continuousWithinAt)
            (fun z hz ↦ (hQ_diff z (hsub_uv (Ioo_subset_Icc_self hz))).differentiableWithinAt)
          rw [hQ_deriv ξ (hsub_uv (Ioo_subset_Icc_self hξ)), eq_comm, div_eq_zero_iff] at hslope
          linarith [hslope.resolve_right (sub_ne_zero.mpr huv.ne')]
      have hQ_const : ∀ y ∈ Set.Ioo a' b', Q y = Q x₀ := fun y hy ↦ by
        rcases lt_trichotomy y x₀ with hlt | rfl | hgt
        · exact hQ_slope hlt (Icc_subset_Ioo hy.1 hx₀_ab'.2)
        · rfl
        · exact (hQ_slope hgt (Icc_subset_Ioo hx₀_ab'.1 hy.2)).symm
      let w : Fin (n + 1) → ℝ := Fin.cons (-Q x₀) d
      have hw0 : (∑ i : Fin (n + 1), w i • fun (x : Set.Ioo a' b') ↦ g i x) = 0 := by
        ext ⟨y, hy⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fin.sum_univ_succ, w, Fin.cons_zero, Fin.cons_succ]
        have hmul : Q y * g 0 y = ∑ j : Fin n, d j * g j.succ y := by
          simp only [Q, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, div_mul_cancel₀ _ (hg0_ne y hy)]
        linarith [hmul, congrArg (· * g 0 y) (hQ_const y hy)]
      exact fun j ↦ by simpa [w] using Fintype.linearIndependent_iff.mp hlin' w hw0 j.succ
    obtain ⟨y, hy, hWy⟩ := ih (hx₀_ab'.1.trans hx₀_ab'.2) hq_an hq_lin
    refine ⟨y, hsub_ab hy, ?_⟩
    rw [Real.smoothWronskian_eq_pow_mul_quotientDeriv g
      (fun i ↦ (hg_an i y (hsub_ab hy)).contDiffAt.of_le le_top) (hg0_ne y hy)]
    exact mul_ne_zero (pow_ne_zero (n + 1) (hg0_ne y hy)) hWy

private lemma smoothWronskian_cast {m n : ℕ} (h : m = n) (u : Fin m → ℝ → ℝ) (x : ℝ) :
    Real.smoothWronskian (u ∘ Fin.cast h.symm) x = Real.smoothWronskian u x := by subst h; rfl

/-- Under linear independence on `Set.Ioo 0 1`, every `wronskianW` is not identically zero. -/
theorem exists_wronskianW_ne_zero {t : ℕ} {c k l : Fin t → ℝ}
    (hlin : LinearIndependent ℝ
      (fun (i : Fin t) (x : Set.Ioo (0 : ℝ) 1) ↦ betaTerm (c i) (k i) (l i) x))
    (j : ℕ) (hj : j ≤ t) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, wronskianW c k l j hj x ≠ 0 :=
  exists_smoothWronskian_ne_zero_of_linearIndependent zero_lt_one
    (fun _ ↦ analyticOnNhd_betaTerm _ _ _)
    (hlin.comp (fun i : Fin j ↦ ⟨i.1, lt_of_lt_of_le i.2 hj⟩)
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))

/-- Under linear independence on `Set.Ioo 0 1`, every `wronskianR` is not identically zero. -/
theorem exists_wronskianR_ne_zero {t : ℕ} {c k l : Fin t → ℝ}
    (hlin : LinearIndependent ℝ
      (fun (i : Fin t) (x : Set.Ioo (0 : ℝ) 1) ↦ betaTerm (c i) (k i) (l i) x))
    (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, wronskianR c k l j hj1 hjt x ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
  let u (i : Fin m) := betaTerm (c ⟨i.1, by omega⟩) (k ⟨i.1, by omega⟩) (l ⟨i.1, by omega⟩)
  let tup : Fin (m + 1) → ℝ → ℝ := Fin.snoc (α := fun _ ↦ ℝ → ℝ) u (betaSum c k l)
  have hR_eq : wronskianR c k l (m + 1) hj1 hjt = Real.smoothWronskian tup :=
    funext fun x ↦ smoothWronskian_cast (Nat.sub_add_cancel hj1) tup x
  rw [hR_eq]
  refine exists_smoothWronskian_ne_zero_of_linearIndependent zero_lt_one
    (fun i ↦ Fin.lastCases (by simpa [tup] using analyticOnNhd_betaSum c k l)
      (fun i ↦ by simpa [tup, u] using analyticOnNhd_betaTerm _ _ _) i) ?_
  rw [Fintype.linearIndependent_iff] at hlin ⊢; intro a ha
  let b (idx : Fin t) := (if h : idx.1 < m then a ⟨idx.1, by omega⟩ else 0) + a (Fin.last m)
  have hb : (∑ idx : Fin t, b idx • fun (x : Set.Ioo (0 : ℝ) 1) ↦
      betaTerm (c idx) (k idx) (l idx) x) = 0 := by
    ext ⟨x, hx⟩; have hax := congrFun ha ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hax ⊢
    rw [Fin.sum_univ_castSucc] at hax
    simp only [tup, Fin.snoc_castSucc, Fin.snoc_last, betaSum_apply] at hax
    have h1 : (∑ idx : Fin t, b idx * betaTerm (c idx) (k idx) (l idx) x) =
        (∑ idx : Fin t, if h : idx.1 < m then a ⟨idx.1, by omega⟩ *
          betaTerm (c idx) (k idx) (l idx) x else 0) +
        a (Fin.last m) * ∑ idx : Fin t, betaTerm (c idx) (k idx) (l idx) x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun idx _ ↦ by by_cases h : idx.1 < m <;> simp [b, h, add_mul]
    let fn (n : ℕ) := if hn : n < m then
      a ⟨n, by omega⟩ * betaTerm (c ⟨n, by omega⟩) (k ⟨n, by omega⟩) (l ⟨n, by omega⟩) x else 0
    have h2 : (∑ idx : Fin t, if h : idx.1 < m then a ⟨idx.1, by omega⟩ *
          betaTerm (c idx) (k idx) (l idx) x else 0) = ∑ i : Fin m, a i.castSucc * u i x := by
      rw [show (∑ idx : Fin t, if h : idx.1 < m then a ⟨idx.1, by omega⟩ *
            betaTerm (c idx) (k idx) (l idx) x else 0) = ∑ n ∈ Finset.range t, fn n by
          simpa [fn] using Fin.sum_univ_eq_sum_range fn t,
        show (∑ i : Fin m, a i.castSucc * u i x) = ∑ n ∈ Finset.range m, fn n by
          rw [← Fin.sum_univ_eq_sum_range fn m]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [fn, i.isLt, ↓reduceDIte, u]; rfl]
      exact (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ by
        simp [fn, Finset.mem_range.not.mp hn]).symm
    rw [h1, h2, hax]
  have hb0 := hlin b hb
  have hlast : a (Fin.last m) = 0 := by
    have hnt : ¬ t - 1 < m := by omega
    simpa [b, hnt] using hb0 ⟨t - 1, by omega⟩
  refine Fin.lastCases hlast fun i ↦ ?_
  have h0i : a ⟨i.1, by omega⟩ = 0 := by simpa [b, i.isLt, hlast] using hb0 ⟨i.1, by omega⟩
  exact h0i

/-! ### 3. Explicit Polynomial Factorization of `W_j` and Multiplicity Bound -/

/-- Recursive polynomial `p_{k, l, m}(X)` of degree at most `m` governing the `m`-th derivative of
`x ^ k * (1 - x) ^ l`. -/
noncomputable def derivPoly (k l : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 =>
      (Polynomial.C (k - m) * (1 - Polynomial.X) - Polynomial.C (l - m) * Polynomial.X) *
        derivPoly k l m +
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (derivPoly k l m)

@[simp] theorem derivPoly_zero (k l : ℝ) : derivPoly k l 0 = 1 := rfl

theorem derivPoly_succ (k l : ℝ) (m : ℕ) :
    derivPoly k l (m + 1) =
      (Polynomial.C (k - m) * (1 - Polynomial.X) - Polynomial.C (l - m) * Polynomial.X) *
        derivPoly k l m +
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (derivPoly k l m) := rfl

/-- `derivPoly k l m` has natural degree at most `m`. -/
theorem natDegree_derivPoly_le (k l : ℝ) (m : ℕ) : (derivPoly k l m).natDegree ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [derivPoly_succ]
    have h1x : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have hlin : (Polynomial.C (k - m) * (1 - Polynomial.X) -
          Polynomial.C (l - m) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le
          (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, zero_add]; exact h1x))
          (Polynomial.natDegree_mul_le.trans
            (by rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X])))
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · rcases m with _ | m'
      · simp
      · have hquad : (Polynomial.X * (1 - Polynomial.X) : Polynomial ℝ).natDegree ≤ 2 :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
        have hder : (Polynomial.derivative (derivPoly k l (m' + 1))).natDegree ≤ m' :=
          (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_of_le_add ih)
        exact Polynomial.natDegree_mul_le.trans (by omega)

/-- Exact polynomial factorization of the `m`-th iterated derivative of `betaTerm c k l` on
`Set.Ioo 0 1`. -/
theorem iteratedDeriv_betaTerm_eq (c k l : ℝ) (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv m (betaTerm c k l) x =
      c * x ^ (k - m) * (1 - x) ^ (l - m) * (derivPoly k l m).eval x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hev : iteratedDeriv m (betaTerm c k l) =ᶠ[𝓝 x]
        fun y ↦ c * y ^ (k - m) * (1 - y) ^ (l - m) * (derivPoly k l m).eval y :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ ih hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
    have hd1 : HasDerivAt (fun y : ℝ ↦ c * y ^ (k - m)) (c * ((k - m) * x ^ (k - m - 1))) x :=
      (Real.hasDerivAt_rpow_const (p := k - m) (Or.inl hx.1.ne')).const_mul c
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (l - m)) (-(l - m) * (1 - x) ^ (l - m - 1)) x :=
      ((Real.hasDerivAt_rpow_const (x := 1 - x) (p := l - m) (Or.inl h1x_pos.ne')).comp x
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x))).congr_deriv (by ring)
    rw [((hd1.fun_mul hd2).fun_mul ((derivPoly k l m).hasDerivAt x)).deriv, derivPoly_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_X, Nat.cast_add, Nat.cast_one]
    have hx_s : x ^ (k - (m : ℝ)) = x ^ (k - ((m : ℝ) + 1)) * x := by
      rw [show k - (m : ℝ) = (k - ((m : ℝ) + 1)) + 1 by ring, Real.rpow_add hx.1, Real.rpow_one]
    have h1x_s : (1 - x) ^ (l - (m : ℝ)) = (1 - x) ^ (l - ((m : ℝ) + 1)) * (1 - x) := by
      rw [show l - (m : ℝ) = (l - ((m : ℝ) + 1)) + 1 by ring, Real.rpow_add h1x_pos, Real.rpow_one]
    rw [show k - (m : ℝ) - 1 = k - ((m : ℝ) + 1) by ring,
      show l - (m : ℝ) - 1 = l - ((m : ℝ) + 1) by ring, hx_s, h1x_s]; ring

/-- The polynomial determinant `P(X) = det (c_i * derivPoly (k_i) (l_i) m)_{0 ≤ m, i < j}`
associated with a `j`-tuple of beta-monomial terms. -/
noncomputable def wronskianPoly {j : ℕ} (c k l : Fin j → ℝ) : Polynomial ℝ :=
  Matrix.det (Matrix.of fun (m i : Fin j) ↦ Polynomial.C (c i) * derivPoly (k i) (l i) m.1)

theorem wronskianPoly_def {j : ℕ} (c k l : Fin j → ℝ) :
    wronskianPoly c k l = Matrix.det (Matrix.of fun (m i : Fin j) ↦
      Polynomial.C (c i) * derivPoly (k i) (l i) m.1) := rfl

/-- `wronskianPoly c k l` has natural degree at most `j.choose 2`. -/
theorem natDegree_wronskianPoly_le {j : ℕ} (c k l : Fin j → ℝ) :
    (wronskianPoly c k l).natDegree ≤ j.choose 2 := by
  rw [wronskianPoly_def, Matrix.det_apply']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  dsimp only [Function.comp_apply, Matrix.of_apply]
  have hsign : ((↑↑(Equiv.Perm.sign σ) : Polynomial ℝ)).natDegree = 0 := by
    obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> rw [h] <;> simp
  refine Polynomial.natDegree_mul_le.trans ?_; rw [hsign, zero_add]
  have haux : ∀ s : Finset (Fin j),
      (∏ i ∈ s, Polynomial.C (c i) * derivPoly (k i) (l i) (σ i).1).natDegree ≤
        ∑ i ∈ s, (σ i).1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, zero_add]; exact natDegree_derivPoly_le _ _ _)) ih)
  rw [Nat.choose_two_right]
  exact (haux Finset.univ).trans (by rw [Equiv.sum_comp σ (fun m : Fin j ↦ m.1),
    Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ n) j, Finset.sum_range_id])

/-- Explicit beta-polynomial factorization of the smooth Wronskian of any `j`-tuple of
`betaTerm`s on `Set.Ioo 0 1`. -/
theorem smoothWronskian_betaTerm_eq_wronskianPoly {j : ℕ} (c k l : Fin j → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.smoothWronskian (fun i : Fin j ↦ betaTerm (c i) (k i) (l i)) x =
      x ^ ((∑ i : Fin j, k i) - (j.choose 2 : ℕ)) *
        (1 - x) ^ ((∑ i : Fin j, l i) - (j.choose 2 : ℕ)) * (wronskianPoly c k l).eval x := by
  rcases j with _ | j; · simp [wronskianPoly_def]
  · have hx_pos : 0 < x := hx.1; have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
    let Pentry : Fin (j + 1) → Fin (j + 1) → ℝ :=
      fun m i ↦ c i * (derivPoly (k i) (l i) m.1).eval x
    have heval_det : (wronskianPoly c k l).eval x = (Matrix.of Pentry).det := by
      rw [wronskianPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext m i; simp [Pentry]
    let rowScale : Fin (j + 1) → ℝ := fun m ↦ (x * (1 - x)) ^ (j - m.1)
    let colScale : Fin (j + 1) → ℝ := fun i ↦ x ^ (k i - (j : ℝ)) * (1 - x) ^ (l i - (j : ℝ))
    have hmat : Real.smoothWronskianMatrix (fun i : Fin (j + 1) ↦ betaTerm (c i) (k i) (l i)) x =
        Matrix.of fun m i ↦ colScale i *
          (Matrix.of fun m' i' ↦ rowScale m' * Pentry m' i') m i := by
      ext m i; rw [Real.smoothWronskianMatrix_apply, iteratedDeriv_betaTerm_eq _ _ _ _ hx]
      simp only [Matrix.of_apply, colScale, rowScale, Pentry]
      have hmi : m.1 ≤ j := Nat.le_of_lt_succ m.2
      have hsplit : ∀ {b : ℝ} (_ : 0 < b) (e : ℝ),
          b ^ (e - (m.1 : ℝ)) = b ^ (e - (j : ℝ)) * b ^ (j - m.1) := fun hb e ↦ by
        rw [show e - (m.1 : ℝ) = (e - (j : ℝ)) + ((j - m.1 : ℕ) : ℝ) by rw [Nat.cast_sub hmi]; ring,
          Real.rpow_add hb, Real.rpow_natCast]
      rw [hsplit hx_pos (k i), hsplit h1x_pos (l i), mul_pow]; ring
    have hdet_row : (Matrix.of fun m' i' ↦ rowScale m' * Pentry m' i').det =
        (∏ m : Fin (j + 1), rowScale m) * (Matrix.of Pentry).det := by
      simpa only [Matrix.of_apply] using Matrix.det_mul_column rowScale (Matrix.of Pentry)
    rw [Real.smoothWronskian_def, hmat, Matrix.det_mul_row, hdet_row, ← heval_det, ← mul_assoc]
    congr 1
    have hsum_row : (∑ m : Fin (j + 1), (j - m.1)) = (j + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel,
        Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ j - n) (j + 1)]
      simpa only [Nat.add_sub_cancel, Finset.sum_range_id, mul_comm (j + 1) j] using
        Finset.sum_range_reflect (fun n : ℕ ↦ n) (j + 1)
    have hprod_row : (∏ m : Fin (j + 1), rowScale m) =
        x ^ (((j + 1).choose 2 : ℕ) : ℝ) * (1 - x) ^ (((j + 1).choose 2 : ℕ) : ℝ) := by
      dsimp only [rowScale]
      rw [Finset.prod_pow_eq_pow_sum, hsum_row, mul_pow, Real.rpow_natCast, Real.rpow_natCast]
    have hrpow_prod : ∀ {b : ℝ} (_ : 0 < b) (e : Fin (j + 1) → ℝ),
        (∏ i : Fin (j + 1), b ^ e i) = b ^ (∑ i : Fin (j + 1), e i) := fun {b} hb e ↦ by
      have haux : ∀ s : Finset (Fin (j + 1)), (∏ i ∈ s, b ^ e i) = b ^ (∑ i ∈ s, e i) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hb]
      exact haux Finset.univ
    have h2choose : 2 * (((j + 1).choose 2 : ℕ) : ℝ) = ((j + 1 : ℝ) * (j : ℝ)) :=
      mod_cast (by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (j + 1)).two_dvd :
          2 * (j + 1).choose 2 = (j + 1) * j)
    have hcomb : ∀ {b : ℝ} (_ : 0 < b) (e : Fin (j + 1) → ℝ),
        b ^ (∑ i : Fin (j + 1), (e i - (j : ℝ))) * b ^ (((j + 1).choose 2 : ℕ) : ℝ) =
          b ^ ((∑ i : Fin (j + 1), e i) - (((j + 1).choose 2 : ℕ) : ℝ)) := fun hb e ↦ by
      rw [← Real.rpow_add hb]; congr 1; rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]; linarith [h2choose]
    simp only [colScale, Finset.prod_mul_distrib, hrpow_prod hx_pos, hrpow_prod h1x_pos, hprod_row]
    rw [mul_mul_mul_comm, hcomb hx_pos k, hcomb h1x_pos l]

private lemma analyticAt_polyEval (p : Polynomial ℝ) (x : ℝ) :
    AnalyticAt ℝ (fun y ↦ p.eval y) x := by
  induction p using Polynomial.induction_on with
  | C a => simpa only [Polynomial.eval_C] using analyticAt_const
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.fun_add hq
  | monomial n a ih =>
    have hfun : (fun y ↦ (Polynomial.C a * Polynomial.X ^ (n + 1)).eval y) =
        fun y ↦ (Polynomial.C a * Polynomial.X ^ n).eval y * y := by
      ext y; simp [pow_succ, ← mul_assoc]
    rw [hfun]; exact ih.fun_mul analyticAt_id
private lemma analyticOrderNatAt_polyEval_eq_rootMultiplicity {p : Polynomial ℝ} (hp : p ≠ 0)
    (x : ℝ) : analyticOrderNatAt (fun y ↦ p.eval y) x = p.rootMultiplicity x := by
  obtain ⟨q, hpq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  have hqx : q.eval x ≠ 0 := by rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hndvd
  have hord : analyticOrderAt (fun y ↦ p.eval y) x = (p.rootMultiplicity x : ℕ∞) := by
    rw [(analyticAt_polyEval p x).analyticOrderAt_eq_natCast]
    refine ⟨fun y ↦ q.eval y, analyticAt_polyEval q x, hqx, Eventually.of_forall fun y ↦ ?_⟩
    conv_lhs => rw [hpq]
    simp [smul_eq_mul]
  simp [analyticOrderNatAt, hord]
private lemma finsum_rootMultiplicity_le_natDegree (p : Polynomial ℝ) (S : Set ℝ) :
    (∑ᶠ x ∈ S, p.rootMultiplicity x) ≤ p.natDegree := by
  classical
  by_cases hp : p = 0; · subst hp; simp
  · rw [finsum_mem_eq_sum_of_subset _ (t := p.roots.toFinset.filter (· ∈ S))
      (fun x hx ↦ Finset.mem_coe.mpr <| Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr
          ((Polynomial.rootMultiplicity_pos hp).mp
            (Nat.pos_of_ne_zero (Function.mem_support.mp hx.2)))), hx.1⟩)
      (fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)]
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans <|
      (Finset.sum_congr rfl fun _ _ ↦ (Polynomial.count_roots p).symm).trans_le <|
      (Multiset.toFinset_sum_count_eq p.roots).trans_le (Polynomial.card_roots' p)
private lemma wronskianPoly_prefix_ne_zero {t : ℕ} {c k l : Fin t → ℝ} {j : ℕ} {hj : j ≤ t}
    (hne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, wronskianW c k l j hj x ≠ 0) :
    wronskianPoly (fun i : Fin j ↦ c ⟨i.1, lt_of_lt_of_le i.2 hj⟩)
      (fun i : Fin j ↦ k ⟨i.1, lt_of_lt_of_le i.2 hj⟩)
      (fun i : Fin j ↦ l ⟨i.1, lt_of_lt_of_le i.2 hj⟩) ≠ 0 := by
  rintro hP0; obtain ⟨x₀, hx₀, hWx₀⟩ := hne; apply hWx₀
  rw [wronskianW_apply, smoothWronskian_betaTerm_eq_wronskianPoly _ _ _ hx₀, hP0]; simp

/-- Non-identically-zero `wronskianW` has finitely many zeros in `Set.Ioo 0 1`. -/
theorem finite_zeros_wronskianW {t : ℕ} {c k l : Fin t → ℝ} {j : ℕ} {hj : j ≤ t}
    (hne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, wronskianW c k l j hj x ≠ 0) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | wronskianW c k l j hj x = 0}.Finite := by
  let c' (i : Fin j) := c ⟨i.1, lt_of_lt_of_le i.2 hj⟩
  let k' (i : Fin j) := k ⟨i.1, lt_of_lt_of_le i.2 hj⟩
  let l' (i : Fin j) := l ⟨i.1, lt_of_lt_of_le i.2 hj⟩
  refine ((wronskianPoly c' k' l').roots.toFinset.finite_toSet).subset fun x ⟨hx_mem, hWx0⟩ ↦ ?_
  rw [wronskianW_apply, smoothWronskian_betaTerm_eq_wronskianPoly c' k' l' hx_mem] at hWx0
  have hpow_ne : x ^ ((∑ i : Fin j, k' i) - (j.choose 2 : ℕ)) *
      (1 - x) ^ ((∑ i : Fin j, l' i) - (j.choose 2 : ℕ)) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hx_mem.1 _).ne'
      (Real.rpow_pos_of_pos (sub_pos.mpr hx_mem.2) _).ne'
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (wronskianPoly_prefix_ne_zero hne)).mpr
    ((mul_eq_zero.mp hWx0).resolve_left hpow_ne))

/-- At `j = 0`, `multiplicitySumOnIoo (wronskianW c k l 0 hj)` vanishes. -/
@[simp] theorem multiplicitySumOnIoo_wronskianW_zero {t : ℕ} (c k l : Fin t → ℝ) (hj : 0 ≤ t) :
    multiplicitySumOnIoo (wronskianW c k l 0 hj) = 0 := by
  rw [multiplicitySumOnIoo_def]
  exact TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero fun _ _ ↦ by simp

/-- Non-identically-zero `wronskianW` has multiplicity sum at most `j.choose 2` on `(0, 1)`. -/
theorem multiplicitySumOnIoo_wronskianW_le {t : ℕ} {c k l : Fin t → ℝ} {j : ℕ} {hj : j ≤ t}
    (hne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, wronskianW c k l j hj x ≠ 0) :
    multiplicitySumOnIoo (wronskianW c k l j hj) ≤ j.choose 2 := by
  let c' (i : Fin j) := c ⟨i.1, lt_of_lt_of_le i.2 hj⟩
  let k' (i : Fin j) := k ⟨i.1, lt_of_lt_of_le i.2 hj⟩
  let l' (i : Fin j) := l ⟨i.1, lt_of_lt_of_le i.2 hj⟩
  let P : Polynomial ℝ := wronskianPoly c' k' l'
  have hP_ne : P ≠ 0 := wronskianPoly_prefix_ne_zero hne
  have hcongr : Set.EqOn (fun x ↦ analyticOrderNatAt (wronskianW c k l j hj) x)
      (fun x ↦ P.rootMultiplicity x) (Set.Ioo (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only
    let u (y : ℝ) := y ^ ((∑ i : Fin j, k' i) - (j.choose 2 : ℕ)) *
      (1 - y) ^ ((∑ i : Fin j, l' i) - (j.choose 2 : ℕ))
    have hu_an : AnalyticAt ℝ u x := (analyticAt_rpow_const analyticAt_id hx.1).fun_mul
      (analyticAt_rpow_const (analyticAt_const.fun_sub analyticAt_id) (sub_pos.mpr hx.2))
    have hu_ne : u x ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos hx.1 _).ne'
      (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _).ne'
    have hev : wronskianW c k l j hj =ᶠ[𝓝 x] u * (fun y ↦ P.eval y) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦
        smoothWronskian_betaTerm_eq_wronskianPoly c' k' l' hy
    have hord : analyticOrderAt (wronskianW c k l j hj) x =
        analyticOrderAt (fun y ↦ P.eval y) x := by
      rw [analyticOrderAt_congr hev, analyticOrderAt_mul hu_an (analyticAt_polyEval P x),
        hu_an.analyticOrderAt_eq_zero.mpr hu_ne, zero_add]
    rw [← analyticOrderNatAt_polyEval_eq_rootMultiplicity hP_ne x]; simp [analyticOrderNatAt, hord]
  rw [multiplicitySumOnIoo_def, finsum_mem_congr rfl hcongr]
  exact (finsum_rootMultiplicity_le_natDegree P _).trans (natDegree_wronskianPoly_le c' k' l')

/-! ### 4. Sylvester/Pólya Identity, Voorhoeve–Van der Poorten Zero Bound, and Recursion -/

private lemma smoothWronskian_two_mul_left {h f g : ℝ → ℝ} {x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Real.smoothWronskian ![fun t ↦ h t * f t, fun t ↦ h t * g t] x =
      (h x) ^ 2 * Real.smoothWronskian ![f, g] x := by
  rw [Real.smoothWronskian_two, Real.smoothWronskian_two,
    (hh.hasDerivAt.fun_mul hf.hasDerivAt).deriv, (hh.hasDerivAt.fun_mul hg.hasDerivAt).deriv]
  ring
private lemma smoothWronskian_congr_nhds {n : ℕ} {u v : Fin n → ℝ → ℝ} {x : ℝ}
    (h : ∀ i, u i =ᶠ[𝓝 x] v i) : Real.smoothWronskian u x = Real.smoothWronskian v x := by
  rw [Real.smoothWronskian_def, Real.smoothWronskian_def]; congr 1; ext m i
  rw [Real.smoothWronskianMatrix_apply, Real.smoothWronskianMatrix_apply,
    (h i).iteratedDeriv_eq m.1]
private lemma smoothWronskian_zero_of_zero_eventuallyEq_zero {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ}
    {x : ℝ} (h0 : u 0 =ᶠ[𝓝 x] 0) : Real.smoothWronskian u x = 0 := by
  rw [Real.smoothWronskian_def]; refine Matrix.det_eq_zero_of_column_eq_zero 0 fun m ↦ ?_
  rw [Real.smoothWronskianMatrix_apply, h0.iteratedDeriv_eq m.1]
  change iteratedDeriv m.1 (fun _ : ℝ ↦ (0 : ℝ)) x = 0; rw [iteratedDeriv_const]; simp
local notation "snocFn" => Fin.snoc (α := fun _ ↦ ℝ → ℝ)
private lemma quotientDerivSystem_snoc {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) (g : ℝ → ℝ) :
    Real.quotientDerivSystem (snocFn u g) =
      snocFn (Real.quotientDerivSystem u) (fun x ↦ deriv (fun t ↦ g t / u 0 t) x) := by
  ext j x; rw [Real.quotientDerivSystem_apply]
  have h0 : snocFn u g 0 = u 0 := Fin.snoc_castSucc (α := fun _ ↦ ℝ → ℝ) g u (0 : Fin (n + 1))
  rw [h0]; refine Fin.lastCases (by simp [Fin.succ_last]) (fun i ↦ ?_) j
  rw [show (Fin.castSucc i).succ = Fin.castSucc i.succ from Fin.ext rfl,
    Fin.snoc_castSucc, Fin.snoc_castSucc, Real.quotientDerivSystem_apply]

/-- **Sylvester/Pólya identity for smooth Wronskians**: for any analytic functions
`u : Fin n → ℝ → ℝ` and `g₁, g₂ : ℝ → ℝ` on an open set `U ⊆ ℝ`,
`W(W(u, g₁), W(u, g₂)) = W(u) * W(u, g₁, g₂)` on `U`. -/
theorem smoothWronskian_sylvester {n : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {u : Fin n → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}
    (hu : ∀ i, AnalyticOnNhd ℝ (u i) U) (hg₁ : AnalyticOnNhd ℝ g₁ U)
    (hg₂ : AnalyticOnNhd ℝ g₂ U) {x : ℝ} (hx : x ∈ U) :
    Real.smoothWronskian
        ![Real.smoothWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ) u g₁),
          Real.smoothWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ) u g₂)] x =
      Real.smoothWronskian u x * Real.smoothWronskian
        (Fin.snoc (α := fun _ ↦ ℝ → ℝ) (Fin.snoc (α := fun _ ↦ ℝ → ℝ) u g₁) g₂) x := by
  induction n generalizing U g₁ g₂ x with
  | zero =>
    have hs : ∀ g : ℝ → ℝ, Real.smoothWronskian (snocFn u g) = g :=
      fun g ↦ by ext y; rw [Real.smoothWronskian_one]; rfl
    have hs12 : snocFn (snocFn u g₁) g₂ = ![g₁, g₂] := by ext i y; fin_cases i <;> rfl
    rw [hs g₁, hs g₂, hs12, Real.smoothWronskian_zero, one_mul]
  | succ m ih =>
    have hsnoc_an : ∀ {g : ℝ → ℝ}, AnalyticOnNhd ℝ g U →
        ∀ i : Fin (m + 2), AnalyticOnNhd ℝ (snocFn u g i) U :=
      fun hg i ↦ Fin.lastCases (by simpa using hg) (fun j ↦ by simpa using hu j) i
    have hsnoc2_an : ∀ i : Fin (m + 3), AnalyticOnNhd ℝ (snocFn (snocFn u g₁) g₂ i) U :=
      fun i ↦ Fin.lastCases (by simpa using hg₂) (fun j ↦ by simpa using hsnoc_an hg₁ j) i
    have hsnoc0 : ∀ g : ℝ → ℝ, snocFn u g 0 = u 0 :=
      fun g ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ → ℝ) g u 0
    have h_at_ne : ∀ y ∈ U, u 0 y ≠ 0 →
        Real.smoothWronskian ![Real.smoothWronskian (snocFn u g₁),
          Real.smoothWronskian (snocFn u g₂)] y =
          Real.smoothWronskian u y * Real.smoothWronskian (snocFn (snocFn u g₁) g₂) y := by
      intro y hy hy0
      obtain ⟨W, hW_sub, hW_open, hyW⟩ := mem_nhds_iff.mp
        (inter_mem ((hu 0 y hy).continuousAt.eventually_ne hy0) (hU.mem_nhds hy))
      have hWU : W ⊆ U := fun _ hz ↦ (hW_sub hz).2
      have hu0W : ∀ z ∈ W, u 0 z ≠ 0 := fun _ hz ↦ (hW_sub hz).1
      let u' := Real.quotientDerivSystem u
      let g₁' (z : ℝ) := deriv (fun t ↦ g₁ t / u 0 t) z
      let g₂' (z : ℝ) := deriv (fun t ↦ g₂ t / u 0 t) z
      have hq_an : ∀ {g : ℝ → ℝ}, AnalyticOnNhd ℝ g U →
          AnalyticOnNhd ℝ (fun z ↦ deriv (fun t ↦ g t / u 0 t) z) W :=
        fun hg z hz ↦ ((hg z (hWU hz)).div (hu 0 z (hWU hz)) (hu0W z hz)).deriv
      have hu'_an : ∀ i, AnalyticOnNhd ℝ (u' i) W := fun i ↦ hq_an (hu i.succ)
      have hev_snoc : ∀ {g : ℝ → ℝ} (_ : AnalyticOnNhd ℝ g U), Real.smoothWronskian (snocFn u g)
          =ᶠ[𝓝 y] fun z ↦ (u 0 z) ^ (m + 2) * Real.smoothWronskian
            (snocFn u' (fun w ↦ deriv (fun t ↦ g t / u 0 t) w)) z :=
        fun hg ↦ eventually_of_mem (hW_open.mem_nhds hyW) fun z hz ↦ by
          rw [Real.smoothWronskian_eq_pow_mul_quotientDeriv _
            (fun i ↦ (hsnoc_an hg i z (hWU hz)).contDiffAt.of_le le_top)
            (by rw [hsnoc0]; exact hu0W z hz), quotientDerivSystem_snoc, hsnoc0]
      have hLHS : Real.smoothWronskian
          ![Real.smoothWronskian (snocFn u g₁), Real.smoothWronskian (snocFn u g₂)] y =
          ((u 0 y) ^ (m + 2)) ^ 2 * Real.smoothWronskian
            ![Real.smoothWronskian (snocFn u' g₁'), Real.smoothWronskian (snocFn u' g₂')] y := by
        rw [smoothWronskian_congr_nhds (v := ![fun z ↦ (u 0 z) ^ (m + 2) *
            Real.smoothWronskian (snocFn u' g₁') z, fun z ↦ (u 0 z) ^ (m + 2) *
            Real.smoothWronskian (snocFn u' g₂') z]) fun k ↦ by
          fin_cases k <;> [exact hev_snoc hg₁; exact hev_snoc hg₂]]
        exact smoothWronskian_two_mul_left (((hu 0 y hy).fun_pow (m + 2)).differentiableAt)
          ((analyticAt_smoothWronskian fun i ↦ Fin.lastCases (by simpa using hq_an hg₁ y hyW)
            (fun j ↦ by simpa using hu'_an j y hyW) i).differentiableAt)
          ((analyticAt_smoothWronskian fun i ↦ Fin.lastCases (by simpa using hq_an hg₂ y hyW)
            (fun j ↦ by simpa using hu'_an j y hyW) i).differentiableAt)
      have hWu := Real.smoothWronskian_eq_pow_mul_quotientDeriv u
        (fun i ↦ (hu i y hy).contDiffAt.of_le le_top) hy0
      have h00 : snocFn (snocFn u g₁) g₂ 0 = u 0 :=
        (Fin.snoc_castSucc (α := fun _ ↦ ℝ → ℝ) g₂ _ 0).trans (hsnoc0 g₁)
      have hWu12 : Real.smoothWronskian (snocFn (snocFn u g₁) g₂) y =
          (u 0 y) ^ (m + 3) * Real.smoothWronskian (snocFn (snocFn u' g₁') g₂') y := by
        rw [Real.smoothWronskian_eq_pow_mul_quotientDeriv _
          (fun i ↦ (hsnoc2_an i y hy).contDiffAt.of_le le_top) (by rwa [h00]),
          quotientDerivSystem_snoc, quotientDerivSystem_snoc, hsnoc0]; rfl
      rw [hLHS, ih hW_open hu'_an (hq_an hg₁) (hq_an hg₂) hyW, hWu, hWu12]; ring
    rcases (hu 0 x hx).eventually_eq_zero_or_eventually_ne_zero with h0_ev | hne_ev
    · obtain ⟨V, hV_zero, hV_open, hxV⟩ := eventually_nhds_iff.mp h0_ev
      have hev0 : ∀ g : ℝ → ℝ, Real.smoothWronskian (snocFn u g) =ᶠ[𝓝 x] 0 := fun g ↦
        eventually_of_mem (hV_open.mem_nhds hxV) fun z hz ↦
          smoothWronskian_zero_of_zero_eventuallyEq_zero <|
            eventually_of_mem (hV_open.mem_nhds hz) fun w hw ↦ by rw [hsnoc0]; exact hV_zero w hw
      rw [smoothWronskian_congr_nhds (v := ![0, 0]) fun k ↦ by
          fin_cases k <;> [exact hev0 g₁; exact hev0 g₂],
        Real.smoothWronskian_two, smoothWronskian_zero_of_zero_eventuallyEq_zero h0_ev]; simp
    · let lhs := Real.smoothWronskian
        ![Real.smoothWronskian (snocFn u g₁), Real.smoothWronskian (snocFn u g₂)]
      let rhs (z : ℝ) := Real.smoothWronskian u z * Real.smoothWronskian (snocFn (snocFn u g₁) g₂) z
      have hlhs_an : AnalyticAt ℝ lhs x := analyticAt_smoothWronskian fun k ↦ by
        fin_cases k <;> [exact analyticAt_smoothWronskian fun i ↦ hsnoc_an hg₁ i x hx;
          exact analyticAt_smoothWronskian fun i ↦ hsnoc_an hg₂ i x hx]
      have hrhs_an : AnalyticAt ℝ rhs x := (analyticAt_smoothWronskian fun i ↦ hu i x hx).fun_mul
        (analyticAt_smoothWronskian fun i ↦ hsnoc2_an i x hx)
      have hev_punc : lhs =ᶠ[𝓝[≠] x] rhs := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hx), hne_ev]
          with z hzU hz0; exact h_at_ne z hzU hz0
      exact tendsto_nhds_unique_of_eventuallyEq
        hlhs_an.continuousAt.continuousWithinAt hrhs_an.continuousAt.continuousWithinAt hev_punc

/-- Specialization of the Sylvester/Pólya identity to `wronskianW` and `wronskianR`:
for `1 ≤ j` and `j + 1 ≤ t`, `W(W_j, R_j) = W_{j-1} * R_{j+1}` on `Set.Ioo 0 1`. -/
theorem smoothWronskian_wronskianW_wronskianR {t : ℕ} (c k l : Fin t → ℝ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjt : j + 1 ≤ t) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.smoothWronskian
        ![wronskianW c k l j (by omega), wronskianR c k l j hj1 (by omega)] x =
      wronskianW c k l (j - 1) (by omega) x * wronskianR c k l (j + 1) (by omega) hjt x := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
  let u (i : Fin m) := betaTerm (c ⟨i.1, by omega⟩) (k ⟨i.1, by omega⟩) (l ⟨i.1, by omega⟩)
  let g₁ := betaTerm (c ⟨m, by omega⟩) (k ⟨m, by omega⟩) (l ⟨m, by omega⟩)
  let g₂ := betaSum c k l
  have hWj : wronskianW c k l (m + 1) (by omega) = Real.smoothWronskian (snocFn u g₁) := by
    rw [wronskianW_def]; congr 1; ext i
    exact Fin.lastCases (by simp only [g₁, Fin.snoc_last]; rfl)
      (fun _ ↦ by simp only [u, Fin.snoc_castSucc]; rfl) i
  have hRj : wronskianR c k l (m + 1) hj1 (by omega) = Real.smoothWronskian (snocFn u g₂) :=
    funext fun y ↦ smoothWronskian_cast (Nat.sub_add_cancel hj1) (snocFn u g₂) y
  have hRsucc : wronskianR c k l (m + 1 + 1) (by omega) hjt =
      Real.smoothWronskian (snocFn (snocFn u g₁) g₂) := by
    ext y; rw [wronskianR_apply]
    refine (smoothWronskian_cast (Nat.sub_add_cancel (by omega : 1 ≤ m + 1 + 1)) (snocFn
      (fun i : Fin (m + 1) ↦ betaTerm (c ⟨i.1, by omega⟩) (k ⟨i.1, by omega⟩) (l ⟨i.1, by omega⟩))
      g₂) y).trans ?_
    congr 1; ext i
    refine Fin.lastCases (by rw [show Fin.last (m + 1 + 1 - 1) = Fin.last (m + 1) from rfl]; simp)
      (fun j₀ ↦ ?_) i
    simp only [Fin.snoc_castSucc]
    exact Fin.lastCases (by simp only [g₁, Fin.snoc_last]; rfl)
      (fun _ ↦ by simp only [u, Fin.snoc_castSucc]; rfl) j₀
  have hWprev : wronskianW c k l (m + 1 - 1) (by omega) = Real.smoothWronskian u := rfl
  rw [hWj, hRj, hRsucc, hWprev]
  exact smoothWronskian_sylvester isOpen_Ioo (fun _ ↦ analyticOnNhd_betaTerm _ _ _)
    (analyticOnNhd_betaTerm _ _ _) (analyticOnNhd_betaSum c k l) hx

private lemma analyticOrderAt_ne_top_and_pos_of_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f (Set.Ioo a b)) (hf_ne : ∃ x ∈ Set.Ioo a b, f x ≠ 0) :
    (∀ z ∈ Set.Ioo a b, analyticOrderAt f z ≠ ⊤) ∧
      (∀ z ∈ Set.Ioo a b, f z = 0 → 1 ≤ analyticOrderNatAt f z) := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hf_ne
  have htop : ∀ z ∈ Set.Ioo a b, analyticOrderAt f z ≠ ⊤ := fun z hz ↦
    hf_an.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_Ioo hx₀ hz
      (by simp [(hf_an x₀ hx₀).analyticOrderAt_eq_zero.mpr hfx₀])
  refine ⟨htop, fun z hz hfz0 ↦ ?_⟩
  have : analyticOrderNatAt f z ≠ 0 := by
    simp [analyticOrderNatAt, ENat.toNat_eq_zero,
      (hf_an z hz).analyticOrderAt_ne_zero.mpr hfz0, htop z hz]
  omega

private lemma support_analyticOrderNatAt_finite {S : Set ℝ} {f : ℝ → ℝ}
    (hf : {x ∈ S | f x = 0}.Finite) :
    (S ∩ Function.support (analyticOrderNatAt f)).Finite :=
  hf.subset fun _ ⟨hx, hs⟩ ↦
    ⟨hx, apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hs)⟩
private lemma finsum_analyticOrderNatAt_eq_sum {S : Set ℝ} {f : ℝ → ℝ}
    (hf : {x ∈ S | f x = 0}.Finite) :
    (∑ᶠ x ∈ S, analyticOrderNatAt f x) = ∑ x ∈ hf.toFinset, analyticOrderNatAt f x :=
  finsum_mem_eq_sum_of_subset _
    (fun _ hx ↦ Finset.mem_coe.mpr <| hf.mem_toFinset.mpr
      ⟨hx.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hx.2)⟩)
    (fun _ hx ↦ (hf.mem_toFinset.mp (Finset.mem_coe.mp hx)).1)
private lemma exists_rolle_finset {a b : ℝ} {q : ℝ → ℝ} (hq_an : AnalyticOnNhd ℝ q (Set.Ioo a b))
    (S : Finset ℝ) (hS_sub : ↑S ⊆ Set.Ioo a b) (hq0 : ∀ x ∈ S, q x = 0) :
    ∃ R : Finset ℝ, R.card = S.card - 1 ∧ Disjoint S R ∧
      (∀ y ∈ R, y ∈ Set.Ioo a b ∧ deriv q y = 0) := by
  classical
  let k := S.card; let z : Fin k ↪o ℝ := S.orderEmbOfFin rfl
  have hz_mem : ∀ i : Fin k, z i ∈ Set.Ioo a b := fun i ↦ hS_sub (S.orderEmbOfFin_mem rfl i)
  have hqz : ∀ i : Fin k, q (z i) = 0 := fun i ↦ hq0 _ (S.orderEmbOfFin_mem rfl i)
  choose r hr_mem hr_deriv using fun j : Fin (k - 1) ↦
    exists_deriv_eq_zero
      (z.strictMono (show (⟨j.1, by omega⟩ : Fin k) < ⟨j.1 + 1, by omega⟩ by simp))
      (fun t ht ↦
        (hq_an t (Icc_subset_Ioo (hz_mem _).1 (hz_mem _).2 ht)).continuousAt.continuousWithinAt)
      ((hqz _).trans (hqz _).symm)
  have hr_inj : Function.Injective r := StrictMono.injective fun i₁ i₂ hlt ↦ by
    have := z.monotone (show (⟨i₁.1 + 1, by omega⟩ : Fin k) ≤ ⟨i₂.1, by omega⟩ by simp; omega)
    linarith [(hr_mem i₁).2, (hr_mem i₂).1]
  refine ⟨Finset.univ.image r, by rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin],
    Finset.disjoint_left.mpr fun y hyS hyR ↦ ?_, fun y hyR ↦ ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyR
    obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨r j, hyS⟩
    have hzi : z i = r j := congrArg Subtype.val hi
    rcases le_or_gt i.1 j.1 with hle | hgt
    · have : z i ≤ z ⟨j.1, by omega⟩ := z.monotone hle; linarith [(hr_mem j).1]
    · have : z ⟨j.1 + 1, by omega⟩ ≤ z i := z.monotone (show j.1 + 1 ≤ i.1 by omega)
      linarith [(hr_mem j).2]
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyR
    exact ⟨Ioo_subset_Ioo (hz_mem _).1.le (hz_mem _).2.le (hr_mem j), hr_deriv j⟩
private lemma finsum_analyticOrderNatAt_le_of_forall_ne_zero {a b : ℝ} (hab : a < b)
    {w g : ℝ → ℝ} (hw_an : AnalyticOnNhd ℝ w (Set.Ioo a b))
    (hg_an : AnalyticOnNhd ℝ g (Set.Ioo a b)) (hg_ne : ∃ x ∈ Set.Ioo a b, g x ≠ 0)
    (hw_nz : ∀ x ∈ Set.Ioo a b, w x ≠ 0)
    (hW_fin : {x ∈ Set.Ioo a b | Real.smoothWronskian ![w, g] x = 0}.Finite) :
    {x ∈ Set.Ioo a b | g x = 0}.Finite ∧
      (∑ᶠ x ∈ Set.Ioo a b, analyticOrderNatAt g x) ≤
        (∑ᶠ x ∈ Set.Ioo a b, analyticOrderNatAt (Real.smoothWronskian ![w, g]) x) + 1 := by
  classical
  let I : Set ℝ := Set.Ioo a b
  have hW_ne : ∃ x ∈ I, Real.smoothWronskian ![w, g] x ≠ 0 := by
    by_contra hall; push Not at hall
    exact Set.Ioo_infinite hab (hW_fin.subset fun x hx ↦ ⟨hx, hall x hx⟩)
  let q : ℝ → ℝ := fun x ↦ g x / w x
  have hq_an : AnalyticOnNhd ℝ q I := fun x hx ↦ (hg_an x hx).div (hw_an x hx) (hw_nz x hx)
  have hq_ne : ∃ x ∈ I, q x ≠ 0 :=
    let ⟨x₀, hx₀, hgx₀⟩ := hg_ne; ⟨x₀, hx₀, div_ne_zero hgx₀ (hw_nz x₀ hx₀)⟩
  have hq_deriv_zero : ∀ x ∈ I, deriv q x = 0 ↔ Real.smoothWronskian ![w, g] x = 0 := fun x hx ↦ by
    rw [Real.deriv_div_eq_smoothWronskian (hw_an x hx).differentiableAt
      (hg_an x hx).differentiableAt (hw_nz x hx), div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right (pow_ne_zero 2 (hw_nz x hx)), fun h ↦ Or.inl h⟩
  let ZW : Finset ℝ := hW_fin.toFinset
  have hg_fin : {x ∈ I | g x = 0}.Finite := by
    by_contra hg_inf
    obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hg_inf (ZW.card + 2)
    obtain ⟨R, hR_card, _, hR_mem⟩ := exists_rolle_finset hq_an S
      (fun x hx ↦ (hS_sub hx).1) (fun x hx ↦ div_eq_zero_iff.mpr (Or.inl (hS_sub hx).2))
    have := Finset.card_le_card (s := R) (t := ZW) fun y hy ↦ hW_fin.mem_toFinset.mpr
      ⟨(hR_mem y hy).1, (hq_deriv_zero y (hR_mem y hy).1).mp (hR_mem y hy).2⟩
    omega
  refine ⟨hg_fin, ?_⟩
  let Zg : Finset ℝ := hg_fin.toFinset
  have hord_g : Set.EqOn (fun x ↦ analyticOrderNatAt g x) (fun x ↦ analyticOrderNatAt q x) I :=
    fun x hx ↦ by
      have hev : g =ᶠ[𝓝 x] w * q := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
        simp [q, mul_div_cancel₀ _ (hw_nz y hy)]
      have hord : analyticOrderAt g x = analyticOrderAt q x := by
        rw [analyticOrderAt_congr hev, analyticOrderAt_mul (hw_an x hx) (hq_an x hx),
          (hw_an x hx).analyticOrderAt_eq_zero.mpr (hw_nz x hx), zero_add]
      simp [analyticOrderNatAt, hord]
  have hord_W : Set.EqOn (fun x ↦ analyticOrderNatAt (Real.smoothWronskian ![w, g]) x)
      (fun x ↦ analyticOrderNatAt (deriv q) x) I := fun x hx ↦ by
    have hev : Real.smoothWronskian ![w, g] =ᶠ[𝓝 x] (fun y ↦ (w y) ^ 2) * deriv q :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.deriv_div_eq_smoothWronskian (hw_an y hy).differentiableAt
          (hg_an y hy).differentiableAt (hw_nz y hy),
          mul_div_cancel₀ _ (pow_ne_zero 2 (hw_nz y hy))]
    have hord : analyticOrderAt (Real.smoothWronskian ![w, g]) x = analyticOrderAt (deriv q) x := by
      rw [analyticOrderAt_congr hev,
        analyticOrderAt_mul ((hw_an x hx).fun_pow 2) (hq_an x hx).deriv,
        ((hw_an x hx).fun_pow 2).analyticOrderAt_eq_zero.mpr (pow_ne_zero 2 (hw_nz x hx)), zero_add]
    simp [analyticOrderNatAt, hord]
  rw [finsum_mem_congr rfl hord_g, finsum_mem_congr rfl hord_W,
    finsum_mem_eq_sum_of_subset (analyticOrderNatAt q) (t := Zg)
      (fun x hx ↦ Finset.mem_coe.mpr <| hg_fin.mem_toFinset.mpr ⟨hx.1, (div_eq_zero_iff.mp
        (apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hx.2))).resolve_right
        (hw_nz x hx.1)⟩) (fun _ hx ↦ (hg_fin.mem_toFinset.mp (Finset.mem_coe.mp hx)).1),
    finsum_mem_eq_sum_of_subset (analyticOrderNatAt (deriv q)) (t := ZW)
      (fun x hx ↦ Finset.mem_coe.mpr <| hW_fin.mem_toFinset.mpr ⟨hx.1, (hq_deriv_zero x hx.1).mp
        (apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hx.2))⟩)
      (fun _ hx ↦ (hW_fin.mem_toFinset.mp (Finset.mem_coe.mp hx)).1)]
  by_cases hZg_ne : Zg.Nonempty; swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hZg_ne, Finset.sum_empty]; exact Nat.zero_le _
  · obtain ⟨hq_top, hq_pos⟩ := analyticOrderAt_ne_top_and_pos_of_zero hq_an hq_ne
    obtain ⟨x_W, hx_WI, hWx_ne⟩ := hW_ne
    obtain ⟨_, hdq_pos⟩ := analyticOrderAt_ne_top_and_pos_of_zero (fun x hx ↦ (hq_an x hx).deriv)
      ⟨x_W, hx_WI, fun h0 ↦ hWx_ne ((hq_deriv_zero x_W hx_WI).mp h0)⟩
    have hZg_pos : ∀ x ∈ Zg, 1 ≤ analyticOrderNatAt q x := fun x hx ↦
      hq_pos x (hg_fin.mem_toFinset.mp hx).1
        (div_eq_zero_iff.mpr (Or.inl (hg_fin.mem_toFinset.mp hx).2))
    have hdq_at_Zg : ∀ x ∈ Zg, analyticOrderNatAt (deriv q) x = analyticOrderNatAt q x - 1 :=
      fun x hx ↦ by
        have hxI := (hg_fin.mem_toFinset.mp hx).1
        have hord_eq : analyticOrderAt q x = ((analyticOrderNatAt q x - 1 : ℕ) + 1 : ℕ) := by
          rw [← Nat.cast_analyticOrderNatAt (hq_top x hxI)]
          exact_mod_cast (Nat.sub_add_cancel (hZg_pos x hx)).symm
        rw [analyticOrderNatAt, analyticOrderAt_deriv_of_pos (hq_an x hxI) hord_eq,
          ENat.toNat_natCast]
    obtain ⟨R, hR_card, hR_disj_Zg, hR_mem⟩ := exists_rolle_finset hq_an Zg
      (fun _ hx ↦ (hg_fin.mem_toFinset.mp hx).1)
      (fun _ hx ↦ div_eq_zero_iff.mpr (Or.inl (hg_fin.mem_toFinset.mp hx).2))
    have hR_sub_ZW : R ⊆ ZW := fun y hy ↦ hW_fin.mem_toFinset.mpr
      ⟨(hR_mem y hy).1, (hq_deriv_zero y (hR_mem y hy).1).mp (hR_mem y hy).2⟩
    have hR_disj : Disjoint (Zg ∩ ZW) R := hR_disj_Zg.mono_left Finset.inter_subset_left
    have hZg_sum_inter : (∑ x ∈ Zg ∩ ZW, analyticOrderNatAt (deriv q) x) =
        ∑ x ∈ Zg, (analyticOrderNatAt q x - 1) := by
      rw [← Finset.sum_congr rfl fun x hx ↦ hdq_at_Zg x hx]
      refine Finset.sum_subset Finset.inter_subset_left fun x hxZg hxNot ↦ ?_
      by_contra hne0; have hxI := (hg_fin.mem_toFinset.mp hxZg).1
      exact hxNot (Finset.mem_inter.mpr ⟨hxZg, hW_fin.mem_toFinset.mpr
        ⟨hxI, (hq_deriv_zero x hxI).mp (apply_eq_zero_of_analyticOrderNatAt_ne_zero hne0)⟩⟩)
    have hlow : (∑ x ∈ Zg, (analyticOrderNatAt q x - 1)) + (Zg.card - 1) ≤
        ∑ x ∈ ZW, analyticOrderNatAt (deriv q) x :=
      calc (∑ x ∈ Zg, (analyticOrderNatAt q x - 1)) + (Zg.card - 1)
        _ = (∑ x ∈ Zg ∩ ZW, analyticOrderNatAt (deriv q) x) + ∑ _y ∈ R, 1 := by
            rw [hZg_sum_inter, Finset.sum_const, smul_eq_mul, mul_one, hR_card]
        _ ≤ (∑ x ∈ Zg ∩ ZW, analyticOrderNatAt (deriv q) x) +
            ∑ y ∈ R, analyticOrderNatAt (deriv q) y := Nat.add_le_add_left
              (Finset.sum_le_sum fun y hy ↦ hdq_pos y (hR_mem y hy).1 (hR_mem y hy).2) _
        _ = ∑ x ∈ (Zg ∩ ZW) ∪ R, analyticOrderNatAt (deriv q) x := (Finset.sum_union hR_disj).symm
        _ ≤ ∑ x ∈ ZW, analyticOrderNatAt (deriv q) x :=
            Finset.sum_le_sum_of_subset (Finset.union_subset Finset.inter_subset_right hR_sub_ZW)
    have htot : ∑ x ∈ Zg, analyticOrderNatAt q x =
        (∑ x ∈ Zg, (analyticOrderNatAt q x - 1)) + Zg.card := by
      rw [Finset.sum_congr rfl (g := fun x ↦ (analyticOrderNatAt q x - 1) + 1) fun x hx ↦ by
        have := hZg_pos x hx; omega, Finset.sum_add_distrib]; simp
    have := Finset.card_pos.mpr hZg_ne; omega

private lemma local_order_smoothWronskian_two {w g : ℝ → ℝ} {z : ℝ}
    (hw : AnalyticAt ℝ w z) (hg : AnalyticAt ℝ g z) (hw0 : w z = 0)
    (htop_w : analyticOrderAt w z ≠ ⊤) (htop_g : analyticOrderAt g z ≠ ⊤)
    (htop_W : analyticOrderAt (Real.smoothWronskian ![w, g]) z ≠ ⊤) :
    1 + analyticOrderNatAt g z ≤
      analyticOrderNatAt (Real.smoothWronskian ![w, g]) z + analyticOrderNatAt w z := by
  have ha_pos : 1 ≤ analyticOrderNatAt w z := by
    have : analyticOrderNatAt w z ≠ 0 := by
      simp [analyticOrderNatAt, ENat.toNat_eq_zero, hw.analyticOrderAt_ne_zero.mpr hw0, htop_w]
    omega
  rcases Nat.eq_zero_or_pos (analyticOrderNatAt g z) with hb0 | hb_pos; · omega
  · obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : analyticOrderNatAt w z ≠ 0)
    obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : analyticOrderNatAt g z ≠ 0)
    obtain ⟨u, hu_an, _, hwu⟩ := hw.analyticOrderAt_ne_top.mp htop_w
    obtain ⟨v, hv_an, _, hgv⟩ := hg.analyticOrderAt_ne_top.mp htop_g
    rw [ha'] at hwu; rw [hb'] at hgv
    obtain ⟨U₀, hU₀_mem, hU₀_open, hzU₀⟩ := eventually_nhds_iff.mp
      (((hu_an.eventually_analyticAt.and hv_an.eventually_analyticAt).and hwu).and hgv)
    let H : ℝ → ℝ := fun y ↦ (((b' + 1 : ℕ) : ℝ) - ((a' + 1 : ℕ) : ℝ)) * u y * v y +
      (y - z) * (u y * deriv v y - deriv u y * v y)
    have hH_an : AnalyticAt ℝ H z :=
      ((analyticAt_const.fun_mul hu_an).fun_mul hv_an).fun_add
        ((analyticAt_id.fun_sub analyticAt_const).fun_mul
          ((hu_an.fun_mul hv_an.deriv).fun_sub (hu_an.deriv.fun_mul hv_an)))
    have hW_an : AnalyticAt ℝ (Real.smoothWronskian ![w, g]) z :=
      analyticAt_smoothWronskian fun k ↦ by fin_cases k <;> assumption
    have hder_pow : ∀ {f h : ℝ → ℝ} {k : ℕ} {y : ℝ},
        (f =ᶠ[𝓝 y] fun t ↦ (t - z) ^ (k + 1) * h t) → DifferentiableAt ℝ h y →
        deriv f y = ((k + 1 : ℕ) : ℝ) * (y - z) ^ k * h y + (y - z) ^ (k + 1) * deriv h y := by
      intro f h k y hev hh_diff; rw [hev.deriv_eq]
      have hp : HasDerivAt (fun t ↦ (t - z) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (y - z) ^ k * 1) y :=
        ((hasDerivAt_id y).sub_const z).pow (k + 1)
      simpa only [mul_one] using (hp.fun_mul hh_diff.hasDerivAt).deriv
    have hW_ev : ∀ᶠ y in 𝓝 z,
        Real.smoothWronskian ![w, g] y = (y - z) ^ (a' + b' + 1) • H y := by
      filter_upwards [hU₀_open.mem_nhds hzU₀] with y hy
      have hw_ev_y : w =ᶠ[𝓝 y] fun t ↦ (t - z) ^ (a' + 1) * u t :=
        eventually_of_mem (hU₀_open.mem_nhds hy) fun t ht ↦ by
          simpa [smul_eq_mul] using (hU₀_mem t ht).1.2
      have hg_ev_y : g =ᶠ[𝓝 y] fun t ↦ (t - z) ^ (b' + 1) * v t :=
        eventually_of_mem (hU₀_open.mem_nhds hy) fun t ht ↦ by
          simpa [smul_eq_mul] using (hU₀_mem t ht).2
      have hwy : w y = (y - z) ^ (a' + 1) * u y := by simpa [smul_eq_mul] using (hU₀_mem y hy).1.2
      have hgy : g y = (y - z) ^ (b' + 1) * v y := by simpa [smul_eq_mul] using (hU₀_mem y hy).2
      rw [Real.smoothWronskian_two, hwy, hgy,
        hder_pow hw_ev_y (hU₀_mem y hy).1.1.1.differentiableAt,
        hder_pow hg_ev_y (hU₀_mem y hy).1.1.2.differentiableAt]
      simp only [H, smul_eq_mul]; ring
    have hle_enat : ((a' + b' + 1 : ℕ) : ℕ∞) ≤
        analyticOrderAt (Real.smoothWronskian ![w, g]) z :=
      (natCast_le_analyticOrderAt hW_an).mpr ⟨H, hH_an, hW_ev⟩
    rw [← Nat.cast_analyticOrderNatAt htop_W, ENat.natCast_le_natCast] at hle_enat; omega

private lemma finsum_split_at_point {f : ℝ → ℕ} {a b z : ℝ} (hz : z ∈ Set.Ioo a b)
    (hfin : (Set.Ioo a b ∩ Function.support f).Finite) :
    (∑ᶠ x ∈ Set.Ioo a b, f x) =
      (∑ᶠ x ∈ Set.Ioo a z, f x) + f z + (∑ᶠ x ∈ Set.Ioo z b, f x) := by
  have heq : Set.Ioo a b = Set.Ioo a z ∪ ({z} ∪ Set.Ioo z b) := by
    ext x; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_trichotomy x z).imp (⟨h1, ·⟩) (Or.imp_right (⟨·, h2⟩)),
      by rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩); exacts [⟨h1, h2.trans hz.2⟩, hz, ⟨hz.1.trans h1, h2⟩]⟩
  have hdisj1 : Disjoint (Set.Ioo a z) ({z} ∪ Set.Ioo z b) := by
    rw [Set.disjoint_left]; rintro x ⟨_, hxz⟩ (rfl | ⟨hzx, _⟩) <;> linarith
  have hdisj2 : Disjoint ({z} : Set ℝ) (Set.Ioo z b) := by
    rw [Set.disjoint_singleton_left]; intro h; exact lt_irrefl z h.1
  rw [heq, finsum_mem_union' hdisj1
      (hfin.subset (Set.inter_subset_inter_left _ (Ioo_subset_Ioo_right hz.2.le)))
      (hfin.subset (Set.inter_subset_inter_left _ (by rw [heq]; exact Set.subset_union_right))),
    finsum_mem_union' hdisj2 ((Set.finite_singleton z).inter_of_left _)
      (hfin.subset (Set.inter_subset_inter_left _ (Ioo_subset_Ioo_left hz.1.le))),
    finsum_mem_singleton, add_assoc]

/-- **Voorhoeve–Van der Poorten Wronskian zero-multiplicity bound**: if `w` and `g` are
real-analytic and not identically zero on `Set.Ioo a b` (`a < b`), and both `w` and
`Real.smoothWronskian ![w, g]` have finitely many zeros in `Set.Ioo a b`, then `g` has finitely
many zeros in `Set.Ioo a b` and its multiplicity sum is bounded by those of `W(w, g)` and `w`
plus `1`. -/
theorem finsum_analyticOrderNatAt_le_smoothWronskian_two {a b : ℝ} (hab : a < b)
    {w g : ℝ → ℝ} (hw_an : AnalyticOnNhd ℝ w (Set.Ioo a b))
    (hg_an : AnalyticOnNhd ℝ g (Set.Ioo a b))
    (hw_ne : ∃ x ∈ Set.Ioo a b, w x ≠ 0) (hg_ne : ∃ x ∈ Set.Ioo a b, g x ≠ 0)
    (hw_fin : {x ∈ Set.Ioo a b | w x = 0}.Finite)
    (hW_fin : {x ∈ Set.Ioo a b | Real.smoothWronskian ![w, g] x = 0}.Finite) :
    {x ∈ Set.Ioo a b | g x = 0}.Finite ∧ (∑ᶠ x ∈ Set.Ioo a b, analyticOrderNatAt g x) ≤
      (∑ᶠ x ∈ Set.Ioo a b, analyticOrderNatAt (Real.smoothWronskian ![w, g]) x) +
        (∑ᶠ x ∈ Set.Ioo a b, analyticOrderNatAt w x) + 1 := by
  classical
  have haux : ∀ (n : ℕ) {a' b' : ℝ} (_ : a' < b') (_ : AnalyticOnNhd ℝ w (Set.Ioo a' b'))
      (_ : AnalyticOnNhd ℝ g (Set.Ioo a' b')) (_ : ∃ x ∈ Set.Ioo a' b', w x ≠ 0)
      (_ : ∃ x ∈ Set.Ioo a' b', g x ≠ 0) (hw_fin' : {x ∈ Set.Ioo a' b' | w x = 0}.Finite),
      hw_fin'.toFinset.card = n →
      {x ∈ Set.Ioo a' b' | Real.smoothWronskian ![w, g] x = 0}.Finite →
      {x ∈ Set.Ioo a' b' | g x = 0}.Finite ∧ (∑ᶠ x ∈ Set.Ioo a' b', analyticOrderNatAt g x) ≤
        (∑ᶠ x ∈ Set.Ioo a' b', analyticOrderNatAt (Real.smoothWronskian ![w, g]) x) +
          (∑ᶠ x ∈ Set.Ioo a' b', analyticOrderNatAt w x) + 1 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a' b' hab' hw_an' hg_an' hw_ne' hg_ne' hw_fin' hcard hW_fin'
      by_cases hZw_ne : hw_fin'.toFinset.Nonempty; swap
      · have hw_nz : ∀ x ∈ Set.Ioo a' b', w x ≠ 0 := fun x hx hwx0 ↦
          hZw_ne ⟨x, hw_fin'.mem_toFinset.mpr ⟨hx, hwx0⟩⟩
        obtain ⟨hg_f, hle⟩ := finsum_analyticOrderNatAt_le_of_forall_ne_zero hab'
          hw_an' hg_an' hg_ne' hw_nz hW_fin'
        rw [TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero hw_nz, add_zero]
        exact ⟨hg_f, hle⟩
      · obtain ⟨z, hz_mem⟩ := hZw_ne
        obtain ⟨⟨haz, hzb⟩, hwz0⟩ := hw_fin'.mem_toFinset.mp hz_mem
        have hsub1 : Set.Ioo a' z ⊆ Set.Ioo a' b' := Ioo_subset_Ioo_right hzb.le
        have hsub2 : Set.Ioo z b' ⊆ Set.Ioo a' b' := Ioo_subset_Ioo_left haz.le
        have hne_sub : ∀ {f : ℝ → ℝ}, AnalyticOnNhd ℝ f (Set.Ioo a' b') →
            (∃ x ∈ Set.Ioo a' b', f x ≠ 0) → ∀ {u v : ℝ}, u < v →
              Set.Ioo u v ⊆ Set.Ioo a' b' → ∃ x ∈ Set.Ioo u v, f x ≠ 0 := by
          intro f hf_an ⟨x₀, hx₀, hfx₀⟩ u v huv huv_sub
          by_contra hall; push Not at hall
          have hmid : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
          have hev : f =ᶠ[𝓝 ((u + v) / 2)] 0 :=
            eventually_of_mem (isOpen_Ioo.mem_nhds hmid) fun y hy ↦ hall y hy
          exact hfx₀ (hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            isPreconnected_Ioo (huv_sub hmid) hev hx₀)
        have hlt_sub : ∀ {J : Set ℝ} (_ : J ⊆ Set.Ioo a' b') (_ : z ∉ J)
            (hfJ : {x ∈ J | w x = 0}.Finite), hfJ.toFinset.card < n := fun hJ hzJ hfJ ↦ by
          rw [← hcard]; refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hall ↦ ?_⟩
          · obtain ⟨hxJ, hwx⟩ := hfJ.mem_toFinset.mp hx
            exact hw_fin'.mem_toFinset.mpr ⟨hJ hxJ, hwx⟩
          · exact hzJ (hfJ.mem_toFinset.mp (hall hz_mem)).1
        have hw_fin1 : {x ∈ Set.Ioo a' z | w x = 0}.Finite :=
          hw_fin'.subset fun _ hx ↦ ⟨hsub1 hx.1, hx.2⟩
        have hw_fin2 : {x ∈ Set.Ioo z b' | w x = 0}.Finite :=
          hw_fin'.subset fun _ hx ↦ ⟨hsub2 hx.1, hx.2⟩
        obtain ⟨hg_fin1, hle1⟩ := ih _ (hlt_sub hsub1 (fun h ↦ lt_irrefl z h.2) hw_fin1) haz
          (hw_an'.mono hsub1) (hg_an'.mono hsub1) (hne_sub hw_an' hw_ne' haz hsub1)
          (hne_sub hg_an' hg_ne' haz hsub1) hw_fin1 rfl
          (hW_fin'.subset fun _ hx ↦ ⟨hsub1 hx.1, hx.2⟩)
        obtain ⟨hg_fin2, hle2⟩ := ih _ (hlt_sub hsub2 (fun h ↦ lt_irrefl z h.1) hw_fin2) hzb
          (hw_an'.mono hsub2) (hg_an'.mono hsub2) (hne_sub hw_an' hw_ne' hzb hsub2)
          (hne_sub hg_an' hg_ne' hzb hsub2) hw_fin2 rfl
          (hW_fin'.subset fun _ hx ↦ ⟨hsub2 hx.1, hx.2⟩)
        have hg_fin_all : {x ∈ Set.Ioo a' b' | g x = 0}.Finite :=
          ((hg_fin1.union (Set.finite_singleton z)).union hg_fin2).subset fun x ⟨hx, hgx⟩ ↦ by
            rcases lt_trichotomy x z with hlt | rfl | hgt
            · exact Or.inl (Or.inl ⟨⟨hx.1, hlt⟩, hgx⟩)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨⟨hgt, hx.2⟩, hgx⟩
        refine ⟨hg_fin_all, ?_⟩
        have hW_an' : AnalyticOnNhd ℝ (Real.smoothWronskian ![w, g]) (Set.Ioo a' b') :=
          analyticOnNhd_smoothWronskian fun k ↦ by fin_cases k <;> assumption
        have hW_ne' : ∃ x ∈ Set.Ioo a' b', Real.smoothWronskian ![w, g] x ≠ 0 := by
          by_contra hall; push Not at hall
          exact Set.Ioo_infinite hab' (hW_fin'.subset fun x hx ↦ ⟨hx, hall x hx⟩)
        have hz_ab : z ∈ Set.Ioo a' b' := ⟨haz, hzb⟩
        have hloc := local_order_smoothWronskian_two (hw_an' z hz_ab) (hg_an' z hz_ab) hwz0
          ((analyticOrderAt_ne_top_and_pos_of_zero hw_an' hw_ne').1 z hz_ab)
          ((analyticOrderAt_ne_top_and_pos_of_zero hg_an' hg_ne').1 z hz_ab)
          ((analyticOrderAt_ne_top_and_pos_of_zero hW_an' hW_ne').1 z hz_ab)
        rw [finsum_split_at_point hz_ab (support_analyticOrderNatAt_finite hg_fin_all),
          finsum_split_at_point hz_ab (support_analyticOrderNatAt_finite hW_fin'),
          finsum_split_at_point hz_ab (support_analyticOrderNatAt_finite hw_fin')]; omega
  exact haux hw_fin.toFinset.card hab hw_an hg_an hw_ne hg_ne hw_fin rfl hW_fin

/-- Under linear independence on `Set.Ioo 0 1`, every `wronskianR` has finitely many zeros. -/
theorem finite_zeros_wronskianR {t : ℕ} {c k l : Fin t → ℝ}
    (hlin : LinearIndependent ℝ
      (fun (i : Fin t) (x : Set.Ioo (0 : ℝ) 1) ↦ betaTerm (c i) (k i) (l i) x))
    (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | wronskianR c k l j hj1 hjt x = 0}.Finite := by
  have haux : ∀ (d : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t), t - j = d →
      {x ∈ Set.Ioo (0 : ℝ) 1 | wronskianR c k l j hj1 hjt x = 0}.Finite := fun d ↦ by
    induction d with
    | zero =>
      intro j hj1 hjt _; obtain rfl : j = t := by omega
      exact (finite_zeros_wronskianW (exists_wronskianW_ne_zero hlin j le_rfl)).subset
        fun x ⟨hx, hRx0⟩ ↦ ⟨hx, by rwa [← wronskianR_last c k l hj1 hx]⟩
    | succ d ih =>
      intro j hj1 hjt _; have hj_lt : j + 1 ≤ t := by omega
      have hfin_W2 : {x ∈ Set.Ioo (0 : ℝ) 1 | Real.smoothWronskian
          ![wronskianW c k l j hjt, wronskianR c k l j hj1 hjt] x = 0}.Finite :=
        ((finite_zeros_wronskianW (exists_wronskianW_ne_zero hlin (j - 1) (by omega))).union
          (ih (j := j + 1) (by omega) hj_lt (by omega))).subset fun x ⟨hx, h0⟩ ↦ by
          rw [smoothWronskian_wronskianW_wronskianR c k l hj1 hj_lt hx] at h0
          exact (mul_eq_zero.mp h0).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
      exact (finsum_analyticOrderNatAt_le_smoothWronskian_two zero_lt_one
        (analyticOnNhd_wronskianW c k l j hjt) (analyticOnNhd_wronskianR c k l j hj1 hjt)
        (exists_wronskianW_ne_zero hlin j hjt) (exists_wronskianR_ne_zero hlin j hj1 hjt)
        (finite_zeros_wronskianW (exists_wronskianW_ne_zero hlin j hjt)) hfin_W2).1
  exact haux (t - j) hj1 hjt rfl

/-- **Wronskian multiplicity recursion** on `Set.Ioo 0 1` under linear independence (`j + 1 ≤ t`):
`multiplicitySumOnIoo R_j ≤ multiplicitySumOnIoo R_{j+1} + multiplicitySumOnIoo W_j +
multiplicitySumOnIoo W_{j-1} + 1`. -/
theorem multiplicitySumOnIoo_wronskianR_le {t : ℕ} {c k l : Fin t → ℝ}
    (hlin : LinearIndependent ℝ
      (fun (i : Fin t) (x : Set.Ioo (0 : ℝ) 1) ↦ betaTerm (c i) (k i) (l i) x))
    (j : ℕ) (hj1 : 1 ≤ j) (hjt : j + 1 ≤ t) :
    multiplicitySumOnIoo (wronskianR c k l j hj1 (by omega)) ≤
      multiplicitySumOnIoo (wronskianR c k l (j + 1) (by omega) hjt) +
        multiplicitySumOnIoo (wronskianW c k l j (by omega)) +
        multiplicitySumOnIoo (wronskianW c k l (j - 1) (by omega)) + 1 := by
  let wj := wronskianW c k l j (by omega); let wprev := wronskianW c k l (j - 1) (by omega)
  let rj := wronskianR c k l j hj1 (by omega); let rnext := wronskianR c k l (j + 1) (by omega) hjt
  have hfin_prev := finite_zeros_wronskianW (exists_wronskianW_ne_zero hlin (j - 1) (by omega))
  have hfin_next := finite_zeros_wronskianR hlin (j + 1) (by omega) hjt
  have hfin_W2 : {x ∈ Set.Ioo (0 : ℝ) 1 | Real.smoothWronskian ![wj, rj] x = 0}.Finite :=
    (hfin_prev.union hfin_next).subset fun x ⟨hx, h0⟩ ↦ by
      rw [smoothWronskian_wronskianW_wronskianR c k l hj1 hjt hx] at h0
      exact (mul_eq_zero.mp h0).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
  have hv := (finsum_analyticOrderNatAt_le_smoothWronskian_two zero_lt_one
    (analyticOnNhd_wronskianW c k l j (by omega)) (analyticOnNhd_wronskianR c k l j hj1 (by omega))
    (exists_wronskianW_ne_zero hlin j (by omega)) (exists_wronskianR_ne_zero hlin j hj1 (by omega))
    (finite_zeros_wronskianW (exists_wronskianW_ne_zero hlin j (by omega))) hfin_W2).2
  have hwprev_an := analyticOnNhd_wronskianW c k l (j - 1) (by omega)
  have hrnext_an := analyticOnNhd_wronskianR c k l (j + 1) (by omega) hjt
  have htop_p := (analyticOrderAt_ne_top_and_pos_of_zero hwprev_an
    (exists_wronskianW_ne_zero hlin (j - 1) (by omega))).1
  have htop_n := (analyticOrderAt_ne_top_and_pos_of_zero hrnext_an
    (exists_wronskianR_ne_zero hlin (j + 1) (by omega) hjt)).1
  have hord_prod : Set.EqOn (fun x ↦ analyticOrderNatAt (Real.smoothWronskian ![wj, rj]) x)
      (fun x ↦ analyticOrderNatAt wprev x + analyticOrderNatAt rnext x) (Set.Ioo (0 : ℝ) 1) :=
    fun x hx ↦ by
      dsimp only
      have hev : Real.smoothWronskian ![wj, rj] =ᶠ[𝓝 x] wprev * rnext :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          smoothWronskian_wronskianW_wronskianR c k l hj1 hjt hy
      have hcongr_nat : analyticOrderNatAt (Real.smoothWronskian ![wj, rj]) x =
          analyticOrderNatAt (wprev * rnext) x := by
        simp [analyticOrderNatAt, analyticOrderAt_congr hev]
      rw [hcongr_nat,
        analyticOrderNatAt_mul (hwprev_an x hx) (hrnext_an x hx) (htop_p x hx) (htop_n x hx)]
  rw [finsum_mem_congr rfl hord_prod, finsum_mem_add_distrib'
      (support_analyticOrderNatAt_finite hfin_prev)
      (support_analyticOrderNatAt_finite hfin_next)] at hv
  simp only [multiplicitySumOnIoo_def]; omega

/-! ### 5. Two-Term Decomposition of `R_{t-1}` and Telescoping Bound -/

/-- Index map `(0, ..., t - 3, t - 1)` in `Fin t` selecting the second summand of `R_{t-1}`. -/
def subOneSkipIndex {t : ℕ} (ht : 2 ≤ t) (i : Fin (t - 1)) : Fin t :=
  if i.1 < t - 2 then ⟨i.1, by omega⟩ else ⟨t - 1, by omega⟩

theorem subOneSkipIndex_def {t : ℕ} (ht : 2 ≤ t) :
    subOneSkipIndex ht = fun i : Fin (t - 1) ↦
      if i.1 < t - 2 then ⟨i.1, by omega⟩ else ⟨t - 1, by omega⟩ := rfl

@[simp, grind =] theorem subOneSkipIndex_apply {t : ℕ} (ht : 2 ≤ t) (i : Fin (t - 1)) :
    subOneSkipIndex ht i = if i.1 < t - 2 then ⟨i.1, by omega⟩ else ⟨t - 1, by omega⟩ := rfl

/-- For `2 ≤ t`, `wronskianR c k l (t - 1)` decomposes on `Set.Ioo 0 1` as
`W(f_1, ..., f_{t-2}, f_{t-1}) + W(f_1, ..., f_{t-2}, f_t)`. -/
theorem wronskianR_sub_one_eq_add_smoothWronskian {t : ℕ} (c k l : Fin t → ℝ) (ht : 2 ≤ t)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    wronskianR c k l (t - 1) (by omega) (by omega) x =
      wronskianW c k l (t - 1) (by omega) x +
        Real.smoothWronskian (fun i : Fin (t - 1) ↦
          betaTerm (c (subOneSkipIndex ht i)) (k (subOneSkipIndex ht i))
            (l (subOneSkipIndex ht i))) x := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
  have htle : n + 1 ≤ n + 2 := by omega
  let u₁ : Fin (n + 1) → ℝ → ℝ := fun i ↦ betaTerm (c ⟨i.1, lt_of_lt_of_le i.2 htle⟩)
    (k ⟨i.1, lt_of_lt_of_le i.2 htle⟩) (l ⟨i.1, lt_of_lt_of_le i.2 htle⟩)
  let u₂ : Fin (n + 1) → ℝ → ℝ := fun i ↦
    betaTerm (c (subOneSkipIndex ht i)) (k (subOneSkipIndex ht i)) (l (subOneSkipIndex ht i))
  let uR : Fin (n + 1) → ℝ → ℝ := fun i ↦ if i.1 < n then u₁ i else betaSum c k l
  let M₁ := Real.smoothWronskianMatrix u₁ x; let M₂ := Real.smoothWronskianMatrix u₂ x
  let MR := Real.smoothWronskianMatrix uR x; let lastIdx : Fin (n + 1) := Fin.last n
  let colSum₁ : Fin (n + 1) → ℝ := fun m ↦ ∑ j : Fin (n + 1), (1 : ℝ) • M₁ m j
  let colLast₂ : Fin (n + 1) → ℝ := fun m ↦ M₂ m lastIdx
  have hMR_eq : MR = M₁.updateCol lastIdx (colSum₁ + colLast₂) := by
    ext m i; by_cases hi : i = lastIdx
    · subst hi
      simp only [Matrix.updateCol_self, Pi.add_apply, MR, M₁, M₂, colSum₁, colLast₂,
        Real.smoothWronskianMatrix_apply, one_smul]
      have huR_last : uR lastIdx = betaSum c k l := by simp [uR, lastIdx]
      have hu₂_last : u₂ lastIdx = betaTerm (c (Fin.last (n + 1))) (k (Fin.last (n + 1)))
          (l (Fin.last (n + 1))) := by simp [u₂, lastIdx]; rfl
      have hcd : ∀ idx : Fin (n + 2), ContDiffAt ℝ (m : ℕ) (betaTerm (c idx) (k idx) (l idx)) x :=
        fun idx ↦ (analyticAt_betaTerm (c idx) (k idx) (l idx) hx).contDiffAt.of_le le_top
      rw [huR_last, hu₂_last, show betaSum c k l = ∑ idx : Fin (n + 2),
        betaTerm (c idx) (k idx) (l idx) from funext fun _ ↦ by simp,
        iteratedDeriv_sum fun idx _ ↦ hcd idx, Fin.sum_univ_castSucc]; rfl
    · have hlt : i.1 < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (Fin.val_ne_of_ne hi)
      simp [Matrix.updateCol_ne hi, MR, M₁, Real.smoothWronskianMatrix_apply, uR, hlt]
  have hM₂_eq : M₁.updateCol lastIdx colLast₂ = M₂ := by
    ext m i; by_cases hi : i = lastIdx
    · subst hi; simp [colLast₂]
    · have hlt : i.1 < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (Fin.val_ne_of_ne hi)
      simp [Matrix.updateCol_ne hi, M₁, M₂, Real.smoothWronskianMatrix_apply, u₁, u₂, hlt]
  change wronskianR c k l (n + 1) (by omega) htle x = wronskianW c k l (n + 1) htle x + _
  rw [congrFun (wronskianR_eq_smoothWronskian_ite c k l (n + 1) (by omega) htle) x,
    wronskianW_apply, Real.smoothWronskian_def, Real.smoothWronskian_def, Real.smoothWronskian_def]
  change MR.det = M₁.det + M₂.det
  rw [hMR_eq, Matrix.det_updateCol_add, Matrix.det_updateCol_sum M₁ lastIdx (fun _ ↦ 1),
    one_smul, hM₂_eq]

/-- Explicit two-term beta-polynomial decomposition of `wronskianR c k l (t - 1)` on `Set.Ioo 0 1`
for `2 ≤ t`, with explicit `wronskianPoly` factors of degree at most `(t - 1).choose 2`. -/
theorem wronskianR_sub_one_eq_two_terms {t : ℕ} (c k l : Fin t → ℝ) (ht : 2 ≤ t) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let c₁ : Fin (t - 1) → ℝ := fun i ↦ c ⟨i.1, by omega⟩
    let k₁ : Fin (t - 1) → ℝ := fun i ↦ k ⟨i.1, by omega⟩
    let l₁ : Fin (t - 1) → ℝ := fun i ↦ l ⟨i.1, by omega⟩
    let c₂ : Fin (t - 1) → ℝ := fun i ↦ c (subOneSkipIndex ht i)
    let k₂ : Fin (t - 1) → ℝ := fun i ↦ k (subOneSkipIndex ht i)
    let l₂ : Fin (t - 1) → ℝ := fun i ↦ l (subOneSkipIndex ht i)
    wronskianR c k l (t - 1) (by omega) (by omega) x =
      x ^ ((∑ i, k₁ i) - ((t - 1).choose 2 : ℕ)) *
        (1 - x) ^ ((∑ i, l₁ i) - ((t - 1).choose 2 : ℕ)) * (wronskianPoly c₁ k₁ l₁).eval x +
      x ^ ((∑ i, k₂ i) - ((t - 1).choose 2 : ℕ)) *
        (1 - x) ^ ((∑ i, l₂ i) - ((t - 1).choose 2 : ℕ)) * (wronskianPoly c₂ k₂ l₂).eval x := by
  dsimp only; rw [wronskianR_sub_one_eq_add_smoothWronskian c k l ht hx, wronskianW_apply,
    smoothWronskian_betaTerm_eq_wronskianPoly _ _ _ hx,
    smoothWronskian_betaTerm_eq_wronskianPoly _ _ _ hx]

/-- Existential two-term beta-polynomial decomposition of `R_{t-1}` on `Set.Ioo 0 1` (`2 ≤ t`). -/
theorem exists_wronskianR_sub_one_two_terms {t : ℕ} (c k l : Fin t → ℝ) (ht : 2 ≤ t) :
    ∃ (γ₁ δ₁ γ₂ δ₂ : ℝ) (P₁ P₂ : Polynomial ℝ),
      P₁.natDegree ≤ (t - 1).choose 2 ∧ P₂.natDegree ≤ (t - 1).choose 2 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, wronskianR c k l (t - 1) (by omega) (by omega) x =
        x ^ γ₁ * (1 - x) ^ δ₁ * P₁.eval x + x ^ γ₂ * (1 - x) ^ δ₂ * P₂.eval x := by
  let c₁ (i : Fin (t - 1)) := c ⟨i.1, by omega⟩; let k₁ (i : Fin (t - 1)) := k ⟨i.1, by omega⟩
  let l₁ (i : Fin (t - 1)) := l ⟨i.1, by omega⟩
  let c₂ (i : Fin (t - 1)) := c (subOneSkipIndex ht i)
  let k₂ (i : Fin (t - 1)) := k (subOneSkipIndex ht i)
  let l₂ (i : Fin (t - 1)) := l (subOneSkipIndex ht i)
  exact ⟨(∑ i, k₁ i) - ((t - 1).choose 2 : ℕ), (∑ i, l₁ i) - ((t - 1).choose 2 : ℕ),
    (∑ i, k₂ i) - ((t - 1).choose 2 : ℕ), (∑ i, l₂ i) - ((t - 1).choose 2 : ℕ),
    wronskianPoly c₁ k₁ l₁, wronskianPoly c₂ k₂ l₂,
    natDegree_wronskianPoly_le c₁ k₁ l₁, natDegree_wronskianPoly_le c₂ k₂ l₂,
    fun _ hx ↦ wronskianR_sub_one_eq_two_terms c k l ht hx⟩

private lemma sum_choose_two_eq_choose_three (m : ℕ) :
    (∑ j ∈ Finset.range m, j.choose 2) = m.choose 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 2, add_comm]
private lemma two_mul_choose_two_cast (n : ℕ) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih]; push_cast; ring
private lemma six_mul_choose_three_cast (n : ℕ) :
    (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add]
    calc (6 : ℝ) * ((n.choose 2 : ℝ) + (n.choose 3 : ℝ))
      _ = 3 * (2 * (n.choose 2 : ℝ)) + 6 * (n.choose 3 : ℝ) := by ring
      _ = 3 * ((n : ℝ) * (n - 1)) + (n : ℝ) * (n - 1) * (n - 2) := by
          rw [two_mul_choose_two_cast, ih]
      _ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) - 2) := by
          push_cast; ring

/-- Abstract sequence telescoping for the Wronskian recursion from `j = 1` to `t - 2` (`3 ≤ t`). -/
theorem calR_one_le_of_recursion {t : ℕ} (ht : 3 ≤ t) (R W : ℕ → ℕ)
    (hW0 : W 0 = 0) (hW : ∀ j, 1 ≤ j → j ≤ t - 2 → W j ≤ j.choose 2)
    (hrec : ∀ j, 1 ≤ j → j ≤ t - 2 → R j ≤ R (j + 1) + W j + W (j - 1) + 1) :
    R 1 ≤ R (t - 1) + (t - 2).choose 2 + 2 * (t - 2).choose 3 + (t - 2) := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ t - 1 →
      R 1 ≤ R k + W (k - 1) + 2 * (∑ j ∈ Finset.range (k - 1), W j) + (k - 1) := fun k hk1 hkt ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩; clear hk1
    induction m with
    | zero => simp [hW0]
    | succ m ih =>
      have h1 := ih (by omega); have h2 := hrec (m + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel, Finset.sum_range_succ] at h1 h2 ⊢; omega
  have hmain := hstep (t - 1) (by omega) le_rfl
  rw [show t - 1 - 1 = t - 2 by omega] at hmain
  have hWt2 : W (t - 2) ≤ (t - 2).choose 2 := hW (t - 2) (by omega) le_rfl
  have hsum_le : ∑ j ∈ Finset.range (t - 2), W j ≤ (t - 2).choose 3 := by
    rw [← sum_choose_two_eq_choose_three (t - 2)]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rcases j with _ | j; · simp [hW0]
    · exact hW (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)
  omega

/-- Identity equating `(t - 1) * (t - 2) + 2 + (t - 2).choose 2 + 2 * (t - 2).choose 3 + (t - 2)`
and `t ^ 3 / 3 - 3 * t ^ 2 / 2 + 25 * t / 6 - 3` for `3 ≤ t`. -/
theorem recursion_bound_eq_cubic {t : ℕ} (ht : 3 ≤ t) :
    (((t - 1) * (t - 2) + 2 + (t - 2).choose 2 + 2 * (t - 2).choose 3 + (t - 2) : ℕ) : ℝ) =
      (t : ℝ) ^ 3 / 3 - 3 * (t : ℝ) ^ 2 / 2 + 25 * (t : ℝ) / 6 - 3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 3 + d - 1 = d + 2 by omega, show 3 + d - 2 = d + 1 by omega]
  have hc2 := two_mul_choose_two_cast (d + 1); have hc3 := six_mul_choose_three_cast (d + 1)
  push_cast at hc2 hc3 ⊢
  have h6 : (6 : ℝ) * (((d : ℝ) + 2) * (d + 1) + 2 + ((d + 1).choose 2 : ℝ) +
      2 * ((d + 1).choose 3 : ℝ) + (d + 1)) =
      6 * ((d + 2) * (d + 1)) + 12 + 3 * (2 * ((d + 1).choose 2 : ℝ)) +
        2 * (6 * ((d + 1).choose 3 : ℝ)) + 6 * (d + 1) := by ring
  have hpoly : (6 : ℝ) * ((d + 2) * (d + 1)) + 12 + 3 * ((d + 1) * (d + 1 - 1)) +
      2 * ((d + 1) * (d + 1 - 1) * (d + 1 - 2)) + 6 * (d + 1) =
      6 * ((3 + (d : ℝ)) ^ 3 / 3 - 3 * (3 + d) ^ 2 / 2 + 25 * (3 + d) / 6 - 3) := by ring
  rw [hc2, hc3, hpoly] at h6; linarith

/-- Distinct zeros `ncard` on `Set.Ioo 0 1` do not exceed `multiplicitySumOnIoo f`. -/
theorem ncard_zeros_le_multiplicitySumOnIoo {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f (Set.Ioo (0 : ℝ) 1))
    (hf_ne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, f x ≠ 0)
    (hf_fin : {x ∈ Set.Ioo (0 : ℝ) 1 | f x = 0}.Finite) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | f x = 0}.ncard ≤ multiplicitySumOnIoo f := by
  classical
  obtain ⟨_, hpos_f⟩ := analyticOrderAt_ne_top_and_pos_of_zero hf_an hf_ne
  rw [Set.ncard_eq_toFinset_card _ hf_fin, multiplicitySumOnIoo_def,
    finsum_analyticOrderNatAt_eq_sum hf_fin,
    show hf_fin.toFinset.card = ∑ _x ∈ hf_fin.toFinset, 1 by simp]
  exact Finset.sum_le_sum fun x hx ↦
    hpos_f x (hf_fin.mem_toFinset.mp hx).1 (hf_fin.mem_toFinset.mp hx).2

/-- Telescoping bound for `betaSum c k l` on `Set.Ioo 0 1` (`3 ≤ t`) from a bound
`multiplicitySumOnIoo R_{t-1} ≤ (t - 1) * (t - 2) + 2`. -/
theorem multiplicitySumOnIoo_betaSum_le_of_wronskianR_sub_one_le {t : ℕ} (ht : 3 ≤ t)
    {c k l : Fin t → ℝ}
    (hlin : LinearIndependent ℝ
      (fun (i : Fin t) (x : Set.Ioo (0 : ℝ) 1) ↦ betaTerm (c i) (k i) (l i) x))
    (hRt1 : multiplicitySumOnIoo (wronskianR c k l (t - 1) (by omega) (by omega)) ≤
      (t - 1) * (t - 2) + 2) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite ∧
      multiplicitySumOnIoo (betaSum c k l) ≤
        (t - 1) * (t - 2) + 2 + (t - 2).choose 2 + 2 * (t - 2).choose 3 + (t - 2) ∧
      (multiplicitySumOnIoo (betaSum c k l) : ℝ) ≤
        (t : ℝ) ^ 3 / 3 - 3 * (t : ℝ) ^ 2 / 2 + 25 * (t : ℝ) / 6 - 3 := by
  have hR1_eq : wronskianR c k l 1 le_rfl (by omega) = betaSum c k l :=
    funext fun x ↦ wronskianR_one c k l (by omega) x
  have hfin : {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite := by
    rw [← hR1_eq]; exact finite_zeros_wronskianR hlin 1 le_rfl (by omega)
  let Rseq (j : ℕ) :=
    if hj : 1 ≤ j ∧ j ≤ t then multiplicitySumOnIoo (wronskianR c k l j hj.1 hj.2) else 0
  let Wseq (j : ℕ) := if hj : j ≤ t then multiplicitySumOnIoo (wronskianW c k l j hj) else 0
  have hWj : ∀ j, 1 ≤ j → j ≤ t - 2 → Wseq j ≤ j.choose 2 := fun j _ _ ↦ by
    have hjt : j ≤ t := by omega
    simp only [Wseq, hjt, ↓reduceDIte]
    exact multiplicitySumOnIoo_wronskianW_le (exists_wronskianW_ne_zero hlin j hjt)
  have hrec : ∀ j, 1 ≤ j → j ≤ t - 2 → Rseq j ≤ Rseq (j + 1) + Wseq j + Wseq (j - 1) + 1 :=
    fun j hj1 _ ↦ by
      have hj_c : 1 ≤ j ∧ j ≤ t := ⟨hj1, by omega⟩
      have hs_c : 1 ≤ j + 1 ∧ j + 1 ≤ t := ⟨by omega, by omega⟩
      have hp_c : j - 1 ≤ t := by omega
      simp only [Rseq, Wseq, hj_c, hs_c, hp_c, ↓reduceDIte]
      exact multiplicitySumOnIoo_wronskianR_le hlin j hj1 (by omega)
  have htel := calR_one_le_of_recursion ht Rseq Wseq (by simp [Wseq]) hWj hrec
  have hR1_val : Rseq 1 = multiplicitySumOnIoo (betaSum c k l) := by
    dsimp only [Rseq]; split_ifs with h1; · rw [hR1_eq]
    · exact False.elim (h1 ⟨le_rfl, by omega⟩)
  have hRt1_val : Rseq (t - 1) =
      multiplicitySumOnIoo (wronskianR c k l (t - 1) (by omega) (by omega)) := by
    dsimp only [Rseq]; split_ifs with ht1; · rfl
    · exact False.elim (ht1 ⟨by omega, by omega⟩)
  rw [hR1_val, hRt1_val] at htel
  have hnat_le : multiplicitySumOnIoo (betaSum c k l) ≤
      (t - 1) * (t - 2) + 2 + (t - 2).choose 2 + 2 * (t - 2).choose 3 + (t - 2) := by omega
  refine ⟨hfin, hnat_le, ?_⟩
  rw [← recursion_bound_eq_cubic ht]; exact_mod_cast hnat_le

end Papers.arxiv_2409_01651
