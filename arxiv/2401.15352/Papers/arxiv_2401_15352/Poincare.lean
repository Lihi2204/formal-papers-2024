module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagato Sanyal, "Randomized query
   composition and product distributions", arXiv:2401.15352, https://arxiv.org/abs/2401.15352.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15352.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poincaré Inequality for Product Distributions (Lemma `lem:poincare`)

This module proves the Efron–Stein / Poincaré variance inequality for arbitrary product
distributions over finite Boolean cubes (`arXiv:2401.15352`, Section 2.2, Lemma `lem:poincare`):
for every product distribution `μ` and every Boolean function `g : (ι → Bool) → Bool`,
`4 · Var_μ(g) ≤ Inf_μ(g)`.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2401_15352

namespace ProductDist

/-- Tail of a product distribution on `Fin (n + 1)`. -/
private def tail {n : ℕ} (p : ProductDist (Fin (n + 1))) : ProductDist (Fin n) where
  prob := fun i ↦ p.prob i.succ
  prob_nonneg := fun i ↦ p.prob_nonneg i.succ
  prob_le_one := fun i ↦ p.prob_le_one i.succ

private theorem weight_cons {n : ℕ} (p : ProductDist (Fin (n + 1))) (a : Bool)
    (r : Fin n → Bool) :
    p.weight (Fin.cons a r) = p.coordWeight 0 a * p.tail.weight r := by
  rw [weight_eq_prod, weight_eq_prod, Fin.prod_univ_succ]
  rfl

private theorem update_cons_succ {n : ℕ} (a : Bool) (r : Fin n → Bool) (i : Fin n) (b : Bool) :
    Function.update (Fin.cons a r : Fin (n + 1) → Bool) i.succ b =
      Fin.cons a (Function.update r i b) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [Function.update, (Fin.succ_ne_zero i).symm]
  · intro k
    by_cases hk : k = i
    · subst hk; simp [Function.update]
    · have hne : k.succ ≠ i.succ := fun h ↦ hk (Fin.succ_injective _ h)
      simp [Function.update, hk, hne]

private theorem expect_cons {n : ℕ} (p : ProductDist (Fin (n + 1)))
    (f : (Fin (n + 1) → Bool) → ℝ) :
    p.expect f =
      (1 - p.prob 0) * p.tail.expect (fun r ↦ f (Fin.cons false r)) +
        p.prob 0 * p.tail.expect (fun r ↦ f (Fin.cons true r)) := by
  rw [expect_eq_sum, expect_eq_sum, expect_eq_sum]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [Fin.consEquiv_apply, weight_cons, coordWeight_false, coordWeight_true,
    mul_assoc, ← Finset.mul_sum]

/-- Second moment about a constant equals variance plus squared mean shift. -/
private theorem expect_sub_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (f : (ι → Bool) → ℝ) (c : ℝ) :
    p.expect (fun x ↦ (f x - c) ^ 2) = p.variance f + (p.expect f - c) ^ 2 := by
  set m := p.expect f
  have hzero : p.expect (fun x ↦ f x - m) = 0 := by
    rw [p.expect_sub, p.expect_const, sub_self]
  have hpt (x : ι → Bool) :
      (f x - c) ^ 2 = (f x - m) ^ 2 + (2 * (m - c)) * (f x - m) + (m - c) ^ 2 := by
    ring
  simp_rw [hpt]
  rw [p.expect_add, p.expect_add, p.expect_const_mul, hzero, mul_zero, add_zero, p.expect_const]
  rfl

/-- Jensen's inequality for squaring under a product distribution: `(𝔼 f)² ≤ 𝔼[f²]`. -/
private theorem sq_expect_le_expect_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (f : (ι → Bool) → ℝ) : p.expect f ^ 2 ≤ p.expect (fun x ↦ f x ^ 2) := by
  have h := p.expect_sub_sq_eq f 0
  have hv := p.variance_nonneg f
  simp only [sub_zero] at h
  linarith

/-- Variance of a function of a single Bernoulli(`q`) bit is `q (1 - q) (a - b)²`. -/
private theorem bernoulli_var_eq (q a b : ℝ) :
    (1 - q) * (a - ((1 - q) * a + q * b)) ^ 2 + q * (b - ((1 - q) * a + q * b)) ^ 2 =
      q * (1 - q) * (b - a) ^ 2 := by
  ring

/-- Efron–Stein variance inequality on `Fin n → Bool` under an arbitrary product distribution:
`Var_p(f) ≤ ∑ i, p_i (1 - p_i) 𝔼_p[(f(x[i ↦ 1]) - f(x[i ↦ 0]))²]`. -/
private theorem variance_le_sum_coord_sq_fin :
    ∀ {n : ℕ} (p : ProductDist (Fin n)) (f : (Fin n → Bool) → ℝ),
      p.variance f ≤
        ∑ i : Fin n,
          p.prob i * (1 - p.prob i) *
            p.expect (fun x ↦ (f (Function.update x i true) - f (Function.update x i false)) ^ 2)
  | 0, p, f => by
    have hconst (x : Fin 0 → Bool) : f x = f Fin.elim0 :=
      congrArg f (Subsingleton.elim x Fin.elim0)
    have hexp : p.expect f = f Fin.elim0 := by
      simpa [p.expect_const] using congrArg p.expect (funext hconst)
    have hvar : p.variance f = 0 := by
      simp [variance_eq_expect, hexp, hconst, expect_const]
    simp [hvar]
  | n + 1, p, f => by
    set f₀ : (Fin n → Bool) → ℝ := fun r ↦ f (Fin.cons false r)
    set f₁ : (Fin n → Bool) → ℝ := fun r ↦ f (Fin.cons true r)
    set m₀ := p.tail.expect f₀
    set m₁ := p.tail.expect f₁
    set m := p.expect f
    have hm : m = (1 - p.prob 0) * m₀ + p.prob 0 * m₁ := p.expect_cons f
    -- Step 1: Law of total variance splitting off coordinate `0`.
    have htot : p.variance f =
        ((1 - p.prob 0) * p.tail.variance f₀ + p.prob 0 * p.tail.variance f₁) +
          p.prob 0 * (1 - p.prob 0) * (m₁ - m₀) ^ 2 := by
      rw [variance_eq_expect, p.expect_cons]
      change (1 - p.prob 0) * p.tail.expect (fun r ↦ (f₀ r - m) ^ 2) +
        p.prob 0 * p.tail.expect (fun r ↦ (f₁ r - m) ^ 2) = _
      rw [p.tail.expect_sub_sq_eq f₀ m, p.tail.expect_sub_sq_eq f₁ m]
      have hbern := bernoulli_var_eq (p.prob 0) m₀ m₁
      rw [← hm] at hbern
      linarith
    -- Step 2: Head coordinate bound via Jensen's inequality.
    have hhead :
        p.prob 0 * (1 - p.prob 0) * (m₁ - m₀) ^ 2 ≤
          p.prob 0 * (1 - p.prob 0) *
            p.expect (fun x ↦
              (f (Function.update x 0 true) - f (Function.update x 0 false)) ^ 2) := by
      have hnn : 0 ≤ p.prob 0 * (1 - p.prob 0) :=
        mul_nonneg (p.prob_nonneg 0) (sub_nonneg.mpr (p.prob_le_one 0))
      refine mul_le_mul_of_nonneg_left ?_ hnn
      have hdiff : m₁ - m₀ = p.tail.expect (fun r ↦ f₁ r - f₀ r) :=
        (p.tail.expect_sub f₁ f₀).symm
      rw [hdiff]
      refine (p.tail.sq_expect_le_expect_sq (fun r ↦ f₁ r - f₀ r)).trans_eq ?_
      rw [p.expect_cons]
      have h0 : p.tail.expect (fun r ↦
          (f (Function.update (Fin.cons false r) 0 true) -
            f (Function.update (Fin.cons false r) 0 false)) ^ 2) =
          p.tail.expect (fun r ↦ (f₁ r - f₀ r) ^ 2) := by
        simp [f₀, f₁]
      have h1 : p.tail.expect (fun r ↦
          (f (Function.update (Fin.cons true r) 0 true) -
            f (Function.update (Fin.cons true r) 0 false)) ^ 2) =
          p.tail.expect (fun r ↦ (f₁ r - f₀ r) ^ 2) := by
        simp [f₀, f₁]
      rw [h0, h1]
      ring
    -- Step 3: Tail coordinates bound via the induction hypothesis.
    have hih₀ := variance_le_sum_coord_sq_fin p.tail f₀
    have hih₁ := variance_le_sum_coord_sq_fin p.tail f₁
    have htail_bound :
        (1 - p.prob 0) * p.tail.variance f₀ + p.prob 0 * p.tail.variance f₁ ≤
          ∑ i : Fin n,
            p.prob i.succ * (1 - p.prob i.succ) *
              p.expect (fun x ↦
                (f (Function.update x i.succ true) - f (Function.update x i.succ false)) ^ 2) := by
      calc (1 - p.prob 0) * p.tail.variance f₀ + p.prob 0 * p.tail.variance f₁
          ≤ (1 - p.prob 0) * (∑ i : Fin n, p.tail.prob i * (1 - p.tail.prob i) *
              p.tail.expect (fun r ↦
                (f₀ (Function.update r i true) - f₀ (Function.update r i false)) ^ 2)) +
            p.prob 0 * (∑ i : Fin n, p.tail.prob i * (1 - p.tail.prob i) *
              p.tail.expect (fun r ↦
                (f₁ (Function.update r i true) - f₁ (Function.update r i false)) ^ 2)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hih₀ (sub_nonneg.mpr (p.prob_le_one 0)))
              (mul_le_mul_of_nonneg_left hih₁ (p.prob_nonneg 0))
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [p.expect_cons]
            simp only [tail, f₀, f₁, update_cons_succ]
            ring
    rw [htot, Fin.sum_univ_succ]
    linarith

/-- Efron–Stein variance inequality on any finite Boolean cube `ι → Bool` under a product
distribution `p`. -/
theorem variance_le_sum_coord_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (f : (ι → Bool) → ℝ) :
    p.variance f ≤
      ∑ i : ι,
        p.prob i * (1 - p.prob i) *
          p.expect (fun x ↦
            (f (Function.update x i true) - f (Function.update x i false)) ^ 2) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let q : ProductDist (Fin (Fintype.card ι)) := p.reindex e
  let g : (Fin (Fintype.card ι) → Bool) → ℝ := fun y ↦ f (fun k ↦ y (e.symm k))
  have hvar : q.variance g = p.variance f := by
    have hmean : q.expect g = p.expect f := p.expect_reindex e f
    simp only [variance_eq_expect, hmean]
    exact p.expect_reindex e (fun x ↦ (f x - p.expect f) ^ 2)
  have hterm (j : Fin (Fintype.card ι)) :
      q.expect (fun y ↦ (g (Function.update y j true) - g (Function.update y j false)) ^ 2) =
        p.expect (fun x ↦
          (f (Function.update x (e j) true) - f (Function.update x (e j) false)) ^ 2) := by
    rw [← p.expect_reindex e]
    congr 1 with y
    have hupd (b : Bool) :
        (fun k ↦ Function.update y j b (e.symm k)) =
          Function.update (fun k ↦ y (e.symm k)) (e j) b := by
      funext k
      by_cases hk : k = e j
      · subst hk; simp
      · have hne : e.symm k ≠ j := fun h ↦ hk (by simpa using congrArg e h)
        simp [hk, hne]
    simp only [g, hupd]
  rw [← hvar]
  refine (variance_le_sum_coord_sq_fin q g).trans_eq ?_
  simp_rw [hterm]
  exact e.sum_comp fun i ↦
    p.prob i * (1 - p.prob i) *
      p.expect (fun x ↦ (f (Function.update x i true) - f (Function.update x i false)) ^ 2)

/-- Lemma `lem:poincare` (Poincaré inequality for product distributions): for every product
distribution `p` and total Boolean function `g : (ι → Bool) → Bool`, `4 · Var_p(g) ≤ Inf_p(g)`. -/
theorem four_mul_boolVariance_le_totalInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) :
    4 * p.boolVariance g ≤ p.totalInfluence g := by
  have h := p.variance_le_sum_coord_sq (fun x ↦ if g x then (1 : ℝ) else 0)
  have h4 : 4 * p.boolVariance g ≤
      ∑ i : ι, 4 * p.prob i * (1 - p.prob i) *
        p.expect (fun x ↦
          ((if g (Function.update x i true) then (1 : ℝ) else 0) -
            (if g (Function.update x i false) then (1 : ℝ) else 0)) ^ 2) := by
    rw [boolVariance_eq_variance]
    calc 4 * p.variance (fun x ↦ if g x then (1 : ℝ) else 0)
        ≤ 4 * ∑ i : ι, p.prob i * (1 - p.prob i) *
            p.expect (fun x ↦
              ((if g (Function.update x i true) then (1 : ℝ) else 0) -
                (if g (Function.update x i false) then (1 : ℝ) else 0)) ^ 2) := by
          linarith
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine h4.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [influenceAt_eq, probEvent_eq_expect]
  congr 2 with x
  cases hxi : x i
  · have h0 : Function.update x i false = x := Function.update_eq_self_iff.mpr hxi.symm
    simp only [isSensitive_iff, hxi, Bool.not_false, h0]
    cases g (Function.update x i true) <;> cases g x <;> norm_num
  · have h1 : Function.update x i true = x := Function.update_eq_self_iff.mpr hxi.symm
    simp only [isSensitive_iff, hxi, Bool.not_true, h1]
    cases g (Function.update x i false) <;> cases g x <;> norm_num

end ProductDist

end Papers.arxiv_2401_15352
