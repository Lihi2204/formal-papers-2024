module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.CPCoreLemma
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regime Classification, Second-Moment Bounds, and Markov Failure-Budget Bounds

This module completes the probabilistic analysis for both Theorem 1.3 (`OV(p)_{n,d}`) and
Theorem 1.5 (`CP_{n,d}`) of Alman, Andoni, and Zhang (`arXiv:2410.22477`):

1. Exact single-pair and shared-vector orthogonality probabilities `(1 - p²)^d` and
   `(1 - 2p² + p³)^d` under `bernoulliVecPMF` and `ovDistribution`.
2. **Easy-NO regime** (`(1 - p²)^d ≤ n^{-2.05}`): outputting `none` succeeds with probability
   at least `1 - n^{-0.05}`.
3. **Easy-YES regime** (`c > 1.95` and `(1 - p²)^d ≥ n^{-1.7}`): using the algebraic identity
   `(1 - p²)³ - (1 - 2p² + p³)² = p²(1 - p)²(1 - 2p²)`, a Chebyshev second-moment bound on the
   `⌈n^{0.9}⌉ × ⌈n^{0.9}⌉` prefix shows brute-forcing the prefix finds an orthogonal pair with
   probability `1 - O(n^{-0.05})`.
4. **Hard-regime parameter bridge**: `c > 1.95` and `n^{-2.05} < (1 - p²)^d < n^{-1.7}` imply
   `0.8 / c ≤ p² ≤ 9 / c`, matching `ov_core_lemma_int`.
5. **Group-block marginals and Markov failure-budget bounds**: for both OV (hard regime) and CP,
   partitioning `X` into `N_full = n / s` disjoint groups of size `s` gives exact marginals
   `ovGroupPairPMF` / `cpGroupPairPMF` and bounds the number of pairs exceeding the polynomial
   threshold by `O(N_full · n · n^{-ε/2})` with probability at least `1 - n^{-ε/2}`.

## Main definitions

* `groupSlice`: extracts the `i`-th contiguous block of `s` vectors from `X : Fin n → Fin d → Bool`.

## Main results

* `ov_easy_no_whp`: Easy-NO probability bound.
* `ov_easy_yes_whp`: Easy-YES prefix brute-force probability bound.
* `ov_hard_regime_p_bounds`: hard-regime implication `0.8 / c ≤ p² ≤ 9 / c`.
* `ov_hard_bad_pairs_whp`: Markov bound on failed group-vector pairs for OV.
* `cp_bad_pairs_whp`: Markov bound on failed group-vector pairs for CP.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Exact orthogonality probabilities under `bernoulliVecPMF` and `ovDistribution` -/

/-- Exact single-pair orthogonality probability `Pr_{x,y}[⟨x, y⟩ = 0] = (1 - p²)^d`. -/
theorem bernoulliVec_orthogonal_prob (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (((bernoulliVecPMF d p hp0 hp1).bind fun x =>
        (bernoulliVecPMF d p hp0 hp1).map fun y => (x, y)).toOuterMeasure
        {ω | bitInnerProd ω.1 ω.2 = 0}).toReal = (1 - p ^ 2) ^ d := by
  classical
  let bitPair : PMF (Bool × Bool) :=
    (bernoulliBitPMF p hp0 hp1).bind fun a =>
      (bernoulliBitPMF p hp0 hp1).map fun b => (a, b)
  have hpair :
      (bernoulliVecPMF d p hp0 hp1).bind (fun x =>
          (bernoulliVecPMF d p hp0 hp1).map fun y => (x, y)) =
        (Cslib.Probability.PMF.iid bitPair d).map
          (fun v => (fun k => (v k).1, fun k => (v k).2)) := by
    rw [bernoulliVecPMF_eq_iid, ← Cslib.Probability.PMF.piFin_const,
      ← Cslib.Probability.PMF.piFin_const]
    exact Cslib.Probability.PMF.piFin_pair _ _
  rw [hpair, PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hiff : ∀ v : Fin d → Bool × Bool,
      (fun k => (v k).1, fun k => (v k).2) ∈ {ω : (Fin d → Bool) × (Fin d → Bool) |
          bitInnerProd ω.1 ω.2 = 0} ↔
        ∀ k : Fin d, (!((v k).1 && (v k).2)) = true := by
    intro v
    rw [Set.mem_ofPred_eq, bitInnerProd_eq_zero_iff]
    refine forall_congr' fun k => ?_
    change ((v k).1 = false ∨ (v k).2 = false) ↔ (!((v k).1 && (v k).2)) = true
    cases (v k).1 <;> cases (v k).2 <;> decide
  have hterm : ∀ v : Fin d → Bool × Bool,
      ((Cslib.Probability.PMF.iid bitPair d) v).toReal *
          (if v ∈ (fun v : Fin d → Bool × Bool => (fun k => (v k).1, fun k => (v k).2)) ⁻¹'
              {ω | bitInnerProd ω.1 ω.2 = 0} then (1 : ℝ) else 0) =
        ∏ k : Fin d, (bitPair (v k)).toReal * if !((v k).1 && (v k).2) then (1 : ℝ) else 0 := by
    intro v
    rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    congr 1
    simp only [Set.mem_preimage, hiff v]
    by_cases hall : ∀ k : Fin d, (!((v k).1 && (v k).2)) = true
    · rw [ite_eq_left hall]
      exact (Finset.prod_eq_one fun k _ => ite_eq_left (hall k)).symm
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨k, hk⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (f := fun (_ : Fin d) (ab : Bool × Bool) =>
      (bitPair ab).toReal * if !(ab.1 && ab.2) then (1 : ℝ) else 0)]
  have hbit : ∑ ab : Bool × Bool,
      (bitPair ab).toReal * (if !(ab.1 && ab.2) then (1 : ℝ) else 0) = 1 - p ^ 2 := by
    rw [Fintype.sum_prod_type]
    have happly : ∀ a b, (bitPair (a, b)).toReal =
        (bernoulliBitPMF p hp0 hp1 a).toReal * (bernoulliBitPMF p hp0 hp1 b).toReal := fun a b => by
      dsimp only [bitPair]; rw [pair_pmf_apply, ENNReal.toReal_mul]
    simp_rw [happly, Fintype.sum_bool]
    simp; ring
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbit]

/-- Exact shared-vector orthogonality probability for independent `x, y₁, y₂ ~ Bernoulli(p)^d`:
`Pr[⟨x, y₁⟩ = 0 ∧ ⟨x, y₂⟩ = 0] = (1 - 2 p² + p³)^d`. -/
theorem bernoulliVec_two_orthogonal_prob (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x : Fin d → Bool, ∑ y₁ : Fin d → Bool, ∑ y₂ : Fin d → Bool,
        (bernoulliVecPMF d p hp0 hp1 x).toReal *
          (bernoulliVecPMF d p hp0 hp1 y₁).toReal *
          (bernoulliVecPMF d p hp0 hp1 y₂).toReal *
          (if bitInnerProd x y₁ = 0 ∧ bitInnerProd x y₂ = 0 then (1 : ℝ) else 0) =
      (1 - 2 * p ^ 2 + p ^ 3) ^ d := by
  classical
  let e : ((Fin d → Bool) × (Fin d → Bool) × (Fin d → Bool)) ≃ (Fin d → Bool × Bool × Bool) :=
    { toFun := fun ⟨x, y₁, y₂⟩ k => (x k, y₁ k, y₂ k)
      invFun := fun v => (fun k => (v k).1, fun k => (v k).2.1, fun k => (v k).2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hrewrite :
      (∑ x : Fin d → Bool, ∑ y₁ : Fin d → Bool, ∑ y₂ : Fin d → Bool,
          (bernoulliVecPMF d p hp0 hp1 x).toReal *
            (bernoulliVecPMF d p hp0 hp1 y₁).toReal *
            (bernoulliVecPMF d p hp0 hp1 y₂).toReal *
            (if bitInnerProd x y₁ = 0 ∧ bitInnerProd x y₂ = 0 then (1 : ℝ) else 0)) =
        ∑ v : Fin d → Bool × Bool × Bool,
          ∏ k : Fin d,
            ((bernoulliBitPMF p hp0 hp1 (v k).1).toReal *
              (bernoulliBitPMF p hp0 hp1 (v k).2.1).toReal *
              (bernoulliBitPMF p hp0 hp1 (v k).2.2).toReal *
              if !((v k).1 && (v k).2.1) && !((v k).1 && (v k).2.2) then (1 : ℝ) else 0) := by
    have hprod_sum :
        (∑ x : Fin d → Bool, ∑ y₁ : Fin d → Bool, ∑ y₂ : Fin d → Bool,
            (bernoulliVecPMF d p hp0 hp1 x).toReal *
              (bernoulliVecPMF d p hp0 hp1 y₁).toReal *
              (bernoulliVecPMF d p hp0 hp1 y₂).toReal *
              (if bitInnerProd x y₁ = 0 ∧ bitInnerProd x y₂ = 0 then (1 : ℝ) else 0)) =
          ∑ t : (Fin d → Bool) × (Fin d → Bool) × (Fin d → Bool),
            (bernoulliVecPMF d p hp0 hp1 t.1).toReal *
              (bernoulliVecPMF d p hp0 hp1 t.2.1).toReal *
              (bernoulliVecPMF d p hp0 hp1 t.2.2).toReal *
              (if bitInnerProd t.1 t.2.1 = 0 ∧ bitInnerProd t.1 t.2.2 = 0 then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (Fintype.sum_prod_type (fun y : (Fin d → Bool) × (Fin d → Bool) =>
        (bernoulliVecPMF d p hp0 hp1 x).toReal *
          (bernoulliVecPMF d p hp0 hp1 y.1).toReal *
          (bernoulliVecPMF d p hp0 hp1 y.2).toReal *
          (if bitInnerProd x y.1 = 0 ∧ bitInnerProd x y.2 = 0 then (1 : ℝ) else 0))).symm
    rw [hprod_sum, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [e, Equiv.coe_fn_symm_mk]
    have h1 : (bernoulliVecPMF d p hp0 hp1 (fun k => (v k).1)).toReal =
        ∏ k : Fin d, (bernoulliBitPMF p hp0 hp1 (v k).1).toReal := by
      rw [bernoulliVecPMF_eq_iid, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    have h2 : (bernoulliVecPMF d p hp0 hp1 (fun k => (v k).2.1)).toReal =
        ∏ k : Fin d, (bernoulliBitPMF p hp0 hp1 (v k).2.1).toReal := by
      rw [bernoulliVecPMF_eq_iid, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    have h3 : (bernoulliVecPMF d p hp0 hp1 (fun k => (v k).2.2)).toReal =
        ∏ k : Fin d, (bernoulliBitPMF p hp0 hp1 (v k).2.2).toReal := by
      rw [bernoulliVecPMF_eq_iid, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    rw [h1, h2, h3, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    have hiff :
        (bitInnerProd (fun k => (v k).1) (fun k => (v k).2.1) = 0 ∧
          bitInnerProd (fun k => (v k).1) (fun k => (v k).2.2) = 0) ↔
          ∀ k : Fin d, (!((v k).1 && (v k).2.1) && !((v k).1 && (v k).2.2)) = true := by
      rw [bitInnerProd_eq_zero_iff, bitInnerProd_eq_zero_iff, ← forall_and]
      refine forall_congr' fun k => ?_
      cases (v k).1 <;> cases (v k).2.1 <;> cases (v k).2.2 <;> decide
    simp only [hiff]
    by_cases hall : ∀ k : Fin d, (!((v k).1 && (v k).2.1) && !((v k).1 && (v k).2.2)) = true
    · rw [ite_eq_left hall]
      exact (Finset.prod_eq_one fun k _ => ite_eq_left (hall k)).symm
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨k, hk⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)).symm
  rw [hrewrite, ← Fintype.prod_sum
    (f := fun (_ : Fin d) (t : Bool × Bool × Bool) =>
      (bernoulliBitPMF p hp0 hp1 t.1).toReal *
        (bernoulliBitPMF p hp0 hp1 t.2.1).toReal *
        (bernoulliBitPMF p hp0 hp1 t.2.2).toReal *
        if !(t.1 && t.2.1) && !(t.1 && t.2.2) then (1 : ℝ) else 0)]
  have hbit : ∑ t : Bool × Bool × Bool,
      (bernoulliBitPMF p hp0 hp1 t.1).toReal *
        (bernoulliBitPMF p hp0 hp1 t.2.1).toReal *
        (bernoulliBitPMF p hp0 hp1 t.2.2).toReal *
        (if !(t.1 && t.2.1) && !(t.1 && t.2.2) then (1 : ℝ) else 0) =
      1 - 2 * p ^ 2 + p ^ 3 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp
    ring
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbit]

/-- Two-coordinate marginal of `iid μ n` at distinct indices `a ≠ b`. -/
theorem iid_pair_marginal {α : Type*} [Finite α] (μ : PMF α) (n : ℕ) {a b : Fin n}
    (hab : a ≠ b) (E₁ E₂ : Set α) :
    ((Cslib.Probability.PMF.iid μ n).toOuterMeasure {Z | Z a ∈ E₁ ∧ Z b ∈ E₂}).toReal =
      (μ.toOuterMeasure E₁).toReal * (μ.toOuterMeasure E₂).toReal := by
  classical
  have := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  let e : (Fin n → α) ≃ (α × α × ({k : Fin n // k ≠ a ∧ k ≠ b} → α)) :=
    { toFun := fun Z => (Z a, Z b, fun k => Z k.1)
      invFun := fun ⟨u, v, rest⟩ k =>
        if hka : k = a then u else if hkb : k = b then v else rest ⟨k, hka, hkb⟩
      left_inv := fun Z => by ext k; dsimp only; split_ifs <;> simp_all
      right_inv := fun ⟨u, v, rest⟩ => by
        refine Prod.ext (by simp) (Prod.ext (by simp [hab.symm]) ?_)
        ext ⟨k, hka, hkb⟩; simp [hka, hkb] }
  have hpmf : ∀ Z : Fin n → α,
      ((Cslib.Probability.PMF.iid μ n) Z).toReal =
        (μ (Z a)).toReal * (μ (Z b)).toReal *
          ∏ k : {k : Fin n // k ≠ a ∧ k ≠ b}, (μ (Z k.1)).toReal := by
    intro Z
    rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert a (insert b (Finset.univ.filter fun k : Fin n => k ≠ a ∧ k ≠ b)) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      tauto
    have hna : a ∉ insert b (Finset.univ.filter fun k : Fin n => k ≠ a ∧ k ≠ b) := by simp [hab]
    have hnb : b ∉ (Finset.univ.filter fun k : Fin n => k ≠ a ∧ k ≠ b) := by simp
    rw [hsplit, Finset.prod_insert hna, Finset.prod_insert hnb, mul_assoc]
    congr 1; congr 1
    exact Finset.prod_subtype (p := fun k : Fin n => k ≠ a ∧ k ≠ b)
      (Finset.univ.filter fun k : Fin n => k ≠ a ∧ k ≠ b) (fun _ => by simp)
      (fun k => (μ (Z k)).toReal)
  have hrest_sum : ∑ rest : {k : Fin n // k ≠ a ∧ k ≠ b} → α,
      ∏ k : {k : Fin n // k ≠ a ∧ k ≠ b}, (μ (rest k)).toReal = 1 := by
    rw [← Fintype.prod_sum (f := fun (_ : {k : Fin n // k ≠ a ∧ k ≠ b}) (v : α) => (μ v).toReal)]
    exact Finset.prod_eq_one fun _ _ => Cslib.Probability.PMF.sum_toReal _
  rw [← Equiv.sum_comp e.symm]
  simp_rw [hpmf, Fintype.sum_prod_type]
  have hterm : ∀ u v rest,
      (μ (e.symm (u, v, rest) a)).toReal * (μ (e.symm (u, v, rest) b)).toReal *
        (∏ k : {k : Fin n // k ≠ a ∧ k ≠ b}, (μ (e.symm (u, v, rest) k.1)).toReal) *
        (if e.symm (u, v, rest) ∈ {Z | Z a ∈ E₁ ∧ Z b ∈ E₂} then (1 : ℝ) else 0) =
      ((μ u).toReal * if u ∈ E₁ then 1 else 0) * ((μ v).toReal * if v ∈ E₂ then 1 else 0) *
        (∏ k : {k : Fin n // k ≠ a ∧ k ≠ b}, (μ (rest k)).toReal) := by
    intro u v rest
    have ha_eq : e.symm (u, v, rest) a = u := by simp [e]
    have hb_eq : e.symm (u, v, rest) b = v := by simp [e, hab.symm]
    have hk_eq : ∀ k : {k : Fin n // k ≠ a ∧ k ≠ b}, e.symm (u, v, rest) k.1 = rest k := by
      intro ⟨k, hka, hkb⟩; simp [e, hka, hkb]
    simp only [Set.mem_ofPred_eq, ha_eq, hb_eq, hk_eq]
    by_cases h1 : u ∈ E₁ <;> by_cases h2 : v ∈ E₂ <;> simp [h1, h2]
  simp_rw [hterm, ← Finset.mul_sum, hrest_sum, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Single-pair orthogonality probability under `ovDistribution n d p`. -/
theorem ovDistribution_single_orth_prob (n d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i j : Fin n) :
    ((ovDistribution n d p hp0 hp1).toOuterMeasure
        {ω | bitInnerProd (ω.1 i) (ω.2 j) = 0}).toReal = (1 - p ^ 2) ^ d := by
  rw [ovDistribution_eq_pair]
  have heval_x : (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map (fun X => X i) =
      bernoulliVecPMF d p hp0 hp1 := by
    rw [← Cslib.Probability.PMF.piFin_const]; exact Cslib.Probability.PMF.piFin_map_eval _ i
  have heval_y : (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map (fun Y => Y j) =
      bernoulliVecPMF d p hp0 hp1 := by
    rw [← Cslib.Probability.PMF.piFin_const]; exact Cslib.Probability.PMF.piFin_map_eval _ j
  have hmap : ((Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X =>
        (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map fun Y => (X, Y)).map
        (fun ω => (ω.1 i, ω.2 j)) =
      (bernoulliVecPMF d p hp0 hp1).bind fun x =>
        (bernoulliVecPMF d p hp0 hp1).map fun y => (x, y) := by
    calc ((Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X =>
            (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map fun Y => (X, Y)).map
            (fun ω => (ω.1 i, ω.2 j))
        = (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X =>
            ((Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map fun Y => Y j).map
              fun y => (X i, y) := by
          rw [PMF.map_bind]; congr 1; funext X; rw [PMF.map_comp, PMF.map_comp]; rfl
      _ = (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X =>
            (bernoulliVecPMF d p hp0 hp1).map fun y => (X i, y) := by simp_rw [heval_y]
      _ = ((Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map
              fun X => X i).bind fun x =>
            (bernoulliVecPMF d p hp0 hp1).map fun y => (x, y) := by rw [PMF.bind_map]; rfl
      _ = (bernoulliVecPMF d p hp0 hp1).bind fun x =>
            (bernoulliVecPMF d p hp0 hp1).map fun y => (x, y) := by rw [heval_x]
  have heq : ((Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X =>
        (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map fun Y => (X,
          Y)).toOuterMeasure
        {ω | bitInnerProd (ω.1 i) (ω.2 j) = 0} =
      ((bernoulliVecPMF d p hp0 hp1).bind fun x =>
        (bernoulliVecPMF d p hp0 hp1).map fun y => (x, y)).toOuterMeasure
        {q | bitInnerProd q.1 q.2 = 0} := by
    conv_rhs => rw [← hmap]
    rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [heq]
  exact bernoulliVec_orthogonal_prob d hp0 hp1

private theorem iid_expect_coord_eq {α : Type*} [Fintype α] {n : ℕ}
    (μ : PMF α) (i : Fin n) (f : α → ℝ) :
    ∑ X : Fin n → α, ((Cslib.Probability.PMF.iid μ n) X).toReal * f (X i) =
      ∑ x : α, (μ x).toReal * f x := by
  classical
  let e : (Fin n → α) ≃ (α × ({k : Fin n // k ≠ i} → α)) :=
    { toFun := fun X => (X i, fun k => X k.1)
      invFun := fun ⟨x, rest⟩ k => if h : k = i then x else rest ⟨k, h⟩
      left_inv := fun X => by ext k; by_cases h : k = i <;> simp [h]
      right_inv := fun ⟨x, rest⟩ => by
        refine Prod.ext (by simp) ?_
        ext ⟨k, hk⟩; simp [hk] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hrest_sum : ∑ rest : {k : Fin n // k ≠ i} → α,
      ∏ k : {k : Fin n // k ≠ i}, (μ (rest k)).toReal = 1 := by
    rw [← Fintype.prod_sum (f := fun (_ : {k : Fin n // k ≠ i}) (v : α) => (μ v).toReal)]
    exact Finset.prod_eq_one fun _ _ => Cslib.Probability.PMF.sum_toReal _
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpmf : ∀ rest : {k : Fin n // k ≠ i} → α,
      ((Cslib.Probability.PMF.iid μ n) (e.symm (x, rest))).toReal * f (e.symm (x, rest) i) =
        ((μ x).toReal * f x) * ∏ k : {k : Fin n // k ≠ i}, (μ (rest k)).toReal := by
    intro rest
    have hi_eq : e.symm (x, rest) i = x := by simp [e]
    rw [hi_eq, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    have hsp : (Finset.univ : Finset (Fin n)) =
        insert i (Finset.univ.filter fun k : Fin n => k ≠ i) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      tauto
    rw [hsp, Finset.prod_insert (by simp), hi_eq]
    have hsub : ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i),
          (μ (e.symm (x, rest) k)).toReal =
        ∏ k : {k : Fin n // k ≠ i}, (μ (rest k)).toReal := by
      rw [Finset.prod_subtype (p := fun k : Fin n => k ≠ i)
        (Finset.univ.filter fun k : Fin n => k ≠ i) (fun _ => by simp)]
      exact Finset.prod_congr rfl fun ⟨k, hk⟩ _ => by simp [e, hk]
    rw [hsub]; ring
  simp_rw [hpmf, ← Finset.mul_sum, hrest_sum, mul_one]

private theorem sum_orth_sq_eq (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x : Fin d → Bool, (bernoulliVecPMF d p hp0 hp1 x).toReal *
        (((bernoulliVecPMF d p hp0 hp1).toOuterMeasure {y | bitInnerProd x y = 0}).toReal *
          ((bernoulliVecPMF d p hp0 hp1).toOuterMeasure {y | bitInnerProd x y = 0}).toReal) =
      (1 - 2 * p ^ 2 + p ^ 3) ^ d := by
  classical
  rw [← bernoulliVec_two_orthogonal_prob d hp0 hp1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  by_cases h1 : bitInnerProd x y₁ = 0 <;> by_cases h2 : bitInnerProd x y₂ = 0 <;>
    simp [Set.mem_ofPred_eq, h1, h2, mul_assoc]

/-- Joint orthogonality probability for two pairs `(i, j)` and `(i', j')` under
`ovDistribution n d p`. -/
theorem ovDistribution_pair_orth_prob (n d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i j i' j' : Fin n) :
    ((ovDistribution n d p hp0 hp1).toOuterMeasure
        {ω | bitInnerProd (ω.1 i) (ω.2 j) = 0 ∧ bitInnerProd (ω.1 i') (ω.2 j') = 0}).toReal =
      if i = i' ∧ j = j' then (1 - p ^ 2) ^ d
      else if i = i' ∨ j = j' then (1 - 2 * p ^ 2 + p ^ 3) ^ d
      else ((1 - p ^ 2) ^ d) ^ 2 := by
  classical
  let μ := bernoulliVecPMF d p hp0 hp1
  by_cases hij : i = i' ∧ j = j'
  · rcases hij with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    exact ovDistribution_single_orth_prob n d hp0 hp1 i j
  · simp only [hij, ↓reduceIte]
    rw [ovDistribution_eq_pair, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
      Fintype.sum_prod_type]
    have hprod : ∀ X Y,
        (((Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X' =>
            (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map fun Y' => (X', Y'))
          (X, Y)).toReal =
          ((Cslib.Probability.PMF.iid μ n) X).toReal *
            ((Cslib.Probability.PMF.iid μ n) Y).toReal := fun X Y => by
      dsimp only [μ]; rw [pair_pmf_apply, ENNReal.toReal_mul]
    simp_rw [hprod]
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun h => hij ⟨rfl, h⟩
      simp only [true_or, ↓reduceIte]
      have hinner : ∀ X : Fin n → Fin d → Bool,
          ∑ Y : Fin n → Fin d → Bool,
            ((Cslib.Probability.PMF.iid μ n) X).toReal *
              ((Cslib.Probability.PMF.iid μ n) Y).toReal *
              (if (X, Y) ∈ {ω | bitInnerProd (ω.1 i) (ω.2 j) = 0 ∧
                  bitInnerProd (ω.1 i) (ω.2 j') = 0} then (1 : ℝ) else 0) =
            ((Cslib.Probability.PMF.iid μ n) X).toReal *
              ((μ.toOuterMeasure {y | bitInnerProd (X i) y = 0}).toReal *
                (μ.toOuterMeasure {y | bitInnerProd (X i) y = 0}).toReal) := by
        intro X
        have hfac : ∀ Y, ((Cslib.Probability.PMF.iid μ n) X).toReal *
            ((Cslib.Probability.PMF.iid μ n) Y).toReal *
            (if (X, Y) ∈ {ω | bitInnerProd (ω.1 i) (ω.2 j) = 0 ∧
                bitInnerProd (ω.1 i) (ω.2 j') = 0} then (1 : ℝ) else 0) =
          ((Cslib.Probability.PMF.iid μ n) X).toReal *
            (((Cslib.Probability.PMF.iid μ n) Y).toReal *
              if Y ∈ {Z | Z j ∈ {y | bitInnerProd (X i) y = 0} ∧
                  Z j' ∈ {y | bitInnerProd (X i) y = 0}} then (1 : ℝ) else 0) := by
          intro Y; simp only [Set.mem_ofPred_eq]; ring
        simp_rw [hfac, ← Finset.mul_sum, ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        rw [iid_pair_marginal μ n hj]
      simp_rw [hinner]
      rw [iid_expect_coord_eq μ i
        (fun x => (μ.toOuterMeasure {y | bitInnerProd x y = 0}).toReal *
          (μ.toOuterMeasure {y | bitInnerProd x y = 0}).toReal)]
      exact sum_orth_sq_eq d hp0 hp1
    · by_cases hj : j = j'
      · subst hj
        simp only [or_true, ↓reduceIte]
        rw [Finset.sum_comm]
        have hinner : ∀ Y : Fin n → Fin d → Bool,
            ∑ X : Fin n → Fin d → Bool,
              ((Cslib.Probability.PMF.iid μ n) X).toReal *
                ((Cslib.Probability.PMF.iid μ n) Y).toReal *
                (if (X, Y) ∈ {ω | bitInnerProd (ω.1 i) (ω.2 j) = 0 ∧
                    bitInnerProd (ω.1 i') (ω.2 j) = 0} then (1 : ℝ) else 0) =
              ((Cslib.Probability.PMF.iid μ n) Y).toReal *
                ((μ.toOuterMeasure {x | bitInnerProd (Y j) x = 0}).toReal *
                  (μ.toOuterMeasure {x | bitInnerProd (Y j) x = 0}).toReal) := by
          intro Y
          have hfac : ∀ X, ((Cslib.Probability.PMF.iid μ n) X).toReal *
              ((Cslib.Probability.PMF.iid μ n) Y).toReal *
              (if (X, Y) ∈ {ω | bitInnerProd (ω.1 i) (ω.2 j) = 0 ∧
                  bitInnerProd (ω.1 i') (ω.2 j) = 0} then (1 : ℝ) else 0) =
            ((Cslib.Probability.PMF.iid μ n) Y).toReal *
              (((Cslib.Probability.PMF.iid μ n) X).toReal *
                if X ∈ {Z | Z i ∈ {x | bitInnerProd (Y j) x = 0} ∧
                    Z i' ∈ {x | bitInnerProd (Y j) x = 0}} then (1 : ℝ) else 0) := by
            intro X; simp only [Set.mem_ofPred_eq, bitInnerProd_comm _ (Y j)]; ring
          simp_rw [hfac, ← Finset.mul_sum, ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          rw [iid_pair_marginal μ n hi]
        simp_rw [hinner]
        rw [iid_expect_coord_eq μ j
          (fun y => (μ.toOuterMeasure {x | bitInnerProd y x = 0}).toReal *
            (μ.toOuterMeasure {x | bitInnerProd y x = 0}).toReal)]
        exact sum_orth_sq_eq d hp0 hp1
      · -- `i ≠ i' ∧ j ≠ j'`: completely independent!
        simp only [hi, hj, or_self, ↓reduceIte]
        have hinner : ∀ X : Fin n → Fin d → Bool,
            ∑ Y : Fin n → Fin d → Bool,
              ((Cslib.Probability.PMF.iid μ n) X).toReal *
              ((Cslib.Probability.PMF.iid μ n) Y).toReal *
                (if (X, Y) ∈ {ω | bitInnerProd (ω.1 i) (ω.2 j) = 0 ∧
                    bitInnerProd (ω.1 i') (ω.2 j') = 0} then (1 : ℝ) else 0) =
              ((Cslib.Probability.PMF.iid μ n) X).toReal *
                ((μ.toOuterMeasure {y | bitInnerProd (X i) y = 0}).toReal *
                  (μ.toOuterMeasure {y | bitInnerProd (X i') y = 0}).toReal) := by
          intro X
          have hfac : ∀ Y, ((Cslib.Probability.PMF.iid μ n) X).toReal *
              ((Cslib.Probability.PMF.iid μ n) Y).toReal *
              (if (X, Y) ∈ {ω | bitInnerProd (ω.1 i) (ω.2 j) = 0 ∧
                  bitInnerProd (ω.1 i') (ω.2 j') = 0} then (1 : ℝ) else 0) =
            ((Cslib.Probability.PMF.iid μ n) X).toReal *
              (((Cslib.Probability.PMF.iid μ n) Y).toReal *
                if Y ∈ {Z | Z j ∈ {y | bitInnerProd (X i) y = 0} ∧
                    Z j' ∈ {y | bitInnerProd (X i') y = 0}} then (1 : ℝ) else 0) := by
            intro Y; simp only [Set.mem_ofPred_eq]; ring
          simp_rw [hfac, ← Finset.mul_sum, ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          rw [iid_pair_marginal μ n hj]
        simp_rw [hinner]
        -- Integrate over `X` using the two-coordinate equivalence at `i ≠ i'`:
        let ex2 : (Fin n → Fin d → Bool) ≃
            ((Fin d → Bool) × (Fin d → Bool) × ({k : Fin n // k ≠ i ∧ k ≠ i'} → Fin d → Bool)) :=
          { toFun := fun X => (X i, X i', fun k => X k.1)
            invFun := fun ⟨x₁, x₂, rest⟩ k =>
              if h1 : k = i then x₁ else if h2 : k = i' then x₂ else rest ⟨k, h1, h2⟩
            left_inv := fun X => by
              ext k; dsimp only; by_cases h1 : k = i
              · simp [h1]
              · by_cases h2 : k = i' <;> simp [h1, h2, Ne.symm hi]
            right_inv := fun ⟨x₁, x₂, rest⟩ => by
              refine Prod.ext (by simp) (Prod.ext (by simp [Ne.symm hi]) ?_)
              ext ⟨k, h1, h2⟩; simp [h1, h2] }
        rw [← Equiv.sum_comp ex2.symm, Fintype.sum_prod_type]
        have hpmf : ∀ x₁ x₂ rest,
            ((Cslib.Probability.PMF.iid μ n) (ex2.symm (x₁, x₂, rest))).toReal =
              (μ x₁).toReal * (μ x₂).toReal *
                ∏ k : {k : Fin n // k ≠ i ∧ k ≠ i'}, (μ (rest k)).toReal := by
          intro x₁ x₂ rest
          rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
          have hsp : (Finset.univ : Finset (Fin n)) =
              insert i (insert i' (Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ i')) := by
            ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
              true_iff]; tauto
          rw [hsp, Finset.prod_insert (by simp [hi]), Finset.prod_insert (by simp), mul_assoc]
          have h1 : ex2.symm (x₁, x₂, rest) i = x₁ := by simp [ex2]
          have h2 : ex2.symm (x₁, x₂, rest) i' = x₂ := by simp [ex2, Ne.symm hi]
          rw [h1, h2]; congr 1; congr 1
          rw [Finset.prod_subtype (p := fun k : Fin n => k ≠ i ∧ k ≠ i')
            (Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ i') (fun _ => by simp)]
          exact Finset.prod_congr rfl fun ⟨k, hk1, hk2⟩ _ => by simp [ex2, hk1, hk2]
        have hrest_sum : ∑ rest : {k : Fin n // k ≠ i ∧ k ≠ i'} → Fin d → Bool,
            ∏ k : {k : Fin n // k ≠ i ∧ k ≠ i'}, (μ (rest k)).toReal = 1 := by
          rw [← Fintype.prod_sum
            (f := fun (_ : {k : Fin n // k ≠ i ∧ k ≠ i'}) (v : Fin d → Bool) => (μ v).toReal)]
          exact Finset.prod_eq_one fun _ _ => Cslib.Probability.PMF.sum_toReal _
        have hfactor : ∀ x₁ x₂,
            ∑ rest : {k : Fin n // k ≠ i ∧ k ≠ i'} → Fin d → Bool,
              ((Cslib.Probability.PMF.iid μ n) (ex2.symm (x₁, x₂, rest))).toReal *
                ((μ.toOuterMeasure {y | bitInnerProd (ex2.symm (x₁, x₂, rest) i) y = 0}).toReal *
                  (μ.toOuterMeasure {y | bitInnerProd (ex2.symm (x₁, x₂, rest) i') y = 0}).toReal) =
              ((μ x₁).toReal * (μ.toOuterMeasure {y | bitInnerProd x₁ y = 0}).toReal) *
                ((μ x₂).toReal * (μ.toOuterMeasure {y | bitInnerProd x₂ y = 0}).toReal) := by
          intro x₁ x₂
          have hstep : ∀ rest,
              ((Cslib.Probability.PMF.iid μ n) (ex2.symm (x₁, x₂, rest))).toReal *
                ((μ.toOuterMeasure {y | bitInnerProd (ex2.symm (x₁, x₂, rest) i) y = 0}).toReal *
                  (μ.toOuterMeasure {y | bitInnerProd (ex2.symm (x₁, x₂, rest) i') y = 0}).toReal) =
              (((μ x₁).toReal * (μ.toOuterMeasure {y | bitInnerProd x₁ y = 0}).toReal) *
                ((μ x₂).toReal * (μ.toOuterMeasure {y | bitInnerProd x₂ y = 0}).toReal)) *
                ∏ k : {k : Fin n // k ≠ i ∧ k ≠ i'}, (μ (rest k)).toReal := by
            intro rest
            have h1 : ex2.symm (x₁, x₂, rest) i = x₁ := by simp [ex2]
            have h2 : ex2.symm (x₁, x₂, rest) i' = x₂ := by simp [ex2, Ne.symm hi]
            rw [hpmf, h1, h2]; ring
          simp_rw [hstep, ← Finset.mul_sum, hrest_sum, mul_one]
        simp_rw [Fintype.sum_prod_type, hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
        have hsingle : ∑ x : Fin d → Bool,
            (μ x).toReal * (μ.toOuterMeasure {y | bitInnerProd x y = 0}).toReal =
            (1 - p ^ 2) ^ d := by
          have h := bernoulliVec_orthogonal_prob d hp0 hp1
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Fintype.sum_prod_type] at h
          rw [← h]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hpa : ((μ.bind fun a => μ.map fun b => (a, b)) (x, y)).toReal =
              (μ x).toReal * (μ y).toReal := by rw [pair_pmf_apply, ENNReal.toReal_mul]
          rw [hpa]; simp only [Set.mem_ofPred_eq]; ring
        rw [hsingle]; ring

/-! ### OV Easy-NO, Easy-YES, and Hard-Regime Bridge -/

/-- **OV Easy-NO regime**: if `(1 - p²)^d ≤ n ^ (-2.05)`, then the probability that ANY
orthogonal pair exists is at most `n ^ (-0.05)`. -/
theorem ov_easy_no_whp {n d : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hno : (1 - p ^ 2) ^ d ≤ (n : ℝ) ^ (-(2.05 : ℝ))) :
    ((ovDistribution n d p hp0 hp1).toOuterMeasure
        {ω | ∃ i j : Fin n, bitInnerProd (ω.1 i) (ω.2 j) = 0}).toReal ≤
      (n : ℝ) ^ (-(0.05 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hset : {ω : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool) |
        ∃ i j : Fin n, bitInnerProd (ω.1 i) (ω.2 j) = 0} =
      ⋃ q ∈ (Finset.univ : Finset (Fin n × Fin n)),
        {ω | bitInnerProd (ω.1 q.1) (ω.2 q.2) = 0} := by
    ext ω; simp [Prod.exists]
  rw [hset]
  refine (toOuterMeasure_biUnion_le_toReal _ _ _).trans ?_
  have hterm : ∀ q : Fin n × Fin n,
      ((ovDistribution n d p hp0 hp1).toOuterMeasure
        {ω | bitInnerProd (ω.1 q.1) (ω.2 q.2) = 0}).toReal = (1 - p ^ 2) ^ d := fun q =>
    ovDistribution_single_orth_prob n d hp0 hp1 q.1 q.2
  calc ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)), _
      = (n : ℝ) ^ 2 * (1 - p ^ 2) ^ d := by simp_rw [hterm]; simp [sq]
    _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-(2.05 : ℝ)) :=
        mul_le_mul_of_nonneg_left hno (sq_nonneg _)
    _ = (n : ℝ) ^ (-(0.05 : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num

/-- **OV Easy-YES regime** (second-moment Chebyshev bound on `⌈n^{0.9}⌉ × ⌈n^{0.9}⌉` prefix):
for any fixed `c > 1.95` and sufficiently large `n`, if `c log₂ n - 1 ≤ d ≤ c log₂ n` and
`n ^ (-1.7) ≤ (1 - p²)^d`, then letting `m = min n ⌈n^{0.9}⌉`, with probability at least
`1 - 3 · n ^ (-0.05)` there exists an orthogonal pair `(i, j)` with `i.val < m ∧ j.val < m`. -/
theorem ov_easy_yes_whp {c : ℝ} (hc : 1.95 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      (n : ℝ) ^ (-(1.7 : ℝ)) ≤ (1 - p ^ 2) ^ d →
      let m := min n ⌈(n : ℝ) ^ (0.9 : ℝ)⌉₊
      ((ovDistribution n d p hp0 hp1).toOuterMeasure
          {ω | ¬∃ i j : Fin n, i.val < m ∧ j.val < m ∧
            bitInnerProd (ω.1 i) (ω.2 j) = 0}).toReal ≤
        3 * (n : ℝ) ^ (-(0.05 : ℝ)) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Nat.ceil (Real.exp 200) + 4, fun n hn d hd_lo hd_hi p hp0 hp1 hyes => ?_⟩
  intro m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hln_ge : 200 ≤ Real.log (n : ℝ) := by
    refine (Real.le_log_iff_exp_le hn_pos).mpr ?_
    have h1 : Real.exp 200 ≤ (Nat.ceil (Real.exp 200) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp 200) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show _ ≤ n by omega)
    linarith
  have hlogbn_ge : 200 ≤ Real.logb 2 (n : ℝ) := by
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith only [hln_ge, hlog2_lt]
  -- First show `p^2 ≤ 1 / 2`: otherwise `1 - p^2 < 1/2`, so `(1 - p^2)^d < 2^(-d) ≤ 2 * n^(-c) <
  -- n^(-1.7)`!
  have hp2_le_half : p ^ 2 ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    have h1mp_nn : 0 ≤ 1 - p ^ 2 := by nlinarith only [hp0, hp1]
    have hpow_lt : (1 - p ^ 2) ^ d < (2 : ℝ) ^ (-(d : ℝ)) := by
      have hd_pos_nat : 1 ≤ d := by
        have : (1 : ℝ) ≤ (d : ℝ) := by nlinarith only [hd_lo, hc, hlogbn_ge]
        exact_mod_cast this
      rw [← Real.rpow_natCast (1 - p ^ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast, Real.rpow_natCast, ← inv_pow]
      exact pow_lt_pow_left₀ (by linarith) h1mp_nn (by omega)
    have h2d_le : (2 : ℝ) ^ (-(d : ℝ)) ≤ 2 * (n : ℝ) ^ (-c) := by
      have hsub : -(d : ℝ) ≤ 1 - c * Real.logb 2 (n : ℝ) := by linarith only [hd_lo]
      calc (2 : ℝ) ^ (-(d : ℝ)) ≤ (2 : ℝ) ^ (1 - c * Real.logb 2 (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hsub
        _ = 2 * (2 : ℝ) ^ (-(c * Real.logb 2 (n : ℝ))) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
        _ = 2 * (n : ℝ) ^ (-c) := by
            rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hn_pos, Real.logb]
            congr 2; field_simp
    have h2n : 2 * (n : ℝ) ^ (-c) ≤ (n : ℝ) ^ (-(1.7 : ℝ)) :=
      two_mul_rpow_le_rpow
        ((Real.exp_le_exp.mpr (by rw [div_le_iff₀ (by linarith)]; linarith)).trans
          ((Real.le_log_iff_exp_le hn_pos).mp hln_ge))
        (by linarith)
    linarith only [hyes, hpow_lt, h2d_le, h2n]
  -- Exact algebraic identity: `(1 - 2 p² + p³)² ≤ (1 - p²)³` for `p² ≤ 1/2`!
  have hkey_alg : (1 - 2 * p ^ 2 + p ^ 3) ^ 2 ≤ (1 - p ^ 2) ^ 3 := by
    have hid : (1 - p ^ 2) ^ 3 - (1 - 2 * p ^ 2 + p ^ 3) ^ 2 =
        p ^ 2 * (1 - p) ^ 2 * (1 - 2 * p ^ 2) := by ring
    have hnn : 0 ≤ p ^ 2 * (1 - p) ^ 2 * (1 - 2 * p ^ 2) := by
      have : 0 ≤ 1 - 2 * p ^ 2 := by linarith
      positivity
    linarith only [hid, hnn]
  have h1mp_pos : 0 < 1 - p ^ 2 := by linarith
  have hr_nn : 0 ≤ 1 - 2 * p ^ 2 + p ^ 3 := by nlinarith only [hp0, hp1, hp2_le_half]
  set π₀ : ℝ := (1 - p ^ 2) ^ d
  set r : ℝ := (1 - 2 * p ^ 2 + p ^ 3) ^ d
  have hπ_pos : 0 < π₀ := pow_pos h1mp_pos d
  have hr_bound : r / π₀ ^ 2 ≤ (n : ℝ) ^ (0.85 : ℝ) := by
    have hsq_r : r ^ 2 ≤ π₀ ^ 3 := by
      dsimp only [r, π₀]
      rw [← pow_mul, ← pow_mul, mul_comm d 2, mul_comm d 3, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hkey_alg d
    have h1 : (r / π₀ ^ 2) ^ 2 ≤ π₀⁻¹ := by
      rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hπ_pos]
      have : π₀ ^ 2 ^ 2 = π₀ ^ 3 * π₀ := by ring
      nlinarith only [hsq_r, hπ_pos, this]
    have h2 : π₀⁻¹ ≤ (n : ℝ) ^ (1.7 : ℝ) := by
      rw [Real.rpow_neg hn_pos.le] at hyes
      exact (inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hn_pos _)) hyes).trans_eq (inv_inv _)
    have h3 : (n : ℝ) ^ (1.7 : ℝ) = ((n : ℝ) ^ (0.85 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (0.85 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [h3] at h2
    have hsq_le : (r / π₀ ^ 2) ^ 2 ≤ ((n : ℝ) ^ (0.85 : ℝ)) ^ 2 := h1.trans h2
    nlinarith only [hsq_le, show 0 ≤ r / π₀ ^ 2 by positivity,
      show 0 ≤ (n : ℝ) ^ (0.85 : ℝ) by positivity]
  -- Show `m = ⌈n^{0.9}⌉ ≤ n` and `(n : ℝ) ^ (0.9 : ℝ) ≤ m`:
  have hceil_le_n : ⌈(n : ℝ) ^ (0.9 : ℝ)⌉₊ ≤ n := by
    have h1 : (n : ℝ) ^ (0.9 : ℝ) + 1 ≤ (n : ℝ) := by
      have hpow : (n : ℝ) ^ (0.9 : ℝ) ≤ (n : ℝ) / 2 := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
          rw [Real.rpow_def_of_pos hn_pos]
          have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.trans (by norm_num) |>.le
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (Real.log (n : ℝ) * 0.1) := Real.exp_le_exp.mpr (by linarith)
        rw [le_div_iff₀ (by norm_num)]
        calc (n : ℝ) ^ (0.9 : ℝ) * 2 ≤ (n : ℝ) ^ (0.9 : ℝ) * (n : ℝ) ^ (0.1 : ℝ) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      linarith
    exact Nat.ceil_le.mpr (by linarith)
  have hm_eq : m = ⌈(n : ℝ) ^ (0.9 : ℝ)⌉₊ := min_eq_right hceil_le_n
  have hm_ge : (n : ℝ) ^ (0.9 : ℝ) ≤ (m : ℝ) := by rw [hm_eq]; exact Nat.le_ceil _
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hm_ge
  -- Second-moment Chebyshev bound on `Z(ω) = #{(i, j) ∈ P | ⟨X i, Y j⟩ = 0}` where `P = [0, m)^2`:
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1.val < m ∧ q.2.val < m
  have hP_card : (P.card : ℝ) = (m : ℝ) ^ 2 := by
    have hP_eq : P = (Finset.univ.filter fun i : Fin n => i.val < m) ×ˢ
        (Finset.univ.filter fun j : Fin n => j.val < m) := by
      ext ⟨i, j⟩; simp [P]
    have hfil : (Finset.univ.filter fun i : Fin n => i.val < m).card = m := by
      have hbij : (Finset.univ.filter fun i : Fin n => i.val < m).card =
          (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro k _
          exact ⟨⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [hP_eq, Finset.card_product, hfil, Nat.cast_mul, sq]
  let Z : ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) → ℝ := fun ω =>
    ∑ q ∈ P, if bitInnerProd (ω.1 q.1) (ω.2 q.2) = 0 then (1 : ℝ) else 0
  have hE1 : ∑ ω, (ovDistribution n d p hp0 hp1 ω).toReal * Z ω = (m : ℝ) ^ 2 * π₀ := by
    simp_rw [Z, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hq : ∀ q ∈ P, ∑ ω, (ovDistribution n d p hp0 hp1 ω).toReal *
        (if bitInnerProd (ω.1 q.1) (ω.2 q.2) = 0 then (1 : ℝ) else 0) = π₀ := by
      intro q _
      have h := ovDistribution_single_orth_prob n d hp0 hp1 q.1 q.2
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at h
      simpa only [Set.mem_ofPred_eq] using h
    rw [Finset.sum_congr rfl hq, Finset.sum_const, nsmul_eq_mul, hP_card]
  have hE2 : ∑ ω, (ovDistribution n d p hp0 hp1 ω).toReal * (Z ω) ^ 2 ≤
      (m : ℝ) ^ 2 * π₀ + 2 * (m : ℝ) ^ 3 * r + ((m : ℝ) ^ 2 * π₀) ^ 2 := by
    have hsq_exp : ∀ ω, (Z ω) ^ 2 =
        ∑ q₁ ∈ P, ∑ q₂ ∈ P,
          if bitInnerProd (ω.1 q₁.1) (ω.2 q₁.2) = 0 ∧
             bitInnerProd (ω.1 q₂.1) (ω.2 q₂.2) = 0 then (1 : ℝ) else 0 := by
      intro ω; dsimp only [Z]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => by split_ifs <;> simp_all
    simp_rw [hsq_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have houter : ∀ q₁ ∈ P,
        ∑ ω, ∑ q₂ ∈ P, (ovDistribution n d p hp0 hp1 ω).toReal *
            (if bitInnerProd (ω.1 q₁.1) (ω.2 q₁.2) = 0 ∧
                bitInnerProd (ω.1 q₂.1) (ω.2 q₂.2) = 0 then (1 : ℝ) else 0) ≤
          π₀ + 2 * (m : ℝ) * r + (m : ℝ) ^ 2 * π₀ ^ 2 := by
      intro q₁ hq₁
      rw [Finset.sum_comm]
      have hterm : ∀ q₂ ∈ P,
          ∑ ω, (ovDistribution n d p hp0 hp1 ω).toReal *
              (if bitInnerProd (ω.1 q₁.1) (ω.2 q₁.2) = 0 ∧
                  bitInnerProd (ω.1 q₂.1) (ω.2 q₂.2) = 0 then (1 : ℝ) else 0) =
            if q₁.1 = q₂.1 ∧ q₁.2 = q₂.2 then π₀
            else if q₁.1 = q₂.1 ∨ q₁.2 = q₂.2 then r else π₀ ^ 2 := by
        intro q₂ _
        have h := ovDistribution_pair_orth_prob n d hp0 hp1 q₁.1 q₁.2 q₂.1 q₂.2
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at h
        simpa only [Set.mem_ofPred_eq] using h
      rw [Finset.sum_congr rfl hterm]
      have hpt : ∀ q₂ ∈ P,
          (if q₁.1 = q₂.1 ∧ q₁.2 = q₂.2 then π₀
           else if q₁.1 = q₂.1 ∨ q₁.2 = q₂.2 then r else π₀ ^ 2) ≤
          (if q₂ = q₁ then π₀ else 0) +
          (if q₂.1 = q₁.1 then r else 0) +
          (if q₂.2 = q₁.2 then r else 0) + π₀ ^ 2 := by
        intro q₂ _
        by_cases h1 : q₁.1 = q₂.1 <;> by_cases h2 : q₁.2 = q₂.2
        · have heq : q₂ = q₁ := Prod.ext h1.symm h2.symm
          simp only [h1, h2, and_self, ↓reduceIte, heq]
          have hr0 : 0 ≤ r := pow_nonneg hr_nn d
          linarith only [hr0, sq_nonneg π₀]
        · have hne : q₂ ≠ q₁ := fun h => h2 (congrArg Prod.snd h).symm
          simp only [h1, h2, and_false, ↓reduceIte, true_or, hne, Ne.symm h2]
          linarith only [sq_nonneg π₀]
        · have hne : q₂ ≠ q₁ := fun h => h1 (congrArg Prod.fst h).symm
          simp only [h1, h2, false_and, ↓reduceIte, or_true, hne, Ne.symm h1]
          linarith only [sq_nonneg π₀]
        · have hne : q₂ ≠ q₁ := fun h => h1 (congrArg Prod.fst h).symm
          simp only [h1, h2, and_self, ↓reduceIte, or_self, hne, Ne.symm h1, Ne.symm h2]
          linarith
      refine (Finset.sum_le_sum hpt).trans ?_
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hq₁, ↓reduceIte]
      have hrow : (P.filter fun q₂ => q₂.1 = q₁.1).card ≤ m := by
        have hsub : (P.filter fun q₂ => q₂.1 = q₁.1).image Prod.snd ⊆
            Finset.univ.filter fun j : Fin n => j.val < m := by
          intro j hj
          obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2.2⟩
        have hinj : Set.InjOn Prod.snd
            ((P.filter fun q₂ => q₂.1 = q₁.1) : Set (Fin n × Fin n)) := by
          intro a ha b hb h
          exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h
        have hfil : (Finset.univ.filter fun j : Fin n => j.val < m).card = m := by
          have hbij : (Finset.univ.filter fun i : Fin n => i.val < m).card =
              (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro k _
              exact ⟨⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        calc (P.filter fun q₂ => q₂.1 = q₁.1).card
            = ((P.filter fun q₂ => q₂.1 = q₁.1).image Prod.snd).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ.filter fun j : Fin n => j.val < m).card := Finset.card_le_card hsub
          _ = m := hfil
      have hcol : (P.filter fun q₂ => q₂.2 = q₁.2).card ≤ m := by
        have hsub : (P.filter fun q₂ => q₂.2 = q₁.2).image Prod.fst ⊆
            Finset.univ.filter fun i : Fin n => i.val < m := by
          intro i hi
          obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2.1⟩
        have hinj : Set.InjOn Prod.fst
            ((P.filter fun q₂ => q₂.2 = q₁.2) : Set (Fin n × Fin n)) := by
          intro a ha b hb h
          exact Prod.ext h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        have hfil : (Finset.univ.filter fun i : Fin n => i.val < m).card = m := by
          have hbij : (Finset.univ.filter fun i : Fin n => i.val < m).card =
              (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro k _
              exact ⟨⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        calc (P.filter fun q₂ => q₂.2 = q₁.2).card
            = ((P.filter fun q₂ => q₂.2 = q₁.2).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ.filter fun i : Fin n => i.val < m).card := Finset.card_le_card hsub
          _ = m := hfil
      have hsr : ∑ q₂ ∈ P, (if q₂.1 = q₁.1 then r else 0) ≤ (m : ℝ) * r := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrow) (pow_nonneg hr_nn d)
      have hsc : ∑ q₂ ∈ P, (if q₂.2 = q₁.2 then r else 0) ≤ (m : ℝ) * r := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcol) (pow_nonneg hr_nn d)
      have hconst : ∑ _q₂ ∈ P, π₀ ^ 2 = (m : ℝ) ^ 2 * π₀ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hP_card]
      linarith only [hsr, hsc, hconst]
    calc ∑ q₁ ∈ P, ∑ ω, ∑ q₂ ∈ P, _
        ≤ ∑ _q₁ ∈ P, (π₀ + 2 * (m : ℝ) * r + (m : ℝ) ^ 2 * π₀ ^ 2) := Finset.sum_le_sum houter
      _ = (m : ℝ) ^ 2 * π₀ + 2 * (m : ℝ) ^ 3 * r + ((m : ℝ) ^ 2 * π₀) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hP_card]; ring
  -- Chebyshev: `Pr[Z = 0] ≤ Var(Z) / μ² ≤ 1 / (m² π₀) + 2 / m * (r / π₀²) ≤ 3 * n ^ (-0.05)`.
  set μ : ℝ := (m : ℝ) ^ 2 * π₀
  have hμ_pos : 0 < μ := by positivity
  have hvar : ∑ ω, (ovDistribution n d p hp0 hp1 ω).toReal * (Z ω - μ) ^ 2 ≤
      μ + 2 * (m : ℝ) ^ 3 * r := by
    have hexp : ∀ ω, (ovDistribution n d p hp0 hp1 ω).toReal * (Z ω - μ) ^ 2 =
        (ovDistribution n d p hp0 hp1 ω).toReal * (Z ω) ^ 2 -
          2 * μ * ((ovDistribution n d p hp0 hp1 ω).toReal * Z ω) +
          μ ^ 2 * (ovDistribution n d p hp0 hp1 ω).toReal := fun ω => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Cslib.Probability.PMF.sum_toReal, hE1]
    linarith only [hE2]
  have hfail : ((ovDistribution n d p hp0 hp1).toOuterMeasure
      {ω | ¬∃ i j : Fin n, i.val < m ∧ j.val < m ∧ bitInnerProd (ω.1 i) (ω.2 j) = 0}).toReal ≤
      μ⁻¹ + 2 / (m : ℝ) * (r / π₀ ^ 2) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    have hpt : ∀ ω, μ ^ 2 * ((ovDistribution n d p hp0 hp1 ω).toReal *
          if ω ∈ {ω | ¬∃ i j : Fin n, i.val < m ∧ j.val < m ∧
              bitInnerProd (ω.1 i) (ω.2 j) = 0} then (1 : ℝ) else 0) ≤
        (ovDistribution n d p hp0 hp1 ω).toReal * (Z ω - μ) ^ 2 := by
      intro ω
      by_cases h0 : ¬∃ i j : Fin n, i.val < m ∧ j.val < m ∧ bitInnerProd (ω.1 i) (ω.2 j) = 0
      · have hZz : Z ω = 0 := by
          dsimp only [Z]
          refine Finset.sum_eq_zero fun q hq => ?_
          obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hq).2
          have hno : bitInnerProd (ω.1 q.1) (ω.2 q.2) ≠ 0 := fun h => h0 ⟨q.1, q.2, hi, hj, h⟩
          simp [hno]
        simp only [Set.mem_ofPred_eq, ite_eq_left h0, mul_one, hZz, zero_sub, neg_sq]; linarith
      · simp only [Set.mem_ofPred_eq, ite_eq_right h0, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hsum : μ ^ 2 * ∑ ω, (ovDistribution n d p hp0 hp1 ω).toReal *
          (if ω ∈ {ω | ¬∃ i j : Fin n, i.val < m ∧ j.val < m ∧
              bitInnerProd (ω.1 i) (ω.2 j) = 0} then (1 : ℝ) else 0) ≤
        μ + 2 * (m : ℝ) ^ 3 * r := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun ω _ => hpt ω).trans hvar
    have hdiv : (μ + 2 * (m : ℝ) ^ 3 * r) / μ ^ 2 = μ⁻¹ + 2 / (m : ℝ) * (r / π₀ ^ 2) := by
      dsimp only [μ]; field_simp
    rw [← hdiv, le_div_iff₀ (sq_pos_of_pos hμ_pos)]
    linarith only [hsum]
  have hterm1 : μ⁻¹ ≤ (n : ℝ) ^ (-(0.05 : ℝ)) := by
    have hμ_ge : (n : ℝ) ^ (0.1 : ℝ) ≤ μ := by
      have hm2 : (n : ℝ) ^ (1.8 : ℝ) ≤ (m : ℝ) ^ 2 := by
        calc (n : ℝ) ^ (1.8 : ℝ) = ((n : ℝ) ^ (0.9 : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (0.9 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
          _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm_ge 2
      calc (n : ℝ) ^ (0.1 : ℝ) = (n : ℝ) ^ (1.8 : ℝ) * (n : ℝ) ^ (-(1.7 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (m : ℝ) ^ 2 * π₀ := mul_le_mul hm2 hyes (by positivity) (sq_nonneg _)
    calc μ⁻¹ ≤ ((n : ℝ) ^ (0.1 : ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hμ_ge
      _ = (n : ℝ) ^ (-(0.1 : ℝ)) := (Real.rpow_neg hn_pos.le _).symm
      _ ≤ (n : ℝ) ^ (-(0.05 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hterm2 : 2 / (m : ℝ) * (r / π₀ ^ 2) ≤ 2 * (n : ℝ) ^ (-(0.05 : ℝ)) := by
    have hinv : 1 / (m : ℝ) ≤ (n : ℝ) ^ (-(0.9 : ℝ)) := by
      rw [one_div, Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hm_ge
    calc 2 / (m : ℝ) * (r / π₀ ^ 2)
        = 2 * (1 / (m : ℝ) * (r / π₀ ^ 2)) := by ring
      _ ≤ 2 * ((n : ℝ) ^ (-(0.9 : ℝ)) * (n : ℝ) ^ (0.85 : ℝ)) := by gcongr
      _ = 2 * (n : ℝ) ^ (-(0.05 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
  linarith only [hfail, hterm1, hterm2]

/-- **OV Hard-Regime Parameter Bridge**: for `c > 1.95`, sufficiently large `n`,
`c log₂ n - 1 ≤ d ≤ c log₂ n`, if `n ^ (-2.05) < (1 - p²)^d < n ^ (-1.7)` then
`0.8 / c ≤ p² ≤ 9 / c`. -/
theorem ov_hard_regime_p_bounds {c : ℝ} (hc : 1.95 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
      (n : ℝ) ^ (-(2.05 : ℝ)) < (1 - p ^ 2) ^ d →
      (1 - p ^ 2) ^ d < (n : ℝ) ^ (-(1.7 : ℝ)) →
      0.8 / c ≤ p ^ 2 ∧ p ^ 2 ≤ 9 / c := by
  have hc_pos : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  refine ⟨Nat.ceil (Real.exp 200) + 4, fun n hn d hd_lo hd_hi p hp0 hp1 hlo hhi => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hln_ge : 200 ≤ Real.log (n : ℝ) := by
    refine (Real.le_log_iff_exp_le hn_pos).mpr ?_
    have h1 : Real.exp 200 ≤ (Nat.ceil (Real.exp 200) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp 200) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show _ ≤ n by omega)
    linarith
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hln_pos hlog2_pos
  have hd_ratio : 0.99 * (c * Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
    have hlb : 200 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith only [hln_ge, hlog2_lt]
    nlinarith only [hd_lo, hc, hlb]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < 0.99 * (c * Real.logb 2 (n : ℝ)) := by positivity
    linarith
  constructor
  · -- Lower bound `0.8 / c ≤ p²`:
    by_contra hlt
    push Not at hlt
    set u := p ^ 2
    have hu0 : 0 ≤ u := sq_nonneg p
    have hu_half : u ≤ 0.5 := by
      have : 0.8 / c ≤ 0.5 := by rw [div_le_iff₀ hc_pos]; linarith
      linarith
    have h1mu_pos : 0 < 1 - u := by linarith
    -- Elementary bound: `exp(-(u + u^2)) ≤ 1 - u` for `0 ≤ u ≤ 0.5`.
    have hexp_ge : Real.exp (-(u + u ^ 2)) ≤ 1 - u := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      have hsum3 : 1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2 ≤ Real.exp (u + u ^ 2) := by
        have h := Real.sum_le_exp_of_nonneg (show 0 ≤ u + u ^ 2 by positivity) 3
        simpa [Finset.sum_range_succ, Nat.factorial] using h
      have hpoly : 1 ≤ (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) := by
        have hrem : (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) - 1 =
            0.5 * u ^ 2 * (1 - u - u ^ 2 - u ^ 3) := by ring
        have hpos_rem : 0 ≤ 1 - u - u ^ 2 - u ^ 3 := by nlinarith only [hu0, hu_half]
        have hnn : 0 ≤ 0.5 * u ^ 2 * (1 - u - u ^ 2 - u ^ 3) := by positivity
        linarith only [hrem, hnn]
      have hmul : (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) ≤
          (1 - u) * Real.exp (u + u ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) h1mu_pos.le
      linarith only [hpoly, hmul]
    have hpow_ge : (n : ℝ) ^ (-(1.7 : ℝ)) ≤ (1 - u) ^ d := by
      calc (n : ℝ) ^ (-(1.7 : ℝ))
          = Real.exp (-(1.7 : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.rpow_def_of_pos hn_pos, mul_comm]
        _ ≤ Real.exp (-((d : ℝ) * (u + u ^ 2))) := by
            refine Real.exp_le_exp.mpr ?_
            have hu_sum : u + u ^ 2 ≤ (0.8 + 0.64 / 1.95) / c := by
              have hu2 : u ^ 2 ≤ (0.8 / c) ^ 2 := pow_le_pow_left₀ hu0 hlt.le 2
              have hsq : (0.8 / c) ^ 2 = 0.64 / c ^ 2 := by rw [div_pow]; norm_num
              have hc2 : 0.64 / c ^ 2 ≤ (0.64 / 1.95) / c := by
                rw [div_div, div_le_div_iff₀ (sq_pos_of_pos hc_pos) (by positivity)]
                nlinarith only [hc, hc_pos]
              have hadd : 0.8 / c + 0.64 / 1.95 / c = (0.8 + 0.64 / 1.95) / c := by ring
              linarith only [hlt, hu2, hsq, hc2, hadd]
            have hdu : (d : ℝ) * (u + u ^ 2) ≤
                (c * Real.logb 2 (n : ℝ)) * ((0.8 + 0.64 / 1.95) / c) :=
              mul_le_mul hd_hi hu_sum (by positivity) (by positivity)
            have hsimp : (c * Real.logb 2 (n : ℝ)) * ((0.8 + 0.64 / 1.95) / c) =
                (0.8 + 0.64 / 1.95) * (Real.log (n : ℝ) / Real.log 2) := by
              rw [Real.logb]; field_simp
            rw [hsimp] at hdu
            have hdiv_le : (0.8 + 0.64 / 1.95) * (Real.log (n : ℝ) / Real.log 2) ≤
                1.7 * Real.log (n : ℝ) := by
              rw [mul_div_assoc', div_le_iff₀ hlog2_pos]
              nlinarith only [hln_pos, hlog2_gt]
            linarith only [hdu, hdiv_le]
        _ = (Real.exp (-(u + u ^ 2))) ^ d := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - u) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le hexp_ge d
    linarith only [hhi, hpow_ge]
  · -- Upper bound `p² ≤ 9 / c`:
    have h1mp_le : 1 - p ^ 2 ≤ Real.exp (-(p ^ 2)) := by
      have := Real.add_one_le_exp (-(p ^ 2)); linarith
    have h1mp_nn : 0 ≤ 1 - p ^ 2 := by nlinarith only [hp0, hp1]
    have hpow_le : (1 - p ^ 2) ^ d ≤ Real.exp (-((d : ℝ) * p ^ 2)) := by
      calc (1 - p ^ 2) ^ d ≤ (Real.exp (-(p ^ 2))) ^ d := pow_le_pow_left₀ h1mp_nn h1mp_le d
        _ = Real.exp (-((d : ℝ) * p ^ 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_lt : Real.exp (-(2.05 : ℝ) * Real.log (n : ℝ)) < Real.exp (-((d : ℝ) * p ^ 2)) := by
      have hr : (n : ℝ) ^ (-(2.05 : ℝ)) = Real.exp (-(2.05 : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      linarith only [hlo, hpow_le, hr]
    have hdp : (d : ℝ) * p ^ 2 < 2.05 * Real.log (n : ℝ) := by
      have := Real.exp_lt_exp.mp hexp_lt; linarith
    have hd_ln : 1.4 * c * Real.log (n : ℝ) ≤ (d : ℝ) := by
      have h1 : Real.log (n : ℝ) / 0.70 ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.logb]; exact div_le_div_of_nonneg_left hln_pos.le hlog2_pos hlog2_lt.le
      have h2 : 0.99 * (c * (Real.log (n : ℝ) / 0.70)) =
        (0.99 / 0.70) * (c * Real.log (n : ℝ)) := by
        ring
      have h3 : 0.99 * (c * (Real.log (n : ℝ) / 0.70)) ≤ (d : ℝ) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc_pos.le)
          (by norm_num)).trans hd_ratio
      rw [h2] at h3
      have hpos : 0 < c * Real.log (n : ℝ) := by positivity
      nlinarith only [h3, hpos]
    have hmul : 1.4 * c * Real.log (n : ℝ) * p ^ 2 < 2.05 * Real.log (n : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd_ln (sq_nonneg p)) hdp
    rw [le_div_iff₀ hc_pos]
    nlinarith only [hmul, hln_pos, hc_pos, sq_nonneg p]

/-! ### Group-block marginals and Markov failure-budget bounds -/

/-- Extracts the `i`-th contiguous block of `s` vectors (`i : Fin (n / s)`) from
`X : Fin n → Fin d → Bool`. -/
def groupSlice {n d : ℕ} (s : ℕ) (X : Fin n → Fin d → Bool) (i : Fin (n / s)) :
    Fin s → Fin d → Bool :=
  fun l => X ⟨i.val * s + l.val, by
    have hi : i.val + 1 ≤ n / s := i.isLt
    have h1 : (i.val + 1) * s ≤ (n / s) * s := Nat.mul_le_mul_right s hi
    have h2 : (n / s) * s ≤ n := Nat.div_mul_le_self n s
    have h3 : i.val * s + s = (i.val + 1) * s := by ring
    omega⟩

/-- Entrywise evaluation of `groupSlice`. -/
theorem groupSlice_apply {n d : ℕ} (s : ℕ) (X : Fin n → Fin d → Bool) (i : Fin (n / s))
    (l : Fin s) (h : i.val * s + l.val < n) :
    groupSlice s X i l = X ⟨i.val * s + l.val, h⟩ := by rfl

/-- Extracting `s` consecutive coordinates from `iid μ n` has exact distribution `iid μ s`. -/
theorem iid_map_groupSlice {α : Type*} [Finite α] (μ : PMF α) {n s : ℕ} (i : Fin (n / s)) :
    (Cslib.Probability.PMF.iid μ n).map (fun (X : Fin n → α) (l : Fin s) =>
        X ⟨i.val * s + l.val, by
          have hi : i.val + 1 ≤ n / s := i.isLt
          have h1 : (i.val + 1) * s ≤ (n / s) * s := Nat.mul_le_mul_right s hi
          have h2 : (n / s) * s ≤ n := Nat.div_mul_le_self n s
          have h3 : i.val * s + s = (i.val + 1) * s := by ring
          omega⟩) =
      Cslib.Probability.PMF.iid μ s := by
  classical
  have := Fintype.ofFinite α
  let idx : Fin s → Fin n := fun l =>
    ⟨i.val * s + l.val, by
      have hi : i.val + 1 ≤ n / s := i.isLt
      have h1 : (i.val + 1) * s ≤ (n / s) * s := Nat.mul_le_mul_right s hi
      have h2 : (n / s) * s ≤ n := Nat.div_mul_le_self n s
      have h3 : i.val * s + s = (i.val + 1) * s := by ring
      omega⟩
  have hidx_inj : Function.Injective idx := by
    intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [idx] at this; omega)
  let inBlock : Finset (Fin n) := Finset.univ.image idx
  let e : (Fin n → α) ≃ ((Fin s → α) × ({k : Fin n // k ∉ inBlock} → α)) :=
    { toFun := fun X => (fun l => X (idx l), fun k => X k.1)
      invFun := fun ⟨grp, rest⟩ k =>
        if hk : k ∈ inBlock then grp (Classical.choose (Finset.mem_image.mp hk))
        else rest ⟨k, hk⟩
      left_inv := fun X => by
        ext k; dsimp only
        split_ifs with hk
        · have hspec := (Classical.choose_spec (Finset.mem_image.mp hk)).2
          rw [hspec]
        · rfl
      right_inv := fun ⟨grp, rest⟩ => by
        refine Prod.ext ?_ ?_
        · ext l
          have hmem : idx l ∈ inBlock := Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
          simp only [hmem, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [hidx_inj hspec]
        · ext ⟨k, hk⟩
          simp [hk] }
  ext grp
  rw [PMF.map_apply, tsum_fintype, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hsingle : ∀ grp' : Fin s → α,
      ∑ rest : {k : Fin n // k ∉ inBlock} → α,
        (if grp = fun l => e.symm (grp', rest) (idx l) then
          (Cslib.Probability.PMF.iid μ n) (e.symm (grp', rest)) else 0) =
      if grp = grp' then (Cslib.Probability.PMF.iid μ s) grp else 0 := by
    intro grp'
    have heq_f : ∀ rest : {k : Fin n // k ∉ inBlock} → α,
        (fun l => e.symm (grp', rest) (idx l)) = grp' := fun rest => by
      have h := congrArg Prod.fst (e.right_inv (grp', rest))
      simpa [e] using h
    simp_rw [heq_f]
    by_cases hgg : grp = grp'
    · subst hgg
      simp only [↓reduceIte]
      have hpmf : ∀ rest : {k : Fin n // k ∉ inBlock} → α,
          (Cslib.Probability.PMF.iid μ n) (e.symm (grp, rest)) =
            (Cslib.Probability.PMF.iid μ s) grp *
              ∏ k : {k : Fin n // k ∉ inBlock}, μ (rest k) := by
        intro rest
        rw [Cslib.Probability.PMF.iid_apply, Cslib.Probability.PMF.iid_apply]
        have hpart : (Finset.univ : Finset (Fin n)) =
            inBlock ∪ (Finset.univ.filter fun k : Fin n => k ∉ inBlock) := by
          ext k; simp [em]
        have hdisj : Disjoint inBlock (Finset.univ.filter fun k : Fin n => k ∉ inBlock) := by
          rw [Finset.disjoint_left]; intro k hk hnk; exact (Finset.mem_filter.mp hnk).2 hk
        rw [hpart, Finset.prod_union hdisj]
        congr 1
        · refine (Finset.prod_image (f := fun x => μ (e.symm (grp, rest) x)) (g := idx)
            (fun a _ b _ h => hidx_inj h)).trans ?_
          refine Finset.prod_congr rfl fun l _ => ?_
          have hl : e.symm (grp, rest) (idx l) = grp l := congrFun (heq_f rest) l
          rw [hl]
        · have hsub_prod :
              (∏ x ∈ Finset.univ.filter fun k : Fin n => k ∉ inBlock,
                μ (e.symm (grp, rest) x)) =
              ∏ k : {k : Fin n // k ∉ inBlock}, μ (e.symm (grp, rest) k.1) :=
            Finset.prod_subtype (Finset.univ.filter fun k : Fin n => k ∉ inBlock)
              (fun _ => by simp) (fun k => μ (e.symm (grp, rest) k))
          rw [hsub_prod]
          refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ => ?_
          have hk' : e.symm (grp, rest) k = rest ⟨k, hk⟩ := by simp [e, hk]
          rw [hk']
      simp_rw [hpmf, ← Finset.mul_sum]
      have hsum1 : ∑ rest : {k : Fin n // k ∉ inBlock} → α,
          ∏ k : {k : Fin n // k ∉ inBlock}, μ (rest k) = 1 := by
        rw [← Fintype.prod_sum (f := fun (_ : {k : Fin n // k ∉ inBlock}) (a : α) => μ a)]
        refine Finset.prod_eq_one fun _ _ => ?_
        have hts := μ.tsum_coe
        rwa [tsum_fintype] at hts
      rw [hsum1, mul_one]
    · simp [hgg]
  refine (Finset.sum_congr rfl
    (g := fun grp' => if grp = grp' then (Cslib.Probability.PMF.iid μ s) grp else 0)
    fun grp' _ => ?_).trans (by simp)
  convert hsingle grp' using 2
  congr 1

/-- Under `ovDistribution n d p`, every full group `groupSlice s X i` paired with any query
vector `Y j` has exact law `ovGroupPairPMF s d p`. -/
theorem ovDistribution_group_pair_marginal (n d s : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin (n / s)) (j : Fin n) :
    (ovDistribution n d p hp0 hp1).map (fun ω => (groupSlice s ω.1 i, ω.2 j)) =
      ovGroupPairPMF s d p hp0 hp1 := by
  have hx : (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map
      (fun X => groupSlice s X i) =
      Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) s :=
    iid_map_groupSlice (bernoulliVecPMF d p hp0 hp1) i
  have hy : (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map (fun Y => Y j) =
      bernoulliVecPMF d p hp0 hp1 := by
    rw [← Cslib.Probability.PMF.piFin_const]; exact Cslib.Probability.PMF.piFin_map_eval _ j
  rw [ovDistribution_eq_pair, ovGroupPairPMF_eq]
  calc ((Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X =>
          (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map fun Y => (X, Y)).map
          (fun ω => (groupSlice s ω.1 i, ω.2 j))
      = (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X =>
          ((Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map fun Y => Y j).map
            fun v => (groupSlice s X i, v) := by
        rw [PMF.map_bind]; congr 1; funext X; rw [PMF.map_comp, PMF.map_comp]; rfl
    _ = (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X =>
          (bernoulliVecPMF d p hp0 hp1).map fun v => (groupSlice s X i, v) := by simp_rw [hy]
    _ = ((Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map
            fun X => groupSlice s X i).bind fun grp =>
          (bernoulliVecPMF d p hp0 hp1).map fun v => (grp, v) := by rw [PMF.bind_map]; rfl
    _ = (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) s).bind fun grp =>
          (bernoulliVecPMF d p hp0 hp1).map fun v => (grp, v) := by rw [hx]

/-- Under `cpDistribution n d`, every full group `groupSlice s X i` paired with any query vector
`Y j` has exact law `cpGroupPairPMF s d`. -/
theorem cpDistribution_group_pair_marginal (n d s : ℕ) (i : Fin (n / s)) (j : Fin n) :
    (cpDistribution n d).map (fun ω => (groupSlice s ω.1 i, ω.2 j)) = cpGroupPairPMF s d := by
  have hx : (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map (fun X => groupSlice s X i) =
      Cslib.Probability.PMF.iid (uniformVecPMF d) s :=
    iid_map_groupSlice (uniformVecPMF d) i
  have hy : (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map (fun Y => Y j) =
      uniformVecPMF d := by
    rw [← Cslib.Probability.PMF.piFin_const]; exact Cslib.Probability.PMF.piFin_map_eval _ j
  rw [cpDistribution_eq_pair, cpGroupPairPMF_eq]
  calc ((Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X =>
          (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map fun Y => (X, Y)).map
          (fun ω => (groupSlice s ω.1 i, ω.2 j))
      = (Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X =>
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) n).map fun Y => Y j).map
            fun v => (groupSlice s X i, v) := by
        rw [PMF.map_bind]; congr 1; funext X; rw [PMF.map_comp, PMF.map_comp]; rfl
    _ = (Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X =>
          (uniformVecPMF d).map fun v => (groupSlice s X i, v) := by simp_rw [hy]
    _ = ((Cslib.Probability.PMF.iid (uniformVecPMF d) n).map
            fun X => groupSlice s X i).bind fun grp =>
          (uniformVecPMF d).map fun v => (grp, v) := by rw [PMF.bind_map]; rfl
    _ = (Cslib.Probability.PMF.iid (uniformVecPMF d) s).bind fun grp =>
          (uniformVecPMF d).map fun v => (grp, v) := by rw [hx]

/-- Generic Markov inequality for the number of bad items `#{a ∈ S | P a ω}` under any finite
`PMF`. -/
theorem pmf_markov_count_le {Ω ι : Type*} [Finite Ω] (ν : PMF Ω) (S : Finset ι)
    (P : ι → Ω → Prop) [∀ a, DecidablePred (P a)] {B T : ℝ} (hT : 0 < T)
    (hE : ∑ a ∈ S, (ν.toOuterMeasure {ω | P a ω}).toReal ≤ B) :
    (ν.toOuterMeasure {ω | T ≤ ((S.filter fun a => P a ω).card : ℝ)}).toReal ≤ B / T := by
  classical
  have := Fintype.ofFinite Ω
  have hsum_E : ∑ ω : Ω, (ν ω).toReal * ((S.filter fun a => P a ω).card : ℝ) =
      ∑ a ∈ S, (ν.toOuterMeasure {ω | P a ω}).toReal := by
    have hcard : ∀ ω : Ω, ((S.filter fun a => P a ω).card : ℝ) =
        ∑ a ∈ S, if P a ω then (1 : ℝ) else 0 := fun ω => by rw [Finset.card_filter]; simp
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_congr rfl fun ω _ => by simp only [Set.mem_ofPred_eq]
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, le_div_iff₀ hT,
    Finset.sum_mul]
  have hpt : ∀ ω : Ω,
      ((ν ω).toReal *
          if ω ∈ {ω | T ≤ ((S.filter fun a => P a ω).card : ℝ)} then (1 : ℝ) else 0) * T ≤
        (ν ω).toReal * ((S.filter fun a => P a ω).card : ℝ) := by
    intro ω
    by_cases h : T ≤ ((S.filter fun a => P a ω).card : ℝ)
    · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, mul_one]
      exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, mul_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  exact (Finset.sum_le_sum fun ω _ => hpt ω).trans (hsum_E.le.trans hE)

/-- Generalized Markov failure-budget bound for OV valid simultaneously for every integer center
`r ∈ [p² d - 2, p² d]` (used when the Word-RAM algorithm estimates `r̂` empirically from `X`). -/
theorem ov_hard_bad_pairs_whp_any {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      0.8 / c ≤ p ^ 2 → p ^ 2 ≤ 9 / c →
      let q := ovDegree c n
      let s := ovGroupSize c n
      let N := n / s
      let badThresh : ℝ := ((N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 40000 : ℝ))
      ((ovDistribution n d p hp0 hp1).toOuterMeasure
        {ω | badThresh ≤ ((@Finset.filter (Fin N × Fin n) (fun ij =>
            ∃ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ p ^ 2 * (d : ℝ) ∧
              (r : ℤ) ^ q ≤ ovGroupSumInt r q (groupSlice s ω.1 ij.1) (ω.2 ij.2))
            (Classical.decPred _) Finset.univ).card : ℝ)
        }).toReal ≤
        (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
  classical
  obtain ⟨n₁, hn₁⟩ := ov_core_lemma_int_any hc
  refine ⟨max n₁ 16, fun n hn d hd_lo hd_hi p hp0 hp1 hp_lo hp_hi => ?_⟩
  intro q s N badThresh
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsingle : ∀ ij : Fin N × Fin n,
      ((ovDistribution n d p hp0 hp1).toOuterMeasure
        {ω | ∃ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ p ^ 2 * (d : ℝ) ∧
          (r : ℤ) ^ q ≤ ovGroupSumInt r q (groupSlice s ω.1 ij.1) (ω.2 ij.2)}).toReal ≤
        (n : ℝ) ^ (-(1 / 20000 : ℝ)) := by
    intro ⟨i, j⟩
    have hm := ovDistribution_group_pair_marginal n d s hp0 hp1 i j
    have heq : (ovDistribution n d p hp0 hp1).toOuterMeasure
          {ω | ∃ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ p ^ 2 * (d : ℝ) ∧
            (r : ℤ) ^ q ≤ ovGroupSumInt r q (groupSlice s ω.1 i) (ω.2 j)} =
        (ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
          {ω | ∃ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ p ^ 2 * (d : ℝ) ∧
            (r : ℤ) ^ q ≤ ovGroupSumInt r q ω.1 ω.2} := by
      conv_rhs => rw [← hm]
      rw [PMF.toOuterMeasure_map_apply]; rfl
    rw [heq]
    have hgood := hn₁ n ((le_max_left _ _).trans hn) d hd_lo hd_hi p hp0 hp1 hp_lo hp_hi
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (ovGroupPairPMF s d p hp0 hp1)
      {ω | ∀ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) → (r : ℝ) ≤ p ^ 2 * (d : ℝ) →
        ovGroupSumInt r q ω.1 ω.2 < (r : ℤ) ^ q}
    have hceq : ({ω : (Fin s → Fin d → Bool) × (Fin d → Bool) |
        ∀ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) → (r : ℝ) ≤ p ^ 2 * (d : ℝ) →
          ovGroupSumInt r q ω.1 ω.2 < (r : ℤ) ^ q})ᶜ =
        {ω | ∃ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ p ^ 2 * (d : ℝ) ∧
          (r : ℤ) ^ q ≤ ovGroupSumInt r q ω.1 ω.2} := by ext ω; simp
    rw [hceq] at hcompl
    linarith only [hgood, hcompl]
  have hN_pos : 0 < N := by
    obtain ⟨hs1, -, hs_hi⟩ := ovGroupSize_bounds hc (show 2 ≤ n by omega)
    have hs_le : (s : ℝ) ≤ (n : ℝ) := by
      calc (s : ℝ) ≤ (n : ℝ) ^ (ovSavingExp c) := hs_hi
        _ ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
              ((ovSavingExp_le hc).trans (by norm_num))
        _ = (n : ℝ) := Real.rpow_one _
    exact Nat.div_pos (by exact_mod_cast hs_le) hs1
  have hNn_pos : (0 : ℝ) < ((N * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hN_pos (show 0 < n by omega)
  have hT_pos : 0 < badThresh := by dsimp only [badThresh]; positivity
  have hsum : ∑ ij ∈ (Finset.univ : Finset (Fin N × Fin n)),
      ((ovDistribution n d p hp0 hp1).toOuterMeasure
        {ω | ∃ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ p ^ 2 * (d : ℝ) ∧
          (r : ℤ) ^ q ≤ ovGroupSumInt r q (groupSlice s ω.1 ij.1) (ω.2 ij.2)}).toReal ≤
      ((N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 20000 : ℝ)) := by
    calc ∑ ij ∈ (Finset.univ : Finset (Fin N × Fin n)), _
        ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin N × Fin n)), (n : ℝ) ^ (-(1 / 20000 : ℝ)) :=
          Finset.sum_le_sum fun ij _ => hsingle ij
      _ = ((N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 20000 : ℝ)) := by
          simp [Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
  have hmk := pmf_markov_count_le (ovDistribution n d p hp0 hp1)
    (Finset.univ : Finset (Fin N × Fin n))
    (fun ij ω => ∃ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ p ^ 2 * (d : ℝ) ∧
      (r : ℤ) ^ q ≤ ovGroupSumInt r q (groupSlice s ω.1 ij.1) (ω.2 ij.2))
    hT_pos hsum
  refine hmk.trans_eq ?_
  dsimp only [badThresh]
  rw [mul_div_mul_left _ _ hNn_pos.ne', ← Real.rpow_sub hn_pos]
  norm_num

/-- **Markov failure-budget bound for OV (hard regime)**: with `s = ovGroupSize c n`,
`N = n / s`, `q = ovDegree c n`, `r = ⌊p² d⌋`, and threshold budget
`B = (N * n) * n ^ (-1/40000)`, the probability that at least `B` pairs `(i, j) : Fin N × Fin n`
satisfy `ovGroupSumInt r q (groupSlice s X i) (Y j) ≥ r^q` is at most `n ^ (-1/40000)`. -/
theorem ov_hard_bad_pairs_whp {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      0.8 / c ≤ p ^ 2 → p ^ 2 ≤ 9 / c →
      let q := ovDegree c n
      let s := ovGroupSize c n
      let r := ⌊p ^ 2 * (d : ℝ)⌋₊
      let N := n / s
      let badThresh : ℝ := ((N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 40000 : ℝ))
      ((ovDistribution n d p hp0 hp1).toOuterMeasure
        {ω | badThresh ≤ (((Finset.univ : Finset (Fin N × Fin n)).filter fun ij =>
            (r : ℤ) ^ q ≤ ovGroupSumInt r q (groupSlice s ω.1 ij.1) (ω.2 ij.2)).card : ℝ)}).toReal ≤
        (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := ov_hard_bad_pairs_whp_any hc
  refine ⟨n₀, fun n hn d hd_lo hd_hi p hp0 hp1 hp_lo hp_hi => ?_⟩
  classical
  intro q s r N badThresh
  have hr_hi : (r : ℝ) ≤ p ^ 2 * (d : ℝ) := Nat.floor_le (by positivity)
  have hr_lo : p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) := by
    have := Nat.lt_floor_add_one (p ^ 2 * (d : ℝ)); linarith
  refine (toOuterMeasure_mono_toReal _ ?_).trans (hn₀ n hn d hd_lo hd_hi p hp0 hp1 hp_lo hp_hi)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro ij hij
  obtain ⟨hmem, hge⟩ := Finset.mem_filter.mp hij
  exact Finset.mem_filter.mpr ⟨hmem, r, hr_lo, hr_hi, hge⟩

/-- Generalized Markov failure-budget bound for CP valid for any integer threshold
`tMax ≤ (1/2 - 1/(4 √c)) d`. -/
theorem cp_bad_pairs_whp_of_le {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d tMax : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      (tMax : ℝ) ≤ ((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ) →
      let q := ovDegree c n
      let s := ovGroupSize c n
      let N := n / s
      let badThresh : ℝ := ((N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 400 : ℝ))
      ((cpDistribution n d).toOuterMeasure
        {ω | badThresh ≤ (((Finset.univ : Finset (Fin N × Fin n)).filter fun ij =>
            ((d : ℤ) - 2 * (tMax : ℤ)) ^ q ≤
              cpGroupSumInt q (groupSlice s ω.1 ij.1) (ω.2 ij.2)).card : ℝ)}).toReal ≤
        (n : ℝ) ^ (-(1 / 400 : ℝ)) := by
  obtain ⟨n₁, hn₁⟩ := cp_core_lemma_int hc
  refine ⟨max n₁ 16, fun n hn d tMax hd_lo hd_hi htMax_le => ?_⟩
  intro q s N badThresh
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsingle : ∀ ij : Fin N × Fin n,
      ((cpDistribution n d).toOuterMeasure
        {ω | ((d : ℤ) - 2 * (tMax : ℤ)) ^ q ≤
          cpGroupSumInt q (groupSlice s ω.1 ij.1) (ω.2 ij.2)}).toReal ≤
        (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
    intro ⟨i, j⟩
    have hm := cpDistribution_group_pair_marginal n d s i j
    have heq : (cpDistribution n d).toOuterMeasure
          {ω | ((d : ℤ) - 2 * (tMax : ℤ)) ^ q ≤
            cpGroupSumInt q (groupSlice s ω.1 i) (ω.2 j)} =
        (cpGroupPairPMF s d).toOuterMeasure
          {ω | ((d : ℤ) - 2 * (tMax : ℤ)) ^ q ≤ cpGroupSumInt q ω.1 ω.2} := by
      conv_rhs => rw [← hm]
      rw [PMF.toOuterMeasure_map_apply]; rfl
    rw [heq]
    have hgood : 1 - (n : ℝ) ^ (-(1 / 200 : ℝ)) ≤
        ((cpGroupPairPMF s d).toOuterMeasure
          {ω | cpGroupSumInt q ω.1 ω.2 < ((d : ℤ) - 2 * (tMax : ℤ)) ^ q}).toReal :=
      (hn₁ n ((le_max_left _ _).trans hn) d hd_lo hd_hi).trans
        (toOuterMeasure_mono_toReal _ fun ω hω => hω tMax htMax_le)
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (cpGroupPairPMF s d)
      {ω | cpGroupSumInt q ω.1 ω.2 < ((d : ℤ) - 2 * (tMax : ℤ)) ^ q}
    have hceq : ({ω : (Fin s → Fin d → Bool) × (Fin d → Bool) |
        cpGroupSumInt q ω.1 ω.2 < ((d : ℤ) - 2 * (tMax : ℤ)) ^ q})ᶜ =
        {ω | ((d : ℤ) - 2 * (tMax : ℤ)) ^ q ≤ cpGroupSumInt q ω.1 ω.2} := by ext ω; simp
    rw [hceq] at hcompl
    linarith only [hgood, hcompl]
  have hN_pos : 0 < N := by
    obtain ⟨hs1, -, hs_hi⟩ := ovGroupSize_bounds hc (show 2 ≤ n by omega)
    have hs_le : (s : ℝ) ≤ (n : ℝ) := by
      calc (s : ℝ) ≤ (n : ℝ) ^ (ovSavingExp c) := hs_hi
        _ ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
              ((ovSavingExp_le hc).trans (by norm_num))
        _ = (n : ℝ) := Real.rpow_one _
    exact Nat.div_pos (by exact_mod_cast hs_le) hs1
  have hNn_pos : (0 : ℝ) < ((N * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hN_pos (show 0 < n by omega)
  have hT_pos : 0 < badThresh := by dsimp only [badThresh]; positivity
  have hsum : ∑ ij ∈ (Finset.univ : Finset (Fin N × Fin n)),
      ((cpDistribution n d).toOuterMeasure
        {ω | ((d : ℤ) - 2 * (tMax : ℤ)) ^ q ≤
          cpGroupSumInt q (groupSlice s ω.1 ij.1) (ω.2 ij.2)}).toReal ≤
      ((N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
    calc ∑ ij ∈ (Finset.univ : Finset (Fin N × Fin n)), _
        ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin N × Fin n)), (n : ℝ) ^ (-(1 / 200 : ℝ)) :=
          Finset.sum_le_sum fun ij _ => hsingle ij
      _ = ((N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
          simp [Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
  have hmk := pmf_markov_count_le (cpDistribution n d)
    (Finset.univ : Finset (Fin N × Fin n))
    (fun ij ω => ((d : ℤ) - 2 * (tMax : ℤ)) ^ q ≤
      cpGroupSumInt q (groupSlice s ω.1 ij.1) (ω.2 ij.2))
    hT_pos hsum
  refine hmk.trans_eq ?_
  dsimp only [badThresh]
  rw [mul_div_mul_left _ _ hNn_pos.ne', ← Real.rpow_sub hn_pos]
  norm_num

/-- **Markov failure-budget bound for CP**: with `s = ovGroupSize c n`, `N = n / s`,
`q = ovDegree c n`, `tMax = ⌊(1/2 - 1/(4 √c)) d⌋`, and threshold budget
`B = (N * n) * n ^ (-1/400)`, the probability that at least `B` pairs `(i, j) : Fin N × Fin n`
satisfy `cpGroupSumInt q (groupSlice s X i) (Y j) ≥ (d - 2 tMax)^q` is at most `n ^ (-1/400)`. -/
theorem cp_bad_pairs_whp {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      let q := ovDegree c n
      let s := ovGroupSize c n
      let tMax := ⌊((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ)⌋₊
      let N := n / s
      let badThresh : ℝ := ((N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 400 : ℝ))
      ((cpDistribution n d).toOuterMeasure
        {ω | badThresh ≤ (((Finset.univ : Finset (Fin N × Fin n)).filter fun ij =>
            ((d : ℤ) - 2 * (tMax : ℤ)) ^ q ≤
              cpGroupSumInt q (groupSlice s ω.1 ij.1) (ω.2 ij.2)).card : ℝ)}).toReal ≤
        (n : ℝ) ^ (-(1 / 400 : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := cp_bad_pairs_whp_of_le hc
  refine ⟨n₀, fun n hn d hd_lo hd_hi => ?_⟩
  have hδ_le : cpThresholdDelta c ≤ 1 / 4 := by
    rw [cpThresholdDelta_eq]
    have hsqrt_gt : 1 < Real.sqrt c := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hc
    rw [div_le_iff₀ (by positivity)]; linarith
  exact hn₀ n hn d _ hd_lo hd_hi
    (Nat.floor_le (by nlinarith only [hδ_le, Nat.cast_nonneg (α := ℝ) d]))

end Papers.arxiv_2410_22477
