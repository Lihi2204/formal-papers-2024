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

public import Papers.arxiv_2410_22477.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Probability and Analytic Helper Lemmas

This module collects reusable probability, product-PMF, concentration, and analytic inequalities
shared across the OV and Closest Pair analyses of Alman, Andoni, and Zhang (`arXiv:2410.22477`).

## Main results

* `exp_neg_sq_mul_pow_le`, `exp_neg_sq_mul_pow_le_even`: sharp optimization inequality
  `exp(-λ α²) · α^q ≤ (q / (2 e λ))^(q/2)`.
* `pair_pmf_apply`, `toOuterMeasure_pair_snd`, `toOuterMeasure_pair_cond_le`,
  `toOuterMeasure_iid_pair_eval`, `toOuterMeasure_mono_toReal`,
  `toOuterMeasure_union_le_toReal`, `toOuterMeasure_biUnion_le_toReal`: outer-measure utilities for
  product and i.i.d. `PMF`s.
* `bernoulliVec_weight_tail`, `bernoulliVec_innerProd_tail`, `bernoulliVec_innerProd_fixed_upper`,
  `bernoulliVec_innerProd_fixed_lower`: Chernoff bounds for Bernoulli vectors.
* `iid_count_ge_log_mul_le`: multiplicative Chernoff bound for bucket counts in i.i.d. samples.
* `two_mul_log_logb_add_log_four_le`: elementary domination of `2 log(log₂ n) + log 4` by
  `A · log n`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Shared Gaussian-monomial optimization lemma -/

/-- For any `λ > 0`, `α > 0`, and `q ≥ 1`, `exp(-λ α²) · α^q ≤ (q / (2 e λ))^(q/2)`. -/
theorem exp_neg_sq_mul_pow_le {lam α : ℝ} {q : ℕ}
    (hlam : 0 < lam) (hα : 0 < α) (hq : 1 ≤ q) :
    Real.exp (-lam * α ^ 2) * α ^ q ≤
      ((q : ℝ) / (2 * Real.exp 1 * lam)) ^ ((q : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hbase_pos : 0 < (q : ℝ) / (2 * Real.exp 1 * lam) := by positivity
  have ht_pos : 0 < 2 * lam * α ^ 2 / (q : ℝ) := by positivity
  have hlog_le := Real.log_le_sub_one_of_pos ht_pos
  have hlog_lhs :
      Real.log (2 * lam * α ^ 2 / (q : ℝ)) =
        Real.log 2 + Real.log lam + 2 * Real.log α - Real.log (q : ℝ) := by
    rw [Real.log_div (by positivity) hq_pos.ne',
      Real.log_mul (by positivity) (pow_ne_zero 2 hα.ne'),
      Real.log_mul (by norm_num) hlam.ne', Real.log_pow]
    push_cast
    ring
  have hlog_rhs :
      Real.log ((q : ℝ) / (2 * Real.exp 1 * lam)) =
        Real.log (q : ℝ) - (Real.log 2 + 1 + Real.log lam) := by
    rw [Real.log_div hq_pos.ne' (by positivity),
      Real.log_mul (by positivity) hlam.ne',
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
      Real.log_exp]
  have hlog_expand :
      Real.log (2 * lam * α ^ 2 / (q : ℝ)) + 1 =
        2 * Real.log α - Real.log ((q : ℝ) / (2 * Real.exp 1 * lam)) := by
    rw [hlog_lhs, hlog_rhs]; ring
  have hmul : (q : ℝ) / 2 * (Real.log (2 * lam * α ^ 2 / (q : ℝ)) + 1) ≤ lam * α ^ 2 := by
    have h1 : (q : ℝ) / 2 * (2 * lam * α ^ 2 / (q : ℝ)) = lam * α ^ 2 := by
      field_simp
    calc (q : ℝ) / 2 * (Real.log (2 * lam * α ^ 2 / (q : ℝ)) + 1)
        ≤ (q : ℝ) / 2 * (2 * lam * α ^ 2 / (q : ℝ)) := by
          gcongr
          linarith
      _ = lam * α ^ 2 := h1
  rw [hlog_expand] at hmul
  have hexp_arg :
      -lam * α ^ 2 + (q : ℝ) * Real.log α ≤
        (q : ℝ) / 2 * Real.log ((q : ℝ) / (2 * Real.exp 1 * lam)) := by
    linarith
  calc Real.exp (-lam * α ^ 2) * α ^ q
      = Real.exp (-lam * α ^ 2 + (q : ℝ) * Real.log α) := by
        rw [Real.exp_add, mul_comm (q : ℝ), ← Real.rpow_def_of_pos hα, Real.rpow_natCast]
    _ ≤ Real.exp ((q : ℝ) / 2 * Real.log ((q : ℝ) / (2 * Real.exp 1 * lam))) :=
        Real.exp_le_exp.mpr hexp_arg
    _ = ((q : ℝ) / (2 * Real.exp 1 * lam)) ^ ((q : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos hbase_pos, mul_comm]

/-- Even-degree version of `exp_neg_sq_mul_pow_le`, valid for all real `α`. -/
theorem exp_neg_sq_mul_pow_le_even {lam α : ℝ} {q : ℕ}
    (hlam : 0 < lam) (hq : Even q) (hq1 : 1 ≤ q) :
    Real.exp (-lam * α ^ 2) * α ^ q ≤
      ((q : ℝ) / (2 * Real.exp 1 * lam)) ^ ((q : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hbase_pos : 0 < (q : ℝ) / (2 * Real.exp 1 * lam) := by positivity
  by_cases hα : α = 0
  · subst hα
    rw [zero_pow (by omega : q ≠ 0), mul_zero]
    exact Real.rpow_nonneg hbase_pos.le _
  · have habs_pos : 0 < |α| := abs_pos.mpr hα
    have hsq : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
    have hpow : α ^ q = |α| ^ q := by
      rcases hq with ⟨k, rfl⟩
      rw [← two_mul, pow_mul, pow_mul, sq_abs]
    rw [hsq, hpow]
    exact exp_neg_sq_mul_pow_le hlam habs_pos hq1

/-! ### Reusable PMF probability bounds for product distributions -/

/-- Pointwise evaluation of a product PMF `μ.bind fun a => ν.map fun b => (a, b)`. -/
theorem pair_pmf_apply {α β : Type*} (μ : PMF α) (ν : PMF β) (a : α) (b : β) :
    (μ.bind fun x => ν.map fun y => (x, y)) (a, b) = μ a * ν b := by
  classical
  simp only [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [hb'.symm]
  · intro a' ha'
    simp [ha'.symm]

/-- Marginal probability of an event depending only on the second component of a product PMF. -/
theorem toOuterMeasure_pair_snd {α β : Type*}
    (μ : PMF α) (ν : PMF β) (E : Set β) :
    ((μ.bind fun a => ν.map fun b => (a, b)).toOuterMeasure {ω | ω.2 ∈ E}).toReal =
      (ν.toOuterMeasure E).toReal := by
  have hmap : (μ.bind fun a => ν.map fun b => (a, b)).map Prod.snd = ν := by
    ext b
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
    exact congrArg (fun p : PMF β => p b) (PMF.map_id ν)
  have heq : (μ.bind fun a => ν.map fun b => (a, b)).toOuterMeasure {ω | ω.2 ∈ E} =
      ν.toOuterMeasure E := by
    conv_rhs => rw [← hmap]
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [heq]

/-- Union bound on PMFs in `ℝ`. -/
theorem toOuterMeasure_union_le_toReal {α : Type*}
    (μ : PMF α) (A B : Set α) :
    (μ.toOuterMeasure (A ∪ B)).toReal ≤
      (μ.toOuterMeasure A).toReal + (μ.toOuterMeasure B).toReal := by
  have hle := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) A B
  have hA : μ.toOuterMeasure A ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top μ A
  have hB : μ.toOuterMeasure B ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top μ B
  calc (μ.toOuterMeasure (A ∪ B)).toReal
      ≤ (μ.toOuterMeasure A + μ.toOuterMeasure B).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) hle
    _ = (μ.toOuterMeasure A).toReal + (μ.toOuterMeasure B).toReal := ENNReal.toReal_add hA hB

/-- Monotonicity of `toOuterMeasure.toReal` on PMFs. -/
theorem toOuterMeasure_mono_toReal {α : Type*}
    (μ : PMF α) {A B : Set α} (h : A ⊆ B) :
    (μ.toOuterMeasure A).toReal ≤ (μ.toOuterMeasure B).toReal :=
  ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ B)
    (μ.toOuterMeasure.mono h)

/-- Finite union bound over a `Finset` in `ℝ`. -/
theorem toOuterMeasure_biUnion_le_toReal {α ι : Type*}
    (μ : PMF α) (s : Finset ι) (E : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤
      ∑ i ∈ s, (μ.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (toOuterMeasure_union_le_toReal μ _ _).trans (add_le_add le_rfl ih)

/-- Conditioning bound on a product PMF without dividing by `Pr[E₁]`: if for every `b ∈ E₁`,
`Pr_{a ~ μ}[P a b] ≤ B`, then `Pr_{(a, b) ~ μ × ν}[b ∈ E₁ ∧ P a b] ≤ B`. -/
theorem toOuterMeasure_pair_cond_le {α β : Type*} [Finite α] [Finite β]
    (μ : PMF α) (ν : PMF β) (E₁ : Set β) (P : α → β → Prop) {B : ℝ} (hB : 0 ≤ B)
    (hcond : ∀ b ∈ E₁, (μ.toOuterMeasure {a | P a b}).toReal ≤ B) :
    ((μ.bind fun a => ν.map fun b => (a, b)).toOuterMeasure {ω | ω.2 ∈ E₁ ∧ P ω.1 ω.2}).toReal ≤
      B := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hprod_apply : ∀ a b,
      ((μ.bind fun x => ν.map fun y => (x, y)) (a, b)).toReal = (μ a).toReal * (ν b).toReal := by
    intro a b
    rw [pair_pmf_apply, ENNReal.toReal_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [hprod_apply]
  rw [Finset.sum_comm]
  calc ∑ b : β, ∑ a : α, (μ a).toReal * (ν b).toReal *
          (if b ∈ E₁ ∧ P a b then (1 : ℝ) else 0)
      = ∑ b : β, (ν b).toReal *
          if b ∈ E₁ then (μ.toOuterMeasure {a | P a b}).toReal else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ E₁
        · simp only [hb, true_and, ↓reduceIte]
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Set.mem_ofPred_eq]
          ring
        · simp [hb]
    _ ≤ ∑ b : β, (ν b).toReal * B := by
        refine Finset.sum_le_sum fun b _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hb : b ∈ E₁
        · simp only [hb, ↓reduceIte]; exact hcond b hb
        · simp only [hb, ↓reduceIte]; exact hB
    _ = (∑ b : β, (ν b).toReal) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Marginal over one coordinate `l : Fin s` of `iid μ s` paired with `ν`. -/
theorem toOuterMeasure_iid_pair_eval {α β : Type*}
    (μ : PMF α) (ν : PMF β) (s : ℕ) (l : Fin s) (E : Set (α × β)) :
    (((Cslib.Probability.PMF.iid μ s).bind fun grp => ν.map fun y => (grp, y)).toOuterMeasure
        {ω | (ω.1 l, ω.2) ∈ E}).toReal =
      ((μ.bind fun x => ν.map fun y => (x, y)).toOuterMeasure E).toReal := by
  have hmap :
      ((Cslib.Probability.PMF.iid μ s).bind fun grp => ν.map fun y => (grp, y)).map
          (fun ω => (ω.1 l, ω.2)) =
        μ.bind fun x => ν.map fun y => (x, y) := by
    have heval : (Cslib.Probability.PMF.iid μ s).map (fun grp => grp l) = μ := by
      rw [← Cslib.Probability.PMF.piFin_const]
      exact Cslib.Probability.PMF.piFin_map_eval _ l
    rw [PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    conv_rhs => rw [← heval]
    rw [PMF.bind_map]
    rfl
  have heq :
      ((Cslib.Probability.PMF.iid μ s).bind fun grp => ν.map fun y => (grp, y)).toOuterMeasure
          {ω | (ω.1 l, ω.2) ∈ E} =
        (μ.bind fun x => ν.map fun y => (x, y)).toOuterMeasure E := by
    conv_rhs => rw [← hmap]
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [heq]

/-! ### Concentration bounds for random Bernoulli vectors -/

/-- Two-sided Chernoff bound for the Hamming weight `‖y‖₁` of a `Bernoulli(p)` vector
(`main.tex:356`). -/
theorem bernoulliVec_weight_tail (d : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((bernoulliVecPMF d p hp0 hp1).toOuterMeasure
        {y | δ * (p * (d : ℝ)) ≤ |(hammingWeight y : ℝ) - p * (d : ℝ)|}).toReal ≤
      2 * Real.exp (-(δ ^ 2 * (p * (d : ℝ)) / 3)) := by
  have h := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul
    (p := fun _ : Fin d => bernoulliBitPMF p hp0 hp1)
    (score := fun _ b => if b then (1 : ℝ) else 0)
    (fun _ b _ => by cases b <;> norm_num) hδ0 hδ1
  rw [← Cslib.Probability.PMF.iid_eq_pi, ← bernoulliVecPMF_eq_iid] at h
  have hmean : ∑ _k : Fin d, ∑ b : Bool,
      (bernoulliBitPMF p hp0 hp1 b).toReal * (if b then (1 : ℝ) else 0) = p * (d : ℝ) := by
    simp [mul_comm]
  rw [hmean] at h
  have hset : {y : Fin d → Bool |
      δ * (p * (d : ℝ)) ≤ |(hammingWeight y : ℝ) - p * (d : ℝ)|} =
      {y : Fin d → Bool |
      δ * (p * (d : ℝ)) ≤ |∑ k : Fin d, (if y k then (1 : ℝ) else 0) - p * (d : ℝ)|} := by
    ext y; simp [hammingWeight_cast]
  rw [hset]
  exact h

/-- Two-sided Chernoff bound for the inner product `⟨x, y⟩` of two independent `Bernoulli(p)`
vectors (`main.tex:357-360`). -/
theorem bernoulliVec_innerProd_tail (d : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (((bernoulliVecPMF d p hp0 hp1).bind fun x =>
        (bernoulliVecPMF d p hp0 hp1).map fun y => (x, y)).toOuterMeasure
        {ω | δ * (p ^ 2 * (d : ℝ)) ≤ |(bitInnerProd ω.1 ω.2 : ℝ) - p ^ 2 * (d : ℝ)|}).toReal ≤
      2 * Real.exp (-(δ ^ 2 * (p ^ 2 * (d : ℝ)) / 3)) := by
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
  have h := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul
    (p := fun _ : Fin d => bitPair)
    (score := fun _ ab => if ab.1 && ab.2 then (1 : ℝ) else 0)
    (fun _ ab _ => by cases ab.1 <;> cases ab.2 <;> norm_num) hδ0 hδ1
  rw [← Cslib.Probability.PMF.iid_eq_pi] at h
  have hmean_bit : ∑ ab : Bool × Bool,
      (bitPair ab).toReal * (if ab.1 && ab.2 then (1 : ℝ) else 0) = p ^ 2 := by
    rw [Fintype.sum_prod_type]
    have happly : ∀ a b, (bitPair (a, b)).toReal =
        (bernoulliBitPMF p hp0 hp1 a).toReal * (bernoulliBitPMF p hp0 hp1 b).toReal := fun a b => by
      dsimp only [bitPair]
      rw [pair_pmf_apply, ENNReal.toReal_mul]
    simp_rw [happly, Fintype.sum_bool]
    simp [sq]
  have hmean : ∑ _k : Fin d, ∑ ab : Bool × Bool,
      (bitPair ab).toReal * (if ab.1 && ab.2 then (1 : ℝ) else 0) = p ^ 2 * (d : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmean_bit, mul_comm]
  rw [hmean] at h
  rw [hpair, PMF.toOuterMeasure_map_apply]
  have hset : (fun v : Fin d → Bool × Bool => (fun k => (v k).1, fun k => (v k).2)) ⁻¹'
        {ω | δ * (p ^ 2 * (d : ℝ)) ≤ |(bitInnerProd ω.1 ω.2 : ℝ) - p ^ 2 * (d : ℝ)|} =
      {v : Fin d → Bool × Bool |
        δ * (p ^ 2 * (d : ℝ)) ≤
          |∑ k : Fin d, (if (v k).1 && (v k).2 then (1 : ℝ) else 0) - p ^ 2 * (d : ℝ)|} := by
    ext v
    simp [bitInnerProd_cast]
  rw [hset]
  exact h

/-- Upper-tail Chernoff bound for `⟨x, y⟩` given a fixed `y` (`main.tex:366-369`). -/
theorem bernoulliVec_innerProd_fixed_upper (d : ℕ) (y : Fin d → Bool) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((bernoulliVecPMF d p hp0 hp1).toOuterMeasure
        {x | (1 + δ) * (p * (hammingWeight y : ℝ)) ≤ (bitInnerProd x y : ℝ)}).toReal ≤
      Real.exp (-(δ ^ 2 * (p * (hammingWeight y : ℝ)) / 3)) := by
  have hmean : ∑ k : Fin d, ∑ b : Bool,
      (bernoulliBitPMF p hp0 hp1 b).toReal * (if b && y k then (1 : ℝ) else 0) =
        p * (hammingWeight y : ℝ) := by
    rw [hammingWeight_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases y k <;> simp
  have h := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
    (p := fun _ : Fin d => bernoulliBitPMF p hp0 hp1)
    (score := fun k b => if b && y k then (1 : ℝ) else 0)
    (fun k b _ => by cases b <;> cases y k <;> norm_num)
    (μ := p * (hammingWeight y : ℝ)) (le_of_eq hmean) hδ0 hδ1
  rw [← Cslib.Probability.PMF.iid_eq_pi, ← bernoulliVecPMF_eq_iid] at h
  have hset : {x : Fin d → Bool |
      (1 + δ) * (p * (hammingWeight y : ℝ)) ≤ (bitInnerProd x y : ℝ)} =
      {x : Fin d → Bool |
      (1 + δ) * (p * (hammingWeight y : ℝ)) ≤
        ∑ k : Fin d, if x k && y k then (1 : ℝ) else 0} := by
    ext x; simp [bitInnerProd_cast]
  rw [hset]
  exact h

/-- Lower-tail Chernoff bound for `⟨x, y⟩` given a fixed `y` (`main.tex:373`). -/
theorem bernoulliVec_innerProd_fixed_lower (d : ℕ) (y : Fin d → Bool) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) :
    ((bernoulliVecPMF d p hp0 hp1).toOuterMeasure
        {x | (bitInnerProd x y : ℝ) ≤ (1 - δ) * (p * (hammingWeight y : ℝ))}).toReal ≤
      Real.exp (-(δ ^ 2 * (p * (hammingWeight y : ℝ)) / 2)) := by
  have hmean : ∑ k : Fin d, ∑ b : Bool,
      (bernoulliBitPMF p hp0 hp1 b).toReal * (if b && y k then (1 : ℝ) else 0) =
        p * (hammingWeight y : ℝ) := by
    rw [hammingWeight_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases y k <;> simp
  have h := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
    (p := fun _ : Fin d => bernoulliBitPMF p hp0 hp1)
    (score := fun k b => if b && y k then (1 : ℝ) else 0)
    (fun k b _ => by cases b <;> cases y k <;> norm_num)
    (μ := p * (hammingWeight y : ℝ)) (le_of_eq hmean.symm) hδ0
  rw [← Cslib.Probability.PMF.iid_eq_pi, ← bernoulliVecPMF_eq_iid] at h
  have hset : {x : Fin d → Bool |
      (bitInnerProd x y : ℝ) ≤ (1 - δ) * (p * (hammingWeight y : ℝ))} =
      {x : Fin d → Bool |
      ∑ k : Fin d, (if x k && y k then (1 : ℝ) else 0) ≤
        (1 - δ) * (p * (hammingWeight y : ℝ))} := by
    ext x; simp [bitInnerProd_cast]
  rw [hset]
  exact h

/-- Sharp multiplicative Chernoff bound for bucket counts `n_k = #{l : Fin s | P (grp l)}`:
when `Pr[P x] ≤ q` and `L ≥ 1`, `Pr[n_k ≥ L * (1 + s * q)] ≤ exp(L - 1 - L * log L)`. -/
theorem iid_count_ge_log_mul_le {α : Type*} [Finite α] (μ : PMF α) (s : ℕ)
    (P : α → Prop) [DecidablePred P] {q L : ℝ} (hq : (μ.toOuterMeasure {a | P a}).toReal ≤ q)
    (hq0 : 0 ≤ q) (hL : 1 ≤ L) :
    ((Cslib.Probability.PMF.iid μ s).toOuterMeasure
        {grp | L * (1 + (s : ℝ) * q) ≤
          ((Finset.univ.filter fun l : Fin s => P (grp l)).card : ℝ)}).toReal ≤
      Real.exp (L - 1 - L * Real.log L) := by
  have := Fintype.ofFinite α
  have hmean : ∑ _l : Fin s, ∑ a : α, (μ a).toReal * (if P a then (1 : ℝ) else 0) ≤
      1 + (s : ℝ) * q := by
    have hone : ∑ a : α, (μ a).toReal * (if P a then (1 : ℝ) else 0) =
        (μ.toOuterMeasure {a | P a}).toReal :=
      (Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite μ {a | P a}).symm
    simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith
  have h := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log
    (p := fun _ : Fin s => μ)
    (score := fun _ a => if P a then (1 : ℝ) else 0)
    (fun _ a _ => by split_ifs <;> norm_num)
    (μ := 1 + (s : ℝ) * q) (δ := L - 1) hmean (by linarith)
  rw [← Cslib.Probability.PMF.iid_eq_pi] at h
  have hset : {grp : Fin s → α | L * (1 + (s : ℝ) * q) ≤
        ((Finset.univ.filter fun l : Fin s => P (grp l)).card : ℝ)} =
      {grp : Fin s → α | (1 + (L - 1)) * (1 + (s : ℝ) * q) ≤
        ∑ l : Fin s, if P (grp l) then (1 : ℝ) else 0} := by
    ext grp
    simp only [Set.mem_ofPred_eq]
    have hcard : ((Finset.univ.filter fun l : Fin s => P (grp l)).card : ℝ) =
        ∑ l : Fin s, if P (grp l) then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]; simp
    rw [hcard, show 1 + (L - 1) = L by ring]
  rw [hset]
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hneg : (L - 1) - (1 + (L - 1)) * Real.log (1 + (L - 1)) ≤ 0 := by
    rw [show 1 + (L - 1) = L by ring]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < L by linarith))
    rw [Real.log_inv] at h1
    have h2 : L * (1 - L⁻¹) ≤ L * Real.log L :=
      mul_le_mul_of_nonneg_left (show 1 - L⁻¹ ≤ Real.log L by linarith) (by linarith : 0 ≤ L)
    have h3 : L * (1 - L⁻¹) = L - 1 := by field_simp
    linarith
  have hge1 : 1 ≤ 1 + (s : ℝ) * q := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
  rw [show 1 + (L - 1) = L by ring] at hneg ⊢
  nlinarith

/-! ### Elementary asymptotic arithmetic helpers -/

/-- Absorbing a factor of `2` into a slightly smaller negative exponent of `n`. -/
theorem two_mul_rpow_le_rpow {n : ℕ} {a b : ℝ} (hn : Real.exp (2 / (b - a)) ≤ (n : ℝ))
    (hab : a < b) :
    2 * (n : ℝ) ^ (-b) ≤ (n : ℝ) ^ (-a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn
  have hln : 2 / (b - a) ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr hn
  have h2 : Real.log 2 ≤ (b - a) * Real.log (n : ℝ) := by
    have hlog2 : Real.log 2 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hmul : 2 ≤ (b - a) * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hln (sub_pos.mpr hab).le
      have hsimp : (b - a) * (2 / (b - a)) = 2 := by field_simp
      linarith
    linarith
  rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos]
  calc 2 * Real.exp (Real.log (n : ℝ) * -b)
      = Real.exp (Real.log 2 + Real.log (n : ℝ) * -b) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (Real.log (n : ℝ) * -a) := Real.exp_le_exp.mpr (by linarith)

/-- Domination of `2 * log(log₂ n) + log 4` by `A * log n` whenever `16 / A² ≤ log n`. -/
theorem two_mul_log_logb_add_log_four_le {n : ℕ} {A : ℝ} (hn : 2 ≤ n) (hA : 0 < A)
    (hln : 16 / A ^ 2 ≤ Real.log (n : ℝ)) :
    2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log 4 ≤ A * Real.log (n : ℝ) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.5 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hln_pos hlog2_pos
  have hlogbn_le : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]; nlinarith
  have hstep1 : Real.log (Real.logb 2 (n : ℝ)) ≤ Real.log 2 + Real.log (Real.log (n : ℝ)) := by
    calc Real.log (Real.logb 2 (n : ℝ))
        ≤ Real.log (2 * Real.log (n : ℝ)) := Real.log_le_log hlogbn_pos hlogbn_le
      _ = Real.log 2 + Real.log (Real.log (n : ℝ)) :=
          Real.log_mul (by norm_num) hln_pos.ne'
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hstep2 : Real.log (Real.log (n : ℝ)) ≤ (A / 4) * Real.log (n : ℝ) + 4 / A - 2 := by
    have hdiv : Real.log (Real.log (n : ℝ)) =
        Real.log (Real.log (n : ℝ) / (4 / A)) + Real.log (4 / A) := by
      rw [Real.log_div hln_pos.ne' (by positivity)]; ring
    have ha := Real.log_le_sub_one_of_pos (show 0 < Real.log (n : ℝ) / (4 / A) by positivity)
    have hb := Real.log_le_sub_one_of_pos (show 0 < 4 / A by positivity)
    have hsimp : Real.log (n : ℝ) / (4 / A) = (A / 4) * Real.log (n : ℝ) := by field_simp
    rw [hsimp] at ha
    rw [hdiv, hsimp]
    linarith
  have h8 : 2 * (4 / A) ≤ (A / 2) * Real.log (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hln (show 0 ≤ A / 2 by positivity)
    have hsimp : (A / 2) * (16 / A ^ 2) = 2 * (4 / A) := by field_simp; ring
    linarith
  linarith

/-! ### Computable polynomial-method parameters (`ovSavingExp`, `ovDegree`, `ovGroupSize`) -/

/-- Explicit exponent saving `Θ(log log c / log c)` for `c ≥ exp 500`, and a positive constant
`1 / 50000` for bounded `1 < c < exp 500`. -/
noncomputable def ovSavingExp (c : ℝ) : ℝ :=
  if Real.exp 500 ≤ c then Real.log (Real.log c) / (1000 * Real.log c) else 1 / 50000

/-- Formula for `ovSavingExp c` when `c ≥ exp 500`. -/
theorem ovSavingExp_eq_large {c : ℝ} (hc : Real.exp 500 ≤ c) :
    ovSavingExp c = Real.log (Real.log c) / (1000 * Real.log c) := by
  unfold ovSavingExp; simp [hc]

/-- Formula for `ovSavingExp c` when `c < exp 500`. -/
theorem ovSavingExp_eq_small {c : ℝ} (hc : ¬Real.exp 500 ≤ c) :
    ovSavingExp c = 1 / 50000 := by
  unfold ovSavingExp; simp [hc]

/-- `ovSavingExp c` is strictly positive for every `c > 1`. -/
theorem ovSavingExp_pos {c : ℝ} (hc : 1 < c) : 0 < ovSavingExp c := by
  unfold ovSavingExp
  split_ifs with h
  · have hln : 500 ≤ Real.log c := (Real.le_log_iff_exp_le (by linarith)).mpr h
    have hll : 0 < Real.log (Real.log c) := Real.log_pos (by linarith)
    positivity
  · norm_num

/-- `ovSavingExp c` is at most `1 / 50000` (hence `≤ ε / 4` for `ε = 1 / 10000`). -/
theorem ovSavingExp_le {c : ℝ} (hc : 1 < c) : ovSavingExp c ≤ 1 / 50000 := by
  unfold ovSavingExp
  split_ifs with h
  · have hln : 500 ≤ Real.log c := (Real.le_log_iff_exp_le (by linarith)).mpr h
    have hln_pos : 0 < Real.log c := by linarith
    have hlog500 : Real.log 500 ≤ 7 := by
      refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
      have h7 : (2.718 : ℝ) ^ 7 ≤ Real.exp 7 := by
        rw [show Real.exp (7 : ℝ) = (Real.exp 1) ^ 7 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 7
      have hnum : (500 : ℝ) ≤ (2.718 : ℝ) ^ 7 := by norm_num
      linarith
    have htan : Real.log (Real.log c) ≤ Real.log 500 + Real.log c / 500 - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log c / 500 by linarith)
      rw [Real.log_div hln_pos.ne' (by norm_num)] at h1
      linarith
    have hsmall : Real.log (Real.log c) ≤ 0.02 * Real.log c := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  · norm_num

/-- Computable integer divisor `K_q(c)` for the polynomial degree `q`: `⌈100 log₂ c⌉` for
`c ≥ 512` and `10000` for `1 < c < 512`. -/
noncomputable def ovDegreeDivisor (c : ℝ) : ℕ :=
  if 512 ≤ c then Nat.ceil (100 * Real.logb 2 c) else 10000

/-- `ovDegreeDivisor c` is positive for every `c > 1`. -/
theorem ovDegreeDivisor_pos {c : ℝ} (hc : 1 < c) : 0 < ovDegreeDivisor c := by
  unfold ovDegreeDivisor
  split_ifs with h
  · have hpos : 0 < 100 * Real.logb 2 c := by
      have : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc
      positivity
    exact Nat.ceil_pos.mpr hpos
  · decide

/-- Even polynomial degree `q` (`main.tex:312`): `2 * (Nat.log 2 n / ovDegreeDivisor c)`,
directly computable on the Word RAM from `n` and the constant `ovDegreeDivisor c`. -/
noncomputable def ovDegree (c : ℝ) (n : ℕ) : ℕ :=
  2 * (Nat.log 2 n / ovDegreeDivisor c)

/-- Explicit formula for `ovDegree`. -/
theorem ovDegree_eq (c : ℝ) (n : ℕ) :
    ovDegree c n = 2 * (Nat.log 2 n / ovDegreeDivisor c) := by
  unfold ovDegree; rfl

/-- `ovDegree c n` is always even. -/
theorem even_ovDegree (c : ℝ) (n : ℕ) : Even (ovDegree c n) := by
  unfold ovDegree; exact even_two_mul _

private theorem natLog_gt_logb_sub_one {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) :
    Real.logb 2 (n : ℝ) - 1 < (Nat.log 2 n : ℝ) := by
  have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlb : Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
    Real.logb_lt_logb (by norm_num) hn_pos hlt
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Nat.cast_add, Nat.cast_one] at hlb
  linarith

/-- Tight upper and lower bounds on `ovDegree c n` for `c ≥ 512` and large `n`. -/
theorem ovDegree_bounds_large {c : ℝ} {n : ℕ} (hc512 : 512 ≤ c) (hn : 2 ≤ n)
    (hln : 200000 * Real.log c + 200000 ≤ Real.log (n : ℝ)) :
    0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) ≤ (ovDegree c n : ℝ) ∧
      (ovDegree c n : ℝ) ≤ Real.log (n : ℝ) / (50 * Real.log c) := by
  have hc1 : 1 < c := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln_c_pos : 0 < Real.log c := Real.log_pos hc1
  have hlogbc_ge9 : (9 : ℝ) ≤ Real.logb 2 c := by
    calc (9 : ℝ) = Real.logb 2 (2 ^ (9 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 c :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; linarith)
  have hK_eq : ovDegreeDivisor c = Nat.ceil (100 * Real.logb 2 c) := by
    unfold ovDegreeDivisor; simp [hc512]
  set K := ovDegreeDivisor c
  have hK_lo : 100 * Real.logb 2 c ≤ (K : ℝ) := by rw [hK_eq]; exact Nat.le_ceil _
  have hK_hi : (K : ℝ) < 100 * Real.logb 2 c + 1 := by
    rw [hK_eq]; exact Nat.ceil_lt_add_one (by positivity)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_ratio : (K : ℝ) ≤ 1.002 * (100 * Real.logb 2 c) := by nlinarith
  have hnatLog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := Real.natLog_le_logb n 2
  have hnatLog_gt : Real.logb 2 (n : ℝ) - 1 < (Nat.log 2 n : ℝ) := natLog_gt_logb_sub_one hn_pos
  have hdiv_le : ((Nat.log 2 n / K : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK_pos]
    exact_mod_cast Nat.div_mul_le_self (Nat.log 2 n) K
  have hdiv_gt : (Nat.log 2 n : ℝ) / (K : ℝ) - 1 < ((Nat.log 2 n / K : ℕ) : ℝ) := by
    have h1 : Nat.log 2 n < (Nat.log 2 n / K + 1) * K := by
      have hK_nat : 0 < K := ovDegreeDivisor_pos hc1
      have := Nat.lt_div_mul_add (a := Nat.log 2 n) hK_nat
      rw [Nat.add_one_mul]; omega
    have h2 : (Nat.log 2 n : ℝ) < (((Nat.log 2 n / K : ℕ) : ℝ) + 1) * (K : ℝ) := by
      exact_mod_cast h1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos]; exact h2
  have hlogbc_eq : Real.logb 2 (n : ℝ) / (100 * Real.logb 2 c) =
      Real.log (n : ℝ) / (100 * Real.log c) := by simp only [Real.logb]; field_simp
  have hq_cast : (ovDegree c n : ℝ) = 2 * ((Nat.log 2 n / K : ℕ) : ℝ) := by
    rw [ovDegree_eq]; push_cast; rfl
  rw [hq_cast]
  have hlogbn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  constructor
  · have h1 : Real.logb 2 (n : ℝ) / (1.002 * (100 * Real.logb 2 c)) ≤
        Real.logb 2 (n : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_left hlogbn_nn hK_pos hK_ratio
    have h2 : 1 / (K : ℝ) ≤ 1 / 900 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : (Real.logb 2 (n : ℝ) - 1) / (K : ℝ) =
        Real.logb 2 (n : ℝ) / (K : ℝ) - 1 / (K : ℝ) := by ring
    have h4 : Real.logb 2 (n : ℝ) / (1.002 * (100 * Real.logb 2 c)) =
        (1 / 1.002) * (Real.log (n : ℝ) / (100 * Real.log c)) := by
      rw [← hlogbc_eq]; ring
    have hbig : 2000 ≤ Real.log (n : ℝ) / (100 * Real.log c) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hstep : (Real.logb 2 (n : ℝ) - 1) / (K : ℝ) < (Nat.log 2 n : ℝ) / (K : ℝ) :=
      div_lt_div_of_pos_right hnatLog_gt hK_pos
    have hsimp : Real.log (n : ℝ) / (50 * Real.log c) =
        2 * (Real.log (n : ℝ) / (100 * Real.log c)) := by ring
    rw [hsimp]
    linarith
  · have h1 : (Nat.log 2 n : ℝ) / (K : ℝ) ≤ Real.logb 2 (n : ℝ) / (100 * Real.logb 2 c) :=
      (div_le_div_of_nonneg_right hnatLog_le hK_pos.le).trans
        (div_le_div_of_nonneg_left hlogbn_nn (by positivity) hK_lo)
    rw [hlogbc_eq] at h1
    have hsimp : Real.log (n : ℝ) / (50 * Real.log c) =
        2 * (Real.log (n : ℝ) / (100 * Real.log c)) := by ring
    rw [hsimp]
    linarith

/-- Lower bound `Real.log n / 40000 ≤ ovDegree c n` for `1 < c < exp 500` and large `n`. -/
theorem ovDegree_lo_small {c : ℝ} {n : ℕ} (hc : 1 < c) (hc_small : ¬(Real.exp 500 ≤ c))
    (hn : 2 ≤ n) (hln_ge1 : 200000 ≤ Real.log (n : ℝ)) :
    Real.log (n : ℝ) / 40000 ≤ (ovDegree c n : ℝ) := by
  have hc_pos : 0 < c := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogbn_ge_ln : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith
  have hln_lt : Real.log c < 500 := by
    by_contra h; push Not at h; exact hc_small ((Real.le_log_iff_exp_le hc_pos).mp h)
  have hnatLog_gt : Real.logb 2 (n : ℝ) - 1 < (Nat.log 2 n : ℝ) := natLog_gt_logb_sub_one hn_pos
  set K := ovDegreeDivisor c
  have hK_pos_nat : 0 < K := ovDegreeDivisor_pos hc
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_nat
  have hdiv_gt : (Nat.log 2 n : ℝ) / (K : ℝ) - 1 < ((Nat.log 2 n / K : ℕ) : ℝ) := by
    have h1 : Nat.log 2 n < (Nat.log 2 n / K + 1) * K := by
      have := Nat.lt_div_mul_add (a := Nat.log 2 n) hK_pos_nat; rw [Nat.add_one_mul]; omega
    have h2 : (Nat.log 2 n : ℝ) < (((Nat.log 2 n / K : ℕ) : ℝ) + 1) * (K : ℝ) := by
      exact_mod_cast h1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos]; exact h2
  have hK_le : (K : ℝ) ≤ 75000 := by
    dsimp only [K]; unfold ovDegreeDivisor
    split_ifs with hc512
    · have h1 : (Nat.ceil (100 * Real.logb 2 c) : ℝ) < 100 * Real.logb 2 c + 1 :=
        Nat.ceil_lt_add_one (by have := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hc; positivity)
      have h2 : Real.logb 2 c < 500 / 0.69 := by
        rw [Real.logb, div_lt_div_iff₀ hlog2_pos (by norm_num)]
        have hgt : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
        nlinarith [Real.log_pos hc]
      linarith
    · norm_num
  have hq_cast : (ovDegree c n : ℝ) = 2 * ((Nat.log 2 n / K : ℕ) : ℝ) := by
    rw [ovDegree_eq]; push_cast; rfl
  rw [hq_cast]
  have hlogbn_div : Real.log (n : ℝ) / (7 / 10 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_left hln_pos.le hlog2_pos (by linarith)
  have h1 : (Real.log (n : ℝ) / (7 / 10 : ℝ) - 1) / 75000 ≤ (Nat.log 2 n : ℝ) / (K : ℝ) :=
    (div_le_div_of_nonneg_left (by linarith) hK_pos hK_le).trans
      (div_le_div_of_nonneg_right (by linarith) hK_pos.le)
  have h75 : (Real.log (n : ℝ) / (7 / 10 : ℝ) - 1) / 75000 =
      Real.log (n : ℝ) / 52500 - 1 / 75000 := by ring
  linarith

/-- Upper bound `ovDegree c n ≤ Real.logb 2 n / 5000` when `c < 512`. -/
theorem ovDegree_le_small {c : ℝ} (n : ℕ) (hc : ¬512 ≤ c) :
    (ovDegree c n : ℝ) ≤ Real.logb 2 (n : ℝ) / 5000 := by
  have hK : ovDegreeDivisor c = 10000 := by unfold ovDegreeDivisor; simp [hc]
  rw [ovDegree_eq, hK, Nat.cast_mul, Nat.cast_ofNat]
  have h1 : ((Nat.log 2 n / 10000 : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) / 10000 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self (Nat.log 2 n) 10000
  have h2 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := Real.natLog_le_logb n 2
  linarith

/-- Computable integer divisor `K_s(c) = ⌈1 / ovSavingExp c⌉` for the group size `s`. -/
noncomputable def ovGroupDivisor (c : ℝ) : ℕ :=
  Nat.ceil (1 / ovSavingExp c)

/-- `ovGroupDivisor c` is at least `50000` for every `c > 1`. -/
theorem ovGroupDivisor_ge {c : ℝ} (hc : 1 < c) : 50000 ≤ ovGroupDivisor c := by
  unfold ovGroupDivisor
  have hpos := ovSavingExp_pos hc
  have hle := ovSavingExp_le hc
  have h50 : (50000 : ℝ) ≤ 1 / ovSavingExp c := by rw [le_div_iff₀ hpos]; linarith
  exact_mod_cast h50.trans (Nat.le_ceil _)

/-- Power-of-two group size `s = 2 ^ (Nat.log 2 n / ovGroupDivisor c) = n ^ Θ(log log c / log c)`,
directly computable on the Word RAM from `n` and `ovGroupDivisor c`. -/
noncomputable def ovGroupSize (c : ℝ) (n : ℕ) : ℕ :=
  2 ^ (Nat.log 2 n / ovGroupDivisor c)

/-- Explicit formula for `ovGroupSize`. -/
theorem ovGroupSize_eq (c : ℝ) (n : ℕ) :
    ovGroupSize c n = 2 ^ (Nat.log 2 n / ovGroupDivisor c) := by
  unfold ovGroupSize; rfl

/-- `ovGroupSize c n` is positive and satisfies
`(1/4) * n^(ovSavingExp c / 2) ≤ s ≤ n^(ovSavingExp c)`. -/
theorem ovGroupSize_bounds {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ovGroupSize c n ∧
      (n : ℝ) ^ (ovSavingExp c / 2) / 4 ≤ (ovGroupSize c n : ℝ) ∧
      (ovGroupSize c n : ℝ) ≤ (n : ℝ) ^ (ovSavingExp c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hlogn_pos hlog2_pos
  have hsav_pos : 0 < ovSavingExp c := ovSavingExp_pos hc
  set K := ovGroupDivisor c
  have hK_ge : 50000 ≤ K := ovGroupDivisor_ge hc
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK_lo : 1 / ovSavingExp c ≤ (K : ℝ) := Nat.le_ceil _
  have hK_hi : (K : ℝ) < 1 / ovSavingExp c + 1 := Nat.ceil_lt_add_one (by positivity)
  have hinvK_le : 1 / (K : ℝ) ≤ ovSavingExp c := by
    rw [div_le_iff₀ hK_pos]; have := (div_le_iff₀ hsav_pos).mp hK_lo; linarith
  have hinvK_ge : ovSavingExp c / 2 ≤ 1 / (K : ℝ) := by
    have h1 : (K : ℝ) ≤ 2 / ovSavingExp c := by
      have hge1 : (1 : ℝ) ≤ 1 / ovSavingExp c := by
        rw [le_div_iff₀ hsav_pos]; linarith [ovSavingExp_le hc]
      have htwo : 2 / ovSavingExp c = 1 / ovSavingExp c + 1 / ovSavingExp c := by ring
      linarith
    rw [le_div_iff₀ hK_pos]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ovSavingExp c / 2)
    have hsimp : ovSavingExp c / 2 * (2 / ovSavingExp c) = 1 := by field_simp
    linarith
  have hnatLog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := Real.natLog_le_logb n 2
  have hnatLog_gt : Real.logb 2 (n : ℝ) - 1 < (Nat.log 2 n : ℝ) := natLog_gt_logb_sub_one hn_pos
  set e := Nat.log 2 n / K
  have he_le : (e : ℝ) ≤ ovSavingExp c * Real.logb 2 (n : ℝ) := by
    have h1 : (e : ℝ) ≤ (Nat.log 2 n : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos]; exact_mod_cast Nat.div_mul_le_self (Nat.log 2 n) K
    calc (e : ℝ) ≤ Real.logb 2 (n : ℝ) / (K : ℝ) :=
          h1.trans (div_le_div_of_nonneg_right hnatLog_le hK_pos.le)
      _ = (1 / (K : ℝ)) * Real.logb 2 (n : ℝ) := by ring
      _ ≤ ovSavingExp c * Real.logb 2 (n : ℝ) :=
          mul_le_mul_of_nonneg_right hinvK_le hlogbn_pos.le
  have he_ge : (ovSavingExp c / 2) * Real.logb 2 (n : ℝ) - 2 ≤ (e : ℝ) := by
    have hdiv_gt : (Nat.log 2 n : ℝ) / (K : ℝ) - 1 < (e : ℝ) := by
      have h1 : Nat.log 2 n < (e + 1) * K := by
        have := Nat.lt_div_mul_add (a := Nat.log 2 n) (show 0 < K by omega)
        rw [Nat.add_one_mul]; omega
      have h2 : (Nat.log 2 n : ℝ) < ((e : ℝ) + 1) * (K : ℝ) := by exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos]; exact h2
    have h1K : 1 / (K : ℝ) ≤ 1 := by
      rw [div_le_one hK_pos]; exact_mod_cast (show 1 ≤ K by omega)
    have hstep : (Real.logb 2 (n : ℝ) - 1) / (K : ℝ) < (Nat.log 2 n : ℝ) / (K : ℝ) :=
      div_lt_div_of_pos_right hnatLog_gt hK_pos
    have hmul : (ovSavingExp c / 2) * Real.logb 2 (n : ℝ) ≤ (1 / (K : ℝ)) * Real.logb 2 (n : ℝ) :=
      mul_le_mul_of_nonneg_right hinvK_ge hlogbn_pos.le
    have hsplit : (Real.logb 2 (n : ℝ) - 1) / (K : ℝ) =
        (1 / (K : ℝ)) * Real.logb 2 (n : ℝ) - 1 / (K : ℝ) := by ring
    linarith
  have h2pow : ∀ α : ℝ, (2 : ℝ) ^ (α * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ α := fun α => by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn_pos, Real.logb]
    congr 1; field_simp
  refine ⟨Nat.one_le_two_pow, ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ ((ovSavingExp c / 2) * Real.logb 2 (n : ℝ) - 2) ≤ (2 : ℝ) ^ (e : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he_ge
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), h2pow, Real.rpow_natCast,
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at h1
    simpa [ovGroupSize, e] using h1
  · have h2 : (2 : ℝ) ^ (e : ℝ) ≤ (2 : ℝ) ^ (ovSavingExp c * Real.logb 2 (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le
    rw [h2pow, Real.rpow_natCast] at h2
    simpa [ovGroupSize, e] using h2

end Papers.arxiv_2410_22477
