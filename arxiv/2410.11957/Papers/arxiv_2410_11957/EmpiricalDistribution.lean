module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Wadhwa, Laura Lewis, Elham Kashefi,
   Mina Doosti, "Agnostic Process Tomography", arXiv:2410.11957,
   https://arxiv.org/abs/2410.11957, DOI: https://doi.org/10.1103/q2nb-zg9m. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BoundedDifferences
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Estimation of a Discrete Distribution (Lemma 1)

Formalization of Lemma 1 (`\label{lem:dist-learning}`, `main.tex:234-241`, citing Theorem 9 of
Canonne [2020]) of `arXiv:2410.11957` (*Agnostic Process Tomography*): given `N` i.i.d. samples
from a discrete probability distribution `p` over a set `X`, the empirical distribution `p'`
simultaneously satisfies the `ℓ_∞` guarantee `|p(x) - p'(x)| ≤ ε` for all `x ∈ X` and the `ℓ_2`
guarantee `√(∑_x |p(x) - p'(x)|²) ≤ ε` with probability at least `1 - δ` whenever
`N = O(log(1 / δ) / ε²)`, independent of `|X|`.

## Main definitions

* `Papers.arxiv_2410_11957.empiricalProb`: empirical probability mass `p'(x)` from `N` samples.
* `Papers.arxiv_2410_11957.empiricalL2Dist`: `ℓ_2` distance `√(∑_x |p(x) - p'(x)|²)` for finite
  support types.

## Main results

* `Papers.arxiv_2410_11957.empiricalL2Dist_hasBoundedDifferences`: McDiarmid bounded-differences
  constant `√2 / N` for `‖p - p'‖₂`.
* `Papers.arxiv_2410_11957.expected_empiricalL2Dist_le`: `E[‖p - p'‖₂] ≤ 1 / √N`.
* `Papers.arxiv_2410_11957.lemma_1_empirical_distribution`: exact Canonne Theorem 9 bound
  (`N ≥ 2 (1 + log(1 / δ)) / ε²` suffices for all `ε > 0`, `δ ∈ (0, 1)`).
* `Papers.arxiv_2410_11957.lemma_1_empirical_distribution_bigO`: `O(log(1 / δ) / ε²)` form
  (`N ≥ 6 log(1 / δ) / ε²` suffices for all `ε > 0`, `δ ∈ (0, 1 / 2]`).
-/

public section

namespace Papers.arxiv_2410_11957

open Finset Cslib.Probability
open scoped BigOperators

section EmpiricalDist

variable {α : Type*}

/-- Empirical probability `p'(x) = |{j ∈ Fin N : ω j = x}| / N` from `N` samples `ω`. -/
noncomputable def empiricalProb [DecidableEq α] {N : ℕ} (ω : Fin N → α) (x : α) : ℝ :=
  ((Finset.univ.filter fun j : Fin N => ω j = x).card : ℝ) / (N : ℝ)

theorem empiricalProb_eq_sum_indicator [DecidableEq α] {N : ℕ} (ω : Fin N → α) (x : α) :
    empiricalProb ω x = (∑ j : Fin N, if ω j = x then (1 : ℝ) else 0) / (N : ℝ) := by
  simp only [empiricalProb, Finset.sum_boole]

/-- The `ℓ_2` distance `√(∑_{x ∈ α} |p(x) - p'(x)|²)` between `p` and its empirical distribution
from `N` samples `ω`. -/
noncomputable def empiricalL2Dist [Fintype α] [DecidableEq α] (p : PMF α) {N : ℕ}
    (ω : Fin N → α) : ℝ :=
  Real.sqrt (∑ x : α, |(p x).toReal - empiricalProb ω x| ^ 2)

theorem empiricalL2Dist_nonneg [Fintype α] [DecidableEq α] (p : PMF α) {N : ℕ}
    (ω : Fin N → α) : 0 ≤ empiricalL2Dist p ω :=
  Real.sqrt_nonneg _

theorem abs_sub_empiricalProb_le_empiricalL2Dist [Fintype α] [DecidableEq α] (p : PMF α) {N : ℕ}
    (ω : Fin N → α) (x : α) :
    |(p x).toReal - empiricalProb ω x| ≤ empiricalL2Dist p ω := by
  rw [empiricalL2Dist, ← Real.sqrt_sq (abs_nonneg _)]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun y => |(p y).toReal - empiricalProb ω y| ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ x))

/-- Changing one sample changes `‖p - p'‖₂` by at most `√2 / N`. -/
theorem empiricalL2Dist_hasBoundedDifferences [Fintype α] [DecidableEq α] (p : PMF α) {N : ℕ}
    (hN : 0 < N) :
    HasBoundedDifferences (empiricalL2Dist p (N := N))
      (fun _ : Fin N => Real.sqrt 2 / (N : ℝ)) := by
  intro ω i a
  let ω' : Fin N → α := Function.update ω i a
  let u : EuclideanSpace ℝ α := WithLp.toLp 2 (fun x => (p x).toReal - empiricalProb ω x)
  let v : EuclideanSpace ℝ α := WithLp.toLp 2 (fun x => (p x).toReal - empiricalProb ω' x)
  have hu : empiricalL2Dist p ω = ‖u‖ := by
    rw [empiricalL2Dist, EuclideanSpace.norm_eq]
    simp only [u, Real.norm_eq_abs]
  have hv : empiricalL2Dist p ω' = ‖v‖ := by
    rw [empiricalL2Dist, EuclideanSpace.norm_eq]
    simp only [v, Real.norm_eq_abs]
  change |empiricalL2Dist p ω' - empiricalL2Dist p ω| ≤ Real.sqrt 2 / (N : ℝ)
  rw [abs_sub_comm, hu, hv]
  refine (abs_norm_sub_norm_le u v).trans ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff : ∀ x : α, (u - v).ofLp x =
      ((if a = x then (1 : ℝ) else 0) - (if ω i = x then (1 : ℝ) else 0)) / (N : ℝ) := by
    intro x
    change ((p x).toReal - empiricalProb ω x) - ((p x).toReal - empiricalProb ω' x) = _
    rw [sub_sub_sub_cancel_left, empiricalProb_eq_sum_indicator, empiricalProb_eq_sum_indicator,
      ← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin N,
        ((if ω' j = x then (1 : ℝ) else 0) - (if ω j = x then (1 : ℝ) else 0)) =
          if j = i then (if a = x then (1 : ℝ) else 0) - (if ω i = x then (1 : ℝ) else 0)
          else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp [ω']
      · simp [ω', hj]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hsq : ‖u - v‖ ^ 2 ≤ (Real.sqrt 2 / (N : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, hdiff, div_pow, ← Finset.sum_div]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    by_cases ha : a = ω i
    · subst ha
      simp
    · have hpt : ∀ x : α, ((if a = x then (1 : ℝ) else 0) - (if ω i = x then (1 : ℝ) else 0)) ^ 2 =
          (if x = a then (1 : ℝ) else 0) + (if x = ω i then (1 : ℝ) else 0) := by
        intro x
        by_cases hxa : x = a
        · subst hxa
          have hne : ω i ≠ x := Ne.symm ha
          simp [ha, hne]
        · by_cases hxw : x = ω i
          · subst hxw
            simp [ha, hxa]
          · simp [hxa, hxw, Ne.symm hxa, Ne.symm hxw]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a,
        Finset.sum_ite_eq' Finset.univ (ω i)]
      simp only [Finset.mem_univ, ↓reduceIte]
      norm_num
  have hnonneg : 0 ≤ Real.sqrt 2 / (N : ℝ) := by positivity
  nlinarith [norm_nonneg (u - v)]

/-- Variance of the empirical frequency at a single coordinate `x` equals
`p(x) (1 - p(x)) / N`. -/
private theorem expected_sq_sub_empiricalProb [Fintype α] [DecidableEq α] (p : PMF α) {N : ℕ}
    (hN : 0 < N) (x : α) :
    ∑ ω : Fin N → α, (Cslib.Probability.PMF.pi (fun _ : Fin N => p) ω).toReal *
        ((p x).toReal - empiricalProb ω x) ^ 2 =
      (p x).toReal * (1 - (p x).toReal) / (N : ℝ) := by
  let g : α → ℝ := fun a => (if a = x then (1 : ℝ) else 0) - (p x).toReal
  have hg_mean : ∑ a : α, (p a).toReal * g a = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ x, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal]
    simp
  have hg_sq : ∑ a : α, (p a).toReal * g a ^ 2 = (p x).toReal * (1 - (p x).toReal) := by
    have hexp : ∀ a : α, (p a).toReal * g a ^ 2 =
        (if a = x then (p a).toReal * (1 - 2 * (p x).toReal) else 0) +
          (p a).toReal * (p x).toReal ^ 2 := by
      intro a
      by_cases hax : a = x
      · subst hax; simp [g]; ring
      · simp [g, hax]
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal]
    simp only [Finset.mem_univ, ↓reduceIte, one_mul]
    ring
  have hrew : ∀ ω : Fin N → α,
      ((p x).toReal - empiricalProb ω x) ^ 2 =
        (∑ j : Fin N, ∑ k : Fin N, g (ω j) * g (ω k)) / (N : ℝ) ^ 2 := by
    intro ω
    have hsub : (p x).toReal - empiricalProb ω x = -(∑ j : Fin N, g (ω j)) / (N : ℝ) := by
      rw [empiricalProb_eq_sum_indicator]
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hNne]
      ring
    rw [hsub, div_pow, neg_sq, sq, Finset.sum_mul_sum]
  simp_rw [hrew, ← mul_div_assoc]
  rw [← Finset.sum_div]
  have hdouble :
      (∑ ω : Fin N → α, (Cslib.Probability.PMF.pi (fun _ : Fin N => p) ω).toReal *
          ∑ j : Fin N, ∑ k : Fin N, g (ω j) * g (ω k)) =
        (N : ℝ) * ((p x).toReal * (1 - (p x).toReal)) := by
    trans ∑ j : Fin N, ∑ k : Fin N,
        ∑ ω : Fin N → α, (Cslib.Probability.PMF.pi (fun _ : Fin N => p) ω).toReal *
          (g (ω j) * g (ω k))
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    · have hpair : ∀ j k : Fin N,
          (∑ ω : Fin N → α, (Cslib.Probability.PMF.pi (fun _ : Fin N => p) ω).toReal *
            (g (ω j) * g (ω k))) =
            if j = k then (p x).toReal * (1 - (p x).toReal) else 0 := by
        intro j k
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, ← sq]
          rw [Cslib.Probability.PMF.sum_pi_mul_eval (p := fun _ : Fin N => p) j (fun a => g a ^ 2)]
          exact hg_sq
        · simp only [hjk, ↓reduceIte]
          have hfact :
              (∑ ω : Fin N → α, (Cslib.Probability.PMF.pi (fun _ : Fin N => p) ω).toReal *
                (g (ω j) * g (ω k))) =
              (∑ ω : Fin N → α, ∏ l : Fin N,
                (p (ω l)).toReal * (if l = j then g (ω l) else 1) *
                  (if l = k then g (ω l) else 1)) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
            simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j,
              Finset.prod_ite_eq' Finset.univ k, Finset.mem_univ, ↓reduceIte]
            ring
          rw [hfact]
          have hprod := (Fintype.prod_sum (fun (l : Fin N) (a : α) =>
            (p a).toReal * (if l = j then g a else 1) * (if l = k then g a else 1))).symm
          rw [hprod]
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          simp only [↓reduceIte, hjk, mul_one]
          exact hg_mean
      trans ∑ j : Fin N, ∑ k : Fin N,
          if j = k then (p x).toReal * (1 - (p x).toReal) else 0
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hpair j k
      · simp only [Finset.sum_ite_eq Finset.univ, Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdouble]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNne]

/-- Expected `ℓ_2` distance between `p` and its `N`-sample empirical distribution is at most
`1 / √N`. -/
theorem expected_empiricalL2Dist_le [Fintype α] [DecidableEq α] (p : PMF α) {N : ℕ} (hN : 0 < N) :
    ∑ ω : Fin N → α, (Cslib.Probability.PMF.pi (fun _ : Fin N => p) ω).toReal *
        empiricalL2Dist p ω ≤ 1 / Real.sqrt (N : ℝ) := by
  let π := Cslib.Probability.PMF.pi (fun _ : Fin N => p)
  have hsq_mean :
      ∑ ω : Fin N → α, (π ω).toReal * (empiricalL2Dist p ω) ^ 2 ≤ 1 / (N : ℝ) := by
    have hsq_eq : ∀ ω : Fin N → α,
        (empiricalL2Dist p ω) ^ 2 = ∑ x : α, ((p x).toReal - empiricalProb ω x) ^ 2 := by
      intro ω
      rw [empiricalL2Dist, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun x _ => sq_abs _
    simp_rw [hsq_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hvar : ∀ x : α,
        ∑ ω : Fin N → α, (π ω).toReal * ((p x).toReal - empiricalProb ω x) ^ 2 ≤
          (p x).toReal / (N : ℝ) := by
      intro x
      rw [expected_sq_sub_empiricalProb p hN x]
      have hp0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      nlinarith
    calc
      ∑ x : α, ∑ ω : Fin N → α, (π ω).toReal * ((p x).toReal - empiricalProb ω x) ^ 2
          ≤ ∑ x : α, (p x).toReal / (N : ℝ) := Finset.sum_le_sum fun x _ => hvar x
      _ = (∑ x : α, (p x).toReal) / (N : ℝ) := (Finset.sum_div _ _ _).symm
      _ = 1 / (N : ℝ) := by rw [Cslib.Probability.PMF.sum_toReal]
  have hcs :
      (∑ ω : Fin N → α, (π ω).toReal * empiricalL2Dist p ω) ^ 2 ≤
        (∑ ω : Fin N → α, (π ω).toReal) *
          (∑ ω : Fin N → α, (π ω).toReal * (empiricalL2Dist p ω) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ω : Fin N → α => Real.sqrt (π ω).toReal)
      (fun ω : Fin N → α => Real.sqrt (π ω).toReal * empiricalL2Dist p ω)
    have h1 : ∀ ω : Fin N → α,
        Real.sqrt (π ω).toReal * (Real.sqrt (π ω).toReal * empiricalL2Dist p ω) =
          (π ω).toReal * empiricalL2Dist p ω := by
      intro ω
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have h2 : ∀ ω : Fin N → α, (Real.sqrt (π ω).toReal) ^ 2 = (π ω).toReal := fun ω =>
      Real.sq_sqrt ENNReal.toReal_nonneg
    have h3 : ∀ ω : Fin N → α,
        (Real.sqrt (π ω).toReal * empiricalL2Dist p ω) ^ 2 =
          (π ω).toReal * (empiricalL2Dist p ω) ^ 2 := by
      intro ω
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    simpa only [h1, h2, h3] using h
  rw [Cslib.Probability.PMF.sum_toReal, one_mul] at hcs
  have hbound : (∑ ω : Fin N → α, (π ω).toReal * empiricalL2Dist p ω) ^ 2 ≤
      (1 / Real.sqrt (N : ℝ)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact hcs.trans hsq_mean
  have hnonneg : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
  have hmean_nn : 0 ≤ ∑ ω : Fin N → α, (π ω).toReal * empiricalL2Dist p ω :=
    Finset.sum_nonneg fun ω _ => mul_nonneg ENNReal.toReal_nonneg (empiricalL2Dist_nonneg p ω)
  nlinarith

/-- **Lemma 1** (`\label{lem:dist-learning}`, `main.tex:234-241`; Theorem 9 of Canonne [2020]):
empirical estimation of any discrete probability distribution `p` over a finite set `α`.
For any `ε > 0` and `δ ∈ (0, 1)`, taking `N ≥ 2 (1 + log(1 / δ)) / ε²` i.i.d. samples from `p`
simultaneously guarantees with probability at least `1 - δ` that
1. `|p(x) - p'(x)| ≤ ε` for all `x ∈ α`, and
2. `√(∑_{x ∈ α} |p(x) - p'(x)|²) ≤ ε`. -/
theorem lemma_1_empirical_distribution [Fintype α] [DecidableEq α] (p : PMF α)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ}
    (hN : 2 * (1 + Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.pi (fun _ : Fin N => p)).toOuterMeasure
      {ω | (∀ x : α, |(p x).toReal - empiricalProb ω x| ≤ ε) ∧
        empiricalL2Dist p ω ≤ ε}).toReal := by
  let π := Cslib.Probability.PMF.pi (fun _ : Fin N => p)
  have hL_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := by
    have : 0 < 2 * (1 + Real.log (1 / δ)) / ε ^ 2 := by positivity
    linarith
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos_real
  have hsq_ineq : (1 + Real.sqrt (Real.log (1 / δ))) ^ 2 ≤ 2 * (1 + Real.log (1 / δ)) := by
    have h1 : 0 ≤ (1 - Real.sqrt (Real.log (1 / δ))) ^ 2 := sq_nonneg _
    have h2 : (Real.sqrt (Real.log (1 / δ))) ^ 2 = Real.log (1 / δ) :=
      Real.sq_sqrt hL_pos.le
    nlinarith
  have hN_eps : (1 + Real.sqrt (Real.log (1 / δ))) ^ 2 ≤ (Real.sqrt (N : ℝ) * ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hN_pos_real.le]
    have hmul : 2 * (1 + Real.log (1 / δ)) ≤ (N : ℝ) * ε ^ 2 := by
      exact (div_le_iff₀ (sq_pos_of_pos hε)).mp hN
    linarith
  have hsqrtN_eps : 1 + Real.sqrt (Real.log (1 / δ)) ≤ Real.sqrt (N : ℝ) * ε := by
    nlinarith [Real.sqrt_nonneg (Real.log (1 / δ)), mul_pos hsqrtN_pos hε]
  let t : ℝ := ε - 1 / Real.sqrt (N : ℝ)
  have ht_ge : Real.sqrt (Real.log (1 / δ)) / Real.sqrt (N : ℝ) ≤ t := by
    dsimp only [t]
    rw [div_le_iff₀ hsqrtN_pos]
    have h1 : (ε - 1 / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) * ε - 1 := by
      field_simp [hsqrtN_pos.ne']
    linarith
  have ht_nonneg : 0 ≤ t := le_trans (by positivity) ht_ge
  have hbd := empiricalL2Dist_hasBoundedDifferences p hN_pos
  have hmc := hbd.pi_ge_mean_add (fun _ : Fin N => p) ht_nonneg
  have hmean := expected_empiricalL2Dist_le p hN_pos
  -- Relate the bad event to the McDiarmid tail event.
  let good : Set (Fin N → α) :=
    {ω | (∀ x : α, |(p x).toReal - empiricalProb ω x| ≤ ε) ∧ empiricalL2Dist p ω ≤ ε}
  let bad : Set (Fin N → α) :=
    {ω | (∑ y, (π y).toReal * empiricalL2Dist p y) + t ≤ empiricalL2Dist p ω}
  have hsub : goodᶜ ⊆ bad := by
    intro ω hω
    simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hω
    have hgt : ε < empiricalL2Dist p ω := by
      rcases hω with ⟨x, hx⟩ | hlt
      · exact lt_of_lt_of_le hx (abs_sub_empiricalProb_le_empiricalL2Dist p ω x)
      · exact hlt
    change (∑ y, (π y).toReal * empiricalL2Dist p y) + t ≤ empiricalL2Dist p ω
    dsimp only [t]
    linarith
  have hsum_c : (∑ _i : Fin N, (Real.sqrt 2 / (N : ℝ)) ^ 2) = 2 / (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hN_pos_real.ne']
  have hexp_le : Real.exp (-2 * t ^ 2 / ∑ _i : Fin N, (Real.sqrt 2 / (N : ℝ)) ^ 2) ≤ δ := by
    rw [hsum_c]
    have harg : -2 * t ^ 2 / (2 / (N : ℝ)) ≤ -Real.log (1 / δ) := by
      have heq : -2 * t ^ 2 / (2 / (N : ℝ)) = -((N : ℝ) * t ^ 2) := by
        field_simp [hN_pos_real.ne']
      rw [heq]
      have hNt2 : Real.log (1 / δ) ≤ (N : ℝ) * t ^ 2 := by
        have hsq : (Real.sqrt (Real.log (1 / δ)) / Real.sqrt (N : ℝ)) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht_ge 2
        rw [div_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt hN_pos_real.le] at hsq
        have hmul := (div_le_iff₀ hN_pos_real).mp hsq
        linarith
      linarith
    calc
      Real.exp (-2 * t ^ 2 / (2 / (N : ℝ))) ≤ Real.exp (-Real.log (1 / δ)) :=
        Real.exp_le_exp.mpr harg
      _ = δ := by
        rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
  have hbad_le : (π.toOuterMeasure goodᶜ).toReal ≤ δ := by
    have hmono : (π.toOuterMeasure goodᶜ).toReal ≤ (π.toOuterMeasure bad).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (π.toOuterMeasure.mono hsub)
    exact hmono.trans (hmc.trans hexp_le)
  have hcomp : (π.toOuterMeasure good).toReal + (π.toOuterMeasure goodᶜ).toReal = 1 := by
    have hunion := Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint π
      (disjoint_compl_right : Disjoint good goodᶜ)
    have huniv : π.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
      exact π.tsum_coe
    rw [Set.union_compl_self, huniv] at hunion
    have hne : π.toOuterMeasure good ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top π good
    have hne' : π.toOuterMeasure goodᶜ ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top π goodᶜ
    have h := congrArg ENNReal.toReal hunion.symm
    rwa [ENNReal.toReal_add hne hne', ENNReal.toReal_one] at h
  linarith

/-- **Lemma 1** (`\label{lem:dist-learning}`, `main.tex:234-241`), asymptotic
`N = O(log(1 / δ) / ε²)` form: for any `ε > 0` and `δ ∈ (0, 1 / 2]`, taking
`N ≥ 6 log(1 / δ) / ε²` i.i.d. samples suffices for both the `ℓ_∞` and `ℓ_2` bounds with
probability at least `1 - δ`. -/
theorem lemma_1_empirical_distribution_bigO [Fintype α] [DecidableEq α] (p : PMF α)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) {N : ℕ}
    (hN : 6 * Real.log (1 / δ) / ε ^ 2 ≤ (N : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.pi (fun _ : Fin N => p)).toOuterMeasure
      {ω | (∀ x : α, |(p x).toReal - empiricalProb ω x| ≤ ε) ∧
        empiricalL2Dist p ω ≤ ε}).toReal := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.exp_neg] at hneg
      have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos] at hneg
      linarith
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by
    have h2le : (2 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    exact hlog2.trans (Real.log_le_log (by norm_num) h2le)
  have hN' : 2 * (1 + Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ) := by
    refine le_trans ?_ hN
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
    linarith
  exact lemma_1_empirical_distribution p hε hδ0 (by linarith) hN'

end EmpiricalDist

end Papers.arxiv_2410_11957
