module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Modern Analysis of
   Sparse Random Projections", arXiv:2407.14518 (v1), https://arxiv.org/abs/2407.14518v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bennett Rate Function, Poisson Tail Bound, Sub-Poisson Chernoff Bound, and Majorant

This module formalizes the analytic and concentration ingredients used in Maciej Skórski's
analysis of sparse Johnson–Lindenstrauss transforms (`arXiv:2407.14518v1`), verified under
standard Lean axioms:

- **Normalized Bennett function**: `bennettH u = ((1 + u) * Real.log (1 + u) - u) / (u ^ 2 / 2)`,
  its relation `bennettH u = 2 * ProbabilityTheory.bennettRate u / u ^ 2` to the canonical
  Bennett–Poisson rate function, and positivity / nonnegativity on `(0, ∞)` and `[0, ∞)`.
- **Repaired Poisson Chernoff upper tail**: `poissonMeasure_real_ge_le`, establishing
  `(ProbabilityTheory.poissonMeasure ⟨lam, hlam.le⟩).real {k : ℕ | eps ≤ (k : ℝ)} ≤
    Real.exp (-lam) * (Real.exp 1 * lam / eps) ^ eps`
  for `0 < lam` and `lam ≤ eps`, together with the specialization at `lam = 2 * t * r` and
  `eps = r` for `0 < t < 1 / 2`.
- **Sub-Poisson Cramér–Chernoff bound and optimal tilt**: `measureReal_ge_le_exp_neg_bennettH`,
  deriving `μ.real {ω | u ≤ X ω} ≤ Real.exp (-(u ^ 2 / (2 * vSq)) * bennettH (K * u / vSq))`
  from a sub-Poisson moment-generating function bound via Legendre duality at
  `tStar = Real.log (1 + K * u / vSq) / K`, and `optimalTilt_pos_and_le_half_log`, verifying
  `0 < Real.log (1 + K * eps / (2 * p)) / K ≤ Real.log (1 / (2 * p)) / 2` when
  `eps ≤ p * Real.log (1 / (2 * p))`.
- **Poisson majorization at `K = 50`**: `poissonMajorantPsi` and `poissonMajorantPsi_le_bennettPhi`,
  bounding the piecewise majorant `ψ(t, p)` by
  `(Real.exp (50 * t) - 50 ^ 2 * t ^ 2 / 2 - 50 * t - 1) / (50 ^ 2 / 2)` for `0 < p ≤ 1 / 30` and
  `0 < t ≤ Real.log (1 / (2 * p)) / 2`.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2407_14518

/-! ### Normalized Bennett function -/

section BennettFunction

/-- Normalized Bennett rate function `bennettH u = ((1 + u) * log (1 + u) - u) / (u ^ 2 / 2)`
used in the sparse Johnson–Lindenstrauss embedding dimension bound. -/
noncomputable def bennettH (u : ℝ) : ℝ :=
  ((1 + u) * Real.log (1 + u) - u) / (u ^ 2 / 2)

/-- Definitional unfolding of `bennettH`. -/
theorem bennettH_def (u : ℝ) :
    bennettH u = ((1 + u) * Real.log (1 + u) - u) / (u ^ 2 / 2) :=
  rfl

/-- `bennettH` vanishes at `0`. -/
@[simp, grind =]
theorem bennettH_zero : bennettH 0 = 0 := by
  simp [bennettH_def]

/-- Relation between `bennettH` and `ProbabilityTheory.bennettRate`:
`bennettH u = 2 * ProbabilityTheory.bennettRate u / u ^ 2` for all `u : ℝ`. -/
theorem bennettH_eq_bennettRate (u : ℝ) :
    bennettH u = 2 * ProbabilityTheory.bennettRate u / u ^ 2 := by
  rw [bennettH_def, ProbabilityTheory.bennettRate_def, div_div_eq_mul_div, mul_comm _ (2 : ℝ)]

/-- `bennettH u` is strictly positive for every `u > 0`. -/
theorem bennettH_pos {u : ℝ} (hu : 0 < u) : 0 < bennettH u := by
  rw [bennettH_eq_bennettRate]
  exact div_pos (mul_pos zero_lt_two (ProbabilityTheory.bennettRate_pos hu)) (sq_pos_of_pos hu)

/-- `bennettH u` is nonnegative for every `u ≥ 0`. -/
theorem bennettH_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ bennettH u := by
  rw [bennettH_eq_bennettRate]
  exact div_nonneg (mul_nonneg zero_le_two (ProbabilityTheory.bennettRate_nonneg hu)) (sq_nonneg u)

end BennettFunction

/-! ### Repaired Poisson Chernoff upper-tail bound -/

section PoissonChernoff

/-- **Poisson Chernoff upper-tail bound**: for rate `lam > 0` and threshold `eps ≥ lam`,
`(ProbabilityTheory.poissonMeasure ⟨lam, hlam.le⟩).real {k : ℕ | eps ≤ (k : ℝ)} ≤
  Real.exp (-lam) * (Real.exp 1 * lam / eps) ^ eps`. -/
theorem poissonMeasure_real_ge_le {lam eps : ℝ} (hlam : 0 < lam) (heps : lam ≤ eps) :
    (ProbabilityTheory.poissonMeasure ⟨lam, hlam.le⟩).real {k : ℕ | eps ≤ (k : ℝ)} ≤
      Real.exp (-lam) * (Real.exp 1 * lam / eps) ^ eps := by
  have heps_pos : 0 < eps := lt_of_lt_of_le hlam heps
  let r : ℝ≥0 := ⟨lam, hlam.le⟩
  have hr : 0 < r := NNReal.coe_pos.mp hlam
  have hr_coe : (r : ℝ) = lam := rfl
  have ht : 0 ≤ eps - lam := sub_nonneg.mpr heps
  have hset : ({k : ℕ | eps ≤ (k : ℝ)} : Set ℕ) = {k : ℕ | eps - lam ≤ (k : ℝ) - (r : ℝ)} := by
    ext k
    simp only [Set.mem_ofPred_eq, hr_coe]
    constructor <;> intro hk <;> linarith
  rw [hset]
  refine (ProbabilityTheory.poissonMeasure_real_sub_ge_le hr ht).trans_eq ?_
  have hbase_pos : 0 < Real.exp 1 * lam / eps := by positivity
  rw [hr_coe, Real.rpow_def_of_pos hbase_pos, ← Real.exp_add]
  congr 1
  have h1u : 1 + (eps - lam) / lam = eps / lam := by
    field_simp [hlam.ne']
    ring
  have hlog_lhs : Real.log (1 + (eps - lam) / lam) = Real.log eps - Real.log lam := by
    rw [h1u, Real.log_div heps_pos.ne' hlam.ne']
  have hlog_rhs : Real.log (Real.exp 1 * lam / eps) = 1 + Real.log lam - Real.log eps := by
    rw [Real.log_div (mul_pos (Real.exp_pos 1) hlam).ne' heps_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hlam.ne', Real.log_exp]
  rw [ProbabilityTheory.bennettRate_def, hlog_lhs, hlog_rhs]
  field_simp [hlam.ne']
  ring

/-- Specialization of `poissonMeasure_real_ge_le` to rate `2 * t * r` and threshold `r` for
`0 < t < 1 / 2` and `0 < r`:
`(ProbabilityTheory.poissonMeasure ⟨2 * t * r, ...⟩).real {k : ℕ | r ≤ (k : ℝ)} ≤
  Real.exp (-2 * t * r) * (2 * Real.exp 1 * t) ^ r`. -/
theorem poissonMeasure_real_ge_le_of_lt_half {t r : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2)
    (hr : 0 < r) :
    (ProbabilityTheory.poissonMeasure ⟨2 * t * r, by positivity⟩).real {k : ℕ | r ≤ (k : ℝ)} ≤
      Real.exp (-2 * t * r) * (2 * Real.exp 1 * t) ^ r := by
  have hlam : 0 < 2 * t * r := by positivity
  have heps : 2 * t * r ≤ r := by nlinarith
  refine (poissonMeasure_real_ge_le hlam heps).trans_eq ?_
  have hbase : Real.exp 1 * (2 * t * r) / r = 2 * Real.exp 1 * t := by
    field_simp [hr.ne']
  rw [hbase]
  congr 2
  ring

/-- Counterexample showing that the Poisson Chernoff upper-tail bound
`P { Poiss(lam) ≥ eps } ≤ exp (-lam) * (e * lam / eps) ^ eps` fails when `0 < eps < lam`:
at `lam = 2` and `eps = 1`, `P { Poiss(2) ≥ 1 } = 1 - exp (-2) > 2 * exp (-1)`. -/
theorem poissonMeasure_real_ge_counterexample :
    let r : ℝ≥0 := 2
    let eps : ℝ := 1
    0 < (r : ℝ) ∧ 0 < eps ∧
      Real.exp (-(r : ℝ)) * (Real.exp 1 * (r : ℝ) / eps) ^ eps <
        (ProbabilityTheory.poissonMeasure r).real {k : ℕ | eps ≤ (k : ℝ)} := by
  intro r eps
  have hlam : 0 < (r : ℝ) := by norm_num [r]
  have heps : 0 < eps := by norm_num [eps]
  have hset : ({k : ℕ | eps ≤ (k : ℝ)} : Set ℕ) = ({0} : Set ℕ)ᶜ := by
    ext k
    simp only [eps, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    cases k <;> norm_num
  have hprob :
      (ProbabilityTheory.poissonMeasure r).real {k : ℕ | eps ≤ (k : ℝ)} =
        1 - Real.exp (-2) := by
    rw [hset, measureReal_def, prob_compl_eq_one_sub (MeasurableSet.singleton 0),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def, ProbabilityTheory.poissonMeasure_real_singleton]
    simp [r]
  have hrhs :
      Real.exp (-(r : ℝ)) * (Real.exp 1 * (r : ℝ) / eps) ^ eps = 2 * Real.exp (-1) := by
    simp only [r, eps, Real.rpow_one, NNReal.coe_ofNat]
    have hexp2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]
      norm_num
    rw [hexp2]
    calc
      Real.exp (-1) * Real.exp (-1) * (Real.exp 1 * 2 / 1)
        = 2 * Real.exp (-1) * (Real.exp (-1) * Real.exp 1) := by ring
      _ = 2 * Real.exp (-1) * 1 := by
          rw [← Real.exp_add]
          norm_num
      _ = 2 * Real.exp (-1) := mul_one _
  have hexp1_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, zero_add, pow_one] at hsum
    linarith
  have hexp_neg1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_neg1_le : Real.exp (-1) ≤ 2 / 5 := by
    have hprod : Real.exp (-1) * (5 / 2 : ℝ) ≤ 1 := by
      calc
        Real.exp (-1) * (5 / 2 : ℝ) ≤ Real.exp (-1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hexp1_ge hexp_neg1_pos.le
        _ = 1 := by
          rw [← Real.exp_add]
          norm_num
    linarith
  have hexp_neg2_le : Real.exp (-2) ≤ (2 / 5 : ℝ) ^ 2 := by
    have hexp2 : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp2]
    nlinarith
  refine ⟨hlam, heps, ?_⟩
  rw [hprob, hrhs]
  linarith

end PoissonChernoff

/-! ### Sub-Poisson Cramér–Chernoff tail bound and optimal tilt -/

section SubPoissonChernoff

/-- **Sub-Poisson Cramér–Chernoff tail bound (evaluated at the optimal tilt)**: if `X` satisfies the
sub-Poisson MGF bound `mgf X μ tStar ≤ exp (vSq * bennettPhi (K * tStar) / K ^ 2)` at
`tStar = log (1 + K * u / vSq) / K`, then
`μ.real {ω | u ≤ X ω} ≤ exp (-(u ^ 2 / (2 * vSq)) * bennettH (K * u / vSq))`. -/
theorem measureReal_ge_le_exp_neg_bennettH_of_mgf_at
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {vSq K u : ℝ}
    (hv : 0 < vSq) (hK : 0 < K) (hu : 0 < u)
    (hint : Integrable (fun ω ↦ Real.exp ((Real.log (1 + K * u / vSq) / K) * X ω)) μ)
    (hmgf : ProbabilityTheory.mgf X μ (Real.log (1 + K * u / vSq) / K) ≤
      Real.exp (vSq * ProbabilityTheory.bennettPhi
        (K * (Real.log (1 + K * u / vSq) / K)) / K ^ 2)) :
    μ.real {ω | u ≤ X ω} ≤
      Real.exp (-(u ^ 2 / (2 * vSq)) * bennettH (K * u / vSq)) := by
  set w : ℝ := K * u / vSq
  have hw : 0 < w := by positivity
  set tStar : ℝ := Real.log (1 + w) / K
  have htStar : 0 < tStar := div_pos (Real.log_pos (by linarith)) hK
  calc
    μ.real {ω | u ≤ X ω}
      ≤ Real.exp (-tStar * u) * ProbabilityTheory.mgf X μ tStar :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf u htStar.le hint
    _ ≤ Real.exp (-tStar * u) *
          Real.exp (vSq * ProbabilityTheory.bennettPhi (K * tStar) / K ^ 2) := by
        gcongr
    _ = Real.exp (-(u ^ 2 / (2 * vSq)) * bennettH w) := by
        rw [← Real.exp_add]
        congr 1
        have hKt : K * tStar = Real.log (1 + w) := mul_div_cancel₀ _ hK.ne'
        have hdual := ProbabilityTheory.mul_sub_bennettPhi_log_one_add (u := w) (by linarith)
        rw [hKt, bennettH_eq_bennettRate]
        have htu : tStar * u = (vSq / K ^ 2) * (Real.log (1 + w) * w) := by
          dsimp only [tStar, w]
          field_simp [hK.ne', hv.ne']
        have hquad : -(u ^ 2 / (2 * vSq)) * (2 * ProbabilityTheory.bennettRate w / w ^ 2) =
            -(vSq / K ^ 2) * ProbabilityTheory.bennettRate w := by
          dsimp only [w]
          field_simp [hK.ne', hv.ne', hu.ne']
        rw [hquad, neg_mul, htu, ← hdual]
        ring

/-- **Sub-Poisson Cramér–Chernoff tail bound**: if `X` satisfies the sub-Poisson MGF bound
`mgf X μ t ≤ exp (vSq * bennettPhi (K * t) / K ^ 2)` for all `0 < t ≤ tMax`, and the optimal
tilt `tStar = log (1 + K * u / vSq) / K` satisfies `tStar ≤ tMax` with `exp (tStar * X)`
integrable, then `μ.real {ω | u ≤ X ω} ≤ exp (-(u ^ 2 / (2 * vSq)) * bennettH (K * u / vSq))`. -/
theorem measureReal_ge_le_exp_neg_bennettH
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {vSq K u tMax : ℝ}
    (hv : 0 < vSq) (hK : 0 < K) (hu : 0 < u)
    (htMax : Real.log (1 + K * u / vSq) / K ≤ tMax)
    (hint : Integrable (fun ω ↦ Real.exp ((Real.log (1 + K * u / vSq) / K) * X ω)) μ)
    (hmgf : ∀ t : ℝ, 0 < t → t ≤ tMax →
      ProbabilityTheory.mgf X μ t ≤
        Real.exp (vSq * ProbabilityTheory.bennettPhi (K * t) / K ^ 2)) :
    μ.real {ω | u ≤ X ω} ≤
      Real.exp (-(u ^ 2 / (2 * vSq)) * bennettH (K * u / vSq)) := by
  have hw : 0 < K * u / vSq := by positivity
  have htStar : 0 < Real.log (1 + K * u / vSq) / K :=
    div_pos (Real.log_pos (by linarith)) hK
  exact measureReal_ge_le_exp_neg_bennettH_of_mgf_at hv hK hu hint (hmgf _ htStar htMax)

/-- **Admissibility of the optimal Chernoff tilt**: for `0 < p`, `0 < K`, and `0 < eps`, if
`eps ≤ p * log (1 / (2 * p))`, then `0 < log (1 + K * eps / (2 * p)) / K` and
`log (1 + K * eps / (2 * p)) / K ≤ log (1 / (2 * p)) / 2`. -/
theorem optimalTilt_pos_and_le_half_log {p K eps : ℝ}
    (hp0 : 0 < p) (hK : 0 < K) (heps0 : 0 < eps)
    (heps : eps ≤ p * Real.log (1 / (2 * p))) :
    0 < Real.log (1 + K * eps / (2 * p)) / K ∧
      Real.log (1 + K * eps / (2 * p)) / K ≤ Real.log (1 / (2 * p)) / 2 := by
  have hw : 0 < K * eps / (2 * p) := by positivity
  refine ⟨div_pos (Real.log_pos (by linarith)) hK, ?_⟩
  have hlog : Real.log (1 + K * eps / (2 * p)) ≤ K * eps / (2 * p) := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + K * eps / (2 * p))
    linarith
  calc
    Real.log (1 + K * eps / (2 * p)) / K
      ≤ (K * eps / (2 * p)) / K := div_le_div_of_nonneg_right hlog hK.le
    _ = eps / (2 * p) := by field_simp [hK.ne', hp0.ne']
    _ ≤ (p * Real.log (1 / (2 * p))) / (2 * p) :=
        div_le_div_of_nonneg_right heps (by positivity)
    _ = Real.log (1 / (2 * p)) / 2 := by field_simp [hp0.ne']

end SubPoissonChernoff

/-! ### Piecewise Poisson majorant and `K = 50` comparison -/

section PoissonMajorization

/-- Piecewise majorant function `ψ(t, p)` appearing in the single-row MGF bound for sparse
Johnson–Lindenstrauss projections. -/
noncomputable def poissonMajorantPsi (t p : ℝ) : ℝ :=
  if t < 1 / 2 then
    Real.exp (4 * t) - 8 * t ^ 2 - 4 * t - 1 +
      (8 * Real.exp 3 * p * t ^ 3) / (1 - 2 * Real.exp 1 * p * t)
  else
    Real.exp (4 * t) - 8 * t ^ 2 - 4 * t - 1 +
      (p * Real.exp (6 * t)) / (1 - p * Real.exp (2 * t))

/-- Definitional unfolding of `poissonMajorantPsi`. -/
theorem poissonMajorantPsi_def (t p : ℝ) :
    poissonMajorantPsi t p =
      if t < 1 / 2 then
        Real.exp (4 * t) - 8 * t ^ 2 - 4 * t - 1 +
          (8 * Real.exp 3 * p * t ^ 3) / (1 - 2 * Real.exp 1 * p * t)
      else
        Real.exp (4 * t) - 8 * t ^ 2 - 4 * t - 1 +
          (p * Real.exp (6 * t)) / (1 - p * Real.exp (2 * t)) :=
  rfl

/-- Evaluation of `poissonMajorantPsi` in the small-`t` regime `t < 1 / 2`. -/
theorem poissonMajorantPsi_of_lt_half {t p : ℝ} (ht : t < 1 / 2) :
    poissonMajorantPsi t p =
      Real.exp (4 * t) - 8 * t ^ 2 - 4 * t - 1 +
        (8 * Real.exp 3 * p * t ^ 3) / (1 - 2 * Real.exp 1 * p * t) := by
  rw [poissonMajorantPsi_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

/-- Evaluation of `poissonMajorantPsi` in the large-`t` regime `1 / 2 ≤ t`. -/
theorem poissonMajorantPsi_of_half_le {t p : ℝ} (ht : 1 / 2 ≤ t) :
    poissonMajorantPsi t p =
      Real.exp (4 * t) - 8 * t ^ 2 - 4 * t - 1 +
        (p * Real.exp (6 * t)) / (1 - p * Real.exp (2 * t)) := by
  rw [poissonMajorantPsi_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht h)

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf'_cont : Continuous f') (hf0 : f 0 = 0) {b : ℝ}
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ f' x) :
    ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ f x := by
  intro x hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hf t) (hf'_cont.intervalIntegrable 0 x)
  have hint : 0 ≤ ∫ t in (0 : ℝ)..x, f' t := by
    refine intervalIntegral.integral_nonneg hx.1 fun t ht ↦ hnonneg t ⟨ht.1, ht.2.trans hx.2⟩
  linarith

private lemma exp_le_taylor4 {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + 9 / 24 * y ^ 4 := by
  have h0 : ∀ x ∈ Set.Icc (0 : ℝ) 2, 0 ≤ 9 - Real.exp x := by
    intro x hx
    have hexp2 : Real.exp 2 ≤ 9 := by
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    linarith [Real.exp_le_exp.mpr hx.2]
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 2, 0 ≤ 9 * x + 1 - Real.exp x := by
    refine nonneg_of_hasDerivAt_nonneg (f' := fun x ↦ 9 - Real.exp x) (fun x ↦ ?_)
      (by fun_prop) (by simp) h0
    have hd : HasDerivAt (fun x : ℝ ↦ 9 * x + 1) 9 x := by
      simpa using ((hasDerivAt_id x).const_mul 9).add_const 1
    exact hd.sub (Real.hasDerivAt_exp x)
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) 2, 0 ≤ 9 / 2 * x ^ 2 + x + 1 - Real.exp x := by
    refine nonneg_of_hasDerivAt_nonneg (f' := fun x ↦ 9 * x + 1 - Real.exp x) (fun x ↦ ?_)
      (by fun_prop) (by simp) h1
    have hp2 : HasDerivAt (fun x : ℝ ↦ 9 / 2 * x ^ 2 + x + 1) (9 * x + 1) x := by
      have h := (((hasDerivAt_pow 2 x).const_mul (9 / 2)).add (hasDerivAt_id x)).add_const 1
      convert h using 1
      · norm_num
      · ring
    exact hp2.sub (Real.hasDerivAt_exp x)
  have h3 : ∀ x ∈ Set.Icc (0 : ℝ) 2, 0 ≤ 9 / 6 * x ^ 3 + x ^ 2 / 2 + x + 1 - Real.exp x := by
    refine nonneg_of_hasDerivAt_nonneg
      (f' := fun x ↦ 9 / 2 * x ^ 2 + x + 1 - Real.exp x) (fun x ↦ ?_)
      (by fun_prop) (by simp) h2
    have hp3 : HasDerivAt (fun x : ℝ ↦ 9 / 6 * x ^ 3 + x ^ 2 / 2 + x + 1)
        (9 / 2 * x ^ 2 + x + 1) x := by
      have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h := (((hd3.const_mul (9 / 6)).add (hd2.const_mul (1 / 2))).add
        (hasDerivAt_id x)).add_const 1
      convert h using 2
      · simp only [Pi.add_apply, id_eq]
        ring
      · ring
    exact hp3.sub (Real.hasDerivAt_exp x)
  have h4 : ∀ x ∈ Set.Icc (0 : ℝ) 2,
      0 ≤ 9 / 24 * x ^ 4 + x ^ 3 / 6 + x ^ 2 / 2 + x + 1 - Real.exp x := by
    refine nonneg_of_hasDerivAt_nonneg
      (f' := fun x ↦ 9 / 6 * x ^ 3 + x ^ 2 / 2 + x + 1 - Real.exp x) (fun x ↦ ?_)
      (by fun_prop) (by simp) h3
    have hp4 : HasDerivAt (fun x : ℝ ↦ 9 / 24 * x ^ 4 + x ^ 3 / 6 + x ^ 2 / 2 + x + 1)
        (9 / 6 * x ^ 3 + x ^ 2 / 2 + x + 1) x := by
      have hd4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * x ^ 3) x := by
        simpa using hasDerivAt_pow 4 x
      have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h := ((((hd4.const_mul (9 / 24)).add (hd3.const_mul (1 / 6))).add
        (hd2.const_mul (1 / 2))).add (hasDerivAt_id x)).add_const 1
      convert h using 2
      · simp only [Pi.add_apply, id_eq]
        ring
      · ring
    exact hp4.sub (Real.hasDerivAt_exp x)
  linarith [h4 y ⟨hy0, hy2⟩]

private lemma poissonMajorantPsi_le_bennettPhi_of_lt_half {p t : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 30) (ht0 : 0 < t) (ht : t < 1 / 2) :
    poissonMajorantPsi t p ≤
      (Real.exp (50 * t) - 50 ^ 2 * t ^ 2 / 2 - 50 * t - 1) / (50 ^ 2 / 2) := by
  rw [poissonMajorantPsi_of_lt_half ht]
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1_le : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he3_le : Real.exp 3 ≤ (272 / 100 : ℝ) ^ 3 := by
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he3]
    gcongr
  have hden_ge : 2728 / 3000 ≤ 1 - 2 * Real.exp 1 * p * t := by
    have hprod : 2 * Real.exp 1 * p * t ≤ 2 * (272 / 100) * (1 / 30) * (1 / 2) := by
      have h1 : 2 * Real.exp 1 * p ≤ 2 * (272 / 100) * (1 / 30) := by nlinarith
      nlinarith
    linarith
  have hden_pos : 0 < 1 - 2 * Real.exp 1 * p * t := by linarith
  have ht3_pos : 0 < t ^ 3 := pow_pos ht0 3
  have hfrac_le : (8 * Real.exp 3 * p * t ^ 3) / (1 - 2 * Real.exp 1 * p * t) ≤ 6 * t ^ 3 := by
    rw [div_le_iff₀ hden_pos]
    have hnum_le : 8 * Real.exp 3 * p * t ^ 3 ≤
        8 * (272 / 100 : ℝ) ^ 3 * (1 / 30) * t ^ 3 := by
      have hcoeff : 8 * Real.exp 3 * p ≤ 8 * (272 / 100 : ℝ) ^ 3 * (1 / 30) := by
        have h3_nonneg : 0 ≤ Real.exp 3 := (Real.exp_pos 3).le
        nlinarith
      exact mul_le_mul_of_nonneg_right hcoeff ht3_pos.le
    have hrhs_ge : 6 * t ^ 3 * (2728 / 3000) ≤ 6 * t ^ 3 * (1 - 2 * Real.exp 1 * p * t) :=
      mul_le_mul_of_nonneg_left hden_ge (by positivity)
    nlinarith
  have hexp4 : Real.exp (4 * t) ≤
      1 + 4 * t + (4 * t) ^ 2 / 2 + (4 * t) ^ 3 / 6 + 9 / 24 * (4 * t) ^ 4 :=
    exp_le_taylor4 (by linarith) (by linarith)
  have hexp50 : 1 + 50 * t + (50 * t) ^ 2 / 2 + (50 * t) ^ 3 / 6 + (50 * t) ^ 4 / 24 ≤
      Real.exp (50 * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 50 * t by linarith) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, zero_add, pow_one] at hsum
    linarith
  have ht4_nonneg : 0 ≤ t ^ 4 := pow_nonneg ht0.le 4
  nlinarith

private lemma poissonMajorantPsi_le_bennettPhi_of_half_le {p t : ℝ} (hp0 : 0 < p)
    (ht0 : 0 < t) (ht_half : 1 / 2 ≤ t) (ht : t ≤ Real.log (1 / (2 * p)) / 2) :
    poissonMajorantPsi t p ≤
      (Real.exp (50 * t) - 50 ^ 2 * t ^ 2 / 2 - 50 * t - 1) / (50 ^ 2 / 2) := by
  rw [poissonMajorantPsi_of_half_le ht_half]
  have h2p_pos : 0 < 1 / (2 * p) := by positivity
  have hexp2t : Real.exp (2 * t) ≤ 1 / (2 * p) := by
    calc
      Real.exp (2 * t) ≤ Real.exp (Real.log (1 / (2 * p))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (2 * p) := Real.exp_log h2p_pos
  have hp_exp2t : p * Real.exp (2 * t) ≤ 1 / 2 := by
    calc
      p * Real.exp (2 * t) ≤ p * (1 / (2 * p)) := mul_le_mul_of_nonneg_left hexp2t hp0.le
      _ = 1 / 2 := by field_simp [hp0.ne']
  have hden_ge : 1 / 2 ≤ 1 - p * Real.exp (2 * t) := by linarith
  have hden_pos : 0 < 1 - p * Real.exp (2 * t) := by linarith
  have hexp4_pos : 0 < Real.exp (4 * t) := Real.exp_pos (4 * t)
  have hfrac_le : (p * Real.exp (6 * t)) / (1 - p * Real.exp (2 * t)) ≤ Real.exp (4 * t) := by
    rw [div_le_iff₀ hden_pos]
    have hexp6 : Real.exp (6 * t) = Real.exp (2 * t) * Real.exp (4 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp6, ← mul_assoc]
    calc
      p * Real.exp (2 * t) * Real.exp (4 * t) ≤ (1 / 2) * Real.exp (4 * t) :=
        mul_le_mul_of_nonneg_right hp_exp2t hexp4_pos.le
      _ = Real.exp (4 * t) * (1 / 2) := mul_comm _ _
      _ ≤ Real.exp (4 * t) * (1 - p * Real.exp (2 * t)) :=
        mul_le_mul_of_nonneg_left hden_ge hexp4_pos.le
  have hquad_le : 1250 * t ^ 2 + 50 * t + 1 ≤ 200 * Real.exp (4 * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 * t by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, zero_add, pow_one] at hsum
    nlinarith [sq_nonneg t]
  have hexp46 : (2700 : ℝ) ≤ Real.exp (46 * t) := by
    have h23 : (2700 : ℝ) ≤ Real.exp 23 := by
      have he23 : Real.exp 23 = (Real.exp 1) ^ 23 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have he1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      have hpow : (2 : ℝ) ^ 23 ≤ (Real.exp 1) ^ 23 := by gcongr
      linarith [show (2700 : ℝ) ≤ (2 : ℝ) ^ 23 by norm_num]
    exact h23.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp50 : 2700 * Real.exp (4 * t) ≤ Real.exp (50 * t) := by
    have hsplit : Real.exp (50 * t) = Real.exp (46 * t) * Real.exp (4 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hexp46 hexp4_pos.le
  nlinarith [sq_nonneg t]

/-- **Numerical Poisson majorization at `K = 50`**: for `0 < p ≤ 1 / 30` and
`0 < t ≤ log (1 / (2 * p)) / 2`,
`poissonMajorantPsi t p ≤ (exp (50 * t) - 50 ^ 2 * t ^ 2 / 2 - 50 * t - 1) / (50 ^ 2 / 2)`. -/
theorem poissonMajorantPsi_le_bennettPhi {p t : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 30)
    (ht0 : 0 < t) (ht : t ≤ Real.log (1 / (2 * p)) / 2) :
    poissonMajorantPsi t p ≤
      (Real.exp (50 * t) - 50 ^ 2 * t ^ 2 / 2 - 50 * t - 1) / (50 ^ 2 / 2) := by
  by_cases hlt : t < 1 / 2
  · exact poissonMajorantPsi_le_bennettPhi_of_lt_half hp0 hp ht0 hlt
  · exact poissonMajorantPsi_le_bennettPhi_of_half_le hp0 ht0 (not_lt.mp hlt) ht

/-- Consequence of `poissonMajorantPsi_le_bennettPhi` for the single-row MGF majorant at `K = 50`:
`1 + t ^ 2 * p ^ 2 + p ^ 2 * poissonMajorantPsi t p ≤
  1 + 2 * p ^ 2 * ProbabilityTheory.bennettPhi (50 * t) / 50 ^ 2`. -/
theorem one_add_sq_mul_add_sq_mul_poissonMajorantPsi_le_exp_bennettPhi {p t : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 1 / 30) (ht0 : 0 < t) (ht : t ≤ Real.log (1 / (2 * p)) / 2) :
    1 + t ^ 2 * p ^ 2 + p ^ 2 * poissonMajorantPsi t p ≤
      1 + 2 * p ^ 2 * ProbabilityTheory.bennettPhi (50 * t) / 50 ^ 2 := by
  have hpsi := poissonMajorantPsi_le_bennettPhi hp0 hp ht0 ht
  calc
    1 + t ^ 2 * p ^ 2 + p ^ 2 * poissonMajorantPsi t p
      ≤ 1 + t ^ 2 * p ^ 2 +
          p ^ 2 * ((Real.exp (50 * t) - 50 ^ 2 * t ^ 2 / 2 - 50 * t - 1) / (50 ^ 2 / 2)) := by
        gcongr
    _ = 1 + 2 * p ^ 2 * ProbabilityTheory.bennettPhi (50 * t) / 50 ^ 2 := by
        rw [ProbabilityTheory.bennettPhi_def]
        ring

end PoissonMajorization

end Papers.arxiv_2407_14518
