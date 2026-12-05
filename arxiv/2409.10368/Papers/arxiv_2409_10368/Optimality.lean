module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryeh Kontorovich, "On the tensorization of
   the variational distance", arXiv:2409.10368, https://arxiv.org/abs/2409.10368, DOI:
   https://doi.org/10.1214/25-ecp680. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10368.Defs

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Papers.arxiv_2409_10368.ElementaryBounds
import Papers.arxiv_2409_10368.SymmetricUpperBound

/-!
# Square-Root Optimality of the Marginal $\ell^2$ Product-TV Lower Bound (`arXiv:2409.10368`)

Sharpness of the $\sqrt{n}$ separation between `probTvDist (bernoulliProductMeasure p)
(bernoulliProductMeasure q)` and its symmetric counterpart at equal marginal total-variation
`ℓ²` norm, following the asymmetric versus symmetric product Bernoulli construction of Section 2.4.

## Main declarations

* `Papers.arxiv_2409_10368.probTvDist_bernoulliProduct_zero`: exact product total-variation
  formula `probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure 0) = 1 - ∏ i, (1 - p i)`.
* `Papers.arxiv_2409_10368.probTvDist_bernoulliProduct_inv_zero`: exact value
  `1 - (1 - n⁻¹) ^ n` and lower bound `1 - Real.exp (-1) ≤ probTvDist ...` when `p i = n⁻¹` for
  `1 ≤ n`.
* `Papers.arxiv_2409_10368.probTvDist_bernoulliProduct_symm_const_bounds`: two-sided bounds
  `n⁻¹ ≤ probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure (symm ∘ p')) ≤ (√n)⁻¹`
  when `p' i = 1 / 2 + n⁻¹ / 2` for `1 ≤ n`.
* `Papers.arxiv_2409_10368.bernoulliProduct_sqrt_gap`: explicit `(p, q, p', q')` construction for
  every `1 ≤ n` with identical marginal-TV vectors `marginalTvSeq`, matching `ℓ²` norms, positive
  denominator, and ratio at least `(1 - exp (-1)) * √n`.
* `Papers.arxiv_2409_10368.exists_const_bernoulliProduct_sqrt_gap`: universal constant
  `c > 63 / 100` witnessing the `c * √n` separation at identical `marginalTvSeq` for all `1 ≤ n`.
* `Papers.arxiv_2409_10368.marginalTvSeq_estimator_sqrt_gap`: meta-optimality corollary proving
  that *any* lower and upper bounds `lb, ub` expressed as functions of the marginal TV vector
  `marginalTvSeq` must exhibit a worst-case gap `ub δ ≥ (1 - exp (-1)) * √n * lb δ`.
* `Papers.arxiv_2409_10368.exists_bernoulliProduct_sqrt_gap_witness`: concrete `n = 4`
  non-vacuity witness with nontrivial parameters, identical `marginalTvSeq`, equal `ℓ²` norms
  `1 / 2`, positive denominator, and ratio strictly exceeding `126 / 100`.

## Source correspondence

In `ell2tv-arxiv.tex` (`arXiv:2409.10368`):
* `\label{thm:sqrt-opt}` (lines 582–611 and 1409–1435):
  `probTvDist_bernoulliProduct_zero`, `probTvDist_bernoulliProduct_inv_zero`,
  `probTvDist_bernoulliProduct_symm_const_bounds`, `bernoulliProduct_sqrt_gap`,
  `exists_const_bernoulliProduct_sqrt_gap`, `exists_bernoulliProduct_sqrt_gap_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_10368

open MeasureTheory ProbabilityTheory Set

private noncomputable def invParam (n : ℕ) (hn : 1 ≤ n) : Fin n → unitInterval :=
  fun _ ↦ ⟨(n : ℝ)⁻¹,
    ⟨inv_nonneg.mpr (Nat.cast_nonneg n), inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩⟩

private noncomputable def symmGapUpperParam (n : ℕ) (hn : 1 ≤ n) : Fin n → unitInterval :=
  fun _ ↦ ⟨1 / 2 + (n : ℝ)⁻¹ / 2, by
    have h0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have h1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    exact ⟨by linarith, by linarith⟩⟩

private lemma norm_marginalTvSeq_bernoulli {ι : Type*} [Fintype ι] (p q : ι → unitInterval) :
    ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ =
      ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ := by
  rw [marginalTvSeq_bernoulli, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_two_const_inv {n : ℕ} (hn : 1 ≤ n) :
    ‖WithLp.toLp 2 fun _ : Fin n ↦ (n : ℝ)⁻¹‖ = (√(n : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  rw [PiLp.norm_eq_of_L2]
  have hsum : (∑ i : Fin n, ‖(WithLp.toLp 2 fun _ : Fin n ↦ (n : ℝ)⁻¹).ofLp i‖ ^ 2) =
      (n : ℝ)⁻¹ := by
    simp only [Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  rw [hsum, Real.sqrt_inv]

/-- Exact normalized total-variation distance between `bernoulliProductMeasure p` and the
all-zero product Bernoulli distribution `bernoulliProductMeasure 0`. -/
theorem probTvDist_bernoulliProduct_zero {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure 0) =
      1 - ∏ i : ι, (1 - (p i : ℝ)) := by
  classical
  rw [InformationTheory.probTvDist_eq_one_sub_sum_min]
  have hzero : (bernoulliProductMeasure (0 : ι → unitInterval)).real {0} = 1 := by
    rw [bernoulliProductMeasure_real_singleton]
    simp
  have hne : ∀ x : ι → Fin 2, x ≠ 0 →
      (bernoulliProductMeasure (0 : ι → unitInterval)).real {x} = 0 := by
    intro x hx
    have hmem : ∃ i : ι, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hmem
    have hxi : x i = 1 := by omega
    rw [bernoulliProductMeasure_real_singleton]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hxi]
  have hp0 : (bernoulliProductMeasure p).real {0} = ∏ i : ι, (1 - (p i : ℝ)) := by
    rw [bernoulliProductMeasure_real_singleton]
    simp
  have hp0_le : (bernoulliProductMeasure p).real {0} ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hsum : ∑ x : ι → Fin 2,
      min ((bernoulliProductMeasure p).real {x})
        ((bernoulliProductMeasure (0 : ι → unitInterval)).real {x}) =
      ∏ i : ι, (1 - (p i : ℝ)) := by
    rw [Fintype.sum_eq_single (0 : ι → Fin 2)]
    · rw [hzero, min_eq_left hp0_le, hp0]
    · intro x hx
      rw [hne x hx, min_eq_right measureReal_nonneg]
  rw [hsum]

/-- Exact normalized total-variation distance `1 - (1 - (n : ℝ)⁻¹) ^ n` and exponential lower
bound `1 - Real.exp (-1)` for the asymmetric pair `(p, 0)` with `p i = (n : ℝ)⁻¹` and `1 ≤ n`. -/
theorem probTvDist_bernoulliProduct_inv_zero {n : ℕ} (hn : 1 ≤ n) {p : Fin n → unitInterval}
    (hp : ∀ i, (p i : ℝ) = (n : ℝ)⁻¹) :
    probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure 0) =
        1 - (1 - (n : ℝ)⁻¹) ^ n ∧
      1 - Real.exp (-1) ≤
        probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure 0) := by
  have heq : probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure 0) =
       1 - (1 - (n : ℝ)⁻¹) ^ n := by
    rw [probTvDist_bernoulliProduct_zero]
    have hprod : (∏ i : Fin n, (1 - (p i : ℝ))) = (1 - (n : ℝ)⁻¹) ^ n := by
      simp_rw [hp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
  refine ⟨heq, ?_⟩
  rw [heq]
  linarith [one_sub_one_div_pow_le_exp_neg_one hn]

/-- Two-sided normalized total-variation bounds `(n : ℝ)⁻¹ ≤ probTvDist ≤ (√(n : ℝ))⁻¹` for the
symmetric Bernoulli pair `(p', unitInterval.symm ∘ p')` with `p' i = 1 / 2 + (n : ℝ)⁻¹ / 2` and
`1 ≤ n`. -/
theorem probTvDist_bernoulliProduct_symm_const_bounds {n : ℕ} (hn : 1 ≤ n)
    {p' : Fin n → unitInterval} (hp' : ∀ i, (p' i : ℝ) = 1 / 2 + (n : ℝ)⁻¹ / 2) :
    (n : ℝ)⁻¹ ≤
        probTvDist (bernoulliProductMeasure p')
          (bernoulliProductMeasure fun i ↦ unitInterval.symm (p' i)) ∧
      probTvDist (bernoulliProductMeasure p')
          (bernoulliProductMeasure fun i ↦ unitInterval.symm (p' i)) ≤
        (√(n : ℝ))⁻¹ := by
  have hdiff : ∀ i : Fin n, (p' i : ℝ) - (unitInterval.symm (p' i) : ℝ) = (n : ℝ)⁻¹ := by
    intro i
    rw [unitInterval.coe_symm_eq, hp' i]
    ring
  refine ⟨?_, ?_⟩
  · have hm := probTvDist_le_probTvDist_pi
      (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p' i))
      (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (unitInterval.symm (p' i))) ⟨0, hn⟩
    rw [← bernoulliProductMeasure_def, ← bernoulliProductMeasure_def,
      probTvDist_bernoulliMeasure_fin2, hdiff ⟨0, hn⟩,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))] at hm
    exact hm
  · refine (probTvDist_bernoulliProduct_symm_le p').trans_eq ?_
    have hfun : (fun i ↦ (p' i : ℝ) - (unitInterval.symm (p' i) : ℝ)) =
        fun _ : Fin n ↦ (n : ℝ)⁻¹ := funext hdiff
    rw [hfun, norm_toLp_two_const_inv hn]

private lemma invParam_gap_properties {n : ℕ} (hn : 1 ≤ n) :
    let p := invParam n hn
    let q : Fin n → unitInterval := 0
    let p' := symmGapUpperParam n hn
    let q' : Fin n → unitInterval := fun i ↦ unitInterval.symm (p' i)
    marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)) =
      marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p' i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q' i)) ∧
    ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ =
      ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ ∧
    ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p' i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q' i))‖ =
      ‖WithLp.toLp 2 fun i ↦ (p' i : ℝ) - q' i‖ ∧
    ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ =
      ‖WithLp.toLp 2 fun i ↦ (p' i : ℝ) - q' i‖ ∧
    ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ = (√(n : ℝ))⁻¹ ∧
    0 < probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') ∧
    (1 - Real.exp (-1)) * √(n : ℝ) ≤
      probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) /
        probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') := by
  dsimp only
  let p := invParam n hn
  let q : Fin n → unitInterval := 0
  let p' := symmGapUpperParam n hn
  let q' : Fin n → unitInterval := fun i ↦ unitInterval.symm (p' i)
  have hp : ∀ i, (p i : ℝ) = (n : ℝ)⁻¹ := fun _ ↦ rfl
  have hp' : ∀ i, (p' i : ℝ) = 1 / 2 + (n : ℝ)⁻¹ / 2 := fun _ ↦ rfl
  have hdiff_pq : (fun i ↦ (p i : ℝ) - q i) = fun _ : Fin n ↦ (n : ℝ)⁻¹ := by
    ext i
    simp [hp i, q]
  have hdiff_pq' : (fun i ↦ (p' i : ℝ) - q' i) = fun _ : Fin n ↦ (n : ℝ)⁻¹ := by
    ext i
    simp only [q', unitInterval.coe_symm_eq, hp' i]
    ring
  have hmtv_eq :
      marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)) =
        marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p' i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q' i)) := by
    rw [marginalTvSeq_bernoulli, marginalTvSeq_bernoulli]
    ext i
    have h1 : (p i : ℝ) - q i = (n : ℝ)⁻¹ := congrFun hdiff_pq i
    have h2 : (p' i : ℝ) - q' i = (n : ℝ)⁻¹ := congrFun hdiff_pq' i
    change |(p i : ℝ) - q i| = |(p' i : ℝ) - q' i|
    rw [h1, h2]
  have hnorm_pq : ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ = (√(n : ℝ))⁻¹ := by
    rw [hdiff_pq, norm_toLp_two_const_inv hn]
  have hnorm_eq : ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ =
      ‖WithLp.toLp 2 fun i ↦ (p' i : ℝ) - q' i‖ := by
    rw [hdiff_pq, hdiff_pq']
  have hnum := (probTvDist_bernoulliProduct_inv_zero hn hp).2
  obtain ⟨hden_low, hden_high⟩ := probTvDist_bernoulliProduct_symm_const_bounds hn hp'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hden_pos : 0 < probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') :=
    lt_of_lt_of_le (inv_pos.mpr hn_pos) hden_low
  have hc_pos : 0 < 1 - Real.exp (-1) := lt_trans (by norm_num) one_sub_exp_neg_one_gt
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hratio : (1 - Real.exp (-1)) * √(n : ℝ) ≤
      probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) /
        probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') := by
    rw [le_div_iff₀ hden_pos]
    calc
      (1 - Real.exp (-1)) * √(n : ℝ) *
          probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q')
          ≤ (1 - Real.exp (-1)) * √(n : ℝ) * (√(n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hden_high (mul_nonneg hc_pos.le hsqrt_pos.le)
      _ = 1 - Real.exp (-1) := by
            rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
      _ ≤ probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) := hnum
  exact ⟨hmtv_eq, norm_marginalTvSeq_bernoulli p q, norm_marginalTvSeq_bernoulli p' q', hnorm_eq,
    hnorm_pq, hden_pos, hratio⟩

/-- **Square-root optimality of the marginal `ℓ²` product-TV lower bound**: for every `1 ≤ n`,
there exist `p, q, p', q' : Fin n → unitInterval` with identical marginal total-variation vectors
`marginalTvSeq`, matching parameter-difference `ℓ²` norms, strictly positive symmetric denominator
`probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q')`, and total-variation ratio at
least `(1 - Real.exp (-1)) * √(n : ℝ)`. -/
theorem bernoulliProduct_sqrt_gap {n : ℕ} (hn : 1 ≤ n) :
    ∃ p q p' q' : Fin n → unitInterval,
      marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)) =
        marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p' i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q' i)) ∧
      ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ =
        ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ ∧
      ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p' i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q' i))‖ =
        ‖WithLp.toLp 2 fun i ↦ (p' i : ℝ) - q' i‖ ∧
      ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ =
        ‖WithLp.toLp 2 fun i ↦ (p' i : ℝ) - q' i‖ ∧
      0 < probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') ∧
      (1 - Real.exp (-1)) * √(n : ℝ) ≤
        probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) /
          probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') := by
  obtain ⟨h0, h1, h2, h3, _, h5, h6⟩ := invParam_gap_properties hn
  exact ⟨invParam n hn, 0, symmGapUpperParam n hn,
    fun i ↦ unitInterval.symm (symmGapUpperParam n hn i), h0, h1, h2, h3, h5, h6⟩

/-- **Absolute-constant `√n` optimality theorem**: there exists an absolute constant
`c > 63 / 100` such that for every `1 ≤ n`, some `p, q, p', q' : Fin n → unitInterval` realize
identical marginal-TV vectors `marginalTvSeq`, equal parameter-difference `ℓ²` norms, strictly
positive symmetric denominator, and total-variation ratio at least `c * √(n : ℝ)`. -/
theorem exists_const_bernoulliProduct_sqrt_gap :
    ∃ c : ℝ, (63 / 100 : ℝ) < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ p q p' q' : Fin n → unitInterval,
        marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
            (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)) =
          marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p' i))
            (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q' i)) ∧
        ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
            (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ =
          ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ ∧
        ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p' i))
            (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q' i))‖ =
          ‖WithLp.toLp 2 fun i ↦ (p' i : ℝ) - q' i‖ ∧
        ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ =
          ‖WithLp.toLp 2 fun i ↦ (p' i : ℝ) - q' i‖ ∧
        0 < probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') ∧
        c * √(n : ℝ) ≤
          probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) /
            probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') :=
  ⟨1 - Real.exp (-1), one_sub_exp_neg_one_gt, fun _ hn ↦ bernoulliProduct_sqrt_gap hn⟩

/-- **Worst-case `√n` gap for arbitrary `marginalTvSeq`-based estimators** (formalizing the
Abstract lines 321–333 and Section 1 lines 579–581): for every `1 ≤ n` and any lower/upper bound
functions `lb, ub : EuclideanSpace ℝ (Fin n) → ℝ` valid for all product Bernoulli distributions on
`Fin n`, there exists a realized marginal-TV vector `δ` with `0 < ub δ` and
`(1 - Real.exp (-1)) * √(n : ℝ) * lb δ ≤ ub δ` (hence `(1 - Real.exp (-1)) * √(n : ℝ) ≤ ub δ / lb δ`
whenever `0 < lb δ`). -/
theorem marginalTvSeq_estimator_sqrt_gap {n : ℕ} (hn : 1 ≤ n)
    (lb ub : EuclideanSpace ℝ (Fin n) → ℝ)
    (hlb : ∀ p q : Fin n → unitInterval,
      lb (marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))) ≤
        probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q))
    (hub : ∀ p q : Fin n → unitInterval,
      probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) ≤
        ub (marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)))) :
    ∃ p q : Fin n → unitInterval,
      let δ := marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))
      0 < ub δ ∧
      (1 - Real.exp (-1)) * √(n : ℝ) * lb δ ≤ ub δ ∧
      (0 < lb δ → (1 - Real.exp (-1)) * √(n : ℝ) ≤ ub δ / lb δ) := by
  obtain ⟨p, q, p', q', hmtv, _, _, _, hden_pos, hratio⟩ := bernoulliProduct_sqrt_gap hn
  refine ⟨p, q, ?_⟩
  dsimp only
  set δ := marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
    (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))
  have hlow' : lb δ ≤ probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') := by
    simpa only [δ, hmtv] using hlb p' q'
  have hhigh : probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) ≤ ub δ :=
    hub p q
  have hc_nn : 0 ≤ (1 - Real.exp (-1)) * √(n : ℝ) :=
    mul_nonneg (lt_trans (by norm_num) one_sub_exp_neg_one_gt).le (Real.sqrt_nonneg _)
  have hmul_gap : (1 - Real.exp (-1)) * √(n : ℝ) * lb δ ≤ ub δ := by
    calc
      (1 - Real.exp (-1)) * √(n : ℝ) * lb δ
          ≤ (1 - Real.exp (-1)) * √(n : ℝ) *
              probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') :=
            mul_le_mul_of_nonneg_left hlow' hc_nn
      _ ≤ probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) :=
            (le_div_iff₀ hden_pos).mp hratio
      _ ≤ ub δ := hhigh
  have hub_pos : 0 < ub δ := by
    have hnum_pos : 0 < probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) := by
      have hc_pos : 0 < (1 - Real.exp (-1)) * √(n : ℝ) :=
        mul_pos (lt_trans (by norm_num) one_sub_exp_neg_one_gt)
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)))
      exact lt_of_lt_of_le (mul_pos hc_pos hden_pos) ((le_div_iff₀ hden_pos).mp hratio)
    exact lt_of_lt_of_le hnum_pos hhigh
  exact ⟨hub_pos, hmul_gap, fun hlb_pos ↦ (le_div_iff₀ hlb_pos).mpr hmul_gap⟩

/-- Concrete non-vacuity witness at `n = 4` showing nontrivial distinct parameter families,
identical `marginalTvSeq` vectors, equal `ℓ²` norms `1 / 2`, strictly positive denominator, and
total-variation ratio strictly greater than `126 / 100`. -/
theorem exists_bernoulliProduct_sqrt_gap_witness :
    ∃ p q p' q' : Fin 4 → unitInterval,
      p ≠ q ∧ p' ≠ q' ∧ p ≠ p' ∧ q ≠ q' ∧
      marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)) =
        marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p' i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q' i)) ∧
      ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
            (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ = 1 / 2 ∧
      ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p' i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q' i))‖ = 1 / 2 ∧
      ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ = 1 / 2 ∧
      ‖WithLp.toLp 2 fun i ↦ (p' i : ℝ) - q' i‖ = 1 / 2 ∧
      0 < probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') ∧
      (126 / 100 : ℝ) <
        probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) /
          probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') := by
  have hn : 1 ≤ 4 := by norm_num
  let p := invParam 4 hn
  let q : Fin 4 → unitInterval := 0
  let p' := symmGapUpperParam 4 hn
  let q' : Fin 4 → unitInterval := fun i ↦ unitInterval.symm (p' i)
  obtain ⟨hmtv_eq, hmtv1, hmtv2, hnorm_eq, hnorm_pq, hden_pos, hratio⟩ :=
    invParam_gap_properties hn
  have hsqrt4 : (√(4 : ℝ))⁻¹ = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hnorm_half : ‖WithLp.toLp 2 fun i ↦ (p i : ℝ) - q i‖ = 1 / 2 :=
    hnorm_pq.trans hsqrt4
  have hnorm_half' : ‖WithLp.toLp 2 fun i ↦ (p' i : ℝ) - q' i‖ = 1 / 2 :=
    hnorm_eq.symm.trans hnorm_half
  have hpq : p ≠ q := by
    intro h
    have h0 := congrArg (fun f : Fin 4 → unitInterval ↦ (f 0 : ℝ)) h
    norm_num [p, invParam, q] at h0
  have hpq' : p' ≠ q' := by
    intro h
    have h0 := congrArg (fun f : Fin 4 → unitInterval ↦ (f 0 : ℝ)) h
    simp only [p', symmGapUpperParam, q', unitInterval.coe_symm_eq] at h0
    norm_num at h0
  have hpp' : p ≠ p' := by
    intro h
    have h0 := congrArg (fun f : Fin 4 → unitInterval ↦ (f 0 : ℝ)) h
    norm_num [p, invParam, p', symmGapUpperParam] at h0
  have hqq' : q ≠ q' := by
    intro h
    have h0 := congrArg (fun f : Fin 4 → unitInterval ↦ (f 0 : ℝ)) h
    simp only [q, p', symmGapUpperParam, q', unitInterval.coe_symm_eq] at h0
    norm_num at h0
  have hgt : (126 / 100 : ℝ) < (1 - Real.exp (-1)) * √(4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [one_sub_exp_neg_one_gt]
  exact ⟨p, q, p', q', hpq, hpq', hpp', hqq', hmtv_eq,
    hmtv1.trans hnorm_half, hmtv2.trans hnorm_half', hnorm_half, hnorm_half',
    hden_pos, lt_of_lt_of_le hgt hratio⟩

end Papers.arxiv_2409_10368
