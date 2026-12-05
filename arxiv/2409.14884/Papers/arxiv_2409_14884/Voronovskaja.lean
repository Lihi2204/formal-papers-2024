module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan, Madan Mohan Soren,
   "Weighted Approximation By Max-Product Generalized Exponential Sampling Series",
   arXiv:2409.14884, https://arxiv.org/abs/2409.14884. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14884.MellinTaylor
public import Papers.arxiv_2409_14884.MaxProductOperators

/-!
# Quantitative Voronovskaja Theorem for Max-Product Exponential Sampling Operators

This module formalizes the quantitative remainder estimate for the Mellin--Taylor expansion and
the quantitative Voronovskaja-type approximation theorems for the max-product generalized
exponential sampling operator `maxProductOp` under standard Lean axioms:

1. **Quantitative Mellin--Taylor remainder estimate**:
   pointwise upper bounds for `|mellinTaylorRemainder f r u x|` in terms of
   `weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) δ` (`abs_mellinTaylorRemainder_le`,
   `abs_mellinTaylorRemainder_le_of_le_one`, and `abs_mellinTaylorRemainder_exp_div_le`).
2. **Kernel-moment boundedness of Mellin--Taylor polynomials and remainders**:
   boundedness above of `|χ (e^{-k} x^w) * mellinTaylorPoly f r x (e^{k/w})|`,
   `|χ (e^{-k} x^w) * mellinTaylorRemainder f r (e^{k/w}) x|`, and
   `|χ (e^{-k} x^w) * f (e^{k/w})|` under `KernelMomentFinite χ (r + 5)` without assuming
   `IsWeightedBounded f`.
3. **Repaired quantitative Voronovskaja theorems**:
   `voronovskaja_maxProductOp_le_of_kernelLowerBound` and `voronovskaja_maxProductOp_le` bound
   `w ^ r * |maxProductOp χ w f x - maxProductOp χ w (mellinTaylorPoly f r x) x|` by
   `(64 / (r ! * M₀)) * (1 + (Real.log x) ^ 2) * Ω(ϑ^r f, w⁻¹) * (m_r(χ) + m_{r+5}(χ))`
   for `1 ≤ w`, keeping the nonlinear operator `maxProductOp` around the Mellin--Taylor
   polynomial.
4. **One-sided algebraic-moment bound and asymptotic corollary**:
   when `0 ≤ (ϑ^t f) x` for all `t ≤ r`, `maxProductOp` of the Mellin--Taylor polynomial is
   bounded above by the algebraic-moment expansion
   `(1 / M 0) * ∑ t ≤ r, (ϑ^t f) x / (t ! * w ^ t) * M t`, yielding the valid one-sided upper
   bound `voronovskaja_maxProductOp_sub_sum_le`, together with the asymptotic Voronovskaja limit
   `tendsto_voronovskaja_maxProductOp` when `IsWeightedLogUC (ϑ^r f)`.

## Main declarations

- `Papers.arxiv_2409_14884.abs_mellinTaylorRemainder_le`,
  `Papers.arxiv_2409_14884.abs_mellinTaylorRemainder_le_of_le_one`,
  `Papers.arxiv_2409_14884.abs_mellinTaylorRemainder_exp_div_le`: quantitative Mellin--Taylor
  remainder estimates.
- `Papers.arxiv_2409_14884.mellinTaylorPoly_exp_div`,
  `Papers.arxiv_2409_14884.bddAbove_maxProductOp_mellinTaylorPoly_abs_num`,
  `Papers.arxiv_2409_14884.bddAbove_maxProductOp_mellinTaylorRemainder_abs_num`,
  `Papers.arxiv_2409_14884.bddAbove_maxProductOp_abs_num_of_contDiffOn`: sampling-point
  evaluation and kernel-moment `BddAbove` bounds.
- `Papers.arxiv_2409_14884.voronovskaja_maxProductOp_le_of_kernelLowerBound`,
  `Papers.arxiv_2409_14884.voronovskaja_maxProductOp_le`: quantitative Voronovskaja error
  bounds with `mellinTaylorPoly` inside `maxProductOp`.
- `Papers.arxiv_2409_14884.maxProductOp_mellinTaylorPoly_le_sum`,
  `Papers.arxiv_2409_14884.voronovskaja_maxProductOp_sub_sum_le`,
  `Papers.arxiv_2409_14884.tendsto_voronovskaja_maxProductOp`: one-sided algebraic-moment
  upper bound and asymptotic Voronovskaja convergence.

## Source correspondence

Corresponds to Section 3 (the Mellin--Taylor remainder bound and Theorem 3.5, quantitative
Voronovskaja theorem) of Satyaranjan Pradhan and Madan Mohan Soren, "Weighted Approximation By
Max-Product Generalized Exponential Sampling Series" (`arXiv:2409.14884`,
`main.tex`).

## Formalization Notes

1. In the quantitative Voronovskaja theorem of `arXiv:2409.14884`, the proof sets `δ = w⁻¹ ≤ 1`,
   which implicitly requires `1 ≤ w` so that `16 * (1 + δ ^ 2) ^ 2 ≤ 64`.
2. The proof asserts equality when splitting the nonlinear supremum operator `⋁_{k ∈ ℤ}` across
   a sum and when commuting `⋁_{k ∈ ℤ}` past `∑_{t=0}^r`; neither equality holds in general.
   The repaired two-sided estimate keeps `mellinTaylorPoly f r x` inside `maxProductOp`, while
   replacing it with `(1 / M₀) * ∑_{t=0}^r (ϑ^t f(x) / (t! w^t)) M_t(χ)` holds only as a
   one-sided upper bound when `0 ≤ ϑ^t f(x)` for all `t ≤ r`.
-/

public section

namespace Papers.arxiv_2409_14884

open Set Real Filter
open scoped Nat Topology

/-! ### Quantitative Mellin--Taylor remainder estimates -/

/-- Quantitative upper bound for the order-`r` Mellin--Taylor remainder
`|mellinTaylorRemainder f r u x|` for `f` of class `C^r` on `(0, ∞)` with
`IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f)`. -/
theorem abs_mellinTaylorRemainder_le {r : ℕ} {f : ℝ → ℝ} {δ u x : ℝ}
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f))
    (hδ : 0 < δ) (hu : 0 < u) (hx : 0 < x) :
    |mellinTaylorRemainder f r u x| ≤
      (16 * (1 + δ ^ 2) ^ 2 / (r ! : ℝ)) * (1 + (Real.log x) ^ 2) *
        weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) δ *
        (|Real.log u - Real.log x| ^ r + |Real.log u - Real.log x| ^ (r + 5) / δ ^ 5) := by
  obtain ⟨ϑ, hϑ_mem, hϑ_pos, hrem⟩ := exists_between_mellinTaylorRemainder_eq hf hx hu
  have hlog_le : |Real.log ϑ - Real.log x| ≤ |Real.log u - Real.log x| :=
    (abs_log_sub_le_of_mem_uIcc hϑ_mem hx hu).2
  have hosc := abs_sub_le_weightedLogModulus hfr hδ hϑ_pos hx
  have hpow5 :
      |Real.log ϑ - Real.log x| ^ 5 / δ ^ 5 ≤ |Real.log u - Real.log x| ^ 5 / δ ^ 5 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hlog_le 5) (by positivity)
  have hfac_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  have hΩ_nn : 0 ≤ weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) δ :=
    weightedLogModulus_nonneg _ δ
  have h1 :
      1 + |Real.log ϑ - Real.log x| ^ 5 / δ ^ 5 ≤ 1 + |Real.log u - Real.log x| ^ 5 / δ ^ 5 :=
    add_le_add_right hpow5 1
  have hosc' :
      |(MeasureTheory.eulerHomogOp^[r] f) ϑ - (MeasureTheory.eulerHomogOp^[r] f) x| ≤
        16 * (1 + δ ^ 2) ^ 2 * (1 + (Real.log x) ^ 2) *
          (1 + |Real.log u - Real.log x| ^ 5 / δ ^ 5) *
          weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) δ :=
    hosc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity)) hΩ_nn)
  rw [hrem, abs_mul, abs_div, abs_of_pos hfac_pos, abs_pow]
  calc
    |(MeasureTheory.eulerHomogOp^[r] f) ϑ - (MeasureTheory.eulerHomogOp^[r] f) x| / (r ! : ℝ) *
        |Real.log u - Real.log x| ^ r
      ≤ (16 * (1 + δ ^ 2) ^ 2 * (1 + (Real.log x) ^ 2) *
            (1 + |Real.log u - Real.log x| ^ 5 / δ ^ 5) *
            weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) δ) / (r ! : ℝ) *
          |Real.log u - Real.log x| ^ r :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hosc' hfac_pos.le) (by positivity)
    _ = (16 * (1 + δ ^ 2) ^ 2 / (r ! : ℝ)) * (1 + (Real.log x) ^ 2) *
          weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) δ *
          (|Real.log u - Real.log x| ^ r +
            |Real.log u - Real.log x| ^ r * |Real.log u - Real.log x| ^ 5 / δ ^ 5) := by
        ring
    _ = (16 * (1 + δ ^ 2) ^ 2 / (r ! : ℝ)) * (1 + (Real.log x) ^ 2) *
          weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) δ *
          (|Real.log u - Real.log x| ^ r + |Real.log u - Real.log x| ^ (r + 5) / δ ^ 5) := by
        rw [← pow_add]

/-- Quantitative upper bound for `|mellinTaylorRemainder f r u x|` with constant `64 / r!` when
`0 < δ ≤ 1`. -/
theorem abs_mellinTaylorRemainder_le_of_le_one {r : ℕ} {f : ℝ → ℝ} {δ u x : ℝ}
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : 0 < u) (hx : 0 < x) :
    |mellinTaylorRemainder f r u x| ≤
      (64 / (r ! : ℝ)) * (1 + (Real.log x) ^ 2) *
        weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) δ *
        (|Real.log u - Real.log x| ^ r + |Real.log u - Real.log x| ^ (r + 5) / δ ^ 5) := by
  have h64 : 16 * (1 + δ ^ 2) ^ 2 ≤ 64 := by
    have hsq : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hfac_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  have h1 : 16 * (1 + δ ^ 2) ^ 2 / (r ! : ℝ) ≤ 64 / (r ! : ℝ) :=
    div_le_div_of_nonneg_right h64 hfac_pos.le
  have hΩ_nn : 0 ≤ weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) δ :=
    weightedLogModulus_nonneg _ δ
  refine (abs_mellinTaylorRemainder_le hf hfr hδ hu hx).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity))
      hΩ_nn)
    (by positivity)

/-- Quantitative upper bound for `|mellinTaylorRemainder f r (Real.exp (k / w)) x|` at sampling
nodes `Real.exp (k / w)` for `1 ≤ w`. -/
theorem abs_mellinTaylorRemainder_exp_div_le {r : ℕ} {f : ℝ → ℝ} {w x : ℝ}
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f))
    (hw : 1 ≤ w) (hx : 0 < x) (k : ℤ) :
    |mellinTaylorRemainder f r (Real.exp ((k : ℝ) / w)) x| ≤
      (64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
        weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
        (|(k : ℝ) - w * Real.log x| ^ r + |(k : ℝ) - w * Real.log x| ^ (r + 5)) := by
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos hw
  have hδ : 0 < 1 / w := one_div_pos.2 hw_pos
  have hδ1 : 1 / w ≤ 1 := div_le_one_of_le₀ hw hw_pos.le
  have hrem := abs_mellinTaylorRemainder_le_of_le_one hf hfr hδ hδ1
    (Real.exp_pos ((k : ℝ) / w)) hx
  have hdiff :
      |Real.log (Real.exp ((k : ℝ) / w)) - Real.log x| = |(k : ℝ) - w * Real.log x| / w := by
    rw [Real.log_exp]
    have hsub : (k : ℝ) / w - Real.log x = ((k : ℝ) - w * Real.log x) / w := by
      field_simp [hw_pos.ne']
    rw [hsub, abs_div, abs_of_pos hw_pos]
  have hpow :
      |Real.log (Real.exp ((k : ℝ) / w)) - Real.log x| ^ r +
          |Real.log (Real.exp ((k : ℝ) / w)) - Real.log x| ^ (r + 5) / (1 / w) ^ 5 =
        (|(k : ℝ) - w * Real.log x| ^ r + |(k : ℝ) - w * Real.log x| ^ (r + 5)) / w ^ r := by
    rw [hdiff, div_pow, div_pow, one_div_pow]
    field_simp [hw_pos.ne']
    rw [pow_add]
    ring
  rw [hpow] at hrem
  refine hrem.trans_eq ?_
  ring

/-! ### Sampling-node evaluation and boundedness above -/

/-- Exact formula for `mellinTaylorPoly f r x` evaluated at a sampling node `Real.exp (k / w)`. -/
theorem mellinTaylorPoly_exp_div (f : ℝ → ℝ) (r : ℕ) {w : ℝ} (hw : 0 < w) (x : ℝ) (k : ℤ) :
    mellinTaylorPoly f r x (Real.exp ((k : ℝ) / w)) =
      ∑ t ∈ Finset.range (r + 1),
        (MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) *
          ((k : ℝ) - w * Real.log x) ^ t := by
  rw [mellinTaylorPoly_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Real.log_exp]
  have hsub : (k : ℝ) / w - Real.log x = ((k : ℝ) - w * Real.log x) / w := by
    field_simp [hw.ne']
  rw [hsub, div_pow]
  ring

/-- Boundedness above of the absolute kernel-weighted Mellin--Taylor polynomial terms under
`KernelMomentFinite χ (r : ℝ)`. -/
theorem bddAbove_maxProductOp_mellinTaylorPoly_abs_num {χ : ℝ → ℝ} (f : ℝ → ℝ) {r : ℕ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_mr : KernelMomentFinite χ (r : ℝ))
    {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    BddAbove (Set.range fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * x ^ w) *
        mellinTaylorPoly f r x (Real.exp ((k : ℝ) / w))|) := by
  have hu : 0 < x ^ w := Real.rpow_pos_of_pos hx w
  have hlog_u : Real.log (x ^ w) = w * Real.log x := Real.log_rpow hx w
  let C : ℝ := ∑ t ∈ Finset.range (r + 1),
    |(MeasureTheory.eulerHomogOp^[t] f) x| / ((t ! : ℝ) * w ^ t) *
      discreteAbsMoment χ (t : ℝ)
  refine ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [abs_mul, mellinTaylorPoly_exp_div f r hw x k]
  calc
    |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
        |∑ t ∈ Finset.range (r + 1),
          (MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) *
            ((k : ℝ) - w * Real.log x) ^ t|
      ≤ |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
          ∑ t ∈ Finset.range (r + 1),
            |(MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) *
              ((k : ℝ) - w * Real.log x) ^ t| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ = ∑ t ∈ Finset.range (r + 1),
          |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
            |(MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) *
              ((k : ℝ) - w * Real.log x) ^ t| := Finset.mul_sum _ _ _
    _ ≤ C := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have htr : t ≤ r := Nat.le_of_lt_succ (Finset.mem_range.1 ht)
        have hχ_mt : KernelMomentFinite χ (t : ℝ) :=
          kernelMomentFinite_of_le hχ_bdd hχ_mr (Nat.cast_nonneg t) (Nat.cast_le.2 htr)
        have hm := hχ_mt.term_le_discreteAbsMoment hu k
        rw [hlog_u, Real.rpow_natCast] at hm
        have hfac_pos : 0 < (t ! : ℝ) * w ^ t := by positivity
        have heq :
            |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
                |(MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) *
                  ((k : ℝ) - w * Real.log x) ^ t| =
              |(MeasureTheory.eulerHomogOp^[t] f) x| / ((t ! : ℝ) * w ^ t) *
                (|χ (Real.exp (-(k : ℝ)) * x ^ w)| * |(k : ℝ) - w * Real.log x| ^ t) := by
          rw [abs_mul, abs_div, abs_pow, abs_of_pos hfac_pos]
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hm (by positivity)

private lemma abs_kernel_mul_mellinTaylorRemainder_le {χ f : ℝ → ℝ} {r : ℕ} {w x : ℝ}
    (hχ_mr : KernelMomentFinite χ (r : ℝ)) (hχ_mr5 : KernelMomentFinite χ ((r + 5 : ℕ) : ℝ))
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f))
    (hw : 1 ≤ w) (hx : 0 < x) (k : ℤ) :
    |χ (Real.exp (-(k : ℝ)) * x ^ w) *
        mellinTaylorRemainder f r (Real.exp ((k : ℝ) / w)) x| ≤
      (64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
        weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
        (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ)) := by
  have hu : 0 < x ^ w := Real.rpow_pos_of_pos hx w
  have hlog_u : Real.log (x ^ w) = w * Real.log x := Real.log_rpow hx w
  have hrem := abs_mellinTaylorRemainder_exp_div_le hf hfr hw hx k
  have htr : |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |(k : ℝ) - w * Real.log x| ^ r ≤
      discreteAbsMoment χ (r : ℝ) := by
    have h := hχ_mr.term_le_discreteAbsMoment hu k
    rwa [hlog_u, Real.rpow_natCast] at h
  have htr5 : |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |(k : ℝ) - w * Real.log x| ^ (r + 5) ≤
      discreteAbsMoment χ ((r + 5 : ℕ) : ℝ) := by
    have h := hχ_mr5.term_le_discreteAbsMoment hu k
    rwa [hlog_u, Real.rpow_natCast] at h
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos hw
  have hΩ_nn : 0 ≤ weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) :=
    weightedLogModulus_nonneg _ (1 / w)
  have hcoef_nn :
      0 ≤ (64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
        weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) := by
    positivity
  rw [abs_mul]
  calc
    |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
        |mellinTaylorRemainder f r (Real.exp ((k : ℝ) / w)) x|
      ≤ |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
          ((64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
            weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
            (|(k : ℝ) - w * Real.log x| ^ r + |(k : ℝ) - w * Real.log x| ^ (r + 5))) :=
        mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
    _ = (64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
          weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
          (|χ (Real.exp (-(k : ℝ)) * x ^ w)| * |(k : ℝ) - w * Real.log x| ^ r +
            |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |(k : ℝ) - w * Real.log x| ^ (r + 5)) := by
        ring
    _ ≤ (64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
          weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
          (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add htr htr5) hcoef_nn

/-- Boundedness above of the absolute kernel-weighted Mellin--Taylor remainder terms under
`KernelMomentFinite χ ((r + 5 : ℕ) : ℝ)`. -/
theorem bddAbove_maxProductOp_mellinTaylorRemainder_abs_num {χ f : ℝ → ℝ} {r : ℕ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_mr5 : KernelMomentFinite χ ((r + 5 : ℕ) : ℝ))
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f))
    {w x : ℝ} (hw : 1 ≤ w) (hx : 0 < x) :
    BddAbove (Set.range fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * x ^ w) *
        mellinTaylorRemainder f r (Real.exp ((k : ℝ) / w)) x|) := by
  have hχ_mr : KernelMomentFinite χ (r : ℝ) :=
    kernelMomentFinite_of_le hχ_bdd hχ_mr5 (Nat.cast_nonneg r)
      (Nat.cast_le.2 (Nat.le_add_right r 5))
  refine ⟨(64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
      weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
      (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ)), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact abs_kernel_mul_mellinTaylorRemainder_le hχ_mr hχ_mr5 hf hfr hw hx k

/-- Boundedness above of the absolute numerator terms of `maxProductOp χ w f x` for `C^r`
functions with `IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f)` and
`KernelMomentFinite χ ((r + 5 : ℕ) : ℝ)`. -/
theorem bddAbove_maxProductOp_abs_num_of_contDiffOn {χ f : ℝ → ℝ} {r : ℕ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_mr5 : KernelMomentFinite χ ((r + 5 : ℕ) : ℝ))
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f))
    {w x : ℝ} (hw : 1 ≤ w) (hx : 0 < x) :
    BddAbove (Set.range fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))|) := by
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos hw
  have hχ_mr : KernelMomentFinite χ (r : ℝ) :=
    kernelMomentFinite_of_le hχ_bdd hχ_mr5 (Nat.cast_nonneg r)
      (Nat.cast_le.2 (Nat.le_add_right r 5))
  rcases bddAbove_maxProductOp_mellinTaylorPoly_abs_num f hχ_bdd hχ_mr hw_pos hx with ⟨M₁, hM₁⟩
  rcases bddAbove_maxProductOp_mellinTaylorRemainder_abs_num hχ_bdd hχ_mr5 hf hfr hw hx with
    ⟨M₂, hM₂⟩
  refine ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  have hdecomp :
      χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)) =
        χ (Real.exp (-(k : ℝ)) * x ^ w) * mellinTaylorPoly f r x (Real.exp ((k : ℝ) / w)) +
          χ (Real.exp (-(k : ℝ)) * x ^ w) *
            mellinTaylorRemainder f r (Real.exp ((k : ℝ) / w)) x := by
    rw [← mul_add, ← eq_mellinTaylorPoly_add_remainder]
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add (hM₁ ⟨k, rfl⟩) (hM₂ ⟨k, rfl⟩))

/-! ### Repaired quantitative Voronovskaja theorems -/

private theorem voronovskaja_maxProductOp_le_core {χ f : ℝ → ℝ} {r : ℕ} {D₀ w x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_mr5 : KernelMomentFinite χ ((r + 5 : ℕ) : ℝ))
    (hD₀_pos : 0 < D₀)
    (hD₀_le : D₀ ≤ bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)))
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f))
    (hw : 1 ≤ w) (hx : 0 < x) :
    w ^ r * |maxProductOp χ w f x - maxProductOp χ w (mellinTaylorPoly f r x) x| ≤
      (64 / ((r ! : ℝ) * D₀)) * (1 + (Real.log x) ^ 2) *
        weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
        (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ)) := by
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos hw
  have hχ_mr : KernelMomentFinite χ (r : ℝ) :=
    kernelMomentFinite_of_le hχ_bdd hχ_mr5 (Nat.cast_nonneg r)
      (Nat.cast_le.2 (Nat.le_add_right r 5))
  have hBf :
      BddAbove (Set.range fun k : ℤ ↦
        |χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))|) :=
    bddAbove_maxProductOp_abs_num_of_contDiffOn hχ_bdd hχ_mr5 hf hfr hw hx
  have hBP :
      BddAbove (Set.range fun k : ℤ ↦
        |χ (Real.exp (-(k : ℝ)) * x ^ w) * mellinTaylorPoly f r x (Real.exp ((k : ℝ) / w))|) :=
    bddAbove_maxProductOp_mellinTaylorPoly_abs_num f hχ_bdd hχ_mr hw_pos hx
  let D : ℝ := bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w))
  have hD_pos : 0 < D := hD₀_pos.trans_le hD₀_le
  have hsub :
      maxProductOp χ w f x - maxProductOp χ w (mellinTaylorPoly f r x) x =
        (bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) -
          bigVee (fun k : ℤ ↦
            χ (Real.exp (-(k : ℝ)) * x ^ w) * mellinTaylorPoly f r x (Real.exp ((k : ℝ) / w)))) /
          D := by
    rw [maxProductOp_def, maxProductOp_def, sub_div]
  have hV :
      |bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) -
          bigVee (fun k : ℤ ↦
            χ (Real.exp (-(k : ℝ)) * x ^ w) *
              mellinTaylorPoly f r x (Real.exp ((k : ℝ) / w)))| ≤
        bigVee (fun k : ℤ ↦
          |χ (Real.exp (-(k : ℝ)) * x ^ w) *
            mellinTaylorRemainder f r (Real.exp ((k : ℝ) / w)) x|) := by
    have h := abs_bigVee_sub_bigVee_le hBf hBP
    refine h.trans_eq ?_
    congr 1
    ext k
    rw [← mul_sub, mellinTaylorRemainder_apply]
  have hrem_sup :
      bigVee (fun k : ℤ ↦
          |χ (Real.exp (-(k : ℝ)) * x ^ w) *
            mellinTaylorRemainder f r (Real.exp ((k : ℝ) / w)) x|) ≤
        (64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
          weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
          (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ)) :=
    bigVee_le fun k ↦ abs_kernel_mul_mellinTaylorRemainder_le hχ_mr hχ_mr5 hf hfr hw hx k
  have hΩ_nn : 0 ≤ weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) :=
    weightedLogModulus_nonneg _ (1 / w)
  have hmr_nn : 0 ≤ discreteAbsMoment χ (r : ℝ) := discreteAbsMoment_nonneg χ (r : ℝ)
  have hmr5_nn : 0 ≤ discreteAbsMoment χ ((r + 5 : ℕ) : ℝ) :=
    discreteAbsMoment_nonneg χ ((r + 5 : ℕ) : ℝ)
  have hrhs_nn :
      0 ≤ (64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
        weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
        (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ)) := by
    positivity
  have hdiv_le :
      |maxProductOp χ w f x - maxProductOp χ w (mellinTaylorPoly f r x) x| ≤
        ((64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
          weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
          (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ))) / D₀ := by
    rw [hsub, abs_div, abs_of_pos hD_pos]
    calc
      |bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) -
            bigVee (fun k : ℤ ↦
              χ (Real.exp (-(k : ℝ)) * x ^ w) *
                mellinTaylorPoly f r x (Real.exp ((k : ℝ) / w)))| / D
        ≤ ((64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
              weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
              (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ))) / D :=
          div_le_div_of_nonneg_right (hV.trans hrem_sup) hD_pos.le
      _ ≤ ((64 / ((r ! : ℝ) * w ^ r)) * (1 + (Real.log x) ^ 2) *
              weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
              (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ))) / D₀ :=
          div_le_div_of_nonneg_left hrhs_nn hD₀_pos hD₀_le
  have hmul := mul_le_mul_of_nonneg_left hdiv_le (pow_nonneg hw_pos.le r)
  refine hmul.trans_eq ?_
  have hfac_pos : (r ! : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.factorial_pos r)).ne'
  field_simp [hw_pos.ne', hD₀_pos.ne', hfac_pos]

/-- **Repaired quantitative Voronovskaja theorem (kernel lower bound form)**: for `1 ≤ w`,
`x > 0`, `f ∈ C^r((0, ∞))` with `IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f)`,
`KernelLowerBound χ η`, and `KernelMomentFinite χ ((r + 5 : ℕ) : ℝ)`, the error between
`maxProductOp χ w f x` and `maxProductOp χ w (mellinTaylorPoly f r x) x` satisfies
`w ^ r * |MG^χ_w(f, x) - MG^χ_w(P_{r, x}, x)| ≤`
`(64 / (r! η)) * (1 + log² x) * Ω(ϑ^r f, w⁻¹) * (m_r(χ) + m_{r+5}(χ))`. -/
theorem voronovskaja_maxProductOp_le_of_kernelLowerBound {χ f : ℝ → ℝ} {r : ℕ} {η w x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_mr5 : KernelMomentFinite χ ((r + 5 : ℕ) : ℝ))
    (hχ_low : KernelLowerBound χ η)
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f))
    (hw : 1 ≤ w) (hx : 0 < x) :
    w ^ r * |maxProductOp χ w f x - maxProductOp χ w (mellinTaylorPoly f r x) x| ≤
      (64 / ((r ! : ℝ) * η)) * (1 + (Real.log x) ^ 2) *
        weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
        (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ)) :=
  voronovskaja_maxProductOp_le_core hχ_bdd hχ_mr5 hχ_low.1
    (le_bigVee_of_kernelLowerBound w hx hχ_low hχ_bdd) hf hfr hw hx

/-- **Repaired quantitative Voronovskaja theorem (constant zeroth algebraic moment form)**: under
`KernelAlgMomentConst χ r M` and `KernelLowerBound χ η` (so `0 < η ≤ M 0`),
`w ^ r * |MG^χ_w(f, x) - MG^χ_w(P_{r, x}, x)| ≤`
`(64 / (r! M 0)) * (1 + log² x) * Ω(ϑ^r f, w⁻¹) * (m_r(χ) + m_{r+5}(χ))`. -/
theorem voronovskaja_maxProductOp_le {χ f : ℝ → ℝ} {r : ℕ} {M : ℕ → ℝ} {η w x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_mr5 : KernelMomentFinite χ ((r + 5 : ℕ) : ℝ))
    (hχ_low : KernelLowerBound χ η) (hχ_alg : KernelAlgMomentConst χ r M)
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f))
    (hw : 1 ≤ w) (hx : 0 < x) :
    w ^ r * |maxProductOp χ w f x - maxProductOp χ w (mellinTaylorPoly f r x) x| ≤
      (64 / ((r ! : ℝ) * M 0)) * (1 + (Real.log x) ^ 2) *
        weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
        (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ)) := by
  have hxw : 0 < x ^ w := Real.rpow_pos_of_pos hx w
  have hM0_eq : bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) = M 0 := by
    simpa [algebraicMoment_apply] using hχ_alg 0 (Nat.zero_le r) (x ^ w) hxw
  have hM0_pos : 0 < M 0 := by
    rw [← hM0_eq]
    exact hχ_low.1.trans_le (le_bigVee_of_kernelLowerBound w hx hχ_low hχ_bdd)
  exact voronovskaja_maxProductOp_le_core hχ_bdd hχ_mr5 hM0_pos hM0_eq.ge hf hfr hw hx

/-! ### One-sided algebraic-moment upper bound and asymptotic convergence -/

/-- When `0 ≤ (MeasureTheory.eulerHomogOp^[t] f) x` for all `t ≤ r` and `0 < M 0`,
`maxProductOp χ w (mellinTaylorPoly f r x) x` is bounded above by the linear combination of
algebraic moments `(1 / M 0) * ∑ t ∈ Finset.range (r + 1), (ϑ^t f) x / (t! * w^t) * M t`. -/
theorem maxProductOp_mellinTaylorPoly_le_sum {χ f : ℝ → ℝ} {r : ℕ} {M : ℕ → ℝ} {w x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_mr : KernelMomentFinite χ (r : ℝ))
    (hχ_alg : KernelAlgMomentConst χ r M) (hM0 : 0 < M 0)
    (hf_nn : ∀ t ≤ r, 0 ≤ (MeasureTheory.eulerHomogOp^[t] f) x)
    (hw : 0 < w) (hx : 0 < x) :
    maxProductOp χ w (mellinTaylorPoly f r x) x ≤
      (1 / M 0) * ∑ t ∈ Finset.range (r + 1),
        (MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) * M t := by
  have hxw : 0 < x ^ w := Real.rpow_pos_of_pos hx w
  have hlog_u : Real.log (x ^ w) = w * Real.log x := Real.log_rpow hx w
  have hM0_eq : bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) = M 0 := by
    simpa [algebraicMoment_apply] using hχ_alg 0 (Nat.zero_le r) (x ^ w) hxw
  have hnum_le :
      bigVee (fun k : ℤ ↦
          χ (Real.exp (-(k : ℝ)) * x ^ w) * mellinTaylorPoly f r x (Real.exp ((k : ℝ) / w))) ≤
        ∑ t ∈ Finset.range (r + 1),
          (MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) * M t := by
    refine bigVee_le fun k ↦ ?_
    rw [mellinTaylorPoly_exp_div f r hw x k, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htr : t ≤ r := Nat.le_of_lt_succ (Finset.mem_range.1 ht)
    have hχ_mt : KernelMomentFinite χ (t : ℝ) :=
      kernelMomentFinite_of_le hχ_bdd hχ_mr (Nat.cast_nonneg t) (Nat.cast_le.2 htr)
    have hB : BddAbove (Set.range fun k : ℤ ↦
        χ (Real.exp (-(k : ℝ)) * x ^ w) * ((k : ℝ) - Real.log (x ^ w)) ^ t) := by
      rcases (kernelMomentFinite_iff_exists_bound χ (t : ℝ)).1 hχ_mt with ⟨C, hC⟩
      refine ⟨C, ?_⟩
      rintro _ ⟨k', rfl⟩
      exact (le_abs_self _).trans (by
        simpa [abs_mul, Real.abs_rpow_of_nonneg (abs_nonneg _), Real.rpow_natCast] using
          hC (x ^ w) hxw k')
    have hMt_eq : algebraicMoment χ t (x ^ w) = M t := hχ_alg t htr (x ^ w) hxw
    have hk_le :
        χ (Real.exp (-(k : ℝ)) * x ^ w) * ((k : ℝ) - w * Real.log x) ^ t ≤ M t := by
      rw [← hMt_eq, algebraicMoment_apply]
      simpa [hlog_u] using le_bigVee hB k
    have hcoef_nn : 0 ≤ (MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) :=
      div_nonneg (hf_nn t htr) (by positivity)
    calc
      χ (Real.exp (-(k : ℝ)) * x ^ w) *
          ((MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) *
            ((k : ℝ) - w * Real.log x) ^ t)
        = ((MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t)) *
            (χ (Real.exp (-(k : ℝ)) * x ^ w) * ((k : ℝ) - w * Real.log x) ^ t) := by ring
      _ ≤ ((MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t)) * M t :=
          mul_le_mul_of_nonneg_left hk_le hcoef_nn
  rw [maxProductOp_def, hM0_eq, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hnum_le hM0.le

/-- **Valid one-sided Voronovskaja upper bound with algebraic moments**: when
`0 ≤ (MeasureTheory.eulerHomogOp^[t] f) x` for all `t ≤ r`,
`w ^ r * (MG^χ_w(f, x) - (1 / M 0) * ∑ t ≤ r, (ϑ^t f(x) / (t! w^t)) M_t(χ)) ≤`
`(64 / (r! M 0)) * (1 + log² x) * Ω(ϑ^r f, w⁻¹) * (m_r(χ) + m_{r+5}(χ))`. -/
theorem voronovskaja_maxProductOp_sub_sum_le {χ f : ℝ → ℝ} {r : ℕ} {M : ℕ → ℝ} {η w x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_mr5 : KernelMomentFinite χ ((r + 5 : ℕ) : ℝ))
    (hχ_low : KernelLowerBound χ η)
    (hχ_alg : KernelAlgMomentConst χ r M)
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedBounded (MeasureTheory.eulerHomogOp^[r] f))
    (hf_nn : ∀ t ≤ r, 0 ≤ (MeasureTheory.eulerHomogOp^[t] f) x)
    (hw : 1 ≤ w) (hx : 0 < x) :
    w ^ r * (maxProductOp χ w f x -
        (1 / M 0) * ∑ t ∈ Finset.range (r + 1),
          (MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) * M t) ≤
      (64 / ((r ! : ℝ) * M 0)) * (1 + (Real.log x) ^ 2) *
        weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w) *
        (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ)) := by
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos hw
  have hxw : 0 < x ^ w := Real.rpow_pos_of_pos hx w
  have hM0_eq : bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) = M 0 := by
    simpa [algebraicMoment_apply] using hχ_alg 0 (Nat.zero_le r) (x ^ w) hxw
  have hM0_pos : 0 < M 0 := by
    rw [← hM0_eq]
    exact hχ_low.1.trans_le (le_bigVee_of_kernelLowerBound w hx hχ_low hχ_bdd)
  have hχ_mr : KernelMomentFinite χ (r : ℝ) :=
    kernelMomentFinite_of_le hχ_bdd hχ_mr5 (Nat.cast_nonneg r)
      (Nat.cast_le.2 (Nat.le_add_right r 5))
  have hpoly_le :=
    maxProductOp_mellinTaylorPoly_le_sum hχ_bdd hχ_mr hχ_alg hM0_pos hf_nn hw_pos hx
  have hdiff_le :
      maxProductOp χ w f x -
          (1 / M 0) * ∑ t ∈ Finset.range (r + 1),
            (MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) * M t ≤
        |maxProductOp χ w f x - maxProductOp χ w (mellinTaylorPoly f r x) x| := by
    have h1 :
        maxProductOp χ w f x -
            (1 / M 0) * ∑ t ∈ Finset.range (r + 1),
              (MeasureTheory.eulerHomogOp^[t] f) x / ((t ! : ℝ) * w ^ t) * M t ≤
          maxProductOp χ w f x - maxProductOp χ w (mellinTaylorPoly f r x) x :=
      sub_le_sub_left hpoly_le _
    exact h1.trans (le_abs_self _)
  exact (mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg hw_pos.le r)).trans
    (voronovskaja_maxProductOp_le hχ_bdd hχ_mr5 hχ_low hχ_alg hf hfr hw hx)

/-- **Asymptotic Voronovskaja convergence**: if `IsWeightedLogUC (MeasureTheory.eulerHomogOp^[r] f)`
in addition to the hypotheses of `voronovskaja_maxProductOp_le`, then
`w ^ r * |maxProductOp χ w f x - maxProductOp χ w (mellinTaylorPoly f r x) x| → 0` as `w → ∞`. -/
theorem tendsto_voronovskaja_maxProductOp {χ f : ℝ → ℝ} {r : ℕ} {M : ℕ → ℝ} {η x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_mr5 : KernelMomentFinite χ ((r + 5 : ℕ) : ℝ))
    (hχ_low : KernelLowerBound χ η) (hχ_alg : KernelAlgMomentConst χ r M)
    (hf : ContDiffOn ℝ r f (Ioi 0))
    (hfr : IsWeightedLogUC (MeasureTheory.eulerHomogOp^[r] f))
    (hx : 0 < x) :
    Filter.Tendsto
      (fun w : ℝ ↦ w ^ r * |maxProductOp χ w f x - maxProductOp χ w (mellinTaylorPoly f r x) x|)
      atTop (𝓝 0) := by
  have hxw : 0 < x ^ (1 : ℝ) := Real.rpow_pos_of_pos hx 1
  have hM0_eq : bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ (1 : ℝ))) = M 0 := by
    simpa [algebraicMoment_apply] using hχ_alg 0 (Nat.zero_le r) (x ^ (1 : ℝ)) hxw
  have hM0_pos : 0 < M 0 := by
    rw [← hM0_eq]
    exact hχ_low.1.trans_le (le_bigVee_of_kernelLowerBound 1 hx hχ_low hχ_bdd)
  let C : ℝ :=
    (64 / ((r ! : ℝ) * M 0)) * (1 + (Real.log x) ^ 2) *
      (discreteAbsMoment χ (r : ℝ) + discreteAbsMoment χ ((r + 5 : ℕ) : ℝ))
  have htend_inv : Filter.Tendsto (fun w : ℝ ↦ 1 / w) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.div_atTop tendsto_id,
        eventually_atTop.2 ⟨1, fun _ hw ↦ one_div_pos.2 (lt_of_lt_of_le one_pos hw)⟩⟩
  have htend_Ω :
      Filter.Tendsto (fun w : ℝ ↦ weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w))
        atTop (𝓝 0) :=
    (tendsto_weightedLogModulus_nhdsGT_zero hfr).comp htend_inv
  have htend_rhs :
      Filter.Tendsto
        (fun w : ℝ ↦ C * weightedLogModulus (MeasureTheory.eulerHomogOp^[r] f) (1 / w))
        atTop (𝓝 0) := by
    simpa [C] using tendsto_const_nhds.mul htend_Ω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
  · refine eventually_atTop.2 ⟨1, fun w hw ↦ ?_⟩
    have hw_pos : 0 < w := lt_of_lt_of_le one_pos hw
    exact mul_nonneg (pow_nonneg hw_pos.le r) (abs_nonneg _)
  · refine eventually_atTop.2 ⟨1, fun w hw ↦ ?_⟩
    have hle :=
      voronovskaja_maxProductOp_le hχ_bdd hχ_mr5 hχ_low hχ_alg hf hfr.isWeightedBounded hw hx
    refine hle.trans_eq ?_
    dsimp only [C]
    ring

end Papers.arxiv_2409_14884
