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

public import Papers.arxiv_2409_14884.WeightedSpaces

import Mathlib.Topology.MetricSpace.Basic

/-!
# Max-Product Generalized Exponential Sampling Operators

This module formalizes the bounded-interval and global max-product generalized exponential sampling
operators, their fundamental algebraic and order properties, weighted boundedness and operator norm
estimates, pointwise and uniform weighted convergence, and quantitative convergence rates in terms
of the weighted logarithmic modulus of continuity under standard Lean axioms:

1. **Operator definitions and basic properties**:
   `maxProductOpOn` over `repairedIndexSet a b w` and `maxProductOp` over `ℤ`, together with
   positivity of kernel denominators, unit and nonnegative constant reproduction, nonnegativity for
   nonnegative functions, and `BddAbove` lemmas for weighted-bounded functions.
2. **Algebraic and order properties**:
   monotonicity, subadditivity, difference bound `|MG(f, x) - MG(g, x)| ≤ MG(|f - g|, x)`, and
   nonnegative homogeneity for both `maxProductOpOn` and `maxProductOp`.
3. **Growth bound for `psiWeight` and weighted operator norm**:
   pointwise upper bound for `maxProductOp χ w psiWeight x`, weighted boundedness
   `IsWeightedBounded (maxProductOp χ w f)`, and the sharp `1 / η` weighted norm and operator-norm
   bounds on `IsWeightedBounded`.
4. **Pointwise and uniform weighted convergence**:
   quantitative pointwise error estimate `abs_maxProductOp_sub_le`, pointwise convergence at
   log-continuity points (both for `IsWeightedBounded` and `IsBoundedOnIoi`), and uniform
   weighted convergence `weightedNorm (fun x ↦ maxProductOp χ w f x - f x) → 0` for
   `IsWeightedLogUCNonneg f`.
5. **Quantitative rate in `weightedLogModulus`**:
   pointwise and uniform `weightedNorm` error estimates in `Ω(f, 1 / w)` for `1 ≤ w` under fifth
   finite discrete absolute moment.

## Main declarations

- `maxProductOpOn`, `maxProductOp`, `maxProductOpOn_def`, `maxProductOpOn_apply`,
  `maxProductOp_def`, `maxProductOp_apply`: bounded-interval and global max-product operators.
- `kernel_denOn_pos`, `kernel_den_pos`, `maxProductOpOn_one`, `maxProductOp_one`,
  `maxProductOpOn_const`, `maxProductOp_const`, `maxProductOpOn_nonneg`, `maxProductOp_nonneg`,
  `bddAbove_maxProductOp_abs_num`, `bddAbove_maxProductOp_num`: denominator positivity,
  constant reproduction, nonnegativity, and numerator boundedness.
- `maxProductOpOn_mono`, `maxProductOpOn_add_le`, `abs_sub_maxProductOpOn_le`,
  `maxProductOpOn_const_mul`, `maxProductOp_mono`, `maxProductOp_add_le`,
  `abs_sub_maxProductOp_le`, `maxProductOp_const_mul`: operator properties on `[a, b]` and
  `(0, ∞)`.
- `abs_maxProductOp_psiWeight_le`, `maxProductOp_psiWeight_le`: growth bound on `psiWeight`.
- `abs_maxProductOp_le_of_isWeightedBounded`, `maxProductOp_isWeightedBounded`,
  `weightedNorm_maxProductOp_le`, `weightedNorm_maxProductOp_le_of_weightedNorm_le_one`,
  `sSup_weightedNorm_maxProductOp_le`: weighted boundedness and operator norm bounds.
- `abs_maxProductOp_sub_le`, `tendsto_maxProductOp`, `tendsto_maxProductOp_of_isBoundedOnIoi`,
  `tendsto_weightedNorm_maxProductOp_sub`: pointwise and uniform weighted convergence.
- `abs_maxProductOp_sub_le_weightedLogModulus`, `weightedNorm_maxProductOp_sub_le`: quantitative
  convergence rates in `weightedLogModulus`.

## Source correspondence

Corresponds to Section 2 (Lemma 2.6) and Section 3 (Theorems 3.1–3.4) of Satyaranjan Pradhan and
Madan Mohan Soren, "Weighted Approximation By Max-Product Generalized Exponential Sampling Series"
(`arXiv:2409.14884`, `main.tex`).

## Formalization Notes

1. On bounded intervals, `repairedIndexSet a b w` starts at `⌊w * Real.log a⌋` (rather than
   `⌈w * Real.log a⌉`) so that `⌊w * Real.log x⌋` always belongs to the index set for
   `x ∈ [a, b]`; accordingly, nonnegativity and comparison hypotheses for `maxProductOpOn` are
   stated on `(0, ∞)` since `Real.exp (⌊w * Real.log a⌋ / w)` can lie slightly below `a`.
2. In Theorem 3.2 of `arXiv:2409.14884`, the weighted operator norm bound is stated with `1 / η^2`
   due to an extra `1 / η` factor introduced when applying the `psiWeight` estimate; the direct
   estimate yields the sharp factor `1 / η` (and `1 / η^2` fails when `η > 1`).
3. In Theorem 3.3 of `arXiv:2409.14884`, the kernel tail split requires `|k - w * log x| > δ * w`
   (matching `|k / w - log x| > δ`) rather than `|k - w * log x| > δ`, and pointwise convergence
   holds for any nonnegative `IsWeightedBounded` function, subsuming bounded functions.
4. In Theorem 3.4 of `arXiv:2409.14884`, the hypothesis `1 ≤ w` is needed so that `δ = 1 / w ≤ 1`
   and `16 * (1 + δ ^ 2) ^ 2 ≤ 64`; the weighted norm on the left-hand side is `weightedNorm`,
   the kernel moment factor is the discrete absolute moment sum `m₀(χ) + m₅(χ)` (not algebraic
   moments), and the pointwise bound carries the weight `1 + (Real.log x) ^ 2`, which cancels
   against `omegaBar x` to yield the uniform `weightedNorm` rate bound.
-/

@[expose] public section

namespace Papers.arxiv_2409_14884

open Set Real Filter
open scoped Topology Pointwise

/-! ### Helper lemmas for boundedness, finite index sets, and kernel moment bounds -/

/-- Absolute value preserves `IsWeightedBounded`. -/
theorem IsWeightedBounded.abs {f : ℝ → ℝ} (hf : IsWeightedBounded f) :
    IsWeightedBounded (fun x ↦ |f x|) := by
  rcases hf with ⟨M, hM_pos, hM⟩
  exact ⟨M, hM_pos, fun x hx ↦ by simpa [abs_abs] using hM x hx⟩

/-- Absolute value preserves `IsBoundedOnIoi`. -/
theorem IsBoundedOnIoi.abs {f : ℝ → ℝ} (hf : IsBoundedOnIoi f) :
    IsBoundedOnIoi (fun x ↦ |f x|) := by
  rcases hf with ⟨M, hM⟩
  exact ⟨M, fun x hx ↦ by simpa [abs_abs] using hM x hx⟩

/-- `repairedIndexSet a b w` is finite for all `a, b, w : ℝ`. -/
theorem finite_repairedIndexSet (a b w : ℝ) : (repairedIndexSet a b w).Finite :=
  Set.finite_Icc _ _

/-- Any function `T : ℤ → ℝ` has a bounded-above image over `repairedIndexSet a b w`. -/
theorem bddAbove_image_repairedIndexSet (a b w : ℝ) (T : ℤ → ℝ) :
    BddAbove (T '' repairedIndexSet a b w) :=
  ((finite_repairedIndexSet a b w).image T).bddAbove

private lemma abs_kernel_mul_psiWeight_term_le {χ : ℝ → ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    {w x : ℝ} (hw : 0 < w) (hx : 0 < x) (k : ℤ) :
    |χ (Real.exp (-(k : ℝ)) * x ^ w)| * psiWeight (Real.exp ((k : ℝ) / w)) ≤
      psiWeight x *
        (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
          (1 / w ^ 2) * discreteAbsMoment χ 2) := by
  have hu : 0 < x ^ w := Real.rpow_pos_of_pos hx w
  have hlog_u : Real.log (x ^ w) = w * Real.log x := Real.log_rpow hx w
  let d : ℝ := (k : ℝ) - Real.log (x ^ w)
  have hkw : (k : ℝ) / w = d / w + Real.log x := by
    dsimp only [d]
    rw [hlog_u]
    field_simp [hw.ne']
    ring
  have h2log : 2 * |Real.log x| ≤ psiWeight x := by
    rw [psiWeight_def]
    nlinarith [sq_nonneg (|Real.log x| - 1), sq_abs (Real.log x)]
  have h1psi : 1 ≤ psiWeight x := one_le_psiWeight x
  have hpsi_k : psiWeight (Real.exp ((k : ℝ) / w)) ≤
      psiWeight x * (1 + (2 / w) * |d| + (1 / w ^ 2) * |d| ^ 2) := by
    have hsplit : psiWeight (Real.exp ((k : ℝ) / w)) =
        psiWeight x + 2 * Real.log x * (d / w) + (d / w) ^ 2 := by
      rw [psiWeight_def, Real.log_exp, hkw, psiWeight_def]
      ring
    have hcross : 2 * Real.log x * (d / w) ≤ psiWeight x * ((2 / w) * |d|) := by
      have h1 : 2 * Real.log x * (d / w) ≤ |2 * Real.log x * (d / w)| := le_abs_self _
      have h2 : |2 * Real.log x * (d / w)| = 2 * |Real.log x| * (|d| / w) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_of_pos hw]
      have h3 : 2 * |Real.log x| * (|d| / w) ≤ psiWeight x * (|d| / w) :=
        mul_le_mul_of_nonneg_right h2log (div_nonneg (abs_nonneg d) hw.le)
      have h4 : |d| / w ≤ (2 / w) * |d| := by
        rw [div_eq_mul_inv, mul_comm |d| w⁻¹]
        have h12 : (1 : ℝ) * w⁻¹ ≤ 2 * w⁻¹ :=
          mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.2 hw.le)
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right h12 (abs_nonneg d)
      exact h1.trans (h2.symm ▸ h3.trans (mul_le_mul_of_nonneg_left h4 (psiWeight_pos x).le))
    have hsq : (d / w) ^ 2 ≤ psiWeight x * ((1 / w ^ 2) * |d| ^ 2) := by
      have heq : (d / w) ^ 2 = (1 / w ^ 2) * |d| ^ 2 := by
        rw [div_pow, sq_abs]
        ring
      rw [heq]
      exact le_mul_of_one_le_left (by positivity) h1psi
    calc
      psiWeight (Real.exp ((k : ℝ) / w))
        = psiWeight x + 2 * Real.log x * (d / w) + (d / w) ^ 2 := hsplit
      _ ≤ psiWeight x + psiWeight x * ((2 / w) * |d|) + psiWeight x * ((1 / w ^ 2) * |d| ^ 2) :=
          add_le_add (add_le_add_right hcross _) hsq
      _ = psiWeight x * (1 + (2 / w) * |d| + (1 / w ^ 2) * |d| ^ 2) := by ring
  have hχ_m0 : KernelMomentFinite χ 0 := hχ_bdd.kernelMomentFinite_zero
  have hχ_m1 : KernelMomentFinite χ 1 :=
    kernelMomentFinite_of_le hχ_bdd hχ_m2 zero_le_one (by norm_num)
  have ht0 : |χ (Real.exp (-(k : ℝ)) * x ^ w)| ≤ discreteAbsMoment χ 0 := by
    simpa [Real.rpow_zero] using hχ_m0.term_le_discreteAbsMoment hu k
  have ht1 : |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |d| ≤ discreteAbsMoment χ 1 := by
    simpa [d, Real.rpow_one] using hχ_m1.term_le_discreteAbsMoment hu k
  have ht2 : |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |d| ^ 2 ≤ discreteAbsMoment χ 2 := by
    simpa [d, Real.rpow_two] using hχ_m2.term_le_discreteAbsMoment hu k
  calc
    |χ (Real.exp (-(k : ℝ)) * x ^ w)| * psiWeight (Real.exp ((k : ℝ) / w))
      ≤ |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
          (psiWeight x * (1 + (2 / w) * |d| + (1 / w ^ 2) * |d| ^ 2)) :=
        mul_le_mul_of_nonneg_left hpsi_k (abs_nonneg _)
    _ = psiWeight x * (|χ (Real.exp (-(k : ℝ)) * x ^ w)| +
          (2 / w) * (|χ (Real.exp (-(k : ℝ)) * x ^ w)| * |d|) +
          (1 / w ^ 2) * (|χ (Real.exp (-(k : ℝ)) * x ^ w)| * |d| ^ 2)) := by ring
    _ ≤ psiWeight x *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (psiWeight_pos x).le
        exact add_le_add
          (add_le_add ht0 (mul_le_mul_of_nonneg_left ht1 (by positivity)))
          (mul_le_mul_of_nonneg_left ht2 (by positivity))

/-- Upper bound for `bigVee` of `|χ(e^{-k} x^w)| * psiWeight (e^{k/w})` in terms of discrete
absolute moments of `χ` up to order `2`. -/
theorem bigVee_abs_kernel_mul_psiWeight_le {χ : ℝ → ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    bigVee (fun k : ℤ ↦
        |χ (Real.exp (-(k : ℝ)) * x ^ w)| * psiWeight (Real.exp ((k : ℝ) / w))) ≤
      psiWeight x *
        (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
          (1 / w ^ 2) * discreteAbsMoment χ 2) :=
  bigVee_le fun k ↦ abs_kernel_mul_psiWeight_term_le hχ_bdd hχ_m2 hw hx k

/-- Boundedness above of the absolute numerator terms of `maxProductOp` when `IsWeightedBounded f`
and `KernelMomentFinite χ 2`. -/
theorem bddAbove_maxProductOp_abs_num {χ f : ℝ → ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2) (hf : IsWeightedBounded f)
    {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    BddAbove (Set.range fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))|) := by
  refine ⟨weightedNorm f * (psiWeight x *
      (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
        (1 / w ^ 2) * discreteAbsMoment χ 2)), ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [abs_mul]
  have hf_k : |f (Real.exp ((k : ℝ) / w))| ≤ psiWeight (Real.exp ((k : ℝ) / w)) * weightedNorm f :=
    hf.abs_le_psiWeight_mul_weightedNorm (Real.exp_pos _)
  have hterm := abs_kernel_mul_psiWeight_term_le hχ_bdd hχ_m2 hw hx k
  calc
    |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |f (Real.exp ((k : ℝ) / w))|
      ≤ |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
          (psiWeight (Real.exp ((k : ℝ) / w)) * weightedNorm f) :=
        mul_le_mul_of_nonneg_left hf_k (abs_nonneg _)
    _ = weightedNorm f *
          (|χ (Real.exp (-(k : ℝ)) * x ^ w)| * psiWeight (Real.exp ((k : ℝ) / w))) := by ring
    _ ≤ weightedNorm f * (psiWeight x *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2)) :=
        mul_le_mul_of_nonneg_left hterm (weightedNorm_nonneg f)

/-- Boundedness above of the numerator terms of `maxProductOp` when `IsWeightedBounded f` and
`KernelMomentFinite χ 2`. -/
theorem bddAbove_maxProductOp_num {χ f : ℝ → ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2) (hf : IsWeightedBounded f)
    {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    BddAbove (Set.range fun k : ℤ ↦
      χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) := by
  rcases bddAbove_maxProductOp_abs_num hχ_bdd hχ_m2 hf hw hx with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (le_abs_self _).trans (hM ⟨k, rfl⟩)

/-- Boundedness above of the absolute numerator terms of `maxProductOp` when both `χ` and `f` are
bounded on `(0, ∞)`. -/
theorem IsBoundedOnIoi.bddAbove_maxProductOp_abs_num {χ f : ℝ → ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hf_bdd : IsBoundedOnIoi f) (w : ℝ) {x : ℝ} (hx : 0 < x) :
    BddAbove (Set.range fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))|) := by
  rcases hχ_bdd with ⟨M₁, hM₁⟩
  rcases hf_bdd with ⟨M₂, hM₂⟩
  refine ⟨max M₁ 0 * max M₂ 0, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [abs_mul]
  have h1 : |χ (Real.exp (-(k : ℝ)) * x ^ w)| ≤ max M₁ 0 :=
    (hM₁ _ (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx w))).trans (le_max_left _ _)
  have h2 : |f (Real.exp ((k : ℝ) / w))| ≤ max M₂ 0 :=
    (hM₂ _ (Real.exp_pos _)).trans (le_max_left _ _)
  exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)

/-! ### Operator definitions and basic API -/

/-- Bounded-interval max-product generalized exponential sampling operator `MG^χ_w(f, x)` over
`repairedIndexSet a b w` for `I = [a, b] ⊆ (0, ∞)`. -/
noncomputable def maxProductOpOn (χ : ℝ → ℝ) (a b w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  bigVeeOn (repairedIndexSet a b w)
      (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) /
    bigVeeOn (repairedIndexSet a b w) (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w))

/-- Definitional unfolding of `maxProductOpOn`. -/
theorem maxProductOpOn_def (χ : ℝ → ℝ) (a b w : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    maxProductOpOn χ a b w f x =
      bigVeeOn (repairedIndexSet a b w)
          (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) /
        bigVeeOn (repairedIndexSet a b w) (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
  rfl

/-- Pointwise evaluation of `maxProductOpOn`. -/
@[simp, grind =]
theorem maxProductOpOn_apply (χ : ℝ → ℝ) (a b w : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    maxProductOpOn χ a b w f x =
      bigVeeOn (repairedIndexSet a b w)
          (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) /
        bigVeeOn (repairedIndexSet a b w) (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
  rfl

/-- Global max-product generalized exponential sampling operator `MG^χ_w(f, x)` over `ℤ` on
`(0, ∞)`. -/
noncomputable def maxProductOp (χ : ℝ → ℝ) (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) /
    bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w))

/-- Definitional unfolding of `maxProductOp`. -/
theorem maxProductOp_def (χ : ℝ → ℝ) (w : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    maxProductOp χ w f x =
      bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) /
        bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
  rfl

/-- Pointwise evaluation of `maxProductOp`. -/
@[simp, grind =]
theorem maxProductOp_apply (χ : ℝ → ℝ) (w : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    maxProductOp χ w f x =
      bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) /
        bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
  rfl

/-- Strict positivity of the bounded-interval denominator of `maxProductOpOn`. -/
theorem kernel_denOn_pos {χ : ℝ → ℝ} {η a b w x : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hx : x ∈ Set.Icc a b)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) :
    0 < bigVeeOn (repairedIndexSet a b w) (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
  hχ_low.1.trans_le (le_bigVeeOn_repairedIndexSet ha hw hx hχ_low hχ_bdd)

/-- Strict positivity of the global denominator of `maxProductOp`. -/
theorem kernel_den_pos {χ : ℝ → ℝ} {η : ℝ} (w : ℝ) {x : ℝ} (hx : 0 < x)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) :
    0 < bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
  hχ_low.1.trans_le (le_bigVee_of_kernelLowerBound w hx hχ_low hχ_bdd)

/-- Unit reproduction for `maxProductOpOn` whenever the kernel denominator is nonzero. -/
theorem maxProductOpOn_one_of_ne_zero {χ : ℝ → ℝ} {a b w x : ℝ}
    (hden : bigVeeOn (repairedIndexSet a b w) (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) ≠ 0) :
    maxProductOpOn χ a b w (fun _ ↦ 1) x = 1 := by
  simp only [maxProductOpOn_def, mul_one]
  exact div_self hden

/-- Unit reproduction `MG^χ_w(1, x) = 1` for `maxProductOpOn` on `[a, b]`. -/
theorem maxProductOpOn_one {χ : ℝ → ℝ} {η a b w x : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hx : x ∈ Set.Icc a b)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) :
    maxProductOpOn χ a b w (fun _ ↦ 1) x = 1 :=
  maxProductOpOn_one_of_ne_zero (kernel_denOn_pos ha hw hx hχ_low hχ_bdd).ne'

/-- Unit reproduction for `maxProductOp` whenever the kernel denominator is nonzero. -/
theorem maxProductOp_one_of_ne_zero {χ : ℝ → ℝ} {w x : ℝ}
    (hden : bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) ≠ 0) :
    maxProductOp χ w (fun _ ↦ 1) x = 1 := by
  simp only [maxProductOp_def, mul_one]
  exact div_self hden

/-- Unit reproduction `MG^χ_w(1, x) = 1` for `maxProductOp` on `(0, ∞)`. -/
theorem maxProductOp_one {χ : ℝ → ℝ} {η : ℝ} (w : ℝ) {x : ℝ} (hx : 0 < x)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) :
    maxProductOp χ w (fun _ ↦ 1) x = 1 :=
  maxProductOp_one_of_ne_zero (kernel_den_pos w hx hχ_low hχ_bdd).ne'

private lemma kernel_floor_nonneg_mul_pos {χ : ℝ → ℝ} {η : ℝ} (w : ℝ) {x : ℝ} (hx : 0 < x)
    (hχ_low : KernelLowerBound χ η) :
    0 < χ (Real.exp (-(⌊w * Real.log x⌋ : ℝ)) * x ^ w) := by
  have hlog_xw : Real.log (x ^ w) = w * Real.log x := Real.log_rpow hx w
  have hpos : 0 < Real.exp (-(⌊w * Real.log x⌋ : ℝ)) * x ^ w :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx w)
  have hfloor_le : (⌊w * Real.log x⌋ : ℝ) ≤ w * Real.log x := Int.floor_le (w * Real.log x)
  have hlt_floor_add : w * Real.log x < (⌊w * Real.log x⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one (w * Real.log x)
  have hmem : Real.exp (-(⌊w * Real.log x⌋ : ℝ)) * x ^ w ∈ Set.Icc (1 : ℝ) (Real.exp 1) := by
    constructor
    · rw [← Real.log_le_log_iff zero_lt_one hpos, Real.log_one,
        Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hx w).ne',
        Real.log_exp, hlog_xw]
      linarith
    · rw [← Real.log_le_log_iff hpos (Real.exp_pos 1),
        Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hx w).ne',
        Real.log_exp, Real.log_exp, hlog_xw]
      linarith
  exact hχ_low.1.trans_le (hχ_low.2 _ hmem)

/-- Nonnegativity of `maxProductOpOn` for functions nonnegative on `(0, ∞)`. -/
theorem maxProductOpOn_nonneg {χ f : ℝ → ℝ} {η a b w x : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hx : x ∈ Set.Icc a b)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ)
    (hf_nn : ∀ t > 0, 0 ≤ f t) :
    0 ≤ maxProductOpOn χ a b w f x := by
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hD_pos : 0 < bigVeeOn (repairedIndexSet a b w) (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    kernel_denOn_pos ha hw hx hχ_low hχ_bdd
  let k₀ : ℤ := ⌊w * Real.log x⌋
  have hk₀ : k₀ ∈ repairedIndexSet a b w := floor_mul_log_mem_repairedIndexSet ha hw hx
  have hχ_k₀ : 0 < χ (Real.exp (-(k₀ : ℝ)) * x ^ w) := kernel_floor_nonneg_mul_pos w hx_pos hχ_low
  have hterm : 0 ≤ χ (Real.exp (-(k₀ : ℝ)) * x ^ w) * f (Real.exp ((k₀ : ℝ) / w)) :=
    mul_nonneg hχ_k₀.le (hf_nn _ (Real.exp_pos _))
  have hnum : 0 ≤ bigVeeOn (repairedIndexSet a b w)
      (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) :=
    hterm.trans (le_bigVeeOn (bddAbove_image_repairedIndexSet a b w
      fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) hk₀)
  exact div_nonneg hnum hD_pos.le

/-- Nonnegativity of `maxProductOp` for functions nonnegative on `(0, ∞)`. -/
theorem maxProductOp_nonneg {χ f : ℝ → ℝ} {η : ℝ} (w : ℝ) {x : ℝ} (hx : 0 < x)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ)
    (hf_nn : ∀ t > 0, 0 ≤ f t) :
    0 ≤ maxProductOp χ w f x := by
  have hD_pos : 0 < bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    kernel_den_pos w hx hχ_low hχ_bdd
  let k₀ : ℤ := ⌊w * Real.log x⌋
  have hχ_k₀ : 0 < χ (Real.exp (-(k₀ : ℝ)) * x ^ w) := kernel_floor_nonneg_mul_pos w hx hχ_low
  have hterm : 0 ≤ χ (Real.exp (-(k₀ : ℝ)) * x ^ w) * f (Real.exp ((k₀ : ℝ) / w)) :=
    mul_nonneg hχ_k₀.le (hf_nn _ (Real.exp_pos _))
  have hnum : 0 ≤ bigVee (fun k : ℤ ↦
      χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) := by
    by_cases hB : BddAbove (Set.range fun k : ℤ ↦
        χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)))
    · exact hterm.trans (le_bigVee hB k₀)
    · rw [bigVee_def, Real.sSup_of_not_bddAbove hB]
  exact div_nonneg hnum hD_pos.le

/-! ### Algebraic and order properties (bounded-interval and global) -/

/-- Nonnegative homogeneity of `maxProductOpOn`: `MG^χ_w(c * f, x) = c * MG^χ_w(f, x)` for
`0 ≤ c`. -/
theorem maxProductOpOn_const_mul {χ f : ℝ → ℝ} {a b w x c : ℝ} (hc : 0 ≤ c) :
    maxProductOpOn χ a b w (fun t ↦ c * f t) x = c * maxProductOpOn χ a b w f x := by
  have hfun :
      (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * (c * f (Real.exp ((k : ℝ) / w)))) =
        (fun k : ℤ ↦ c * (χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)))) := by
    ext k
    ring
  rw [maxProductOpOn_def, maxProductOpOn_def, hfun, bigVeeOn_const_mul hc, mul_div_assoc]

/-- Nonnegative homogeneity of `maxProductOp`: `MG^χ_w(c * f, x) = c * MG^χ_w(f, x)` for `0 ≤ c`. -/
theorem maxProductOp_const_mul {χ f : ℝ → ℝ} {w x c : ℝ} (hc : 0 ≤ c) :
    maxProductOp χ w (fun t ↦ c * f t) x = c * maxProductOp χ w f x := by
  have hfun :
      (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * (c * f (Real.exp ((k : ℝ) / w)))) =
        (fun k : ℤ ↦ c * (χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)))) := by
    ext k
    ring
  rw [maxProductOp_def, maxProductOp_def, hfun, bigVee_const_mul hc, mul_div_assoc]

/-- Nonnegative constant reproduction for `maxProductOpOn`. -/
theorem maxProductOpOn_const {χ : ℝ → ℝ} {η a b w x c : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hx : x ∈ Set.Icc a b)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) (hc : 0 ≤ c) :
    maxProductOpOn χ a b w (fun _ ↦ c) x = c := by
  have h := maxProductOpOn_const_mul (χ := χ) (a := a) (b := b) (w := w)
    (f := fun _ ↦ (1 : ℝ)) (x := x) hc
  simpa only [mul_one, maxProductOpOn_one ha hw hx hχ_low hχ_bdd] using h

/-- Nonnegative constant reproduction for `maxProductOp`. -/
theorem maxProductOp_const {χ : ℝ → ℝ} {η : ℝ} (w : ℝ) {x c : ℝ} (hx : 0 < x)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) (hc : 0 ≤ c) :
    maxProductOp χ w (fun _ ↦ c) x = c := by
  have h := maxProductOp_const_mul (χ := χ) (w := w) (f := fun _ ↦ (1 : ℝ)) (x := x) hc
  simpa only [mul_one, maxProductOp_one w hx hχ_low hχ_bdd] using h

/-- Monotonicity of `maxProductOpOn` on `[a, b]` for nonnegative functions satisfying `f ≤ g` on
`(0, ∞)`. -/
theorem maxProductOpOn_mono {χ f g : ℝ → ℝ} {η a b w x : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hx : x ∈ Set.Icc a b)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ)
    (hf_nn : ∀ t > 0, 0 ≤ f t) (hfg : ∀ t > 0, f t ≤ g t) :
    maxProductOpOn χ a b w f x ≤ maxProductOpOn χ a b w g x := by
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hD_pos : 0 < bigVeeOn (repairedIndexSet a b w) (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    kernel_denOn_pos ha hw hx hχ_low hχ_bdd
  let k₀ : ℤ := ⌊w * Real.log x⌋
  have hk₀ : k₀ ∈ repairedIndexSet a b w := floor_mul_log_mem_repairedIndexSet ha hw hx
  have hΛ : (repairedIndexSet a b w).Nonempty := ⟨k₀, hk₀⟩
  have hBg : BddAbove ((fun k : ℤ ↦
      χ (Real.exp (-(k : ℝ)) * x ^ w) * g (Real.exp ((k : ℝ) / w))) '' repairedIndexSet a b w) :=
    bddAbove_image_repairedIndexSet a b w _
  have hχ_k₀ : 0 < χ (Real.exp (-(k₀ : ℝ)) * x ^ w) := kernel_floor_nonneg_mul_pos w hx_pos hχ_low
  have hg_k₀ : 0 ≤ g (Real.exp ((k₀ : ℝ) / w)) :=
    (hf_nn _ (Real.exp_pos _)).trans (hfg _ (Real.exp_pos _))
  have hNg_nn : 0 ≤ bigVeeOn (repairedIndexSet a b w)
      (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * g (Real.exp ((k : ℝ) / w))) :=
    (mul_nonneg hχ_k₀.le hg_k₀).trans (le_bigVeeOn hBg hk₀)
  have hnum :
      bigVeeOn (repairedIndexSet a b w)
          (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) ≤
        bigVeeOn (repairedIndexSet a b w)
          (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * g (Real.exp ((k : ℝ) / w))) := by
    refine bigVeeOn_le hΛ fun k hk ↦ ?_
    by_cases hχk : 0 ≤ χ (Real.exp (-(k : ℝ)) * x ^ w)
    · exact (mul_le_mul_of_nonneg_left (hfg _ (Real.exp_pos _)) hχk).trans (le_bigVeeOn hBg hk)
    · have hle0 : χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_le.1 hχk).le (hf_nn _ (Real.exp_pos _))
      exact hle0.trans hNg_nn
  exact div_le_div_of_nonneg_right hnum hD_pos.le

/-- Subadditivity of `maxProductOpOn` on `[a, b]`. -/
theorem maxProductOpOn_add_le {χ f g : ℝ → ℝ} {η a b w x : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hx : x ∈ Set.Icc a b)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) :
    maxProductOpOn χ a b w (fun t ↦ f t + g t) x ≤
      maxProductOpOn χ a b w f x + maxProductOpOn χ a b w g x := by
  have hD_pos : 0 < bigVeeOn (repairedIndexSet a b w) (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    kernel_denOn_pos ha hw hx hχ_low hχ_bdd
  have hΛ : (repairedIndexSet a b w).Nonempty :=
    ⟨⌊w * Real.log x⌋, floor_mul_log_mem_repairedIndexSet ha hw hx⟩
  have hBf := bddAbove_image_repairedIndexSet a b w
    (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)))
  have hBg := bddAbove_image_repairedIndexSet a b w
    (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * g (Real.exp ((k : ℝ) / w)))
  have hadd :
      (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) *
          (f (Real.exp ((k : ℝ) / w)) + g (Real.exp ((k : ℝ) / w)))) =
        fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)) +
          χ (Real.exp (-(k : ℝ)) * x ^ w) * g (Real.exp ((k : ℝ) / w)) := by
    ext k
    ring
  rw [maxProductOpOn_def, maxProductOpOn_def, maxProductOpOn_def, hadd, ← add_div]
  exact div_le_div_of_nonneg_right (bigVeeOn_add_le hΛ hBf hBg) hD_pos.le

/-- Difference bound `|MG^χ_w(f, x) - MG^χ_w(g, x)| ≤ MG^χ_w(|f - g|, x)` for `maxProductOpOn`
on `[a, b]`. -/
theorem abs_sub_maxProductOpOn_le {χ f g : ℝ → ℝ} {η a b w x : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hx : x ∈ Set.Icc a b)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ)
    (hf_nn : ∀ t > 0, 0 ≤ f t) (hg_nn : ∀ t > 0, 0 ≤ g t) :
    |maxProductOpOn χ a b w f x - maxProductOpOn χ a b w g x| ≤
      maxProductOpOn χ a b w (fun t ↦ |f t - g t|) x := by
  have h1 : maxProductOpOn χ a b w f x ≤
      maxProductOpOn χ a b w (fun t ↦ |f t - g t|) x + maxProductOpOn χ a b w g x := by
    have hm := maxProductOpOn_mono ha hw hx hχ_low hχ_bdd hf_nn (f := f)
      (g := fun t ↦ |f t - g t| + g t) fun t _ ↦ by linarith [le_abs_self (f t - g t)]
    exact hm.trans (maxProductOpOn_add_le ha hw hx hχ_low hχ_bdd)
  have h2 : maxProductOpOn χ a b w g x ≤
      maxProductOpOn χ a b w (fun t ↦ |f t - g t|) x + maxProductOpOn χ a b w f x := by
    have hm := maxProductOpOn_mono ha hw hx hχ_low hχ_bdd hg_nn (f := g)
      (g := fun t ↦ |f t - g t| + f t) fun t _ ↦ by linarith [neg_le_abs (f t - g t)]
    exact hm.trans (maxProductOpOn_add_le ha hw hx hχ_low hχ_bdd)
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 h1, sub_le_iff_le_add.2 h2⟩

/-- Monotonicity of `maxProductOp` on `(0, ∞)` for nonnegative functions satisfying `f ≤ g` on
`(0, ∞)`. -/
theorem maxProductOp_mono {χ f g : ℝ → ℝ} {η w x : ℝ}
    (hw : 0 < w) (hx : 0 < x)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ)
    (hχ_m2 : KernelMomentFinite χ 2) (hg : IsWeightedBounded g)
    (hf_nn : ∀ t > 0, 0 ≤ f t) (hfg : ∀ t > 0, f t ≤ g t) :
    maxProductOp χ w f x ≤ maxProductOp χ w g x := by
  have hD_pos : 0 < bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    kernel_den_pos w hx hχ_low hχ_bdd
  have hBg : BddAbove (Set.range fun k : ℤ ↦
      χ (Real.exp (-(k : ℝ)) * x ^ w) * g (Real.exp ((k : ℝ) / w))) :=
    bddAbove_maxProductOp_num hχ_bdd hχ_m2 hg hw hx
  let k₀ : ℤ := ⌊w * Real.log x⌋
  have hχ_k₀ : 0 < χ (Real.exp (-(k₀ : ℝ)) * x ^ w) := kernel_floor_nonneg_mul_pos w hx hχ_low
  have hg_k₀ : 0 ≤ g (Real.exp ((k₀ : ℝ) / w)) :=
    (hf_nn _ (Real.exp_pos _)).trans (hfg _ (Real.exp_pos _))
  have hNg_nn : 0 ≤ bigVee (fun k : ℤ ↦
      χ (Real.exp (-(k : ℝ)) * x ^ w) * g (Real.exp ((k : ℝ) / w))) :=
    (mul_nonneg hχ_k₀.le hg_k₀).trans (le_bigVee hBg k₀)
  have hnum :
      bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) ≤
        bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * g (Real.exp ((k : ℝ) / w))) := by
    refine bigVee_le fun k ↦ ?_
    by_cases hχk : 0 ≤ χ (Real.exp (-(k : ℝ)) * x ^ w)
    · exact (mul_le_mul_of_nonneg_left (hfg _ (Real.exp_pos _)) hχk).trans (le_bigVee hBg k)
    · have hle0 : χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_le.1 hχk).le (hf_nn _ (Real.exp_pos _))
      exact hle0.trans hNg_nn
  exact div_le_div_of_nonneg_right hnum hD_pos.le

/-- Subadditivity of `maxProductOp` on `(0, ∞)` for `IsWeightedBounded` functions. -/
theorem maxProductOp_add_le {χ f g : ℝ → ℝ} {η w x : ℝ}
    (hw : 0 < w) (hx : 0 < x)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ)
    (hχ_m2 : KernelMomentFinite χ 2) (hf : IsWeightedBounded f) (hg : IsWeightedBounded g) :
    maxProductOp χ w (fun t ↦ f t + g t) x ≤
      maxProductOp χ w f x + maxProductOp χ w g x := by
  have hD_pos : 0 < bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    kernel_den_pos w hx hχ_low hχ_bdd
  have hBf := bddAbove_maxProductOp_num hχ_bdd hχ_m2 hf hw hx
  have hBg := bddAbove_maxProductOp_num hχ_bdd hχ_m2 hg hw hx
  have hadd :
      (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) *
          (f (Real.exp ((k : ℝ) / w)) + g (Real.exp ((k : ℝ) / w)))) =
        fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)) +
          χ (Real.exp (-(k : ℝ)) * x ^ w) * g (Real.exp ((k : ℝ) / w)) := by
    ext k
    ring
  rw [maxProductOp_def, maxProductOp_def, maxProductOp_def, hadd, ← add_div]
  exact div_le_div_of_nonneg_right (bigVee_add_le hBf hBg) hD_pos.le

/-- Difference bound `|MG^χ_w(f, x) - MG^χ_w(g, x)| ≤ MG^χ_w(|f - g|, x)` for `maxProductOp` on
`(0, ∞)`. -/
theorem abs_sub_maxProductOp_le {χ f g : ℝ → ℝ} {η w x : ℝ}
    (hw : 0 < w) (hx : 0 < x)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ)
    (hχ_m2 : KernelMomentFinite χ 2) (hf : IsWeightedBounded f) (hg : IsWeightedBounded g)
    (hf_nn : ∀ t > 0, 0 ≤ f t) (hg_nn : ∀ t > 0, 0 ≤ g t) :
    |maxProductOp χ w f x - maxProductOp χ w g x| ≤
      maxProductOp χ w (fun t ↦ |f t - g t|) x := by
  have habs : IsWeightedBounded (fun t ↦ |f t - g t|) := (hf.sub hg).abs
  have h1 : maxProductOp χ w f x ≤
      maxProductOp χ w (fun t ↦ |f t - g t|) x + maxProductOp χ w g x := by
    have hm := maxProductOp_mono hw hx hχ_low hχ_bdd hχ_m2 (habs.add hg) hf_nn (f := f)
      (g := fun t ↦ |f t - g t| + g t) fun t _ ↦ by linarith [le_abs_self (f t - g t)]
    exact hm.trans (maxProductOp_add_le hw hx hχ_low hχ_bdd hχ_m2 habs hg)
  have h2 : maxProductOp χ w g x ≤
      maxProductOp χ w (fun t ↦ |f t - g t|) x + maxProductOp χ w f x := by
    have hm := maxProductOp_mono hw hx hχ_low hχ_bdd hχ_m2 (habs.add hf) hg_nn (f := g)
      (g := fun t ↦ |f t - g t| + f t) fun t _ ↦ by linarith [neg_le_abs (f t - g t)]
    exact hm.trans (maxProductOp_add_le hw hx hχ_low hχ_bdd hχ_m2 habs hf)
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 h1, sub_le_iff_le_add.2 h2⟩

/-! ### Growth bound for `psiWeight` and weighted operator norm -/

/-- Upper bound for `|maxProductOp χ w psiWeight x|` in terms of discrete absolute moments of `χ`
up to order `2`. -/
theorem abs_maxProductOp_psiWeight_le {χ : ℝ → ℝ} {η w x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hw : 0 < w) (hx : 0 < x) :
    |maxProductOp χ w psiWeight x| ≤
      (psiWeight x / η) *
        (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
          (1 / w ^ 2) * discreteAbsMoment χ 2) := by
  have hηD : η ≤ bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    le_bigVee_of_kernelLowerBound w hx hχ_low hχ_bdd
  have hD_pos : 0 < bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    hχ_low.1.trans_le hηD
  have hB : BddAbove (Set.range fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * x ^ w) * psiWeight (Real.exp ((k : ℝ) / w))|) :=
    bddAbove_maxProductOp_abs_num hχ_bdd hχ_m2 isWeightedLogUC_psiWeight.isWeightedBounded hw hx
  have hnum_abs :
      |bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * psiWeight (Real.exp ((k : ℝ) / w)))| ≤
        psiWeight x *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2) := by
    refine (abs_bigVee_le hB).trans ?_
    have heq :
        (fun k : ℤ ↦ |χ (Real.exp (-(k : ℝ)) * x ^ w) * psiWeight (Real.exp ((k : ℝ) / w))|) =
          fun k : ℤ ↦
            |χ (Real.exp (-(k : ℝ)) * x ^ w)| * psiWeight (Real.exp ((k : ℝ) / w)) := by
      ext k
      rw [abs_mul, abs_of_pos (psiWeight_pos _)]
    rw [heq]
    exact bigVee_abs_kernel_mul_psiWeight_le hχ_bdd hχ_m2 hw hx
  rw [maxProductOp_def, abs_div, abs_of_pos hD_pos]
  calc
    |bigVee (fun k : ℤ ↦
        χ (Real.exp (-(k : ℝ)) * x ^ w) * psiWeight (Real.exp ((k : ℝ) / w)))| /
        bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w))
      ≤ |bigVee (fun k : ℤ ↦
          χ (Real.exp (-(k : ℝ)) * x ^ w) * psiWeight (Real.exp ((k : ℝ) / w)))| / η :=
        div_le_div_of_nonneg_left (abs_nonneg _) hχ_low.1 hηD
    _ ≤ (psiWeight x *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2)) / η :=
        div_le_div_of_nonneg_right hnum_abs hχ_low.1.le
    _ = (psiWeight x / η) *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2) := by ring

/-- Nonnegative form of `abs_maxProductOp_psiWeight_le`. -/
theorem maxProductOp_psiWeight_le {χ : ℝ → ℝ} {η w x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hw : 0 < w) (hx : 0 < x) :
    maxProductOp χ w psiWeight x ≤
      (psiWeight x / η) *
        (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
          (1 / w ^ 2) * discreteAbsMoment χ 2) :=
  (le_abs_self _).trans (abs_maxProductOp_psiWeight_le hχ_bdd hχ_m2 hχ_low hw hx)

/-- Pointwise bound on `|maxProductOp χ w f x|` for `IsWeightedBounded f`. -/
theorem abs_maxProductOp_le_of_isWeightedBounded {χ f : ℝ → ℝ} {η w x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedBounded f) (hw : 0 < w) (hx : 0 < x) :
    |maxProductOp χ w f x| ≤
      (weightedNorm f * psiWeight x / η) *
        (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
          (1 / w ^ 2) * discreteAbsMoment χ 2) := by
  have hηD : η ≤ bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    le_bigVee_of_kernelLowerBound w hx hχ_low hχ_bdd
  have hD_pos : 0 < bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    hχ_low.1.trans_le hηD
  have hB : BddAbove (Set.range fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))|) :=
    bddAbove_maxProductOp_abs_num hχ_bdd hχ_m2 hf hw hx
  have hnum_abs :
      |bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)))| ≤
        weightedNorm f * psiWeight x *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2) := by
    refine (abs_bigVee_le hB).trans (bigVee_le fun k ↦ ?_)
    rw [abs_mul]
    have hf_k :
        |f (Real.exp ((k : ℝ) / w))| ≤ psiWeight (Real.exp ((k : ℝ) / w)) * weightedNorm f :=
      hf.abs_le_psiWeight_mul_weightedNorm (Real.exp_pos _)
    have hterm := abs_kernel_mul_psiWeight_term_le hχ_bdd hχ_m2 hw hx k
    calc
      |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |f (Real.exp ((k : ℝ) / w))|
        ≤ |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
            (psiWeight (Real.exp ((k : ℝ) / w)) * weightedNorm f) :=
          mul_le_mul_of_nonneg_left hf_k (abs_nonneg _)
      _ = weightedNorm f *
            (|χ (Real.exp (-(k : ℝ)) * x ^ w)| * psiWeight (Real.exp ((k : ℝ) / w))) := by ring
      _ ≤ weightedNorm f * (psiWeight x *
            (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
              (1 / w ^ 2) * discreteAbsMoment χ 2)) :=
          mul_le_mul_of_nonneg_left hterm (weightedNorm_nonneg f)
      _ = weightedNorm f * psiWeight x *
            (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
              (1 / w ^ 2) * discreteAbsMoment χ 2) := by ring
  rw [maxProductOp_def, abs_div, abs_of_pos hD_pos]
  calc
    |bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)))| /
        bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w))
      ≤ |bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w)))| /
          η :=
        div_le_div_of_nonneg_left (abs_nonneg _) hχ_low.1 hηD
    _ ≤ (weightedNorm f * psiWeight x *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2)) / η :=
        div_le_div_of_nonneg_right hnum_abs hχ_low.1.le
    _ = (weightedNorm f * psiWeight x / η) *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2) := by ring

/-- `maxProductOp χ w` maps `IsWeightedBounded` to `IsWeightedBounded`. -/
theorem maxProductOp_isWeightedBounded {χ f : ℝ → ℝ} {η w : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedBounded f) (hw : 0 < w) :
    IsWeightedBounded (maxProductOp χ w f) := by
  let C : ℝ :=
    (weightedNorm f / η) *
      (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
        (1 / w ^ 2) * discreteAbsMoment χ 2)
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    have h0 := discreteAbsMoment_nonneg χ 0
    have h1 := discreteAbsMoment_nonneg χ 1
    have h2 := discreteAbsMoment_nonneg χ 2
    exact mul_nonneg (div_nonneg (weightedNorm_nonneg f) hχ_low.1.le) (by positivity)
  refine ⟨C + 1, by linarith, fun x hx ↦ ?_⟩
  have hpt := abs_maxProductOp_le_of_isWeightedBounded hχ_bdd hχ_m2 hχ_low hf hw hx
  have hω := mul_le_mul_of_nonneg_left hpt (omegaBar_pos x).le
  have hsimp :
      omegaBar x * ((weightedNorm f * psiWeight x / η) *
        (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
          (1 / w ^ 2) * discreteAbsMoment χ 2)) = C := by
    dsimp only [C]
    calc
      omegaBar x * ((weightedNorm f * psiWeight x / η) *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2))
        = (omegaBar x * psiWeight x) * ((weightedNorm f / η) *
            (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
              (1 / w ^ 2) * discreteAbsMoment χ 2)) := by ring
      _ = C := by rw [omegaBar_mul_psiWeight, one_mul]
  rw [hsimp] at hω
  exact hω.trans (le_add_of_nonneg_right zero_le_one)

/-- Sharp `1 / η` weighted norm bound for `maxProductOp χ w f`. -/
theorem weightedNorm_maxProductOp_le {χ f : ℝ → ℝ} {η w : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedBounded f) (hw : 0 < w) :
    weightedNorm (maxProductOp χ w f) ≤
      (1 / η) *
        (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
          (1 / w ^ 2) * discreteAbsMoment χ 2) *
        weightedNorm f := by
  refine weightedNorm_le fun x hx ↦ ?_
  have hpt := abs_maxProductOp_le_of_isWeightedBounded hχ_bdd hχ_m2 hχ_low hf hw hx
  have hω := mul_le_mul_of_nonneg_left hpt (omegaBar_pos x).le
  refine hω.trans_eq ?_
  calc
    omegaBar x * ((weightedNorm f * psiWeight x / η) *
        (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
          (1 / w ^ 2) * discreteAbsMoment χ 2))
      = (omegaBar x * psiWeight x) * ((1 / η) *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2) *
          weightedNorm f) := by ring
    _ = (1 / η) *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2) *
          weightedNorm f := by rw [omegaBar_mul_psiWeight, one_mul]

/-- Unit-ball weighted norm bound for `maxProductOp χ w f` when `weightedNorm f ≤ 1`. -/
theorem weightedNorm_maxProductOp_le_of_weightedNorm_le_one {χ f : ℝ → ℝ} {η w : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedBounded f) (hf_norm : weightedNorm f ≤ 1)
    (hw : 0 < w) :
    weightedNorm (maxProductOp χ w f) ≤
      (1 / η) *
        (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
          (1 / w ^ 2) * discreteAbsMoment χ 2) := by
  have h0 := discreteAbsMoment_nonneg χ 0
  have h1 := discreteAbsMoment_nonneg χ 1
  have h2 := discreteAbsMoment_nonneg χ 2
  have hfac : 0 ≤ (1 / η) *
      (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
        (1 / w ^ 2) * discreteAbsMoment χ 2) := by
    exact mul_nonneg (one_div_nonneg.2 hχ_low.1.le) (by positivity)
  calc
    weightedNorm (maxProductOp χ w f)
      ≤ (1 / η) *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2) *
          weightedNorm f :=
        weightedNorm_maxProductOp_le hχ_bdd hχ_m2 hχ_low hf hw
    _ ≤ (1 / η) *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2) * 1 :=
        mul_le_mul_of_nonneg_left hf_norm hfac
    _ = (1 / η) *
          (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
            (1 / w ^ 2) * discreteAbsMoment χ 2) := mul_one _

/-- Operator norm bound for `maxProductOp χ w` over
`{f | IsWeightedBounded f ∧ weightedNorm f ≤ 1}`. -/
theorem sSup_weightedNorm_maxProductOp_le {χ : ℝ → ℝ} {η w : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hw : 0 < w) :
    sSup ((fun f ↦ weightedNorm (maxProductOp χ w f)) ''
        {f : ℝ → ℝ | IsWeightedBounded f ∧ weightedNorm f ≤ 1}) ≤
      (1 / η) *
        (discreteAbsMoment χ 0 + (2 / w) * discreteAbsMoment χ 1 +
          (1 / w ^ 2) * discreteAbsMoment χ 2) := by
  refine csSup_le ?_ ?_
  · refine ⟨_, 0, ⟨IsWeightedBounded.zero, by simp⟩, rfl⟩
  · rintro _ ⟨f, ⟨hf, hf_norm⟩, rfl⟩
    exact weightedNorm_maxProductOp_le_of_weightedNorm_le_one hχ_bdd hχ_m2 hχ_low hf hf_norm hw

/-! ### Pointwise and uniform weighted convergence -/

private lemma abs_sub_le_of_weighted_loc {f : ℝ → ℝ}
    (hf : IsWeightedBounded f) {x y : ℝ} (hy : 0 < y) :
    |f y - f x| ≤
      weightedNorm f *
          (|Real.log y - Real.log x| ^ 2 + 2 * |Real.log x| * |Real.log y - Real.log x|) +
        psiWeight x * |omegaBar y * f y - omegaBar x * f x| := by
  have h1 : psiWeight y * (omegaBar y * f y) = f y := by
    rw [← mul_assoc, psiWeight_mul_omegaBar, one_mul]
  have h2 : psiWeight x * (omegaBar x * f x) = f x := by
    rw [← mul_assoc, psiWeight_mul_omegaBar, one_mul]
  have hdecomp : f y - f x =
      (omegaBar y * f y) * (psiWeight y - psiWeight x) +
        psiWeight x * (omegaBar y * f y - omegaBar x * f x) := by
    linarith
  have hψ_diff : psiWeight y - psiWeight x =
      (Real.log y - Real.log x) ^ 2 + 2 * Real.log x * (Real.log y - Real.log x) := by
    rw [psiWeight_def, psiWeight_def]
    ring
  have hψ_abs : |psiWeight y - psiWeight x| ≤
      |Real.log y - Real.log x| ^ 2 + 2 * |Real.log x| * |Real.log y - Real.log x| := by
    rw [hψ_diff]
    calc
      |(Real.log y - Real.log x) ^ 2 + 2 * Real.log x * (Real.log y - Real.log x)|
        ≤ |(Real.log y - Real.log x) ^ 2| + |2 * Real.log x * (Real.log y - Real.log x)| :=
          abs_add_le _ _
      _ = |Real.log y - Real.log x| ^ 2 + 2 * |Real.log x| * |Real.log y - Real.log x| := by
          rw [abs_sq, ← sq_abs (Real.log y - Real.log x), abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hwf : |omegaBar y * f y| ≤ weightedNorm f := by
    rw [abs_mul, abs_of_pos (omegaBar_pos y)]
    exact hf.omegaBar_mul_abs_le_weightedNorm hy
  calc
    |f y - f x|
      = |(omegaBar y * f y) * (psiWeight y - psiWeight x) +
          psiWeight x * (omegaBar y * f y - omegaBar x * f x)| := by rw [hdecomp]
    _ ≤ |(omegaBar y * f y) * (psiWeight y - psiWeight x)| +
          |psiWeight x * (omegaBar y * f y - omegaBar x * f x)| := abs_add_le _ _
    _ = |omegaBar y * f y| * |psiWeight y - psiWeight x| +
          psiWeight x * |omegaBar y * f y - omegaBar x * f x| := by
          rw [abs_mul (omegaBar y * f y), abs_mul (psiWeight x), abs_of_pos (psiWeight_pos x)]
    _ ≤ weightedNorm f *
          (|Real.log y - Real.log x| ^ 2 + 2 * |Real.log x| * |Real.log y - Real.log x|) +
          psiWeight x * |omegaBar y * f y - omegaBar x * f x| :=
        add_le_add
          (mul_le_mul hwf hψ_abs (abs_nonneg _) (weightedNorm_nonneg f))
          le_rfl

private lemma abs_maxProductOp_sub_le_bigVee {χ f : ℝ → ℝ} {η w x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedBounded f) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hw : 0 < w) (hx : 0 < x) :
    |maxProductOp χ w f x - f x| ≤
      bigVee (fun k : ℤ ↦
        |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |f (Real.exp ((k : ℝ) / w)) - f x|) / η := by
  have hηD : η ≤ bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    le_bigVee_of_kernelLowerBound w hx hχ_low hχ_bdd
  have hD_pos : 0 < bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    hχ_low.1.trans_le hηD
  let D : ℝ := bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w))
  have hfx_eq :
      f x = bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f x) / D := by
    rw [bigVee_mul_const (hf_nn x hx)]
    exact (mul_div_cancel_left₀ (f x) hD_pos.ne').symm
  have hB1 : BddAbove (Set.range fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))|) :=
    bddAbove_maxProductOp_abs_num hχ_bdd hχ_m2 hf hw hx
  have hB2 : BddAbove (Set.range fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * x ^ w) * f x|) := by
    rcases hχ_bdd with ⟨M, hM⟩
    refine ⟨max M 0 * |f x|, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((hM _ (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx w))).trans (le_max_left _ _))
      (abs_nonneg _)
  have hsub :
      maxProductOp χ w f x - f x =
        (bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) -
          bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f x)) / D := by
    rw [maxProductOp_def]
    conv_lhs =>
      rhs
      rw [hfx_eq]
    rw [sub_div]
  rw [hsub, abs_div, abs_of_pos hD_pos]
  have hV :
      |bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f (Real.exp ((k : ℝ) / w))) -
          bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w) * f x)| ≤
        bigVee (fun k : ℤ ↦
          |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |f (Real.exp ((k : ℝ) / w)) - f x|) := by
    have h := abs_bigVee_sub_bigVee_le hB1 hB2
    refine h.trans_eq ?_
    congr 1
    ext k
    rw [← mul_sub, abs_mul]
  exact (div_le_div_of_nonneg_right hV hD_pos.le).trans
    (div_le_div_of_nonneg_left (bigVee_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      hχ_low.1 hηD)

/-- Quantitative pointwise approximation error bound for `maxProductOp χ w f x`. -/
theorem abs_maxProductOp_sub_le {χ f : ℝ → ℝ} {η w x δ ε : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedBounded f) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hw : 0 < w) (hx : 0 < x) (hδ : 0 < δ)
    (hloc : ∀ y > 0, |Real.log y - Real.log x| ≤ δ → |omegaBar y * f y - omegaBar x * f x| ≤ ε) :
    |maxProductOp χ w f x - f x| ≤
      (1 / η) *
        (weightedNorm f *
            (discreteAbsMoment χ 2 / w ^ 2 +
              (2 * |Real.log x| / w) * discreteAbsMoment χ 1) +
          psiWeight x *
            (ε * discreteAbsMoment χ 0 +
              2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2))) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hloc x hx (by simp [hδ.le]))
  have hdiff := abs_maxProductOp_sub_le_bigVee hχ_bdd hχ_m2 hχ_low hf hf_nn hw hx
  have hu : 0 < x ^ w := Real.rpow_pos_of_pos hx w
  have hlog_u : Real.log (x ^ w) = w * Real.log x := Real.log_rpow hx w
  have hχ_m0 : KernelMomentFinite χ 0 := hχ_bdd.kernelMomentFinite_zero
  have hχ_m1 : KernelMomentFinite χ 1 :=
    kernelMomentFinite_of_le hχ_bdd hχ_m2 zero_le_one (by norm_num)
  have hk_bound : ∀ k : ℤ,
      |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |f (Real.exp ((k : ℝ) / w)) - f x| ≤
        weightedNorm f *
            (discreteAbsMoment χ 2 / w ^ 2 +
              (2 * |Real.log x| / w) * discreteAbsMoment χ 1) +
          psiWeight x *
            (ε * discreteAbsMoment χ 0 +
              2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2)) := by
    intro k
    let y : ℝ := Real.exp ((k : ℝ) / w)
    have hy : 0 < y := Real.exp_pos _
    let d : ℝ := (k : ℝ) - Real.log (x ^ w)
    have hlog_yx : Real.log y - Real.log x = d / w := by
      dsimp only [y, d]
      rw [Real.log_exp, hlog_u]
      field_simp [hw.ne']
    have habs_yx : |Real.log y - Real.log x| = |d| / w := by
      rw [hlog_yx, abs_div, abs_of_pos hw]
    have hsplit_f := abs_sub_le_of_weighted_loc hf (x := x) hy
    have hpiece1 :
        |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
            (weightedNorm f * (|Real.log y - Real.log x| ^ 2 +
              2 * |Real.log x| * |Real.log y - Real.log x|)) ≤
          weightedNorm f *
            (discreteAbsMoment χ 2 / w ^ 2 +
              (2 * |Real.log x| / w) * discreteAbsMoment χ 1) := by
      have ht1 : |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |d| ≤ discreteAbsMoment χ 1 := by
        simpa [d, Real.rpow_one] using hχ_m1.term_le_discreteAbsMoment hu k
      have ht2 : |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |d| ^ 2 ≤ discreteAbsMoment χ 2 := by
        simpa [d, Real.rpow_two] using hχ_m2.term_le_discreteAbsMoment hu k
      calc
        |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
            (weightedNorm f * (|Real.log y - Real.log x| ^ 2 +
              2 * |Real.log x| * |Real.log y - Real.log x|))
          = weightedNorm f *
              ((|χ (Real.exp (-(k : ℝ)) * x ^ w)| * |d| ^ 2) / w ^ 2 +
                (2 * |Real.log x| / w) * (|χ (Real.exp (-(k : ℝ)) * x ^ w)| * |d|)) := by
              rw [habs_yx, div_pow]
              ring
        _ ≤ weightedNorm f *
              (discreteAbsMoment χ 2 / w ^ 2 +
                (2 * |Real.log x| / w) * discreteAbsMoment χ 1) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (weightedNorm_nonneg f)
              · exact div_le_div_of_nonneg_right ht2 (sq_nonneg w)
              · exact mul_le_mul_of_nonneg_left ht1 (by positivity)
    have hpiece2_inner :
        |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |omegaBar y * f y - omegaBar x * f x| ≤
          ε * discreteAbsMoment χ 0 +
            2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2) := by
      have h0nn : 0 ≤ ε * discreteAbsMoment χ 0 :=
        mul_nonneg hε (discreteAbsMoment_nonneg χ 0)
      have h2nn : 0 ≤ 2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (weightedNorm_nonneg f))
          (div_nonneg (discreteAbsMoment_nonneg χ 2) (sq_nonneg (δ * w)))
      by_cases hdw : |d| ≤ δ * w
      · have hlog_le : |Real.log y - Real.log x| ≤ δ := by
          rw [habs_yx, div_le_iff₀ hw]
          exact hdw
        have ht0 : |χ (Real.exp (-(k : ℝ)) * x ^ w)| ≤ discreteAbsMoment χ 0 := by
          simpa [Real.rpow_zero] using hχ_m0.term_le_discreteAbsMoment hu k
        have hloc_y := hloc y hy hlog_le
        calc
          |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |omegaBar y * f y - omegaBar x * f x|
            ≤ |χ (Real.exp (-(k : ℝ)) * x ^ w)| * ε :=
              mul_le_mul_of_nonneg_left hloc_y (abs_nonneg _)
          _ ≤ ε * discreteAbsMoment χ 0 := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left ht0 hε
          _ ≤ ε * discreteAbsMoment χ 0 +
                2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2) :=
              le_add_of_nonneg_right h2nn
      · have hdw_lt : δ * w < |d| := not_le.1 hdw
        have hdw_pos : 0 < δ * w := mul_pos hδ hw
        have hpow_le : (δ * w) ^ 2 ≤ |d| ^ 2 := sq_le_sq.2 (by
          rw [abs_of_pos hdw_pos, abs_abs]
          exact hdw_lt.le)
        have htail : |χ (Real.exp (-(k : ℝ)) * x ^ w)| ≤
            discreteAbsMoment χ 2 / (δ * w) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hdw_pos)]
          have ht2 : |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |d| ^ 2 ≤ discreteAbsMoment χ 2 := by
            simpa [d, Real.rpow_two] using hχ_m2.term_le_discreteAbsMoment hu k
          exact (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)).trans ht2
        have hdiff_wf : |omegaBar y * f y - omegaBar x * f x| ≤ 2 * weightedNorm f := by
          have hy_b : |omegaBar y * f y| ≤ weightedNorm f := by
            rw [abs_mul, abs_of_pos (omegaBar_pos y)]
            exact hf.omegaBar_mul_abs_le_weightedNorm hy
          have hx_b : |omegaBar x * f x| ≤ weightedNorm f := by
            rw [abs_mul, abs_of_pos (omegaBar_pos x)]
            exact hf.omegaBar_mul_abs_le_weightedNorm hx
          linarith [abs_sub (omegaBar y * f y) (omegaBar x * f x)]
        calc
          |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |omegaBar y * f y - omegaBar x * f x|
            ≤ |χ (Real.exp (-(k : ℝ)) * x ^ w)| * (2 * weightedNorm f) :=
              mul_le_mul_of_nonneg_left hdiff_wf (abs_nonneg _)
          _ ≤ (discreteAbsMoment χ 2 / (δ * w) ^ 2) * (2 * weightedNorm f) :=
              mul_le_mul_of_nonneg_right htail (by positivity [weightedNorm_nonneg f])
          _ = 2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2) := by ring
          _ ≤ ε * discreteAbsMoment χ 0 +
                2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2) :=
              le_add_of_nonneg_left h0nn
    have hpiece2 :
        |χ (Real.exp (-(k : ℝ)) * x ^ w)| * (psiWeight x * |omegaBar y * f y - omegaBar x * f x|) ≤
          psiWeight x *
            (ε * discreteAbsMoment χ 0 +
              2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2)) := by
      calc
        |χ (Real.exp (-(k : ℝ)) * x ^ w)| * (psiWeight x * |omegaBar y * f y - omegaBar x * f x|)
          = psiWeight x *
              (|χ (Real.exp (-(k : ℝ)) * x ^ w)| * |omegaBar y * f y - omegaBar x * f x|) := by
              ring
        _ ≤ psiWeight x *
              (ε * discreteAbsMoment χ 0 +
                2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2)) :=
            mul_le_mul_of_nonneg_left hpiece2_inner (psiWeight_pos x).le
    calc
      |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |f y - f x|
        ≤ |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
            (weightedNorm f * (|Real.log y - Real.log x| ^ 2 +
              2 * |Real.log x| * |Real.log y - Real.log x|) +
              psiWeight x * |omegaBar y * f y - omegaBar x * f x|) :=
          mul_le_mul_of_nonneg_left hsplit_f (abs_nonneg _)
      _ = |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
              (weightedNorm f * (|Real.log y - Real.log x| ^ 2 +
                2 * |Real.log x| * |Real.log y - Real.log x|)) +
            |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
              (psiWeight x * |omegaBar y * f y - omegaBar x * f x|) := by ring
      _ ≤ weightedNorm f *
              (discreteAbsMoment χ 2 / w ^ 2 +
                (2 * |Real.log x| / w) * discreteAbsMoment χ 1) +
            psiWeight x *
              (ε * discreteAbsMoment χ 0 +
                2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2)) :=
          add_le_add hpiece1 hpiece2
  calc
    |maxProductOp χ w f x - f x|
      ≤ bigVee (fun k : ℤ ↦
          |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |f (Real.exp ((k : ℝ) / w)) - f x|) / η := hdiff
    _ ≤ (weightedNorm f *
            (discreteAbsMoment χ 2 / w ^ 2 +
              (2 * |Real.log x| / w) * discreteAbsMoment χ 1) +
          psiWeight x *
            (ε * discreteAbsMoment χ 0 +
              2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2))) / η :=
        div_le_div_of_nonneg_right (bigVee_le hk_bound) hχ_low.1.le
    _ = (1 / η) *
          (weightedNorm f *
              (discreteAbsMoment χ 2 / w ^ 2 +
                (2 * |Real.log x| / w) * discreteAbsMoment χ 1) +
            psiWeight x *
              (ε * discreteAbsMoment χ 0 +
                2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2))) := by ring

private lemma quad_rate_lt {A B ε' w : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hε' : 0 < ε')
    (hwW : max 1 (4 * (A + B) / ε' + 1) ≤ w) :
    A / w ^ 2 + B / w < ε' / 2 := by
  have hw1 : 1 ≤ w := (le_max_left _ _).trans hwW
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos hw1
  have hw_big : 4 * (A + B) / ε' + 1 ≤ w := (le_max_right _ _).trans hwW
  have hw_gt : 4 * (A + B) / ε' < w := by linarith
  have hw2 : 1 / w ^ 2 ≤ 1 / w := one_div_le_one_div_of_le hw_pos (by nlinarith)
  calc
    A / w ^ 2 + B / w = A * (1 / w ^ 2) + B / w := by rw [div_eq_mul_one_div]
    _ ≤ A * (1 / w) + B / w := add_le_add (mul_le_mul_of_nonneg_left hw2 hA) le_rfl
    _ = (A + B) / w := by ring
    _ < ε' / 2 := by
        rw [div_lt_iff₀ hw_pos]
        have h1 : 4 * (A + B) < w * ε' := (div_lt_iff₀ hε').1 hw_gt
        linarith

private lemma omegaBar_mul_abs_maxProductOp_sub_le {χ f : ℝ → ℝ} {η w x δ ε : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedBounded f) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hw : 0 < w) (hx : 0 < x) (hδ : 0 < δ)
    (hloc : ∀ y > 0, |Real.log y - Real.log x| ≤ δ → |omegaBar y * f y - omegaBar x * f x| ≤ ε) :
    omegaBar x * |maxProductOp χ w f x - f x| ≤
      (1 / η) *
          (weightedNorm f * discreteAbsMoment χ 2 +
            2 * weightedNorm f * (discreteAbsMoment χ 2 / δ ^ 2)) / w ^ 2 +
        ((1 / η) * (weightedNorm f * discreteAbsMoment χ 1)) / w +
        (1 / η) * (ε * discreteAbsMoment χ 0) := by
  have hm1 := discreteAbsMoment_nonneg χ 1
  have hm2 := discreteAbsMoment_nonneg χ 2
  have hpt := abs_maxProductOp_sub_le hχ_bdd hχ_m2 hχ_low hf hf_nn hw hx hδ hloc
  have hω := mul_le_mul_of_nonneg_left hpt (omegaBar_pos x).le
  have h1 : omegaBar x * discreteAbsMoment χ 2 ≤ discreteAbsMoment χ 2 :=
    mul_le_of_le_one_left hm2 (omegaBar_le_one x)
  have h2 : omegaBar x * (2 * |Real.log x|) * discreteAbsMoment χ 1 ≤ discreteAbsMoment χ 1 := by
    have h2x : 2 * |Real.log x| * omegaBar x ≤ 1 := two_mul_abs_log_mul_omegaBar_le_one x
    rw [mul_comm (omegaBar x) (2 * |Real.log x|)]
    exact mul_le_of_le_one_left hm1 h2x
  have hωψ : omegaBar x * psiWeight x = 1 := omegaBar_mul_psiWeight x
  refine hω.trans ?_
  calc
    omegaBar x *
        ((1 / η) *
          (weightedNorm f *
              (discreteAbsMoment χ 2 / w ^ 2 +
                (2 * |Real.log x| / w) * discreteAbsMoment χ 1) +
            psiWeight x *
              (ε * discreteAbsMoment χ 0 +
                2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2))))
      = (1 / η) * (weightedNorm f *
            ((omegaBar x * discreteAbsMoment χ 2) / w ^ 2 +
              (omegaBar x * (2 * |Real.log x|) * discreteAbsMoment χ 1) / w) +
          (omegaBar x * psiWeight x) *
            (ε * discreteAbsMoment χ 0 +
              2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2))) := by ring
    _ ≤ (1 / η) * (weightedNorm f *
            (discreteAbsMoment χ 2 / w ^ 2 + discreteAbsMoment χ 1 / w) +
          1 * (ε * discreteAbsMoment χ 0 +
            2 * weightedNorm f * (discreteAbsMoment χ 2 / (δ * w) ^ 2))) := by
        rw [hωψ]
        refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.2 hχ_low.1.le)
        refine add_le_add ?_ le_rfl
        refine mul_le_mul_of_nonneg_left ?_ (weightedNorm_nonneg f)
        exact add_le_add (div_le_div_of_nonneg_right h1 (sq_nonneg w))
          (div_le_div_of_nonneg_right h2 hw.le)
    _ = (1 / η) *
          (weightedNorm f * discreteAbsMoment χ 2 +
            2 * weightedNorm f * (discreteAbsMoment χ 2 / δ ^ 2)) / w ^ 2 +
        ((1 / η) * (weightedNorm f * discreteAbsMoment χ 1)) / w +
        (1 / η) * (ε * discreteAbsMoment χ 0) := by
        rw [mul_pow]
        ring

/-- Pointwise convergence `maxProductOp χ w f x → f x` as `w → ∞` at every log-continuity point
`x > 0` for nonnegative `IsWeightedBounded` functions. -/
theorem tendsto_maxProductOp {χ f : ℝ → ℝ} {η x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedBounded f) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hx : 0 < x) (hf_cont : IsLogUniformContinuousAt f x) :
    Filter.Tendsto (fun w ↦ maxProductOp χ w f x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  have hωf_cont : IsLogUniformContinuousAt (fun t ↦ omegaBar t * f t) x :=
    (isLogUniformContinuousAt_iff_continuousAt hx).2
      ((continuousAt_omegaBar hx).mul ((isLogUniformContinuousAt_iff_continuousAt hx).1 hf_cont))
  have hm0 := discreteAbsMoment_nonneg χ 0
  have hm1 := discreteAbsMoment_nonneg χ 1
  have hm2 := discreteAbsMoment_nonneg χ 2
  have hψx := psiWeight_pos x
  let ε : ℝ := (η * ε') / (2 * psiWeight x * (discreteAbsMoment χ 0 + 1))
  have hε : 0 < ε := by
    dsimp only [ε]
    exact div_pos (mul_pos hχ_low.1 hε') (mul_pos (mul_pos (by norm_num) hψx) (by linarith))
  rcases hωf_cont ε hε with ⟨δ, hδ, hloc⟩
  let A : ℝ :=
    (1 / η) * (weightedNorm f * discreteAbsMoment χ 2 +
      psiWeight x * (2 * weightedNorm f * (discreteAbsMoment χ 2 / δ ^ 2)))
  let B : ℝ := (1 / η) * (weightedNorm f * (2 * |Real.log x| * discreteAbsMoment χ 1))
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (one_div_nonneg.2 hχ_low.1.le)
      (add_nonneg (mul_nonneg (weightedNorm_nonneg f) hm2)
        (mul_nonneg hψx.le (mul_nonneg (mul_nonneg (by norm_num) (weightedNorm_nonneg f))
          (div_nonneg hm2 (sq_nonneg δ)))))
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (one_div_nonneg.2 hχ_low.1.le)
      (mul_nonneg (weightedNorm_nonneg f)
        (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hm1))
  refine ⟨max 1 (4 * (A + B) / ε' + 1), fun w hwW ↦ ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hwW)
  have hpt :
      |maxProductOp χ w f x - f x| ≤
        A / w ^ 2 + B / w + (1 / η) * (psiWeight x * (ε * discreteAbsMoment χ 0)) :=
    (abs_maxProductOp_sub_le hχ_bdd hχ_m2 hχ_low hf hf_nn hw_pos hx hδ
      (fun y hy hlog ↦ (hloc y hy hlog).le)).trans_eq (by
        dsimp only [A, B]
        rw [mul_pow]
        ring)
  have hAB : A / w ^ 2 + B / w < ε' / 2 := quad_rate_lt hA hB hε' hwW
  have hC : (1 / η) * (psiWeight x * (ε * discreteAbsMoment χ 0)) < ε' / 2 := by
    have hlt : discreteAbsMoment χ 0 < discreteAbsMoment χ 0 + 1 := lt_add_one _
    have hmul := mul_lt_mul_of_pos_left hlt (mul_pos (one_div_pos.2 hχ_low.1) (mul_pos hψx hε))
    have hcalc : (1 / η) * (psiWeight x * (ε * (discreteAbsMoment χ 0 + 1))) = ε' / 2 := by
      dsimp only [ε]
      field_simp [hχ_low.1.ne', hψx.ne']
    linarith
  rw [Real.dist_eq]
  linarith

/-- Pointwise convergence `maxProductOp χ w f x → f x` as `w → ∞` at every log-continuity point
`x > 0` for bounded nonnegative functions on `(0, ∞)`. -/
theorem tendsto_maxProductOp_of_isBoundedOnIoi {χ f : ℝ → ℝ} {η x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hf : IsBoundedOnIoi f) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hx : 0 < x) (hf_cont : IsLogUniformContinuousAt f x) :
    Filter.Tendsto (fun w ↦ maxProductOp χ w f x) atTop (𝓝 (f x)) :=
  tendsto_maxProductOp hχ_bdd hχ_m2 hχ_low hf.isWeightedBounded hf_nn hx hf_cont

/-- Uniform weighted convergence `weightedNorm (fun x ↦ maxProductOp χ w f x - f x) → 0` as
`w → ∞` for `f ∈ IsWeightedLogUCNonneg`. -/
theorem tendsto_weightedNorm_maxProductOp_sub {χ f : ℝ → ℝ} {η : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m2 : KernelMomentFinite χ 2)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedLogUCNonneg f) :
    Filter.Tendsto (fun w ↦ weightedNorm (fun x ↦ maxProductOp χ w f x - f x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  have hm0 := discreteAbsMoment_nonneg χ 0
  have hm1 := discreteAbsMoment_nonneg χ 1
  have hm2 := discreteAbsMoment_nonneg χ 2
  have hf_bdd : IsWeightedBounded f := hf.1.isWeightedBounded
  let ε : ℝ := (η * ε') / (2 * (discreteAbsMoment χ 0 + 1))
  have hε : 0 < ε := by
    dsimp only [ε]
    exact div_pos (mul_pos hχ_low.1 hε') (mul_pos (by norm_num) (by linarith))
  rcases hf.1.1 ε hε with ⟨δ, hδ, huc⟩
  let A : ℝ :=
    (1 / η) * (weightedNorm f * discreteAbsMoment χ 2 +
      2 * weightedNorm f * (discreteAbsMoment χ 2 / δ ^ 2))
  let B : ℝ := (1 / η) * (weightedNorm f * discreteAbsMoment χ 1)
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (one_div_nonneg.2 hχ_low.1.le)
      (add_nonneg (mul_nonneg (weightedNorm_nonneg f) hm2)
        (mul_nonneg (mul_nonneg (by norm_num) (weightedNorm_nonneg f))
          (div_nonneg hm2 (sq_nonneg δ))))
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (one_div_nonneg.2 hχ_low.1.le) (mul_nonneg (weightedNorm_nonneg f) hm1)
  refine ⟨max 1 (4 * (A + B) / ε' + 1), fun w hwW ↦ ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hwW)
  have hwn_le :
      weightedNorm (fun x ↦ maxProductOp χ w f x - f x) ≤
        A / w ^ 2 + B / w + (1 / η) * (ε * discreteAbsMoment χ 0) :=
    weightedNorm_le fun x hx ↦
      omegaBar_mul_abs_maxProductOp_sub_le hχ_bdd hχ_m2 hχ_low hf_bdd hf.2 hw_pos hx hδ
        (fun y hy hlog ↦ (huc y hy x hx hlog).le)
  have hAB : A / w ^ 2 + B / w < ε' / 2 := quad_rate_lt hA hB hε' hwW
  have hC : (1 / η) * (ε * discreteAbsMoment χ 0) < ε' / 2 := by
    have hlt : discreteAbsMoment χ 0 < discreteAbsMoment χ 0 + 1 := lt_add_one _
    have hmul := mul_lt_mul_of_pos_left hlt (mul_pos (one_div_pos.2 hχ_low.1) hε)
    have hcalc : (1 / η) * (ε * (discreteAbsMoment χ 0 + 1)) = ε' / 2 := by
      dsimp only [ε]
      field_simp [hχ_low.1.ne']
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedNorm_nonneg _)]
  linarith

/-! ### Quantitative convergence rate in the weighted logarithmic modulus of continuity -/

/-- Pointwise convergence rate estimate for `maxProductOp χ w f x` in terms of
`weightedLogModulus f (1 / w)` for `1 ≤ w`. -/
theorem abs_maxProductOp_sub_le_weightedLogModulus {χ f : ℝ → ℝ} {η w x : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m5 : KernelMomentFinite χ 5)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedBounded f) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hw : 1 ≤ w) (hx : 0 < x) :
    |maxProductOp χ w f x - f x| ≤
      64 * (1 + (Real.log x) ^ 2) * weightedLogModulus f (1 / w) / η *
        (discreteAbsMoment χ 0 + discreteAbsMoment χ 5) := by
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos hw
  have hχ_m0 : KernelMomentFinite χ 0 := hχ_bdd.kernelMomentFinite_zero
  have hχ_m2 : KernelMomentFinite χ 2 :=
    kernelMomentFinite_of_le hχ_bdd hχ_m5 (by norm_num) (by norm_num)
  have hdiff := abs_maxProductOp_sub_le_bigVee hχ_bdd hχ_m2 hχ_low hf hf_nn hw_pos hx
  let δ : ℝ := 1 / w
  have hδ_pos : 0 < δ := one_div_pos.2 hw_pos
  have hδ_le : δ ≤ 1 := div_le_one_of_le₀ hw hw_pos.le
  have h64 : 16 * (1 + δ ^ 2) ^ 2 ≤ 64 := by
    have hsq : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hu : 0 < x ^ w := Real.rpow_pos_of_pos hx w
  have hlog_u : Real.log (x ^ w) = w * Real.log x := Real.log_rpow hx w
  have hΩ_nn : 0 ≤ weightedLogModulus f (1 / w) := weightedLogModulus_nonneg f (1 / w)
  have hk_bound : ∀ k : ℤ,
      |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |f (Real.exp ((k : ℝ) / w)) - f x| ≤
        64 * (1 + (Real.log x) ^ 2) * weightedLogModulus f (1 / w) *
          (discreteAbsMoment χ 0 + discreteAbsMoment χ 5) := by
    intro k
    have hosc := abs_sub_le_weightedLogModulus hf hδ_pos (Real.exp_pos ((k : ℝ) / w)) hx
    have hpow5 :
        |Real.log (Real.exp ((k : ℝ) / w)) - Real.log x| ^ 5 / δ ^ 5 =
          |(k : ℝ) - Real.log (x ^ w)| ^ 5 := by
      rw [Real.log_exp, hlog_u]
      have hsub : (k : ℝ) / w - Real.log x = ((k : ℝ) - w * Real.log x) / w := by
        field_simp [hw_pos.ne']
      rw [hsub, abs_div, abs_of_pos hw_pos]
      dsimp only [δ]
      field_simp [hw_pos.ne']
    have hosc' : |f (Real.exp ((k : ℝ) / w)) - f x| ≤
        64 * (1 + (Real.log x) ^ 2) * weightedLogModulus f (1 / w) *
          (1 + |(k : ℝ) - Real.log (x ^ w)| ^ 5) := by
      rw [hpow5] at hosc
      have hmul :
          16 * (1 + δ ^ 2) ^ 2 * (1 + (Real.log x) ^ 2) *
              (1 + |(k : ℝ) - Real.log (x ^ w)| ^ 5) * weightedLogModulus f (1 / w) ≤
            64 * (1 + (Real.log x) ^ 2) *
              (1 + |(k : ℝ) - Real.log (x ^ w)| ^ 5) * weightedLogModulus f (1 / w) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h64 (by positivity))
            (by positivity))
          hΩ_nn
      exact hosc.trans (hmul.trans_eq (by ring))
    have ht0 : |χ (Real.exp (-(k : ℝ)) * x ^ w)| ≤ discreteAbsMoment χ 0 := by
      simpa [Real.rpow_zero] using hχ_m0.term_le_discreteAbsMoment hu k
    have ht5 :
        |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |(k : ℝ) - Real.log (x ^ w)| ^ 5 ≤
          discreteAbsMoment χ 5 := by
      have h := hχ_m5.term_le_discreteAbsMoment hu k
      rwa [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    calc
      |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |f (Real.exp ((k : ℝ) / w)) - f x|
        ≤ |χ (Real.exp (-(k : ℝ)) * x ^ w)| *
            (64 * (1 + (Real.log x) ^ 2) * weightedLogModulus f (1 / w) *
              (1 + |(k : ℝ) - Real.log (x ^ w)| ^ 5)) :=
          mul_le_mul_of_nonneg_left hosc' (abs_nonneg _)
      _ = 64 * (1 + (Real.log x) ^ 2) * weightedLogModulus f (1 / w) *
            (|χ (Real.exp (-(k : ℝ)) * x ^ w)| +
              |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |(k : ℝ) - Real.log (x ^ w)| ^ 5) := by ring
      _ ≤ 64 * (1 + (Real.log x) ^ 2) * weightedLogModulus f (1 / w) *
            (discreteAbsMoment χ 0 + discreteAbsMoment χ 5) :=
          mul_le_mul_of_nonneg_left (add_le_add ht0 ht5) (by positivity)
  calc
    |maxProductOp χ w f x - f x|
      ≤ bigVee (fun k : ℤ ↦
          |χ (Real.exp (-(k : ℝ)) * x ^ w)| * |f (Real.exp ((k : ℝ) / w)) - f x|) / η := hdiff
    _ ≤ (64 * (1 + (Real.log x) ^ 2) * weightedLogModulus f (1 / w) *
          (discreteAbsMoment χ 0 + discreteAbsMoment χ 5)) / η :=
        div_le_div_of_nonneg_right (bigVee_le hk_bound) hχ_low.1.le
    _ = 64 * (1 + (Real.log x) ^ 2) * weightedLogModulus f (1 / w) / η *
          (discreteAbsMoment χ 0 + discreteAbsMoment χ 5) := by ring

/-- Uniform weighted convergence rate estimate for
`weightedNorm (fun x ↦ maxProductOp χ w f x - f x)` in terms of `weightedLogModulus f (1 / w)`
for `1 ≤ w`. -/
theorem weightedNorm_maxProductOp_sub_le {χ f : ℝ → ℝ} {η w : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hχ_m5 : KernelMomentFinite χ 5)
    (hχ_low : KernelLowerBound χ η) (hf : IsWeightedBounded f) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hw : 1 ≤ w) :
    weightedNorm (fun x ↦ maxProductOp χ w f x - f x) ≤
      64 * weightedLogModulus f (1 / w) / η *
        (discreteAbsMoment χ 0 + discreteAbsMoment χ 5) := by
  refine weightedNorm_le fun x hx ↦ ?_
  have hpt := abs_maxProductOp_sub_le_weightedLogModulus hχ_bdd hχ_m5 hχ_low hf hf_nn hw hx
  have hω := mul_le_mul_of_nonneg_left hpt (omegaBar_pos x).le
  refine hω.trans_eq ?_
  calc
    omegaBar x *
        (64 * (1 + (Real.log x) ^ 2) * weightedLogModulus f (1 / w) / η *
          (discreteAbsMoment χ 0 + discreteAbsMoment χ 5))
      = (omegaBar x * psiWeight x) *
          (64 * weightedLogModulus f (1 / w) / η *
            (discreteAbsMoment χ 0 + discreteAbsMoment χ 5)) := by
          rw [psiWeight_def]
          ring
    _ = 64 * weightedLogModulus f (1 / w) / η *
          (discreteAbsMoment χ 0 + discreteAbsMoment χ 5) := by
          rw [omegaBar_mul_psiWeight, one_mul]

end Papers.arxiv_2409_14884
