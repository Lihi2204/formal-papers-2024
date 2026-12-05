module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, Max Wenqiang Xu, "Average
   sizes of mixed character sums", arXiv:2411.14181, https://arxiv.org/abs/2411.14181, DOI:
   https://doi.org/10.1017/prm.2026.10123. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mixed Character Sums, Character Moment Orthogonality, and Smooth Weights (`arXiv:2411.14181`)

Foundational definitions, smooth `[0, 1]`-supported weight estimates, character-orthogonality
identities, Cauchy–Schwarz and Hölder moment bridges, discrete Abel partial summation, and
intended-domain non-vacuity witnesses for *Average sizes of mixed character sums* by Victor Y. Wang
and Max Wenqiang Xu (`main.tex`, Section 1).

## Main declarations

- `mixedCharSum`, `weightedMixedCharSum`, `charAvg`: unweighted and smoothly weighted mixed
  Dirichlet character sums and the normalized character average modulo `r`, with periodicity and
  linearity APIs (`mixedCharSum_def`, `mixedCharSum_of_lt_one`, `mixedCharSum_natCast`,
  `mixedCharSum_add_intCast`, `mixedCharSum_add_one`, `weightedMixedCharSum_def`,
  `weightedMixedCharSum_of_lt_one`, `weightedMixedCharSum_zero_weight`,
  `weightedMixedCharSum_const_one`, `weightedMixedCharSum_add_intCast`,
  `weightedMixedCharSum_add_one`, `charAvg_def`, `charAvg_zero`, `charAvg_add`,
  `charAvg_mul_left`, `charAvg_sum`, `charAvg_mono`, `charAvg_nonneg`, `card_prime`,
  `charAvg_const`).
- `support_subset_Icc_of_tsupport_subset`, `hasCompactSupport_of_tsupport_subset_Icc`,
  `weight_eq_zero_of_nonpos`, `weight_eq_zero_of_one_le`, `weight_zero_eq_zero`,
  `weight_one_eq_zero`, `tsupport_iteratedDeriv_subset_Icc`,
  `iteratedDeriv_eq_zero_of_nonpos`, `iteratedDeriv_eq_zero_of_one_le`,
  `iteratedDeriv_zero_eq_zero`, `iteratedDeriv_one_eq_zero`,
  `eq_and_weight_div_eq_zero_of_dvd`, `sum_Icc_min_weight_sq_eq`: boundary vanishing of `C^∞`
  weights supported in `[0, 1]` and all their iterated derivatives, plus vanishing of the `r ∣ n`
  endpoint term.
- `charAvg_norm_weightedMixedCharSum_sq`, `charAvg_norm_weightedMixedCharSum_sq_eq_sum_Icc`,
  `tendsto_inv_mul_sum_weight_sq`, `exists_charAvg_norm_weightedMixedCharSum_sq_bounds`: exact
  second-moment orthogonality identity, Riemann-sum convergence to `∫_0^1 w(t)^2 dt`, and uniform
  `≍ x` bounds.
- `charAvg_sq_le`, `charAvg_sq_pow_three_le_mul_pow_four`: Cauchy–Schwarz first-moment upper bound
  and Hölder 1st–2nd–4th moment lower-bound bridge.
- `charAvg_norm_mixedCharSum_pow_four`, `mul_cast_zmod_eq_iff_of_le_sqrt`,
  `charAvg_norm_mixedCharSum_pow_four_of_le_sqrt`: fourth-moment multiplicative congruence
  identity and exact diagonal/off-diagonal reduction for `x ≤ √r`.
- `exists_norm_weightedMixedCharSum_pow_four_le`,
  `charAvg_norm_weightedMixedCharSum_pow_four_le`,
  `exists_weightedMixedCharSum_pow_four_partial_summation`: discrete Abel partial-summation
  transfer from unweighted to smoothly weighted fourth moments.
- `exists_exp_le_distInt_mul_sqrt_two`, `irrational_and_exists_exp_le_distInt_sqrt_two`,
  `smoothUnitBump`, `smoothUnitBump_def`, `contDiff_smoothUnitBump`,
  `tsupport_smoothUnitBump_eq`, `tsupport_smoothUnitBump_subset`,
  `intervalIntegral_smoothUnitBump_sq_pos`: intended-domain Diophantine and smooth bump-function
  non-vacuity witnesses.

## Source correspondence

`main.tex` (Section 1):
- `\label{1.4}`: Diophantine approximation condition `‖qθ‖ ≥ C exp(-q^{1/4})` witnessed on
  `θ = √2` by `exists_exp_le_distInt_mul_sqrt_two` and
  `irrational_and_exists_exp_le_distInt_sqrt_two`, with smooth `[0, 1]` weight witnessed by
  `smoothUnitBump`, `contDiff_smoothUnitBump`, `tsupport_smoothUnitBump_subset`, and
  `intervalIntegral_smoothUnitBump_sq_pos`.
- `\label{eqn: 2nd}`: `charAvg_norm_weightedMixedCharSum_sq`,
  `charAvg_norm_weightedMixedCharSum_sq_eq_sum_Icc`, `tendsto_inv_mul_sum_weight_sq`,
  `exists_charAvg_norm_weightedMixedCharSum_sq_bounds`, and `charAvg_sq_le`.
- `\label{eqn: 4 upper}`, `\label{eqn: 4 upper weight}`:
  `exists_norm_weightedMixedCharSum_pow_four_le`,
  `charAvg_norm_weightedMixedCharSum_pow_four_le`,
  `exists_weightedMixedCharSum_pow_four_partial_summation`, and
  `charAvg_sq_pow_three_le_mul_pow_four`.
- `\label{eqn: cong}`: `charAvg_norm_mixedCharSum_pow_four`,
  `mul_cast_zmod_eq_iff_of_le_sqrt`, and `charAvg_norm_mixedCharSum_pow_four_of_le_sqrt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_14181

open scoped ContDiff
open DirichletCharacter

/-! ### 1. Mixed character sums and normalized character averages -/

/-- Unweighted mixed character sum $\sum_{1 \le n \le x} \chi(n)\, e(n\theta)$ for a complex
Dirichlet character $\chi$ modulo $r$. -/
noncomputable def mixedCharSum {r : ℕ} (χ : DirichletCharacter ℂ r) (θ x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * CircleMethod.stdExp ((n : ℝ) * θ)

/-- Definitional unfolding of `mixedCharSum`. -/
theorem mixedCharSum_def {r : ℕ} (χ : DirichletCharacter ℂ r) (θ x : ℝ) :
    mixedCharSum χ θ x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * CircleMethod.stdExp ((n : ℝ) * θ) := by
  rfl

/-- For $x < 1$, `mixedCharSum` vanishes because $[1, \lfloor x \rfloor]$ is
empty. -/
@[simp, grind =]
theorem mixedCharSum_of_lt_one {r : ℕ} (χ : DirichletCharacter ℂ r) (θ : ℝ) {x : ℝ}
    (hx : x < 1) :
    mixedCharSum χ θ x = 0 := by
  simp [mixedCharSum_def, Nat.floor_eq_zero.mpr hx]

/-- Evaluation of `mixedCharSum` at a natural-number cutoff $N$. -/
theorem mixedCharSum_natCast {r : ℕ} (χ : DirichletCharacter ℂ r) (θ : ℝ) (N : ℕ) :
    mixedCharSum χ θ N =
      ∑ n ∈ Finset.Icc 1 N, χ n * CircleMethod.stdExp ((n : ℝ) * θ) := by
  simp [mixedCharSum_def]

/-- Integer-periodicity of `mixedCharSum` in the additive frequency $\theta$. -/
@[simp, grind =]
theorem mixedCharSum_add_intCast {r : ℕ} (χ : DirichletCharacter ℂ r) (θ : ℝ) (m : ℤ)
    (x : ℝ) :
    mixedCharSum χ (θ + m) x = mixedCharSum χ θ x := by
  rw [mixedCharSum_def, mixedCharSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (θ + m) = (n : ℝ) * θ + ((n : ℤ) * m : ℤ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Unit-shift periodicity of `mixedCharSum` in $\theta$. -/
@[simp, grind =]
theorem mixedCharSum_add_one {r : ℕ} (χ : DirichletCharacter ℂ r) (θ x : ℝ) :
    mixedCharSum χ (θ + 1) x = mixedCharSum χ θ x := by
  simpa using mixedCharSum_add_intCast χ θ 1 x

/-- Smoothly weighted mixed character sum $\sum_{1 \le n \le x} \chi(n)\, e(n\theta)\, w(n / x)$
for a complex Dirichlet character $\chi$ modulo $r$ and real weight $w : \mathbb{R} \to \mathbb{R}$.
-/
noncomputable def weightedMixedCharSum {r : ℕ} (χ : DirichletCharacter ℂ r) (w : ℝ → ℝ)
    (θ x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * CircleMethod.stdExp ((n : ℝ) * θ) * (w ((n : ℝ) / x) : ℂ)

/-- Definitional unfolding of `weightedMixedCharSum`. -/
theorem weightedMixedCharSum_def {r : ℕ} (χ : DirichletCharacter ℂ r) (w : ℝ → ℝ)
    (θ x : ℝ) :
    weightedMixedCharSum χ w θ x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        χ n * CircleMethod.stdExp ((n : ℝ) * θ) * (w ((n : ℝ) / x) : ℂ) := by
  rfl

/-- For $x < 1$, `weightedMixedCharSum` vanishes. -/
@[simp, grind =]
theorem weightedMixedCharSum_of_lt_one {r : ℕ} (χ : DirichletCharacter ℂ r) (w : ℝ → ℝ)
    (θ : ℝ) {x : ℝ} (hx : x < 1) :
    weightedMixedCharSum χ w θ x = 0 := by
  simp [weightedMixedCharSum_def, Nat.floor_eq_zero.mpr hx]

/-- With identically zero weight, `weightedMixedCharSum` vanishes. -/
@[simp, grind =]
theorem weightedMixedCharSum_zero_weight {r : ℕ} (χ : DirichletCharacter ℂ r) (θ x : ℝ) :
    weightedMixedCharSum χ 0 θ x = 0 := by
  simp [weightedMixedCharSum_def]

/-- With unit constant weight, `weightedMixedCharSum` reduces to
`mixedCharSum`. -/
@[simp, grind =]
theorem weightedMixedCharSum_const_one {r : ℕ} (χ : DirichletCharacter ℂ r) (θ x : ℝ) :
    weightedMixedCharSum χ (fun _ ↦ 1) θ x = mixedCharSum χ θ x := by
  simp [weightedMixedCharSum_def, mixedCharSum_def]

/-- Integer-periodicity of `weightedMixedCharSum` in $\theta$. -/
@[simp, grind =]
theorem weightedMixedCharSum_add_intCast {r : ℕ} (χ : DirichletCharacter ℂ r) (w : ℝ → ℝ)
    (θ : ℝ) (m : ℤ) (x : ℝ) :
    weightedMixedCharSum χ w (θ + m) x = weightedMixedCharSum χ w θ x := by
  rw [weightedMixedCharSum_def, weightedMixedCharSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (θ + m) = (n : ℝ) * θ + ((n : ℤ) * m : ℤ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Unit-shift periodicity of `weightedMixedCharSum` in $\theta$. -/
@[simp, grind =]
theorem weightedMixedCharSum_add_one {r : ℕ} (χ : DirichletCharacter ℂ r) (w : ℝ → ℝ)
    (θ x : ℝ) :
    weightedMixedCharSum χ w (θ + 1) x = weightedMixedCharSum χ w θ x := by
  simpa using weightedMixedCharSum_add_intCast χ w θ 1 x

/-- Normalized character average $\mathbb{E}_{\chi \bmod r} S(\chi) = (r - 1)^{-1}
\sum_{\chi \bmod r} S(\chi)$ over all complex Dirichlet characters modulo $r$. -/
noncomputable def charAvg (r : ℕ) (S : DirichletCharacter ℂ r → ℝ) : ℝ :=
  ((r : ℝ) - 1)⁻¹ * ∑ χ : DirichletCharacter ℂ r, S χ

/-- Definitional unfolding of `charAvg`. -/
theorem charAvg_def (r : ℕ) (S : DirichletCharacter ℂ r → ℝ) :
    charAvg r S = ((r : ℝ) - 1)⁻¹ * ∑ χ : DirichletCharacter ℂ r, S χ := by
  rfl

/-- The normalized character average of the zero functional vanishes. -/
@[simp, grind =]
theorem charAvg_zero (r : ℕ) : charAvg r 0 = 0 := by
  simp [charAvg_def]

/-- Additivity of `charAvg`. -/
theorem charAvg_add (r : ℕ) (S₁ S₂ : DirichletCharacter ℂ r → ℝ) :
    charAvg r (fun χ ↦ S₁ χ + S₂ χ) = charAvg r S₁ + charAvg r S₂ := by
  rw [charAvg_def, charAvg_def, charAvg_def, Finset.sum_add_distrib, mul_add]

/-- Left scalar linearity of `charAvg`. -/
theorem charAvg_mul_left (r : ℕ) (c : ℝ) (S : DirichletCharacter ℂ r → ℝ) :
    charAvg r (fun χ ↦ c * S χ) = c * charAvg r S := by
  rw [charAvg_def, charAvg_def, ← Finset.mul_sum, mul_left_comm]

/-- Finite-sum interchange for `charAvg`. -/
theorem charAvg_sum {ι : Type*} (r : ℕ) (s : Finset ι)
    (F : ι → DirichletCharacter ℂ r → ℝ) :
    charAvg r (fun χ ↦ ∑ i ∈ s, F i χ) = ∑ i ∈ s, charAvg r (F i) := by
  simp_rw [charAvg_def]
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Monotonicity of `charAvg` when $r \ge 2$. -/
theorem charAvg_mono {r : ℕ} (hr : 2 ≤ r) {S₁ S₂ : DirichletCharacter ℂ r → ℝ}
    (h : ∀ χ, S₁ χ ≤ S₂ χ) :
    charAvg r S₁ ≤ charAvg r S₂ := by
  rw [charAvg_def, charAvg_def]
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ ↦ h χ) (inv_nonneg.mpr (by linarith))

/-- Nonnegativity of `charAvg` when $r \ge 2$. -/
theorem charAvg_nonneg {r : ℕ} (hr : 2 ≤ r) {S : DirichletCharacter ℂ r → ℝ}
    (h : ∀ χ, 0 ≤ S χ) :
    0 ≤ charAvg r S := by
  rw [charAvg_def]
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun χ _ ↦ h χ)

/-- For a prime modulus $r$, there are $r - 1$ complex Dirichlet characters modulo $r$. -/
theorem card_prime {r : ℕ} (hr : r.Prime) :
    Fintype.card (DirichletCharacter ℂ r) = r - 1 := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let _ : NeZero (Monoid.exponent (ZMod r)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod r)ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  rw [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r, Nat.totient_prime hr]

/-- For a prime modulus $r$, `charAvg` evaluates any constant functional to that
constant. -/
@[simp]
theorem charAvg_const {r : ℕ} (hr : r.Prime) (c : ℝ) :
    charAvg r (fun _ ↦ c) = c := by
  rw [charAvg_def, Finset.sum_const, Finset.card_univ, card_prime hr, nsmul_eq_mul,
    Nat.cast_sub hr.one_le, Nat.cast_one]
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hne : (r : ℝ) - 1 ≠ 0 := by linarith
  exact inv_mul_cancel_left₀ hne c

/-! ### 2. Smooth `[0, 1]`-supported weight properties -/

/-- Any function whose topological support lies in $[0, 1]$ has set-theoretic support in
$[0, 1]$. -/
theorem support_subset_Icc_of_tsupport_subset {w : ℝ → ℝ}
    (hsupp : tsupport w ⊆ Set.Icc 0 1) :
    Function.support w ⊆ Set.Icc 0 1 :=
  (subset_tsupport w).trans hsupp

/-- Any function on $\mathbb{R}$ whose topological support lies in $[0, 1]$ has compact support. -/
theorem hasCompactSupport_of_tsupport_subset_Icc {w : ℝ → ℝ}
    (hsupp : tsupport w ⊆ Set.Icc 0 1) :
    HasCompactSupport w :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_subset_Icc_of_tsupport_subset hsupp)

private lemma eq_zero_of_continuous_of_tsupport_subset_Icc_nonpos {g : ℝ → ℝ}
    (hcont : Continuous g) (hsupp : tsupport g ⊆ Set.Icc 0 1) {t : ℝ} (ht : t ≤ 0) :
    g t = 0 := by
  have hclosed : IsClosed {s : ℝ | g s = 0} := isClosed_eq hcont continuous_const
  have hopen_sub : Set.Iio (0 : ℝ) ⊆ {s : ℝ | g s = 0} := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      (Set.mem_Icc.mp (hsupp hmem)).1.not_gt hs
  have hcl : Set.Iic (0 : ℝ) ⊆ {s : ℝ | g s = 0} := by
    rw [← closure_Iio]
    exact hclosed.closure_subset_iff.mpr hopen_sub
  exact hcl ht

private lemma eq_zero_of_continuous_of_tsupport_subset_Icc_one_le {g : ℝ → ℝ}
    (hcont : Continuous g) (hsupp : tsupport g ⊆ Set.Icc 0 1) {t : ℝ} (ht : 1 ≤ t) :
    g t = 0 := by
  have hclosed : IsClosed {s : ℝ | g s = 0} := isClosed_eq hcont continuous_const
  have hopen_sub : Set.Ioi (1 : ℝ) ⊆ {s : ℝ | g s = 0} := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      (Set.mem_Icc.mp (hsupp hmem)).2.not_gt hs
  have hcl : Set.Ici (1 : ℝ) ⊆ {s : ℝ | g s = 0} := by
    rw [← closure_Ioi]
    exact hclosed.closure_subset_iff.mpr hopen_sub
  exact hcl ht

/-- Every topological support of an iterated derivative is contained in $[0, 1]$ whenever
`tsupport w ⊆ [0, 1]`. -/
theorem tsupport_iteratedDeriv_subset_Icc {w : ℝ → ℝ} (hsupp : tsupport w ⊆ Set.Icc 0 1)
    (k : ℕ) :
    tsupport (iteratedDeriv k w) ⊆ Set.Icc 0 1 := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hsupp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

/-- Every iterated derivative of a $C^\infty$ weight supported in $[0, 1]$ vanishes on
$(-\infty, 0]$. -/
theorem iteratedDeriv_eq_zero_of_nonpos {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) (k : ℕ) {t : ℝ} (ht : t ≤ 0) :
    iteratedDeriv k w t = 0 :=
  eq_zero_of_continuous_of_tsupport_subset_Icc_nonpos
    (hw.continuous_iteratedDeriv k (by simp))
    (tsupport_iteratedDeriv_subset_Icc hsupp k) ht

/-- Every iterated derivative of a $C^\infty$ weight supported in $[0, 1]$ vanishes on
$[1, \infty)$. -/
theorem iteratedDeriv_eq_zero_of_one_le {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    iteratedDeriv k w t = 0 :=
  eq_zero_of_continuous_of_tsupport_subset_Icc_one_le
    (hw.continuous_iteratedDeriv k (by simp))
    (tsupport_iteratedDeriv_subset_Icc hsupp k) ht

/-- Every iterated derivative of a $C^\infty$ weight supported in $[0, 1]$ vanishes at $0$. -/
theorem iteratedDeriv_zero_eq_zero {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) (k : ℕ) :
    iteratedDeriv k w 0 = 0 :=
  iteratedDeriv_eq_zero_of_nonpos hw hsupp k le_rfl

/-- Every iterated derivative of a $C^\infty$ weight supported in $[0, 1]$ vanishes at $1$. -/
theorem iteratedDeriv_one_eq_zero {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) (k : ℕ) :
    iteratedDeriv k w 1 = 0 :=
  iteratedDeriv_eq_zero_of_one_le hw hsupp k le_rfl

/-- A $C^\infty$ weight supported in $[0, 1]$ vanishes on $(-\infty, 0]$. -/
theorem weight_eq_zero_of_nonpos {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) {t : ℝ} (ht : t ≤ 0) :
    w t = 0 := by
  simpa only [iteratedDeriv_zero] using iteratedDeriv_eq_zero_of_nonpos hw hsupp 0 ht

/-- A $C^\infty$ weight supported in $[0, 1]$ vanishes on $[1, \infty)$. -/
theorem weight_eq_zero_of_one_le {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) {t : ℝ} (ht : 1 ≤ t) :
    w t = 0 := by
  simpa only [iteratedDeriv_zero] using iteratedDeriv_eq_zero_of_one_le hw hsupp 0 ht

/-- A $C^\infty$ weight supported in $[0, 1]$ vanishes at $0$. -/
theorem weight_zero_eq_zero {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) :
    w 0 = 0 :=
  weight_eq_zero_of_nonpos hw hsupp le_rfl

/-- A $C^\infty$ weight supported in $[0, 1]$ vanishes at $1$. -/
theorem weight_one_eq_zero {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) :
    w 1 = 0 :=
  weight_eq_zero_of_one_le hw hsupp le_rfl

/-- For $0 < x \le r$ and $n \in [1, \lfloor x \rfloor]$ divisible by $r$, necessarily $n = r$,
$x = r$, and $w(n / x) = w(1) = 0$. -/
theorem eq_and_weight_div_eq_zero_of_dvd {r n : ℕ} {w : ℝ → ℝ} {x : ℝ}
    (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1) (hx : 0 < x)
    (hxr : x ≤ (r : ℝ)) (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) (hdvd : r ∣ n) :
    n = r ∧ x = (r : ℝ) ∧ w ((n : ℝ) / x) = 0 := by
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
  have hnr_real : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnx).trans (Nat.floor_le hx.le)
  have hnr : n ≤ r := by exact_mod_cast hnr_real.trans hxr
  have hrn : r ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hneq : n = r := le_antisymm hnr hrn
  subst hneq
  have hxeq : x = (n : ℝ) := le_antisymm hxr hnr_real
  refine ⟨rfl, hxeq, ?_⟩
  rw [← hxeq, div_self hx.ne']
  exact weight_one_eq_zero hw hsupp

/-- When $x \le r$ and $w$ is $C^\infty$ with `tsupport w ⊆ [0, 1]`, truncating
$[1, \lfloor x \rfloor]$ at $r - 1$ leaves $\sum w(n / x)^2$ unchanged because any $n = r$ term has
$x = r$ and $w(1) = 0$. -/
theorem sum_Icc_min_weight_sq_eq {r : ℕ} {w : ℝ → ℝ} {x : ℝ}
    (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1) (hxr : x ≤ (r : ℝ)) :
    ∑ n ∈ Finset.Icc 1 (min ⌊x⌋₊ (r - 1)), (w ((n : ℝ) / x)) ^ 2 =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (w ((n : ℝ) / x)) ^ 2 := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun n hn hnot ↦ ?_
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
  have hx1 : 1 ≤ x := by
    by_contra hlt
    have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge hlt)
    omega
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hnr_real : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnx).trans (Nat.floor_le hx_pos.le)
  have hnr : n ≤ r := by exact_mod_cast hnr_real.trans hxr
  have hnot_min : ¬ n ≤ min ⌊x⌋₊ (r - 1) := fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
  have hneq : n = r := by omega
  subst hneq
  have hxeq : x = (n : ℝ) := le_antisymm hxr hnr_real
  rw [← hxeq, div_self hx_pos.ne', weight_one_eq_zero hw hsupp, sq, mul_zero]

/-! ### 3. Moment orthogonality, Riemann-sum asymptotics, Hölder, and partial summation -/

private lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **Second-moment character orthogonality identity**: for any prime $r$, weight
$w : \mathbb{R} \to \mathbb{R}$, frequency $\theta \in \mathbb{R}$, and $x \le r$,
$\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le x} \chi(n) e(n\theta) w(n/x)|^2 =
\sum_{1 \le n \le \min(\lfloor x \rfloor, r - 1)} w(n/x)^2$. -/
theorem charAvg_norm_weightedMixedCharSum_sq {r : ℕ} (hr : r.Prime) (w : ℝ → ℝ) (θ : ℝ)
    {x : ℝ} (hxr : x ≤ (r : ℝ)) :
    charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 2) =
      ∑ n ∈ Finset.Icc 1 (min ⌊x⌋₊ (r - 1)), (w ((n : ℝ) / x)) ^ 2 := by
  classical
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : NeZero (Monoid.exponent (ZMod r)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod r)ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  have hcard_units : (Nat.card (ZMod r)ˣ : ℂ) = ((r : ℝ) - 1 : ℝ) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hr,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_sub hr.one_le,
      Nat.cast_one]
  have hfloor_le : ⌊x⌋₊ ≤ r := Nat.floor_le_of_le hxr
  have hexpand : ∀ χ : DirichletCharacter ℂ r,
      ‖weightedMixedCharSum χ w θ x‖ ^ 2 =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
          (χ (m : ZMod r) * χ⁻¹ (n : ZMod r)) *
            (CircleMethod.stdExp (((m : ℝ) - n) * θ) *
              ((w ((m : ℝ) / x) * w ((n : ℝ) / x) : ℝ) : ℂ))).re := by
    intro χ
    rw [norm_sq_eq_re_mul_star, weightedMixedCharSum_def, star_sum, Finset.sum_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [star_mul, star_mul, MulChar.star_apply_complex, CircleMethod.star_stdExp,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    have hexp : CircleMethod.stdExp ((m : ℝ) * θ) * CircleMethod.stdExp (-((n : ℝ) * θ)) =
        CircleMethod.stdExp (((m : ℝ) - n) * θ) := by
      rw [← CircleMethod.stdExp_add, show (m : ℝ) * θ + -((n : ℝ) * θ) = ((m : ℝ) - n) * θ by ring]
    rw [← hexp]
    ring
  simp_rw [hexpand]
  rw [charAvg_def]
  have hsum_re :
      (∑ χ : DirichletCharacter ℂ r,
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
          (χ (m : ZMod r) * χ⁻¹ (n : ZMod r)) *
            (CircleMethod.stdExp (((m : ℝ) - n) * θ) *
              ((w ((m : ℝ) / x) * w ((n : ℝ) / x) : ℝ) : ℂ))).re) =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
        (∑ χ : DirichletCharacter ℂ r, χ (m : ZMod r) * χ⁻¹ (n : ZMod r)) *
          (CircleMethod.stdExp (((m : ℝ) - n) * θ) *
            ((w ((m : ℝ) / x) * w ((n : ℝ) / x) : ℝ) : ℂ))).re := by
    rw [← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_mul]
  rw [hsum_re]
  have hinner : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
        (∑ χ : DirichletCharacter ℂ r, χ (m : ZMod r) * χ⁻¹ (n : ZMod r)) *
          (CircleMethod.stdExp (((m : ℝ) - n) * θ) *
            ((w ((m : ℝ) / x) * w ((n : ℝ) / x) : ℝ) : ℂ))) =
      if n ≤ r - 1 then ((((r : ℝ) - 1) * (w ((n : ℝ) / x)) ^ 2 : ℝ) : ℂ) else 0 := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
    have hnr : n ≤ r := hnx.trans hfloor_le
    by_cases hnr1 : n ≤ r - 1
    · rw [ite_eq_left hnr1]
      have hn_lt : n < r := by omega
      have hn_ne : (n : ZMod r) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hn_lt
      have hn_unit : IsUnit (n : ZMod r) := hn_ne.isUnit
      have hm_eq : ∀ m ∈ Finset.Icc 1 ⌊x⌋₊,
          ((m : ZMod r) = (n : ZMod r) ↔ m = n) := by
        intro m hm
        refine ⟨fun hmn ↦ ?_, fun hmn ↦ hmn ▸ rfl⟩
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmx⟩
        have hmr : m ≤ r := hmx.trans hfloor_le
        rcases eq_or_lt_of_le hmr with rfl | hm_lt
        · rw [ZMod.natCast_self] at hmn
          exact absurd hmn.symm hn_ne
        · have hv := congrArg ZMod.val hmn
          rwa [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt hn_lt] at hv
      calc
        ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
            (∑ χ : DirichletCharacter ℂ r, χ (m : ZMod r) * χ⁻¹ (n : ZMod r)) *
              (CircleMethod.stdExp (((m : ℝ) - n) * θ) *
                ((w ((m : ℝ) / x) * w ((n : ℝ) / x) : ℝ) : ℂ))
          = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
              if m = n then
                (((r : ℝ) - 1 : ℝ) : ℂ) *
                  (CircleMethod.stdExp (((m : ℝ) - n) * θ) *
                    ((w ((m : ℝ) / x) * w ((n : ℝ) / x) : ℝ) : ℂ))
              else 0 := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [MulChar.sum_mul_inv_apply_of_isUnit (m : ZMod r) hn_unit, hcard_units]
            by_cases hmn : m = n
            · rw [ite_eq_left ((hm_eq m hm).mpr hmn), ite_eq_left hmn]
            · rw [ite_eq_right (mt (hm_eq m hm).mp hmn), ite_eq_right hmn, zero_mul]
        _ = (((r : ℝ) - 1 : ℝ) : ℂ) *
              (CircleMethod.stdExp (((n : ℝ) - n) * θ) *
                ((w ((n : ℝ) / x) * w ((n : ℝ) / x) : ℝ) : ℂ)) := by
            rw [Finset.sum_ite_eq' (Finset.Icc 1 ⌊x⌋₊) n, ite_eq_left hn]
        _ = ((((r : ℝ) - 1) * (w ((n : ℝ) / x)) ^ 2 : ℝ) : ℂ) := by
            rw [sub_self, zero_mul, CircleMethod.stdExp_zero, one_mul]
            push_cast
            ring
    · rw [ite_eq_right hnr1]
      have hneq : n = r := by omega
      subst hneq
      have hn_not_unit : ¬ IsUnit ((n : ℕ) : ZMod n) := by
        rw [ZMod.natCast_self]
        exact not_isUnit_zero
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [MulChar.sum_mul_inv_apply_of_not_isUnit hn_not_unit, zero_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≤ r - 1) =
      Finset.Icc 1 (min ⌊x⌋₊ (r - 1)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    tauto
  rw [hfilt, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum]
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hne : (r : ℝ) - 1 ≠ 0 := by linarith
  exact inv_mul_cancel_left₀ hne _

/-- For a prime $r$, $x \le r$, and a $C^\infty$ weight $w$ supported in $[0, 1]$, the second
moment equals the untrimmed sum $\sum_{1 \le n \le x} w(n/x)^2$. -/
theorem charAvg_norm_weightedMixedCharSum_sq_eq_sum_Icc {r : ℕ} (hr : r.Prime) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1) (θ : ℝ) {x : ℝ}
    (hxr : x ≤ (r : ℝ)) :
    charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 2) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (w ((n : ℝ) / x)) ^ 2 := by
  rw [charAvg_norm_weightedMixedCharSum_sq hr w θ hxr, sum_Icc_min_weight_sq_eq hw hsupp hxr]

private lemma exists_global_lipschitz_of_contDiff_tsupport_Icc {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Set.Icc 0 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ, |g s - g t| ≤ L * |s - t| := by
  have hcont_deriv : Continuous (deriv g) := by
    rw [← iteratedDeriv_one]
    exact hg.continuous_iteratedDeriv 1 (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont_deriv.continuousOn
  let L : ℝ := max 0 M
  have hL0 : 0 ≤ L := le_max_left 0 M
  have hderiv_le : ∀ t : ℝ, ‖deriv g t‖ ≤ L := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact (hM t ht).trans (le_max_right 0 M)
    · have hnot : t ∉ tsupport g := fun hmem ↦ ht (hsupp hmem)
      rw [deriv_of_notMem_tsupport hnot, norm_zero]
      exact hL0
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  refine ⟨L, hL0, fun s t ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ hderiv_le z) (Set.mem_univ t) (Set.mem_univ s)

/-- **Riemann-sum convergence for smooth `[0, 1]`-supported weights**: for any $C^\infty$ weight
$w : \mathbb{R} \to \mathbb{R}$ with `tsupport w ⊆ [0, 1]`,
$x^{-1} \sum_{1 \le n \le x} w(n/x)^2 \to \int_0^1 w(t)^2\, \mathrm{d}t$ as $x \to \infty$. -/
theorem tendsto_inv_mul_sum_weight_sq {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) :
    Filter.Tendsto
      (fun x : ℝ ↦ x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (w ((n : ℝ) / x)) ^ 2)
      Filter.atTop (nhds (∫ t in (0 : ℝ)..1, (w t) ^ 2)) := by
  let g : ℝ → ℝ := fun t ↦ (w t) ^ 2
  have hg_smooth : ContDiff ℝ ∞ g := hw.pow 2
  have hg_supp : tsupport g ⊆ Set.Icc 0 1 := by
    refine closure_minimal ?_ isClosed_Icc
    intro t ht
    rw [Function.mem_support] at ht
    have hwt : w t ≠ 0 := fun h0 ↦ ht (by simp [g, h0])
    exact support_subset_Icc_of_tsupport_subset hsupp hwt
  obtain ⟨L, hL0, hLip⟩ := exists_global_lipschitz_of_contDiff_tsupport_Icc hg_smooth hg_supp
  have hg_cont : Continuous g := hg_smooth.continuous
  have hg1 : g 1 = 0 := by simp [g, weight_one_eq_zero hw hsupp]
  have hbound : ∀ x : ℝ, 1 ≤ x →
      ‖x⁻¹ * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g ((n : ℝ) / x)) - ∫ t in (0 : ℝ)..1, g t‖ ≤
        2 * L * x⁻¹ := by
    intro x hx1
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    set N := ⌊x⌋₊
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hdiv_le : (N : ℝ) / x ≤ 1 := (div_le_one hx_pos).mpr hNx
    have h1_sub_le : 1 - (N : ℝ) / x ≤ x⁻¹ := by
      rw [show 1 - (N : ℝ) / x = (x - N) / x by field_simp, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hx_pos.le) (by linarith)
    have hsum_reindex :
        x⁻¹ * (∑ n ∈ Finset.Icc 1 N, g ((n : ℝ) / x)) =
          ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) / x)..(((k + 1 : ℕ) : ℝ) / x),
            g (((k + 1 : ℕ) : ℝ) / x) := by
      rw [Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, add_comm 1 k]
      congr 1
      push_cast
      field_simp
      ring
    have hadj :
        (∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) / x)..(((k + 1 : ℕ) : ℝ) / x), g t) =
          ∫ t in (0 : ℝ)..((N : ℝ) / x), g t := by
      simpa using intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ) / x)
        (n := N) (fun k _ ↦ hg_cont.intervalIntegrable _ _)
    have hsplit_int :
        (∫ t in (0 : ℝ)..1, g t) =
          (∫ t in (0 : ℝ)..((N : ℝ) / x), g t) + ∫ t in ((N : ℝ) / x)..1, g t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    rw [hsum_reindex, hsplit_int, ← hadj, ← sub_sub]
    refine (norm_sub_le _ _).trans ?_
    have herr1 :
        ‖(∑ k ∈ Finset.range N,
            ∫ t in ((k : ℝ) / x)..(((k + 1 : ℕ) : ℝ) / x), g (((k + 1 : ℕ) : ℝ) / x)) -
          ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) / x)..(((k + 1 : ℕ) : ℝ) / x), g t‖ ≤
        L * x⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hstep : ∀ k ∈ Finset.range N,
          ‖(∫ t in ((k : ℝ) / x)..(((k + 1 : ℕ) : ℝ) / x), g (((k + 1 : ℕ) : ℝ) / x)) -
            ∫ t in ((k : ℝ) / x)..(((k + 1 : ℕ) : ℝ) / x), g t‖ ≤
          L * x⁻¹ * x⁻¹ := by
        intro k _
        rw [← intervalIntegral.integral_sub (intervalIntegrable_const)
          (hg_cont.intervalIntegrable _ _)]
        have hk_le : (k : ℝ) / x ≤ ((k + 1 : ℕ) : ℝ) / x :=
          div_le_div_of_nonneg_right (by exact_mod_cast k.le_succ) hx_pos.le
        have hlen : |((k + 1 : ℕ) : ℝ) / x - (k : ℝ) / x| = x⁻¹ := by
          have hdiff_eq : ((k + 1 : ℕ) : ℝ) / x - (k : ℝ) / x = x⁻¹ := by
            push_cast; field_simp; ring
          rw [hdiff_eq, abs_of_pos (inv_pos.mpr hx_pos)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * x⁻¹) ?_).trans ?_
        · intro t ht
          rw [Set.uIoc_of_le hk_le, Set.mem_Ioc] at ht
          rw [Real.norm_eq_abs]
          refine (hLip (((k + 1 : ℕ) : ℝ) / x) t).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hL0
          rw [abs_of_nonneg (by linarith [ht.2])]
          have hsub_le : ((k + 1 : ℕ) : ℝ) / x - t ≤ ((k + 1 : ℕ) : ℝ) / x - (k : ℝ) / x := by
            linarith [ht.1]
          exact hsub_le.trans (by rw [← hlen]; exact le_abs_self _)
        · rw [hlen, mul_assoc]
      calc
        ∑ k ∈ Finset.range N,
            ‖(∫ t in ((k : ℝ) / x)..(((k + 1 : ℕ) : ℝ) / x), g (((k + 1 : ℕ) : ℝ) / x)) -
              ∫ t in ((k : ℝ) / x)..(((k + 1 : ℕ) : ℝ) / x), g t‖
          ≤ ∑ _k ∈ Finset.range N, L * x⁻¹ * x⁻¹ := Finset.sum_le_sum hstep
        _ = (N : ℝ) * (L * x⁻¹ * x⁻¹) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ x * (L * x⁻¹ * x⁻¹) :=
            mul_le_mul_of_nonneg_right hNx (by positivity)
        _ = L * x⁻¹ := by field_simp
    have herr2 : ‖∫ t in ((N : ℝ) / x)..1, g t‖ ≤ L * x⁻¹ := by
      have hx_inv_le_one : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L) ?_).trans ?_
      · intro t ht
        rw [Set.uIoc_of_le hdiv_le, Set.mem_Ioc] at ht
        rw [Real.norm_eq_abs, ← sub_zero (g t), ← hg1]
        refine (hLip t 1).trans ?_
        have habs : |t - 1| ≤ 1 := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
          linarith [ht.1, h1_sub_le, hx_inv_le_one]
        nlinarith
      · rw [abs_of_nonneg (by linarith [hdiv_le])]
        exact mul_le_mul_of_nonneg_left h1_sub_le hL0
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun x _ ↦ norm_nonneg _⟩)
    (Filter.eventually_atTop.mpr ⟨1, hbound⟩) ?_
  have hzero_lim : Filter.Tendsto (fun x : ℝ ↦ 2 * L * x⁻¹) Filter.atTop (nhds (2 * L * 0)) :=
    tendsto_const_nhds.mul tendsto_inv_atTop_zero
  simpa only [mul_zero] using hzero_lim

/-- **Uniform linear bounds on the weighted second moment**: if $w : \mathbb{R} \to \mathbb{R}$ is
$C^\infty$ with `tsupport w ⊆ [0, 1]` and $\int_0^1 w(t)^2\, \mathrm{d}t > 0$, there exist
constants $x_0 \ge 2$ and $c_1, c_2 > 0$ depending only on $w$ such that
$c_1 x \le \mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le x} \chi(n) e(n\theta) w(n/x)|^2 \le c_2 x$
for every prime $r$, every $\theta \in \mathbb{R}$, and every $x_0 \le x \le r$. -/
theorem exists_charAvg_norm_weightedMixedCharSum_sq_bounds {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1)
    (hpos : 0 < ∫ t in (0 : ℝ)..1, (w t) ^ 2) :
    ∃ x₀ c₁ c₂ : ℝ, 2 ≤ x₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {r : ℕ}, r.Prime → ∀ (θ : ℝ) {x : ℝ}, x₀ ≤ x → x ≤ (r : ℝ) →
        c₁ * x ≤ charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 2) ∧
          charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 2) ≤ c₂ * x := by
  let I₀ : ℝ := ∫ t in (0 : ℝ)..1, (w t) ^ 2
  have hI₀ : 0 < I₀ := hpos
  have hmem : Set.Icc (I₀ / 2) (2 * I₀) ∈ nhds I₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hev := (tendsto_inv_mul_sum_weight_sq hw hsupp).eventually hmem
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 2 x₁, I₀ / 2, 2 * I₀, le_max_left 2 x₁, by linarith, by linarith, ?_⟩
  intro r hr θ x hx₀ hxr
  have hx_pos : 0 < x := by linarith [le_max_left 2 x₁]
  have hbd := hx₁ x ((le_max_right 2 x₁).trans hx₀)
  rw [charAvg_norm_weightedMixedCharSum_sq_eq_sum_Icc hr hw hsupp θ hxr]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hbd.1 hx_pos.le
    rwa [mul_inv_cancel_left₀ hx_pos.ne' _, mul_comm x] at h1
  · have h2 := mul_le_mul_of_nonneg_left hbd.2 hx_pos.le
    rwa [mul_inv_cancel_left₀ hx_pos.ne' _, mul_comm x] at h2

/-- **Cauchy–Schwarz inequality for `charAvg`**: for any prime $r$ and real functional $f$ on
Dirichlet characters modulo $r$, $(\mathbb{E}_\chi f(\chi))^2 \le \mathbb{E}_\chi f(\chi)^2$. -/
theorem charAvg_sq_le {r : ℕ} (hr : r.Prime) (f : DirichletCharacter ℂ r → ℝ) :
    charAvg r f ^ 2 ≤ charAvg r (fun χ ↦ (f χ) ^ 2) := by
  rw [charAvg_def, charAvg_def, mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : DirichletCharacter ℂ r ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, card_prime hr, nsmul_eq_mul,
    mul_one, Nat.cast_sub hr.one_le, Nat.cast_one] at hcs
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hne : (r : ℝ) - 1 ≠ 0 := by linarith
  calc
    (((r : ℝ) - 1)⁻¹) ^ 2 * (∑ χ : DirichletCharacter ℂ r, f χ) ^ 2
      ≤ (((r : ℝ) - 1)⁻¹) ^ 2 * (((r : ℝ) - 1) * ∑ χ : DirichletCharacter ℂ r, (f χ) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((r : ℝ) - 1)⁻¹ * ∑ χ : DirichletCharacter ℂ r, (f χ) ^ 2 := by
        field_simp [hne]

/-- **Hölder 1st–2nd–4th moment lower-bound inequality**: for any prime $r$ and nonnegative
functional $f : \mathrm{DirichletCharacter}(\mathbb{C}, r) \to \mathbb{R}$,
$(\mathbb{E}_\chi f(\chi)^2)^3 \le (\mathbb{E}_\chi f(\chi))^2 \, \mathbb{E}_\chi f(\chi)^4$. -/
theorem charAvg_sq_pow_three_le_mul_pow_four {r : ℕ} (hr : r.Prime)
    {f : DirichletCharacter ℂ r → ℝ} (hf : ∀ χ, 0 ≤ f χ) :
    (charAvg r (fun χ ↦ (f χ) ^ 2)) ^ 3 ≤
      (charAvg r f) ^ 2 * charAvg r (fun χ ↦ (f χ) ^ 4) := by
  let S₁ : ℝ := ∑ χ : DirichletCharacter ℂ r, f χ
  let S₂ : ℝ := ∑ χ : DirichletCharacter ℂ r, (f χ) ^ 2
  let S₃ : ℝ := ∑ χ : DirichletCharacter ℂ r, (f χ) ^ 3
  let S₄ : ℝ := ∑ χ : DirichletCharacter ℂ r, (f χ) ^ 4
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun χ _ ↦ hf χ
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun χ _ ↦ sq_nonneg _
  have hS₃_nn : 0 ≤ S₃ := Finset.sum_nonneg fun χ _ ↦ pow_nonneg (hf χ) 3
  have hS₄_nn : 0 ≤ S₄ := Finset.sum_nonneg fun χ _ ↦ pow_nonneg (hf χ) 4
  have hsum_ineq : S₂ ^ 3 ≤ S₁ ^ 2 * S₄ := by
    rcases eq_or_lt_of_le hS₂_nn with hS₂_zero | hS₂_pos
    · rw [← hS₂_zero, zero_pow (by decide)]
      exact mul_nonneg (sq_nonneg _) hS₄_nn
    · have hcs₁ : S₂ ^ 2 ≤ S₁ * S₃ := by
        have hraw := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun χ ↦ Real.sqrt (f χ)) (fun χ ↦ Real.sqrt (f χ) ^ 3)
        have hlhs : (∑ χ : DirichletCharacter ℂ r, Real.sqrt (f χ) * Real.sqrt (f χ) ^ 3) = S₂ :=
          Finset.sum_congr rfl fun χ _ ↦ by
            calc Real.sqrt (f χ) * Real.sqrt (f χ) ^ 3
                = (Real.sqrt (f χ) ^ 2) ^ 2 := by ring
              _ = (f χ) ^ 2 := by rw [Real.sq_sqrt (hf χ)]
        have hrhs₁ : (∑ χ : DirichletCharacter ℂ r, Real.sqrt (f χ) ^ 2) = S₁ :=
          Finset.sum_congr rfl fun χ _ ↦ Real.sq_sqrt (hf χ)
        have hrhs₂ : (∑ χ : DirichletCharacter ℂ r, (Real.sqrt (f χ) ^ 3) ^ 2) = S₃ :=
          Finset.sum_congr rfl fun χ _ ↦ by
            calc (Real.sqrt (f χ) ^ 3) ^ 2
                = (Real.sqrt (f χ) ^ 2) ^ 3 := by ring
              _ = (f χ) ^ 3 := by rw [Real.sq_sqrt (hf χ)]
        rwa [hlhs, hrhs₁, hrhs₂] at hraw
      have hcs₂ : S₃ ^ 2 ≤ S₂ * S₄ := by
        have hraw := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun χ ↦ (f χ) ^ 2)
        have hlhs : (∑ χ : DirichletCharacter ℂ r, f χ * (f χ) ^ 2) = S₃ :=
          Finset.sum_congr rfl fun χ _ ↦ by ring
        have hrhs₂ : (∑ χ : DirichletCharacter ℂ r, ((f χ) ^ 2) ^ 2) = S₄ :=
          Finset.sum_congr rfl fun χ _ ↦ by ring
        rwa [hlhs, hrhs₂] at hraw
      have hpow4 : S₂ * S₂ ^ 3 ≤ S₂ * (S₁ ^ 2 * S₄) := by
        calc S₂ * S₂ ^ 3
            = (S₂ ^ 2) ^ 2 := by ring
          _ ≤ (S₁ * S₃) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs₁ 2
          _ = S₁ ^ 2 * S₃ ^ 2 := by ring
          _ ≤ S₁ ^ 2 * (S₂ * S₄) := mul_le_mul_of_nonneg_left hcs₂ (sq_nonneg _)
          _ = S₂ * (S₁ ^ 2 * S₄) := by ring
      exact le_of_mul_le_mul_left hpow4 hS₂_pos
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hinv_nn : 0 ≤ (((r : ℝ) - 1)⁻¹) ^ 3 := pow_nonneg (inv_nonneg.mpr (by linarith)) 3
  rw [charAvg_def, charAvg_def, charAvg_def]
  calc
    (((r : ℝ) - 1)⁻¹ * S₂) ^ 3
      = (((r : ℝ) - 1)⁻¹) ^ 3 * S₂ ^ 3 := by ring
    _ ≤ (((r : ℝ) - 1)⁻¹) ^ 3 * (S₁ ^ 2 * S₄) := mul_le_mul_of_nonneg_left hsum_ineq hinv_nn
    _ = (((r : ℝ) - 1)⁻¹ * S₁) ^ 2 * (((r : ℝ) - 1)⁻¹ * S₄) := by ring

/-- **Fourth-moment congruence identity**: for a prime $r$, $\theta \in \mathbb{R}$, and $x < r$,
$\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le x} \chi(n) e(n\theta)|^4$ equals the real part of
$\sum_{m_1 m_2 \equiv n_1 n_2 \pmod r,\; 1 \le m_i, n_i \le x} e((m_1 + m_2 - n_1 - n_2)\theta)$.
-/
theorem charAvg_norm_mixedCharSum_pow_four {r : ℕ} (hr : r.Prime) (θ : ℝ) {x : ℝ}
    (hxr : x < (r : ℝ)) :
    charAvg r (fun χ ↦ ‖mixedCharSum χ θ x‖ ^ 4) =
      Complex.re (∑ q ∈ ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊) ×ˢ
          (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊)).filter
          (fun q ↦ (q.1.1 * q.1.2 : ZMod r) = (q.2.1 * q.2.2 : ZMod r)),
        CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ)) := by
  classical
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : NeZero (Monoid.exponent (ZMod r)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod r)ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  have hcard_units : (Nat.card (ZMod r)ˣ : ℂ) = ((r : ℝ) - 1 : ℝ) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hr,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_sub hr.one_le,
      Nat.cast_one]
  set I := Finset.Icc 1 ⌊x⌋₊
  have hI_lt : ∀ n ∈ I, n < r := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
    have hx_nn : 0 ≤ x := by
      by_contra hneg
      have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have hnr_real : (n : ℝ) < r := ((Nat.cast_le.mpr hnx).trans (Nat.floor_le hx_nn)).trans_lt hxr
    exact_mod_cast hnr_real
  have hI_unit : ∀ n ∈ I, IsUnit (n : ZMod r) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    refine Ne.isUnit ?_
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (hI_lt n hn)
  have hexpand : ∀ χ : DirichletCharacter ℂ r,
      ‖mixedCharSum χ θ x‖ ^ 4 =
        (∑ q ∈ (I ×ˢ I) ×ˢ (I ×ˢ I),
          (χ (q.1.1 * q.1.2 : ZMod r) * χ⁻¹ (q.2.1 * q.2.2 : ZMod r)) *
            CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ)).re := by
    intro χ
    have hpow4 : ‖mixedCharSum χ θ x‖ ^ 4 = ‖mixedCharSum χ θ x ^ 2‖ ^ 2 := by
      rw [norm_pow, ← pow_mul]
    have hsq : mixedCharSum χ θ x ^ 2 =
        ∑ p ∈ I ×ˢ I, χ (p.1 * p.2 : ZMod r) * CircleMethod.stdExp (((p.1 : ℝ) + p.2) * θ) := by
      rw [sq, mixedCharSum_def, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, show ((p.1 : ℝ) + p.2) * θ = (p.1 : ℝ) * θ + (p.2 : ℝ) * θ by ring,
        CircleMethod.stdExp_add]
      ring
    rw [hpow4, norm_sq_eq_re_mul_star, hsq, star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [star_mul, MulChar.star_apply_complex, CircleMethod.star_stdExp]
    have hexp :
        CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2) * θ) *
          CircleMethod.stdExp (-(((q.2.1 : ℝ) + q.2.2) * θ)) =
        CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ) := by
      rw [← CircleMethod.stdExp_add]
      congr 1
      ring
    rw [← hexp]
    ring
  simp_rw [hexpand]
  rw [charAvg_def, ← Complex.re_sum, Finset.sum_comm]
  have horth :
      (∑ q ∈ (I ×ˢ I) ×ˢ (I ×ˢ I),
        ∑ χ : DirichletCharacter ℂ r,
          (χ (q.1.1 * q.1.2 : ZMod r) * χ⁻¹ (q.2.1 * q.2.2 : ZMod r)) *
            CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ)) =
      (((r : ℝ) - 1 : ℝ) : ℂ) *
        ∑ q ∈ ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
            (fun q ↦ (q.1.1 * q.1.2 : ZMod r) = (q.2.1 * q.2.2 : ZMod r)),
          CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [← Finset.sum_mul]
    have hq21 : q.2.1 ∈ I := (Finset.mem_product.mp (Finset.mem_product.mp hq).2).1
    have hq22 : q.2.2 ∈ I := (Finset.mem_product.mp (Finset.mem_product.mp hq).2).2
    have hunit_prod : IsUnit (q.2.1 * q.2.2 : ZMod r) :=
      (hI_unit q.2.1 hq21).mul (hI_unit q.2.2 hq22)
    rw [MulChar.sum_mul_inv_apply_of_isUnit (q.1.1 * q.1.2 : ZMod r) hunit_prod, hcard_units]
    split_ifs <;> ring
  rw [horth, Complex.re_ofReal_mul]
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hne : (r : ℝ) - 1 ≠ 0 := by linarith
  exact inv_mul_cancel_left₀ hne _

/-- When $r$ is prime and $x \le \sqrt{r}$, every quadruple $(m_1, m_2, n_1, n_2)$ in
$[1, \lfloor x \rfloor]^4$ has products strictly below $r$, so congruence modulo $r$ coincides with
integer equality $m_1 m_2 = n_1 n_2$. -/
theorem mul_cast_zmod_eq_iff_of_le_sqrt {r : ℕ} (hr : r.Prime) {x : ℝ} (hx : x ≤ Real.sqrt r)
    {q : (ℕ × ℕ) × (ℕ × ℕ)}
    (hq : q ∈ (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊) ×ˢ
      (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊)) :
    (q.1.1 * q.1.2 : ZMod r) = (q.2.1 * q.2.2 : ZMod r) ↔ q.1.1 * q.1.2 = q.2.1 * q.2.2 := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
  rcases Finset.mem_product.mp hq1 with ⟨hq11, hq12⟩
  rcases Finset.mem_product.mp hq2 with ⟨hq21, hq22⟩
  have hx_nn : 0 ≤ x := by
    by_contra hneg
    have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have h1 := (Finset.mem_Icc.mp hq11).1
    have h2 := (Finset.mem_Icc.mp hq11).2
    omega
  have hfloor_sq_le : ⌊x⌋₊ * ⌊x⌋₊ ≤ r := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ Real.sqrt r := (Nat.floor_le hx_nn).trans hx
    have hsq : (⌊x⌋₊ : ℝ) * (⌊x⌋₊ : ℝ) ≤ (r : ℝ) := by
      calc (⌊x⌋₊ : ℝ) * (⌊x⌋₊ : ℝ)
          ≤ Real.sqrt r * Real.sqrt r :=
            mul_le_mul hfl hfl (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = (r : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg r)
    exact_mod_cast hsq
  have hfloor_sq_lt : ⌊x⌋₊ * ⌊x⌋₊ < r :=
    lt_of_le_of_ne hfloor_sq_le fun heq ↦ hr.not_isSquare ⟨⌊x⌋₊, heq.symm⟩
  have hlt1 : q.1.1 * q.1.2 < r :=
    (Nat.mul_le_mul (Finset.mem_Icc.mp hq11).2 (Finset.mem_Icc.mp hq12).2).trans_lt hfloor_sq_lt
  have hlt2 : q.2.1 * q.2.2 < r :=
    (Nat.mul_le_mul (Finset.mem_Icc.mp hq21).2 (Finset.mem_Icc.mp hq22).2).trans_lt hfloor_sq_lt
  refine ⟨fun hmod ↦ ?_, fun heq ↦ by exact_mod_cast congrArg (Nat.cast (R := ZMod r)) heq⟩
  have hcast : ((q.1.1 * q.1.2 : ℕ) : ZMod r) = ((q.2.1 * q.2.2 : ℕ) : ZMod r) := by
    simpa only [Nat.cast_mul] using hmod
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv

/-- For a prime $r$ and $x \le \sqrt{r}$, the fourth moment of `mixedCharSum` reduces directly to
the exact multiplicative-energy sum over $m_1 m_2 = n_1 n_2$. -/
theorem charAvg_norm_mixedCharSum_pow_four_of_le_sqrt {r : ℕ} (hr : r.Prime) (θ : ℝ) {x : ℝ}
    (hx : x ≤ Real.sqrt r) :
    charAvg r (fun χ ↦ ‖mixedCharSum χ θ x‖ ^ 4) =
      Complex.re (∑ q ∈ ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊) ×ˢ
          (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊)).filter
          (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2),
        CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ)) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hsqrt_lt : Real.sqrt r < (r : ℝ) := by
    have hsq : Real.sqrt r * Real.sqrt r < (r : ℝ) * (r : ℝ) := by
      rw [Real.mul_self_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg r]
  rw [charAvg_norm_mixedCharSum_pow_four hr θ (hx.trans_lt hsqrt_lt)]
  congr 2
  exact Finset.filter_congr fun q hq ↦ mul_cast_zmod_eq_iff_of_le_sqrt hr hx hq

private lemma sum_Icc_mul_eq_sum_Ico_by_parts_complex (a u : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, a n * u n =
      ∑ n ∈ Finset.Ico 1 N, (∑ k ∈ Finset.Icc 1 n, a k) * (u n - u (n + 1)) +
        (∑ k ∈ Finset.Icc 1 N, a k) * u N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm,
      Finset.sum_Icc_succ_top (by omega)]
    ring

private lemma sum_pow_four_le_of_nonneg {ι : Type*} (s : Finset ι) {b : ι → ℝ}
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, b i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, (b i) ^ 4 := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg hb
  have hcs₁ : (∑ i ∈ s, b i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (b i) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) b
  have hcs₂ : (∑ i ∈ s, (b i) ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (b i) ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ (b i) ^ 2)
    have hrhs : (∑ i ∈ s, ((b i) ^ 2) ^ 2) = ∑ i ∈ s, (b i) ^ 4 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hrhs] using h
  calc
    (∑ i ∈ s, b i) ^ 4
      = ((∑ i ∈ s, b i) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, (b i) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs₁ 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, (b i) ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, (b i) ^ 4) :=
        mul_le_mul_of_nonneg_left hcs₂ (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, (b i) ^ 4 := by ring

/-- **Discrete Abel partial summation for fourth powers**: for any $C^\infty$ weight
$w : \mathbb{R} \to \mathbb{R}$ with `tsupport w ⊆ [0, 1]`, there exists $C_w > 0$ depending only
on $w$ such that $|\sum_{1 \le n \le x} \chi(n) e(n\theta) w(n/x)|^4 \le
C_w x^{-1} \sum_{1 \le n \le x} |\sum_{1 \le k \le n} \chi(k) e(k\theta)|^4$ for all $x > 0$,
$r \in \mathbb{N}$, $\chi \bmod r$, and $\theta \in \mathbb{R}$. -/
theorem exists_norm_weightedMixedCharSum_pow_four_le {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ {x : ℝ}, 0 < x → ∀ (r : ℕ) (χ : DirichletCharacter ℂ r) (θ : ℝ),
        ‖weightedMixedCharSum χ w θ x‖ ^ 4 ≤
          C_w * x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖mixedCharSum χ θ (n : ℝ)‖ ^ 4 := by
  obtain ⟨L₀, hL₀, hLip₀⟩ := exists_global_lipschitz_of_contDiff_tsupport_Icc hw hsupp
  let L : ℝ := L₀ + 1
  have hL_pos : 0 < L := by linarith
  have hLip : ∀ s t : ℝ, |w s - w t| ≤ L * |s - t| := fun s t ↦
    (hLip₀ s t).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hw1 : w 1 = 0 := weight_one_eq_zero hw hsupp
  refine ⟨L ^ 4, pow_pos hL_pos 4, ?_⟩
  intro x hx r χ θ
  by_cases hx1 : x < 1
  · rw [weightedMixedCharSum_of_lt_one χ w θ hx1, Nat.floor_eq_zero.mpr hx1]
    simp
  · have hx_ge_one : 1 ≤ x := le_of_not_gt hx1
    set N := ⌊x⌋₊
    have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx_ge_one
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hx.le
    have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    let a : ℕ → ℂ := fun n ↦ χ n * CircleMethod.stdExp ((n : ℝ) * θ)
    let u : ℕ → ℂ := fun n ↦ (w ((n : ℝ) / x) : ℂ)
    have hpart : weightedMixedCharSum χ w θ x =
        ∑ n ∈ Finset.Ico 1 N, (mixedCharSum χ θ (n : ℝ)) * (u n - u (n + 1)) +
          (mixedCharSum χ θ (N : ℝ)) * u N := by
      simpa only [weightedMixedCharSum_def, mixedCharSum_natCast, a, u] using
        sum_Icc_mul_eq_sum_Ico_by_parts_complex a u hN1
    have hdiff_le : ∀ n ∈ Finset.Ico 1 N, ‖u n - u (n + 1)‖ ≤ L * x⁻¹ := by
      intro n _
      rw [show u n - u (n + 1) = ((w ((n : ℝ) / x) - w (((n + 1 : ℕ) : ℝ) / x) : ℝ) : ℂ) by
        simp [u], Complex.norm_real, Real.norm_eq_abs]
      refine (hLip ((n : ℝ) / x) (((n + 1 : ℕ) : ℝ) / x)).trans ?_
      have hstep : |((n : ℝ) / x) - (((n + 1 : ℕ) : ℝ) / x)| = x⁻¹ := by
        rw [abs_sub_comm]
        have hpos_step : (((n + 1 : ℕ) : ℝ) / x) - ((n : ℝ) / x) = x⁻¹ := by
          push_cast; field_simp; ring
        rw [hpos_step, abs_of_pos (inv_pos.mpr hx)]
      rw [hstep]
    have htop_le : ‖u N‖ ≤ L * x⁻¹ := by
      rw [show u N = (w ((N : ℝ) / x) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
        ← sub_zero (w ((N : ℝ) / x)), ← hw1]
      refine (hLip ((N : ℝ) / x) 1).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hL_pos.le
      have hdiv_le : (N : ℝ) / x ≤ 1 := (div_le_one hx).mpr hNx
      rw [abs_sub_comm, abs_of_nonneg (by linarith),
        show 1 - (N : ℝ) / x = (x - N) / x by field_simp, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hx.le) (by linarith)
    have hnorm_le :
        ‖weightedMixedCharSum χ w θ x‖ ≤
          L * x⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖mixedCharSum χ θ (n : ℝ)‖ := by
      rw [hpart]
      refine (norm_add_le _ _).trans ?_
      have hsum_norm :
          ‖∑ n ∈ Finset.Ico 1 N, (mixedCharSum χ θ (n : ℝ)) * (u n - u (n + 1))‖ ≤
            ∑ n ∈ Finset.Ico 1 N, ‖mixedCharSum χ θ (n : ℝ)‖ * (L * x⁻¹) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hdiff_le n hn) (norm_nonneg _)
      have htop_norm :
          ‖(mixedCharSum χ θ (N : ℝ)) * u N‖ ≤ ‖mixedCharSum χ θ (N : ℝ)‖ * (L * x⁻¹) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left htop_le (norm_nonneg _)
      calc
        ‖∑ n ∈ Finset.Ico 1 N, (mixedCharSum χ θ (n : ℝ)) * (u n - u (n + 1))‖ +
            ‖(mixedCharSum χ θ (N : ℝ)) * u N‖
          ≤ (∑ n ∈ Finset.Ico 1 N, ‖mixedCharSum χ θ (n : ℝ)‖ * (L * x⁻¹)) +
              ‖mixedCharSum χ θ (N : ℝ)‖ * (L * x⁻¹) := add_le_add hsum_norm htop_norm
        _ = ∑ n ∈ Finset.Icc 1 N, ‖mixedCharSum χ θ (n : ℝ)‖ * (L * x⁻¹) := by
            rw [← Finset.sum_Ico_succ_top hN1, Finset.Ico_add_one_right_eq_Icc]
        _ = L * x⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖mixedCharSum χ θ (n : ℝ)‖ := by
            rw [← Finset.sum_mul, mul_comm]
    have hcard_Icc : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      rw [Nat.card_Icc, show N + 1 - 1 = N by omega]
    have hholder := sum_pow_four_le_of_nonneg (Finset.Icc 1 N)
      (b := fun n ↦ ‖mixedCharSum χ θ (n : ℝ)‖) (fun _ _ ↦ norm_nonneg _)
    rw [hcard_Icc] at hholder
    calc
      ‖weightedMixedCharSum χ w θ x‖ ^ 4
        ≤ (L * x⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖mixedCharSum χ θ (n : ℝ)‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 4
      _ = L ^ 4 * (x⁻¹) ^ 4 * (∑ n ∈ Finset.Icc 1 N, ‖mixedCharSum χ θ (n : ℝ)‖) ^ 4 := by ring
      _ ≤ L ^ 4 * (x⁻¹) ^ 4 *
            ((N : ℝ) ^ 3 * ∑ n ∈ Finset.Icc 1 N, ‖mixedCharSum χ θ (n : ℝ)‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hholder (by positivity)
      _ ≤ L ^ 4 * (x⁻¹) ^ 4 * (x ^ 3 * ∑ n ∈ Finset.Icc 1 N, ‖mixedCharSum χ θ (n : ℝ)‖ ^ 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) hNx 3)
            (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)
      _ = L ^ 4 * x⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖mixedCharSum χ θ (n : ℝ)‖ ^ 4 := by
          have hx_ne : x ≠ 0 := hx.ne'
          field_simp [hx_ne]

/-- Averaging the discrete partial-summation fourth-power bound over Dirichlet characters modulo a
prime $r$: if $\mathbb{E}_\chi |\sum_{1 \le k \le n} \chi(k) e(k\theta)|^4 \le B n^2$ for all
$1 \le n \le x$ (with $x \ge 1$), then
$\mathbb{E}_\chi |\sum_{1 \le n \le x} \chi(n) e(n\theta) w(n/x)|^4 \le C_w B x^2$. -/
theorem charAvg_norm_weightedMixedCharSum_pow_four_le {w : ℝ → ℝ} {C_w : ℝ} (hC : 0 ≤ C_w)
    (hpw : ∀ {x : ℝ}, 0 < x → ∀ (r : ℕ) (χ : DirichletCharacter ℂ r) (θ : ℝ),
      ‖weightedMixedCharSum χ w θ x‖ ^ 4 ≤
        C_w * x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖mixedCharSum χ θ (n : ℝ)‖ ^ 4)
    {r : ℕ} (hr : r.Prime) (θ : ℝ) {x B : ℝ} (hx : 1 ≤ x)
    (hB : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      charAvg r (fun χ ↦ ‖mixedCharSum χ θ (n : ℝ)‖ ^ 4) ≤ B * (n : ℝ) ^ 2) :
    charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 4) ≤ C_w * B * x ^ 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hfl1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have h1_mem : 1 ∈ Finset.Icc 1 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, hfl1⟩
  have hB_nn : 0 ≤ B := by
    have h0 : 0 ≤ charAvg r (fun χ ↦ ‖mixedCharSum χ θ (1 : ℕ)‖ ^ 4) :=
      charAvg_nonneg hr.two_le fun _ ↦ pow_nonneg (norm_nonneg _) 4
    have h1 := hB 1 h1_mem
    simp only [Nat.cast_one, one_pow, mul_one] at h0 h1
    exact h0.trans h1
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  calc
    charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 4)
      ≤ charAvg r (fun χ ↦ C_w * x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖mixedCharSum χ θ (n : ℝ)‖ ^ 4) :=
        charAvg_mono hr.two_le fun χ ↦ hpw hx_pos r χ θ
    _ = C_w * x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          charAvg r (fun χ ↦ ‖mixedCharSum χ θ (n : ℝ)‖ ^ 4) := by
        rw [charAvg_mul_left, charAvg_sum]
    _ ≤ C_w * x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, B * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hB) (by positivity)
    _ ≤ C_w * x⁻¹ * ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, B * x ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ ?_) (by positivity)
        have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hNx
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 2) hB_nn
    _ = C_w * x⁻¹ * ((⌊x⌋₊ : ℝ) * (B * x ^ 2)) := by
        rw [Finset.sum_const, Nat.card_Icc, show ⌊x⌋₊ + 1 - 1 = ⌊x⌋₊ by omega, nsmul_eq_mul]
    _ ≤ C_w * x⁻¹ * (x * (B * x ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hNx (by positivity)
    _ = C_w * B * x ^ 2 := by
        have hx_ne : x ≠ 0 := hx_pos.ne'
        field_simp [hx_ne]

/-- Bundled partial-summation transfer for smooth `[0, 1]`-supported weights: produces a single
constant $C_w > 0$ (depending only on $w$) witnessing both the pointwise fourth-power bound for all
$x > 0$ and the character-averaged fourth-moment bound for all $x > 0$ and $B \ge 0$. -/
theorem exists_weightedMixedCharSum_pow_four_partial_summation {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1) :
    ∃ C_w : ℝ, 0 < C_w ∧
      (∀ {x : ℝ}, 0 < x → ∀ (r : ℕ) (χ : DirichletCharacter ℂ r) (θ : ℝ),
        ‖weightedMixedCharSum χ w θ x‖ ^ 4 ≤
          C_w * x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖mixedCharSum χ θ (n : ℝ)‖ ^ 4) ∧
      (∀ {r : ℕ}, r.Prime → ∀ (θ : ℝ) {x B : ℝ}, 0 < x → 0 ≤ B →
        (∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
          charAvg r (fun χ ↦ ‖mixedCharSum χ θ (n : ℝ)‖ ^ 4) ≤ B * (n : ℝ) ^ 2) →
        charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 4) ≤ C_w * B * x ^ 2) := by
  obtain ⟨C_w, hC_pos, hpw⟩ := exists_norm_weightedMixedCharSum_pow_four_le hw hsupp
  refine ⟨C_w, hC_pos, hpw, ?_⟩
  intro r hr θ x B hx_pos hB_nn hB
  by_cases hx1 : x < 1
  · have hzero : (fun χ : DirichletCharacter ℂ r ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 4) = 0 := by
      ext χ
      simp [weightedMixedCharSum_of_lt_one χ w θ hx1]
    rw [hzero, charAvg_zero]
    positivity
  · exact charAvg_norm_weightedMixedCharSum_pow_four_le hC_pos.le hpw hr θ (le_of_not_gt hx1) hB

/-! ### 4. Intended-domain Diophantine and smooth-weight witnesses -/

/-- **Quadratic Diophantine non-vacuity witness at $\theta = \sqrt{2}$**: there exists an explicit
positive constant $C > 0$ such that $\|q \sqrt{2}\| \ge C \exp(-q^{1/4})$ for every $q \ge 1$. -/
theorem exists_exp_le_distInt_mul_sqrt_two :
    ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
        Real.distInt ((q : ℝ) * Real.sqrt 2) := by
  refine ⟨1 / 120, by norm_num, ?_⟩
  intro q hq
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((q : ℝ) * Real.sqrt 2)
  have hq_real : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsqrt2_le : Real.sqrt 2 ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hdist_le_half : Real.distInt ((q : ℝ) * Real.sqrt 2) ≤ 1 / 2 :=
    Real.distInt_le_half _
  have hne_int : 2 * (q : ℤ) ^ 2 - m ^ 2 ≠ 0 := by
    intro hzero
    have hzero_real : 2 * (q : ℝ) ^ 2 - (m : ℝ) ^ 2 = 0 := by exact_mod_cast hzero
    have hfac : ((q : ℝ) * Real.sqrt 2 - m) * ((q : ℝ) * Real.sqrt 2 + m) = 0 := by
      calc ((q : ℝ) * Real.sqrt 2 - m) * ((q : ℝ) * Real.sqrt 2 + m)
          = (q : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 - (m : ℝ) ^ 2 := by ring
        _ = 2 * (q : ℝ) ^ 2 - (m : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
        _ = 0 := hzero_real
    have hq_ne : (q : ℝ) ≠ 0 := by linarith
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · have hrat : Real.sqrt 2 = (m : ℝ) / (q : ℤ) := by
        rw [Int.cast_natCast, eq_div_iff hq_ne, mul_comm]
        linarith
      exact irrational_sqrt_two.ne_rational m q hrat
    · have hrat : Real.sqrt 2 = ((-m : ℤ) : ℝ) / (q : ℤ) := by
        rw [Int.cast_neg, Int.cast_natCast, eq_div_iff hq_ne, mul_comm]
        linarith
      exact irrational_sqrt_two.ne_rational (-m) q hrat
  have hone_le_abs : (1 : ℝ) ≤ |2 * (q : ℝ) ^ 2 - (m : ℝ) ^ 2| := by
    have hint : (1 : ℤ) ≤ |2 * (q : ℤ) ^ 2 - m ^ 2| := Int.one_le_abs hne_int
    have hcast : ((|2 * (q : ℤ) ^ 2 - m ^ 2| : ℤ) : ℝ) = |2 * (q : ℝ) ^ 2 - (m : ℝ) ^ 2| := by
      push_cast; rfl
    exact hcast ▸ (by exact_mod_cast hint)
  have hprod_eq :
      |2 * (q : ℝ) ^ 2 - (m : ℝ) ^ 2| =
        Real.distInt ((q : ℝ) * Real.sqrt 2) * |(q : ℝ) * Real.sqrt 2 + m| := by
    rw [hm, ← abs_mul]
    congr 1
    calc 2 * (q : ℝ) ^ 2 - (m : ℝ) ^ 2
        = (Real.sqrt 2) ^ 2 * (q : ℝ) ^ 2 - (m : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = ((q : ℝ) * Real.sqrt 2 - m) * ((q : ℝ) * Real.sqrt 2 + m) := by ring
  have hsum_le : |(q : ℝ) * Real.sqrt 2 + m| ≤ 5 * (q : ℝ) := by
    have htri :
        |(q : ℝ) * Real.sqrt 2 + m| ≤
          |2 * ((q : ℝ) * Real.sqrt 2)| + |(q : ℝ) * Real.sqrt 2 - m| := by
      simpa only [show 2 * ((q : ℝ) * Real.sqrt 2) - ((q : ℝ) * Real.sqrt 2 - m) =
        (q : ℝ) * Real.sqrt 2 + m by ring] using
        abs_sub (2 * ((q : ℝ) * Real.sqrt 2)) ((q : ℝ) * Real.sqrt 2 - m)
    have h1 : |2 * ((q : ℝ) * Real.sqrt 2)| ≤ 4 * (q : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have h2 : |(q : ℝ) * Real.sqrt 2 - m| ≤ 1 / 2 := hm ▸ hdist_le_half
    linarith
  have hquad_lb : 1 ≤ Real.distInt ((q : ℝ) * Real.sqrt 2) * (5 * (q : ℝ)) := by
    calc (1 : ℝ)
        ≤ |2 * (q : ℝ) ^ 2 - (m : ℝ) ^ 2| := hone_le_abs
      _ = Real.distInt ((q : ℝ) * Real.sqrt 2) * |(q : ℝ) * Real.sqrt 2 + m| := hprod_eq
      _ ≤ Real.distInt ((q : ℝ) * Real.sqrt 2) * (5 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.distInt_nonneg _)
  let t : ℝ := (q : ℝ) ^ ((1 : ℝ) / 4)
  have ht_nn : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have ht4 : t ^ 4 = (q : ℝ) := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hexp_lb : (q : ℝ) / 24 ≤ Real.exp t := by
    have h := Real.pow_div_factorial_le_exp t ht_nn 4
    rwa [ht4, show (Nat.factorial 4 : ℝ) = 24 by norm_num] at h
  have hq_exp : 5 * (q : ℝ) * ((1 / 120 : ℝ) * Real.exp (-t)) ≤ 1 := by
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    rw [show 5 * (q : ℝ) * ((1 / 120 : ℝ) * (Real.exp t)⁻¹) =
      ((q : ℝ) / 24) / Real.exp t by ring]
    exact (div_le_one hexp_pos).mpr hexp_lb
  have h5q_pos : 0 < 5 * (q : ℝ) := by positivity
  nlinarith

/-- Joint non-vacuity witness confirming that $\theta = \sqrt{2}$ simultaneously satisfies
irrationality and the exponential Diophantine lower bound $\|q\theta\| \ge C \exp(-q^{1/4})$. -/
theorem irrational_and_exists_exp_le_distInt_sqrt_two :
    Irrational (Real.sqrt 2) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
          Real.distInt ((q : ℝ) * Real.sqrt 2) :=
  ⟨irrational_sqrt_two, exists_exp_le_distInt_mul_sqrt_two⟩

/-- Canonical smooth unit-interval bump weight $w : \mathbb{R} \to \mathbb{R}$ centered at $1 / 2$
with inner radius $1 / 4$ and outer radius $1 / 2$, equal to $1$ on $[1 / 4, 3 / 4]$ and supported
in $[0, 1]$. -/
noncomputable def smoothUnitBump : ℝ → ℝ :=
  ({ rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
    ContDiffBump (1 / 2 : ℝ))

/-- Definitional unfolding of `smoothUnitBump`. -/
theorem smoothUnitBump_def :
    smoothUnitBump =
      (({ rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
        ContDiffBump (1 / 2 : ℝ)) : ℝ → ℝ) := by
  rfl

/-- `smoothUnitBump` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_smoothUnitBump : ContDiff ℝ ∞ smoothUnitBump := by
  rw [smoothUnitBump_def]
  exact ContDiffBump.contDiff _

/-- The topological support of `smoothUnitBump` is exactly $[0, 1]$. -/
theorem tsupport_smoothUnitBump_eq : tsupport smoothUnitBump = Set.Icc 0 1 := by
  rw [smoothUnitBump_def, ContDiffBump.tsupport_eq, Real.closedBall_eq_Icc]
  norm_num

/-- The topological support of `smoothUnitBump` is contained in $[0, 1]$. -/
theorem tsupport_smoothUnitBump_subset : tsupport smoothUnitBump ⊆ Set.Icc 0 1 :=
  tsupport_smoothUnitBump_eq.subset

/-- `smoothUnitBump` has strictly positive $L^2$ energy on $[0, 1]$. -/
theorem intervalIntegral_smoothUnitBump_sq_pos :
    0 < ∫ t in (0 : ℝ)..1, (smoothUnitBump t) ^ 2 := by
  have hcont : Continuous fun t : ℝ ↦ (smoothUnitBump t) ^ 2 :=
    contDiff_smoothUnitBump.continuous.pow 2
  have hsplit₁ :
      (∫ t in (0 : ℝ)..1, (smoothUnitBump t) ^ 2) =
        (∫ t in (0 : ℝ)..(1 / 4), (smoothUnitBump t) ^ 2) +
          ∫ t in (1 / 4 : ℝ)..1, (smoothUnitBump t) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsplit₂ :
      (∫ t in (1 / 4 : ℝ)..1, (smoothUnitBump t) ^ 2) =
        (∫ t in (1 / 4 : ℝ)..(3 / 4), (smoothUnitBump t) ^ 2) +
          ∫ t in (3 / 4 : ℝ)..1, (smoothUnitBump t) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hnn₁ : 0 ≤ ∫ t in (0 : ℝ)..(1 / 4), (smoothUnitBump t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hnn₃ : 0 ≤ ∫ t in (3 / 4 : ℝ)..1, (smoothUnitBump t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hmid : (∫ t in (1 / 4 : ℝ)..(3 / 4), (smoothUnitBump t) ^ 2) = 1 / 2 := by
    have heq_one : Set.EqOn (fun t : ℝ ↦ (smoothUnitBump t) ^ 2) (fun _ ↦ (1 : ℝ))
        (Set.uIcc (1 / 4 : ℝ) (3 / 4)) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at ht
      have hball : t ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 4) := by
        rw [Real.closedBall_eq_Icc]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hone : smoothUnitBump t = 1 :=
        ContDiffBump.one_of_mem_closedBall _ hball
      simp [hone]
    rw [intervalIntegral.integral_congr heq_one, intervalIntegral.integral_const]
    norm_num
  linarith

end Papers.arxiv_2411_14181
